#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Static verifier for this package. Python standard library only; exits nonzero on the first failure.

Usage: python3 -B repro/verify_all.py
It checks file hashes, metadata, the recorded runs on x86_64 and aarch64, the Lean sources, the certified trace
inequalities, the derived values and every number pinned in data/results/headline_values.json, and then confirms that
damaged copies of the data are rejected. It does not repeat the Lean build or the instability integration."""
import copy, hashlib, importlib.util, json, pathlib, re, sys
from decimal import Decimal as D
from fractions import Fraction as Q

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
VERSION, DOI, CONCEPT = '1.0.0', '10.5281/zenodo.25552278', '10.5281/zenodo.25552277'
ORBITS = {'BorrOrtho6b': (6, 2), 'BorrOrtho12_zero': (12, 4), 'BorrOrtho15_phi_zero': (15, 5), 'BorrOrtho18_phi_zero': (18, 6)}
PARTS = {'ladder_instability_part_a': 'ladder_instability_part_a_n6_n12.json', 'ladder_instability_part_b': 'ladder_instability_part_b_n15_n18.json'}
RECORDED = {'lean_formalization': 'd4fe0526bc0701379ba6955af003517cf70c2c7a5b6133ebe1b8ad5c2691970f',
            'ladder_instability_part_a': '4c18d7bec8a618703add9b0fb52ef860804a4812a97c58458cf0e402fa3d2c4f',
            'ladder_instability_part_b': '12d8a63e1c4ab341dc3f9f07afc1cfded2e1f80668a5277a22c1416e17dbef03'}
LEAN_STDOUT = '2058e56a6b80ddd09faa6dff9d6f45e6830ea8c1e7ec3619c061c07bad149337'
STANDARD = ['Classical.choice', 'Quot.sound', 'propext']


class Failure(Exception): pass


def need(c, msg):
    if not c: raise Failure(msg)


def sha(b): return hashlib.sha256(b).hexdigest()
def read(rel): return (ROOT/rel).read_text(encoding='utf-8')
def load(rel): return json.loads(read(rel))


def module(rel):
    s = importlib.util.spec_from_file_location(pathlib.Path(rel).stem, ROOT/rel); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m


# ---------- checks; each takes its data as arguments so that the controls can pass damaged copies ----------
def check_sums(text, files):
    seen = {}
    for ln in text.splitlines():
        m = re.fullmatch(r'([0-9a-f]{64})  (.+)', ln); need(m and m[2] not in seen, 'SHA256SUMS: bad or repeated line'); seen[m[2]] = m[1]
    need(set(seen) == set(files), 'SHA256SUMS: file list differs: %s' % sorted(set(seen) ^ set(files))[:5])
    for f, b in files.items(): need(sha(b) == seen[f], 'SHA256SUMS: hash mismatch: ' + f)
    return len(seen)


def tree():
    out = {}
    for p in sorted(ROOT.rglob('*')):
        rel = p.relative_to(ROOT)
        if rel.parts[0] == '.git' or not p.is_file() or str(rel) == 'SHA256SUMS': continue
        need('__pycache__' not in rel.parts and rel.parts[0] != '.github', 'unexpected file: %s' % rel); out[rel.as_posix()] = p.read_bytes()
    return out


def check_metadata(z, cff, readme):
    need(sorted(z) == sorted(['title', 'description', 'upload_type', 'publication_type', 'creators', 'license', 'version', 'keywords']), '.zenodo.json: keys')
    need(z['version'] == VERSION and z['description'].startswith('Version %s.' % VERSION), '.zenodo.json: version')
    need([c['name'] for c in z['creators']] == ['Crick, Keven'] and z['creators'][0]['orcid'] == '0009-0005-1705-5205', '.zenodo.json: creators')
    need(re.search(r'^version: "?%s"?$' % re.escape(VERSION), cff, re.M) and re.search(r'^doi: "?%s"?$' % re.escape(DOI), cff, re.M) and CONCEPT in cff, 'CITATION.cff')
    need(DOI in readme and CONCEPT in readme and VERSION in readme, 'README.md: identifiers')


def payload(r): return {k: v for k, v in r.items() if k not in ('status', 'complete', 'verdict', 'cross_isa_digest', 'isa', 'elapsed_s')}


def check_instability(x86, arm, release):
    for r, isa in ((x86, 'x86_64'), (arm, 'aarch64')):
        need(r['isa'] == isa and r['verdict'] == 'PASS' and r['status'] == 'COMPLETE', 'instability: verdict or architecture')
        need(sha(json.dumps(payload(r), sort_keys=True).encode()) == r['cross_isa_digest'] == release, 'instability: digest does not match the payload')
    need(payload(x86) == payload(arm), 'instability: architectures differ')


def check_traces(orbits):
    for name, o in orbits.items():
        N, k = ORBITS[name]; need((o['N'], o['k'], o['dim'], len(o['traces'])) == (N, k, 6*N, k), name + ': dimensions')
        t = [(Q(x['trace_lo']), Q(x['trace_hi'])) for x in o['traces']]; need(all(a <= b for a, b in t) and [x['j'] for x in o['traces']] == list(range(1, k+1)), name + ': enclosure')
        m = [max(a, -b) - 6*N for a, b in t]; best = max(range(k), key=lambda i: m[i])
        need(best + 1 == o['best_power'] == k and m[best] == Q(o['margin_lower']), name + ': margin')
        need(m[best] > 0 and o['unstable_certified'] is True, name + ': trace does not exceed 6N')
        need(0 < Q(o['existence']['self_map_ratio']) < 1 and Q(o['pair_distance_lower']) > 0 and Q(o['link']['homotopy_gap_lower']) > 0 and o['link']['ellipse'][0] != o['link']['ellipse'][1], name + ': existence or link data')
        need(D(o['existence']['sup_radius_upper']) >= D('2.1e-8') * D(o['existence']['self_map_ratio']) and D(o['existence']['sup_radius_upper']) < D('1e-9'), name + ': orbit radius')


def strip_lean(s):
    """remove nested block comments, line comments and strings"""
    out = []; i = 0; depth = 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2
        elif depth and s.startswith('-/', i): depth -= 1; i += 2
        elif depth: i += 1
        elif s.startswith('--', i): i = (s.find('\n', i) + len(s) + 1) % (len(s) + 1)
        elif s[i] == '"':
            i += 1
            while s[i] != '"': i += 2 if s[i] == '\\' else 1
            i += 1
        else: out.append(s[i]); i += 1
    need(depth == 0, 'Lean: unbalanced comment'); return ''.join(out)


def check_lean(sources, audit, table, results):
    names = []
    for s in sources:
        code = strip_lean(s); bad = re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide|unsafe|partial|opaque|extern|implemented_by|csimp|Mathlib)\b', code)
        need(not bad, 'Lean: forbidden word ' + (bad[0] if bad else '')); names += ['KeplerBorromeanCert.' + n for n in re.findall(r'^theorem\s+(\S+)', code, re.M)]
    printed = re.findall(r'^#print axioms (\S+)$', audit, re.M); rows = table['theorems']
    need(len(names) == len(set(names)) == 32, 'Lean: expected 32 theorems, found %d' % len(names))
    need(names == printed == [r['name'] for r in rows], 'Lean: theorem lists differ')
    need(all(r['axioms'] in ([], ['propext'], STANDARD) for r in rows), 'Lean: axiom outside the standard three')
    dg = sha(json.dumps({r['name']: r['axioms'] for r in rows}, sort_keys=True, separators=(',', ':')).encode()); need(dg == table['audit_digest'] == RECORDED['lean_formalization'], 'Lean: audit digest')
    show = lambda a: ', '.join(x for x in ('propext', 'Classical.choice', 'Quot.sound') if x in a)
    text = ''.join("'%s' %s\n" % (r['name'], 'depends on axioms: [%s]' % show(r['axioms']) if r['axioms'] else 'does not depend on any axioms') for r in rows)
    need(sha(text.encode()) == table['stdout_sha256'] == LEAN_STDOUT, 'Lean: digest of the printed audit')
    for r, isa in zip(results, ('x86_64', 'aarch64')):
        need(r['isa'] == isa and r['verdict'] == 'PASS' and r['theorem_count'] == 32 and r['warnings_count'] == r['errors_count'] == 0 and r['exits'] == [0]*5, 'Lean: recorded build ' + isa)
        need(all(r[k] is True for k in ('lake_build_lib_ok', 'lake_build_audit_ok', 'audit_axioms_ok', 'leanchecker_fresh_lib_ok', 'leanchecker_fresh_audit_ok')), 'Lean: recorded step ' + isa)
        need(r['negative_controls_passed'] == len(r['negative_controls']) == 13 and all(r['negative_controls'].values()), 'Lean: recorded controls ' + isa)
        need('version 4.37.0' in r['lean_version'] and r['audit_digest'] == dg and r['audit_sha256'] == LEAN_STDOUT, 'Lean: recorded digest ' + isa)
        need(sum(r['axiom_summary'].values()) == 32 and r['axiom_summary']['none'] == sum(not x['axioms'] for x in rows) and r['axiom_summary']['propext'] == sum(x['axioms'] == ['propext'] for x in rows), 'Lean: axiom summary')
        for f, h in r['source_sha256'].items(): need(sha((ROOT/'lean'/f).read_bytes()) == h, 'Lean: source differs from the source that was built: ' + f)


def resolve(x, ptr):
    for k in ptr.split('/')[1:]:
        k = k.replace('~1', '/').replace('~0', '~'); x = x[int(k)] if isinstance(x, list) else x[k]
    return x


def check_headline(entries, tex, files):
    need(len({e['id'] for e in entries}) == len(entries), 'headline: repeated id'); flat = re.sub(r'\s+', ' ', tex)
    for e in entries:
        v, q, rel = resolve(files(e['file']), e['pointer']), e['quote'], e['relation']; need(v == e['value'] and type(v) is type(e['value']), 'headline: value differs from file: ' + e['id'])
        need(e['tex'] in flat, 'headline: passage not in main.tex: ' + e['id'])
        if rel == 'prefix': ok = len(q) == 16 and v.startswith(q) and q in e['tex']
        elif isinstance(v, bool): ok = rel == '=' and v is q
        elif rel == '=': ok = Q(str(v)) == Q(q)
        else:
            a, b = D(v), D(q); unit = D(1).scaleb(b.as_tuple().exponent); ok = rel in ('<=', '>=') and 0 <= (b - a if rel == '<=' else a - b) < unit
        need(ok, 'headline: quoted number is not a safe rounding: ' + e['id'])
        if not isinstance(v, bool) and rel != 'prefix' and re.search(r'\.\d', q):
            m = re.fullmatch(r'([\d.]+)e(-\d+)', q); need((m[1] + '\\times10^{' + m[2] + '}' if m else q) in e['tex'], 'headline: number not in its passage: ' + e['id'])


def check_coverage(entries, tex):
    """every decimal number in the body of the paper occurs in a pinned passage (versions, DOIs and layout excluded)"""
    body = re.split(r'\\begin\{abstract\}', tex, maxsplit=1)[1].split('\\end{document}')[0]
    body = re.sub(r'(?<!\\)%.*', '', body)
    body = re.sub(r'\\(?:doi|cite|url|input|label|ref|eqref)\{[^}]*\}|\\code\{10\.[^}]*\}|\\begin\{(?:tabularx?|itemize|description|enumerate)\}.*|P\{[^}]*\}|\[leftmargin[^\]]*\]|Lean~4\.37\.0|Apache-2\.0', '', body)
    pinned = set(re.findall(r'\d+\.\d+', ' '.join(e['tex'] for e in entries))) | {'2.1'}  # 2.1 is a constant of the program
    left = sorted(set(re.findall(r'\d+\.\d+', body)) - pinned); need(not left, 'coverage: numbers without a pin: %s' % left)
    return len(set(re.findall(r'\d+\.\d+', body)))


def check_receipts(rec, files):
    runs = rec['runs']; need(sorted((r['computation'], r['isa']) for r in runs) == sorted((c, i) for c in RECORDED for i in ('x86_64', 'aarch64')), 'receipts: run list')
    for r in runs:
        b = files(r['result_file']); d = json.loads(b); need(sha(b) == r['result_sha256'], 'receipts: result hash: ' + r['result_file'])
        need(r['recorded_digest'] == RECORDED[r['computation']] and r['verdict'] == d['verdict'] == 'PASS' and r['isa'] == d['isa'], 'receipts: digest, verdict or architecture')
        need(r['release_digest'] == d['audit_digest' if r['computation'] == 'lean_formalization' else 'cross_isa_digest'], 'receipts: release digest')
    rel = {r['computation']: r['release_digest'] for r in runs}; need(len(rec['release_reruns']) == 2 and all(r['release_digest'] == rel[r['computation']] and r['verdict'] == 'PASS' for r in rec['release_reruns']), 'receipts: rerun of the released programs')


def check_pins():
    src = read('src/ladder_instability.py'); pins = dict(re.findall(r'"([\w.]+)": "([0-9a-f]{64})"', src)); need(len(pins) == 5, 'sources: pin table')
    for f, h in pins.items(): need(sha((ROOT/'src'/f).read_bytes()) == h, 'sources: pin mismatch: ' + f)
    for f in (ROOT/'src').glob('*.py'): compile(f.read_text(encoding='utf-8'), f.name, 'exec')


def check_references(tex, bib):
    cited = {k.strip() for c in re.findall(r'\\cite\{([^}]*)\}', tex) for k in c.split(',')}; keys = re.findall(r'^@\w+\{([^,]+),', bib, re.M)
    need(len(keys) == len(set(keys)) and cited == set(keys), 'references: cited and listed keys differ: %s' % sorted(cited ^ set(keys))); return len(keys)


# ---------- controls ----------
def rejects(fn, want):
    try: fn()
    except Failure as e: return want in str(e)
    return False


def main():
    files = tree(); n = check_sums(read('SHA256SUMS'), files); print('PASS  %d files match SHA256SUMS' % n)
    z = load('.zenodo.json'); check_metadata(z, read('CITATION.cff'), read('README.md')); print('PASS  metadata')
    rec = load('repro/receipts/dual_isa_receipts.json'); check_receipts(rec, lambda f: (ROOT/f).read_bytes()); print('PASS  %d recorded runs, two architectures' % len(rec['runs']))
    rel = {r['computation']: r['release_digest'] for r in rec['runs']}; res = {}; orbits = {}
    for c, f in PARTS.items():
        res[c] = (load('data/results/' + f), load('repro/receipts/results_aarch64/' + f)); check_instability(*res[c], rel[c]); orbits.update(res[c][0]['orbits'])
    need(set(orbits) == set(ORBITS), 'instability: orbit list'); check_traces(orbits)
    nc = res['ladder_instability_part_a'][0]['negative_controls']; need(len(nc) == 14 and all(x['rejected'] is True for x in nc.values()), 'instability: recorded controls'); check_pins()
    print('PASS  instability of %d orbits: digests recomputed, every trace exceeds 6N, 14 recorded controls' % len(orbits))
    lean = [read('lean/KeplerBorromeanCert/%s.lean' % m) for m in ('Confocal', 'Stability')]; audit = read('lean/Audit.lean'); table = load('repro/receipts/lean_axiom_audit.json')
    builds = [load('data/results/kepler_borromean_lean.json'), load('repro/receipts/results_aarch64/kepler_borromean_lean.json')]
    check_lean(lean, audit, table, builds); need(load('lean/lake-manifest.json')['packages'] == [] and read('lean/lean-toolchain').strip() == 'leanprover/lean4:v4.37.0', 'Lean: toolchain'); print('PASS  32 Lean theorems, no sorry, no added axioms, both audit digests recomputed')
    need(module('src/derived_values.py').derive() == load('data/results/derived_values.json'), 'derived values differ'); print('PASS  derived values recomputed')
    cc = module('src/confocal_check.py'); k = load('data/results/confocal_check.json'); need(cc.run(k['triples'], k['seed']) == k and k['common_focus']['cyclic'] == k['common_focus']['order_violations'] == 0 < k['common_centre']['cyclic'], 'confocal test'); print('PASS  exact test on %d triples recomputed' % k['triples'])
    tex = read('paper/main.tex'); H = load('data/results/headline_values.json')['entries']; cache = {}; get = lambda f: cache.setdefault(f, load(f))
    check_headline(H, tex, get); m = check_coverage(H, tex); print('PASS  %d pinned values; all %d decimal numbers of the paper are pinned' % (len(H), m))
    print('PASS  %d references, all cited' % check_references(tex, read('paper/references.bib')))

    def mut(x, f): y = copy.deepcopy(x); f(y); return y
    a86, aarm = res['ladder_instability_part_a']; ra = rel['ladder_instability_part_a']; T6 = lambda o: o['BorrOrtho6b']['traces'][1]
    one = next(iter(files))
    controls = [
        ('one flipped byte in a file', lambda: check_sums(read('SHA256SUMS'), {**files, one: files[one] + b' '}), 'hash mismatch'),
        ('an unlisted extra file', lambda: check_sums(read('SHA256SUMS'), {**files, 'extra.txt': b''}), 'file list differs'),
        ('one digit changed in a certified trace', lambda: check_instability(mut(a86, lambda r: T6(r['orbits']).update(trace_lo='114.053761')), aarm, ra), 'digest does not match'),
        ('trace enclosure below 6N, margin adjusted', lambda: check_traces(mut(orbits, lambda o: (T6(o).update(trace_lo='35.0'), o['BorrOrtho6b'].update(margin_lower='-1.0')))), 'does not exceed 6N'),
        ('margin overstated', lambda: check_traces(mut(orbits, lambda o: o['BorrOrtho6b'].update(margin_lower='80.0'))), 'margin'),
        ('a Lean proof replaced by sorry', lambda: check_lean([lean[0].replace('exact Int.lt_of_mul_lt_mul_left h3 (Int.le_of_lt hD)', 'sorry', 1), lean[1]], audit, table, builds), 'forbidden word sorry'),
        ('an added axiom behind a nested comment', lambda: check_lean([lean[0] + '\n/- a /- b -/ c -/ axiom cheat : False\n', lean[1]], audit, table, builds), 'forbidden word axiom'),
        ('one Lean theorem removed', lambda: check_lean([lean[0].replace('theorem linked_pair_exists', 'example', 1), lean[1]], audit, table, builds), 'expected 32'),
        ('sorryAx in the axiom table', lambda: check_lean(lean, audit, mut(table, lambda t: t['theorems'][3]['axioms'].append('sorryAx')), builds), 'outside the standard three'),
        ('an axiom omitted from the axiom table', lambda: check_lean(lean, audit, mut(table, lambda t: t['theorems'][3].update(axioms=[])), builds), 'audit digest'),
        ('a pinned value altered', lambda: check_headline(mut(H, lambda h: h[3].update(value='115.0')), tex, get), 'differs from file'),
        ('a bound rounded in the unsafe direction', lambda: check_headline(mut(H, lambda h: next(e for e in h if e['id'] == 'n6.flow_error').update(quote='5.89e-4')), tex, get), 'not a safe rounding'),
        ('a number changed in the paper', lambda: check_headline(H, tex.replace('436.260676', '436.260677'), get), 'not in main.tex'),
        ('an unpinned number added to the paper', lambda: check_coverage(H, tex.replace('\\section{Two confocal', '7.77 \\section{Two confocal', 1)), 'without a pin'),
        ('a receipt with a foreign digest', lambda: check_receipts(mut(rec, lambda r: r['runs'][2].update(recorded_digest='0'*64)), lambda f: (ROOT/f).read_bytes()), 'digest, verdict'),
        ('one architecture missing', lambda: check_receipts(mut(rec, lambda r: r['runs'].pop()), lambda f: (ROOT/f).read_bytes()), 'run list'),
        ('wrong version in the metadata', lambda: check_metadata({**z, 'version': '1.0.1'}, read('CITATION.cff'), read('README.md')), 'version'),
    ]
    for name, fn, want in controls: need(rejects(fn, want), 'control not rejected for the expected reason: ' + name)
    print('PASS  %d negative controls rejected' % len(controls)); print('ALL CHECKS PASSED')


if __name__ == '__main__':
    try: main()
    except (Failure, OSError, KeyError, ValueError, IndexError, TypeError) as e: print('FAIL  %s: %s' % (type(e).__name__, e), file=sys.stderr); sys.exit(1)
