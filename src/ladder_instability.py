#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Ladder instability certificate.

For each published equal-mass Borromean orbit (3 rings of k bodies, period 2 pi) this program
 1. re-runs the pinned existence proof, which puts the orbit within e0 of an explicit Fourier centre;
 2. encloses the linear flow over T/k, followed by the relabelling body j -> j+1 (matrix M1, M = M1^k);
 3. encloses tr(M1^j) for j = 1..k and tests |tr(M1^j)| > 6N.
If all multipliers of M lie on the unit circle, so do those of M1, and |tr(M1^j)| <= 6N for every j.
A strict violation proves a multiplier off the unit circle: spectral instability.
Pure Python standard library plus the C++ engine in this package (256-bit integers, 192 fraction bits)."""
import sys, os, json, math, time, hashlib, platform, subprocess, importlib.util, shutil, signal
from fractions import Fraction
A = dict(x.split("=", 1) for x in sys.argv[1:] if "=" in x)
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
INP = A.get("inputs", "inputs")
MODFILE = {"n15_n30": "orbit_existence_n15_n30.py", "n6_n12": "orbit_existence_n6_n12.py"}
PINS = {"orbit_existence_n15_n30.py": "51744e29f727a799dce040c70278b8921833d34e735a01c48547393b255392c0",
        "borromean_seeds.json": "16d769be0ba2fea25aa46ca5baadc8892a7d265f07ed3d3d8cc981e77e9b7cfc",
        "orbit_existence_n6_n12.py": "774b4f240dc5e9ecdf06e0e29c29d2fc7c827905af5a791afce2e4dd4b469717", "borromean_seeds_n6_n12.json": "a696f1c50334674f8659ec6fe020ead5209ec61da88c153eb7589c4b24ed8279",
        "engine.cpp": "258ab6e17d7ba6b917672d004642339eaf0865fc2a96593ece7f3a29864855b5"}
LADDER = [("BorrOrtho6b", "n6_n12"), ("BorrOrtho12_zero", "n6_n12")] + [("BorrOrtho%d_phi_zero" % n, "n15_n30") for n in (15, 18, 21, 24, 27, 30)]
P = 192; S = 1 << P


class Reject(Exception):
    pass


def need(c, msg):
    if not c:
        raise Reject(msg)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def pin(name, override=None):
    path = override or os.path.join(INP, name)
    need(sha(path) == PINS[name], "pin mismatch: " + name)
    return path


def build_engine():
    src = pin("engine.cpp"); need(subprocess.run(["g++", "-O2", "-ffp-contract=off", "-o", "engine", src]).returncode == 0, "engine build")


# ---------- upward-rounded nonnegative scalars (float64 with a relative guard per operation) ----------
G = 1.0 + 2.0 ** -40


def up(x):
    need(x == x and 0 <= x < 1e280, "scalar bound out of range")
    return x * G + 1e-290


def fsum_up(xs):
    s = 0.0
    for x in xs:
        s = up(s + x)
    return s


def exp_up(x):
    return up(math.exp(up(x)) * (1 + 1e-12))


def ball_up(b):
    """upper bound of |b| as float"""
    return up(float(Fraction(abs(b[0]) + b[1], S)))


def ball_lo(b):
    v = float(Fraction(abs(b[0]) - b[1], S)) * (1 - 2.0 ** -40)
    return v


# ---------- existence module ----------
_mods = {}


def module(tag):
    if tag not in _mods:
        path = pin(MODFILE[tag])
        sp = importlib.util.spec_from_file_location("cert_" + tag, path)
        m = importlib.util.module_from_spec(sp)
        h = signal.getsignal(signal.SIGTERM)
        sp.loader.exec_module(m)
        signal.signal(signal.SIGTERM, h)
        _mods[tag] = m
    return _mods[tag]


_fft = {}


def existence(name, tag, damage=0):
    """centre polynomial, symmetry spec and sup-norm radius of the certified orbit"""
    m = module(tag)
    seeds = json.load(open(pin("borromean_seeds.json" if tag == "n15_n30" else "borromean_seeds_n6_n12.json")))
    spec = m.make_orbit_spec(name)
    a, _, vq = m.polish_seed_to_exact_center(seeds[name], spec)
    if damage:
        k0 = sorted(a, key=str)[0]
        a[k0] = (a[k0][0] + int(damage * S), 0)
    key = (tag, spec["M_grid"])
    if key not in _fft:
        _fft[key] = m.RigorousFFT(spec["M_grid"])
    try:
        tube, rep = m.verify_equivariant_orbit(_fft[key], spec, a)
    except ArithmeticError as e:
        raise Reject("existence proof: %s" % e)
    ratio = float(rep["self_map_ratio_upper"]); rho = float(spec["rho_str"])
    need(0 < ratio < 1, "no contraction"); e1 = ball_up(tube[1])
    # the map sends the rho-ball into the (ratio*rho)-ball, so its fixed point lies there; sup norm <= 2.1 X-norm
    e0 = up(up(up(2.1 * ratio) * (1 + 1e-6)) * rho)
    bodies = [(tuple(tuple(r) for r in ((1, 0, 0), (0, 1, 0), (0, 0, 1))), Fraction(0))]
    for Q, tn, td in spec["shifts"]:
        q = tuple(tuple(int(Q[r][c][0] >> P) for c in range(3)) for r in range(3))
        need(all(Q[r][c] == (q[r][c] * S, 0) for r in range(3) for c in range(3)), "symmetry matrix is not integral")
        need(all(sorted(map(abs, r)) == [0, 0, 1] for r in q) and all(sorted(map(abs, c)) == [0, 0, 1] for c in zip(*q)), "symmetry matrix is not a signed permutation")
        bodies.append((q, Fraction(tn, td) % 1))
    cyc = ((0, 0, 1), (1, 0, 0), (0, 1, 0)); cyc2 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    need({b[0] for b in bodies} == {bodies[0][0], cyc, cyc2}, "rings are not permuted by the cyclic map")
    return m, a, bodies, spec["n_per_track"], e0, dict(velocity_radius_upper="%.6e" % (e1 * (1 + 1e-5)), self_map_ratio=rep["self_map_ratio_upper"], center=hashlib.sha256(json.dumps(vq).encode()).hexdigest()[:16])


# ---------- monodromy ----------
def coefs(a):
    out = {}
    for (c, kind, h), v in a.items():
        out.setdefault(h, [[(0, 0), (0, 0)] for _ in range(3)])[c][0 if kind == "c" else 1] = v
    return out


def body_jets(m, co, t, order, H):
    """normalised Taylor coefficients q^(n)(t) H^n / n!, n = 0..order, for the generating curve"""
    out = [[(0, 0)] * (order + 1) for _ in range(3)]
    for h, v in co.items():
        s, c = m.b_sin_cos(m.b_mul_int(t, h)) if h else ((0, 0), (S, 0))
        cyc = [(c, s), (m.b_neg(s), c), (m.b_neg(c), m.b_neg(s)), (s, m.b_neg(c))]  # derivatives of (cos, sin)
        f = (S, 0); hH = m.b_mul_int(H, h)
        for n in range(order + 1):
            if n:
                f = m.b_div_int(m.b_mul(f, hH), n)
            dc, ds = cyc[n % 4]
            for x in range(3):
                if v[x][0][0] or v[x][1][0] or v[x][0][1] or v[x][1][1]:
                    y = m.b_add(m.b_mul(v[x][0], dc), m.b_mul(v[x][1], ds))
                    out[x][n] = m.b_add(out[x][n], m.b_mul(y, f))
    return out


def hexs(x):
    return ("-" if x < 0 else "") + "%x" % abs(x)


RADII = (0.02, 0.03, 0.04, 0.05, 0.06, 0.07, 0.08, 0.1)


def trace_bounds(m, a, bodies, k, e0, steps_per_unit=80.0, order=20, engine="./engine", powers=None, mutate=None):
    N = len(bodies); d = 3 * N; co = coefs(a); TWO_PI = m.TWO_PI
    steps = max(4, int(math.ceil(2 * math.pi / k * steps_per_unit)))
    H = m.b_div_int(TWO_PI, k * steps); h = up(float(Fraction(H[0] + H[1], S)))
    RS = [r for r in RADII if up(h / r) < 0.5]; need(RS, "step too long for the analyticity radius")
    index = {b: i for i, b in enumerate(bodies)}
    perm = []
    for Q, tau in bodies:
        key = (Q, (tau + Fraction(1, k)) % 1); need(key in index, "bodies are not permuted by the shift T/k"); perm.append(index[key])
    if mutate == "identity_relabel":
        perm = list(range(N))
    # sup of |q''| on the strip |Im t| <= R for one curve (a pair doubles it), for every radius R tried
    ACC = []
    for R in RS:
        a2 = [0.0] * 3
        for hh, v in co.items():
            for x in range(3):
                a2[x] = up(a2[x] + up(up(ball_up(v[x][0]) + ball_up(v[x][1])) * up(hh * hh * exp_up(hh * R))))
        ACC.append(up(math.sqrt(up(sum(z * z for z in a2)))))
    acc = ACC[0]  # smallest radius; valid on the real axis
    H2 = m.b_mul(H, H)
    if mutate == "repulsive":
        H2 = m.b_neg(H2)
    JR = 2.0 ** -150
    need(H2[1] < 1 << 40, "H^2 radius")
    lines = ["%d %d %d %d %.17g" % (N, order, steps, powers or k, JR), " ".join(map(str, perm)), hexs(H2[0])]
    alphas = [0.0] * len(RS); alr = 0.0; dA = 0.0; dmin = 9e9; cache = {}
    for st in range(steps):
        t = m.b_mul_int(H, st); jets = []
        for Q, tau in bodies:
            if tau not in cache or cache[tau][0] != st:
                cache[tau] = (st, body_jets(m, co, m.b_add(t, m.b_div_int(m.b_mul_int(TWO_PI, tau.numerator), tau.denominator)), order, H))
            g = cache[tau][1]
            jets.append([[m.b_mul_int(g[[i for i in range(3) if Q[r][i]][0]][n], sum(Q[r])) for n in range(order + 1)] for r in range(3)])
        for b in jets:
            for c in b:
                for x in c:
                    need(x[1] < 1 << 41, "jet radius")
                    lines.append(hexs(x[0]))
        rows = [[0.0] * N for _ in RS]; rowd = [0.0] * N; rowr = [0.0] * N
        for i in range(N):
            for j in range(i + 1, N):
                D = [m.b_sub(jets[j][c][0], jets[i][c][0]) for c in range(3)]
                s0 = m.b_add(m.b_add(m.b_mul(D[0], D[0]), m.b_mul(D[1], D[1])), m.b_mul(D[2], D[2]))
                need(ball_lo(s0) > 1e-6, "pair %d,%d is not separated" % (i, j))
                inv = m.b_div((S, 0), s0); rt = m.b_sqrt(inv); u0 = m.b_mul(inv, rt); v0 = m.b_mul(inv, u0)
                need(max(inv[1], u0[1], v0[1]) < 1 << 41, "reciprocal radius")
                lines += [hexs(inv[0]), hexs(u0[0]), hexs(v0[0])]
                r0 = math.sqrt(ball_lo(s0)) * (1 - 2.0 ** -40); r0_hi = up(math.sqrt(ball_up(s0)))
                vel = up(math.sqrt(up(sum(ball_up(m.b_sub(jets[j][c][1], jets[i][c][1])) ** 2 for c in range(3)))) / (h * (1 - 1e-9)))
                for c, R in enumerate(RS):
                    dl = up(up(up(vel * R) + up(ACC[c] * R * R)) + 2 * e0)  # half R^2 times 2 acc
                    low = (r0 * r0 - up(up(2 * r0 * dl) + dl * dl)) * (1 - 2.0 ** -40) if dl < r0 else 0.0
                    if low <= 0:
                        rows[c][i] = math.inf  # this radius cannot be used
                        continue
                    hi = up(r0_hi + dl); g = up(up(1.0 / (low * math.sqrt(low))) * up(1 + up(3 * hi * hi / low)))
                    for z in (i, j):
                        rows[c][z] = up(rows[c][z] + 2 * g) if rows[c][z] < math.inf else math.inf
                dr = up(up(vel * h) + up(acc * h * h)); rl = (r0 - dr - 2 * e0) * (1 - 2.0 ** -40); need(rl > 0, "pair collision"); dmin = min(dmin, rl)
                dg = up(up(12 * e0) / (rl ** 4 * (1 - 1e-12)))      # |D^3(1/r)| <= 6/r^4, displacement error 2 e0
                for z in (i, j):
                    rowr[z] = up(rowr[z] + 4 / rl ** 3); rowd[z] = up(rowd[z] + 2 * dg)
        alphas = [max(x, max(y)) for x, y in zip(alphas, rows)]; alr = max(alr, max(rowr)); dA = max(dA, max(rowd))
    w = up(math.sqrt(alr / 2))  # any positive weight is allowed; this one is near the real tidal rate
    need(all(v >= 0 for v in (w, dA)), "bounds")
    r = subprocess.run([engine], input="\n".join(lines) + "\n", capture_output=True, text=True)
    need(r.returncode == 0 and r.stdout.rstrip().endswith("DONE"), "engine: " + (r.stdout[-200:] + r.stderr[-200:]))
    Hw = up(h * w); Hwl = Hw * (1 - 1e-6)
    def znorm(v):
        """operator norm bound sqrt(max row sum * max column sum) in coordinates (y, velocity / w)"""
        r, c = v[:4], v[4:]
        f = (1.0, Hw, 1.0 / Hwl, 1.0)           # scaling of the blocks yy, yu, uy, uu
        R_ = max(up(up(r[0]) + up(r[1] * f[1])), up(up(r[2] * f[2]) + up(r[3])))
        C_ = max(up(up(c[0]) + up(c[2] * f[2])), up(up(c[1] * f[1]) + up(c[3])))
        return up(math.sqrt(up(R_ * C_)))
    sc = up(max(Hw, 1.0 / Hwl))  # norm change of a rounding matrix under the weighting
    # Taylor tail for every usable radius; each value is a valid bound, the smallest is used
    best = None
    for R, al in zip(RS, alphas):
        if al == math.inf:
            continue
        gr = up(max(w, up(al / (w * (1 - 1e-12)))))  # |d/dt| in these coordinates on the complex disk
        if gr * R > 300:
            continue
        q = up(h / R); tr = up(up(up(2 * exp_up(up(gr * R))) * up(q ** order * (1 + 1e-9))) / (1 - q))
        if best is None or tr < best[0]:
            best = (tr, gr, R)
    need(best is not None, "no analyticity radius separates all pairs")
    trunc, grow, R = best
    # on the real axis alr bounds |A(t)| for every orbit in the tube, so one real step grows by at most exp(max(w, alr/w) h)
    eH = exp_up(up(up(max(w, up(alr / (w * (1 - 1e-12))))) * h)); pert = up(up(up(dA / (w * (1 - 1e-12))) * h) * eH)
    ulp = 2.0 ** -192; fro = up(math.sqrt(2.0) * d)
    # X(s) true flow, X~(s) computed. X~(s+1) = Psi_s X~(s) + d_s, so X - X~ = - sum X(s) X(i+1)^-1 d_i.
    # In (y, velocity/w) the flow is conformally symplectic with factor 1, hence |X^-1| = |X|.
    x = []; dl = []
    for ln in r.stdout.splitlines():
        f = ln.split()
        if f[0] == "STEP":
            v = list(map(float, f[2:])); ea, cm = v[8], v[9]
            need(cm < 2.0 ** 60, "coefficient range")
            rnd = up(up(8.0 * (order + 3) ** 4 * exp_up(up(2 * grow * h))) * fro * up(4 * ulp + up(d * (order + 1) * ea) * up(cm)) * sc)
            x.append(znorm(v[:8])); dl.append(up(up(up(trunc + pert) * x[-1]) + rnd))
    need(len(x) == steps, "engine steps")
    pw = [ln.split() for ln in r.stdout.splitlines() if ln.startswith("POW")]
    x.append(znorm(list(map(float, pw[0][3:]))))      # relabelling is an isometry
    true = [x[0]]; sig = 0.0; err = 0.0
    for s in range(steps):
        crude = up(eH * true[s])                       # |X(s+1)| <= |Psi_s| |X(s)|
        sig = up(sig + up(crude * dl[s])); err = up(crude * sig); true.append(min(crude, up(x[s + 1] + err)))
    pw = [ln.split() for ln in r.stdout.splitlines() if ln.startswith("POW")]
    fz = [0.0] + [znorm(list(map(float, f[3:]))) for f in pw]
    E = [0.0, err]
    dim = 2 * d
    for j in range(2, len(pw) + 1):  # M1true^j - M1^j = sum M1^i (dM) M1true^(j-1-i)
        s = 0.0
        for i in range(j):
            left = fz[i] if i else 1.0
            right = up(fz[j - 1 - i] + E[j - 1 - i]) if j - 1 - i else 1.0
            s = up(s + up(up(left * err) * right))
        rp = fsum_up([1.0] + [up(fz[i] + E[i]) for i in range(1, j - 1)])  # rounding of product p, carried by M1true^(j-p)
        E.append(up(s + up(up(dim * 4 * ulp * sc) * rp)))
    out = []
    for j, f in enumerate(pw, 1):
        x = f[2]; v = -int(x[1:], 16) if x[0] == "-" else int(x, 16)
        out.append((j, Fraction(v, S), up(dim * E[j])))
    return dict(N=N, k=k, dim=dim, steps=steps, order=order, radius=R, tail=trunc, w=w, dA=dA, dmin=dmin, err_M1=err, traces=out, z_norms=fz[1:])


def dec(x, up_, digits=6):
    s = 10 ** digits; n = x * s; v = math.floor(n)
    if up_ and v != n:
        v += 1
    return ("-" if v < 0 else "") + "%d.%0*d" % (abs(v) // s, digits, abs(v) % s)


def verdict(tb):
    """strictest certified violation of |tr(M1^j)| <= dim"""
    rows = []; best = None
    for j, v, e in tb["traces"]:
        lo, hi = v - Fraction(e), v + Fraction(e)
        mn = max(lo, -hi)
        rows.append(dict(j=j, trace_lo=dec(lo, False), trace_hi=dec(hi, True)))
        if best is None or mn - tb["dim"] > best[1]:
            best = (j, mn - tb["dim"])
    return dict(N=tb["N"], k=tb["k"], dim=tb["dim"], steps=tb["steps"], order=tb["order"], disk_radius="%.2f" % tb["radius"], taylor_tail_upper="%.3e" % (tb["tail"] * 1.001), w_upper="%.6e" % (tb["w"] * (1 + 1e-5)),
                pair_distance_lower="%.6e" % (tb["dmin"] * (1 - 1e-5)), flow_error_upper="%.6e" % (tb["err_M1"] * (1 + 1e-5)),
                traces=rows, best_power=best[0], margin_lower=dec(best[1], False), unstable_certified=best[1] > 0)


# ---------- exact calibrations ----------
def circle(m, num, den):
    """radius with r^3 = num/den or its square root form, as a ball on the unit-frequency circle"""
    lo, hi = 0, 2 * S
    while hi - lo > 1:
        c = (lo + hi) // 2
        if num(c) <= den(c):
            lo = c
        else:
            hi = c
    return (lo, 0), 2.0 ** -190


def calibration(kind, **kw):
    m = module("n15_n30"); I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    if kind == "kepler2":      # two unit masses on one circle, r^3 = 1/4; all multipliers 1, trace 12
        r, e = circle(m, lambda c: 4 * c ** 3, lambda c: S ** 3); k = 2
    else:                      # Lagrange triangle, r^3 = 1/sqrt 3; trace 14 + 4 cosh(sqrt 2 pi)
        r, e = circle(m, lambda c: 3 * c ** 6, lambda c: S ** 6); k = 3
    a = {(0, "c", 1): r, (1, "s", 1): r}
    return trace_bounds(m, a, [(I, Fraction(j, k)) for j in range(k)], k, up(2 * e), **kw)


def lagrange_value(m):
    x = m.b_mul(m.b_sqrt((2 * S, 0)), m.b_div_int(m.TWO_PI, 2)); e = m.b_exp(x); i = m.b_div((S, 0), e)
    v = m.b_add((14 * S, 0), m.b_mul_int(m.b_add(e, i), 2))
    return Fraction(v[0] - v[1], S), Fraction(v[0] + v[1], S)


# ---------- link type: isotopy to the standard Borromean ellipses ----------
def curve_tables(m, a, n):
    """centre curve and velocity at n nodes as floats (each within 1e-12) and sup bounds V, W of |q'|, |q''|"""
    pos, vel = [], []
    for i in range(n):
        t = m.b_div_int(m.b_mul_int(m.TWO_PI, i), n)
        p = m.eval_poly_ball(a, t, 0); v = m.eval_poly_ball(a, t, 1)
        need(max(x[1] for x in p + v) < S >> 60, "node radius")
        pos.append([x[0] / S for x in p]); vel.append([x[0] / S for x in v])
    V = ball_up(m.b_norm(m.coord_bounds_a(a, 1))); W = ball_up(m.b_norm(m.coord_bounds_a(a, 2)))
    return pos, vel, V, W


def first_harmonic(a):
    c = coefs(a)[1]; f = lambda b: b[0] / S
    ax, bx, ay, by = f(c[0][0]), f(c[0][1]), f(c[1][0]), f(c[1][1])
    # x = A cos(t + u), y = B sin(t + v)
    return math.hypot(ax, bx), math.atan2(-bx, ax), math.hypot(ay, by), math.atan2(ay, by)


def isotopy(pos, vel, V, W, ell, e0, e1):
    """Straight-line homotopy of ring 1 to the ellipse (A cos(t+th), B sin(t+th), 0); rings 2, 3 follow by the
    cyclic map. (i) the polar angle in the xy-plane is monotone at every stage, so each ring stays embedded;
    (ii) rings 1 and 2 stay disjoint at every stage. With A != B the end link is the standard Borromean rings."""
    A_, B_, th = ell; n = len(pos); hs = math.pi / n; tol = 1e-9
    need(A_ > 0 and B_ > 0, "end ellipse axes"); need(n >= 64 and n & (n - 1) == 0, "node count must be a power of two")
    E = [(A_ * math.cos(2 * math.pi * i / n + th), B_ * math.sin(2 * math.pi * i / n + th), 0.0) for i in range(n)]
    F = [(-A_ * math.sin(2 * math.pi * i / n + th), B_ * math.cos(2 * math.pi * i / n + th), 0.0) for i in range(n)]
    Rm = max(math.dist(p, (0, 0, 0)) for p in pos) + hs * V + e0; M0 = max(A_, B_)
    cr = lambda p, q: p[0] * q[1] - p[1] * q[0]
    m0 = m1 = 9e9
    for i in range(n):
        m0 = min(m0, cr(pos[i], vel[i])); m1 = min(m1, cr(pos[i], F[i]) + cr(E[i], vel[i]))
    s0 = hs * (Rm * W) + e0 * V + e1 * Rm + tol
    s1 = hs * (V * M0 + Rm * M0 + M0 * V + M0 * W) + (e0 + e1) * M0 + tol
    c0, c1, c2 = m0 - s0, m1 - s1, A_ * B_
    need(m0 > 0, "ring angle is not monotone (node value %.3f): the ring is not certified embedded" % m0)
    need(c0 > 0, "ring angle: grid too coarse")
    need(c1 > -2 * math.sqrt(c0 * c2) * (1 - 1e-9), "ring angle: a homotopy stage may turn back")
    cyc = lambda p: (p[2], p[0], p[1])
    def seg(u, v):  # distance from 0 to the segment uv
        d = [v[i] - u[i] for i in range(3)]; q = sum(x * x for x in d)
        s = 0.0 if q == 0 else min(1.0, max(0.0, -sum(u[i] * d[i] for i in range(3)) / q))
        return math.sqrt(sum((u[i] + s * d[i]) ** 2 for i in range(3)))
    best = 9e9; size0 = n // 32; stack = [(i * size0, j * size0, size0) for i in range(32) for j in range(32)]; lip = max(V, M0); cells = 0
    while stack:
        i, j, z = stack.pop(); ci, cj = i + z // 2, j + z // 2; cells += 1  # z >= 2 is even: (ci, cj) is the centre
        u = [pos[ci][c] - cyc(pos[cj])[c] for c in range(3)]; v = [E[ci][c] - cyc(E[cj])[c] for c in range(3)]
        dist = seg(u, v); lo = dist - 2 * lip * (z * hs) - 2 * e0 - tol
        if lo > 0:
            best = min(best, lo); continue
        need(z > 2, "rings 1 and 2 are not certified disjoint during the homotopy (distance %.4f at a node)" % dist)
        g = z // 2; stack += [(i, j, g), (i + g, j, g), (i, j + g, g), (i + g, j + g, g)]
    return dict(ellipse=["%.3f" % A_, "%.3f" % B_], angle_margin="%.4f" % (c0 - 5e-5), cells=cells, homotopy_gap_lower="%.4f" % max(0, best - 5e-5),
                link="L6a4 (standard three ellipses, unequal axes)")


def ellipse_of(a):
    A_, u, B_, v = first_harmonic(a)
    d = (v - u + math.pi) % (2 * math.pi) - math.pi
    return round(A_, 3), round(B_, 3), u + d / 2


def knot_determinant(P):
    """|Alexander polynomial at -1| of a closed polygon from a generic projection (float crossings, exact determinant)"""
    n = len(P); w = (0.31, 0.22); Q = [(p[0] + w[0] * p[2], p[1] + w[1] * p[2], p[2]) for p in P]; X = []
    for i in range(n):
        a, b = Q[i], Q[(i + 1) % n]
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            c, d = Q[j], Q[(j + 1) % n]
            if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]):
                continue
            r = (b[0] - a[0], b[1] - a[1]); s = (d[0] - c[0], d[1] - c[1]); q = r[0] * s[1] - r[1] * s[0]
            if q == 0:
                continue
            x = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / q; y = ((c[0] - a[0]) * r[1] - (c[1] - a[1]) * r[0]) / q
            if 0 <= x < 1 and 0 <= y < 1:
                za = a[2] + x * (b[2] - a[2]); zc = c[2] + y * (d[2] - c[2])
                X.append((i + x, j + y) if za < zc else (j + y, i + x))  # (under, over)
    if len(X) < 2:
        return 1
    un = sorted(x[0] for x in X); c = len(X); arc = lambda t: sum(1 for z in un if z < t) % c
    M = []
    for u, o in X:
        r = [0] * c; k = un.index(u); r[k] += 1; r[(k + 1) % c] += 1; r[arc(o)] -= 2; M.append(r)
    M = [r[:-1] for r in M[:-1]]; z = len(M); sign = 1; prev = 1  # Bareiss
    for k in range(z - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, z) if M[i][k]), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k + 1, z):
            for j in range(k + 1, z):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return abs(M[-1][-1])


def tie_trefoil(pos, at=0.12, width=0.02):
    """replace a short arc of the ring by a small long-trefoil arc; linking numbers with the other rings do not change"""
    n = len(pos); i0 = int(at * n); w = int(width * n); p, q = pos[i0 - w], pos[i0 + w]
    c = [(p[k] + q[k]) / 2 for k in range(3)]; d = [q[k] - p[k] for k in range(3)]; L = math.sqrt(sum(x * x for x in d)); e = [x / L for x in d]
    f = [-e[1], e[0], 0.0]; g = math.hypot(f[0], f[1]); f = [x / g for x in f]; b = [e[1] * f[2] - e[2] * f[1], e[2] * f[0] - e[0] * f[2], e[0] * f[1] - e[1] * f[0]]
    out = [list(x) for x in pos]; U_ = 2.4; xe, ye, ze = U_ ** 3 - 3 * U_, U_ ** 4 - 4 * U_ ** 2, U_ ** 5 - 10 * U_; size = L / (2 * xe)
    for s in range(-w, w + 1):   # Shastri's long trefoil (u^3-3u, u^4-4u^2, u^5-10u), sheared so that its ends meet the arc
        u = U_ * s / w; x, y, z = u ** 3 - 3 * u, u ** 4 - 4 * u * u - ye, u ** 5 - 10 * u; z = (z - ze / xe * x) / 4
        out[i0 + s] = [c[k] + size * (x * e[k] + y * f[k] + z * b[k]) for k in range(3)]
    return out


# ---------- controls ----------
def expect(fn, want):
    try:
        fn()
    except Reject as e:
        return want in str(e), str(e)
    return False, "NOT REJECTED"


def controls():
    out = {}
    def tampered(name, run):
        """run the real step on an input folder in which one bit of one file is flipped"""
        global INP
        keep = INP; d = "tampered_inputs"; shutil.rmtree(d, ignore_errors=True); os.mkdir(d)
        for f in PINS:
            shutil.copyfile(os.path.join(keep, f), os.path.join(d, f))
        b = bytearray(open(os.path.join(d, name), "rb").read()); b[len(b) // 2] ^= 1; open(os.path.join(d, name), "wb").write(b)
        INP = d
        try:
            run()
        finally:
            INP = keep; shutil.rmtree(d)
    def rec(i, what, res):
        out["NC%02d %s" % (i, what)] = dict(rejected=res[0], reason=res[1]); print("NC%02d" % i, res, flush=True)
    m, a, bodies, k, e0, _ = existence("BorrOrtho6b", "n6_n12")
    lo, hi = lagrange_value(module("n15_n30"))
    def claim(tb):
        v = verdict(tb); need(v["unstable_certified"], "instability not certified: margin %s" % v["margin_lower"])
    def calib(**kw):
        j, v, e = calibration("lagrange3", **kw)["traces"][-1]; need(v - Fraction(e) <= hi and lo <= v + Fraction(e), "trace enclosure misses the exact value 14+4cosh(sqrt2 pi)")
    rec(1, "one flipped bit in the seed file", expect(lambda: tampered("borromean_seeds_n6_n12.json", lambda: existence("BorrOrtho6b", "n6_n12")), "pin mismatch"))
    rec(2, "one flipped bit in the engine source", expect(lambda: tampered("engine.cpp", build_engine), "pin mismatch"))
    rec(3, "centre coefficient moved by 1e-3", expect(lambda: existence("BorrOrtho6b", "n6_n12", damage=1e-3), "existence proof"))
    rec(4, "repulsive force in the variational equation", expect(lambda: calib(mutate="repulsive"), "misses the exact value"))
    rec(5, "relabelling left out", expect(lambda: calib(mutate="identity_relabel"), "misses the exact value"))
    rec(6, "instability claimed for the circular two-body orbit", expect(lambda: claim(calibration("kepler2")), "instability not certified"))
    rec(7, "Taylor order 3", expect(lambda: claim(trace_bounds(m, a, bodies, k, e0, order=3)), "instability not certified"))
    rec(8, "step longer than half the analyticity radius", expect(lambda: trace_bounds(m, a, bodies, k, e0, steps_per_unit=15.0), "step too long"))
    rec(9, "orbit radius inflated to 1e-3", expect(lambda: claim(trace_bounds(m, a, bodies, k, 1e-3)), "instability not certified"))
    rec(10, "three bodies per ring assumed for N=6", expect(lambda: trace_bounds(m, a, bodies, 3, e0), "not permuted"))
    dup = bodies[:k] + bodies[:k] + bodies[2 * k:]
    rec(11, "ring 2 placed on ring 1, so bodies coincide", expect(lambda: trace_bounds(m, a, dup, k, e0), "is not separated"))
    m, a, bodies, k, e0, _ = existence("BorrOrtho18_phi_zero", "n15_n30")
    pos, vel, V, W = curve_tables(m, a, 2048); ell = ellipse_of(a)
    kn = tie_trefoil(pos); kv = [[(kn[(i + 1) % 2048][c] - kn[i - 1][c]) * 2048 / (4 * math.pi) for c in range(3)] for i in range(2048)]
    dets = [knot_determinant(q) for q in (pos, kn)]
    r = expect(lambda: isotopy(kn, kv, V, W, ell, e0, 0.0), "not monotone")
    rec(12, "local trefoil tied in ring 1 (determinants genuine/tied %d/%d)" % tuple(dets), (r[0] and dets == [1, 3], r[1]))
    rec(13, "round end circles", expect(lambda: isotopy(pos, vel, V, W, (ell[0], ell[0], ell[2]), e0, 1e-3), "not certified disjoint"))
    rec(14, "ellipse axes swapped", expect(lambda: isotopy(pos, vel, V, W, (ell[1], ell[0], ell[2]), e0, 1e-3), "not certified disjoint"))
    return out


def main():
    mode = A.get("mode", "ladder"); res = dict(schema="ladder-instability/2", mode=mode); ok = True
    need(sha(os.path.abspath(__file__)) == A.get("sha256_expect", sha(os.path.abspath(__file__))), "script pin")
    need(platform.machine() == A.get("isa_expect", platform.machine()), "isa")
    build_engine()
    names = A.get("names", "").split(",") if A.get("names") else [n for n, _ in LADDER]
    kp = calibration("kepler2")["traces"][-1]; lg = calibration("lagrange3"); lt = lg["traces"][-1]; lo, hi = lagrange_value(module("n15_n30"))
    need(abs(kp[1] - 12) <= Fraction(kp[2]) and kp[2] < 1e-5, "Kepler calibration"); need(lt[1] - Fraction(lt[2]) <= hi and lo <= lt[1] + Fraction(lt[2]) and lt[2] < 1e-5, "Lagrange calibration")
    res["calibration"] = dict(kepler2=dict(exact="12", error_upper="%.3e" % kp[2]), lagrange3=dict(exact="14+4cosh(sqrt2 pi)", value=dec(lt[1], False), error_upper="%.3e" % lt[2], unstable_certified=verdict(lg)["unstable_certified"]))
    print(json.dumps(res["calibration"]), flush=True)
    res["orbits"] = {}
    for n, tag in LADDER:
        if n not in names:
            continue
        t = time.time(); m, a, bodies, k, e0, info = existence(n, tag); t1 = time.time()
        v = verdict(trace_bounds(m, a, bodies, k, e0)); t2 = time.time()
        pos, vel, V, W = curve_tables(m, a, int(A.get("nodes", "4096"))); v["link"] = isotopy(pos, vel, V, W, ellipse_of(a), e0, float(info["velocity_radius_upper"]))
        v["existence"] = dict(info, sup_radius_upper="%.6e" % (e0 * (1 + 1e-5))); res["orbits"][n] = v; ok &= v["unstable_certified"]
        print(n, json.dumps(v), "seconds %.1f %.1f %.1f" % (t1 - t, t2 - t1, time.time() - t2), flush=True)
    if A.get("controls", "1") == "1":
        res["negative_controls"] = controls(); ok &= all(c["rejected"] for c in res["negative_controls"].values()); res["negative_controls_passed"] = sum(c["rejected"] for c in res["negative_controls"].values())
    res["scope"] = "Linear statement for the listed orbits only. No statement about other k, unequal masses, KAM twist or Lyapunov stability."
    dg = hashlib.sha256(json.dumps(res, sort_keys=True).encode()).hexdigest()
    out = dict(res, status="COMPLETE", complete=True, verdict="PASS" if ok else "FAIL", cross_isa_digest=dg, isa=platform.machine(), elapsed_s=round(time.time() - T0, 1))
    json.dump(out, open(A.get("out", "result.json"), "w"), indent=1); print(out["verdict"], dg, out["elapsed_s"]); return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Reject as e:
        json.dump(dict(status="COMPLETE", complete=True, verdict="FAIL", reason=str(e), isa=platform.machine()), open(A.get("out", "result.json"), "w")); print("FAIL", e); sys.exit(1)
