#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact sanity check of the ordering lemma on pseudorandom ellipses (integers only, no rounding).

Focus model: each ellipse has the origin as focus, a plane normal n, an eccentricity vector e in that plane with
|e| < 1, and a semi-latus rectum p. On the common line of two planes, spanned by u, the ellipse meets the ray of u
at the point t u with t = p / (|u| + e.u). Comparing two such values needs only the sign of a sqrt(q) + b with
rational a, b, q, which is decided exactly.
Centre model (control): the same planes, but each ellipse has the origin as its centre.
For every triple that is pairwise disjoint and pairwise unlinked, the check records whether nesting is cyclic.
This is a test of the statement on examples. It is not a proof; the proof is in the paper."""
import json, random, sys
from fractions import Fraction as Q


def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return sum(x*y for x, y in zip(a, b))


def sign_root(a, q, b):
    """sign of a sqrt(q) + b, exactly (q >= 0)"""
    s = lambda x: (x > 0) - (x < 0)
    if a == 0 or q == 0: return s(b)
    if b == 0 or s(a) == s(b): return s(a)
    return s(a) * s(a*a*q - b*b)


def nearer_focus(E, F, u):
    """sign of r_F(u) - r_E(u) for ellipses with the origin as focus: compare p_E (|u| + e_F.u) with p_F (|u| + e_E.u)"""
    return sign_root(F['p'] - E['p'], dot(u, u), F['p']*dot(E['e'], u) - E['p']*dot(F['e'], u))


def nearer_centre(E, F, u):
    """the same for ellipses with the origin as centre, half-axes^2 A, B along orthogonal in-plane vectors a, b"""
    inv = lambda G: Q(dot(G['a'], u)**2, dot(G['a'], G['a'])*G['A']) + Q(dot(G['b'], u)**2, dot(G['b'], G['b'])*G['B'])
    d = inv(E) - inv(F)
    return (d > 0) - (d < 0)


def relation(E, F, near):
    """'<' E inside F, '>' F inside E, 'L' linked, 'X' not generic (common plane or common point)"""
    u = cross(E['n'], F['n'])
    if u == (0, 0, 0): return 'X'
    x, y = near(E, F, u), near(E, F, tuple(-c for c in u))
    if x == 0 or y == 0: return 'X'
    return 'L' if x != y else ('<' if x > 0 else '>')


def sample(rng):
    while True:
        n = tuple(rng.randint(-6, 6) for _ in range(3))
        if n != (0, 0, 0): break
    a = cross(n, (1, 0, 0) if n[1] or n[2] else (0, 1, 0)); b = cross(n, a)
    while True:
        c, d = Q(rng.randint(-9, 9), 10), Q(rng.randint(-9, 9), 10)
        e = tuple(c*x/max(map(abs, a)) + d*y/max(map(abs, b)) for x, y in zip(a, b))
        if dot(e, e) < 1: break
    return dict(n=n, a=a, b=b, e=e, p=Q(rng.randint(20, 60), 20), A=Q(rng.randint(5, 60), 20), B=Q(rng.randint(5, 60), 20))


def run(triples=20000, seed=53):
    rng = random.Random(seed); out = {}
    fam = [[sample(rng) for _ in range(3)] for _ in range(triples)]
    for name, near in (('common_focus', nearer_focus), ('common_centre', nearer_centre)):
        c = dict(pairwise_unlinked=0, cyclic=0, order_violations=0)
        for t in fam:
            r = [relation(t[i], t[j], near) for i, j in ((0, 1), (1, 2), (2, 0))]
            if not set(r) <= {'<', '>'}: continue
            c['pairwise_unlinked'] += 1; c['cyclic'] += len(set(r)) == 1
            if name == 'common_focus':
                c['order_violations'] += any((x == '<') != (t[i]['p'] < t[j]['p']) for x, (i, j) in zip(r, ((0, 1), (1, 2), (2, 0))))
        if name == 'common_centre': del c['order_violations']
        out[name] = c
    return dict(schema='confocal-check/1', triples=triples, seed=seed, **out)


if __name__ == '__main__':
    r = run(); json.dump(r, open(sys.argv[1], 'w'), indent=1) if len(sys.argv) > 1 else None; print(json.dumps(r, indent=1))
