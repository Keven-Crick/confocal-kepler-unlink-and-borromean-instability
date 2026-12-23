#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Values quoted in the paper that follow from the certified results by exact or 50-digit arithmetic."""
import json, pathlib, sys
from decimal import Decimal as D, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN, getcontext
from fractions import Fraction as Q
from math import comb
getcontext().prec = 60
ROOT = pathlib.Path(__file__).resolve().parents[1]
load = lambda n: json.loads((ROOT/'data/results'/n).read_text())


def pi():
    atan = lambda k: sum(D((-1)**i) / (D(2*i+1) * D(k)**(2*i+1)) for i in range(90))
    return 4 * (4*atan(5) - atan(239))


def zeta3():
    return D(5)/2 * sum(D((-1)**(n-1)) / (D(n)**3 * comb(2*n, n)) for n in range(1, 95))


def quant(x, digits, mode): return str(x.quantize(D(1).scaleb(-digits), rounding=mode))
def floor(x, digits): return quant(D(x.numerator)/D(x.denominator) if isinstance(x, Q) else x, digits, ROUND_FLOOR)


def derive():
    comp = load('companion_track_separation.json')['orbits']; orbits = {}
    for f in ('ladder_instability_part_a_n6_n12.json', 'ladder_instability_part_b_n15_n18.json'):
        for name, o in load(f)['orbits'].items():
            t = o['traces'][o['best_power']-1]; lo = Q(t['trace_lo']); N = o['N']; c = comp[name]
            assert t['j'] == o['k'] and c['center_coeffs_sha256'] == o['existence']['center'] and lo - 6*N == Q(o['margin_lower']) > 0
            orbits[name] = dict(N=N, k=o['k'], trace_limit=6*N, trace_lower=t['trace_lo'], trace_upper=t['trace_hi'], excess_lower=o['margin_lower'],
                                multiplier_modulus_lower=floor(lo/(6*N), 3), track_separation_lower=c['min_track_dist_lower'],
                                distance_to_confocal_lower=floor(Q(c['min_track_dist_lower'])/2, 4))
    p, z, s = pi(), zeta3(), D(10).sqrt(); edge = 13 + 4*s; cm = 7*z/(16*p**3)*edge
    r = lambda pl, e: {'at_0': str(Q(pl)/(1+Q(e))), 'at_pi': str(Q(pl)/(1-Q(e)))}
    return dict(schema='derived-values/1', orbits=orbits,
                ring=dict(zeta3=quant(z, 10, ROUND_HALF_EVEN), stability_edge=quant(edge, 4, ROUND_HALF_EVEN), maxwell_constant=quant(cm, 8, ROUND_HALF_EVEN), inverse_constant=quant(1/cm, 5, ROUND_HALF_EVEN)),
                sobolev_constant=quant((1+p*p/3).sqrt(), 4, ROUND_CEILING),
                one_point_example=dict(E1=dict(p='1', e='0', **r('1', '0')), E2=dict(p='1.2', e='0.2', **r('1.2', '0.2')), E3=dict(p='1.5', e='0.5', **r('1.5', '0.5'))))


if __name__ == '__main__':
    r = derive(); (ROOT/'data/results/derived_values.json').write_text(json.dumps(r, indent=1)+'\n'); print(json.dumps(r, indent=1))
