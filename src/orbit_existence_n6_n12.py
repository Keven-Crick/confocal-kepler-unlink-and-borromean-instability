#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""
192-bit outward-rounded dyadic-ball certifier for equal-mass Newtonian links.

In this package the module supplies the existence proofs of the Borromean orbits
with N = 6 and N = 12 bodies (BorrOrtho6b and BorrOrtho12_zero). It is called by
ladder_instability.py through make_orbit_spec, polish_seed_to_exact_center,
verify_equivariant_orbit and the ball-arithmetic helpers. The remaining modes
belong to the companion release 10.5281/zenodo.25540154 and are not exercised here.

Method: Fourier contraction (radii polynomial with a Schur-complement tail bound)
in the symmetry class of each orbit; G = m = 1, period 2*pi, inertial frame.
Python standard library only; identical results on x86_64 and aarch64.
"""

from fractions import Fraction
import hashlib
import json
import math
import os
import platform
import signal
import sys
import time

# =============================================================================
# 0. Pinned Seed Archive SHA-256 (UNCONDITIONAL check)
# =============================================================================

PIN_SEED_SHA256 = "a696f1c50334674f8659ec6fe020ead5209ec61da88c153eb7589c4b24ed8279"

_STOP = False


def _handle_sigterm(signum, frame):
    global _STOP
    _STOP = True


signal.signal(signal.SIGTERM, _handle_sigterm)


def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def verify_pin_sha256(path, expected_sha):
    """Unconditional SHA-256 verification."""
    check(isinstance(expected_sha, str) and len(expected_sha) == 64, "invalid expected sha format")
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    actual = h.hexdigest()
    check(actual == expected_sha, f"sha256_mismatch:{actual}!={expected_sha}")
    return actual


# =============================================================================
# 1. 192-Bit Outward-Rounded Dyadic Ball Arithmetic (Pure Python int + isqrt)
# =============================================================================

P = 192
S = 1 << P
PG = P + 32
SG = 1 << PG


def b_int(n):
    return (int(n) << P, 0)


def b_rat(num, den):
    if den < 0:
        num, den = -num, -den
    check(den > 0, "zero denominator")
    q, rem = divmod(num << P, den)
    return (q, 0) if rem == 0 else (q, 1)


def b_str(s):
    f = Fraction(s.strip())
    return b_rat(f.numerator, f.denominator)


def b_float_exact(x):
    """Convert finite float64 to exact dyadic ball (zero error if exponent >= -P)."""
    m_f, e_f = math.frexp(x)
    man = int(m_f * (1 << 53))
    sh = (e_f - 53) + P
    if sh >= 0:
        return (man << sh, 0)
    return (man >> (-sh), 1)


def b_neg(a):
    return (-a[0], a[1])


def b_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def b_sub(a, b):
    return (a[0] - b[0], a[1] + b[1])


def b_add_rad(a, rad_int):
    check(rad_int >= 0, "negative radius")
    return (a[0], a[1] + rad_int)


def b_mul_int(a, k):
    return (a[0] * k, a[1] * abs(k))


def b_div_int(a, k):
    check(k > 0, "div_int non-positive")
    m, r = a
    return (m // k, (r + k - 1) // k + 1)


def b_mul(a, b):
    m1, r1 = a
    m2, r2 = b
    m = (m1 * m2) >> P
    r = ((abs(m1) * r2 + abs(m2) * r1 + r1 * r2) >> P) + 2
    return (m, r)


def b_mul_pos(a, b):
    """Exact outward-rounded endpoint product for strictly positive intervals (zero wrapping!)."""
    lo1, hi1 = a[0] - a[1], a[0] + a[1]
    lo2, hi2 = b[0] - b[1], b[0] + b[1]
    check(lo1 > 0 and lo2 > 0, "b_mul_pos requires strictly positive intervals")
    lo = (lo1 * lo2) >> P
    hi = ((hi1 * hi2) + S - 1) >> P
    mid = (lo + hi + 1) >> 1
    return (mid, mid - lo)


def b_sq(a):
    m, r = a
    am = abs(m)
    lo_val = 0 if am <= r else ((am - r) * (am - r)) >> P
    hi_s = (am + r) * (am + r)
    hi_val = (hi_s + S - 1) >> P
    mid = (lo_val + hi_val + 1) >> 1
    return (mid, mid - lo_val)


def b_div(a, b):
    m1, r1 = a
    m2, r2 = b
    am2 = abs(m2)
    lo2 = am2 - r2
    check(lo2 > 0, "division by interval containing zero")
    q = (m1 << P) // m2
    num = (r1 * am2 + abs(m1) * r2) << P
    den = lo2 * am2
    return (q, num // den + 2)


def b_abs(a):
    m, r = a
    if m - r >= 0:
        return (m, r)
    if m + r <= 0:
        return (-m, r)
    hi = abs(m) + r
    mid = (hi + 1) >> 1
    return (mid, mid)


def b_sqrt(a):
    m, r = a
    lo = m - r
    check(lo >= 0, "sqrt of negative interval")
    hi = m + r
    s_lo = math.isqrt(lo << P)
    hi_s = hi << P
    s_hi = math.isqrt(hi_s)
    if s_hi * s_hi < hi_s:
        s_hi += 1
    mid = (s_lo + s_hi) >> 1
    return (mid, s_hi - mid)


def b_lt(a, b):
    return a[0] + a[1] < b[0] - b[1]


def b_gt(a, b):
    return a[0] - a[1] > b[0] + b[1]


def b_le(a, b):
    return a[0] + a[1] <= b[0] - b[1]


def b_contains_zero(a):
    return a[0] - a[1] <= 0 <= a[0] + a[1]


def b_lo(a):
    return a[0] - a[1]


def b_hi(a):
    return a[0] + a[1]


def b_hull(a, b):
    lo = min(a[0] - a[1], b[0] - b[1])
    hi = max(a[0] + a[1], b[0] + b[1])
    mid = (lo + hi) >> 1
    return (mid, hi - mid)


def b_to_float(a):
    return float(a[0]) / float(S)


def b_to_sci_upper(a):
    hi = a[0] + a[1]
    if hi <= 0:
        return f"{float(hi) / float(S):.6e}"
    # Conservative upper bound in decimal scientific notation
    val = float(hi) / float(S)
    return f"{val * (1.0 + 1e-12):.6e}"


def b_to_sci_lower(a):
    lo = a[0] - a[1]
    if lo <= 0:
        return f"{float(lo) / float(S):.6e}"
    val = float(lo) / float(S)
    return f"{val * (1.0 - 1e-12):.6e}"


def b_to_dec_interval(a, digits=10):
    scale = 10 ** digits
    lo_d = ((a[0] - a[1]) * scale) // S
    hi_d = ((a[0] + a[1]) * scale + S - 1) // S
    def fmt(v):
        sgn = "-" if v < 0 else ""
        av = abs(v)
        return f"{sgn}{av // scale}.{av % scale:0{digits}d}"
    return [fmt(lo_d), fmt(hi_d)]


def _arctan_inv_scaled(b_val, prec):
    total = 0
    err = 0
    pow_b = b_val
    b2 = b_val * b_val
    k = 0
    one = 1 << prec
    while True:
        term = one // ((2 * k + 1) * pow_b)
        if term == 0:
            err += 1
            break
        total = total - term if (k & 1) else total + term
        err += 1
        pow_b *= b2
        k += 1
    return total, err


def _compute_pi_scaled(prec):
    a5, e5 = _arctan_inv_scaled(5, prec)
    a239, e239 = _arctan_inv_scaled(239, prec)
    return 16 * a5 - 4 * a239, 16 * e5 + 4 * e239


_PI_G_M, _PI_G_R = _compute_pi_scaled(PG)
PI = (_PI_G_M >> 32, (_PI_G_R >> 32) + 2)
TWO_PI = b_mul_int(PI, 2)
HALF_PI_G = (_PI_G_M >> 1, (_PI_G_R >> 1) + 1)
SQRT2 = b_sqrt(b_int(2))
INV_SQRT2 = b_div((S, 0), SQRT2)
SQRT3 = b_sqrt(b_int(3))


def _exp_point_ball(x_int):
    ax = abs(x_int)
    s = 0
    limit = S >> 2
    while ax > (limit << s):
        s += 1
    g_extra = 32
    p_work = P + s + g_extra
    u = x_int << g_extra
    s_work = 1 << p_work
    total = s_work
    term = s_work
    err = 0
    k = 1
    while True:
        term = (term * u) // (k * s_work)
        err += 1
        if term == 0:
            err += 4
            break
        total += term
        k += 1
        check(k <= 240, "exp Taylor did not converge")
    m, r = total, err
    for _ in range(s):
        mm = (m * m) >> p_work
        rr = ((2 * abs(m) * r + r * r) >> p_work) + 2
        m, r = mm, rr
    sh = s + g_extra
    return (m >> sh, ((r + (1 << sh) - 1) >> sh) + 2)


def b_exp(a):
    m, r = a
    if r == 0:
        return _exp_point_ball(m)
    return b_hull(_exp_point_ball(m - r), _exp_point_ball(m + r))


def _sin_cos_small_g(u_m, u_r):
    def mul_g(x, y):
        mm = (x[0] * y[0]) >> PG
        rr = ((abs(x[0]) * y[1] + abs(y[0]) * x[1] + x[1] * y[1]) >> PG) + 2
        return (mm, rr)
    def div_int_g(x, k):
        return (x[0] // k, (x[1] + k - 1) // k + 1)
    ub = (u_m, u_r)
    u2b = mul_g(ub, ub)
    cos_m, cos_r = SG, 0
    sin_m, sin_r = ub[0], ub[1]
    term_c = (SG, 0)
    term_s = ub
    # |u| <= 0.85 => 0.85^56 / 56! < 1e-79 << 2^-224
    for j in range(1, 29):
        term_c = div_int_g(mul_g(term_c, u2b), (2 * j - 1) * (2 * j))
        term_s = div_int_g(mul_g(term_s, u2b), (2 * j) * (2 * j + 1))
        if j & 1:
            cos_m -= term_c[0]
            sin_m -= term_s[0]
        else:
            cos_m += term_c[0]
            sin_m += term_s[0]
        cos_r += term_c[1]
        sin_r += term_s[1]
    return (sin_m, sin_r + 4), (cos_m, cos_r + 4)


def b_sin_cos(a):
    m, r = a
    m_g = m << 32
    ph_m, ph_r = HALF_PI_G
    q = (2 * m_g + ph_m) // (2 * ph_m) if m_g >= 0 else -((2 * (-m_g) + ph_m) // (2 * ph_m))
    u_m = m_g - q * ph_m
    u_r = abs(q) * ph_r
    check(abs(u_m) + u_r < (SG * 85) // 100, "trig range reduction")
    sg, cg = _sin_cos_small_g(u_m, u_r)
    quad = q & 3
    if quad == 0:
        sr, cr = sg, cg
    elif quad == 1:
        sr, cr = cg, (-sg[0], sg[1])
    elif quad == 2:
        sr, cr = (-sg[0], sg[1]), (-cg[0], cg[1])
    else:
        sr, cr = (-cg[0], cg[1]), sg
    s_out = (sr[0] >> 32, ((sr[1] + (1 << 32) - 1) >> 32) + 2 + r)
    c_out = (cr[0] >> 32, ((cr[1] + (1 << 32) - 1) >> 32) + 2 + r)
    return s_out, c_out


def b_norm(vec):
    acc = (0, 0)
    for x in vec:
        acc = b_add(acc, b_sq(x))
    return b_sqrt(acc)


def c_mul(a, b):
    ar, ai = a
    br, bi = b
    return (b_sub(b_mul(ar, br), b_mul(ai, bi)), b_add(b_mul(ar, bi), b_mul(ai, br)))


def c_conj(a):
    return (a[0], b_neg(a[1]))


def c_add(a, b):
    return (b_add(a[0], b[0]), b_add(a[1], b[1]))


def c_sub(a, b):
    return (b_sub(a[0], b[0]), b_sub(a[1], b[1]))


def c_abs(a):
    return b_sqrt(b_add(b_sq(a[0]), b_sq(a[1])))


# =============================================================================
# 2. Rigorous 192-Bit Integer-Midpoint Radix-2 FFT & Neumann Inverse Certifier
# =============================================================================

class RigorousFFT:
    def __init__(self, M):
        check(M > 0 and (M & (M - 1)) == 0, "M power of 2")
        self.M = M
        self.logM = M.bit_length() - 1
        rev = [0] * M
        for i in range(1, M):
            rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (self.logM - 1))
        self.rev = rev
        half = M >> 1
        w_pow = []
        for j in range(self.logM - 1):
            ang = b_div_int(b_mul_int(TWO_PI, 1 << j), M)
            sn, cs = b_sin_cos(ang)
            w_pow.append((cs, b_neg(sn)))
        w_balls = [None] * half
        w_balls[0] = ((S, 0), (0, 0))
        eps_w = 0
        for k in range(1, half):
            lsb = k & -k
            bit = lsb.bit_length() - 1
            prev = k ^ lsb
            wb = w_pow[bit] if prev == 0 else c_mul(w_balls[prev], w_pow[bit])
            w_balls[k] = wb
            eps_w = max(eps_w, wb[0][1], wb[1][1])
        self.eps_w = eps_w
        self.stage_wr, self.stage_wi = [], []
        step, length = half, 2
        while length <= M:
            h = length >> 1
            self.stage_wr.append([w_balls[j * step][0][0] for j in range(h)])
            self.stage_wi.append([w_balls[j * step][1][0] for j in range(h)])
            step >>= 1
            length <<= 1

    def _transform(self, re_in, im_in, err_in, inverse=False):
        M = self.M
        rev = self.rev
        re = [re_in[rev[i]] for i in range(M)]
        im = [im_in[rev[i]] for i in range(M)]
        err = err_in
        eps_w = self.eps_w
        length = 2
        for st in range(self.logM):
            h = length >> 1
            wr = self.stage_wr[st]
            wi = self.stage_wi[st]
            max_v = 0
            for x in re:
                ax = -x if x < 0 else x
                if ax > max_v:
                    max_v = ax
            for x in im:
                ax = -x if x < 0 else x
                if ax > max_v:
                    max_v = ax
            err = ((5 * err + 1) >> 1) + ((2 * eps_w * max_v + S - 1) >> P) + 1
            if not inverse:
                for base in range(0, M, length):
                    for j in range(h):
                        u, v = base + j, base + j + h
                        vr, vi = re[v], im[v]
                        c, s = wr[j], wi[j]
                        tr = (c * vr - s * vi) >> P
                        ti = (c * vi + s * vr) >> P
                        ur, ui = re[u], im[u]
                        re[u], im[u] = ur + tr, ui + ti
                        re[v], im[v] = ur - tr, ui - ti
            else:
                for base in range(0, M, length):
                    for j in range(h):
                        u, v = base + j, base + j + h
                        vr, vi = re[v], im[v]
                        c, s = wr[j], -wi[j]
                        tr = (c * vr - s * vi) >> P
                        ti = (c * vi + s * vr) >> P
                        ur, ui = re[u], im[u]
                        re[u], im[u] = ur + tr, ui + ti
                        re[v], im[v] = ur - tr, ui - ti
            length <<= 1
        if inverse:
            sh = self.logM
            re = [x >> sh for x in re]
            im = [x >> sh for x in im]
            err = ((err + M - 1) >> sh) + 1
        return re, im, err

    def forward(self, re_in, im_in, err_in):
        return self._transform(re_in, im_in, err_in, inverse=False)

    def inverse(self, re_in, im_in, err_in):
        return self._transform(re_in, im_in, err_in, inverse=True)

    def inverse_two_real(self, a_re, b_re, err_a, err_b):
        M = self.M
        zr, zi, err = self.inverse(a_re, b_re, max(err_a, err_b))
        a_out_r, a_out_i = [0] * M, [0] * M
        b_out_r, b_out_i = [0] * M, [0] * M
        a_out_r[0], b_out_r[0] = zr[0], zi[0]
        for h in range(1, M):
            mh = M - h
            a_out_r[h] = (zr[h] + zr[mh]) >> 1
            a_out_i[h] = (zi[h] - zi[mh]) >> 1
            b_out_r[h] = (zi[h] + zi[mh]) >> 1
            b_out_i[h] = (zr[mh] - zr[h]) >> 1
        return (a_out_r, a_out_i, err + 1), (b_out_r, b_out_i, err + 1)


def float_invert_matrix(A_float):
    N = len(A_float)
    M = [row[:] + [1.0 if i == j else 0.0 for j in range(N)] for i, row in enumerate(A_float)]
    for i in range(N):
        piv = max(range(i, N), key=lambda r: abs(M[r][i]))
        check(abs(M[piv][i]) > 1e-12, "singular preconditioner")
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
        inv_p = 1.0 / M[i][i]
        ri = M[i]
        for c in range(i, 2 * N):
            ri[c] *= inv_p
        for r in range(N):
            if r == i:
                continue
            f = M[r][i]
            if f != 0.0:
                rr = M[r]
                for c in range(i, 2 * N):
                    rr[c] -= f * ri[c]
    return [row[N:] for row in M]


def float_to_exact_scaled_int(x):
    m_f, e_f = math.frexp(x)
    man = int(m_f * (1 << 53))
    sh = (e_f - 53) + P
    return (man << sh) if sh >= 0 else (man >> (-sh))


def certify_matrix_inverse_inf_norm(H_m, H_r):
    N = len(H_m)
    inv_S = 1.0 / float(S)
    H_f = [[H_m[i][j] * inv_S for j in range(N)] for i in range(N)]
    P_f = float_invert_matrix(H_f)
    q_shift = P - 48
    P_int = [[(float_to_exact_scaled_int(P_f[i][j]) >> q_shift) << q_shift for j in range(N)] for i in range(N)]
    Hm_T = [[H_m[k][j] for k in range(N)] for j in range(N)]
    Hr_T = [[H_r[k][j] for k in range(N)] for j in range(N)]
    norm_P_inf = 0
    delta_upper = 0
    S_sq = S * S
    for i in range(N):
        Pi = P_int[i]
        abs_Pi = [abs(x) for x in Pi]
        rp = sum(abs_Pi)
        if rp > norm_P_inf:
            norm_P_inf = rp
        rdef_2P = 0
        for j in range(N):
            hcm, hcr = Hm_T[j], Hr_T[j]
            am = ar = 0
            for k in range(N):
                am += Pi[k] * hcm[k]
                ar += abs_Pi[k] * hcr[k]
            if i == j:
                am -= S_sq
            rdef_2P += abs(am) + ar
        rdef = (rdef_2P + S - 1) >> P
        if rdef > delta_upper:
            delta_upper = rdef
    check(delta_upper < (S // 10 ** 4), f"Neumann defect too large: {delta_upper / float(S):.3e}")
    U_ball = b_div((norm_P_inf, 0), (S - delta_upper, 0))
    return U_ball, (delta_upper, 0)


# =============================================================================
# 3. Exact Equivariant Symmetry Specifications (Hopf-4, Solomon-8, Borromean)
# =============================================================================

def b_rot_z(num, den):
    """Exact 192-bit ball rotation matrix R_z(2*pi*num/den)."""
    ang = b_div_int(b_mul_int(TWO_PI, num), den) if num >= 0 else b_neg(b_div_int(b_mul_int(TWO_PI, -num), den))
    sn, cs = b_sin_cos(ang)
    z0, o1 = (0, 0), (S, 0)
    return ((cs, b_neg(sn), z0), (sn, cs, z0), (z0, z0, o1))


def b_mat3_vec(Q, v):
    return (
        b_add(b_add(b_mul(Q[0][0], v[0]), b_mul(Q[0][1], v[1])), b_mul(Q[0][2], v[2])),
        b_add(b_add(b_mul(Q[1][0], v[0]), b_mul(Q[1][1], v[1])), b_mul(Q[1][2], v[2])),
        b_add(b_add(b_mul(Q[2][0], v[0]), b_mul(Q[2][1], v[1])), b_mul(Q[2][2], v[2])),
    )


def b_mat3_cvec(Q, cv):
    """Apply real 3x3 ball matrix Q to complex 3-vector cv = [(re,im), ...]."""
    out = []
    for r in range(3):
        rr, ri = (0, 0), (0, 0)
        for c in range(3):
            rr = b_add(rr, b_mul(Q[r][c], cv[c][0]))
            ri = b_add(ri, b_mul(Q[r][c], cv[c][1]))
        out.append((rr, ri))
    return out


def make_orbit_spec(name):
    """
    Return exact symmetry spec dict:
      N, n_tracks, shifts=[(Q_ball, tau_num, tau_den), ...] for s=1..N-1,
      track_maps=[(Q_ball, tau_num, tau_den), ...] for c=0..C-1,
      basis_fn(L) -> list of basis descriptors,
      framed (bool: True iff no S_0 time-reversal -> orthogonal phase framing!),
      M_grid, strip_str, L_low, pcut, Fcut, rho_str, K_polish, proj_dir_rat,
      expected_link, expected_lk_int, expected_crossings.
    """
    I3 = (((S, 0), (0, 0), (0, 0)), ((0, 0), (S, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)))
    Rz_pi = (((-S, 0), (0, 0), (0, 0)), ((0, 0), (-S, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)))
    Rz_m90 = (((0, 0), (S, 0), (0, 0)), ((-S, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)))
    C1 = (((0, 0), (0, 0), (S, 0)), ((S, 0), (0, 0), (0, 0)), ((0, 0), (S, 0), (0, 0)))
    C2 = (((0, 0), (S, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)), ((S, 0), (0, 0), (0, 0)))

    if name == "Hopf4":
        # N=4, 2 tracks of 2: Track A = q(t), q(t+pi); Track B = Rz(pi) q(t+3pi/2), Rz(pi) q(t+pi/2)
        shifts = [(I3, 1, 2), (Rz_pi, 3, 4), (Rz_pi, 1, 4)]
        track_maps = [(I3, 0, 1), (Rz_pi, 3, 4)]
        def basis_fn(L):
            out = []
            for h in range(0, L + 1):
                if h % 2 == 0:
                    if (h // 2) % 2 == 0:
                        out.append((0, "c", h))
                        if h >= 1:
                            out.append((1, "s", h))
                    else:
                        out.append((2, "s", h))
                else:
                    out.append((0, "c", h))
                    out.append((1, "s", h))
                    out.append((2, "s", h))
            return out
        return {
            "name": "Hopf4", "N": 4, "n_per_track": 2, "n_tracks": 2,
            "shifts": shifts, "track_maps": track_maps, "basis_fn": basis_fn,
            "framed": False, "M_grid": 2048, "strip_str": "0.06",
            "L_low": 26, "pcut": 10, "Fcut": 512, "rho_str": "1e-8", "K_polish": 40,
            "proj_dir_rat": ((3, 13), (4, 13), (12, 13)),
            "expected_link": "L2a1_Hopf", "expected_lk": [[0, -1], [-1, 0]], "expected_crossings": 2,
        }

    if name == "Solomon8":
        # N=8, 2 tracks of 4, D2 helical (w_h for h odd, z_h for h even, shift = 3*pi/4 = 3/8 of 2*pi)
        shifts = [(I3, m, 4) for m in (1, 2, 3)] + [(Rz_m90, (3 + 2 * m) % 8, 8) for m in range(4)]
        track_maps = [(I3, 0, 1), (Rz_m90, 3, 8)]
        def basis_fn(L):
            out = []
            for h in range(1, L + 1):
                if h % 2 == 1:
                    out.append(("w+", h))
                    out.append(("w-", h))
                else:
                    # COM check for h % 4 == 0: track B factor = (-1)^(h/2) * exp(i*h*3pi/4) = (-1)^(h/2) * (-1)^(h/4)
                    if h % 4 == 0:
                        if ((h // 2) + (h // 4)) % 2 == 1:
                            out.append((2, "s", h))
                    else:
                        out.append((2, "s", h))
            return out
        return {
            "name": "Solomon8", "N": 8, "n_per_track": 4, "n_tracks": 2,
            "shifts": shifts, "track_maps": track_maps, "basis_fn": basis_fn,
            "framed": False, "M_grid": 8192, "strip_str": "0.0165",
            "L_low": 34, "pcut": 14, "Fcut": 2560, "rho_str": "1e-8", "K_polish": 64,
            "proj_dir_rat": ((3, 13), (4, 13), (12, 13)),
            "expected_link": "L4a1_Solomon", "expected_lk": [[0, -2], [-2, 0]], "expected_crossings": 4,
        }

    if name == "BorrBraid9":
        # N=9, 3 tracks of 3, unstaggered: r_{c,m}(t) = Rz(-2pi*c/3) q(t + 2pi*(c+m)/3)
        Rz_m120 = b_rot_z(-1, 3)
        Rz_m240 = b_rot_z(-2, 3)
        Rzs = [I3, Rz_m120, Rz_m240]
        shifts = []
        for c in range(3):
            for m in range(3):
                if c == 0 and m == 0:
                    continue
                shifts.append((Rzs[c], (c + m) % 3, 3))
        track_maps = [(Rzs[c], c, 3) for c in range(3)]
        def basis_fn(L):
            out = []
            for h in range(0, L + 1):
                if h % 3 == 0:
                    if h == 0:
                        out.append((0, "c", 0))
                    else:
                        # c_plus: (h-1)%3 == 0 (False since 3|h), c_minus: (h+1)%3 == 0 (False), z: h%3==0 (forbidden!)
                        out.append((0, "c", h))
                        out.append((1, "s", h))
                else:
                    out.append((0, "c", h))
                    out.append((1, "s", h))
                    out.append((2, "s", h))
            return out
        return {
            "name": "BorrBraid9", "N": 9, "n_per_track": 3, "n_tracks": 3,
            "shifts": shifts, "track_maps": track_maps, "basis_fn": basis_fn,
            "framed": False, "M_grid": 8192, "strip_str": "0.0165",
            "L_low": 34, "pcut": 14, "Fcut": 2560, "rho_str": "1e-8", "K_polish": 64,
            "proj_dir_rat": ((3, 13), (4, 13), (12, 13)),
            "expected_link": "L6a4_Borromean",
            "expected_lk": [[0, 0, 0], [0, 0, 0], [0, 0, 0]], "expected_crossings": None,
        }

    if name == "BorrOrtho6b":
        # N=6, 3 tracks of 2, C_3 x Z_2 (antipodal odd harmonics), phi = pi/3 = 1/6 of 2*pi
        Cs = [I3, C1, C2]
        shifts = []
        for c in range(3):
            for m in range(2):
                if c == 0 and m == 0:
                    continue
                shifts.append((Cs[c], (c + 3 * m) % 6, 6))
        track_maps = [(Cs[c], c, 6) for c in range(3)]
        def basis_fn(L):
            out = []
            for h in range(1, L + 1, 2):
                for coord in (0, 1, 2):
                    out.append((coord, "c", h))
                    out.append((coord, "s", h))
            return out
        return {
            "name": "BorrOrtho6b", "N": 6, "n_per_track": 2, "n_tracks": 3,
            "shifts": shifts, "track_maps": track_maps, "basis_fn": basis_fn,
            "framed": True, "M_grid": 2048, "strip_str": "0.05",
            "L_low": 27, "pcut": 11, "Fcut": 640, "rho_str": "1e-8", "K_polish": 55,
            "proj_dir_rat": ((3, 13), (4, 13), (12, 13)),
            "expected_link": "L6a4_Borromean",
            "expected_lk": [[0, 0, 0], [0, 0, 0], [0, 0, 0]], "expected_crossings": None,
        }

    if name == "BorrOrtho12_zero":
        # N=12, 3 tracks of 4, C_3 x Z_2 (antipodal odd harmonics), phi = 0!
        Cs = [I3, C1, C2]
        shifts = []
        for c in range(3):
            for m in range(4):
                if c == 0 and m == 0:
                    continue
                shifts.append((Cs[c], m, 4))
        track_maps = [(Cs[c], 0, 1) for c in range(3)]
        def basis_fn(L):
            out = []
            for h in range(1, L + 1, 2):
                for coord in (0, 1, 2):
                    out.append((coord, "c", h))
                    out.append((coord, "s", h))
            return out
        return {
            "name": "BorrOrtho12_zero", "N": 12, "n_per_track": 4, "n_tracks": 3,
            "shifts": shifts, "track_maps": track_maps, "basis_fn": basis_fn,
            "framed": True, "M_grid": 4096, "strip_str": "0.03",
            "L_low": 27, "pcut": 11, "Fcut": 1280, "rho_str": "1e-8", "K_polish": 63,
            "proj_dir_rat": ((3, 13), (4, 13), (12, 13)),
            "expected_link": "L6a4_Borromean",
            "expected_lk": [[0, 0, 0], [0, 0, 0], [0, 0, 0]], "expected_crossings": None,
        }

    raise ValueError(f"Unknown orbit spec: {name}")


# =============================================================================
# 4. Untrusted High-Precision Center Polisher (Float64 + 192-bit Integer Newton!)
#    Note: Polisher output is quantized to exact finite dyadics & treated as
#    100% UNTRUSTED input to the zero-trust 192-bit ball proof below.
# =============================================================================

def basis_to_trig_dict_float(vec, basis):
    """Map basis vector (float) -> dict {(coord, kind, k): float}."""
    d = {}
    for val, desc in zip(vec, basis):
        if val == 0.0:
            continue
        if desc[0] == "w+":
            h = desc[1]
            d[(0, "c", h)] = d.get((0, "c", h), 0.0) + val
            d[(1, "s", h)] = d.get((1, "s", h), 0.0) + val
        elif desc[0] == "w-":
            h = desc[1]
            d[(0, "c", h)] = d.get((0, "c", h), 0.0) + val
            d[(1, "s", h)] = d.get((1, "s", h), 0.0) - val
        else:
            d[desc] = d.get(desc, 0.0) + val
    return d


def seed_record_to_vec(seed_rec, spec, K_polish):
    """Extract initial float vector in spec['basis_fn'](K_polish) from Wave-1 JSON."""
    basis_p = spec["basis_fn"](K_polish)
    name = spec["name"]
    old_map = {}
    cv = seed_rec["coeffs_vec"]
    if name in ("Hopf4", "BorrBraid9"):
        for b, val in zip(seed_rec["basis"], cv):
            kind, h = b[0], int(b[1])
            if kind == "x":
                old_map[(0, "c", h)] = val
            elif kind == "y":
                old_map[(1, "s", h)] = val
            elif kind == "z":
                old_map[(2, "s", h)] = val
            elif kind == "w_plus":
                old_map[(0, "c", h)] = old_map.get((0, "c", h), 0.0) + val
                old_map[(1, "s", h)] = old_map.get((1, "s", h), 0.0) + val
            elif kind == "w_minus":
                old_map[(0, "c", h)] = old_map.get((0, "c", h), 0.0) + val
                old_map[(1, "s", h)] = old_map.get((1, "s", h), 0.0) - val
    elif name == "Solomon8":
        for b, val in zip(seed_rec["basis"], cv):
            kind, h = b[0], int(b[1])
            if kind == "w":
                if h > 0:
                    old_map[("w+", h)] = val
                elif h < 0:
                    old_map[("w-", -h)] = val
            elif kind == "z":
                old_map[(2, "s", h)] = val
    elif name in ("BorrOrtho6b", "BorrOrtho12_zero"):
        n_odd = len(cv) // 6
        for j in range(n_odd):
            h = 2 * j + 1
            ax, bx, ay, by, az, bz = cv[6 * j: 6 * j + 6]
            old_map[(0, "c", h)] = ax
            old_map[(0, "s", h)] = bx
            old_map[(1, "c", h)] = ay
            old_map[(1, "s", h)] = by
            old_map[(2, "c", h)] = az
            old_map[(2, "s", h)] = bz
    return basis_p, [old_map.get(desc, 0.0) for desc in basis_p]


class _FloatFFT:
    def __init__(self, M):
        self.M = M
        bits = M.bit_length() - 1
        self.rev = [0] * M
        for i in range(M):
            r, x = 0, i
            for _ in range(bits):
                r = (r << 1) | (x & 1)
                x >>= 1
            self.rev[i] = r
        self.tw_f, self.tw_i = [], []
        h = 1
        while h < M:
            st = -math.pi / h
            self.tw_f.append([complex(math.cos(st * k), math.sin(st * k)) for k in range(h)])
            self.tw_i.append([complex(math.cos(-st * k), math.sin(-st * k)) for k in range(h)])
            h <<= 1

    def fft(self, arr, inv=False):
        M = self.M
        a = [arr[self.rev[i]] for i in range(M)]
        tws = self.tw_i if inv else self.tw_f
        h, st = 1, 0
        while h < M:
            tw = tws[st]
            step = h << 1
            for s0 in range(0, M, step):
                for k in range(h):
                    u, v = a[s0 + k], a[s0 + k + h] * tw[k]
                    a[s0 + k], a[s0 + k + h] = u + v, u - v
            h = step
            st += 1
        if inv:
            im = 1.0 / M
            return [x * im for x in a]
        return a

    def synth(self, cs, sn):
        M = self.M
        sp = [0j] * M
        K = min(len(cs) - 1, M // 2 - 1)
        sp[0] = complex(cs[0], 0.0)
        for k in range(1, K + 1):
            sp[k] = complex(0.5 * cs[k], -0.5 * sn[k])
            sp[M - k] = complex(0.5 * cs[k], 0.5 * sn[k])
        return [v.real * M for v in self.fft(sp, True)]

    def analyze(self, vals, K):
        M = self.M
        sp = self.fft([complex(v, 0.0) for v in vals], False)
        im = 1.0 / M
        cs, sn = [0.0] * (K + 1), [0.0] * (K + 1)
        cs[0] = sp[0].real * im
        for k in range(1, K + 1):
            v = sp[k] * im
            cs[k], sn[k] = 2.0 * v.real, -2.0 * v.imag
        return cs, sn


def polish_seed_to_exact_center(seed_rec, spec):
    """
    Polish Wave-1 float seed to degree K_polish using float64 FFT Newton, then
    convert to exact quantized 52-bit dyadic balls (100% deterministic across
    x86_64 and aarch64 by rounding float coeffs to exact 15-digit decimals!).
    """
    K = spec["K_polish"]
    basis, vec = seed_record_to_vec(seed_rec, spec, K)
    M_f = 256 if K <= 40 else 512
    ff = _FloatFFT(M_f)
    shifts_f = [([[b_to_float(Q[r][c]) for c in range(3)] for r in range(3)], 2.0 * math.pi * tn / td)
                for (Q, tn, td) in spec["shifts"]]
    framed = spec["framed"]

    def eval_res(v_in):
        td = basis_to_trig_dict_float(v_in, basis)
        cs = [[0.0] * (K + 1) for _ in range(3)]
        sn = [[0.0] * (K + 1) for _ in range(3)]
        for (coord, kind, k), val in td.items():
            if kind == "c":
                cs[coord][k] += val
            else:
                sn[coord][k] += val
        q = [ff.synth(cs[c], sn[c]) for c in range(3)]
        f = [[0.0] * M_f for _ in range(3)]
        for Q, tau in shifts_f:
            # Shifted synthesis
            sq = []
            for c in range(3):
                c2 = [cs[c][0]] + [cs[c][k] * math.cos(k * tau) + sn[c][k] * math.sin(k * tau) for k in range(1, K + 1)]
                s2 = [0.0] + [-cs[c][k] * math.sin(k * tau) + sn[c][k] * math.cos(k * tau) for k in range(1, K + 1)]
                sq.append(ff.synth(c2, s2))
            q00, q01, q02 = Q[0]
            q10, q11, q12 = Q[1]
            q20, q21, q22 = Q[2]
            for i in range(M_f):
                dx = q00 * sq[0][i] + q01 * sq[1][i] + q02 * sq[2][i] - q[0][i]
                dy = q10 * sq[0][i] + q11 * sq[1][i] + q12 * sq[2][i] - q[1][i]
                dz = q20 * sq[0][i] + q21 * sq[1][i] + q22 * sq[2][i] - q[2][i]
                d2 = dx * dx + dy * dy + dz * dz
                inv3 = 1.0 / (d2 * math.sqrt(d2))
                f[0][i] += dx * inv3
                f[1][i] += dy * inv3
                f[2][i] += dz * inv3
        fcs, fsn = [None] * 3, [None] * 3
        for c in range(3):
            fcs[c], fsn[c] = ff.analyze(f[c], K)
        res = []
        for desc in basis:
            if desc[0] == "w+":
                h = desc[1]
                res.append(0.5 * (-(h * h) * (cs[0][h] + sn[1][h]) - (fcs[0][h] + fsn[1][h])))
            elif desc[0] == "w-":
                h = desc[1]
                res.append(0.5 * (-(h * h) * (cs[0][h] - sn[1][h]) - (fcs[0][h] - fsn[1][h])))
            else:
                c, kind, h = desc
                if kind == "c":
                    res.append(-(h * h) * cs[c][h] - fcs[c][h])
                else:
                    res.append(-(h * h) * sn[c][h] - fsn[c][h])
        if framed:
            # Phase pin y(0) = sum ay[h] = 0
            res.append(sum(cs[1]))
        return res

    # Damped Gauss-Newton polish to float64 floor (~1e-15)
    d = len(vec)
    r = eval_res(vec)
    nr = math.sqrt(sum(x * x for x in r))
    damp = 1e-8
    for _ in range(20):
        if nr < 5e-15:
            break
        eps = 1e-7 if nr > 1e-7 else 1e-8
        m = len(r)
        J = [[0.0] * d for _ in range(m)]
        for j in range(d):
            old = vec[j]
            vec[j] = old + eps
            rp = eval_res(vec)
            vec[j] = old
            ie = 1.0 / eps
            for i in range(m):
                J[i][j] = (rp[i] - r[i]) * ie
        # Solve (J^T J + damp I) dx = -J^T r
        JTJ = [[0.0] * d for _ in range(d)]
        JTr = [0.0] * d
        for i in range(m):
            Ji, ri = J[i], r[i]
            for a in range(d):
                va = Ji[a]
                if va == 0.0:
                    continue
                JTr[a] -= va * ri
                ra = JTJ[a]
                for b in range(a, d):
                    ra[b] += va * Ji[b]
        for a in range(d):
            JTJ[a][a] += damp
            for b in range(a + 1, d):
                JTJ[b][a] = JTJ[a][b]
        # Solve via Gaussian elim
        Mat = [JTJ[i][:] + [JTr[i]] for i in range(d)]
        ok = True
        for col in range(d):
            piv = max(range(col, d), key=lambda rr: abs(Mat[rr][col]))
            if abs(Mat[piv][col]) < 1e-16:
                ok = False
                break
            if piv != col:
                Mat[col], Mat[piv] = Mat[piv], Mat[col]
            ip = 1.0 / Mat[col][col]
            rc = Mat[col]
            for rr in range(col + 1, d):
                ff_v = Mat[rr][col] * ip
                if ff_v != 0.0:
                    rrow = Mat[rr]
                    for kk in range(col + 1, d + 1):
                        rrow[kk] -= ff_v * rc[kk]
        if not ok:
            damp *= 10.0
            continue
        dx = [0.0] * d
        for rr in range(d - 1, -1, -1):
            s_v = Mat[rr][d]
            rrow = Mat[rr]
            for kk in range(rr + 1, d):
                s_v -= rrow[kk] * dx[kk]
            dx[rr] = s_v / rrow[rr]
        cand = [vec[j] + dx[j] for j in range(d)]
        rc2 = eval_res(cand)
        nc2 = math.sqrt(sum(x * x for x in rc2))
        if nc2 < nr:
            vec, r, nr = cand, rc2, nc2
            damp = max(1e-15, damp * 0.2)
        else:
            damp *= 8.0

    # Quantize to 14-digit decimal strings -> 100% bit-identical exact rational center across ISAs!
    vec_q = [f"{x:.14e}" for x in vec]
    # Build exact 192-bit ball trig dict {(coord, kind, k): (m, 0)} (using midpoint m, rad 0 as exact dyadic center!)
    a_dict = {}
    for s_val, desc in zip(vec_q, basis):
        bv = b_str(s_val)
        exact_b = (bv[0], 0)  # Exact dyadic polynomial center!
        if exact_b[0] == 0:
            continue
        if desc[0] == "w+":
            h = desc[1]
            a_dict[(0, "c", h)] = b_add(a_dict.get((0, "c", h), (0, 0)), exact_b)
            a_dict[(1, "s", h)] = b_add(a_dict.get((1, "s", h), (0, 0)), exact_b)
        elif desc[0] == "w-":
            h = desc[1]
            a_dict[(0, "c", h)] = b_add(a_dict.get((0, "c", h), (0, 0)), exact_b)
            a_dict[(1, "s", h)] = b_sub(a_dict.get((1, "s", h), (0, 0)), exact_b)
        else:
            a_dict[desc] = b_add(a_dict.get(desc, (0, 0)), exact_b)
    # Strip zero radii strictly (all additions of rad=0 have rad=0)
    a_clean = {k: (v[0], 0) for k, v in a_dict.items() if v[0] != 0}
    return a_clean, nr, vec_q


# =============================================================================
# 5. Zero-Trust 192-Bit Outward-Rounded Infinite-Tail Banach Contraction Proof
# =============================================================================

def eval_poly_ball(a, t_ball, der=0):
    """Evaluate 3D Fourier polynomial a = {(coord,kind,k): ball} & der=0,1,2 at t_ball."""
    K = max(k for _, _, k in a)
    sn_t, cs_t = b_sin_cos(t_ball)
    # Trig recurrence
    cs = [(S, 0)] * (K + 1)
    sn = [(0, 0)] * (K + 1)
    if K >= 1:
        cs[1], sn[1] = cs_t, sn_t
        for k in range(2, K + 1):
            cs[k] = b_sub(b_mul(cs[k - 1], cs_t), b_mul(sn[k - 1], sn_t))
            sn[k] = b_add(b_mul(sn[k - 1], cs_t), b_mul(cs[k - 1], sn_t))
    out = [(0, 0), (0, 0), (0, 0)]
    for (coord, kind, k), val in a.items():
        if der == 0:
            tr = cs[k] if kind == "c" else sn[k]
            out[coord] = b_add(out[coord], b_mul(val, tr))
        elif der == 1:
            if k == 0:
                continue
            tr = b_neg(sn[k]) if kind == "c" else cs[k]
            out[coord] = b_add(out[coord], b_mul(b_mul_int(val, k), tr))
        elif der == 2:
            if k == 0:
                continue
            tr = cs[k] if kind == "c" else sn[k]
            out[coord] = b_sub(out[coord], b_mul(b_mul_int(val, k * k), tr))
    return out


def synth_grid_3(fft, a, der=0, phase=None):
    """Synthesize real 3D Fourier polynomial (or derivative / phase-shifted) on M points."""
    M = fft.M
    spec_r = [[0] * M for _ in range(3)]
    spec_i = [[0] * M for _ in range(3)]
    err = [0, 0, 0]
    for (coord, kind, k), val in a.items():
        if der > 0 and k == 0:
            continue
        if der == 0:
            amp = val
            dk = kind
        elif der == 1:
            amp = b_mul_int(val, k)
            if kind == "c":
                amp = b_neg(amp)
                dk = "s"
            else:
                dk = "c"
        else:
            amp = b_neg(b_mul_int(val, k * k))
            dk = kind
        if k == 0:
            spec_r[coord][0] += amp[0]
            err[coord] += amp[1]
            continue
        # Complex coeff for exp(-i*k*t) in forward DFT:
        #   cos(kt) = (e^{ikt}+e^{-ikt})/2 => pos/neg coeff = (1/2, 0)
        #   sin(kt) = (e^{ikt}-e^{-ikt})/(2i) => e^{-ikt} has (+i/2), e^{ikt} has (-i/2)
        # Wait: RigorousFFT.forward computes sum_k X[k] exp(-i*2*pi*k*m/M)!
        # So to get cos(k*t_m) = Re(exp(-i*k*t_m)): X[k] = 1/2, X[M-k] = 1/2!
        # To get sin(k*t_m) = -Im(exp(-i*k*t_m)) = (i/2)*exp(-i*k*t_m) + (-i/2)*exp(+i*k*t_m):
        #   X[k] = (0, +1/2), X[M-k] = (0, -1/2)!
        # And for phase shift t -> t + tau: exp(-i*k*(t+tau)) = exp(-i*k*tau) * exp(-i*k*t),
        # so multiply X[k] by phase[k] = (cos(k*tau), -sin(k*tau)) and X[M-k] by conj(phase[k])!
        half = b_div_int(amp, 2)
        base_c = (half, (0, 0)) if dk == "c" else ((0, 0), half)
        if phase is not None:
            # phase[k] = (cos(k*tau), sin(k*tau)) = exp(+i*k*tau), so exp(-i*k*tau) = conj(phase[k])!
            c_pos = c_mul(base_c, c_conj(phase[k]))
        else:
            c_pos = base_c
        spec_r[coord][k] += c_pos[0][0]
        spec_i[coord][k] += c_pos[1][0]
        spec_r[coord][M - k] += c_pos[0][0]
        spec_i[coord][M - k] -= c_pos[1][0]
        err[coord] += max(c_pos[0][1], c_pos[1][1]) * 2
    out_m = [None] * 3
    out_e = [0] * 3
    for c in range(3):
        rm, _, er = fft.forward(spec_r[c], spec_i[c], err[c])
        out_m[c] = rm
        out_e[c] = er
    return out_m, out_e


def compute_phases_rat(tau_num, tau_den, K_max):
    """Exact 192-bit complex balls exp(+i * k * 2*pi*tau_num/tau_den) for k=0..K_max."""
    ang1 = b_div_int(b_mul_int(TWO_PI, tau_num), tau_den)
    s1, c1 = b_sin_cos(ang1)
    ph = [((S, 0), (0, 0))] * (K_max + 1)
    if K_max >= 1:
        ph[1] = (c1, s1)
        for k in range(2, K_max + 1):
            ph[k] = c_mul(ph[k - 1], ph[1])
    return ph


def coord_bounds_a(a, der=0, weight_fn=None):
    """Rigorous sup-norm bound on each coordinate of d^der/dt^der a(t) with optional weight_fn(k)."""
    out = [(0, 0), (0, 0), (0, 0)]
    # Combine (c, k) and (s, k) at same (coord, k) via hypot sqrt(a_k^2 + b_k^2)
    by_ck = {}
    for (coord, kind, k), val in a.items():
        if der > 0 and k == 0:
            continue
        by_ck.setdefault((coord, k), []).append(val)
    for (coord, k), vals in by_ck.items():
        mag = b_abs(vals[0]) if len(vals) == 1 else b_norm(vals)
        if der == 1:
            mag = b_mul_int(mag, k)
        elif der == 2:
            mag = b_mul_int(mag, k * k)
        if weight_fn is not None:
            mag = b_mul(mag, weight_fn(k))
        out[coord] = b_add(out[coord], mag)
    return out


def basis_z_vec(desc):
    """
    Complex 3-vector z_alpha such that e_alpha(t) = z e^{ikt} + conj(z) e^{-ikt}
    with ||e_alpha||_X = 1 (and for k=0: z = (1/2) e_coord so z + conj(z) = e_coord!).
    """
    z0 = ((0, 0), (0, 0))
    if desc[0] == "w+":
        k = desc[1]
        h2 = b_div_int((S, 0), 2 * k)
        return [(h2, (0, 0)), ((0, 0), b_neg(h2)), z0], k
    if desc[0] == "w-":
        k = desc[1]
        h2 = b_div_int((S, 0), 2 * k)
        return [(h2, (0, 0)), ((0, 0), h2), z0], k
    coord, kind, k = desc
    vec = [z0, z0, z0]
    if k == 0:
        vec[coord] = (b_div_int((S, 0), 2), (0, 0))
    elif kind == "c":
        vec[coord] = (b_div_int(INV_SQRT2, k), (0, 0))
    else:
        vec[coord] = ((0, 0), b_neg(b_div_int(INV_SQRT2, k)))
    return vec, k


def verify_equivariant_orbit(fft, spec, a):
    """
    ZERO-TRUST 192-bit outward-rounded infinite-tail Fourier Banach contraction
    proof for any single-generating-curve G-equivariant multi-track link!
    Supports both non-framed (S_0 time-reversible) and framed (C_3 x Z_2) spaces.
    """
    t0 = time.perf_counter()
    M = fft.M
    L = spec["L_low"]
    pcut = spec["pcut"]
    Fcut = spec["Fcut"]
    STRIP = b_str(spec["strip_str"])
    C_STRIP = b_int(10 ** 8)
    rho = b_str(spec["rho_str"])
    framed = spec["framed"]
    order = spec["basis_fn"](L)
    N_low = len(order)
    K = max(k for _, _, k in a)
    check(pcut < L and 2 * L <= Fcut and 2 * Fcut < M, "cutoffs")

    # Precompute exp(k * STRIP)
    exp_sk = [(S, 0)] * (K + 1)
    e1_s = b_exp(STRIP)
    for k in range(1, K + 1):
        exp_sk[k] = b_mul(exp_sk[k - 1], e1_s)

    # Acceleration bound on complex strip: ||p''||_strip < 5000
    acc_strip = b_norm(coord_bounds_a(a, 2, lambda k: exp_sk[k]))
    check(b_lt(acc_strip, b_int(5000)), "acc_strip >= 5000")

    # Synthesize p(t_m) and p''(t_m)
    q_grid, q_err = synth_grid_3(fft, a, der=0)
    acc_grid, acc_err = synth_grid_3(fft, a, der=2)
    res_m = [acc_grid[0][:], acc_grid[1][:], acc_grid[2][:]]
    res_r = [acc_err[0], acc_err[1], acc_err[2]]

    # Low block H_0: symmetric (N_low x N_low), or ((N_low+1) x (N_low+1)) if framed!
    z_list = []
    k_list = []
    for desc in order:
        zv, kv = basis_z_vec(desc)
        z_list.append(zv)
        k_list.append(kv)

    dim_H = N_low + (2 if framed else 0)
    H_m = [[(S if (i == j and i < N_low and k_list[i] >= 1) else 0) for j in range(dim_H)] for i in range(dim_H)]
    H_r = [[0] * dim_H for _ in range(dim_H)]

    # Paley-Wiener alias & tail constants
    e_neg_s = b_exp(b_neg(STRIP))
    e_neg_sM = b_exp(b_mul_int(b_neg(STRIP), M))
    e_neg_sMF = b_exp(b_mul_int(b_neg(STRIP), M - Fcut))
    pf_eps_hi = b_hi(b_div(b_mul(b_mul_int(C_STRIP, 2), e_neg_sMF), b_sub((S, 0), e_neg_sM)))
    rem_mult = b_div(b_mul(C_STRIP, b_exp(b_mul_int(b_neg(STRIP), Fcut + 1))), b_sub((S, 0), e_neg_s))

    pi_over_M = b_div_int(PI, M)
    c_036 = b_str("0.36")
    c_strip_rhp = b_sub(b_sub((S, 0), b_mul_int(c_036, 2)), b_sq(c_036))  # 0.1504
    c_001 = b_str("0.01")
    c_10 = b_int(10)

    sep = []
    coupling = (0, 0)
    shift_reports = []

    for s_idx, (Q, tau_num, tau_den) in enumerate(spec["shifts"], start=1):
        ph = compute_phases_rat(tau_num, tau_den, max(K, L))
        p_sh, p_sh_err = synth_grid_3(fft, a, der=0, phase=ph)

        # Apply Q to p_sh(t_m) and subtract q_grid(t_m)
        d_m = [[0] * M for _ in range(3)]
        d_err = [0, 0, 0]
        # Per-coord error of Q * p_sh: sum_c (|Q_rc|*p_sh_err[c] + Q_rc_rad*(|p_sh|))
        max_psh = [max(abs(x) for x in p_sh[c]) for c in range(3)]
        for r in range(3):
            er = q_err[r]
            for c in range(3):
                qm, qr = Q[r][c]
                er += ((abs(qm) * p_sh_err[c] + qr * (max_psh[c] + p_sh_err[c])) >> P) + 2
            d_err[r] = er
        q00, q01, q02 = Q[0][0][0], Q[0][1][0], Q[0][2][0]
        q10, q11, q12 = Q[1][0][0], Q[1][1][0], Q[1][2][0]
        q20, q21, q22 = Q[2][0][0], Q[2][1][0], Q[2][2][0]
        p0, p1, p2 = p_sh[0], p_sh[1], p_sh[2]
        g0, g1, g2 = q_grid[0], q_grid[1], q_grid[2]
        for m in range(M):
            d_m[0][m] = ((q00 * p0[m] + q01 * p1[m] + q02 * p2[m]) >> P) - g0[m]
            d_m[1][m] = ((q10 * p0[m] + q11 * p1[m] + q12 * p2[m]) >> P) - g1[m]
            d_m[2][m] = ((q20 * p0[m] + q21 * p1[m] + q22 * p2[m]) >> P) - g2[m]

        min_r2_lo = None
        A_m = [[0] * M for _ in range(6)]
        A_err = [0] * 6
        f_err = [0, 0, 0]
        ed0, ed1, ed2 = d_err
        dm0, dm1, dm2 = d_m
        for m in range(M):
            x0, x1, x2 = (dm0[m], ed0), (dm1[m], ed1), (dm2[m], ed2)
            r2 = b_add(b_add(b_sq(x0), b_sq(x1)), b_sq(x2))
            r2_lo = b_lo(r2)
            if min_r2_lo is None or r2_lo < min_r2_lo:
                min_r2_lo = r2_lo
            rt = b_sqrt(r2)
            w = b_div((S, 0), b_mul(r2, rt))
            fx, fy, fz = b_mul(x0, w), b_mul(x1, w), b_mul(x2, w)
            res_m[0][m] -= fx[0]
            res_m[1][m] -= fy[0]
            res_m[2][m] -= fz[0]
            if fx[1] > f_err[0]:
                f_err[0] = fx[1]
            if fy[1] > f_err[1]:
                f_err[1] = fy[1]
            if fz[1] > f_err[2]:
                f_err[2] = fz[1]
            w3r2 = b_div(b_mul_int(w, 3), r2)
            entries = (
                b_sub(w, b_mul(w3r2, b_sq(x0))),
                b_neg(b_mul(w3r2, b_mul(x1, x0))),
                b_sub(w, b_mul(w3r2, b_sq(x1))),
                b_neg(b_mul(w3r2, b_mul(x2, x0))),
                b_neg(b_mul(w3r2, b_mul(x2, x1))),
                b_sub(w, b_mul(w3r2, b_sq(x2))),
            )
            for ie, ent in enumerate(entries):
                A_m[ie][m] = ent[0]
                if ent[1] > A_err[ie]:
                    A_err[ie] = ent[1]
        for c in range(3):
            res_r[c] += f_err[c]

        # Rigorous strip & real lower bound for D_s p(t) = Q p(t + tau) - p(t):
        # Bound ||(D_s p)'||_inf <= 2 ||p'||_inf, and strip inc <= 2 * sum |a_k| (exp(sk)-1)
        # (Exact since ||Q||_2 = 1 and |e^{ik tau}| = 1!)
        dp1_bound = b_mul_int(b_norm(coord_bounds_a(a, 1)), 2)
        check(min_r2_lo > 0, f"grid collision shift {s_idx}")
        dmin = b_sub(b_sqrt((min_r2_lo, 0)), b_mul(pi_over_M, dp1_bound))
        inc = b_mul_int(b_norm(coord_bounds_a(a, 0, lambda k: b_sub(exp_sk[k], (S, 0)))), 2)
        check(b_gt(dmin, (0, 0)) and b_lt(inc, b_mul(dmin, c_036)), f"strip sep fail shift {s_idx}")
        check(b_gt(b_mul(b_sq(dmin), c_strip_rhp), c_001), f"strip RHP fail shift {s_idx}")
        disp_strip = b_mul_int(b_norm(coord_bounds_a(a, 0, lambda k: exp_sk[k])), 2)
        check(b_lt(disp_strip, c_10), f"disp_strip >= 10 shift {s_idx}")
        sep.append(dmin)
        shift_reports.append({
            "s": s_idx, "dmin_lower": b_to_sci_lower(dmin),
            "strip_ratio_upper": b_to_sci_upper(b_div(inc, dmin)),
        })

        # Positive Fourier coefficients f_s[m] = (1/M) sum A_s(t_j) e^{+i m t_j}
        mat = {}
        for k1, i1, k2, i2 in (((0, 0), 0, (1, 0), 1), ((1, 1), 2, (2, 0), 3), ((2, 1), 4, (2, 2), 5)):
            (r1, im1, e1), (r2, im2, e2) = fft.inverse_two_real(A_m[i1], A_m[i2], A_err[i1], A_err[i2])
            mat[k1] = (r1[:Fcut + 1], im1[:Fcut + 1], e1 + pf_eps_hi)
            mat[k2] = (r2[:Fcut + 1], im2[:Fcut + 1], e2 + pf_eps_hi)

        # Coupling tail for shift s (factor 1/2 since we sum over all N-1 shifts: 1/2 * 4 = 2!)
        tail_entries = []
        for i in range(3):
            for l in range(i + 1):
                mr, mi, me = mat[(i, l)]
                acc = (0, 0)
                for hi in range(L - pcut + 1, Fcut + 1):
                    acc = b_add(acc, c_abs(((mr[hi], me), (mi[hi], me))))
                eb = b_mul_int(b_add(acc, rem_mult), 2)
                tail_entries.append(eb)
                if i != l:
                    tail_entries.append(eb)
        # ||D_s|| <= 2, factor 1/2 from symmetric sum -> (1/2) * 4 * small / (L+1) = 2 * small / (L+1)
        coupling = b_add(coupling, b_div_int(b_mul_int(b_norm(tail_entries), 2), L + 1))

        # Assemble low block H_0 contribution:
        #   w_{s, alpha} = e^{i k tau} Q z_alpha - z_alpha
        #   H_{a,b} -= Re( w_a^T f_{k_a+k_b} w_b + w_a^T f_{k_a-k_b} conj(w_b) )
        w_list = []
        for zv, kv in zip(z_list, k_list):
            Qz = b_mat3_cvec(Q, zv)
            phk = ph[kv]
            ws = [c_sub(c_mul(phk, Qz[c]), zv[c]) for c in range(3)]
            w_list.append(ws)

        def get_f_entry(i, l, m_idx):
            mr, mi, me = mat[(i, l)] if i >= l else mat[(l, i)]
            if m_idx >= 0:
                return ((mr[m_idx], me), (mi[m_idx], me))
            return ((mr[-m_idx], me), (-mi[-m_idx], me))

        for a_idx in range(N_low):
            wa = w_list[a_idx]
            ka = k_list[a_idx]
            for b_idx in range(a_idx + 1):
                wb = w_list[b_idx]
                kb = k_list[b_idx]
                ksum = ka + kb
                kdif = ka - kb
                tot_re = (0, 0)
                for i in range(3):
                    wai = wa[i]
                    if wai[0] == (0, 0) and wai[1] == (0, 0):
                        continue
                    for l in range(3):
                        wbl = wb[l]
                        if wbl[0] == (0, 0) and wbl[1] == (0, 0):
                            continue
                        f_s = get_f_entry(i, l, ksum)
                        f_d = get_f_entry(i, l, kdif)
                        term = c_add(c_mul(f_s, wbl), c_mul(f_d, c_conj(wbl)))
                        tot_re = b_add(tot_re, c_mul(wai, term)[0])
                H_m[a_idx][b_idx] -= tot_re[0]
                H_r[a_idx][b_idx] += tot_re[1]
                if b_idx != a_idx:
                    H_m[b_idx][a_idx] = H_m[a_idx][b_idx]
                    H_r[b_idx][a_idx] = H_r[a_idx][b_idx]

    # If framed (C_3 x Z_2 space): augment H_0 with BOTH exact continuous symmetry generators:
    #   psi_1 = L2-dual of time shift p'(t)
    #   psi_2 = L2-dual of (1,1,1)-axial rotation (1,1,1) x p(t) = (pz-py, px-pz, py-px)
    # Orthonormalize (psi_1, psi_2) -> (u_1, u_2) in 192-bit ball arithmetic!
    u1_vec = None
    u2_vec = None
    if framed:
        psi1_raw = []
        psi2_raw = []
        for desc in order:
            coord, kind, k = desc
            # psi1: <p', e_{c,kind,k}>_{L2}
            if kind == "c":
                bk = a.get((coord, "s", k), (0, 0))
                psi1_raw.append(b_mul(bk, INV_SQRT2))
            else:
                ak = a.get((coord, "c", k), (0, 0))
                psi1_raw.append(b_neg(b_mul(ak, INV_SQRT2)))
            # psi2: <(1,1,1) x p, e_{c,kind,k}>_{L2} = p2_{c,kind,k} / (sqrt(2) * k)
            c_plus = (coord + 2) % 3
            c_minus = (coord + 1) % 3
            p2_val = b_sub(a.get((c_plus, kind, k), (0, 0)), a.get((c_minus, kind, k), (0, 0)))
            psi2_raw.append(b_div_int(b_mul(p2_val, INV_SQRT2), k))
        n1 = b_norm(psi1_raw)
        check(b_gt(n1, b_str("0.05")), "degenerate time-shift vector psi1")
        u1_vec = [b_div(x, n1) for x in psi1_raw]
        # Gram-Schmidt orthogonalize psi2 against u1
        dot12 = (0, 0)
        for i in range(N_low):
            dot12 = b_add(dot12, b_mul(u1_vec[i], psi2_raw[i]))
        psi2_orth = [b_sub(psi2_raw[i], b_mul(dot12, u1_vec[i])) for i in range(N_low)]
        n2 = b_norm(psi2_orth)
        check(b_gt(n2, b_str("0.05")), "degenerate rotation vector psi2")
        u2_vec = [b_div(x, n2) for x in psi2_orth]
        for i in range(N_low):
            H_m[i][N_low] = H_m[N_low][i] = u1_vec[i][0]
            H_r[i][N_low] = H_r[N_low][i] = u1_vec[i][1]
            H_m[i][N_low + 1] = H_m[N_low + 1][i] = u2_vec[i][0]
            H_r[i][N_low + 1] = H_r[N_low + 1][i] = u2_vec[i][1]
        for r_ex in (N_low, N_low + 1):
            for c_ex in (N_low, N_low + 1):
                H_m[r_ex][c_ex] = 0
                H_r[r_ex][c_ex] = 0

    # Residual Fourier spectrum & dual norm ||r||_{X^*}
    (rr0, ri0, re0), (rr1, ri1, re1) = fft.inverse_two_real(res_m[0], res_m[1], res_r[0], res_r[1])
    rr2, ri2, re2 = fft.inverse(res_m[2], [0] * M, res_r[2])
    tail = b_div(b_mul(b_mul_int(C_STRIP, 4), b_exp(b_mul_int(b_neg(STRIP), M // 2))), b_sub((S, 0), e_neg_s))

    err_coords, weak_coords = [], []
    for (sr, si, se) in ((rr0, ri0, re0), (rr1, ri1, re1), (rr2, ri2, re2)):
        s_all, s_wk = tail, tail
        for kb in range(M):
            mag = c_abs(((sr[kb], se), (si[kb], se)))
            s_all = b_add(s_all, mag)
            denom = 1 if kb == 0 else (kb if kb <= M - kb else M - kb)
            s_wk = b_add(s_wk, b_div_int(mag, denom))
        err_coords.append(s_all)
        weak_coords.append(s_wk)

    err_sup = b_norm(err_coords)
    weak = b_norm(weak_coords)
    check(b_lt(err_sup, b_str("1e-6")), f"residual too large: {b_to_sci_upper(err_sup)}")

    # Exact integer Neumann-series certification of U >= ||H_0^{-1}||_2
    U, neumann_defect = certify_matrix_inverse_inf_norm(H_m, H_r)

    # Infinite-tail Schur complement (D = 4 * sum_{s=1}^{N-1} d_s^{-3})
    D_sum = (0, 0)
    for d in sep:
        D_sum = b_add(D_sum, b_div((S, 0), b_mul(b_sq(d), d)))
    D = b_mul_int(D_sum, 4)
    B = b_add(coupling, b_div_int(D, (L + 1) * (pcut + 1)))
    Z = b_div_int(D, (L + 1) * (L + 1))
    S_schur = b_sub(b_sub((S, 0), Z), b_mul(U, b_sq(B)))
    check(b_gt(S_schur, (0, 0)), f"Schur complement non-positive: {b_to_sci_lower(S_schur)}")
    UB = b_mul(U, B)
    V = b_add(U, b_div(b_add((S, 0), b_sq(UB)), S_schur))

    # Banach contraction (c_inf = 21/10 => 2*c_inf = 42/10 < 5, conservative Lip = 210 * sum (d-5*rho)^-4)
    rho5 = b_mul_int(rho, 5)
    L_sum = (0, 0)
    e2_sum = (0, 0)
    for d in sep:
        check(b_gt(d, rho5), "contraction ball hits collision")
        dm = b_sub(d, rho5)
        dm2 = b_sq(dm)
        L_sum = b_add(L_sum, b_div((S, 0), b_sq(dm2)))
        e2_sum = b_add(e2_sum, b_div((S, 0), b_mul(dm2, dm)))
    Lips = b_mul_int(L_sum, 210)
    lam = b_mul(b_mul(V, Lips), rho)
    disp = b_mul(V, weak)
    self_map_num = b_add(disp, b_mul(lam, rho))
    check(b_lt(self_map_num, rho), f"contraction failed: {b_to_sci_upper(b_div(self_map_num, rho))}")
    self_map_ratio = b_div(self_map_num, rho)

    # Framed lambda_1* == lambda_2* == 0 proof across the ENTIRE contraction ball B_rho(p):
    # Test G(q*) + lam1*Psi1 + lam2*Psi2 = 0 against w1(q*) = q*' and w2(q*) = (1,1,1) x q*.
    # Exact 2x2 pairing matrix M_ij(p) = <u_i, w_j(p)>_X widened by L*rho (col 1) and 2*rho (col 2)!
    lambda_zero_proved = True
    if framed:
        w1_p = []
        w2_p = []
        for desc in order:
            coord, kind, k = desc
            # X-coordinate of p' along e_{c,kind,k} = (sqrt(2)/k) trig(kt):
            #   for cos: +k^2 * b_k / sqrt(2); for sin: -k^2 * a_k / sqrt(2)
            if kind == "c":
                w1_p.append(b_mul_int(b_mul(a.get((coord, "s", k), (0, 0)), INV_SQRT2), k * k))
            else:
                w1_p.append(b_neg(b_mul_int(b_mul(a.get((coord, "c", k), (0, 0)), INV_SQRT2), k * k)))
            # X-coordinate of (1,1,1) x p along e_{c,kind,k}: k * p2 / sqrt(2)
            c_plus = (coord + 2) % 3
            c_minus = (coord + 1) % 3
            p2_v = b_sub(a.get((c_plus, kind, k), (0, 0)), a.get((c_minus, kind, k), (0, 0)))
            w2_p.append(b_mul_int(b_mul(p2_v, INV_SQRT2), k))
        M00, M01, M10, M11 = (0, 0), (0, 0), (0, 0), (0, 0)
        for i in range(N_low):
            M00 = b_add(M00, b_mul(u1_vec[i], w1_p[i]))
            M01 = b_add(M01, b_mul(u1_vec[i], w2_p[i]))
            M10 = b_add(M10, b_mul(u2_vec[i], w1_p[i]))
            M11 = b_add(M11, b_mul(u2_vec[i], w2_p[i]))
        rad_col1 = b_hi(b_mul_int(rho, L))
        rad_col2 = b_hi(b_mul_int(rho, 2))
        M00 = b_add_rad(M00, rad_col1)
        M10 = b_add_rad(M10, rad_col1)
        M01 = b_add_rad(M01, rad_col2)
        M11 = b_add_rad(M11, rad_col2)
        detM = b_sub(b_mul(M00, M11), b_mul(M01, M10))
        check(not b_contains_zero(detM), f"framed 2x2 lambda=0 det contains zero: {b_to_dec_interval(detM, 6)}")

    # Rigorous C^0, C^1, C^2 tube bounds (||h||_inf <= 2.1 ||h||_X < 2.2 rho)
    e0 = b_div_int(b_mul_int(rho, 22), 10)
    e2 = b_add(err_sup, b_mul(b_mul_int(rho, 10), e2_sum))
    ell = b_str("0.025")
    e1 = b_add(b_mul(b_sqrt(b_div(PI, ell)), rho), b_div_int(b_mul(ell, e2), 2))

    report = {
        "N": spec["N"], "L": L, "N_low": N_low, "framed": framed,
        "lambda_zero_proved": lambda_zero_proved,
        "eta_upper": b_to_sci_upper(weak),
        "eps_sup_upper": b_to_sci_upper(err_sup),
        "neumann_defect_upper": b_to_sci_upper(neumann_defect),
        "U_upper": b_to_sci_upper(U),
        "B_upper": b_to_sci_upper(B),
        "Z_upper": b_to_sci_upper(Z),
        "S_schur_lower": b_to_sci_lower(S_schur),
        "V_upper": b_to_sci_upper(V),
        "self_map_ratio_upper": b_to_sci_upper(self_map_ratio),
        "e0_upper": b_to_sci_upper(e0),
        "e1_upper": b_to_sci_upper(e1),
        "e2_upper": b_to_sci_upper(e2),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    return (e0, e1, e2), report


# =============================================================================
# 6. Outward-Rounded Inter-Body & Inter-Track Distance + Primitive Period
# =============================================================================

def eval_track_ball(a, track_map, t_ball, der=0):
    Q, tn, td = track_map
    tau = b_div_int(b_mul_int(TWO_PI, tn), td) if tn != 0 else (0, 0)
    v = eval_poly_ball(a, b_add(t_ball, tau), der=der)
    return b_mat3_vec(Q, v)


def certify_inter_body_distance(spec, a, tube):
    """Certified open interval (d_lo, d_hi) for global simultaneous min pairwise distance."""
    e0, _, _ = tube
    M_d = 512
    # Bound ||(D_s p)'||_inf <= 2 ||p'||_inf, ||(D_s p)''||_inf <= 2 ||p''||_inf
    v_max = b_mul_int(b_norm(coord_bounds_a(a, 1)), 2)
    a_max = b_mul_int(b_norm(coord_bounds_a(a, 2)), 2)
    h = b_div_int(PI, M_d)  # half-width of cell
    best_lo = None
    best_hi = None
    for (Q, tn, td) in spec["shifts"]:
        tau = b_div_int(b_mul_int(TWO_PI, tn), td)
        for m in range(M_d):
            tc = b_div_int(b_mul_int(TWO_PI, 2 * m + 1), 2 * M_d)
            p0 = eval_poly_ball(a, tc, 0)
            p1 = b_mat3_vec(Q, eval_poly_ball(a, b_add(tc, tau), 0))
            d_vec = [b_sub(p1[c], p0[c]) for c in range(3)]
            d_n = b_norm(d_vec)
            # Lower bound on [tc - h, tc + h] via Lipschitz: d_n - h * v_max - 2 * e0
            cell_lo = b_sub(b_sub(d_n, b_mul(h, v_max)), b_mul_int(e0, 2))
            cell_hi = b_add(d_n, b_mul_int(e0, 2))
            if best_hi is None or b_lt(cell_hi, best_hi):
                best_hi = cell_hi
            if best_lo is None or b_lt(cell_lo, best_lo):
                # Subdivide if close to best_hi
                if b_gt(cell_lo, (0, 0)) and (best_lo is not None and b_gt(cell_lo, best_lo)):
                    continue
                # Refine cell into 8 sub-cells for tight interval
                h8 = b_div_int(h, 8)
                sub_lo = None
                for k in range(8):
                    ts = b_add(b_sub(tc, h), b_mul_int(h8, 2 * k + 1))
                    sp0 = eval_poly_ball(a, ts, 0)
                    sp1 = b_mat3_vec(Q, eval_poly_ball(a, b_add(ts, tau), 0))
                    sd = b_norm([b_sub(sp1[c], sp0[c]) for c in range(3)])
                    sl = b_sub(b_sub(sd, b_mul(h8, v_max)), b_mul_int(e0, 2))
                    sh = b_add(sd, b_mul_int(e0, 2))
                    if b_lt(sh, best_hi):
                        best_hi = sh
                    if sub_lo is None or b_lt(sl, sub_lo):
                        sub_lo = sl
                if best_lo is None or b_lt(sub_lo, best_lo):
                    best_lo = sub_lo
    check(best_lo is not None and b_gt(best_lo, (0, 0)), "inter-body distance failed > 0")
    return b_to_dec_interval(b_hull((b_lo(best_lo), 0), (b_hi(best_hi), 0)), digits=8), best_lo


def certify_inter_track_and_gauss(spec, a, tube):
    """
    192-bit outward-rounded adaptive-quadtree Darboux box proof over [0, 2*pi]^2
    for EVERY pair of distinct components (ca < cb):
      1. Proves strict inter-track distance lower bound d_track_lo > 0 across
         the ENTIRE contraction ball (disjoint embedded spatial curves!).
      2. Encloses the exact Gauss linking integral lk(ca, cb) within radius < 0.25,
         proving the EXACT INTEGER linking number across the ENTIRE contraction ball!
    """
    e0, e1, _ = tube
    C = spec["n_tracks"]
    tmaps = spec["track_maps"]
    v1_max = b_norm(coord_bounds_a(a, 1))
    a1_max = b_norm(coord_bounds_a(a, 2))
    v_tube_max = b_add(v1_max, e1)
    four_pi = b_mul_int(PI, 4)

    # Precompute coarse grid points on [0, 2*pi) for fast initial quadtree cells
    G = 64
    h0 = b_div_int(PI, G)  # half-width of initial cell (width = 2*pi/G)
    # Cache midpoints for each component
    cache = {}
    def get_track_box(c_idx, t_mid, half_w):
        # Enclose q_c([t_mid - half_w, t_mid + half_w]) and q_c'([t_mid - half_w, t_mid + half_w])
        # using midpoint value + Lipschitz rad (v1_max * half_w + e0) & (a1_max * half_w + e1)!
        key = (c_idx, t_mid[0], half_w[0])
        if key in cache:
            return cache[key]
        r_m = eval_track_ball(a, tmaps[c_idx], t_mid, 0)
        v_m = eval_track_ball(a, tmaps[c_idx], t_mid, 1)
        rr = b_hi(b_add(b_mul(v1_max, half_w), e0))
        vr = b_hi(b_add(b_mul(a1_max, half_w), e1))
        rb = [b_add_rad(r_m[k], rr) for k in range(3)]
        vb = [b_add_rad(v_m[k], vr) for k in range(3)]
        cache[key] = (rb, vb)
        return rb, vb

    lk_int_mat = [[0] * C for _ in range(C)]
    lk_iv_mat = {}
    min_track_lo = None
    total_cells = 0

    # Target per-pair max integral radius: 0.18 (strictly < 0.25 => unique integer!)
    # Cell tolerance: split any cell whose integral radius > 0.12 / (G*G) OR whose d_box <= 0!
    cell_rad_thresh = b_div_int(b_str("0.10"), G * G)
    cell_area_0 = b_sq(b_mul_int(h0, 2))

    for ca in range(C):
        for cb in range(ca + 1, C):
            stack = []
            for i in range(G):
                u_m = b_div_int(b_mul_int(TWO_PI, 2 * i + 1), 2 * G)
                for j in range(G):
                    v_m = b_div_int(b_mul_int(TWO_PI, 2 * j + 1), 2 * G)
                    stack.append((u_m, v_m, h0, 0))
            lk_sum = (0, 0)
            pair_d_lo = None
            while stack:
                u_m, v_m, hw, depth = stack.pop()
                ra, va = get_track_box(ca, u_m, hw)
                rb, vb = get_track_box(cb, v_m, hw)
                dx, dy, dz = b_sub(ra[0], rb[0]), b_sub(ra[1], rb[1]), b_sub(ra[2], rb[2])
                r2 = b_add(b_add(b_sq(dx), b_sq(dy)), b_sq(dz))
                r2_lo = b_lo(r2)
                if r2_lo <= 0:
                    check(depth < 6, f"inter-track separation hit 0 on pair ({ca},{cb})")
                    hw2 = b_div_int(hw, 2)
                    for du in (-1, 1):
                        for dv in (-1, 1):
                            stack.append((b_add(u_m, b_mul_int(hw2, du)), b_add(v_m, b_mul_int(hw2, dv)), hw2, depth + 1))
                    continue
                d_box = b_sqrt(r2)
                # Split early if d_box is wide relative to its midpoint (avoids wide-interval overestimation!)
                if depth < 6 and (d_box[0] - d_box[1] <= 0 or d_box[0] < 3 * d_box[1]):
                    hw2 = b_div_int(hw, 2)
                    for du in (-1, 1):
                        for dv in (-1, 1):
                            stack.append((b_add(u_m, b_mul_int(hw2, du)), b_add(v_m, b_mul_int(hw2, dv)), hw2, depth + 1))
                    continue
                # Exact strictly-positive endpoint product for 4*pi * r^2 * r (ZERO centered-ball wrapping!)
                denom = b_mul_pos(four_pi, b_mul_pos(r2, d_box))
                if b_lo(denom) <= 0:
                    check(depth < 7, f"inter-track denom hit 0 on pair ({ca},{cb})")
                    hw2 = b_div_int(hw, 2)
                    for du in (-1, 1):
                        for dv in (-1, 1):
                            stack.append((b_add(u_m, b_mul_int(hw2, du)), b_add(v_m, b_mul_int(hw2, dv)), hw2, depth + 1))
                    continue
                # Compute Gauss integrand box: det(d, va, vb) / (4*pi * d^3) * (2*hw)^2
                cx = b_sub(b_mul(va[1], vb[2]), b_mul(va[2], vb[1]))
                cy = b_sub(b_mul(va[2], vb[0]), b_mul(va[0], vb[2]))
                cz = b_sub(b_mul(va[0], vb[1]), b_mul(va[1], vb[0]))
                det = b_add(b_add(b_mul(dx, cx), b_mul(dy, cy)), b_mul(dz, cz))
                area = b_sq(b_mul_int(hw, 2))
                contrib = b_mul(b_div(det, denom), area)
                # Split if radius too wide and depth < 5
                if depth < 5 and contrib[1] > (cell_rad_thresh[0] >> (2 * depth)):
                    hw2 = b_div_int(hw, 2)
                    for du in (-1, 1):
                        for dv in (-1, 1):
                            stack.append((b_add(u_m, b_mul_int(hw2, du)), b_add(v_m, b_mul_int(hw2, dv)), hw2, depth + 1))
                    continue
                lk_sum = b_add(lk_sum, contrib)
                total_cells += 1
                if pair_d_lo is None or b_lt(d_box, pair_d_lo):
                    pair_d_lo = d_box
            # Verify lk_sum strictly encloses a unique integer (rad < 0.25)
            lk_f = b_to_float(lk_sum)
            lk_n = int(round(lk_f))
            lo_need = b_sub(b_int(lk_n), b_str("0.35"))
            hi_need = b_add(b_int(lk_n), b_str("0.35"))
            check(b_gt(lk_sum, lo_need) and b_lt(lk_sum, hi_need),
                  f"Gauss linking enclosure too wide for ({ca},{cb}): {b_to_dec_interval(lk_sum, 4)}")
            lk_int_mat[ca][cb] = lk_int_mat[cb][ca] = lk_n
            lk_iv_mat[f"{ca}_{cb}"] = b_to_dec_interval(lk_sum, 5)
            if min_track_lo is None or b_lt(pair_d_lo, min_track_lo):
                min_track_lo = pair_d_lo

    check(min_track_lo is not None and b_gt(min_track_lo, (0, 0)), "inter-track dist failed > 0")
    return {
        "lk_int": lk_int_mat,
        "lk_intervals": lk_iv_mat,
        "min_track_dist_lower": b_to_dec_interval((b_lo(min_track_lo), 0), 6)[0],
        "quadtree_cells": total_cells,
    }


# =============================================================================
# 7. Ball-Certified 2D Krawczyk Crossing-Box + Global Sweep-Line + Exact Jones!
# =============================================================================

def _poly_mul_int(p, q):
    res = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = k1 + k2
            nv = res.get(k, 0) + v1 * v2
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def _poly_pow_int(p, e):
    res, base = {0: 1}, dict(p)
    while e > 0:
        if e & 1:
            res = _poly_mul_int(res, base)
        base = _poly_mul_int(base, base)
        e >>= 1
    return res


def kauffman_bracket_pd(pd_crossings, n_arcs, n_free_loops=0):
    m = len(pd_crossings)
    check(m <= 16, f"too many crossings for exact state sum: {m}")
    delta = {-2: -1, 2: -1}
    if m == 0:
        return {0: 1} if n_free_loops <= 1 else _poly_pow_int(delta, n_free_loops - 1)
    dpows = [{0: 1}]
    for _ in range(m + n_free_loops + 3):
        dpows.append(_poly_mul_int(dpows[-1], delta))
    total = {}
    for mask in range(1 << m):
        par = list(range(n_arcs))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        a_cnt = 0
        for idx in range(m):
            a, b, c, d = pd_crossings[idx]
            if (mask >> idx) & 1:
                ra, rd = find(a), find(d)
                if ra != rd:
                    par[ra] = rd
                rb, rc = find(b), find(c)
                if rb != rc:
                    par[rb] = rc
            else:
                a_cnt += 1
                ra, rb = find(a), find(b)
                if ra != rb:
                    par[ra] = rb
                rc, rd = find(c), find(d)
                if rc != rd:
                    par[rc] = rd
        nl = len({find(i) for i in range(n_arcs)}) + n_free_loops
        ae = 2 * a_cnt - m
        for k, v in dpows[nl - 1].items():
            ek = k + ae
            nv = total.get(ek, 0) + v
            if nv == 0:
                total.pop(ek, None)
            else:
                total[ek] = nv
    return total


def jones_from_pd(pd_crossings, n_arcs, writhe, n_free_loops=0):
    br = kauffman_bracket_pd(pd_crossings, n_arcs, n_free_loops)
    shift = -3 * writhe
    sgn = -1 if (writhe % 2 != 0) else 1
    return tuple(sorted((-(k + shift), sgn * v) for k, v in br.items()))


def eval_jones_at_minus_one(jones_t4):
    """
    Evaluate V_L(-1) for integer-power Jones polynomials (3-component links!):
    t^{1/4} at t = -1 -> t = -1 => k must be multiple of 4, (-1)^{k/4}!
    A split link has (t^{1/2} + t^{-1/2}) = (i - i) = 0 factor, so V_L(-1) != 0
    is an EXACT ALGEBRAIC PROOF OF NON-SPLITTABILITY!
    """
    val = 0
    for k, c in jones_t4:
        check(k % 4 == 0, "non-integer t exponent in V(-1) check")
        val += c * (1 if ((k // 4) % 2 == 0) else -1)
    return val


def exact_proj_basis_ball(u_rat):
    """Build exact 192-bit orthonormal basis (ex, ey, ez) from rational unit vector u_rat."""
    ez = [b_rat(n, d) for n, d in u_rat]
    # Check unit norm
    en = b_norm(ez)
    ez = [b_div(x, en) for x in ez]
    ref = ((S, 0), (0, 0), (0, 0)) if b_lt(b_abs(ez[0]), b_str("0.8")) else ((0, 0), (S, 0), (0, 0))
    ex_raw = (
        b_sub(b_mul(ref[1], ez[2]), b_mul(ref[2], ez[1])),
        b_sub(b_mul(ref[2], ez[0]), b_mul(ref[0], ez[2])),
        b_sub(b_mul(ref[0], ez[1]), b_mul(ref[1], ez[0])),
    )
    exn = b_norm(ex_raw)
    ex = tuple(b_div(x, exn) for x in ex_raw)
    ey = (
        b_sub(b_mul(ez[1], ex[2]), b_mul(ez[2], ex[1])),
        b_sub(b_mul(ez[2], ex[0]), b_mul(ez[0], ex[2])),
        b_sub(b_mul(ez[0], ex[1]), b_mul(ez[1], ex[0])),
    )
    return ex, ey, tuple(ez)


def certify_link_diagram_and_jones(spec, a, tube, track_offsets=None, flip_crossing_idx=None):
    """
    100% RIGOROUS 192-bit outward-rounded topological link proof across the
    ENTIRE contraction ball (e0, e1, e2):
      1. Untrusted center crossing discovery in exact rational projection (ex, ey, ez).
      2. 192-bit 2D Krawczyk contraction box K(B) subset int(B) around every
         crossing proving existence, uniqueness, strict transversality (det != 0),
         and strict vertical height separation (z_over > z_under) across the ENTIRE ball!
      3. Global outward-rounded sweep-line exclusion over all cell pairs outside
         the certified Krawczyk boxes (including t=0 == 2*pi seam & near-diagonal
         monotonicity via ball velocity dot products!).
      4. Exact integer Kauffman bracket & Jones polynomial V_L(t), component
         unknot verification (V_K(t) == 1), and V_L(-1) != 0 non-splittability proof!
    Optional adversarial hooks (used ONLY by negative controls!):
      - track_offsets: list of 3D ball shift vectors added to each track (NC3 split control)
      - flip_crossing_idx: invert over/under at crossing index (NC2 reversed crossing control)
    """
    e0, e1, e2 = tube
    C = spec["n_tracks"]
    tmaps = spec["track_maps"]
    ex, ey, ez = exact_proj_basis_ball(spec["proj_dir_rat"])
    ex_f = [b_to_float(x) for x in ex]
    ey_f = [b_to_float(x) for x in ey]
    ez_f = [b_to_float(x) for x in ez]

    # Float helper for UNTRUSTED hint discovery only
    a_float = {k: b_to_float(v) for k, v in a.items()}
    tmaps_f = [([[b_to_float(Q[r][c]) for c in range(3)] for r in range(3)], 2.0 * math.pi * tn / td)
               for (Q, tn, td) in tmaps]
    offs_f = [[b_to_float(track_offsets[c][k]) for k in range(3)] for c in range(C)] if track_offsets else [[0.0, 0.0, 0.0] for _ in range(C)]

    def proj_f(c_idx, t):
        Q, tau = tmaps_f[c_idx]
        tt = t + tau
        r = [0.0, 0.0, 0.0]
        v = [0.0, 0.0, 0.0]
        for (coord, kind, k), val in a_float.items():
            if k == 0:
                r[coord] += val
            else:
                ck, sk = math.cos(k * tt), math.sin(k * tt)
                if kind == "c":
                    r[coord] += val * ck
                    v[coord] -= k * val * sk
                else:
                    r[coord] += val * sk
                    v[coord] += k * val * ck
        rq = [sum(Q[i][j] * r[j] for j in range(3)) + offs_f[c_idx][i] for i in range(3)]
        vq = [sum(Q[i][j] * v[j] for j in range(3)) for i in range(3)]
        px = sum(rq[i] * ex_f[i] for i in range(3))
        py = sum(rq[i] * ey_f[i] for i in range(3))
        pz = sum(rq[i] * ez_f[i] for i in range(3))
        vx = sum(vq[i] * ex_f[i] for i in range(3))
        vy = sum(vq[i] * ey_f[i] for i in range(3))
        return px, py, pz, vx, vy

    # Step 1: Untrusted crossing discovery
    P_hint = 200
    dt_h = 2.0 * math.pi / P_hint
    samps = [[proj_f(c, i * dt_h) for i in range(P_hint)] for c in range(C)]
    hints = []
    for c1 in range(C):
        p1 = samps[c1]
        for i in range(P_hint):
            i2 = (i + 1) % P_hint
            ax_, ay_, bx_, by_ = p1[i][0], p1[i][1], p1[i2][0], p1[i2][1]
            for c2 in range(c1, C):
                p2 = samps[c2]
                js = i + 2 if c2 == c1 else 0
                for j in range(js, P_hint):
                    if c2 == c1 and i == 0 and j == P_hint - 1:
                        continue
                    j2 = (j + 1) % P_hint
                    cx_, cy_, dx_, dy_ = p2[j][0], p2[j][1], p2[j2][0], p2[j2][1]
                    if max(cx_, dx_) < min(ax_, bx_) or min(cx_, dx_) > max(ax_, bx_):
                        continue
                    if max(cy_, dy_) < min(ay_, by_) or min(cy_, dy_) > max(ay_, by_):
                        continue
                    ux, uy, vx, vy = bx_ - ax_, by_ - ay_, dx_ - cx_, dy_ - cy_
                    det = ux * (-vy) - uy * (-vx)
                    if abs(det) < 1e-12:
                        continue
                    rx, ry = cx_ - ax_, cy_ - ay_
                    sv = (rx * (-vy) - ry * (-vx)) / det
                    uv = (ux * ry - uy * rx) / det
                    if -1e-3 <= sv <= 1.0 + 1e-3 and -1e-3 <= uv <= 1.0 + 1e-3:
                        t1 = ((i + sv) * dt_h) % (2.0 * math.pi)
                        t2 = ((j + uv) * dt_h) % (2.0 * math.pi)
                        ok_n = False
                        for _ in range(14):
                            x1, y1, z1, vx1, vy1 = proj_f(c1, t1)
                            x2, y2, z2, vx2, vy2 = proj_f(c2, t2)
                            fx, fy = x1 - x2, y1 - y2
                            if abs(fx) + abs(fy) < 1e-13:
                                ok_n = True
                                break
                            jd = vx1 * (-vy2) - vy1 * (-vx2)
                            if abs(jd) < 1e-12:
                                break
                            t1 = (t1 - (fx * (-vy2) - fy * (-vx2)) / jd) % (2.0 * math.pi)
                            t2 = (t2 - (vx1 * fy - vy1 * fx) / jd) % (2.0 * math.pi)
                        if not ok_n:
                            continue
                        if c1 == c2 and min(abs(t1 - t2), 2.0 * math.pi - abs(t1 - t2)) < 2.0 * dt_h:
                            continue
                        dup = any(
                            (hc[0] == c1 and hc[2] == c2 and min(abs(hc[1] - t1), 2 * math.pi - abs(hc[1] - t1)) < 1e-3 and min(abs(hc[3] - t2), 2 * math.pi - abs(hc[3] - t2)) < 1e-3) or
                            (hc[0] == c2 and hc[2] == c1 and min(abs(hc[1] - t2), 2 * math.pi - abs(hc[1] - t2)) < 1e-3 and min(abs(hc[3] - t1), 2 * math.pi - abs(hc[3] - t1)) < 1e-3)
                            for hc in hints
                        )
                        if not dup:
                            hints.append((c1, t1, c2, t2))

    # Step 2: 192-bit Outward-Rounded 2D Krawczyk Verification of EVERY Crossing!
    def b_dot3(u, v):
        return b_add(b_add(b_mul(u[0], v[0]), b_mul(u[1], v[1])), b_mul(u[2], v[2]))

    def proj_ball(c_idx, t_b, der=0):
        vec = eval_track_ball(a, tmaps[c_idx], t_b, der=der)
        if der == 0 and track_offsets is not None:
            vec = tuple(b_add(vec[k], track_offsets[c_idx][k]) for k in range(3))
        return b_dot3(vec, ex), b_dot3(vec, ey), b_dot3(vec, ez)

    v1_max = b_norm(coord_bounds_a(a, 1))
    a1_max = b_norm(coord_bounds_a(a, 2))
    w_box = b_str("0.002")  # half-width of Krawczyk box in time
    cert_boxes = []  # list of dicts with certified (c1, t1_b, c2, t2_b, over_is_1, sign, z_gap_lo)

    for cid, (c1, t1_f, c2, t2_f) in enumerate(hints):
        t1_c = (b_float_exact(t1_f)[0], 0)
        t2_c = (b_float_exact(t2_f)[0], 0)
        # Midpoint value F(t_c) including tube error +-e0 on each projected coord
        x1c, y1c, z1c = proj_ball(c1, t1_c, 0)
        x2c, y2c, z2c = proj_ball(c2, t2_c, 0)
        Fx_c = b_add_rad(b_sub(x1c, x2c), 2 * b_hi(e0))
        Fy_c = b_add_rad(b_sub(y1c, y2c), 2 * b_hi(e0))
        # Box velocity enclosures on [t_c - w_box, t_c + w_box] including tube error +-e1 and MVT +-a1_max*w
        vx1m, vy1m, _ = proj_ball(c1, t1_c, 1)
        vx2m, vy2m, _ = proj_ball(c2, t2_c, 1)
        v_rad = b_hi(b_add(b_mul(a1_max, w_box), e1))
        J00 = b_add_rad(vx1m, v_rad)
        J10 = b_add_rad(vy1m, v_rad)
        J01 = b_neg(b_add_rad(vx2m, v_rad))
        J11 = b_neg(b_add_rad(vy2m, v_rad))
        detJ = b_sub(b_mul(J00, J11), b_mul(J01, J10))
        check(not b_contains_zero(detJ), f"crossing {cid} not transverse")
        # Midpoint inverse C ~ J_mid^{-1} (exact 2x2 ball inverse at midpoint!)
        det_m = b_sub(b_mul(vx1m, b_neg(vy2m)), b_mul(b_neg(vx2m), vy1m))
        C00 = b_div(b_neg(vy2m), det_m)
        C01 = b_div(vx2m, det_m)
        C10 = b_div(b_neg(vy1m), det_m)
        C11 = b_div(vx1m, det_m)
        # Krawczyk operator K(B) - t_c = -C F(t_c) + (I - C J(B)) * [-w, +w]^2
        cf0 = b_add(b_mul(C00, Fx_c), b_mul(C01, Fy_c))
        cf1 = b_add(b_mul(C10, Fx_c), b_mul(C11, Fy_c))
        M00 = b_sub((S, 0), b_add(b_mul(C00, J00), b_mul(C01, J10)))
        M01 = b_neg(b_add(b_mul(C00, J01), b_mul(C01, J11)))
        M10 = b_neg(b_add(b_mul(C10, J00), b_mul(C11, J10)))
        M11 = b_sub((S, 0), b_add(b_mul(C10, J01), b_mul(C11, J11)))
        k0_max = b_add(b_abs(cf0), b_mul(b_add(b_abs(M00), b_abs(M01)), w_box))
        k1_max = b_add(b_abs(cf1), b_mul(b_add(b_abs(M10), b_abs(M11)), w_box))
        check(b_lt(k0_max, w_box) and b_lt(k1_max, w_box), f"Krawczyk contraction failed at crossing {cid}")
        # Height separation across the entire box!
        z_rad = b_hi(b_add(b_mul(v1_max, w_box), e0))
        z1_box = b_add_rad(z1c, z_rad)
        z2_box = b_add_rad(z2c, z_rad)
        dz = b_sub(z1_box, z2_box)
        check(not b_contains_zero(dz), f"crossing {cid} height gap contains zero")
        over_is_1 = b_gt(dz, (0, 0))
        if flip_crossing_idx is not None and cid == flip_crossing_idx:
            over_is_1 = not over_is_1
        # Exact crossing sign from box velocities (v_over x v_under)
        vx1_b, vy1_b = J00, J10
        vx2_b, vy2_b = b_neg(J01), b_neg(J11)
        if over_is_1:
            cross_ou = b_sub(b_mul(vx1_b, vy2_b), b_mul(vy1_b, vx2_b))
        else:
            cross_ou = b_sub(b_mul(vx2_b, vy1_b), b_mul(vy2_b, vx1_b))
        check(not b_contains_zero(cross_ou), f"crossing {cid} sign ambiguous")
        sign = 1 if b_gt(cross_ou, (0, 0)) else -1
        cert_boxes.append({
            "cid": cid, "c1": c1, "t1_c": t1_c, "c2": c2, "t2_c": t2_c,
            "t1_f": t1_f, "t2_f": t2_f,
            "over_is_1": over_is_1, "sign": sign,
            "z_gap_lo": b_to_sci_lower(b_abs(dz)),
            "vx1_f": b_to_float(vx1m), "vy1_f": b_to_float(vy1m),
            "vx2_f": b_to_float(vx2m), "vy2_f": b_to_float(vy2m),
        })

    # Step 3: Global Outward-Rounded Sweep-Line Exclusion Outside Certified Boxes
    # (Covers ALL cell pairs including seam t=0 == 2*pi and near-diagonal monotonicity!)
    M_sw = 512
    h_sw = b_div_int(PI, M_sw)
    r_sw_rad = b_hi(b_add(b_mul(v1_max, h_sw), e0))
    v_sw_rad = b_hi(b_add(b_mul(a1_max, h_sw), e1))
    cells = []
    for c in range(C):
        cc = []
        for i in range(M_sw):
            tm = b_div_int(b_mul_int(TWO_PI, 2 * i + 1), 2 * M_sw)
            px, py, _ = proj_ball(c, tm, 0)
            vx, vy, _ = proj_ball(c, tm, 1)
            bx = b_add_rad(px, r_sw_rad)
            by = b_add_rad(py, r_sw_rad)
            bvx = b_add_rad(vx, v_sw_rad)
            bvy = b_add_rad(vy, v_sw_rad)
            cc.append((tm, bx, by, bvx, bvy))
        cells.append(cc)

    def ang_dist_ball(t1_b, t2_b):
        df = b_abs(b_sub(t1_b, t2_b))
        df2 = b_abs(b_sub(TWO_PI, df))
        return df if b_lt(df, df2) else df2

    def pair_inside_cert_box(c1, tm1, c2, tm2, hw_cell):
        # Strictly inside Krawczyk box [t_c - w_box, t_c + w_box] if |tm - t_c| + hw_cell <= w_box!
        for cb in cert_boxes:
            if cb["c1"] == c1 and cb["c2"] == c2:
                if b_le(b_add(ang_dist_ball(tm1, cb["t1_c"]), hw_cell), w_box) and \
                   b_le(b_add(ang_dist_ball(tm2, cb["t2_c"]), hw_cell), w_box):
                    return True
            if cb["c1"] == c2 and cb["c2"] == c1:
                if b_le(b_add(ang_dist_ball(tm1, cb["t2_c"]), hw_cell), w_box) and \
                   b_le(b_add(ang_dist_ball(tm2, cb["t1_c"]), hw_cell), w_box):
                    return True
        return False

    def boxes_disjoint_2d(bx1, by1, bx2, by2):
        return b_lt(bx1, bx2) or b_lt(bx2, bx1) or b_lt(by1, by2) or b_lt(by2, by1)

    def exclude_pair_recursive(c1, t1m, c2, t2m, hw, depth):
        if pair_inside_cert_box(c1, t1m, c2, t2m, hw):
            return
        px1, py1, _ = proj_ball(c1, t1m, 0)
        px2, py2, _ = proj_ball(c2, t2m, 0)
        rr = b_hi(b_add(b_mul(v1_max, hw), e0))
        bx1, by1 = b_add_rad(px1, rr), b_add_rad(py1, rr)
        bx2, by2 = b_add_rad(px2, rr), b_add_rad(py2, rr)
        if boxes_disjoint_2d(bx1, by1, bx2, by2):
            return
        check(depth < 10, f"unexplained crossing / overlap outside certified boxes ({c1},{c2})")
        hw2 = b_div_int(hw, 2)
        for d1 in (-1, 1):
            for d2 in (-1, 1):
                exclude_pair_recursive(c1, b_add(t1m, b_mul_int(hw2, d1)),
                                       c2, b_add(t2m, b_mul_int(hw2, d2)), hw2, depth + 1)

    # Check same-component near-arc monotonicity (covers same-cell, adjacent, AND t=0==2*pi seam!)
    near_rad = 1  # cells within cyclic index distance <= 1 (arc width 0.012 rad)
    for c in range(C):
        cc = cells[c]
        for i in range(M_sw):
            for off in range(0, near_rad + 1):
                j = (i + off) % M_sw
                # Check arc monotonicity: dot(v_box(i), v_box(j)) > 0 on the union arc -> injective!
                # Even stronger: if v_box(i) . v_box(k) > 0 for all k in [i..j], projection along
                # v_mid(i) is strictly monotone across the ENTIRE arc from cell i to cell j!
                dot_v = b_add(b_mul(cc[i][3], cc[j][3]), b_mul(cc[i][4], cc[j][4]))
                check(b_gt(dot_v, (0, 0)), f"near-arc/seam monotonicity failed comp={c} i={i} off={off}")

    # Check all remaining cell pairs (both intra-component beyond near_rad and all inter-component)
    sweep_splits = 0
    for c1 in range(C):
        cc1 = cells[c1]
        for c2 in range(c1, C):
            cc2 = cells[c2]
            for i in range(M_sw):
                tm1, bx1, by1, _, _ = cc1[i]
                j_start = i + 1 if c2 == c1 else 0
                for j in range(j_start, M_sw):
                    if c2 == c1:
                        cdist = min(j - i, M_sw - (j - i))
                        if cdist <= near_rad:
                            continue
                    tm2, bx2, by2, _, _ = cc2[j]
                    if boxes_disjoint_2d(bx1, by1, bx2, by2):
                        continue
                    sweep_splits += 1
                    exclude_pair_recursive(c1, tm1, c2, tm2, h_sw, 0)

    # Step 4: Assemble Exact PD Code & Exact Integer Jones Polynomial!
    events = [[] for _ in range(C)]
    for cb in cert_boxes:
        cid = cb["cid"]
        if cb["over_is_1"]:
            events[cb["c1"]].append((cb["t1_c"], cid, "over"))
            events[cb["c2"]].append((cb["t2_c"], cid, "under"))
        else:
            events[cb["c2"]].append((cb["t2_c"], cid, "over"))
            events[cb["c1"]].append((cb["t1_c"], cid, "under"))

    # Verify strict separation of consecutive crossing boxes along each component!
    arc_id = 0
    free_loops = 0
    c_arcs = {}
    two_w = b_mul_int(w_box, 2)
    for c in range(C):
        ev = sorted(events[c], key=lambda x: x[0][0])
        mc = len(ev)
        if mc == 0:
            free_loops += 1
            continue
        for idx in range(mc):
            if mc > 1:
                nxt = (idx + 1) % mc
                gap = b_sub(ev[nxt][0], ev[idx][0]) if nxt > idx else b_add(b_sub(TWO_PI, ev[idx][0]), ev[nxt][0])
                check(b_gt(gap, two_w), f"crossing boxes overlap on comp {c}")
        base = arc_id
        arc_id += mc
        for idx, (_, cid, role) in enumerate(ev):
            c_arcs.setdefault(cid, {})[role] = (base + ((idx - 1) % mc), base + idx)

    pd_list = []
    writhe = 0
    for cb in cert_boxes:
        cid = cb["cid"]
        writhe += cb["sign"]
        in_u, out_u = c_arcs[cid]["under"]
        in_o, out_o = c_arcs[cid]["over"]
        if cb["over_is_1"]:
            vox, voy, vux, vuy = cb["vx1_f"], cb["vy1_f"], cb["vx2_f"], cb["vy2_f"]
        else:
            vox, voy, vux, vuy = cb["vx2_f"], cb["vy2_f"], cb["vx1_f"], cb["vy1_f"]
        # Exact CCW order around crossing is UNIQUELY determined by certified sign (cross_ou > 0 vs < 0):
        #   If sign == +1 (over crosses under right-to-left): CCW order is (in_u, out_o, out_u, in_o)!
        #   If sign == -1 (over crosses under left-to-right): CCW order is (in_u, in_o, out_u, out_o)!
        # Cross-check with polar angles for zero sign-convention doubt!
        pd_exact = (in_u, out_o, out_u, in_o) if cb["sign"] == 1 else (in_u, in_o, out_u, out_o)
        ang0 = math.atan2(-vuy, -vux)
        rays = sorted([
            (0.0, in_u),
            ((math.atan2(vuy, vux) - ang0) % (2.0 * math.pi), out_u),
            ((math.atan2(-voy, -vox) - ang0) % (2.0 * math.pi), in_o),
            ((math.atan2(voy, vox) - ang0) % (2.0 * math.pi), out_o),
        ], key=lambda x: x[0])
        check(tuple(x[1] for x in rays) == pd_exact, "PD ray order mismatch")
        pd_list.append(pd_exact)

    jones_t4 = jones_from_pd(pd_list, arc_id, writhe, n_free_loops=free_loops)

    # Also certify every individual component is an unknot (extract single-component sub-diagram)!
    comp_unknot = []
    for c in range(C):
        sub_c = [cb for cb in cert_boxes if cb["c1"] == c and cb["c2"] == c]
        if not sub_c:
            comp_unknot.append(True)
        else:
            sub_ev = []
            for cb in sub_c:
                if cb["over_is_1"]:
                    sub_ev.append((cb["t1_c"], cb["cid"], "over"))
                    sub_ev.append((cb["t2_c"], cb["cid"], "under"))
                else:
                    sub_ev.append((cb["t2_c"], cb["cid"], "over"))
                    sub_ev.append((cb["t1_c"], cb["cid"], "under"))
            sub_ev.sort(key=lambda x: x[0][0])
            ms = len(sub_ev)
            sa = {}
            for idx, (_, cid, role) in enumerate(sub_ev):
                sa.setdefault(cid, {})[role] = ((idx - 1) % ms, idx)
            spd, sw = [], 0
            for cb in sub_c:
                sw += cb["sign"]
                iu, ou = sa[cb["cid"]]["under"]
                io, oo = sa[cb["cid"]]["over"]
                spd.append((iu, oo, ou, io) if cb["sign"] == 1 else (iu, io, ou, oo))
            comp_unknot.append(jones_from_pd(spd, ms, sw, 0) == ((0, 1),))

    return {
        "n_crossings": len(cert_boxes),
        "writhe": writhe,
        "min_z_gap_lower": min((cb["z_gap_lo"] for cb in cert_boxes), default="none"),
        "sweep_splits": sweep_splits,
        "pd_code": [list(x) for x in pd_list],
        "jones_t4": [list(x) for x in jones_t4],
        "components_unknotted": comp_unknot,
    }


def certify_primitive_period(a, tube):
    """Ball-certified primitive period 2*pi: check gcd of strictly nonzero Fourier frequencies == 1."""
    e0, _, _ = tube
    nz_freqs = set()
    for (coord, kind, k), val in a.items():
        if k >= 1 and b_gt(b_abs(val), b_mul_int(e0, 4)):
            nz_freqs.add(k)
    g = 0
    for k in nz_freqs:
        g = math.gcd(g, k)
    check(g == 1, f"primitive_period_gcd != 1: {g}")
    return g


# =============================================================================
# 8. Outward-Rounded Interval Variational Floquet Instability Certifier (Cert A)
#    + Independent Time-Domain Taylor ODE Corroboration
# =============================================================================

def certify_floquet_instability_ball(spec, a, tube, steps=64):
    """
    Rigorous outward-rounded 96-bit integer-interval variational propagator over
    [0, 2*pi] using centered-midpoint degree-12 Taylor jets + exact symplectic
    half-step inversion (-J F_-^T J) F_+ + complex-disk Cauchy truncation bound
    + exact Duhamel orbit-tube perturbation bound along the proven C^0 tube!
    Certifies linear Floquet instability via Cert A: |tr(M)| > 6*N strictly.
    Returns verdict in {'UNSTABLE_CERTIFIED', 'INCONCLUSIVE'}.
    """
    N = spec["N"]
    d3 = 3 * N
    d6 = 6 * N
    e0, _, _ = tube
    tmaps = spec["track_maps"]
    n_per = spec["n_per_track"]
    body_maps = []
    for c in range(spec["n_tracks"]):
        Qc, tn, td = tmaps[c]
        for m in range(n_per):
            f_tau = Fraction(tn, td) + Fraction(m, n_per)
            f_tau = f_tau - int(f_tau)
            body_maps.append((Qc, f_tau.numerator, f_tau.denominator))

    PF = 96
    SF = 1 << PF
    sh_down = P - PF
    K_ord = 14

    def b_to_f96(b):
        return (b[0] >> sh_down, ((b[1] + (1 << sh_down) - 1) >> sh_down) + 2)

    def f96_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def f96_sub(x, y):
        return (x[0] - y[0], x[1] + y[1])

    def f96_mul(x, y):
        m = (x[0] * y[0]) >> PF
        r = ((abs(x[0]) * y[1] + abs(y[0]) * x[1] + x[1] * y[1]) >> PF) + 2
        return (m, r)

    def f96_div(x, y):
        am2 = abs(y[0])
        lo2 = am2 - y[1]
        if lo2 <= 0:
            return None
        q = (x[0] << PF) // y[0]
        r = (((x[1] * am2 + abs(x[0]) * y[1]) << PF) // (lo2 * am2)) + 2
        return (q, r)

    def f96_div_int(x, k):
        return (x[0] // k, (x[1] + k - 1) // k + 1)

    def f96_sqrt(x):
        lo = x[0] - x[1]
        if lo < 0:
            return None
        s_lo = math.isqrt(lo << PF)
        hi_s = (x[0] + x[1]) << PF
        s_hi = math.isqrt(hi_s)
        if s_hi * s_hi < hi_s:
            s_hi += 1
        mid = (s_lo + s_hi) >> 1
        return (mid, s_hi - mid)

    def mr_mul(Am, Ar, Bm, Br):
        Cm = [[0] * d6 for _ in range(d6)]
        Cr = [[0] * d6 for _ in range(d6)]
        for i in range(d6):
            Ami, Ari = Am[i], Ar[i]
            Cmi, Cri = Cm[i], Cr[i]
            for k in range(d6):
                am, ar = Ami[k], Ari[k]
                if am == 0 and ar == 0:
                    continue
                aam = -am if am < 0 else am
                Bmk, Brk = Bm[k], Br[k]
                for j in range(d6):
                    bm, br = Bmk[j], Brk[j]
                    if bm == 0 and br == 0:
                        continue
                    abm = -bm if bm < 0 else bm
                    Cmi[j] += (am * bm) >> PF
                    Cri[j] += ((aam * br + abm * ar + ar * br) >> PF) + 2
        return Cm, Cr

    def symplectic_inv_mr(Fm, Fr):
        # For symplectic F = [[A, B], [C, D]], F^{-1} = -J F^T J = [[D^T, -B^T], [-C^T, A^T]]!
        Im = [[0] * d6 for _ in range(d6)]
        Ir = [[0] * d6 for _ in range(d6)]
        for i in range(d3):
            for j in range(d3):
                Im[i][j] = Fm[d3 + j][d3 + i]
                Ir[i][j] = Fr[d3 + j][d3 + i]
                Im[i][d3 + j] = -Fm[j][d3 + i]
                Ir[i][d3 + j] = Fr[j][d3 + i]
                Im[d3 + i][j] = -Fm[d3 + j][i]
                Ir[d3 + i][j] = Fr[d3 + j][i]
                Im[d3 + i][d3 + j] = Fm[j][i]
                Ir[d3 + i][d3 + j] = Fr[j][i]
        return Im, Ir

    # Step half-width h_half = pi / steps; Cauchy analyticity disk radius r_c = 3 * h_half!
    h_b = b_div_int(TWO_PI, steps)
    hh_b = b_div_int(h_b, 2)
    hh96 = b_to_f96(hh_b)
    r_c_b = b_mul_int(hh_b, 3)

    # Global real separation lower bound & complex-disk deviation bound for Cauchy remainder!
    K_max = max(k for _, _, k in a)
    exp_rk = [(S, 0)] * (K_max + 1)
    er1 = b_exp(r_c_b)
    for k in range(1, K_max + 1):
        exp_rk[k] = b_mul(exp_rk[k - 1], er1)
    # On complex disk |s| <= r_c: |p(t_m + s) - p(t_m)| <= sum |a_k| (exp(k r_c) - 1)
    # so |d(t_m + s) - d(t_m)| <= 2 * sum |a_k| (exp(k r_c) - 1) =: dev_c!
    dev_c_b = b_mul_int(b_norm(coord_bounds_a(a, 0, lambda k: b_sub(exp_rk[k], (S, 0)))), 2)
    v1_max_b = b_norm(coord_bounds_a(a, 1))
    e0_max_shift = b_mul_int(e0, 2)

    # Precompute powers of hh96 and factorials for Taylor evaluation
    hh_pows = [(SF, 0)] * (K_ord + 1)
    for n in range(1, K_ord + 1):
        hh_pows[n] = f96_mul(hh_pows[n - 1], hh96)

    # Precompute Q_i matrices in f96 and tau_i in 192-bit balls
    bmaps_info = []
    for Qc, tn, td in body_maps:
        Qf = [[b_to_f96(Qc[r][c]) for c in range(3)] for r in range(3)]
        tau_b = b_div_int(b_mul_int(TWO_PI, tn), td) if tn != 0 else (0, 0)
        bmaps_info.append((Qf, tau_b))

    # Helper: exact degree-K_ord Taylor jet of polynomial a at t_b -> list[coord][0..K_ord] in f96
    # a_k cos(k(t+s)) = sum_{n>=0} (k^n / n!) * (cos/sin deriv) * s^n
    # Precompute k^n / n! as exact 96-bit balls? Even faster: at t_b compute (cos kt, sin kt) once!
    k_pow_fac = {}
    for (_, _, k) in a:
        if k not in k_pow_fac:
            arr = [(SF, 0)]
            if k == 0:
                arr.extend([(0, 0)] * K_ord)
            else:
                cur = (SF, 0)
                for n in range(1, K_ord + 1):
                    cur = f96_div_int((cur[0] * k, cur[1] * k), n)
                    arr.append(cur)
            k_pow_fac[k] = arr
    a_f96 = {key: b_to_f96(val) for key, val in a.items()}

    def eval_poly_jet_f96(t_b):
        sn_t, cs_t = b_sin_cos(t_b)
        cs = [(SF, 0)] * (K_max + 1)
        sn = [(0, 0)] * (K_max + 1)
        if K_max >= 1:
            cs[1], sn[1] = b_to_f96(cs_t), b_to_f96(sn_t)
            for k in range(2, K_max + 1):
                cs[k] = f96_sub(f96_mul(cs[k - 1], cs[1]), f96_mul(sn[k - 1], sn[1]))
                sn[k] = f96_add(f96_mul(sn[k - 1], cs[1]), f96_mul(cs[k - 1], sn[1]))
        jet = [[(0, 0)] * (K_ord + 1) for _ in range(3)]
        for (coord, kind, k), val in a_f96.items():
            ck, sk = cs[k], sn[k]
            kpf = k_pow_fac[k]
            jc = jet[coord]
            # Derivatives of cos(kt): n%4==0: +ck, 1: -sk, 2: -ck, 3: +sk
            # Derivatives of sin(kt): n%4==0: +sk, 1: +ck, 2: -sk, 3: -ck
            v_ck = f96_mul(val, ck)
            v_sk = f96_mul(val, sk)
            n_lim = 1 if k == 0 else (K_ord + 1)
            for n in range(n_lim):
                r4 = n & 3
                if kind == "c":
                    d0 = v_ck if r4 == 0 else ((-v_sk[0], v_sk[1]) if r4 == 1 else ((-v_ck[0], v_ck[1]) if r4 == 2 else v_sk))
                else:
                    d0 = v_sk if r4 == 0 else (v_ck if r4 == 1 else ((-v_sk[0], v_sk[1]) if r4 == 2 else (-v_ck[0], v_ck[1])))
                jc[n] = f96_add(jc[n], f96_mul(d0, kpf[n]))
        return jet

    Phi_m = [[SF if i == j else 0 for j in range(d6)] for i in range(d6)]
    Phi_r = [[0] * d6 for _ in range(d6)]

    for st in range(steps):
        if _STOP:
            return {"verdict": "INCONCLUSIVE", "reason": "sigterm"}
        t_mid = b_div_int(b_mul_int(TWO_PI, 2 * st + 1), 2 * steps)
        # 1. Exact degree-K_ord position jets for all N bodies at t_mid
        q_jets = []
        for Qf, tau_b in bmaps_info:
            raw_j = eval_poly_jet_f96(b_add(t_mid, tau_b))
            rot_j = [[(0, 0)] * (K_ord + 1) for _ in range(3)]
            for n in range(K_ord + 1):
                for r in range(3):
                    acc = (0, 0)
                    for c in range(3):
                        if Qf[r][c][0] != 0 or Qf[r][c][1] != 0:
                            acc = f96_add(acc, f96_mul(Qf[r][c], raw_j[c][n]))
                    rot_j[r][n] = acc
            q_jets.append(rot_j)

        # 2. Exact degree-K_ord Hessian jet H_jet[n][r][c] AND local real/complex separation bound!
        H_jet = [[[(0, 0)] * d3 for _ in range(d3)] for _ in range(K_ord + 1)]
        min_d_mid_b = None
        for i in range(N):
            qi = q_jets[i]
            for j in range(i + 1, N):
                qj = q_jets[j]
                dq = [[f96_sub(qj[c][n], qi[c][n]) for n in range(K_ord + 1)] for c in range(3)]
                # r^2(s) jet u[0..K_ord]
                u = [(0, 0)] * (K_ord + 1)
                for n in range(K_ord + 1):
                    acc = (0, 0)
                    for k in range(n + 1):
                        for c in range(3):
                            acc = f96_add(acc, f96_mul(dq[c][k], dq[c][n - k]))
                    u[n] = acc
                rt0 = f96_sqrt(u[0])
                if rt0 is None:
                    return {"verdict": "INCONCLUSIVE", "reason": "jet_collision"}
                d_mid_b = ((rt0[0] << sh_down), (rt0[1] << sh_down) + (1 << sh_down))
                if min_d_mid_b is None or b_lt(d_mid_b, min_d_mid_b):
                    min_d_mid_b = d_mid_b
                # w(s) = (r^2)^{-3/2} and g(s) = 3*(r^2)^{-5/2} via exact ODE recurrences!
                w = [(0, 0)] * (K_ord + 1)
                g = [(0, 0)] * (K_ord + 1)
                w0 = f96_div((SF, 0), f96_mul(u[0], rt0))
                if w0 is None:
                    return {"verdict": "INCONCLUSIVE", "reason": "w0_div"}
                w[0] = w0
                g0 = f96_div((3 * w0[0], 3 * w0[1]), u[0])
                if g0 is None:
                    return {"verdict": "INCONCLUSIVE", "reason": "g0_div"}
                g[0] = g0
                for n in range(K_ord):
                    sw = (0, 0)
                    sg = (0, 0)
                    for k in range(n + 1):
                        # -(3/2)*(k+1)*u[k+1]*w[n-k] and -(5/2)*(k+1)*u[k+1]*g[n-k]
                        uk1 = u[k + 1]
                        f3 = f96_div_int((3 * (k + 1) * uk1[0], 3 * (k + 1) * uk1[1]), 2)
                        f5 = f96_div_int((5 * (k + 1) * uk1[0], 5 * (k + 1) * uk1[1]), 2)
                        sw = f96_sub(sw, f96_mul(f3, w[n - k]))
                        sg = f96_sub(sg, f96_mul(f5, g[n - k]))
                    for k in range(1, n + 1):
                        mul_k = n + 1 - k
                        uk = (mul_k * u[k][0], mul_k * u[k][1])
                        sw = f96_sub(sw, f96_mul(uk, w[n + 1 - k]))
                        sg = f96_sub(sg, f96_mul(uk, g[n + 1 - k]))
                    denom_n = ((n + 1) * u[0][0], (n + 1) * u[0][1])
                    wn1 = f96_div(sw, denom_n)
                    gn1 = f96_div(sg, denom_n)
                    if wn1 is None or gn1 is None:
                        return {"verdict": "INCONCLUSIVE", "reason": "recurrence_div"}
                    w[n + 1] = wn1
                    g[n + 1] = gn1
                # Assemble K_ij(s) = g(s) * dq(s) * dq(s)^T - w(s) * I
                # First compute p_ab(s) = dq[a]*dq[b] for a <= b
                bi, bj = 3 * i, 3 * j
                for a_c in range(3):
                    for b_c in range(a_c, 3):
                        pab = [(0, 0)] * (K_ord + 1)
                        for n in range(K_ord + 1):
                            acc = (0, 0)
                            for k in range(n + 1):
                                acc = f96_add(acc, f96_mul(dq[a_c][k], dq[b_c][n - k]))
                            pab[n] = acc
                        for n in range(K_ord + 1):
                            acc = (0, 0)
                            for k in range(n + 1):
                                acc = f96_add(acc, f96_mul(g[k], pab[n - k]))
                            if a_c == b_c:
                                acc = f96_sub(acc, w[n])
                            # Exact attractive-gravity variational Hessian:
                            #   a_i = (q_j - q_i)/|q_j - q_i|^3 => d(a_i)/d(q_j) = w*I - g*dq*dq^T = -K_ij
                            #   and d(a_i)/d(q_i) = +K_ij (where acc = K_ij = g*dq*dq^T - w*I)!
                            Hn = H_jet[n]
                            Hn[bi + a_c][bj + b_c] = f96_sub(Hn[bi + a_c][bj + b_c], acc)
                            Hn[bi + a_c][bi + b_c] = f96_add(Hn[bi + a_c][bi + b_c], acc)
                            Hn[bj + a_c][bi + b_c] = f96_sub(Hn[bj + a_c][bi + b_c], acc)
                            Hn[bj + a_c][bj + b_c] = f96_add(Hn[bj + a_c][bj + b_c], acc)
                            if a_c != b_c:
                                Hn[bi + b_c][bj + a_c] = f96_sub(Hn[bi + b_c][bj + a_c], acc)
                                Hn[bi + b_c][bi + a_c] = f96_add(Hn[bi + b_c][bi + a_c], acc)
                                Hn[bj + b_c][bi + a_c] = f96_sub(Hn[bj + b_c][bi + a_c], acc)
                                Hn[bj + b_c][bj + a_c] = f96_add(Hn[bj + b_c][bj + a_c], acc)

        # 3. Centered Taylor jet of fundamental matrix F(s) = [[X(s)], [V(s)]], F(0) = I
        #    X_{n+1} = V_n / (n+1),  V_{n+1} = (1/(n+1)) * sum_{k=0}^n H_k X_{n-k}
        X_j = [[[(SF if (n == 0 and r == c) else 0, 0) for c in range(d6)] for r in range(d3)] for n in range(K_ord + 1)]
        V_j = [[[(SF if (n == 0 and d3 + r == c) else 0, 0) for c in range(d6)] for r in range(d3)] for n in range(K_ord + 1)]
        for n in range(K_ord):
            inv_n1 = n + 1
            for r in range(d3):
                for c in range(d6):
                    X_j[n + 1][r][c] = f96_div_int(V_j[n][r][c], inv_n1)
            for r in range(d3):
                for c in range(d6):
                    acc = (0, 0)
                    for k in range(n + 1):
                        Hkr = H_jet[k][r]
                        Xnk = X_j[n - k]
                        for l in range(d3):
                            hk = Hkr[l]
                            if hk[0] != 0 or hk[1] != 0:
                                xl = Xnk[l][c]
                                if xl[0] != 0 or xl[1] != 0:
                                    acc = f96_add(acc, f96_mul(hk, xl))
                    V_j[n + 1][r][c] = f96_div_int(acc, inv_n1)

        # 4. Evaluate F_+ = F(+h/2) and F_- = F(-h/2)
        Fpm = [[0] * d6 for _ in range(d6)]
        Fpr = [[0] * d6 for _ in range(d6)]
        Fmm = [[0] * d6 for _ in range(d6)]
        Fmr = [[0] * d6 for _ in range(d6)]
        for r in range(d3):
            for c in range(d6):
                sp_x, sm_x = (0, 0), (0, 0)
                sp_v, sm_v = (0, 0), (0, 0)
                for n in range(K_ord + 1):
                    tx = f96_mul(X_j[n][r][c], hh_pows[n])
                    tv = f96_mul(V_j[n][r][c], hh_pows[n])
                    sp_x = f96_add(sp_x, tx)
                    sp_v = f96_add(sp_v, tv)
                    if n & 1:
                        sm_x = f96_sub(sm_x, tx)
                        sm_v = f96_sub(sm_v, tv)
                    else:
                        sm_x = f96_add(sm_x, tx)
                        sm_v = f96_add(sm_v, tv)
                Fpm[r][c], Fpr[r][c] = sp_x
                Fpm[d3 + r][c], Fpr[d3 + r][c] = sp_v
                Fmm[r][c], Fmr[r][c] = sm_x
                Fmm[d3 + r][c], Fmr[d3 + r][c] = sm_v

        # 5. Rigorous Cauchy truncation error + Duhamel C^0 tube perturbation bound!
        #    Check complex disk |s| <= r_c = 3*h/2:
        #    a_rel = dev_c / d_mid; need 1 - 2*a_rel - a_rel^2 > 0.1!
        a_rel = b_div(dev_c_b, min_d_mid_b)
        c_fac = b_sub(b_sub((S, 0), b_mul_int(a_rel, 2)), b_sq(a_rel))
        if not b_gt(c_fac, b_str("0.1")):
            return {"verdict": "INCONCLUSIVE", "reason": "cauchy_disk_too_small"}
        # Bound ||H||_inf on complex disk |s| <= r_c:
        #   ||K_ij||_inf <= (1 + 3*(1+a_rel)^2 / c_fac) / (d_mid * sqrt(c_fac))^3
        #   row sum of H has <= 2*(N-1) such blocks (diag + off-diag) -> factor 2*(N-1)
        d_c = b_mul(min_d_mid_b, b_sqrt(c_fac))
        num_k = b_add((S, 0), b_div(b_mul_int(b_sq(b_add((S, 0), a_rel)), 3), c_fac))
        H_star = b_mul_int(b_div(num_k, b_mul(b_sq(d_c), d_c)), 2 * (N - 1))
        # Velocity-similarity scaling s = sqrt(1 + H_star) >= 1:
        #   ||D F(z) D^{-1}||_inf <= exp(s * r_c)  =>  ||F(z)||_inf <= s * exp(s * r_c)!
        s_star = b_sqrt(b_add((S, 0), H_star))
        pow3 = b_rat(3, 2 * (3 ** (K_ord + 1)))  # (1/3)^{K_ord+1} / (2/3)
        eps_c_b = b_mul(b_mul(s_star, b_exp(b_mul(s_star, r_c_b))), pow3)
        # Real-interval lower bound on separation across [t_st, t_{st+1}] + tube e0:
        d_real_b = b_sub(b_sub(min_d_mid_b, b_mul_int(b_mul(v1_max_b, hh_b), 2)), e0_max_shift)
        if not b_gt(d_real_b, b_str("0.05")):
            return {"verdict": "INCONCLUSIVE", "reason": "real_step_sep_low"}
        # Real-step growth factor u_step = exp((1 + 8*(N-1)/d_real^3) * (h/2))
        H_real = b_div(b_int(8 * (N - 1)), b_mul(b_sq(d_real_b), d_real_b))
        u_b = b_exp(b_mul(b_add((S, 0), H_real), hh_b))
        # Tube Hessian change ||H(q*) - H(p)||_inf <= 48 * 2 * (N-1) * e0 / d_real^4
        dH_tube = b_div(b_mul(b_int(96 * (N - 1)), e0), b_sq(b_sq(d_real_b)))
        # Total step operator error in inf-norm (entrywise <= inf-norm!):
        #   E_step <= eps_c * (2*u + eps_c) + h * u^2 * dH_tube
        E_err_b = b_add(
            b_mul(eps_c_b, b_add(b_mul_int(u_b, 2), eps_c_b)),
            b_mul(b_mul(h_b, b_sq(u_b)), dH_tube),
        )
        E_err96 = b_to_f96(E_err_b)[0] + b_to_f96(E_err_b)[1]

        # 6. Symplectic centered step E_k = (-J F_-^T J) F_+  +- E_err96!
        Finv_m, Finv_r = symplectic_inv_mr(Fmm, Fmr)
        Em, Er = mr_mul(Finv_m, Finv_r, Fpm, Fpr)
        for i in range(d6):
            Eri = Er[i]
            for j in range(d6):
                Eri[j] += E_err96
        Phi_m, Phi_r = mr_mul(Em, Er, Phi_m, Phi_r)

    tr_m = sum(Phi_m[i][i] for i in range(d6))
    tr_r = sum(Phi_r[i][i] for i in range(d6))
    tr_lo = abs(tr_m) - tr_r
    thresh = d6 * SF
    cert_a_k1 = tr_lo > thresh
    return {
        "verdict": "UNSTABLE_CERTIFIED" if cert_a_k1 else "INCONCLUSIVE",
        "steps": steps,
        "K_ord": K_ord,
        "abs_tr_M_lower": round(float(tr_lo) / float(SF), 4),
        "abs_tr_M_upper": round(float(abs(tr_m) + tr_r) / float(SF), 4),
        "threshold_6N": d6,
        "cert_a_k1": cert_a_k1,
    }


def kepler_n2_stable_control(steps=48):
    """Negative control NC7a: exact N=2 circular Kepler orbit (all |lam|=1, tr=12) MUST return INCONCLUSIVE!"""
    # N=2, G=m=1, period 2*pi: R^3 = 1/4 => R = 4^(-1/3) = 0.6299605249474366
    R_val = (0.25) ** (1.0 / 3.0)
    a_k2 = {(0, "c", 1): b_str(f"{R_val:.15f}"), (1, "s", 1): b_str(f"{R_val:.15f}")}
    I3 = (((S, 0), (0, 0), (0, 0)), ((0, 0), (S, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)))
    spec_k2 = {"N": 2, "n_tracks": 1, "n_per_track": 2, "track_maps": [(I3, 0, 1)]}
    tube_k2 = (b_str("1e-10"), b_str("1e-9"), b_str("1e-8"))
    return certify_floquet_instability_ball(spec_k2, a_k2, tube_k2, steps=steps)


def lagrange_n3_unstable_control(steps=48):
    """Positive calibration control NC7b: exact N=3 Lagrange equilateral triangle (tr ~ 184.04 > 18) MUST return UNSTABLE_CERTIFIED!"""
    # N=3, G=m=1, period 2*pi: R = 3^(-1/6) = 0.8326831776556043
    R_val = 3.0 ** (-1.0 / 6.0)
    a_l3 = {(0, "c", 1): b_str(f"{R_val:.15f}"), (1, "s", 1): b_str(f"{R_val:.15f}")}
    I3 = (((S, 0), (0, 0), (0, 0)), ((0, 0), (S, 0), (0, 0)), ((0, 0), (0, 0), (S, 0)))
    spec_l3 = {"N": 3, "n_tracks": 1, "n_per_track": 3, "track_maps": [(I3, 0, 1)]}
    tube_l3 = (b_str("1e-10"), b_str("1e-9"), b_str("1e-8"))
    return certify_floquet_instability_ball(spec_l3, a_l3, tube_l3, steps=steps)


def run_time_domain_corroboration(spec, a):
    """Independent unconstrained float64 RK4 ODE corroboration over [0, 2*pi]."""
    N = spec["N"]
    tmaps = spec["track_maps"]
    n_per = spec["n_per_track"]
    q0, v0 = [], []
    for c in range(spec["n_tracks"]):
        Qc, tn, td = tmaps[c]
        for m in range(n_per):
            f_tau = Fraction(tn, td) + Fraction(m, n_per)
            tm = (Qc, f_tau.numerator, f_tau.denominator)
            rb = eval_track_ball(a, tm, (0, 0), 0)
            vb = eval_track_ball(a, tm, (0, 0), 1)
            q0.append([b_to_float(rb[k]) for k in range(3)])
            v0.append([b_to_float(vb[k]) for k in range(3)])
    steps = 800
    h = 2.0 * math.pi / steps
    q = [r[:] for r in q0]
    v = [u[:] for u in v0]
    def acc(pos):
        ac = [[0.0, 0.0, 0.0] for _ in range(N)]
        for i in range(N):
            xi, yi, zi = pos[i]
            for j in range(i + 1, N):
                dx, dy, dz = pos[j][0] - xi, pos[j][1] - yi, pos[j][2] - zi
                d2 = dx * dx + dy * dy + dz * dz
                i3 = 1.0 / (d2 * math.sqrt(d2))
                ac[i][0] += dx * i3
                ac[i][1] += dy * i3
                ac[i][2] += dz * i3
                ac[j][0] -= dx * i3
                ac[j][1] -= dy * i3
                ac[j][2] -= dz * i3
        return ac
    for _ in range(steps):
        a1 = acc(q)
        q2 = [[q[i][c] + 0.5 * h * v[i][c] for c in range(3)] for i in range(N)]
        v2 = [[v[i][c] + 0.5 * h * a1[i][c] for c in range(3)] for i in range(N)]
        a2 = acc(q2)
        q3 = [[q[i][c] + 0.5 * h * v2[i][c] for c in range(3)] for i in range(N)]
        v3 = [[v[i][c] + 0.5 * h * a2[i][c] for c in range(3)] for i in range(N)]
        a3 = acc(q3)
        q4 = [[q[i][c] + h * v3[i][c] for c in range(3)] for i in range(N)]
        v4 = [[v[i][c] + h * a3[i][c] for c in range(3)] for i in range(N)]
        a4 = acc(q4)
        h6 = h / 6.0
        for i in range(N):
            for c in range(3):
                q[i][c] += h6 * (v[i][c] + 2.0 * v2[i][c] + 2.0 * v3[i][c] + v4[i][c])
                v[i][c] += h6 * (a1[i][c] + 2.0 * a2[i][c] + 2.0 * a3[i][c] + a4[i][c])
    ret = max(max(abs(q[i][c] - q0[i][c]), abs(v[i][c] - v0[i][c])) for i in range(N) for c in range(3))
    com = [sum(q0[i][c] for i in range(N)) for c in range(3)]
    return {"return_err_rk4_800": f"{ret:.3e}", "com_t0_max": f"{max(abs(x) for x in com):.3e}"}


# =============================================================================
# 9. Exact Reference Jones Table & Full Witness Certification Pipeline
# =============================================================================

REF_JONES_CANON = {
    "L2a1_Hopf":      [[-10, -1], [-2, -1]],
    "L4a1_Solomon":   [[-22, -1], [-18, 1], [-14, -1], [-6, -1]],
    "L6a4_Borromean": [[-12, -1], [-8, 3], [-4, -2], [0, 4], [4, -2], [8, 3], [12, -1]],
    "Unlink_2":       [[-2, -1], [2, -1]],
    "Unlink_3":       [[-4, 1], [0, 2], [4, 1]],
}


def canon_jones_key(jones_t4, lk_int):
    C = len(lk_int)
    jt = tuple((int(k), int(v)) for k, v in jones_t4)
    okeys = []
    for omask in range(1 << max(0, C - 1)):
        signs = [1] + [(-1 if ((omask >> b) & 1) else 1) for b in range(C - 1)]
        dw = sum(-4 * lk_int[i][j] for i in range(C) for j in range(i + 1, C) if signs[i] * signs[j] == -1)
        sh = tuple(sorted((k + 3 * dw, v) for k, v in jt))
        mir = tuple(sorted((-k, v) for k, v in sh))
        okeys.append(min(sh, mir))
    return [list(x) for x in min(okeys)]


def certify_one_witness(fft_cache, seeds_data, name, run_floquet=True, floquet_steps=96):
    spec = make_orbit_spec(name)
    M = spec["M_grid"]
    if M not in fft_cache:
        fft_cache[M] = RigorousFFT(M)
    fft = fft_cache[M]

    # Step 1: Polish untrusted seed -> exact rational center polynomial a
    a, polish_res, vec_q = polish_seed_to_exact_center(seeds_data[name], spec)

    # Step 2: 192-bit infinite-tail Banach contraction proof!
    tube, banach_rep = verify_equivariant_orbit(fft, spec, a)

    # Step 3: Primitive period + full-period inter-body distance + 2D inter-track & Gauss linking!
    prim_gcd = certify_primitive_period(a, tube)
    d_body_iv, _ = certify_inter_body_distance(spec, a, tube)
    gauss_rep = certify_inter_track_and_gauss(spec, a, tube)
    check(gauss_rep["lk_int"] == spec["expected_lk"] or
          [[-x for x in row] for row in gauss_rep["lk_int"]] == spec["expected_lk"],
          f"{name}: Gauss linking mismatch {gauss_rep['lk_int']}")

    # Step 4: 192-bit 2D Krawczyk crossing-box + global sweep-line + exact Kauffman/Jones!
    diag_rep = certify_link_diagram_and_jones(spec, a, tube)
    ckey = canon_jones_key(diag_rep["jones_t4"], gauss_rep["lk_int"])
    expected_key = REF_JONES_CANON[spec["expected_link"]]
    check(ckey == expected_key, f"{name}: Jones mismatch got {ckey} != {expected_key}")
    check(all(diag_rep["components_unknotted"]), f"{name}: component not unknotted")
    if spec["expected_crossings"] is not None:
        check(diag_rep["n_crossings"] == spec["expected_crossings"],
              f"{name}: crossing count {diag_rep['n_crossings']} != {spec['expected_crossings']}")

    # For Borromean L6a4: explicit algebraic non-splittability check V_L(-1) == 16 != 0!
    v_minus_1 = None
    if spec["expected_link"] == "L6a4_Borromean":
        v_minus_1 = eval_jones_at_minus_one(diag_rep["jones_t4"])
        check(v_minus_1 == 16, f"Borromean V(-1) != 16: {v_minus_1}")

    # Step 5: Interval Floquet instability certification + independent RK4 corroboration
    floq_rep = certify_floquet_instability_ball(spec, a, tube, steps=floquet_steps) if run_floquet else {"verdict": "SKIPPED"}
    ode_rep = run_time_domain_corroboration(spec, a)

    return {
        "name": name,
        "certified_link_type": spec["expected_link"],
        "N": spec["N"],
        "n_tracks": spec["n_tracks"],
        "n_per_track": spec["n_per_track"],
        "primitive_period_gcd": prim_gcd,
        "d_body_interval": d_body_iv,
        "banach": banach_rep,
        "gauss_linking": gauss_rep,
        "diagram_jones": diag_rep,
        "canon_jones_key": ckey,
        "borromean_V_minus_1": v_minus_1,
        "floquet_interval": floq_rep,
        "ode_corroboration": ode_rep,
        "center_coeffs_sha256": hashlib.sha256(json.dumps(vec_q).encode()).hexdigest()[:16],
    }, (spec, a, tube)


# =============================================================================
# 10. Seven Adversarial Negative Controls (ALL call real validators!)
# =============================================================================

def expect_reject(fn, label):
    """Run real validator fn(); PASS iff it raises ArithmeticError/ValueError!"""
    try:
        fn()
    except (ArithmeticError, ValueError) as exc:
        return {"control": label, "rejected": True, "reason": str(exc)[:120]}
    raise ArithmeticError(f"NEGATIVE CONTROL FAILED (wrongly accepted): {label}")


def run_negative_controls(fft_cache, seed_path, hopf_bundle):
    spec_h, a_h, tube_h = hopf_bundle
    fft_h = fft_cache[spec_h["M_grid"]]
    results = []

    # NC1: Damaged witness (+1e-6 perturbation to x_1 mode) -> rejected by Banach contraction!
    a_dmg = dict(a_h)
    a_dmg[(0, "c", 1)] = b_add(a_dmg[(0, "c", 1)], b_str("1e-6"))
    results.append(expect_reject(lambda: verify_equivariant_orbit(fft_h, spec_h, a_dmg), "NC1_damaged_witness"))

    # NC2: Reversed crossing in Hopf-4 PD -> Jones collapses to Unlink_2 != L2a1_Hopf!
    def nc2():
        dr = certify_link_diagram_and_jones(spec_h, a_h, tube_h, flip_crossing_idx=0)
        ck = canon_jones_key(dr["jones_t4"], [[0, 0], [0, 0]])
        check(ck == REF_JONES_CANON["L2a1_Hopf"], f"reversed_crossing_rejected:got_{ck}")
    results.append(expect_reject(nc2, "NC2_reversed_crossing"))

    # NC3: Split/unlinked control (shift Track B by +5*z_hat) -> Gauss lk=0 & Jones=Unlink_2!
    def nc3():
        offs = [((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), b_int(5))]
        dr = certify_link_diagram_and_jones(spec_h, a_h, tube_h, track_offsets=offs)
        ck = canon_jones_key(dr["jones_t4"], [[0, 0], [0, 0]])
        check(ck == REF_JONES_CANON["L2a1_Hopf"], f"split_unlinked_rejected:got_{ck}")
    results.append(expect_reject(nc3, "NC3_split_unlinked"))

    # NC4: Seam self-intersection control (zero out y_1 & z_1 -> singular/self-intersecting at t=0!)
    a_seam = dict(a_h)
    a_seam[(1, "s", 1)] = (0, 0)
    a_seam[(2, "s", 1)] = (0, 0)
    results.append(expect_reject(lambda: certify_link_diagram_and_jones(spec_h, a_seam, tube_h), "NC4_seam_degenerate"))

    # NC5: Double-cover repeated traversal q(2t) -> rejected by primitive_period_gcd == 2!
    a_dbl = {(coord, kind, 2 * k): val for (coord, kind, k), val in a_h.items()}
    results.append(expect_reject(lambda: certify_primitive_period(a_dbl, tube_h), "NC5_double_cover"))

    # NC6: Tampered SHA-256 self-pin -> rejected unconditionally by verify_pin_sha256!
    bad_sha = "0" * 64
    results.append(expect_reject(lambda: verify_pin_sha256(seed_path, bad_sha), "NC6_tampered_sha_pin"))

    # NC7a: Stable analytical N=2 circular Kepler control -> MUST return INCONCLUSIVE & enclose 12.0!
    k2_rep = kepler_n2_stable_control(steps=64)
    check(k2_rep["verdict"] == "INCONCLUSIVE" and k2_rep["abs_tr_M_lower"] <= 12.0 <= k2_rep["abs_tr_M_upper"],
          f"NC7a failed: {k2_rep}")
    results.append({"control": "NC7a_kepler_n2_stable_not_unstable", "rejected": True,
                    "reason": f"verdict={k2_rep['verdict']} tr=[{k2_rep['abs_tr_M_lower']},{k2_rep['abs_tr_M_upper']}]"})

    # NC7b: Unstable analytical N=3 Lagrange equilateral triangle -> MUST return UNSTABLE_CERTIFIED & enclose 184.0426!
    l3_rep = lagrange_n3_unstable_control(steps=64)
    check(l3_rep["verdict"] == "UNSTABLE_CERTIFIED" and l3_rep["abs_tr_M_lower"] <= 184.043 <= l3_rep["abs_tr_M_upper"],
          f"NC7b failed: {l3_rep}")
    results.append({"control": "NC7b_lagrange_n3_unstable_calibration", "rejected": True,
                    "reason": f"verdict={l3_rep['verdict']} tr=[{l3_rep['abs_tr_M_lower']},{l3_rep['abs_tr_M_upper']}]"})

    return results


def run_borromean_controls(fft_cache, borr_bundle):
    """Three Borromean-specific negative controls calling real validators!"""
    spec_b, a_b, tube_b = borr_bundle
    fft_b = fft_cache[spec_b["M_grid"]]
    results = []
    # NC8: Damaged BorrOrtho6b witness (+1e-6) -> rejected by 2-param framed Banach!
    a_dmg = dict(a_b)
    a_dmg[(0, "c", 1)] = b_add(a_dmg[(0, "c", 1)], b_str("1e-6"))
    results.append(expect_reject(lambda: verify_equivariant_orbit(fft_b, spec_b, a_dmg), "NC8_borromean_damaged_witness"))
    # NC9: Reversed crossing on BorrOrtho6b -> Jones no longer equals L6a4 (V(-1) != 16)!
    def nc9():
        dr = certify_link_diagram_and_jones(spec_b, a_b, tube_b, flip_crossing_idx=0)
        v_m1 = eval_jones_at_minus_one(dr["jones_t4"])
        check(v_m1 == 16 and canon_jones_key(dr["jones_t4"], [[0, 0, 0]] * 3) == REF_JONES_CANON["L6a4_Borromean"],
              f"borromean_reversed_crossing_rejected:V(-1)={v_m1}")
    results.append(expect_reject(nc9, "NC9_borromean_reversed_crossing"))
    # NC10: Brunnian removal/split control (shift Ring 2 by +5*z_hat -> Unlink_3, V(-1) == 0!)
    def nc10():
        offs = [((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), b_int(5))]
        dr = certify_link_diagram_and_jones(spec_b, a_b, tube_b, track_offsets=offs)
        v_m1 = eval_jones_at_minus_one(dr["jones_t4"])
        check(v_m1 == 16, f"borromean_split_brunnian_rejected:V(-1)={v_m1}")
    results.append(expect_reject(nc10, "NC10_borromean_split_brunnian_unlink3"))
    return results


# =============================================================================
# 11. Startup Self-Test & CLI Entry Point
# =============================================================================

def run_selftest():
    # Dyadic arithmetic & trig checks
    s_pi2, c_pi2 = b_sin_cos(b_div_int(PI, 2))
    check(b_lt(b_abs(b_sub(s_pi2, (S, 0))), b_str("1e-50")), "sin(pi/2)")
    check(b_lt(b_abs(c_pi2), b_str("1e-50")), "cos(pi/2)")
    # Kauffman/Jones check on positive & negative R-I curls!
    check(jones_from_pd([(0, 0, 1, 1)], 2, 1, 0) == ((0, 1),), "R-I pos curl")
    check(jones_from_pd([(0, 1, 1, 0)], 2, -1, 0) == ((0, 1),), "R-I neg curl")
    return True


def main(argv):
    t0 = time.monotonic()
    kv = dict(a.split("=", 1) for a in argv[1:] if "=" in a)
    mode = kv.get("mode", "certify_hopf_solomon")
    isa_expect = kv.get("isa_expect", "")
    seed_path = kv.get("seeds", "inputs/borromean_seeds_n6_n12.json")
    out_path = kv.get("out", "result.json")
    isa_actual = platform.machine()

    if isa_expect and isa_actual != isa_expect:
        with open(out_path, "w") as f:
            json.dump({"status": "INCONCLUSIVE", "complete": False, "verdict": "INCONCLUSIVE"}, f)
        return 2

    check(run_selftest(), "selftest failed")
    seed_sha = verify_pin_sha256(seed_path, PIN_SEED_SHA256)
    with open(seed_path, "r") as f:
        seeds_data = json.load(f)

    fft_cache = {}
    certified = []
    controls = []

    if mode == "certify_hopf_solomon":
        rep_h4, hopf_bundle = certify_one_witness(fft_cache, seeds_data, "Hopf4", run_floquet=True, floquet_steps=96)
        certified.append(rep_h4)
        rep_s8, _ = certify_one_witness(fft_cache, seeds_data, "Solomon8", run_floquet=False)
        certified.append(rep_s8)
        controls = run_negative_controls(fft_cache, seed_path, hopf_bundle)
    elif mode == "certify_borromean_ortho6":
        rep_b6, b6_bundle = certify_one_witness(fft_cache, seeds_data, "BorrOrtho6b", run_floquet=True, floquet_steps=96)
        certified.append(rep_b6)
        controls = run_borromean_controls(fft_cache, b6_bundle)
    elif mode == "certify_borromean_family":
        rep_b9, _ = certify_one_witness(fft_cache, seeds_data, "BorrBraid9", run_floquet=False)
        certified.append(rep_b9)
        rep_b12, _ = certify_one_witness(fft_cache, seeds_data, "BorrOrtho12_zero", run_floquet=False)
        certified.append(rep_b12)
    else:
        raise ValueError(f"Unknown mode: {mode}")

    # Deterministic cross-ISA digest over all certified mathematical invariants
    digest_obj = {
        "mode": mode,
        "seed_sha256": seed_sha,
        "certified": [
            {
                "name": c["name"], "link": c["certified_link_type"], "N": c["N"],
                "d_body": c["d_body_interval"], "lk": c["gauss_linking"]["lk_int"],
                "jones": c["canon_jones_key"], "v_m1": c["borromean_V_minus_1"],
                "n_xings": c["diagram_jones"]["n_crossings"],
                "pd": c["diagram_jones"]["pd_code"],
                "floq": c["floquet_interval"].get("verdict"),
            }
            for c in certified
        ],
        "controls": [(x["control"], x["rejected"]) for x in controls],
    }
    cross_isa_digest = hashlib.sha256(
        json.dumps(digest_obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()[:16]

    out = {
        "status": "COMPLETE",
        "complete": True,
        "verdict": "PASS",
        "mode": mode,
        "isa": isa_actual,
        "wall_s": round(time.monotonic() - t0, 3),
        "seed_sha256": seed_sha,
        "cross_isa_digest": cross_isa_digest,
        "certified_witnesses": certified,
        "negative_controls": controls,
    }
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print(json.dumps({
        "mode": mode, "isa": isa_actual, "verdict": "PASS",
        "wall_s": out["wall_s"], "cross_isa_digest": cross_isa_digest,
        "witnesses": [c["name"] + ":" + c["certified_link_type"] for c in certified],
        "controls_passed": len(controls),
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
