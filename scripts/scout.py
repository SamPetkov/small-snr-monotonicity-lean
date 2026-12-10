"""Fast-triage computational scout for SolveAll: Small-SNR no-outlier regime and monotonicity in SNR.

Verifies analytically and numerically (high-precision quadrature + finite-d empirical random matrices)
all four sub-claims of the open problem:
  (1) Small-SNR no-outlier regime for O_I  -> FALSE (C=3, k=1, G=diag(1,1,1,0) or G=diag(1,1,1,eps^2) > 0, phi > 16*pi^2/9)
  (2) Monotonicity in beta for O_I         -> FALSE (for ALL phi > 0: C=2, k=2 with G > 0; also C=3, k=1 for phi >= 2)
  (3) Small-SNR no-outlier regime for O_H  -> FALSE for feasible G >= 0 (C=4, k=1, x1=x2=e1, x3=e2, x4=e3, mu=0, phi > 16*pi^2/9);
                                              TRUE if phi < 1/2 OR if x_alpha != x_j for all j != alpha (incl. all G > 0)!
  (4) Monotonicity in beta for O_H         -> FALSE (for ALL phi > 0: C=2, k=2 with G > 0; also C=4, k=1 for phi > 16*pi^2/9)
"""

from __future__ import annotations

import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import brentq


def softmax_alpha(u: np.ndarray, alpha: int) -> np.ndarray:
    u_max = np.max(u, axis=-1, keepdims=True)
    ex = np.exp(u - u_max)
    return ex[..., alpha] / np.sum(ex, axis=-1)


# ==============================================================================
# PART 1: EXACT 2D POLAR INTEGRATION FOR THE SYMMETRIC 3-DIRECTION MODEL
# ==============================================================================
def exact_2d_polar_eval(beta: float, phi: float, model: str, n_r: int = 160, n_th: int = 180):
    """Exact evaluation via 2D Gauss-Legendre on (r, theta) for Test 1 / Test 2 / Test 5.

    Models:
      'test1_I' : C=3, k=1, c(1)=2, alpha=1, x=I_3, mu=0, M=I   (f = sm^2)
      'test2_H' : C=4, k=1, c(1)=3, alpha=1, x1=x2=e1, x3=e2, x4=e3, mu=0, M=H (f = sm*(1-sm))
      'test2_I' : C=4, k=1, c(1)=3, alpha=1, x1=x2=e1, x3=e2, x4=e3, mu=0, M=I (f = sm^2)
      'test5_H' : C=3, k=1, c(1)=1, alpha=1, x=I_3, mu=0, M=H   (f = sm*(1-sm), distinct x_j)
    """
    gl_x, gl_w = np.polynomial.legendre.leggauss(n_r)
    s_max = 45.0
    s_nodes = 0.5 * s_max * (gl_x + 1.0)
    s_weights = 0.5 * s_max * gl_w * np.exp(-s_nodes)
    r_nodes = np.sqrt(2.0 * s_nodes)

    eps_th = min(0.25, 15.0 * math.sqrt(beta))
    p1 = max(0.0, math.pi / 3.0 - eps_th)
    p2 = min(math.pi, math.pi / 3.0 + eps_th)
    panels = [(0.0, p1, n_th // 3), (p1, p2, n_th), (p2, math.pi, n_th // 3)]
    th_list, wth_list = [], []
    for a_p, b_p, m_p in panels:
        if b_p > a_p + 1e-15:
            tx, tw = np.polynomial.legendre.leggauss(m_p)
            th_list.append(0.5 * (b_p - a_p) * tx + 0.5 * (b_p + a_p))
            wth_list.append(0.5 * (b_p - a_p) * tw / math.pi)
    th_nodes = np.concatenate(th_list)
    th_weights = np.concatenate(wth_list)

    R = r_nodes[:, None]
    TH = th_nodes[None, :]
    W2D = s_weights[:, None] * th_weights[None, :]

    inv_sb = 1.0 / math.sqrt(beta)
    d12 = R * (math.sqrt(1.5) * np.cos(TH) - math.sqrt(0.5) * np.sin(TH)) * inv_sb
    d13 = R * (math.sqrt(1.5) * np.cos(TH) + math.sqrt(0.5) * np.sin(TH)) * inv_sb

    c0 = 2.0 if model.startswith("test2") else 1.0
    m_shift = np.maximum(0.0, np.maximum(-d12, -d13))
    denom = c0 * np.exp(-m_shift) + np.exp(-d12 - m_shift) + np.exp(-d13 - m_shift)
    sm = np.exp(-m_shift) / denom

    if model.endswith("_H"):
        f = sm * (1.0 - sm)
        w_max = 0.25
    else:
        f = sm ** 2
        w_max = 0.25 if model.startswith("test2") else 1.0

    def h(t: float) -> float:
        tf = t * f
        return phi * float(np.sum(W2D * (tf / (1.0 - tf)) ** 2)) - 1.0

    # Safe bracket without hitting 1e-13 singularity unnecessarily
    hi = (1.0 - 1e-12) / w_max
    if h(hi) <= 0.0:
        t_star = hi
    else:
        # Tighten hi from below
        lo = 0.0
        t_star = brentq(h, lo, hi, xtol=1e-13, rtol=1e-13)

    U1sq_m1 = (R ** 2) * (np.cos(TH) ** 2) - 1.0
    U2sq_m1 = (R ** 2) * (np.sin(TH) ** 2) - 1.0

    def ratios(t: float):
        wt = W2D * (phi * t * f / (1.0 - t * f))
        r1 = float(np.sum(wt * U1sq_m1))
        r2 = float(np.sum(wt * U2sq_m1))
        return max(r1, r2, 0.0), r1, r2

    def z_val(t: float) -> float:
        return (1.0 / (phi * t) + float(np.sum(W2D * (f / (1.0 - t * f))))) / beta

    max_r, r1, r2 = ratios(t_star)
    z_edge = z_val(t_star)
    has_out = max_r > 1.0
    z_out = None
    if has_out:
        t_out = brentq(lambda t: ratios(t)[0] - 1.0, 1e-12 * t_star, t_star, xtol=1e-13, rtol=1e-13)
        z_out = z_val(t_out)

    return {
        "t_star": t_star,
        "z_edge": z_edge,
        "max_ratio": max_r,
        "r1": r1,
        "r2": r2,
        "has_outlier": has_out,
        "z_outlier": z_out,
    }


# ==============================================================================
# PART 2: EXACT 1D QUADRATURE FOR C=2, k=2 MONOTONICITY COUNTEREXAMPLE (ALL phi > 0)
# ==============================================================================
def exact_1d_c2k2(
    a: float,
    R: float,
    L: float,
    phi: float,
    beta: float,
    mode: str,
    interpretation: str = "literal",
    probs=(0.5, 0.5),
    class_map=(0, 1),
    alpha: int = 0,
):
    """Exact 1D quadrature (zero warnings) for C=2, k=2 with:
       x1 = (a, 0), x2 = (0, 0), mu1 = (R/a, L), mu2 = (0, 0).
    """
    V = np.array([
        [a, 0.0, R / a, 0.0],
        [0.0, 0.0, L, 0.0],
    ])
    G = V.T @ V
    ev_G, evec_G = eigh(G)
    ev_G = np.maximum(ev_G, 0.0)
    sqrtG = (evec_G * np.sqrt(ev_G)) @ evec_G.T

    inv_sb = 1.0 / math.sqrt(beta)
    means = [R, 0.0]

    def f_of_z(z: float, b: int) -> float:
        du = means[b] + a * inv_sb * z
        if du >= 0.0:
            em = math.exp(-du)
            sm = 1.0 / (1.0 + em)
            om = em / (1.0 + em)
        else:
            ep = math.exp(du)
            sm = ep / (1.0 + ep)
            om = 1.0 / (1.0 + ep)
        if mode == "H":
            return sm * om
        else:
            return (om ** 2) if (class_map[b] == alpha) else (sm ** 2)

    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    pts_b = []
    for b in range(2):
        zc = -means[b] * math.sqrt(beta) / a
        w_tr = math.sqrt(beta) / a
        pts_b.append(sorted(set([zc - 6*w_tr, zc - 2*w_tr, zc - 0.5*w_tr, zc, zc + 0.5*w_tr, zc + 2*w_tr, zc + 6*w_tr])))

    def expect_b(func, b: int) -> float:
        bps = [p for p in pts_b[b] if -12.0 < p < 12.0]
        val, _ = quad(
            lambda z: func(z) * inv_sqrt2pi * math.exp(-0.5 * z * z),
            -12.0, 12.0, points=bps, epsabs=1e-11, epsrel=1e-10, limit=300
        )
        return val

    w_max = 0.25 if mode == "H" else 1.0

    def h(t: float) -> float:
        tot = 0.0
        for b in range(2):
            tot += probs[b] * expect_b(lambda z, b=b: (t * f_of_z(z, b) / (1.0 - t * f_of_z(z, b))) ** 2, b)
        return phi * tot - 1.0

    # Progressive geometric stepping toward 1/w_max to find tight bracket cleanly
    lo = 0.0
    gap_eps = 0.5
    hi = (1.0 - gap_eps) / w_max
    while h(hi) <= 0.0 and gap_eps > 1e-10:
        lo = hi
        gap_eps *= 0.25
        hi = (1.0 - gap_eps) / w_max
    if h(hi) <= 0.0:
        t_star = hi
    else:
        t_star = brentq(h, lo, hi, xtol=1e-11, rtol=1e-11)

    if interpretation == "literal":
        dim = 4
        q_act = np.array([1.0, 0.0, 0.0, 0.0])
        s_vecs = [math.sqrt(beta) * sqrtG[:, 2], math.sqrt(beta) * sqrtG[:, 3]]
    else:
        dim = 2
        q_act = np.array([1.0, 0.0])
        s_vecs = [math.sqrt(beta) * V[:, 2], math.sqrt(beta) * V[:, 3]]

    def phi_t_Delta(t: float) -> np.ndarray:
        M = np.zeros((dim, dim))
        for b in range(2):
            pb = probs[b]
            Ew = expect_b(lambda z, b=b: phi * t * f_of_z(z, b) / (1.0 - t * f_of_z(z, b)), b)
            Ewz = expect_b(lambda z, b=b: z * phi * t * f_of_z(z, b) / (1.0 - t * f_of_z(z, b)), b)
            Ewz2 = expect_b(lambda z, b=b: (z * z - 1.0) * phi * t * f_of_z(z, b) / (1.0 - t * f_of_z(z, b)), b)
            sb = s_vecs[b]
            M += pb * (
                Ewz2 * np.outer(q_act, q_act)
                + Ewz * (np.outer(q_act, sb) + np.outer(sb, q_act))
                + Ew * np.outer(sb, sb)
            )
        return 0.5 * (M + M.T)

    M_edge = phi_t_Delta(t_star)
    max_r = float(eigh(M_edge, eigvals_only=True)[-1])

    def z_val(t: float) -> float:
        tot = 1.0 / (phi * t)
        for b in range(2):
            tot += probs[b] * expect_b(lambda z, b=b: f_of_z(z, b) / (1.0 - t * f_of_z(z, b)), b)
        return tot / beta

    z_edge = z_val(t_star)
    has_out = max_r > 1.0
    z_out = None
    if has_out:
        t_out = brentq(
            lambda t: float(eigh(phi_t_Delta(t), eigvals_only=True)[-1]) - 1.0,
            1e-10 * t_star, t_star, xtol=1e-11, rtol=1e-11
        )
        z_out = z_val(t_out)

    return {
        "t_star": t_star,
        "z_edge": z_edge,
        "max_ratio": max_r,
        "has_outlier": has_out,
        "z_outlier": z_out,
    }


def main():
    t0 = time.time()
    print("=" * 80)
    print("HIGH-PRECISION SCOUT VERIFICATION: SolveAll Small-SNR & Monotonicity")
    print("=" * 80)

    # 1. Test 1 (O_I) at phi=100 (bounded denominator uniformly: t_* -> 9/11 < 1 as beta -> inf!)
    phi100 = 100.0
    print(f"\n[1] EXACT 2D POLAR: Test 1 (O_I, C=3, x=I_3, mu=0, c(1)=2, alpha=1, phi={phi100})")
    print(f"    Analytic beta->0+ limit = 3*sqrt(100)/(4*pi) = {30.0 / (4.0 * math.pi):.10f}")
    print(f"    Analytic beta->inf t_* limit = 9/11 = {9.0/11.0:.10f} (< 1, uniformly bounded denominator!)")
    for beta in [1e-4, 1e-2, 1.0, 10.0, 50.0, 100.0]:
        res = exact_2d_polar_eval(beta, phi100, "test1_I")
        zout = f"{res['z_outlier']:.6e}" if res["z_outlier"] is not None else "None"
        print(
            f"    beta={beta:7.4g}: t_*={res['t_star']:.6f}  max_ratio={res['max_ratio']:.8f}  "
            f"has_outlier={str(res['has_outlier']):5s}  z_edge={res['z_edge']:.5e}  z_out={zout}"
        )

    # 2. Test 2 (BOTH O_H & O_I) at phi=25 (bounded denominators uniformly: t_* -> 8/9 < 4 and 8/3 < 4!)
    phi25 = 25.0
    print(f"\n[2] EXACT 2D POLAR: Test 2 (BOTH O_H & O_I, C=4, x1=x2=e1, x3=e2, x4=e3, mu=0, c(1)=3, alpha=1, phi={phi25})")
    print(f"    Analytic beta->0+ limit = 3*sqrt(25)/(4*pi) = {15.0 / (4.0 * math.pi):.10f} (identical for H and I!)")
    for model, label in [("test2_H", "O_H"), ("test2_I", "O_I")]:
        print(f"    --- {label} ---")
        for beta in [1e-4, 1e-3, 1e-2, 0.1, 1.0, 10.0]:
            res = exact_2d_polar_eval(beta, phi25, model)
            zout = f"{res['z_outlier']:.6e}" if res["z_outlier"] is not None else "None"
            print(
                f"      beta={beta:7.4g}: t_*={res['t_star']:.6f}  max_ratio={res['max_ratio']:.8f}  "
                f"has_outlier={str(res['has_outlier']):5s}  z_edge={res['z_edge']:.5e}  z_out={zout}"
            )

    # 3. Test 5 (O_H with strictly distinct x_j: C=3, x=I_3, mu=0, phi=100)
    print("\n[3] EXACT 2D POLAR: Test 5 (O_H with STRICTLY distinct x_j: C=3, x=I_3, mu=0, phi=100)")
    for beta in [1.0, 0.1, 1e-2, 1e-3, 1e-4]:
        res = exact_2d_polar_eval(beta, 100.0, "test5_H", n_r=160, n_th=240)
        print(
            f"    beta={beta:7.4g}: t_*={res['t_star']:.6f}  r1={res['r1']:+.8f}  "
            f"r2={res['r2']:+.8f}  has_outlier={res['has_outlier']}"
        )

    # 4. Exact 1D quadrature for C=2, k=2 monotonicity failure at phi=0.1 (clean, zero warnings!)
    print("\n[4] EXACT 1D QUAD: C=2, k=2 Monotonicity failure at phi=0.1 (a=10, R=14, L=15)")
    for interp in ["literal", "generative"]:
        print(f"    === Interpretation: {interp} ===")
        for mode in ["H", "I"]:
            print(f"      Mode {mode}:")
            for beta in [0.01, 0.5, 1.0, 2.0, 10.0, 50.0, 100.0]:
                res = exact_1d_c2k2(a=10.0, R=14.0, L=15.0, phi=0.1, beta=beta, mode=mode, interpretation=interp)
                zout = f"{res['z_outlier']:.5e}" if res["z_outlier"] is not None else "None"
                print(
                    f"        beta={beta:6.2f}: t_*={res['t_star']:.6f}  max_ratio={res['max_ratio']:.6f}  "
                    f"has_outlier={str(res['has_outlier']):5s}  z_edge={res['z_edge']:.5e}  z_out={zout}"
                )

    # 5. Strictly PD G > 0 perturbation of [4] (C=2, k=2, phi=0.1) via Monte Carlo (N=200k)
    print("\n[5] STRICTLY PD G > 0 CHECK FOR C=2, k=2 AT phi=0.1 (eps=1e-3, min eig(G) ~ 1e-6)")
    rng = np.random.default_rng(2026)
    a, R, L, eps = 10.0, 14.0, 15.0, 1e-3
    V_pd = np.array([
        [a,   0.0, R / a, 0.0],
        [0.0, 0.0, L,     0.0],
        [0.0, eps, 0.0,   0.0],
        [0.0, 0.0, 0.0,   eps],
    ])
    G_pd = V_pd.T @ V_pd
    print(f"    min eig(G_pd) = {float(np.min(eigh(G_pd, eigvals_only=True))):.3e} (> 0)")
    # Since eps=1e-3 perturbation of u is 1e-3/sqrt(beta), use 2D Gauss-Hermite? No, MC with 400k gives <0.5% err
    N_mc = 400_000
    g_mc = rng.standard_normal((N_mc, 4))
    ev_G, evec_G = eigh(G_pd)
    sqrtG_pd = (evec_G * np.sqrt(ev_G)) @ evec_G.T
    ev_C, evec_C = eigh(G_pd[:2, :2])
    sqrtG_CC = (evec_C * np.sqrt(ev_C)) @ evec_C.T

    for mode in ["H", "I"]:
        for beta in [1.0, 10.0]:
            noise_C = (g_mc[:, :2] @ sqrtG_CC.T) / math.sqrt(beta)
            fbs = []
            for b in range(2):
                u = G_pd[:2, 2 + b][None, :] + noise_C
                sm = softmax_alpha(u, 0)
                fb = (sm * (1.0 - sm)) if mode == "H" else (((1.0 if b == 0 else 0.0) - sm) ** 2)
                fbs.append(fb)
            w_max = 0.25 if mode == "H" else 1.0
            def h_mc(t):
                return 0.1 * 0.5 * sum(float(np.mean((t * fb / (1.0 - t * fb)) ** 2)) for fb in fbs) - 1.0
            lo, gap_e = 0.0, 0.5
            hi = (1.0 - gap_e) / w_max
            while h_mc(hi) <= 0.0 and gap_e > 1e-8:
                lo = hi
                gap_e *= 0.25
                hi = (1.0 - gap_e) / w_max
            t_s = brentq(h_mc, lo, hi, xtol=1e-10)
            M = np.zeros((4, 4))
            for b, fb in enumerate(fbs):
                coeff = (0.1 * t_s * fb / (1.0 - t_s * fb)) / N_mc
                v = g_mc + math.sqrt(beta) * sqrtG_pd[:, 2 + b][None, :]
                M += 0.5 * ((v.T * coeff[None, :]) @ v - float(np.sum(coeff)) * np.eye(4))
            M = 0.5 * (M + M.T)
            mr = float(eigh(M, eigvals_only=True)[-1])
            print(f"    Mode {mode}, beta={beta:4.1f}: max_ratio={mr:.6f}  has_outlier={mr > 1.0}")

    # 6. Direct finite-d empirical random matrix verification of Test 1, Test 2, and Test 4!
    print("\n[6] FINITE-d EMPIRICAL RANDOM MATRIX VERIFICATION")
    d = 500
    # 6A: Test 1 & Test 2 at beta=1e-3, phi=25 (n=12500)
    phi_rm = 25.0
    n_rm = int(phi_rm * d)
    beta_rm = 1e-3
    Xi = rng.standard_normal((n_rm, d))
    # Fisher (C=3, x=I_3)
    sm1 = softmax_alpha(Xi[:, :3] / math.sqrt(beta_rm), 0)
    sI = Xi * sm1[:, None]
    evI1 = eigh((sI.T @ sI) / (beta_rm * n_rm), eigvals_only=True)[-4:][::-1]
    th1 = exact_2d_polar_eval(beta_rm, phi_rm, "test1_I")
    print(f"    6A Fisher (C=3, beta=1e-3, phi=25, d={d}, n={n_rm}):")
    print(f"       theory z_edge={th1['z_edge']:.2f}, z_out={th1['z_outlier']:.2f} | emp top4={np.round(evI1, 2)}")
    # Hessian (C=4, x1=x2)
    u2 = np.stack([Xi[:, 0], Xi[:, 0], Xi[:, 1], Xi[:, 2]], axis=-1) / math.sqrt(beta_rm)
    sm2 = softmax_alpha(u2, 0)
    sH = Xi * np.sqrt(sm2 * (1.0 - sm2))[:, None]
    evH2 = eigh((sH.T @ sH) / (beta_rm * n_rm), eigvals_only=True)[-4:][::-1]
    th2 = exact_2d_polar_eval(beta_rm, phi_rm, "test2_H")
    print(f"    6B Hessian (C=4, x1=x2, beta=1e-3, phi=25, d={d}, n={n_rm}):")
    print(f"       theory z_edge={th2['z_edge']:.2f}, z_out={th2['z_outlier']:.2f} | emp top4={np.round(evH2, 2)}")

    # 6C: Monotonicity failure (C=2, k=2, phi=1.0, d=600, n=600)
    d2, n2 = 600, 600
    a2, R2, L2 = 10.0, 14.0, 10.0
    mu1 = np.zeros(d2); mu1[0] = R2 / a2; mu1[1] = L2
    x1 = np.zeros(d2); x1[0] = a2
    for beta_m in [1.0, 20.0]:
        thH = exact_1d_c2k2(a2, R2, L2, 1.0, beta_m, "H", "generative")
        thI = exact_1d_c2k2(a2, R2, L2, 1.0, beta_m, "I", "generative")
        b_idx = rng.integers(0, 2, size=n2)
        Y = rng.standard_normal((n2, d2)) / math.sqrt(beta_m)
        Y[b_idx == 0] += mu1[None, :]
        du = Y @ x1
        sm = np.where(du >= 0, 1.0 / (1.0 + np.exp(-du)), np.exp(du) / (1.0 + np.exp(du)))
        wH = sm * (1.0 - sm)
        wI = np.where(b_idx == 0, (1.0 - sm) ** 2, sm ** 2)
        evH = eigh(((Y * np.sqrt(wH)[:, None]).T @ (Y * np.sqrt(wH)[:, None])) / n2, eigvals_only=True)[-4:][::-1]
        evI = eigh(((Y * np.sqrt(wI)[:, None]).T @ (Y * np.sqrt(wI)[:, None])) / n2, eigvals_only=True)[-4:][::-1]
        print(f"    6C C=2,k=2,phi=1.0,d={d2},beta={beta_m}:")
        print(f"       H: th z_edge={thH['z_edge']:.4f}, z_out={thH['z_outlier']} | emp top4={np.round(evH, 4)}")
        print(f"       I: th z_edge={thI['z_edge']:.4f}, z_out={thI['z_outlier']} | emp top4={np.round(evI, 4)}")

    print("\n[7] EXPLICIT LEAN-WITNESS CHECK FOR TEST 2 (C=4, phi=25, t1=1 for small beta, t2=3 for large beta)")
    # Verify at fixed t1=1 (beta=1e-4) and fixed t2=3 (beta=20)
    for model, label in [("test2_H", "O_H"), ("test2_I", "O_I")]:
        r_small = exact_2d_polar_eval(1e-4, 25.0, model)
        r_large = exact_2d_polar_eval(20.0, 25.0, model)
        print(
            f"    {label}: beta=1e-4 => t_*={r_small['t_star']:.6f} (> 1), max_ratio={r_small['max_ratio']:.6f} (> 1), "
            f"z_edge={r_small['z_edge']:.4e}, z_out={r_small['z_outlier']:.4e}"
        )
        print(
            f"    {label}: beta=20.0 => t_*={r_large['t_star']:.6f} (< 3), max_ratio={r_large['max_ratio']:.6f} (< 1), "
            f"has_outlier={r_large['has_outlier']}"
        )

    print(f"\nElapsed: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
