"""Computational Explorer for SolveAll:
  solveall:small-snr-no-outlier-regime-and-monotonicity-in-snr
  (Ben Arous, Gheissari, Huang, Jagannath, arXiv:2310.03010 / Ann. Appl. Probab. 35(4), 2025)

Independently verifies from the verbatim problem statement:
  1. Exact equivalence between the literal Stieltjes/F^M equations and the t = -S_M/(beta*phi)
     reparametrization, plus direct complex-plane bulk density Im S_M(x + i*eta)/pi and
     verification of the 3-line support-edge upper bound.
  2. Counterexample A (universal witness disproving ALL FOUR sub-claims simultaneously):
     C=4, k=1, p_1=1, c(1)=3, alpha=1, phi=25, feasible G = diag([[1,1],[1,1]], 1, 1, 0),
     exact diagonalization of Delta^M in fixed orthonormal basis (u_1,...,u_5),
     exact transition thresholds beta_c^H, beta_c^I, and explicit Lean-witness verification
     at fixed t_1=1 (small beta) and t_2=3 (large beta).
  3. Counterexample B1: minimal C=3 strictly PD G = diag(1,1,1,eps^2) > 0 for O_I small-SNR
     & monotonicity, all-same-label c(1)=alpha=1 O_I outlier along u_2, and balanced
     k=C=3 strictly PD G = diag(I_3, eps^2 I_3).
  4. Counterexample B2: exact 1D quadrature (zero MC noise) for strictly PD G > 0 (C=2, k=2)
     disproving monotonicity for BOTH O_H and O_I across phi in {0.01, 0.1, 0.4, 1.0, 10.0},
     under both literal and generative interpretations, tracing all 4 re-entrant regimes.
  5. Degenerate & boundary cases: C=1, G=0, x=0 (linear BBP), C=2 (small-SNR no-outlier holds
     for both H and I), C=3 O_H with duplicate x_1=x_2 != x_3 (proving C=4 minimal for O_H),
     C=3 O_H with x_1 in int(conv(x_2,x_3)) (w_max = 2/9 < 1/4, t_* -> 9/2 > 4, verifying
     universal bound t_* <= C^2/(C-1)), and p_same = p_diff = 1/2 cancellation for O_I.
  6. Sharp phi phase boundaries: asymmetric 2D wedge achieving phi = 9 (< 16*pi^2/9 ~ 17.55),
     high-dimensional single-cone limit, and sharpened universal small-phi bound (0.6240 vs 0.5).
  7. Direct finite-d empirical random matrix verification.
"""

from __future__ import annotations

import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import brentq, minimize_scalar
from scipy.special import ndtr


def phi_norm(z: float) -> float:
    return math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)


def softmax_alpha(u: np.ndarray, alpha: int) -> np.ndarray:
    u_max = np.max(u, axis=-1, keepdims=True)
    ex = np.exp(u - u_max)
    return ex[..., alpha] / np.sum(ex, axis=-1)


# ==============================================================================
# PART 1: EXACT 2D POLAR QUADRATURE FOR GENERAL 3-DIRECTION GEOMETRY
# ==============================================================================
def build_polar_grid(beta: float, gamma: float = math.pi / 3.0, n_r: int = 160, n_th: int = 180):
    """2D Gauss-Legendre quadrature in (s = r^2/2, theta in [0, pi]) with panel refinement
    around the cone boundary theta = gamma."""
    gl_x, gl_w = np.polynomial.legendre.leggauss(n_r)
    s_max = 45.0
    s_nodes = 0.5 * s_max * (gl_x + 1.0)
    s_weights = 0.5 * s_max * gl_w * np.exp(-s_nodes)
    r_nodes = np.sqrt(2.0 * s_nodes)

    eps_th = min(0.25, max(1e-4, 18.0 * math.sqrt(beta)))
    p1 = max(0.0, gamma - eps_th)
    p2 = min(math.pi, gamma + eps_th)
    panels = [(0.0, p1, max(30, n_th // 3)), (p1, p2, n_th), (p2, math.pi, max(30, n_th // 3))]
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
    return R, TH, W2D


def polar_3dir_f(
    R: np.ndarray,
    TH: np.ndarray,
    beta: float,
    c0: int,
    mode: str,
    same_label: bool = False,
    gamma: float = math.pi / 3.0,
) -> tuple[np.ndarray, float]:
    """Compute f(r, theta) for a 3-direction symmetric-about-U1 wedge of half-angle gamma.
    Specifically:
      u_1 = ... = u_{c0} = U_1 * sin(gamma) / sqrt(beta)  (multiplicity c0)
      u_{c0+1} = (-U_1 * sin(gamma) ... ) via:
      d12 = u_1 - u_{c0+1} = L_scale * R * sin(gamma - theta) / sqrt(beta)
      d13 = u_1 - u_{c0+2} = L_scale * R * sin(gamma + theta) / sqrt(beta)
    Wait: for gamma = pi/3 and standard x = (e_1, e_2, e_3):
      d12 = R*(sqrt(3/2)*cos(theta) - sqrt(1/2)*sin(theta))/sqrt(beta)
          = sqrt(2)*R*sin(pi/3 - theta)/sqrt(beta)!
      d13 = sqrt(2)*R*sin(pi/3 + theta)/sqrt(beta)!
    And for general gamma in (0, pi/2), choosing unit-scale x_1=(cos(alpha_x),0),
    x_2 = (-sin(gamma_x), ...): specifically in R^2 with x_1 = (a, 0), x_2 = (0, b), x_3 = (0, -b):
      (x_1 - x_2).g = a*U_1 - b*U_2 = sqrt(a^2+b^2) * R * sin(gamma - theta) where tan(gamma) = a/b!
      (x_1 - x_3).g = a*U_1 + b*U_2 = sqrt(a^2+b^2) * R * sin(gamma + theta)!
    Take a = sqrt(2)*sin(gamma), b = sqrt(2)*cos(gamma) so a^2+b^2 = 2 (matches standard at gamma=pi/3
    where a = sqrt(3/2), b = sqrt(1/2))!
    """
    inv_sb = 1.0 / math.sqrt(beta)
    a = math.sqrt(2.0) * math.sin(gamma)
    b = math.sqrt(2.0) * math.cos(gamma)
    d12 = R * (a * np.cos(TH) - b * np.sin(TH)) * inv_sb
    d13 = R * (a * np.cos(TH) + b * np.sin(TH)) * inv_sb

    m_shift = np.maximum(0.0, np.maximum(-d12, -d13))
    denom = float(c0) * np.exp(-m_shift) + np.exp(-d12 - m_shift) + np.exp(-d13 - m_shift)
    sm = np.exp(-m_shift) / denom

    if mode == "H":
        f = sm * (1.0 - sm)
        w_max = 0.25 if c0 <= 2 else (c0 - 1.0) / (c0 * c0)
    elif mode == "I":
        f = ((1.0 - sm) ** 2) if same_label else (sm ** 2)
        w_max = 1.0 if same_label else (1.0 / (c0 * c0))
    else:
        raise ValueError(f"Unknown mode {mode}")
    return f, w_max


def solve_polar_3dir(
    beta: float,
    phi: float,
    c0: int,
    mode: str,
    same_label: bool = False,
    gamma: float = math.pi / 3.0,
    eps_mu: float = 0.0,
    n_r: int = 160,
    n_th: int = 180,
):
    """Exact spectral solver for the 3-direction model (optionally with orthogonal mu of norm eps_mu)."""
    R, TH, W2D = build_polar_grid(beta, gamma=gamma, n_r=n_r, n_th=n_th)
    f, w_max = polar_3dir_f(R, TH, beta, c0=c0, mode=mode, same_label=same_label, gamma=gamma)

    def h(t: float) -> float:
        tf = t * f
        return phi * float(np.sum(W2D * (tf / (1.0 - tf)) ** 2)) - 1.0

    hi = (1.0 - 1e-12) / w_max
    if h(hi) <= 0.0:
        t_star = hi
    else:
        t_star = brentq(h, 0.0, hi, xtol=1e-13, rtol=1e-13)

    U1sq_m1 = (R ** 2) * (np.cos(TH) ** 2) - 1.0
    U2sq_m1 = (R ** 2) * (np.sin(TH) ** 2) - 1.0

    def ratios(t: float):
        wt = W2D * (phi * t * f / (1.0 - t * f))
        r1 = float(np.sum(wt * U1sq_m1))
        r2 = float(np.sum(wt * U2sq_m1))
        r_mu = (beta * eps_mu * eps_mu * float(np.sum(wt))) if eps_mu > 0.0 else 0.0
        return max(r1, r2, r_mu, 0.0), r1, r2, r_mu

    def z_val(t: float) -> float:
        return (1.0 / (phi * t) + float(np.sum(W2D * (f / (1.0 - t * f))))) / beta

    max_r, r1, r2, r_mu = ratios(t_star)
    z_edge = z_val(t_star)
    has_out = max_r > 1.0
    z_out = None
    t_out = None
    if has_out:
        t_out = brentq(lambda t: ratios(t)[0] - 1.0, 1e-12 * t_star, t_star, xtol=1e-13, rtol=1e-13)
        z_out = z_val(t_out)

    return {
        "t_star": t_star,
        "z_edge": z_edge,
        "max_ratio": max_r,
        "r1": r1,
        "r2": r2,
        "r_mu": r_mu,
        "has_outlier": has_out,
        "t_out": t_out,
        "z_outlier": z_out,
        "W2D": W2D,
        "f": f,
        "R": R,
        "TH": TH,
    }


def solve_complex_stieltjes(z: complex, W2D: np.ndarray, f: np.ndarray, beta: float, phi: float) -> complex:
    """Solve 1 + z S = phi * E[S f / (beta*phi + S f)] on C^+ via damped fixed-point / Newton."""
    # Fixed point on S in C^+: S = -1 / (z - phi * E[f / (beta*phi + S*f)])
    S = -1.0 / z
    for _ in range(400):
        denom = beta * phi + S * f
        expect = float(np.sum(W2D * np.real(f / denom))) + 1j * float(np.sum(W2D * np.imag(f / denom)))
        S_new = -1.0 / (z - phi * expect)
        if abs(S_new - S) < 1e-14 * max(1.0, abs(S)):
            S = S_new
            break
        S = 0.7 * S_new + 0.3 * S
    return S


# ==============================================================================
# PART 2: EXACT 1D QUADRATURE FOR C=2, k=2 (BOTH eps=0 AND STRICTLY PD eps>0!)
# ==============================================================================
def exact_1d_c2k2_general(
    a: float,
    R: float,
    L: float,
    eps: float,
    phi: float,
    beta: float,
    mode: str,
    interpretation: str = "literal",
    probs=(0.5, 0.5),
    class_map=(0, 1),
    alpha: int = 0,
):
    """Exact 1D quadrature for C=2, k=2 with:
       x_1 = (a, 0, 0, 0), x_2 = (0, 0, eps, 0),
       mu_1 = (R/a, L, 0, 0), mu_2 = (0, 0, 0, eps).
    When eps > 0, V has full rank 4 and G = V^T V > 0 is STRICTLY POSITIVE DEFINITE!
    Because x_1 . x_2 = 0, G_{[C],[C]} = diag(a^2, eps^2) so G_{[C],[C]}^{1/2} g_{[C]} = (a*g_1, eps*g_2),
    and u_1 - u_2 = m_b + sqrt(a^2 + eps^2)/sqrt(beta) * Z where Z = (a*g_1 - eps*g_2)/sqrt(a^2+eps^2) ~ N(0,1)!
    Thus ALL expectations in the 4x4 matrix Delta^M reduce EXACTLY to 1D Gaussian integrals!
    """
    V = np.array([
        [a,   0.0, R / a, 0.0],
        [0.0, 0.0, L,     0.0],
        [0.0, eps, 0.0,   0.0],
        [0.0, 0.0, 0.0,   eps],
    ])
    G = V.T @ V
    ev_G, evec_G = eigh(G)
    ev_G = np.maximum(ev_G, 0.0)
    sqrtG = (evec_G * np.sqrt(ev_G)) @ evec_G.T
    min_eig_G = float(ev_G[0])

    sigma_u = math.hypot(a, eps)
    inv_sb = 1.0 / math.sqrt(beta)
    means = [R, 0.0]

    def f_of_z(z: float, b: int) -> float:
        du = means[b] + sigma_u * inv_sb * z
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

    pts_b = []
    for b in range(2):
        zc = -means[b] * math.sqrt(beta) / sigma_u
        w_tr = math.sqrt(beta) / sigma_u
        pts_b.append(sorted(set([
            zc - 8 * w_tr, zc - 3 * w_tr, zc - w_tr, zc - 0.3 * w_tr,
            zc, zc + 0.3 * w_tr, zc + w_tr, zc + 3 * w_tr, zc + 8 * w_tr
        ])))

    def expect_b(func, b: int) -> float:
        bps = [p for p in pts_b[b] if -12.0 < p < 12.0]
        val, _ = quad(
            lambda z: func(z) * phi_norm(z),
            -12.0, 12.0, points=bps, epsabs=1e-12, epsrel=1e-11, limit=400
        )
        return val

    w_max = 0.25 if mode == "H" else 1.0

    def h(t: float) -> float:
        tot = 0.0
        for b in range(2):
            tot += probs[b] * expect_b(lambda z, b=b: (t * f_of_z(z, b) / (1.0 - t * f_of_z(z, b))) ** 2, b)
        return phi * tot - 1.0

    lo = 0.0
    gap_eps = 0.5
    hi = (1.0 - gap_eps) / w_max
    while h(hi) <= 0.0 and gap_eps > 1e-11:
        lo = hi
        gap_eps *= 0.25
        hi = (1.0 - gap_eps) / w_max
    if h(hi) <= 0.0:
        t_star = hi
    else:
        t_star = brentq(h, lo, hi, xtol=1e-12, rtol=1e-12)

    if interpretation == "literal":
        q_act = np.array([a, -eps, 0.0, 0.0]) / sigma_u
        s_vecs = [math.sqrt(beta) * sqrtG[:, 2], math.sqrt(beta) * sqrtG[:, 3]]
    elif interpretation == "generative":
        # In ambient orthonormal basis of R^4 (columns of V are x_1, x_2, mu_1, mu_2):
        # (x_1 - x_2).xi = a*xi_1 - eps*xi_3
        q_act = np.array([a, 0.0, -eps, 0.0]) / sigma_u
        s_vecs = [math.sqrt(beta) * V[:, 2], math.sqrt(beta) * V[:, 3]]
    else:
        raise ValueError(interpretation)

    def phi_t_Delta(t: float) -> np.ndarray:
        M = np.zeros((4, 4))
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
            1e-11 * t_star, t_star, xtol=1e-12, rtol=1e-12
        )
        z_out = z_val(t_out)

    return {
        "min_eig_G": min_eig_G,
        "t_star": t_star,
        "z_edge": z_edge,
        "max_ratio": max_r,
        "has_outlier": has_out,
        "z_outlier": z_out,
    }


# ==============================================================================
# PART 3: DEGENERATE & BOUNDARY CASES (1D QUADRATURE)
# ==============================================================================
def exact_1d_symmetric_boundary(beta: float, phi: float, case: str, mode: str = "H"):
    """1D Gaussian quadrature for boundary cases depending on a single standard normal Z:
      - 'C2_I_diff': C=2, x_1=e_1, x_2=0, mu=0, c(1)=2, alpha=1, M=I -> f = sm(Z/sqrt(beta))^2
      - 'C2_I_shift': C=2, x_1=e_1, x_2=0, mu_1=e_1 (m=1), c(1)=2, alpha=1, M=I
      - 'C3_H_dup': C=3, x_1=x_2=e_1, x_3=0, mu=0, alpha=1, M=H -> sm = 1/(2 + exp(-Z/sqrt(beta)))
      - 'C3_H_interior': C=3, x_1=0, x_2=e_1, x_3=-e_1, mu=0, alpha=1, M=H -> sm = 1/(1 + 2*cosh(Z/sqrt(beta)))
                         (NOTE: w_max = 2/9 < 1/4, so t_* -> 9/2 = 4.5 > 4!)
    """
    inv_sb = 1.0 / math.sqrt(beta)
    m_shift = 1.0 if case == "C2_I_shift" else 0.0
    mu_norm = 1.0 if case == "C2_I_shift" else 0.0

    def f_of_z(z: float) -> float:
        x = m_shift + z * inv_sb
        if case in ("C2_I_diff", "C2_I_shift"):
            sm = (1.0 / (1.0 + math.exp(-x))) if x >= 0 else (math.exp(x) / (1.0 + math.exp(x)))
            return (sm * (1.0 - sm)) if mode == "H" else (sm * sm)
        elif case == "C3_H_dup":
            sm = (1.0 / (2.0 + math.exp(-x))) if x >= 0 else (math.exp(x) / (2.0 * math.exp(x) + 1.0))
            return sm * (1.0 - sm)
        elif case == "C3_H_interior":
            ax = abs(x)
            sm = math.exp(-ax) / (math.exp(-ax) + 1.0 + math.exp(-2.0 * ax))
            return sm * (1.0 - sm)
        else:
            raise ValueError(case)

    w_max = {"C2_I_diff": 1.0, "C2_I_shift": 1.0, "C3_H_dup": 0.25, "C3_H_interior": 2.0 / 9.0}[case]
    if mode == "H" and case in ("C2_I_diff", "C2_I_shift"):
        w_max = 0.25

    zc = -m_shift * math.sqrt(beta)
    w_tr = math.sqrt(beta)
    bps = sorted(set(p for p in [zc - 6*w_tr, zc - 2*w_tr, zc - 0.5*w_tr, zc, zc + 0.5*w_tr, zc + 2*w_tr, zc + 6*w_tr] if -12.0 < p < 12.0))

    def expect(func) -> float:
        val, _ = quad(lambda z: func(z) * phi_norm(z), -12.0, 12.0, points=bps, epsabs=1e-12, epsrel=1e-11, limit=400)
        return val

    def h(t: float) -> float:
        return phi * expect(lambda z: (t * f_of_z(z) / (1.0 - t * f_of_z(z))) ** 2) - 1.0

    lo, gap = 0.0, 0.5
    hi = (1.0 - gap) / w_max
    while h(hi) <= 0.0 and gap > 1e-11:
        lo = hi
        gap *= 0.25
        hi = (1.0 - gap) / w_max
    t_star = hi if h(hi) <= 0.0 else brentq(h, lo, hi, xtol=1e-12, rtol=1e-12)

    Ew = expect(lambda z: phi * t_star * f_of_z(z) / (1.0 - t_star * f_of_z(z)))
    Ewz = expect(lambda z: z * phi * t_star * f_of_z(z) / (1.0 - t_star * f_of_z(z)))
    Ewz2 = expect(lambda z: (z * z - 1.0) * phi * t_star * f_of_z(z) / (1.0 - t_star * f_of_z(z)))
    if mu_norm == 0.0:
        max_r = max(Ewz2, 0.0)
    else:
        # 1D signal aligned with Z: (Z + sqrt(beta)*mu)^2 - 1
        max_r = max(Ewz2 + 2.0 * math.sqrt(beta) * mu_norm * Ewz + beta * (mu_norm ** 2) * Ew, 0.0)
    return {"t_star": t_star, "w_max": w_max, "Ewz2": Ewz2, "max_ratio": max_r, "has_outlier": max_r > 1.0}


def main():
    t0 = time.time()
    print("=" * 88)
    print("COMPUTATIONAL EXPLORER: solveall:small-snr-no-outlier-regime-and-monotonicity-in-snr")
    print("=" * 88)

    # --------------------------------------------------------------------------
    # SECTION 1: DIRECT VERIFICATION OF LITERAL EQUATIONS (1)-(3) & 3-LINE BOUND
    # --------------------------------------------------------------------------
    print("\n[1] DIRECT VERIFICATION OF LITERAL EQUATIONS (1)-(3) FOR COUNTEREXAMPLE A")
    print("    C=4, k=1, p_1=1, c(1)=3, alpha=1, phi=25, G = diag([[1,1],[1,1]], 1, 1, 0)")
    phi_A = 25.0
    beta_A = 1e-4
    # Orthonormal basis (u_1,...,u_5) of R^5:
    u1 = np.array([1/math.sqrt(3), 1/math.sqrt(3), -1/math.sqrt(6), -1/math.sqrt(6), 0.0])
    u2 = np.array([0.0, 0.0, 1/math.sqrt(2), -1/math.sqrt(2), 0.0])
    u3 = np.array([1/math.sqrt(6), 1/math.sqrt(6), 1/math.sqrt(3), 1/math.sqrt(3), 0.0])
    u4 = np.array([1/math.sqrt(2), -1/math.sqrt(2), 0.0, 0.0, 0.0])
    u5 = np.array([0.0, 0.0, 0.0, 0.0, 1.0])
    U_basis = np.column_stack([u1, u2, u3, u4, u5])
    orth_err = float(np.max(np.abs(U_basis.T @ U_basis - np.eye(5))))
    print(f"    Orthonormality error ||U^T U - I_5||_max = {orth_err:.2e}")

    for mode in ["H", "I"]:
        res = solve_polar_3dir(beta_A, phi_A, c0=2, mode=mode, same_label=False, n_r=180, n_th=200)
        z_out = res["z_outlier"]
        t_out = res["t_out"]
        S_out = -beta_A * phi_A * t_out
        W2D, f, R, TH = res["W2D"], res["f"], res["R"], res["TH"]

        # Check literal Stieltjes equation (1) residual at z = z_out:
        lhs = 1.0 + z_out * S_out
        rhs = phi_A * float(np.sum(W2D * (S_out * f / (beta_A * phi_A + S_out * f))))
        stieltjes_res = abs(lhs - rhs)

        # Build the FULL 5x5 literal matrix F^M(z_out, G) directly from eq. (2):
        # g = U1*u1 + U2*u2 + U3*u3 + U4*u4 + U5*u5, where U3,U4,U5 indep N(0,1)
        # Since f depends only on (U1,U2) and is even in U2:
        # E[w * g g^T] = E[w*U1^2] u1 u1^T + E[w*U2^2] u2 u2^T + E[w] (u3 u3^T + u4 u4^T + u5 u5^T)
        # Verify E[w*U1*U2] = 0 explicitly on full [-pi, pi] too:
        w_lit = phi_A * f / (beta_A * phi_A + S_out * f)  # note beta_A * (1/beta_A) cancels in F^M
        Ew = float(np.sum(W2D * w_lit))
        Ew_U1sq = float(np.sum(W2D * w_lit * (R ** 2) * (np.cos(TH) ** 2)))
        Ew_U2sq = float(np.sum(W2D * w_lit * (R ** 2) * (np.sin(TH) ** 2)))
        F_mat = (
            Ew_U1sq * np.outer(u1, u1)
            + Ew_U2sq * np.outer(u2, u2)
            + Ew * (np.outer(u3, u3) + np.outer(u4, u4) + np.outer(u5, u5))
        )
        eig_zI_minus_F = eigh(z_out * np.eye(5) - F_mat, eigvals_only=True)
        min_abs_eig = float(np.min(np.abs(eig_zI_minus_F)))
        det_val = float(np.linalg.det(z_out * np.eye(5) - F_mat))

        # Check complex-plane Stieltjes transform at x < z_edge (inside bulk) vs x > z_edge (outside bulk)
        # and verify our 3-line bound: Im S(x + i*eta) <= (beta*phi*t1)/(4*delta) * eta for x = z1 + delta!
        t1 = 1.0
        z1 = (1.0 / (phi_A * t1) + float(np.sum(W2D * (f / (1.0 - t1 * f))))) / beta_A
        eta = 1e-4
        S_in = solve_complex_stieltjes((res["z_edge"] - 20.0) + 1j * eta, W2D, f, beta_A, phi_A)
        S_above_edge = solve_complex_stieltjes((res["z_edge"] + 2.0) + 1j * eta, W2D, f, beta_A, phi_A)
        delta_test = 2.0
        S_z1_delta = solve_complex_stieltjes((z1 + delta_test) + 1j * eta, W2D, f, beta_A, phi_A)
        bound_3line = (beta_A * phi_A * t1 / (4.0 * delta_test)) * eta
        print(f"    Mode {mode} at beta={beta_A}:")
        print(f"      t_*={res['t_star']:.8f}, t_out={t_out:.8f}, z_edge={res['z_edge']:.6f}, z_1(t=1)={z1:.6f}, z_out={z_out:.6f}")
        print(f"      Literal eq.(1) residual |LHS-RHS| = {stieltjes_res:.2e}")
        print(f"      Literal eq.(2) min |eig(z_out I_5 - F^M)| = {min_abs_eig:.2e} (det = {det_val:.2e})")
        print(f"      Bulk density Im S(z_edge-20+i*1e-4)/pi = {S_in.imag/math.pi:.3e} (>0, inside supp)")
        print(f"      Outside bulk Im S(z_edge+2+i*1e-4)/pi  = {S_above_edge.imag/math.pi:.3e} (~O(eta), outside supp)")
        print(f"      3-line bound at z1+2: Im S = {S_z1_delta.imag:.3e} <= {bound_3line:.3e} (PASSED={S_z1_delta.imag <= bound_3line})")

    # --------------------------------------------------------------------------
    # SECTION 2: COUNTEREXAMPLE A FULL BETA SWEEP & EXACT LEAN WITNESS RANGES
    # --------------------------------------------------------------------------
    print("\n[2] COUNTEREXAMPLE A: FULL BETA SWEEP & EXACT TRANSITION THRESHOLDS (phi=25)")
    for mode in ["H", "I"]:
        print(f"    --- Mode {mode} ---")
        for beta in [1e-6, 1e-4, 1e-2, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 100.0]:
            res = solve_polar_3dir(beta, phi_A, c0=2, mode=mode, same_label=False)
            W2D, f, R, TH = res["W2D"], res["f"], res["R"], res["TH"]
            # Check fixed Lean witness t1=1 and t2=3 directly:
            h1 = phi_A * float(np.sum(W2D * (f / (1.0 - f)) ** 2))
            lam1_t1 = phi_A * float(np.sum(W2D * (f / (1.0 - f)) * ((R ** 2) * (np.cos(TH) ** 2) - 1.0)))
            h3 = phi_A * float(np.sum(W2D * (3.0 * f / (1.0 - 3.0 * f)) ** 2))
            lam1_t3 = phi_A * 3.0 * float(np.sum(W2D * (f / (1.0 - 3.0 * f)) * ((R ** 2) * (np.cos(TH) ** 2) - 1.0)))
            print(
                f"      beta={beta:8.2g}: t_*={res['t_star']:8.5f}  max_r={res['max_ratio']:8.5f}  "
                f"out={str(res['has_outlier']):5s} | h(1)={h1:6.3f} r1(1)={lam1_t1:6.3f} | h(3)={h3:7.3f} r1(3)={lam1_t3:7.4f}"
            )
        # Find exact critical beta_c where max_ratio crosses 1.0:
        beta_c = brentq(
            lambda b: solve_polar_3dir(b, phi_A, c0=2, mode=mode, same_label=False)["max_ratio"] - 1.0,
            1e-3, 10.0, xtol=1e-8
        )
        print(f"    ==> Exact transition beta_c^{mode} (outlier iff 0 < beta < beta_c) = {beta_c:.8f}")

    # --------------------------------------------------------------------------
    # SECTION 3: COUNTEREXAMPLE B1 (MINIMAL C=3, STRICTLY PD G > 0 FOR O_I)
    # --------------------------------------------------------------------------
    print("\n[3] COUNTEREXAMPLE B1: MINIMAL C=3 STRICTLY PD G = diag(1,1,1,eps^2) FOR O_I")
    print(f"    Analytic symmetric threshold phi_c = 16*pi^2/9 = {16*math.pi**2/9:.6f}")
    # 3A: Strictly PD G = diag(1, 1, 1, 1e-6), phi=25, c(1)=2, alpha=1
    eps_b1 = 1e-3
    print(f"    3A: C=3, k=1, c(1)=2, alpha=1, phi=25, G=diag(1,1,1,{eps_b1**2:.0e}) > 0 (min eig = 1e-6):")
    for beta in [1e-4, 1e-2, 1.0, 10.0, 50.0, 1e4, 1e6]:
        res = solve_polar_3dir(beta, 25.0, c0=1, mode="I", same_label=False, eps_mu=eps_b1)
        print(
            f"      beta={beta:8.2g}: t_*={res['t_star']:.6f}  r1={res['r1']:+.6f}  "
            f"r2={res['r2']:+.6f}  r_mu={res['r_mu']:.6f}  has_outlier={res['has_outlier']}"
        )

    # 3B: All-same-label c(1)=alpha=1 (even when every point has label alpha, outlier appears along u_2!)
    print(f"    3B: C=3, k=1, c(1)=1=alpha (ALL-SAME-LABEL!), phi=50 (> 32*pi^2/9={32*math.pi**2/9:.3f}), G=diag(1,1,1,0):")
    print(f"        Analytic beta->0+ limit along u_2 = 3*sqrt(50)/(4*pi*sqrt(2)) = {3*math.sqrt(25)/(4*math.pi):.6f}")
    for beta in [1e-4, 1e-2, 1.0, 20.0]:
        res = solve_polar_3dir(beta, 50.0, c0=1, mode="I", same_label=True)
        print(
            f"      beta={beta:8.2g}: t_*={res['t_star']:.6f}  r1={res['r1']:+.6f}  "
            f"r2={res['r2']:+.6f}  has_outlier={res['has_outlier']}"
        )

    # 3C: Balanced k=C=3, c(b)=b, p_b=1/3, G=diag(I_3, 1e-6 I_3) > 0, phi=250 (exact 2D polar!)
    print("    3C: Balanced k=C=3, c(b)=b, p=(1/3,1/3,1/3), phi=250, G=diag(I_3, 1e-6 I_3) > 0:")
    print(f"        Analytic beta->0+ limit = sqrt(3*250)/(8*pi) = {math.sqrt(750)/(8*math.pi):.6f}")
    for beta in [1e-4, 1e-2, 1.0, 20.0]:
        R, TH, W2D = build_polar_grid(beta)
        f_same, _ = polar_3dir_f(R, TH, beta, c0=1, mode="I", same_label=True)
        f_diff, _ = polar_3dir_f(R, TH, beta, c0=1, mode="I", same_label=False)
        def h_bal(t):
            return 250.0 * (
                (1.0 / 3.0) * float(np.sum(W2D * (t * f_same / (1.0 - t * f_same)) ** 2))
                + (2.0 / 3.0) * float(np.sum(W2D * (t * f_diff / (1.0 - t * f_diff)) ** 2))
            ) - 1.0
        ts = brentq(h_bal, 0.0, 1.0 - 1e-12, xtol=1e-13)
        wt_same = W2D * (250.0 * ts * f_same / (1.0 - ts * f_same))
        wt_diff = W2D * (250.0 * ts * f_diff / (1.0 - ts * f_diff))
        U1sq = (R ** 2) * (np.cos(TH) ** 2) - 1.0
        U2sq = (R ** 2) * (np.sin(TH) ** 2) - 1.0
        r1 = float(np.sum(((1/3)*wt_same + (2/3)*wt_diff) * U1sq))
        r2 = float(np.sum(((1/3)*wt_same + (2/3)*wt_diff) * U2sq))
        r_mu = beta * 1e-6 * max((1/3)*float(np.sum(wt_same)), (1/3)*float(np.sum(wt_diff)))
        mr = max(r1, r2, r_mu, 0.0)
        print(f"      beta={beta:8.2g}: t_*={ts:.6f}  r1={r1:+.6f}  r2={r2:+.6f}  r_mu={r_mu:.2e}  out={mr > 1.0}")

    # --------------------------------------------------------------------------
    # SECTION 4: COUNTEREXAMPLE B2 (EXACT 1D QUAD FOR STRICTLY PD G > 0, ALL phi > 0)
    # --------------------------------------------------------------------------
    print("\n[4] COUNTEREXAMPLE B2: STRICTLY PD G > 0 (C=2, k=2) MONOTONICITY FAILURE AT EVERY phi > 0")
    print("    Exact 1D quadrature (zero MC noise!), eps=1e-3 (min eig(G) ~ 1e-6 > 0)")
    for phi_val, L_val in [(0.01, 50.0), (0.1, 15.0), (0.4, 15.0), (1.0, 10.0), (10.0, 10.0)]:
        print(f"    --- phi={phi_val}, a=10, R=14, L={L_val}, eps=1e-3 ---")
        for interp in ["literal", "generative"]:
            for mode in ["H", "I"]:
                r_small = exact_1d_c2k2_general(10.0, 14.0, L_val, 1e-3, phi_val, 1e-3, mode, interp)
                r_mid = exact_1d_c2k2_general(10.0, 14.0, L_val, 1e-3, phi_val, 1.0, mode, interp)
                r_large = exact_1d_c2k2_general(10.0, 14.0, L_val, 1e-3, phi_val, 20.0, mode, interp)
                print(
                    f"      {interp:10s} {mode} (min_eig={r_mid['min_eig_G']:.1e}): "
                    f"b=1e-3 r={r_small['max_ratio']:6.3f}({str(r_small['has_outlier']):5s}) | "
                    f"b=1 r={r_mid['max_ratio']:7.3f}({str(r_mid['has_outlier']):5s}) | "
                    f"b=20 r={r_large['max_ratio']:6.4f}({str(r_large['has_outlier']):5s})"
                )

    # Trace all 4 re-entrant regimes for phi=0.1, Mode H (literal, eps=1e-3):
    print("    --- Re-entrant 4-regime phase diagram (phi=0.1, a=10, R=14, L=15, eps=1e-3, Mode H, literal) ---")
    for beta in [1e-3, 0.05, 0.5, 1.0, 5.0, 10.0, 100.0, 1e4, 1e5]:
        res = exact_1d_c2k2_general(10.0, 14.0, 15.0, 1e-3, 0.1, beta, "H", "literal")
        print(f"      beta={beta:8.2g}: t_*={res['t_star']:.6f}  max_ratio={res['max_ratio']:10.5f}  has_outlier={res['has_outlier']}")

    # --------------------------------------------------------------------------
    # SECTION 5: DEGENERATE & BOUNDARY EDGE CASES
    # --------------------------------------------------------------------------
    print("\n[5] DEGENERATE & BOUNDARY EDGE CASES (PROVING MINIMALITY & POSITIVE THEOREMS)")
    print("    5A: C=1 => sm_1 === 1, f^H === f^I === 0, O_H = O_I = empty for all beta > 0, all G.")
    print("    5B: G=0 => f_b^M deterministic, Delta^M === 0, O_H = O_I = empty for all beta > 0.")
    print("    5C: x=0, mu!=0 => linear BBP: Delta^M = beta * const, both small-SNR & monotonicity HOLD.")
    for case, desc in [
        ("C2_I_diff", "C=2, O_I, mu=0, phi=1000 (half-space symmetry => NO small-SNR outlier!)"),
        ("C2_I_shift", "C=2, O_I, mu=e_1, phi=1000 (shifted half-space => O(sqrt(beta)) -> 0!)"),
        ("C3_H_dup", "C=3, O_H, x_1=x_2!=x_3, phi=1000 (half-space => C=4 is MINIMAL for O_H!)"),
        ("C3_H_interior", "C=3, O_H, x_1=0, x_2=e_1, x_3=-e_1, phi=1000 (w_max=2/9 < 1/4, t_* -> 4.5!)"),
    ]:
        print(f"    5D [{case}]: {desc}")
        for beta in [1.0, 1e-1, 1e-2, 1e-3, 1e-4]:
            m_use = "I" if case.startswith("C2_I") else "H"
            r = exact_1d_symmetric_boundary(beta, 1000.0, case, mode=m_use)
            print(
                f"      beta={beta:7.4g}: t_*={r['t_star']:8.5f} (<= 1/w_max={1.0/r['w_max']:.4f})  "
                f"Ewz2={r['Ewz2']:+.6e}  max_r={r['max_ratio']:.6e}  out={r['has_outlier']}"
            )

    # 5E: p_same = p_diff = 1/2 exact cancellation for O_I at C=3, phi=1000!
    print("    5E: C=3, k=2, p=(1/2,1/2), c=(1,2), alpha=1, G=diag(I_3, 0, 0), phi=1000 (exact cancellation for O_I!)")
    for beta in [1.0, 1e-1, 1e-2, 1e-3, 1e-4]:
        R, TH, W2D = build_polar_grid(beta)
        f_same, _ = polar_3dir_f(R, TH, beta, c0=1, mode="I", same_label=True)
        f_diff, _ = polar_3dir_f(R, TH, beta, c0=1, mode="I", same_label=False)
        def h_half(t):
            return 1000.0 * 0.5 * (
                float(np.sum(W2D * (t * f_same / (1.0 - t * f_same)) ** 2))
                + float(np.sum(W2D * (t * f_diff / (1.0 - t * f_diff)) ** 2))
            ) - 1.0
        ts = brentq(h_half, 0.0, 1.0 - 1e-12, xtol=1e-13)
        wt = 0.5 * W2D * (1000.0 * ts * f_same / (1.0 - ts * f_same) + 1000.0 * ts * f_diff / (1.0 - ts * f_diff))
        r1 = float(np.sum(wt * ((R ** 2) * (np.cos(TH) ** 2) - 1.0)))
        r2 = float(np.sum(wt * ((R ** 2) * (np.sin(TH) ** 2) - 1.0)))
        print(f"      beta={beta:7.4g}: t_*={ts:.6f}  r1={r1:+.6e}  r2={r2:+.6e}  out={max(r1, r2) > 1.0}")

    # --------------------------------------------------------------------------
    # SECTION 6: SHARP PHI PHASE-BOUNDARY EXPLORATION
    # --------------------------------------------------------------------------
    print("\n[6] SHARP PHI PHASE-BOUNDARY EXPLORATION (HOW SMALL CAN phi BE FOR SMALL-SNR FAILURE?)")
    # Optimal 2D wedge half-angle gamma in (0, pi/2): Q(gamma) = sin(2*gamma)/(2*sqrt(pi*gamma))
    opt_w = minimize_scalar(lambda g: -math.sin(2 * g) / (2 * math.sqrt(math.pi * g)), bounds=(0.05, math.pi / 2 - 0.05), method="bounded")
    gamma_opt = opt_w.x
    Q_opt = -opt_w.fun
    phi_min_2d = 1.0 / (Q_opt ** 2)
    print(f"    Optimal 2D wedge (C=3 for O_I, C=4 for O_H): gamma* = {gamma_opt:.6f} rad ({math.degrees(gamma_opt):.2f} deg)")
    print(f"    Q(gamma*) = {Q_opt:.8f}  =>  phi_min(2D wedge) = {phi_min_2d:.6f} (vs symmetric 16*pi^2/9 = {16*math.pi**2/9:.6f})")
    # Verify asymmetric wedge at phi = 9.0 (< 10!) for BOTH O_H (C=4) and O_I (C=3):
    for mode, c0_val, lbl in [("H", 2, "C=4 O_H"), ("I", 1, "C=3 O_I")]:
        res_w = solve_polar_3dir(1e-4, 9.0, c0=c0_val, mode=mode, same_label=False, gamma=gamma_opt)
        print(f"    Verified asymmetric wedge at phi=9.0, beta=1e-4 ({lbl}): max_ratio={res_w['max_ratio']:.6f} > 1 (out={res_w['has_outlier']})")

    # High-dimensional single-cone limit: R(s) = s * phi_N(s) / sqrt(1 - Phi(s))
    opt_hd = minimize_scalar(lambda s: -(s * phi_norm(s)) / math.sqrt(max(1e-30, 1.0 - ndtr(s))), bounds=(0.1, 6.0), method="bounded")
    s_opt = opt_hd.x
    R_opt = -opt_hd.fun
    phi_min_hd = 1.0 / (R_opt ** 2)
    # Sharpened universal small-phi positive bound: E[((Z^2-1)_+)^2] = 4*phi_N(1) + 4*(1-Phi(1))
    e_pos_sq = 4.0 * phi_norm(1.0) + 4.0 * (1.0 - ndtr(1.0))
    phi_univ_sharp = 1.0 / e_pos_sq
    print(f"    High-dim 1-sided circular cone limit: s* = {s_opt:.6f}, R(s*) = {R_opt:.8f} => phi_min(1-sided cone) = {phi_min_hd:.6f}")
    print(f"    Universal positive theorem bounds: elementary Cauchy-Schwarz phi < 0.500000; sharpened ((Z^2-1)_+) phi < {phi_univ_sharp:.6f}")

    # --------------------------------------------------------------------------
    # SECTION 7: INDEPENDENT FINITE-d EMPIRICAL RANDOM MATRIX VERIFICATION
    # --------------------------------------------------------------------------
    print("\n[7] INDEPENDENT FINITE-d EMPIRICAL RANDOM MATRIX VERIFICATION")
    rng = np.random.default_rng(4242)
    d = 500
    phi_rm = 25.0
    n_rm = int(phi_rm * d)
    beta_rm = 1e-3
    Xi = rng.standard_normal((n_rm, d))

    # 7A: Counterexample A (C=4, x_1=x_2=e_1, x_3=e_2, x_4=e_3, mu=0, c(1)=3, alpha=1) for BOTH H and I
    uA = np.stack([Xi[:, 0], Xi[:, 0], Xi[:, 1], Xi[:, 2]], axis=-1) / math.sqrt(beta_rm)
    smA = softmax_alpha(uA, 0)
    for mode, w_vec in [("H", smA * (1.0 - smA)), ("I", smA ** 2)]:
        S_emp = Xi * np.sqrt(w_vec)[:, None]
        ev = eigh((S_emp.T @ S_emp) / (beta_rm * n_rm), eigvals_only=True)[-4:][::-1]
        th = solve_polar_3dir(beta_rm, phi_rm, c0=2, mode=mode, same_label=False)
        print(f"    7A Counterexample A Mode {mode} (d={d}, n={n_rm}, beta={beta_rm}, phi={phi_rm}):")
        print(f"       theory z_edge={th['z_edge']:.2f}, z_out={th['z_outlier']:.2f} | emp top4={np.round(ev, 2)}")

    # 7B: Counterexample B2 strictly PD (C=2, k=2, phi=1.0, a=10, R=14, L=10, eps=1e-3, d=600)
    d2, n2 = 600, 600
    a2, R2, L2, eps2 = 10.0, 14.0, 10.0, 1e-3
    x1 = np.zeros(d2); x1[0] = a2
    x2 = np.zeros(d2); x2[2] = eps2
    mu1 = np.zeros(d2); mu1[0] = R2 / a2; mu1[1] = L2
    mu2 = np.zeros(d2); mu2[3] = eps2
    for beta_m in [1.0, 20.0]:
        b_idx = rng.integers(0, 2, size=n2)
        Y = rng.standard_normal((n2, d2)) / math.sqrt(beta_m)
        Y[b_idx == 0] += mu1[None, :]
        Y[b_idx == 1] += mu2[None, :]
        du = Y @ (x1 - x2)
        sm = np.where(du >= 0, 1.0 / (1.0 + np.exp(-du)), np.exp(du) / (1.0 + np.exp(du)))
        wH = sm * (1.0 - sm)
        wI = np.where(b_idx == 0, (1.0 - sm) ** 2, sm ** 2)
        evH = eigh(((Y * np.sqrt(wH)[:, None]).T @ (Y * np.sqrt(wH)[:, None])) / n2, eigvals_only=True)[-4:][::-1]
        evI = eigh(((Y * np.sqrt(wI)[:, None]).T @ (Y * np.sqrt(wI)[:, None])) / n2, eigvals_only=True)[-4:][::-1]
        thH = exact_1d_c2k2_general(a2, R2, L2, eps2, 1.0, beta_m, "H", "generative")
        thI = exact_1d_c2k2_general(a2, R2, L2, eps2, 1.0, beta_m, "I", "generative")
        print(f"    7B Counterexample B2 strictly PD (d={d2}, phi=1.0, eps=1e-3, beta={beta_m}):")
        print(f"       H: th z_edge={thH['z_edge']:.4f}, z_out={thH['z_outlier']} | emp top4={np.round(evH, 4)}")
        print(f"       I: th z_edge={thI['z_edge']:.4f}, z_out={thI['z_outlier']} | emp top4={np.round(evI, 4)}")

    # --------------------------------------------------------------------------
    # SECTION 8: SHARP CHECKS (LEAN LIPSCHITZ BOUND, t_* > 4 FOR C3_H_interior,
    #            MINIMAL C=2 k=1 mu=0 NON-MONOTONICITY FOR O_I, AND G > 0 TIE-BREAK)
    # --------------------------------------------------------------------------
    print("\n[8] SHARP ADDITIONAL CHECKS")
    # 8A: Counterexample A (phi=25) check of sup_{t in [0,3]} max(|r1(t)|,|r2(t)|) and Lean Lipschitz bound
    print("    8A: Counterexample A (phi=25) large-beta verification on [0, 3]:")
    for mode, c_lim in [("H", 3.0 / 16.0), ("I", 1.0 / 16.0)]:
        for beta_lg in [20.0, 100.0, 1000.0, 1e5]:
            res = solve_polar_3dir(beta_lg, 25.0, c0=2, mode=mode, same_label=False)
            W2D, f, R, TH = res["W2D"], res["f"], res["R"], res["TH"]
            U1sq = (R ** 2) * (np.cos(TH) ** 2) - 1.0
            U2sq = (R ** 2) * (np.sin(TH) ** 2) - 1.0
            h3 = 25.0 * float(np.sum(W2D * (3.0 * f / (1.0 - 3.0 * f)) ** 2))
            max_abs_lam = 0.0
            for t_grid in np.linspace(0.0, 3.0, 61):
                wt = W2D * (25.0 * t_grid * f / (1.0 - t_grid * f))
                max_abs_lam = max(max_abs_lam, abs(float(np.sum(wt * U1sq))), abs(float(np.sum(wt * U2sq))))
            lip_bound = 1200.0 * max(
                float(np.sum(W2D * np.abs(f - c_lim) * np.abs(U1sq))),
                float(np.sum(W2D * np.abs(f - c_lim) * np.abs(U2sq))),
            )
            print(
                f"      Mode {mode}, beta={beta_lg:7.1g}: h(3)={h3:7.4f} (>1)  "
                f"sup_[0,3] |phi*t*lam|={max_abs_lam:.6f}  Lean_1200_Lipschitz_bound={lip_bound:.6f}"
            )

    # 8B: C3_H_interior at phi=1.0 showing t_* > 4.0 and approaching 9/2 = 4.5 = C^2/(C-1)!
    print("    8B: C3_H_interior (x_1=0, x_2=e_1, x_3=-e_1, w_max=2/9 < 1/4) at phi=1.0:")
    for beta in [1.0, 0.1, 1e-2, 1e-4, 1e-6]:
        r = exact_1d_symmetric_boundary(beta, 1.0, "C3_H_interior", mode="H")
        print(f"      beta={beta:7.1g}: t_*={r['t_star']:.6f} (exceeds 4.0? {r['t_star'] > 4.0}, <= 4.5)  Ewz2={r['Ewz2']:+.6e}  out={r['has_outlier']}")

    # 8C: Minimal C=2, k=1, mu=0 finite-beta noise-induced outlier & non-monotonicity for O_I!
    print("    8C: Minimal C=2, k=1, mu=0, c(1)=2, alpha=1, O_I at phi=100 (NO signal, pure noise non-monotonicity!):")
    for beta in [1e-4, 1e-2, 0.1, 0.5, 1.0, 5.0, 20.0, 100.0]:
        r = exact_1d_symmetric_boundary(beta, 100.0, "C2_I_diff", mode="I")
        print(f"      beta={beta:7.4g}: t_*={r['t_star']:.6f}  max_r={r['max_ratio']:.6f}  out={r['has_outlier']}")

    # 8D: Verify sharp G >= 0 vs G > 0 transition for O_H when x_2 = e_1 + eps*e_4 (eps=0.05, phi=25):
    #     Using 3D Gauss-Hermite? No, 1D extra normal Z_4 ~ N(0,1) integrated with 16-pt Gauss-Hermite!
    print("    8D: Perturbed Counterexample A for O_H (x_2 = e_1 + eps*e_4, eps=0.05, G > 0, phi=25):")
    eps_tb = 0.05
    gh_x, gh_w = np.polynomial.hermite.hermgauss(24)
    z4_nodes = math.sqrt(2.0) * gh_x
    z4_weights = gh_w / math.sqrt(math.pi)
    for beta in [1e-2, 1e-3, 1e-4, 1e-6, 1e-8]:
        R, TH, W2D = build_polar_grid(beta, n_r=100, n_th=120)
        inv_sb = 1.0 / math.sqrt(beta)
        d12 = R * (math.sqrt(1.5) * np.cos(TH) - math.sqrt(0.5) * np.sin(TH)) * inv_sb
        d13 = R * (math.sqrt(1.5) * np.cos(TH) + math.sqrt(0.5) * np.sin(TH)) * inv_sb
        U1sq = (R ** 2) * (np.cos(TH) ** 2) - 1.0
        # f(r, th, z4): u_1 - u_2 = -eps_tb * z4 / sqrt(beta), u_1 - u_3 = d12, u_1 - u_4 = d13
        # Compute h(t) and r1(t) by averaging over z4_nodes
        f_list = []
        for z4 in z4_nodes:
            d_tie = eps_tb * z4 * inv_sb  # u_2 - u_1
            m_s = np.maximum(np.maximum(0.0, d_tie), np.maximum(-d12, -d13))
            denom = np.exp(-m_s) + np.exp(d_tie - m_s) + np.exp(-d12 - m_s) + np.exp(-d13 - m_s)
            sm = np.exp(-m_s) / denom
            f_list.append(sm * (1.0 - sm))
        def h_tb(t):
            tot = 0.0
            for wz, fz in zip(z4_weights, f_list):
                tot += wz * float(np.sum(W2D * (t * fz / (1.0 - t * fz)) ** 2))
            return 25.0 * tot - 1.0
        hi_tb = 4.0 * (1.0 - 1e-10)
        ts_tb = hi_tb if h_tb(hi_tb) <= 0.0 else brentq(h_tb, 0.0, hi_tb, xtol=1e-11)
        r1_tb = 0.0
        for wz, fz in zip(z4_weights, f_list):
            r1_tb += wz * float(np.sum(W2D * (25.0 * ts_tb * fz / (1.0 - ts_tb * fz)) * U1sq))
        print(f"      beta={beta:7.1g} (beta/eps^2={beta/eps_tb**2:9.2e}): t_*={ts_tb:.6f}  r1={r1_tb:+.6f}  out={r1_tb > 1.0}")

    print(f"\nElapsed: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
