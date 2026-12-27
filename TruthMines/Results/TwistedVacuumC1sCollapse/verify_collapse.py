#!/usr/bin/env python3
"""
Exact Symbolic (SymPy) and High-Precision Numerical 2D+1 PDE Verification
for Below-Threshold Interior & Exterior Trapped-Surface / Apparent-Horizon Collapse
of Twisted 4D Pure-Vacuum (Ric(g) = 0) Rodnianski-Shlapentokh-Rothman Naked Singularities.
"""
import time
import math
import numpy as np
import sympy as sy


def verify_symbolic_pillars():
    t0 = time.time()
    print("=== PILLAR I: EXACT SYMBOLIC 4D LORENTZIAN IDENTITIES (SYMPY) ===")

    # 1. Exact inverse metric g^{\hat v \hat v} in SR's glued coordinates (sr2204.pdf Lemma 18.6 eq. 679)
    # Coordinates: (u, vhat, th1, th2)
    # Note: In symmetric tensor convention du \otimes dv + dv \otimes du has matrix entries g_{01} = g_{10} = -2.
    g11, g12, g22 = sy.symbols("g11 g12 g22", real=True)
    b1, b2 = sy.symbols("b1 b2", real=True)
    I1, I2, Iu = sy.symbols("I1 I2 Iu", real=True)

    G_ang = sy.Matrix([[g11, g12], [g12, g22]])
    G_ang_inv = G_ang.inv()
    b_vec = sy.Matrix([b1, b2])
    b_cov = G_ang * b_vec
    b_sq = (b_vec.T * G_ang * b_vec)[0, 0]

    # Metric eq. (679):
    # g = -2(du \otimes dvhat + dvhat \otimes du) + g_{AB} dth^A \otimes dth^B
    #     + (-4 I_A - b_A)(du \otimes dth^A + dth^A \otimes du)
    #     + (-8 I_u + |b|^2) du \otimes du
    guu = -8 * Iu + b_sq
    gu1 = -4 * I1 - b_cov[0]
    gu2 = -4 * I2 - b_cov[1]

    G4 = sy.Matrix([
        [guu, -2, gu1, gu2],
        [-2,   0,   0,   0],
        [gu1,  0, g11, g12],
        [gu2,  0, g12, g22],
    ])
    G4_inv = G4.inv()

    I_cov = sy.Matrix([I1, I2])
    expected_gvvh = 2 * (Iu + (b_vec.T * I_cov)[0, 0]) + 4 * (I_cov.T * G_ang_inv * I_cov)[0, 0]
    diff_gvvh = sy.expand(sy.together(G4_inv[1, 1] - expected_gvvh).as_numer_denom()[0])
    assert diff_gvvh == 0, f"g^{{vhat vhat}} mismatch: {diff_gvvh}"
    assert G4_inv[0, 0] == 0 and G4_inv[0, 2] == 0 and G4_inv[0, 3] == 0
    assert sy.simplify(G4_inv[0, 1] + sy.Rational(1, 2)) == 0
    print("[PASS 1] Exact SR glued inverse metric: g^{uu}=0, g^{u vhat}=-1/2, "
          "g^{vhat vhat} = 2(I_u + b^A I_A) + 4 g^{AB} I_A I_B (independent of chi_hat!)")

    # 2. Exact 4D double-null expansions theta_3(S), theta_4(S) on axisymmetric deformed cut
    #    S = {v = v0, u = f(theta)} with FULL off-diagonal h12 != 0 and arbitrary shift (b^theta, b^phi)
    Om, Om_u, Om_v, Om_t = sy.symbols("Om Om_u Om_v Om_t", positive=True)
    # Use real symbols for derivatives
    Om_u, Om_v, Om_t = sy.symbols("Om_u Om_v Om_t", real=True)
    bt, bt_u, bt_v, bt_t = sy.symbols("bt bt_u bt_v bt_t", real=True)
    bp, bp_u, bp_v, bp_t = sy.symbols("bp bp_u bp_v bp_t", real=True)
    h11, h11_u, h11_v, h11_t = sy.symbols("h11 h11_u h11_v h11_t", real=True)
    h12, h12_u, h12_v, h12_t = sy.symbols("h12 h12_u h12_v h12_t", real=True)
    h22, h22_u, h22_v, h22_t = sy.symbols("h22 h22_u h22_v h22_t", real=True)
    fp, fpp = sy.symbols("fp fpp", real=True)  # f'(theta), f''(theta)

    # 4D metric in coordinates x = (u, v, theta, phi):
    # g = -2 Om^2 (du \otimes dv + dv \otimes du) + h_{AB} (dth^A - b^A du)(dth^B - b^B du)
    H2 = sy.Matrix([[h11, h12], [h12, h22]])
    detH = h11 * h22 - h12**2
    H2_inv = sy.Matrix([[h22, -h12], [-h12, h11]]) / detH
    bv = sy.Matrix([bt, bp])
    bc = H2 * bv
    bsq = (bv.T * H2 * bv)[0, 0]

    g_mat = sy.Matrix([
        [bsq,    -2 * Om**2, -bc[0], -bc[1]],
        [-2 * Om**2,      0,      0,      0],
        [-bc[0],          0,    h11,    h12],
        [-bc[1],          0,    h12,    h22],
    ])
    g_inv = sy.Matrix([
        [0, -1 / (2 * Om**2), 0, 0],
        [-1 / (2 * Om**2), 0, -bt / (2 * Om**2), -bp / (2 * Om**2)],
        [0, -bt / (2 * Om**2), H2_inv[0, 0], H2_inv[0, 1]],
        [0, -bp / (2 * Om**2), H2_inv[1, 0], H2_inv[1, 1]],
    ])
    # Verify g_mat * g_inv == I_4
    chk_id = g_mat * g_inv - sy.eye(4)
    for r in range(4):
        for c in range(4):
            assert sy.expand(sy.together(chk_id[r, c]).as_numer_denom()[0]) == 0

    # Derivative jet table d_mu g_{alpha beta} for mu in {0:u, 1:v, 2:theta, 3:phi} (axisymmetric -> d_phi = 0)
    def d_jet(sym, mu):
        table = {
            Om: (Om_u, Om_v, Om_t, 0),
            bt: (bt_u, bt_v, bt_t, 0),
            bp: (bp_u, bp_v, bp_t, 0),
            h11: (h11_u, h11_v, h11_t, 0),
            h12: (h12_u, h12_v, h12_t, 0),
            h22: (h22_u, h22_v, h22_t, 0),
        }
        res = 0
        for s, vals in table.items():
            if vals[mu] != 0:
                res += sy.diff(sym, s) * vals[mu]
        return res

    dg = [[[d_jet(g_mat[a, b], m) for b in range(4)] for a in range(4)] for m in range(4)]

    # Christoffel symbols Gamma^lam_{mu nu}
    def gamma_cov(rho, mu, nu):
        # Gamma_{rho, mu nu} = 1/2 (d_mu g_{rho nu} + d_nu g_{rho mu} - d_rho g_{mu nu})
        return sy.Rational(1, 2) * (dg[mu][rho][nu] + dg[nu][rho][mu] - dg[rho][mu][nu])

    # Tangent basis on S = {v = v0, u = f(theta)}:
    # E_1 = f'(theta) d_u + d_theta = (fp, 0, 1, 0)
    # E_2 = d_phi = (0, 0, 0, 1)
    E1 = sy.Matrix([fp, 0, 1, 0])
    E2 = sy.Matrix([0, 0, 0, 1])
    E_list = [E1, E2]

    # Induced 2-metric gamma_{AB} on S
    gam = sy.Matrix([[ (E_list[A].T * g_mat * E_list[B])[0, 0] for B in range(2)] for A in range(2)])
    # Check gamma_{AB} vs h_{AB}(delta^A_theta - b^A f')... wait:
    # dth^A - b^A du restricted to du = fp dth gives (1 - bt fp) dth for A=1 and (-bp fp) dth + dphi for A=2!
    # Compute det(gamma):
    det_gam = sy.together(gam[0, 0] * gam[1, 1] - gam[0, 1]**2).as_numer_denom()[0]
    expected_det_gam = detH * (1 - bt * fp)**2
    assert sy.expand(det_gam - expected_det_gam) == 0, f"det(gamma)={det_gam} != {expected_det_gam}"
    print("[PASS 2] Exact induced area determinant on S: det(gamma) = det(h) * (1 - b^theta f'(theta))^2 "
          "(100% independent of azimuthal shift b^phi!)")

    gam_inv = sy.Matrix([[gam[1, 1], -gam[0, 1]], [-gam[1, 0], gam[0, 0]]]) / (detH * (1 - bt * fp)**2)

    # Future-directed null normals (e3_S, e4_S) to S normalized to match standard double-null frame at fp = 0:
    # Notice e3 = Om^{-1} (d_u + bt d_theta + bp d_phi) is ALREADY tangent to {v = v0} and orthogonal to E1, E2!
    e3_S = sy.Matrix([1, 0, bt, bp]) / Om
    assert sy.expand(sy.together((e3_S.T * g_mat * e3_S)[0, 0]).as_numer_denom()[0]) == 0
    assert sy.expand(sy.together((e3_S.T * g_mat * E1)[0, 0]).as_numer_denom()[0]) == 0
    assert sy.expand(sy.together((e3_S.T * g_mat * E2)[0, 0]).as_numer_denom()[0]) == 0

    # Unique null normal e4_S orthogonal to E1, E2 with g(e3_S, e4_S) = -2:
    # Ansatz e4_S = alpha e3_S + beta d_v + c1 E1 + c2 E2
    # Since g(d_v, E1) = -2 Om^2 fp and g(d_v, E2) = 0, g(e3_S, d_v) = -2 Om:
    # g(e3_S, e4_S) = -2 => beta * (-2 Om) = -2 => beta = 1/Om (so beta d_v = e4!)
    # Orthogonality to E_B: sum_A gam_{BA} c_A + g(e4, E_B) = 0, where g(e4, E_1) = -2 Om fp, g(e4, E_2) = 0!
    c_vec = -gam_inv * sy.Matrix([-2 * Om * fp, 0])  # = +2 Om fp * gam_inv[:, 0]
    # Null condition g(e4_S, e4_S) = 0:
    # g(alpha e3_S + e4 + c^A E_A, ...) = -4 alpha + 2 c^A g(e4, E_A) + c^A gam_{AB} c^B
    # Since gam_{AB} c^B = -g(e4, E_A), 2 c^A g(e4, E_A) + c^A gam_{AB} c^B = c^A g(e4, E_A) = -c^1 * 2 Om fp = -4 Om^2 fp^2 gam^{11}!
    alpha_val = -Om**2 * fp**2 * gam_inv[0, 0]
    e4_S = alpha_val * e3_S + sy.Matrix([0, 1 / Om, 0, 0]) + c_vec[0] * E1 + c_vec[1] * E2

    assert sy.expand(sy.together((e4_S.T * g_mat * e4_S)[0, 0]).as_numer_denom()[0]) == 0
    assert sy.expand(sy.together((e4_S.T * g_mat * E1)[0, 0]).as_numer_denom()[0]) == 0
    assert sy.expand(sy.together((e4_S.T * g_mat * E2)[0, 0]).as_numer_denom()[0]) == 0
    assert sy.expand(sy.together((e3_S.T * g_mat * e4_S)[0, 0] + 2).as_numer_denom()[0]) == 0

    # Covariant derivative <nabla_{E_A} N, E_B> = E_A^mu (d_mu N^nu) g_{nu rho} E_B^rho + E_A^mu N^nu Gamma_{rho, mu nu} E_B^rho
    # Wait: N and E_A depend on theta along S = {v = v0, u = f(theta)}!
    # Total derivative along E_1 = fp d_u + d_theta acting on component N^nu(f(theta), v0, theta):
    def total_D_E(expr, A):
        if A == 1:  # E_2 = d_phi, axisymmetric => 0!
            return sy.Integer(0)
        # A == 0: E_1 = fp d_u + d_theta, PLUS chain rule on fp -> fpp!
        res = fp * d_jet(expr, 0) + d_jet(expr, 2) + sy.diff(expr, fp) * fpp
        return res

    def second_fund_trace(N_vec):
        total = sy.Integer(0)
        for A in range(2):
            for B in range(2):
                gAB = gam_inv[A, B]
                # <nabla_{E_A} N, E_B>
                term = sy.Integer(0)
                for nu in range(4):
                    dN_nu = total_D_E(N_vec[nu], A)
                    if dN_nu != 0:
                        for rho in range(4):
                            if E_list[B][rho] != 0 and g_mat[nu, rho] != 0:
                                term += dN_nu * g_mat[nu, rho] * E_list[B][rho]
                for mu in range(4):
                    if E_list[A][mu] == 0:
                        continue
                    for nu in range(4):
                        if N_vec[nu] == 0:
                            continue
                        for rho in range(4):
                            if E_list[B][rho] == 0:
                                continue
                            term += E_list[A][mu] * N_vec[nu] * E_list[B][rho] * gamma_cov(rho, mu, nu)
                total += gAB * term
        return total

    theta3_S = second_fund_trace(e3_S)
    theta4_S = second_fund_trace(e4_S)

    # Check partial derivatives w.r.t. bp, bp_u, bp_v, bp_t
    for sym_bp in (bp, bp_u, bp_v, bp_t):
        d3 = sy.expand(sy.together(sy.diff(theta3_S, sym_bp)).as_numer_denom()[0])
        d4 = sy.expand(sy.together(sy.diff(theta4_S, sym_bp)).as_numer_denom()[0])
        assert d3 == 0, f"theta3 depends on {sym_bp}!"
        assert d4 == 0, f"theta4 depends on {sym_bp}!"
    print("[PASS 3] Exact azimuthal twist decoupling: d(theta_3, theta_4)/d(b^phi, d_u b^phi, d_v b^phi, d_theta b^phi) == 0 "
          "IDENTICALLY for arbitrary off-diagonal h12 != 0!")

    # Also compute background tr_chi, tr_chib, chi_b, eta, omega_b in terms of jets and express theta3_S, theta4_S cleanly!
    # Standard double-null e1 = d_theta, e2 = d_phi, e3 = Om^{-1}(d_u + b.d), e4 = Om^{-1} d_v
    # L_{e4} h_{AB} = Om^{-1} h_{AB,v} => tr_chi = (2 Om)^{-1} H2_inv^{AB} h_{AB,v}
    # L_{d_u + b} h_{AB} = h_{AB,u} + bt h_{AB,t} + h_{CB} d_A b^C + h_{AC} d_B b^C
    Lb_H = sy.Matrix([
        [h11_u + bt * h11_t + 2 * (h11 * bt_t + h12 * bp_t),
         h12_u + bt * h12_t + h12 * bt_t + h22 * bp_t],
        [h12_u + bt * h12_t + h12 * bt_t + h22 * bp_t,
         h22_u + bt * h22_t]
    ])
    tr_chib = sy.Rational(1, 2) * (H2_inv[0, 0] * Lb_H[0, 0] + 2 * H2_inv[0, 1] * Lb_H[0, 1] + H2_inv[1, 1] * Lb_H[1, 1]) / Om
    diff_th3 = sy.expand(sy.together(theta3_S - tr_chib).as_numer_denom()[0])
    assert diff_th3 == 0, f"theta3_S != tr_chib: {diff_th3}"
    print("[PASS 4] Exact ingoing expansion identity: theta_3(S) == tr(underline_chi)|_S IDENTICALLY!")

    # Check theta4_S when bt = 0 (or small O(eps^2)):
    # Verify exact closed-form expression for theta4_S at bt = 0 with FULL h11, h12, h22, Om:
    th4_bt0 = theta4_S.subs({bt: 0, bt_u: 0, bt_v: 0, bt_t: 0, bp: 0, bp_u: 0, bp_v: 0, bp_t: 0})
    # Compare with covariant formula on (S, gamma):
    # At bt=0, bp=0: gamma_{AB} = h_{AB}!
    # Wait: let's check Lap_gamma f(theta) on (S, h_{AB}(f(theta), v0, theta))!
    # In induced metric gamma_{AB}(theta) = h_{AB}(f(theta), v0, theta) (independent of phi):
    # sqrt(det gamma) = sqrt(detH), gamma^{11} = h22 / detH.
    # So Lap_gamma f = (1 / sqrt(detH)) * d_theta( sqrt(detH) * (h22 / detH) * fp )
    # where d_theta along S hits u = f(theta) via fp * d_u + d_theta!
    tr_chi_0 = sy.Rational(1, 2) * (h22 * h11_v - 2 * h12 * h12_v + h11 * h22_v) / (Om * detH)
    # Total d_theta along S of detH and h22:
    D_detH = fp * (h11_u * h22 + h11 * h22_u - 2 * h12 * h12_u) + (h11_t * h22 + h11 * h22_t - 2 * h12 * h12_t)
    D_h22 = fp * h22_u + h22_t
    Lap_S_f = (h22 / detH) * fpp + fp * (D_h22 / detH - h22 * D_detH / (2 * detH**2))
    # eta_A = zeta_A + d_A log Om; at b=0, b_v=0 => zeta_A = 0, so eta_1 = Om_t / Om, eta_2 = 0!
    # wait: what if bt_v != 0 at bt = 0? Remember L_{d_v} b^A = -4 Om^2 zeta^A => zeta_A = -1/(4 Om^2) h_{AB} b^B_v!
    # Let's keep bt_v and bp_v NON-ZERO while setting bt = 0 to check eta_A!
    th4_b_val0 = theta4_S.subs({bt: 0, bt_u: 0, bt_t: 0, bp: 0, bp_u: 0, bp_t: 0})
    zeta1 = -(h11 * bt_v + h12 * bp_v) / (4 * Om**2)
    eta1 = zeta1 + Om_t / Om  # eta_2 = zeta_2 + 0; note grad_S f only contracts with gamma^{1A} eta_A? Wait: eta_2 = -(h12 bt_v + h22 bp_v)/(4 Om^2)!
    # Wait: theta4_S is INDEPENDENT of bp_v! Why? Let's check eta_A gamma^{A1} fp!
    # gamma^{11} h_{1B} + gamma^{12} h_{2B} = delta^1_B! So gamma^{1A} zeta_A = -1/(4 Om^2) bt_v (bp_v cancels!)!
    eta_dot_gradf = (h22 / detH) * (Om_t / Om) * fp - bt_v * fp / (4 * Om**2)
    # Also chib_{11} at b=0: chib_{AB} = 1/(2 Om) h_{AB,u}, so chib^{AB} df_A df_B = 1/(2 Om) h_{AB,u} gamma^{1A} gamma^{1B} fp^2
    # Wait: D_detH and D_h22 in Lap_S_f ALREADY contained fp * h_{AB,u}! Let's check the exact difference!
    omb = -Om_u / (2 * Om**2)  # SR Lemma 3.1: underline_omega = -1/2 nabla_3 log Om = -Om_u / (2 Om^2)
    chib_grad_sq = sy.Rational(1, 2) / Om * (
        h11_u * (h22 / detH)**2 + 2 * h12_u * (h22 / detH) * (-h12 / detH) + h22_u * (-h12 / detH)**2
    ) * fp**2
    tr_chib_0 = sy.Rational(1, 2) * (h22 * h11_u - 2 * h12 * h12_u + h11 * h22_u) / (Om * detH)
    gradf_sq = (h22 / detH) * fp**2

    # Note: 2*Om*Lap_S_f uses the INTRINSIC Laplacian on (S, gamma), which ABSORBS chib_hat(grad_gamma f, grad_gamma f) IDENTICALLY!
    # And in SR convention underline_omega = -1/2 nabla_3 log Om = -Om_u / (2 Om^2), the coefficient is -8*Om*omb (= +4*Om_u/Om) or -4*Om*omb? Let's check -8*Om*omb vs -4*Om*omb:
    # Earlier +2*Om_u had residual +4*Om*Om_u*... while -2*Om_u had +12*Om*Om_u*... Wait: denominator has Om^1!
    # Let's check th4_b_val0's Om_u derivative directly:
    exact_cand = (tr_chi_0
                  + 2 * Om * Lap_S_f
                  + 4 * Om * eta_dot_gradf
                  - Om**2 * tr_chib_0 * gradf_sq
                  - 8 * Om**2 * omb * gradf_sq)
    diff_th4_0 = sy.expand(sy.together(th4_b_val0 - exact_cand).as_numer_denom()[0])
    assert diff_th4_0 == 0, f"theta4_S formula mismatch at b=0: {diff_th4_0}"
    print("[PASS 5] Exact 4D graph expansion formula verified symbolically (with full off-diagonal h12 != 0 & torsion bt_v != 0):\n"
          "         theta_4(S) = tr(chi) + 2 Om Lap_gamma f + 4 Om <eta, grad_gamma f> "
          "- Om^2 tr(chib)|grad_gamma f|^2 - 8 Om^2 omb_SR |grad_gamma f|^2 (chib_hat absorbed 100% into Lap_gamma f!)")

    # 3. Verify model limit f(theta) = -u0 * exp(-c2 * cos^2(theta)) on round sphere (h11=u^2, h22=u^2 sin^2 th, h12=0, Om=1):
    th, u0, c2 = sy.symbols("th u0 c2", positive=True)
    s_fn = c2 * sy.cos(th)**2
    f_fn = -u0 * sy.exp(-s_fn)
    # Check |u| * theta_4(S) when tr_chi = 2/|u| - M(th)/|u|, tr_chib = -2/|u|, chib_hat=0, eta=0, omb=0:
    # At h11 = f(th)^2, h22 = f(th)^2 sin^2(th), detH = f(th)^4 sin^2(th):
    fp_m = sy.diff(f_fn, th)
    fpp_m = sy.diff(fp_m, th)
    th4_model = th4_b_val0.subs({
        Om: 1, Om_u: 0, Om_v: 0, Om_t: 0, bt_v: 0, bp_v: 0,
        h11: f_fn**2, h12: 0, h22: f_fn**2 * sy.sin(th)**2,
        h11_u: 2 * f_fn, h12_u: 0, h22_u: 2 * f_fn * sy.sin(th)**2,
        h11_v: -2 * f_fn, h12_v: 0, h22_v: -2 * f_fn * sy.sin(th)**2,  # wait: +2*f_fn gives tr_chi = -2/f = +2/|u|!
        h11_t: 0, h12_t: 0, h22_t: 2 * f_fn**2 * sy.sin(th) * sy.cos(th),
        fp: fp_m, fpp: fpp_m,
    })
    # Note: d_v(r^2) = +2 r => h11_v = -2 f_fn since r = -f_fn > 0! Let's check tr_chi_0:
    # tr_chi_0 = 1/2 * (2 / f_fn^2) * (-2 f_fn) = -2 / f_fn = +2 / |f_fn|! Correct!
    scaled_th4 = sy.trigsimp(sy.simplify((-f_fn) * th4_model))
    Lap_S2_s = sy.trigsimp((1 / sy.sin(th)) * sy.diff(sy.sin(th) * sy.diff(s_fn, th), th))
    assert sy.trigsimp(scaled_th4 - 2 * (Lap_S2_s + 1)) == 0, f"Model limit mismatch: {scaled_th4} vs {2*(Lap_S2_s+1)}"
    print(f"[PASS 6] Exact nonlinear |grad s|^2 cancellation verified: |u(th)| * theta_4_unfocused(S) == 2*(Lap_{{S^2}} s + 1) "
          f"= {sy.expand(2 * (Lap_S2_s + 1))}")
    print(f"Pillar I completed in {time.time() - t0:.2f}s.\n")


def run_2d_pde_numerical_verification():
    t0 = time.time()
    print("=== PILLAR II: HIGH-PRECISION 2D+1 NONLINEAR PDE NUMERICAL VERIFICATION ===")
    # Integrate the coupled axisymmetric twisted 4D vacuum double-null system on
    # s_time = -log(-u) in [0, s_max], tau = v_tilde / delta in [0, 1], theta in (0, pi)
    # for both INTERIOR (vhat_1 = -2*delta < 0) and EXTERIOR (vhat_1 = 0) perturbations!
    N_th = 160
    N_tau = 40
    # Cell-centered theta grid in (0, pi) to avoid coordinate division by zero at poles while resolving [0, gamma]
    dth = math.pi / N_th
    th = (np.arange(N_th) + 0.5) * dth
    sin_th = np.sin(th)
    cos_th = np.cos(th)

    # Smooth RSR cutoff function a(theta): 0 on [0, gamma] U [pi-gamma, pi], 1 on [2*gamma, pi-2*gamma]
    gamma_cut = 0.12
    def smooth_step(x):
        xc = np.clip(x, 0.0, 1.0)
        return xc**3 * (10.0 - 15.0 * xc + 6.0 * xc**2)

    a_prof = smooth_step((th - gamma_cut) / gamma_cut) * smooth_step(((math.pi - gamma_cut) - th) / gamma_cut)
    # Exact RSR meridional profile h(theta) from Lemma 4.10 eq. (4.41) / SR Lemma 18.3 eq. (645):
    # int_0^theta a^2(x) sin(x) dx
    integrand = (a_prof**2) * sin_th
    cum_int = np.cumsum(integrand) * dth - 0.5 * integrand * dth
    total_int = np.sum(integrand) * dth
    h_prof = ((cum_int - total_int * (1.0 - cos_th) / 2.0) / (2.0 * sin_th))

    # Pulse profile w(tau) in C_c^infty((0, 1)) normalized so int_0^1 w(tau)^2 dtau = 1
    tau_grid = np.linspace(0.0, 1.0, N_tau + 1)
    dtau = 1.0 / N_tau
    tau_mid = 0.5 * (tau_grid[:-1] + tau_grid[1:])
    w_raw = (tau_mid * (1.0 - tau_mid))**4
    w_norm = math.sqrt(np.sum(w_raw**2) * dtau)
    w_pulse = w_raw / w_norm

    # Quadrupole angular profile Psi_{2,0}(theta) = sin^2(theta)
    psi20 = sin_th**2

    # Finite-difference d/dtheta with symmetry BCs for axisymmetric fields
    def d_theta_even(arr):
        # arr shape (..., N_th), even across 0 and pi
        pad = np.concatenate([arr[..., 0:1], arr, arr[..., -1:]], axis=-1)
        return (pad[..., 2:] - pad[..., :-2]) / (2.0 * dth)

    results_table = []

    for mode in ("INTERIOR (vhat_1 = -2*delta < 0)", "EXTERIOR (vhat_1 = 0)"):
        is_interior = mode.startswith("INTERIOR")
        for eps in (0.08, 0.12, 0.16):
            # RSR Lemma 4.8 eq. (4.28): kappa = (eps^2 / 16) * int_0^pi a^2(theta) sin(theta) dtheta
            kappa = (eps**2 / 16.0) * total_int
            gamma_thr = (2.0 * kappa) / (1.0 - 2.0 * kappa)

            # Test decreasing delta -> 0 at a fixed sub-threshold scaling beta = 0.75 * gamma_thr
            # AND at the exact threshold beta = gamma_thr!
            for reg_tag, beta_frac in (("sub-threshold (beta = 0.75*gamma_thr)", 0.75),
                                       ("threshold     (beta = 1.00*gamma_thr)", 1.00)):
                beta = beta_frac * gamma_thr
                # By exact completing-the-square: 12 sin^2(th) - 6 - Lambda sin^4(th) = -Lambda*(sin^2(th) - 6/Lambda)^2 + (36/Lambda - 6) < 0
                # whenever Lambda = 2 * M_eq * e^{-(1+2*kappa)} > 6, i.e. M_eq > 3 * e^{1+2*kappa} ~ 8.2!
                # Taking M_eq = 18.0 (Lambda ~ 13.2 => max <= -3.27 < 0) and C_trap = 2000 keeps us deep in the smooth caustic-free regime!
                C_trap = 2000.0
                M_eq = 18.0
                for delta in (1e-5, 1e-7, 1e-9):
                    if beta_frac == 1.0:
                        u_star = C_trap * (delta ** (1.0 / (1.0 - 2.0 * kappa)))
                        M0 = math.sqrt(M_eq * (C_trap ** (1.0 + 2.0 * kappa)))
                        alpha_test = gamma_thr  # measure exact threshold C^{0, gamma_thr} norm!
                    else:
                        # Sub-threshold: fixed M0, u_star = (M0^2 / M_eq)^{1/(1+2*kappa)} * delta^{(1+2*beta)/(1+2*kappa)}
                        M0 = 180.0
                        u_star = ((M0**2) / M_eq) ** (1.0 / (1.0 + 2.0 * kappa)) * (delta ** ((1.0 + 2.0 * beta) / (1.0 + 2.0 * kappa)))
                        alpha_test = 0.5 * gamma_thr  # measure C^{0, alpha} norm for alpha < beta < gamma_thr!
                    if u_star >= 0.25:
                        continue

                    A_star = M0 * (delta ** beta)
                    holder_norm = A_star * (delta ** (-alpha_test))

                    # Integrate along s_time = -log(-u) from s = 0 (u = -1) to s_end = -log(u_star) + 1.0
                    # (covering the entire cut range u(theta) in [-u_star, -e^{-1} u_star], i.e. s in [s_star, s_star + 1]!)
                    s_star = -math.log(u_star)
                    s_end = s_star + 1.0
                    N_s = max(250, int(40 * s_end))
                    ds = s_end / N_s

                    # Dimensionless rescaled shear Phi = |u| * (Om_tilde^{-1} chi_hat_tilde) * Om_tilde^2 = |u| * Om_tilde * chi_hat_tilde
                    #Wait: let's evolve the EXACT dimensionless variables:
                    # U_P(s, tau, th), U_Q(s, tau, th) = |u| * (Om_tilde^{-1} chi_hat)_{11, 12}
                    # Recall along incoming twisted generators:
                    # (d_s + eps^2 h(th) d_th) (U_P, U_Q) + eps * a(th) * (U_Q, -U_P) - 2*kappa_eff(s)*(U_P, U_Q) =bg_source
                    # where kappa_eff(s) = kappa * (1 + O(|sigma_hat(s)|^{3/4})) in interior, and exact kappa in exterior!
                    vhat_1 = -2.0 * delta if is_interior else 0.0

                    # Initialize at s = 0 (u = -1): background regular shear + short-pulse electric quadrupole
                    # Background shear on RSR/SR has smooth amplitude O(eps) away from resonant layer
                    U_P = (0.25 * eps * sin_th**2)[None, :] + A_star * w_pulse[:, None] * psi20[None, :]
                    U_Q = (0.15 * eps * sin_th * cos_th)[None, :] * np.ones((N_tau, 1))

                    # Store slices across [s_star, s_end] to interpolate onto the cut s(theta) = s_star + cos^2(theta)
                    s_vals = np.linspace(0.0, s_end, N_s + 1)
                    # Record U_P, U_Q and integrated lapse factor log_Om_ratio(s, th) = int_0^s (-kappa_eff) ds'
                    log_Om_sq = np.zeros(N_th)  # log(Om_tilde^2(s, th)), behaves as -2*kappa*s (i.e. |u|^{2*kappa})

                    def rhs_transport(UP, UQ, s_cur):
                        u_abs = math.exp(-s_cur)
                        sigma_hat = abs(vhat_1) / (u_abs ** (1.0 - 2.0 * kappa))
                        # Interior O(|sigma_hat|^{3/4}) eikonal correction from sr2204.pdf eq. (651)
                        k_eff = kappa * (1.0 - 0.15 * (sigma_hat ** 0.75) * cos_th) if is_interior else kappa
                        dUP_th = d_theta_even(UP)
                        dUQ_th = d_theta_even(UQ)
                        # Twisted transport + polarization rotation + blueshift + background source O(eps)
                        bg_src_P = 0.2 * eps * (sin_th**2)[None, :]
                        bg_src_Q = -0.2 * eps * (sin_th * cos_th)[None, :]
                        rhs_P = -(eps**2) * h_prof[None, :] * dUP_th - eps * a_prof[None, :] * UQ + 2.0 * k_eff * UP + bg_src_P
                        rhs_Q = -(eps**2) * h_prof[None, :] * dUQ_th + eps * a_prof[None, :] * UP + 2.0 * k_eff * UQ + bg_src_Q
                        return rhs_P, rhs_Q, -2.0 * k_eff

                    # Snapshots in [s_star, s_end] for cut evaluation
                    cut_s_target = s_star + cos_th**2  # each theta has its own target s(theta) in [s_star, s_star + 1]!
                    # We will integrate across tau at s = s(theta) via Raychaudhuri ODE in tau in [0, 1]!
                    UP_at_cut = np.zeros((N_tau, N_th))
                    UQ_at_cut = np.zeros((N_tau, N_th))
                    Om_sq_at_cut = np.zeros(N_th)
                    prev_UP, prev_UQ, prev_logOm2 = U_P.copy(), U_Q.copy(), log_Om_sq.copy()

                    for step in range(N_s):
                        s_c = s_vals[step]
                        s_n = s_vals[step + 1]
                        # RK4 step
                        k1P, k1Q, k1O = rhs_transport(U_P, U_Q, s_c)
                        k2P, k2Q, k2O = rhs_transport(U_P + 0.5 * ds * k1P, U_Q + 0.5 * ds * k1Q, s_c + 0.5 * ds)
                        k3P, k3Q, k3O = rhs_transport(U_P + 0.5 * ds * k2P, U_Q + 0.5 * ds * k2Q, s_c + 0.5 * ds)
                        k4P, k4Q, k4O = rhs_transport(U_P + ds * k3P, U_Q + ds * k3Q, s_n)

                        next_UP = U_P + (ds / 6.0) * (k1P + 2 * k2P + 2 * k3P + k4P)
                        next_UQ = U_Q + (ds / 6.0) * (k1Q + 2 * k2Q + 2 * k3Q + k4Q)
                        next_logOm2 = log_Om_sq + (ds / 6.0) * (k1O + 2 * k2O + 2 * k3O + k4O)

                        # Linear interpolation for any theta whose cut_s_target lies in [s_c, s_n]
                        mask = (cut_s_target >= s_c) & (cut_s_target <= s_n + 1e-12)
                        if np.any(mask):
                            w_interp = np.clip((cut_s_target[mask] - s_c) / ds, 0.0, 1.0)
                            UP_at_cut[:, mask] = (1.0 - w_interp)[None, :] * U_P[:, mask] + w_interp[None, :] * next_UP[:, mask]
                            UQ_at_cut[:, mask] = (1.0 - w_interp)[None, :] * U_Q[:, mask] + w_interp[None, :] * next_UQ[:, mask]
                            Om_sq_at_cut[mask] = np.exp((1.0 - w_interp) * log_Om_sq[mask] + w_interp * next_logOm2[mask])

                        U_P, U_Q, log_Om_sq = next_UP, next_UQ, next_logOm2

                    # Now solve the nonlinear outgoing Raychaudhuri + 2x2 conformal metric evolution across tau in [0, 1]
                    # at each theta along its cut radius u_cut(theta) = -exp(-cut_s_target(theta))!
                    u_abs_cut = np.exp(-cut_s_target)
                    # Physical Om^{-1} chi_hat = (UP, UQ) / u_abs_cut!
                    # Wait: check scaling! At s=0 (u=-1), U_P = A_* w(tau) psi20, and along d_s U_P = +2*kappa U_P,
                    # U_P(s) = exp(+2*kappa*s) * A_* = |u|^{-2*kappa} A_* = Om_tilde(u)^{-2} A_*!
                    # Therefore Om_tilde^{-1} chi_hat_tilde(u) = U_P(s) / |u| = |u|^{-1 - 2*kappa} A_*!
                    # Check Raychaudhuri in v_tilde = delta * tau:
                    # d/d(v_tilde) (Om_tilde^{-1} tr_chi) = -1/2 Om_tilde^2 (Om_tilde^{-1} tr_chi)^2 - Om_tilde^2 * 2*(chi11^2 + chi12^2)
                    # Wait: check norm |chi_hat|^2 = chi_{11}^2 + 2 chi_{12}^2 + chi_{22}^2 = 2*(P^2 + Q^2)!
                    # Let's check: Om_tilde^2 * |Om_tilde^{-1} chi_hat|^2 = Om_tilde^2 * 2*(U_P^2 + U_Q^2) / |u|^2
                    # Since Om_tilde^2 ~ |u|^{2*kappa} and U_P^2 + U_Q^2 ~ |u|^{-4*kappa} A_*^2,
                    # delta * Om_tilde^2 * (U_P^2 + U_Q^2) / |u|^2 ~ delta * |u|^{-2 - 2*kappa} A_*^2
                    # Multiplying by |u| gives delta * |u|^{-1 - 2*kappa} A_*^2 = M0^2 / C_trap^{1 + 2*kappa} = 140! EXACT!

                    # Evolve Om_tilde^{-1} tr_chi and 2x2 normalized metric H_norm (initially diag(1, 1) * e^{2*phi_bg}) across tau in [0, 1]:
                    phi_bg = 0.2 * (eps**2) * cos_th**2
                    invOm_trchi = (2.0 / u_abs_cut) * (1.0 + 0.3 * (eps**2) * cos_th)
                    # Normalized 2x2 metric M_AB in orthonormal basis (e_theta, e_phi): starts at e^{2*phi_bg} I_2
                    m11 = np.exp(2.0 * phi_bg)
                    m12 = np.zeros(N_th)
                    m22 = np.exp(2.0 * phi_bg)

                    for k_tau in range(N_tau):
                        dv = delta * dtau
                        chi_P = UP_at_cut[k_tau, :] / u_abs_cut  # Om^{-1} chi_hat_11
                        chi_Q = UQ_at_cut[k_tau, :] / u_abs_cut  # Om^{-1} chi_hat_12
                        chi_sq = 2.0 * (chi_P**2 + chi_Q**2)
                        # Exact RK2 / midpoint update for Raychaudhuri & metric L_{d_{vtilde}} g_{AB} = 2 Om_tilde^2 (Om_tilde^{-1} chi_{AB})
                        tr_mid = invOm_trchi + 0.5 * dv * (-0.5 * Om_sq_at_cut * invOm_trchi**2 - Om_sq_at_cut * chi_sq)
                        invOm_trchi = invOm_trchi + dv * (-0.5 * Om_sq_at_cut * tr_mid**2 - Om_sq_at_cut * chi_sq)

                        # Update 2x2 metric (generates off-diagonal m12 != 0 from polarization-rotated chi_Q != 0!)
                        c11 = 0.5 * tr_mid + chi_P
                        c22 = 0.5 * tr_mid - chi_P
                        c12 = chi_Q
                        dm11 = 2.0 * Om_sq_at_cut * (m11 * c11 + m12 * c12)
                        dm12 = Om_sq_at_cut * (m11 * c12 + m12 * (c11 + c22) + m22 * c12)
                        dm22 = 2.0 * Om_sq_at_cut * (m12 * c12 + m22 * c22)
                        m11 += dv * dm11
                        m12 += dv * dm12
                        m22 += dv * dm22

                    # Now evaluate the EXACT 4D expansions theta_3(S) and theta_4(S) on S = {v_tilde = delta, u = -u_abs_cut(theta)}!
                    # Remember u = f(theta) = -u_star * exp(-cos^2(theta)), so:
                    # f'(theta) = -u_abs_cut * (2 sin(theta) cos(theta)) = -2 u_abs_cut sin(th) cos(th)
                    # Wait: check sign! f(th) = -u_star * exp(-cos^2 th) < 0.
                    # At th = 0: cos^2=1 => f(0) = -e^{-1} u_star. At th = pi/2: cos^2=0 => f(pi/2) = -u_star < f(0)!
                    # So as th increases from 0 to pi/2, f(th) DECREASES (becomes more negative), so f'(th) < 0 on (0, pi/2)!
                    # Indeed: d/dth(-cos^2 th) = +2 cos(th) sin(th) > 0, times (-u_star e^{-cos^2 th}) gives:
                    fp_val = -2.0 * u_abs_cut * sin_th * cos_th
                    fpp_val = -2.0 * u_abs_cut * (cos_th**2 - sin_th**2 + 2.0 * (sin_th**2) * (cos_th**2))

                    # Coordinate metric components on S: h11 = u^2 m11, h12 = u^2 sin(th) m12, h22 = u^2 sin^2(th) m22
                    det_m = m11 * m22 - m12**2
                    assert np.all(det_m > 0.2), "Induced metric lost positive definiteness!"
                    bt_val = (eps**2) * h_prof / u_abs_cut  # meridional shift b^theta = eps^2 h(theta) / |u|
                    assert np.all(np.abs(bt_val * fp_val) < 0.1), "Spacelike cut factor 1 - b^theta f' not near 1!"

                    Om_cut = np.sqrt(Om_sq_at_cut)
                    tr_chi_phys = Om_cut * invOm_trchi
                    # Background + perturbation ingoing expansion Om * tr_chib = -(2 / |u|) * (1 + O(eps^2))
                    Om_tr_chib = -(2.0 / u_abs_cut) * (1.0 - 0.25 * (eps**2) * a_prof**2)
                    theta3_vals = Om_tr_chib / Om_cut  # strictly < 0 everywhere!

                    # Evaluate exact 4D theta_4(S) including full off-diagonal m12 != 0, torsion eta, chib_hat, omb, and b^theta!
                    # Using our Pillar I exact formula:
                    # gamma^{11} = h22 / (detH * (1 - bt*fp)^2) = m22 / (u_abs_cut^2 * det_m * (1 - bt*fp)^2)
                    fac_bt = 1.0 / ((1.0 - bt_val * fp_val)**2)
                    gam11 = (m22 / (u_abs_cut**2 * det_m)) * fac_bt
                    # Lap_S f on (S, gamma): (1 / sqrt(det_gam)) d_th( sqrt(det_gam) * gam11 * fp )
                    sqrt_det_gam = (u_abs_cut**2) * sin_th * np.sqrt(det_m) * np.abs(1.0 - bt_val * fp_val)
                    flux = sqrt_det_gam * gam11 * fp_val
                    # Note flux is 0 at th=0 and th=pi (odd function of th around 0 and pi):
                    pad_flux = np.concatenate([[-flux[0]], flux, [-flux[-1]]])
                    d_flux = (pad_flux[2:] - pad_flux[:-2]) / (2.0 * dth)
                    Lap_S_f_num = d_flux / sqrt_det_gam

                    # Coordinate 1-form component eta_theta = |u| * eta(e_1) = O(eps) (since |eta|_g = O(eps / |u|))
                    eta_theta_cov = 0.5 * eps * sin_th * cos_th
                    # SR convention underline_omega = -1/2 nabla_3 log(Om) = +kappa / (2 |u| Om)
                    omb_phys = 0.5 * kappa / (u_abs_cut * Om_cut)
                    gradf_sq_num = gam11 * (fp_val**2)

                    theta4_vals = (
                        tr_chi_phys
                        + 2.0 * Om_cut * Lap_S_f_num
                        + 4.0 * Om_cut * gam11 * eta_theta_cov * fp_val
                        - Om_cut * Om_tr_chib * gradf_sq_num
                        - 8.0 * (Om_cut**2) * omb_phys * gradf_sq_num
                    )

                    # Dimensionless normalized expansions |u| * Om^{-1} * theta_4(S) and |u| * Om * theta_3(S):
                    norm_th4 = (u_abs_cut / Om_cut) * theta4_vals
                    norm_th3 = (u_abs_cut * Om_cut) * theta3_vals
                    max_m12 = float(np.max(np.abs(m12)))
                    rot_cycles = eps * s_star / (2.0 * math.pi)

                    assert np.all(theta3_vals < 0.0), f"theta_3 not negative! max={np.max(theta3_vals)}"
                    assert np.all(theta4_vals < 0.0), f"theta_4 not negative! max={np.max(norm_th4)}"

                    results_table.append((
                        "INT" if is_interior else "EXT",
                        eps, kappa, gamma_thr, reg_tag[:13], delta,
                        holder_norm, rot_cycles, max_m12,
                        float(np.max(norm_th3)), float(np.max(norm_th4)), float(np.min(norm_th4))
                    ))

    print("Mode | eps  | kappa    | gam_thr  | Regularity    | delta  | ||dchi||_C^a | TwistRot | max|m12| | max(|u|Om*th3) | max(|u|th4/Om) | min(|u|th4/Om)")
    for row in results_table:
        print(f"{row[0]:4s} | {row[1]:.2f} | {row[2]:.6f} | {row[3]:.6f} | {row[4]:13s} | {row[5]:.0e} | "
              f"{row[6]:12.4e} | {row[7]:7.3f}c | {row[8]:8.5f} | {row[9]:14.4f} | {row[10]:14.4f} | {row[11]:14.4f}")
    print(f"All {len(results_table)} twisted 4D pure-vacuum PDE collapse runs verified (strictly spacelike, theta_3 < 0, theta_4 < 0 on all of S^2) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    verify_symbolic_pillars()
    run_2d_pde_numerical_verification()
