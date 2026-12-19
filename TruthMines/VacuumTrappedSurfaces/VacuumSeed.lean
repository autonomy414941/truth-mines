module

public import TruthMines.VacuumTrappedSurfaces.NeckDecay
public import TruthMines.VacuumTrappedSurfaces.SeedODE
public import TruthMines.VacuumTrappedSurfaces.GlobalSeedODE

/-!
# Singularity-free 3D Einstein vacuum seeds (`lukMoschidisVacuumSeed` & `afVacuumSeed`)

This module constructs two explicit `C^∞` smooth 3D Einstein vacuum initial data sets on all of `ℝ³`
together with their `3 × 3` matrix-valued 4D radial lifts on `ℝ³ × ℝ`, unified through a single
radial constraint and 4D lift engine (`RadialSeedProfile`):

1. **`lukMoschidisVacuumSeed : SeedLift4`** (from `SeedODE.lean`):
   Constant flat-Kasner core `(I₃, diag(-2, -2, 1))` on `{‖y‖ ≤ 21/10}`, global `C^∞` vacuum
   constraints on `ℝ³`, and `O((1 + rad4 Y)^{-1/2 - m})` / `O((1 + rad4 Y)^{-5/4 - m})` 4D decay.
2. **`afVacuumSeed : SeedLift4`** (from `GlobalSeedODE.lean`):
   Asymptotically flat global `C^∞` 3D Einstein vacuum seed sharing the exact same flat-Kasner core
   on `{‖y‖ ≤ 21/10}`, with strictly positive Schwarzschild monopole / ADM mass coefficient
   `afMassSeed > 0`, `O(‖y‖^{-26/25})` value convergence and `O(‖y‖^{-51/25})` first-derivative
   convergence to the radial Schwarzschild tensor `(2 afMassSeed / ‖y‖) (y_i y_j / ‖y‖²)` on
   `{‖y‖ ≥ 1}`, global `O((1 + ‖y‖)^{-1 - m})` (`m ≤ 2`) decay of `gSeed - I₃`, and global
   `O((1 + ‖y‖)^{-38/25 - m})` (`m ≤ 1`) decay of `kSeed` on `ℝ³`.
-/

noncomputable section

open Finset Filter Matrix Set
open scoped ContDiff Topology

namespace TruthMines.VacuumTrappedSurfaces

public section

/-- Unified radial ODE profile interface for constructing `C^∞` smooth 3D Einstein vacuum seeds
with flat-Kasner core `{‖y‖ ≤ 21/10}` (extrinsic curvature `alpha0 • kasnerMat3`) and 4D radial
lifts on `ℝ³ × ℝ`. -/
class RadialSeedProfile where
  alpha0 : ℝ := 1
  alpha0_bounds : 0 < alpha0 ∧ alpha0 ≤ 2 := by norm_num
  sigma : ℝ → ℝ
  s1 : ℝ → ℝ
  qS1Sq : ℝ → ℝ
  w : ℝ → ℝ
  pi : ℝ → ℝ
  tFn : ℝ → ℝ
  rho : ℝ → ℝ
  contDiff_sigma : ContDiff ℝ (⊤ : ℕ∞) sigma
  contDiff_s1 : ContDiff ℝ (⊤ : ℕ∞) s1
  contDiff_w : ContDiff ℝ (⊤ : ℕ∞) w
  contDiff_pi : ContDiff ℝ (⊤ : ℕ∞) pi
  contDiff_tFn : ContDiff ℝ (⊤ : ℕ∞) tFn
  contDiff_rho : ContDiff ℝ (⊤ : ℕ∞) rho
  sigma_abs_le : ∀ t : ℝ, |sigma t| ≤ 3
  w_bounds : ∀ t : ℝ, (1 / 2 : ℝ) ≤ w t ∧ w t ≤ 8
  pi_abs_le : ∀ t : ℝ, |pi t| ≤ 21
  tFn_abs_le : ∀ t : ℝ, |tFn t| ≤ 3
  rho_abs_le : ∀ t : ℝ, |rho t| ≤ 3
  eq_kasner_of_nonpos : ∀ {t : ℝ}, t ≤ 0 →
    sigma t = 0 ∧ s1 t = -3 * alpha0 ∧ w t = 1 ∧ pi t = 4 / 3 ∧ tFn t = 1 ∧ rho t = 1 / 2
  hasDerivAt_s1 : ∀ t : ℝ, HasDerivAt s1 (-sigma t * s1 t) t
  qS1Sq_eq_mul_s1_sq : ∀ t : ℝ,
    (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (s1 t) ^ 2 = qS1Sq t
  rho_sq : ∀ t : ℝ, (rho t) ^ 2 = seedDiscRRaw (sigma t) ((Real.sqrt (w t))⁻¹) (tFn t)
  hasDerivAt_w : ∀ t : ℝ,
    HasDerivAt w
      ((1 - w t) + (1 / 4 : ℝ) * qS1Sq t * pi t *
        ((2 * sigma t - 3 + 6 * (Real.sqrt (w t))⁻¹ * tFn t) * pi t - 4 * (tFn t) ^ 2)) t
  hasDerivAt_pi : ∀ t : ℝ,
    HasDerivAt pi
      ((2 * sigma t - 3 + 3 * (Real.sqrt (w t))⁻¹ * tFn t) * pi t +
        2 * (Real.sqrt (w t))⁻¹ * tFn t - 2 * (tFn t) ^ 2) t
  hasDerivAt_tFn : ∀ t : ℝ,
    HasDerivAt tFn
      ((sigma t - 3) * tFn t +
        (Real.sqrt (w t))⁻¹ *
          (3 * (Real.sqrt (w t))⁻¹ * tFn t + sigma t - 2 + 4 * rho t)) t
  C_ode : ℝ
  C_ode_ge_one : (1 : ℝ) ≤ C_ode
  C_ode_deriv : ∀ t : ℝ,
    |deriv sigma t| ≤ C_ode ∧
    |deriv w t| ≤ C_ode ∧
    |deriv pi t| ≤ C_ode ∧
    |deriv tFn t| ≤ C_ode ∧
    |deriv rho t| ≤ C_ode

end

section ProfileEngine

set_option linter.unusedSectionVars false

variable [P : RadialSeedProfile]

/-! ### 1. 1D radial profiles, `C^∞` regularity, and constant Kasner core `{Q ≤ 441/100}` -/

private lemma seedW_pos (t : ℝ) : 0 < P.w t :=
  lt_of_lt_of_le (by norm_num) (P.w_bounds t).1

private lemma seedW_ne_zero (t : ℝ) : P.w t ≠ 0 :=
  ne_of_gt (seedW_pos t)

private lemma sqrt_seedW_pos (t : ℝ) : 0 < Real.sqrt (P.w t) :=
  Real.sqrt_pos.mpr (seedW_pos t)

private def seedU (t : ℝ) : ℝ := (P.w t)⁻¹
private def seedInvSqrtW (t : ℝ) : ℝ := (Real.sqrt (P.w t))⁻¹
private def seedX (t : ℝ) : ℝ := seedInvSqrtW t * P.tFn t
private def seedP (t : ℝ) : ℝ := P.s1 t * P.pi t
private def seedBfn (t : ℝ) : ℝ := P.s1 t * seedX t
private def seedS2 (t : ℝ) : ℝ := 2 * P.s1 t * P.rho t

private def seedPt (t : ℝ) : ℝ :=
  P.s1 t * ((P.sigma t - 3 + 3 * seedX t) * P.pi t + 2 * seedX t - 2 * (P.tFn t) ^ 2)

private def seedS1t (t : ℝ) : ℝ := -P.sigma t * P.s1 t

private def seedA0 (t : ℝ) : ℝ :=
  (seedPt t - seedS1t t + seedP t - P.s1 t + seedBfn t) / 2

private def seedA2 (t : ℝ) : ℝ :=
  (seedS1t t + P.s1 t - 3 * seedBfn t) / 2

private def seedE0 (t : ℝ) : ℝ :=
  (seedP t - P.s1 t + seedS2 t) / 2

private def seedE2 (t : ℝ) : ℝ :=
  (P.s1 t - seedS2 t) / 2

private lemma contDiff_sqrt_seedW : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (P.w t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact P.contDiff_w.contDiffAt.sqrt (seedW_ne_zero t)

private lemma contDiff_seedU : ContDiff ℝ (⊤ : ℕ∞) seedU := by
  unfold seedU
  rw [contDiff_iff_contDiffAt]
  intro t
  exact P.contDiff_w.contDiffAt.inv (seedW_ne_zero t)

private lemma contDiff_seedInvSqrtW : ContDiff ℝ (⊤ : ℕ∞) seedInvSqrtW := by
  unfold seedInvSqrtW
  rw [contDiff_iff_contDiffAt]
  intro t
  exact contDiff_sqrt_seedW.contDiffAt.inv (ne_of_gt (sqrt_seedW_pos t))

private lemma contDiff_seedX : ContDiff ℝ (⊤ : ℕ∞) seedX :=
  contDiff_seedInvSqrtW.mul P.contDiff_tFn

private lemma contDiff_seedP : ContDiff ℝ (⊤ : ℕ∞) seedP :=
  P.contDiff_s1.mul P.contDiff_pi

private lemma contDiff_seedBfn : ContDiff ℝ (⊤ : ℕ∞) seedBfn :=
  P.contDiff_s1.mul contDiff_seedX

private lemma contDiff_seedS2 : ContDiff ℝ (⊤ : ℕ∞) seedS2 :=
  (contDiff_const.mul P.contDiff_s1).mul P.contDiff_rho

private lemma contDiff_seedPt : ContDiff ℝ (⊤ : ℕ∞) seedPt :=
  P.contDiff_s1.mul
    ((((P.contDiff_sigma.sub contDiff_const).add (contDiff_const.mul contDiff_seedX)).mul
        P.contDiff_pi).add (contDiff_const.mul contDiff_seedX) |>.sub
      (contDiff_const.mul (P.contDiff_tFn.pow 2)))

private lemma contDiff_seedS1t : ContDiff ℝ (⊤ : ℕ∞) seedS1t :=
  P.contDiff_sigma.neg.mul P.contDiff_s1

private lemma contDiff_seedA0 : ContDiff ℝ (⊤ : ℕ∞) seedA0 :=
  (((((contDiff_seedPt.sub contDiff_seedS1t).add contDiff_seedP).sub P.contDiff_s1).add
      contDiff_seedBfn).div_const 2)

private lemma contDiff_seedA2 : ContDiff ℝ (⊤ : ℕ∞) seedA2 :=
  (((contDiff_seedS1t.add P.contDiff_s1).sub (contDiff_const.mul contDiff_seedBfn)).div_const 2)

private lemma contDiff_seedE0 : ContDiff ℝ (⊤ : ℕ∞) seedE0 :=
  (((contDiff_seedP.sub P.contDiff_s1).add contDiff_seedS2).div_const 2)

private lemma contDiff_seedE2 : ContDiff ℝ (⊤ : ℕ∞) seedE2 :=
  ((P.contDiff_s1.sub contDiff_seedS2).div_const 2)

private def qReg (Q : ℝ) : ℝ := clampPos 1 Q

private lemma one_le_qReg (Q : ℝ) : (1 : ℝ) ≤ qReg Q :=
  le_clampPos zero_lt_one Q

private lemma qReg_pos (Q : ℝ) : 0 < qReg Q :=
  lt_of_lt_of_le zero_lt_one (one_le_qReg Q)

private lemma qReg_ne_zero (Q : ℝ) : qReg Q ≠ 0 :=
  ne_of_gt (qReg_pos Q)

private lemma qReg_eq_self {Q : ℝ} (hQ : (2 : ℝ) ≤ Q) : qReg Q = Q :=
  clampPos_eq_self zero_lt_one (by linarith)

private lemma contDiff_qReg : ContDiff ℝ (⊤ : ℕ∞) qReg :=
  contDiff_clampPos 1

private def tauOfQ (Q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (qReg Q / (441 / 100 : ℝ))

private def tauRaw (Q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))

private lemma tauOfQ_eq_tauRaw {Q : ℝ} (hQ : (2 : ℝ) ≤ Q) : tauOfQ Q = tauRaw Q := by
  unfold tauOfQ tauRaw
  rw [qReg_eq_self hQ]

private lemma contDiff_tauOfQ : ContDiff ℝ (⊤ : ℕ∞) tauOfQ := by
  unfold tauOfQ
  have hne : ∀ Q : ℝ, qReg Q / (441 / 100 : ℝ) ≠ 0 :=
    fun Q => ne_of_gt (div_pos (qReg_pos Q) (by norm_num))
  exact contDiff_const.mul ((contDiff_qReg.div_const _).log hne)

private lemma tauOfQ_nonpos {Q : ℝ} (hQ : Q ≤ (441 / 100 : ℝ)) : tauOfQ Q ≤ 0 := by
  have hle : qReg Q ≤ (441 / 100 : ℝ) :=
    clampPos_le_of_le zero_lt_one (by norm_num) hQ
  have hdiv_pos : 0 < qReg Q / (441 / 100 : ℝ) :=
    div_pos (qReg_pos Q) (by norm_num)
  have hdiv_le : qReg Q / (441 / 100 : ℝ) ≤ 1 :=
    (div_le_one (by norm_num : (0 : ℝ) < 441 / 100)).mpr hle
  have hlog : Real.log (qReg Q / (441 / 100 : ℝ)) ≤ 0 :=
    Real.log_nonpos (le_of_lt hdiv_pos) hdiv_le
  unfold tauOfQ
  linarith

private def phiG (Q : ℝ) : ℝ := (seedU (tauOfQ Q) - 1) / qReg Q
private def psi0 (Q : ℝ) : ℝ := seedE0 (tauOfQ Q)
private def psi1 (Q : ℝ) : ℝ := seedE2 (tauOfQ Q) / qReg Q
private def psi2 (Q : ℝ) : ℝ := (seedU (tauOfQ Q) * seedA0 (tauOfQ Q) - seedE0 (tauOfQ Q)) / qReg Q
private def psi3 (Q : ℝ) : ℝ :=
  (seedU (tauOfQ Q) * seedA2 (tauOfQ Q) + 2 * seedBfn (tauOfQ Q) -
    seedS2 (tauOfQ Q) - seedE2 (tauOfQ Q)) / (qReg Q) ^ 2
private def psi4 (Q : ℝ) : ℝ := -seedS2 (tauOfQ Q)
private def psi5 (Q : ℝ) : ℝ := (seedS2 (tauOfQ Q) - seedBfn (tauOfQ Q)) / qReg Q

private lemma contDiff_div_qReg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun Q : ℝ => f Q / qReg Q) :=
  hf.div contDiff_qReg qReg_ne_zero

private lemma contDiff_phiG : ContDiff ℝ (⊤ : ℕ∞) phiG :=
  contDiff_div_qReg ((contDiff_seedU.comp contDiff_tauOfQ).sub contDiff_const)

private lemma contDiff_psi0 : ContDiff ℝ (⊤ : ℕ∞) psi0 :=
  contDiff_seedE0.comp contDiff_tauOfQ

private lemma contDiff_psi1 : ContDiff ℝ (⊤ : ℕ∞) psi1 :=
  contDiff_div_qReg (contDiff_seedE2.comp contDiff_tauOfQ)

private lemma contDiff_psi2 : ContDiff ℝ (⊤ : ℕ∞) psi2 :=
  contDiff_div_qReg
    (((contDiff_seedU.comp contDiff_tauOfQ).mul (contDiff_seedA0.comp contDiff_tauOfQ)).sub
      (contDiff_seedE0.comp contDiff_tauOfQ))

private lemma contDiff_psi3 : ContDiff ℝ (⊤ : ℕ∞) psi3 :=
  ((((contDiff_seedU.comp contDiff_tauOfQ).mul (contDiff_seedA2.comp contDiff_tauOfQ)).add
      (contDiff_const.mul (contDiff_seedBfn.comp contDiff_tauOfQ)) |>.sub
      (contDiff_seedS2.comp contDiff_tauOfQ) |>.sub
      (contDiff_seedE2.comp contDiff_tauOfQ)).div
    (contDiff_qReg.pow 2) (fun Q => pow_ne_zero 2 (qReg_ne_zero Q)))

private lemma contDiff_psi4 : ContDiff ℝ (⊤ : ℕ∞) psi4 :=
  (contDiff_seedS2.comp contDiff_tauOfQ).neg

private lemma contDiff_psi5 : ContDiff ℝ (⊤ : ℕ∞) psi5 :=
  contDiff_div_qReg
    ((contDiff_seedS2.comp contDiff_tauOfQ).sub (contDiff_seedBfn.comp contDiff_tauOfQ))

private lemma profiles_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    seedU t = 1 ∧ seedInvSqrtW t = 1 ∧ seedX t = 1 ∧
    seedP t = -4 * P.alpha0 ∧ seedBfn t = -3 * P.alpha0 ∧ seedS2 t = -3 * P.alpha0 ∧
    seedPt t = 0 ∧ seedS1t t = 0 ∧
    seedA0 t = -2 * P.alpha0 ∧ seedA2 t = 3 * P.alpha0 ∧
    seedE0 t = -2 * P.alpha0 ∧ seedE2 t = 0 := by
  obtain ⟨hsig, hs1, hw, hpi, hT, hrho⟩ := P.eq_kasner_of_nonpos ht
  have hU : seedU t = 1 := by unfold seedU; rw [hw]; norm_num
  have hs : seedInvSqrtW t = 1 := by unfold seedInvSqrtW; rw [hw, Real.sqrt_one]; norm_num
  have hX : seedX t = 1 := by unfold seedX; rw [hs, hT]; norm_num
  have hP : seedP t = -4 * P.alpha0 := by unfold seedP; rw [hs1, hpi]; ring
  have hB : seedBfn t = -3 * P.alpha0 := by unfold seedBfn; rw [hs1, hX]; ring
  have hS2 : seedS2 t = -3 * P.alpha0 := by unfold seedS2; rw [hs1, hrho]; ring
  have hPt : seedPt t = 0 := by unfold seedPt; rw [hs1, hsig, hX, hpi, hT]; ring
  have hS1t : seedS1t t = 0 := by unfold seedS1t; rw [hsig, hs1]; ring
  have hA0 : seedA0 t = -2 * P.alpha0 := by unfold seedA0; rw [hPt, hS1t, hP, hs1, hB]; ring
  have hA2 : seedA2 t = 3 * P.alpha0 := by unfold seedA2; rw [hS1t, hs1, hB]; ring
  have hE0 : seedE0 t = -2 * P.alpha0 := by unfold seedE0; rw [hP, hs1, hS2]; ring
  have hE2 : seedE2 t = 0 := by unfold seedE2; rw [hs1, hS2]; ring
  exact ⟨hU, hs, hX, hP, hB, hS2, hPt, hS1t, hA0, hA2, hE0, hE2⟩

private lemma q_profiles_eq_kasner {Q : ℝ} (hQ : Q ≤ (441 / 100 : ℝ)) :
    phiG Q = 0 ∧ psi0 Q = -2 * P.alpha0 ∧ psi1 Q = 0 ∧ psi2 Q = 0 ∧
    psi3 Q = 0 ∧ psi4 Q = 3 * P.alpha0 ∧ psi5 Q = 0 := by
  obtain ⟨hU, _, _, _, hB, hS2, _, _, hA0, hA2, hE0, hE2⟩ :=
    profiles_eq_kasner_of_nonpos (tauOfQ_nonpos hQ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold phiG; rw [hU]; simp
  · unfold psi0; exact hE0
  · unfold psi1; rw [hE2]; simp
  · unfold psi2; rw [hU, hA0, hE0]; ring
  · unfold psi3; rw [hU, hA2, hB, hS2, hE2]; ring
  · unfold psi4; rw [hS2]; ring
  · unfold psi5; rw [hS2, hB]; ring

private def seedG4 (p : Vec4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + phiG (radSq4 p) * (p.1 i * p.1 j)

private def seedK4 (p : Vec4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    psi0 (radSq4 p) * (if i = j then (1 : ℝ) else 0) +
    psi1 (radSq4 p) * ((p.1 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    psi2 (radSq4 p) * (p.1 i * p.1 j) +
    psi3 (radSq4 p) * ((p.1 2) ^ 2 * (p.1 i * p.1 j)) +
    psi4 (radSq4 p) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    psi5 (radSq4 p) * (p.1 2 * (p.1 i * (if j = 2 then (1 : ℝ) else 0) +
                                p.1 j * (if i = 2 then (1 : ℝ) else 0)))

private def gSeedField (y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := seedG4 (y, 0)
private def kSeedField (y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ := seedK4 (y, 0)

private lemma contDiff_seedG4_entry (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => seedG4 p i j) := by
  have hc (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => p.1 k) :=
    contDiff_coord4 (Sum.inl k)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 =>
    (if i = j then (1 : ℝ) else 0) + phiG (radSq4 p) * (p.1 i * p.1 j))
  exact contDiff_const.add ((contDiff_phiG.comp contDiff_radSq4).mul ((hc i).mul (hc j)))

private lemma contDiff_seedK4_entry (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => seedK4 p i j) := by
  have hc (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 => p.1 k) :=
    contDiff_coord4 (Sum.inl k)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec4 =>
    psi0 (radSq4 p) * (if i = j then (1 : ℝ) else 0) +
    psi1 (radSq4 p) * ((p.1 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    psi2 (radSq4 p) * (p.1 i * p.1 j) +
    psi3 (radSq4 p) * ((p.1 2) ^ 2 * (p.1 i * p.1 j)) +
    psi4 (radSq4 p) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    psi5 (radSq4 p) * (p.1 2 * (p.1 i * (if j = 2 then (1 : ℝ) else 0) +
                                p.1 j * (if i = 2 then (1 : ℝ) else 0))))
  exact ((((((contDiff_psi0.comp contDiff_radSq4).mul contDiff_const).add
      ((contDiff_psi1.comp contDiff_radSq4).mul (((hc 2).pow 2).mul contDiff_const))).add
      ((contDiff_psi2.comp contDiff_radSq4).mul ((hc i).mul (hc j)))).add
      ((contDiff_psi3.comp contDiff_radSq4).mul (((hc 2).pow 2).mul ((hc i).mul (hc j))))).add
      ((contDiff_psi4.comp contDiff_radSq4).mul contDiff_const)).add
      ((contDiff_psi5.comp contDiff_radSq4).mul
        ((hc 2).mul (((hc i).mul contDiff_const).add ((hc j).mul contDiff_const))))

private lemma contDiff_gSeedField_entry (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => gSeedField y i j) :=
  (contDiff_seedG4_entry i j).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_kSeedField_entry (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => kSeedField y i j) :=
  (contDiff_seedK4_entry i j).comp (contDiff_id.prodMk contDiff_const)

private lemma seedG4_eq_one_of_radSq4_le {p : Vec4} (hp : radSq4 p ≤ (441 / 100 : ℝ)) :
    seedG4 p = 1 := by
  ext i j
  change (if i = j then (1 : ℝ) else 0) + phiG (radSq4 p) * (p.1 i * p.1 j) =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  rw [(q_profiles_eq_kasner hp).1, zero_mul, add_zero, Matrix.one_apply]

private lemma seedK4_eq_kasnerMat3_of_radSq4_le {p : Vec4} (hp : radSq4 p ≤ (441 / 100 : ℝ)) :
    seedK4 p = P.alpha0 • kasnerMat3 := by
  obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := q_profiles_eq_kasner hp
  ext i j
  change psi0 (radSq4 p) * (if i = j then (1 : ℝ) else 0) +
    psi1 (radSq4 p) * ((p.1 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    psi2 (radSq4 p) * (p.1 i * p.1 j) +
    psi3 (radSq4 p) * ((p.1 2) ^ 2 * (p.1 i * p.1 j)) +
    psi4 (radSq4 p) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    psi5 (radSq4 p) * (p.1 2 * (p.1 i * (if j = 2 then (1 : ℝ) else 0) +
                                p.1 j * (if i = 2 then (1 : ℝ) else 0))) =
    (P.alpha0 • kasnerMat3) i j
  rw [h0, h1, h2, h3, h4, h5]
  fin_cases i <;> fin_cases j <;> simp [kasnerMat3] <;> ring

private lemma gSeedField_eq_one_of_norm_sq_le {y : Vec3} (hy : ‖y‖ ^ 2 ≤ (441 / 100 : ℝ)) :
    gSeedField y = 1 :=
  seedG4_eq_one_of_radSq4_le (by unfold radSq4; dsimp only; linarith)

private lemma kSeedField_eq_kasner_of_norm_sq_le {y : Vec3} (hy : ‖y‖ ^ 2 ≤ (441 / 100 : ℝ)) :
    kSeedField y = P.alpha0 • kasnerMat3 :=
  seedK4_eq_kasnerMat3_of_radSq4_le (by unfold radSq4; dsimp only; linarith)

private lemma gSeedField_core (y : Vec3) (hy : ‖y‖ ≤ (21 / 10 : ℝ)) : gSeedField y = 1 :=
  gSeedField_eq_one_of_norm_sq_le <|
    calc ‖y‖ ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      _ = 441 / 100 := by norm_num

private lemma kSeedField_core_alpha0 (y : Vec3) (hy : ‖y‖ ≤ (21 / 10 : ℝ)) :
    kSeedField y = P.alpha0 • kasnerMat3 :=
  kSeedField_eq_kasner_of_norm_sq_le <|
    calc ‖y‖ ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      _ = 441 / 100 := by norm_num

private lemma kSeedField_core (hα : P.alpha0 = 1) (y : Vec3) (hy : ‖y‖ ≤ (21 / 10 : ℝ)) :
    kSeedField y = kasnerMat3 := by
  rw [kSeedField_core_alpha0 y hy, hα, one_smul]

/-! ### 2. Local open-set invariance and vacuum constraints on `{‖y‖² < 441/100}` -/

private lemma fin3_sum_sq_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  apply hv
  ext i
  fin_cases i <;> simp [h0, h1, h2]

private lemma posDef_one_fin3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.conjTranspose_one, fun v hv => ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
  linarith [fin3_sum_sq_pos_of_ne_zero hv]

private lemma satisfiesVacuumConstraints3_of_eqOn_open
    {g₁ k₁ g₂ k₂ : Sym2Field3} {U : Set Vec3}
    (hU : IsOpen U) (hg : Set.EqOn g₁ g₂ U) (hk : Set.EqOn k₁ k₂ U)
    (h1 : SatisfiesVacuumConstraints3 g₁ k₁ U) :
    SatisfiesVacuumConstraints3 g₂ k₂ U where
  riemannian x hx := by rw [← hg hx]; exact h1.riemannian x hx
  symExtrinsic x hx := by rw [← hk hx]; exact h1.symExtrinsic x hx
  hamiltonian x hx := by
    have hchris : ∀ z ∈ U, ∀ c a b : Fin 3,
        christoffel3 g₁ z c a b = christoffel3 g₂ z c a b :=
      fun z hz c a b => christoffel3_eq_of_eqOn_open hU hg hz c a b
    have hric : ∀ i j : Fin 3, ricci3 g₁ x i j = ricci3 g₂ x i j := by
      intro i j
      unfold ricci3
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hev1 : (fun y => christoffel3 g₁ y m i j) =ᶠ[𝓝 x]
            (fun y => christoffel3 g₂ y m i j) :=
          Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz => hchris z hz m i j
        have hev2 : (fun y => christoffel3 g₁ y m i m) =ᶠ[𝓝 x]
            (fun y => christoffel3 g₂ y m i m) :=
          Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz => hchris z hz m i m
        rw [pderiv3_eq_of_eventuallyEq hev1 m, pderiv3_eq_of_eventuallyEq hev2 j]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hchris x hx m m l, hchris x hx l i j, hchris x hx m j l, hchris x hx l i m]
    have hscal : scalarCurvature3 g₁ x = scalarCurvature3 g₂ x := by
      unfold scalarCurvature3
      rw [hg hx]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hric i j]
    have htr : covTrace3 g₁ k₁ x = covTrace3 g₂ k₂ x := by
      unfold covTrace3; rw [hg hx, hk hx]
    have hnorm : covNormSq3 g₁ k₁ x = covNormSq3 g₂ k₂ x := by
      unfold covNormSq3; rw [hg hx, hk hx]
    rw [← hscal, ← htr, ← hnorm]
    exact h1.hamiltonian x hx
  momentum x hx idx := by
    have hchris : ∀ c a b : Fin 3, christoffel3 g₁ x c a b = christoffel3 g₂ x c a b :=
      fun c a b => christoffel3_eq_of_eqOn_open hU hg hx c a b
    have hdiv : covDiv3 g₁ k₁ x idx = covDiv3 g₂ k₂ x idx := by
      unfold covDiv3
      rw [hg hx, hk hx]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hev_k : (fun y => k₁ y b idx) =ᶠ[𝓝 x] (fun y => k₂ y b idx) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz => by rw [hk hz]
      have hs1 : (∑ c : Fin 3, christoffel3 g₁ x c a b * k₂ x c idx) =
          ∑ c : Fin 3, christoffel3 g₂ x c a b * k₂ x c idx :=
        Finset.sum_congr rfl fun c _ => by rw [hchris c a b]
      have hs2 : (∑ c : Fin 3, christoffel3 g₁ x c a idx * k₂ x b c) =
          ∑ c : Fin 3, christoffel3 g₂ x c a idx * k₂ x b c :=
        Finset.sum_congr rfl fun c _ => by rw [hchris c a idx]
      rw [pderiv3_eq_of_eventuallyEq hev_k a, hs1, hs2]
    have hev_tr : covTrace3 g₁ k₁ =ᶠ[𝓝 x] covTrace3 g₂ k₂ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz => by
        unfold covTrace3; rw [hg hz, hk hz]
    rw [← hdiv, ← pderiv3_eq_of_eventuallyEq hev_tr idx]
    exact h1.momentum x hx idx

private lemma satisfiesVacuumConstraints3_const_kasner (U : Set Vec3) :
    SatisfiesVacuumConstraints3
      (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun _ => P.alpha0 • kasnerMat3) U where
  riemannian _ _ := posDef_one_fin3
  symExtrinsic _ _ := by
    ext i j
    have := congr_fun (congr_fun isSymm_kasnerMat3 i) j
    simpa [Matrix.transpose_apply] using congr_arg (P.alpha0 * ·) this
  hamiltonian x _ := by
    have hric : ∀ i j : Fin 3,
        ricci3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x i j = 0 := by
      intro i j
      unfold ricci3
      simp [christoffel3_const, pderiv3_const]
    have hscal : scalarCurvature3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = 0 := by
      unfold scalarCurvature3
      simp [hric]
    have htr : covTrace3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun _ => P.alpha0 • kasnerMat3) x = -3 * P.alpha0 := by
      unfold covTrace3 kasnerMat3
      simp [Fin.sum_univ_three]
      ring
    have hnorm : covNormSq3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun _ => P.alpha0 • kasnerMat3) x = 9 * P.alpha0 ^ 2 := by
      unfold covNormSq3 kasnerMat3
      simp [Fin.sum_univ_three]
      ring
    rw [hscal, htr, hnorm]
    ring
  momentum x _ idx := by
    have hdiv : covDiv3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun _ => P.alpha0 • kasnerMat3) x idx = 0 := by
      unfold covDiv3
      simp [christoffel3_const, pderiv3_const]
    have htr_fn : covTrace3 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun _ => P.alpha0 • kasnerMat3) =
        fun _ => (-3 * P.alpha0 : ℝ) := by
      ext z
      unfold covTrace3 kasnerMat3
      simp [Fin.sum_univ_three]
      ring
    rw [hdiv, htr_fn, pderiv3_const]
    ring

private lemma vac_gSeedField_inner :
    SatisfiesVacuumConstraints3 gSeedField kSeedField {y : Vec3 | ‖y‖ ^ 2 < (441 / 100 : ℝ)} := by
  have hopen : IsOpen {y : Vec3 | ‖y‖ ^ 2 < (441 / 100 : ℝ)} :=
    isOpen_lt (continuous_norm.pow 2) continuous_const
  refine satisfiesVacuumConstraints3_of_eqOn_open hopen ?_ ?_
    (satisfiesVacuumConstraints3_const_kasner _)
  · intro y hy; exact (gSeedField_eq_one_of_norm_sq_le (le_of_lt hy)).symm
  · intro y hy; exact (kSeedField_eq_kasner_of_norm_sq_le (le_of_lt hy)).symm

/-! ### 3. Exterior open domain `{2 < ‖y‖²}`: closed-form geometry & vacuum constraints -/

private def radSq3 (y : Vec3) : ℝ :=
  (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2

private lemma radSq3_eq_norm_sq (y : Vec3) : radSq3 y = ‖y‖ ^ 2 :=
  (norm_sq_eq_sum_fin3 y).symm

private lemma contDiff_radSq3 : ContDiff ℝ (⊤ : ℕ∞) radSq3 :=
  (((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)).add
    ((coordCLM3 2).contDiff.pow 2)

private lemma differentiableAt_radSq3 (y : Vec3) : DifferentiableAt ℝ radSq3 y :=
  (contDiff_radSq3.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero y

private lemma pderiv3_radSq3 (a : Fin 3) (y : Vec3) :
    pderiv3 a radSq3 y = 2 * y a := by
  have hfn : radSq3 = fun z : Vec3 => ‖z‖ ^ 2 - 0 := by
    ext z; rw [radSq3_eq_norm_sq, sub_zero]
  rw [hfn]
  exact pderiv3_norm_sq_sub a 0 y

private def tau3 (y : Vec3) : ℝ :=
  tauRaw (radSq3 y)

private lemma radSq3_eq_exp_tau3 {y : Vec3} (hq : 0 < radSq3 y) :
    (21 / 10 : ℝ) ^ 2 * Real.exp (2 * tau3 y) = radSq3 y := by
  unfold tau3 tauRaw
  have hdiv_pos : 0 < radSq3 y / (441 / 100 : ℝ) := div_pos hq (by norm_num)
  have hexp : 2 * ((1 / 2 : ℝ) * Real.log (radSq3 y / (441 / 100 : ℝ))) =
      Real.log (radSq3 y / (441 / 100 : ℝ)) := by ring
  rw [hexp, Real.exp_log hdiv_pos]
  ring

private lemma hasDerivAt_tauRaw {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt tauRaw ((2 * Q)⁻¹) Q := by
  unfold tauRaw
  have hdiv_pos : 0 < Q / (441 / 100 : ℝ) := div_pos hQ (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => s / (441 / 100 : ℝ)) ((1 : ℝ) / (441 / 100 : ℝ)) Q :=
    (hasDerivAt_id Q).div_const (441 / 100 : ℝ)
  have h2 := (h1.log (ne_of_gt hdiv_pos)).const_mul (1 / 2 : ℝ)
  convert h2 using 1
  field_simp [ne_of_gt hQ]

private lemma pderiv3_comp_scalar (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {u : Vec3 → ℝ} {y : Vec3}
    (hF : HasDerivAt F F' (u y)) (hu : DifferentiableAt ℝ u y) :
    pderiv3 a (fun z => F (u z)) y = F' * pderiv3 a u y := by
  unfold pderiv3
  change fderiv ℝ (F ∘ u) y (basisVec3 a) = _
  rw [(hF.hasFDerivAt.comp y hu.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]

private lemma differentiableAt_tau3 {y : Vec3} (hq : 0 < radSq3 y) :
    DifferentiableAt ℝ tau3 y :=
  (hasDerivAt_tauRaw hq).differentiableAt.comp y (differentiableAt_radSq3 y)

private lemma pderiv3_tau3 (a : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 a tau3 y = y a / radSq3 y := by
  unfold tau3
  rw [pderiv3_comp_scalar a (hasDerivAt_tauRaw hq) (differentiableAt_radSq3 y), pderiv3_radSq3]
  field_simp [ne_of_gt hq]

private lemma differentiableAt_comp_tau3 {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    DifferentiableAt ℝ (fun z => F (tau3 z)) y :=
  hF.differentiableAt.comp y (differentiableAt_tau3 hq)

private lemma pderiv3_comp_tau3 (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    pderiv3 a (fun z => F (tau3 z)) y = F' * y a / radSq3 y := by
  rw [pderiv3_comp_scalar a hF (differentiableAt_tau3 hq), pderiv3_tau3 a hq]
  ring

private lemma differentiableAt_inv_radSq3 {y : Vec3} (hq : 0 < radSq3 y) :
    DifferentiableAt ℝ (fun z => (radSq3 z)⁻¹) y :=
  (differentiableAt_radSq3 y).inv (ne_of_gt hq)

private lemma differentiableAt_inv_radSq3_sq {y : Vec3} (hq : 0 < radSq3 y) :
    DifferentiableAt ℝ (fun z => ((radSq3 z) ^ 2)⁻¹) y :=
  ((differentiableAt_radSq3 y).pow 2).inv (pow_ne_zero 2 (ne_of_gt hq))

private lemma pderiv3_inv_radSq3 (a : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 a (fun z => (radSq3 z)⁻¹) y = -(2 * y a) / (radSq3 y) ^ 2 := by
  have hd : HasDerivAt Inv.inv (-((radSq3 y) ^ 2)⁻¹) (radSq3 y) :=
    hasDerivAt_inv (ne_of_gt hq)
  rw [pderiv3_comp_scalar a hd (differentiableAt_radSq3 y), pderiv3_radSq3]
  ring

private lemma pderiv3_inv_radSq3_sq (a : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 a (fun z => ((radSq3 z) ^ 2)⁻¹) y = -(4 * y a) / (radSq3 y) ^ 3 := by
  have hfn : (fun z : Vec3 => ((radSq3 z) ^ 2)⁻¹) =
      fun z : Vec3 => (radSq3 z)⁻¹ * (radSq3 z)⁻¹ := by
    ext z; rw [← inv_pow, sq]
  rw [hfn, pderiv3_mul (differentiableAt_inv_radSq3 hq) (differentiableAt_inv_radSq3 hq),
      pderiv3_inv_radSq3 a hq]
  field_simp [ne_of_gt hq]
  ring

private lemma differentiableAt_comp_tau3_div_q {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    DifferentiableAt ℝ (fun z => F (tau3 z) / radSq3 z) y := by
  simp_rw [div_eq_mul_inv]
  exact (differentiableAt_comp_tau3 hq hF).mul (differentiableAt_inv_radSq3 hq)

private lemma pderiv3_comp_tau3_div_q (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    pderiv3 a (fun z => F (tau3 z) / radSq3 z) y =
      (F' - 2 * F (tau3 y)) * y a / (radSq3 y) ^ 2 := by
  have hfn : (fun z => F (tau3 z) / radSq3 z) = fun z => F (tau3 z) * (radSq3 z)⁻¹ := by
    ext z; rw [div_eq_mul_inv]
  rw [hfn, pderiv3_mul (differentiableAt_comp_tau3 hq hF) (differentiableAt_inv_radSq3 hq),
      pderiv3_comp_tau3 a hq hF, pderiv3_inv_radSq3 a hq]
  field_simp [ne_of_gt hq]
  ring

private lemma differentiableAt_comp_tau3_div_q2 {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    DifferentiableAt ℝ (fun z => F (tau3 z) / (radSq3 z) ^ 2) y := by
  simp_rw [div_eq_mul_inv]
  exact (differentiableAt_comp_tau3 hq hF).mul (differentiableAt_inv_radSq3_sq hq)

private lemma pderiv3_comp_tau3_div_q2 (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hq : 0 < radSq3 y) (hF : HasDerivAt F F' (tau3 y)) :
    pderiv3 a (fun z => F (tau3 z) / (radSq3 z) ^ 2) y =
      (F' - 4 * F (tau3 y)) * y a / (radSq3 y) ^ 3 := by
  have hfn : (fun z => F (tau3 z) / (radSq3 z) ^ 2) =
      fun z => F (tau3 z) * ((radSq3 z) ^ 2)⁻¹ := by
    ext z; rw [div_eq_mul_inv]
  rw [hfn, pderiv3_mul (differentiableAt_comp_tau3 hq hF) (differentiableAt_inv_radSq3_sq hq),
      pderiv3_comp_tau3 a hq hF, pderiv3_inv_radSq3_sq a hq]
  field_simp [ne_of_gt hq]
  ring

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasDerivAt_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero t).hasDerivAt

private lemma seedW_mul_seedU (t : ℝ) : P.w t * seedU t = 1 :=
  mul_inv_cancel₀ (seedW_ne_zero t)

private lemma seedW_mul_seedInvSqrtW_sq (t : ℝ) :
    P.w t * (seedInvSqrtW t) ^ 2 = 1 := by
  unfold seedInvSqrtW
  rw [inv_pow, Real.sq_sqrt (le_of_lt (seedW_pos t)), mul_inv_cancel₀ (seedW_ne_zero t)]

private lemma seedW_mul_seedInvSqrtW (t : ℝ) :
    P.w t * seedInvSqrtW t = Real.sqrt (P.w t) := by
  unfold seedInvSqrtW
  have hpos := sqrt_seedW_pos t
  calc P.w t * (Real.sqrt (P.w t))⁻¹
      = (Real.sqrt (P.w t) * Real.sqrt (P.w t)) * (Real.sqrt (P.w t))⁻¹ := by
          rw [← sq, Real.sq_sqrt (le_of_lt (seedW_pos t))]
    _ = Real.sqrt (P.w t) := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]

private lemma deriv_sqrt_seedW (t : ℝ) :
    deriv (fun s : ℝ => Real.sqrt (P.w s)) t =
      deriv P.w t / (2 * Real.sqrt (P.w t)) := by
  set g : ℝ → ℝ := fun s => Real.sqrt (P.w s)
  have hg : HasDerivAt g (deriv g t) t := hasDerivAt_of_contDiff_top contDiff_sqrt_seedW t
  have hsq : HasDerivAt (fun s => (g s) ^ 2) (2 * g t * deriv g t) t := by
    convert (hg.pow 2) using 1
    ring
  have heq : (fun s => (g s) ^ 2) = P.w := by
    ext s; exact Real.sq_sqrt (le_of_lt (seedW_pos s))
  rw [heq] at hsq
  have huniq := hsq.unique (hasDerivAt_of_contDiff_top P.contDiff_w t)
  have hne : 2 * g t ≠ 0 := ne_of_gt (mul_pos two_pos (sqrt_seedW_pos t))
  exact eq_div_of_mul_eq hne (by linarith)

private def seedG_num (t : ℝ) : ℝ := seedU t - 1
private def seedK0 (t : ℝ) : ℝ := seedE0 t
private def seedK1_num (t : ℝ) : ℝ := seedE2 t
private def seedK2_num (t : ℝ) : ℝ := seedU t * seedA0 t - seedE0 t
private def seedK3_num (t : ℝ) : ℝ :=
  seedU t * seedA2 t + 2 * seedBfn t - seedS2 t - seedE2 t
private def seedK4_num (t : ℝ) : ℝ := -seedS2 t
private def seedK5_num (t : ℝ) : ℝ := seedS2 t - seedBfn t

private lemma hasDerivAt_seedG_num (t : ℝ) :
    HasDerivAt seedG_num (-deriv P.w t / (P.w t) ^ 2) t := by
  unfold seedG_num seedU
  simpa using ((hasDerivAt_of_contDiff_top P.contDiff_w t).inv (seedW_ne_zero t)).sub_const 1

private lemma contDiff_seedK0 : ContDiff ℝ (⊤ : ℕ∞) seedK0 := contDiff_seedE0
private lemma contDiff_seedK1_num : ContDiff ℝ (⊤ : ℕ∞) seedK1_num := contDiff_seedE2
private lemma contDiff_seedK2_num : ContDiff ℝ (⊤ : ℕ∞) seedK2_num :=
  (contDiff_seedU.mul contDiff_seedA0).sub contDiff_seedE0
private lemma contDiff_seedK3_num : ContDiff ℝ (⊤ : ℕ∞) seedK3_num :=
  (((contDiff_seedU.mul contDiff_seedA2).add (contDiff_const.mul contDiff_seedBfn)).sub
    contDiff_seedS2).sub contDiff_seedE2
private lemma contDiff_seedK4_num : ContDiff ℝ (⊤ : ℕ∞) seedK4_num := contDiff_seedS2.neg
private lemma contDiff_seedK5_num : ContDiff ℝ (⊤ : ℕ∞) seedK5_num :=
  contDiff_seedS2.sub contDiff_seedBfn

private def gRaw (y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + (seedG_num (tau3 y) / radSq3 y) * (y i * y j)

private def gInvRaw (y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) + ((P.w (tau3 y) - 1) / radSq3 y) * (y i * y j)

private def kRaw (y : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    seedK0 (tau3 y) * (if i = j then (1 : ℝ) else 0) +
    (seedK1_num (tau3 y) / radSq3 y) * ((y 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    (seedK2_num (tau3 y) / radSq3 y) * (y i * y j) +
    (seedK3_num (tau3 y) / (radSq3 y) ^ 2) * ((y 2) ^ 2 * (y i * y j)) +
    seedK4_num (tau3 y) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    (seedK5_num (tau3 y) / radSq3 y) *
      (y 2 * (y i * (if j = 2 then (1 : ℝ) else 0) + y j * (if i = 2 then (1 : ℝ) else 0)))

private lemma gRaw_eq_gSeedField {y : Vec3} (hy : (2 : ℝ) ≤ ‖y‖ ^ 2) :
    gRaw y = gSeedField y := by
  have hrad : radSq4 (y, 0) = radSq3 y := by
    unfold radSq4; dsimp only; rw [radSq3_eq_norm_sq]; ring
  have h2 : (2 : ℝ) ≤ radSq4 (y, 0) := by rw [hrad, radSq3_eq_norm_sq]; exact hy
  ext i j
  change (if i = j then (1 : ℝ) else 0) + (seedG_num (tau3 y) / radSq3 y) * (y i * y j) =
    (if i = j then (1 : ℝ) else 0) + phiG (radSq4 (y, 0)) * (y i * y j)
  unfold phiG seedG_num tau3
  rw [qReg_eq_self h2, tauOfQ_eq_tauRaw h2, hrad]

private lemma kRaw_eq_kSeedField {y : Vec3} (hy : (2 : ℝ) ≤ ‖y‖ ^ 2) :
    kRaw y = kSeedField y := by
  have hrad : radSq4 (y, 0) = radSq3 y := by
    unfold radSq4; dsimp only; rw [radSq3_eq_norm_sq]; ring
  have h2 : (2 : ℝ) ≤ radSq4 (y, 0) := by rw [hrad, radSq3_eq_norm_sq]; exact hy
  ext i j
  unfold kRaw kSeedField seedK4 psi0 psi1 psi2 psi3 psi4 psi5
    seedK0 seedK1_num seedK2_num seedK3_num seedK4_num seedK5_num tau3
  simp only [Matrix.of_apply]
  rw [qReg_eq_self h2, tauOfQ_eq_tauRaw h2, hrad]

private lemma isSymm_gRaw (y : Vec3) : (gRaw y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gRaw, Matrix.of_apply]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte]; ring

private lemma isSymm_kRaw (y : Vec3) : (kRaw y).IsSymm := by
  ext i j
  revert i j
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    simp only [Matrix.transpose_apply, kRaw, Matrix.of_apply, ite_and, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring

private lemma posDef_gRaw {y : Vec3} (hq : 0 < radSq3 y) : (gRaw y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    have := congr_fun (congr_fun (isSymm_gRaw y) i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  · have hvSq : 0 < (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := fin3_sum_sq_pos_of_ne_zero hv
    have hU_ge : (1 / 8 : ℝ) ≤ seedU (tau3 y) := by
      unfold seedU
      have hw8 := (P.w_bounds (tau3 y)).2
      have hw_pos := seedW_pos (tau3 y)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      calc (1 : ℝ) = (P.w (tau3 y))⁻¹ * P.w (tau3 y) :=
            (inv_mul_cancel₀ (ne_of_gt hw_pos)).symm
        _ ≤ (P.w (tau3 y))⁻¹ * 8 :=
            mul_le_mul_of_nonneg_left hw8 (inv_nonneg.mpr (le_of_lt hw_pos))
    set L : ℝ := (v 0 * y 1 - v 1 * y 0) ^ 2 + (v 0 * y 2 - v 2 * y 0) ^ 2 +
      (v 1 * y 2 - v 2 * y 1) ^ 2
    set D : ℝ := (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) ^ 2
    have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
    have hD_nn : 0 ≤ D := sq_nonneg _
    have hlag : L + D = radSq3 y * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
      dsimp only [L, D, radSq3]; ring
    have hquad : dotProduct (star v) ((gRaw y).mulVec v) =
        (L + seedU (tau3 y) * D) / radSq3 y := by
      simp only [star_trivial, gRaw, seedG_num, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      field_simp [ne_of_gt hq]
      dsimp only [L, D, radSq3]
      ring
    rw [hquad]
    refine div_pos ?_ hq
    have hLD_pos : 0 < L + D := by rw [hlag]; exact mul_pos hq hvSq
    nlinarith

private lemma mul_gRaw_gInvRaw {y : Vec3} (hq : 0 < radSq3 y) :
    gRaw y * gInvRaw y = 1 := by
  ext i j
  have hW := seedW_ne_zero (tau3 y)
  have hq_ne := ne_of_gt hq
  revert i j
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    (simp only [Matrix.mul_apply, gRaw, gInvRaw, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte];
     unfold seedG_num seedU; field_simp [hq_ne, hW];
     rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma inv_gRaw {y : Vec3} (hq : 0 < radSq3 y) :
    (gRaw y)⁻¹ = gInvRaw y :=
  Matrix.inv_eq_right_inv (mul_gRaw_gInvRaw hq)

private lemma pderiv3_coord_prod (a i j : Fin 3) (y : Vec3) :
    pderiv3 a (fun z : Vec3 => z i * z j) y =
      (if i = a then 1 else 0) * y j + y i * (if j = a then 1 else 0) := by
  rw [pderiv3_mul (hasFDerivAt_coord3 i y).differentiableAt
      (hasFDerivAt_coord3 j y).differentiableAt,
      pderiv3_coord a i y, pderiv3_coord a j y]

private lemma pderiv3_gRaw_entry (a b d : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 a (fun z => gRaw z b d) y =
      ((-deriv P.w (tau3 y) / (P.w (tau3 y)) ^ 2 - 2 * seedG_num (tau3 y)) *
        y a / (radSq3 y) ^ 2) * (y b * y d) +
      (seedG_num (tau3 y) / radSq3 y) *
        ((if b = a then 1 else 0) * y d + y b * (if d = a then 1 else 0)) := by
  have hfn : (fun z => gRaw z b d) =
      fun z => (if b = d then (1 : ℝ) else 0) +
        (seedG_num (tau3 z) / radSq3 z) * (z b * z d) := rfl
  have hd1 := differentiableAt_comp_tau3_div_q hq (hasDerivAt_seedG_num (tau3 y))
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => z b * z d) y :=
    (hasFDerivAt_coord3 b y).differentiableAt.fun_mul (hasFDerivAt_coord3 d y).differentiableAt
  rw [hfn, pderiv3_add (differentiableAt_const _) (hd1.fun_mul hd2),
      pderiv3_const, zero_add, pderiv3_mul hd1 hd2,
      pderiv3_comp_tau3_div_q a hq (hasDerivAt_seedG_num (tau3 y)),
      pderiv3_coord_prod a b d y]

private def chrisG0 (t : ℝ) : ℝ := 1 - P.w t
private def chrisG1 (t : ℝ) : ℝ :=
  (2 * (P.w t) ^ 2 - 2 * P.w t - deriv P.w t) / (2 * P.w t)

private lemma hasDerivAt_chrisG0 (t : ℝ) :
    HasDerivAt chrisG0 (-deriv P.w t) t := by
  unfold chrisG0
  convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_of_contDiff_top P.contDiff_w t) using 1
  simp

private lemma contDiff_chrisG1 : ContDiff ℝ (⊤ : ℕ∞) chrisG1 := by
  have hdW : ContDiff ℝ (⊤ : ℕ∞) (deriv P.w) :=
    (contDiff_infty_iff_deriv.mp P.contDiff_w).2
  unfold chrisG1
  exact (((contDiff_const.mul (P.contDiff_w.pow 2)).sub
      (contDiff_const.mul P.contDiff_w)).sub hdW).div
    (contDiff_const.mul P.contDiff_w)
    (fun t => ne_of_gt (mul_pos two_pos (seedW_pos t)))

private lemma christoffel3_gRaw {y : Vec3} (hq : 0 < radSq3 y) (c a b : Fin 3) :
    christoffel3 gRaw y c a b =
      y c * ((chrisG0 (tau3 y) / radSq3 y) * (if a = b then (1 : ℝ) else 0) +
             (chrisG1 (tau3 y) / (radSq3 y) ^ 2) * (y a * y b)) := by
  have hW := seedW_ne_zero (tau3 y)
  have hq_ne := ne_of_gt hq
  unfold christoffel3
  rw [inv_gRaw hq]
  simp_rw [pderiv3_gRaw_entry _ _ _ hq]
  revert c a b
  refine forall_fin3
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)) <;>
    (simp only [gInvRaw, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
      ↓reduceIte];
     unfold chrisG0 chrisG1 seedG_num seedU; field_simp [hq_ne, hW];
     rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma isOpen_radSq3_pos : IsOpen {z : Vec3 | 0 < radSq3 z} :=
  isOpen_lt continuous_const contDiff_radSq3.continuous

private lemma pderiv3_christoffel3_gRaw (p c a b : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 p (fun z => christoffel3 gRaw z c a b) y =
      (if c = p then (1 : ℝ) else 0) *
        ((chrisG0 (tau3 y) / radSq3 y) * (if a = b then (1 : ℝ) else 0) +
         (chrisG1 (tau3 y) / (radSq3 y) ^ 2) * (y a * y b)) +
      y c *
        (((-deriv P.w (tau3 y) - 2 * chrisG0 (tau3 y)) * y p / (radSq3 y) ^ 2) *
          (if a = b then (1 : ℝ) else 0) +
         ((deriv chrisG1 (tau3 y) - 4 * chrisG1 (tau3 y)) * y p / (radSq3 y) ^ 3) * (y a * y b) +
         (chrisG1 (tau3 y) / (radSq3 y) ^ 2) *
          ((if a = p then 1 else 0) * y b + y a * (if b = p then 1 else 0))) := by
  let F : Vec3 → ℝ := fun z =>
    z c * ((chrisG0 (tau3 z) / radSq3 z) * (if a = b then (1 : ℝ) else 0) +
           (chrisG1 (tau3 z) / (radSq3 z) ^ 2) * (z a * z b))
  have hev : (fun z => christoffel3 gRaw z c a b) =ᶠ[𝓝 y] F :=
    Filter.eventuallyEq_of_mem (isOpen_radSq3_pos.mem_nhds hq)
      fun z hz => christoffel3_gRaw hz c a b
  rw [pderiv3_eq_of_eventuallyEq hev p]
  have hd_g0 := differentiableAt_comp_tau3_div_q hq (hasDerivAt_chrisG0 (tau3 y))
  have hd_g1 := differentiableAt_comp_tau3_div_q2 hq
    (hasDerivAt_of_contDiff_top contDiff_chrisG1 (tau3 y))
  have hd_ab : DifferentiableAt ℝ (fun z : Vec3 => z a * z b) y :=
    (hasFDerivAt_coord3 a y).differentiableAt.fun_mul (hasFDerivAt_coord3 b y).differentiableAt
  have hd_zc : DifferentiableAt ℝ (fun z : Vec3 => z c) y :=
    (hasFDerivAt_coord3 c y).differentiableAt
  have hd_inner : DifferentiableAt ℝ
      (fun z => (chrisG0 (tau3 z) / radSq3 z) * (if a = b then (1 : ℝ) else 0) +
        (chrisG1 (tau3 z) / (radSq3 z) ^ 2) * (z a * z b)) y :=
    (hd_g0.fun_mul (differentiableAt_const _)).fun_add (hd_g1.fun_mul hd_ab)
  dsimp only [F]
  rw [pderiv3_mul hd_zc hd_inner,
      pderiv3_coord p c y,
      pderiv3_add (hd_g0.fun_mul (differentiableAt_const _)) (hd_g1.fun_mul hd_ab),
      pderiv3_mul hd_g0 (differentiableAt_const _),
      pderiv3_const,
      pderiv3_mul hd_g1 hd_ab,
      pderiv3_comp_tau3_div_q p hq (hasDerivAt_chrisG0 (tau3 y)),
      pderiv3_comp_tau3_div_q2 p hq (hasDerivAt_of_contDiff_top contDiff_chrisG1 (tau3 y)),
      pderiv3_coord_prod p a b y]
  ring

private lemma scalarCurvature3_gRaw {y : Vec3} (hq : 0 < radSq3 y) :
    scalarCurvature3 gRaw y =
      -(1 / 2 : ℝ) * (P.s1 (tau3 y)) ^ 2 * P.pi (tau3 y) *
        ((2 * P.sigma (tau3 y) - 3 + 6 * seedInvSqrtW (tau3 y) * P.tFn (tau3 y)) *
          P.pi (tau3 y) - 4 * (P.tFn (tau3 y)) ^ 2) := by
  have habs : scalarCurvature3 gRaw y =
      (2 * chrisG0 (tau3 y) * (P.w (tau3 y) + chrisG0 (tau3 y)) +
       2 * chrisG1 (tau3 y) * (P.w (tau3 y) - 1 + chrisG0 (tau3 y)) +
       2 * (-deriv P.w (tau3 y))) / radSq3 y := by
    unfold scalarCurvature3 ricci3
    rw [inv_gRaw hq]
    simp_rw [pderiv3_christoffel3_gRaw _ _ _ _ hq, christoffel3_gRaw hq]
    simp only [gInvRaw, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    field_simp [ne_of_gt hq]
    rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]
    ring
  have hlin : 2 * chrisG0 (tau3 y) * (P.w (tau3 y) + chrisG0 (tau3 y)) +
      2 * chrisG1 (tau3 y) * (P.w (tau3 y) - 1 + chrisG0 (tau3 y)) +
      2 * (-deriv P.w (tau3 y)) =
      2 * (1 - P.w (tau3 y) - deriv P.w (tau3 y)) := by
    unfold chrisG0; ring
  rw [habs, hlin, (P.hasDerivAt_w (tau3 y)).deriv]
  have hqS1 : P.qS1Sq (tau3 y) = radSq3 y * (P.s1 (tau3 y)) ^ 2 := by
    rw [← P.qS1Sq_eq_mul_s1_sq (tau3 y), radSq3_eq_exp_tau3 hq]
  rw [hqS1]
  unfold seedInvSqrtW
  field_simp [ne_of_gt hq]
  ring

private def seedC0 (t : ℝ) : ℝ :=
  (P.w t + 2) * seedK0 t + P.w t * seedK2_num t + seedK4_num t

private def seedC1 (t : ℝ) : ℝ :=
  (P.w t + 2) * seedK1_num t + P.w t * seedK3_num t +
    (P.w t - 1) * seedK4_num t + 2 * P.w t * seedK5_num t

private lemma contDiff_seedC0 : ContDiff ℝ (⊤ : ℕ∞) seedC0 :=
  (((P.contDiff_w.add contDiff_const).mul contDiff_seedK0).add
    (P.contDiff_w.mul contDiff_seedK2_num)).add contDiff_seedK4_num

private lemma contDiff_seedC1 : ContDiff ℝ (⊤ : ℕ∞) seedC1 :=
  ((((P.contDiff_w.add contDiff_const).mul contDiff_seedK1_num).add
    (P.contDiff_w.mul contDiff_seedK3_num)).add
    ((P.contDiff_w.sub contDiff_const).mul contDiff_seedK4_num)).add
    ((contDiff_const.mul P.contDiff_w).mul contDiff_seedK5_num)

private def gInvQ (y : Vec3) (a b : Fin 3) : ℝ :=
  (if a = b then radSq3 y else 0) + (P.w (tau3 y) - 1) * (y a * y b)

private lemma mul_radSq3_gInvRaw {y : Vec3} (hq : 0 < radSq3 y) (a b : Fin 3) :
    radSq3 y * gInvRaw y a b = gInvQ y a b := by
  unfold gInvRaw gInvQ
  simp only [Matrix.of_apply]
  split_ifs <;> field_simp [ne_of_gt hq]
  ring

private def kQ2 (y : Vec3) (b idx : Fin 3) : ℝ :=
  seedK0 (tau3 y) * (radSq3 y) ^ 2 * (if b = idx then (1 : ℝ) else 0) +
  seedK1_num (tau3 y) * radSq3 y * ((y 2) ^ 2 * (if b = idx then (1 : ℝ) else 0)) +
  seedK2_num (tau3 y) * radSq3 y * (y b * y idx) +
  seedK3_num (tau3 y) * ((y 2) ^ 2 * (y b * y idx)) +
  seedK4_num (tau3 y) * (radSq3 y) ^ 2 * (if b = 2 ∧ idx = 2 then (1 : ℝ) else 0) +
  seedK5_num (tau3 y) * radSq3 y *
    (y 2 * (y b * (if idx = 2 then (1 : ℝ) else 0) + y idx * (if b = 2 then (1 : ℝ) else 0)))

private lemma mul_radSq3_sq_kRaw {y : Vec3} (hq : 0 < radSq3 y) (b idx : Fin 3) :
    (radSq3 y) ^ 2 * kRaw y b idx = kQ2 y b idx := by
  unfold kRaw kQ2
  simp only [Matrix.of_apply]
  field_simp [ne_of_gt hq]

private lemma covTrace3_gRaw_kRaw {y : Vec3} (hq : 0 < radSq3 y) :
    covTrace3 gRaw kRaw y =
      seedC0 (tau3 y) + (seedC1 (tau3 y) / radSq3 y) * (y 2) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hq))
  have hlhs : (radSq3 y) ^ 3 * covTrace3 gRaw kRaw y =
      ∑ i : Fin 3, ∑ j : Fin 3, gInvQ y i j * kQ2 y i j := by
    unfold covTrace3
    rw [inv_gRaw hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (radSq3 y) ^ 3 * (gInvRaw y i j * kRaw y i j) =
      (radSq3 y * gInvRaw y i j) * ((radSq3 y) ^ 2 * kRaw y i j) by ring,
      mul_radSq3_gInvRaw hq i j, mul_radSq3_sq_kRaw hq i j]
  have hrhs : (radSq3 y) ^ 3 * (seedC0 (tau3 y) + (seedC1 (tau3 y) / radSq3 y) * (y 2) ^ 2) =
      seedC0 (tau3 y) * (radSq3 y) ^ 3 + seedC1 (tau3 y) * (radSq3 y) ^ 2 * (y 2) ^ 2 := by
    field_simp [ne_of_gt hq]
  rw [hlhs, hrhs]
  simp only [gInvQ, kQ2, ite_and, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  unfold seedC0 seedC1
  rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]
  ring

private def seedN0 (t : ℝ) : ℝ :=
  (seedK0 t) ^ 2 * (P.w t) ^ 2 + 2 * (seedK0 t) ^ 2 +
    2 * seedK0 t * seedK2_num t * (P.w t) ^ 2 + 2 * seedK0 t * seedK4_num t +
    (seedK2_num t) ^ 2 * (P.w t) ^ 2 + (seedK4_num t) ^ 2

private def seedN1 (t : ℝ) : ℝ :=
  2 * seedK0 t * seedK1_num t * (P.w t) ^ 2 + 4 * seedK0 t * seedK1_num t +
    2 * seedK0 t * seedK3_num t * (P.w t) ^ 2 +
    2 * seedK0 t * seedK4_num t * (P.w t) ^ 2 - 2 * seedK0 t * seedK4_num t +
    4 * seedK0 t * seedK5_num t * (P.w t) ^ 2 +
    2 * seedK1_num t * seedK2_num t * (P.w t) ^ 2 + 2 * seedK1_num t * seedK4_num t +
    2 * seedK2_num t * seedK3_num t * (P.w t) ^ 2 +
    2 * seedK2_num t * seedK4_num t * (P.w t) ^ 2 +
    4 * seedK2_num t * seedK5_num t * (P.w t) ^ 2 +
    2 * (seedK4_num t) ^ 2 * P.w t - 2 * (seedK4_num t) ^ 2 +
    4 * seedK4_num t * seedK5_num t * P.w t + 2 * (seedK5_num t) ^ 2 * P.w t

private def seedN2 (t : ℝ) : ℝ :=
  (seedK1_num t) ^ 2 * (P.w t) ^ 2 + 2 * (seedK1_num t) ^ 2 +
    2 * seedK1_num t * seedK3_num t * (P.w t) ^ 2 +
    2 * seedK1_num t * seedK4_num t * (P.w t) ^ 2 - 2 * seedK1_num t * seedK4_num t +
    4 * seedK1_num t * seedK5_num t * (P.w t) ^ 2 +
    (seedK3_num t) ^ 2 * (P.w t) ^ 2 +
    2 * seedK3_num t * seedK4_num t * (P.w t) ^ 2 +
    4 * seedK3_num t * seedK5_num t * (P.w t) ^ 2 +
    (seedK4_num t) ^ 2 * (P.w t) ^ 2 - 2 * (seedK4_num t) ^ 2 * P.w t + (seedK4_num t) ^ 2 +
    4 * seedK4_num t * seedK5_num t * (P.w t) ^ 2 - 4 * seedK4_num t * seedK5_num t * P.w t +
    4 * (seedK5_num t) ^ 2 * (P.w t) ^ 2 - 2 * (seedK5_num t) ^ 2 * P.w t

private def gkQ3 (y : Vec3) (a j : Fin 3) : ℝ :=
  ∑ i : Fin 3, gInvQ y i a * kQ2 y i j

private lemma isSymm_gInvRaw (y : Vec3) (j b : Fin 3) :
    gInvRaw y j b = gInvRaw y b j := by
  simp only [gInvRaw, Matrix.of_apply]
  by_cases h : j = b
  · subst h; rfl
  · have h' : b ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]; ring

private lemma covNormSq3_gRaw_kRaw {y : Vec3} (hq : 0 < radSq3 y) :
    covNormSq3 gRaw kRaw y =
      seedN0 (tau3 y) + seedN1 (tau3 y) * ((y 2) ^ 2 / radSq3 y) +
        seedN2 (tau3 y) * ((y 2) ^ 2 / radSq3 y) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 6 (ne_of_gt hq))
  have hlhs : (radSq3 y) ^ 6 * covNormSq3 gRaw kRaw y =
      ∑ j : Fin 3, ∑ a : Fin 3, gkQ3 y a j * gkQ3 y j a := by
    unfold covNormSq3
    rw [inv_gRaw hq]
    have hfact :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          gInvRaw y i a * gInvRaw y j b * kRaw y i j * kRaw y a b) =
        ∑ j : Fin 3, ∑ a : Fin 3,
          (∑ i : Fin 3, gInvRaw y i a * kRaw y i j) *
            (∑ b : Fin 3, gInvRaw y b j * kRaw y b a) := by
      have hk_sym : ∀ a b : Fin 3, kRaw y a b = kRaw y b a :=
        fun a b => congr_fun (congr_fun (isSymm_kRaw y).symm a) b
      simp only [Fin.sum_univ_three]
      rw [isSymm_gInvRaw y 1 0, isSymm_gInvRaw y 2 0, isSymm_gInvRaw y 2 1,
          hk_sym 1 0, hk_sym 2 0, hk_sym 2 1]
      ring
    rw [hfact, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hgk : ∀ p r : Fin 3,
        (radSq3 y) ^ 3 * (∑ i : Fin 3, gInvRaw y i p * kRaw y i r) = gkQ3 y p r := by
      intro p r
      unfold gkQ3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (radSq3 y) ^ 3 * (gInvRaw y i p * kRaw y i r) =
        (radSq3 y * gInvRaw y i p) * ((radSq3 y) ^ 2 * kRaw y i r) by ring,
        mul_radSq3_gInvRaw hq i p, mul_radSq3_sq_kRaw hq i r]
    rw [show (radSq3 y) ^ 6 *
        ((∑ i : Fin 3, gInvRaw y i a * kRaw y i j) *
          (∑ b : Fin 3, gInvRaw y b j * kRaw y b a)) =
      ((radSq3 y) ^ 3 * ∑ i : Fin 3, gInvRaw y i a * kRaw y i j) *
        ((radSq3 y) ^ 3 * ∑ b : Fin 3, gInvRaw y b j * kRaw y b a) by ring,
      hgk a j, hgk j a]
  have hrhs :
      (radSq3 y) ^ 6 *
        (seedN0 (tau3 y) + seedN1 (tau3 y) * ((y 2) ^ 2 / radSq3 y) +
          seedN2 (tau3 y) * ((y 2) ^ 2 / radSq3 y) ^ 2) =
      seedN0 (tau3 y) * (radSq3 y) ^ 6 +
        seedN1 (tau3 y) * (radSq3 y) ^ 5 * (y 2) ^ 2 +
        seedN2 (tau3 y) * (radSq3 y) ^ 4 * (y 2) ^ 4 := by
    field_simp [ne_of_gt hq]
  rw [hlhs, hrhs]
  simp only [gkQ3, gInvQ, kQ2, ite_and, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  unfold seedN0 seedN1 seedN2
  rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]
  ring

private lemma seedW_mul_seedK2 (t : ℝ) :
    P.w t * seedK2_num t = seedA0 t - P.w t * seedK0 t := by
  unfold seedK2_num seedK0
  calc P.w t * (seedU t * seedA0 t - seedE0 t)
      = (P.w t * seedU t) * seedA0 t - P.w t * seedE0 t := by ring
    _ = seedA0 t - P.w t * seedE0 t := by rw [seedW_mul_seedU t, one_mul]

private lemma seedW_mul_seedK3 (t : ℝ) :
    P.w t * seedK3_num t =
      seedA2 t + P.w t * (2 * seedBfn t - seedS2 t - seedK1_num t) := by
  unfold seedK3_num seedK1_num
  calc P.w t * (seedU t * seedA2 t + 2 * seedBfn t - seedS2 t - seedE2 t)
      = (P.w t * seedU t) * seedA2 t +
          P.w t * (2 * seedBfn t - seedS2 t - seedE2 t) := by ring
    _ = seedA2 t + P.w t * (2 * seedBfn t - seedS2 t - seedE2 t) := by
          rw [seedW_mul_seedU t, one_mul]

private lemma hamiltonian_1d_coeffs (t : ℝ) :
    (seedC0 t) ^ 2 - seedN0 t =
      (1 / 2 : ℝ) * (P.s1 t) ^ 2 * P.pi t *
        ((2 * P.sigma t - 3 + 6 * seedInvSqrtW t * P.tFn t) * P.pi t -
          4 * (P.tFn t) ^ 2) ∧
    2 * seedC0 t * seedC1 t - seedN1 t = 0 ∧
    (seedC1 t) ^ 2 - seedN2 t = 0 := by
  have hk2 := seedW_mul_seedK2 t
  have hk3 := seedW_mul_seedK3 t
  have hrho2 : (P.rho t) ^ 2 =
      (P.tFn t) ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - P.sigma t - 3 * seedInvSqrtW t * P.tFn t) := by
    rw [P.rho_sq t]; unfold seedDiscRRaw seedInvSqrtW; rfl
  have hs2 := seedW_mul_seedInvSqrtW_sq t
  have hc0 : seedC0 t = (P.w t + 2) * seedK0 t + (P.w t * seedK2_num t) + seedK4_num t := by
    unfold seedC0; ring
  have hc1 : seedC1 t = (P.w t + 2) * seedK1_num t + (P.w t * seedK3_num t) +
      (P.w t - 1) * seedK4_num t + 2 * P.w t * seedK5_num t := by
    unfold seedC1; ring
  have hn0 : seedN0 t = (seedK0 t * P.w t + (P.w t * seedK2_num t)) ^ 2 +
      2 * (seedK0 t) ^ 2 + 2 * seedK0 t * seedK4_num t + (seedK4_num t) ^ 2 := by
    unfold seedN0; ring
  have hn1 : seedN1 t =
      2 * (seedK0 t * P.w t + (P.w t * seedK2_num t)) *
        (seedK1_num t * P.w t + (P.w t * seedK3_num t) +
          seedK4_num t * P.w t + 2 * seedK5_num t * P.w t) +
      4 * seedK0 t * seedK1_num t - 2 * seedK0 t * seedK4_num t +
      2 * seedK1_num t * seedK4_num t +
      2 * (seedK4_num t) ^ 2 * (P.w t - 1) +
      4 * seedK4_num t * seedK5_num t * P.w t + 2 * (seedK5_num t) ^ 2 * P.w t := by
    unfold seedN1; ring
  have hn2 : seedN2 t =
      (seedK1_num t * P.w t + (P.w t * seedK3_num t) +
        seedK4_num t * P.w t + 2 * seedK5_num t * P.w t) ^ 2 +
      2 * (seedK1_num t) ^ 2 - 2 * seedK1_num t * seedK4_num t -
      2 * (seedK4_num t) ^ 2 * P.w t + (seedK4_num t) ^ 2 -
      4 * seedK4_num t * seedK5_num t * P.w t - 2 * (seedK5_num t) ^ 2 * P.w t := by
    unfold seedN2; ring
  rw [hc0, hc1, hn0, hn1, hn2, hk2, hk3]
  unfold seedK0 seedK1_num seedK4_num seedK5_num seedA0 seedA2 seedE0 seedE2
    seedPt seedS1t seedP seedBfn seedS2 seedX
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-2 * (P.s1 t) ^ 2) * hrho2
  · linear_combination (4 * (P.s1 t) ^ 2) * hrho2 -
      (2 * (P.s1 t) ^ 2 * (P.tFn t) ^ 2) * hs2
  · linear_combination (-2 * (P.s1 t) ^ 2) * hrho2 +
      (2 * (P.s1 t) ^ 2 * (P.tFn t) ^ 2) * hs2

private lemma hamiltonian_gRaw_kRaw {y : Vec3} (hq : 0 < radSq3 y) :
    scalarCurvature3 gRaw y + (covTrace3 gRaw kRaw y) ^ 2 - covNormSq3 gRaw kRaw y = 0 := by
  obtain ⟨h0, h1, h2⟩ := hamiltonian_1d_coeffs (tau3 y)
  rw [scalarCurvature3_gRaw hq, covTrace3_gRaw_kRaw hq, covNormSq3_gRaw_kRaw hq]
  set u2 : ℝ := (y 2) ^ 2 / radSq3 y
  have htr : seedC0 (tau3 y) + seedC1 (tau3 y) / radSq3 y * (y 2) ^ 2 =
      seedC0 (tau3 y) + seedC1 (tau3 y) * u2 := by dsimp only [u2]; ring
  rw [htr]
  linear_combination h0 + u2 * h1 + u2 ^ 2 * h2

private lemma pderiv3_kRaw_entry (a b idx : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 a (fun z => kRaw z b idx) y =
      (deriv seedK0 (tau3 y) * y a / radSq3 y) * (if b = idx then (1 : ℝ) else 0) +
      (((deriv seedK1_num (tau3 y) - 2 * seedK1_num (tau3 y)) * y a / (radSq3 y) ^ 2) *
        ((y 2) ^ 2 * (if b = idx then (1 : ℝ) else 0)) +
       (seedK1_num (tau3 y) / radSq3 y) *
        (2 * y 2 * (if (2 : Fin 3) = a then 1 else 0) * (if b = idx then (1 : ℝ) else 0))) +
      (((deriv seedK2_num (tau3 y) - 2 * seedK2_num (tau3 y)) * y a / (radSq3 y) ^ 2) *
        (y b * y idx) +
       (seedK2_num (tau3 y) / radSq3 y) *
        ((if b = a then 1 else 0) * y idx + y b * (if idx = a then 1 else 0))) +
      (((deriv seedK3_num (tau3 y) - 4 * seedK3_num (tau3 y)) * y a / (radSq3 y) ^ 3) *
        ((y 2) ^ 2 * (y b * y idx)) +
       (seedK3_num (tau3 y) / (radSq3 y) ^ 2) *
        (2 * y 2 * (if (2 : Fin 3) = a then 1 else 0) * (y b * y idx) +
         (y 2) ^ 2 * ((if b = a then 1 else 0) * y idx + y b * (if idx = a then 1 else 0)))) +
      (deriv seedK4_num (tau3 y) * y a / radSq3 y) *
        (if b = 2 ∧ idx = 2 then (1 : ℝ) else 0) +
      (((deriv seedK5_num (tau3 y) - 2 * seedK5_num (tau3 y)) * y a / (radSq3 y) ^ 2) *
        (y 2 * (y b * (if idx = 2 then (1 : ℝ) else 0) +
                y idx * (if b = 2 then (1 : ℝ) else 0))) +
       (seedK5_num (tau3 y) / radSq3 y) *
        ((if (2 : Fin 3) = a then 1 else 0) *
          (y b * (if idx = 2 then (1 : ℝ) else 0) + y idx * (if b = 2 then (1 : ℝ) else 0)) +
         y 2 * ((if b = a then 1 else 0) * (if idx = 2 then (1 : ℝ) else 0) +
                (if idx = a then 1 else 0) * (if b = 2 then (1 : ℝ) else 0)))) := by
  have hd0 := differentiableAt_comp_tau3 hq (hasDerivAt_of_contDiff_top contDiff_seedK0 (tau3 y))
  have hd1 := differentiableAt_comp_tau3_div_q hq
    (hasDerivAt_of_contDiff_top contDiff_seedK1_num (tau3 y))
  have hd2 := differentiableAt_comp_tau3_div_q hq
    (hasDerivAt_of_contDiff_top contDiff_seedK2_num (tau3 y))
  have hd3 := differentiableAt_comp_tau3_div_q2 hq
    (hasDerivAt_of_contDiff_top contDiff_seedK3_num (tau3 y))
  have hd4 := differentiableAt_comp_tau3 hq
    (hasDerivAt_of_contDiff_top contDiff_seedK4_num (tau3 y))
  have hd5 := differentiableAt_comp_tau3_div_q hq
    (hasDerivAt_of_contDiff_top contDiff_seedK5_num (tau3 y))
  have hc2 : DifferentiableAt ℝ (fun z : Vec3 => z 2) y :=
    (hasFDerivAt_coord3 2 y).differentiableAt
  have hcb : DifferentiableAt ℝ (fun z : Vec3 => z b) y :=
    (hasFDerivAt_coord3 b y).differentiableAt
  have hci : DifferentiableAt ℝ (fun z : Vec3 => z idx) y :=
    (hasFDerivAt_coord3 idx y).differentiableAt
  have hfn : (fun z => kRaw z b idx) = fun z =>
      seedK0 (tau3 z) * (if b = idx then (1 : ℝ) else 0) +
      (seedK1_num (tau3 z) / radSq3 z) * ((z 2 * z 2) * (if b = idx then (1 : ℝ) else 0)) +
      (seedK2_num (tau3 z) / radSq3 z) * (z b * z idx) +
      (seedK3_num (tau3 z) / (radSq3 z) ^ 2) * ((z 2 * z 2) * (z b * z idx)) +
      seedK4_num (tau3 z) * (if b = 2 ∧ idx = 2 then (1 : ℝ) else 0) +
      (seedK5_num (tau3 z) / radSq3 z) *
        (z 2 * (z b * (if idx = 2 then (1 : ℝ) else 0) +
                z idx * (if b = 2 then (1 : ℝ) else 0))) := by
    ext z; simp only [kRaw, Matrix.of_apply, sq]
  have ht0 : DifferentiableAt ℝ
      (fun z => seedK0 (tau3 z) * (if b = idx then (1 : ℝ) else 0)) y :=
    hd0.fun_mul (differentiableAt_const _)
  have ht1 : DifferentiableAt ℝ
      (fun z => (seedK1_num (tau3 z) / radSq3 z) *
        ((z 2 * z 2) * (if b = idx then (1 : ℝ) else 0))) y :=
    hd1.fun_mul ((hc2.fun_mul hc2).fun_mul (differentiableAt_const _))
  have ht2 : DifferentiableAt ℝ
      (fun z => (seedK2_num (tau3 z) / radSq3 z) * (z b * z idx)) y :=
    hd2.fun_mul (hcb.fun_mul hci)
  have ht3 : DifferentiableAt ℝ
      (fun z => (seedK3_num (tau3 z) / (radSq3 z) ^ 2) * ((z 2 * z 2) * (z b * z idx))) y :=
    hd3.fun_mul ((hc2.fun_mul hc2).fun_mul (hcb.fun_mul hci))
  have ht4 : DifferentiableAt ℝ
      (fun z => seedK4_num (tau3 z) * (if b = 2 ∧ idx = 2 then (1 : ℝ) else 0)) y :=
    hd4.fun_mul (differentiableAt_const _)
  have hlin5 : DifferentiableAt ℝ
      (fun z : Vec3 => z b * (if idx = 2 then (1 : ℝ) else 0) +
        z idx * (if b = 2 then (1 : ℝ) else 0)) y :=
    (hcb.fun_mul (differentiableAt_const _)).fun_add (hci.fun_mul (differentiableAt_const _))
  have ht5 : DifferentiableAt ℝ
      (fun z => (seedK5_num (tau3 z) / radSq3 z) *
        (z 2 * (z b * (if idx = 2 then (1 : ℝ) else 0) +
                z idx * (if b = 2 then (1 : ℝ) else 0)))) y :=
    hd5.fun_mul (hc2.fun_mul hlin5)
  rw [hfn,
      pderiv3_add (((((ht0.fun_add ht1).fun_add ht2).fun_add ht3).fun_add ht4)) ht5,
      pderiv3_add ((((ht0.fun_add ht1).fun_add ht2).fun_add ht3)) ht4,
      pderiv3_add (((ht0.fun_add ht1).fun_add ht2)) ht3,
      pderiv3_add ((ht0.fun_add ht1)) ht2,
      pderiv3_add ht0 ht1,
      pderiv3_mul hd0 (differentiableAt_const _),
      pderiv3_mul hd1 ((hc2.fun_mul hc2).fun_mul (differentiableAt_const _)),
      pderiv3_mul (hc2.fun_mul hc2) (differentiableAt_const _),
      pderiv3_mul hd2 (hcb.fun_mul hci),
      pderiv3_mul hd3 ((hc2.fun_mul hc2).fun_mul (hcb.fun_mul hci)),
      pderiv3_mul (hc2.fun_mul hc2) (hcb.fun_mul hci),
      pderiv3_mul hd4 (differentiableAt_const _),
      pderiv3_mul hd5 (hc2.fun_mul hlin5),
      pderiv3_mul hc2 hlin5,
      pderiv3_add (hcb.fun_mul (differentiableAt_const _)) (hci.fun_mul (differentiableAt_const _)),
      pderiv3_mul hcb (differentiableAt_const _),
      pderiv3_mul hci (differentiableAt_const _),
      pderiv3_comp_tau3 a hq (hasDerivAt_of_contDiff_top contDiff_seedK0 (tau3 y)),
      pderiv3_comp_tau3_div_q a hq (hasDerivAt_of_contDiff_top contDiff_seedK1_num (tau3 y)),
      pderiv3_comp_tau3_div_q a hq (hasDerivAt_of_contDiff_top contDiff_seedK2_num (tau3 y)),
      pderiv3_comp_tau3_div_q2 a hq (hasDerivAt_of_contDiff_top contDiff_seedK3_num (tau3 y)),
      pderiv3_comp_tau3 a hq (hasDerivAt_of_contDiff_top contDiff_seedK4_num (tau3 y)),
      pderiv3_comp_tau3_div_q a hq (hasDerivAt_of_contDiff_top contDiff_seedK5_num (tau3 y)),
      pderiv3_coord_prod a 2 2 y, pderiv3_coord_prod a b idx y,
      pderiv3_coord a 2 y, pderiv3_coord a b y, pderiv3_coord a idx y]
  simp only [pderiv3_const]
  ring

private lemma pderiv3_covTrace3_gRaw_kRaw (idx : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    pderiv3 idx (covTrace3 gRaw kRaw) y =
      deriv seedC0 (tau3 y) * y idx / radSq3 y +
      ((deriv seedC1 (tau3 y) - 2 * seedC1 (tau3 y)) * y idx / (radSq3 y) ^ 2) * (y 2) ^ 2 +
      (seedC1 (tau3 y) / radSq3 y) * (2 * y 2 * (if (2 : Fin 3) = idx then 1 else 0)) := by
  let F : Vec3 → ℝ := fun z => seedC0 (tau3 z) + (seedC1 (tau3 z) / radSq3 z) * (z 2 * z 2)
  have hev : covTrace3 gRaw kRaw =ᶠ[𝓝 y] F :=
    Filter.eventuallyEq_of_mem (isOpen_radSq3_pos.mem_nhds hq) fun z hz => by
      rw [covTrace3_gRaw_kRaw hz]; dsimp only [F]; ring
  rw [pderiv3_eq_of_eventuallyEq hev idx]
  have hd0 := differentiableAt_comp_tau3 hq (hasDerivAt_of_contDiff_top contDiff_seedC0 (tau3 y))
  have hd1 := differentiableAt_comp_tau3_div_q hq
    (hasDerivAt_of_contDiff_top contDiff_seedC1 (tau3 y))
  have hc2 : DifferentiableAt ℝ (fun z : Vec3 => z 2) y :=
    (hasFDerivAt_coord3 2 y).differentiableAt
  dsimp only [F]
  rw [pderiv3_add hd0 (hd1.fun_mul (hc2.fun_mul hc2)),
      pderiv3_mul hd1 (hc2.fun_mul hc2),
      pderiv3_comp_tau3 idx hq (hasDerivAt_of_contDiff_top contDiff_seedC0 (tau3 y)),
      pderiv3_comp_tau3_div_q idx hq (hasDerivAt_of_contDiff_top contDiff_seedC1 (tau3 y)),
      pderiv3_coord_prod idx 2 2 y]
  ring

private def seedMRad0 (t : ℝ) : ℝ :=
  -deriv seedC0 t -
    2 * seedK0 t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t) +
    deriv seedK0 t * P.w t -
    2 * seedK2_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t - 1) +
    deriv seedK2_num t * P.w t + seedK5_num t

private def seedMRad2 (t : ℝ) : ℝ :=
  2 * seedC1 t - deriv seedC1 t -
    2 * seedK1_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t + 1) +
    deriv seedK1_num t * P.w t -
    2 * seedK3_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t - 1) +
    deriv seedK3_num t * P.w t -
    seedK4_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t - chrisG0 t) -
    seedK5_num t * (3 * P.w t * chrisG0 t + 3 * P.w t * chrisG1 t + chrisG0 t + 2) +
    deriv seedK5_num t * P.w t

private def seedMz (t : ℝ) : ℝ :=
  -deriv seedC0 t - 2 * seedC1 t -
    2 * seedK0 t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t) +
    deriv seedK0 t * P.w t + 2 * seedK1_num t -
    2 * seedK2_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + chrisG0 t - 1) +
    deriv seedK2_num t * P.w t -
    seedK4_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + 3 * chrisG0 t) +
    deriv seedK4_num t * P.w t -
    seedK5_num t * (P.w t * chrisG0 t + P.w t * chrisG1 t + 3 * chrisG0 t - 4) +
    deriv seedK5_num t * P.w t

private def dkQ3 (y : Vec3) (a b idx : Fin 3) : ℝ :=
  (deriv seedK0 (tau3 y) * y a * (radSq3 y) ^ 2) * (if b = idx then (1 : ℝ) else 0) +
  (((deriv seedK1_num (tau3 y) - 2 * seedK1_num (tau3 y)) * y a * radSq3 y) *
    ((y 2) ^ 2 * (if b = idx then (1 : ℝ) else 0)) +
   (seedK1_num (tau3 y) * (radSq3 y) ^ 2) *
    (2 * y 2 * (if (2 : Fin 3) = a then 1 else 0) * (if b = idx then (1 : ℝ) else 0))) +
  (((deriv seedK2_num (tau3 y) - 2 * seedK2_num (tau3 y)) * y a * radSq3 y) * (y b * y idx) +
   (seedK2_num (tau3 y) * (radSq3 y) ^ 2) *
    ((if b = a then 1 else 0) * y idx + y b * (if idx = a then 1 else 0))) +
  (((deriv seedK3_num (tau3 y) - 4 * seedK3_num (tau3 y)) * y a) * ((y 2) ^ 2 * (y b * y idx)) +
   (seedK3_num (tau3 y) * radSq3 y) *
    (2 * y 2 * (if (2 : Fin 3) = a then 1 else 0) * (y b * y idx) +
     (y 2) ^ 2 * ((if b = a then 1 else 0) * y idx + y b * (if idx = a then 1 else 0)))) +
  (deriv seedK4_num (tau3 y) * y a * (radSq3 y) ^ 2) *
    (if b = 2 ∧ idx = 2 then (1 : ℝ) else 0) +
  (((deriv seedK5_num (tau3 y) - 2 * seedK5_num (tau3 y)) * y a * radSq3 y) *
    (y 2 * (y b * (if idx = 2 then (1 : ℝ) else 0) + y idx * (if b = 2 then (1 : ℝ) else 0))) +
   (seedK5_num (tau3 y) * (radSq3 y) ^ 2) *
    ((if (2 : Fin 3) = a then 1 else 0) *
      (y b * (if idx = 2 then (1 : ℝ) else 0) + y idx * (if b = 2 then (1 : ℝ) else 0)) +
     y 2 * ((if b = a then 1 else 0) * (if idx = 2 then (1 : ℝ) else 0) +
            (if idx = a then 1 else 0) * (if b = 2 then (1 : ℝ) else 0))))

private lemma mul_radSq3_cube_pderiv3_kRaw {y : Vec3} (hq : 0 < radSq3 y) (a b idx : Fin 3) :
    (radSq3 y) ^ 3 * pderiv3 a (fun z => kRaw z b idx) y = dkQ3 y a b idx := by
  rw [pderiv3_kRaw_entry a b idx hq]
  unfold dkQ3
  field_simp [ne_of_gt hq]

private lemma sum_gInvRaw_christoffel3_trace {y : Vec3} (hq : 0 < radSq3 y) (c : Fin 3) :
    radSq3 y * (∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a b) =
      ((P.w (tau3 y) + 2) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) * y c := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hq))
  calc (radSq3 y) ^ 2 *
        (radSq3 y * ∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a b)
      = ∑ a : Fin 3, ∑ b : Fin 3,
          gInvQ y a b *
            (y c * (chrisG0 (tau3 y) * radSq3 y * (if a = b then (1 : ℝ) else 0) +
                    chrisG1 (tau3 y) * (y a * y b))) := by
        rw [← mul_assoc, show (radSq3 y) ^ 2 * radSq3 y = (radSq3 y) ^ 3 by ring, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show (radSq3 y) ^ 3 * (gInvRaw y a b * christoffel3 gRaw y c a b) =
          (radSq3 y * gInvRaw y a b) * ((radSq3 y) ^ 2 * christoffel3 gRaw y c a b) by ring,
          mul_radSq3_gInvRaw hq a b, christoffel3_gRaw hq c a b]
        congr 1
        field_simp [ne_of_gt hq]
    _ = (radSq3 y) ^ 2 *
          (((P.w (tau3 y) + 2) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) * y c) := by
        simp only [gInvQ, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]
        ring

private lemma sum_gInvRaw_christoffel3_mix {y : Vec3} (hq : 0 < radSq3 y) (c b idx : Fin 3) :
    (radSq3 y) ^ 2 * (∑ a : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a idx) =
      y c * (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
             ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
              (y b * y idx)) := by
  apply mul_left_cancel₀ (ne_of_gt hq)
  calc radSq3 y * ((radSq3 y) ^ 2 * ∑ a : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a idx)
      = ∑ a : Fin 3,
          gInvQ y a b *
            (y c * (chrisG0 (tau3 y) * radSq3 y * (if a = idx then (1 : ℝ) else 0) +
                    chrisG1 (tau3 y) * (y a * y idx))) := by
        rw [← mul_assoc, show radSq3 y * (radSq3 y) ^ 2 = (radSq3 y) ^ 3 by ring, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (radSq3 y) ^ 3 * (gInvRaw y a b * christoffel3 gRaw y c a idx) =
          (radSq3 y * gInvRaw y a b) * ((radSq3 y) ^ 2 * christoffel3 gRaw y c a idx) by ring,
          mul_radSq3_gInvRaw hq a b, christoffel3_gRaw hq c a idx]
        congr 1
        field_simp [ne_of_gt hq]
    _ = radSq3 y *
          (y c * (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
             ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
              (y b * y idx))) := by
        revert b idx
        refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
          (simp only [gInvQ, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte];
           rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma sum_y_kQ2 (y : Vec3) (idx : Fin 3) :
    (∑ c : Fin 3, y c * kQ2 y c idx) =
      y idx * radSq3 y *
        ((seedK0 (tau3 y) + seedK2_num (tau3 y) +
            if idx = 2 then seedK4_num (tau3 y) + seedK5_num (tau3 y) else 0) * radSq3 y +
         (seedK1_num (tau3 y) + seedK3_num (tau3 y) + seedK5_num (tau3 y)) * (y 2) ^ 2) := by
  revert idx
  refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [kQ2, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      and_false, false_and, and_self, mul_zero, mul_one, add_zero, zero_add];
     rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma isSymm_kQ2 (y : Vec3) (b c : Fin 3) : kQ2 y b c = kQ2 y c b := by
  revert b c
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    simp only [kQ2, Fin.isValue, Fin.reduceEq, ↓reduceIte, and_false, false_and, and_self] <;> ring

private lemma sum_mix_kQ2 (y : Vec3) (idx : Fin 3) :
    (∑ b : Fin 3, ∑ c : Fin 3,
      (y c * (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
         ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
          (y b * y idx))) * kQ2 y b c) =
    y idx * (radSq3 y) ^ 2 *
      (((seedK0 (tau3 y) + seedK2_num (tau3 y)) *
          (P.w (tau3 y) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) +
         if idx = 2 then (seedK4_num (tau3 y) + seedK5_num (tau3 y)) * chrisG0 (tau3 y) else 0) *
          radSq3 y +
       ((seedK1_num (tau3 y) + seedK3_num (tau3 y) + seedK5_num (tau3 y) +
          seedK4_num (tau3 y) + seedK5_num (tau3 y)) *
          (P.w (tau3 y) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) -
         (seedK4_num (tau3 y) + seedK5_num (tau3 y)) * chrisG0 (tau3 y)) * (y 2) ^ 2) := by
  have hfactor : ∀ b : Fin 3,
      (∑ c : Fin 3,
        (y c * (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
           ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
            (y b * y idx))) * kQ2 y b c) =
      (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
         ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
          (y b * y idx)) * (∑ c : Fin 3, y c * kQ2 y c b) := by
    intro b
    simp_rw [isSymm_kQ2 y b]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [hfactor, sum_y_kQ2 y]
  clear hfactor
  revert idx
  refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add];
     generalize P.w (tau3 y) = W, chrisG0 (tau3 y) = g0, chrisG1 (tau3 y) = g1,
       seedK0 (tau3 y) = K0, seedK1_num (tau3 y) = K1, seedK2_num (tau3 y) = K2,
       seedK3_num (tau3 y) = K3, seedK4_num (tau3 y) = K4, seedK5_num (tau3 y) = K5;
     rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma sum_gInvQ_dkQ3 (y : Vec3) (idx : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, gInvQ y a b * dkQ3 y a b idx) =
      y idx * (radSq3 y) ^ 2 *
        (((2 * seedK2_num (tau3 y) + seedK5_num (tau3 y) +
            P.w (tau3 y) * deriv seedK0 (tau3 y) + P.w (tau3 y) * deriv seedK2_num (tau3 y)) +
           if idx = 2 then
             2 * seedK1_num (tau3 y) + 3 * seedK5_num (tau3 y) +
               P.w (tau3 y) * deriv seedK4_num (tau3 y) + P.w (tau3 y) * deriv seedK5_num (tau3 y)
           else 0) * radSq3 y +
         (-2 * seedK1_num (tau3 y) + 2 * seedK3_num (tau3 y) - 2 * seedK5_num (tau3 y) +
            P.w (tau3 y) * deriv seedK1_num (tau3 y) +
            P.w (tau3 y) * deriv seedK3_num (tau3 y) +
            P.w (tau3 y) * deriv seedK5_num (tau3 y)) * (y 2) ^ 2) := by
  revert idx
  refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [gInvQ, dkQ3, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      and_false, false_and, and_self, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add];
     generalize P.w (tau3 y) = W,
       seedK1_num (tau3 y) = K1, seedK2_num (tau3 y) = K2,
       seedK3_num (tau3 y) = K3, seedK5_num (tau3 y) = K5,
       deriv seedK0 (tau3 y) = dK0, deriv seedK1_num (tau3 y) = dK1,
       deriv seedK2_num (tau3 y) = dK2, deriv seedK3_num (tau3 y) = dK3,
       deriv seedK4_num (tau3 y) = dK4, deriv seedK5_num (tau3 y) = dK5;
     rw [show radSq3 y = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 from rfl]; ring)

private lemma covDiv3_sub_pderiv3_covTrace3_abstract
    (idx : Fin 3) {y : Vec3} (hq : 0 < radSq3 y) :
    covDiv3 gRaw kRaw y idx - pderiv3 idx (covTrace3 gRaw kRaw) y =
      (y idx / (radSq3 y) ^ 2) *
        ((if idx = 2 then seedMz (tau3 y) else seedMRad0 (tau3 y)) * radSq3 y +
         seedMRad2 (tau3 y) * (y 2) ^ 2) := by
  have hq4_ne : (radSq3 y) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hq)
  apply mul_left_cancel₀ hq4_ne
  have hdiv_poly :
      (radSq3 y) ^ 4 * covDiv3 gRaw kRaw y idx =
        (∑ a : Fin 3, ∑ b : Fin 3, gInvQ y a b * dkQ3 y a b idx) -
        radSq3 y * (∑ c : Fin 3,
          (((P.w (tau3 y) + 2) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) * y c) *
            kQ2 y c idx) -
        (∑ b : Fin 3, ∑ c : Fin 3,
          (y c * (chrisG0 (tau3 y) * radSq3 y * (if b = idx then (1 : ℝ) else 0) +
             ((P.w (tau3 y) - 1) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
              (y b * y idx))) * kQ2 y b c) := by
    unfold covDiv3
    rw [inv_gRaw hq]
    have hsplit :
        (∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b *
          (pderiv3 a (fun z => kRaw z b idx) y -
           (∑ c : Fin 3, christoffel3 gRaw y c a b * kRaw y c idx) -
           (∑ c : Fin 3, christoffel3 gRaw y c a idx * kRaw y b c))) =
        (∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * pderiv3 a (fun z => kRaw z b idx) y) -
        (∑ c : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a b) *
          kRaw y c idx) -
        (∑ b : Fin 3, ∑ c : Fin 3,
          (∑ a : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a idx) * kRaw y b c) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsplit, mul_sub, mul_sub]
    congr 2
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (radSq3 y) ^ 4 * (gInvRaw y a b * pderiv3 a (fun z => kRaw z b idx) y) =
        (radSq3 y * gInvRaw y a b) * ((radSq3 y) ^ 3 * pderiv3 a (fun z => kRaw z b idx) y) by ring,
        mul_radSq3_gInvRaw hq a b, mul_radSq3_cube_pderiv3_kRaw hq a b idx]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show (radSq3 y) ^ 4 *
          ((∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a b) * kRaw y c idx) =
        radSq3 y * ((radSq3 y * ∑ a : Fin 3, ∑ b : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a b) *
          ((radSq3 y) ^ 2 * kRaw y c idx)) by ring,
        sum_gInvRaw_christoffel3_trace hq c, mul_radSq3_sq_kRaw hq c idx]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show (radSq3 y) ^ 4 *
          ((∑ a : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a idx) * kRaw y b c) =
        ((radSq3 y) ^ 2 * ∑ a : Fin 3, gInvRaw y a b * christoffel3 gRaw y c a idx) *
          ((radSq3 y) ^ 2 * kRaw y b c) by ring,
        sum_gInvRaw_christoffel3_mix hq c b idx, mul_radSq3_sq_kRaw hq b c]
  have htr_poly :
      (radSq3 y) ^ 4 * pderiv3 idx (covTrace3 gRaw kRaw) y =
        deriv seedC0 (tau3 y) * y idx * (radSq3 y) ^ 3 +
        (deriv seedC1 (tau3 y) - 2 * seedC1 (tau3 y)) * y idx * (radSq3 y) ^ 2 * (y 2) ^ 2 +
        seedC1 (tau3 y) * (radSq3 y) ^ 3 * (2 * y 2 * (if (2 : Fin 3) = idx then 1 else 0)) := by
    rw [pderiv3_covTrace3_gRaw_kRaw idx hq]
    field_simp [ne_of_gt hq]
  have hrhs_poly :
      (radSq3 y) ^ 4 *
        ((y idx / (radSq3 y) ^ 2) *
          ((if idx = 2 then seedMz (tau3 y) else seedMRad0 (tau3 y)) * radSq3 y +
           seedMRad2 (tau3 y) * (y 2) ^ 2)) =
        y idx * (radSq3 y) ^ 2 *
          ((if idx = 2 then seedMz (tau3 y) else seedMRad0 (tau3 y)) * radSq3 y +
           seedMRad2 (tau3 y) * (y 2) ^ 2) := by
    field_simp [ne_of_gt hq]
  have hS2 :
      (∑ c : Fin 3,
        (((P.w (tau3 y) + 2) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) * y c) *
          kQ2 y c idx) =
      ((P.w (tau3 y) + 2) * chrisG0 (tau3 y) + P.w (tau3 y) * chrisG1 (tau3 y)) *
        (∑ c : Fin 3, y c * kQ2 y c idx) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hS2, sum_y_kQ2 y idx, sum_mix_kQ2 y idx, sum_gInvQ_dkQ3 y idx] at hdiv_poly
  rw [mul_sub, hdiv_poly, htr_poly, hrhs_poly]
  clear hdiv_poly htr_poly hrhs_poly hS2
  revert idx
  refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte];
     dsimp only [seedMRad0, seedMRad2, seedMz];
     ring)

private lemma seedW_chrisG_sum (t : ℝ) :
    P.w t * chrisG0 t + P.w t * chrisG1 t = -(deriv P.w t) / 2 := by
  unfold chrisG0 chrisG1
  have hW := seedW_ne_zero t
  field_simp [hW]
  ring

private lemma momentum_1d_coeffs_zero (t : ℝ) :
    seedMRad0 t = 0 ∧ seedMRad2 t = 0 ∧ seedMz t = 0 := by
  have hdW := hasDerivAt_of_contDiff_top P.contDiff_w t
  have hdK0 := hasDerivAt_of_contDiff_top contDiff_seedK0 t
  have hdK1 := hasDerivAt_of_contDiff_top contDiff_seedK1_num t
  have hdK2 := hasDerivAt_of_contDiff_top contDiff_seedK2_num t
  have hdK3 := hasDerivAt_of_contDiff_top contDiff_seedK3_num t
  have hdK4 := hasDerivAt_of_contDiff_top contDiff_seedK4_num t
  have hdK5 := hasDerivAt_of_contDiff_top contDiff_seedK5_num t
  have hdC0 := hasDerivAt_of_contDiff_top contDiff_seedC0 t
  have hdC1 := hasDerivAt_of_contDiff_top contDiff_seedC1 t
  have hcg := seedW_chrisG_sum t
  have hFrad0_eq :
      (fun s => P.w s * (seedK0 s + seedK2_num s) - seedC0 s) =
      fun s => -(P.s1 s * P.pi s - P.s1 s) := by
    ext s
    have hk2s := seedW_mul_seedK2 s
    have : P.w s * (seedK0 s + seedK2_num s) - seedC0 s =
        P.w s * seedK0 s + (P.w s * seedK2_num s) -
          ((P.w s + 2) * seedK0 s + (P.w s * seedK2_num s) + seedK4_num s) := by
      unfold seedC0; ring
    rw [this, hk2s]
    unfold seedK0 seedK4_num seedE0 seedP seedS2; ring
  have hd_Frad0_lhs :
      HasDerivAt (fun s => P.w s * (seedK0 s + seedK2_num s) - seedC0 s)
        ((deriv P.w t * (seedK0 t + seedK2_num t) +
          P.w t * (deriv seedK0 t + deriv seedK2_num t)) - deriv seedC0 t) t := by
    have h1 := hdW.mul (hdK0.add hdK2)
    convert h1.sub hdC0 using 1
  have hd_Frad0_rhs :
      HasDerivAt (fun s => -(P.s1 s * P.pi s - P.s1 s))
        (-(((-P.sigma t * P.s1 t) * P.pi t +
            P.s1 t * ((2 * P.sigma t - 3 + 3 * (Real.sqrt (P.w t))⁻¹ * P.tFn t) * P.pi t +
              2 * (Real.sqrt (P.w t))⁻¹ * P.tFn t - 2 * (P.tFn t) ^ 2)) -
          (-P.sigma t * P.s1 t))) t :=
    (((P.hasDerivAt_s1 t).mul (P.hasDerivAt_pi t)).sub (P.hasDerivAt_s1 t)).neg
  rw [hFrad0_eq] at hd_Frad0_lhs
  have hFrad0_d := hd_Frad0_lhs.unique hd_Frad0_rhs
  have hm0 : seedMRad0 t = 0 := by
    have hrew : seedMRad0 t =
        ((deriv P.w t * (seedK0 t + seedK2_num t) +
          P.w t * (deriv seedK0 t + deriv seedK2_num t)) - deriv seedC0 t) +
        2 * (P.w t * seedK0 t + (P.w t * seedK2_num t)) - 2 * seedK0 t + seedK5_num t := by
      unfold seedMRad0
      have hcg0 : chrisG0 t = 1 - P.w t := rfl
      linear_combination (-2 * seedK0 t - 2 * seedK2_num t) * hcg +
        (-2 * seedK0 t - 2 * seedK2_num t) * hcg0
    rw [hrew, hFrad0_d, seedW_mul_seedK2 t]
    unfold seedK0 seedK5_num seedA0 seedE0 seedPt seedS1t seedP seedBfn seedS2
      seedX seedInvSqrtW
    ring
  have hFrad2_eq :
      (fun s => P.w s * (seedK1_num s + seedK3_num s + seedK5_num s) - seedC1 s) =
      fun s => -P.s1 s + P.s1 s * Real.sqrt (P.w s) * P.tFn s := by
    ext s
    have hk3s := seedW_mul_seedK3 s
    have hWss := seedW_mul_seedInvSqrtW s
    have : P.w s * (seedK1_num s + seedK3_num s + seedK5_num s) - seedC1 s =
        P.w s * seedK1_num s + (P.w s * seedK3_num s) + P.w s * seedK5_num s -
          ((P.w s + 2) * seedK1_num s + (P.w s * seedK3_num s) +
            (P.w s - 1) * seedK4_num s + 2 * P.w s * seedK5_num s) := by
      unfold seedC1; ring
    rw [this, hk3s]
    unfold seedK1_num seedK4_num seedK5_num seedE2 seedBfn seedS2 seedX
    linear_combination (P.s1 s * P.tFn s) * hWss
  have hd_Frad2_lhs :
      HasDerivAt (fun s => P.w s * (seedK1_num s + seedK3_num s + seedK5_num s) - seedC1 s)
        ((deriv P.w t * (seedK1_num t + seedK3_num t + seedK5_num t) +
          P.w t * (deriv seedK1_num t + deriv seedK3_num t + deriv seedK5_num t)) -
          deriv seedC1 t) t := by
    have h1 := hdW.mul ((hdK1.add hdK3).add hdK5)
    convert h1.sub hdC1 using 1
  have hd_sqW : HasDerivAt (fun s => Real.sqrt (P.w s))
      (deriv P.w t * seedInvSqrtW t / 2) t := by
    have h := hasDerivAt_of_contDiff_top contDiff_sqrt_seedW t
    rw [deriv_sqrt_seedW t] at h
    convert h using 1
    unfold seedInvSqrtW; ring
  have hd_Frad2_rhs :
      HasDerivAt (fun s => -P.s1 s + P.s1 s * Real.sqrt (P.w s) * P.tFn s)
        (-(-P.sigma t * P.s1 t) +
          (((-P.sigma t * P.s1 t) * Real.sqrt (P.w t) +
            P.s1 t * (deriv P.w t * seedInvSqrtW t / 2)) * P.tFn t +
           (P.s1 t * Real.sqrt (P.w t)) *
            ((P.sigma t - 3) * P.tFn t +
             (Real.sqrt (P.w t))⁻¹ *
              (3 * (Real.sqrt (P.w t))⁻¹ * P.tFn t + P.sigma t - 2 + 4 * P.rho t)))) t :=
    (P.hasDerivAt_s1 t).neg.add
      (((P.hasDerivAt_s1 t).mul hd_sqW).mul (P.hasDerivAt_tFn t))
  rw [hFrad2_eq] at hd_Frad2_lhs
  have hFrad2_d := hd_Frad2_lhs.unique hd_Frad2_rhs
  have hm2 : seedMRad2 t = 0 := by
    have hrew : seedMRad2 t =
        ((deriv P.w t * (seedK1_num t + seedK3_num t + seedK5_num t) +
          P.w t * (deriv seedK1_num t + deriv seedK3_num t + deriv seedK5_num t)) -
          deriv seedC1 t) +
        2 * seedC1 t + 2 * (P.w t * seedK1_num t + (P.w t * seedK3_num t)) -
        4 * seedK1_num t - seedK4_num t * P.w t + seedK4_num t * deriv P.w t / 2 +
        seedK4_num t + seedK5_num t * P.w t + seedK5_num t * deriv P.w t / 2 -
        3 * seedK5_num t := by
      unfold seedMRad2
      have hcg0 : chrisG0 t = 1 - P.w t := rfl
      linear_combination
        (-2 * seedK1_num t - 2 * seedK3_num t - seedK4_num t - 3 * seedK5_num t) * hcg +
        (-2 * seedK1_num t - 2 * seedK3_num t + seedK4_num t - seedK5_num t) * hcg0
    have hc1_exp : seedC1 t =
        (P.w t + 2) * seedK1_num t + (P.w t * seedK3_num t) +
        (P.w t - 1) * seedK4_num t + 2 * P.w t * seedK5_num t := by
      unfold seedC1; ring
    have hWs := seedW_mul_seedInvSqrtW t
    have hssq : Real.sqrt (P.w t) * seedInvSqrtW t = 1 :=
      mul_inv_cancel₀ (ne_of_gt (sqrt_seedW_pos t))
    rw [hrew, hFrad2_d, hc1_exp, seedW_mul_seedK3 t]
    change _ = (0 : ℝ)
    have hinv_eq : (Real.sqrt (P.w t))⁻¹ = seedInvSqrtW t := rfl
    rw [hinv_eq]
    unfold seedK1_num seedK4_num seedK5_num seedA2 seedE2 seedS1t seedBfn seedS2 seedX
    linear_combination
      (3 * P.s1 t * P.tFn t) * hWs +
      (P.s1 t * (3 * P.tFn t * seedInvSqrtW t + 4 * P.rho t + P.sigma t - 2)) * hssq
  have hFcomb_eq :
      (fun s => P.w s * (seedK1_num s + seedK3_num s + seedK4_num s + 2 * seedK5_num s) -
        seedC1 s) =
      fun s => -P.s1 s := by
    ext s
    have hk3s := seedW_mul_seedK3 s
    have : P.w s * (seedK1_num s + seedK3_num s + seedK4_num s + 2 * seedK5_num s) -
        seedC1 s =
        P.w s * seedK1_num s + (P.w s * seedK3_num s) +
          P.w s * seedK4_num s + 2 * P.w s * seedK5_num s -
          ((P.w s + 2) * seedK1_num s + (P.w s * seedK3_num s) +
            (P.w s - 1) * seedK4_num s + 2 * P.w s * seedK5_num s) := by
      unfold seedC1; ring
    rw [this, hk3s]
    unfold seedK1_num seedK4_num seedK5_num seedE2 seedS2; ring
  have hd_Fcomb_lhs :
      HasDerivAt
        (fun s => P.w s * (seedK1_num s + seedK3_num s + seedK4_num s + 2 * seedK5_num s) -
          seedC1 s)
        ((deriv P.w t * (seedK1_num t + seedK3_num t + seedK4_num t + 2 * seedK5_num t) +
          P.w t * (deriv seedK1_num t + deriv seedK3_num t +
            deriv seedK4_num t + 2 * deriv seedK5_num t)) - deriv seedC1 t) t := by
    have h1 := hdW.mul (((hdK1.add hdK3).add hdK4).add (hdK5.const_mul 2))
    convert h1.sub hdC1 using 1
  have hd_Fcomb_rhs : HasDerivAt (fun s => -P.s1 s) (-(-P.sigma t * P.s1 t)) t :=
    (P.hasDerivAt_s1 t).neg
  rw [hFcomb_eq] at hd_Fcomb_lhs
  have hFcomb_d := hd_Fcomb_lhs.unique hd_Fcomb_rhs
  have hmc : seedMz t + seedMRad2 t - seedMRad0 t = 0 := by
    have hrew : seedMz t + seedMRad2 t - seedMRad0 t =
        ((deriv P.w t * (seedK1_num t + seedK3_num t + seedK4_num t + 2 * seedK5_num t) +
          P.w t * (deriv seedK1_num t + deriv seedK3_num t +
            deriv seedK4_num t + 2 * deriv seedK5_num t)) - deriv seedC1 t) +
        2 * (P.w t * seedK1_num t + (P.w t * seedK3_num t) +
          P.w t * seedK4_num t + 2 * P.w t * seedK5_num t) -
        2 * seedK1_num t - 2 * seedK4_num t - 3 * seedK5_num t := by
      unfold seedMz seedMRad2 seedMRad0
      have hcg0 : chrisG0 t = 1 - P.w t := rfl
      linear_combination
        (-2 * seedK1_num t - 2 * seedK3_num t - 2 * seedK4_num t - 4 * seedK5_num t) * hcg +
        (-2 * seedK1_num t - 2 * seedK3_num t - 2 * seedK4_num t - 4 * seedK5_num t) * hcg0
    rw [hrew, hFcomb_d, seedW_mul_seedK3 t]
    unfold seedK1_num seedK4_num seedK5_num seedA2 seedE2 seedS1t seedBfn seedS2
    ring
  exact ⟨hm0, hm2, by linarith⟩

private lemma momentum_gRaw_kRaw {y : Vec3} (hq : 0 < radSq3 y) (idx : Fin 3) :
    covDiv3 gRaw kRaw y idx - pderiv3 idx (covTrace3 gRaw kRaw) y = 0 := by
  obtain ⟨hm0, hm2, hmz⟩ := momentum_1d_coeffs_zero (tau3 y)
  rw [covDiv3_sub_pderiv3_covTrace3_abstract idx hq, hm0, hm2, hmz]
  split_ifs <;> ring

private lemma vac_gRaw_kRaw_pos :
    SatisfiesVacuumConstraints3 gRaw kRaw {y : Vec3 | 0 < radSq3 y} where
  riemannian _ hy := posDef_gRaw hy
  symExtrinsic y _ := isSymm_kRaw y
  hamiltonian _ hy := hamiltonian_gRaw_kRaw hy
  momentum _ hy idx := momentum_gRaw_kRaw hy idx

private lemma vac_gSeedField_outer :
    SatisfiesVacuumConstraints3 gSeedField kSeedField {y : Vec3 | (2 : ℝ) < ‖y‖ ^ 2} := by
  have hopen : IsOpen {y : Vec3 | (2 : ℝ) < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hsub : {y : Vec3 | (2 : ℝ) < ‖y‖ ^ 2} ⊆ {y : Vec3 | 0 < radSq3 y} := by
    intro y hy
    change (2 : ℝ) < ‖y‖ ^ 2 at hy
    change 0 < radSq3 y
    rw [radSq3_eq_norm_sq]; linarith
  refine satisfiesVacuumConstraints3_of_eqOn_open hopen ?_ ?_
    (vac_gRaw_kRaw_pos.mono hsub)
  · intro y hy; exact gRaw_eq_gSeedField (le_of_lt hy)
  · intro y hy; exact kRaw_eq_kSeedField (le_of_lt hy)

private lemma vac_gSeedField_univ :
    SatisfiesVacuumConstraints3 gSeedField kSeedField Set.univ where
  riemannian y _ := by
    rcases lt_or_ge (‖y‖ ^ 2) (441 / 100 : ℝ) with hlt | hge
    · exact vac_gSeedField_inner.riemannian y hlt
    · exact vac_gSeedField_outer.riemannian y (show (2 : ℝ) < ‖y‖ ^ 2 by linarith)
  symExtrinsic y _ := by
    rcases lt_or_ge (‖y‖ ^ 2) (441 / 100 : ℝ) with hlt | hge
    · exact vac_gSeedField_inner.symExtrinsic y hlt
    · exact vac_gSeedField_outer.symExtrinsic y (show (2 : ℝ) < ‖y‖ ^ 2 by linarith)
  hamiltonian y _ := by
    rcases lt_or_ge (‖y‖ ^ 2) (441 / 100 : ℝ) with hlt | hge
    · exact vac_gSeedField_inner.hamiltonian y hlt
    · exact vac_gSeedField_outer.hamiltonian y (show (2 : ℝ) < ‖y‖ ^ 2 by linarith)
  momentum y _ idx := by
    rcases lt_or_ge (‖y‖ ^ 2) (441 / 100 : ℝ) with hlt | hge
    · exact vac_gSeedField_inner.momentum y hlt idx
    · exact vac_gSeedField_outer.momentum y (show (2 : ℝ) < ‖y‖ ^ 2 by linarith) idx

/-! ### 4. 4D asymptotic derivative decay and `lukMoschidisVacuumSeed : SeedLift4` -/

private lemma pderiv4_congr_of_eventuallyEq (d : Dir4) {F G : Vec4 → ℝ} {Y : Vec4}
    (hev : F =ᶠ[𝓝 Y] G) (hG : DifferentiableAt ℝ G Y) :
    pderiv4 d F Y = pderiv4 d G Y := by
  have hF : HasFDerivAt F (fderiv ℝ G Y) Y := hG.hasFDerivAt.congr_of_eventuallyEq hev
  rw [pderiv4_eq_fderiv_apply d hF.differentiableAt, hF.fderiv,
      ← pderiv4_eq_fderiv_apply d hG]

private lemma pderiv4_eq_zero_of_eventuallyEq_const (d : Dir4) {F : Vec4 → ℝ} {c : ℝ} {Y : Vec4}
    (hev : F =ᶠ[𝓝 Y] fun _ => c) :
    pderiv4 d F Y = 0 := by
  rw [pderiv4_congr_of_eventuallyEq d hev (differentiableAt_const c), pderiv4_const]

private lemma isOpen_radSq4_lt_core : IsOpen {Z : Vec4 | radSq4 Z < (441 / 100 : ℝ)} :=
  isOpen_lt (contDiff_radSq4 (n := 1)).continuous continuous_const

private lemma abs_kasnerMat3_le_two (i j : Fin 3) : |kasnerMat3 i j| ≤ 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [kasnerMat3]

private lemma abs_coord4_weighted_add_le (a b : Fin 3) (c1 c2 : ℝ)
    (hc1 : |c1| ≤ 1) (hc2 : |c2| ≤ 1) (Y : Vec4) :
    |coord4 (Sum.inl a) Y * c1 + c2 * coord4 (Sum.inl b) Y| ≤ 2 * rad4 Y := by
  have htri := abs_add_le (coord4 (Sum.inl a) Y * c1) (c2 * coord4 (Sum.inl b) Y)
  rw [abs_mul, abs_mul] at htri
  have p1 : |coord4 (Sum.inl a) Y| * |c1| ≤ rad4 Y * 1 :=
    mul_le_mul (abs_coord4_le_rad4 (Sum.inl a) Y) hc1 (abs_nonneg _) (rad4_nonneg Y)
  have p2 : |c2| * |coord4 (Sum.inl b) Y| ≤ 1 * rad4 Y :=
    mul_le_mul hc2 (abs_coord4_le_rad4 (Sum.inl b) Y) (abs_nonneg _) zero_le_one
  linarith

private lemma abs_ite_one_zero_le (P : Prop) [Decidable P] :
    |if P then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> norm_num

private lemma tauRaw_ge_neg_one {Q : ℝ} (hQ : (3 : ℝ) < Q) : (-1 : ℝ) ≤ tauRaw Q := by
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hexp_neg2 : Real.exp (-2 : ℝ) ≤ (1 / 3 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2
  have hdiv : Real.exp (-2 : ℝ) ≤ Q / (441 / 100 : ℝ) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos (-2 : ℝ)) hdiv
  rw [Real.log_exp] at hlog
  unfold tauRaw
  linarith

private lemma exp_neg_two_tauRaw {Q : ℝ} (hQ : 0 < Q) :
    Real.exp (-2 * tauRaw Q) = (441 / 100 : ℝ) / Q := by
  unfold tauRaw
  have hdiv_pos : 0 < Q / (441 / 100 : ℝ) := div_pos hQ (by norm_num)
  have harg : -2 * ((1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))) =
      -Real.log (Q / (441 / 100 : ℝ)) := by ring
  rw [harg, Real.exp_neg, Real.exp_log hdiv_pos, inv_div]

private lemma rad4_gt_one_of_three_lt {Y : Vec4} (hQ : (3 : ℝ) < radSq4 Y) :
    (1 : ℝ) < rad4 Y := by
  unfold rad4
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private lemma weight_G4_le_three {Y : Vec4} (hQ : (3 : ℝ) < radSq4 Y) :
    Real.sqrt (1 + rad4 Y) * Real.exp (-tauRaw (radSq4 Y) / 2) ≤ 3 := by
  set Q := radSq4 Y
  set r := rad4 Y
  set t := tauRaw Q
  have hr1 : 1 < r := rad4_gt_one_of_three_lt hQ
  have hQ0 : 0 < Q := by linarith
  have h1r_nn : 0 ≤ 1 + r := by linarith
  have h1r_sq : (1 + r) ^ 2 ≤ 4 * Q := by
    have h2r : 1 + r ≤ 2 * r := by linarith
    calc (1 + r) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ h1r_nn h2r 2
      _ = 4 * r ^ 2 := by ring
      _ = 4 * Q := by rw [sq_rad4]
  set a : ℝ := Real.sqrt (1 + r) * Real.exp (-t / 2)
  have ha4 : a ^ 4 ≤ (3 : ℝ) ^ 4 := by
    have hsq4 : (Real.sqrt (1 + r)) ^ 4 = (1 + r) ^ 2 := by
      calc (Real.sqrt (1 + r)) ^ 4 = ((Real.sqrt (1 + r)) ^ 2) ^ 2 := by ring
        _ = (1 + r) ^ 2 := by rw [Real.sq_sqrt h1r_nn]
    have hexp4 : (Real.exp (-t / 2)) ^ 4 = (441 / 100 : ℝ) / Q := by
      rw [← Real.exp_nat_mul]
      have : (4 : ℕ) * (-t / 2) = -2 * t := by push_cast; ring
      rw [this, exp_neg_two_tauRaw hQ0]
    have hmul : a ^ 4 = (1 + r) ^ 2 * ((441 / 100 : ℝ) / Q) := by
      dsimp only [a]; rw [mul_pow, hsq4, hexp4]
    rw [hmul]
    have h5 : (441 / 100 : ℝ) / Q ≤ 5 / Q :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hQ0)
    calc (1 + r) ^ 2 * ((441 / 100 : ℝ) / Q)
        ≤ (4 * Q) * (5 / Q) :=
          mul_le_mul h1r_sq h5 (by positivity) (by positivity)
      _ = 20 := by field_simp [ne_of_gt hQ0]; ring
      _ ≤ (3 : ℝ) ^ 4 := by norm_num
  by_contra hgt
  push Not at hgt
  have hlt4 : (3 : ℝ) ^ 4 < a ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma weight_K4_le_eight {Y : Vec4} (hQ : (3 : ℝ) < radSq4 Y) :
    Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) *
      Real.exp (-(5 / 4 : ℝ) * tauRaw (radSq4 Y)) ≤ 8 := by
  set Q := radSq4 Y
  set r := rad4 Y
  set t := tauRaw Q
  have hr1 : 1 < r := rad4_gt_one_of_three_lt hQ
  have hQ0 : 0 < Q := by linarith
  have h1r_nn : 0 ≤ 1 + r := by linarith
  have h1r_sq : (1 + r) ^ 2 ≤ 4 * Q := by
    have h2r : 1 + r ≤ 2 * r := by linarith
    calc (1 + r) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ h1r_nn h2r 2
      _ = 4 * r ^ 2 := by ring
      _ = 4 * Q := by rw [sq_rad4]
  set b : ℝ := Real.sqrt (Real.sqrt (1 + r)) * (1 + r) * Real.exp (-(5 / 4 : ℝ) * t)
  have hb8 : b ^ 8 ≤ (8 : ℝ) ^ 8 := by
    have hrt8 : (Real.sqrt (Real.sqrt (1 + r))) ^ 8 = (1 + r) ^ 2 := by
      calc (Real.sqrt (Real.sqrt (1 + r))) ^ 8
          = (((Real.sqrt (Real.sqrt (1 + r))) ^ 2) ^ 2) ^ 2 := by ring
        _ = ((Real.sqrt (1 + r)) ^ 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (1 + r) ^ 2 := by rw [Real.sq_sqrt h1r_nn]
    have hexp8 : (Real.exp (-(5 / 4 : ℝ) * t)) ^ 8 = ((441 / 100 : ℝ) / Q) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have : (8 : ℕ) * (-(5 / 4 : ℝ) * t) = (5 : ℕ) * (-2 * t) := by push_cast; ring
      rw [this, Real.exp_nat_mul, exp_neg_two_tauRaw hQ0]
    have hmul : b ^ 8 = ((1 + r) ^ 2) ^ 5 * ((441 / 100 : ℝ) / Q) ^ 5 := by
      dsimp only [b]
      rw [mul_pow, mul_pow, hrt8, hexp8]
      ring
    rw [hmul, ← mul_pow]
    have hbase : (1 + r) ^ 2 * ((441 / 100 : ℝ) / Q) ≤ 20 := by
      have h5 : (441 / 100 : ℝ) / Q ≤ 5 / Q :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hQ0)
      calc (1 + r) ^ 2 * ((441 / 100 : ℝ) / Q)
          ≤ (4 * Q) * (5 / Q) :=
            mul_le_mul h1r_sq h5 (by positivity) (by positivity)
        _ = 20 := by field_simp [ne_of_gt hQ0]; ring
    calc ((1 + r) ^ 2 * ((441 / 100 : ℝ) / Q)) ^ 5
        ≤ (20 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hbase 5
      _ ≤ (8 : ℝ) ^ 8 := by norm_num
  by_contra hgt
  push Not at hgt
  have hlt8 : (8 : ℝ) ^ 8 < b ^ 8 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith


private lemma seedG_num_bounds {αG C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hdecW : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.w t - 1| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv P.w t| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv (deriv P.w) t| ≤ C_dec * Real.exp (-αG * t))
    {t : ℝ} (ht : (-1 : ℝ) ≤ t) :
    |seedG_num t| ≤ 2 * C_dec ^ 2 * Real.exp (-αG * t) ∧
    |deriv seedG_num t| ≤ 4 * C_dec ^ 2 * Real.exp (-αG * t) ∧
    |deriv (deriv seedG_num) t| ≤ 20 * C_dec ^ 2 * Real.exp (-αG * t) := by
  obtain ⟨hW0, hdW, hddW⟩ := hdecW ht
  have hdW_glob : |deriv P.w t| ≤ C_dec := ((P.C_ode_deriv t).2.1).trans hC_le
  have hC_le_sq : C_dec ≤ C_dec ^ 2 := by nlinarith
  have hw_half : (1 / 2 : ℝ) ≤ P.w t := (P.w_bounds t).1
  have hw_pos : 0 < P.w t := seedW_pos t
  set E := C_dec ^ 2 * Real.exp (-αG * t)
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hCE : C_dec * Real.exp (-αG * t) ≤ E :=
    mul_le_mul_of_nonneg_right hC_le_sq (le_of_lt (Real.exp_pos _))
  have h0 : |seedG_num t| ≤ 2 * E := by
    have heq : seedG_num t = -(P.w t - 1) / P.w t := by
      unfold seedG_num seedU; field_simp [ne_of_gt hw_pos]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    have : |P.w t - 1| ≤ E := hW0.trans hCE
    nlinarith
  have hd_eq : deriv seedG_num = fun s => -deriv P.w s / (P.w s) ^ 2 :=
    funext fun s => (hasDerivAt_seedG_num s).deriv
  have h1 : |deriv seedG_num t| ≤ 4 * E := by
    rw [hd_eq]
    dsimp only
    rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hw_pos), div_le_iff₀ (sq_pos_of_pos hw_pos)]
    have hsq : (1 / 4 : ℝ) ≤ (P.w t) ^ 2 := by nlinarith
    have : |deriv P.w t| ≤ E := hdW.trans hCE
    nlinarith
  have h2 : |deriv (deriv seedG_num) t| ≤ 20 * E := by
    have hdW_top : ContDiff ℝ (⊤ : ℕ∞) (deriv P.w) :=
      (contDiff_infty_iff_deriv.mp P.contDiff_w).2
    have hnum : HasDerivAt (fun s => -deriv P.w s) (-deriv (deriv P.w) t) t :=
      (hasDerivAt_of_contDiff_top hdW_top t).neg
    have hden : HasDerivAt (fun s => (P.w s) ^ 2) (2 * P.w t * deriv P.w t) t := by
      convert (hasDerivAt_of_contDiff_top P.contDiff_w t).pow 2 using 1; ring
    have hquot : deriv (fun s => -deriv P.w s / (P.w s) ^ 2) t =
        (-deriv (deriv P.w) t * (P.w t) ^ 2 -
          -deriv P.w t * (2 * P.w t * deriv P.w t)) / ((P.w t) ^ 2) ^ 2 :=
      (hnum.div hden (pow_ne_zero 2 (ne_of_gt hw_pos))).deriv
    rw [hd_eq, hquot]
    have hsimp : (-deriv (deriv P.w) t * (P.w t) ^ 2 -
        -deriv P.w t * (2 * P.w t * deriv P.w t)) / ((P.w t) ^ 2) ^ 2 =
        -deriv (deriv P.w) t / (P.w t) ^ 2 +
          2 * (deriv P.w t) ^ 2 / (P.w t) ^ 3 := by
      field_simp [ne_of_gt hw_pos]; ring
    rw [hsimp]
    have hsq : (1 / 4 : ℝ) ≤ (P.w t) ^ 2 := by nlinarith
    have hcu : (1 / 8 : ℝ) ≤ (P.w t) ^ 3 := by nlinarith
    have hp1 : |-deriv (deriv P.w) t / (P.w t) ^ 2| ≤ 4 * E := by
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hw_pos), div_le_iff₀ (sq_pos_of_pos hw_pos)]
      have : |deriv (deriv P.w) t| ≤ E := hddW.trans hCE
      nlinarith
    have hp2 : |2 * (deriv P.w t) ^ 2 / (P.w t) ^ 3| ≤ 16 * E := by
      rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (pow_pos hw_pos 3),
          div_le_iff₀ (pow_pos hw_pos 3)]
      have hdsq : (deriv P.w t) ^ 2 ≤ E := by
        dsimp only [E]
        rw [← sq_abs, sq]
        calc |deriv P.w t| * |deriv P.w t|
            ≤ C_dec * (C_dec * Real.exp (-αG * t)) :=
              mul_le_mul hdW_glob hdW (abs_nonneg _) (by linarith)
          _ = C_dec ^ 2 * Real.exp (-αG * t) := by ring
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨by convert h0 using 1; ring, by convert h1 using 1; ring, by convert h2 using 1; ring⟩

private def phiGRaw (s : ℝ) : ℝ := seedG_num (tauRaw s) / s
private def phiGRaw1 (s : ℝ) : ℝ :=
  (deriv seedG_num (tauRaw s) - 2 * seedG_num (tauRaw s)) / (2 * s ^ 2)
private def phiGRaw2 (s : ℝ) : ℝ :=
  (deriv (deriv seedG_num) (tauRaw s) - 6 * deriv seedG_num (tauRaw s) +
    8 * seedG_num (tauRaw s)) / (4 * s ^ 3)

private lemma contDiff_seedG_num : ContDiff ℝ (⊤ : ℕ∞) seedG_num :=
  contDiff_seedU.sub contDiff_const

private lemma hasDerivAt_phiGRaw {s : ℝ} (hs : 0 < s) :
    HasDerivAt phiGRaw (phiGRaw1 s) s := by
  have hf : HasDerivAt (fun u => seedG_num (tauRaw u))
      (deriv seedG_num (tauRaw s) * (2 * s)⁻¹) s :=
    (hasDerivAt_of_contDiff_top contDiff_seedG_num (tauRaw s)).comp s (hasDerivAt_tauRaw hs)
  have hq : HasDerivAt phiGRaw
      ((deriv seedG_num (tauRaw s) * (2 * s)⁻¹ * s - seedG_num (tauRaw s) * 1) / s ^ 2) s :=
    hf.div (hasDerivAt_id s) (ne_of_gt hs)
  exact hq.congr_deriv (by unfold phiGRaw1; field_simp [ne_of_gt hs])

private lemma hasDerivAt_phiGRaw1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt phiGRaw1 (phiGRaw2 s) s := by
  have hdf_top : ContDiff ℝ (⊤ : ℕ∞) (deriv seedG_num) :=
    (contDiff_infty_iff_deriv.mp contDiff_seedG_num).2
  have h1 : HasDerivAt (fun u => deriv seedG_num (tauRaw u))
      (deriv (deriv seedG_num) (tauRaw s) * (2 * s)⁻¹) s :=
    (hasDerivAt_of_contDiff_top hdf_top (tauRaw s)).comp s (hasDerivAt_tauRaw hs)
  have h2 : HasDerivAt (fun u => 2 * seedG_num (tauRaw u))
      (2 * (deriv seedG_num (tauRaw s) * (2 * s)⁻¹)) s :=
    ((hasDerivAt_of_contDiff_top contDiff_seedG_num (tauRaw s)).comp s
      (hasDerivAt_tauRaw hs)).const_mul 2
  have hden : HasDerivAt (fun u : ℝ => 2 * u ^ 2) (4 * s) s :=
    ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by push_cast; ring)
  have hq : HasDerivAt phiGRaw1
      (((deriv (deriv seedG_num) (tauRaw s) * (2 * s)⁻¹ -
          2 * (deriv seedG_num (tauRaw s) * (2 * s)⁻¹)) * (2 * s ^ 2) -
        (deriv seedG_num (tauRaw s) - 2 * seedG_num (tauRaw s)) * (4 * s)) /
        (2 * s ^ 2) ^ 2) s :=
    (h1.sub h2).div hden (ne_of_gt (by positivity : 0 < 2 * s ^ 2))
  exact hq.congr_deriv (by unfold phiGRaw2; field_simp [ne_of_gt hs]; ring)

private lemma phiG_bounds_of_three_lt {αG C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hdecW : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.w t - 1| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv P.w t| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv (deriv P.w) t| ≤ C_dec * Real.exp (-αG * t))
    {Q : ℝ} (hQ : (3 : ℝ) < Q) :
    |phiG Q| ≤ 2 * C_dec ^ 2 * Real.exp (-αG * tauRaw Q) / Q ∧
    |deriv phiG Q| ≤ 4 * C_dec ^ 2 * Real.exp (-αG * tauRaw Q) / Q ^ 2 ∧
    |deriv (deriv phiG) Q| ≤ 15 * C_dec ^ 2 * Real.exp (-αG * tauRaw Q) / Q ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hQ2 : (2 : ℝ) < Q := by linarith
  obtain ⟨hf0, hf1, hf2⟩ := seedG_num_bounds hC_le hC1 hdecW (tauRaw_ge_neg_one hQ)
  have h_eq_on : ∀ s ∈ Ioi (2 : ℝ), phiG s = phiGRaw s := by
    intro s hs
    change (seedU (tauOfQ s) - 1) / qReg s = seedG_num (tauRaw s) / s
    rw [qReg_eq_self (le_of_lt hs), tauOfQ_eq_tauRaw (le_of_lt hs)]
    rfl
  have hd_eq_on : ∀ s ∈ Ioi (2 : ℝ), deriv phiG s = phiGRaw1 s := by
    intro s hs
    have hev : phiG =ᶠ[𝓝 s] phiGRaw :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu => h_eq_on u hu
    exact ((hasDerivAt_phiGRaw (lt_trans two_pos hs)).congr_of_eventuallyEq hev).deriv
  have hdd_eq : deriv (deriv phiG) Q = phiGRaw2 Q := by
    have hev : deriv phiG =ᶠ[𝓝 Q] phiGRaw1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hQ2) fun u hu => hd_eq_on u hu
    exact ((hasDerivAt_phiGRaw1 hQ0).congr_of_eventuallyEq hev).deriv
  have ha2 : |(2 : ℝ)| = 2 := by norm_num
  have ha6 : |(6 : ℝ)| = 6 := by norm_num
  have ha8 : |(8 : ℝ)| = 8 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h_eq_on Q hQ2]; unfold phiGRaw
    rw [abs_div, abs_of_pos hQ0]
    exact div_le_div_of_nonneg_right hf0 (le_of_lt hQ0)
  · rw [hd_eq_on Q hQ2]; unfold phiGRaw1
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Q ^ 2),
        div_le_div_iff₀ (by positivity : 0 < 2 * Q ^ 2) (sq_pos_of_pos hQ0)]
    have hnum : |deriv seedG_num (tauRaw Q) - 2 * seedG_num (tauRaw Q)| ≤
        8 * C_dec ^ 2 * Real.exp (-αG * tauRaw Q) := by
      have hsub := abs_sub (deriv seedG_num (tauRaw Q)) (2 * seedG_num (tauRaw Q))
      rw [abs_mul, ha2] at hsub
      linarith
    nlinarith [sq_pos_of_pos hQ0]
  · rw [hdd_eq]; unfold phiGRaw2
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Q ^ 3),
        div_le_div_iff₀ (by positivity : 0 < 4 * Q ^ 3) (pow_pos hQ0 3)]
    have hnum : |deriv (deriv seedG_num) (tauRaw Q) - 6 * deriv seedG_num (tauRaw Q) +
        8 * seedG_num (tauRaw Q)| ≤
        60 * C_dec ^ 2 * Real.exp (-αG * tauRaw Q) := by
      have t1 := abs_add_le
        (deriv (deriv seedG_num) (tauRaw Q) - 6 * deriv seedG_num (tauRaw Q))
        (8 * seedG_num (tauRaw Q))
      have t2 := abs_sub (deriv (deriv seedG_num) (tauRaw Q)) (6 * deriv seedG_num (tauRaw Q))
      rw [abs_mul, ha8] at t1
      rw [abs_mul, ha6] at t2
      linarith
    nlinarith [pow_pos hQ0 3]

private lemma seedG4_weighted_decay {wtG : Vec4 → ℝ} {αG C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hwt_nn : ∀ Z : Vec4, 0 ≤ wtG Z)
    (hwt_bound : ∀ {Z : Vec4}, (3 : ℝ) < radSq4 Z →
      wtG Z * Real.exp (-αG * tauRaw (radSq4 Z)) ≤ 5)
    (hdecW : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.w t - 1| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv P.w t| ≤ C_dec * Real.exp (-αG * t) ∧
      |deriv (deriv P.w) t| ≤ C_dec * Real.exp (-αG * t))
    (i j : Fin 3) (Y : Vec4) :
    wtG Y *
      |seedG4 Y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
        7000000 * C_dec ^ 2 ∧
    (∀ d : Dir4,
      wtG Y * (1 + rad4 Y) *
        |pderiv4 d (fun Z => seedG4 Z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) Y| ≤
          7000000 * C_dec ^ 2) ∧
    (∀ d1 d2 : Dir4,
      wtG Y * (1 + rad4 Y) ^ 2 *
        |pderiv4 d2 (pderiv4 d1
          (fun Z => seedG4 Z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) Y| ≤
          7000000 * C_dec ^ 2) := by
  have hC_pos : 0 ≤ 7000000 * C_dec ^ 2 := by positivity
  let F : Vec4 → ℝ := fun Z => seedG4 Z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  rcases le_or_gt (radSq4 Y) 3 with hle | hgt
  · have hmem : Y ∈ {Z : Vec4 | radSq4 Z < (441 / 100 : ℝ)} := by
      change radSq4 Y < 441 / 100; linarith
    have hev0 : F =ᶠ[𝓝 Y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_radSq4_lt_core.mem_nhds hmem) fun Z hZ => by
        dsimp only [F]
        rw [congr_fun (congr_fun (seedG4_eq_one_of_radSq4_le (le_of_lt hZ)) i) j, sub_self]
    have hF0 : F Y = 0 := hev0.self_of_nhds
    have hF1 : ∀ d : Dir4, pderiv4 d F Y = 0 :=
      fun d => pderiv4_eq_zero_of_eventuallyEq_const d hev0
    have hF2 : ∀ d1 d2 : Dir4, pderiv4 d2 (pderiv4 d1 F) Y = 0 := by
      intro d1 d2
      have hev1 : pderiv4 d1 F =ᶠ[𝓝 Y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_radSq4_lt_core.mem_nhds hmem) fun Z hZ => by
          have hevZ : F =ᶠ[𝓝 Z] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (isOpen_radSq4_lt_core.mem_nhds hZ) fun W hW => by
              dsimp only [F]
              rw [congr_fun (congr_fun (seedG4_eq_one_of_radSq4_le (le_of_lt hW)) i) j, sub_self]
          exact pderiv4_eq_zero_of_eventuallyEq_const d1 hevZ
      exact pderiv4_eq_zero_of_eventuallyEq_const d2 hev1
    refine ⟨?_, fun d => ?_, fun d1 d2 => ?_⟩
    · change wtG Y * |F Y| ≤ _; rw [hF0, abs_zero, mul_zero]; exact hC_pos
    · change wtG Y * (1 + rad4 Y) * |pderiv4 d F Y| ≤ _
      rw [hF1 d, abs_zero, mul_zero]; exact hC_pos
    · change wtG Y * (1 + rad4 Y) ^ 2 * |pderiv4 d2 (pderiv4 d1 F) Y| ≤ _
      rw [hF2 d1 d2, abs_zero, mul_zero]; exact hC_pos
  · set Q := radSq4 Y
    set r := rad4 Y
    set t := tauRaw Q
    set E := C_dec ^ 2 * Real.exp (-αG * t)
    have hr1 : 1 < r := rad4_gt_one_of_three_lt hgt
    have hr_pos : 0 < r := by linarith
    have hQ_pos : 0 < Q := by linarith
    have hr_sq : r ^ 2 = Q := sq_rad4 Y
    have h1r_le : 1 + r ≤ 2 * r := by linarith
    have h1r_sq_le : (1 + r) ^ 2 ≤ 4 * Q := by
      calc (1 + r) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1r_le 2
        _ = 4 * r ^ 2 := by ring
        _ = 4 * Q := by rw [hr_sq]
    have hwG := hwt_bound hgt
    have hE_wt : wtG Y * E ≤ 5 * C_dec ^ 2 := by
      calc wtG Y * (C_dec ^ 2 * Real.exp (-αG * t))
          = C_dec ^ 2 * (wtG Y * Real.exp (-αG * t)) := by ring
        _ ≤ C_dec ^ 2 * 5 := mul_le_mul_of_nonneg_left hwG (by positivity)
        _ = 5 * C_dec ^ 2 := by ring
    obtain ⟨hp0, hp1, hp2⟩ := phiG_bounds_of_three_lt hC_le hC1 hdecW hgt
    let u : Vec4 → ℝ := fun Z => phiG (radSq4 Z)
    let v : Vec4 → ℝ := fun Z => coord4 (Sum.inl i) Z * coord4 (Sum.inl j) Z
    have hF_eq : F = fun Z => u Z * v Z := by
      ext Z
      dsimp only [F, u, v, seedG4, coord4]
      simp only [Matrix.of_apply, Matrix.one_apply]
      ring
    have hu_cd2 : ContDiff ℝ 2 u :=
      (contDiff_phiG.comp contDiff_radSq4).of_le (by simp)
    have hv_cd2 : ContDiff ℝ 2 v :=
      (contDiff_coord4 (Sum.inl i)).mul (contDiff_coord4 (Sum.inl j))
    have hu_diff : DifferentiableAt ℝ u Y :=
      (hu_cd2.of_le one_le_two).differentiable one_ne_zero Y
    have hv_diff : DifferentiableAt ℝ v Y :=
      (hv_cd2.of_le one_le_two).differentiable one_ne_zero Y
    have hv0 : |v Y| ≤ Q := by
      dsimp only [v]
      rw [abs_mul, ← hr_sq, sq]
      exact mul_le_mul (abs_coord4_le_rad4 _ Y) (abs_coord4_le_rad4 _ Y)
        (abs_nonneg _) (le_of_lt hr_pos)
    have hv1 : ∀ d : Dir4, |pderiv4 d v Y| ≤ 2 * r := by
      intro d
      dsimp only [v]
      rw [pderiv4_mul d ((contDiff_coord4 (n := 1) _).differentiable one_ne_zero Y)
            ((contDiff_coord4 (n := 1) _).differentiable one_ne_zero Y),
          pderiv4_coord4, pderiv4_coord4]
      exact abs_coord4_weighted_add_le i j _ _ (abs_ite_one_zero_le _) (abs_ite_one_zero_le _) Y
    have hv2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 v) Y| ≤ 2 := by
      intro d1 d2
      dsimp only [v]
      rw [pderiv4_two_mul d1 d2 (contDiff_coord4 _) (contDiff_coord4 _) Y,
          pderiv4_two_coord4, pderiv4_two_coord4,
          pderiv4_coord4, pderiv4_coord4, pderiv4_coord4, pderiv4_coord4]
      simp only [mul_zero, zero_mul, zero_add, add_zero]
      split_ifs <;> norm_num
    have hu0 : |u Y| ≤ 2 * E / Q := by
      dsimp only [u, E, Q, t]
      convert hp0 using 1; ring
    have hu1 : ∀ d : Dir4, |pderiv4 d u Y| ≤ 8 * r * E / Q ^ 2 := by
      intro d
      have hb := abs_pderiv4_comp_radSq4_le d (contDiff_phiG.of_le (by simp)) Y
      calc |pderiv4 d u Y|
          ≤ 2 * r * |deriv phiG Q| := hb
        _ ≤ 2 * r * (4 * (C_dec ^ 2 * Real.exp (-αG * t)) / Q ^ 2) := by
            gcongr; convert hp1 using 1; ring
        _ = 8 * r * E / Q ^ 2 := by dsimp only [E]; ring
    have hu2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 u) Y| ≤ 68 * E / Q ^ 2 := by
      intro d1 d2
      have hb := abs_pderiv4_two_comp_radSq4_le d1 d2 (contDiff_phiG.of_le (by simp)) Y
      have hp1' : |deriv phiG Q| ≤ 4 * E / Q ^ 2 := by convert hp1 using 1; dsimp only [E]; ring
      have hp2' : |deriv (deriv phiG) Q| ≤ 15 * E / Q ^ 3 := by
        convert hp2 using 1; dsimp only [E]; ring
      calc |pderiv4 d2 (pderiv4 d1 u) Y|
          ≤ 4 * Q * |deriv (deriv phiG) Q| + 2 * |deriv phiG Q| := hb
        _ ≤ 4 * Q * (15 * E / Q ^ 3) + 2 * (4 * E / Q ^ 2) := by gcongr
        _ = 68 * E / Q ^ 2 := by field_simp [ne_of_gt hQ_pos]; ring
    refine ⟨?_, fun d => ?_, fun d1 d2 => ?_⟩
    · change wtG Y * |F Y| ≤ _
      rw [hF_eq]
      dsimp only
      rw [abs_mul]
      have hprod : |u Y| * |v Y| ≤ 2 * E := by
        calc |u Y| * |v Y| ≤ (2 * E / Q) * Q :=
              mul_le_mul hu0 hv0 (abs_nonneg _) (by positivity)
          _ = 2 * E := div_mul_cancel₀ _ (ne_of_gt hQ_pos)
      calc wtG Y * (|u Y| * |v Y|)
          ≤ wtG Y * (2 * E) :=
            mul_le_mul_of_nonneg_left hprod (hwt_nn Y)
        _ = 2 * (wtG Y * E) := by ring
        _ ≤ 2 * (5 * C_dec ^ 2) := by linarith
        _ ≤ 7000000 * C_dec ^ 2 := by nlinarith
    · change wtG Y * (1 + r) * |pderiv4 d F Y| ≤ _
      rw [hF_eq, pderiv4_mul d hu_diff hv_diff]
      have h1 : |u Y * pderiv4 d v Y + pderiv4 d u Y * v Y| ≤ 12 * E / r := by
        have htri := abs_add_le (u Y * pderiv4 d v Y) (pderiv4 d u Y * v Y)
        rw [abs_mul, abs_mul] at htri
        have p1 : |u Y| * |pderiv4 d v Y| ≤ (2 * E / Q) * (2 * r) :=
          mul_le_mul hu0 (hv1 d) (abs_nonneg _) (by positivity)
        have p2 : |pderiv4 d u Y| * |v Y| ≤ (8 * r * E / Q ^ 2) * Q :=
          mul_le_mul (hu1 d) hv0 (abs_nonneg _) (by positivity)
        have hsum : (2 * E / Q) * (2 * r) + (8 * r * E / Q ^ 2) * Q = 12 * E / r := by
          rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
        linarith
      have h2 : (1 + r) * |u Y * pderiv4 d v Y + pderiv4 d u Y * v Y| ≤ 24 * E := by
        calc (1 + r) * |u Y * pderiv4 d v Y + pderiv4 d u Y * v Y|
            ≤ (2 * r) * (12 * E / r) :=
              mul_le_mul h1r_le h1 (abs_nonneg _) (by positivity)
          _ = 24 * E := by field_simp [ne_of_gt hr_pos]; ring
      calc wtG Y * (1 + r) * |u Y * pderiv4 d v Y + pderiv4 d u Y * v Y|
          = wtG Y * ((1 + r) * |u Y * pderiv4 d v Y + pderiv4 d u Y * v Y|) := by ring
        _ ≤ wtG Y * (24 * E) :=
            mul_le_mul_of_nonneg_left h2 (hwt_nn Y)
        _ = 24 * (wtG Y * E) := by ring
        _ ≤ 24 * (5 * C_dec ^ 2) := by linarith
        _ ≤ 7000000 * C_dec ^ 2 := by nlinarith
    · change wtG Y * (1 + r) ^ 2 * |pderiv4 d2 (pderiv4 d1 F) Y| ≤ _
      rw [hF_eq, pderiv4_two_mul d1 d2 hu_cd2 hv_cd2 Y]
      have h1 : |u Y * pderiv4 d2 (pderiv4 d1 v) Y + pderiv4 d2 u Y * pderiv4 d1 v Y +
          pderiv4 d1 u Y * pderiv4 d2 v Y + pderiv4 d2 (pderiv4 d1 u) Y * v Y| ≤
          104 * E / Q := by
        have t1 := abs_add_le
          (u Y * pderiv4 d2 (pderiv4 d1 v) Y + pderiv4 d2 u Y * pderiv4 d1 v Y +
            pderiv4 d1 u Y * pderiv4 d2 v Y)
          (pderiv4 d2 (pderiv4 d1 u) Y * v Y)
        have t2 := abs_add_le
          (u Y * pderiv4 d2 (pderiv4 d1 v) Y + pderiv4 d2 u Y * pderiv4 d1 v Y)
          (pderiv4 d1 u Y * pderiv4 d2 v Y)
        have t3 := abs_add_le
          (u Y * pderiv4 d2 (pderiv4 d1 v) Y)
          (pderiv4 d2 u Y * pderiv4 d1 v Y)
        rw [abs_mul] at t1 t2
        rw [abs_mul, abs_mul] at t3
        have p1 : |u Y| * |pderiv4 d2 (pderiv4 d1 v) Y| ≤ (2 * E / Q) * 2 :=
          mul_le_mul hu0 (hv2 d1 d2) (abs_nonneg _) (by positivity)
        have p2 : |pderiv4 d2 u Y| * |pderiv4 d1 v Y| ≤ (8 * r * E / Q ^ 2) * (2 * r) :=
          mul_le_mul (hu1 d2) (hv1 d1) (abs_nonneg _) (by positivity)
        have p3 : |pderiv4 d1 u Y| * |pderiv4 d2 v Y| ≤ (8 * r * E / Q ^ 2) * (2 * r) :=
          mul_le_mul (hu1 d1) (hv1 d2) (abs_nonneg _) (by positivity)
        have p4 : |pderiv4 d2 (pderiv4 d1 u) Y| * |v Y| ≤ (68 * E / Q ^ 2) * Q :=
          mul_le_mul (hu2 d1 d2) hv0 (abs_nonneg _) (by positivity)
        have hsum : (2 * E / Q) * 2 + (8 * r * E / Q ^ 2) * (2 * r) +
            (8 * r * E / Q ^ 2) * (2 * r) + (68 * E / Q ^ 2) * Q = 104 * E / Q := by
          calc (2 * E / Q) * 2 + (8 * r * E / Q ^ 2) * (2 * r) +
                (8 * r * E / Q ^ 2) * (2 * r) + (68 * E / Q ^ 2) * Q
              = (4 * E / Q) + (32 * r ^ 2 * E / Q ^ 2) + (68 * E * Q / Q ^ 2) := by ring
            _ = (4 * E / Q) + (32 * Q * E / Q ^ 2) + (68 * E * Q / Q ^ 2) := by rw [hr_sq]
            _ = 104 * E / Q := by field_simp [ne_of_gt hQ_pos]; ring
        linarith
      have h2 : (1 + r) ^ 2 *
          |u Y * pderiv4 d2 (pderiv4 d1 v) Y + pderiv4 d2 u Y * pderiv4 d1 v Y +
            pderiv4 d1 u Y * pderiv4 d2 v Y + pderiv4 d2 (pderiv4 d1 u) Y * v Y| ≤
          416 * E := by
        calc (1 + r) ^ 2 * _
            ≤ (4 * Q) * (104 * E / Q) :=
              mul_le_mul h1r_sq_le h1 (abs_nonneg _) (by positivity)
          _ = 416 * E := by field_simp [ne_of_gt hQ_pos]; ring
      calc wtG Y * (1 + r) ^ 2 * _
          = wtG Y * ((1 + r) ^ 2 * _) := by ring
        _ ≤ wtG Y * (416 * E) :=
            mul_le_mul_of_nonneg_left h2 (hwt_nn Y)
        _ = 416 * (wtG Y * E) := by ring
        _ ≤ 416 * (5 * C_dec ^ 2) := by linarith
        _ ≤ 7000000 * C_dec ^ 2 := by nlinarith

private def BoundedC1 (f : ℝ → ℝ) (A B : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ t : ℝ, |f t| ≤ A) ∧ (∀ t : ℝ, |deriv f t| ≤ B)

private lemma boundedC1_const (c : ℝ) : BoundedC1 (fun _ => c) |c| 0 :=
  ⟨contDiff_const, fun _ => le_rfl, fun _ => by simp⟩

private lemma BoundedC1.neg {f : ℝ → ℝ} {A B : ℝ} (hf : BoundedC1 f A B) :
    BoundedC1 (fun t => -f t) A B :=
  ⟨hf.1.neg, fun t => by rw [abs_neg]; exact hf.2.1 t, fun t => by
    have hd : deriv (fun s => -f s) t = -deriv f t :=
      (hasDerivAt_of_contDiff_top hf.1 t).neg.deriv
    rw [hd, abs_neg]; exact hf.2.2 t⟩

private lemma BoundedC1.add {f g : ℝ → ℝ} {A1 B1 A2 B2 : ℝ}
    (hf : BoundedC1 f A1 B1) (hg : BoundedC1 g A2 B2) :
    BoundedC1 (fun t => f t + g t) (A1 + A2) (B1 + B2) :=
  ⟨hf.1.add hg.1,
   fun t => (abs_add_le _ _).trans (add_le_add (hf.2.1 t) (hg.2.1 t)),
   fun t => by
    have hd : deriv (fun s => f s + g s) t = deriv f t + deriv g t :=
      ((hasDerivAt_of_contDiff_top hf.1 t).add (hasDerivAt_of_contDiff_top hg.1 t)).deriv
    rw [hd]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.2 t) (hg.2.2 t))⟩

private lemma BoundedC1.sub {f g : ℝ → ℝ} {A1 B1 A2 B2 : ℝ}
    (hf : BoundedC1 f A1 B1) (hg : BoundedC1 g A2 B2) :
    BoundedC1 (fun t => f t - g t) (A1 + A2) (B1 + B2) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma BoundedC1.mul {f g : ℝ → ℝ} {A1 B1 A2 B2 : ℝ}
    (hf : BoundedC1 f A1 B1) (hg : BoundedC1 g A2 B2) :
    BoundedC1 (fun t => f t * g t) (A1 * A2) (A1 * B2 + B1 * A2) := by
  have hA1 : 0 ≤ A1 := le_trans (abs_nonneg _) (hf.2.1 0)
  refine ⟨hf.1.mul hg.1,
    fun t => by
      rw [abs_mul]
      exact mul_le_mul (hf.2.1 t) (hg.2.1 t) (abs_nonneg _) hA1,
    fun t => ?_⟩
  have hd : deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t :=
    ((hasDerivAt_of_contDiff_top hf.1 t).mul (hasDerivAt_of_contDiff_top hg.1 t)).deriv
  rw [hd]
  have htri := abs_add_le (deriv f t * g t) (f t * deriv g t)
  rw [abs_mul, abs_mul] at htri
  have p1 : |deriv f t| * |g t| ≤ B1 * A2 :=
    mul_le_mul (hf.2.2 t) (hg.2.1 t) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hf.2.2 0))
  have p2 : |f t| * |deriv g t| ≤ A1 * B2 :=
    mul_le_mul (hf.2.1 t) (hg.2.2 t) (abs_nonneg _) hA1
  linarith

private lemma BoundedC1.div_const {f : ℝ → ℝ} {A B : ℝ} (hf : BoundedC1 f A B)
    (c : ℝ) (hc : 0 < c) :
    BoundedC1 (fun t => f t / c) (A / c) (B / c) :=
  ⟨hf.1.div_const c,
   fun t => by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hf.2.1 t) (le_of_lt hc),
   fun t => by
    have hd : deriv (fun s => f s / c) t = deriv f t / c :=
      ((hasDerivAt_of_contDiff_top hf.1 t).div_const c).deriv
    rw [hd, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hf.2.2 t) (le_of_lt hc)⟩

private lemma BoundedC1.mono {f : ℝ → ℝ} {A B A' B' : ℝ}
    (hf : BoundedC1 f A B) (hA : A ≤ A') (hB : B ≤ B') :
    BoundedC1 f A' B' :=
  ⟨hf.1, fun t => (hf.2.1 t).trans hA, fun t => (hf.2.2 t).trans hB⟩

private lemma primitives_boundedC1 :
    BoundedC1 P.sigma 3 (4 * P.C_ode) ∧
    BoundedC1 seedU 3 (4 * P.C_ode) ∧
    BoundedC1 seedInvSqrtW 3 (4 * P.C_ode) ∧
    BoundedC1 P.pi 21 (4 * P.C_ode) ∧
    BoundedC1 P.tFn 3 (4 * P.C_ode) ∧
    BoundedC1 P.rho 3 (4 * P.C_ode) := by
  have hC1 := P.C_ode_ge_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨P.contDiff_sigma, P.sigma_abs_le, fun t => by linarith [(P.C_ode_deriv t).1]⟩
  · refine ⟨contDiff_seedU, fun t => ?_, fun t => ?_⟩
    · unfold seedU
      have hw := (P.w_bounds t).1
      have hpos := seedW_pos t
      rw [abs_inv, abs_of_pos hpos, inv_le_comm₀ hpos (by norm_num)]; linarith
    · have hd : deriv seedU t = -deriv P.w t / (P.w t) ^ 2 :=
        ((hasDerivAt_of_contDiff_top P.contDiff_w t).inv (seedW_ne_zero t)).deriv
      rw [hd, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (seedW_pos t)),
          div_le_iff₀ (sq_pos_of_pos (seedW_pos t))]
      have hsq : (1 / 4 : ℝ) ≤ (P.w t) ^ 2 := by nlinarith [(P.w_bounds t).1]
      nlinarith [(P.C_ode_deriv t).2.1]
  · refine ⟨contDiff_seedInvSqrtW, fun t => ?_, fun t => ?_⟩
    · unfold seedInvSqrtW
      have hsq_pos := sqrt_seedW_pos t
      have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (P.w t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [(P.w_bounds t).1])
      rw [abs_inv, abs_of_pos hsq_pos, inv_le_comm₀ hsq_pos (by norm_num)]; linarith
    · have hsq_pos := sqrt_seedW_pos t
      have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (P.w t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [(P.w_bounds t).1])
      have hd : deriv seedInvSqrtW t =
          -deriv (fun s => Real.sqrt (P.w s)) t / (Real.sqrt (P.w t)) ^ 2 :=
        ((hasDerivAt_of_contDiff_top contDiff_sqrt_seedW t).inv (ne_of_gt hsq_pos)).deriv
      rw [hd, deriv_sqrt_seedW t]
      have hsimp : -(deriv P.w t / (2 * Real.sqrt (P.w t))) / (Real.sqrt (P.w t)) ^ 2 =
          -deriv P.w t / (2 * (Real.sqrt (P.w t)) ^ 3) := by
        field_simp [ne_of_gt hsq_pos]
      rw [hsimp, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (Real.sqrt (P.w t)) ^ 3),
          div_le_iff₀ (by positivity : 0 < 2 * (Real.sqrt (P.w t)) ^ 3)]
      have hcu : (1 / 8 : ℝ) ≤ (Real.sqrt (P.w t)) ^ 3 := by nlinarith
      nlinarith [(P.C_ode_deriv t).2.1]
  · exact ⟨P.contDiff_pi, P.pi_abs_le, fun t => by linarith [(P.C_ode_deriv t).2.2.1]⟩
  · exact ⟨P.contDiff_tFn, P.tFn_abs_le, fun t => by linarith [(P.C_ode_deriv t).2.2.2.1]⟩
  · exact ⟨P.contDiff_rho, P.rho_abs_le, fun t => by linarith [(P.C_ode_deriv t).2.2.2.2]⟩

private def seedL_X (t : ℝ) : ℝ := seedInvSqrtW t * P.tFn t
private def seedL_S2 (t : ℝ) : ℝ := 2 * P.rho t
private def seedL_Pt (t : ℝ) : ℝ :=
  (P.sigma t - 3 + 3 * seedL_X t) * P.pi t + 2 * seedL_X t - 2 * (P.tFn t * P.tFn t)
private def seedL_A0 (t : ℝ) : ℝ :=
  (seedL_Pt t - (-P.sigma t) + P.pi t - 1 + seedL_X t) / 2
private def seedL_A2 (t : ℝ) : ℝ := (-P.sigma t + 1 - 3 * seedL_X t) / 2

private def seedL0 (t : ℝ) : ℝ := (P.pi t - 1 + seedL_S2 t) / 2
private def seedL1 (t : ℝ) : ℝ := (1 - seedL_S2 t) / 2
private def seedL2 (t : ℝ) : ℝ := seedU t * seedL_A0 t - seedL0 t
private def seedL3 (t : ℝ) : ℝ := seedU t * seedL_A2 t + 2 * seedL_X t - seedL_S2 t - seedL1 t
private def seedL4 (t : ℝ) : ℝ := -seedL_S2 t
private def seedL5 (t : ℝ) : ℝ := seedL_S2 t - seedL_X t

private lemma seedL_all_boundedC1 :
    BoundedC1 seedL0 1500 (5000 * P.C_ode) ∧
    BoundedC1 seedL1 1500 (5000 * P.C_ode) ∧
    BoundedC1 seedL2 1500 (5000 * P.C_ode) ∧
    BoundedC1 seedL3 1500 (5000 * P.C_ode) ∧
    BoundedC1 seedL4 1500 (5000 * P.C_ode) ∧
    BoundedC1 seedL5 1500 (5000 * P.C_ode) := by
  obtain ⟨hSig, hU, hIS, hPi, hT, hRho⟩ := primitives_boundedC1
  have hC_nn : 0 ≤ P.C_ode := le_trans zero_le_one P.C_ode_ge_one
  have hX : BoundedC1 seedL_X 9 (24 * P.C_ode) :=
    (hIS.mul hT).mono (by norm_num) (by linarith)
  have hS2 : BoundedC1 seedL_S2 6 (8 * P.C_ode) :=
    ((boundedC1_const 2).mul hRho).mono (by norm_num) (by norm_num; linarith)
  have hPt : BoundedC1 seedL_Pt 800 (1900 * P.C_ode) := by
    have p1 := ((hSig.sub (boundedC1_const 3)).add ((boundedC1_const 3).mul hX)).mul hPi
    have p2 := (boundedC1_const 2).mul hX
    have p3 := (boundedC1_const 2).mul (hT.mul hT)
    exact ((p1.add p2).sub p3).mono (by norm_num) (by norm_num; linarith)
  have hA0 : BoundedC1 seedL_A0 450 (1000 * P.C_ode) :=
    (((((hPt.sub hSig.neg).add hPi).sub (boundedC1_const 1)).add hX).div_const 2 two_pos).mono
      (by norm_num) (by norm_num; linarith)
  have hA2 : BoundedC1 seedL_A2 20 (40 * P.C_ode) :=
    (((hSig.neg.add (boundedC1_const 1)).sub ((boundedC1_const 3).mul hX)).div_const 2 two_pos).mono
      (by norm_num) (by norm_num; linarith)
  have hL0 : BoundedC1 seedL0 20 (10 * P.C_ode) :=
    (((hPi.sub (boundedC1_const 1)).add hS2).div_const 2 two_pos).mono
      (by norm_num) (by norm_num; linarith)
  have hL1 : BoundedC1 seedL1 4 (4 * P.C_ode) :=
    (((boundedC1_const 1).sub hS2).div_const 2 two_pos).mono
      (by norm_num) (by norm_num; linarith)
  refine ⟨hL0.mono (by norm_num) (by linarith),
    hL1.mono (by norm_num) (by linarith),
    ((hU.mul hA0).sub hL0).mono (by norm_num) (by linarith),
    ((((hU.mul hA2).add ((boundedC1_const 2).mul hX)).sub hS2).sub hL1).mono
      (by norm_num) (by norm_num; linarith),
    hS2.neg.mono (by norm_num) (by linarith),
    (hS2.sub hX).mono (by norm_num) (by linarith)⟩

private lemma psi_bound_of_seedS1_mul_div_pow {αK C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hdecK : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.s1 t| ≤ C_dec * Real.exp (-αK * t) ∧
      |deriv P.s1 t| ≤ C_dec * Real.exp (-αK * t))
    {psi L : ℝ → ℝ} (k : ℕ) (hk : k ≤ 2)
    (hL : BoundedC1 L 1500 (5000 * P.C_ode))
    (hpsi : ∀ s ∈ Ioi (2 : ℝ), psi s = (P.s1 (tauRaw s) * L (tauRaw s)) / s ^ k)
    {Q : ℝ} (hQ : (3 : ℝ) < Q) :
    |psi Q| ≤ 1500 * (C_dec ^ 2 * Real.exp (-αK * tauRaw Q)) / Q ^ k ∧
    |deriv psi Q| ≤
      6500 * (C_dec ^ 2 * Real.exp (-αK * tauRaw Q)) / Q ^ (k + 1) := by
  have hQ0 : 0 < Q := by linarith
  have hQ2 : (2 : ℝ) < Q := by linarith
  set t := tauRaw Q
  set EK := C_dec ^ 2 * Real.exp (-αK * t)
  have hC_le_sq : C_dec ≤ C_dec ^ 2 := by nlinarith
  have hCEK : C_dec * Real.exp (-αK * t) ≤ EK :=
    mul_le_mul_of_nonneg_right hC_le_sq (le_of_lt (Real.exp_pos _))
  obtain ⟨hS0, hdS⟩ := hdecK (tauRaw_ge_neg_one hQ)
  let N : ℝ → ℝ := fun u => P.s1 u * L u
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) N := P.contDiff_s1.mul hL.1
  have hN0 : |N t| ≤ 1500 * EK := by
    dsimp only [N]
    rw [abs_mul]
    calc |P.s1 t| * |L t|
        ≤ EK * 1500 := mul_le_mul (hS0.trans hCEK) (hL.2.1 t) (abs_nonneg _) (by dsimp only [EK]; positivity)
      _ = 1500 * EK := by ring
  have hdN : |deriv N t| ≤ 6500 * EK := by
    have hd_eq : deriv N t = deriv P.s1 t * L t + P.s1 t * deriv L t :=
      ((hasDerivAt_of_contDiff_top P.contDiff_s1 t).mul
        (hasDerivAt_of_contDiff_top hL.1 t)).deriv
    rw [hd_eq]
    have htri := abs_add_le (deriv P.s1 t * L t) (P.s1 t * deriv L t)
    rw [abs_mul, abs_mul] at htri
    have p1 : |deriv P.s1 t| * |L t| ≤ 1500 * EK := by
      calc |deriv P.s1 t| * |L t|
          ≤ EK * 1500 := mul_le_mul (hdS.trans hCEK) (hL.2.1 t) (abs_nonneg _) (by dsimp only [EK]; positivity)
        _ = 1500 * EK := by ring
    have hdL_le : |deriv L t| ≤ 5000 * C_dec :=
      (hL.2.2 t).trans (mul_le_mul_of_nonneg_left hC_le (by norm_num))
    have p2 : |P.s1 t| * |deriv L t| ≤ 5000 * EK := by
      dsimp only [EK]
      calc |P.s1 t| * |deriv L t|
          ≤ (C_dec * Real.exp (-αK * t)) * (5000 * C_dec) :=
            mul_le_mul hS0 hdL_le (abs_nonneg _) (by positivity)
        _ = 5000 * (C_dec ^ 2 * Real.exp (-αK * t)) := by ring
    linarith
  have hval : |psi Q| ≤ 1500 * EK / Q ^ k := by
    rw [hpsi Q hQ2, abs_div, abs_of_pos (pow_pos hQ0 k)]
    exact div_le_div_of_nonneg_right hN0 (le_of_lt (pow_pos hQ0 k))
  let psiRaw : ℝ → ℝ := fun s => N (tauRaw s) / s ^ k
  have hev : psi =ᶠ[𝓝 Q] psiRaw :=
    Filter.eventually_of_mem (Ioi_mem_nhds hQ2) fun s hs => hpsi s hs
  have hderiv_raw : HasDerivAt psiRaw
      ((deriv N t - 2 * (k : ℝ) * N t) / (2 * Q ^ (k + 1))) Q := by
    have hf : HasDerivAt (fun s => N (tauRaw s)) (deriv N (tauRaw Q) * (2 * Q)⁻¹) Q :=
      (hasDerivAt_of_contDiff_top hN_cd (tauRaw Q)).comp Q (hasDerivAt_tauRaw hQ0)
    rcases k with _ | k'
    · have hfn : psiRaw = fun s => N (tauRaw s) := by
        ext s; simp [psiRaw]
      rw [hfn]
      exact hf.congr_deriv (by simp; ring)
    · have hpow : HasDerivAt (fun s : ℝ => s ^ (k' + 1))
          (((k' + 1 : ℕ) : ℝ) * Q ^ k') Q := by
        simpa using hasDerivAt_pow (k' + 1) Q
      have hq : HasDerivAt psiRaw
          ((deriv N t * (2 * Q)⁻¹ * Q ^ (k' + 1) -
            N t * (((k' + 1 : ℕ) : ℝ) * Q ^ k')) / (Q ^ (k' + 1)) ^ 2) Q :=
        hf.div hpow (pow_ne_zero (k' + 1) (ne_of_gt hQ0))
      exact hq.congr_deriv (by push_cast; field_simp [ne_of_gt hQ0]; ring)
  have hd_val : |deriv psi Q| ≤ 6500 * EK / Q ^ (k + 1) := by
    rw [(hderiv_raw.congr_of_eventuallyEq hev).deriv, abs_div,
        abs_of_pos (by positivity : 0 < 2 * Q ^ (k + 1)),
        div_le_div_iff₀ (by positivity : 0 < 2 * Q ^ (k + 1)) (pow_pos hQ0 (k + 1))]
    have hk_le : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have ha2 : |(2 : ℝ)| = 2 := by norm_num
    have hak : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    have hnum : |deriv N t - 2 * (k : ℝ) * N t| ≤ 12500 * EK := by
      have hsub := abs_sub (deriv N t) (2 * (k : ℝ) * N t)
      rw [abs_mul, abs_mul, ha2, hak] at hsub
      have hm : (k : ℝ) * |N t| ≤ 2 * (1500 * EK) :=
        mul_le_mul hk_le hN0 (abs_nonneg _) zero_le_two
      linarith
    have hEK_nn : 0 ≤ EK := by dsimp only [EK]; positivity
    nlinarith [pow_pos hQ0 (k + 1)]
  exact ⟨hval, hd_val⟩

private lemma psi_all_bounds {αK C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hdecK : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.s1 t| ≤ C_dec * Real.exp (-αK * t) ∧
      |deriv P.s1 t| ≤ C_dec * Real.exp (-αK * t))
    {Q : ℝ} (hQ : (3 : ℝ) < Q) :
    (let EK := C_dec ^ 2 * Real.exp (-αK * tauRaw Q)
     (|psi0 Q| ≤ 1500 * EK ∧ |deriv psi0 Q| ≤ 6500 * EK / Q) ∧
     (|psi1 Q| ≤ 1500 * EK / Q ∧ |deriv psi1 Q| ≤ 6500 * EK / Q ^ 2) ∧
     (|psi2 Q| ≤ 1500 * EK / Q ∧ |deriv psi2 Q| ≤ 6500 * EK / Q ^ 2) ∧
     (|psi3 Q| ≤ 1500 * EK / Q ^ 2 ∧ |deriv psi3 Q| ≤ 6500 * EK / Q ^ 3) ∧
     (|psi4 Q| ≤ 1500 * EK ∧ |deriv psi4 Q| ≤ 6500 * EK / Q) ∧
     (|psi5 Q| ≤ 1500 * EK / Q ∧ |deriv psi5 Q| ≤ 6500 * EK / Q ^ 2)) := by
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5⟩ := seedL_all_boundedC1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 0 (by norm_num) hL0 (fun s hs => by
      unfold psi0 seedE0 seedP seedS2 seedL0 seedL_S2
      rw [tauOfQ_eq_tauRaw (le_of_lt hs)]; ring) hQ
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 1 (by norm_num) hL1 (fun s hs => by
      unfold psi1 seedE2 seedS2 seedL1 seedL_S2
      rw [qReg_eq_self (le_of_lt hs), tauOfQ_eq_tauRaw (le_of_lt hs), pow_one]; ring) hQ
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 1 (by norm_num) hL2 (fun s hs => by
      unfold psi2 seedA0 seedE0 seedPt seedS1t seedP seedBfn seedS2 seedX
        seedL2 seedL_A0 seedL0 seedL_Pt seedL_X seedL_S2
      rw [qReg_eq_self (le_of_lt hs), tauOfQ_eq_tauRaw (le_of_lt hs), pow_one]; ring) hQ
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 2 (by norm_num) hL3 (fun s hs => by
      unfold psi3 seedA2 seedE2 seedS1t seedBfn seedS2 seedX
        seedL3 seedL_A2 seedL1 seedL_X seedL_S2
      rw [qReg_eq_self (le_of_lt hs), tauOfQ_eq_tauRaw (le_of_lt hs)]; ring) hQ
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 0 (by norm_num) hL4 (fun s hs => by
      unfold psi4 seedS2 seedL4 seedL_S2
      rw [tauOfQ_eq_tauRaw (le_of_lt hs)]; ring) hQ
  · simpa using psi_bound_of_seedS1_mul_div_pow hC_le hC1 hdecK 1 (by norm_num) hL5 (fun s hs => by
      unfold psi5 seedS2 seedBfn seedX seedL5 seedL_S2 seedL_X
      rw [qReg_eq_self (le_of_lt hs), tauOfQ_eq_tauRaw (le_of_lt hs), pow_one]; ring) hQ

private lemma term_K4_bound {psi Pfn : Vec4 → ℝ} {Y : Vec4} (d : Dir4) {EK r : ℝ}
    (hr : 0 < r) (hEK : 0 ≤ EK)
    {cP cdP cPsi cdPsi : ℝ} (hcPsi : 0 ≤ cPsi) (hcdPsi : 0 ≤ cdPsi)
    (hpsi_d : DifferentiableAt ℝ psi Y) (hP_d : DifferentiableAt ℝ Pfn Y)
    (hpsi0 : |psi Y| ≤ cPsi * EK)
    (hpsi1 : |pderiv4 d psi Y| ≤ cdPsi * EK / r)
    (hP0 : |Pfn Y| ≤ cP)
    (hP1 : |pderiv4 d Pfn Y| ≤ cdP / r) :
    |psi Y * Pfn Y| ≤ (cPsi * cP) * EK ∧
    |pderiv4 d (fun Z => psi Z * Pfn Z) Y| ≤ (cPsi * cdP + cdPsi * cP) * EK / r := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    calc |psi Y| * |Pfn Y|
        ≤ (cPsi * EK) * cP := mul_le_mul hpsi0 hP0 (abs_nonneg _) (by positivity)
      _ = (cPsi * cP) * EK := by ring
  · rw [pderiv4_mul d hpsi_d hP_d]
    have htri := abs_add_le (psi Y * pderiv4 d Pfn Y) (pderiv4 d psi Y * Pfn Y)
    rw [abs_mul, abs_mul] at htri
    have p1 : |psi Y| * |pderiv4 d Pfn Y| ≤ (cPsi * EK) * (cdP / r) :=
      mul_le_mul hpsi0 hP1 (abs_nonneg _) (by positivity)
    have p2 : |pderiv4 d psi Y| * |Pfn Y| ≤ (cdPsi * EK / r) * cP :=
      mul_le_mul hpsi1 hP0 (abs_nonneg _) (by positivity)
    have hsum : (cPsi * EK) * (cdP / r) + (cdPsi * EK / r) * cP =
        (cPsi * cdP + cdPsi * cP) * EK / r := by
      field_simp [ne_of_gt hr]
    linarith

private lemma abs_sum6_le {a0 a1 a2 a3 a4 a5 M : ℝ}
    (h0 : |a0| ≤ M) (h1 : |a1| ≤ M) (h2 : |a2| ≤ M)
    (h3 : |a3| ≤ M) (h4 : |a4| ≤ M) (h5 : |a5| ≤ M) :
    |a0 + a1 + a2 + a3 + a4 + a5| ≤ 6 * M := by
  have t1 := abs_add_le (a0 + a1 + a2 + a3 + a4) a5
  have t2 := abs_add_le (a0 + a1 + a2 + a3) a4
  have t3 := abs_add_le (a0 + a1 + a2) a3
  have t4 := abs_add_le (a0 + a1) a2
  have t5 := abs_add_le a0 a1
  linarith

private lemma abs_pderiv4_sum6_le (d : Dir4) {f0 f1 f2 f3 f4 f5 : Vec4 → ℝ} {Y : Vec4} {M : ℝ}
    (hd0 : DifferentiableAt ℝ f0 Y) (hd1 : DifferentiableAt ℝ f1 Y)
    (hd2 : DifferentiableAt ℝ f2 Y) (hd3 : DifferentiableAt ℝ f3 Y)
    (hd4 : DifferentiableAt ℝ f4 Y) (hd5 : DifferentiableAt ℝ f5 Y)
    (hb0 : |pderiv4 d f0 Y| ≤ M) (hb1 : |pderiv4 d f1 Y| ≤ M)
    (hb2 : |pderiv4 d f2 Y| ≤ M) (hb3 : |pderiv4 d f3 Y| ≤ M)
    (hb4 : |pderiv4 d f4 Y| ≤ M) (hb5 : |pderiv4 d f5 Y| ≤ M) :
    |pderiv4 d (fun Z => f0 Z + f1 Z + f2 Z + f3 Z + f4 Z + f5 Z) Y| ≤ 6 * M := by
  rw [pderiv4_add d ((((hd0.fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4) hd5,
      pderiv4_add d (((hd0.fun_add hd1).fun_add hd2).fun_add hd3) hd4,
      pderiv4_add d ((hd0.fun_add hd1).fun_add hd2) hd3,
      pderiv4_add d (hd0.fun_add hd1) hd2,
      pderiv4_add d hd0 hd1]
  exact abs_sum6_le hb0 hb1 hb2 hb3 hb4 hb5

private lemma seedK4_weighted_decay {wtK : Vec4 → ℝ} {αK C_dec : ℝ}
    (hC_le : P.C_ode ≤ C_dec) (hC1 : (1 : ℝ) ≤ C_dec)
    (hwt_nn : ∀ Z : Vec4, 0 ≤ wtK Z)
    (hwt_core : ∀ {Z : Vec4}, radSq4 Z ≤ 3 → wtK Z ≤ 16)
    (hwt_bound : ∀ {Z : Vec4}, (3 : ℝ) < radSq4 Z →
      wtK Z * Real.exp (-αK * tauRaw (radSq4 Z)) ≤ 18)
    (hdecK : ∀ {t : ℝ}, (-1 : ℝ) ≤ t →
      |P.s1 t| ≤ C_dec * Real.exp (-αK * t) ∧
      |deriv P.s1 t| ≤ C_dec * Real.exp (-αK * t))
    (i j : Fin 3) (Y : Vec4) :
    wtK Y * |seedK4 Y i j| ≤ 7000000 * C_dec ^ 2 ∧
    ∀ d : Dir4,
      wtK Y * (1 + rad4 Y) *
        |pderiv4 d (fun Z => seedK4 Z i j) Y| ≤
          7000000 * C_dec ^ 2 := by
  rcases le_or_gt (radSq4 Y) 3 with hle | hgt
  · have hmem : Y ∈ {Z : Vec4 | radSq4 Z < (441 / 100 : ℝ)} := by
      change radSq4 Y < 441 / 100; linarith
    have hev : (fun Z => seedK4 Z i j) =ᶠ[𝓝 Y] fun _ => (P.alpha0 • kasnerMat3) i j :=
      Filter.eventually_of_mem (isOpen_radSq4_lt_core.mem_nhds hmem) fun Z hZ =>
        congr_fun (congr_fun (seedK4_eq_kasnerMat3_of_radSq4_le (le_of_lt hZ)) i) j
    refine ⟨?_, fun d => ?_⟩
    · have hval : seedK4 Y i j = (P.alpha0 • kasnerMat3) i j := hev.self_of_nhds
      rw [hval, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos P.alpha0_bounds.1]
      have hk_le := abs_kasnerMat3_le_two i j
      have hw_le := hwt_core hle
      have hα_le := P.alpha0_bounds.2
      have hkα_le : P.alpha0 * |kasnerMat3 i j| ≤ 2 * 2 :=
        mul_le_mul hα_le hk_le (abs_nonneg _) zero_le_two
      have hkα_nn : 0 ≤ P.alpha0 * |kasnerMat3 i j| :=
        mul_nonneg (le_of_lt P.alpha0_bounds.1) (abs_nonneg _)
      have hprod : wtK Y * (P.alpha0 * |kasnerMat3 i j|) ≤ 16 * 4 :=
        mul_le_mul hw_le (by linarith) hkα_nn (by norm_num)
      nlinarith
    · rw [pderiv4_eq_zero_of_eventuallyEq_const d hev, abs_zero, mul_zero]
      positivity
  · set Q := radSq4 Y
    set r := rad4 Y
    set t := tauRaw Q
    set EK := C_dec ^ 2 * Real.exp (-αK * t)
    have hEK_nn : 0 ≤ EK := by dsimp only [EK]; positivity
    have hr1 : 1 < r := rad4_gt_one_of_three_lt hgt
    have hr_pos : 0 < r := by linarith
    have hQ_pos : 0 < Q := by linarith
    have hr_sq : r ^ 2 = Q := sq_rad4 Y
    have h1r_le : 1 + r ≤ 2 * r := by linarith
    have hwK := hwt_bound hgt
    have hEK_wt : wtK Y * EK ≤ 18 * C_dec ^ 2 := by
      calc wtK Y * (C_dec ^ 2 * Real.exp (-αK * t))
          = C_dec ^ 2 * (wtK Y * Real.exp (-αK * t)) := by ring
        _ ≤ C_dec ^ 2 * 18 := mul_le_mul_of_nonneg_left hwK (by positivity)
        _ = 18 * C_dec ^ 2 := by ring
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := psi_all_bounds hC_le hC1 hdecK hgt
    let u0 : Vec4 → ℝ := fun Z => psi0 (radSq4 Z)
    let u1 : Vec4 → ℝ := fun Z => psi1 (radSq4 Z)
    let u2 : Vec4 → ℝ := fun Z => psi2 (radSq4 Z)
    let u3 : Vec4 → ℝ := fun Z => psi3 (radSq4 Z)
    let u4 : Vec4 → ℝ := fun Z => psi4 (radSq4 Z)
    let u5 : Vec4 → ℝ := fun Z => psi5 (radSq4 Z)
    let P0 : Vec4 → ℝ := fun _ => if i = j then (1 : ℝ) else 0
    let P1 : Vec4 → ℝ := fun Z =>
      (coord4 (Sum.inl 2) Z * coord4 (Sum.inl 2) Z) * (if i = j then (1 : ℝ) else 0)
    let P2 : Vec4 → ℝ := fun Z => coord4 (Sum.inl i) Z * coord4 (Sum.inl j) Z
    let P3 : Vec4 → ℝ := fun Z =>
      (coord4 (Sum.inl 2) Z * coord4 (Sum.inl 2) Z) * (coord4 (Sum.inl i) Z * coord4 (Sum.inl j) Z)
    let P4 : Vec4 → ℝ := fun _ => if i = 2 ∧ j = 2 then (1 : ℝ) else 0
    let P5 : Vec4 → ℝ := fun Z =>
      coord4 (Sum.inl 2) Z *
        (coord4 (Sum.inl i) Z * (if j = 2 then (1 : ℝ) else 0) +
         coord4 (Sum.inl j) Z * (if i = 2 then (1 : ℝ) else 0))
    have hK_eq : (fun Z => seedK4 Z i j) = fun Z =>
        u0 Z * P0 Z + u1 Z * P1 Z + u2 Z * P2 Z +
        u3 Z * P3 Z + u4 Z * P4 Z + u5 Z * P5 Z := by
      ext Z; simp only [seedK4, Matrix.of_apply, u0, u1, u2, u3, u4, u5,
        P0, P1, P2, P3, P4, P5, coord4, sq]
    have hu0_d : DifferentiableAt ℝ u0 Y :=
      ((contDiff_psi0.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hu1_d : DifferentiableAt ℝ u1 Y :=
      ((contDiff_psi1.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hu2_d : DifferentiableAt ℝ u2 Y :=
      ((contDiff_psi2.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hu3_d : DifferentiableAt ℝ u3 Y :=
      ((contDiff_psi3.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hu4_d : DifferentiableAt ℝ u4 Y :=
      ((contDiff_psi4.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hu5_d : DifferentiableAt ℝ u5 Y :=
      ((contDiff_psi5.comp contDiff_radSq4).of_le (by simp)).differentiable one_ne_zero Y
    have hc_d (k : Fin 3) : DifferentiableAt ℝ (coord4 (Sum.inl k)) Y :=
      (contDiff_coord4 (n := 1) (Sum.inl k)).differentiable one_ne_zero Y
    have hP0_d : DifferentiableAt ℝ P0 Y := differentiableAt_const _
    have hP1_d : DifferentiableAt ℝ P1 Y :=
      ((hc_d 2).fun_mul (hc_d 2)).fun_mul (differentiableAt_const _)
    have hP2_d : DifferentiableAt ℝ P2 Y := (hc_d i).fun_mul (hc_d j)
    have hP3_d : DifferentiableAt ℝ P3 Y := ((hc_d 2).fun_mul (hc_d 2)).fun_mul hP2_d
    have hP4_d : DifferentiableAt ℝ P4 Y := differentiableAt_const _
    have hP5_d : DifferentiableAt ℝ P5 Y :=
      (hc_d 2).fun_mul
        (((hc_d i).fun_mul (differentiableAt_const _)).fun_add
          ((hc_d j).fun_mul (differentiableAt_const _)))
    have hP0_0 : |P0 Y| ≤ 1 := abs_ite_one_zero_le _
    have hP4_0 : |P4 Y| ≤ 1 := abs_ite_one_zero_le _
    have hc_le (k : Fin 3) : |coord4 (Sum.inl k) Y| ≤ r := abs_coord4_le_rad4 (Sum.inl k) Y
    have hP2_0_for (a b : Fin 3) : |coord4 (Sum.inl a) Y * coord4 (Sum.inl b) Y| ≤ Q := by
      rw [abs_mul, ← hr_sq, sq]
      exact mul_le_mul (hc_le a) (hc_le b) (abs_nonneg _) (le_of_lt hr_pos)
    have hP1_0 : |P1 Y| ≤ Q := by
      dsimp only [P1]; rw [abs_mul]
      calc |coord4 (Sum.inl 2) Y * coord4 (Sum.inl 2) Y| * |if i = j then (1 : ℝ) else 0|
          ≤ Q * 1 := mul_le_mul (hP2_0_for 2 2) (abs_ite_one_zero_le _) (abs_nonneg _)
            (le_of_lt hQ_pos)
        _ = Q := mul_one Q
    have hP2_0 : |P2 Y| ≤ Q := hP2_0_for i j
    have hP3_0 : |P3 Y| ≤ Q ^ 2 := by
      dsimp only [P3]; rw [abs_mul, sq]
      exact mul_le_mul (hP2_0_for 2 2) (hP2_0_for i j) (abs_nonneg _) (le_of_lt hQ_pos)
    have hL5_val_bound :
        |coord4 (Sum.inl i) Y * (if j = 2 then (1 : ℝ) else 0) +
         coord4 (Sum.inl j) Y * (if i = 2 then (1 : ℝ) else 0)| ≤ 2 * r := by
      have hcomm : coord4 (Sum.inl j) Y * (if i = 2 then (1 : ℝ) else 0) =
          (if i = 2 then (1 : ℝ) else 0) * coord4 (Sum.inl j) Y := mul_comm _ _
      rw [hcomm]
      exact abs_coord4_weighted_add_le i j _ _ (abs_ite_one_zero_le _) (abs_ite_one_zero_le _) Y
    have hP5_0 : |P5 Y| ≤ 2 * Q := by
      dsimp only [P5]; rw [abs_mul]
      calc |coord4 (Sum.inl 2) Y| * _ ≤ r * (2 * r) :=
            mul_le_mul (hc_le 2) hL5_val_bound (abs_nonneg _) (le_of_lt hr_pos)
        _ = 2 * r ^ 2 := by ring
        _ = 2 * Q := by rw [hr_sq]
    have hpd_pair (d : Dir4) (a b : Fin 3) :
        |pderiv4 d (fun Z => coord4 (Sum.inl a) Z * coord4 (Sum.inl b) Z) Y| ≤ 2 * r := by
      rw [pderiv4_mul d (hc_d a) (hc_d b), pderiv4_coord4, pderiv4_coord4]
      exact abs_coord4_weighted_add_le a b _ _ (abs_ite_one_zero_le _) (abs_ite_one_zero_le _) Y
    have hterm_all (d : Dir4) :
        (|u0 Y * P0 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u0 Z * P0 Z) Y| ≤ 32000 * EK / r) ∧
        (|u1 Y * P1 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u1 Z * P1 Z) Y| ≤ 32000 * EK / r) ∧
        (|u2 Y * P2 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u2 Z * P2 Z) Y| ≤ 32000 * EK / r) ∧
        (|u3 Y * P3 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u3 Z * P3 Z) Y| ≤ 32000 * EK / r) ∧
        (|u4 Y * P4 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u4 Z * P4 Z) Y| ≤ 32000 * EK / r) ∧
        (|u5 Y * P5 Y| ≤ 3000 * EK ∧ |pderiv4 d (fun Z => u5 Z * P5 Z) Y| ≤ 32000 * EK / r) := by
      have hu0_1 : |pderiv4 d u0 Y| ≤ 13000 * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi0.of_le (by simp)) Y
        calc |pderiv4 d u0 Y| ≤ 2 * r * |deriv psi0 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q) := by gcongr; exact hb0.2
          _ = 13000 * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hu1_1 : |pderiv4 d u1 Y| ≤ (13000 / Q) * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi1.of_le (by simp)) Y
        calc |pderiv4 d u1 Y| ≤ 2 * r * |deriv psi1 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q ^ 2) := by gcongr; exact hb1.2
          _ = (13000 / Q) * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hu2_1 : |pderiv4 d u2 Y| ≤ (13000 / Q) * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi2.of_le (by simp)) Y
        calc |pderiv4 d u2 Y| ≤ 2 * r * |deriv psi2 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q ^ 2) := by gcongr; exact hb2.2
          _ = (13000 / Q) * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hu3_1 : |pderiv4 d u3 Y| ≤ (13000 / Q ^ 2) * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi3.of_le (by simp)) Y
        calc |pderiv4 d u3 Y| ≤ 2 * r * |deriv psi3 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q ^ 3) := by gcongr; exact hb3.2
          _ = (13000 / Q ^ 2) * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hu4_1 : |pderiv4 d u4 Y| ≤ 13000 * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi4.of_le (by simp)) Y
        calc |pderiv4 d u4 Y| ≤ 2 * r * |deriv psi4 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q) := by gcongr; exact hb4.2
          _ = 13000 * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hu5_1 : |pderiv4 d u5 Y| ≤ (13000 / Q) * EK / r := by
        have h := abs_pderiv4_comp_radSq4_le d (contDiff_psi5.of_le (by simp)) Y
        calc |pderiv4 d u5 Y| ≤ 2 * r * |deriv psi5 Q| := h
          _ ≤ 2 * r * (6500 * EK / Q ^ 2) := by gcongr; exact hb5.2
          _ = (13000 / Q) * EK / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
      have hP1_1 : |pderiv4 d P1 Y| ≤ (2 * Q) / r := by
        dsimp only [P1]
        rw [pderiv4_mul d ((hc_d 2).fun_mul (hc_d 2)) (differentiableAt_const _),
            pderiv4_const, mul_zero, zero_add, abs_mul]
        calc |pderiv4 d (fun Z => coord4 (Sum.inl 2) Z * coord4 (Sum.inl 2) Z) Y| * _
            ≤ (2 * r) * 1 := mul_le_mul (hpd_pair d 2 2) (abs_ite_one_zero_le _)
              (abs_nonneg _) (by positivity)
          _ = (2 * Q) / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]
      have hP2_1 : |pderiv4 d P2 Y| ≤ (2 * Q) / r := by
        calc |pderiv4 d P2 Y| ≤ 2 * r := hpd_pair d i j
          _ = (2 * Q) / r := by rw [← hr_sq]; field_simp [ne_of_gt hr_pos]
      have hP3_1 : |pderiv4 d P3 Y| ≤ (4 * Q ^ 2) / r := by
        dsimp only [P3]
        rw [pderiv4_mul d ((hc_d 2).fun_mul (hc_d 2)) hP2_d]
        have htri := abs_add_le
          ((coord4 (Sum.inl 2) Y * coord4 (Sum.inl 2) Y) * pderiv4 d P2 Y)
          (pderiv4 d (fun Z => coord4 (Sum.inl 2) Z * coord4 (Sum.inl 2) Z) Y * P2 Y)
        have p1 : |(coord4 (Sum.inl 2) Y * coord4 (Sum.inl 2) Y) * pderiv4 d P2 Y| ≤
            Q * (2 * r) := by
          rw [abs_mul]
          exact mul_le_mul (hP2_0_for 2 2) (hpd_pair d i j) (abs_nonneg _) (by positivity)
        have p2 : |pderiv4 d (fun Z => coord4 (Sum.inl 2) Z * coord4 (Sum.inl 2) Z) Y * P2 Y| ≤
            (2 * r) * Q := by
          rw [abs_mul]
          exact mul_le_mul (hpd_pair d 2 2) hP2_0 (abs_nonneg _) (by positivity)
        have hsum : Q * (2 * r) + (2 * r) * Q = (4 * Q ^ 2) / r := by
          rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
        linarith
      have hP5_1 : |pderiv4 d P5 Y| ≤ (4 * Q) / r := by
        dsimp only [P5]
        let L5Z : Vec4 → ℝ := fun Z =>
          coord4 (Sum.inl i) Z * (if j = 2 then (1 : ℝ) else 0) +
          coord4 (Sum.inl j) Z * (if i = 2 then (1 : ℝ) else 0)
        have hL5_d : DifferentiableAt ℝ L5Z Y :=
          ((hc_d i).fun_mul (differentiableAt_const _)).fun_add
            ((hc_d j).fun_mul (differentiableAt_const _))
        change |pderiv4 d (fun Z => coord4 (Sum.inl 2) Z * L5Z Z) Y| ≤ _
        rw [pderiv4_mul d (hc_d 2) hL5_d, pderiv4_coord4]
        have hL5_1 : |pderiv4 d L5Z Y| ≤ 2 := by
          dsimp only [L5Z]
          rw [pderiv4_add d ((hc_d i).fun_mul (differentiableAt_const _))
                ((hc_d j).fun_mul (differentiableAt_const _)),
              pderiv4_mul d (hc_d i) (differentiableAt_const _),
              pderiv4_mul d (hc_d j) (differentiableAt_const _),
              pderiv4_const, pderiv4_const, pderiv4_coord4, pderiv4_coord4]
          simp only [mul_zero, zero_add]
          split_ifs <;> norm_num
        have htri := abs_add_le
          (coord4 (Sum.inl 2) Y * pderiv4 d L5Z Y)
          ((if d = Sum.inl 2 then (1 : ℝ) else 0) * L5Z Y)
        have p1 : |coord4 (Sum.inl 2) Y * pderiv4 d L5Z Y| ≤ r * 2 := by
          rw [abs_mul]
          exact mul_le_mul (hc_le 2) hL5_1 (abs_nonneg _) (le_of_lt hr_pos)
        have p2 : |(if d = Sum.inl 2 then (1 : ℝ) else 0) * L5Z Y| ≤ 1 * (2 * r) := by
          rw [abs_mul]
          exact mul_le_mul (abs_ite_one_zero_le _) hL5_val_bound (abs_nonneg _) zero_le_one
        have hsum : r * 2 + 1 * (2 * r) = (4 * Q) / r := by
          rw [← hr_sq]; field_simp [ne_of_gt hr_pos]; ring
        linarith
      have m0 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500) (cdPsi := 13000) (cP := 1) (cdP := 0)
        (by norm_num) (by norm_num) hu0_d hP0_d hb0.1 hu0_1 hP0_0
        (by dsimp only [P0]; rw [pderiv4_const, abs_zero, zero_div])
      have m1 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500 / Q) (cdPsi := 13000 / Q)
        (cP := Q) (cdP := 2 * Q) (by positivity) (by positivity) hu1_d hP1_d
        (by convert hb1.1 using 1; ring) hu1_1 hP1_0 hP1_1
      have m2 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500 / Q) (cdPsi := 13000 / Q)
        (cP := Q) (cdP := 2 * Q) (by positivity) (by positivity) hu2_d hP2_d
        (by convert hb2.1 using 1; ring) hu2_1 hP2_0 hP2_1
      have m3 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500 / Q ^ 2) (cdPsi := 13000 / Q ^ 2)
        (cP := Q ^ 2) (cdP := 4 * Q ^ 2) (by positivity) (by positivity) hu3_d hP3_d
        (by convert hb3.1 using 1; ring) hu3_1 hP3_0 hP3_1
      have m4 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500) (cdPsi := 13000) (cP := 1) (cdP := 0)
        (by norm_num) (by norm_num) hu4_d hP4_d hb4.1 hu4_1 hP4_0
        (by dsimp only [P4]; rw [pderiv4_const, abs_zero, zero_div])
      have m5 := term_K4_bound d hr_pos hEK_nn (cPsi := 1500 / Q) (cdPsi := 13000 / Q)
        (cP := 2 * Q) (cdP := 4 * Q) (by positivity) (by positivity) hu5_d hP5_d
        (by convert hb5.1 using 1; ring) hu5_1 hP5_0 hP5_1
      have hmul_mono {a b : ℝ} (h : a ≤ b) : a * EK ≤ b * EK :=
        mul_le_mul_of_nonneg_right h hEK_nn
      have hdiv_mono {a b : ℝ} (h : a ≤ b) : a * EK / r ≤ b * EK / r :=
        div_le_div_of_nonneg_right (hmul_mono h) (le_of_lt hr_pos)
      refine ⟨⟨m0.1.trans (hmul_mono (by norm_num)), m0.2.trans (hdiv_mono (by norm_num))⟩,
        ⟨m1.1.trans (hmul_mono (by field_simp [ne_of_gt hQ_pos]; norm_num)),
         m1.2.trans (hdiv_mono (by field_simp [ne_of_gt hQ_pos]; norm_num))⟩,
        ⟨m2.1.trans (hmul_mono (by field_simp [ne_of_gt hQ_pos]; norm_num)),
         m2.2.trans (hdiv_mono (by field_simp [ne_of_gt hQ_pos]; norm_num))⟩,
        ⟨m3.1.trans (hmul_mono (by field_simp [ne_of_gt hQ_pos]; norm_num)),
         m3.2.trans (hdiv_mono (by field_simp [ne_of_gt hQ_pos]; norm_num))⟩,
        ⟨m4.1.trans (hmul_mono (by norm_num)), m4.2.trans (hdiv_mono (by norm_num))⟩,
        ⟨m5.1.trans (hmul_mono (by field_simp [ne_of_gt hQ_pos]; norm_num)),
         m5.2.trans (hdiv_mono (by field_simp [ne_of_gt hQ_pos]; norm_num))⟩⟩
    refine ⟨?_, fun d => ?_⟩
    · obtain ⟨t0, t1, t2, t3, t4, t5⟩ := hterm_all (Sum.inl 0)
      have hsum : |seedK4 Y i j| ≤ 18000 * EK := by
        have hv : seedK4 Y i j =
            u0 Y * P0 Y + u1 Y * P1 Y + u2 Y * P2 Y +
            u3 Y * P3 Y + u4 Y * P4 Y + u5 Y * P5 Y := congr_fun hK_eq Y
        rw [hv]
        exact (abs_sum6_le t0.1 t1.1 t2.1 t3.1 t4.1 t5.1).trans (by linarith)
      calc wtK Y * |seedK4 Y i j|
          ≤ wtK Y * (18000 * EK) :=
            mul_le_mul_of_nonneg_left hsum (hwt_nn Y)
        _ = 18000 * (wtK Y * EK) := by ring
        _ ≤ 18000 * (18 * C_dec ^ 2) := by linarith
        _ ≤ 7000000 * C_dec ^ 2 := by linarith [sq_nonneg C_dec]
    · obtain ⟨t0, t1, t2, t3, t4, t5⟩ := hterm_all d
      have hpd_sum : |pderiv4 d (fun Z => seedK4 Z i j) Y| ≤ 192000 * EK / r := by
        rw [hK_eq]
        exact (abs_pderiv4_sum6_le d
          (hu0_d.fun_mul hP0_d) (hu1_d.fun_mul hP1_d) (hu2_d.fun_mul hP2_d)
          (hu3_d.fun_mul hP3_d) (hu4_d.fun_mul hP4_d) (hu5_d.fun_mul hP5_d)
          t0.2 t1.2 t2.2 t3.2 t4.2 t5.2).trans (le_of_eq (by ring))
      have h1r_mul : (1 + r) * |pderiv4 d (fun Z => seedK4 Z i j) Y| ≤ 384000 * EK := by
        have hr_cancel : (2 * r) * (192000 * EK / r) = 384000 * EK := by
          calc (2 * r) * (192000 * EK / r)
              = 2 * (192000 * EK / r * r) := by ring
            _ = 2 * (192000 * EK) := by rw [div_mul_cancel₀ _ (ne_of_gt hr_pos)]
            _ = 384000 * EK := by ring
        calc (1 + r) * |pderiv4 d (fun Z => seedK4 Z i j) Y|
            ≤ (2 * r) * (192000 * EK / r) :=
              mul_le_mul h1r_le hpd_sum (abs_nonneg _) (by linarith)
          _ = 384000 * EK := hr_cancel
      calc wtK Y * (1 + r) * |pderiv4 d (fun Z => seedK4 Z i j) Y|
          = wtK Y * ((1 + r) * |pderiv4 d (fun Z => seedK4 Z i j) Y|) := by ring
        _ ≤ wtK Y * (384000 * EK) :=
            mul_le_mul_of_nonneg_left h1r_mul (hwt_nn Y)
        _ = 384000 * (wtK Y * EK) := by ring
        _ ≤ 384000 * (18 * C_dec ^ 2) := by linarith
        _ ≤ 7000000 * C_dec ^ 2 := by linarith [sq_nonneg C_dec]

end ProfileEngine

public section

/-! ### 5. Instantiation of `lukMoschidisVacuumSeed`, `afVacuumSeed`, and Schwarzschild asymptotics -/

private def seedC_ode : ℝ := Classical.choose exists_seed_global_decay

private lemma seedC_ode_spec :
    (1 : ℝ) ≤ seedC_ode ∧
    (∀ t : ℝ, (-1 : ℝ) ≤ t →
      |seedW t - 1| ≤ seedC_ode * Real.exp (-t / 2) ∧
      |deriv seedW t| ≤ seedC_ode * Real.exp (-t / 2) ∧
      |deriv (deriv seedW) t| ≤ seedC_ode * Real.exp (-t / 2) ∧
      |seedS1 t| ≤ seedC_ode * Real.exp (-(5 / 4 : ℝ) * t) ∧
      |deriv seedS1 t| ≤ seedC_ode * Real.exp (-(5 / 4 : ℝ) * t)) ∧
    (∀ t : ℝ,
      |deriv seedSigma t| ≤ seedC_ode ∧
      |deriv seedW t| ≤ seedC_ode ∧
      |deriv seedPi t| ≤ seedC_ode ∧
      |deriv seedT t| ≤ seedC_ode ∧
      |deriv seedRho t| ≤ seedC_ode) :=
  Classical.choose_spec exists_seed_global_decay

set_option warn.classDefReducibility false in
private def lukMoschidisProfile : RadialSeedProfile where
  sigma := seedSigma
  s1 := seedS1
  qS1Sq := seedQS1Sq
  w := seedW
  pi := seedPi
  tFn := seedT
  rho := seedRho
  contDiff_sigma := contDiff_seedSigma
  contDiff_s1 := contDiff_seedS1
  contDiff_w := contDiff_seedW
  contDiff_pi := contDiff_seedPi
  contDiff_tFn := contDiff_seedT
  contDiff_rho := contDiff_seedRho
  sigma_abs_le t := abs_le.mpr ⟨by linarith [seedSigma_nonneg t], by linarith [seedSigma_le t]⟩
  w_bounds := seedW_bounds
  pi_abs_le t := abs_le.mpr ⟨by linarith [(seedPi_bounds t).1], by linarith [(seedPi_bounds t).2]⟩
  tFn_abs_le t := abs_le.mpr ⟨by linarith [(seedT_bounds t).1], by linarith [(seedT_bounds t).2]⟩
  rho_abs_le t := abs_le.mpr ⟨by linarith [(seedRho_bounds t).1], by linarith [(seedRho_bounds t).2]⟩
  eq_kasner_of_nonpos ht := by simpa using seed_eq_kasner_of_nonpos ht
  hasDerivAt_s1 := hasDerivAt_seedS1
  qS1Sq_eq_mul_s1_sq := seedQS1Sq_eq_mul_seedS1_sq
  rho_sq := seedRho_sq
  hasDerivAt_w := hasDerivAt_seedW
  hasDerivAt_pi := hasDerivAt_seedPi
  hasDerivAt_tFn := hasDerivAt_seedT
  C_ode := seedC_ode
  C_ode_ge_one := seedC_ode_spec.1
  C_ode_deriv := seedC_ode_spec.2.2

private lemma wtK_seedLift_core {Z : Vec4} (hle : radSq4 Z ≤ 3) :
    Real.sqrt (Real.sqrt (1 + rad4 Z)) * (1 + rad4 Z) ≤ 16 := by
  have hr_le2 : rad4 Z ≤ 2 := by
    unfold rad4
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1r_le4 : 1 + rad4 Z ≤ 4 := by linarith
  have hrt1 : Real.sqrt (1 + rad4 Z) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrt2 : Real.sqrt (Real.sqrt (1 + rad4 Z)) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1r_nn : 0 ≤ 1 + rad4 Z := by linarith [rad4_nonneg Z]
  have hprod : Real.sqrt (Real.sqrt (1 + rad4 Z)) * (1 + rad4 Z) ≤ 2 * 4 :=
    mul_le_mul hrt2 h1r_le4 h1r_nn zero_le_two
  linarith

private lemma lukMoschidis_G4_bounds (i j : Fin 3) (Y : Vec4) :
    Real.sqrt (1 + rad4 Y) *
      |@seedG4 lukMoschidisProfile Y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
        7000000 * seedC_ode ^ 2 ∧
    (∀ d : Dir4,
      Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) *
        |pderiv4 d (fun Z => @seedG4 lukMoschidisProfile Z i j -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) Y| ≤ 7000000 * seedC_ode ^ 2) ∧
    (∀ d1 d2 : Dir4,
      Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 *
        |pderiv4 d2 (pderiv4 d1
          (fun Z => @seedG4 lukMoschidisProfile Z i j -
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) Y| ≤ 7000000 * seedC_ode ^ 2) := by
  exact @seedG4_weighted_decay lukMoschidisProfile
    (fun Z => Real.sqrt (1 + rad4 Z)) (1 / 2) seedC_ode
    le_rfl seedC_ode_spec.1 (fun Z => Real.sqrt_nonneg _)
    (fun {Z} hgt => by
      have hw := @weight_G4_le_three lukMoschidisProfile Z hgt
      have heq : -(1 / 2 : ℝ) * tauRaw (radSq4 Z) = -tauRaw (radSq4 Z) / 2 := by ring
      rw [heq]; linarith)
    (fun {t} ht => by
      obtain ⟨h1, h2, h3, _, _⟩ := seedC_ode_spec.2.1 t ht
      have heq : -(1 / 2 : ℝ) * t = -t / 2 := by ring
      rw [heq]; exact ⟨h1, h2, h3⟩)
    i j Y

private lemma lukMoschidis_K4_bounds (i j : Fin 3) (Y : Vec4) :
    Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) *
      |@seedK4 lukMoschidisProfile Y i j| ≤ 7000000 * seedC_ode ^ 2 ∧
    ∀ d : Dir4,
      Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 *
        |pderiv4 d (fun Z => @seedK4 lukMoschidisProfile Z i j) Y| ≤
          7000000 * seedC_ode ^ 2 := by
  obtain ⟨h0, h1⟩ := @seedK4_weighted_decay lukMoschidisProfile
    (fun Z => Real.sqrt (Real.sqrt (1 + rad4 Z)) * (1 + rad4 Z))
    (5 / 4) seedC_ode
    le_rfl seedC_ode_spec.1
    (fun Z => mul_nonneg (Real.sqrt_nonneg _) (by linarith [rad4_nonneg Z]))
    (fun hle => wtK_seedLift_core hle)
    (fun {Z} hgt => (@weight_K4_le_eight lukMoschidisProfile Z hgt).trans (by norm_num))
    (fun {t} ht => ⟨(seedC_ode_spec.2.1 t ht).2.2.2.1, (seedC_ode_spec.2.1 t ht).2.2.2.2⟩)
    i j Y
  refine ⟨h0, fun d => ?_⟩
  convert h1 d using 1; ring

/-- Unconditional 4D-lifted `C^∞` smooth 3D Einstein vacuum seed `(gSeed, kSeed)` on `ℝ³` with
constant flat-Kasner core `(I₃, kasnerMat3)` on `{‖y‖ ≤ 21/10}` and `O(r^{-1/2 - m})` /
`O(r^{-5/4 - m})` 4D radial lift `(seedG4, seedK4)`. -/
def lukMoschidisVacuumSeed : SeedLift4 where
  gSeed := @gSeedField lukMoschidisProfile
  kSeed := @kSeedField lukMoschidisProfile
  G4 := @seedG4 lukMoschidisProfile
  K4 := @seedK4 lukMoschidisProfile
  C := 7000000 * seedC_ode ^ 2
  C_ge_one := by have := seedC_ode_spec.1; nlinarith
  vac := @vac_gSeedField_univ lukMoschidisProfile
  g_smooth := @contDiff_gSeedField_entry lukMoschidisProfile
  k_smooth := @contDiff_kSeedField_entry lukMoschidisProfile
  core_g := @gSeedField_core lukMoschidisProfile
  core_k := @kSeedField_core lukMoschidisProfile rfl
  G4_slice := fun _ => rfl
  K4_slice := fun _ => rfl
  G4_smooth := fun i j => (@contDiff_seedG4_entry lukMoschidisProfile i j).of_le (by simp)
  K4_smooth := fun i j => (@contDiff_seedK4_entry lukMoschidisProfile i j).of_le (by simp)
  G4_decay0 := fun i j Y => (lukMoschidis_G4_bounds i j Y).1
  G4_decay1 := fun i j d Y => (lukMoschidis_G4_bounds i j Y).2.1 d
  G4_decay2 := fun i j d1 d2 Y => (lukMoschidis_G4_bounds i j Y).2.2 d1 d2
  K4_decay0 := fun i j Y => (lukMoschidis_K4_bounds i j Y).1
  K4_decay1 := fun i j d Y => (lukMoschidis_K4_bounds i j Y).2 d

private def afMassRaw : ℝ := Classical.choose exists_afSeed_global_asymptotics
private def afC_ode : ℝ := Classical.choose (Classical.choose_spec exists_afSeed_global_asymptotics)

private lemma afC_ode_spec :
    0 < afMassRaw ∧ (1 : ℝ) ≤ afC_ode ∧
    (∀ t : ℝ, (-1 : ℝ) ≤ t →
      |Real.exp t * (1 - afW t) - afMassRaw| ≤ afC_ode * Real.exp (-(1 / 25 : ℝ) * t) ∧
      |afW t - 1| ≤ afC_ode * Real.exp (-t) ∧
      |deriv afW t| ≤ afC_ode * Real.exp (-t) ∧
      |deriv (deriv afW) t| ≤ afC_ode * Real.exp (-t) ∧
      |afS1 t| ≤ afC_ode * Real.exp (-(38 / 25 : ℝ) * t) ∧
      |deriv afS1 t| ≤ afC_ode * Real.exp (-(38 / 25 : ℝ) * t)) ∧
    (∀ t : ℝ,
      |deriv afSigma t| ≤ afC_ode ∧
      |deriv afW t| ≤ afC_ode ∧
      |deriv afPi t| ≤ afC_ode ∧
      |deriv afT t| ≤ afC_ode ∧
      |deriv afRho t| ≤ afC_ode) :=
  Classical.choose_spec (Classical.choose_spec exists_afSeed_global_asymptotics)

set_option warn.classDefReducibility false in
private def afProfile : RadialSeedProfile where
  sigma := afSigma
  s1 := afS1
  qS1Sq := afQS1Sq
  w := afW
  pi := afPi
  tFn := afT
  rho := afRho
  contDiff_sigma := contDiff_afSigma
  contDiff_s1 := contDiff_afS1
  contDiff_w := contDiff_afW
  contDiff_pi := contDiff_afPi
  contDiff_tFn := contDiff_afT
  contDiff_rho := contDiff_afRho
  sigma_abs_le t := abs_le.mpr ⟨by linarith [(afSigma_bounds t).1], by linarith [(afSigma_bounds t).2]⟩
  w_bounds := afW_bounds
  pi_abs_le t := abs_le.mpr ⟨by linarith [(afPi_bounds t).1], by linarith [(afPi_bounds t).2]⟩
  tFn_abs_le t := abs_le.mpr ⟨by linarith [(afT_bounds t).1], by linarith [(afT_bounds t).2]⟩
  rho_abs_le t := abs_le.mpr ⟨by linarith [(afRho_bounds t).1], by linarith [(afRho_bounds t).2]⟩
  eq_kasner_of_nonpos ht := by simpa using af_eq_kasner_of_nonpos ht
  hasDerivAt_s1 := hasDerivAt_afS1
  qS1Sq_eq_mul_s1_sq := afQS1Sq_eq_mul_afS1_sq
  rho_sq := afRho_sq
  hasDerivAt_w := hasDerivAt_afW
  hasDerivAt_pi := hasDerivAt_afPi
  hasDerivAt_tFn := hasDerivAt_afT
  C_ode := afC_ode
  C_ode_ge_one := afC_ode_spec.2.1
  C_ode_deriv := afC_ode_spec.2.2.2

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    have h8 : ((7 / 8 : ℝ)) ^ 8 ≤ (Real.exp (-1 / 8 : ℝ)) ^ 8 := by
      have h1 := Real.add_one_le_exp (-1 / 8 : ℝ)
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 8
    rw [← Real.exp_nat_mul] at h8
    have heq8 : (8 : ℕ) * (-1 / 8 : ℝ) = (-1 : ℝ) := by push_cast; ring
    rw [heq8] at h8
    linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) h
  rw [Real.exp_neg, inv_inv] at hinv
  linarith

private lemma exp_neg_tauRaw_eq {r : ℝ} (hr : 0 < r) :
    Real.exp (-tauRaw (r ^ 2)) = (21 / 10 : ℝ) / r := by
  have hsq : (Real.exp (-tauRaw (r ^ 2))) ^ 2 = ((21 / 10 : ℝ) / r) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have heq : (2 : ℕ) * (-tauRaw (r ^ 2)) = -2 * tauRaw (r ^ 2) := by push_cast; ring
    rw [heq, @exp_neg_two_tauRaw afProfile (r ^ 2) (sq_pos_of_pos hr)]
    ring
  have h1 : 0 ≤ Real.exp (-tauRaw (r ^ 2)) := le_of_lt (Real.exp_pos _)
  have h2 : 0 ≤ (21 / 10 : ℝ) / r := by positivity
  exact (sq_eq_sq₀ h1 h2).mp hsq

/-- Asymptotically flat exponential decay specification (`O(e^{-t})` metric, `O(e^{-38t/25})`
extrinsic curvature, and strictly positive Schwarzschild monopole `massRaw > 0` with `O(e^{-t/25})`
convergence) for a `RadialSeedProfile`. -/
structure AfProfileAsymptotics (P : RadialSeedProfile) where
  massRaw : ℝ
  massRaw_pos : 0 < massRaw
  decay : ∀ t : ℝ, (-1 : ℝ) ≤ t →
    |Real.exp t * (1 - P.w t) - massRaw| ≤ P.C_ode * Real.exp (-(1 / 25 : ℝ) * t) ∧
    |P.w t - 1| ≤ P.C_ode * Real.exp (-t) ∧
    |deriv P.w t| ≤ P.C_ode * Real.exp (-t) ∧
    |deriv (deriv P.w) t| ≤ P.C_ode * Real.exp (-t) ∧
    |P.s1 t| ≤ P.C_ode * Real.exp (-(38 / 25 : ℝ) * t) ∧
    |deriv P.s1 t| ≤ P.C_ode * Real.exp (-(38 / 25 : ℝ) * t)

private lemma profile_G4_seedLift_bounds (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P)
    (i j : Fin 3) (Y : Vec4) :
    Real.sqrt (1 + rad4 Y) *
      |@seedG4 P Y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
        7000000 * (3 * P.C_ode) ^ 2 ∧
    (∀ d : Dir4,
      Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) *
        |pderiv4 d (fun Z => @seedG4 P Z i j -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) Y| ≤ 7000000 * (3 * P.C_ode) ^ 2) ∧
    (∀ d1 d2 : Dir4,
      Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 *
        |pderiv4 d2 (pderiv4 d1
          (fun Z => @seedG4 P Z i j -
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) Y| ≤ 7000000 * (3 * P.C_ode) ^ 2) := by
  have hC1 := P.C_ode_ge_one
  refine @seedG4_weighted_decay P
    (fun Z => Real.sqrt (1 + rad4 Z)) (1 / 2) (3 * P.C_ode)
    (by linarith) (by linarith) (fun Z => Real.sqrt_nonneg _)
    (fun {Z} hgt => by
      have hw := @weight_G4_le_three P Z hgt
      have heq : -(1 / 2 : ℝ) * tauRaw (radSq4 Z) = -tauRaw (radSq4 Z) / 2 := by ring
      rw [heq]; linarith)
    (fun {t} ht => ?_) i j Y
  obtain ⟨_, h1, h2, h3, _, _⟩ := h_af.decay t ht
  have hexp : Real.exp (-t) ≤ 3 * Real.exp (-(1 / 2 : ℝ) * t) := by
    have hle : -t ≤ 1 + -(1 / 2 : ℝ) * t := by linarith
    calc Real.exp (-t) ≤ Real.exp (1 + -(1 / 2 : ℝ) * t) := Real.exp_le_exp.mpr hle
      _ = Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(1 / 2 : ℝ) * t) :=
          mul_le_mul_of_nonneg_right exp_one_le_three (le_of_lt (Real.exp_pos _))
  have hscale : P.C_ode * Real.exp (-t) ≤ (3 * P.C_ode) * Real.exp (-(1 / 2 : ℝ) * t) := by
    calc P.C_ode * Real.exp (-t) ≤ P.C_ode * (3 * Real.exp (-(1 / 2 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = (3 * P.C_ode) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
  exact ⟨h1.trans hscale, h2.trans hscale, h3.trans hscale⟩

private lemma profile_K4_seedLift_bounds (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P)
    (i j : Fin 3) (Y : Vec4) :
    Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) *
      |@seedK4 P Y i j| ≤ 7000000 * (3 * P.C_ode) ^ 2 ∧
    ∀ d : Dir4,
      Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 *
        |pderiv4 d (fun Z => @seedK4 P Z i j) Y| ≤
          7000000 * (3 * P.C_ode) ^ 2 := by
  have hC1 := P.C_ode_ge_one
  obtain ⟨h0, h1⟩ := @seedK4_weighted_decay P
    (fun Z => Real.sqrt (Real.sqrt (1 + rad4 Z)) * (1 + rad4 Z))
    (5 / 4) (3 * P.C_ode)
    (by linarith) (by linarith)
    (fun Z => mul_nonneg (Real.sqrt_nonneg _) (by linarith [rad4_nonneg Z]))
    (fun hle => wtK_seedLift_core hle)
    (fun {Z} hgt => (@weight_K4_le_eight P Z hgt).trans (by norm_num))
    (fun {t} ht => by
      obtain ⟨_, _, _, _, h4, h5⟩ := h_af.decay t ht
      have hexp : Real.exp (-(38 / 25 : ℝ) * t) ≤ 3 * Real.exp (-(5 / 4 : ℝ) * t) := by
        have hle : -(38 / 25 : ℝ) * t ≤ 1 + -(5 / 4 : ℝ) * t := by linarith
        calc Real.exp (-(38 / 25 : ℝ) * t)
            ≤ Real.exp (1 + -(5 / 4 : ℝ) * t) := Real.exp_le_exp.mpr hle
          _ = Real.exp 1 * Real.exp (-(5 / 4 : ℝ) * t) := Real.exp_add _ _
          _ ≤ 3 * Real.exp (-(5 / 4 : ℝ) * t) :=
              mul_le_mul_of_nonneg_right exp_one_le_three (le_of_lt (Real.exp_pos _))
      have hscale : P.C_ode * Real.exp (-(38 / 25 : ℝ) * t) ≤
          (3 * P.C_ode) * Real.exp (-(5 / 4 : ℝ) * t) := by
        calc P.C_ode * Real.exp (-(38 / 25 : ℝ) * t)
            ≤ P.C_ode * (3 * Real.exp (-(5 / 4 : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left hexp (by linarith)
          _ = (3 * P.C_ode) * Real.exp (-(5 / 4 : ℝ) * t) := by ring
      exact ⟨h4.trans hscale, h5.trans hscale⟩)
    i j Y
  refine ⟨h0, fun d => ?_⟩
  convert h1 d using 1; ring

/-- Packaged `SeedDecay4` constructed from any asymptotically flat `P : RadialSeedProfile`. -/
def seedDecayOfAfProfile (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P) : SeedDecay4 where
  gSeed := @gSeedField P
  kSeed := @kSeedField P
  G4 := @seedG4 P
  K4 := @seedK4 P
  C := 7000000 * (3 * P.C_ode) ^ 2
  C_ge_one := by have := P.C_ode_ge_one; nlinarith
  vac := @vac_gSeedField_univ P
  g_smooth := @contDiff_gSeedField_entry P
  k_smooth := @contDiff_kSeedField_entry P
  G4_slice := fun _ => rfl
  K4_slice := fun _ => rfl
  G4_smooth := fun i j => (@contDiff_seedG4_entry P i j).of_le (by simp)
  K4_smooth := fun i j => (@contDiff_seedK4_entry P i j).of_le (by simp)
  G4_decay0 := fun i j Y => (profile_G4_seedLift_bounds P h_af i j Y).1
  G4_decay1 := fun i j d Y => (profile_G4_seedLift_bounds P h_af i j Y).2.1 d
  G4_decay2 := fun i j d1 d2 Y => (profile_G4_seedLift_bounds P h_af i j Y).2.2 d1 d2
  K4_decay0 := fun i j Y => (profile_K4_seedLift_bounds P h_af i j Y).1
  K4_decay1 := fun i j d Y => (profile_K4_seedLift_bounds P h_af i j Y).2 d

/-- Logarithmic radial coordinate `t(y) = (1/2) ln (‖y‖² / (441/100))` for `y ∈ ℝ³`. -/
@[expose] def profileTau3 (y : Vec3) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) / (441 / 100 : ℝ))

/-- Exact flat-Kasner core agreement `(I₃, P.alpha0 • kasnerMat3)` on `{‖y‖ ≤ 21/10}` for
`seedDecayOfAfProfile P h_af`. -/
lemma seedDecayOfAfProfile_core (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P)
    {y : Vec3} (hy : ‖y‖ ≤ (21 / 10 : ℝ)) :
    (seedDecayOfAfProfile P h_af).gSeed y = 1 ∧
    (seedDecayOfAfProfile P h_af).kSeed y = P.alpha0 • kasnerMat3 :=
  ⟨@gSeedField_core P y hy, @kSeedField_core_alpha0 P y hy⟩

/-- Exact closed-form inverse metric, Christoffel symbols, and extrinsic curvature of
`seedDecayOfAfProfile P h_af` on `{y ∈ ℝ³ | 2 < ‖y‖²}`. -/
lemma seedDecayOfAfProfile_exterior_geometry (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P)
    {y : Vec3} (hy : (2 : ℝ) < ‖y‖ ^ 2) :
    let Q := (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    let t := profileTau3 y
    let u := (P.w t)⁻¹
    let X := (Real.sqrt (P.w t))⁻¹ * P.tFn t
    let Pk := P.s1 t * P.pi t
    let Bk := P.s1 t * X
    let S2k := 2 * P.s1 t * P.rho t
    let Ptk := P.s1 t * ((P.sigma t - 3 + 3 * X) * P.pi t + 2 * X - 2 * (P.tFn t) ^ 2)
    let S1tk := -P.sigma t * P.s1 t
    let A0 := (Ptk - S1tk + Pk - P.s1 t + Bk) / 2
    let A2 := (S1tk + P.s1 t - 3 * Bk) / 2
    let E0 := (Pk - P.s1 t + S2k) / 2
    let E2 := (P.s1 t - S2k) / 2
    (∀ i j : Fin 3,
      ((seedDecayOfAfProfile P h_af).gSeed y)⁻¹ i j =
        (if i = j then (1 : ℝ) else 0) + ((P.w t - 1) / Q) * (y i * y j)) ∧
    (∀ c a b : Fin 3,
      christoffel3 (seedDecayOfAfProfile P h_af).gSeed y c a b =
        y c * (((1 - P.w t) / Q) * (if a = b then (1 : ℝ) else 0) +
               (((2 * (P.w t) ^ 2 - 2 * P.w t - deriv P.w t) / (2 * P.w t)) / Q ^ 2) *
                 (y a * y b))) ∧
    (∀ i j : Fin 3,
      (seedDecayOfAfProfile P h_af).kSeed y i j =
        E0 * (if i = j then (1 : ℝ) else 0) +
        (E2 / Q) * ((y 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
        ((u * A0 - E0) / Q) * (y i * y j) +
        ((u * A2 + 2 * Bk - S2k - E2) / Q ^ 2) * ((y 2) ^ 2 * (y i * y j)) +
        (-S2k) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
        ((S2k - Bk) / Q) *
          (y 2 * (y i * (if j = 2 then (1 : ℝ) else 0) +
                  y j * (if i = 2 then (1 : ℝ) else 0)))) := by
  dsimp only
  have hq : 0 < radSq3 y := by
    rw [radSq3_eq_norm_sq y]; linarith
  have hopen : IsOpen {z : Vec3 | (2 : ℝ) < ‖z‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have htau : profileTau3 y = tau3 y := rfl
  refine ⟨fun i j => ?_, fun c a b => ?_, fun i j => ?_⟩
  · change ((@gSeedField P y)⁻¹) i j = _
    rw [← @gRaw_eq_gSeedField P y (le_of_lt hy), @inv_gRaw P y hq]
    rfl
  · change christoffel3 (@gSeedField P) y c a b = _
    rw [← christoffel3_eq_of_eqOn_open hopen
          (fun z hz => @gRaw_eq_gSeedField P z (le_of_lt hz)) hy c a b,
        @christoffel3_gRaw P y hq c a b]
    rfl
  · change (@kSeedField P y) i j = _
    rw [← @kRaw_eq_kSeedField P y (le_of_lt hy)]
    rfl

private def afAsymptotics : AfProfileAsymptotics afProfile where
  massRaw := afMassRaw
  massRaw_pos := afC_ode_spec.1
  decay := afC_ode_spec.2.2.1

/-- Asymptotically flat 4D-lifted `C^∞` smooth 3D Einstein vacuum seed `(gSeed, kSeed)` on `ℝ³`
with constant flat-Kasner core `(I₃, kasnerMat3)` on `{‖y‖ ≤ 21/10}`, strictly positive
Schwarzschild ADM mass, `O((1 + ‖y‖)^{-1 - m})` metric decay, and `O((1 + ‖y‖)^{-38/25 - m})`
extrinsic-curvature decay on `ℝ³`. -/
def afVacuumSeed : SeedLift4 :=
  { seedDecayOfAfProfile afProfile afAsymptotics with
    core_g := @gSeedField_core afProfile
    core_k := @kSeedField_core afProfile rfl }

private lemma rad4_slice_zero (y : Vec3) : rad4 (y, 0) = ‖y‖ := by
  simp [rad4, radSq4, Real.sqrt_sq (norm_nonneg y)]
private lemma profile_sharp_3d_decay (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P) (y : Vec3) (i j : Fin 3) :
    (1 + ‖y‖) * |((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j| ≤ 7000000 * P.C_ode ^ 2 ∧
    (∀ d : Fin 3,
      (1 + ‖y‖) ^ 2 *
        |pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y| ≤
          7000000 * P.C_ode ^ 2) ∧
    (∀ d1 d2 : Fin 3,
      (1 + ‖y‖) ^ 3 *
        |pderiv3 d2 (pderiv3 d1
          (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j)) y| ≤
          7000000 * P.C_ode ^ 2) ∧
    (1 + ‖y‖) ^ (38 / 25 : ℝ) * |(seedDecayOfAfProfile P h_af).kSeed y i j| ≤ 7000000 * P.C_ode ^ 2 ∧
    (∀ d : Fin 3,
      (1 + ‖y‖) ^ (63 / 25 : ℝ) *
        |pderiv3 d (fun z => (seedDecayOfAfProfile P h_af).kSeed z i j) y| ≤ 7000000 * P.C_ode ^ 2) := by
  have hC1 := P.C_ode_ge_one
  have hG := @seedG4_weighted_decay P
    (fun Z => 1 + rad4 Z) 1 P.C_ode
    le_rfl hC1 (fun Z => by linarith [rad4_nonneg Z])
    (fun {Z} hgt => by
      have hr1 : 1 < rad4 Z := rad4_gt_one_of_three_lt hgt
      have hr_pos : 0 < rad4 Z := by linarith
      have hsq : radSq4 Z = (rad4 Z) ^ 2 := (sq_rad4 Z).symm
      rw [neg_one_mul, hsq, exp_neg_tauRaw_eq hr_pos]
      have h2r : 1 + rad4 Z ≤ 2 * rad4 Z := by linarith
      calc (1 + rad4 Z) * ((21 / 10 : ℝ) / rad4 Z)
          ≤ (2 * rad4 Z) * ((21 / 10 : ℝ) / rad4 Z) :=
            mul_le_mul_of_nonneg_right h2r (by positivity)
        _ = 21 / 5 := by field_simp [ne_of_gt hr_pos]; ring
        _ ≤ 5 := by norm_num)
    (fun {t} ht => by
      obtain ⟨_, h1, h2, h3, _, _⟩ := h_af.decay t ht
      simpa only [neg_one_mul] using And.intro h1 (And.intro h2 h3))
    i j (y, 0)
  have hK := @seedK4_weighted_decay P
    (fun Z => (1 + rad4 Z) ^ (38 / 25 : ℝ))
    (38 / 25) P.C_ode
    le_rfl hC1 (fun Z => Real.rpow_nonneg (by linarith [rad4_nonneg Z]) _)
    (fun {Z} hle => by
      have hr_le2 : rad4 Z ≤ 2 := by
        unfold rad4
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1r_ge1 : (1 : ℝ) ≤ 1 + rad4 Z := by linarith [rad4_nonneg Z]
      have h1r_le4 : 1 + rad4 Z ≤ 4 := by linarith
      calc (1 + rad4 Z) ^ (38 / 25 : ℝ)
          ≤ (1 + rad4 Z) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1r_ge1 (by norm_num)
        _ = (1 + rad4 Z) ^ 2 := Real.rpow_two _
        _ ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith) h1r_le4 2
        _ = 16 := by norm_num)
    (fun {Z} hgt => by
      have hr1 : 1 < rad4 Z := rad4_gt_one_of_three_lt hgt
      have hr_pos : 0 < rad4 Z := by linarith
      have hsq : radSq4 Z = (rad4 Z) ^ 2 := (sq_rad4 Z).symm
      have hexp : Real.exp (-(38 / 25 : ℝ) * tauRaw (radSq4 Z)) =
          ((21 / 10 : ℝ) / rad4 Z) ^ (38 / 25 : ℝ) := by
        rw [hsq]
        have hmul : -(38 / 25 : ℝ) * tauRaw ((rad4 Z) ^ 2) =
            (-tauRaw ((rad4 Z) ^ 2)) * (38 / 25 : ℝ) := by ring
        rw [hmul, Real.exp_mul, exp_neg_tauRaw_eq hr_pos]
      rw [hexp, ← Real.mul_rpow (by linarith) (by positivity)]
      have hbase_nn : 0 ≤ (1 + rad4 Z) * ((21 / 10 : ℝ) / rad4 Z) := by positivity
      have hbase_le : (1 + rad4 Z) * ((21 / 10 : ℝ) / rad4 Z) ≤ 21 / 5 := by
        have h2r : 1 + rad4 Z ≤ 2 * rad4 Z := by linarith
        calc (1 + rad4 Z) * ((21 / 10 : ℝ) / rad4 Z)
            ≤ (2 * rad4 Z) * ((21 / 10 : ℝ) / rad4 Z) :=
              mul_le_mul_of_nonneg_right h2r (by positivity)
          _ = 21 / 5 := by field_simp [ne_of_gt hr_pos]; ring
      calc ((1 + rad4 Z) * ((21 / 10 : ℝ) / rad4 Z)) ^ (38 / 25 : ℝ)
          ≤ (21 / 5 : ℝ) ^ (38 / 25 : ℝ) :=
            Real.rpow_le_rpow hbase_nn hbase_le (by norm_num)
        _ ≤ (21 / 5 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (21 / 5 : ℝ) ^ 2 := Real.rpow_two _
        _ ≤ 18 := by norm_num)
    (fun {t} ht => ⟨(h_af.decay t ht).2.2.2.2.1, (h_af.decay t ht).2.2.2.2.2⟩)
    i j (y, 0)
  rw [rad4_slice_zero] at hG hK
  have hfnG : (fun z : Vec3 => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) =
      fun z : Vec3 => @seedG4 P (z, 0) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl
  have hfnK : (fun z : Vec3 => (seedDecayOfAfProfile P h_af).kSeed z i j) =
      fun z : Vec3 => @seedK4 P (z, 0) i j := rfl
  refine ⟨by rw [congr_fun hfnG y]; exact hG.1, fun d => ?_, fun d1 d2 => ?_,
    by rw [congr_fun hfnK y]; exact hK.1, fun d => ?_⟩
  · rw [hfnG]
    have hp1 : pderiv3 d (fun z : Vec3 => @seedG4 P (z, 0) i j -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y =
        pderiv4 (Sum.inl d) (fun Z => @seedG4 P Z i j -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) (y, 0) := rfl
    rw [hp1, sq]
    exact hG.2.1 (Sum.inl d)
  · rw [hfnG]
    have hp2 : pderiv3 d2 (pderiv3 d1 (fun z : Vec3 => @seedG4 P (z, 0) i j -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) y =
        pderiv4 (Sum.inl d2) (pderiv4 (Sum.inl d1) (fun Z => @seedG4 P Z i j -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) (y, 0) := rfl
    rw [hp2]
    convert hG.2.2 (Sum.inl d1) (Sum.inl d2) using 1; ring
  · rw [hfnK]
    have hpow : (1 + ‖y‖) ^ (63 / 25 : ℝ) = (1 + ‖y‖) ^ (38 / 25 : ℝ) * (1 + ‖y‖) := by
      have hpos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      have heq : (63 / 25 : ℝ) = (38 / 25 : ℝ) + 1 := by norm_num
      rw [heq, Real.rpow_add hpos, Real.rpow_one]
    rw [hpow]
    exact hK.2 (Sum.inl d)

private lemma radial_tau3_tensor_diff_and_bound {F : ℝ → ℝ} {F' : ℝ} {y : Vec3}
    (hr_pos : 0 < ‖y‖) (i j : Fin 3)
    (hF : HasDerivAt F F' (tau3 y)) :
    DifferentiableAt ℝ
      (fun z : Vec3 => (F (tau3 z) / radSq3 z) * (z i * z j)) y ∧
    ∀ d : Fin 3,
      |pderiv3 d
        (fun z : Vec3 => (F (tau3 z) / radSq3 z) * (z i * z j)) y| ≤
        (|F'| + 4 * |F (tau3 y)|) / ‖y‖ := by
  let _ : RadialSeedProfile := afProfile
  have hq : 0 < radSq3 y := by
    rw [radSq3_eq_norm_sq y]; exact sq_pos_of_pos hr_pos
  have hd1 := differentiableAt_comp_tau3_div_q hq hF
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => z i * z j) y :=
    (hasFDerivAt_coord3 i y).differentiableAt.fun_mul (hasFDerivAt_coord3 j y).differentiableAt
  refine ⟨hd1.fun_mul hd2, fun d => ?_⟩
  rw [pderiv3_mul hd1 hd2,
      pderiv3_comp_tau3_div_q d hq hF,
      pderiv3_coord_prod d i j y,
      radSq3_eq_norm_sq y]
  have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hj : |y j| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hd_le : |y d| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y d
  have hprod_ij : |y i * y j| ≤ ‖y‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (le_of_lt hr_pos)
  have hdir_sum : |(if i = d then (1 : ℝ) else 0) * y j +
      y i * (if j = d then (1 : ℝ) else 0)| ≤ 2 * ‖y‖ := by
    have h1 : |(if i = d then (1 : ℝ) else 0) * y j| ≤ ‖y‖ := by
      split_ifs <;> simp [hj, le_of_lt hr_pos]
    have h2 : |y i * (if j = d then (1 : ℝ) else 0)| ≤ ‖y‖ := by
      split_ifs <;> simp [hi, le_of_lt hr_pos]
    exact (abs_add_le _ _).trans (by linarith)
  have ht1 : |((F' - 2 * F (tau3 y)) * y d / (‖y‖ ^ 2) ^ 2) * (y i * y j)| ≤
      (|F'| + 2 * |F (tau3 y)|) / ‖y‖ := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos (sq_pos_of_pos hr_pos) 2),
        div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos (sq_pos_of_pos hr_pos) 2) hr_pos]
    have hsub : |F' - 2 * F (tau3 y)| ≤ |F'| + 2 * |F (tau3 y)| := by
      have h2abs : |2 * F (tau3 y)| = 2 * |F (tau3 y)| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      calc |F' - 2 * F (tau3 y)|
          ≤ |F'| + |2 * F (tau3 y)| := abs_sub _ _
        _ = |F'| + 2 * |F (tau3 y)| := by rw [h2abs]
    have hxyz : |y d| * |y i * y j| ≤ ‖y‖ ^ 3 := by
      calc |y d| * |y i * y j| ≤ ‖y‖ * ‖y‖ ^ 2 :=
            mul_le_mul hd_le hprod_ij (abs_nonneg _) (le_of_lt hr_pos)
        _ = ‖y‖ ^ 3 := by ring
    calc |F' - 2 * F (tau3 y)| * |y d| * |y i * y j| * ‖y‖
        = |F' - 2 * F (tau3 y)| * (|y d| * |y i * y j|) * ‖y‖ := by ring
      _ ≤ (|F'| + 2 * |F (tau3 y)|) * ‖y‖ ^ 3 * ‖y‖ := by
          gcongr
      _ = (|F'| + 2 * |F (tau3 y)|) * (‖y‖ ^ 2) ^ 2 := by ring
  have ht2 : |(F (tau3 y) / ‖y‖ ^ 2) *
      ((if i = d then (1 : ℝ) else 0) * y j + y i * (if j = d then (1 : ℝ) else 0))| ≤
      (2 * |F (tau3 y)|) / ‖y‖ := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr_pos),
        div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr_pos]
    calc |F (tau3 y)| *
          |(if i = d then (1 : ℝ) else 0) * y j + y i * (if j = d then (1 : ℝ) else 0)| * ‖y‖
        ≤ |F (tau3 y)| * (2 * ‖y‖) * ‖y‖ := by gcongr
      _ = 2 * |F (tau3 y)| * ‖y‖ ^ 2 := by ring
  calc |((F' - 2 * F (tau3 y)) * y d / (‖y‖ ^ 2) ^ 2) * (y i * y j) +
        (F (tau3 y) / ‖y‖ ^ 2) *
          ((if i = d then (1 : ℝ) else 0) * y j + y i * (if j = d then (1 : ℝ) else 0))|
      ≤ (|F'| + 2 * |F (tau3 y)|) / ‖y‖ +
          (2 * |F (tau3 y)|) / ‖y‖ := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    _ = (|F'| + 4 * |F (tau3 y)|) / ‖y‖ := by ring

private lemma profile_dschw_bound (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P) (y : Vec3) (i j : Fin 3) (hy1 : (1 : ℝ) ≤ ‖y‖) :
    DifferentiableAt ℝ
      (fun z : Vec3 =>
        ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j -
          (2 * ((21 / 20 : ℝ) * h_af.massRaw) / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y ∧
    ∀ d : Fin 3,
      |pderiv3 d
        (fun z : Vec3 =>
          ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j -
            (2 * ((21 / 20 : ℝ) * h_af.massRaw) / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y| ≤
        (300000000 * P.C_ode ^ 2 + 500 * ((21 / 20 : ℝ) * h_af.massRaw)) *
          ‖y‖ ^ (-(51 / 25 : ℝ)) := by
  let afMassSeed : ℝ := (21 / 20 : ℝ) * h_af.massRaw
  have hm_pos : 0 < afMassSeed := by
    dsimp only [afMassSeed]; exact mul_pos (by norm_num) h_af.massRaw_pos
  have hC1 : (1 : ℝ) ≤ P.C_ode := P.C_ode_ge_one
  let C_seed : ℝ := 300000000 * P.C_ode ^ 2 + 500 * afMassSeed
  have hr_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy1
  let F_mass : ℝ → ℝ := fun s => Real.exp (-s) * h_af.massRaw
  have hF_mass_deriv : ∀ s : ℝ, HasDerivAt F_mass (-Real.exp (-s) * h_af.massRaw) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * (-1 : ℝ)) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have h2 := h1.mul_const h_af.massRaw
    convert h2 using 1
    ring
  let S_smooth : Vec3 → ℝ :=
    fun z => (F_mass (tau3 z) / radSq3 z) * (z i * z j)
  let S_schw : Vec3 → ℝ := fun z => (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)
  have hev_schw : S_schw =ᶠ[𝓝 y] S_smooth := by
    have hopen : IsOpen {z : Vec3 | (1 / 2 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    refine Filter.eventually_of_mem
      (hopen.mem_nhds (show (1 / 2 : ℝ) < ‖y‖ by linarith)) fun z hz => ?_
    have hz_pos : 0 < ‖z‖ := lt_trans (by norm_num) hz
    dsimp only [S_schw, S_smooth, F_mass]
    have hexp_z : Real.exp (-tau3 z) = (21 / 10 : ℝ) / ‖z‖ := by
      change Real.exp (-tauRaw (radSq3 z)) = _
      rw [radSq3_eq_norm_sq z]
      exact exp_neg_tauRaw_eq hz_pos
    rw [hexp_z, radSq3_eq_norm_sq z]
    change (2 * ((21 / 20 : ℝ) * h_af.massRaw) / ‖z‖) * (z i * z j / ‖z‖ ^ 2) = _
    field_simp [ne_of_gt hz_pos]; ring
  obtain ⟨hd_Ssmooth, hb_Ssmooth⟩ :=
    radial_tau3_tensor_diff_and_bound hr_pos i j (hF_mass_deriv (tau3 y))
  have hd_Sschw : DifferentiableAt ℝ S_schw y := hd_Ssmooth.congr_of_eventuallyEq hev_schw
  have hd_g : DifferentiableAt ℝ (fun z : Vec3 => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y :=
    ((((seedDecayOfAfProfile P h_af).g_smooth i j).sub contDiff_const).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero y
  refine ⟨hd_g.sub hd_Sschw, fun d => ?_⟩
  set t : ℝ := tau3 y
  have hexp_nt : Real.exp (-t) = (21 / 10 : ℝ) / ‖y‖ := by
    change Real.exp (-tauRaw (radSq3 y)) = _
    rw [radSq3_eq_norm_sq y]
    exact exp_neg_tauRaw_eq hr_pos
  have hmass_rel : Real.exp (-t) * h_af.massRaw = 2 * afMassSeed / ‖y‖ := by
    rw [hexp_nt]
    change ((21 / 10 : ℝ) / ‖y‖) * h_af.massRaw = 2 * ((21 / 20 : ℝ) * h_af.massRaw) / ‖y‖
    ring
  rcases lt_or_ge ‖y‖ 3 with hlt3 | hge3
  · have hsub_pd : pderiv3 d (fun z : Vec3 =>
        ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j - S_schw z) y =
        pderiv3 d (fun z : Vec3 => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y -
          pderiv3 d S_smooth y := by
      have hfn : (fun z : Vec3 => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j - S_schw z) =
          fun z : Vec3 => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j + (-1 : ℝ) * S_schw z := by
        ext z; ring
      rw [hfn, pderiv3_add hd_g (hd_Sschw.const_mul (-1)) d,
          pderiv3_const_mul hd_Sschw (-1) d, pderiv3_eq_of_eventuallyEq hev_schw d]
      ring
    change |pderiv3 d (fun z : Vec3 =>
      ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j - S_schw z) y| ≤
      C_seed * ‖y‖ ^ (-(51 / 25 : ℝ))
    rw [hsub_pd]
    have hdg_b := (profile_sharp_3d_decay P h_af y i j).2.1 d
    have h1r_sq : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := by nlinarith only [hy1]
    have hdg_abs : |pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y| ≤
        7000000 * P.C_ode ^ 2 := by
      have hnn := abs_nonneg (pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y)
      nlinarith only [hdg_b, h1r_sq, hnn]
    have hS_abs : |pderiv3 d S_smooth y| ≤ 10 * afMassSeed := by
      have hb := hb_Ssmooth d
      dsimp only [F_mass] at hb
      have h1 : |-Real.exp (-t) * h_af.massRaw| + 4 * |Real.exp (-t) * h_af.massRaw| =
          10 * afMassSeed / ‖y‖ := by
        rw [neg_mul, abs_neg, hmass_rel, abs_of_pos (div_pos (by positivity) hr_pos)]
        ring
      change |pderiv3 d S_smooth y| ≤ 10 * afMassSeed
      have hb' : |pderiv3 d S_smooth y| ≤ (10 * afMassSeed / ‖y‖) / ‖y‖ := by
        simpa only [t, h1] using hb
      have hdiv1 : (10 * afMassSeed / ‖y‖) / ‖y‖ ≤ 10 * afMassSeed := by
        rw [div_div]
        exact div_le_self (by positivity) (by nlinarith only [hy1])
      exact hb'.trans hdiv1
    have hrpow_ge : (1 / 27 : ℝ) ≤ ‖y‖ ^ (-(51 / 25 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hr_pos)]
      have hpow_le : ‖y‖ ^ (51 / 25 : ℝ) ≤ 27 := by
        calc ‖y‖ ^ (51 / 25 : ℝ)
            ≤ ‖y‖ ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
          _ = ‖y‖ ^ (3 : ℕ) := Real.rpow_natCast ‖y‖ 3
          _ ≤ 3 ^ 3 := pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hlt3) 3
          _ = 27 := by norm_num
      have hpow_pos : 0 < ‖y‖ ^ (51 / 25 : ℝ) := Real.rpow_pos_of_pos hr_pos _
      rw [one_div]
      exact inv_anti₀ hpow_pos hpow_le
    have htri := abs_sub
      (pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y)
      (pderiv3 d S_smooth y)
    have hsum : |pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y -
        pderiv3 d S_smooth y| ≤ 7000000 * P.C_ode ^ 2 + 10 * afMassSeed := by
      linarith only [htri, hdg_abs, hS_abs]
    have h27 : 7000000 * P.C_ode ^ 2 + 10 * afMassSeed ≤ C_seed * (1 / 27 : ℝ) := by
      change 7000000 * P.C_ode ^ 2 + 10 * afMassSeed ≤
        (300000000 * P.C_ode ^ 2 + 500 * afMassSeed) * (1 / 27 : ℝ)
      linarith only [hm_pos, sq_nonneg P.C_ode]
    have hC_nn : 0 ≤ C_seed := by
      change 0 ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed; positivity
    exact hsum.trans (h27.trans (mul_le_mul_of_nonneg_left hrpow_ge hC_nn))
  · let F_rem : ℝ → ℝ := fun s => @seedG_num P s - F_mass s
    have hF_rem_deriv : HasDerivAt F_rem
        (-deriv P.w t / (P.w t) ^ 2 - (-Real.exp (-t) * h_af.massRaw)) t :=
      (@hasDerivAt_seedG_num P t).sub (hF_mass_deriv t)
    have hev_rem : (fun z : Vec3 =>
        ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j - S_schw z) =ᶠ[𝓝 y]
        fun z : Vec3 => (F_rem (tau3 z) / radSq3 z) * (z i * z j) := by
      have hopen : IsOpen {z : Vec3 | (2 : ℝ) < ‖z‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      have hy_mem : (2 : ℝ) < ‖y‖ ^ 2 := by nlinarith only [hge3]
      filter_upwards [hopen.mem_nhds hy_mem, hev_schw] with z hz hsz
      have hraw : (seedDecayOfAfProfile P h_af).gSeed z = @gRaw P z :=
        (@gRaw_eq_gSeedField P z (le_of_lt hz)).symm
      change (seedDecayOfAfProfile P h_af).gSeed z i j - euclidMetric3 z i j - S_schw z = _
      rw [hsz, hraw]
      dsimp only [S_smooth, F_rem]
      unfold gRaw euclidMetric3
      simp only [Matrix.of_apply, Matrix.one_apply]
      ring
    change |pderiv3 d (fun z : Vec3 =>
      ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j - S_schw z) y| ≤
      C_seed * ‖y‖ ^ (-(51 / 25 : ℝ))
    rw [pderiv3_eq_of_eventuallyEq hev_rem d]
    obtain ⟨_, hb_rem⟩ := radial_tau3_tensor_diff_and_bound hr_pos i j hF_rem_deriv
    have ht_nn : 0 ≤ t := by
      change 0 ≤ (1 / 2 : ℝ) * Real.log (radSq3 y / (441 / 100 : ℝ))
      have hdiv : (1 : ℝ) ≤ radSq3 y / (441 / 100 : ℝ) := by
        rw [radSq3_eq_norm_sq y]; nlinarith only [hge3]
      have hlog := Real.log_nonneg hdiv
      linarith only [hlog]
    obtain ⟨hM_b, hW_b, _, _, hS1_b, _⟩ := h_af.decay t (by linarith only [ht_nn])
    obtain ⟨hw_half, hw_eight⟩ := P.w_bounds t
    have hw_pos : 0 < P.w t := lt_of_lt_of_le (by norm_num) hw_half
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq_W : (P.w t - 1) ^ 2 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      have h1 : (P.w t - 1) ^ 2 ≤ P.C_ode ^ 2 * Real.exp (-2 * t) := by
        rw [← sq_abs]
        calc |P.w t - 1| ^ 2 ≤ (P.C_ode * Real.exp (-t)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hW_b 2
          _ = P.C_ode ^ 2 * (Real.exp (-t)) ^ 2 := by ring
          _ = P.C_ode ^ 2 * Real.exp (-2 * t) := by
              rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [ht_nn])) (sq_nonneg _))
    have hp_M : |Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)| ≤
        P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-t) * |Real.exp t * (1 - P.w t) - h_af.massRaw|
          ≤ Real.exp (-t) * (P.C_ode * Real.exp (-(1 / 25 : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hM_b (le_of_lt (Real.exp_pos _))
        _ = P.C_ode * Real.exp (-(26 / 25 : ℝ) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hC1]) (le_of_lt (Real.exp_pos _))
    have hF_val_b : |F_rem t| ≤ 3 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      have hid : F_rem t = (P.w t - 1) ^ 2 / P.w t +
          Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw) := by
        dsimp only [F_rem, F_mass]
        change ((P.w t)⁻¹ - 1) - Real.exp (-t) * h_af.massRaw = _
        calc ((P.w t)⁻¹ - 1) - Real.exp (-t) * h_af.massRaw
            = (P.w t - 1) ^ 2 / P.w t + (Real.exp (-t) * Real.exp t) * (1 - P.w t) -
                Real.exp (-t) * h_af.massRaw := by
                rw [hexp_cancel, one_mul]; field_simp [ne_of_gt hw_pos]; ring
          _ = (P.w t - 1) ^ 2 / P.w t +
                Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw) := by ring
      rw [hid]
      have hp1 : |(P.w t - 1) ^ 2 / P.w t| ≤ 2 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hw_pos, div_le_iff₀ hw_pos]
        have hexp_nn : 0 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by positivity
        nlinarith only [hsq_W, hw_half, hexp_nn]
      have htri := abs_add_le ((P.w t - 1) ^ 2 / P.w t)
        (Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw))
      linarith only [htri, hp1, hp_M]
    let src : ℝ := (1 / 4 : ℝ) * P.qS1Sq t * P.pi t *
      ((2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t) * P.pi t - 4 * (P.tFn t) ^ 2)
    have hderiv_w : deriv P.w t = (1 - P.w t) + src :=
      (P.hasDerivAt_w t).deriv
    have hqS1_b : |P.qS1Sq t| ≤ 5 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      have hqeq := P.qS1Sq_eq_mul_s1_sq t
      change (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (P.s1 t) ^ 2 = P.qS1Sq t at hqeq
      rw [← hqeq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (21 / 10 : ℝ) ^ 2),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      have hs_sq : (P.s1 t) ^ 2 ≤ P.C_ode ^ 2 * Real.exp (-(76 / 25 : ℝ) * t) := by
        rw [← sq_abs]
        calc |P.s1 t| ^ 2 ≤ (P.C_ode * Real.exp (-(38 / 25 : ℝ) * t)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hS1_b 2
          _ = P.C_ode ^ 2 * (Real.exp (-(38 / 25 : ℝ) * t)) ^ 2 := by ring
          _ = P.C_ode ^ 2 * Real.exp (-(76 / 25 : ℝ) * t) := by
              rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      calc (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (P.s1 t) ^ 2
          ≤ 5 * Real.exp (2 * t) * (P.C_ode ^ 2 * Real.exp (-(76 / 25 : ℝ) * t)) := by
            have h441 : (21 / 10 : ℝ) ^ 2 ≤ 5 := by norm_num
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right h441 (le_of_lt (Real.exp_pos _)))
              hs_sq (sq_nonneg _) (by positivity)
        _ = 5 * P.C_ode ^ 2 * (Real.exp (2 * t) * Real.exp (-(76 / 25 : ℝ) * t)) := by ring
        _ = 5 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have hsrc_b : |src / (P.w t) ^ 2| ≤ 110000 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (P.w t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hinv_sqrt : |(Real.sqrt (P.w t))⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hsqrt_ge))]
        exact (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)).mpr (by linarith)
      have hsig_b : |P.sigma t| ≤ 3 := P.sigma_abs_le t
      have hpi_b : |P.pi t| ≤ 21 := P.pi_abs_le t
      have htFn_b : |P.tFn t| ≤ 3 := P.tFn_abs_le t
      have hpoly_b : |(2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t) * P.pi t -
          4 * (P.tFn t) ^ 2| ≤ 1000 := by
        have h1 : |2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t| ≤ 45 := by
          have hst : |(Real.sqrt (P.w t))⁻¹ * P.tFn t| ≤ 6 := by
            rw [abs_mul]; exact (mul_le_mul hinv_sqrt htFn_b (abs_nonneg _) zero_le_two).trans (by norm_num)
          have h2s : |2 * P.sigma t - 3| ≤ 9 := by
            rw [abs_le] at hsig_b ⊢; constructor <;> linarith
          have heq_s : 2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t =
              (2 * P.sigma t - 3) + 6 * ((Real.sqrt (P.w t))⁻¹ * P.tFn t) := by ring
          calc |2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t|
              = |(2 * P.sigma t - 3) + 6 * ((Real.sqrt (P.w t))⁻¹ * P.tFn t)| := by rw [heq_s]
            _ ≤ |2 * P.sigma t - 3| + |6 * ((Real.sqrt (P.w t))⁻¹ * P.tFn t)| := abs_add_le _ _
            _ ≤ 9 + 6 * 6 := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
                linarith
            _ = 45 := by norm_num
        have h2 : |(2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t) * P.pi t| ≤ 945 := by
          rw [abs_mul]
          exact (mul_le_mul h1 hpi_b (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have h3 : |4 * (P.tFn t) ^ 2| ≤ 36 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← sq_abs, abs_of_nonneg (sq_nonneg _)]
          have : |P.tFn t| ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htFn_b 2
          linarith
        exact (abs_sub _ _).trans (by linarith)
      have hsrc_num : |src| ≤ 27000 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        dsimp only [src]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        calc (1 / 4 : ℝ) * |P.qS1Sq t| * |P.pi t| *
              |(2 * P.sigma t - 3 + 6 * (Real.sqrt (P.w t))⁻¹ * P.tFn t) * P.pi t - 4 * (P.tFn t) ^ 2|
            ≤ (1 / 4 : ℝ) * (5 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) * 21 * 1000 := by
              gcongr
          _ = (52500 / 2 : ℝ) * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by ring
          _ ≤ 27000 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
              have hexp_p := Real.exp_pos (-(26 / 25 : ℝ) * t)
              have hsq_c := sq_nonneg P.C_ode
              nlinarith only [hexp_p, hsq_c]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hw_pos), div_le_iff₀ (sq_pos_of_pos hw_pos)]
      have hw_sq_ge : (1 / 4 : ℝ) ≤ (P.w t) ^ 2 := by nlinarith only [hw_half]
      have hnum_nn : 0 ≤ 27000 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by positivity
      nlinarith only [hsrc_num, hw_sq_ge, hnum_nn]
    have hF_deriv_b : |-deriv P.w t / (P.w t) ^ 2 - (-Real.exp (-t) * h_af.massRaw)| ≤
        110050 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
      have hid : -deriv P.w t / (P.w t) ^ 2 - (-Real.exp (-t) * h_af.massRaw) =
          -(Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)) -
            (P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2 -
            src / (P.w t) ^ 2 := by
        rw [hderiv_w]
        calc -((1 - P.w t) + src) / (P.w t) ^ 2 - (-Real.exp (-t) * h_af.massRaw)
            = -((Real.exp (-t) * Real.exp t) * (1 - P.w t) - Real.exp (-t) * h_af.massRaw) -
                (P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2 - src / (P.w t) ^ 2 := by
                rw [hexp_cancel, one_mul]; field_simp [ne_of_gt hw_pos]; ring
          _ = -(Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)) -
                (P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2 - src / (P.w t) ^ 2 := by ring
      rw [hid]
      have hp_mid : |(P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2| ≤
          36 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (by linarith only [hw_pos] : 0 < P.w t + 1),
            abs_of_pos (sq_pos_of_pos hw_pos), div_le_iff₀ (sq_pos_of_pos hw_pos)]
        have hw_sq_ge : (1 / 4 : ℝ) ≤ (P.w t) ^ 2 := by nlinarith only [hw_half]
        have hprod : (P.w t - 1) ^ 2 * (P.w t + 1) ≤
            9 * (P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) := by
          calc (P.w t - 1) ^ 2 * (P.w t + 1)
              ≤ (P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) * 9 :=
                mul_le_mul hsq_W (by linarith only [hw_eight])
                  (by linarith only [hw_pos]) (by positivity)
            _ = 9 * (P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) := by ring
        have hexp_nn : 0 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by positivity
        nlinarith only [hprod, hw_sq_ge, hexp_nn]
      have htri1 := abs_sub
        (-(Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)) -
          (P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2)
        (src / (P.w t) ^ 2)
      have htri2 := abs_sub
        (-(Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)))
        ((P.w t - 1) ^ 2 * (P.w t + 1) / (P.w t) ^ 2)
      rw [abs_neg] at htri2
      have hexp_nn : 0 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by positivity
      linarith only [htri1, htri2, hp_M, hp_mid, hsrc_b, hexp_nn]
    have hexp_rpow : Real.exp (-(26 / 25 : ℝ) * t) ≤ 5 * ‖y‖ ^ (-(26 / 25 : ℝ)) := by
      have hmul : -(26 / 25 : ℝ) * t = (-t) * (26 / 25 : ℝ) := by ring
      rw [hmul, Real.exp_mul, hexp_nt, div_eq_mul_inv,
          Real.mul_rpow (by norm_num) (inv_nonneg.mpr (le_of_lt hr_pos)),
          Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
      have hc_le : (21 / 10 : ℝ) ^ (26 / 25 : ℝ) ≤ 5 := by
        calc (21 / 10 : ℝ) ^ (26 / 25 : ℝ)
            ≤ (21 / 10 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = (21 / 10 : ℝ) ^ 2 := Real.rpow_two _
          _ ≤ 5 := by norm_num
      exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hr_pos) _)
    have hrpow_comb : ‖y‖ ^ (-(26 / 25 : ℝ)) / ‖y‖ = ‖y‖ ^ (-(51 / 25 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖y‖, ← Real.rpow_add hr_pos]
      congr 1; norm_num
    calc |pderiv3 d (fun z : Vec3 => (F_rem (tau3 z) / radSq3 z) * (z i * z j)) y|
        ≤ (|-deriv P.w t / (P.w t) ^ 2 - (-Real.exp (-t) * h_af.massRaw)| + 4 * |F_rem t|) / ‖y‖ :=
          hb_rem d
      _ ≤ (110100 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) / ‖y‖ := by
          gcongr
          have hexp_nn : 0 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by positivity
          linarith only [hF_deriv_b, hF_val_b, hexp_nn]
      _ ≤ (110100 * P.C_ode ^ 2 * (5 * ‖y‖ ^ (-(26 / 25 : ℝ)))) / ‖y‖ := by
          gcongr
      _ = (550500 * P.C_ode ^ 2) * (‖y‖ ^ (-(26 / 25 : ℝ)) / ‖y‖) := by ring
      _ = (550500 * P.C_ode ^ 2) * ‖y‖ ^ (-(51 / 25 : ℝ)) := by rw [hrpow_comb]
      _ ≤ C_seed * ‖y‖ ^ (-(51 / 25 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hr_pos) _)
          change 550500 * P.C_ode ^ 2 ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed
          linarith only [hm_pos, sq_nonneg P.C_ode]

/-- Strictly positive Schwarzschild monopole / ADM mass coefficient `afMassSeed > 0`, exterior
`O(‖y‖^{-26/25})` value convergence and `O(‖y‖^{-51/25})` first-derivative convergence of
`(seedDecayOfAfProfile P h_af).gSeed - euclidMetric3` to the radial Schwarzschild tensor
`(2 afMassSeed / ‖y‖) (y_i y_j / ‖y‖²)` on `{‖y‖ ≥ 1}`, and global polynomial decay of
`(seedDecayOfAfProfile P h_af).gSeed - euclidMetric3` (`O((1 + ‖y‖)^{-1 - m})`, `m ≤ 2`) and `(seedDecayOfAfProfile P h_af).kSeed`
(`O((1 + ‖y‖)^{-38/25 - m})`, `m ≤ 1`) on all of `ℝ³`. -/
theorem exists_seedDecayOfAfProfile_asymptotics (P : RadialSeedProfile) (h_af : AfProfileAsymptotics P) :
    ∃ (afMassSeed C_seed : ℝ),
      0 < afMassSeed ∧ 1 ≤ C_seed ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖y‖ →
          |((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j -
            (2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2)| ≤
            C_seed * ‖y‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖y‖ →
          DifferentiableAt ℝ
            (fun z : Vec3 =>
              ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j -
                (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y ∧
          ∀ d : Fin 3,
            |pderiv3 d
              (fun z : Vec3 =>
                ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j -
                  (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y| ≤
              C_seed * ‖y‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 + ‖y‖) * |((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖y‖) ^ 2 *
            |pderiv3 d (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j) y| ≤ C_seed) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖y‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1
              (fun z => ((seedDecayOfAfProfile P h_af).gSeed z - euclidMetric3 z) i j)) y| ≤ C_seed) ∧
        (1 + ‖y‖) ^ (38 / 25 : ℝ) * |(seedDecayOfAfProfile P h_af).kSeed y i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖y‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun z => (seedDecayOfAfProfile P h_af).kSeed z i j) y| ≤ C_seed)) := by
  let afMassSeed : ℝ := (21 / 20 : ℝ) * h_af.massRaw
  have hm_pos : 0 < afMassSeed := by
    dsimp only [afMassSeed]; exact mul_pos (by norm_num) h_af.massRaw_pos
  have hC1 : (1 : ℝ) ≤ P.C_ode := P.C_ode_ge_one
  let C_seed : ℝ := 300000000 * P.C_ode ^ 2 + 500 * afMassSeed
  have hC_ge : 7000000 * P.C_ode ^ 2 ≤ C_seed := by
    change 7000000 * P.C_ode ^ 2 ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed
    nlinarith
  refine ⟨afMassSeed, C_seed, hm_pos,
    by change (1 : ℝ) ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed; nlinarith,
    fun y i j hy1 => ?_, profile_dschw_bound P h_af, fun y i j => ?_⟩
  · have hr_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy1
    have hy_unit : |y i * y j / ‖y‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos),
          div_le_one (sq_pos_of_pos hr_pos), sq]
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hj : |y j| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
      exact mul_le_mul hi hj (abs_nonneg _) (le_of_lt hr_pos)
    rcases lt_or_ge ‖y‖ 3 with hlt3 | hge3
    · have hg_b := (profile_sharp_3d_decay P h_af y i j).1
      have h1r_ge1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith
      have hg_abs : |((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j| ≤ 7000000 * P.C_ode ^ 2 := by
        nlinarith [abs_nonneg (((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j)]
      have hschw_abs : |(2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2)| ≤ 2 * afMassSeed := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * afMassSeed), abs_of_pos hr_pos]
        have hdiv : 2 * afMassSeed / ‖y‖ ≤ 2 * afMassSeed :=
          div_le_self (by positivity) hy1
        calc (2 * afMassSeed / ‖y‖) * |y i * y j / ‖y‖ ^ 2|
            ≤ (2 * afMassSeed) * 1 := mul_le_mul hdiv hy_unit (abs_nonneg _) (by positivity)
          _ = 2 * afMassSeed := mul_one _
      have hrpow_ge : (1 / 9 : ℝ) ≤ ‖y‖ ^ (-(26 / 25 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hr_pos)]
        have hpow_le : ‖y‖ ^ (26 / 25 : ℝ) ≤ 9 := by
          calc ‖y‖ ^ (26 / 25 : ℝ)
              ≤ ‖y‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
            _ = ‖y‖ ^ 2 := Real.rpow_two _
            _ ≤ 3 ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hlt3) 2
            _ = 9 := by norm_num
        have hpow_pos : 0 < ‖y‖ ^ (26 / 25 : ℝ) := Real.rpow_pos_of_pos hr_pos _
        rw [one_div]
        exact inv_anti₀ hpow_pos hpow_le
      have htri := abs_sub (((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j)
        ((2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2))
      have hsum : |((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j -
          (2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2)| ≤
          7000000 * P.C_ode ^ 2 + 2 * afMassSeed := by linarith
      have h9 : 7000000 * P.C_ode ^ 2 + 2 * afMassSeed ≤ C_seed * (1 / 9 : ℝ) := by
        change 7000000 * P.C_ode ^ 2 + 2 * afMassSeed ≤
          (300000000 * P.C_ode ^ 2 + 500 * afMassSeed) * (1 / 9 : ℝ)
        nlinarith
      have hC_nn : 0 ≤ C_seed := by
        change 0 ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed; positivity
      exact hsum.trans (h9.trans (mul_le_mul_of_nonneg_left hrpow_ge hC_nn))
    · have h2_le : (2 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
      have hraw : (seedDecayOfAfProfile P h_af).gSeed y = @gRaw P y :=
        (@gRaw_eq_gSeedField P y h2_le).symm
      have hg_form : ((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j =
          (@seedG_num P (tau3 y)) * (y i * y j / ‖y‖ ^ 2) := by
        change (seedDecayOfAfProfile P h_af).gSeed y i j - euclidMetric3 y i j = _
        rw [hraw]
        unfold gRaw euclidMetric3
        simp only [Matrix.of_apply, Matrix.one_apply]
        rw [radSq3_eq_norm_sq y]
        ring
      set t : ℝ := tau3 y
      have ht_nn : 0 ≤ t := by
        change 0 ≤ (1 / 2 : ℝ) * Real.log (radSq3 y / (441 / 100 : ℝ))
        have hdiv : (1 : ℝ) ≤ radSq3 y / (441 / 100 : ℝ) := by
          rw [radSq3_eq_norm_sq y]; nlinarith
        have hlog := Real.log_nonneg hdiv
        linarith
      have hexp_nt : Real.exp (-t) = (21 / 10 : ℝ) / ‖y‖ := by
        change Real.exp (-tauRaw (radSq3 y)) = _
        rw [radSq3_eq_norm_sq y]
        exact exp_neg_tauRaw_eq hr_pos
      have hmass_rel : 2 * afMassSeed / ‖y‖ = Real.exp (-t) * h_af.massRaw := by
        rw [hexp_nt]
        change 2 * ((21 / 20 : ℝ) * h_af.massRaw) / ‖y‖ = _
        ring
      have hw_half : (1 / 2 : ℝ) ≤ P.w t := (P.w_bounds t).1
      have hw_pos : 0 < P.w t := lt_of_lt_of_le (by norm_num) hw_half
      have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hdiff_id : (@seedG_num P t) - (2 * afMassSeed / ‖y‖) =
          (P.w t - 1) ^ 2 / P.w t + Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw) := by
        rw [hmass_rel]
        change ((P.w t)⁻¹ - 1) - Real.exp (-t) * h_af.massRaw = _
        calc ((P.w t)⁻¹ - 1) - Real.exp (-t) * h_af.massRaw
            = (P.w t - 1) ^ 2 / P.w t + (1 - P.w t) - Real.exp (-t) * h_af.massRaw := by
                field_simp [ne_of_gt hw_pos]; ring
          _ = (P.w t - 1) ^ 2 / P.w t + (Real.exp (-t) * Real.exp t) * (1 - P.w t) -
                Real.exp (-t) * h_af.massRaw := by rw [hexp_cancel, one_mul]
          _ = (P.w t - 1) ^ 2 / P.w t +
                Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw) := by ring
      obtain ⟨hM_b, hW_b, _, _, _, _⟩ := h_af.decay t (by linarith)
      have hp1 : |(P.w t - 1) ^ 2 / P.w t| ≤ 2 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hw_pos, div_le_iff₀ hw_pos]
        have hsq : (P.w t - 1) ^ 2 ≤ P.C_ode ^ 2 * Real.exp (-2 * t) := by
          rw [← sq_abs]
          calc |P.w t - 1| ^ 2 ≤ (P.C_ode * Real.exp (-t)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hW_b 2
            _ = P.C_ode ^ 2 * (Real.exp (-t)) ^ 2 := by ring
            _ = P.C_ode ^ 2 * Real.exp (-2 * t) := by
                rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
        have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-(26 / 25 : ℝ) * t) :=
          Real.exp_le_exp.mpr (by linarith)
        have hsq' : (P.w t - 1) ^ 2 ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) :=
          hsq.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
        nlinarith
      have hp2 : |Real.exp (-t) * (Real.exp t * (1 - P.w t) - h_af.massRaw)| ≤
          P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t) * |Real.exp t * (1 - P.w t) - h_af.massRaw|
            ≤ Real.exp (-t) * (P.C_ode * Real.exp (-(1 / 25 : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left hM_b (le_of_lt (Real.exp_pos _))
          _ = P.C_ode * (Real.exp (-t) * Real.exp (-(1 / 25 : ℝ) * t)) := by ring
          _ = P.C_ode * Real.exp (-(26 / 25 : ℝ) * t) := by
              rw [← Real.exp_add]; congr 2; ring
          _ ≤ P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt (Real.exp_pos _))
      have hrad_err : |(@seedG_num P t) - (2 * afMassSeed / ‖y‖)| ≤
          3 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := by
        rw [hdiff_id]
        exact (abs_add_le _ _).trans (by linarith)
      have hexp_rpow : Real.exp (-(26 / 25 : ℝ) * t) ≤ 5 * ‖y‖ ^ (-(26 / 25 : ℝ)) := by
        have hmul : -(26 / 25 : ℝ) * t = (-t) * (26 / 25 : ℝ) := by ring
        rw [hmul, Real.exp_mul, hexp_nt, div_eq_mul_inv,
            Real.mul_rpow (by norm_num) (inv_nonneg.mpr (le_of_lt hr_pos)),
            Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
        have hc_le : (21 / 10 : ℝ) ^ (26 / 25 : ℝ) ≤ 5 := by
          calc (21 / 10 : ℝ) ^ (26 / 25 : ℝ)
              ≤ (21 / 10 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = (21 / 10 : ℝ) ^ 2 := Real.rpow_two _
            _ ≤ 5 := by norm_num
        exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hr_pos) _)
      have hfactor : ((seedDecayOfAfProfile P h_af).gSeed y - euclidMetric3 y) i j -
          (2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2) =
          ((@seedG_num P t) - (2 * afMassSeed / ‖y‖)) * (y i * y j / ‖y‖ ^ 2) := by
        rw [hg_form]; ring
      rw [hfactor, abs_mul]
      calc |(@seedG_num P t) - (2 * afMassSeed / ‖y‖)| * |y i * y j / ‖y‖ ^ 2|
          ≤ (3 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t)) * 1 :=
            mul_le_mul hrad_err hy_unit (abs_nonneg _) (by positivity)
        _ = 3 * P.C_ode ^ 2 * Real.exp (-(26 / 25 : ℝ) * t) := mul_one _
        _ ≤ 3 * P.C_ode ^ 2 * (5 * ‖y‖ ^ (-(26 / 25 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_rpow (by positivity)
        _ = (15 * P.C_ode ^ 2) * ‖y‖ ^ (-(26 / 25 : ℝ)) := by ring
        _ ≤ C_seed * ‖y‖ ^ (-(26 / 25 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hr_pos) _)
            change 15 * P.C_ode ^ 2 ≤ 300000000 * P.C_ode ^ 2 + 500 * afMassSeed
            nlinarith
  · obtain ⟨h1, h2, h3, h4, h5⟩ := profile_sharp_3d_decay P h_af y i j
    exact ⟨h1.trans hC_ge, fun d => (h2 d).trans hC_ge,
      fun d1 d2 => (h3 d1 d2).trans hC_ge, h4.trans hC_ge,
      fun d => (h5 d).trans hC_ge⟩

/-- Strictly positive Schwarzschild monopole / ADM mass coefficient `afMassSeed > 0`, exterior
`O(‖y‖^{-26/25})` value convergence and `O(‖y‖^{-51/25})` first-derivative convergence of
`afVacuumSeed.gSeed - euclidMetric3` to the radial Schwarzschild tensor
`(2 afMassSeed / ‖y‖) (y_i y_j / ‖y‖²)` on `{‖y‖ ≥ 1}`, and global polynomial decay on `ℝ³`. -/
theorem exists_afVacuumSeed_asymptotics :
    ∃ (afMassSeed C_seed : ℝ),
      0 < afMassSeed ∧ 1 ≤ C_seed ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖y‖ →
          |(afVacuumSeed.gSeed y - euclidMetric3 y) i j -
            (2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2)| ≤
            C_seed * ‖y‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖y‖ →
          DifferentiableAt ℝ
            (fun z : Vec3 =>
              (afVacuumSeed.gSeed z - euclidMetric3 z) i j -
                (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y ∧
          ∀ d : Fin 3,
            |pderiv3 d
              (fun z : Vec3 =>
                (afVacuumSeed.gSeed z - euclidMetric3 z) i j -
                  (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) y| ≤
              C_seed * ‖y‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (y : Vec3) (i j : Fin 3),
        (1 + ‖y‖) * |(afVacuumSeed.gSeed y - euclidMetric3 y) i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖y‖) ^ 2 *
            |pderiv3 d (fun z => (afVacuumSeed.gSeed z - euclidMetric3 z) i j) y| ≤ C_seed) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖y‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1
              (fun z => (afVacuumSeed.gSeed z - euclidMetric3 z) i j)) y| ≤ C_seed) ∧
        (1 + ‖y‖) ^ (38 / 25 : ℝ) * |afVacuumSeed.kSeed y i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖y‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun z => afVacuumSeed.kSeed z i j) y| ≤ C_seed)) :=
  exists_seedDecayOfAfProfile_asymptotics afProfile afAsymptotics

end

end TruthMines.VacuumTrappedSurfaces
