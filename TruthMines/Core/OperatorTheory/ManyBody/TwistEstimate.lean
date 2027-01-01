/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.PeriodicCharge
public import TruthMines.Core.OperatorTheory.ManyBody.LocalBounds

/-! Quantitative, complementary-window estimate for opposite global twists. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

open TruthMines.Core.LinearAlgebra

variable {L r : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Entry multiplier after conjugating by the specified charge twist. -/
noncomputable def twistConjugation (q : σ → ℤ) (sign : ℤ)
    (H : Matrix (Configuration L σ) (Configuration L σ) ℂ) :
    Matrix (Configuration L σ) (Configuration L σ) ℂ :=
  fun x y => chargePhase L (sign * (chargeMoment q y - chargeMoment q x)) * H x y

/-- The mean of the opposite twist conjugations, minus the original matrix. -/
noncomputable def centeredTwist (q : σ → ℤ)
    (H : Matrix (Configuration L σ) (Configuration L σ) ℂ) :
    Matrix (Configuration L σ) (Configuration L σ) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (twistConjugation q 1 H + twistConjugation q (-1) H) - H

/-- The averaged scalar perturbation of a matrix entry. -/
noncomputable def phaseError (L : ℕ) (a : ℤ) : ℝ := (chargePhase L a).re - 1

private theorem phaseError_eq_cos (a : ℤ) :
    phaseError L a = Real.cos (2 * Real.pi * (a : ℝ) / (L : ℝ)) - 1 := by
  simp [phaseError, chargePhase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

omit [Fintype σ] [DecidableEq σ] in
private theorem centeredTwist_apply (q : σ → ℤ)
    (H : Matrix (Configuration L σ) (Configuration L σ) ℂ) (x y : Configuration L σ) :
    centeredTwist q H x y = (phaseError L (chargeMoment q y - chargeMoment q x) : ℂ) * H x y := by
  unfold centeredTwist
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, twistConjugation,
    one_mul, neg_one_mul, ← star_chargePhase]
  set p := chargePhase L (chargeMoment q y - chargeMoment q x)
  have hp : p + star p = (2 : ℂ) * (p.re : ℂ) := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [h2]
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  change ((1 / 2 : ℝ) : ℂ) * (p * H x y + star p * H x y) - H x y =
    ((p.re - 1 : ℝ) : ℂ) * H x y
  rw [← add_mul, hp]
  push_cast
  ring

private theorem energy_twisted (q : σ → ℤ) (sign : ℤ)
    (H : Matrix (Configuration L σ) (Configuration L σ) ℂ) (ψ : SpinSpace L σ) :
    energy H ((globalTwistMatrix q sign).toEuclideanLin ψ) =
      energy (twistConjugation q sign H) ψ := by
  simp only [energy, inner_matrix_entries, globalTwist_apply, star_mul, star_chargePhase,
    twistConjugation]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show sign * (chargeMoment q y - chargeMoment q x) =
    sign * chargeMoment q y + -(sign * chargeMoment q x) by ring, chargePhase_add]
  ring

private theorem energy_centeredTwist (q : σ → ℤ)
    (H : Matrix (Configuration L σ) (Configuration L σ) ℂ) (ψ : SpinSpace L σ) :
    energy (centeredTwist q H) ψ =
      (energy H ((globalTwistMatrix q 1).toEuclideanLin ψ) +
        energy H ((globalTwistMatrix q (-1)).toEuclideanLin ψ)) / 2 - energy H ψ := by
  rw [energy_twisted, energy_twisted]
  simp only [centeredTwist, energy, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_add_right, inner_sub_right, inner_smul_right,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- The local matrix left after averaging the two global twists. -/
noncomputable def localTwistError (L : ℕ) (q : σ → ℤ)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) : Matrix (Fin r → σ) (Fin r → σ) ℂ :=
  fun u v => (phaseError L (chargeMoment q v - chargeMoment q u) : ℂ) * h u v

omit [Fintype σ] [DecidableEq σ] in
private theorem centeredTwist_liftLocal [NeZero L] (hr : r ≤ L) (j : Fin L)
    (q : σ → ℤ) {h : Matrix (Fin r → σ) (Fin r → σ) ℂ} (hc : PreservesLocalCharge q h) :
    centeredTwist q (liftLocal (periodicWindow hr j) h) =
      liftLocal (periodicWindow hr j) (localTwistError L q h) := by
  classical
  ext x y
  rw [centeredTwist_apply]
  by_cases hs : SameSpectators (periodicWindow hr j) x y
  · by_cases hq : totalCharge q (x ∘ periodicWindow hr j) = totalCharge q (y ∘ periodicWindow hr j)
    · obtain ⟨k, hk⟩ := chargeMoment_sub_eq_window_add_multiple hr j q hs hq
      simp [liftLocal_apply, hs, localTwistError, phaseError, hk, chargePhase_add_multiple]
    · simp [liftLocal_apply, hs, localTwistError, hc _ _ hq]
  · simp [liftLocal_apply, hs]

omit [Fintype σ] [DecidableEq σ] in
private theorem centeredTwist_periodic [NeZero L] (hr : r ≤ L) (q : σ → ℤ)
    {h : Matrix (Fin r → σ) (Fin r → σ) ℂ} (hc : PreservesLocalCharge q h) :
    centeredTwist q (periodicHamiltonian hr h) = periodicHamiltonian hr (localTwistError L q h) := by
  ext x y
  rw [centeredTwist_apply]
  simp only [periodicHamiltonian, Matrix.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (congrFun (centeredTwist_liftLocal hr j q hc) x) y
  rwa [centeredTwist_apply] at he

omit [Fintype σ] [DecidableEq σ] in
private theorem chargeMoment_sub_abs_le (q : σ → ℤ) (B : ℝ)
    (hq : ∀ s, |(q s : ℝ)| ≤ B) (u v : Configuration r σ) :
    |((chargeMoment q v - chargeMoment q u : ℤ) : ℝ)| ≤ 2 * B * (r : ℝ) ^ 2 := by
  have he : (((chargeMoment q v - chargeMoment q u : ℤ) : ℝ)) =
      ∑ i : Fin r, (i.val : ℝ) * ((q (v i) : ℝ) - (q (u i) : ℝ)) := by
    simp only [chargeMoment, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub,
      Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ i : Fin r, |(i.val : ℝ) * ((q (v i) : ℝ) - (q (u i) : ℝ))| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun i : Fin r =>
          (i.val : ℝ) * ((q (v i) : ℝ) - (q (u i) : ℝ))))
    _ ≤ ∑ _i : Fin r, (r : ℝ) * (2 * B) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (i.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.isLt.le
      have hdiff : |(q (v i) : ℝ) - (q (u i) : ℝ)| ≤ 2 * B := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        linarith [hq (v i), hq (u i)]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hi hdiff (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

/-- The scalar quadratic remainder bound on a single window. -/
noncomputable def localTwistScale (L r : ℕ) (B : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * (2 * B * (r : ℝ) ^ 2) ^ 2 / (L : ℝ) ^ 2

private theorem localTwistScale_nonneg (L r : ℕ) (B : ℝ) :
    0 ≤ localTwistScale L r B := by unfold localTwistScale; positivity

private theorem phaseError_abs_le [NeZero L] (a : ℤ) (D : ℝ) (hD : 0 ≤ D)
    (ha : |(a : ℝ)| ≤ D) :
    |phaseError L a| ≤ 2 * Real.pi ^ 2 * D ^ 2 / (L : ℝ) ^ 2 := by
  have h₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  have hsq : (a : ℝ) ^ 2 ≤ D ^ 2 := (sq_le_sq).2 (by rwa [abs_of_nonneg hD])
  rw [phaseError_eq_cos, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  calc
    _ ≤ (2 * Real.pi * (a : ℝ) / (L : ℝ)) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (a : ℝ) / (L : ℝ))]
    _ = 2 * Real.pi ^ 2 * (a : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
      field_simp
    _ ≤ _ := by gcongr

omit [DecidableEq σ] in
private theorem sqrt_hsNormSq_localTwistError_le [NeZero L] (q : σ → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hq : ∀ s, |(q s : ℝ)| ≤ B)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) :
    Real.sqrt (hsNormSq (localTwistError L q h)) ≤ localTwistScale L r B * Real.sqrt (hsNormSq h) := by
  have hC := localTwistScale_nonneg L r B
  calc
    _ ≤ Real.sqrt ((localTwistScale L r B) ^ 2 * hsNormSq h) := by
      apply Real.sqrt_le_sqrt
      simp only [hsNormSq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      rw [localTwistError, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
      apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_nonneg hC (norm_nonneg _))).2
      exact mul_le_mul_of_nonneg_right (phaseError_abs_le _ _
        (by positivity) (chargeMoment_sub_abs_le q B hq u v)) (norm_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

private theorem energy_sum {ι : Type*} (s : Finset ι)
    (H : ι → Matrix (Configuration L σ) (Configuration L σ) ℂ) (ψ : SpinSpace L σ) :
    energy (∑ i ∈ s, H i) ψ = ∑ i ∈ s, energy (H i) ψ := by
  simp only [energy, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]

/-- The loss averaged over the two opposite global twists is at most the
explicit inverse-length bound. This is uniform in the total Hilbert dimension. -/
theorem mean_twist_energy_le [NeZero L] (hr : r ≤ L) (q : σ → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ s, |(q s : ℝ)| ≤ B) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ)
    (hc : PreservesLocalCharge q h) (ψ : SpinSpace L σ) (hψ : ‖ψ‖ = 1) :
    let H := periodicHamiltonian hr h
    (energy H ((globalTwistMatrix q 1).toEuclideanLin ψ) +
      energy H ((globalTwistMatrix q (-1)).toEuclideanLin ψ)) / 2 ≤
        energy H ψ + lsmConstant r B h / (L : ℝ) := by
  dsimp only
  suffices he : energy (centeredTwist q (periodicHamiltonian hr h)) ψ ≤
      lsmConstant r B h / (L : ℝ) by
    rw [energy_centeredTwist] at he
    linarith
  rw [centeredTwist_periodic hr q hc]
  unfold periodicHamiltonian
  rw [energy_sum]
  calc
    _ ≤ ∑ _j : Fin L, localTwistScale L r B * Real.sqrt (hsNormSq h) := by
      apply Finset.sum_le_sum
      intro j _
      unfold energy
      refine (Complex.re_le_norm _).trans ((norm_inner_liftLocal_le_hs
        (periodicWindow hr j) (localTwistError L q h) ψ).trans ?_)
      rw [hψ, one_pow, mul_one]
      exact sqrt_hsNormSq_localTwistError_le q B hB hq h
    _ = _ := by
      have h₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        localTwistScale, lsmConstant]
      field_simp

end TruthMines.Core.OperatorTheory.ManyBody
