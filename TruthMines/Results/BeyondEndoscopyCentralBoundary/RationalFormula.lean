/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopyCentralBoundary.ModeIntegral
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Universal Partial-Fraction Trace Formulas via Unit-Circle Residue Extraction

Evaluates the unit-circle integral representations of `hankelModeSeries k a X` and
`localCentralFactor k X t` (`k ≥ 1`, `0 < ‖X‖ < 1`, `‖t‖ < 1`) in closed algebraic form by:
1. Reflecting `z ↦ w⁻¹` on the unit circle `|z| = 1` so all interior poles come exclusively from the
   negative torus weights `2 i - k < 0` (`w^{k - 2i} = X`), with zero pole at `w = 0` for `k ≥ 1`;
2. Proving a general simple-pole Cauchy residue formula on `C(0, 1)` via Lagrange interpolation and
   iterated `dslope`;
3. Establishing the universal partial-fraction trace formulas and the `k ≥ 3` Molien reciprocity
   functional equation across `X ↦ X⁻¹`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.BeyondEndoscopyCentralBoundary

open Complex Metric Set Filter Topology Polynomial
open scoped BigOperators Classical

/-! ## Section 1: Unit-circle inversion reflection and torus-weight symmetry -/

lemma circleMap_zero_one_two_pi_sub (θ : ℝ) :
    circleMap (0 : ℂ) 1 (2 * Real.pi - θ) = (circleMap (0 : ℂ) 1 θ)⁻¹ := by
  simp only [circleMap, zero_add, ofReal_one, one_mul]
  have hexp : (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I - (θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]

/-- Inversion reflection `z ↦ w⁻¹` on the unit circle `C(0, 1)` preserving `dz / z`. -/
theorem circleIntegral_inv_mul_reflect (h : ℂ → ℂ) :
    (∮ z in C((0 : ℂ), 1), z⁻¹ * h z) = (∮ w in C((0 : ℂ), 1), w⁻¹ * h (w⁻¹)) := by
  unfold circleIntegral
  have h1 : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) 1) θ •
      ((circleMap (0 : ℂ) 1 θ)⁻¹ * h (circleMap (0 : ℂ) 1 θ)) =
      Complex.I * h (circleMap (0 : ℂ) 1 θ) := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul]
    have hne : circleMap (0 : ℂ) 1 θ ≠ 0 := by
      simp [circleMap, Complex.exp_ne_zero]
    calc (circleMap (0 : ℂ) 1 θ * Complex.I) * ((circleMap (0 : ℂ) 1 θ)⁻¹ * h (circleMap (0 : ℂ) 1 θ))
        = (circleMap (0 : ℂ) 1 θ * (circleMap (0 : ℂ) 1 θ)⁻¹) *
            (Complex.I * h (circleMap (0 : ℂ) 1 θ)) := by ring
      _ = Complex.I * h (circleMap (0 : ℂ) 1 θ) := by rw [mul_inv_cancel₀ hne, one_mul]
  have h2 : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) 1) θ •
      ((circleMap (0 : ℂ) 1 θ)⁻¹ * h ((circleMap (0 : ℂ) 1 θ)⁻¹)) =
      Complex.I * h (circleMap (0 : ℂ) 1 (2 * Real.pi - θ)) := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul]
    have hne : circleMap (0 : ℂ) 1 θ ≠ 0 := by
      simp [circleMap, Complex.exp_ne_zero]
    calc (circleMap (0 : ℂ) 1 θ * Complex.I) *
          ((circleMap (0 : ℂ) 1 θ)⁻¹ * h ((circleMap (0 : ℂ) 1 θ)⁻¹))
        = (circleMap (0 : ℂ) 1 θ * (circleMap (0 : ℂ) 1 θ)⁻¹) *
            (Complex.I * h ((circleMap (0 : ℂ) 1 θ)⁻¹)) := by ring
      _ = Complex.I * h ((circleMap (0 : ℂ) 1 θ)⁻¹) := by rw [mul_inv_cancel₀ hne, one_mul]
      _ = Complex.I * h (circleMap (0 : ℂ) 1 (2 * Real.pi - θ)) := by
            rw [circleMap_zero_one_two_pi_sub θ]
  simp_rw [h1, h2]
  have href := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => Complex.I * h (circleMap (0 : ℂ) 1 θ)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simpa only [sub_self, sub_zero] using href.symm

/-- Order-reversing involution `i ↦ k - i` on `Fin (k + 1)` negating `torusWeight k`. -/
def revFin (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨k - i.val, by omega⟩

lemma revFin_involutive (k : ℕ) : Function.Involutive (revFin k) := by
  intro ⟨i, hi⟩
  ext
  dsimp [revFin]
  omega

lemma torusWeight_revFin (k : ℕ) (i : Fin (k + 1)) :
    torusWeight k (revFin k i) = -torusWeight k i := by
  unfold torusWeight revFin
  have hle : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  dsimp
  omega

lemma prod_torusWeight_inv (k : ℕ) (X : ℂ) (w : ℂ) :
    (∏ i : Fin (k + 1), (1 - X * (w⁻¹) ^ torusWeight k i)⁻¹) =
      ∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹ := by
  have heq : ∀ i : Fin (k + 1),
      (1 - X * (w⁻¹) ^ torusWeight k i)⁻¹ = (1 - X * w ^ torusWeight k (revFin k i))⁻¹ := by
    intro i
    rw [torusWeight_revFin, inv_zpow, ← zpow_neg]
  simp_rw [heq]
  exact Equiv.prod_comp (revFin_involutive k).toPerm (fun i => (1 - X * w ^ torusWeight k i)⁻¹)

/-- Reflected unit-circle integral for `hankelModeSeries k a X` with only positive `w^{2a}` weight. -/
theorem hankelModeSeries_eq_reflected_circleIntegral (k a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    hankelModeSeries k a X =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C((0 : ℂ), 1),
          w⁻¹ * (w ^ (2 * a) * (1 - w ^ 2) *
            (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))) := by
  rw [hankelModeSeries_eq_circleIntegral k a hX]
  congr 1
  have h1 : (∮ z in C((0 : ℂ), 1),
      z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
        (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)) =
    (∮ z in C((0 : ℂ), 1),
      z⁻¹ * (z ^ (-2 * (a : ℤ)) * (1 - z ^ (-2 : ℤ)) *
        (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) := by
    refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
    have hpow : z ^ (-2 * (a : ℤ) - 1) = z⁻¹ * z ^ (-2 * (a : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz0]; congr 1; ring
    rw [hpow]; ring
  rw [h1, circleIntegral_inv_mul_reflect]
  refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
  rw [prod_torusWeight_inv k X w]
  have hp1 : (w⁻¹) ^ (-2 * (a : ℤ)) = w ^ (2 * a) := by
    rw [inv_zpow, ← zpow_neg]
    have he : -(-2 * (a : ℤ)) = ((2 * a : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_natCast]
  have hp2 : (w⁻¹) ^ (-2 : ℤ) = w ^ 2 := by
    rw [inv_zpow, ← zpow_neg]
    norm_num
  rw [hp1, hp2]

/-- Reflected unit-circle integral for `localCentralFactor k X t`. -/
theorem localCentralFactor_eq_reflected_circleIntegral (k : ℕ) {X t : ℂ}
    (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor k X t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C((0 : ℂ), 1),
          w⁻¹ * ((1 - w ^ 2) * (1 - t * w ^ 2)⁻¹ *
            (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))) := by
  rw [localCentralFactor_eq_circleIntegral k hX ht]
  congr 1
  have h1 : (∮ z in C((0 : ℂ), 1),
      z⁻¹ * (1 - z ^ (-2 : ℤ)) * (1 - t * z ^ (-2 : ℤ))⁻¹ *
        (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)) =
    (∮ z in C((0 : ℂ), 1),
      z⁻¹ * ((1 - z ^ (-2 : ℤ)) * (1 - t * z ^ (-2 : ℤ))⁻¹ *
        (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) := by
    refine circleIntegral.integral_congr zero_le_one fun _ _ => by ring
  rw [h1, circleIntegral_inv_mul_reflect]
  refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
  rw [prod_torusWeight_inv k X w]
  have hp2 : (w⁻¹) ^ (-2 : ℤ) = w ^ 2 := by
    rw [inv_zpow, ← zpow_neg]; norm_num
  rw [hp2]

/-- Auxiliary `w⁻³ (1 - w²)` unit-circle reflection identity underlying Molien reciprocity. -/
theorem circleIntegral_neg_three_eq_neg_hankelModeSeries (k : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C((0 : ℂ), 1),
        w ^ (-3 : ℤ) * (1 - w ^ 2) *
          (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)) =
    -hankelModeSeries k 0 X := by
  rw [hankelModeSeries_eq_reflected_circleIntegral k 0 hX]
  simp only [mul_zero, pow_zero, one_mul]
  have hneg_pull : -((2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C((0 : ℂ), 1), w⁻¹ * ((1 - w ^ 2) *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)))) =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C((0 : ℂ), 1), (-1 : ℂ) * (w⁻¹ * ((1 - w ^ 2) *
          (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)))) := by
    rw [circleIntegral.integral_const_mul]; ring
  rw [hneg_pull]
  congr 1
  have h1 : (∮ w in C((0 : ℂ), 1),
      w ^ (-3 : ℤ) * (1 - w ^ 2) * (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)) =
    (∮ w in C((0 : ℂ), 1),
      w⁻¹ * (w ^ (-2 : ℤ) * (1 - w ^ 2) *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))) := by
    refine circleIntegral.integral_congr zero_le_one fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hw
    have hp : w ^ (-3 : ℤ) = w⁻¹ * w ^ (-2 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hw0]; norm_num
    rw [hp]; ring
  rw [h1, circleIntegral_inv_mul_reflect]
  refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
  have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
  rw [prod_torusWeight_inv k X z]
  have hp1 : (z⁻¹) ^ (-2 : ℤ) = z ^ 2 := by rw [inv_zpow, ← zpow_neg]; norm_num
  rw [hp1, inv_pow]
  have hsub : z ^ 2 * (1 - (z ^ 2)⁻¹) = -(1 - z ^ 2) := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    calc z ^ 2 * (1 - (z ^ 2)⁻¹) = z ^ 2 - z ^ 2 * (z ^ 2)⁻¹ := by ring
      _ = z ^ 2 - 1 := by rw [mul_inv_cancel₀ hz2]
      _ = -(1 - z ^ 2) := by ring
  linear_combination z⁻¹ * (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹) * hsub

/-! ## Section 2: Simple-pole Cauchy residue formula on `C(0, 1)` via `dslope` -/

private lemma exists_differentiableOn_div_prod_sub {R : ℝ} (hR : 1 < R) {H : ℂ → ℂ}
    (Z : Finset ℂ) (hH : DifferentiableOn ℂ H (ball (0 : ℂ) R))
    (hZ : ∀ ζ ∈ Z, ζ ∈ ball (0 : ℂ) 1 ∧ H ζ = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (0 : ℂ) R) ∧
      ∀ w : ℂ, (∀ ζ ∈ Z, w ≠ ζ) → G w = H w / ∏ ζ ∈ Z, (w - ζ) := by
  induction Z using Finset.cons_induction generalizing H with
  | empty =>
    refine ⟨H, hH, fun w _ => by simp⟩
  | cons ζ₀ Z hζ₀ ih =>
    have hmem₀ : ζ₀ ∈ ball (0 : ℂ) 1 ∧ H ζ₀ = 0 := hZ ζ₀ (Finset.mem_cons.mpr (Or.inl rfl))
    have hζ₀_R : ζ₀ ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hmem₀.1
    let H₁ : ℂ → ℂ := dslope H ζ₀
    have hH₁ : DifferentiableOn ℂ H₁ (ball (0 : ℂ) R) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds hζ₀_R)).mpr hH
    have hZ₁ : ∀ ζ ∈ Z, ζ ∈ ball (0 : ℂ) 1 ∧ H₁ ζ = 0 := by
      intro ζ hζ
      have hm := hZ ζ (Finset.mem_cons.mpr (Or.inr hζ))
      have hne : ζ ≠ ζ₀ := fun h => hζ₀ (h ▸ hζ)
      refine ⟨hm.1, ?_⟩
      simp [H₁, dslope_of_ne _ hne, slope_def_field, hm.2, hmem₀.2]
    obtain ⟨G, hG_diff, hG_eq⟩ := ih hH₁ hZ₁
    refine ⟨G, hG_diff, fun w hw => ?_⟩
    have hw₀ : w ≠ ζ₀ := hw ζ₀ (Finset.mem_cons.mpr (Or.inl rfl))
    have hwZ : ∀ ζ ∈ Z, w ≠ ζ := fun ζ hζ => hw ζ (Finset.mem_cons.mpr (Or.inr hζ))
    rw [hG_eq w hwZ, Finset.prod_cons]
    have hH₁w : H₁ w = H w / (w - ζ₀) := by
      simp [H₁, dslope_of_ne _ hw₀, slope_def_field, hmem₀.2]
    rw [hH₁w, div_div]

/-- General simple-pole Cauchy residue formula on the unit circle `C(0, 1)` for a function `F`
holomorphic on `ball 0 R` (`1 < R`) divided by `∏_{ζ ∈ Z} (w - ζ)` with `Z ⊂ ball 0 1`. -/
theorem circleIntegral_div_prod_sub {R : ℝ} (hR : 1 < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R)) (Z : Finset ℂ)
    (hZ : ∀ ζ ∈ Z, ζ ∈ ball (0 : ℂ) 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C((0 : ℂ), 1), F w / ∏ ζ ∈ Z, (w - ζ)) =
      ∑ ζ ∈ Z, F ζ / ∏ η ∈ Z.erase ζ, (ζ - η) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let L : ℂ → ℂ := fun w =>
    ∑ ζ ∈ Z, F ζ * ∏ η ∈ Z.erase ζ, ((w - η) / (ζ - η))
  have hL_diff : Differentiable ℂ L := by
    refine Differentiable.fun_sum fun ζ _ => Differentiable.const_mul ?_ _
    clear hF
    have hprod : ∀ S : Finset ℂ, Differentiable ℂ (fun w : ℂ => ∏ η ∈ S, ((w - η) / (ζ - η))) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => exact differentiable_const 1
      | cons a S ha ih =>
        have heq : (fun w : ℂ => ∏ η ∈ Finset.cons a S ha, ((w - η) / (ζ - η))) =
            fun w : ℂ => ((w - a) * (ζ - a)⁻¹) * ∏ η ∈ S, ((w - η) / (ζ - η)) := by
          ext w; rw [Finset.prod_cons]; simp [div_eq_mul_inv]
        rw [heq]
        exact ((differentiable_id.sub (differentiable_const a)).mul_const _).mul ih
    exact hprod (Z.erase ζ)
  have hFL_vanish : ∀ ζ₀ ∈ Z, ζ₀ ∈ ball (0 : ℂ) 1 ∧ (F ζ₀ - L ζ₀) = 0 := by
    intro ζ₀ hζ₀
    refine ⟨hZ ζ₀ hζ₀, sub_eq_zero.mpr ?_⟩
    dsimp only [L]
    rw [Finset.sum_eq_single ζ₀]
    · have h1 : ∏ η ∈ Z.erase ζ₀, ((ζ₀ - η) / (ζ₀ - η)) = 1 := by
        refine Finset.prod_eq_one fun η hη => ?_
        have hne : ζ₀ - η ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hη))
        exact div_self hne
      rw [h1, mul_one]
    · intro ζ hζ hne
      have hmem_er : ζ₀ ∈ Z.erase ζ := Finset.mem_erase.mpr ⟨hne.symm, hζ₀⟩
      have h0 : ∏ η ∈ Z.erase ζ, ((ζ₀ - η) / (ζ - η)) = 0 :=
        Finset.prod_eq_zero hmem_er (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hζ₀ hnot
  obtain ⟨G, hG_diff, hG_eq⟩ := exists_differentiableOn_div_prod_sub hR Z
    (hF.sub hL_diff.differentiableOn) hFL_vanish
  have hG_int_zero : (∮ w in C((0 : ℂ), 1), G w) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero zero_le_one ?_
    exact (hG_diff.mono ((closure_ball (0 : ℂ) one_ne_zero).trans_subset
      (closedBall_subset_ball hR))).diffContOnCl
  have hG_cint : CircleIntegrable G 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one ?_
    exact hG_diff.continuousOn.mono ((sphere_subset_closedBall).trans (closedBall_subset_ball hR))
  let term : ℂ → ℂ → ℂ := fun ζ w => (F ζ / ∏ η ∈ Z.erase ζ, (ζ - η)) * (w - ζ)⁻¹
  have hterm_cint : ∀ ζ ∈ Z, CircleIntegrable (term ζ) 0 1 := by
    intro ζ hζ
    refine ContinuousOn.circleIntegrable zero_le_one fun w hw => ?_
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hζ1 : ‖ζ‖ < 1 := by simpa [mem_ball, dist_zero_right] using hZ ζ hζ
    have hne : w - ζ ≠ 0 := by
      intro h0
      have : w = ζ := sub_eq_zero.mp h0
      subst this; linarith
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)).continuousWithinAt
  have hdecomp : EqOn (fun w => F w / ∏ ζ ∈ Z, (w - ζ))
      (fun w => G w + (∑ ζ ∈ Z, term ζ) w) (sphere (0 : ℂ) 1) := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hw_ne : ∀ ζ ∈ Z, w ≠ ζ := by
      intro ζ hζ h0
      have hζ1 : ‖ζ‖ < 1 := by simpa [mem_ball, dist_zero_right] using hZ ζ hζ
      subst h0; linarith
    dsimp only
    rw [Finset.sum_apply, hG_eq w hw_ne, Pi.sub_apply]
    have hLw : L w / ∏ η ∈ Z, (w - η) = ∑ ζ ∈ Z, term ζ w := by
      dsimp only [L, term]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ζ hζ => ?_
      rw [← Finset.mul_prod_erase Z (fun η => w - η) hζ, Finset.prod_div_distrib]
      set PW : ℂ := ∏ η ∈ Z.erase ζ, (w - η)
      set PZ : ℂ := ∏ η ∈ Z.erase ζ, (ζ - η)
      have hp_ne : PW ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun η hη =>
          sub_ne_zero.mpr (hw_ne η (Finset.mem_of_mem_erase hη))
      calc (F ζ * (PW / PZ)) / ((w - ζ) * PW)
          = F ζ * ((PW / PW) / (PZ * (w - ζ))) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ = F ζ * (1 / (PZ * (w - ζ))) := by rw [div_self hp_ne]
        _ = (F ζ / PZ) * (w - ζ)⁻¹ := by
              simp only [div_eq_mul_inv, mul_inv]; ring
    rw [sub_div, hLw, sub_add_cancel]
  have hsum_fn : (∮ z in C((0 : ℂ), 1), (∑ ζ ∈ Z, term ζ) z) =
      ∮ z in C((0 : ℂ), 1), ∑ ζ ∈ Z, term ζ z :=
    circleIntegral.integral_congr zero_le_one fun z _ => by simp [Finset.sum_apply]
  rw [circleIntegral.integral_congr zero_le_one hdecomp,
    circleIntegral.integral_add hG_cint (CircleIntegrable.sum Z hterm_cint),
    hG_int_zero, zero_add, hsum_fn, circleIntegral.integral_fun_sum hterm_cint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  dsimp only [term]
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (hZ ζ hζ)]
  calc (2 * Real.pi * Complex.I)⁻¹ * ((F ζ / ∏ η ∈ Z.erase ζ, (ζ - η)) * (2 * Real.pi * Complex.I))
      = ((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I)) *
          (F ζ / ∏ η ∈ Z.erase ζ, (ζ - η)) := by ring
    _ = F ζ / ∏ η ∈ Z.erase ζ, (ζ - η) := by rw [inv_mul_cancel₀ hpi, one_mul]

/-! ## Section 3: Explicit `m`-th roots `rootOf m Z j` and orthogonal root averages -/

/-- Primitive `m`-th root of unity `exp(2πi / m)`. -/
def primRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- The `m` distinct roots of `w^m = Z` (`Z ≠ 0`), indexed by `j : Fin m`. -/
def rootOf (m : ℕ) (Z : ℂ) (j : Fin m) : ℂ :=
  Complex.exp (Complex.log Z / (m : ℂ)) * (primRoot m) ^ j.val

lemma primRoot_ne_zero (m : ℕ) : primRoot m ≠ 0 :=
  Complex.exp_ne_zero _

lemma rootOf_ne_zero (m : ℕ) (Z : ℂ) (j : Fin m) : rootOf m Z j ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (primRoot_ne_zero m))

lemma primRoot_pow_self {m : ℕ} (hm : 1 ≤ m) : (primRoot m) ^ m = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold primRoot
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_two_pi_mul_I]

lemma primRoot_pow_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (primRoot m) ^ r = 1 ↔ m ∣ r := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h
    unfold primRoot at h
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h1 : (r : ℂ) / (m : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      calc ((r : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I)
          = (r : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have h2 : (r : ℂ) = (m : ℂ) * (n : ℂ) := by
      rw [div_eq_iff hm0] at h1
      linear_combination h1
    have h3 : (r : ℤ) = (m : ℤ) * n := by exact_mod_cast h2
    have hn_nonneg : 0 ≤ n := by
      by_contra! hneg
      have : (m : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hneg
      omega
    refine ⟨n.toNat, ?_⟩
    have : (r : ℤ) = (m : ℤ) * (n.toNat : ℤ) := by
      rwa [Int.toNat_of_nonneg hn_nonneg]
    exact_mod_cast this
  · rintro ⟨q, rfl⟩
    rw [pow_mul, primRoot_pow_self hm, one_pow]

lemma rootOf_pow {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) (j : Fin m) :
    (rootOf m Z j) ^ m = Z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rootOf
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_log hZ,
    ← pow_mul, mul_comm j.val m, pow_mul, primRoot_pow_self hm, one_pow, mul_one]

lemma norm_rootOf_lt_one {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ0 : Z ≠ 0) (hZ1 : ‖Z‖ < 1)
    (j : Fin m) : ‖rootOf m Z j‖ < 1 := by
  by_contra! hge
  have h1 : (1 : ℝ) ≤ ‖rootOf m Z j‖ ^ m := one_le_pow₀ hge
  rw [← norm_pow, rootOf_pow hm hZ0] at h1
  linarith

lemma rootOf_injective {m : ℕ} (hm : 1 ≤ m) (Z : ℂ) :
    Function.Injective (rootOf m Z) := by
  intro j₁ j₂ h
  unfold rootOf at h
  have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) h
  wlog hle : j₁.val ≤ j₂.val generalizing j₁ j₂
  · exact (this h.symm h1.symm (by omega)).symm
  have hd : (primRoot m) ^ (j₂.val - j₁.val) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero j₁.val (primRoot_ne_zero m))
    rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h1]
  obtain ⟨q, hq⟩ := (primRoot_pow_eq_one_iff hm _).mp hd
  have hlt : j₂.val - j₁.val < m := by omega
  have hq0 : q = 0 := by
    by_contra hq0
    have hmq : m ≤ m * q := by
      simpa using Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr hq0)
    rw [hq] at hlt
    exact absurd hlt (not_lt.mpr hmq)
  rw [hq0, mul_zero] at hq
  ext; omega

lemma poly_X_pow_sub_C_eq_prod_rootOf {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) :
    (Polynomial.X ^ m - Polynomial.C Z : Polynomial ℂ) =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (rootOf m Z j)) := by
  let P : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C Z
  let Q : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (rootOf m Z j))
  change P = Q
  by_contra hne
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C Z (by omega)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp
  have hdeg_lt : (P - Q).natDegree < m := by
    have hcoeff : ∀ n ≥ m, (P - Q).coeff n = 0 := by
      intro n hn
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hn with rfl | hgt
      · rw [← hP_deg, Polynomial.coeff_natDegree, hP_monic.leadingCoeff, hP_deg,
          ← hQ_deg, Polynomial.coeff_natDegree, hQ_monic.leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), sub_self]
    rcases Nat.eq_zero_or_pos (P - Q).natDegree with h0 | hpos
    · omega
    · by_contra! hge
      have hlead_ne : (P - Q).coeff (P - Q).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
      exact hlead_ne (hcoeff _ hge)
  let Rset : Finset ℂ := Finset.univ.image (rootOf m Z)
  have hcard : Rset.card = m := by
    rw [Finset.card_image_of_injective _ (rootOf_injective hm Z), Finset.card_fin]
  have hsub : Rset.val ⊆ (P - Q).roots := by
    rw [Multiset.subset_iff]
    intro r hr
    rw [Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot, Polynomial.eval_sub]
    have hr_mem : r ∈ Rset := hr
    rw [Finset.mem_image] at hr_mem
    obtain ⟨j, _, rfl⟩ := hr_mem
    have hP0 : P.eval (rootOf m Z j) = 0 := by
      simp [P, rootOf_pow hm hZ j]
    have hQ0 : Q.eval (rootOf m Z j) = 0 := by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hP0, hQ0, sub_self]
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  omega

lemma prod_sub_rootOf {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) (w : ℂ) :
    ∏ j : Fin m, (w - rootOf m Z j) = w ^ m - Z := by
  have hpoly := congrArg (Polynomial.eval w) (poly_X_pow_sub_C_eq_prod_rootOf hm hZ)
  simpa [Polynomial.eval_prod] using hpoly.symm

lemma prod_erase_rootOf_sub {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) (j₀ : Fin m) :
    ∏ j ∈ Finset.univ.erase j₀, (rootOf m Z j₀ - rootOf m Z j) =
      (m : ℂ) * (rootOf m Z j₀) ^ (m - 1) := by
  have hpoly := poly_X_pow_sub_C_eq_prod_rootOf hm hZ
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin m => (Polynomial.X - Polynomial.C (rootOf m Z j))) (Finset.mem_univ j₀)] at hpoly
  have hder := congrArg (fun p : Polynomial ℂ => (Polynomial.derivative p).eval (rootOf m Z j₀)) hpoly
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
    sub_zero, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, sub_self, zero_mul, add_zero, Polynomial.eval_prod] at hder
  exact hder.symm

/-- Orthogonal root-power average over the `m` roots of `u^m = Z`. -/
theorem avg_rootOf_pow {m : ℕ} (hm : 1 ≤ m) {Z : ℂ} (hZ : Z ≠ 0) (r : ℕ) :
    (m : ℂ)⁻¹ * (∑ j : Fin m, (rootOf m Z j) ^ r) =
      if m ∣ r then Z ^ (r / m) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r₀ : ℂ := Complex.exp (Complex.log Z / (m : ℂ))
  have hr₀_pow : r₀ ^ m = Z := by
    dsimp [r₀]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_log hZ]
  have hrew : ∑ j : Fin m, (rootOf m Z j) ^ r =
      r₀ ^ r * ∑ j ∈ Finset.range m, ((primRoot m) ^ r) ^ j := by
    have hfn : (fun j : Fin m => (rootOf m Z j) ^ r) =
        fun j : Fin m => (r₀ * (primRoot m) ^ j.val) ^ r := by
      ext j; rfl
    rw [hfn, Fin.sum_univ_eq_sum_range (fun j => (r₀ * (primRoot m) ^ j) ^ r) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm j r, pow_mul]
  rw [hrew]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω1 : (primRoot m) ^ (m * q) = 1 := (primRoot_pow_eq_one_iff hm _).mpr ⟨q, rfl⟩
    rw [hω1, Nat.mul_div_cancel_left q (by omega)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, pow_mul, hr₀_pow]
    calc (m : ℂ)⁻¹ * (Z ^ q * (m : ℂ)) = ((m : ℂ)⁻¹ * (m : ℂ)) * Z ^ q := by ring
      _ = Z ^ q := by rw [inv_mul_cancel₀ hm0, one_mul]
  · have hω_ne : (primRoot m) ^ r ≠ 1 := fun h => hdvd ((primRoot_pow_eq_one_iff hm r).mp h)
    rw [geom_sum_eq hω_ne, ← pow_mul, mul_comm r m, pow_mul, primRoot_pow_self hm, one_pow,
      sub_self, zero_div, mul_zero, mul_zero]

/-! ## Section 4: Master Partial-Fraction Trace Formula and Molien Reciprocity -/

/-- Indices `i ∈ Fin (k + 1)` with strictly negative torus weight `2i - k < 0`. -/
def negWeightIndices (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i : Fin (k + 1) => 2 * i.val < k

/-- Indices `i ∈ Fin (k + 1)` with non-negative torus weight `2i - k ≥ 0`. -/
def nonnegWeightIndices (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i : Fin (k + 1) => ¬ (2 * i.val < k)

lemma sum_negWeightIndices_ge (k : ℕ) :
    k ≤ ∑ i ∈ negWeightIndices k, (k - 2 * i.val) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ∈ negWeightIndices k := by
      simp [negWeightIndices]; omega
    have hle := Finset.single_le_sum (f := fun i : Fin (k + 1) => k - 2 * i.val)
      (fun _ _ => Nat.zero_le _) h0
    simpa using hle

/-- Root set of `w^{k - 2i} - X = 0` inside `ball 0 1` for a negative-weight index `i`. -/
def weightRootSet (k : ℕ) (X : ℂ) (i : Fin (k + 1)) : Finset ℂ :=
  Finset.univ.image (rootOf (k - 2 * i.val) X)

lemma pairwiseDisjoint_weightRootSet (k : ℕ) {X : ℂ} (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) :
    ((negWeightIndices k : Set (Fin (k + 1)))).PairwiseDisjoint (weightRootSet k X) := by
  intro i₁ hi₁ i₂ hi₂ hne
  rw [Finset.mem_coe, negWeightIndices, Finset.mem_filter] at hi₁ hi₂
  rw [Function.onFun, Finset.disjoint_left]
  intro ζ hζ₁ hζ₂
  simp only [weightRootSet, Finset.mem_image] at hζ₁ hζ₂
  obtain ⟨j₁, _, rfl⟩ := hζ₁
  obtain ⟨j₂, _, heq⟩ := hζ₂
  let r₁ : ℕ := k - 2 * i₁.val
  let r₂ : ℕ := k - 2 * i₂.val
  let ζ₀ : ℂ := rootOf (k - 2 * i₁.val) X j₁
  have hr₁ : 1 ≤ r₁ := by dsimp [r₁]; omega
  have hr₂ : 1 ≤ r₂ := by dsimp [r₂]; omega
  have hp₁ : ζ₀ ^ r₁ = X := rootOf_pow hr₁ hX0 j₁
  have hp₂ : ζ₀ ^ r₂ = X := by
    dsimp [ζ₀, r₂]; rw [← heq]; exact rootOf_pow hr₂ hX0 j₂
  have hnorm_lt : ‖ζ₀‖ < 1 := norm_rootOf_lt_one hr₁ hX0 hX1 j₁
  have hnorm_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (rootOf_ne_zero r₁ X j₁)
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  have hr_eq : r₁ = r₂ := by
    by_contra hr_ne
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · have hpow_lt : ‖ζ₀‖ ^ (r₂ - r₁) < 1 :=
        pow_lt_one₀ hnorm_pos.le hnorm_lt (by omega)
      have hn₂ : ‖X‖ = ‖X‖ * ‖ζ₀‖ ^ (r₂ - r₁) := by
        calc ‖X‖ = ‖ζ₀ ^ r₂‖ := by rw [hp₂]
          _ = ‖ζ₀‖ ^ (r₁ + (r₂ - r₁)) := by rw [norm_pow]; congr 1; omega
          _ = ‖ζ₀‖ ^ r₁ * ‖ζ₀‖ ^ (r₂ - r₁) := pow_add _ _ _
          _ = ‖X‖ * ‖ζ₀‖ ^ (r₂ - r₁) := by rw [← norm_pow, hp₁]
      nlinarith
    · have hpow_lt : ‖ζ₀‖ ^ (r₁ - r₂) < 1 :=
        pow_lt_one₀ hnorm_pos.le hnorm_lt (by omega)
      have hn₁ : ‖X‖ = ‖X‖ * ‖ζ₀‖ ^ (r₁ - r₂) := by
        calc ‖X‖ = ‖ζ₀ ^ r₁‖ := by rw [hp₁]
          _ = ‖ζ₀‖ ^ (r₂ + (r₁ - r₂)) := by rw [norm_pow]; congr 1; omega
          _ = ‖ζ₀‖ ^ r₂ * ‖ζ₀‖ ^ (r₁ - r₂) := pow_add _ _ _
          _ = ‖X‖ * ‖ζ₀‖ ^ (r₁ - r₂) := by rw [← norm_pow, hp₂]
      nlinarith
  apply hne
  dsimp [r₁, r₂] at hr_eq
  ext
  omega

/-- Unified unit-circle residue evaluation for torus-weight products. -/
theorem torusWeight_circleIntegral_partialFraction (k : ℕ) (e₀ : ℤ) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) {R : ℝ} (hR : 1 < R)
    (hXR : ∀ s : ℕ, s ≤ k → ‖X‖ * R ^ s < 1) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (he₀ : 0 ≤ e₀ + ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ)) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ w in C((0 : ℂ), 1),
          w ^ e₀ * φ w * (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)) =
      ∑ i₀ ∈ negWeightIndices k,
        ((k - 2 * i₀.val : ℕ) : ℂ)⁻¹ *
          ∑ j₀ : Fin (k - 2 * i₀.val),
            ((rootOf (k - 2 * i₀.val) X j₀) ^ (e₀ + 1) * φ (rootOf (k - 2 * i₀.val) X j₀)) /
              ∏ i ∈ Finset.univ.erase i₀,
                (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
  set S_k : ℕ := ∑ i ∈ negWeightIndices k, (k - 2 * i.val)
  have hS_cast : (S_k : ℤ) = ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
    simp [S_k]
  set N : ℕ := (e₀ + (S_k : ℤ)).toNat
  have hN_eq : (N : ℤ) = e₀ + (S_k : ℤ) := Int.toNat_of_nonneg (by rwa [hS_cast])
  let Zall : Finset ℂ := (negWeightIndices k).biUnion (weightRootSet k X)
  have hdisj := pairwiseDisjoint_weightRootSet k hX0 hX1
  have hZ_ball : ∀ ζ ∈ Zall, ζ ∈ ball (0 : ℂ) 1 := by
    intro ζ hζ
    simp only [Zall, Finset.mem_biUnion, negWeightIndices, Finset.mem_filter,
      weightRootSet, Finset.mem_image] at hζ
    obtain ⟨i, ⟨_, hi⟩, j, _, rfl⟩ := hζ
    rw [mem_ball, dist_zero_right]
    exact norm_rootOf_lt_one (by omega) hX0 hX1 j
  let F : ℂ → ℂ := fun w =>
    w ^ N * φ w * ∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ (2 * i.val - k))⁻¹
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) R) := by
    refine ((differentiableOn_id.pow N).mul hφ).mul ?_
    have hprod_diff : ∀ T : Finset (Fin (k + 1)),
        (∀ i ∈ T, 2 * i.val - k ≤ k) →
        DifferentiableOn ℂ (fun w => ∏ i ∈ T, (1 - X * w ^ (2 * i.val - k))⁻¹) (ball (0 : ℂ) R) := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simp [differentiableOn_const]
      | cons a T ha ih =>
        have heq : (fun w => ∏ i ∈ Finset.cons a T ha, (1 - X * w ^ (2 * i.val - k))⁻¹) =
            fun w => (1 - X * w ^ (2 * a.val - k))⁻¹ *
              ∏ i ∈ T, (1 - X * w ^ (2 * i.val - k))⁻¹ := by
          ext w; rw [Finset.prod_cons]
        rw [heq]
        refine DifferentiableOn.mul ?_ (ih fun i hi => hT i (Finset.mem_cons.mpr (Or.inr hi)))
        refine DifferentiableOn.inv
          ((differentiableOn_const 1).sub ((differentiableOn_const X).mul
            (differentiableOn_id.pow (2 * a.val - k)))) ?_
        intro w hw hzero
        rw [mem_ball, dist_zero_right] at hw
        have h1 : X * w ^ (2 * a.val - k) = 1 := by linear_combination -hzero
        have hn1 : ‖X * w ^ (2 * a.val - k)‖ = 1 := by rw [h1, norm_one]
        rw [norm_mul, norm_pow] at hn1
        have hle : ‖X‖ * ‖w‖ ^ (2 * a.val - k) ≤ ‖X‖ * R ^ (2 * a.val - k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (norm_nonneg X)
        have hlt := hXR (2 * a.val - k) (hT a (Finset.mem_cons.mpr (Or.inl rfl)))
        linarith
    exact hprod_diff (nonnegWeightIndices k) fun i _ => by have := i.isLt; omega
  have hcongr : EqOn
      (fun w => w ^ e₀ * φ w * (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))
      (fun w => F w / ∏ ζ ∈ Zall, (w - ζ)) (sphere (0 : ℂ) 1) := by
    intro w hw
    have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hw
    have hsplit : (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹) =
        (∏ i ∈ negWeightIndices k, (1 - X * w ^ torusWeight k i)⁻¹) *
          (∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ torusWeight k i)⁻¹) := by
      unfold negWeightIndices nonnegWeightIndices
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (k + 1) => 2 * i.val < k) _).symm
    have hnonneg : (∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ torusWeight k i)⁻¹) =
        ∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ (2 * i.val - k))⁻¹ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [nonnegWeightIndices, Finset.mem_filter, not_lt] at hi
      have htw : torusWeight k i = ((2 * i.val - k : ℕ) : ℤ) := by
        unfold torusWeight; omega
      rw [htw, zpow_natCast]
    have hneg_fac : ∀ i ∈ negWeightIndices k,
        (1 - X * w ^ torusWeight k i)⁻¹ = w ^ (k - 2 * i.val) / (w ^ (k - 2 * i.val) - X) := by
      intro i hi
      simp only [negWeightIndices, Finset.mem_filter] at hi
      have htw : torusWeight k i = -((k - 2 * i.val : ℕ) : ℤ) := by
        unfold torusWeight; omega
      rw [htw, zpow_neg, zpow_natCast]
      have hwr : w ^ (k - 2 * i.val) ≠ 0 := pow_ne_zero _ hw0
      have hsub : 1 - X * (w ^ (k - 2 * i.val))⁻¹ =
          (w ^ (k - 2 * i.val) - X) / w ^ (k - 2 * i.val) := by
        rw [sub_div, div_self hwr, div_eq_mul_inv]
      rw [hsub, inv_div]
    have hZprod : ∏ ζ ∈ Zall, (w - ζ) = ∏ i ∈ negWeightIndices k, (w ^ (k - 2 * i.val) - X) := by
      dsimp [Zall]
      rw [Finset.prod_biUnion hdisj]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [negWeightIndices, Finset.mem_filter] at hi
      dsimp [weightRootSet]
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => rootOf_injective (by omega) X h)]
      exact prod_sub_rootOf (by omega) hX0 w
    dsimp only
    rw [hsplit, hnonneg, Finset.prod_congr rfl hneg_fac, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, hZprod]
    dsimp [F]
    have hwN : w ^ e₀ * w ^ S_k = w ^ N := by
      rw [← zpow_natCast w S_k, ← zpow_add₀ hw0, ← hN_eq, zpow_natCast]
    calc w ^ e₀ * φ w * ((w ^ S_k / ∏ x ∈ negWeightIndices k, (w ^ (k - 2 * x.val) - X)) *
            ∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ (2 * i.val - k))⁻¹)
        = ((w ^ e₀ * w ^ S_k) * φ w *
            ∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ (2 * i.val - k))⁻¹) /
            ∏ x ∈ negWeightIndices k, (w ^ (k - 2 * x.val) - X) := by ring
      _ = (w ^ N * φ w * ∏ i ∈ nonnegWeightIndices k, (1 - X * w ^ (2 * i.val - k))⁻¹) /
            ∏ x ∈ negWeightIndices k, (w ^ (k - 2 * x.val) - X) := by rw [hwN]
  rw [circleIntegral.integral_congr zero_le_one hcongr,
    circleIntegral_div_prod_sub hR hF_diff Zall hZ_ball]
  dsimp only [Zall]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
  have hi₀_lt : 2 * i₀.val < k := (Finset.mem_filter.mp hi₀).2
  set r₀ : ℕ := k - 2 * i₀.val
  have hr₀ : 1 ≤ r₀ := by omega
  dsimp only [weightRootSet]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h => rootOf_injective hr₀ X h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  set ζ : ℂ := rootOf r₀ X j₀
  have hζ0 : ζ ≠ 0 := rootOf_ne_zero r₀ X j₀
  have hζ_pow : ζ ^ r₀ = X := rootOf_pow hr₀ hX0 j₀
  have herase_split : ((negWeightIndices k).biUnion (weightRootSet k X)).erase ζ =
      ((weightRootSet k X i₀).erase ζ) ∪
        (((negWeightIndices k).erase i₀).biUnion (weightRootSet k X)) := by
    ext η
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨hne, i, hi, hη⟩
      by_cases hii₀ : i = i₀
      · subst hii₀; exact Or.inl ⟨hne, hη⟩
      · exact Or.inr ⟨i, ⟨hii₀, hi⟩, hη⟩
    · rintro (⟨hne, hη⟩ | ⟨i, ⟨hii₀, hi⟩, hη⟩)
      · exact ⟨hne, i₀, hi₀, hη⟩
      · refine ⟨?_, i, hi, hη⟩
        intro h_eq
        subst h_eq
        have hζ_i₀ : ζ ∈ weightRootSet k X i₀ := Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
        exact Finset.disjoint_left.mp (hdisj hi hi₀ hii₀) hη hζ_i₀
  have herase_disj : Disjoint ((weightRootSet k X i₀).erase ζ)
      (((negWeightIndices k).erase i₀).biUnion (weightRootSet k X)) := by
    rw [Finset.disjoint_left]
    intro η hη₁ hη₂
    rw [Finset.mem_biUnion] at hη₂
    obtain ⟨i, hi_er, hη_i⟩ := hη₂
    exact Finset.disjoint_left.mp
      (hdisj (Finset.mem_of_mem_erase hi_er) hi₀ (Finset.ne_of_mem_erase hi_er))
      hη_i (Finset.mem_of_mem_erase hη₁)
  rw [herase_split, Finset.prod_union herase_disj]
  have hsame : ∏ η ∈ (weightRootSet k X i₀).erase ζ, (ζ - η) = (r₀ : ℂ) * ζ ^ (r₀ - 1) := by
    have himg : (weightRootSet k X i₀).erase ζ =
        (Finset.univ.erase j₀).image (rootOf r₀ X) := by
      ext η
      simp only [weightRootSet, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        and_true, true_and]
      constructor
      · rintro ⟨hne, j, rfl⟩
        exact ⟨j, fun hj => hne (by rw [hj]), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨fun h => hj (rootOf_injective hr₀ X h), j, rfl⟩
    rw [himg, Finset.prod_image (fun j₁ _ j₂ _ h => rootOf_injective hr₀ X h)]
    exact prod_erase_rootOf_sub hr₀ hX0 j₀
  have hother : ∏ η ∈ ((negWeightIndices k).erase i₀).biUnion (weightRootSet k X), (ζ - η) =
      (∏ i ∈ (negWeightIndices k).erase i₀, ζ ^ (k - 2 * i.val)) *
        ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
    rw [Finset.prod_biUnion (hdisj.subset (Finset.erase_subset i₀ _)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_lt : 2 * i.val < k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    dsimp [weightRootSet]
    rw [Finset.prod_image (fun j₁ _ j₂ _ h => rootOf_injective (by omega) X h),
      prod_sub_rootOf (by omega) hX0 ζ, ← hζ_pow]
    have hpow_diff : ζ ^ (k - 2 * i.val) * ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))) = ζ ^ r₀ := by
      rw [← zpow_natCast ζ (k - 2 * i.val), ← zpow_add₀ hζ0, ← zpow_natCast ζ r₀]
      congr 1; dsimp [r₀]; omega
    linear_combination hpow_diff
  rw [hsame, hother]
  have hpow_Sk : ζ ^ (r₀ - 1) * (∏ i ∈ (negWeightIndices k).erase i₀, ζ ^ (k - 2 * i.val)) =
      ζ ^ (S_k - 1) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have hsum_er := Finset.add_sum_erase (negWeightIndices k) (fun i => k - 2 * i.val) hi₀
    dsimp [S_k, r₀] at hsum_er ⊢
    omega
  have hnonneg_ζ : ∏ i ∈ nonnegWeightIndices k, (1 - X * ζ ^ (2 * i.val - k))⁻¹ =
      (∏ i ∈ nonnegWeightIndices k, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_ge : k ≤ 2 * i.val := not_lt.mp (Finset.mem_filter.mp hi).2
    congr 1; congr 1
    rw [← hζ_pow, ← pow_add, ← zpow_natCast]
    congr 1; dsimp [r₀]; omega
  have hunion_er : Finset.univ.erase i₀ =
      ((negWeightIndices k).erase i₀) ∪ nonnegWeightIndices k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      negWeightIndices, nonnegWeightIndices, Finset.mem_filter]
    by_cases hlt : 2 * i.val < k
    · simp [hlt]
    · refine ⟨fun _ => Or.inr hlt, fun _ => ?_⟩
      rintro rfl
      exact hlt hi₀_lt
  have hdisj_er : Disjoint ((negWeightIndices k).erase i₀) (nonnegWeightIndices k) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₁)).2
  rw [hunion_er, Finset.prod_union hdisj_er]
  dsimp [F]
  rw [hnonneg_ζ]
  have hS_pos : 1 ≤ S_k := (Nat.one_le_iff_ne_zero.mpr (by omega : r₀ ≠ 0)).trans
    (Finset.single_le_sum (f := fun i : Fin (k + 1) => k - 2 * i.val)
      (fun _ _ => Nat.zero_le _) hi₀)
  have hζ_cancel : (ζ ^ N : ℂ) = ζ ^ (e₀ + 1) * ζ ^ (S_k - 1) := by
    rw [← zpow_natCast ζ N, ← zpow_natCast ζ (S_k - 1), ← zpow_add₀ hζ0]
    congr 1; omega
  have hden_assoc : ((r₀ : ℂ) * ζ ^ (r₀ - 1)) *
      ((∏ i ∈ (negWeightIndices k).erase i₀, ζ ^ (k - 2 * i.val)) *
        ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) =
      (r₀ : ℂ) * ζ ^ (S_k - 1) *
        ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
    calc ((r₀ : ℂ) * ζ ^ (r₀ - 1)) *
          ((∏ i ∈ (negWeightIndices k).erase i₀, ζ ^ (k - 2 * i.val)) *
            ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))))
        = (r₀ : ℂ) * (ζ ^ (r₀ - 1) * ∏ i ∈ (negWeightIndices k).erase i₀, ζ ^ (k - 2 * i.val)) *
            ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
          ring
      _ = _ := by rw [hpow_Sk]
  rw [hden_assoc, hζ_cancel]
  have hζS_ne : ζ ^ (S_k - 1) ≠ 0 := pow_ne_zero _ hζ0
  set P₁ : ℂ := ∏ i ∈ (negWeightIndices k).erase i₀, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))
  set P₂ : ℂ := ∏ i ∈ nonnegWeightIndices k, (1 - ζ ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))
  calc (ζ ^ (e₀ + 1) * ζ ^ (S_k - 1) * φ ζ * P₂⁻¹) / ((r₀ : ℂ) * ζ ^ (S_k - 1) * P₁)
      = (ζ ^ (S_k - 1) / ζ ^ (S_k - 1)) * ((r₀ : ℂ)⁻¹ * ((ζ ^ (e₀ + 1) * φ ζ) * (P₁⁻¹ * P₂⁻¹))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (r₀ : ℂ)⁻¹ * ((ζ ^ (e₀ + 1) * φ ζ) / (P₁ * P₂)) := by
        rw [div_self hζS_ne, one_mul, div_eq_mul_inv, mul_inv]

private lemma exists_radius_gt_one_pow_lt (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ s : ℕ, s ≤ k + 2 → u * R ^ s < 1 := by
  have hcont : ContinuousAt (fun r : ℝ => u * r ^ (k + 2)) 1 :=
    continuousAt_const.mul (continuousAt_id.pow (k + 2))
  have hval : u * (1 : ℝ) ^ (k + 2) < 1 := by simpa using hu1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((1 - u) / 2) (by linarith)
  have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
  refine ⟨1 + min (δ / 2) (1 / 2), by linarith, fun s hs => ?_⟩
  set R : ℝ := 1 + min (δ / 2) (1 / 2)
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hdist : dist R 1 < δ := by
    have hsub : R - 1 = min (δ / 2) (1 / 2) := by dsimp [R]; ring
    rw [Real.dist_eq, hsub, abs_of_pos hmin_pos]
    have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hclose := hδ hdist
  rw [one_pow, mul_one, Real.dist_eq] at hclose
  have hlt_top : u * R ^ (k + 2) < 1 := by
    have := (le_abs_self _).trans hclose.le
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hs) hu0).trans_lt hlt_top

/-- **Universal Partial-Fraction Trace Formula for `hankelModeSeries`** (`∀ k ≥ 1`, `0 < ‖X‖ < 1`). -/
theorem hankelModeSeries_eq_partialFraction {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) :
    hankelModeSeries k a X =
      ∑ i₀ ∈ negWeightIndices k,
        ((k - 2 * i₀.val : ℕ) : ℂ)⁻¹ *
          ∑ j₀ : Fin (k - 2 * i₀.val),
            ((rootOf (k - 2 * i₀.val) X j₀) ^ (2 * a) *
              (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ 2)) /
              ∏ i ∈ Finset.univ.erase i₀,
                (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
  obtain ⟨R, hR, hXR⟩ := exists_radius_gt_one_pow_lt k (norm_nonneg X) hX1
  rw [hankelModeSeries_eq_reflected_circleIntegral k a hX1]
  have hint_eq : (∮ w in C((0 : ℂ), 1),
      w⁻¹ * (w ^ (2 * a) * (1 - w ^ 2) *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))) =
    (∮ w in C((0 : ℂ), 1),
      w ^ (2 * (a : ℤ) - 1) * (1 - w ^ 2) *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)) := by
    refine circleIntegral.integral_congr zero_le_one fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hw
    have hp : w⁻¹ * w ^ (2 * a) = w ^ (2 * (a : ℤ) - 1) := by
      rw [← zpow_neg_one, ← zpow_natCast w (2 * a), ← zpow_add₀ hw0]
      have he : (-1 : ℤ) + ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) - 1 := by omega
      rw [he]
    linear_combination (1 - w ^ 2) * (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹) * hp
  rw [hint_eq]
  have he₀ : 0 ≤ (2 * (a : ℤ) - 1) + ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
    have hS : (k : ℤ) ≤ ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
      exact_mod_cast sum_negWeightIndices_ge k
    omega
  have hφ : DifferentiableOn ℂ (fun w : ℂ => 1 - w ^ 2) (ball (0 : ℂ) R) :=
    (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 2)
  have hres := torusWeight_circleIntegral_partialFraction k (2 * (a : ℤ) - 1) hX0 hX1 hR
    (fun s hs => hXR s (by omega)) hφ he₀
  rw [hres]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  have hexp : 2 * (a : ℤ) - 1 + 1 = ((2 * a : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- **Universal Partial-Fraction Trace Formula for `localCentralFactor`**
(`∀ k ≥ 1`, `0 < ‖X‖ < 1`, `‖t‖ < 1`). -/
theorem localCentralFactor_eq_partialFraction {k : ℕ} (hk : 1 ≤ k) {X t : ℂ}
    (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor k X t =
      ∑ i₀ ∈ negWeightIndices k,
        ((k - 2 * i₀.val : ℕ) : ℂ)⁻¹ *
          ∑ j₀ : Fin (k - 2 * i₀.val),
            ((1 - (rootOf (k - 2 * i₀.val) X j₀) ^ 2) *
              (1 - t * (rootOf (k - 2 * i₀.val) X j₀) ^ 2)⁻¹) /
              ∏ i ∈ Finset.univ.erase i₀,
                (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ)))) := by
  obtain ⟨R, hR, huR⟩ := exists_radius_gt_one_pow_lt k
    (le_max_of_le_left (norm_nonneg X)) (max_lt hX1 ht)
  rw [localCentralFactor_eq_reflected_circleIntegral k hX1 ht]
  have hint_eq : (∮ w in C((0 : ℂ), 1),
      w⁻¹ * ((1 - w ^ 2) * (1 - t * w ^ 2)⁻¹ *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹))) =
    (∮ w in C((0 : ℂ), 1),
      w ^ (-1 : ℤ) * ((1 - w ^ 2) * (1 - t * w ^ 2)⁻¹) *
        (∏ i : Fin (k + 1), (1 - X * w ^ torusWeight k i)⁻¹)) := by
    refine circleIntegral.integral_congr zero_le_one fun w _ => by rw [zpow_neg_one]; ring
  rw [hint_eq]
  have he₀ : 0 ≤ (-1 : ℤ) + ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
    have hS : (k : ℤ) ≤ ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
      exact_mod_cast sum_negWeightIndices_ge k
    omega
  have hφ : DifferentiableOn ℂ (fun w : ℂ => (1 - w ^ 2) * (1 - t * w ^ 2)⁻¹) (ball (0 : ℂ) R) := by
    refine ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 2)).mul ?_
    refine DifferentiableOn.inv
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const t).mul (differentiableOn_id.pow 2))) ?_
    intro w hw hzero
    rw [mem_ball, dist_zero_right] at hw
    have h1 : t * w ^ 2 = 1 := by linear_combination -hzero
    have hn1 : ‖t * w ^ 2‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_pow] at hn1
    have hle : ‖t‖ * ‖w‖ ^ 2 ≤ max ‖X‖ ‖t‖ * R ^ 2 :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (norm_nonneg w) hw.le 2)
        (by positivity) (le_max_of_le_left (norm_nonneg X))
    have hlt := huR 2 (by omega)
    linarith
  have hres := torusWeight_circleIntegral_partialFraction k (-1 : ℤ) hX0 hX1 hR
    (fun s hs => (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt
      (huR s (by omega))) hφ he₀
  rw [hres]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  simp

/-- **Molien Reciprocity Partial-Fraction Identity** (`∀ k ≥ 3`, `0 < ‖X‖ < 1`). -/
theorem reciprocity_partialFraction_eq_neg_hankelModeSeries {k : ℕ} (hk : 3 ≤ k) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : ‖X‖ < 1) :
    (∑ i₀ ∈ negWeightIndices k,
      ((k - 2 * i₀.val : ℕ) : ℂ)⁻¹ *
        ∑ j₀ : Fin (k - 2 * i₀.val),
          ((rootOf (k - 2 * i₀.val) X j₀) ^ (-2 : ℤ) *
            (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ 2)) /
            ∏ i ∈ Finset.univ.erase i₀,
              (1 - (rootOf (k - 2 * i₀.val) X j₀) ^ (2 * ((i.val : ℤ) - (i₀.val : ℤ))))) =
    -hankelModeSeries k 0 X := by
  obtain ⟨R, hR, hXR⟩ := exists_radius_gt_one_pow_lt k (norm_nonneg X) hX1
  rw [← circleIntegral_neg_three_eq_neg_hankelModeSeries k hX1]
  have he₀ : 0 ≤ (-3 : ℤ) + ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
    have hS : (k : ℤ) ≤ ∑ i ∈ negWeightIndices k, ((k - 2 * i.val : ℕ) : ℤ) := by
      exact_mod_cast sum_negWeightIndices_ge k
    omega
  have hφ : DifferentiableOn ℂ (fun w : ℂ => 1 - w ^ 2) (ball (0 : ℂ) R) :=
    (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 2)
  have hres := torusWeight_circleIntegral_partialFraction k (-3 : ℤ) hX0 hX1 hR
    (fun s hs => hXR s (by omega)) hφ he₀
  exact hres.symm

end TruthMines.Results.BeyondEndoscopyCentralBoundary
