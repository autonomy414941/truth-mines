/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Ordered unitary exponential products through second order

The first two coefficients are obtained without commuting the
generators. Telescoping uses the exact norm of each unitary factor,
so the error budget uses a sum of local operator norms.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open NormedSpace selfAdjoint
open Set

private def HasUnitaryJet {A : Type*} [NormedRing A]
    (u ell q : A) (s : ℝ) : Prop :=
  0 ≤ s ∧ ‖u‖ ≤ 1 ∧ ‖u - 1‖ ≤ s ∧ ‖ell‖ ≤ s ∧
    ‖u - 1 - ell‖ ≤ s ^ 2 ∧ ‖u - 1 - ell - q‖ ≤ s ^ 3

private theorem expUnitary_jet {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (x : selfAdjoint A) :
    HasUnitaryJet (selfAdjoint.expUnitary x : A) (Complex.I • (x : A))
      ((1 / 2 : ℝ) • (Complex.I • (x : A)) ^ 2) ‖(x : A)‖ := by
  let w : A := Complex.I • (x : A)
  let f : ℝ → A := fun t => NormedSpace.exp (t • w)
  have hnormw : ‖w‖ = ‖(x : A)‖ := by simp [w, norm_smul]
  have he (t : ℝ) : f t = (selfAdjoint.expUnitary (t • x) : A) := by
    simp [f, w, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm t Complex.I]
  have hf (t : ℝ) : HasDerivAt f (f t * w) t :=
    hasDerivAt_exp_smul_const w t
  have hf_norm (t : ℝ) : ‖f t‖ = 1 := by rw [he, CStarRing.norm_coe_unitary]
  have hzero : f 0 = 1 := by simp [f]
  have hchord (t : ℝ) : ‖f t - 1‖ ≤ ‖w‖ * |t| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := univ) (x := 0) (y := t)
      (fun z _ => (hf z).hasDerivWithinAt)
      (fun z _ => (norm_mul_le (f z) w).trans (by rw [hf_norm, one_mul]))
      convex_univ (mem_univ _) (mem_univ _)
    simpa only [hzero, sub_zero, Real.norm_eq_abs] using h
  let lin : ℝ → A := fun t => f t - 1 - t • w
  have hlin_zero : lin 0 = 0 := by simp [lin, hzero]
  have hlin_deriv (t : ℝ) : HasDerivAt lin ((f t - 1) * w) t := by
    change HasDerivAt ((fun z : ℝ => f z - 1) - fun z : ℝ => z • w) ((f t - 1) * w) t
    rw [sub_mul, one_mul]
    simpa only [id_eq, one_smul] using ((hf t).sub_const 1).sub ((hasDerivAt_id t).smul_const w)
  have hlinear (t : ℝ) (ht : 0 ≤ t) : ‖lin t‖ ≤ ‖w‖ ^ 2 * t ^ 2 := by
    have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) t) : ‖(f z - 1) * w‖ ≤ ‖w‖ ^ 2 * t := by
      calc
        _ ≤ ‖f z - 1‖ * ‖w‖ := norm_mul_le _ _
        _ ≤ (‖w‖ * |z|) * ‖w‖ := mul_le_mul_of_nonneg_right (hchord z) (norm_nonneg _)
        _ ≤ (‖w‖ * t) * ‖w‖ := by rw [abs_of_nonneg hz.1]; gcongr; exact hz.2
        _ = _ := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (0 : ℝ) t) (x := 0) (y := t)
      (fun z _ => (hlin_deriv z).hasDerivWithinAt) hb (convex_Icc _ _)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    simpa only [hlin_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht, pow_two, mul_assoc] using h
  let quad : ℝ → A := fun t => lin t - (t ^ 2 / 2) • w ^ 2
  have hquad_zero : quad 0 = 0 := by simp [quad, hlin_zero]
  have hquad_deriv (t : ℝ) : HasDerivAt quad (lin t * w) t := by
    have hq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
      convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ) using 1 <;>
        simp [pow_two]
    change HasDerivAt (lin - fun z : ℝ => (z ^ 2 / 2) • w ^ 2) (lin t * w) t
    change HasDerivAt _ ((f t - 1 - t • w) * w) t
    rw [sub_mul, smul_mul_assoc, ← pow_two]
    exact (hlin_deriv t).sub (hq.smul_const (w ^ 2))
  have hquadratic : ‖quad 1‖ ≤ ‖w‖ ^ 3 := by
    have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ‖lin z * w‖ ≤ ‖w‖ ^ 3 := by
      calc
        _ ≤ ‖lin z‖ * ‖w‖ := norm_mul_le _ _
        _ ≤ (‖w‖ ^ 2 * z ^ 2) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hlinear z hz.1) (norm_nonneg _)
        _ ≤ (‖w‖ ^ 2 * 1 ^ 2) * ‖w‖ := by gcongr <;> linarith [hz.1, hz.2]
        _ = _ := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
      (fun z _ => (hquad_deriv z).hasDerivWithinAt) hb (convex_Icc _ _)
      (by norm_num) (by norm_num)
    simpa only [hquad_zero, sub_zero, norm_one, mul_one] using h
  have h1 : f 1 = (selfAdjoint.expUnitary x : A) := by simpa using he 1
  refine ⟨norm_nonneg _, le_of_eq (h1 ▸ hf_norm 1), ?_, le_of_eq hnormw, ?_, ?_⟩
  · simpa [h1, hnormw] using hchord 1
  · simpa [lin, h1, hnormw] using hlinear 1 (by norm_num)
  · simpa [quad, lin, h1, hnormw] using hquadratic

private theorem HasUnitaryJet.mul {A : Type*} [NormedRing A]
    {u v a b c d : A} {s t : ℝ} (hu : HasUnitaryJet u a c s) (hv : HasUnitaryJet v b d t) :
    HasUnitaryJet (u * v) (a + b) (c + d + a * b) (s + t) := by
  obtain ⟨hs, hu₀, hu₁, ha, hu₂, hu₃⟩ := hu
  obtain ⟨ht, hv₀, hv₁, hb, hv₂, hv₃⟩ := hv
  have h1 : u * v - 1 = (u - 1) * v + (v - 1) := by noncomm_ring
  have h2 : u * v - 1 - (a + b) =
      (u - 1 - a) + (v - 1 - b) + (u - 1) * (v - 1) := by noncomm_ring
  have h3 : u * v - 1 - (a + b) - (c + d + a * b) =
      (u - 1 - a - c) + (v - 1 - b - d) + (u - 1 - a) * (v - 1) +
        a * (v - 1 - b) := by noncomm_ring
  refine ⟨add_nonneg hs ht, (norm_mul_le u v).trans (by nlinarith [norm_nonneg u, norm_nonneg v]),
    ?_, (norm_add_le _ _).trans (add_le_add ha hb), ?_, ?_⟩
  · rw [h1]
    calc
      _ ≤ ‖(u - 1) * v‖ + ‖v - 1‖ := norm_add_le _ _
      _ ≤ ‖u - 1‖ * ‖v‖ + ‖v - 1‖ := add_le_add (norm_mul_le _ _) le_rfl
      _ ≤ s * 1 + t := by gcongr
      _ = _ := by rw [mul_one]
  · rw [h2]
    calc
      _ ≤ ‖u - 1 - a‖ + ‖v - 1 - b‖ + ‖(u - 1) * (v - 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ s ^ 2 + t ^ 2 + s * t := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul hu₁ hv₁ (norm_nonneg _) hs)
      _ ≤ _ := by nlinarith [mul_nonneg hs ht]
  · rw [h3]
    calc
      _ ≤ ‖u - 1 - a - c‖ + ‖v - 1 - b - d‖ + ‖(u - 1 - a) * (v - 1)‖ +
          ‖a * (v - 1 - b)‖ :=
        (norm_add_le _ _).trans <| add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
      _ ≤ s ^ 3 + t ^ 3 + s ^ 2 * t + s * t ^ 2 := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul hu₂ hv₁ (norm_nonneg _) (sq_nonneg s))
        · exact (norm_mul_le _ _).trans (mul_le_mul ha hv₂ (norm_nonneg _) hs)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg s) ht, mul_nonneg hs (sq_nonneg t)]

/-- The ordered degree-two coefficient of four exponentials. -/
noncomputable def orderedQuadraticFour {A : Type*} [Ring A] [Module ℝ A] (a b c d : A) : A :=
  (1 / 2 : ℝ) • a ^ 2 + (1 / 2 : ℝ) • b ^ 2 + a * b +
    (1 / 2 : ℝ) • c ^ 2 + (a + b) * c + (1 / 2 : ℝ) • d ^ 2 + (a + b + c) * d

/-- The ordered four-factor Baker–Campbell–Hausdorff commutator. -/
noncomputable def commutatorQuadraticFour {A : Type*} [Ring A] [Module ℝ A] (a b c d : A) : A :=
  (1 / 2 : ℝ) • (a*b - b*a + (a*c - c*a) + (b*c - c*b) +
    (a*d - d*a) + (b*d - d*b) + (c*d - d*c))

theorem orderedQuadraticFour_sub_half_square {A : Type*} [Ring A] [Algebra ℝ A]
    (a b c d : A) :
    orderedQuadraticFour a b c d - (1 / 2 : ℝ) • (a + b + c + d) ^ 2 =
      commutatorQuadraticFour a b c d := by
  have h : (a + b + c + d) ^ 2 = a^2 + b^2 + c^2 + d^2 +
      a*b + b*a + a*c + c*a + b*c + c*b + a*d + d*a + b*d + d*b + c*d + d*c := by
    noncomm_ring
  rw [h]
  simp only [orderedQuadraticFour, commutatorQuadraticFour, add_mul, smul_add, smul_sub]
  module

/-- Four ordered unitary exponentials have cubic operator-norm
remainder after their quadratic coefficient, and the chord and
the linear remainder obey the same summed local budget. -/
theorem ordered_four_expUnitary_bounds {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (x y z w : selfAdjoint A) :
    let a := Complex.I • (x : A)
    let b := Complex.I • (y : A)
    let c := Complex.I • (z : A)
    let d := Complex.I • (w : A)
    let s := ‖(x : A)‖ + ‖(y : A)‖ + ‖(z : A)‖ + ‖(w : A)‖
    let U := (selfAdjoint.expUnitary x * selfAdjoint.expUnitary y *
      selfAdjoint.expUnitary z * selfAdjoint.expUnitary w : unitary A)
    ‖(U : A) - 1‖ ≤ s ∧ ‖a + b + c + d‖ ≤ s ∧
      ‖(U : A) - 1 - (a + b + c + d)‖ ≤ s ^ 2 ∧
      ‖(U : A) - 1 - (a + b + c + d) - orderedQuadraticFour a b c d‖ ≤ s ^ 3 := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ :=
    (((expUnitary_jet x).mul (expUnitary_jet y)).mul (expUnitary_jet z)).mul (expUnitary_jet w)
  exact ⟨h₁, h₂, h₃, h₄⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
