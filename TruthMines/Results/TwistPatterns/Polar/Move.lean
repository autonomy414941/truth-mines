module

public import TruthMines.Results.TwistPatterns.Polar.Realization

/-! # Removing a simple central zero and shifting it to a real point -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar.Realized

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch

variable {n L : ℕ} {B c : ℝ} {hn : 8 ≤ n} {hL : Large L} {A : Step c}
variable {S : Local (parameters B)} (R : Realized hn hL A S)

/-- This definition is entire, including when the displacement is zero. -/
def moved (i : Twist) : ℂ → ℂ :=
  if A.a i = 0 then R.F.Lam i
  else fun s => (s - 1 / 2 - A.a i) * dslope (R.F.Lam i) (1 / 2) s

lemma center (he : Even n) {i : Twist} (hi : dual i = i) : R.F.Lam i (1 / 2) = 0 := by
  have h := R.F.Lam_fe i (1 / 2)
  change R.F.Lam i _ = sign n i * R.F.Lam (dual i) _ at h
  rw [sign_real he hi, hi, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  linear_combination h / 2

lemma dslope_entire (i : Twist) :
    Differentiable ℂ (dslope (R.F.Lam i) (1 / 2)) := by
  rw [← differentiableOn_univ, differentiableOn_dslope (univ_mem)]
  exact (R.F.Lam_entire i).differentiableOn

lemma entire (i : Twist) : Differentiable ℂ (R.moved i) := by
  unfold moved
  split
  · exact R.F.Lam_entire i
  · exact Differentiable.mul (by fun_prop) (R.dslope_entire i)

lemma away (he : Even n) (i : Twist) {s : ℂ} (hs : s ≠ 1 / 2) :
    R.moved i s = R.F.Lam i s * ratio (A.a i) s := by
  have hz := sub_ne_zero.mpr hs
  unfold moved ratio
  split_ifs with ha
  · rw [ha, ofReal_zero, sub_zero, div_self hz, mul_one]
  · have hi : dual i = i := Classical.byContradiction fun h => ha (A.realOnly i h)
    dsimp only
    rw [dslope_of_ne _ hs, slope_def_field, R.center he hi]
    field_simp
    ring

lemma off_ne (i : Twist) {s : ℂ} (hs : s.re ≠ 1 / 2) : R.F.Lam i s ≠ 0 :=
  fun h => hs (R.F.Lam_zero_re i h)

lemma off_center {s : ℂ} (hs : s.re ≠ 1 / 2) : s ≠ 1 / 2 :=
  fun h => hs (by rw [h]; norm_num)

lemma zeros (he : Even n) (i : Twist) {s : ℂ} (hs : s.re ≠ 1 / 2) :
    R.moved i s = 0 ↔ s = 1 / 2 + (A.a i : ℂ) := by
  rw [R.away he i (off_center hs), mul_eq_zero, or_iff_right (R.off_ne i hs),
    ratio, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr (off_center hs)), sub_eq_zero,
    sub_eq_iff_eq_add, add_comm]

lemma simple (he : Even n) (i : Twist) {s : ℂ} (hs : s.re ≠ 1 / 2) (h : R.moved i s = 0) :
    deriv (R.moved i) s ≠ 0 := by
  have hz := off_center hs
  have h₀ := (R.zeros he i hs).mp h
  have ha : A.a i ≠ 0 := fun h => hz (by rw [h₀, h, ofReal_zero, add_zero])
  have hi : dual i = i := Classical.byContradiction fun h => ha (A.realOnly i h)
  have h₁ : HasDerivAt (fun w : ℂ => w - 1 / 2 - A.a i) 1 s :=
    ((hasDerivAt_id s).sub_const _).sub_const _
  have h₂ := (R.dslope_entire i s).hasDerivAt
  rw [moved, ite_eq_right ha, (h₁.fun_mul h₂).deriv, show s - 1 / 2 - A.a i = 0 by rw [h₀]; ring,
    zero_mul, add_zero, one_mul, dslope_of_ne _ hz, slope_def_field, R.center he hi, sub_zero]
  exact div_ne_zero (R.off_ne i hs) (sub_ne_zero.mpr hz)

lemma order_center (he : Even n) {i : Twist} (hi : dual i = i) :
    analyticOrderAt (R.moved i) (1 / 2) = if A.a i = 0 then 1 else 0 := by
  have h₀ := R.center he hi
  have hd := R.F.Lam_deriv_ne i h₀
  by_cases ha : A.a i = 0
  · rw [ite_eq_left ha, moved, ite_eq_left ha]
    exact ((R.F.Lam_entire i).analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ hd
  · rw [ite_eq_right ha]
    apply ((R.entire i).analyticAt _).analyticOrderAt_eq_zero.mpr
    rw [moved, ite_eq_right ha, dslope_same, sub_self, zero_sub]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ha)) hd

lemma euler (he : Even n) (i : Twist) (s : ℂ) (hs : 2 / 3 < s.re) :
    ∃ w : ℂ, HasProd (fun p : Nat.Primes => Lfac S p (R.t p) (i.χ p * (p : ℂ) ^ (-s))) w ∧
      R.moved i s = G n L i s * w := by
  obtain ⟨w, hw, heq⟩ := R.product i s hs
  rw [R.away he i (off_center (by linarith : s.re ≠ 1 / 2))]
  exact ⟨w, hw, heq.symm⟩

end TruthMines.Results.TwistPatterns.Polar.Realized
