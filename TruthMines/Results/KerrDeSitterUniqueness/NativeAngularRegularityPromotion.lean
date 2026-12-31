/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularEstimateAll
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicCompactInclusion

/-!
# Promotion in the native weighted angular Hölder spaces

A solution of the actual weighted angular equation gains one derivative
when its right hand side has one further derivative. Shifting by one
makes the operator invertible at both orders, and the lower-order
inclusion of the higher-order solution is identified by uniqueness.
The regularized operator agrees on nonpolar points, and continuity,
periodicity and parity give equality also at the four corners.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m n : ℕ} {α : ℝ≥0}

/-- A genuine even periodic continuous function is determined by its
values on the open polar rectangle. -/
private theorem eq_of_nonpolar {u v : EvenPeriodic2 m α}
    (h : ∀ x y : ℝ, Real.sin x ≠ 0 → Real.sin y ≠ 0 → u (x,y) = v (x,y)) :
    u = v := by
  have he : EqOn u v polarInterior := by
    intro z hz
    exact h z.1 z.2 (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
      (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne'
  have hc := he.closure u.contDiff.continuous v.contDiff.continuous
  rw [polarInterior, closure_prod_eq, closure_Ioo Real.pi_pos.ne, ← polarRectangle] at hc
  ext z
  obtain ⟨w,hw,hr⟩ := exists_polarRepresentative (m:=m) (α:=α) z
  exact (hr u).trans ((hc hw).trans (hr v).symm)

/-- The operator on nonpolar points depends on the represented function,
not on the order at which it is stored. -/
theorem weightedAngularOperator_order_congr (hα : 0 < α) (hα₁ : α ≤ 1)
    (i j : ℕ) (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) (v : EvenPeriodic2 (n+2) α)
    (h : ∀ z : Plane, u z = v z) (x y : ℝ)
    (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    weightedAngularOperator hα hα₁ i j k ν u (x,y) =
      weightedAngularOperator hα hα₁ i j k ν v (x,y) := by
  rw [weightedAngularOperator_apply_of_nonpolar hα hα₁ i j k ν u x y hx hy,
    weightedAngularOperator_apply_of_nonpolar hα hα₁ i j k ν v x y hx hy]
  have he : (u : Plane → ℝ) = (v : Plane → ℝ) := funext h
  rw [he]

private theorem shifted_operator_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (i j : ℕ) (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    weightedAngularOperator hα hα₁ i j k (ν+1) u z =
      weightedAngularOperator hα hα₁ i j k ν u z - u z := by
  simp only [weightedAngularOperator, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, EvenPeriodic2.sub_apply, EvenPeriodic2.smul_apply,
    angularInclusionCLM_apply]
  ring

/-- One derivative of gain, for every nonnegative pair of integer sphere
weights and nonnegative shift, with no extra corner conditions. -/
theorem weightedAngular_promote_one (hα : 0 < α) (hα₁ : α < 1)
    (i j : ℕ) {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν)
    (u : EvenPeriodic2 (m+2) α) (s : EvenPeriodic2 (m+1) α)
    (hEq : ∀ x y : ℝ, Real.sin x ≠ 0 → Real.sin y ≠ 0 →
      weightedAngularOperator hα hα₁.le i j k ν u (x,y) = s (x,y)) :
    ∃ v : EvenPeriodic2 (m+3) α, ∀ z : Plane, v z = u z := by
  let f : EvenPeriodic2 (m+1) α := s - evenPeriodicLowerCLM (Nat.le_succ (m+1)) hα₁.le u
  have hν' : 0 < ν+1 := by linarith
  let e := weightedAngularEquiv_pos (m:=m+1) hα hα₁ i j hk hν'
  let v : EvenPeriodic2 (m+3) α := e.symm f
  have hv : weightedAngularOperator (m:=m+1) hα hα₁.le i j k (ν+1) v = f := by
    rw [← weightedAngularEquiv_pos_apply hα hα₁ i j hk hν']
    exact e.apply_symm_apply f
  let w : EvenPeriodic2 (m+2) α :=
    evenPeriodicLowerCLM (Nat.le_succ (m+2)) hα₁.le v
  have hw : ∀ z : Plane, w z = v z :=
    evenPeriodicLowerCLM_apply (Nat.le_succ (m+2)) hα₁.le v
  have he : weightedAngularOperator hα hα₁.le i j k (ν+1) w =
      weightedAngularOperator hα hα₁.le i j k (ν+1) u := by
    apply eq_of_nonpolar
    intro x y hx hy
    calc
      weightedAngularOperator hα hα₁.le i j k (ν+1) w (x,y) =
          weightedAngularOperator (m:=m+1) hα hα₁.le i j k (ν+1) v (x,y) :=
        weightedAngularOperator_order_congr hα hα₁.le i j k (ν+1) w v hw x y hx hy
      _ = f (x,y) := by rw [hv]
      _ = s (x,y) - u (x,y) := by
        simp only [f, EvenPeriodic2.sub_apply, evenPeriodicLowerCLM_apply]
      _ = weightedAngularOperator hα hα₁.le i j k (ν+1) u (x,y) := by
        rw [shifted_operator_apply hα hα₁.le i j k ν u, hEq x y hx hy]
  have hwu : w = u := (weightedAngularEquiv_pos (m:=m) hα hα₁ i j hk hν').injective (by
    rw [weightedAngularEquiv_pos_apply, weightedAngularEquiv_pos_apply]
    exact he)
  exact ⟨v,fun z => (hw z).symm.trans (congrArg (fun W : EvenPeriodic2 (m+2) α => W z) hwu)⟩

/-- Higher order representatives are unique and their order-lowering
maps agree with any lower order representative of the same function. -/
theorem evenPeriodic_representative_compatible (hα : α ≤ 1) (hmn : m ≤ n)
    {f : Plane → ℝ} (u : EvenPeriodic2 m α) (v : EvenPeriodic2 n α)
    (hu : ∀ z, u z = f z) (hv : ∀ z, v z = f z) :
    evenPeriodicLowerCLM hmn hα v = u := by
  ext z
  exact (evenPeriodicLowerCLM_apply hmn hα v z).trans ((hv z).trans (hu z).symm)

/-- The gain can be repeated any finite number of times whenever the
same right hand side belongs to the required higher Hölder space. -/
theorem weightedAngular_promote_finite (hα : 0 < α) (hα₁ : α < 1)
    (i j : ℕ) {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν)
    (u : EvenPeriodic2 (m+2) α) (N : ℕ) (s : EvenPeriodic2 (m+N) α)
    (hEq : ∀ x y : ℝ, Real.sin x ≠ 0 → Real.sin y ≠ 0 →
      weightedAngularOperator hα hα₁.le i j k ν u (x,y) = s (x,y)) :
    ∃ v : EvenPeriodic2 (m+N+2) α, ∀ z : Plane, v z = u z := by
  induction N with
  | zero => exact ⟨u,fun _ => rfl⟩
  | succ N ih =>
    let t : EvenPeriodic2 (m+N) α := evenPeriodicLowerCLM (Nat.le_succ (m+N)) hα₁.le s
    obtain ⟨v,hv⟩ := ih t (by
      intro x y hx hy
      rw [hEq x y hx hy]
      exact (evenPeriodicLowerCLM_apply (Nat.le_succ (m+N)) hα₁.le s (x,y)).symm)
    have he : ∀ x y : ℝ, Real.sin x ≠ 0 → Real.sin y ≠ 0 →
        weightedAngularOperator (m:=m+N) hα hα₁.le i j k ν v (x,y) = s (x,y) :=
      fun x y hx hy => (weightedAngularOperator_order_congr hα hα₁.le i j k ν v u hv x y hx hy).trans
        (hEq x y hx hy)
    obtain ⟨w,hw⟩ := weightedAngular_promote_one hα hα₁ i j hk hν v s he
    exact ⟨w,fun z => (hw z).trans (hv z)⟩

/-- If every finite Hölder order is available for the right hand side,
the native solution represents a genuinely smooth function on the
whole plane, including the poles. -/
theorem weightedAngular_contDiff_infty (hα : 0 < α) (hα₁ : α < 1)
    (i j : ℕ) {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν)
    (u : EvenPeriodic2 (m+2) α) (f : Plane → ℝ)
    (hs : ∀ n : ℕ, ∃ s : EvenPeriodic2 n α, ∀ z, s z = f z)
    (hEq : ∀ x y : ℝ, Real.sin x ≠ 0 → Real.sin y ≠ 0 →
      weightedAngularOperator hα hα₁.le i j k ν u (x,y) = f (x,y)) :
    ContDiff ℝ ∞ (u : Plane → ℝ) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨s,hs'⟩ := hs (m+N)
  obtain ⟨v,hv⟩ := weightedAngular_promote_finite hα hα₁ i j hk hν u N s
    (fun x y hx hy => (hEq x y hx hy).trans (hs' (x,y)).symm)
  have he : (v : Plane → ℝ) = (u : Plane → ℝ) := funext hv
  rw [← he]
  exact v.contDiff.of_le (by exact_mod_cast (show N ≤ m+N+2 by omega))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
