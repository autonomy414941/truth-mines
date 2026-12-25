module

public import TruthMines.Results.ReciprocalRoth.Projective
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# A second moment for fractional linear maps

For each pole, change variables by one inversion. Summing over the other
two parameters reduces to pairwise independence of affine evaluations.
The zero numerator is included in this upper bound.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (f : ι → ℝ) : ℝ := ∑ x, f x ^ 2

theorem energy_nonneg (f : ι → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_perm (f : ι → ℝ) (e : Equiv.Perm ι) :
    energy (fun x => f (e x)) = energy f :=
  Equiv.sum_comp e (fun x => f x ^ 2)

theorem cauchy (f g : ι → ℝ) :
    (∑ x, f x * g x) ^ 2 ≤ energy f * energy g :=
  sum_mul_sq_le_sq_mul_sq univ f g

variable {F : Type*} [Fintype F]

def lift (g : F → ℝ) : Option F → ℝ
  | none => 0
  | some x => g x

@[simp] theorem energy_lift (g : F → ℝ) : energy (lift g) = energy g := by
  simp [energy, Fintype.sum_option, lift]

variable [Field F]

private def evalPair (u v : F) (p : F × F) := (p.1 + p.2 * u, p.1 + p.2 * v)

private theorem pair_bij {u v : F} (hu : u ≠ v) : Function.Bijective (evalPair u v) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  rintro ⟨a, b⟩ ⟨x, y⟩ h
  simp only [evalPair, Prod.mk.injEq] at h
  have hby : b = y := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hu)
    linear_combination h.1 - h.2
  subst y
  exact Prod.ext (add_right_cancel h.1) rfl

variable [DecidableEq F]

private theorem evaluation (g : F → ℝ) (hg : ∑ x, g x = 0) (u v : F) :
    (∑ p : F × F, g (p.1 + p.2 * u) * g (p.1 + p.2 * v)) =
      if u = v then Fintype.card F * energy g else 0 := by
  by_cases e : u = v
  · subst v
    rw [ite_eq_left rfl, Fintype.sum_prod_type_right]
    have h (b : F) : ∑ a, g (a + b * u) * g (a + b * u) = energy g := by
      simpa only [Equiv.coe_addRight, energy, sq] using
        Equiv.sum_comp (Equiv.addRight (b * u)) (fun a => g a * g a)
    simp [h]
  rw [ite_eq_right e]
  have h := Equiv.sum_comp (Equiv.ofBijective _ (pair_bij e)) (fun p : F × F => g p.1 * g p.2)
  refine h.trans ?_
  rw [Fintype.sum_prod_type, ← sum_mul_sum, hg, zero_mul]

private theorem affine_moment (f g : F → ℝ) (hg : ∑ x, g x = 0) :
    (∑ p : F × F, (∑ u, f u * g (p.1 + p.2 * u)) ^ 2) =
      Fintype.card F * energy f * energy g := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u, f u ^ 2 * (Fintype.card F * energy g) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      rw [← Fintype.sum_ite_eq u (fun _ => f u ^ 2 * (Fintype.card F * energy g))]
      apply sum_congr rfl
      intro v _
      simp_rw [mul_mul_mul_comm (f u) _ (f v), ← mul_sum, evaluation g hg u v]
      split
      · subst v; ring
      · ring
    _ = _ := by rw [← sum_mul, ← energy]; ring

/-- Matrix coefficient, with g extended by zero at infinity. -/
def coeff (f : Option F → ℝ) (g : F → ℝ) (m : F × F × F) : ℝ :=
  ∑ w, f w * lift g (act m w)

private def swapPole (v : F) : Equiv.Perm (Option F) :=
  (invAt_involutive (c := (1 : F)) one_ne_zero v).toPerm _

private def column (v : F) (f : Option F → ℝ) (u : F) : ℝ :=
  f (invAt 1 v (some (v + u)))

private theorem column_bound (v : F) (f : Option F → ℝ) :
    energy (column v f) ≤ energy f := by
  have eq := energy_perm f (swapPole v)
  unfold energy at eq
  rw [Fintype.sum_option] at eq
  have hu := Equiv.sum_comp (Equiv.addLeft v) (fun u => f (swapPole v (some u)) ^ 2)
  change energy (column v f) = _ at hu
  rw [hu, energy, ← eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem coeff_eq (f : Option F → ℝ) (g : F → ℝ) (v t k : F) :
    coeff f g (v,t,k) = ∑ u, column v f u * g (t + k * u) := by
  unfold coeff
  rw [← Equiv.sum_comp (swapPole v), Fintype.sum_option]
  have hh : lift g (act (v,t,k) (swapPole v none)) = 0 := by
    change lift g (mob k t v (invAt 1 v none)) = 0
    simp [invAt, mob, lift]
  rw [hh, mul_zero, zero_add, ← Equiv.sum_comp (Equiv.addLeft v)]
  apply sum_congr rfl
  intro u _
  change column v f u * lift g (mob k t v (invAt 1 v (some (v + u)))) = _
  by_cases hu : u = 0
  · simp [hu, invAt, mob, lift]
  · simp [invAt, mob, hu, lift]

theorem coeff_moment (f : Option F → ℝ) (g : F → ℝ) (hg : ∑ x, g x = 0) :
    (∑ m, coeff f g m ^ 2) ≤ (Fintype.card F : ℝ) ^ 2 * energy f * energy g := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _v : F, Fintype.card F * energy f * energy g := by
      refine sum_le_sum fun v _ => ?_
      have he : (∑ p : F × F, coeff f g (v, p) ^ 2) =
          Fintype.card F * energy (column v f) * energy g := by
        simpa only [Fintype.sum_prod_type, coeff_eq] using affine_moment (column v f) g hg
      rw [he]
      have := energy_nonneg g
      gcongr
      exact column_bound v f
    _ = _ := by simp; ring

end
end TruthMines.Results.ReciprocalRoth
