module

public import TruthMines.Sandglass.Side
public import TruthMines.Sandglass.Scaling

/-!
# A scaled noisy union for an arbitrary pair of families

The coupling puts mass proportional to a row multiplier, a
column multiplier and (1+λ) raised to the number of vacant
coordinates. Expanding that power expresses it as a mixture of
independent draws from the two families, indexed by a mask C
of vacant coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

structure Scaled (X : Side I A) (Y : Side I B) : Prop where
  row : ∀ a, (∑ b, X.wt a * Y.wt b * kernel (X.set a) (Y.set b)) = (Fintype.card A : ℝ)⁻¹
  col : ∀ b, (∑ a, X.wt a * Y.wt b * kernel (X.set a) (Y.set b)) = (Fintype.card B : ℝ)⁻¹

theorem scale_families (f : A → Finset I) (g : B → Finset I) :
    ∃ (X : Side I A) (Y : Side I B), X.set = f ∧ Y.set = g ∧ Scaled X Y := by
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ :=
    Scaling.exists_scaling (fun a b ↦ kernel (f a) (g b)) (fun _ _ ↦ kernel_ge ..)
  exact ⟨⟨f,x,hx⟩,⟨g,y,hy⟩,rfl,rfl,h₁,h₂⟩

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem expand_kernel (X : Side I A) (Y : Side I B) (a : A) (b : B) :
    (∑ c : Finset I, odds^c.card * X.raw c a * Y.raw c b) =
      X.wt a * Y.wt b * kernel (X.set a) (Y.set b) := by
  let S := vacant (X.set a) (Y.set b)
  have he : kernel (X.set a) (Y.set b) = ∑ c ∈ S.powerset, odds^c.card := by
    simpa [prod_const,S,kernel] using prod_one_add (f := fun _ ↦ odds) S
  have hh : S.powerset = univ.filter (fun c ↦ c ⊆ S) := by ext; simp
  rw [he,hh,sum_filter,mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [S,vacant,subset_compl_iff_disjoint_right,disjoint_union_right,Side.raw,restrict]
  by_cases hx : Disjoint c (X.set a) <;> by_cases hy : Disjoint c (Y.set b) <;>
    simp [hx,hy]
  ring

namespace Scaled

variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

omit [Nonempty A] [Nonempty B] in
include h in
theorem flip : Scaled Y X := by
  constructor
  · intro b
    simp_rw [kernel_symm (Y.set b),mul_comm (Y.wt b)]
    exact h.col b
  · intro a
    simp_rw [kernel_symm _ (X.set a),mul_comm _ (X.wt a)]
    exact h.row a

def joint : Law (A × B) where
  w z := X.wt z.1 * Y.wt z.2 * kernel (X.set z.1) (Y.set z.2)
  nonneg z := mul_nonneg (mul_nonneg (X.pos _).le (Y.pos _).le)
    (zero_le_one.trans (kernel_ge ..))
  total := by
    rw [Fintype.sum_prod_type]
    simp only [h.row]
    exact (Law.uniform A).total

omit [Nonempty B] in
theorem joint_pos (a : A) (b : B) : 0 < h.joint.w (a,b) :=
  mul_pos (mul_pos (X.pos _) (Y.pos _)) (zero_lt_one.trans_le (kernel_ge ..))

omit [Nonempty B] in
theorem first_mean (f : A → ℝ) :
    h.joint.mean (fun z ↦ f z.1) = (Law.uniform A).mean f := by
  simp only [Law.mean,joint,Fintype.sum_prod_type,← sum_mul,h.row,Law.uniform]

def mask : Law (Finset I) where
  w c := odds^c.card * X.Z c * Y.Z c
  nonneg c := mul_nonneg (mul_nonneg (pow_nonneg odds_pos.le _) (X.Z_nonneg _)) (Y.Z_nonneg _)
  total := by
    simp only [Side.Z,mul_sum,sum_mul]
    rw [sum_comm]
    refine Eq.trans ?_ h.joint.total
    rw [Fintype.sum_prod_type,sum_comm (s := (univ : Finset A))]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ expand_kernel X Y a b

theorem mask_flip : h.flip.mask = h.mask := by
  unfold mask
  congr 1
  funext c
  exact mul_right_comm ..

omit [Nonempty B] in
theorem part_pos {c : Finset I} (hc : 0 < h.mask.w c) : 0 < X.Z c ∧ 0 < Y.Z c := by
  change 0 < odds^c.card * X.Z c * Y.Z c at hc
  constructor
  · exact lt_of_le_of_ne (X.Z_nonneg _) (fun e ↦ by simp [← e] at hc)
  · exact lt_of_le_of_ne (Y.Z_nonneg _) (fun e ↦ by simp [← e] at hc)

theorem mixture (f : A → B → ℝ) :
    h.mask.mean (fun c ↦ (X.given c).mean (fun a ↦ (Y.given c).mean (f a))) =
      h.joint.mean (fun z ↦ f z.1 z.2) := by
  simp only [Law.mean,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  change _ = X.wt a * Y.wt b * kernel (X.set a) (Y.set b) * f a b
  rw [← expand_kernel,sum_mul]
  apply sum_congr rfl
  intro c _
  rw [← X.recover_raw,← Y.recover_raw]
  simp only [mask]
  ring

theorem given_mean (f : A → ℝ) :
    h.mask.mean (fun c ↦ (X.given c).mean f) = (Law.uniform A).mean f := by
  simpa only [Law.const] using (h.mixture (fun a _ ↦ f a)).trans (h.first_mean f)

end Scaled

end TruthMines.Sandglass
