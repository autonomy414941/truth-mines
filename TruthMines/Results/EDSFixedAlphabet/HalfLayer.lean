module

public import TruthMines.Results.EDSFixedAlphabet.CompletionPaths
public import TruthMines.Results.EDSFixedAlphabet.DirectionalBound

/-!
# Uniform half-layer upper bound from the completed paths

A simple path partitions its origins by letter. The square-root
dependence on the alphabet comes from that common partition.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.HalfLayer

open scoped BigOperators
open TruthMines.Core.Automata
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.Costs
open TruthMines.Results.EDSFixedAlphabet.PermutationBridge
open TruthMines.Results.EDSFixedAlphabet.CompletionPaths
open TruthMines.Results.EDSFixedAlphabet.Grounding
open TruthMines.Results.EDSFixedAlphabet.DirectionalBound
open TruthMines.Results.EDSFixedAlphabet.Marginals
open TruthMines.Results.EDSFixedAlphabet.LayerSums

variable {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q] [DecidableEq α]

noncomputable def gapScale (Q α : Type*) [Fintype Q] [Fintype α] : ℝ :=
  Real.sqrt (2*Real.log (tiltCap Q)*(Fintype.card α : ℝ))

noncomputable def meanBudget (Q α : Type*) [Fintype Q] [Fintype α] : ℝ :=
  (Fintype.card Q : ℝ) * (2*(1+2*gapScale Q α)*Real.sqrt (Fintype.card Q : ℝ))

omit [DecidableEq Q] [DecidableEq α] in
theorem radius_sum_le [Nonempty Q] (U : α → Finset Q)
    (hU : (∑ a : α, (U a).card) ≤ Fintype.card Q) :
    (∑ a : α, directionRadius (U a)) ≤ gapScale Q α := by
  let m : ℝ := Fintype.card Q
  let A := 2*Real.log (tiltCap Q)
  let f (a : α) := directionRadius (U a)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ A := by
    have hh := (Real.log_pos (one_lt_tiltCap (Q := Q))).le
    unfold A
    positivity
  have hU' : (∑ a : α, ((U a).card : ℝ)) ≤ m := by unfold m; exact_mod_cast hU
  have hs : (∑ a : α, f a^2) ≤ A := by
    calc
      _ = ∑ a : α, (A/m)*((U a).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold f directionRadius
        change (Real.sqrt (A*((U a).card/m)))^2 = (A/m)*((U a).card : ℝ)
        rw [Real.sq_sqrt (mul_nonneg hA (div_nonneg (by positivity) hm.le))]
        ring
      _ = (A/m)*(∑ a : α, ((U a).card : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A/m)*m := mul_le_mul_of_nonneg_left hU' (div_nonneg hA hm.le)
      _ = A := div_mul_cancel₀ _ hm.ne'
  have hcov := opposite_covariance (Finset.univ : Finset α) f (fun a => -f a) (by
    intro a ha b hb
    nlinarith [sq_nonneg (f a-f b)])
  have he : (∑ a : α, f a * -f a) = -(∑ a : α, f a^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he, Finset.sum_neg_distrib, Finset.card_univ] at hcov
  have hcs : (∑ a : α, f a)^2 ≤ (Fintype.card α : ℝ)*(∑ a : α, f a^2) := by
    nlinarith
  have hb : (∑ a : α, f a)^2 ≤ A*(Fintype.card α : ℝ) :=
    hcs.trans (by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left hs (show 0 ≤ (Fintype.card α : ℝ) by positivity))
  have ht := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun a _ =>
    nonnegative_directionRadius (U a))] at ht
  exact ht

theorem one_layer_point [Nonempty Q] (F : α → Q → Option Q) (P : α → Equiv.Perm Q)
    (hP : Completes F P) (hm : Mortal F) (x : Q) (j : ℕ)
    (hj : 2*j+1 ≤ Fintype.card Q) :
    layerMarginal Finset.univ (realCost F) j x ≤
      (1+2*gapScale Q α)/Real.sqrt ((j+1 : ℕ) : ℝ) := by
  let A := completeAction P
  let g := layerMarginal (Finset.univ : Finset Q) (realCost F) j
  obtain ⟨w,hw,hinj⟩ := exists_shortest_simple A x (Ground F)
    (every_point_reaches_ground F P hP hm x)
  let U := origins A x w
  let y := A.eval x w
  let s := Real.sqrt ((j+1 : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hj1 : 1 ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
  have hs1 : 1 ≤ s := by
    have h := Real.sqrt_le_sqrt hj1
    rwa [Real.sqrt_one] at h
  have hss : s ≤ ((j+1 : ℕ) : ℝ) := by
    calc
      s = s*1 := (mul_one s).symm
      _ ≤ s*s := mul_le_mul_of_nonneg_left hs1 hs.le
      _ = _ := Real.mul_self_sqrt (by positivity)
  have hground : g y ≤ 1/((j+1 : ℕ) : ℝ) :=
    completion_grounding F P hP hm y hw j (by omega)
  have hground' : g y ≤ 1/s := hground.trans
    ((div_le_div_iff₀ (by positivity) hs).mpr (by simpa using hss))
  have hg : g x-g y = ∑ a : α, ∑ z ∈ U a, (g z-g (P a z)) :=
    path_telescopes A x w g hinj
  have hsum : (∑ a : α, directionRadius (U a)) ≤ gapScale Q α :=
    radius_sum_le U (origins_card_le A x w hinj)
  have hstep :
      (∑ a : α, ∑ z ∈ U a, (g z-g (P a z))) ≤
        ∑ a : α, 2*directionRadius (U a)/s :=
    Finset.sum_le_sum fun a _ => one_layer_step F P hP hm a (U a) j hj
  have hbound :
      (∑ a : α, 2*directionRadius (U a)/s) ≤ 2*gapScale Q α/s := by
    calc
      _ = (2/s)*(∑ a : α, directionRadius (U a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ (2/s)*gapScale Q α := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  change g x ≤ _
  calc
    g x = g y + (g x-g y) := by ring
    _ ≤ 1/s + 2*gapScale Q α/s := add_le_add hground' (hg.trans_le (hstep.trans hbound))
    _ = _ := by unfold s; ring

theorem sum_inverse_sqrt (t : ℕ) :
    (∑ j ∈ Finset.range t, 1/Real.sqrt ((j+1 : ℕ) : ℝ)) ≤ 2*Real.sqrt (t : ℝ) := by
  have hstep (j : ℕ) :
      1/Real.sqrt ((j+1 : ℕ) : ℝ) ≤
        2*(Real.sqrt ((j+1 : ℕ) : ℝ)-Real.sqrt (j : ℝ)) := by
    let a := Real.sqrt (j : ℝ)
    let b := Real.sqrt ((j+1 : ℕ) : ℝ)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ j))
    have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
    have ha2 : a^2 = (j : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b^2 = ((j+1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    change 1/b ≤ 2*(b-a)
    apply (div_le_iff₀ hb).mpr
    calc
      1 = (b-a)*(b+a) := by push_cast at hb2; nlinarith
      _ ≤ (b-a)*(b+b) := mul_le_mul_of_nonneg_left (by linarith [hab]) (sub_nonneg.mpr hab)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ Finset.range t, 2*(Real.sqrt ((j+1 : ℕ) : ℝ)-Real.sqrt (j : ℝ)) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = _ := by
      rw [← Finset.mul_sum]
      rw [Finset.sum_range_sub (fun j : ℕ => Real.sqrt (j : ℝ))]
      simp

/-- The checked uniform lower-layer estimate for genuine kill costs. -/
theorem half_layer_mean [Nonempty Q] (F : α → Q → Option Q) (P : α → Equiv.Perm Q)
    (hP : Completes F P) (hm : Mortal F) (t : ℕ) (ht : 2*t ≤ Fintype.card Q+1) :
    layerMean Finset.univ (realCost F) t ≤ meanBudget Q α := by
  let X : Finset Q := Finset.univ
  let H := 1+2*gapScale Q α
  have hH : 0 ≤ H := by unfold H gapScale; positivity
  have ht' : t ≤ Fintype.card Q := by omega
  have hscore (x : Q) : truncatedScore X (realCost F) t x ≤
      2*H*Real.sqrt (Fintype.card Q : ℝ) := by
    unfold truncatedScore
    calc
      _ ≤ ∑ j ∈ Finset.range t, H/Real.sqrt ((j+1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact one_layer_point F P hP hm x j (by have he := Finset.mem_range.mp hj; omega)
      _ = H*(∑ j ∈ Finset.range t, 1/Real.sqrt ((j+1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ H*(2*Real.sqrt (t : ℝ)) := mul_le_mul_of_nonneg_left (sum_inverse_sqrt t) hH
      _ ≤ 2*H*Real.sqrt (Fintype.card Q : ℝ) := by
        rw [← mul_assoc, mul_comm H]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast ht')) (by positivity)
  have hs : (∑ x ∈ X, truncatedScore X (realCost F) t x) =
      layerMean X (realCost F) t := by
    rw [sum_truncatedScore X (realCost F) t (by simpa [X] using ht')]
    simp [realCost]
  rw [← hs]
  calc
    _ ≤ ∑ x ∈ X, 2*H*Real.sqrt (Fintype.card Q : ℝ) :=
      Finset.sum_le_sum fun x _ => hscore x
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      unfold X meanBudget H
      simp only [Finset.card_univ]

end TruthMines.Results.EDSFixedAlphabet.HalfLayer
