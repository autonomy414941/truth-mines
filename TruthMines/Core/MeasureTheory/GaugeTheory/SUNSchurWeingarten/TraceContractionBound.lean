/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction

/-! # Frobenius bound on permutation trace contractions

Fixed points contribute the ordinary trace. Nontrivial cycles are
bounded by products of Frobenius norms, proved by exact cycle splicing
and Cauchy–Schwarz rather than an enumeration of permutations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Finset Equiv
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [DecidableEq J]

theorem norm_trace_mul_frobenius (A B : Matrix J J ℂ) :
    ‖(A*B).trace‖≤‖A‖*‖B‖ := by
  have h : (A*B).trace=∑ p : J×J,A p.1 p.2*B p.2 p.1 := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    rfl
  rw [h]
  calc
    _ ≤ ∑ p : J×J, ‖A p.1 p.2*B p.2 p.1‖ := norm_sum_le _ _
    _ = ∑ p : J×J, ‖A p.1 p.2‖*‖B p.2 p.1‖ := by simp_rw [norm_mul]
    _ ≤ Real.sqrt (∑ p : J×J, ‖A p.1 p.2‖^2)*
      Real.sqrt (∑ p : J×J, ‖B p.2 p.1‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖A‖*‖B‖ := by
      simp_rw [Fintype.sum_prod_type,Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
      rw [Finset.sum_comm (f:=fun i j => ‖B j i‖^2)]
      simp [Real.rpow_two]

/-- The fixed-point weighted bound. Nonfixed labels each carry exactly
one Frobenius norm. -/
def contractionFactor (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (i : I) : ℝ :=
  if σ i=i then ‖(M i).trace‖ else ‖M i‖

theorem contractionFactor_nonneg (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (i : I) :
    0≤contractionFactor M σ i := by unfold contractionFactor; split_ifs <;> positivity

def contractionBound (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) : ℝ :=
  ∏ i, contractionFactor M σ i

theorem contractionBound_nonneg (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) :
    0≤contractionBound M σ := Finset.prod_nonneg (fun i _ => contractionFactor_nonneg M σ i)

theorem contractionBound_fixed (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I)
    (h : σ a=a) :
    contractionBound M σ = ‖(M a).trace‖*
      contractionBound (fun t : Rem a => M t) (erasePerm σ a) := by
  have hs (t : Rem a) : (erasePerm σ a t).val=σ t.val := by
    apply erasePerm_of_ne_pred
    have he : σ.symm a=a := σ.symm_apply_eq.mpr h.symm
    rw [he]
    exact t.property
  unfold contractionBound
  rw [prod_split a]
  unfold contractionFactor
  rw [if_pos h]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  have he : erasePerm σ a t=t ↔ σ t.val=t.val := by
    constructor
    · intro hh
      rw [← hs t,hh]
    · intro hh
      exact Subtype.ext ((hs t).trans hh)
  by_cases hh : σ t.val=t.val
  · rw [if_pos hh,if_pos (he.mpr hh)]
  · rw [if_neg hh,if_neg (fun ht => hh (he.mp ht))]

theorem contractionBound_splice_le (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I)
    (h : σ a≠a) :
    contractionBound (spliceMatrices M σ a h) (erasePerm σ a)≤contractionBound M σ := by
  let p := predRem σ a h
  let q : Rem a := ⟨σ a,h⟩
  let T := erasePerm σ a
  have hp : σ p.val≠p.val := by
    rw [show σ p.val=a from σ.apply_symm_apply a]
    exact Ne.symm p.property
  have hpB : contractionFactor (spliceMatrices M σ a h) T p≤‖M p.val‖*‖M a‖ := by
    unfold contractionFactor
    rw [spliceMatrices,if_pos rfl]
    split_ifs
    · exact norm_trace_mul_frobenius _ _
    · exact Matrix.frobenius_norm_mul _ _
  have hrest (t : Rem p) :
      contractionFactor (spliceMatrices M σ a h) T t.val=contractionFactor M σ t.val.val := by
    have hs : (T t.val).val=σ t.val.val := by
      apply erasePerm_of_ne_pred
      intro he
      exact t.property (Subtype.ext he)
    have he : T t.val=t.val ↔ σ t.val.val=t.val.val := by
      constructor
      · intro hh; rw [← hs,hh]
      · intro hh; exact Subtype.ext (hs.trans hh)
    unfold contractionFactor
    rw [spliceMatrices,if_neg t.property]
    by_cases hh : σ t.val.val=t.val.val
    · rw [if_pos hh,if_pos (he.mpr hh)]
    · rw [if_neg hh,if_neg (fun ht => hh (he.mp ht))]
  unfold contractionBound
  rw [prod_split a,prod_split p,prod_split p]
  have hai : contractionFactor M σ a=‖M a‖ := if_neg h
  have hpi : contractionFactor M σ p.val=‖M p.val‖ := if_neg hp
  rw [hai,hpi]
  change contractionFactor (spliceMatrices M σ a h) T p *
      (∏ t : Rem p, contractionFactor (spliceMatrices M σ a h) T t.val) ≤
      ‖M a‖*(‖M p.val‖*(∏ t : Rem p, contractionFactor M σ t.val.val))
  have he : (∏ t : Rem p, contractionFactor (spliceMatrices M σ a h) T t.val)=
      ∏ t : Rem p, contractionFactor M σ t.val.val :=
    Finset.prod_congr rfl (fun t _ => hrest t)
  rw [he]
  have hnon : 0≤∏ t : Rem p, contractionFactor M σ t.val.val :=
    Finset.prod_nonneg (fun t _ => contractionFactor_nonneg M σ _)
  calc
    _ ≤ (‖M p.val‖*‖M a‖)*(∏ t : Rem p, contractionFactor M σ t.val.val) :=
      mul_le_mul_of_nonneg_right hpB hnon
    _ = _ := by ring

theorem card_rem_lt (a : I) : Fintype.card (Rem a)<Fintype.card I := by
  have hh := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at hh
  change Fintype.card (Rem a)+1=Fintype.card I at hh
  omega

private theorem norm_permTrace_le_aux (J : Type v) [Fintype J] [DecidableEq J] :
    ∀ (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I], Fintype.card I=n →
      ∀ (M : I→Matrix J J ℂ) (σ : Equiv.Perm I), ‖permTrace M σ‖≤contractionBound M σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I instI instD hn M σ
    by_cases hI : IsEmpty I
    · let := hI
      simp [permTrace,contractionBound]
    · let a : I := Classical.choice (not_isEmpty_iff.mp hI)
      have hc : Fintype.card (Rem a)<n := by rw [← hn]; exact card_rem_lt a
      by_cases h : σ a=a
      · rw [permTrace_fixed M σ a h,norm_mul,contractionBound_fixed M σ a h]
        exact mul_le_mul_of_nonneg_left
          (ih _ hc (Rem a) rfl (fun t => M t) (erasePerm σ a)) (norm_nonneg _)
      · rw [permTrace_nonfixed M σ a h]
        exact (ih _ hc (Rem a) rfl (spliceMatrices M σ a h) (erasePerm σ a)).trans
          (contractionBound_splice_le M σ a h)

theorem norm_permTrace_le (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) :
    ‖permTrace M σ‖≤contractionBound M σ :=
  norm_permTrace_le_aux J (Fintype.card I) I rfl M σ

/-- If all input matrices are centered, every fixed-point term vanishes.
For every permutation the Frobenius product bound then holds. -/
theorem norm_permTrace_centered_le (M : I→Matrix J J ℂ) (σ : Equiv.Perm I)
    (hc : ∀ i, (M i).trace=0) : ‖permTrace M σ‖≤∏ i,‖M i‖ := by
  apply (norm_permTrace_le M σ).trans
  apply Finset.prod_le_prod₀
  · intro i _
    exact contractionFactor_nonneg M σ i
  · intro i _
    unfold contractionFactor
    split_ifs
    · rw [hc i,norm_zero]
      positivity
    · exact le_rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
