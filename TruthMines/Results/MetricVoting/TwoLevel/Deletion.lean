module

public import TruthMines.Results.MetricVoting.Four.Rows
import TruthMines.Results.MetricVoting.Four.Alternatives
import Mathlib.Tactic.Linarith

/-!
# Reduction from favored sets to singleton witnesses

A failed subelection has a separating combination of at most as many
constraints as candidates. If a singleton is absent, erasing that candidate
leaves every favored set nonempty. Both the numerator and the negative of
the drop increase weakly in every surviving column. Induction excludes this
case, leaving exactly the singleton rows.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

open Finset
open Four (binary binary_mono sparse_alternative)

variable {C V : Type} [Fintype C] [DecidableEq C] [Fintype V]
variable (L : ℝ) (P : V → C → ℕ)

noncomputable def row (T S : Finset C) (j : C) : ℝ :=
  ∑ v, binary L (P v) T S j

/-- A nonzero nonnegative weighting of singleton rows cannot be strictly
positive in every column. -/
def SingletonBound : Prop :=
  ∀ (T : Finset C), T.Nonempty → ∀ w : C → ℝ, (∀ i ∈ T, 0 < w i) →
    ∃ j ∈ T, ∑ i ∈ T, w i * row L P T {i} j ≤ 0

def Feasible (T : Finset C) : Prop :=
  ∃ p : Lottery ↥T, ∀ S : Finset C, S.Nonempty → S ⊆ T →
    ∑ j : ↥T, p.prob j * row L P T S j ≤ 0

variable {P L}

omit [Fintype C] in
private theorem stays {S : Finset C} {i : C} (hne : S.Nonempty) (h : S ≠ {i}) :
    (S.erase i).Nonempty := by
  by_contra! he
  have ha (j) (hj : j ∈ S) : j = i := by
    by_contra hn
    have := mem_erase.mpr ⟨hn,hj⟩
    simp [he] at this
  obtain ⟨j,hj⟩ := hne
  apply h
  ext l
  simp only [mem_singleton]
  exact ⟨ha l,fun hl => hl.symm ▸ ((ha j hj) ▸ hj : i ∈ S)⟩

omit [Fintype C] in
private theorem need_singleton {T : Finset C} {s : Finset (Finset C)}
    (hL : 0 ≤ L) (hs : ∀ S ∈ s, S.Nonempty ∧ S ⊆ T)
    {w : Finset C → ℝ} (hw : ∀ S ∈ s, 0 < w S)
    (hc : ∀ j ∈ T, 0 < ∑ S ∈ s, w S * row L P T S j)
    (i : C) (hi : i ∈ T)
    (hsmall : (T.erase i).Nonempty → Feasible L P (T.erase i)) : {i} ∈ s := by
  by_contra hmissing
  have hns : s.Nonempty := by
    by_contra! h
    simpa [h] using hc i hi
  have keep (S) (hS : S ∈ s) : (S.erase i).Nonempty :=
    stays (hs S hS).1 (fun he => hmissing (he ▸ hS))
  obtain ⟨S,hS⟩ := hns
  obtain ⟨p,hp⟩ := hsmall ((keep S hS).mono (erase_subset_erase i (hs S hS).2))
  have hpos : ∃ j, 0 < p.prob j := by
    by_contra! hn
    have h := sum_nonpos (s := univ) (fun j _ => hn j)
    linarith [p.total]
  obtain ⟨j,hj⟩ := hpos
  have hsum : 0 < ∑ j : ↥(T.erase i), p.prob j * ∑ S ∈ s, w S * row L P T S j := by
    exact sum_pos' (fun k _ => mul_nonneg (p.nonneg k)
      (hc k (mem_of_mem_erase k.property)).le)
      ⟨j,mem_univ _,mul_pos hj (hc j (mem_of_mem_erase j.property))⟩
  apply hsum.not_ge
  simp only [mul_sum, mul_left_comm (p.prob _) (w _)]
  rw [sum_comm]
  apply sum_nonpos
  intro R hR
  rw [← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (hw R hR).le
  apply le_trans _ (hp (R.erase i) (keep R hR) (erase_subset_erase i (hs R hR).2))
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun v _ => binary_mono L hL (P v) T R i k) (p.nonneg k)

private theorem subset_feasible (hL : 0 ≤ L) (h : SingletonBound L P)
    (T : Finset C) (ht : T.Nonempty) : Feasible L P T := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let u := T.powerset.filter Finset.Nonempty
    let A (S : Finset C) (j : ↥T) := row L P T S j
    by_contra hbad
    have hf : ¬ ∃ p : Lottery ↥T, ∀ S ∈ u, ∑ j, p.prob j * A S j ≤ 0 := by
      rintro ⟨p,hp⟩
      exact hbad ⟨p,fun S hn hs => hp S (mem_filter.mpr ⟨mem_powerset.mpr hs,hn⟩)⟩
    obtain ⟨s,w,hs,hcard,hw,hcol⟩ := sparse_alternative A u hf
    have hs' (S) (hS : S ∈ s) : S.Nonempty ∧ S ⊆ T := by
      have hh := mem_filter.mp (hs hS)
      exact ⟨hh.2,mem_powerset.mp hh.1⟩
    have hc (j) (hj : j ∈ T) : 0 < ∑ S ∈ s, w S * row L P T S j := hcol ⟨j,hj⟩
    let f (i : C) := ({i} : Finset C)
    have hrow (i) (hi : i ∈ T) : f i ∈ s :=
      need_singleton hL hs' hw hc i hi (ih (T.erase i) (erase_ssubset hi))
    have hinj : Set.InjOn f (T : Set C) := fun _ _ _ _ he => singleton_inj.mp he
    have heq : T.image f = s := by
      apply eq_of_subset_of_card_le
      · intro R hR
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hR
        exact hrow i hi
      · rw [card_image_of_injOn hinj]
        simpa using hcard
    obtain ⟨j,hj,hle⟩ := h T ht (fun i => w (f i)) fun i hi => hw _ (hrow i hi)
    have hlt := hc j hj
    rw [← heq, sum_image hinj] at hlt
    exact hlt.not_ge hle

/-- All the generalized two-level constraints on a single lottery. -/
theorem feasible [Nonempty C] (hL : 0 ≤ L) (h : SingletonBound L P) :
    ∃ p : Lottery C, ∀ S : Finset C, S.Nonempty →
      ∑ j, p.prob j * row L P univ S j ≤ 0 := by
  obtain ⟨p,hp⟩ := subset_feasible hL h univ univ_nonempty
  have he (f : C → ℝ) : ∑ j, p.prob ⟨j,mem_univ j⟩ * f j =
      ∑ j : ↥(univ : Finset C), p.prob j * f j := by
    rw [sum_subtype (p := fun j => j ∈ (univ : Finset C)) (F := inferInstance)
      univ (fun _ => Iff.rfl)]
  have he' := he (fun _ => 1)
  simp only [mul_one,p.total] at he'
  refine ⟨⟨fun j => p.prob ⟨j,mem_univ j⟩,fun j => p.nonneg _,he'⟩,fun S hn => ?_⟩
  exact (he (row L P univ S)).trans_le (hp S hn (subset_univ _))

end TruthMines.MetricVoting.TwoLevel
