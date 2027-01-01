module

public import TruthMines.Results.BlackwellSharp.Uncertainty

/-!
# A balanced partition of the current indices

Recompute the bins after each observation. Putting the next atom in a
lightest bin keeps every bin below the mean plus the largest atom.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {R J I : Type} [Fintype R]

theorem portion_count [Nonempty R] (j : R → J) (i : J) :
    portion (fun w ↦ j w = i) = (count j i : ℝ) / mass R := by
  rw [eq_div_iff (mass_pos R).ne',mul_comm,mass_portion,count_eq]

theorem portion_nonneg (p : R → Prop) : 0 ≤ portion p :=
  avg_nonneg fun _ ↦ ind_nonneg _

theorem portion_sum [Nonempty R] [Fintype J] (j : R → J) :
    ∑ i, portion (fun w ↦ j w = i) = 1 := by
  simpa [Function.comp_def] using portion_average j (fun _ ↦ 1)

variable [Fintype I] [Nonempty I]

def load (w : J → ℝ) (s : Finset J) (f : J → I) (i : I) :=
  ∑ z ∈ s, w z * ind (f z = i)

omit [Nonempty I] in
private theorem load_avg (w : J → ℝ) (s : Finset J) (f : J → I) :
    avg (load w s f) = (∑ z ∈ s, w z) / mass I := by
  rw [Fintype.expect_eq_sum_div_card]
  unfold load
  rw [sum_comm]
  simp [ind,mass]

private theorem greedy {w : J → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∀ j, w j ≤ a) (s : Finset J) :
    ∃ f : J → I, ∀ i, load w s f i ≤ (∑ z ∈ s, w z) / mass I + a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary _,fun _ ↦ by simpa [load] using ha⟩
  | @insert j s hj ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨i,hi⟩ := exists_le_avg (load w s f)
    rw [load_avg] at hi
    let g (z : J) := if z = j then i else f z
    refine ⟨g,fun k ↦ ?_⟩
    have hh : load w (insert j s) g k = w j * ind (i=k) + load w s f k := by
      unfold load
      rw [sum_insert hj]
      congr 1
      · simp [g]
      · apply sum_congr rfl
        intro z hz
        have hne : z ≠ j := by rintro rfl; contradiction
        simp [g,hne]
    rw [hh,sum_insert hj,add_div]
    have hz := div_nonneg (hw j) (mass_pos I).le
    by_cases h : i=k
    · subst k
      rw [ind_true rfl]
      linarith [hw' j]
    · rw [ind_false h]
      linarith [hf k]

theorem balanced [Nonempty R] [Fintype J] (I : Type) [Fintype I] [Nonempty I]
    (j : R → J) {γ : ℝ} (hg : 0 ≤ γ) (h : ∀ i, portion (fun w ↦ j w = i) ≤ γ) :
    ∃ f : J → I, ∀ i, portion (fun w ↦ f (j w) = i) ≤ 1 / mass I + γ := by
  let w (a : J) := portion (fun z ↦ j z = a)
  obtain ⟨f,hf⟩ := greedy (I := I) (w := w) hg (fun _ ↦ portion_nonneg _) h univ
  have hw : ∑ z, w z = 1 := portion_sum j
  refine ⟨f,fun i ↦ ?_⟩
  have hh := hf i
  rw [hw,load,portion_average j (fun z ↦ ind (f z = i))] at hh
  exact hh

end TruthMines.BMC.Corner.Sharp
