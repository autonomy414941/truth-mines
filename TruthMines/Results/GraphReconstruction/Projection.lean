module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Information lost under coordinate erasures

A finite version of Shearer's entropy inequality, expressed using logarithms
of fibre sizes. Samples need not give distinct strings. If each coordinate
is missing from at most two views, the sum of the information losses of
all views is at most twice the information in the whole string.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction.Projection

variable {Ω I J : Type*} [Fintype Ω] (X : Ω → I → Prop)

/-- What is seen when only the coordinates in `A` are read. -/
def view (A : Finset I) (x : Ω) : I → Prop := fun i => i ∈ A ∧ X x i

/-- All samples producing the same view as `x`. -/
def cell (A : Finset I) (x : Ω) : Finset Ω :=
  univ.filter fun y => view X A y = view X A x

theorem mem_cell {A : Finset I} {x y : Ω} :
    y ∈ cell X A x ↔ view X A y = view X A x := by
  simp [cell]

theorem cell_pos (A : Finset I) (x : Ω) : 0 < (cell X A x).card :=
  card_pos.mpr ⟨x, (mem_cell X).mpr rfl⟩

private theorem symm {A : Finset I} {x y : Ω} :
    y ∈ cell X A x ↔ x ∈ cell X A y := by
  rw [mem_cell, mem_cell, eq_comm]

private theorem same {A : Finset I} {x y : Ω} (h : x ∈ cell X A y) :
    cell X A x = cell X A y := by
  unfold cell
  rw [(mem_cell X).mp h]

theorem cell_antitone {A B : Finset I} (h : A ⊆ B) (x : Ω) :
    cell X B x ⊆ cell X A x := by
  intro y hy
  rw [mem_cell] at hy ⊢
  funext i
  have he := congrFun hy i
  by_cases hi : i ∈ A
  · simpa only [view, hi, h hi, true_and] using he
  · simp [view, hi]

private theorem join (A B : Finset I) (x : Ω) :
    cell X (A ∪ B) x = cell X A x ∩ cell X B x := by
  apply Subset.antisymm
  · exact subset_inter (cell_antitone X subset_union_left x)
      (cell_antitone X subset_union_right x)
  intro y hy
  rw [mem_inter, mem_cell, mem_cell] at hy
  rw [mem_cell]
  funext i
  have h (z : Ω) : view X (A ∪ B) z i ↔ view X A z i ∨ view X B z i := by
    simp [view, or_and_right]
  exact propext ((h y).trans (by rw [hy.1, hy.2, ← h x]))

private theorem reverse_sum (S : Finset Ω) (A : Finset I) (f : Ω → Ω → ℝ) :
    (∑ x ∈ S, ∑ y ∈ cell X A x, f x y) =
      ∑ y, ∑ x ∈ S ∩ cell X A y, f x y := by
  simp only [cell, ← filter_mem_eq_inter, mem_filter, mem_univ, true_and, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)

private theorem local_sum {A B C : Finset I} (hb : A ⊆ B) (hc : A ⊆ C) (y z : Ω) :
    (∑ x ∈ cell X B y ∩ cell X C z,
        1 / ((cell X A y).card : ℝ) / (cell X (B ∪ C) x).card) ≤
      if z ∈ cell X A y then 1 / ((cell X A y).card : ℝ) else 0 := by
  by_cases he : (cell X B y ∩ cell X C z).Nonempty
  · obtain ⟨x, hx⟩ := he
    obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
    have hz : z ∈ cell X A y := by
      rw [← same X (cell_antitone X hb y hx₁)]
      exact (symm X).mp (cell_antitone X hc z hx₂)
    rw [ite_eq_left hz]
    let S := cell X B y ∩ cell X C z
    have hp : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
    have h (w : Ω) (hw : w ∈ S) : cell X (B ∪ C) w = S := by
      obtain ⟨h₁, h₂⟩ := mem_inter.mp hw
      rw [join, same X h₁, same X h₂]
    rw [sum_congr rfl (fun w hw => congrArg
      (fun t : Finset Ω => 1 / ((cell X A y).card : ℝ) / t.card) (h w hw)),
      sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp]
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    split <;> positivity

/-- For a fixed value of the coarsest view, count pairs of refinements
that actually occur, bounding them by all possible pairs. -/
private theorem ratio_sum {A B C : Finset I} (hb : A ⊆ B) (hc : A ⊆ C) :
    (∑ x, ((cell X B x).card : ℝ) * (cell X C x).card /
      ((cell X A x).card * (cell X (B ∪ C) x).card)) ≤ ∑ _ : Ω, (1 : ℝ) := by
  calc
    _ = ∑ x, ∑ y ∈ cell X B x, ∑ _ ∈ cell X C x,
        1 / ((cell X A y).card : ℝ) / (cell X (B ∪ C) x).card := by
      refine sum_congr rfl fun x _ => ?_
      have hs (y : Ω) (hy : y ∈ cell X B x) : cell X A y = cell X A x :=
        same X (cell_antitone X hb x hy)
      rw [sum_congr rfl (fun y hy => congrArg
          (fun t : Finset Ω => ∑ _ ∈ cell X C x,
            1 / (t.card : ℝ) / (cell X (B ∪ C) x).card) (hs y hy)),
        sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, div_mul_eq_div_div]
      ring
    _ ≤ _ := by
      rw [reverse_sum X univ B (fun x y => ∑ _ ∈ cell X C x,
        1 / ((cell X A y).card : ℝ) / (cell X (B ∪ C) x).card)]
      refine sum_le_sum fun y _ => ?_
      rw [univ_inter, reverse_sum X (cell X B y) C (fun x _ =>
        1 / ((cell X A y).card : ℝ) / (cell X (B ∪ C) x).card)]
      refine (sum_le_sum (fun z _ => local_sum X hb hc y z)).trans ?_
      have hp : ((cell X A y).card : ℝ) ≠ 0 := by exact_mod_cast (cell_pos X A y).ne'
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hp]

/-- The sum of log fibre sizes equals the sample count multiplied by
the difference between the log sample count and the entropy. -/
private def load (A : Finset I) : ℝ := ∑ x, Real.log (cell X A x).card

private theorem supermodular {A B C : Finset I} (hb : A ⊆ B) (hc : A ⊆ C) :
    load X B + load X C ≤ load X A + load X (B ∪ C) := by
  rw [← sub_nonpos]
  unfold load
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans ?_ (sub_nonpos.mpr (ratio_sum X hb hc))
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hp (S : Finset I) : (0 : ℝ) < (cell X S x).card := by exact_mod_cast cell_pos X S x
  rw [← Real.log_mul (hp B).ne' (hp C).ne',
      ← Real.log_mul (hp A).ne' (hp _).ne',
      ← Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne']
  exact Real.log_le_sub_one_of_pos (div_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _)))

theorem log_cell_antitone {A B : Finset I} (h : A ⊆ B) (x : Ω) :
    Real.log (cell X B x).card ≤ Real.log (cell X A x).card := by
  apply Real.log_le_log
  · exact_mod_cast cell_pos X B x
  · exact_mod_cast card_le_card (cell_antitone X h x)

private theorem load_antitone {A B : Finset I} (h : A ⊆ B) :
    load X B ≤ load X A :=
  sum_le_sum fun x _ => log_cell_antitone X h x

private theorem insert_bound (S D : Finset I) (i : I) :
    load X (insert i S ∩ D) - load X (insert i S) ≤
      load X (S ∩ D) - load X S + if i ∉ D then load X S - load X (insert i S) else 0 := by
  by_cases hi : i ∈ D
  · rw [insert_inter_of_mem hi, ite_eq_right (not_not.mpr hi)]
    have h := supermodular X (inter_subset_left (s₁ := S) (s₂ := D)) (subset_insert i _)
    rw [union_insert, union_eq_left.mpr inter_subset_left] at h
    linarith
  · rw [insert_inter_of_notMem hi, ite_eq_left hi]
    linarith

variable [Fintype J] (D : J → Finset I)

private theorem erased (hD : ∀ i, (univ.filter fun j => i ∉ D j).card ≤ 2) (S : Finset I) :
    (∑ j, (load X (S ∩ D j) - load X S)) ≤ 2 * (load X ∅ - load X S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    refine (sum_le_sum (fun j _ => insert_bound X S (D j) i)).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    have h : ((univ.filter fun j => i ∉ D j).card : ℝ) ≤ 2 := by exact_mod_cast hD i
    have hm := mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (load_antitone X (subset_insert i S)))
    linarith

/-- Shearer's inequality in the form used for graphs. Every coordinate
can be omitted from two of the observations. No injectivity of the
observation map or the full sample labelling is required. -/
theorem information_loss [Fintype I] (hD : ∀ i, (univ.filter fun j => i ∉ D j).card ≤ 2) :
    (∑ j, ∑ x, (Real.log (cell X (D j) x).card - Real.log (cell X univ x).card)) ≤
      2 * (Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω) := by
  have he : load X ∅ = (Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω) := by
    have hv (x y : Ω) : view X ∅ y = view X ∅ x := by ext i; simp [view]
    have hc (x : Ω) : cell X ∅ x = univ := by
      ext y
      exact iff_of_true ((mem_cell X).mpr (hv x y)) (mem_univ _)
    simp [load, hc]
  have hn : 0 ≤ load X univ :=
    sum_nonneg fun x _ => Real.log_nonneg (by exact_mod_cast cell_pos X univ x)
  have h := erased X D hD univ
  simp only [univ_inter, he] at h
  have hh := h.trans (show 2 * ((Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω) -
      load X univ) ≤ 2 * (Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω) by linarith)
  simpa only [load, sum_sub_distrib] using hh

end TruthMines.Results.GraphReconstruction.Projection
