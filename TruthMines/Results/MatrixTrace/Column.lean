module

public import TruthMines.Results.MatrixTrace.Marks
public import TruthMines.Results.AverageTrace.Series

/-!
# A statistic of one complete row as the initial mark
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace

variable {n d r D : ℕ} {a δ ε : ℝ} {f : Signal} {U V : Grid}

lemma relabel {ι κ : Type} {f : List κ → ℂ} (h : State a δ r f) (g : ι → κ) :
    State a δ r (fun x => f (x.map g)) := by
  induction h with
  | scalar hc => exact .scalar hc
  | mix _ _ h ihA ihB => exact ihA.mix ihB h
  | step hz h0 _ ih =>
    refine .step hz h0 fun b => ?_
    simpa only [List.map_append,List.map_singleton] using ih (g b)

/-- Clipping is used only to bound the mark on the entire alphabet.
The grid and every allowed restriction have width at most n. -/
def columnMark (n : ℕ) (f : Signal) : MarkOn Bits := fun x _ => f (x.take n)

lemma column_valid (hf : State 0 ε D f) (hb : ∀ x : Bits, x.length ≤ n → ‖f x‖ ≤ 1) :
    Balanced (singles n) (fun I => pick I.val) D ε a δ 1 (columnMark n f) := by
  refine ⟨fun x => .scalar (hb _ (by simp)),fun x => ?_⟩
  rw [Nat.mul_one]
  convert Layer.coeff (Γ := singles n) (δ := δ) (ε := ε) (D := D) (r := 1) (ι := Bits)
    (u := fun I => f (I.val.map (entry x))) ⟨_,relabel hf (entry x),rfl⟩ using 1
  funext U I
  simp only [restricted,columnMark,pick,List.take_of_length_le
    (by simpa using I.property : (I.val.map (entry x)).length ≤ n)]

lemma column_diff (hb : ∀ x : Bits, x.length ≤ n → ‖f x‖ ≤ 1) (U V : Grid) (i : ℕ) :
    ‖diff (columnMark n f) U V i‖ ≤ 2 := by
  rw [diff,readAt,readAt,columnMark,columnMark]
  exact (norm_sub_le _ _).trans ((add_le_add (hb _ (by simp)) (hb _ (by simp))).trans
    (by norm_num))

lemma first_row (h : Pairing U V n d) (hu : Square n U) (hv : Square n V) :
    ∃ x y : Bits, x.length = n ∧ y.length = n ∧ x ≠ y ∧
      ∀ f, diff (columnMark n f) U V d = f x - f y := by
  have hx : d < U.length := h.proper.trans_eq h.left.symm
  have hy : d < V.length := h.proper.trans_eq h.right.symm
  have h₁ := hu.2 U[d] (List.getElem_mem hx)
  have h₂ := hv.2 V[d] (List.getElem_mem hy)
  refine ⟨U[d],V[d],h₁,h₂,?_,?_⟩
  · intro he
    apply h.split.2
    rw [List.take_succ_eq_append_getElem hx,List.take_succ_eq_append_getElem hy,h.split.1,he]
  intro f
  simp only [diff,readAt,columnMark,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,
    Option.getD_some,List.take_of_length_le h₁.le,List.take_of_length_le h₂.le]

end

end TruthMines.Results.MatrixTrace
