module

public import TruthMines.Results.CyclicTripleBasis.Shear

/-! # Ordinary directions for the main run and the starting rows -/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

private def enlarge (d : T → Col) : Option T → Col
  | none => firstCol
  | some i => d i

private lemma calibrated_enlarge (d : T → Col) (h : Regular d) : Calibrated (enlarge d) := by
  constructor
  · intro i j hij
    cases i <;> cases j <;> simp only [ne_eq, Option.some.injEq, not_true_eq_false] at hij
    · rename_i j
      refine ⟨by simpa [enlarge, pair_det, firstCol] using h.aux j, ![1, 0], ?_⟩
      rw [pair_mul]
      ext i
      fin_cases i <;> simp [enlarge, firstCol]
    · rename_i i
      refine ⟨by simpa [enlarge, pair_det, firstCol] using h.aux i, ![0, 1], ?_⟩
      rw [pair_mul]
      ext j
      fin_cases j <;> simp [enlarge, firstCol]
    · exact h.two _ _ hij
  · intro i j k hij hik hjk
    cases i <;> cases j <;> cases k <;>
      simp only [ne_eq, Option.some.injEq, not_true_eq_false] at hij hik hjk
    · rename_i j k
      refine ⟨?_, ![1, 0, 0], ?_⟩
      · simpa [enlarge, tri_det, firstCol] using h.radial j k hjk
      · rw [tri_mul]
        ext l
        fin_cases l <;> simp [enlarge, firstCol]
    · rename_i i k
      refine ⟨?_, ![0, 1, 0], ?_⟩
      · simp only [enlarge, tri_det, firstCol]
        convert h.radial k i (Ne.symm hik) using 1
        ring
      · rw [tri_mul]
        ext l
        fin_cases l <;> simp [enlarge, firstCol]
    · rename_i i j
      refine ⟨?_, ![0, 0, 1], ?_⟩
      · simpa [enlarge, tri_det, firstCol] using h.radial i j hij
      · rw [tri_mul]
        ext l
        fin_cases l <;> simp [enlarge, firstCol]
    · exact h.three _ _ _ hij hik hjk

/-- At a main digit, one distinguished label affects the auxiliary row only.
Any two ordinary labels decode in the first two rows and any three in all
three rows, with an integral first column of the inverse in both cases. -/
theorem main_directions (T : Type) [Fintype T] (w : T) :
    ∃ d : T → Col, Regular d ∧ d w = quiet := by
  classical
  revert w
  apply Fintype.induction_empty_option
    (P := fun S _ => ∀ w : S, ∃ d : S → Col, Regular d ∧ d w = quiet)
  · intro S U _ e h w
    obtain ⟨d, hd, he⟩ := h (e.symm w)
    exact ⟨d ∘ e.symm, hd.comp _ e.symm.injective, he⟩
  · intro w
    exact PEmpty.elim w
  · intro S _ h w
    cases isEmpty_or_nonempty S with
    | inl he =>
      have hs : Subsingleton (Option S) := by infer_instance
      refine ⟨fun _ => quiet, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
      · exact fun i j hij => (hij (Subsingleton.elim _ _)).elim
      · exact fun i j k hij _ _ => (hij (Subsingleton.elim _ _)).elim
      · exact fun _ => one_ne_zero
      · exact fun i j hij => (hij (Subsingleton.elim _ _)).elim
    | inr hn =>
      obtain ⟨x⟩ := hn
      obtain ⟨d, hd, hx⟩ := h x
      obtain ⟨u, v, huv⟩ := regular_shear _ (calibrated_enlarge d hd)
        (by rintro (_ | i); exact Or.inr one_ne_zero; exact Or.inl (hd.aux i))
      let e := Equiv.swap w (some x)
      refine ⟨_, huv.comp e e.injective, ?_⟩
      simp [e, enlarge, hx, quiet, shear]

/-- At a starter assigned to i and j, their two delayed coefficients vanish.
The other coefficients are evaluations on a parabola. -/
def startCol (x y u : ℤ) : Col := ⟨1, u, (u - x) * (u - y)⟩

lemma start_pair (x y u v : ℤ) (h : u ≠ v) :
    (pairMat (startCol x y u) (startCol x y v)).det ≠ 0 := by
  simpa [pair_det, startCol] using sub_ne_zero.mpr h.symm

lemma start_tri (x y u v w : ℤ) (h : u ≠ v) (g : u ≠ w) (k : v ≠ w) :
    (triMat (startCol x y u) (startCol x y v) (startCol x y w)).det ≠ 0 := by
  rw [tri_det]
  simp only [startCol]
  convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.symm) (sub_ne_zero.mpr g.symm))
    (sub_ne_zero.mpr k.symm) using 1
  ring

end TruthMines.Results.CyclicTripleBasis
