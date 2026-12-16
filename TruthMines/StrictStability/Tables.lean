module

public import TruthMines.StrictStability.Compactness
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit rational matrices with natural-number indices.
The finite controller and clock determine fixed lookup tables. Only the
phase coordinate varies with the input. -/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

/-- A list of matrices, each a list of rows of numerator-denominator pairs. -/
abbrev Table := List (List (List (ℤ × ℕ)))

def fraction (q : ℚ) : ℤ × ℕ := (q.num, q.den)

def table {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) : Table :=
  List.ofFn fun e => List.ofFn fun i => List.ofFn fun j => fraction (A e i j)

variable {S X : Type} [Fintype X] [DecidableEq X] {k d : ℕ}

def present (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X) :
    Fin k → Matrix (Fin d) (Fin d) ℚ := fun a => Matrix.of fun i j => A (e a) (h i) (h j)

theorem present_product (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X)
    (w : List (Fin k)) (i j : Fin d) :
    wordProd (present A e h) w i j = wordProd A (w.map e) (h i) (h j) := by
  induction w generalizing i with
  | nil => simp [Matrix.one_apply]
  | cons a w ih =>
    rw [List.map_cons,wordProd_cons,wordProd_cons,Matrix.mul_apply,Matrix.mul_apply]
    simp only [present,Matrix.of_apply] at ih ⊢
    simp only [ih]
    exact h.sum_comp (fun t => A (e a) (h i) t * wordProd A (w.map e) t (h j))

theorem present_iff (A : S → Matrix X X ℚ) (e : Fin k ≃ S) (h : Fin d ≃ X) :
    StrictlyStable (present A e h) ↔ StrictlyStable A := by
  constructor
  · rintro ⟨C,ρ,hC,hp,hr,b⟩
    refine ⟨C,ρ,hC,hp,hr,fun w i j => ?_⟩
    simpa [present_product,List.map_map,Function.comp_def] using
      b (w.map e.symm) (h.symm i) (h.symm j)
  · rintro ⟨C,ρ,hC,hp,hr,b⟩
    refine ⟨C,ρ,hC,hp,hr,fun w i j => ?_⟩
    rw [present_product]
    simpa using b (w.map e) (h i) (h j)

variable {E I U : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

abbrev width (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] :=
  Fintype.card (Bool × (I → U))

def localState (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] :
    Fin (width I U) ≃ Bool × (I → U) := (Fintype.equivFin _).symm

def phaseState (M : ℕ) :
    Fin (2^M * width I U) ≃ Index M I U :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (localState I U)).trans
    (Equiv.prodAssoc _ _ _).symm)

def display (D : Device E I) (A : ClockMatrix U) (M : ℕ) :
    Fin (Fintype.card (Packet D)) →
      Matrix (Fin (2^M * width I U)) (Fin (2^M * width I U)) ℚ :=
  present (switches D A M) (Fintype.equivFin _).symm (phaseState M)

theorem display_iff (D : Device E I) (A : ClockMatrix U) {M : ℕ} (hm : 0 < M) :
    StrictlyStable (display D A M) ↔ ¬D.Runs M := by
  rw [display,present_iff,switches_iff _ _ hm]

end TruthMines.StrictStability
