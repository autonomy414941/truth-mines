module

public import TruthMines.Results.StrictStability.Tables

/-! Only the two local indices and three Boolean tests are required to
recover a matrix entry from a fixed finite table. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

abbrev Address (q : ℕ) := Fin q × Fin q × Bool × Bool × Bool

def residue {q : ℕ} (h : 0 < q) (i : ℕ) : Fin q := ⟨i % q, Nat.mod_lt _ h⟩

def address {q : ℕ} (h : 0 < q) (M i j : ℕ) : Address q :=
  (residue h i, residue h j, decide ((i/q+1) % (2^M) = 0),
    decide (¬(i/q+1) % 2 = 0), decide (j/q = (i/q+1) % (2^M)))

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

theorem width_pos (I U : Type) [Fintype I] [DecidableEq I] [Fintype U] [Nonempty U] :
    0 < width I U := Fintype.card_pos

open scoped Classical in
def lookup (p : Packet D) (x : Address (width I U)) : ℤ × ℕ :=
  let u := localState I U x.1
  let v := localState I U x.2.1
  fraction (if D.src p.1 = u.1 ∧ D.allow p.1 (x.2.2.1 = true) (x.2.2.2.1 = true) then
    if x.2.2.2.2 = true ∧ v.1 = D.dst p.1 then payload D A p u.2 v.2 else 0
    else 0)

theorem lookup_eq [Fintype E] [Nonempty U] (M : ℕ) (e : Fin (Fintype.card (Packet D)))
    (i j : Fin (2^M * width I U)) :
    lookup D A ((Fintype.equivFin _).symm e) (address (width_pos I U) M i.val j.val) =
      fraction (display D A M e i j) := by
  classical
  have he (k : Fin (2^M * width I U)) : phaseState (I := I) (U := U) M k =
      ((k.divNat,(localState I U (residue (width_pos I U) k.val)).1),
       (localState I U (residue (width_pos I U) k.val)).2) := rfl
  simp only [lookup,address,decide_eq_true_eq,display,present,switches,Matrix.of_apply,he,
    admissibleEdge,Nat.dvd_iff_mod_eq_zero,Prod.mk.injEq,Fin.ext_iff,tick_val]
  rfl

end TruthMines.Results.StrictStability
