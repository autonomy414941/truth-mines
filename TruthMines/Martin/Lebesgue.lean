module

public import TruthMines.Martin.Recover
public import TruthMines.Martin.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The almost sure Martin alternative for Borel degree-invariant functions -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


theorem from_rows {x w : X} (h : ∀ i, Below (repeatRow (x i)) w) : Below x w := by
  let y (i : Row) := if i = none then x none else x (some false)
  have hy : Below y w := (h none).combine (h (some false))
    (fun a b i => if i = none then a i else b i)
    (fun k => by funext i; by_cases hi : i = none <;> simp [col,y,hi,repeatRow])
  exact hy.combine (h port) (fun a b i => if i = port then b i else a i)
    (fun k => by funext i; rcases i with _|(_|_) <;> rfl)

theorem Invariant.above {F : X → X} (h : Invariant F) (hF : Measurable F) (hd : Diffuse F) :
    ∀ᵐ x ∂fair, Below x (F x) := by
  have hp := h.recovers hF hd (gen_law (by decide : (none : Row) ≠ port) true 0)
    signal_gen (fun x => (h (gen_degree (by decide : (none : Row) ≠ port) true 0 x)).1)
  have hr : ∀ᵐ x ∂fair, ∀ i, Below (repeatRow (x i)) (F x) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(reorder_law i).quasiMeasurePreserving.ae hp] with x hx
    have hh := hx.trans (h (reorder_degree i x)).1
    simpa [reorder] using hh
  exact hr.mono fun _ hx => from_rows hx

/-- Martin's Part I with the cone quantifier replaced by fair-coin almost
everywhere. There is no uniformity, order or fiber hypothesis. -/
theorem lebesgue_martin {F : X → X} (hF : Measurable F) (h : Invariant F) :
    (∃ y, ∀ᵐ x ∂fair, SameDegree y (F x)) ∨ ∀ᵐ x ∂fair, Below x (F x) := by
  by_cases hd : Diffuse F
  · exact Or.inr (h.above hF hd)
  · exact Or.inl (h.fixed_of_atom hF hd)

end TruthMines.Martin
