module

public import TruthMines.Martin.Interleave
public import TruthMines.Martin.Lebesgue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Recovering an arbitrary fixed base along with a random extension -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def baseMask (b : X) (r : Row) : X := fun j => if j = none then b r else 0

theorem signal_baseMask (b : X) (r : Row) (x : X) :
    Signal x (x + baseMask b r) (b r) := by
  constructor
  · funext i
    simp [baseMask,← add_assoc,CharTwo.add_self_eq_zero]
  · intro j
    simp [baseMask]

theorem baseMask_below {x b w : X} (hx : Below x w) (hb : Below b w) (r : Row) :
    Below (x + baseMask b r) w := by
  apply hx.combine hb (fun a c j => a j + if j = none then c r else 0)
  intro k
  funext j
  by_cases hj : j = none <;> simp [col,baseMask,hj]

theorem baseMask_degree (b x : X) (r : Row) :
    SameDegree (interleave b (x + baseMask b r)) (interleave b x) := by
  refine ⟨(below_left _ _).join (baseMask_below (below_right _ _) (below_left _ _) _),?_⟩
  have hh := baseMask_below (below_right b (x + baseMask b r)) (below_left b (x + baseMask b r)) r
  have he : x + baseMask b r + baseMask b r = x := by
    funext j i
    simp [add_assoc,CharTwo.add_self_eq_zero]
  rw [he] at hh
  exact (below_left _ _).join hh

variable {F : X → X}

theorem Invariant.over (h : Invariant F) (b : X) : Invariant (F ∘ interleave b) :=
  fun _ _ he => h (join_degree (same_equivalence.refl b) he)

/-- For each fixed oracle b, apply the dichotomy on the random extensions
of b. Even the fixed information b has to be recoverable in the second case. -/
theorem martin_over (hF : Measurable F) (h : Invariant F) (b : X) :
    (∃ y, ∀ᵐ x ∂fair, SameDegree y (F (interleave b x))) ∨
      ∀ᵐ x ∂fair, Below (interleave b x) (F (interleave b x)) := by
  let G := F ∘ interleave b
  have hG : Measurable G := hF.comp (measurable_interleave measurable_const measurable_id)
  have hg := h.over b
  by_cases hd : Diffuse G
  · right
    have hr : ∀ᵐ x ∂fair, ∀ r, Below (repeatRow (b r)) (G x) := by
      apply eventually_all.mpr
      intro r
      exact hg.recovers hG hd (measurePreserving_add_right fair (baseMask b r))
        (signal_baseMask b r) (fun x => (h (baseMask_degree b x r)).1)
    filter_upwards [hr,hg.above hG hd] with x hx hx'
    exact (from_rows hx).join hx'
  · exact Or.inl (hg.fixed_of_atom hG hd)

end TruthMines.Martin
