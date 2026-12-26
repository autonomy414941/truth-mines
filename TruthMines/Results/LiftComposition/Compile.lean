module

public import TruthMines.Results.LiftComposition.Wires
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact local effects in the product Pauli frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {R T : Type} [Fintype R] [Fintype T] {m h k : ℕ}

namespace Replacement
open TruthMines.Results.LiftComposition.Frame

variable (H : Replacement R T m h k) (τ : Twist R)

omit [Fintype R] in
theorem wires_injective (s : Bool) (i j : Part R) (t : T) :
    Function.Injective (H.wires τ s i j t) := by
  have h : Function.Injective (site τ s i j) := by
    rintro (_|(_|_)) (_|(_|_)) h <;> simp_all [site, left, right]
  exact (Function.Injective.prodMap h Function.injective_id).comp (H.distinct i j t)

def collect (l r : Record h) (z : Record m) : Pin h m → Outcome
  | .inl i => l i
  | .inr (.inl i) => r i
  | .inr (.inr i) => z i

def measured : Gadget R (Record m) (Record h) T where
  vertex _ := LinearMap.range (analysis (read m))
  auxiliary _ _ := LinearMap.range (analysis (read m))
  law := H.law
  first i t x := x ∘ H.l i t
  second j t y := y ∘ H.r j t
  score i j t u v z := score (H.effect i j t) (collect u v z ∘ H.pins i j t)

omit [Fintype R] in
theorem measured_bound (i j : Part R) (t : T) (u v : Record h) (z : Record m) :
    |H.measured.score i j t u v z| ≤ 3^k :=
  score_bound (H.positive i j t) (H.bounded i j t) _

def label (s : Bool) (i j : Part R) (t : T) (w : Layout R (Record m)) : Record k :=
  Function.uncurry w ∘ H.wires τ s i j t

omit [Fintype R] in
theorem label_eq (s : Bool) (i j : Part R) (t : T) (w : Layout R (Record m)) :
    H.label τ s i j t w =
      collect (w (.inl (left s i)) ∘ H.l i t)
        (w (.inl (right τ s i j)) ∘ H.r j t) (w (.inr (s,i,j))) ∘ H.pins i j t := by
  funext l
  unfold label wires
  simp only [Function.comp_apply]
  rcases H.pins i j t l with (x|x|x) <;> rfl

omit [Fintype R] in
theorem measured_edge (s : Bool) (i j : Part R) (w : Layout R (Record m)) :
    H.measured.edge i j (w (.inl (left s i))) (w (.inl (right τ s i j))) (w (.inr (s,i,j))) =
      H.law.mean fun t => score (H.effect i j t) (H.label τ s i j t w) := by
  simp_rw [label_eq]
  rfl

/-- The global analysis is blockwise and has no dependence on the matching. -/
def globalRead (R : Type) [Fintype R] (m : ℕ) :
    Layout R (Record m) → Layout R (Bits m) → ℂ := block (read m)

theorem actual_entry (s : Bool) (i j : Part R) (t : T) (x y : Layout R (Bits m)) :
    (∑ w, star (globalRead R m w x) * globalRead R m w y *
        ↑(score (H.effect i j t) (H.label τ s i j t w))) =
    H.entry τ s i j t x y := by
  rw [← Equiv.sum_comp (Equiv.curry (Site R) (Fin m) Outcome)]
  unfold entry
  refine Eq.trans ?_ (reconstruction (H.wires τ s i j t)
    (H.wires_injective τ s i j t) (H.positive i j t) (Function.uncurry x) (Function.uncurry y))
  refine sum_congr rfl fun w _ => ?_
  simp only [globalRead, Frame.read, block, star_prod,← prod_mul_distrib,Fintype.prod_prod_type]
  rfl

theorem term_energy (s : Bool) (i j : Part R) (t : T) (ψ : Layout R (Bits m) → ℂ) :
    (∑ w, ‖analysis (globalRead R m) ψ w‖^2 *
      score (H.effect i j t) (H.label τ s i j t w)) =
    (∑ x, ∑ y, star (ψ x) * H.entry τ s i j t x y * ψ y).re := by
  have e := Frame.expectation (globalRead R m) ψ
    (fun w => score (H.effect i j t) (H.label τ s i j t w))
  simp_rw [actual_entry] at e
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re e)

theorem energy_eq (ψ : Layout R (Bits m) → ℂ) :
    H.measured.energy τ (analysis (globalRead R m) ψ) = H.energy τ ψ := by
  unfold Gadget.energy Gadget.cost energy
  simp only [measured_edge,← term_energy,Law.mean,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun w _ => mul_left_comm ..

end Replacement

end TruthMines.Results.LiftComposition
