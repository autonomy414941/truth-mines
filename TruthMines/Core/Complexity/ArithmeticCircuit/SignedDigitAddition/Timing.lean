module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.CircuitTarget
import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Theorem

/-!
# Clocking the existing physical splice for independent digit lanes

A buffered source array may be declared after another one without
waiting for its clock to finish. The initial atoms for independent
digit lanes are available at tick zero. The clock bound below is on
every allocated gate of the existing `spliceDag`, not a bound on
parallel tasks specified separately from the actual circuit.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open Brent

variable {K V U : Type*} [CommRing K] {m k : ℕ}

/-- The existing physical prefix is not delayed by splicing more gates. -/
theorem splice_lift_arrival (D : CircuitDag K V m) (env : U → WireRef K V m)
    (S : CircuitDag K U k) (w : WireRef K V m) :
    arrival (spliceDag D env S).ext.dag ((spliceDag D env S).ext.lift w) = arrival D w := by
  induction S with
  | nil => rfl
  | @snoc k S op l r ih =>
    let P := spliceDag D env S
    change arrival (.snoc P.ext.dag op (P.mapWire l) (P.mapWire r))
      (WireRef.weaken (P.ext.lift w)) = _
    rw [arrival_weaken]
    exact ih

/-- Time origin `T` refers to the availability of the source inputs,
not to the last gate of the existing array. -/
theorem splice_clock (D : CircuitDag K V m) (env : U → WireRef K V m)
    (T : ℕ) (hT : ∀ x, arrival D (env x)≤T) (S : CircuitDag K U k) :
    let P := spliceDag D env S
    horizon P.ext.dag≤max (horizon D) (T+horizon S) ∧
      ∀ w, arrival P.ext.dag (P.mapWire w)≤T+arrival S w := by
  induction S with
  | nil =>
    refine ⟨le_max_left _ _,?_⟩
    rintro (x | (c | i))
    · exact hT x
    · exact Nat.zero_le _
    · exact i.elim0
  | @snoc k S op l r ih =>
    let P := spliceDag D env S
    let E := P.ext.snocGate op (P.mapWire l) (P.mapWire r)
    obtain ⟨hd,h⟩ := ih
    have hl := h l
    have hr := h r
    refine ⟨?_,?_⟩
    · change horizon E.dag≤max (horizon D) (T+horizon (.snoc S op l r))
      change max (horizon P.ext.dag)
        (max (arrival P.ext.dag (P.mapWire l)) (arrival P.ext.dag (P.mapWire r))+1) ≤
        max (horizon D) (T+max (horizon S) (max (arrival S l) (arrival S r)+1))
      change horizon P.ext.dag≤max (horizon D) (T+horizon S) at hd
      change arrival P.ext.dag (P.mapWire l)≤T+arrival S l at hl
      change arrival P.ext.dag (P.mapWire r)≤T+arrival S r at hr
      omega
    · rintro (x | (c | j))
      · change arrival E.dag (WireRef.weaken (P.ext.lift (env x))) ≤ T
        dsimp only [E,DagExt.snocGate]
        rw [arrival_weaken]
        rw [splice_lift_arrival]
        exact hT x
      · exact Nat.zero_le _
      · induction j using Fin.lastCases with
        | last =>
          change arrival E.dag
            (Fin.lastCases (.inr (.inr (Fin.last P.ext.size)))
              (fun j => WireRef.weaken (P.mapWire (.inr (.inr j)))) (Fin.last k))≤
            T+arrival (.snoc S op l r) (.inr (.inr (Fin.last k)))
          dsimp only [E,DagExt.snocGate]
          rw [Fin.lastCases_last,arrival_last,arrival_last]
          change arrival P.ext.dag (P.mapWire l)≤T+arrival S l at hl
          change arrival P.ext.dag (P.mapWire r)≤T+arrival S r at hr
          omega
        | cast i =>
          change arrival E.dag
            (Fin.lastCases (.inr (.inr (Fin.last P.ext.size)))
              (fun j => WireRef.weaken (P.mapWire (.inr (.inr j)))) i.castSucc) ≤
            T+arrival (.snoc S op l r) (WireRef.weaken (.inr (.inr i)))
          dsimp only [E,DagExt.snocGate]
          rw [Fin.lastCases_castSucc,arrival_weaken,arrival_weaken]
          exact h (.inr (.inr i))

omit [CommRing K] in
/-- With no communication delays, the physical depth of a finite
standalone block is at most the number of gates in the block. -/
theorem horizon_le_gates (D : CircuitDag K V m) : horizon D≤m := by
  induction D with
  | nil => exact le_rfl
  | @snoc m D op l r ih =>
    have hl := Prefix.arrival_le_end D l
    have hr := Prefix.arrival_le_end D r
    rw [horizon]
    omega

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
