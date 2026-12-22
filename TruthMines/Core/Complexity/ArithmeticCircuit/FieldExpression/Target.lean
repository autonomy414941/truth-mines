module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Semantics
public import TruthMines.Core.Complexity.ArithmeticCircuit.LayerScheduling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-!
# The bounded, shared forward evaluator with division

Brent (1974), Corollary 1. The resulting two-output add/multiply DAG is fixed
before both the field values and the number of processors. For a non-atomic
term, exactly one field division is charged after all the scheduled DAG gates
finish. The partial source semantics, not a test of the last denominator alone,
specifies the domain on which its result must agree.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

/-- Every term has at least one atom. -/
theorem occurrences_pos {V : Type*} (t : Term V) : 0 < occurrences t := by
  induction t with
  | var i => exact Nat.zero_lt_one
  | func o ts ih =>
    cases o <;> change 0 < occurrences (ts 0) + occurrences (ts 1) <;> exact add_pos (ih 0) (ih 1)

/-- The optimizer can return the sole atom directly and spend zero ticks. -/
theorem var_of_occurrences_one {V : Type*} {t : Term V} (h : occurrences t = 1) :
    ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func o ts =>
    cases o <;> change occurrences (ts 0) + occurrences (ts 1) = 1 at h <;>
      have h₀ := occurrences_pos (ts 0) <;> have h₁ := occurrences_pos (ts 1) <;> omega

/-- In addition to the actual syntactic input names and earlier gates, there
are only the two fixed literals 0 and 1 from projective coordinates. -/
def simpleWire {K V : Type*} [Zero K] [One K] {m : ℕ} : WireRef K V m → Prop
  | .inl _ => True
  | .inr (.inl c) => c = 0 ∨ c = 1
  | .inr (.inr _) => True

/-- Check both operands of every real arithmetic instruction. -/
def simpleGates {K V : Type*} [Zero K] [One K] : {m : ℕ} → CircuitDag K V m → Prop
  | 0, .nil => True
  | _+1, .snoc d _ l r => simpleGates d ∧ simpleWire l ∧ simpleWire r

/-- Zero-time readout only for a single atom; otherwise one last, charged
division uses a processor in the next unused tick. -/
def readoutTicks (n : ℕ) : ℕ := if n = 1 then 0 else 1

variable {K V : Type*} [CommRing K] [DecidableEq V]

/-- The two polynomials are in exactly the input variables syntactically
occurring in the source, via Mathlib's own restriction of first-order terms. -/
noncomputable def coordinates (K : Type*) [CommRing K] (t : Term V) :
    MvPolynomial t.varFinset K × MvPolynomial t.varFinset K :=
  (t.restrictVar id).realize (fun i => (MvPolynomial.X i, 1))

/-- Evaluating the two formal polynomials agrees with direct homogeneous
evaluation of the original term, including at originally undefined inputs. -/
theorem eval_coordinates (t : Term V) (v : V → K) :
    Prod.map (MvPolynomial.eval (fun i : t.varFinset => v i)) (MvPolynomial.eval (fun i : t.varFinset => v i))
      (coordinates K t) = t.realize (fun i => (v i, 1)) := by
  unfold coordinates
  rw [map_coordinates]
  apply FirstOrder.Language.Term.realize_restrictVar
  intro i
  simp

/-- Full synthesis target on the repository's gate array, rather than an abstract
claim about a calculation of the same value. `false` is the numerator port
and `true` is the denominator. No processor count or field valuation is
available when the circuit is chosen. -/
def FiniteProcessorRationalEvaluation (K V : Type*) [Field K] [DecidableEq V] : Prop :=
  ∀ t : Term V, ∃ c : MultiCircuit K t.varFinset Bool,
    (c.eval false, c.eval true) = coordinates K t ∧ c.dag.AddMulOnly ∧
    simpleGates c.dag ∧ (∀ o, simpleWire (c.outs o)) ∧
    c.size + readoutTicks (occurrences t) ≤ 10 * (occurrences t - 1) ∧
    ∀ p : ℕ, 0 < p → ∃ u : ℕ, Nonempty (c.dag.ProcessorSchedule p u) ∧
      ((u + readoutTicks (occurrences t) : ℕ) : ℝ) ≤
        4 * Real.logb 2 (occurrences t : ℝ) + 10 * ((occurrences t - 1 : ℕ) : ℝ) / (p : ℝ)

/-- Operational correctness of both ports on the original partial domain,
without a run-time zero test or a division at an originally undefined node. -/
theorem evaluate_ports {F : Type*} [Field F] [DecidableEq F] (t : Term V)
    (c : MultiCircuit F t.varFinset Bool) (hc : (c.eval false, c.eval true) = coordinates F t)
    (v : V → F) {z : F} (hz : t.realize (fun i => some (v i)) = some z) :
    let atInput := MvPolynomial.eval (fun i : t.varFinset => v i)
    let a := atInput (c.eval false)
    let b := atInput (c.eval true)
    b ≠ 0 ∧ (if occurrences t = 1 then a else a / b) = z := by
  let h := MvPolynomial.eval (fun i : t.varFinset => v i)
  have hv : (h (c.eval false), h (c.eval true)) = t.realize (fun i => (v i, 1)) :=
    (congrArg (Prod.map h h) hc).trans (eval_coordinates t v)
  obtain ⟨h₀, h₁⟩ := (show Represents (h (c.eval false), h (c.eval true)) z
    from hv ▸ sound t v z hz)
  change h (c.eval true) ≠ 0 ∧ (if occurrences t = 1 then h (c.eval false) else h (c.eval false) / h (c.eval true)) = z
  refine ⟨h₀, ?_⟩
  split_ifs with ht
  · obtain ⟨i, rfl⟩ := var_of_occurrences_one ht
    have hb : h (c.eval true) = 1 := congrArg Prod.snd hv
    change h (c.eval false) = z * h (c.eval true) at h₁
    rw [hb, mul_one] at h₁
    exact h₁
  · exact (div_eq_iff h₀).2 h₁

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
