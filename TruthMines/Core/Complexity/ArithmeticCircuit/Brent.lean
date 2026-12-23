module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentBalancedSteps

/-!
# Brent's finite-processor theorem for arithmetic expression evaluation

One shared scalar-free addition/multiplication circuit is chosen before any
values or processor count are supplied. Its inputs are precisely typed from the
names occurring in the source expression, its formal polynomial is unchanged,
and every one of its gates fits the published finite-processor deadline.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

/-- The simultaneous value/marked-context synthesis, on an arbitrary starting
gate array. The two coefficients share work and a real DAG, and the unmarked
value is ready three ticks sooner. Brent (1973), Theorem 2.1. -/
theorem simultaneous (K : Type*) [CommRing K] (n : ℕ) :
    (∀ (e : Expr) (f : Poly K), Expression K e n f →
      HasValue K f (2 * (n - 1)) (budget n - 3)) ∧
    (∀ (a b : Poly K), AffineContext K n a b →
      HasAffine K a b (2 * (n - 2)) (budget n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 7
    · have hd := budget_small hsmall
      constructor
      · intro e f tree k d
        obtain ⟨B⟩ := tree.direct _ d
        exact ⟨B.relax (by omega) hd⟩
      · intro a b ctx k d
        obtain ⟨B⟩ := ctx.direct _ d
        exact ⟨B.relax le_rfl (by omega)⟩
    · have hn : 8 ≤ n := by omega
      constructor
      · intro e f tree
        obtain ⟨lo, hi⟩ := valueThreshold_valid hn
        obtain ⟨S⟩ := tree.valueCut (valueThreshold n) lo hi
        obtain ⟨hl, hr, ho⟩ := S.decreases hn
        exact S.realize hn ((ih _ hl).1 _ _ S.leftTree) ((ih _ hr).1 _ _ S.rightTree)
          ((ih _ ho).2 _ _ S.outer)
      · intro a b ctx
        obtain ⟨lo, hi⟩ := pathThreshold_valid hn
        obtain ⟨S⟩ := ctx.pathCut (pathThreshold n) lo hi
        obtain ⟨hr, hi', ho⟩ := S.decreases hn
        exact S.realize hn ((ih _ hr).1 _ _ S.sibling) ((ih _ ho).2 _ _ S.outer)
          ((ih _ hi').2 _ _ S.inner)

/-- Brent's finite-processor positive evaluation theorem, J. ACM 21 (1974),
§5 Theorem 2. An expression with `n` atom occurrences can be evaluated on
every `p > 0` unit-time processors in at most `4 log₂ n + 2(n−1)/p` ticks.
All gates are shared, counted, and scheduled; the circuit is fixed before `p`. -/
theorem finiteProcessorEvaluation (K : Type*) [CommRing K] : FiniteProcessorEvaluation K := by
  intro e n f tree
  obtain ⟨B⟩ := ((simultaneous K n).1 e f tree) 0 (.nil)
  let c : ArithmeticCircuit K ℕ := ⟨B.ext.size, B.ext.dag, B.port.wire.val⟩
  have hsize : c.size ≤ 2 * (n - 1) := by simpa [c] using B.ext.cost
  have hspan : horizon c.dag ≤ budget n - 3 := by simpa [c, horizon] using B.ext.span
  have htimes : ∀ i, starts c.dag i < budget n - 3 := fun i => (starts_lt_horizon _ i).trans_le hspan
  obtain ⟨d, heval, hops, hinputs, hout, hcount, level, hlevel, hfinish⟩ :=
    tree.restrict_circuit c B.port.eval (B.ext.permitted trivial) (B.ext.atoms trivial)
      B.port.wire.property (starts c.dag) (valid_starts _) _ htimes
  have hsize' : d.size ≤ 2 * (n - 1) := hcount.le.trans hsize
  refine ⟨d, heval, hops, hinputs, hout, hsize', ?_⟩
  exact finite_of_shared_layers d hsize' level (budget n - 3) hlevel hfinish
    (value_deadline_real tree.leaves_pos)

/-- Operational form on supplied values: the same restricted circuit whose every
gate is scheduled computes the value returned by Lean's standard ring-expression
evaluator on every supplied context. The program cannot demand an input name
which is absent syntactically from this expression. -/
theorem evaluate_supplied {K : Type*} [CommRing K] {e : Expr} {n : ℕ} {f : Poly K}
    (tree : Expression K e n f) :
    ∃ c : ArithmeticCircuit K (Atom e),
      MvPolynomial.rename Subtype.val c.eval = f ∧
      (∀ ctx : Lean.Grind.CommRing.Context K,
        MvPolynomial.eval (fun i : Atom e => ctx.get i.val) c.eval = e.denote ctx) ∧
      c.dag.AddMulOnly ∧ atomicGates c.dag ∧ atomOrGate c.output ∧
      c.size ≤ 2 * (n - 1) ∧
      ∀ p : ℕ, 0 < p → ∃ t : ℕ, Nonempty (c.dag.ProcessorSchedule p t) ∧
        (t : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
  obtain ⟨c, hc, hrest⟩ := finiteProcessorEvaluation K e n f tree
  refine ⟨c, hc, ?_, hrest⟩
  intro ctx
  calc
    MvPolynomial.eval (fun i : Atom e => ctx.get i.val) c.eval =
        MvPolynomial.eval (fun i : ℕ => ctx.get i) (MvPolynomial.rename Subtype.val c.eval) :=
      (MvPolynomial.eval_rename Subtype.val (fun i : ℕ => ctx.get i) c.eval).symm
    _ = e.denote ctx := hc ▸ tree.eval_denote ctx

end TruthMines.Core.Complexity.DivisionFree.Brent
