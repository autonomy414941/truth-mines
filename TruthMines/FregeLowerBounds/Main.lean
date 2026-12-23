module

public import TruthMines.FregeLowerBounds.HilbertSystem
public import TruthMines.FregeLowerBounds.MethodLimit
public import TruthMines.FregeLowerBounds.Simulation

/-!
# Frege lower bounds: the open problem and the verified baseline

Summary statements. Nothing in this package resolves the open problem
`SuperpolynomialFregeLowerBound`; the package records, machine-checked,

* the model (Cook–Reckhow Frege systems, `FregeSystem`, inhabited by `hilbert`),
* the reduction of the open problem over the basis `{→, ¬}` to the single statement
  `¬ hilbert.PolynomiallyBounded` (`forall_not_polynomiallyBounded_iff_hilbert`),
* the best known lower bound, `Ω(n)` lines and `Ω(n²)` symbols, for every Frege system over
  `{→, ¬}` (`quadratic_lower_bound_inBasis`), and
* the fact that the method behind it stops at the quadratic barrier (`essential_sum_le_sq`).
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

/-- Over the basis `{→, ¬}`, the open problem for all Frege systems is equivalent to the single
statement that the Hilbert calculus is not polynomially bounded. -/
theorem forall_not_polynomiallyBounded_iff_hilbert :
    (∀ F : FregeSystem inBasis, ¬ F.PolynomiallyBounded) ↔ ¬ hilbert.PolynomiallyBounded :=
  ⟨fun h => h hilbert, fun h _ hF => h (hF.transfer hilbert)⟩

/-- The open problem, as stated for all finite complete bases, contains the statement for the
Hilbert calculus. (The converse is Reckhow's theorem, which is not formalized here.) -/
theorem SuperpolynomialFregeLowerBound.not_polynomiallyBounded_hilbert
    (h : SuperpolynomialFregeLowerBound) : ¬ hilbert.PolynomiallyBounded :=
  h inBasis inBasis_finite inBasis_complete hilbert

/-- **The known baseline.** For every Frege system `F` over `{→, ¬}` and every `n` there is a
tautology of size `2n + 3` all of whose `F`-proofs have at least `(2n + 1) / c_F` lines and at
least `2n² / c_F` symbols, where `c_F` is the total symbol size of the rules of `F`. -/
theorem quadratic_lower_bound_inBasis (F : FregeSystem inBasis) (n : ℕ) :
    ∃ τ : PF, τ.Tautology ∧ τ.size = 2 * n + 3 ∧ ∀ π, F.Proves π τ →
      2 * n + 1 ≤ ruleWeight F.rules * π.length ∧ 2 * n ^ 2 ≤ ruleWeight F.rules * proofSize π := by
  have h := F.quadratic_lower_bound INOp.neg rfl (fun b => rfl) idTaut idTaut_tautology n
  refine ⟨_, h.1, ?_, h.2.2⟩
  rw [h.2.1]
  simp [idTaut, size_imp, Formula.size]
  omega

end TruthMines.FregeLowerBounds
