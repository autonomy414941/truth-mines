import TruthMines.Frontier
import TruthMines.LaurentLocalPerturbations.Main

/-!
# Named Questions and Frontier for Locally Perturbed Laurent Operators

This module registers for `#frontier` our Lean 4 formalization of the counterexample in
`experiments/laurent-local-perturbations/README.md`:

* `BEL74FirstEqualityCounterexample` (**proved**): for `a(z) = z + z⁻¹ / 4` and the defect
  `isolatingDefect`, the component `G` of `ℂ \ a(𝕋)` containing `0` lies in `σ(a(S) + K)`,
  `σ(T_n(a)) → [-1, 1]`, and the boundary-adjoined spectra `B_G(E_n)` and `B_G(σ(T_n(a)))` have
  the distinct Hausdorff limits `[-1, 1] ∪ {9 / 8} ∪ ∂G` and `[-1, 1] ∪ ∂G`. This refutes the first
  equality of Conjecture 7.4 of Böttcher, Embree and Lindner.
-/

set_option autoImplicit false

namespace TruthMines.LaurentLocalPerturbations

/-! ## Settled questions -/

/-- **Counterexample to the First Equality of BEL Conjecture 7.4**: for `a(z) = z + z⁻¹ / 4` and
the defect `K = isolatingDefect` on the sites `0, 1, 2`, the component `G` of `ℂ \ a(𝕋)` containing
`0` is contained in the spectrum of the bilateral operator `a(S) + K` on `ℓ²(ℤ)`, the Toeplitz
sections converge to `Λ(a) = [-1, 1]`, the boundary-adjoined spectra of the perturbed periodic
sections converge to `[-1, 1] ∪ {9 / 8} ∪ ∂G`, those of the Toeplitz sections converge to
`[-1, 1] ∪ ∂G`, and therefore `lim_n B_G(E_n) ≠ lim_n B_G(σ(T_n(a)))`. -/
@[open_question, search_keys "Böttcher-Embree-Lindner" "Laurent operator" "local perturbation" "periodic approximation" "Hausdorff limit" "Toeplitz limit set" "Klausen"]
def BEL74FirstEqualityCounterexample : Prop :=
  connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 ⊆
      spectrum ℂ (laurentOp ellipseSymbol + defectOp isolatingDefect) ∧
    HausdorffTendsto (fun n => spectrum ℂ (toeplitzSection ellipseSymbol n)) realSegment ∧
    HausdorffTendsto
      (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
        (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n)))
      ((realSegment ∪ {9 / 8}) ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
    HausdorffTendsto
      (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
        (spectrum ℂ (toeplitzSection ellipseSymbol n)))
      (realSegment ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
    ¬ ∃ L : Set ℂ,
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n))) L ∧
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (toeplitzSection ellipseSymbol n))) L

/-- Proof of `BEL74FirstEqualityCounterexample`. -/
theorem bel74FirstEqualityCounterexample_proved : BEL74FirstEqualityCounterexample :=
  bel74_firstEquality_counterexample

end TruthMines.LaurentLocalPerturbations
