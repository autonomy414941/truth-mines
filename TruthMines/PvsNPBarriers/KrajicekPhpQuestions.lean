import TruthMines.Frontier
import TruthMines.PvsNPBarriers.KrajicekPhpSearchTrees

/-!
# Named Questions and Frontier for Bounded-Support Equation (3) Lower Bounds on Krajíček's `¬PHP_n` Search Trees

Registers the settled all-prime bounded-support zero-evaluation-path lower-bound theorem
`KrajicekPhpDegreeTwoBoundedSupportEquationThreeLowerBound` (`arXiv:2609.35927`, §§4–6) directly on
`LemmaFour.PhpSearchTree` and `LemmaFour.krajicekChiEvent` from
`TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`:

- Combines `card_restrictions_nonzeroVar_mul` with the division-free three-hole degree-two design
  non-refutability theorem `LemmaFour.one_not_mem_restrictedPhpPcSubspace_degreeTwo`
  (`KrajicekLemmaFourObstructions.lean`) to prove the zero-evaluation-path counting bound
  `card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
    card Res(n, 2) * (20 + |U| * (n + 16))`
  and its half-mass inverse-polynomial Equation (3) corollary
  `Pr_{ρ, P}[χ(P, ρ) = 1] ≥ (1 / 2) * |Fq|^{-e'}` across all adaptive `(2, e')`-search trees
  `T : LemmaFour.PhpSearchTree Fq n e'` whose zero-evaluation path touches variables in `U` with
  `2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`.
- Applies directly to `LemmaFour.readOnceColumnTree` whenever `2 * (20 + e' * (n + 16)) ≤ (n + 1) * n`,
  pairing with `LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound`
  (`KrajicekLemmaFourObstructions.lean`) to establish the two-sided Equation (3) sandwich
  `(1 / 2) * |Fq|^{-e'} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e'}` across all leaf labelings `lab`
  at `d = 2`, together with pointwise surviving-error-path existence via
  `LemmaFour.explicitDegreeTwoPhpDesign`.
-/

set_option autoImplicit false

namespace TruthMines.PvsNPBarriers

open TruthMines.PvsNPBarriers.LemmaFour

/-- **All-Prime Bounded-Support Zero-Evaluation-Path Equation (3) Lower Bound and Direct
`LemmaFour.readOnceColumnTree` Instantiation (`arXiv:2609.35927`, §§4–6)**:
stated directly on `LemmaFour.PhpSearchTree` and `LemmaFour.krajicekChiEvent` from
`TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`, over every finite field `Fq` and `4 ≤ n`:
(i) every adaptive `(2, e')`-tree `T : LemmaFour.PhpSearchTree Fq n e'` whose zero-evaluation path
touches variables in `U ⊆ [n + 1] × [n]` satisfies the zero-evaluation-path counting bound
`card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
  card Res(n, 2) * (20 + |U| * (n + 16))`
and, whenever `2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`, the inverse-polynomial Equation (3) lower
bound `card (Res(n, 2) × Fq^{e'}) ≤ 2 * |Fq|^{e'} * card {(ρ, P) // χ(P, ρ) = 1}`;
(ii) specialized directly to `LemmaFour.readOnceColumnTree Fq he j₀ lab` (`e' ≤ n + 1`,
`2 * (20 + e' * (n + 16)) ≤ (n + 1) * n`), every leaf labeling `lab` satisfies the two-sided
sandwich `(1 / 2) * |Fq|^{-e'} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e'}`, and for constant leaf
label `p₀` every restriction `ρ` avoiding `p₀ ∈ D^ρ × R^ρ` admits a surviving path `P` with
`χ(P, ρ) = 1`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "pigeonhole principle" "PHP" "zero-evaluation path" "Equation (3) lower bound" "arXiv:2609.35927"]
def KrajicekPhpDegreeTwoBoundedSupportEquationThreeLowerBound : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (T : LemmaFour.PhpSearchTree Fq n e) (U : Finset (LemmaFour.PhpVar n)),
      (∀ t : Fin e, (LemmaFour.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U) →
      ∀ [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
        LemmaFour.krajicekChiEvent 2 T x.1 x.2)],
        Fintype.card (LemmaFour.PhpRestriction n 4) * ((n + 1) * n) ≤
          Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
              LemmaFour.krajicekChiEvent 2 T x.1 x.2 } * ((n + 1) * n) +
            Fintype.card (LemmaFour.PhpRestriction n 4) * (20 + U.card * (n + 16))) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (T : LemmaFour.PhpSearchTree Fq n e) (U : Finset (LemmaFour.PhpVar n)),
      (∀ t : Fin e, (LemmaFour.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U) →
      2 * (20 + U.card * (n + 16)) ≤ (n + 1) * n →
      ∀ [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
        LemmaFour.krajicekChiEvent 2 T x.1 x.2)],
        Fintype.card (LemmaFour.PhpRestriction n 4 × (Fin e → Fq)) ≤
          2 * (Fintype.card Fq) ^ e *
            Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
              LemmaFour.krajicekChiEvent 2 T x.1 x.2 }) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (he : e ≤ n + 1), 2 * (20 + e * (n + 16)) ≤ (n + 1) * n →
      ∀ (j₀ : Fin n) (lab : (Fin e → Fq) → LemmaFour.PhpVar n)
        [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
          LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2)],
        Fintype.card (LemmaFour.PhpRestriction n 4 × (Fin e → Fq)) ≤
            2 * (Fintype.card Fq) ^ e *
              Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
                LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ∧
          Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
              LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ≤
            Fintype.card (LemmaFour.PhpRestriction n 4) * (Fintype.card Fq) ^ 5) ∧
  (∀ (Fq : Type) [Field Fq] (n e : ℕ), 4 ≤ n →
    ∀ (he : e ≤ n + 1) (j₀ : Fin n) (p₀ : LemmaFour.PhpVar n)
      (ρ : LemmaFour.PhpRestriction n 4),
      ¬ (p₀.1 ∈ LemmaFour.livePigeons ρ ∧ p₀.2 ∈ LemmaFour.liveHoles ρ) →
      ∃ P : Fin e → Fq,
        LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ (fun _ => p₀)) ρ P)

/-- Unconditional formal proof of `KrajicekPhpDegreeTwoBoundedSupportEquationThreeLowerBound`. -/
theorem krajicekPhpDegreeTwoBoundedSupportEquationThreeLowerBound_proved :
    KrajicekPhpDegreeTwoBoundedSupportEquationThreeLowerBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Fq _ _ n e hn T U hVars _
    exact krajicekEquationThree_sparsePath_lower_bound hn T U hVars
  · intro Fq _ _ n e hn T U hVars hSmall _
    exact krajicekEquationThree_inversePoly_lower_bound hn T U hVars hSmall
  · intro Fq _ _ n e hn he hSmall j₀ lab _
    exact readOnceColumnTree_krajicekEquationThree_twoSided_degreeTwo hn he hSmall j₀ lab
  · intro Fq _ n e hn he j₀ p₀ ρ hLbl
    exact readOnceColumnTree_exists_survivingErrorPath_degreeTwo (by omega) (by omega) he j₀ p₀ ρ hLbl

end TruthMines.PvsNPBarriers
