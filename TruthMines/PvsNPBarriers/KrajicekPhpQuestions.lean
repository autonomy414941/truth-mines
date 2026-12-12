import TruthMines.Frontier
import TruthMines.PvsNPBarriers.KrajicekPhpSearchTrees

/-!
# Named Questions and Frontier for Bounded-Support Equation (3) Lower Bounds on Krajíček's `¬PHP_n` Search Trees

Registers the settled all-prime bounded-support zero-evaluation-path lower-bound theorem
`KrajicekPhpDegree2BoundedSupportEquation3LowerBound` (`arXiv:2609.35927`, §§4–6) directly on
`Lemma4.PhpSearchTree` and `Lemma4.krajicekChiEvent` from
`TruthMines.PvsNPBarriers.KrajicekLemma4Obstructions`:

- Combines `card_restrictions_nonzeroVar_mul` with the division-free three-hole degree-two design
  non-refutability theorem `Lemma4.one_not_mem_restrictedPhpPcSubspace_degree2`
  (`KrajicekLemma4Obstructions.lean`) to prove the zero-evaluation-path counting bound
  `card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
    card Res(n, 2) * (20 + |U| * (n + 16))`
  and its half-mass inverse-polynomial Equation (3) corollary
  `Pr_{ρ, P}[χ(P, ρ) = 1] ≥ (1 / 2) * |Fq|^{-e'}` across all adaptive `(2, e')`-search trees
  `T : Lemma4.PhpSearchTree Fq n e'` whose zero-evaluation path touches variables in `U` with
  `2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`.
- Applies directly to `Lemma4.readOnceColumnTree` whenever `2 * (20 + e' * (n + 16)) ≤ (n + 1) * n`,
  pairing with `Lemma4.readOnceColumnTree_krajicekEquation3_uniform_upper_bound`
  (`KrajicekLemma4Obstructions.lean`) to establish the two-sided Equation (3) sandwich
  `(1 / 2) * |Fq|^{-e'} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e'}` across all leaf labelings `lab`
  at `d = 2`, together with pointwise surviving-error-path existence via
  `Lemma4.explicitDegree2PhpDesign`.
-/

set_option autoImplicit false

namespace TruthMines.PvsNPBarriers

open TruthMines.PvsNPBarriers.Lemma4

/-- **All-Prime Bounded-Support Zero-Evaluation-Path Equation (3) Lower Bound and Direct
`Lemma4.readOnceColumnTree` Instantiation (`arXiv:2609.35927`, §§4–6)**:
stated directly on `Lemma4.PhpSearchTree` and `Lemma4.krajicekChiEvent` from
`TruthMines.PvsNPBarriers.KrajicekLemma4Obstructions`, over every finite field `Fq` and `4 ≤ n`:
(i) every adaptive `(2, e')`-tree `T : Lemma4.PhpSearchTree Fq n e'` whose zero-evaluation path
touches variables in `U ⊆ [n + 1] × [n]` satisfies the zero-evaluation-path counting bound
`card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
  card Res(n, 2) * (20 + |U| * (n + 16))`
and, whenever `2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`, the inverse-polynomial Equation (3) lower
bound `card (Res(n, 2) × Fq^{e'}) ≤ 2 * |Fq|^{e'} * card {(ρ, P) // χ(P, ρ) = 1}`;
(ii) specialized directly to `Lemma4.readOnceColumnTree Fq he j₀ lab` (`e' ≤ n + 1`,
`2 * (20 + e' * (n + 16)) ≤ (n + 1) * n`), every leaf labeling `lab` satisfies the two-sided
sandwich `(1 / 2) * |Fq|^{-e'} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e'}`, and for constant leaf
label `p₀` every restriction `ρ` avoiding `p₀ ∈ D^ρ × R^ρ` admits a surviving path `P` with
`χ(P, ρ) = 1`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "pigeonhole principle" "PHP" "zero-evaluation path" "Equation (3) lower bound" "arXiv:2609.35927"]
def KrajicekPhpDegree2BoundedSupportEquation3LowerBound : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (T : Lemma4.PhpSearchTree Fq n e) (U : Finset (Lemma4.PhpVar n)),
      (∀ t : Fin e, (Lemma4.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U) →
      ∀ [DecidablePred (fun x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) =>
        Lemma4.krajicekChiEvent 2 T x.1 x.2)],
        Fintype.card (Lemma4.PhpRestriction n 4) * ((n + 1) * n) ≤
          Fintype.card { x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) //
              Lemma4.krajicekChiEvent 2 T x.1 x.2 } * ((n + 1) * n) +
            Fintype.card (Lemma4.PhpRestriction n 4) * (20 + U.card * (n + 16))) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (T : Lemma4.PhpSearchTree Fq n e) (U : Finset (Lemma4.PhpVar n)),
      (∀ t : Fin e, (Lemma4.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U) →
      2 * (20 + U.card * (n + 16)) ≤ (n + 1) * n →
      ∀ [DecidablePred (fun x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) =>
        Lemma4.krajicekChiEvent 2 T x.1 x.2)],
        Fintype.card (Lemma4.PhpRestriction n 4 × (Fin e → Fq)) ≤
          2 * (Fintype.card Fq) ^ e *
            Fintype.card { x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) //
              Lemma4.krajicekChiEvent 2 T x.1 x.2 }) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ), 4 ≤ n →
    ∀ (he : e ≤ n + 1), 2 * (20 + e * (n + 16)) ≤ (n + 1) * n →
      ∀ (j₀ : Fin n) (lab : (Fin e → Fq) → Lemma4.PhpVar n)
        [DecidablePred (fun x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) =>
          Lemma4.krajicekChiEvent 2 (Lemma4.readOnceColumnTree Fq he j₀ lab) x.1 x.2)],
        Fintype.card (Lemma4.PhpRestriction n 4 × (Fin e → Fq)) ≤
            2 * (Fintype.card Fq) ^ e *
              Fintype.card { x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) //
                Lemma4.krajicekChiEvent 2 (Lemma4.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ∧
          Fintype.card { x : Lemma4.PhpRestriction n 4 × (Fin e → Fq) //
              Lemma4.krajicekChiEvent 2 (Lemma4.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ≤
            Fintype.card (Lemma4.PhpRestriction n 4) * (Fintype.card Fq) ^ 5) ∧
  (∀ (Fq : Type) [Field Fq] (n e : ℕ), 4 ≤ n →
    ∀ (he : e ≤ n + 1) (j₀ : Fin n) (p₀ : Lemma4.PhpVar n)
      (ρ : Lemma4.PhpRestriction n 4),
      ¬ (p₀.1 ∈ Lemma4.livePigeons ρ ∧ p₀.2 ∈ Lemma4.liveHoles ρ) →
      ∃ P : Fin e → Fq,
        Lemma4.krajicekChiEvent 2 (Lemma4.readOnceColumnTree Fq he j₀ (fun _ => p₀)) ρ P)

/-- Unconditional formal proof of `KrajicekPhpDegree2BoundedSupportEquation3LowerBound`. -/
theorem krajicekPhpDegree2BoundedSupportEquation3LowerBound_proved :
    KrajicekPhpDegree2BoundedSupportEquation3LowerBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Fq _ _ n e hn T U hVars _
    exact krajicekEquation3_sparsePath_lower_bound hn T U hVars
  · intro Fq _ _ n e hn T U hVars hSmall _
    exact krajicekEquation3_inversePoly_lower_bound hn T U hVars hSmall
  · intro Fq _ _ n e hn he hSmall j₀ lab _
    exact readOnceColumnTree_krajicekEquation3_twoSided_degree2 hn he hSmall j₀ lab
  · intro Fq _ n e hn he j₀ p₀ ρ hLbl
    exact readOnceColumnTree_exists_survivingErrorPath_degree2 (by omega) (by omega) he j₀ p₀ ρ hLbl

end TruthMines.PvsNPBarriers
