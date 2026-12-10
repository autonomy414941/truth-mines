import TruthMines.Frontier
import TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions

/-!
# Named Questions and Frontier for Krajíček's Lemma 4.4 Query Retention and Lemma 5.1 Error

Registers two settled all-prime theorems (`arXiv:2609.35927`, §§4–6) in
`TruthMines.PvsNPBarriers.LemmaFour`:

1. `KrajicekLemmaFiveOneLabelingUniversalColumnSeparation`: directly in Krajíček's Lemma 5.1
   design-sampling model `E_ρ[Err(ρ)]` over `PhpFiniteDesign Fq d ρ`, proves across **every** leaf
   labeling `lab : (Fin e → Fq) → PhpVar n` of `readOnceColumnTree` that actual pseudo-solution
   error is at least `((n - 2d) / n) * (1 - (2d + 1)(2d) / (n(n - 1)))` (unconditionally at
   `d = 2, n ≥ 5` without assuming Razborov's theorem externally), while the uniform-path
   Equation (3) count is at most `card Res(n, d) * ((n - 2d) + 2d * |Fq|^{2d + 1}) / n`.
2. `KrajicekLemmaFourQueryRetentionAndOmegaOneObstruction`: proves via the all-characteristic
   four-hole `selectiveDegreeTwoPhpDesign` that **every** search tree `T'` satisfying Krajíček's
   Lemma 4.4 specification for `(phpHoleSum Fq j₀, phpHoleSum Fq j₁)` (`j₀ ≠ j₁, n ≥ 4`) must
   satisfy `n - 3 ≤ |Fq|^e` (cannot delete its `Ω(log n)` queries), and proves that the literal
   unpadded `(2, 2k + 1)` Lemma 4.4 binary-search tree `lemmaFourHoleSumTree` simultaneously
   queries only degree-`≤ 2` polynomials, satisfies Lemma 4.4 (`n + 1 ≤ 2^k`), achieves actual
   Lemma 5.1 error `≥ (n - 4) / n` at `d = 2`, and satisfies
   `card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card Res(n, d) * (n + 4d * |Fq|^{2k + 1})`—refuting
   Krajíček's §6 `Ω(1)` conjecture on an actual unpadded, unprunable Lemma 4.4 reduction tree.
-/

set_option autoImplicit false

namespace TruthMines.PvsNPBarriers.LemmaFour

/-- **Labeling-Universal Separation Between Krajíček's Lemma 5.1 Actual Error and Lemma 5.2
Uniform-Path Equation (3) (`arXiv:2609.35927`, §§5–6)**:
across **every** finite field `Fq` and **every** leaf labeling `lab` of `readOnceColumnTree`,
(i) Krajíček's Lemma 5.1 expected error satisfies
`((n - 2d) / n) * (1 - (2d + 1)(2d) / (n(n - 1))) ≤ E_ρ[Err(ρ)]` whenever `2d + 1 ≤ n` and
`Des(n, d)^ρ` is nonempty (discharged unconditionally at `d = 2, n ≥ 5`), whereas (ii) the
uniform-path Equation (3) count satisfies
`card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card Res(n, d) * ((n - 2d) + 2d * |Fq|^{2d + 1})`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "Lemma 5.1" "read-once column tree" "labeling-universal error" "arXiv:2609.35927"]
def KrajicekLemmaFiveOneLabelingUniversalColumnSeparation : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n d e : ℕ),
    2 ≤ n → 2 * d + 1 ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n)
      (lab : (Fin e → Fq) → PhpVar n),
      (∀ ρ : PhpRestriction n (2 * d), Nonempty (PhpFiniteDesign Fq d ρ)) →
      (((n - 2 * d : ℕ) : ℚ) / (n : ℚ)) *
          (1 - ((((2 * d + 1) * (2 * d) : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
        lemmaFiveOneExpectedError (m := 2 * d) d (readOnceColumnTree Fq he jZero lab)) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ),
    5 ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n),
      (((n - 4 : ℕ) : ℚ) / (n : ℚ)) * (1 - ((20 : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
        lemmaFiveOneExpectedError (m := 4) 2 (readOnceColumnTree Fq he jZero lab)) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n d e : ℕ),
    2 * d ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → PhpVar n)
      [DecidablePred (fun x : PhpRestriction n (2 * d) × (Fin e → Fq) =>
        krajicekChiEvent d (readOnceColumnTree Fq he jZero lab) x.1 x.2)],
      Fintype.card { x : PhpRestriction n (2 * d) × (Fin e → Fq) //
          krajicekChiEvent d (readOnceColumnTree Fq he jZero lab) x.1 x.2 } * n ≤
        Fintype.card (PhpRestriction n (2 * d)) *
          ((n - 2 * d) + (2 * d) * (Fintype.card Fq) ^ (2 * d + 1)))

/-- Unconditional formal proof of `KrajicekLemmaFiveOneLabelingUniversalColumnSeparation`. -/
theorem krajicekLemmaFiveOneLabelingUniversalColumnSeparation_proved :
    KrajicekLemmaFiveOneLabelingUniversalColumnSeparation :=
  ⟨fun _ _ _ _ d _ hn hmn he jZero lab hNe =>
     lemmaFiveOneExpectedError_readOnceColumnTree_ge hn hmn d he jZero lab hNe,
   fun _ _ _ _ _ hn he jZero lab =>
     lemmaFiveOneExpectedError_readOnceColumnTree_degreeTwo_ge hn he jZero lab,
   fun _ _ _ _ d _ hd he jZero lab _ =>
     readOnceColumnTree_krajicekEquationThree_refined_upper_bound hd d he jZero lab⟩

/-- **Mandatory Query Retention (`n - 3 ≤ |Fq|^e`) and Equation (3) Collapse on Literal Krajíček
Lemma 4.4 Binary-Search Trees (`arXiv:2609.35927`, Lemmas 4.4–5.2, Theorem 6.1, and §6)**:
over every finite field `Fq`, (i) every depth-`e` tree satisfying Lemma 4.4 for
`(phpHoleSum Fq j₀, phpHoleSum Fq j₁)` (`j₀ ≠ j₁, n ≥ 4`) over `Res(n, 2)` satisfies
`n - 3 ≤ |Fq|^e`; and (ii) the unpadded `(2, 2k + 1)` binary-search tree `lemmaFourHoleSumTree`
queries only degree-`≤ 2` polynomials, satisfies Lemma 4.4 whenever `n + 1 ≤ 2^k`, achieves
actual Lemma 5.1 error `≥ (n - 4) / n` at `d = 2`, and satisfies
`card {(ρ, P) // χ(P, ρ) = 1} * n ≤ card Res(n, d) * (n + 4d * |Fq|^{2k + 1})`. -/
@[open_question, search_keys "AC0[p]-Frege" "Krajicek" "Lemma 4.4" "binary search tree" "query retention" "arXiv:2609.35927"]
def KrajicekLemmaFourQueryRetentionAndOmegaOneObstruction : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ),
    4 ≤ n → ∀ (j₀ j₁ : Fin n), j₀ ≠ j₁ → ∀ (T' : PhpSearchTree Fq n e),
      SatisfiesKrajicekLemmaFour (m := 4) 2 (phpHoleSum Fq j₀) (phpHoleSum Fq j₁) T' →
      n - 3 ≤ (Fintype.card Fq) ^ e) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n : ℕ) (j₀ j₁ : Fin n) (k : ℕ),
    (∀ (P : Fin (2 * k + 1) → Fq) (t : Fin (2 * k + 1)),
      (phpPathQueries (lemmaFourHoleSumTree Fq j₀ j₁ k) P t).totalDegree ≤ 2) ∧
    (∀ (m d : ℕ), n + 1 ≤ 2 ^ k →
      SatisfiesKrajicekLemmaFour (m := m) d (phpHoleSum Fq j₀) (phpHoleSum Fq j₁)
        (lemmaFourHoleSumTree Fq j₀ j₁ k)) ∧
    (4 ≤ n →
      ((n - 4 : ℕ) : ℚ) / (n : ℚ) ≤
        lemmaFiveOneExpectedError (m := 4) 2 (lemmaFourHoleSumTree Fq j₀ j₁ k)) ∧
    (∀ (d : ℕ)
      [DecidablePred (fun x : PhpRestriction n (2 * d) × (Fin (2 * k + 1) → Fq) =>
        krajicekChiEvent d (lemmaFourHoleSumTree Fq j₀ j₁ k) x.1 x.2)],
      Fintype.card { x : PhpRestriction n (2 * d) × (Fin (2 * k + 1) → Fq) //
          krajicekChiEvent d (lemmaFourHoleSumTree Fq j₀ j₁ k) x.1 x.2 } * n ≤
        Fintype.card (PhpRestriction n (2 * d)) *
          (n + 4 * d * (Fintype.card Fq) ^ (2 * k + 1))))

/-- Unconditional formal proof of `KrajicekLemmaFourQueryRetentionAndOmegaOneObstruction`. -/
theorem krajicekLemmaFourQueryRetentionAndOmegaOneObstruction_proved :
    KrajicekLemmaFourQueryRetentionAndOmegaOneObstruction :=
  ⟨fun _ _ _ _ _ hn _ _ h₀₁ T' hLF =>
     lemmaFourTree_depth_unprunable_lower_bound hn h₀₁ T' hLF,
   fun Fq _ _ _ j₀ j₁ k =>
     ⟨lemmaFourHoleSumTree_queries_totalDegree_le_two j₀ j₁ k,
      fun _ d hk => lemmaFourHoleSumTree_satisfies_lemmaFour d j₀ j₁ hk,
      fun hn => lemmaFourHoleSumTree_lemmaFiveOneExpectedError_ge (by omega) hn 2 j₀ j₁ k
        (fun ρ => nonempty_phpFiniteDesign_degreeTwo (by omega) (by omega) ρ),
      fun d _ => by
        simpa [Nat.mul_assoc, show 2 * (2 * d) = 4 * d by omega] using
          (lemmaFourHoleSumTree_krajicekEquationThree_upper_bound
            (Fq := Fq) (m := 2 * d) d j₀ j₁ k)⟩⟩

end TruthMines.PvsNPBarriers.LemmaFour
