module

public import TruthMines.Results.PvsNPBarriers.Statement.Gct
public import TruthMines.Results.PvsNPBarriers.Statement.Krajicek

set_option autoImplicit false

/-!
# Statements for Algebraic and Proof-Complexity P vs NP Barriers

Declares the six formally settled claims (`Claim.*`) spanning:
1. All-characteristic kernel-degree determinantal complexity bounds and `(2d - 1)` ABP sharpness,
2. GCT odd-skew border limit, general `(k + 7) × (k + 7)` padded representation, and orbit-closure
   invariant blindness,
3. Krajíček's Lemma 5.1 labeling-universal column separation,
4. Krajíček's Lemma 4.4 query retention and Equation (3) collapse on literal binary-search trees,
5. Single-query `U(S₁ - v₁)` depth-`(b + 1)` bisection compression and equivalence, and
6. All-prime bounded-support zero-evaluation-path Equation (3) lower bounds.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.PvsNPBarriers

/-- **All-Characteristic Kernel-Degree Determinantal Complexity Bound and `(2d - 1)` ABP Sharpness
(`arXiv:2611.03554v1`, §3)**:
over every integral domain `K` of arbitrary characteristic, every `m × m` polynomial matrix `M`
with entry degrees `≤ e` (`1 ≤ e`), `M.det = f` for a prime `d`-homogeneous polynomial `f` (`1 ≤ d`),
and free rank-one cokernel `HasFreeRankOneCokernel f M` satisfies `2 * d ≤ (m + 1) * e`; moreover,
for every `d = k + 2 ≥ 2` and every commutative ring `S`, the `(2d - 1) × (2d - 1)` matrix
`twoPathAbpMatrix x y` has determinant `∏ x_i + ∏ y_i` and free rank-one cokernel. -/
def Claim.allCharacteristicKernelDegreeDeterminantalGapAndSharpness : Prop :=
  (∀ (K σ ι : Type) [CommRing K] [IsDomain K] [Fintype ι] [DecidableEq ι]
    (d e : ℕ), 1 ≤ d →
    ∀ (f : MvPolynomial σ K), f.IsHomogeneous d → Prime f →
    ∀ (M : Matrix ι ι (MvPolynomial σ K)),
      (∀ i j : ι, (M i j).totalDegree ≤ e) →
      M.det = f →
      HasFreeRankOneCokernel f M →
      2 * d ≤ (Fintype.card ι + 1) * e) ∧
  (∀ (S : Type) [CommRing S] (k : ℕ) (x y : Fin (k + 2) → S),
    Fintype.card (TwoPathIndex k) = 2 * (k + 2) - 1 ∧
    (twoPathAbpMatrix x y).det = twoPathPolynomial x y ∧
    HasFreeRankOneCokernel (twoPathPolynomial x y) (twoPathAbpMatrix x y))

/-- **GCT Odd-Skew Border Limit, General `(k + 7) × (k + 7)` Padded Representation, and
Orbit-Closure Invariant Blindness (`arXiv:2611.03554v1`, §§2, 6.2; `arXiv:1604.06431`)**. -/
def Claim.gctOddSkewBorderLimitAndOrbitClosureInvariantBlindness : Prop :=
  (∀ (R : Type) [CommRing R] (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R),
    S.IsSymm → ∀ t : R,
    (oddSkewMatrix x + t • S).det = t * oddSkewCubicForm x S + t ^ 3 * S.det) ∧
  (∀ (R : Type) [CommRing R] (k : ℕ) (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R),
    Fintype.card (PaddedOddSkewIndex k) = k + 7 ∧
    (paddedOddSkewMatrix x S U V Z).det = paddedOddSkewForm x S U V Z) ∧
  (∀ (R σ : Type) [CommRing R] (δ : ℕ) (I : MvPolynomial (CubicMonomial σ) R),
    I.IsHomogeneous δ →
    ∀ (x : Fin 3 → MvPolynomial σ R), (∀ a : Fin 3, (x a).IsHomogeneous 1) →
    ∀ (S : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)), IsLinearFormMatrix S →
      (∀ M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R)),
        IsLinearFormMatrix M →
        MvPolynomial.aeval (cubicCoeffVec M.det) I = 0) →
      MvPolynomial.eval (cubicCoeffVec (oddSkewCubicForm x S)) I = 0) ∧
  ((universalOddSkewSymmMatrix ℤ).IsSymm ∧
   (universalOddSkewCubicForm ℤ).IsHomogeneous 3 ∧
   cubicCoeffVec (universalOddSkewCubicForm ℤ) ≠ 0)

/-- **Labeling-Universal Separation Between Krajíček's Lemma 5.1 Actual Error and Lemma 5.2
Uniform-Path Equation (3) (`arXiv:2609.35927`, §§5–6)**. -/
def Claim.krajicekLemma5_1LabelingUniversalColumnSeparation : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n d e : ℕ),
    2 ≤ n → 2 * d + 1 ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n)
      (lab : (Fin e → Fq) → Lemma4.PhpVar n),
      (∀ ρ : Lemma4.PhpRestriction n (2 * d), Nonempty (Lemma4.PhpFiniteDesign Fq d ρ)) →
      (((n - 2 * d : ℕ) : ℚ) / (n : ℚ)) *
          (1 - ((((2 * d + 1) * (2 * d) : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
        Lemma4.lemma5_1ExpectedError (m := 2 * d) d (Lemma4.readOnceColumnTree Fq he jZero lab)) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ),
    5 ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → Lemma4.PhpVar n),
      (((n - 4 : ℕ) : ℚ) / (n : ℚ)) * (1 - ((20 : ℚ) / ((n * (n - 1) : ℕ) : ℚ))) ≤
        Lemma4.lemma5_1ExpectedError (m := 4) 2 (Lemma4.readOnceColumnTree Fq he jZero lab)) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n d e : ℕ),
    2 * d ≤ n → ∀ (he : e ≤ n + 1) (jZero : Fin n) (lab : (Fin e → Fq) → Lemma4.PhpVar n)
      [DecidablePred (fun x : Lemma4.PhpRestriction n (2 * d) × (Fin e → Fq) =>
        Lemma4.krajicekChiEvent d (Lemma4.readOnceColumnTree Fq he jZero lab) x.1 x.2)],
      Fintype.card { x : Lemma4.PhpRestriction n (2 * d) × (Fin e → Fq) //
          Lemma4.krajicekChiEvent d (Lemma4.readOnceColumnTree Fq he jZero lab) x.1 x.2 } * n ≤
        Fintype.card (Lemma4.PhpRestriction n (2 * d)) *
          ((n - 2 * d) + (2 * d) * (Fintype.card Fq) ^ (2 * d + 1)))

/-- **Mandatory Query Retention (`n - 3 ≤ |Fq|^e`) and Equation (3) Collapse on Literal Krajíček
Lemma 4.4 Binary-Search Trees (`arXiv:2609.35927`, Lemmas 4.4–5.2, Theorem 6.1, and §6)**. -/
def Claim.krajicekLemma4QueryRetentionAndOmega1Obstruction : Prop :=
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n e : ℕ),
    4 ≤ n → ∀ (j₀ j₁ : Fin n), j₀ ≠ j₁ → ∀ (T' : Lemma4.PhpSearchTree Fq n e),
      Lemma4.SatisfiesKrajicekLemma4 (m := 4) 2 (Lemma4.phpHoleSum Fq j₀) (Lemma4.phpHoleSum Fq j₁) T' →
      n - 3 ≤ (Fintype.card Fq) ^ e) ∧
  (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n : ℕ) (j₀ j₁ : Fin n) (k : ℕ),
    (∀ (P : Fin (2 * k + 1) → Fq) (t : Fin (2 * k + 1)),
      (Lemma4.phpPathQueries (Lemma4.lemma4HoleSumTree Fq j₀ j₁ k) P t).totalDegree ≤ 2) ∧
    (∀ (m d : ℕ), n + 1 ≤ 2 ^ k →
      Lemma4.SatisfiesKrajicekLemma4 (m := m) d (Lemma4.phpHoleSum Fq j₀) (Lemma4.phpHoleSum Fq j₁)
        (Lemma4.lemma4HoleSumTree Fq j₀ j₁ k)) ∧
    (4 ≤ n →
      ((n - 4 : ℕ) : ℚ) / (n : ℚ) ≤
        Lemma4.lemma5_1ExpectedError (m := 4) 2 (Lemma4.lemma4HoleSumTree Fq j₀ j₁ k)) ∧
    (∀ (d : ℕ)
      [DecidablePred (fun x : Lemma4.PhpRestriction n (2 * d) × (Fin (2 * k + 1) → Fq) =>
        Lemma4.krajicekChiEvent d (Lemma4.lemma4HoleSumTree Fq j₀ j₁ k) x.1 x.2)],
      Fintype.card { x : Lemma4.PhpRestriction n (2 * d) × (Fin (2 * k + 1) → Fq) //
          Lemma4.krajicekChiEvent d (Lemma4.lemma4HoleSumTree Fq j₀ j₁ k) x.1 x.2 } * n ≤
        Fintype.card (Lemma4.PhpRestriction n (2 * d)) *
          (n + 4 * d * (Fintype.card Fq) ^ (2 * k + 1))))

/-- **Single-Query `U(S₁ - v₁)` Depth-`(b + 1)` Bisection Compression, Exact Leaf Equivalence, and
Compressed-Depth Equation (3) Decay (`arXiv:2609.35927`, Lemma 4.4, Lemma 5.2, and §6)**. -/
def Claim.krajicekCompressedLemma4BisectionEquivalenceAndOptimalDepthCollapse : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (n : ℕ) (j₀ j₁ : Fin n) (b : ℕ),
    (∀ (P : Fin (b + 1) → Fq) (t : Fin (b + 1)),
      (Lemma4.phpPathQueries (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b) P t).totalDegree ≤ 2) ∧
    (∀ (m : ℕ) (ρ : Lemma4.PhpRestriction n m) (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq),
      Lemma4.evalPhpSearchTree ρ L (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b) =
        Lemma4.evalPhpSearchTree ρ L (Lemma4.lemma4HoleSumTree Fq j₀ j₁ b)) ∧
    (∀ (m d : ℕ), n + 1 ≤ 2 ^ b →
      Lemma4.SatisfiesKrajicekLemma4 (m := m) d (Lemma4.phpHoleSum Fq j₀) (Lemma4.phpHoleSum Fq j₁)
        (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b)) ∧
    (∀ (m d : ℕ),
      Lemma4.lemma5_1ExpectedError (m := m) d (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b) =
        Lemma4.lemma5_1ExpectedError (m := m) d (Lemma4.lemma4HoleSumTree Fq j₀ j₁ b)) ∧
    (∀ (d : ℕ), 1 ≤ n → 2 * d ≤ n →
      ∀ [DecidablePred (fun x : Lemma4.PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) =>
        Lemma4.krajicekChiEvent d (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b) x.1 x.2)],
      (Fintype.card { x : Lemma4.PhpRestriction n (2 * d) × (Fin (b + 1) → Fq) //
          Lemma4.krajicekChiEvent d (Lemma4.compressedLemma4HoleSumTree Fq j₀ j₁ b) x.1 x.2 } : ℚ) /
        ((Fintype.card (Lemma4.PhpRestriction n (2 * d)) : ℚ) *
          ((Fintype.card Fq : ℚ) ^ (b + 1))) ≤
      (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ (b + 1)) +
        ((4 * d : ℕ) : ℚ) / (n : ℚ))

/-- **All-Prime Bounded-Support Zero-Evaluation-Path Equation (3) Lower Bound and Direct
`Lemma4.readOnceColumnTree` Instantiation (`arXiv:2609.35927`, §§4–6)**. -/
def Claim.krajicekPhpDegree2BoundedSupportEquation3LowerBound : Prop :=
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

end TruthMines.Results.PvsNPBarriers
