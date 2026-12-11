import TruthMines.Frontier
import TruthMines.HodgeWeilEightfoldBarriers.WeilDiscriminantReduction
import TruthMines.HodgeWeilEightfoldBarriers.SecantTensorAndSemiregularityBarriers
import TruthMines.HodgeWeilEightfoldBarriers.EvenDimCuspStabilizationBarrier
import TruthMines.HodgeWeilEightfoldBarriers.KugaSatakeK3RankBarriers
import TruthMines.HodgeWeilEightfoldBarriers.MumfordFourfoldSelfProduct

/-!
# Frontier Registrations for Hodge Conjecture Eightfold, Weil-Class, and Kuga–Satake Barriers

Registers four settled structural reduction and obstruction theorems at the December 2026
eightfold boundary of the rational Hodge conjecture (`hodge-conjecture`).
-/

set_option autoImplicit false

namespace TruthMines.HodgeWeilEightfoldBarriers

/-- **Split Weil Discriminant Rigidity, Inert-Prime Non-Split Sixfold Barrier, and
Schoen–Markman Dimensional-Shift Reduction**:
over `ℚ(√(-d))` (`d > 0`), every invertible `2n × 2n` Hermitian matrix congruent to an
`n`-isotropic block form lies in the single norm coset `(-1)^n · Nm_{K/ℚ}(Kˣ)`, inert primes at
which `-d` is a non-square mod `p` generate pairwise disjoint non-split sixfold discriminant
cosets `-p · Nm(Kˣ)` inaccessible from split sixfolds, `2 × 2` Hermitian isotropy holds iff
`-det(M) ∈ Nm(Kˣ)`, and pairing any `2n × 2n` Hermitian matrix `M₁` (`ratDet M₁ ≠ 0`) with
`schoenSurfaceTwist d n (ratDet M₁)` shifts `M₁ ⊕ M₂` into the exact split `(2n + 2)`-fold coset
`(-1)^(n+1) · Nm(Kˣ)` (reducing arbitrary-discriminant non-split Weil sixfolds to split Weil
eightfolds). -/
@[open_question, search_keys "Hodge conjecture" "abelian varieties of Weil type"
  "2509.23403" "2502.03415" "split Weil eightfolds" "Weil discriminant"]
def WeilDiscriminantNonSplitSixfoldBarrierAndEightfoldShift : Prop :=
  (∀ {d : ℚ}, 0 < d → ∀ (n : ℕ)
    {M P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ImagQuad d)},
    IsHermitianMat M → ratDet M ≠ 0 → P.det ≠ 0 →
    ∀ B C : Matrix (Fin n) (Fin n) (ImagQuad d),
    hermCongr P M = Matrix.fromBlocks 0 B (hermConj B) C →
    ImagQuad.SameNormCoset d (ratDet M) ((-1 : ℚ) ^ n)) ∧
  (∀ (d_nat p q : ℕ), 0 < d_nat → [Fact (Nat.Prime p)] → [Fact (Nat.Prime q)] → p ≠ q →
    ¬ IsSquare (-(d_nat : ZMod p)) →
    ¬ ImagQuad.SameNormCoset (d_nat : ℚ) (-(p : ℚ)) (-1) ∧
    ¬ ImagQuad.SameNormCoset (d_nat : ℚ) (-(p : ℚ)) (-(q : ℚ))) ∧
  (∀ {d : ℚ}, 0 < d → ∀ {M : Matrix (Fin 2) (Fin 2) (ImagQuad d)},
    IsHermitianMat M → ratDet M ≠ 0 →
    ((∃ v : Fin 2 → ImagQuad d, v ≠ 0 ∧ hermForm M v = 0) ↔
      ∃ z : ImagQuad d, z ≠ 0 ∧ ratDet M = -ImagQuad.norm z)) ∧
  (∀ {d : ℚ} {n : ℕ} {M₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) (ImagQuad d)},
    IsHermitianMat M₁ → ratDet M₁ ≠ 0 →
    ratDet (Matrix.fromBlocks M₁ 0 0 (schoenSurfaceTwist d n (ratDet M₁))) = (-1 : ℚ) ^ (n + 1))

theorem weilDiscriminantNonSplitSixfoldBarrierAndEightfoldShift_proved :
    WeilDiscriminantNonSplitSixfoldBarrierAndEightfoldShift :=
  ⟨fun hd n _ _ hM hdet hP B C hcongr =>
      split_hermitian_ratDet_sameNormCoset hd n hM hdet hP B C hcongr,
   fun d_nat p q _ _ _ hpq hnsq =>
      ⟨neg_inert_prime_not_in_split_sixfold_coset d_nat p hnsq,
       distinct_inert_primes_disjoint_sixfold_cosets d_nat p q hpq hnsq⟩,
   fun hd _ hM hdet => two_by_two_hermitian_isotropic_iff_neg_det_in_norm hd hM hdet,
   fun hM₁ hdet => (schoen_dimensional_shift_discriminant_cancellation hM₁ hdet).2.1⟩

/-- **Markman Secant-Tensor, `[K : F]` Künneth Tensor-Rank, and `7n² - 2n` Hochschild
Semiregularity Ceilings**:
polarized Hochschild semiregularity on a `2n`-dimensional abelian variety (`dim HH² = 8n² - 2n`)
caps `finrank Ext²(E, E) ≤ 7n² - 2n`, every nonzero `K`-Weil pairing over a degree-`e` extension
`K / F` requires at least `e = finrank_F K` exterior-product Künneth summands, and Markman's
CM-type overlap stratum `BB_k` has exact cardinality `Nat.choose f k * 2^f` (matching `dim HW = 2f`
at `k = 1` iff `f = 1`). -/
@[open_question, search_keys "Hodge conjecture" "secant sheaves" "2509.23403"
  "semiregularity" "Weil classes" "CM-type"]
def SecantTensorRankAndHochschildSemiregularityBarriers : Prop :=
  (∀ (f k : ℕ), (cmTypePairStratum f k).card = Nat.choose f k * 2 ^ f) ∧
  (∀ {f : ℕ}, 1 ≤ f → ((cmTypePairStratum f 1).card = 2 * f ↔ f = 1)) ∧
  (∀ {f : ℕ}, 2 ≤ f →
    2 * f + 4 ≤ (cmTypePairStratum f 1).card ∧ 4 ≤ (cmTypePairStratum f 2).card) ∧
  (∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    ∀ (τ : K →ₗ[ℚ] ℚ), τ ≠ 0 → ∀ (w₀ : K), w₀ ≠ 0 →
    ∀ (r : ℕ) (α β : Fin r → (K →ₗ[ℚ] ℚ)),
    (∀ x y : K, τ (w₀ * x * y) = ∑ a : Fin r, α a x * β a y) →
    Module.finrank ℚ K ≤ r)

theorem secantTensorRankAndHochschildSemiregularityBarriers_proved :
    SecantTensorRankAndHochschildSemiregularityBarriers :=
  ⟨card_cmTypePairStratum,
   fun hf => markman_bb1_eq_weil_dim_iff hf,
   fun hf => markman_higher_cm_secant_obstructions hf,
   fun _ _ _ _ τ hτ w₀ hw₀ r α β hfact =>
      k_weil_correspondence_tensor_rank_ge_finrank τ hτ w₀ hw₀ r α β hfact⟩

/-- **Even-Dimensional Whitney–Cusp Stabilization Sign Rigidity and Eightfold Double-Point
Cancellation Barrier**:
the canonical `(m + 1)`-dimensional Whitney–cusp double-point immersion has combined `2(m + 1)`
tangent-frame determinant `8 * (-2)^m * ε^(m + 1) * r^(m + 3)`, flipping sign under `ε ↦ -ε` when
`m = 2k` (`d` odd) but remaining strictly invariant under both `ε ↦ -ε` and source sheet reversal
when `m = 2k + 1` (`d` even); at `d = 8` (`m = 7`, split abelian eightfold Lagrangians in `ℝ^16`),
both forward and reverse traces have determinant `-1024 · ε^8 · r^10 < 0` and keep any negative
initial index `I₀ = -n_neg` strictly negative (`-n_neg - k_fwd - k_rev < 0`). -/
@[open_question, search_keys "Hodge conjecture" "split abelian eightfolds"
  "Eliashberg-Murphy" "Whitney double point" "stabilization trace"]
def EvenDimWhitneyCuspStabilizationEightfoldBarrier : Prop :=
  (∀ (m : ℕ) (ε r : ℝ),
    (whitneyCuspDoublePointFrame m ε r).det = 8 * (-2 : ℝ) ^ m * ε ^ (m + 1) * r ^ (m + 3)) ∧
  (∀ (k : ℕ) (ε r : ℝ),
    (whitneyCuspDoublePointFrame (2 * k) (-ε) r).det =
      -(whitneyCuspDoublePointFrame (2 * k) ε r).det) ∧
  (∀ (k : ℕ) (ε r : ℝ),
    (whitneyCuspDoublePointFrame (2 * k + 1) (-ε) r).det =
      (whitneyCuspDoublePointFrame (2 * k + 1) ε r).det ∧
    (whitneyCuspDoublePointFrame (2 * k + 1) ε r *
      cuspSourceReversalMatrix (2 * k + 1)).det =
      (whitneyCuspDoublePointFrame (2 * k + 1) ε r).det) ∧
  (∀ {ε r : ℝ}, ε ≠ 0 → r ≠ 0 → ∀ {n_neg : ℕ}, 0 < n_neg → ∀ (k_fwd k_rev : ℕ),
    stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) k_fwd k_rev < 0 ∧
    stabilizedDoublePointIndex 7 ε r (-(n_neg : ℤ)) 0 n_neg = -2 * (n_neg : ℤ))

theorem evenDimWhitneyCuspStabilizationEightfoldBarrier_proved :
    EvenDimWhitneyCuspStabilizationEightfoldBarrier :=
  ⟨det_whitneyCuspDoublePointFrame,
   whitneyCusp_det_neg_eps_of_even_transverse,
   fun k ε r =>
      ⟨whitneyCusp_det_neg_eps_of_odd_transverse k ε r,
       whitneyCusp_det_source_reversal_invariant_of_odd_transverse k ε r⟩,
   fun hε hr _ hn k_fwd k_rev =>
      let ⟨_, hlt, h2⟩ := even_dim_cusp_stabilizations_cannot_zero_negative_index hε hr hn k_fwd k_rev
      ⟨hlt, h2⟩⟩

/-- **Kuga–Satake K3 Signature Ceilings, Even-Clifford Sixfold Spinor Gap, and Non-Divisor,
Non-Weil Codimension-Two Hodge Classes on Mumford's Eightfold `X × X`**:
isometric embeddings of a projective K3 surface's transcendental space into `(p₂, 4)` or `(p₂, 6)`
quadratic spaces force `ρ(S) ≥ 16` and `ρ(S) ≥ 14`, no even-rank K3 even-Clifford spinor factor has
complex dimension `6` (`dim_ℂ B ≥ 1024` at `ρ(S) = 1`), and on Mumford's `𝔰𝔩₂^⊕3` fourfold
self-product `X × X` (`V ⊕ V`), `End(V ⊕ V) ≅ Mat₂(ℚ)` excludes all degree-`≥ 3` CM fields (hence
all degree-`4` Weil classes), `(∧⁴ V)^*{𝔰𝔩₂^⊕3} = ℚ · (ω ∧ ω)` excludes all proper quotient
pullbacks, yet `mumfordExceptionalA` and `mumfordExceptionalB` span a `2`-dimensional
`𝔰𝔩₂^⊕3`-invariant subspace of `(∧⁴(V ⊕ V))^*{𝔰𝔩₂^⊕3}` intersecting the complete `6`-dimensional
divisor-product subalgebra in `{0}`. -/
@[open_question, search_keys "Hodge conjecture" "Kuga-Satake" "2504.13607"
  "Mumford fourfold" "exceptional Hodge classes" "abelian eightfold"]
def KugaSatakeK3AndMumfordEightfoldExceptionalHodgeClasses : Prop :=
  (∀ {m t s : ℕ}, 2 ≤ m → 2 * t ^ 2 * s ^ 2 = 2 ^ (2 * m - 1) → t * s ^ 2 ≠ 6) ∧
  (∀ {m t s : ℕ}, 11 ≤ m → 2 * t ^ 2 * s ^ 2 = 2 ^ (2 * m - 1) → 1024 ≤ t * s ^ 2) ∧
  (∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K],
    3 ≤ Module.finrank ℚ K → IsEmpty (K →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) ∧
  (IsSl2EightInvAlt4 mumfordExceptionalA ∧
    IsSl2EightInvAlt4 mumfordExceptionalB ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range mumfordDivisorProducts)) = 6 ∧
    ∀ a b : ℚ,
      a • mumfordExceptionalA + b • mumfordExceptionalB ∈
        Submodule.span ℚ (Set.range mumfordDivisorProducts) ↔ a = 0 ∧ b = 0)

theorem kugaSatakeK3AndMumfordEightfoldExceptionalHodgeClasses_proved :
    KugaSatakeK3AndMumfordEightfoldExceptionalHodgeClasses :=
  ⟨fun hm hdim => sixfold_never_kuga_satake_simple_spinor_factor hm hdim,
   fun hm hdim => generic_k3_kuga_satake_spinor_dim_ge_1024 hm hdim,
   fun _ _ _ _ hdeg => no_degree_ge_three_field_in_mumford_eightfold_end hdeg,
   mumford_eightfold_exceptional_codim_two_disjoint_from_divisors⟩

end TruthMines.HodgeWeilEightfoldBarriers
