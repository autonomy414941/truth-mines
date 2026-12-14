module

public import TruthMines.StronglyPolynomialConvexOptimization.UniformSingleLorentzRAMCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated Basis Label-Conflict Exclusion and Single-Program Uniform RAM Specifications

Bridges two key structural and specification guarantees across the strongly polynomial convex
optimization and ordered-field linear programming development:

1. **Exact Calibrated Basis Complementarity Decomposition and Midpoint Label-Conflict Exclusion
   (`quadratic.tex` §6.2, `Lemma \ref{lem:mid}` + `\eqref{eq:rot}`)**:
   Constructs the symmetric quadratic form `basisGapMatrix B` and linear functional
   `basisGapLinear B` directly from any `(N + 1) × 2N` calibrated paired-slot row basis `B`, proves
   the exact identity
   `slotGap (rowComb B ξ) = ξ.1 ⬝ᵥ (basisGapMatrix B *ᵥ ξ.1) - ξ.2 * basisGapLinear B ξ`
   (`slotGap_rowComb_eq`), defines the slot-agnostic midpoint-closed base candidate set
   `InCalibratedBaseCandidate B δ H ε`, proves the uniform complementarity gap bound
   `slotGap (rowComb B ξ) ≤ H⁻¹` at `H = 2^{100 N^2}, ε = H^{-10}` for every entrywise-bounded basis
   `|B_{r, s}| ≤ 3` (`calibrated_basis_slotGap_le`), and applies `midpoint_excludes_conflicting_labels`
   to establish that no coordinate `i : Fin N` can simultaneously pass both the positive-slot
   (`y_{i+} ≥ 1/4`) and negative-slot (`y_{i-} ≥ 1/4`) calibrated label tests or their perspective
   convex QPs (`calibrated_basis_excludes_conflicting_labels`,
   `calibrated_perspectiveQP_excludes_conflicting_labels`).

2. **Deterministic Halting Trace Uniqueness and Single-Program Simultaneous Ordered-Field &
   Rational-Bit-Bound Specifications**:
   Proves deterministic uniqueness of halting `OrderedFieldRAM` traces (`trace_unique_of_halted`)
   and defines the strengthened single-program predicates
   `UniformSingleProgram{LPFeasibility, LPOptimization, MonotoneLCP, AffineVI, ConvexQP,
   SingleLorentzFeasibility}` in which **one single `Program` and step-bound pair `(c, e)`** is
   quantified once ahead of both the universal ordered-field `∀ (K : Type) ...` guarantee and the
   rational `ℚ` intermediate `scalarBound` bit-length guarantee, proving that all four bytecode
   compilers (`compileLPOptimization`, `compileAVIFromMonotoneLCP`, `compileConvexQP`, and
   `compileSingleLorentz`) preserve this single-program property.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM

/-! ## Section 1: Calibrated Basis Complementarity Decomposition and Label-Conflict Exclusion -/

section CalibratedBasisPricing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Homogeneous positive-slot submatrix `B_{0..N-1, +}` of an `(N + 1) × 2N` paired-slot basis. -/
def basisPosSubmatrix {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun r i => B r.castSucc (.inl i)

/-- Homogeneous negative-slot submatrix `B_{0..N-1, -}` of an `(N + 1) × 2N` paired-slot basis. -/
def basisNegSubmatrix {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun r i => B r.castSucc (.inr i)

/-- Inhomogeneous last-row positive-slot vector `B_{N, +}`. -/
def basisLastPos {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) : Fin N → K :=
  fun i => B (Fin.last N) (.inl i)

/-- Inhomogeneous last-row negative-slot vector `B_{N, -}`. -/
def basisLastNeg {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) : Fin N → K :=
  fun i => B (Fin.last N) (.inr i)

/-- Symmetric homogeneous complementarity matrix `A(B)` from `quadratic.tex` §6.2 satisfying
`Q(ξ B) = vᵀ A(B) v - λ g_B(ξ)`. -/
def basisGapMatrix {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
    Matrix (Fin N) (Fin N) K :=
  let M := basisPosSubmatrix B * (basisNegSubmatrix B).transpose
  ((1 : K) / 2) • (M + M.transpose)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `basisGapMatrix B` is symmetric for every basis `B`. -/
theorem basisGapMatrix_isSymm {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
    (basisGapMatrix B).IsSymm := by
  ext r s
  simp only [basisGapMatrix, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

/-- Linear functional `g_B(ξ)` gathering the `λ`-dependent complementarity cross and inhomogeneous
terms in `Q(ξ B) = vᵀ A(B) v - λ g_B(ξ)` (`quadratic.tex` §6.2). -/
def basisGapLinear {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
    ((Fin N → K) × K) →ₗ[K] K where
  toFun ξ :=
    - (((basisPosSubmatrix B).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg B +
        basisLastPos B ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ ξ.1)) -
      ξ.2 * (basisLastPos B ⬝ᵥ basisLastNeg B)
  map_add' ξ₁ ξ₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    ring
  map_smul' c ξ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, RingHom.id_apply]
    ring
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rowComb_inl_eq {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (ξ : (Fin N → K) × K) :
    (fun i : Fin N => rowComb B ξ (.inl i)) =
      (basisPosSubmatrix B).transpose *ᵥ ξ.1 + ξ.2 • basisLastPos B := by
  funext i
  simp only [rowComb, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisPosSubmatrix, Matrix.of_apply,
    basisLastPos, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rowComb_inr_eq {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (ξ : (Fin N → K) × K) :
    (fun i : Fin N => rowComb B ξ (.inr i)) =
      (basisNegSubmatrix B).transpose *ᵥ ξ.1 + ξ.2 • basisLastNeg B := by
  funext i
  simp only [rowComb, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisNegSubmatrix, Matrix.of_apply,
    basisLastNeg, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

private theorem quad_basisGapMatrix_eq {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) (v : Fin N → K) :
    v ⬝ᵥ (basisGapMatrix B *ᵥ v) =
      ((basisPosSubmatrix B).transpose *ᵥ v) ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ v) := by
  let M := basisPosSubmatrix B * (basisNegSubmatrix B).transpose
  have hpos : v ᵥ* basisPosSubmatrix B = (basisPosSubmatrix B).transpose *ᵥ v := by
    simpa using Matrix.vecMul_transpose (basisPosSubmatrix B).transpose v
  have hM : v ⬝ᵥ (M *ᵥ v) =
      ((basisPosSubmatrix B).transpose *ᵥ v) ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ v) := by
    dsimp [M]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hpos]
  have hMt : v ⬝ᵥ (M.transpose *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  change v ⬝ᵥ ((((1 : K) / 2) • (M + M.transpose)) *ᵥ v) = _
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
    hMt, hM]
  linarith

/-- **Exact Calibrated Basis Complementarity Decomposition (`quadratic.tex` §6.2)**:
For every `(N + 1) × 2N` paired-slot basis `B` and row-coefficient vector `ξ = (v, λ)`,
`Q(ξ B) = vᵀ (basisGapMatrix B) v - λ (basisGapLinear B ξ)`. -/
theorem slotGap_rowComb_eq {N : Nat} (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (ξ : (Fin N → K) × K) :
    slotGap (rowComb B ξ) =
      ξ.1 ⬝ᵥ (basisGapMatrix B *ᵥ ξ.1) - ξ.2 * basisGapLinear B ξ := by
  have hgap :
      slotGap (rowComb B ξ) =
        (fun i : Fin N => rowComb B ξ (.inl i)) ⬝ᵥ (fun i : Fin N => rowComb B ξ (.inr i)) := rfl
  rw [hgap, rowComb_inl_eq, rowComb_inr_eq, quad_basisGapMatrix_eq]
  simp only [basisGapLinear, LinearMap.coe_mk, AddHom.coe_mk, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Slot-agnostic base candidate set (`\eqref{eq:box}` + `\eqref{eq:rot}` of `quadratic.tex` §6.2,
prior to imposing a positive- or negative-slot `1/4` threshold):
`‖ξ‖_∞ ≤ H`, `-ε ≤ (ξ B)_s ≤ 2` for all slots `s`, and
`InShiftedRotatedCone (basisGapMatrix B + δ • 1) (basisGapLinear B) ε ξ`. -/
def InCalibratedBaseCandidate {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) (δ H ε : K)
    (ξ : (Fin N → K) × K) : Prop :=
  (∀ r : Fin N, -H ≤ ξ.1 r ∧ ξ.1 r ≤ H) ∧ ξ.2 ≤ H ∧
    (∀ s : Fin N ⊕ Fin N, -ε ≤ rowComb B ξ s ∧ rowComb B ξ s ≤ 2) ∧
    InShiftedRotatedCone
      (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K))
      (basisGapLinear B) ε ξ

omit [IsStrictOrderedRing K] in
/-- Compatibility with `InLabelTestCandidate`: adjoining the positive-slot threshold
`(ξ B)_{i+} ≥ 1/4` to `InCalibratedBaseCandidate B δ H ε` recovers `InLabelTestCandidate`. -/
theorem inLabelTestCandidate_iff_calibratedBase {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) (δ H ε : K) (i : Fin N)
    (ξ : (Fin N → K) × K) :
    InLabelTestCandidate B
      (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K))
      (basisGapLinear B) H ε i ξ ↔
    (InCalibratedBaseCandidate B δ H ε ξ ∧ (1 / 4 : K) ≤ rowComb B ξ (.inl i)) := by
  unfold InLabelTestCandidate InCalibratedBaseCandidate
  tauto

/-- Convexity (and hence midpoint closure) of `InCalibratedBaseCandidate B δ H ε` whenever
`basisGapMatrix B + δ • 1` is positive semidefinite and `0 ≤ ε`. -/
theorem inCalibratedBaseCandidate_convex_comb {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    {δ H ε : K} (hPSD : IsMonotoneMatrix (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)))
    (hε : 0 ≤ ε) {ξ₁ ξ₂ : (Fin N → K) × K}
    (h₁ : InCalibratedBaseCandidate B δ H ε ξ₁)
    (h₂ : InCalibratedBaseCandidate B δ H ε ξ₂)
    {t s : K} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    InCalibratedBaseCandidate B δ H ε (t • ξ₁ + s • ξ₂) := by
  have hSymm : (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)).IsSymm := by
    ext r c
    have hB := basisGapMatrix_isSymm B
    have hrc : (basisGapMatrix B).transpose r c = basisGapMatrix B r c := congrFun (congrFun hB r) c
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_apply]
    rw [hrc]
  rcases h₁ with ⟨hv₁, hlam₁, hbox₁, hcone₁⟩
  rcases h₂ with ⟨hv₂, hlam₂, hbox₂, hcone₂⟩
  refine ⟨fun r => ?_, ?_, fun sl => ?_,
    inShiftedRotatedCone_convex_comb hSymm hPSD (basisGapLinear B) hε hcone₁ hcone₂ ht hs hts⟩
  · obtain ⟨hl₁, hu₁⟩ := hv₁ r
    obtain ⟨hl₂, hu₂⟩ := hv₂ r
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hH0 : 0 ≤ H := hcone₁.1.trans hlam₁
    nlinarith
  · obtain ⟨hl₁, hu₁⟩ := hbox₁ sl
    obtain ⟨hl₂, hu₂⟩ := hbox₂ sl
    rw [map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
private theorem prod_bounds_of_symm_bounds {a b M₁ M₂ : K}
    (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (ha : -M₁ ≤ a ∧ a ≤ M₁) (hb : -M₂ ≤ b ∧ b ≤ M₂) :
    -(M₁ * M₂) ≤ a * b ∧ a * b ≤ M₁ * M₂ := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases le_or_gt 0 a with ha0 | haneg
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

private theorem nat_le_two_pow_cal : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow_cal n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega

private theorem basisGapLinear_le_of_entry_bound {N : Nat} (hN : 1 ≤ N)
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hB : ∀ (r : Fin (N + 1)) (sl : Fin N ⊕ Fin N), -3 ≤ B r sl ∧ B r sl ≤ 3)
    {H : K} (hH0 : 0 ≤ H) {ξ : (Fin N → K) × K}
    (hv : ∀ r : Fin N, -H ≤ ξ.1 r ∧ ξ.1 r ≤ H)
    (hlam0 : 0 ≤ ξ.2) (hlamH : ξ.2 ≤ H) :
    basisGapLinear B ξ ≤ 27 * (N : K) ^ 2 * H := by
  have hN_K : (1 : K) ≤ (N : K) := by exact_mod_cast hN
  have hN0 : (0 : K) ≤ (N : K) := by linarith
  have hpos_i (i : Fin N) :
      -(3 * (N : K) * H) ≤ ((basisPosSubmatrix B).transpose *ᵥ ξ.1) i ∧
        ((basisPosSubmatrix B).transpose *ᵥ ξ.1) i ≤ 3 * (N : K) * H := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisPosSubmatrix,
      Matrix.of_apply]
    have hterm (r : Fin N) :
        -(3 * H) ≤ B r.castSucc (.inl i) * ξ.1 r ∧ B r.castSucc (.inl i) * ξ.1 r ≤ 3 * H :=
      prod_bounds_of_symm_bounds (by norm_num) hH0 (hB r.castSucc (.inl i)) (hv r)
    constructor
    · have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
        (fun r => B r.castSucc (.inl i) * ξ.1 r) (-(3 * H)) (fun r _ => (hterm r).1)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    · have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
        (fun r => B r.castSucc (.inl i) * ξ.1 r) (3 * H) (fun r _ => (hterm r).2)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
  have hneg_i (i : Fin N) :
      -(3 * (N : K) * H) ≤ ((basisNegSubmatrix B).transpose *ᵥ ξ.1) i ∧
        ((basisNegSubmatrix B).transpose *ᵥ ξ.1) i ≤ 3 * (N : K) * H := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisNegSubmatrix,
      Matrix.of_apply]
    have hterm (r : Fin N) :
        -(3 * H) ≤ B r.castSucc (.inr i) * ξ.1 r ∧ B r.castSucc (.inr i) * ξ.1 r ≤ 3 * H :=
      prod_bounds_of_symm_bounds (by norm_num) hH0 (hB r.castSucc (.inr i)) (hv r)
    constructor
    · have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
        (fun r => B r.castSucc (.inr i) * ξ.1 r) (-(3 * H)) (fun r _ => (hterm r).1)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    · have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
        (fun r => B r.castSucc (.inr i) * ξ.1 r) (3 * H) (fun r _ => (hterm r).2)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
  have hdot1 : -(9 * (N : K) ^ 2 * H) ≤
      ((basisPosSubmatrix B).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg B := by
    have hterm (i : Fin N) :
        -(3 * (N : K) * H * 3) ≤
          ((basisPosSubmatrix B).transpose *ᵥ ξ.1) i * basisLastNeg B i :=
      (prod_bounds_of_symm_bounds (by nlinarith) (by norm_num)
        (hpos_i i) (hB (Fin.last N) (.inr i))).1
    have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
      (fun i => ((basisPosSubmatrix B).transpose *ᵥ ξ.1) i * basisLastNeg B i)
      (-(3 * (N : K) * H * 3)) (fun i _ => hterm i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    change _ ≤ ∑ i : Fin N, ((basisPosSubmatrix B).transpose *ᵥ ξ.1) i * basisLastNeg B i
    nlinarith
  have hdot2 : -(9 * (N : K) ^ 2 * H) ≤
      basisLastPos B ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ ξ.1) := by
    have hterm (i : Fin N) :
        -(3 * (3 * (N : K) * H)) ≤
          basisLastPos B i * ((basisNegSubmatrix B).transpose *ᵥ ξ.1) i :=
      (prod_bounds_of_symm_bounds (by norm_num) (by nlinarith)
        (hB (Fin.last N) (.inl i)) (hneg_i i)).1
    have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
      (fun i => basisLastPos B i * ((basisNegSubmatrix B).transpose *ᵥ ξ.1) i)
      (-(3 * (3 * (N : K) * H))) (fun i _ => hterm i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    change _ ≤ ∑ i : Fin N, basisLastPos B i * ((basisNegSubmatrix B).transpose *ᵥ ξ.1) i
    nlinarith
  have hdot3 : -(9 * (N : K)) ≤ basisLastPos B ⬝ᵥ basisLastNeg B := by
    have hterm (i : Fin N) : -(3 * 3 : K) ≤ basisLastPos B i * basisLastNeg B i :=
      (prod_bounds_of_symm_bounds (by norm_num) (by norm_num)
        (hB (Fin.last N) (.inl i)) (hB (Fin.last N) (.inr i))).1
    have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
      (fun i => basisLastPos B i * basisLastNeg B i) (-(9 : K))
      (fun i _ => by linarith [hterm i])
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    change _ ≤ ∑ i : Fin N, basisLastPos B i * basisLastNeg B i
    linarith
  have hlam_dot3 : -(9 * (N : K) ^ 2 * H) ≤ ξ.2 * (basisLastPos B ⬝ᵥ basisLastNeg B) := by
    have h1 : ξ.2 * (-(9 * (N : K))) ≤ ξ.2 * (basisLastPos B ⬝ᵥ basisLastNeg B) :=
      mul_le_mul_of_nonneg_left hdot3 hlam0
    have h2 : -(9 * (N : K) * H) ≤ ξ.2 * (-(9 * (N : K))) := by nlinarith
    have hNN : (N : K) ≤ (N : K) ^ 2 := by nlinarith
    have h3 : 9 * (N : K) * H ≤ 9 * (N : K) ^ 2 * H := by nlinarith
    linarith
  change - (((basisPosSubmatrix B).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg B +
      basisLastPos B ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ ξ.1)) -
    ξ.2 * (basisLastPos B ⬝ᵥ basisLastNeg B) ≤ _
  linarith

/-- **Calibrated Basis Complementarity Gap Bound (`quadratic.tex` §6.2)**:
At the pricing parameters `H = 2^{100 N^2}`, `ε = H^{-10}` (`N ≥ 1`), for every paired-slot basis
`B` with entrywise bound `|B_{r, s}| ≤ 3` (including every rational basis within `H^{-100}` of a
`‖B_*‖_∞ ≤ 2` calibrated basis) and every shift `δ ≥ 0` (in particular `δ = H^{-50}`), every
candidate `ξ ∈ InCalibratedBaseCandidate B δ H ε` satisfies `slotGap (rowComb B ξ) ≤ H⁻¹`. -/
theorem calibrated_basis_slotGap_le {N : Nat} (hN : 1 ≤ N)
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) {δ : K} (hδ : 0 ≤ δ)
    (hB : ∀ (r : Fin (N + 1)) (sl : Fin N ⊕ Fin N), -3 ≤ B r sl ∧ B r sl ≤ 3) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    ∀ ξ, InCalibratedBaseCandidate B δ H ε ξ → slotGap (rowComb B ξ) ≤ H⁻¹ := by
  intro H ε ξ ⟨hv, hlamH, _, hcone⟩
  have hpow10 : 10 ≤ 100 * N ^ 2 := by nlinarith
  have hH_ge_1024 : (1024 : K) ≤ H := by
    have hnat : 2 ^ 10 ≤ 2 ^ (100 * N ^ 2) := Nat.pow_le_pow_right (by decide) hpow10
    have hcast : ((2 ^ 10 : Nat) : K) ≤ ((2 ^ (100 * N ^ 2) : Nat) : K) := Nat.cast_le.mpr hnat
    simpa [H] using hcast
  have hH_pos : 0 < H := by linarith
  have hHinv0 : 0 ≤ H⁻¹ := inv_nonneg.mpr hH_pos.le
  have hHinv1 : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hε0 : 0 ≤ ε := pow_nonneg hHinv0 10
  have hε1 : ε ≤ 1 := pow_le_one₀ hHinv0 hHinv1
  have h27N2_le_H : 27 * (N : K) ^ 2 ≤ H := by
    have h1 : 27 * N ^ 2 ≤ 2 ^ 5 * 2 ^ (N ^ 2) := by
      have hp := nat_le_two_pow_cal (N ^ 2)
      omega
    have h2 : 2 ^ 5 * 2 ^ (N ^ 2) = 2 ^ (5 + N ^ 2) := (Nat.pow_add 2 5 (N ^ 2)).symm
    have h3 : 5 + N ^ 2 ≤ 100 * N ^ 2 := by nlinarith
    have hnat : 27 * N ^ 2 ≤ 2 ^ (100 * N ^ 2) := by
      rw [h2] at h1
      exact h1.trans (Nat.pow_le_pow_right (by decide) h3)
    have hcast : ((27 * N ^ 2 : Nat) : K) ≤ ((2 ^ (100 * N ^ 2) : Nat) : K) :=
      Nat.cast_le.mpr hnat
    simpa [H, Nat.cast_mul, Nat.cast_pow] using hcast
  have hg_le : basisGapLinear B ξ ≤ H ^ 2 := by
    have hg1 := basisGapLinear_le_of_entry_bound hN B hB hH_pos.le hv hcone.1 hlamH
    have hg2 : 27 * (N : K) ^ 2 * H ≤ H * H :=
      mul_le_mul_of_nonneg_right h27N2_le_H hH_pos.le
    nlinarith
  have hsum_le : ξ.2 + basisGapLinear B ξ + ε ≤ H ^ 3 := by
    have hH2_ge : H ≤ H ^ 2 := by nlinarith
    have h3H2 : 3 * H ^ 2 ≤ H * H ^ 2 := by nlinarith
    have hH3 : H * H ^ 2 = H ^ 3 := by ring
    linarith
  have hgap1 : slotGap (rowComb B ξ) ≤ ε * (ξ.2 + basisGapLinear B ξ + ε) := by
    rw [slotGap_rowComb_eq]
    exact shiftedRotatedCone_gap_le (basisGapMatrix B) (basisGapLinear B) hδ hcone
  have hgap2 : ε * (ξ.2 + basisGapLinear B ξ + ε) ≤ ε * H ^ 3 :=
    mul_le_mul_of_nonneg_left hsum_le hε0
  have hεH3 : ε * H ^ 3 = H⁻¹ ^ 7 := by
    dsimp [ε]
    have hcancel : H⁻¹ * H = 1 := inv_mul_cancel₀ hH_pos.ne'
    calc
      H⁻¹ ^ 10 * H ^ 3 = H⁻¹ ^ 7 * ((H⁻¹ * H) * (H⁻¹ * H) * (H⁻¹ * H)) := by ring
      _ = H⁻¹ ^ 7 := by rw [hcancel]; ring
  have h7_le : H⁻¹ ^ 7 ≤ H⁻¹ := by
    have h6 : H⁻¹ ^ 6 ≤ 1 := pow_le_one₀ hHinv0 hHinv1
    calc
      H⁻¹ ^ 7 = H⁻¹ ^ 6 * H⁻¹ := by ring
      _ ≤ 1 * H⁻¹ := mul_le_mul_of_nonneg_right h6 hHinv0
      _ = H⁻¹ := one_mul _
  linarith

/-- **End-to-End Calibrated Basis Label-Conflict Exclusion (`quadratic.tex` §6.2 + `Lemma \ref{lem:mid}`)**:
For every `N ≥ 1`, every paired-slot basis `B` with `|B_{r, s}| ≤ 3`, and every shift `δ ≥ 0`
making `basisGapMatrix B + δ • 1` positive semidefinite, at `H = 2^{100 N^2}` and `ε = H^{-10}` no
coordinate `i : Fin N` can simultaneously admit a positive-slot candidate `(ξ₁ B)_{i+} ≥ 1/4` and
a negative-slot candidate `(ξ₂ B)_{i-} ≥ 1/4` in `InCalibratedBaseCandidate B δ H ε`. -/
theorem calibrated_basis_excludes_conflicting_labels {N : Nat} (hN : 1 ≤ N)
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) {δ : K} (hδ : 0 ≤ δ)
    (hPSD : IsMonotoneMatrix (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)))
    (hB : ∀ (r : Fin (N + 1)) (sl : Fin N ⊕ Fin N), -3 ≤ B r sl ∧ B r sl ≤ 3)
    (i : Fin N) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    ¬ ((∃ ξ₁, InCalibratedBaseCandidate B δ H ε ξ₁ ∧ (1 / 4 : K) ≤ rowComb B ξ₁ (.inl i)) ∧
       (∃ ξ₂, InCalibratedBaseCandidate B δ H ε ξ₂ ∧ (1 / 4 : K) ≤ rowComb B ξ₂ (.inr i))) := by
  intro H ε
  obtain ⟨hε0, hε20, hη⟩ := labelParams_satisfy_midpoint_bound (K := K) hN
  let S : Set (Fin N ⊕ Fin N → K) :=
    {y | ∃ ξ, InCalibratedBaseCandidate B δ H ε ξ ∧ y = rowComb B ξ}
  have hmid : ∀ y₁ ∈ S, ∀ y₂ ∈ S, (1 / 2 : K) • (y₁ + y₂) ∈ S := by
    rintro y₁ ⟨ξ₁, hξ₁, rfl⟩ y₂ ⟨ξ₂, hξ₂, rfl⟩
    refine ⟨(1 / 2 : K) • ξ₁ + (1 / 2 : K) • ξ₂,
      inCalibratedBaseCandidate_convex_comb B hPSD hε0 hξ₁ hξ₂
        (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [map_add, map_smul, map_smul, smul_add]
  have hbox : ∀ y ∈ S, ∀ sl : Fin N ⊕ Fin N, -ε ≤ y sl ∧ y sl ≤ 2 := by
    rintro y ⟨ξ, hξ, rfl⟩ sl
    exact hξ.2.2.1 sl
  have hgap : ∀ y ∈ S, slotGap y ≤ H⁻¹ := by
    rintro y ⟨ξ, hξ, rfl⟩
    exact calibrated_basis_slotGap_le hN B hδ hB ξ hξ
  have hexcl := midpoint_excludes_conflicting_labels hmid hbox hgap hε0 hε20 hη i
  rintro ⟨⟨ξ₁, hξ₁, hthr₁⟩, ⟨ξ₂, hξ₂, hthr₂⟩⟩
  exact hexcl ⟨⟨rowComb B ξ₁, ⟨ξ₁, hξ₁, rfl⟩, hthr₁⟩,
    ⟨rowComb B ξ₂, ⟨ξ₂, hξ₂, rfl⟩, hthr₂⟩⟩

/-- Bounded-polyhedron perspective convex QP for testing any signed slot `sl : Fin N ⊕ Fin N`
(`Sum.inl i` for `i+` or `Sum.inr i` for `i-`) on the calibrated basis `B`. -/
def InSignedSlotPerspectiveQP {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) (δ H ε : K)
    (sl : Fin N ⊕ Fin N) (ξBar : (Fin N → K) × K) (s : K) : Prop :=
  (∀ r : Fin N, -(H * s) ≤ ξBar.1 r ∧ ξBar.1 r ≤ H * s) ∧
    (∀ sl' : Fin N ⊕ Fin N, -(ε * s) ≤ rowComb B ξBar sl' ∧ rowComb B ξBar sl' ≤ 2 * s) ∧
    (1 / 4 : K) * s ≤ rowComb B ξBar sl ∧
    InPerspectiveRotatedQP
      (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K))
      (basisGapLinear B) H ε ξBar s

/-- Exact perspective equivalence for arbitrary signed slots `sl : Fin N ⊕ Fin N` (`i+` or `i-`). -/
theorem signedSlotCandidate_perspective_iff {N : Nat}
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) (δ : K)
    {H ε : K} (hH : 0 ≤ H) (hε : 0 < ε) (sl : Fin N ⊕ Fin N) :
    (∃ ξ, InCalibratedBaseCandidate B δ H ε ξ ∧ (1 / 4 : K) ≤ rowComb B ξ sl) ↔
      ∃ (ξBar : (Fin N → K) × K) (s : K),
        InSignedSlotPerspectiveQP B δ H ε sl ξBar s := by
  let ATilde := basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)
  let g := basisGapLinear B
  constructor
  · rintro ⟨ξ, ⟨hv, hlamH, hbox, hcone⟩, hthr⟩
    let s : K := (ξ.2 + ε)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (by linarith [hcone.1])
    have hp := (rotatedCone_perspective_forward ATilde g hH hε hcone hlamH).1
    refine ⟨s • ξ, s, fun r => ?_, fun sl' => ?_, ?_, hp⟩
    · obtain ⟨hl, hu⟩ := hv r
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hl, hu⟩ := hbox sl'
      rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
  · rintro ⟨ξBar, s, hvBar, hboxBar, hthrBar, hp⟩
    obtain ⟨hs_pos, hcone, hlamH⟩ := rotatedCone_perspective_backward ATilde g hH hε hp
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    refine ⟨s⁻¹ • ξBar, ⟨fun r => ?_, hlamH, fun sl' => ?_, hcone⟩, ?_⟩
    · obtain ⟨hl, hu⟩ := hvBar r
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      have hl' := mul_le_mul_of_nonneg_left hl hsinv_pos.le
      have hu' := mul_le_mul_of_nonneg_left hu hsinv_pos.le
      have hHs : s⁻¹ * (H * s) = H := by field_simp [hs_pos.ne']
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := hboxBar sl'
      rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hl' := mul_le_mul_of_nonneg_left hl hsinv_pos.le
      have hu' := mul_le_mul_of_nonneg_left hu hsinv_pos.le
      have hεs : s⁻¹ * (ε * s) = ε := by field_simp [hs_pos.ne']
      have h2s : s⁻¹ * (2 * s) = 2 := by field_simp [hs_pos.ne']
      exact ⟨by linarith, by linarith⟩
    · rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h' := mul_le_mul_of_nonneg_left hthrBar hsinv_pos.le
      have hqs : s⁻¹ * ((1 / 4 : K) * s) = (1 / 4 : K) := by field_simp [hs_pos.ne']
      linarith

/-- **Perspective Convex-QP Label-Conflict Exclusion (`quadratic.tex` §6.2)**:
At `H = 2^{100 N^2}` and `ε = H^{-10}` (`N ≥ 1`), for every basis `B` with `|B_{r, s}| ≤ 3` and
every `δ ≥ 0` making `basisGapMatrix B + δ • 1` positive semidefinite, the positive-slot (`i+`)
and negative-slot (`i-`) bounded-polyhedron perspective convex QPs cannot both be feasible. -/
theorem calibrated_perspectiveQP_excludes_conflicting_labels {N : Nat} (hN : 1 ≤ N)
    (B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) {δ : K} (hδ : 0 ≤ δ)
    (hPSD : IsMonotoneMatrix (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)))
    (hB : ∀ (r : Fin (N + 1)) (sl : Fin N ⊕ Fin N), -3 ≤ B r sl ∧ B r sl ≤ 3)
    (i : Fin N) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    ¬ ((∃ ξBar₁ s₁, InSignedSlotPerspectiveQP B δ H ε (.inl i) ξBar₁ s₁) ∧
       (∃ ξBar₂ s₂, InSignedSlotPerspectiveQP B δ H ε (.inr i) ξBar₂ s₂)) := by
  intro H ε
  have hH_pos : (0 : K) < H := pow_pos (by norm_num) (100 * N ^ 2)
  have hε_pos : (0 : K) < ε := pow_pos (inv_pos.mpr hH_pos) 10
  rw [← signedSlotCandidate_perspective_iff B δ hH_pos.le hε_pos (.inl i),
      ← signedSlotCandidate_perspective_iff B δ hH_pos.le hε_pos (.inr i)]
  exact calibrated_basis_excludes_conflicting_labels hN B hδ hPSD hB i

end CalibratedBasisPricing

/-! ## Section 2: Deterministic Halting Trace Uniqueness and Single-Program Uniform Specifications -/

section SingleProgramUniformity

/-- Once a machine state has produced an output tag, `step` has no successor. -/
theorem step_eq_none_of_output_eq_some {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : Program) (s : State K) (tag : Nat)
    (h : s.output = some tag) :
    step p s = none := by
  simp [step, h]

/-- Determinism of `step`: any two valid traces of the same program from the same initial state
agree at every common step index. -/
theorem trace_prefix_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {s₀ : State K} {k₁ k₂ : Nat}
    {t₁ : Fin (k₁ + 1) → State K} {t₂ : Fin (k₂ + 1) → State K}
    (ht₁ : Trace p s₀ k₁ t₁) (ht₂ : Trace p s₀ k₂ t₂) :
    ∀ (j : Nat) (hj₁ : j < k₁ + 1) (hj₂ : j < k₂ + 1),
      t₁ ⟨j, hj₁⟩ = t₂ ⟨j, hj₂⟩
  | 0, _, _ => ht₁.1.trans ht₂.1.symm
  | j + 1, hj₁, hj₂ => by
      have hprev := trace_prefix_eq ht₁ ht₂ j (by omega) (by omega)
      have hs₁ := ht₁.2 ⟨j, by omega⟩
      have hs₂ := ht₂.2 ⟨j, by omega⟩
      change step p (t₁ ⟨j, by omega⟩) = some (t₁ ⟨j + 1, hj₁⟩) at hs₁
      change step p (t₂ ⟨j, by omega⟩) = some (t₂ ⟨j + 1, hj₂⟩) at hs₂
      rw [hprev] at hs₁
      exact Option.some.inj (hs₁.symm.trans hs₂)

/-- **Deterministic Uniqueness of Halting `OrderedFieldRAM` Traces**:
Any two halting traces of the same `Program` from the same initial state have identical length and
identical states at every step. -/
theorem trace_unique_of_halted {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {s₀ : State K} {k₁ k₂ : Nat}
    {t₁ : Fin (k₁ + 1) → State K} {t₂ : Fin (k₂ + 1) → State K}
    {tag₁ tag₂ : Nat}
    (ht₁ : Trace p s₀ k₁ t₁) (ht₂ : Trace p s₀ k₂ t₂)
    (ho₁ : (t₁ (Fin.last k₁)).output = some tag₁)
    (ho₂ : (t₂ (Fin.last k₂)).output = some tag₂) :
    k₁ = k₂ ∧ ∀ (j : Nat) (hj₁ : j < k₁ + 1) (hj₂ : j < k₂ + 1),
      t₁ ⟨j, hj₁⟩ = t₂ ⟨j, hj₂⟩ := by
  refine ⟨?_, trace_prefix_eq ht₁ ht₂⟩
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hcommon := trace_prefix_eq ht₁ ht₂ k₁ (Nat.lt_succ_self k₁) (by omega)
    have hstep := ht₂.2 ⟨k₁, hlt⟩
    change step p (t₂ ⟨k₁, by omega⟩) = some (t₂ ⟨k₁ + 1, by omega⟩) at hstep
    rw [← hcommon] at hstep
    have hnone : step p (t₁ (Fin.last k₁)) = none :=
      step_eq_none_of_output_eq_some p _ tag₁ ho₁
    change step p (t₁ ⟨k₁, Nat.lt_succ_self k₁⟩) = none at hnone
    rw [hnone] at hstep
    cases hstep
  · rfl
  · have hcommon := trace_prefix_eq ht₁ ht₂ k₂ (by omega) (Nat.lt_succ_self k₂)
    have hstep := ht₁.2 ⟨k₂, hgt⟩
    change step p (t₁ ⟨k₂, by omega⟩) = some (t₁ ⟨k₂ + 1, by omega⟩) at hstep
    rw [hcommon] at hstep
    have hnone : step p (t₂ (Fin.last k₂)) = none :=
      step_eq_none_of_output_eq_some p _ tag₂ ho₂
    change step p (t₂ ⟨k₂, Nat.lt_succ_self k₂⟩) = none at hnone
    rw [hnone] at hstep
    cases hstep

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound LP Feasibility**:
A single `Program` `p` and step-bound pair `(c, e)` solves linear feasibility `A x ≤ b` in
`≤ polyBound c e (m + d)` steps over every ordered field `K : Type` (with normalized
`(rank A + 1)`-sparse Farkas certificates) AND satisfies polynomial intermediate bit-size bounds
over `ℚ`. -/
def UniformSingleProgramLPFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (lpInput A b)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            NormalizedLPFeasibilityOutput A b (t (Fin.last k))) ∧
    (∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k)))

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound LP Optimization**:
A single `Program` `p` and step-bound pair `(c, e)` solves linear optimization
`max {cᵀ x : A x ≤ b}` over every ordered field `K : Type` AND satisfies polynomial intermediate
bit-size bounds over `ℚ`. -/
def UniformSingleProgramLPOptimization : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (obj : Fin d → K),
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (lpOptInput A b obj)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            LPOptimizationOutput A b obj (t (Fin.last k))) ∧
    (∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (obj : Fin d → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (lpOptInput A b obj)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (lpOptInput A b obj))) (t i)) ∧
          LPOptimizationOutput A b obj (t (Fin.last k)))

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound Monotone LCP**:
A single `Program` `p` and step-bound pair `(c, e)` solves Monotone LCP over every ordered field
`K : Type` AND satisfies polynomial intermediate bit-size bounds over `ℚ`. -/
def UniformSingleProgramMonotoneLCP : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (N : Nat), 0 < N → ∀ (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
        IsMonotoneMatrix M →
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace p (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPOutput M q (t (Fin.last k))) ∧
    (∀ (N : Nat), 0 < N → ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
      IsMonotoneMatrix M →
      ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
        Trace p (start [N] (lcpInput M q)) k t ∧
        k ≤ polyBound c e N ∧
        (∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) ∧
        MonotoneLCPOutput M q (t (Fin.last k)))

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound Monotone AVI**:
A single `Program` `p` and step-bound pair `(c, e)` solves Monotone AVI over every ordered field
`K : Type` AND satisfies polynomial intermediate bit-size bounds over `ℚ`. -/
def UniformSingleProgramAffineVI : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
          IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            AffineVIOutput A b G cVec (t (Fin.last k))) ∧
    (∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
        IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (qpInput A b G cVec))) (t i)) ∧
          AffineVIOutput A b G cVec (t (Fin.last k)))

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound Convex QP**:
A single `Program` `p` and step-bound pair `(c, e)` solves General Convex QP over every ordered
field `K : Type` AND satisfies polynomial intermediate bit-size bounds over `ℚ`. -/
def UniformSingleProgramConvexQP : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
          G.IsSymm → IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State K),
            Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound c e (m + d) ∧
            ConvexQPOutput A b G cVec (t (Fin.last k))) ∧
    (∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
        G.IsSymm → IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          (∀ i, scalarBound (polyBound bC bE (totalBits (qpInput A b G cVec))) (t i)) ∧
          ConvexQPOutput A b G cVec (t (Fin.last k)))

/-- **Single-Program Simultaneous Ordered-Field & Rational-Bit-Bound Single-Lorentz Feasibility**:
A single `Program` `p` and step-bound pair `(c, e)` decides single-Lorentz / second-order cone
feasibility over every ordered field `K : Type` AND satisfies polynomial intermediate bit-size
bounds over `ℚ`. -/
def UniformSingleProgramSingleLorentzFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : Nat),
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
          (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K),
          ∃ (steps : Nat) (t : Fin (steps + 1) → State K),
            Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
            steps ≤ polyBound c e (m + k + d) ∧
            SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps))) ∧
    (∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ),
        ∃ (steps : Nat) (t : Fin (steps + 1) → State ℚ),
          Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
          steps ≤ polyBound c e (m + k + d) ∧
          (∀ i, scalarBound
            (polyBound bC bE (totalBits (singleLorentzInput A b F f₀ h h₀))) (t i)) ∧
          SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps)))


/-- `UniformSingleProgramLPFeasibility` implies both `StronglyPolynomialRationalLPFeasibility` and
`StronglyPolynomialOrderedFieldLPFeasibility`. -/
theorem uniformSingleProgramLPFeasibility_to_specs
    (h : UniformSingleProgramLPFeasibility) :
    StronglyPolynomialRationalLPFeasibility ∧
      StronglyPolynomialOrderedFieldLPFeasibility := by
  obtain ⟨p, c, e, bC, bE, hOrd, hRat⟩ := h
  exact ⟨⟨p, c, e, bC, bE, hRat⟩, ⟨p, c, e, hOrd⟩⟩

/-- `UniformSingleProgramMonotoneLCP` implies both `StronglyPolynomialRationalMonotoneLCP` and
`StronglyPolynomialOrderedFieldMonotoneLCP`. -/
theorem uniformSingleProgramMonotoneLCP_to_specs
    (h : UniformSingleProgramMonotoneLCP) :
    StronglyPolynomialRationalMonotoneLCP ∧
      StronglyPolynomialOrderedFieldMonotoneLCP := by
  obtain ⟨p, c, e, bC, bE, hOrd, hRat⟩ := h
  exact ⟨⟨p, c, e, bC, bE, hRat⟩, ⟨p, c, e, hOrd⟩⟩

/-- **Single-Program Uniform Compiler Preservation (`Corollary 1.2`)**:
`compileLPOptimization` compiles a single simultaneously ordered-field and rational-bit-bounded LP
feasibility `Program` into a single simultaneously ordered-field and rational-bit-bounded LP
optimization `Program`. -/
theorem uniformSingleProgramLPOptimization_of_feasibility
    (hLP : UniformSingleProgramLPFeasibility) :
    UniformSingleProgramLPOptimization := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpOrd, hpRat⟩ := hLP
  obtain ⟨outBC, outBE, hRatOpt⟩ := compileLPOptimization_rational pLP cLP eLP bCLP bELP hpRat
  exact ⟨compileLPOptimization pLP cLP eLP, lpOptStepCoef pLP cLP eLP, lpOptStepExp eLP,
    outBC, outBE, compileLPOptimization_orderedField pLP cLP eLP hpOrd, hRatOpt⟩

/-- **Single-Program Uniform Compiler Preservation (`Corollary 6.2(1)`)**:
`compileAVIFromMonotoneLCP` compiles a single simultaneously ordered-field and rational-bit-bounded
Monotone LCP `Program` into a single simultaneously ordered-field and rational-bit-bounded Monotone
AVI `Program`. -/
theorem uniformSingleProgramAffineVI_of_monotoneLCP
    (hLCP : UniformSingleProgramMonotoneLCP) :
    UniformSingleProgramAffineVI := by
  obtain ⟨pLCP, c, e, bC, bE, hpOrd, hpRat⟩ := hLCP
  obtain ⟨outBC, outBE, hRatAVI⟩ := compileAVIFromMonotoneLCP_rational pLCP c e bC bE hpRat
  exact ⟨compileAVIFromMonotoneLCP pLCP, 2 * (c * 3 ^ e) + 2600, max e 4,
    outBC, outBE, compileAVIFromMonotoneLCP_orderedField pLCP c e hpOrd, hRatAVI⟩

/-- **Single-Program Uniform Compiler Preservation (`Corollary 6.2(2)`)**:
`compileConvexQP` compiles single simultaneously ordered-field and rational-bit-bounded LP
feasibility and Monotone LCP `Program`s into a single simultaneously ordered-field and
rational-bit-bounded General Convex QP `Program`. -/
theorem uniformSingleProgramConvexQP_of_lp_and_monotoneLCP
    (hLP : UniformSingleProgramLPFeasibility)
    (hLCP : UniformSingleProgramMonotoneLCP) :
    UniformSingleProgramConvexQP := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLPOrd, hpLPRat⟩ := hLP
  obtain ⟨pLCP, cLCP, eLCP, bCLCP, bELCP, hpLCPOrd, hpLCPRat⟩ := hLCP
  obtain ⟨outBC, outBE, hRatQP⟩ :=
    compileConvexQP_rational pLP cLP eLP bCLP bELP pLCP cLCP eLCP bCLCP bELCP hpLPRat hpLCPRat
  exact ⟨compileConvexQP pLP cLP eLP pLCP,
    qpStepCoef pLP cLP eLP cLCP eLCP, qpStepExp eLP eLCP, outBC, outBE,
    compileConvexQP_orderedField pLP cLP eLP pLCP cLCP eLCP hpLPOrd hpLCPOrd, hRatQP⟩

/-- **Single-Program Uniform Compiler Preservation (`Corollary 6.3`)**:
`compileSingleLorentz` compiles single simultaneously ordered-field and rational-bit-bounded LP
feasibility and Monotone LCP `Program`s into a single simultaneously ordered-field and
rational-bit-bounded Single-Lorentz decision and witness construction `Program`. -/
theorem uniformSingleProgramSingleLorentz_of_lp_and_monotoneLCP
    (hLP : UniformSingleProgramLPFeasibility)
    (hLCP : UniformSingleProgramMonotoneLCP) :
    UniformSingleProgramSingleLorentzFeasibility := by
  obtain ⟨pOpt, cOpt, eOpt, bCOpt, bEOpt, hpOptOrd, hpOptRat⟩ :=
    uniformSingleProgramLPOptimization_of_feasibility hLP
  obtain ⟨pAVI, cAVI, eAVI, bCAVI, bEAVI, hpAVIOrd, hpAVIRat⟩ :=
    uniformSingleProgramAffineVI_of_monotoneLCP hLCP
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLPOrd, hpLPRat⟩ := hLP
  obtain ⟨outBC, outBE, hRatLor⟩ :=
    compileSingleLorentz_rational pLP cLP eLP bCLP bELP pOpt cOpt eOpt bCOpt bEOpt
      pAVI cAVI eAVI bCAVI bEAVI hpLPRat hpOptRat hpAVIRat
  exact ⟨compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepExp eLP eOpt eAVI, outBC, outBE,
    compileSingleLorentz_orderedField pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI
      hpLPOrd hpOptOrd hpAVIOrd, hRatLor⟩

/-- **Master Single-Program Uniform Compiler Theorem**:
From single-program uniform LP feasibility (`Theorem 1.1`) and Monotone LCP (`Theorem 6.1`)
`Program`s, all four downstream problem classes (`Corollary 1.2` LP Optimization,
`Corollary 6.2(1)` Monotone AVI, `Corollary 6.2(2)` Convex QP, and `Corollary 6.3` Single-Lorentz
Feasibility) admit single simultaneously ordered-field and rational-bit-bounded `Program`s. -/
theorem uniformSingleProgramAllDownstream_of_lp_and_monotoneLCP
    (hLP : UniformSingleProgramLPFeasibility)
    (hLCP : UniformSingleProgramMonotoneLCP) :
    UniformSingleProgramLPOptimization ∧
      UniformSingleProgramAffineVI ∧
      UniformSingleProgramConvexQP ∧
      UniformSingleProgramSingleLorentzFeasibility :=
  ⟨uniformSingleProgramLPOptimization_of_feasibility hLP,
    uniformSingleProgramAffineVI_of_monotoneLCP hLCP,
    uniformSingleProgramConvexQP_of_lp_and_monotoneLCP hLP hLCP,
    uniformSingleProgramSingleLorentz_of_lp_and_monotoneLCP hLP hLCP⟩

end SingleProgramUniformity

end TruthMines.StronglyPolynomialConvexOptimization
