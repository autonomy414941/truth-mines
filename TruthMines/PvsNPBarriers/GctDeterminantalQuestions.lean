import TruthMines.Frontier
import TruthMines.PvsNPBarriers.GctDeterminantalBarriers

/-!
# Named Questions and Frontier for GCT Orbit-Closure Blindness and Determinantal Complexity Gaps

Registers two settled all-characteristic and algebraic-complexity barrier theorems:
1. `AllCharacteristicKernelDegreeDeterminantalGapAndSharpness`: generalizes Karthik Sheshadri's
   kernel-degree determinantal complexity bound (`arXiv:2611.03554v1`, Theorem 3.1 & Corollary 3.2)
   from `ℂ` to arbitrary integral domains `K` of arbitrary characteristic (`2 * d ≤ (m + 1) * e`
   whenever `HasFreeRankOneCokernel f M`), paired with universal `(2d - 1) × (2d - 1)` two-path ABP
   sharpness (`det(twoPathAbpMatrix x y) = ∏ x_i + ∏ y_i` with free rank-one cokernel).
2. `GctOddSkewBorderLimitAndOrbitClosureInvariantBlindness`: formalizes the `3 × 3` odd-skew
   border-determinant identity `det(A(x) + t • S) = t * (xᵀ S x) + t^3 * det(S)`, Sheshadri's
   general `(k + 7) × (k + 7)` padded odd-skew affine representation
   `det(paddedOddSkewMatrix x S U V Z) = (det Z)(xᵀ S x) - xᵀ U adj(Z) V x`, and GCT homogeneous
   `3 × 3` determinant orbit-closure invariant blindness to `Q_{3,0}` (Mulmuley–Sohoni 2001;
   Bürgisser–Ikenmeyer–Panova 2019, `arXiv:1604.06431`; Sheshadri `arXiv:2611.03554v1`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

/-- **All-Characteristic Kernel-Degree Determinantal Complexity Bound and `(2d - 1)` ABP Sharpness
(`arXiv:2611.03554v1`, §3)**:
over every integral domain `K` of arbitrary characteristic, every `m × m` polynomial matrix `M`
with entry degrees `≤ e` (`1 ≤ e`), `M.det = f` for a prime `d`-homogeneous polynomial `f` (`1 ≤ d`),
and free rank-one cokernel `HasFreeRankOneCokernel f M` satisfies `2 * d ≤ (m + 1) * e`; moreover,
for every `d = k + 2 ≥ 2` and every commutative ring `S`, the `(2d - 1) × (2d - 1)` matrix
`twoPathAbpMatrix x y` has determinant `∏ x_i + ∏ y_i` and free rank-one cokernel. -/
@[open_question, search_keys "determinantal complexity" "VP vs VNP" "kernel degree" "Sheshadri" "arXiv:2611.03554" "algebraic branching program"]
def AllCharacteristicKernelDegreeDeterminantalGapAndSharpness : Prop :=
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

/-- Unconditional formal proof of `AllCharacteristicKernelDegreeDeterminantalGapAndSharpness`. -/
theorem allCharacteristicKernelDegreeDeterminantalGapAndSharpness_proved :
    AllCharacteristicKernelDegreeDeterminantalGapAndSharpness :=
  ⟨fun _ _ _ _ _ _ _ _ _ hd f hf_hom hf_prime M hdeg hdet hcoker =>
    all_char_kernel_degree_entry_bound hd f hf_hom hf_prime M hdeg hdet hcoker,
   fun _ _ k x y =>
    ⟨card_twoPathIndex k, det_twoPathAbpMatrix x y,
     twoPathAbpMatrix_hasFreeRankOneCokernel x y⟩⟩

/-- **GCT Odd-Skew Border Limit, General `(k + 7) × (k + 7)` Padded Representation, and
Orbit-Closure Invariant Blindness (`arXiv:2611.03554v1`, §§2, 6.2; `arXiv:1604.06431`)**:
over every commutative ring `R`:
(1) `det(oddSkewMatrix x + t • S) = t * oddSkewCubicForm x S + t^3 * det(S)` (`3 × 3` border limit),
(2) `det(paddedOddSkewMatrix x S U V Z) = paddedOddSkewForm x S U V Z` at size `k + 7`,
(3) for every variable set `σ`, linear-form vector `x : Fin 3 → MvPolynomial σ R`, and `3 × 3`
linear-form matrix `S : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)`, every homogeneous polynomial
invariant `I ∈ MvPolynomial (CubicMonomial σ) R` on `Sym³(V*)` vanishing on the cubic-monomial
coefficient tuple `cubicCoeffVec M.det` of **one** determinant `M.det` for every `3 × 3` matrix of
linear forms `M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R))` vanishes at
`cubicCoeffVec (oddSkewCubicForm x S)`, and
(4) the universal nine-variable cubic form `universalOddSkewCubicForm R` is `3`-homogeneous with
symmetric `universalOddSkewSymmMatrix R` and nonzero `cubicCoeffVec (universalOddSkewCubicForm ℤ)`. -/
@[open_question, search_keys "geometric complexity theory" "border determinantal complexity" "orbit closure" "VP vs VNP" "arXiv:2611.03554" "arXiv:1604.06431"]
def GctOddSkewBorderLimitAndOrbitClosureInvariantBlindness : Prop :=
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

/-- Unconditional formal proof of `GctOddSkewBorderLimitAndOrbitClosureInvariantBlindness`. -/
theorem gctOddSkewBorderLimitAndOrbitClosureInvariantBlindness_proved :
    GctOddSkewBorderLimitAndOrbitClosureInvariantBlindness :=
  ⟨fun _ _ x S hS t => det_oddSkewBorderPencil x S hS t,
   fun _ _ k x S U V Z => ⟨card_paddedOddSkewIndex k, det_paddedOddSkewMatrix x S U V Z⟩,
   fun _ _ _ _ I hI x hx S hS hDet =>
     gct_invariant_blind_to_oddSkewCubicForm I hI x hx S hS hDet,
   ⟨isSymm_universalOddSkewSymmMatrix ℤ,
    isHomogeneous_universalOddSkewCubicForm ℤ,
    cubicCoeffVec_universalOddSkewCubicForm_ne_zero ℤ⟩⟩

end TruthMines.PvsNPBarriers
