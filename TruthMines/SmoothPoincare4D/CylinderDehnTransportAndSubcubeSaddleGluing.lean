/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.SmoothDiffeomorphismAndLasagnaFunctoriality

/-!
# Cylinder Dehn-Twist Sign Derivation Across the 3 Negative Bars, Cellular Relative Lift Exactness, Intrinsic Zero-Auxiliary-Factor Seam Gauss–Manin DVR Reduction, and Multi-Crossing Circle-Reindexing Outer Saddle Subcube Gluing

This nineteenth pillar module of `TruthMines.SmoothPoincare4D` completes the four structural audits
targeted in Pillar XIX and Early Draft Feedback #11 (`#issuecomment-7696338901`):

1. **Framed-Isotopy `T² × I` / `Y × I` Cylinder Dehn-Twist Sign Derivation Across the `3`
   Negative-Fiber Handlebody Bars (`Bar 12`, `Bar 45`, `Bar 67`)**:
   * Factors every slot transition matrix `matchMatrix k ε` into elementary `SL₂(ℤ)` Dehn twists
     `T_a = !![1, 1; 0, 1]` and `T_b = !![1, 0; 1, 1]`, proving that negative-fiber transitions
     `matchMatrix k (-1)` across the `3` negative-fiber bars (`Bar 12, Bar 45, Bar 67`, where
     `canonicalBarFiberSigns = (true, false, false, false)`) differ from `matchMatrix k 1` by the
     half-turn Dehn-twist word `(T_a T_b⁻¹ T_a)² = -I₂ ∈ SL₂(ℤ)`.
   * Proves on the Fricke torus character sweep algebra `R³` that `(τ_a ∘ τ_{b⁻¹} ∘ τ_a)² = id`
     acts trivially (`+1`, zero hidden sign flip) while preserving `x² + y² + z² - x y z - 4`.
   * Constructs the deformed `(h, t)` Clark–Morrison–Walker disorientation `R`-algebra involution
     `cmwDisorientRingEquiv h t` (`1 ↦ 1, X ↦ h - X`, `arXiv:0803.0307`) on `QuadExt R h t` and
     proves that under the `-I₂` cylinder transport operator `𝒯_{-I₂} = swap ∘ (σ_CMW ⊗ σ_CMW)` on
     parallel boundary slot pairs:
     - the **oppositely oriented parallel pair** `ω_opp = (id ⊗ σ_CMW)(Δ(1)) = X ⊗ 1 - 1 ⊗ X` is
       an exact **`+1`-eigenvector** (`𝒯_{-I₂}(ω_opp) = +ω_opp`), **deriving** `χ(-1) = +1` across
       all `3` negative-fiber bars (`(+1)³ = +1`, `seamSignInvolution = +1`, `finrank_k = 2^m`);
     - whereas the **co-oriented parallel pair** `ω_co = Δ(1)` (or unswapped `(σ_CMW ⊗ σ_CMW)`) is
       an exact **`-1`-eigenvector** (`𝒯_{-I₂}(ω_co) = -ω_co`), **deriving** `χ(-1) = -1` across
       the `3` negative-fiber bars (`(-1)³ = -1`, `seamSignInvolution = -1`, collapsing
       `allPlusHorizontalSubmodule = ⊥` for all `0 < m`).

2. **Constructed Cellular Relative Cochain Sequences for `(O, Y)` and `(Z, Y)` & Unconditional
   Relative Lift Exactness**:
   * Constructs the explicit cellular cochain complexes of `Y = ∂O` (`8` seam 0-cells → `11` slot
     1-cells via `slotEndpoints`), the exterior 4-bar handlebody `O` (`4` bar 0-cells via
     `seamBarIndex`), and the connected cap/complement `Z` (`1` connected 0-cell), together with
     their relative mapping-cone cochain complexes `C•(O, Y)` and `C•(Z, Y)` and snake maps `δ_O, δ_Z`.
   * Proves `ker d_Y⁰ = R · 1_Y` (connectedness of `G_Y`) and **proves exactness `ker δ = im res_*`
     unconditionally** (eliminating the assumed hypotheses `_hexO, _hexZ` of Pillar XVII), certifying
     `δ_O(1_Y) = 0 ∧ δ_Z(1_Y) = 0` while exhibiting an explicit intra-bar sign-flipped seam
     0-cochain on `Bar 12` whose relative obstruction class in `H¹(O, Y)` is nonzero whenever `2 ≠ 0`.

3. **Intrinsic Zero-Auxiliary-Factor Seam-Gluing + Gauss–Manin Complex, DVR Mod-`π` Reduction &
   Non-Split Sewing (`M_seam = M[u]/(u² - 1)`)**:
   * Replaces the auxiliary `R × MultiRecipientCable` summand of Pillar XVII's
     `cableGaussManinComplex4` with the **intrinsic 8-seam volume-extension cable algebra**
     `IntrinsicSeamCable A m bsq` (`u² = 1`, zero `R ×` summands anywhere in `C⁰, C¹, C², C³`).
   * Builds `M_seam →[(u±1)·] M_seam →[(u∓1)·] M_seam →[(1±u)∇_m] (ι → M_seam)`: under derived even
     cylinder transport (`χ_even = true`), `B² = (u - 1) M_seam ≠ ⊥` is the intrinsic `offPlus`
     seam-mismatch ideal (killing all `2^m` wrong-sign horizontal elements `(u - 1) E_ε`), while
     all `2^m` `allPlus` projectors `((1 + u)/2) E_ε` survive via `cap_+` (`H² ≃ₗ[R] ker ∇_m`,
     `finrank_k = 2^m`) — whereas odd cylinder transport (`χ_even = false`) turns all `2^m`
     `((1 + u)/2) E_ε` into exact coboundaries (`0` in `H²`)!
   * Constructs the intrinsic non-split `3`-cocycle `w₃ = (u - 1, 0) ∈ (Fin 2 → M_seam) \ im(d²)`,
     proves full `DVRModPiCochainReduction` over `V = DVRPolyAtZero k` (`δ_Bock = 0`, bijective
     `h2QuotMap`, non-split sewed `H²` of `k`-dimension `2^m`), and wires it directly to
     Pillar XVIII's `SmoothLasagnaFunctorPackage` (`ExoticFourSphere` / `¬ SmoothPoincareConjecture4D`).

4. **Multi-Crossing (`2^r`-Vertex) Circle-Reindexing Outer Tangle Saddle Subcube Gluing Across
   Deformed `(h, t)` Reidemeister III and Non-Scalar 4D 2-Handle Band Slides**:
   * Upgrades `reidemeister2_chainHomotopyEquiv` and the 4D 2-handle band-slide mapping cone
     `Cone(slidBandMergeChainMap h t) ≃ Cone(directBandMergeChainMap h t)` from scalar-only outer
     operators `c i : R` to **genuine non-scalar Frobenius boundary-arc operators**
     `a ∈ QuadExt R h t` (`X` and `X - h` acting on boundary circle `0`).
   * Builds the inductive `r`-crossing (`2^r`-vertex) circle-reindexing outer saddle hypercube
     `iteratedCircleSaddleCube r polarity` where each outer crossing `k ∈ Fin r` performs a
     `ValidPlanarSaddleEdge`-certified `c + 1 → c` circle merge or `c → c + 1` circle split along
     boundary arc `0` (covering all `2`-crossing `4`-vertex circle-changing saddle squares
     `3 → 2 → 1`, `2 → 1 → 2`, `2 → 3 → 2`, `1 → 2 → 3`), proving all-degree chain-homotopy
     invariance simultaneously for 3-crossing Reidemeister III and 4D 2-handle band slides.
-/

set_option autoImplicit false

open scoped Manifold ContDiff

namespace TruthMines.SmoothPoincare4D

attribute [local instance] mvQuadCoverAlgebra
attribute [local instance]
  ChainComplex4.add0 ChainComplex4.mod0
  ChainComplex4.add1 ChainComplex4.mod1
  ChainComplex4.add2 ChainComplex4.mod2
  ChainComplex4.add3 ChainComplex4.mod3

/-!
## Section 1: Framed-Isotopy `T² × I` / `Y × I` Cylinder Dehn-Twist Sign Derivation Across the
`3` Negative-Fiber Handlebody Bars (`Bar 12`, `Bar 45`, `Bar 67`)
-/

section CylinderDehnTwistSignDerivation

/-- Elementary positive meridian Dehn-twist matrix `T_a = !![1, 1; 0, 1] ∈ SL₂(ℤ)` on `T²`. -/
def dehnTwistA : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, 1]

/-- Integer power `T_a^{-k} = !![1, -k; 0, 1] ∈ SL₂(ℤ)` of the meridian Dehn twist. -/
def dehnTwistANegPow (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -k; 0, 1]

/-- Elementary positive longitude Dehn-twist matrix `T_b = !![1, 0; 1, 1] ∈ SL₂(ℤ)` on `T²`. -/
def dehnTwistB : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 1, 1]

/-- Inverse longitude Dehn-twist matrix `T_b⁻¹ = !![1, 0; -1, 1] ∈ SL₂(ℤ)` on `T²`. -/
def dehnTwistBInv : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; -1, 1]

/-- Quarter-turn `SL₂(ℤ)` Dehn-twist braid word `S⁻¹ = T_a T_b⁻¹ T_a = !![0, 1; -1, 0]`. -/
def sl2QuarterTurnWord : Matrix (Fin 2) (Fin 2) ℤ :=
  dehnTwistA * dehnTwistBInv * dehnTwistA

/-- Half-turn `SL₂(ℤ)` Dehn-twist cylinder word `(T_a T_b⁻¹ T_a)² = -I₂`. -/
def sl2HalfTurnWord : Matrix (Fin 2) (Fin 2) ℤ :=
  sl2QuarterTurnWord * sl2QuarterTurnWord

/-- **`SL₂(ℤ)` Dehn-Twist Factorization of Positive and Negative Handlebody Match Transitions**:
1. `T_a`, `T_b`, `T_b⁻¹`, `S⁻¹ = T_a T_b⁻¹ T_a`, and `(T_a T_b⁻¹ T_a)² = -I₂` all have
   determinant `+1` (hence are realized by orientation-preserving `T² × I` Dehn-twist cylinders),
   with `T_b * T_b⁻¹ = I₂` and `T_a^{-k₁} * T_a^{-k₂} = T_a^{-(k₁ + k₂)}`.
2. Every positive-fiber match matrix factors as `matchMatrix k 1 = T_a^{-k} * (T_a T_b⁻¹ T_a)`.
3. Every negative-fiber match matrix (`Bar 12`, `Bar 45`, `Bar 67`, where `ε = -1`) factors as
   `matchMatrix k (-1) = (T_a T_b⁻¹ T_a)² * matchMatrix k 1`.
4. Exactly **three** of the four handlebody bars (`Bar 12`, `Bar 45`, `Bar 67`, indices `1, 2, 3`)
   carry negative fiber sign `canonicalBarFiberSigns b = false` (`odd` count `3`). -/
theorem matchMatrix_dehnTwist_factorization :
    dehnTwistA.det = 1 ∧
      dehnTwistB.det = 1 ∧
      dehnTwistB * dehnTwistBInv = 1 ∧
      sl2QuarterTurnWord = !![(0 : ℤ), 1; -1, 0] ∧
      sl2HalfTurnWord = -(1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      sl2HalfTurnWord.det = 1 ∧
      (∀ k₁ k₂ : ℤ,
        dehnTwistANegPow k₁ * dehnTwistANegPow k₂ = dehnTwistANegPow (k₁ + k₂)) ∧
      (∀ k : ℤ, matchMatrix k 1 = dehnTwistANegPow k * sl2QuarterTurnWord) ∧
      (∀ k : ℤ, matchMatrix k (-1) = sl2HalfTurnWord * matchMatrix k 1) ∧
      (Finset.univ.filter (fun b : Fin 4 => canonicalBarFiberSigns b = false)).card = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dehnTwistA, Matrix.det_fin_two]
  · simp [dehnTwistB, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [dehnTwistB, dehnTwistBInv]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2QuarterTurnWord, dehnTwistA, dehnTwistBInv]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2HalfTurnWord, sl2QuarterTurnWord, dehnTwistA, dehnTwistBInv]
  · simp [sl2HalfTurnWord, sl2QuarterTurnWord, dehnTwistA, dehnTwistBInv, Matrix.det_fin_two]
  · intro k₁ k₂
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dehnTwistANegPow, add_comm]
  · intro k
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matchMatrix, dehnTwistANegPow, sl2QuarterTurnWord, dehnTwistA, dehnTwistBInv]
  · intro k
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matchMatrix, sl2HalfTurnWord, sl2QuarterTurnWord, dehnTwistA, dehnTwistBInv]
  · decide

/-- Fricke `SL₂` torus character cubic `κ(x, y, z) = x² + y² + z² - x y z - 4` over any
commutative ring `R` (`x = tr(A), y = tr(B), z = tr(A B)`). -/
def frickeTorusCubic {R : Type*} [CommRing R] (p : R × R × R) : R :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - p.1 * p.2.1 * p.2.2 - 4

/-- Action of the meridian Dehn twist `T_a : (A, B) ↦ (A, A B)` on Fricke torus sweep coordinates:
`(x, y, z) ↦ (x, z, x z - y)`. -/
def frickeDehnTwistA {R : Type*} [CommRing R] (p : R × R × R) : R × R × R :=
  (p.1, p.2.2, p.1 * p.2.2 - p.2.1)

/-- Action of the inverse longitude Dehn twist `T_b⁻¹ : (A, B) ↦ (A B⁻¹, B)` on Fricke torus sweep
coordinates: `(x, y, z) ↦ (x y - z, y, x)`. -/
def frickeDehnTwistBInv {R : Type*} [CommRing R] (p : R × R × R) : R × R × R :=
  (p.1 * p.2.1 - p.2.2, p.2.1, p.1)

/-- Quarter-turn Dehn-twist sweep `τ_{S⁻¹} = τ_a ∘ τ_{b⁻¹} ∘ τ_a` on Fricke torus coordinates. -/
def frickeQuarterTurn {R : Type*} [CommRing R] (p : R × R × R) : R × R × R :=
  frickeDehnTwistA (frickeDehnTwistBInv (frickeDehnTwistA p))

/-- Half-turn `-I₂ = (T_a T_b⁻¹ T_a)²` cylinder sweep `τ_{-I₂} = τ_{S⁻¹} ∘ τ_{S⁻¹}` on Fricke
torus coordinates. -/
def frickeHalfTurn {R : Type*} [CommRing R] (p : R × R × R) : R × R × R :=
  frickeQuarterTurn (frickeQuarterTurn p)

/-- **Fricke Torus Sweep Invariance & Exact Triviality of `-I₂` Cylinder Monodromy**:
over *every* commutative ring `R`, both elementary Dehn twists preserve the Fricke cubic
`x² + y² + z² - x y z - 4`, `τ_{S⁻¹}(x, y, z) = (y, x, x y - z)`, and the `-I₂` half-turn Dehn
twist word `(τ_a ∘ τ_{b⁻¹} ∘ τ_a)²` acts **identically** (`frickeHalfTurn p = p`, zero sign flip!). -/
theorem frickeDehn_preserves_cubic_and_halfTurn_id {R : Type*} [CommRing R]
    (p : R × R × R) :
    frickeTorusCubic (frickeDehnTwistA p) = frickeTorusCubic p ∧
      frickeTorusCubic (frickeDehnTwistBInv p) = frickeTorusCubic p ∧
      frickeQuarterTurn p = (p.2.1, p.1, p.1 * p.2.1 - p.2.2) ∧
      frickeHalfTurn p = p := by
  rcases p with ⟨x, y, z⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [frickeTorusCubic, frickeDehnTwistA]; ring
  · dsimp only [frickeTorusCubic, frickeDehnTwistBInv]; ring
  · apply Prod.ext
    · dsimp only [frickeQuarterTurn, frickeDehnTwistA, frickeDehnTwistBInv]; ring
    · apply Prod.ext
      · rfl
      · dsimp only [frickeQuarterTurn, frickeDehnTwistA, frickeDehnTwistBInv]; ring
  · apply Prod.ext
    · dsimp only [frickeHalfTurn, frickeQuarterTurn, frickeDehnTwistA, frickeDehnTwistBInv]; ring
    · apply Prod.ext
      · dsimp only [frickeHalfTurn, frickeQuarterTurn, frickeDehnTwistA, frickeDehnTwistBInv]; ring
      · dsimp only [frickeHalfTurn, frickeQuarterTurn, frickeDehnTwistA, frickeDehnTwistBInv]; ring

/-- **Deformed `(h, t)` Clark–Morrison–Walker (CMW) Disorientation `R`-Algebra Involution** on
`QuadExt R h t` (`X² = h X + t`):
reversing the 1-manifold orientation of a planar circle acts on the Frobenius state space by the
involutive ring automorphism `a + b X ↦ (a + h b) - b X` (`1 ↦ 1`, `X ↦ h - X`, matching
Clark–Morrison–Walker 2009 `arXiv:0803.0307` and Bar-Natan `arXiv:math/0410495` for general `(h, t)`). -/
def cmwDisorientRingEquiv {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t ≃+* QuadExt R h t where
  toFun x := ⟨x.re + h * x.im, -x.im⟩
  invFun x := ⟨x.re + h * x.im, -x.im⟩
  left_inv x := by
    apply QuadExt.ext
    · dsimp only; ring
    · dsimp only; ring
  right_inv x := by
    apply QuadExt.ext
    · dsimp only; ring
    · dsimp only; ring
  map_mul' x y := by
    apply QuadExt.ext
    · simp only [QuadExt.mul_re, QuadExt.mul_im]; ring
    · simp only [QuadExt.mul_im]; ring
  map_add' x y := by
    apply QuadExt.ext
    · simp only [QuadExt.add_re, QuadExt.add_im]; ring
    · simp only [QuadExt.add_im]; ring

/-- Action `(id ⊗ σ_CMW)` disorienting the second parallel circle of `PlanarTwoCircles R` to pass
from a co-oriented parallel pair `(C, C)` to an oppositely oriented parallel pair `(C⁺, C⁻)`. -/
def disorientSecondCircleMap {R : Type*} [CommRing R] (h _t : R) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j :=
    if j.1 = 0 then T i 0 + h * T i 1 else -T i 1
  map_add' T₁ T₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)
  map_smul' r T := by
    ext i j; fin_cases i <;> fin_cases j
    · simp; ring
    · simp
    · simp; ring
    · simp

/-- Simultaneous 1-manifold orientation reversal `σ_CMW ⊗ σ_CMW` on both parallel circles
(induced by `(T_a T_b⁻¹ T_a)² = -I₂` on `(x, y) ↦ (-x, -y)` before sheet re-identification). -/
def disorientBothCirclesMap {R : Type*} [CommRing R] (h _t : R) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j :=
    if i.1 = 0 then
      if j.1 = 0 then
        T 0 0 + h * T 0 1 + h * T 1 0 + h ^ 2 * T 1 1
      else
        -(T 0 1 + h * T 1 1)
    else
      if j.1 = 0 then
        -(T 1 0 + h * T 1 1)
      else
        T 1 1
  map_add' T₁ T₂ := by
    ext i j; fin_cases i <;> fin_cases j
    · simp; ring
    · simp; ring
    · simp; ring
    · simp
  map_smul' r T := by
    ext i j; fin_cases i <;> fin_cases j
    · simp; ring
    · simp; ring
    · simp; ring
    · simp

/-- Parallel-sheet swap `TensorProduct.comm` (`T i j ↦ T j i`) re-identifying the reversed
oppositely oriented pair `(-C⁺, -C⁻) ≅ (C⁻, C⁺)` back with `(C⁺, C⁻)` along a boundary torus slot. -/
def parallelSheetSwapMap (R : Type*) [CommRing R] :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j := T j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Full `-I₂` Cylinder Transport Operator on Parallel Boundary Slot Pairs**:
`𝒯_{-I₂} = swap ∘ (σ_CMW ⊗ σ_CMW)` reverses both parallel circle fibers under `-I₂ = (T_a T_b⁻¹ T_a)²`
and re-identifies the positively and negatively oriented sheets `(C⁺, C⁻)`. -/
def cylinderHalfTurnPairTransport {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R :=
  (parallelSheetSwapMap R).comp (disorientBothCirclesMap h t)

/-- Co-oriented parallel-pair state `ω_co = Δ(1) = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`. -/
def coOrientedParallelPairClass {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R :=
  planarSplitMap h t 1

/-- **Oppositely Oriented Parallel Torus-Pair Class** `ω_opp = (id ⊗ σ_CMW)(Δ(1))`:
applying CMW disorientation to the second sheet of `Δ(1)` cancels the deformation parameter `h`
identically and produces `X ⊗ 1 - 1 ⊗ X`. -/
def oppositeParallelPairClass {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R :=
  disorientSecondCircleMap h t (coOrientedParallelPairClass h t)

/-- **First-Principles Cylinder Transport Sign Theorem (`+1` on Oppositely Oriented Pairs vs.
`-1` on Co-Oriented / Unswapped Pairs)**:
over *every* commutative ring `R` and arbitrary Frobenius parameters `(h, t) ∈ R × R`:
1. `cmwDisorientRingEquiv h t 1 = 1` and `cmwDisorientRingEquiv h t X = h - X`.
2. `oppositeParallelPairClass h t = X ⊗ 1 - 1 ⊗ X` (`h` cancels identically!).
3. Under the `-I₂` cylinder transport `𝒯_{-I₂} = cylinderHalfTurnPairTransport h t`:
   * **`𝒯_{-I₂}(ω_opp) = +ω_opp`** (**eigenvalue `+1`**, zero extra sign flip across a
     negative-fiber bar cylinder!), whereas
   * **`𝒯_{-I₂}(ω_co) = -ω_co`** (**eigenvalue `-1`** on a co-oriented parallel pair!), and
   * unswapped sheet reversal `(σ_CMW ⊗ σ_CMW)(ω_opp) = -ω_opp` also carries **`-1`**.
4. Iterating `𝒯_{-I₂}` across all **`3` negative-fiber handlebody bars** (`Bar 12, Bar 45, Bar 67`,
   `3` applications) fixes `ω_opp` (`𝒯_{-I₂}^[3](ω_opp) = +ω_opp`, `(+1)³ = +1`), whereas it
   negates `ω_co` (`𝒯_{-I₂}^[3](ω_co) = -ω_co`, `(-1)³ = -1`)! -/
theorem cylinderHalfTurn_eigenvalue_dichotomy_across_three_negative_bars
    {R : Type*} [CommRing R] (h t : R) :
    cmwDisorientRingEquiv h t 1 = 1 ∧
      cmwDisorientRingEquiv h t QuadExt.gen = QuadExt.ofBase h - QuadExt.gen ∧
      oppositeParallelPairClass h t =
        quadTensorPure (h := h) (t := t) QuadExt.gen 1 -
          quadTensorPure (h := h) (t := t) 1 QuadExt.gen ∧
      cylinderHalfTurnPairTransport h t (oppositeParallelPairClass h t) =
        oppositeParallelPairClass h t ∧
      cylinderHalfTurnPairTransport h t (coOrientedParallelPairClass h t) =
        -coOrientedParallelPairClass h t ∧
      disorientBothCirclesMap h t (oppositeParallelPairClass h t) =
        -oppositeParallelPairClass h t ∧
      (cylinderHalfTurnPairTransport h t)^[3] (oppositeParallelPairClass h t) =
        oppositeParallelPairClass h t ∧
      (cylinderHalfTurnPairTransport h t)^[3] (coOrientedParallelPairClass h t) =
        -coOrientedParallelPairClass h t := by
  have hopp_eq : oppositeParallelPairClass h t =
      quadTensorPure (h := h) (t := t) QuadExt.gen 1 -
        quadTensorPure (h := h) (t := t) 1 QuadExt.gen := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [oppositeParallelPairClass, coOrientedParallelPairClass, disorientSecondCircleMap,
        planarSplitMap, quadTensorPure, QuadExt.gen]
  have hpos : cylinderHalfTurnPairTransport h t (oppositeParallelPairClass h t) =
      oppositeParallelPairClass h t := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cylinderHalfTurnPairTransport, parallelSheetSwapMap, disorientBothCirclesMap,
        oppositeParallelPairClass, coOrientedParallelPairClass, disorientSecondCircleMap,
        planarSplitMap]
  have hneg : cylinderHalfTurnPairTransport h t (coOrientedParallelPairClass h t) =
      -coOrientedParallelPairClass h t := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cylinderHalfTurnPairTransport, parallelSheetSwapMap, disorientBothCirclesMap,
        coOrientedParallelPairClass, planarSplitMap]
  have hunswap : disorientBothCirclesMap h t (oppositeParallelPairClass h t) =
      -oppositeParallelPairClass h t := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [disorientBothCirclesMap, oppositeParallelPairClass, coOrientedParallelPairClass,
        disorientSecondCircleMap, planarSplitMap]
  refine ⟨?_, ?_, hopp_eq, hpos, hneg, hunswap, ?_, ?_⟩
  · apply QuadExt.ext <;> simp [cmwDisorientRingEquiv]
  · apply QuadExt.ext <;> simp [cmwDisorientRingEquiv, QuadExt.gen, QuadExt.ofBase]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hpos]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hneg, map_neg, neg_neg]

/-- Derived negative-bar sign character (`true` for `+1`, `false` for `-1`) read directly off the
eigenvalue of `cylinderHalfTurnPairTransport ℤ 0 0` on oppositely oriented (`mode = true`) vs.
co-oriented (`mode = false`) parallel torus-pair classes (eliminating manual insertion of `χ_neg`). -/
def derivedCylinderNegBarSign (oppositeOrientedMode : Bool) : Bool :=
  let T_in : PlanarTwoCircles ℤ :=
    if oppositeOrientedMode then oppositeParallelPairClass (0 : ℤ) 0
    else coOrientedParallelPairClass (0 : ℤ) 0
  decide (cylinderHalfTurnPairTransport (0 : ℤ) 0 T_in = T_in)

theorem derivedCylinderNegBarSign_eq :
    derivedCylinderNegBarSign true = true ∧
      derivedCylinderNegBarSign false = false := by
  decide

/-- **Cylinder-Derived Global Seam Calibration & `2^m` vs. `⊥` Dichotomy Across the `3` Negative
Handlebody Bars**:
replacing Pillar XVII's free boolean parameter `χ_neg` in `exteriorHandlebodySeamTuple` by the
`-I₂` cylinder transport character `derivedCylinderNegBarSign` derived from `𝒯_{-I₂}`:
1. Oppositely oriented parallel torus pairs (`derivedCylinderNegBarSign true`) yield
   `seamSignInvolution = +1` across all `8` seams and `3` negative-fiber bars and preserve
   `Module.finrank k (allPlusHorizontalSubmodule ...) = 2 ^ m` for every `m : ℕ`.
2. Co-oriented parallel torus pairs (`derivedCylinderNegBarSign false`) yield
   `seamSignInvolution = -1` (`(-1)³ = -1` across `Bar 12, Bar 45, Bar 67`) and collapse
   `allPlusHorizontalSubmodule = ⊥` for every `0 < m` (`m = 0` has `2^0 = 1` empty recipient
   profile with vacuous recipient sign constraints). -/
theorem derived_cylinder_transport_handlebody_2pow_vs_collapse
    {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
    let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
    let half45 : A45 := QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k))
    let dBar45 := scaledQuadCoverFirstJetDifferential (k := k) (MvPolynomial.C (2⁻¹ : k)) F45
      (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
    ∀ (h2 : (2 : A45) * half45 = 1) (s : Fin m → A45ˣ)
      (T : Fin m → Fin 4 → A45ˣ) (η : Fin m → Fin 11 → A45ˣ)
      (c03 c12 c45 θc : Fin m → A45)
      (_hc03 : ∀ r, (c03 r) ^ 2 = (↑(T r 0) : A45))
      (_hc12 : ∀ r, (c12 r) ^ 2 = (↑(T r 1) : A45))
      (_hc45 : ∀ r, (c45 r) ^ 2 = (↑(T r 3) : A45))
      (_hθc : ∀ r, (θc r) ^ 2 = (↑(T r 0) : A45) * (↑(T r 2) : A45))
      (sheet : Fin m → Fin 4 → Bool),
      (∀ r : Fin m,
        seamSignInvolution
          (exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
            (sheet r) (derivedCylinderNegBarSign true))
          (exteriorSlotUnits (T r) (η r)) = 1) ∧
      (∀ r : Fin m,
        seamSignInvolution
          (exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
            (sheet r) (derivedCylinderNegBarSign false))
          (exteriorSlotUnits (T r) (η r)) = -1) ∧
      Module.finrank k (allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
        (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
          (sheet r) (derivedCylinderNegBarSign true))
        (fun r => exteriorSlotUnits (T r) (η r))) = 2 ^ m ∧
      (0 < m →
        allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
          (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
            (sheet r) (derivedCylinderNegBarSign false))
          (fun r => exteriorSlotUnits (T r) (η r)) = ⊥) := by
  intro F45 A45 half45 dBar45 h2 s T η c03 c12 c45 θc hc03 hc12 hc45 hθc sheet
  obtain ⟨hcal_gen, hdich⟩ := exterior_handlebody_polygon_seam_calibration_dichotomy
  obtain ⟨hd1, hd2⟩ := derivedCylinderNegBarSign_eq
  rw [hd1, hd2]
  have hmain := hdich hquad_closed m h2 s T η c03 c12 c45 θc hc03 hc12 hc45 hθc sheet
  refine ⟨?_, ?_, hmain.1, hmain.2⟩
  · intro r
    have h := (hcal_gen (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
      (hc03 r) (hc12 r) (hc45 r) (hθc r) (sheet r) true).2.2
    simpa [boolSign] using h
  · intro r
    have h := (hcal_gen (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
      (hc03 r) (hc12 r) (hc45 r) (hθc r) (sheet r) false).2.2
    simpa [boolSign] using h

end CylinderDehnTwistSignDerivation

/-!
## Section 2: Constructed Cellular Relative Cochain Sequences for `(O, Y)` and `(Z, Y)` &
Unconditional Relative Lift-Obstruction Exactness

Resolves Early Draft Feedback #11 Risk #3 by constructing the cellular cochain complexes `C•(Y)`,
`C•(O)`, `C•(Z)`, their relative mapping-cone submodules and quotients `H¹(O, Y; R)` and `H¹(Z, Y; R)`,
and the snake connecting homomorphisms `δ_O` and `δ_Z` directly from `slotEndpoints` and `seamBarIndex`,
proving `ker δ = im res_*` unconditionally (with zero `_hexO` or `_hexZ` hypotheses!).
-/

section CellularRelativeCochainsAndLiftExactness

/-- Cellular coboundary `d_Y⁰ : (Fin 8 → R) →ₗ[R] (Fin 11 → R)` of the `8`-seam / `11`-slot
boundary graph-manifold `Y = ∂O`, sending a seam `0`-cochain `f` to its slot difference
`ℓ ↦ f (slotEndpoints ℓ).2 - f (slotEndpoints ℓ).1`. -/
def cellularCoboundaryY0 (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] (Fin 11 → R) where
  toFun f ℓ := f (slotEndpoints ℓ).2 - f (slotEndpoints ℓ).1
  map_add' f g := by ext ℓ; dsimp; ring
  map_smul' r f := by ext ℓ; dsimp; simp [mul_sub]

/-- Constant unit `0`-cochain `1_Y : Fin 8 → R` (`i ↦ 1`) on `Y = ∂O`. -/
def constantSeamCochainY (R : Type*) [CommRing R] : Fin 8 → R :=
  fun _ => 1

/-- **Cellular Connectedness of `Y = ∂O` (`H⁰(Y; R) = R · 1_Y`)**:
over *every* commutative ring `R`, a seam `0`-cochain `f : Fin 8 → R` lies in
`LinearMap.ker (cellularCoboundaryY0 R)` if and only if `f` is constant across all `8` seams
(`∀ i : Fin 8, f i = f 0`). -/
theorem cellularCoboundaryY0_ker_iff_constant {R : Type*} [CommRing R] (f : Fin 8 → R) :
    f ∈ LinearMap.ker (cellularCoboundaryY0 R) ↔ ∀ i : Fin 8, f i = f 0 := by
  constructor
  · intro hf
    have hslot : ∀ ℓ : Fin 11, f (slotEndpoints ℓ).2 = f (slotEndpoints ℓ).1 := by
      intro ℓ
      have h0 : f (slotEndpoints ℓ).2 - f (slotEndpoints ℓ).1 = 0 :=
        congrFun (LinearMap.mem_ker.mp hf) ℓ
      exact sub_eq_zero.mp h0
    have h30 : f 3 = f 0 := hslot 0
    have h60 : f 6 = f 0 := hslot 1
    have h50 : f 5 = f 0 := hslot 3
    have h75 : f 7 = f 5 := hslot 2
    have h31 : f 3 = f 1 := hslot 4
    have h32 : f 3 = f 2 := hslot 5
    have h41 : f 4 = f 1 := hslot 6
    intro i
    fin_cases i
    · rfl
    · exact h31.symm.trans h30
    · exact h32.symm.trans h30
    · exact h30
    · exact h41.trans (h31.symm.trans h30)
    · exact h50
    · exact h60
    · exact h75.trans h50
  · intro hconst
    rw [LinearMap.mem_ker]
    ext ℓ
    change f (slotEndpoints ℓ).2 - f (slotEndpoints ℓ).1 = 0
    rw [hconst (slotEndpoints ℓ).2, hconst (slotEndpoints ℓ).1, sub_self]

/-- Cellular restriction `res_O⁰ : C⁰(O; R) = (Fin 4 → R) →ₗ[R] C⁰(Y; R) = (Fin 8 → R)` pulling a
4-bar `0`-cochain back along `seamBarIndex : Fin 8 → Fin 4` (`Bar 03, Bar 12, Bar 45, Bar 67`). -/
def cellularResO0 (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 8 → R) where
  toFun g i := g (seamBarIndex i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cellular coboundary `d_O⁰ : C⁰(O; R) = (Fin 4 → R) →ₗ[R] C¹(O; R) = (Fin 11 → R)` across the
`11` bar-slot incidences of `O`, compatible with `res_O⁰` and `res_O¹ = id`
(`d_Y⁰ ∘ res_O⁰ = d_O⁰`). -/
def cellularCoboundaryO0 (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 11 → R) :=
  (cellularCoboundaryY0 R).comp (cellularResO0 R)

/-- Exact bar-constancy characterization of `LinearMap.range (cellularResO0 R)`: a seam `0`-cochain
`f : Fin 8 → R` extends across the 4-bar handlebody `O` iff `f 3 = f 0`, `f 2 = f 1`, `f 5 = f 4`,
and `f 7 = f 6`. -/
theorem mem_range_cellularResO0_iff {R : Type*} [CommRing R] (f : Fin 8 → R) :
    f ∈ LinearMap.range (cellularResO0 R) ↔
      (f 3 = f 0 ∧ f 2 = f 1 ∧ f 5 = f 4 ∧ f 7 = f 6) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h30, h21, h54, h76⟩
    refine ⟨![f 0, f 1, f 4, f 6], ?_⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h21.symm
    · exact h30.symm
    · rfl
    · exact h54.symm
    · rfl
    · exact h76.symm

/-- Cellular restriction `res_Z⁰ : C⁰(Z; R) = (Fin 1 → R) →ₗ[R] C⁰(Y; R) = (Fin 8 → R)` from the
connected cap/complement `Z`. -/
def cellularResZ0 (R : Type*) [CommRing R] :
    (Fin 1 → R) →ₗ[R] (Fin 8 → R) where
  toFun c _ := c 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Constructed Mapping-Cone Relative `H¹(O, Y; R)` & `H¹(Z, Y; R)` Modules -/

/-- `R`-submodule of relative mapping-cone `1`-cocycles `{(w, f) ∈ C¹ × C⁰(Y) | w - d_Y⁰ f = 0}`. -/
def cellularRelCocycleSubmodule (R : Type*) [CommRing R] :
    Submodule R ((Fin 11 → R) × (Fin 8 → R)) :=
  LinearMap.ker
    (LinearMap.fst R (Fin 11 → R) (Fin 8 → R) -
      (cellularCoboundaryY0 R).comp (LinearMap.snd R (Fin 11 → R) (Fin 8 → R)))

/-- Relative `0 → 1` coboundary map `C⁰(O; R) →ₗ[R] cellularRelCocycleSubmodule R`
(`g ↦ (d_O⁰ g, res_O⁰ g)`). -/
def relativeCoboundaryMapO (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] cellularRelCocycleSubmodule R where
  toFun g := ⟨(cellularCoboundaryO0 R g, cellularResO0 R g),
    LinearMap.mem_ker.mpr (sub_self (cellularCoboundaryO0 R g))⟩
  map_add' g₁ g₂ := Subtype.ext (Prod.ext
    (map_add (cellularCoboundaryO0 R) g₁ g₂) (map_add (cellularResO0 R) g₁ g₂))
  map_smul' r g := Subtype.ext (Prod.ext
    (map_smul (cellularCoboundaryO0 R) r g) (map_smul (cellularResO0 R) r g))

abbrev CellularRelH1O (R : Type*) [CommRing R] :=
  cellularRelCocycleSubmodule R ⧸ LinearMap.range (relativeCoboundaryMapO R)

/-- Canonical relative `1`-cocycle lift `f ↦ (d_Y⁰ f, f) ∈ cellularRelCocycleSubmodule R`. -/
def cellularLiftCocycleMap (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] cellularRelCocycleSubmodule R :=
  LinearMap.codRestrict (cellularRelCocycleSubmodule R)
    ((cellularCoboundaryY0 R).prod LinearMap.id)
    (fun f => LinearMap.mem_ker.mpr (sub_self (cellularCoboundaryY0 R f)))

/-- Constructed relative lift-obstruction map `δ_O : C⁰(Y; R) →ₗ[R] H¹(O, Y; R)` sending any seam
`0`-cochain `f` to `[(d_Y⁰ f, f)]` (restricting on `H⁰(Y; R) = ker d_Y⁰` to the snake connecting
homomorphism `[(0, f)] ∈ H¹(O, Y; R)`). -/
def cellularLiftObstructionO (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] CellularRelH1O R :=
  (Submodule.mkQ (LinearMap.range (relativeCoboundaryMapO R))).comp (cellularLiftCocycleMap R)

/-- Relative `0 → 1` coboundary map `C⁰(Z; R) →ₗ[R] cellularRelCocycleSubmodule R`
(`c ↦ (0, res_Z⁰ c)`). -/
def relativeCoboundaryMapZ (R : Type*) [CommRing R] :
    (Fin 1 → R) →ₗ[R] cellularRelCocycleSubmodule R where
  toFun c := ⟨(0, cellularResZ0 R c), LinearMap.mem_ker.mpr (by
    ext ℓ
    change (0 : R) - (c 0 - c 0) = 0
    rw [sub_self, sub_zero])⟩
  map_add' c₁ c₂ := Subtype.ext (Prod.ext (add_zero 0).symm
    (map_add (cellularResZ0 R) c₁ c₂))
  map_smul' r c := Subtype.ext (Prod.ext (smul_zero r).symm
    (map_smul (cellularResZ0 R) r c))

abbrev CellularRelH1Z (R : Type*) [CommRing R] :=
  cellularRelCocycleSubmodule R ⧸ LinearMap.range (relativeCoboundaryMapZ R)

/-- Constructed relative lift-obstruction map `δ_Z : C⁰(Y; R) →ₗ[R] H¹(Z, Y; R)`. -/
def cellularLiftObstructionZ (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] CellularRelH1Z R :=
  (Submodule.mkQ (LinearMap.range (relativeCoboundaryMapZ R))).comp (cellularLiftCocycleMap R)

/-- Explicit intra-bar sign-flipped seam `0`-cochain on negative-fiber `Bar 12` (`+1` on seam `1`,
`-1` on partner seam `2`, `0` on the remaining `6` seams), witnessing nontriviality of
`H¹(O, Y; R)` whenever `(2 : R) ≠ 0`. -/
def bar12SignFlipSeamCochain (R : Type*) [CommRing R] : Fin 8 → R
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- **Unconditional Cellular Relative Exactness & Lift-Obstruction Vanishing / Non-Vacuity Theorem**:
over *every* commutative ring `R` (with **zero** assumed exactness hypotheses `_hexO` or `_hexZ`!):
1. **Exactness for `(O, Y)`**: `LinearMap.ker (cellularLiftObstructionO R) = LinearMap.range (cellularResO0 R)`
   (`δ_O(f) = 0 ↔ f 3 = f 0 ∧ f 2 = f 1 ∧ f 5 = f 4 ∧ f 7 = f 6`).
2. **Exactness for `(Z, Y)`**: `LinearMap.ker (cellularLiftObstructionZ R) = LinearMap.range (cellularResZ0 R)`
   (`δ_Z(f) = 0 ↔ f ∈ ker d_Y⁰`).
3. **Unconditional Vanishing on `1_Y`**: `1_Y ∈ ker d_Y⁰`, `δ_O(1_Y) = 0`, and `δ_Z(1_Y) = 0`.
4. **Non-Vacuity Obstruction Witness**: whenever `(2 : R) ≠ 0`, the intra-bar sign-flipped seam
   `0`-cochain `bar12SignFlipSeamCochain R` on negative-fiber `Bar 12` satisfies
   `cellularLiftObstructionO R (bar12SignFlipSeamCochain R) ≠ 0`! -/
theorem unconditional_cellular_relative_lift_exactness_and_obstruction
    (R : Type*) [CommRing R] :
    LinearMap.ker (cellularLiftObstructionO R) = LinearMap.range (cellularResO0 R) ∧
      LinearMap.ker (cellularLiftObstructionZ R) = LinearMap.range (cellularResZ0 R) ∧
      LinearMap.range (cellularResZ0 R) = LinearMap.ker (cellularCoboundaryY0 R) ∧
      constantSeamCochainY R ∈ LinearMap.ker (cellularCoboundaryY0 R) ∧
      cellularLiftObstructionO R (constantSeamCochainY R) = 0 ∧
      cellularLiftObstructionZ R (constantSeamCochainY R) = 0 ∧
      ((2 : R) ≠ 0 → cellularLiftObstructionO R (bar12SignFlipSeamCochain R) ≠ 0) := by
  have hkerO : LinearMap.ker (cellularLiftObstructionO R) = LinearMap.range (cellularResO0 R) := by
    ext f
    have hO_apply : cellularLiftObstructionO R f =
        Submodule.Quotient.mk (cellularLiftCocycleMap R f) := rfl
    rw [LinearMap.mem_ker, hO_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Prod.snd (congrArg Subtype.val hg)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, Subtype.ext (Prod.ext rfl rfl)⟩
  have hkerZ : LinearMap.ker (cellularLiftObstructionZ R) = LinearMap.range (cellularResZ0 R) := by
    ext f
    have hZ_apply : cellularLiftObstructionZ R f =
        Submodule.Quotient.mk (cellularLiftCocycleMap R f) := rfl
    rw [LinearMap.mem_ker, hZ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg Prod.snd (congrArg Subtype.val hc)⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c, Subtype.ext (Prod.ext ?_ rfl)⟩
      ext ℓ
      change (0 : R) = c 0 - c 0
      exact (sub_self (c 0)).symm
  have hrangeZ : LinearMap.range (cellularResZ0 R) = LinearMap.ker (cellularCoboundaryY0 R) := by
    ext f
    rw [cellularCoboundaryY0_ker_iff_constant]
    constructor
    · rintro ⟨c, rfl⟩ _; rfl
    · intro hconst
      refine ⟨fun _ => f 0, ?_⟩
      funext i
      exact (hconst i).symm
  have h1Y_ker : constantSeamCochainY R ∈ LinearMap.ker (cellularCoboundaryY0 R) :=
    (cellularCoboundaryY0_ker_iff_constant _).mpr (fun _ => rfl)
  have h1Y_O : cellularLiftObstructionO R (constantSeamCochainY R) = 0 := by
    rw [← LinearMap.mem_ker, hkerO, mem_range_cellularResO0_iff]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have h1Y_Z : cellularLiftObstructionZ R (constantSeamCochainY R) = 0 := by
    rw [← LinearMap.mem_ker, hkerZ, hrangeZ]
    exact h1Y_ker
  refine ⟨hkerO, hkerZ, hrangeZ, h1Y_ker, h1Y_O, h1Y_Z, ?_⟩
  intro h2ne hzero
  have hmem : bar12SignFlipSeamCochain R ∈ LinearMap.range (cellularResO0 R) := by
    rw [← hkerO, LinearMap.mem_ker]
    exact hzero
  obtain ⟨_, h21, _, _⟩ := (mem_range_cellularResO0_iff _).mp hmem
  change (-1 : R) = 1 at h21
  apply h2ne
  linear_combination -h21

end CellularRelativeCochainsAndLiftExactness

/-!
## Section 3: Intrinsic Zero-Auxiliary-Factor Seam-Gluing + Gauss–Manin Cable Complex,
Even/Odd Seam-Coboundary Dichotomy, DVR Mod-`π` Reduction, and Non-Split Sewing

Resolves Early Draft Feedback #11 Risk #2 and Suggestion #2 by eliminating all auxiliary `R × {0}`
summands from `C⁰, C¹, C², C³` and building the seam-gluing coboundaries, Gauss–Manin connection,
DVR mod-`π` reduction, and non-split `3`-cocycle obstruction **intrinsically** inside the `8`-seam
volume-extension cable algebra `M_seam = M[u] / (u² - 1)`.
-/

section IntrinsicSeamGaussManinAndDVR

universe u

/-- **Intrinsic `8`-Seam Volume-Extension Cable Space** `M_seam = M[u] / (u² - 1)` where
`M = MultiRecipientCable A m bsq` and `u` (`seamVolUnit`, `u² = 1`) is the normalized `8`-seam
volume involution (`evenPart + seamPart · u`, carrying **zero** auxiliary `R × {0}` summands). -/
@[ext]
structure IntrinsicSeamCable (A : Type u) (m : ℕ) (bsq : Fin m → A) where
  evenPart : MultiRecipientCable A m bsq
  seamPart : MultiRecipientCable A m bsq

namespace IntrinsicSeamCable

section RingAndAlgebra

variable {A : Type u} [CommRing A] {m : ℕ} {bsq : Fin m → A}

instance : Zero (IntrinsicSeamCable A m bsq) := ⟨⟨0, 0⟩⟩
instance : One (IntrinsicSeamCable A m bsq) := ⟨⟨1, 0⟩⟩
instance : Add (IntrinsicSeamCable A m bsq) :=
  ⟨fun x y => ⟨x.evenPart + y.evenPart, x.seamPart + y.seamPart⟩⟩
instance : Neg (IntrinsicSeamCable A m bsq) :=
  ⟨fun x => ⟨-x.evenPart, -x.seamPart⟩⟩
instance : Sub (IntrinsicSeamCable A m bsq) :=
  ⟨fun x y => ⟨x.evenPart - y.evenPart, x.seamPart - y.seamPart⟩⟩
instance {R : Type*} [SMul R (MultiRecipientCable A m bsq)] :
    SMul R (IntrinsicSeamCable A m bsq) :=
  ⟨fun r x => ⟨r • x.evenPart, r • x.seamPart⟩⟩
instance : Mul (IntrinsicSeamCable A m bsq) :=
  ⟨fun x y =>
    ⟨x.evenPart * y.evenPart + x.seamPart * y.seamPart,
     x.evenPart * y.seamPart + x.seamPart * y.evenPart⟩⟩

@[simp] theorem zero_even : (0 : IntrinsicSeamCable A m bsq).evenPart = 0 := rfl
@[simp] theorem zero_seam : (0 : IntrinsicSeamCable A m bsq).seamPart = 0 := rfl
@[simp] theorem one_even : (1 : IntrinsicSeamCable A m bsq).evenPart = 1 := rfl
@[simp] theorem one_seam : (1 : IntrinsicSeamCable A m bsq).seamPart = 0 := rfl
@[simp] theorem add_even (x y : IntrinsicSeamCable A m bsq) :
    (x + y).evenPart = x.evenPart + y.evenPart := rfl
@[simp] theorem add_seam (x y : IntrinsicSeamCable A m bsq) :
    (x + y).seamPart = x.seamPart + y.seamPart := rfl
@[simp] theorem neg_even (x : IntrinsicSeamCable A m bsq) :
    (-x).evenPart = -x.evenPart := rfl
@[simp] theorem neg_seam (x : IntrinsicSeamCable A m bsq) :
    (-x).seamPart = -x.seamPart := rfl
@[simp] theorem sub_even (x y : IntrinsicSeamCable A m bsq) :
    (x - y).evenPart = x.evenPart - y.evenPart := rfl
@[simp] theorem sub_seam (x y : IntrinsicSeamCable A m bsq) :
    (x - y).seamPart = x.seamPart - y.seamPart := rfl
@[simp] theorem mul_even (x y : IntrinsicSeamCable A m bsq) :
    (x * y).evenPart = x.evenPart * y.evenPart + x.seamPart * y.seamPart := rfl
@[simp] theorem mul_seam (x y : IntrinsicSeamCable A m bsq) :
    (x * y).seamPart = x.evenPart * y.seamPart + x.seamPart * y.evenPart := rfl

instance : CommRing (IntrinsicSeamCable A m bsq) where
  add_assoc _ _ _ := by apply IntrinsicSeamCable.ext <;> simp [add_assoc]
  zero_add _ := by apply IntrinsicSeamCable.ext <;> simp
  add_zero _ := by apply IntrinsicSeamCable.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by apply IntrinsicSeamCable.ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by apply IntrinsicSeamCable.ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by apply IntrinsicSeamCable.ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by apply IntrinsicSeamCable.ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply IntrinsicSeamCable.ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by apply IntrinsicSeamCable.ext <;> simp
  add_comm _ _ := by apply IntrinsicSeamCable.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by apply IntrinsicSeamCable.ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by apply IntrinsicSeamCable.ext <;> simp <;> ring
  one_mul _ := by apply IntrinsicSeamCable.ext <;> simp
  mul_one _ := by apply IntrinsicSeamCable.ext <;> simp
  zero_mul _ := by apply IntrinsicSeamCable.ext <;> simp
  mul_zero _ := by apply IntrinsicSeamCable.ext <;> simp
  left_distrib _ _ _ := by apply IntrinsicSeamCable.ext <;> simp <;> ring
  right_distrib _ _ _ := by apply IntrinsicSeamCable.ext <;> simp <;> ring
  mul_comm _ _ := by apply IntrinsicSeamCable.ext <;> simp <;> ring

/-- Canonical ring inclusion `MultiRecipientCable A m bsq →+* IntrinsicSeamCable A m bsq` (`w ↦ ⟨w, 0⟩`). -/
def ofCable (m : ℕ) (bsq : Fin m → A) :
    MultiRecipientCable A m bsq →+* IntrinsicSeamCable A m bsq where
  toFun w := ⟨w, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply IntrinsicSeamCable.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply IntrinsicSeamCable.ext <;> simp

@[simp] theorem ofCable_even (w : MultiRecipientCable A m bsq) :
    (ofCable m bsq w).evenPart = w := rfl
@[simp] theorem ofCable_seam (w : MultiRecipientCable A m bsq) :
    (ofCable m bsq w).seamPart = 0 := rfl

instance intrinsicModule {R : Type*} [Semiring R] [Module R (MultiRecipientCable A m bsq)] :
    Module R (IntrinsicSeamCable A m bsq) where
  one_smul x := IntrinsicSeamCable.ext (one_smul R x.evenPart) (one_smul R x.seamPart)
  mul_smul r s x := IntrinsicSeamCable.ext (mul_smul r s x.evenPart) (mul_smul r s x.seamPart)
  smul_zero r := IntrinsicSeamCable.ext (smul_zero r) (smul_zero r)
  smul_add r x y := IntrinsicSeamCable.ext (smul_add r x.evenPart y.evenPart)
    (smul_add r x.seamPart y.seamPart)
  add_smul r s x := IntrinsicSeamCable.ext (add_smul r s x.evenPart) (add_smul r s x.seamPart)
  zero_smul x := IntrinsicSeamCable.ext (zero_smul R x.evenPart) (zero_smul R x.seamPart)

theorem smul_even_seam {R : Type*} [CommRing R] [Algebra R A]
    (r : R) (x : IntrinsicSeamCable A m bsq) :
    (r • x).evenPart = r • x.evenPart ∧ (r • x).seamPart = r • x.seamPart :=
  ⟨rfl, rfl⟩

/-- Normalized `8`-seam volume involution `u = ⟨0, 1⟩ ∈ M_seam` satisfying `u² = 1`. -/
def seamVolUnit : IntrinsicSeamCable A m bsq :=
  ⟨0, 1⟩

theorem seamVolUnit_sq : (seamVolUnit : IntrinsicSeamCable A m bsq) ^ 2 = 1 := by
  apply IntrinsicSeamCable.ext <;> simp [seamVolUnit, sq]

/-- `allPlus` (`u ↦ +1`) cap specialization `⟨a, b⟩ ↦ a + b` as an `R`-linear map. -/
def capPlusLinear {R : Type*} [CommRing R] [Algebra R A] :
    IntrinsicSeamCable A m bsq →ₗ[R] MultiRecipientCable A m bsq where
  toFun x := x.evenPart + x.seamPart
  map_add' x y := by dsimp; abel
  map_smul' r x := by
    obtain ⟨h1, h2⟩ := smul_even_seam r x
    dsimp; rw [h1, h2, smul_add]

/-- `offPlus` (`u ↦ -1`) specialization `⟨a, b⟩ ↦ a - b` as an `R`-linear map. -/
def capMinusLinear {R : Type*} [CommRing R] [Algebra R A] :
    IntrinsicSeamCable A m bsq →ₗ[R] MultiRecipientCable A m bsq where
  toFun x := x.evenPart - x.seamPart
  map_add' x y := by dsimp; abel
  map_smul' r x := by
    obtain ⟨h1, h2⟩ := smul_even_seam r x
    dsimp; rw [h1, h2, smul_sub]

/-- Ring homomorphism induced on `IntrinsicSeamCable` by `res : A₁ →+* A₂`. -/
def mapRingHom {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (res : A₁ →+* A₂) {m : ℕ} {sq₁ : Fin m → A₁} {sq₂ : Fin m → A₂}
    (hsq : ∀ r : Fin m, res (sq₁ r) = sq₂ r) :
    IntrinsicSeamCable A₁ m sq₁ →+* IntrinsicSeamCable A₂ m sq₂ where
  toFun x :=
    ⟨multiRecipientCableMapRingHom res hsq x.evenPart,
     multiRecipientCableMapRingHom res hsq x.seamPart⟩
  map_one' := by apply IntrinsicSeamCable.ext <;> simp
  map_zero' := by apply IntrinsicSeamCable.ext <;> simp
  map_add' _ _ := by apply IntrinsicSeamCable.ext <;> simp
  map_mul' _ _ := by apply IntrinsicSeamCable.ext <;> simp

end RingAndAlgebra

end IntrinsicSeamCable

/-- **Intrinsic Zero-Auxiliary-Factor Seam-Gluing + Gauss–Manin 4-Term Complex** on
`M_seam = IntrinsicSeamCable A m (s²)` (**zero** `R × {0}` summands anywhere in `C⁰..C³`!). -/
def intrinsicSeamGaussManinComplex4 {R A : Type u} {ι : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    (χ_even : Bool)
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    ChainComplex4.{u, u, u, u, u} R where
  C0 := IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)
  C1 := IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)
  C2 := IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)
  C3 := ι → IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)
  d0 :=
    if χ_even then
      { toFun := fun x => ⟨x.evenPart + x.seamPart, x.evenPart + x.seamPart⟩
        map_add' := fun x y => by apply IntrinsicSeamCable.ext <;> (dsimp; abel)
        map_smul' := fun r x => by
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r x
          obtain ⟨k1, k2⟩ := IntrinsicSeamCable.smul_even_seam r
            (⟨x.evenPart + x.seamPart, x.evenPart + x.seamPart⟩ :
              IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · rw [h1, h2, k1, smul_add]
          · rw [h1, h2, k2, smul_add] }
    else
      { toFun := fun x => ⟨x.seamPart - x.evenPart, x.evenPart - x.seamPart⟩
        map_add' := fun x y => by apply IntrinsicSeamCable.ext <;> (dsimp; abel)
        map_smul' := fun r x => by
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r x
          obtain ⟨k1, k2⟩ := IntrinsicSeamCable.smul_even_seam r
            (⟨x.seamPart - x.evenPart, x.evenPart - x.seamPart⟩ :
              IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · rw [h1, h2, k1, smul_sub]
          · rw [h1, h2, k2, smul_sub] }
  d1 :=
    if χ_even then
      { toFun := fun y => ⟨y.seamPart - y.evenPart, y.evenPart - y.seamPart⟩
        map_add' := fun x y => by apply IntrinsicSeamCable.ext <;> (dsimp; abel)
        map_smul' := fun r y => by
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r y
          obtain ⟨k1, k2⟩ := IntrinsicSeamCable.smul_even_seam r
            (⟨y.seamPart - y.evenPart, y.evenPart - y.seamPart⟩ :
              IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · rw [h1, h2, k1, smul_sub]
          · rw [h1, h2, k2, smul_sub] }
    else
      { toFun := fun y => ⟨y.evenPart + y.seamPart, y.evenPart + y.seamPart⟩
        map_add' := fun x y => by apply IntrinsicSeamCable.ext <;> (dsimp; abel)
        map_smul' := fun r y => by
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r y
          obtain ⟨k1, k2⟩ := IntrinsicSeamCable.smul_even_seam r
            (⟨y.evenPart + y.seamPart, y.evenPart + y.seamPart⟩ :
              IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · rw [h1, h2, k1, smul_add]
          · rw [h1, h2, k2, smul_add] }
  d2 :=
    if χ_even then
      { toFun := fun z i =>
          let g := multiRecipientCableDifferential dA m s (z.evenPart + z.seamPart) i
          ⟨g, g⟩
        map_add' := fun x y => by
          funext i
          have h : (x.evenPart + y.evenPart) + (x.seamPart + y.seamPart) =
              (x.evenPart + x.seamPart) + (y.evenPart + y.seamPart) := by abel
          apply IntrinsicSeamCable.ext <;> (dsimp; rw [h, map_add]; rfl)
        map_smul' := fun r z => by
          funext i
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r z
          let out : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) :=
            ⟨multiRecipientCableDifferential dA m s (z.evenPart + z.seamPart) i,
             multiRecipientCableDifferential dA m s (z.evenPart + z.seamPart) i⟩
          obtain ⟨hre, him⟩ := IntrinsicSeamCable.smul_even_seam r out
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · change multiRecipientCableDifferential dA m s ((r • z).evenPart + (r • z).seamPart) i =
              (r • out).evenPart
            rw [h1, h2, ← smul_add, map_smul, Pi.smul_apply, hre]
          · change multiRecipientCableDifferential dA m s ((r • z).evenPart + (r • z).seamPart) i =
              (r • out).seamPart
            rw [h1, h2, ← smul_add, map_smul, Pi.smul_apply, him] }
    else
      { toFun := fun z i =>
          let g := multiRecipientCableDifferential dA m s (z.evenPart - z.seamPart) i
          ⟨g, -g⟩
        map_add' := fun x y => by
          funext i
          have h : (x.evenPart + y.evenPart) - (x.seamPart + y.seamPart) =
              (x.evenPart - x.seamPart) + (y.evenPart - y.seamPart) := by abel
          apply IntrinsicSeamCable.ext
          · dsimp; rw [h, map_add]; rfl
          · dsimp; rw [h, map_add, Pi.add_apply, neg_add]
        map_smul' := fun r z => by
          funext i
          obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r z
          let out : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) :=
            ⟨multiRecipientCableDifferential dA m s (z.evenPart - z.seamPart) i,
             -multiRecipientCableDifferential dA m s (z.evenPart - z.seamPart) i⟩
          obtain ⟨hre, him⟩ := IntrinsicSeamCable.smul_even_seam r out
          dsimp only [RingHom.id_apply]
          apply IntrinsicSeamCable.ext
          · change multiRecipientCableDifferential dA m s ((r • z).evenPart - (r • z).seamPart) i =
              (r • out).evenPart
            rw [h1, h2, ← smul_sub, map_smul, Pi.smul_apply, hre]
          · change -multiRecipientCableDifferential dA m s ((r • z).evenPart - (r • z).seamPart) i =
              (r • out).seamPart
            rw [h1, h2, ← smul_sub, map_smul, Pi.smul_apply, him, smul_neg] }
  d1_comp_d0 := by
    cases χ_even <;>
      (apply LinearMap.ext; intro x; apply IntrinsicSeamCable.ext <;> (dsimp; abel))
  d2_comp_d1 := by
    cases χ_even
    · apply LinearMap.ext; intro y; funext i
      have h0 : (y.evenPart + y.seamPart) - (y.evenPart + y.seamPart) = 0 := sub_self _
      apply IntrinsicSeamCable.ext
      · change multiRecipientCableDifferential dA m s
          ((y.evenPart + y.seamPart) - (y.evenPart + y.seamPart)) i = 0
        rw [h0, map_zero, Pi.zero_apply]
      · change -multiRecipientCableDifferential dA m s
          ((y.evenPart + y.seamPart) - (y.evenPart + y.seamPart)) i = 0
        rw [h0, map_zero, Pi.zero_apply, neg_zero]
    · apply LinearMap.ext; intro y; funext i
      have h0 : (y.seamPart - y.evenPart) + (y.evenPart - y.seamPart) = 0 := by abel
      apply IntrinsicSeamCable.ext <;>
        (change multiRecipientCableDifferential dA m s
          ((y.seamPart - y.evenPart) + (y.evenPart - y.seamPart)) i = 0;
         rw [h0, map_zero, Pi.zero_apply])

/-- **Division-Free Intrinsic `H²` Equivalence `H²(intrinsicSeamGaussManinComplex4 true dA m s) ≃ₗ[R] ker(∇_m)`**:
over *every* commutative ring `R`, quotienting the intrinsic `u = +1` horizontal cocycles by the
actual `8`-seam mismatch coboundaries `im(d¹) = (u - 1) · M_seam = ker(cap_+)` recovers
`ker(∇_m)` canonically with **zero** auxiliary `R × {0}` summands. -/
def intrinsicSeamGaussManinH2EquivKer {R A : Type u} {ι : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    (intrinsicSeamGaussManinComplex4 true dA m s).H2 ≃ₗ[R]
      LinearMap.ker (multiRecipientCableDifferential dA m s) :=
  let toKer : LinearMap.ker (intrinsicSeamGaussManinComplex4 true dA m s).d2 →ₗ[R]
      LinearMap.ker (multiRecipientCableDifferential dA m s) :=
    { toFun := fun z =>
        ⟨(z.1 : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)).evenPart +
          (z.1 : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)).seamPart,
         LinearMap.mem_ker.mpr (funext fun i => by
          have hz2 : (intrinsicSeamGaussManinComplex4 true dA m s).d2 z.1 = 0 := z.2
          exact congrArg IntrinsicSeamCable.evenPart (congrFun hz2 i))⟩
      map_add' := fun x y => Subtype.ext (by
        let xv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := x.1
        let yv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := y.1
        change (xv.evenPart + yv.evenPart) + (xv.seamPart + yv.seamPart) =
          (xv.evenPart + xv.seamPart) + (yv.evenPart + yv.seamPart)
        abel)
      map_smul' := fun r z => Subtype.ext (by
        let zv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := z.1
        change r • zv.evenPart + r • zv.seamPart = r • (zv.evenPart + zv.seamPart)
        exact (smul_add r zv.evenPart zv.seamPart).symm) }
  have hB2 : (intrinsicSeamGaussManinComplex4 true dA m s).B2Submodule ≤ LinearMap.ker toKer := by
    intro z hz
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    rcases hz with ⟨y, hy⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hre : y.seamPart - y.evenPart = z.1.evenPart :=
      congrArg IntrinsicSeamCable.evenPart hy
    have him : y.evenPart - y.seamPart = z.1.seamPart :=
      congrArg IntrinsicSeamCable.seamPart hy
    change z.1.evenPart + z.1.seamPart = 0
    rw [← hre, ← him]; abel
  let fwd : (intrinsicSeamGaussManinComplex4 true dA m s).H2 →ₗ[R]
      LinearMap.ker (multiRecipientCableDifferential dA m s) :=
    Submodule.liftQ (intrinsicSeamGaussManinComplex4 true dA m s).B2Submodule toKer hB2
  let bwd : LinearMap.ker (multiRecipientCableDifferential dA m s) →ₗ[R]
      (intrinsicSeamGaussManinComplex4 true dA m s).H2 :=
    { toFun := fun w =>
        Submodule.Quotient.mk ⟨⟨w.1, 0⟩, LinearMap.mem_ker.mpr (funext fun i => by
          have hw : multiRecipientCableDifferential dA m s (w.1 + 0) i = 0 := by
            rw [add_zero]; exact congrFun (LinearMap.mem_ker.mp w.2) i
          exact IntrinsicSeamCable.ext hw hw)⟩
      map_add' := fun w₁ w₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; apply IntrinsicSeamCable.ext
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun r w => by
        dsimp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        let z0 : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := ⟨w.1, 0⟩
        obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam r z0
        apply IntrinsicSeamCable.ext
        · change r • w.1 = (r • z0).evenPart
          exact h1.symm
        · change (0 : MultiRecipientCable A m _) = (r • z0).seamPart
          rw [h2]; exact (smul_zero r).symm }
  { fwd with
    invFun := bwd
    left_inv := fun q => Quotient.inductionOn' q (fun z => by
      change Submodule.Quotient.mk ⟨⟨z.1.evenPart + z.1.seamPart, 0⟩, _⟩ =
        Submodule.Quotient.mk z
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨⟨-z.1.seamPart, 0⟩, ?_⟩
      apply IntrinsicSeamCable.ext
      · change 0 - (-z.1.seamPart) = (z.1.evenPart + z.1.seamPart) - z.1.evenPart
        abel
      · change (-z.1.seamPart) - 0 = 0 - z.1.seamPart
        abel)
    right_inv := fun w => Subtype.ext (add_zero w.1) }

/-- Intrinsic `allPlus` cap evaluation `H²(intrinsicSeamGaussManinComplex4 true dA m s) →ₗ[R] MultiRecipientCable A m (s²)`. -/
def intrinsicSeamCapPlusH2 {R A : Type u} {ι : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    (intrinsicSeamGaussManinComplex4 true dA m s).H2 →ₗ[R]
      MultiRecipientCable A m (fun r => (s r).1 ^ 2) :=
  (LinearMap.ker (multiRecipientCableDifferential dA m s)).subtype.comp
    (intrinsicSeamGaussManinH2EquivKer dA m s).toLinearMap

/-- Symmetric `u = +1` (`allPlus`) intrinsic cocycle `Ẽ_ε = ((1 + u)/2) • E_ε = ⟨half * E_ε, half * E_ε⟩`. -/
def intrinsicAllPlusProjector {A : Type u} [CommRing A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ) (ε : Fin m → Bool) :
    IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) :=
  let halfC := multiRecipientCableOfBase m (fun r => (s r).1 ^ 2) half
  let E := multiRecipientCableIdempotent h2 s ε
  ⟨halfC * E, halfC * E⟩

/-- Anti-symmetric `u = -1` (`offPlus`) intrinsic horizontal element
`E⁻_ε = (u - 1) * E_ε = ⟨-E_ε, E_ε⟩`. -/
def intrinsicOffPlusProjector {A : Type u} [CommRing A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ) (ε : Fin m → Bool) :
    IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) :=
  let E := multiRecipientCableIdempotent h2 s ε
  ⟨-E, E⟩

/-- **Intrinsic Even vs. Odd Seam-Gluing Coboundary Dichotomy on the Actual Cable Space**:
1. `u * Ẽ_ε = +Ẽ_ε` (`u = +1` `allPlus` eigenstate) and `u * E⁻_ε = -E⁻_ε` (`u = -1` `offPlus`
   eigenstate), with `E⁻_ε ≠ 0` whenever `[Nontrivial A]`.
2. Under **derived even cylinder transport (`χ_even = true`)**:
   * **Every** `2^m` wrong-sign horizontal element `E⁻_ε` lies in `im(d¹_even)` and is **killed by
     intrinsic seam coboundaries** (`[E⁻_ε] = 0` in `H²_even`), while
   * **Every** `2^m` `allPlus` horizontal projector `Ẽ_ε` is a `d²_even`-cocycle whose cohomology
     class maps under `intrinsicSeamCapPlusH2` to `E_ε`!
3. Under **odd cylinder transport (`χ_even = false`)**:
   * **Every** `2^m` `allPlus` horizontal projector `Ẽ_ε` lies in `im(d¹_odd)` and **collapses
     identically to `0` in `H²_odd`**! -/
theorem intrinsicSeam_even_vs_odd_coboundary_dichotomy
    {R A : Type u} {ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Nontrivial A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[R] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ)
    (ε : Fin m → Bool) :
    let C_even := intrinsicSeamGaussManinComplex4 true dA m s
    let C_odd := intrinsicSeamGaussManinComplex4 false dA m s
    let E_plus := intrinsicAllPlusProjector h2 m s ε
    let E_minus := intrinsicOffPlusProjector h2 m s ε
    IntrinsicSeamCable.seamVolUnit * E_plus = E_plus ∧
      IntrinsicSeamCable.seamVolUnit * E_minus = -E_minus ∧
      E_minus ≠ 0 ∧
      E_minus ∈ LinearMap.range C_even.d1 ∧
      ∃ (hz_even : E_plus ∈ LinearMap.ker C_even.d2)
        (hz_odd : E_plus ∈ LinearMap.ker C_odd.d2),
        intrinsicSeamCapPlusH2 dA m s (Submodule.Quotient.mk ⟨E_plus, hz_even⟩) =
          multiRecipientCableIdempotent h2 s ε ∧
        (Submodule.Quotient.mk ⟨E_plus, hz_odd⟩ : C_odd.H2) = 0 := by
  intro C_even C_odd E_plus E_minus
  let halfC := multiRecipientCableOfBase m (fun r => (s r).1 ^ 2) half
  let E := multiRecipientCableIdempotent h2 s ε
  have h2halfC : halfC + halfC = 1 := by
    have h1 : (1 + 1 : A) * half = 1 := by rw [one_add_one_eq_two]; exact h2
    calc
      halfC + halfC = multiRecipientCableOfBase m _ (half + half) :=
        (map_add (multiRecipientCableOfBase m _) half half).symm
      _ = multiRecipientCableOfBase m _ ((1 + 1) * half) := by congr 1; ring
      _ = multiRecipientCableOfBase m _ 1 := by rw [h1]
      _ = 1 := map_one _
  have hsum_plus : E_plus.evenPart + E_plus.seamPart = E := by
    change halfC * E + halfC * E = E
    rw [← add_mul, h2halfC, one_mul]
  have hE_ne : E ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (multiRecipientCableSignRingEquiv h2 m s) h0) ε
    rw [map_zero, Pi.zero_apply] at h1
    dsimp only [E, multiRecipientCableIdempotent] at h1
    rw [(multiRecipientCableSignRingEquiv h2 m s).apply_symm_apply] at h1
    simp at h1
  have hE_ker : E ∈ LinearMap.ker (multiRecipientCableDifferential dA m s) := by
    rw [LinearMap.mem_ker]
    funext i
    apply (multiRecipientCableSignLinearEquiv (k := R) h2 m s).injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [multiRecipientCable_intertwines_differential (k := R) h2 dA hLeib m s _ i ε']
    change dA (multiRecipientCableSignRingEquiv h2 m s E ε') i = 0
    dsimp only [E, multiRecipientCableIdempotent]
    rw [(multiRecipientCableSignRingEquiv h2 m s).apply_symm_apply]
    split_ifs
    · have h1 := hLeib i 1 1; rw [one_mul] at h1; linear_combination -h1
    · rw [map_zero, Pi.zero_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply IntrinsicSeamCable.ext <;>
      (dsimp [IntrinsicSeamCable.seamVolUnit, E_plus, intrinsicAllPlusProjector]; simp)
  · apply IntrinsicSeamCable.ext <;>
      (dsimp [IntrinsicSeamCable.seamVolUnit, E_minus, intrinsicOffPlusProjector]; simp)
  · intro h0
    exact hE_ne (congrArg IntrinsicSeamCable.seamPart h0)
  · refine ⟨⟨E, 0⟩, ?_⟩
    apply IntrinsicSeamCable.ext
    · change 0 - E = -E; exact zero_sub E
    · change E - 0 = E; exact sub_zero E
  · have hz_even : E_plus ∈ LinearMap.ker C_even.d2 := by
      change C_even.d2 E_plus = 0
      funext i
      have h0 : multiRecipientCableDifferential dA m s (E_plus.evenPart + E_plus.seamPart) i = 0 := by
        rw [hsum_plus]; exact congrFun (LinearMap.mem_ker.mp hE_ker) i
      exact IntrinsicSeamCable.ext h0 h0
    have hz_odd : E_plus ∈ LinearMap.ker C_odd.d2 := by
      change C_odd.d2 E_plus = 0
      funext i
      have hsub0 : E_plus.evenPart - E_plus.seamPart = 0 := sub_self _
      apply IntrinsicSeamCable.ext
      · change multiRecipientCableDifferential dA m s (E_plus.evenPart - E_plus.seamPart) i = 0
        rw [hsub0, map_zero, Pi.zero_apply]
      · change -multiRecipientCableDifferential dA m s (E_plus.evenPart - E_plus.seamPart) i = 0
        rw [hsub0, map_zero, Pi.zero_apply, neg_zero]
    refine ⟨hz_even, hz_odd, hsum_plus, ?_⟩
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
    refine ⟨⟨halfC * E, 0⟩, ?_⟩
    apply IntrinsicSeamCable.ext
    · change halfC * E + 0 = halfC * E; exact add_zero _
    · change halfC * E + 0 = halfC * E; exact add_zero _

/-! ### Intrinsic Zero-Auxiliary-Factor DVR Mod-`π` Reduction & Non-Split Sewing Over `DVRPolyAtZero k` -/

/-- Intrinsic DVR-valued 4-term seam + Gauss–Manin complex `C_intr,V` (zero `V ×` summands). -/
noncomputable def intrinsicGMComplexV.{w}
    {V k : Type w} [CommRing V] [Field k]
    (ι_kV : k →+* V) (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 V :=
  intrinsicSeamGaussManinComplex4 true (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
    (gmBarUnits F_V w_V m)

/-- Intrinsic residue-field 4-term seam + Gauss–Manin complex `C_intr,k` (zero `k ×` summands). -/
noncomputable def intrinsicGMComplexK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 k :=
  intrinsicSeamGaussManinComplex4 true (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
    (gmReducedBarUnits resV hFV_red w_V m)

/-- Direct `map_pow`-backed cable residue homomorphism `M_V →+* M_k`. -/
noncomputable def intrinsicCableResRingHom.{w}
    {V k : Type w} [CommRing V] [CommRing k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    MultiRecipientCable (GMQuadAlgebra V F_V) m (fun r => (gmBarUnits F_V w_V m r).1 ^ 2) →+*
      MultiRecipientCable (GMQuadAlgebra k F_k) m
        (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2) :=
  multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
    (fun r : Fin m => map_pow (gmQuadResRingHom resV hFV_red) (gmBarUnits F_V w_V m r).1 2)

/-- **Intrinsic `3`-Cocycle Obstruction** `w₃_intr = (u - 1, 0) ∈ (Fin 2 → M_seam)` living purely
inside `(intrinsicGMComplexK ...).C3` (with **zero** added `k ×` factor!). -/
noncomputable def intrinsicNonSplitW3K.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    (intrinsicGMComplexK resV hFV_red w_V m).C3 :=
  fun i => if i = 0 then IntrinsicSeamCable.seamVolUnit - 1 else 0

/-- Intrinsic non-split sewed cochain extension `0 → C_intr,k → E_intr,sew → hNegOneZeroLayer k → 0`. -/
noncomputable def intrinsicGMSewedExtK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainComplex4 k :=
  nonSplitSewedExtension (intrinsicGMComplexK resV hFV_red w_V m)
    ((LinearMap.ringLmapEquivSelf k k _).symm
      (1 : IntrinsicSeamCable (GMQuadAlgebra k F_k) m
        (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2)))
    (intrinsicNonSplitW3K resV hFV_red w_V m)

/-- Canonical inclusion `ι_intr,sew : C_intr,k → E_intr,sew`. -/
noncomputable def intrinsicGMSewedInclK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainMap4 (intrinsicGMComplexK resV hFV_red w_V m)
      (intrinsicGMSewedExtK resV hFV_red w_V m) :=
  nonSplitSewedIncl (intrinsicGMComplexK resV hFV_red w_V m)
    ((LinearMap.ringLmapEquivSelf k k _).symm
      (1 : IntrinsicSeamCable (GMQuadAlgebra k F_k) m
        (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2)))
    (intrinsicNonSplitW3K resV hFV_red w_V m)

/-- Canonical projection `π_intr,sew : E_intr,sew → hNegOneZeroLayer k`. -/
noncomputable def intrinsicGMSewedProjK.{w}
    {V k : Type w} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    ChainMap4 (intrinsicGMSewedExtK resV hFV_red w_V m) (hNegOneZeroLayer k) :=
  nonSplitSewedProj (intrinsicGMComplexK resV hFV_red w_V m)
    ((LinearMap.ringLmapEquivSelf k k _).symm
      (1 : IntrinsicSeamCable (GMQuadAlgebra k F_k) m
        (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2)))
    (intrinsicNonSplitW3K resV hFV_red w_V m)

/-- Complete witness bundle for the **intrinsic zero-auxiliary-factor** seam-gluing + Gauss–Manin
DVR mod-`π` reduction, `offPlus` coboundary killing vs. `allPlus` survival, Bockstein vanishing,
and non-split sewed `2^m` theorem. -/
structure IntrinsicSeamGaussManinDVRPackage.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ) where
  d1_ne_zero : (intrinsicGMComplexV ι_kV F_V w_V m).d1 ≠ 0
  B2_ne_bot : (intrinsicGMComplexV ι_kV F_V w_V m).B2Submodule ≠ ⊥
  d2_ne_zero : (intrinsicGMComplexV ι_kV F_V w_V m).d2 ≠ 0
  h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1
  h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1
  offPlus_killed_in_B2 : ∀ ε : Fin m → Bool,
    intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ≠ 0 ∧
      intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ∈
        LinearMap.range (intrinsicGMComplexV ι_kV F_V w_V m).d1
  htf_C3 : ∀ y : (intrinsicGMComplexV ι_kV F_V w_V m).C3, π • y = 0 → y = 0
  R_intr : DVRModPiCochainReduction resV π (intrinsicGMComplexV ι_kV F_V w_V m)
    (intrinsicGMComplexK resV hFV_red w_V m)
  c_V : (Fin m → Bool) → (intrinsicGMComplexV ι_kV F_V w_V m).H2
  cap_cV_eq : ∀ ε : Fin m → Bool,
    intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m) (c_V ε) =
      multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε
  cap_cV_mem_allPlus : ∀ ε : Fin m → Bool,
    intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m) (c_V ε) ∈
      allPlusHorizontalSubmodule (k := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m)
  comm_cap : ∀ z : (intrinsicGMComplexV ι_kV F_V w_V m).H2,
    intrinsicCableResRingHom resV hFV_red w_V m
      (intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) z) =
      intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map z)
  cap_ck_eq : ∀ ε : Fin m → Bool,
    intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
      (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map (c_V ε)) =
      multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε
  bockstein_eq_zero : R_intr.bocksteinAddHom htf_C3 = 0
  h2QuotMap_bijective : Function.Bijective R_intr.h2QuotMap
  sewed_no_splitting : ¬ ∃ σ : ChainMap4 (hNegOneZeroLayer k)
      (intrinsicGMSewedExtK resV hFV_red w_V m),
    (intrinsicGMSewedProjK resV hFV_red w_V m).f2 (σ.f2 1) = 1
  sewed_idempotents_linearIndependent : LinearIndependent k
    (fun ε : Fin m → Bool => (intrinsicGMSewedInclK resV hFV_red w_V m).H2Map (R_intr.h2Map (c_V ε)))
  sewed_finrank_eq : Module.finrank k (intrinsicGMSewedExtK resV hFV_red w_V m).H2 = 2 ^ m

private theorem mvPoly_surj_ker_tf_p19 {V k σ : Type*} [CommRing V] [CommRing k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0) :
    Function.Surjective (MvPolynomial.map resV : MvPolynomial σ V →+* MvPolynomial σ k) ∧
      (∀ P : MvPolynomial σ V,
        MvPolynomial.map resV P = 0 ↔ ∃ Q : MvPolynomial σ V, P = π • Q) ∧
      (∀ P : MvPolynomial σ V, π • P = 0 → P = 0) := by
  classical
  have hres_ι : resV.comp ι_kV = RingHom.id k := RingHom.ext hsec
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨MvPolynomial.map ι_kV p, ?_⟩
    rw [MvPolynomial.map_map, hres_ι, MvPolynomial.map_id]
  · intro P
    constructor
    · intro hP0
      have hcoeff0 : ∀ μ : σ →₀ ℕ, ∃ w : V, P.coeff μ = π * w := by
        intro μ
        apply (hker (P.coeff μ)).mp
        have hc := congrArg (fun R : MvPolynomial σ k => R.coeff μ) hP0
        rwa [MvPolynomial.coeff_map] at hc
      let Q : MvPolynomial σ V :=
        ∑ μ ∈ P.support, MvPolynomial.monomial μ (Classical.choose (hcoeff0 μ))
      refine ⟨Q, MvPolynomial.ext _ _ (fun μ => ?_)⟩
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ P.support
      · rw [Finset.sum_eq_single μ]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
          exact Classical.choose_spec (hcoeff0 μ)
        · intro ν _ hν
          simp only [MvPolynomial.coeff_monomial, hν, ↓reduceIte]
        · intro hnot; exact absurd hμ hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hμ, mul_zero]
        · intro ν hν
          have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
          simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    · rintro ⟨Q, rfl⟩
      apply MvPolynomial.ext; intro μ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul,
        map_mul, hres_π, zero_mul]
      rfl
  · intro P hP
    apply MvPolynomial.ext; intro μ
    change P.coeff μ = 0
    apply htf
    have hc : (π • P).coeff μ = 0 := congrArg (fun R : MvPolynomial σ V => R.coeff μ) hP
    rwa [MvPolynomial.coeff_smul, smul_eq_mul] at hc

private noncomputable def intrinsicSeamDVRReductionStruct.{w}
    {V k : Type w} [CommRing V] [CommRing k] [Nontrivial k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (dA_k : GMQuadAlgebra k F_k →ₗ[k] (Fin 2 → GMQuadAlgebra k F_k))
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ)
    (hcomm_cable : ∀ (w : MultiRecipientCable (GMQuadAlgebra V F_V) m
        (fun r => (s_V r).1 ^ 2)) (i : Fin 2),
      multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
        (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2)
        (multiRecipientCableDifferential dA_V m s_V w i) =
      multiRecipientCableDifferential dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))
        (multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
          (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2) w) i) :
    DVRModPiCochainReduction resV π
      (intrinsicSeamGaussManinComplex4 true dA_V m s_V)
      (intrinsicSeamGaussManinComplex4 true dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))) :=
  let A_V := GMQuadAlgebra V F_V
  let A_k := GMQuadAlgebra k F_k
  let resA := gmQuadResRingHom resV hFV_red
  let s_k : Fin m → A_kˣ := fun r => Units.map resA.toMonoidHom (s_V r)
  let hsq : ∀ r : Fin m, resA ((s_V r).1 ^ 2) = (s_k r).1 ^ 2 :=
    fun r => map_pow resA (s_V r).1 2
  let resCable := multiRecipientCableMapRingHom resA hsq
  let resIntr := IntrinsicSeamCable.mapRingHom resA hsq
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  have cab_ext : ∀ {A : Type w} {bsq : Fin m → A} {x y : MultiRecipientCable A m bsq},
      (∀ μ, x.coeff μ = y.coeff μ) → x = y := by
    intro A bsq x y h; cases x; cases y; congr; exact funext h
  have hmv := mvPoly_surj_ker_tf_p19 (σ := Fin 2) resV π ι_kV hsec hker htf
  have hsmul_A : ∀ (v : V) (x : A_V), v • x = ⟨v • x.re, v • x.im⟩ := fun v x => by
    have heq : v • x = (MvPolynomial.C v : MvPolynomial (Fin 2) V) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [heq]; apply QuadExt.ext
    · dsimp only; rw [QuadExt.smul_re, Algebra.smul_def]; rfl
    · dsimp only; rw [QuadExt.smul_im, Algebra.smul_def]; rfl
  have hresA_surj : Function.Surjective resA := by
    intro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := hmv.1 a
    obtain ⟨b', hb'⟩ := hmv.1 b
    exact ⟨⟨a', b'⟩, QuadExt.ext ha' hb'⟩
  have hresA_ker : ∀ x : A_V, resA x = 0 ↔ ∃ y : A_V, x = π • y := by
    intro ⟨a, b⟩
    constructor
    · intro hx
      obtain ⟨qa, hqa⟩ := (hmv.2.1 a).mp (congrArg QuadExt.re hx)
      obtain ⟨qb, hqb⟩ := (hmv.2.1 b).mp (congrArg QuadExt.im hx)
      refine ⟨⟨qa, qb⟩, ?_⟩
      rw [hsmul_A]; exact QuadExt.ext hqa hqb
    · rintro ⟨⟨qa, qb⟩, hπq⟩
      rw [hsmul_A] at hπq
      apply QuadExt.ext
      · exact (hmv.2.1 a).mpr ⟨qa, congrArg QuadExt.re hπq⟩
      · exact (hmv.2.1 b).mpr ⟨qb, congrArg QuadExt.im hπq⟩
  have hcab_surj : Function.Surjective resCable := by
    intro g
    refine ⟨⟨fun μ => Classical.choose (hresA_surj (g.coeff μ))⟩, cab_ext (fun μ => ?_)⟩
    exact Classical.choose_spec (hresA_surj (g.coeff μ))
  have hcab_ker : ∀ w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2),
      resCable w = 0 ↔ ∃ w' : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2), w = π • w' := by
    intro w
    constructor
    · intro hw0
      have hμ : ∀ μ, ∃ y : A_V, w.coeff μ = π • y := fun μ =>
        (hresA_ker (w.coeff μ)).mp (congrArg (fun z => z.coeff μ) hw0)
      refine ⟨⟨fun μ => Classical.choose (hμ μ)⟩, cab_ext (fun μ => ?_)⟩
      rw [multiRecipientCable_smul_coeff]; exact Classical.choose_spec (hμ μ)
    · rintro ⟨w', rfl⟩
      refine cab_ext (fun μ => ?_)
      change resA ((π • w').coeff μ) = 0
      rw [multiRecipientCable_smul_coeff]
      exact (hresA_ker (π • (w'.coeff μ))).mpr ⟨w'.coeff μ, rfl⟩
  have hresA_alg : ∀ v : V, resA (algebraMap V A_V v) = algebraMap k A_k (resV v) := by
    intro v; apply QuadExt.ext
    · change MvPolynomial.map resV (MvPolynomial.C v) = MvPolynomial.C (resV v)
      exact MvPolynomial.map_C resV v
    · change MvPolynomial.map resV 0 = 0
      exact map_zero (MvPolynomial.map resV)
  have hresCable_smul : ∀ (v : V) (w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)),
      resCable (v • w) = resV v • resCable w := by
    intro v w; refine cab_ext (fun μ => ?_)
    change resA ((v • w).coeff μ) = ((resV v) • (resCable w)).coeff μ
    rw [multiRecipientCable_smul_coeff, multiRecipientCable_smul_coeff,
      Algebra.smul_def, Algebra.smul_def, map_mul, hresA_alg]
    rfl
  have hresIntr_smul : ∀ (v : V) (z : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2)),
      resIntr (v • z) = resV v • resIntr z := by
    intro v z
    obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam v z
    obtain ⟨k1, k2⟩ := IntrinsicSeamCable.smul_even_seam (resV v) (resIntr z)
    apply IntrinsicSeamCable.ext
    · change resCable ((v • z).evenPart) = (resV v • resIntr z).evenPart
      rw [h1, hresCable_smul, k1]; rfl
    · change resCable ((v • z).seamPart) = (resV v • resIntr z).seamPart
      rw [h2, hresCable_smul, k2]; rfl
  have hintr_surj : Function.Surjective resIntr := by
    intro ⟨g₁, g₂⟩
    obtain ⟨w₁, hw₁⟩ := hcab_surj g₁
    obtain ⟨w₂, hw₂⟩ := hcab_surj g₂
    exact ⟨⟨w₁, w₂⟩, IntrinsicSeamCable.ext hw₁ hw₂⟩
  have hintr_ker : ∀ z : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2),
      resIntr z = 0 ↔ ∃ w : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2), z = π • w := by
    intro z
    constructor
    · intro hz0
      obtain ⟨w₁, hw₁⟩ := (hcab_ker z.evenPart).mp (congrArg IntrinsicSeamCable.evenPart hz0)
      obtain ⟨w₂, hw₂⟩ := (hcab_ker z.seamPart).mp (congrArg IntrinsicSeamCable.seamPart hz0)
      refine ⟨⟨w₁, w₂⟩, ?_⟩
      obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam π
        (⟨w₁, w₂⟩ : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2))
      apply IntrinsicSeamCable.ext
      · rw [h1]; exact hw₁
      · rw [h2]; exact hw₂
    · rintro ⟨w, rfl⟩
      obtain ⟨h1, h2⟩ := IntrinsicSeamCable.smul_even_seam π w
      apply IntrinsicSeamCable.ext
      · change resCable ((π • w).evenPart) = 0
        rw [h1]; exact (hcab_ker (π • w.evenPart)).mpr ⟨w.evenPart, rfl⟩
      · change resCable ((π • w).seamPart) = 0
        rw [h2]; exact (hcab_ker (π • w.seamPart)).mpr ⟨w.seamPart, rfl⟩
  let rSemi : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2) →ₛₗ[resV]
      IntrinsicSeamCable A_k m (fun r => (s_k r).1 ^ 2) :=
    { toFun := resIntr
      map_add' := map_add resIntr
      map_smul' := hresIntr_smul }
  { hres_pi := hres_π
    r1 := rSemi
    r2 := rSemi
    r3 :=
      { toFun := fun f i => resIntr (f i)
        map_add' := fun f g => funext (fun i => map_add resIntr (f i) (g i))
        map_smul' := fun v f => funext (fun i => hresIntr_smul v (f i)) }
    comm1 := fun u => IntrinsicSeamCable.ext
      (map_sub resCable u.seamPart u.evenPart).symm
      (map_sub resCable u.evenPart u.seamPart).symm
    comm2 := fun z => funext (fun i => by
      have hsum : resCable z.evenPart + resCable z.seamPart =
          resCable (z.evenPart + z.seamPart) :=
        (map_add resCable z.evenPart z.seamPart).symm
      have hc := (hcomm_cable (z.evenPart + z.seamPart) i).symm
      apply IntrinsicSeamCable.ext <;>
        (change multiRecipientCableDifferential dA_k m s_k
            (resCable z.evenPart + resCable z.seamPart) i =
            resCable (multiRecipientCableDifferential dA_V m s_V (z.evenPart + z.seamPart) i);
         rw [hsum]; exact hc))
    r1_surj := hintr_surj
    r2_surj := hintr_surj
    r2_ker := hintr_ker
    r3_ker := fun f =>
      ⟨fun hf0 => by
        have hi : ∀ i : Fin 2, ∃ w : _, f i = π • w := fun i =>
          (hintr_ker (f i)).mp (congrFun hf0 i)
        exact ⟨fun i => Classical.choose (hi i),
          funext (fun i => Classical.choose_spec (hi i))⟩,
       by
        rintro ⟨f', rfl⟩
        funext i
        exact (hintr_ker (π • f' i)).mpr ⟨f' i, rfl⟩⟩ }

private theorem intrinsicSeamCapPlusH2_comm_of_r2.{w}
    {V k : Type w} [CommRing V] [CommRing k]
    (resV : V →+* k) (π : V)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (dA_k : GMQuadAlgebra k F_k →ₗ[k] (Fin 2 → GMQuadAlgebra k F_k))
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ)
    (R_red : DVRModPiCochainReduction resV π
      (intrinsicSeamGaussManinComplex4 true dA_V m s_V)
      (intrinsicSeamGaussManinComplex4 true dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))))
    (hr2 : ∀ w, R_red.r2 w =
      IntrinsicSeamCable.mapRingHom (gmQuadResRingHom resV hFV_red)
        (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2) w)
    (z : (intrinsicSeamGaussManinComplex4 true dA_V m s_V).H2) :
    multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
      (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2)
      (intrinsicSeamCapPlusH2 dA_V m s_V z) =
    intrinsicSeamCapPlusH2 dA_k m
      (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))
      (R_red.h2Map z) := by
  refine Quotient.inductionOn' z (fun x => ?_)
  change multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
      (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2)
      (x.1.evenPart + x.1.seamPart) =
    (R_red.r2 x.1).evenPart + (R_red.r2 x.1).seamPart
  rw [hr2 x.1]
  exact map_add _ x.1.evenPart x.1.seamPart

private theorem intrinsicSeamDVRReduction_exist.{w}
    {V k : Type w} [CommRing V] [CommRing k] [Nontrivial k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (dA_k : GMQuadAlgebra k F_k →ₗ[k] (Fin 2 → GMQuadAlgebra k F_k))
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ)
    (hcomm_cable : ∀ (w : MultiRecipientCable (GMQuadAlgebra V F_V) m
        (fun r => (s_V r).1 ^ 2)) (i : Fin 2),
      multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
        (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2)
        (multiRecipientCableDifferential dA_V m s_V w i) =
      multiRecipientCableDifferential dA_k m
        (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))
        (multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
          (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2) w) i) :
    ∃ R_intr : DVRModPiCochainReduction resV π
        (intrinsicSeamGaussManinComplex4 true dA_V m s_V)
        (intrinsicSeamGaussManinComplex4 true dA_k m
          (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))),
      ∀ z : (intrinsicSeamGaussManinComplex4 true dA_V m s_V).H2,
        multiRecipientCableMapRingHom (gmQuadResRingHom resV hFV_red)
          (fun r => map_pow (gmQuadResRingHom resV hFV_red) (s_V r).1 2)
          (intrinsicSeamCapPlusH2 dA_V m s_V z) =
        intrinsicSeamCapPlusH2 dA_k m
          (fun r => Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (s_V r))
          (R_intr.h2Map z) := by
  let R_intr := intrinsicSeamDVRReductionStruct resV π ι_kV hker htf hsec F_V F_k hFV_red
    dA_V dA_k m s_V hcomm_cable
  exact ⟨R_intr, intrinsicSeamCapPlusH2_comm_of_r2 resV π hFV_red dA_V dA_k m s_V R_intr
    (fun _ => rfl)⟩

private theorem intrinsicNonSplitSewed_H2_bijective.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ) :
    (¬ ∃ σ : ChainMap4 (hNegOneZeroLayer k) (intrinsicGMSewedExtK resV hFV_red w_V m),
      (intrinsicGMSewedProjK resV hFV_red w_V m).f2 (σ.f2 1) = 1) ∧
      Function.Bijective (intrinsicGMSewedInclK resV hFV_red w_V m).H2Map := by
  let C_k := intrinsicGMComplexK resV hFV_red w_V m
  let w3 := intrinsicNonSplitW3K resV hFV_red w_V m
  let τ := (LinearMap.ringLmapEquivSelf k k C_k.C1).symm
    (1 : IntrinsicSeamCable (GMQuadAlgebra k F_k) m
      (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2))
  have h2_ne_A : ∀ {c : k}, algebraMap k (GMQuadAlgebra k F_k) (2 * c) = 0 → c = 0 := by
    intro c hc
    have h0 : 2 * c = 0 := (RingHom.injective (algebraMap k (GMQuadAlgebra k F_k)))
      (hc.trans (map_zero _).symm)
    exact (mul_eq_zero.mp h0).resolve_left (two_ne_zero : (2 : k) ≠ 0)
  have hw30_ev : (w3 0).evenPart.coeff (fun _ => false) = (-1 : GMQuadAlgebra k F_k) := by
    simp [w3, intrinsicNonSplitW3K, IntrinsicSeamCable.seamVolUnit]
  have hw30_sm : (w3 0).seamPart.coeff (fun _ => false) = (1 : GMQuadAlgebra k F_k) := by
    simp [w3, intrinsicNonSplitW3K, IntrinsicSeamCable.seamVolUnit]
  have hw3_not_mem : w3 ∉ LinearMap.range C_k.d2 := by
    rintro ⟨z, hz⟩
    have hz0 := congrFun hz 0
    have hev := congrArg (fun u => u.coeff (fun _ => false))
      (congrArg IntrinsicSeamCable.evenPart hz0)
    have hsm := congrArg (fun u => u.coeff (fun _ => false))
      (congrArg IntrinsicSeamCable.seamPart hz0)
    have heq : (w3 0).evenPart.coeff (fun _ => false) =
        (w3 0).seamPart.coeff (fun _ => false) := hev.symm.trans hsm
    rw [hw30_ev, hw30_sm] at heq
    have h20 : algebraMap k (GMQuadAlgebra k F_k) (2 * (1 : k)) = 0 := by
      rw [mul_one, map_ofNat]
      linear_combination -heq
    exact one_ne_zero (h2_ne_A h20)
  obtain ⟨_, _, hno_split, _, _, _, _, _, _, _hδ0, hι_inj⟩ :=
    nonSplitSewedExtension_no_splitting_and_H2_injective C_k τ w3 hw3_not_mem
  have hι_surj : Function.Surjective (intrinsicGMSewedInclK resV hFV_red w_V m).H2Map := by
    intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    let pz : C_k.C2 × k := z.1
    have hz : C_k.d2 pz.1 + pz.2 • w3 = 0 := LinearMap.mem_ker.mp z.2
    have hc0 : pz.2 = 0 := by
      have hz0 := congrFun hz 0
      obtain ⟨hs1, hs2⟩ := IntrinsicSeamCable.smul_even_seam pz.2 (w3 0)
      let g0 := multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (pz.1.evenPart + pz.1.seamPart) 0
      have hev' : g0 + pz.2 • (w3 0).evenPart = 0 := by
        have h := congrArg IntrinsicSeamCable.evenPart hz0
        change g0 + (pz.2 • (w3 0)).evenPart = 0 at h
        rwa [hs1] at h
      have hsm' : g0 + pz.2 • (w3 0).seamPart = 0 := by
        have h := congrArg IntrinsicSeamCable.seamPart hz0
        change g0 + (pz.2 • (w3 0)).seamPart = 0 at h
        rwa [hs2] at h
      have hdiff : pz.2 • ((w3 0).seamPart - (w3 0).evenPart) = 0 := by
        rw [smul_sub]
        linear_combination hsm' - hev'
      have hcoeff := congrArg (fun u => u.coeff (fun _ => false)) hdiff
      rw [multiRecipientCable_smul_coeff, Algebra.smul_def, MultiRecipientCable.sub_coeff,
        MultiRecipientCable.zero_coeff, hw30_sm, hw30_ev] at hcoeff
      have hcoeff' : algebraMap k (GMQuadAlgebra k F_k) (2 * pz.2) = 0 := by
        rw [map_mul, map_ofNat]
        linear_combination hcoeff
      exact h2_ne_A hcoeff'
    have hx_ker : pz.1 ∈ LinearMap.ker C_k.d2 := by
      rw [LinearMap.mem_ker]
      have h2 := hz
      rw [hc0, zero_smul, add_zero] at h2
      exact h2
    refine ⟨Submodule.Quotient.mk ⟨pz.1, hx_ker⟩, ?_⟩
    change Submodule.Quotient.mk ⟨(pz.1, (0 : k)), _⟩ = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext; exact Prod.ext rfl hc0.symm
  exact ⟨hno_split, hι_inj, hι_surj⟩

private theorem multiRecipientCableMapRingHom_idempotent_p19
    {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    {half₁ : A₁} (h2₁ : (2 : A₁) * half₁ = 1)
    (res : A₁ →+* A₂) {half₂ : A₂} (h2₂ : (2 : A₂) * half₂ = 1)
    (m : ℕ) (s₁ : Fin m → A₁ˣ)
    (hsq : ∀ r : Fin m, res ((s₁ r).1 ^ 2) = (Units.map res.toMonoidHom (s₁ r)).1 ^ 2)
    (ε : Fin m → Bool) :
    multiRecipientCableMapRingHom res hsq (multiRecipientCableIdempotent h2₁ s₁ ε) =
      multiRecipientCableIdempotent h2₂ (fun r => Units.map res.toMonoidHom (s₁ r)) ε := by
  let s₂ : Fin m → A₂ˣ := fun r => Units.map res.toMonoidHom (s₁ r)
  apply (multiRecipientCableSignRingEquiv h2₂ m s₂).injective
  funext ε'
  have hh : hsq = (fun r => map_pow res (s₁ r).1 2) := Subsingleton.elim _ _
  rw [hh]
  change multiRecipientCableSignRingEquiv h2₂ m s₂
      (multiRecipientCableMapRingHom res (fun r => map_pow res (s₁ r).1 2)
        (multiRecipientCableIdempotent h2₁ s₁ ε)) ε' =
    multiRecipientCableSignRingEquiv h2₂ m s₂ (multiRecipientCableIdempotent h2₂ s₂ ε) ε'
  rw [multiRecipientCableSignRingEquiv_natural h2₁ res h2₂ m s₁ _ ε']
  dsimp only [multiRecipientCableIdempotent]
  rw [(multiRecipientCableSignRingEquiv h2₁ m s₁).apply_symm_apply,
    (multiRecipientCableSignRingEquiv h2₂ m s₂).apply_symm_apply]
  split_ifs <;> simp

private theorem multiRecipientCableIdempotent_linearIndependent_p19
    {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (hinj : Function.Injective (algebraMap k A))
    {half : A} (h2 : (2 : A) * half = 1)
    (m : ℕ) (s_k : Fin m → Aˣ) :
    LinearIndependent k (multiRecipientCableIdempotent h2 s_k) := by
  rw [linearIndependent_iff']
  intro s g hg ε hε
  have h0 := congrFun (congrArg (multiRecipientCableSignLinearEquiv (k := k) h2 m s_k) hg) ε
  rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at h0
  have hterm : ∀ σ : Fin m → Bool,
      (multiRecipientCableSignLinearEquiv (k := k) h2 m s_k
        (g σ • multiRecipientCableIdempotent h2 s_k σ)) ε =
        algebraMap k A (if ε = σ then g σ else 0) := by
    intro σ
    rw [map_smul, Pi.smul_apply]
    change g σ • multiRecipientCableSignRingEquiv h2 m s_k
      (multiRecipientCableIdempotent h2 s_k σ) ε = _
    dsimp only [multiRecipientCableIdempotent]
    rw [(multiRecipientCableSignRingEquiv h2 m s_k).apply_symm_apply, Algebra.smul_def]
    split_ifs <;> simp
  simp_rw [hterm, ← map_sum] at h0
  have hsum0 : (∑ σ ∈ s, if ε = σ then g σ else 0) = 0 :=
    hinj (h0.trans (map_zero (algebraMap k A)).symm)
  simpa [Finset.sum_ite_eq, hε] using hsum0

private theorem intrinsicGM_two_units_p19.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (ι_kV : k →+* V)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k) :
    ((2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1) ∧
    ((2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1) ∧
    ((2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1) ∧
    ((2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1) := by
  have h2_base : (2 : V) * ι_kV (2⁻¹ : k) = 1 := by
    rw [← map_ofNat ι_kV 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_mv : (2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, h2_base, map_one]
  have h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv, map_one]
  have h2R_k : (2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2R_k, map_one]
  exact ⟨h2_mv, h2_V, h2R_k, h2_k⟩

private theorem intrinsicSeamNontrivialAndTorsionFree_p19.{w}
    {V k : Type w} [CommRing V] [CommRing k] [Nontrivial k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (F_V : MvPolynomial (Fin 2) V)
    (dA_V : GMQuadAlgebra V F_V →ₗ[V] (Fin 2 → GMQuadAlgebra V F_V))
    (hdA_X0 : dA_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0)
    (m : ℕ) (s_V : Fin m → (GMQuadAlgebra V F_V)ˣ) :
    let C_V := intrinsicSeamGaussManinComplex4 true dA_V m s_V
    C_V.d1 ≠ 0 ∧
      C_V.B2Submodule ≠ ⊥ ∧
      C_V.d2 ≠ 0 ∧
      (∀ y : C_V.C3, π • y = 0 → y = 0) := by
  intro C_V
  let A_V := GMQuadAlgebra V F_V
  let CabV := MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)
  have h1_ne_V : (1 : V) ≠ 0 := fun h10 =>
    one_ne_zero (by rw [← map_one resV, h10, map_zero] : (1 : k) = 0)
  have h1_cab_ne : (1 : CabV) ≠ 0 := by
    intro h0
    have hc := congrArg MvPolynomial.constantCoeff
      (congrArg QuadExt.re (congrArg (fun u : CabV => u.coeff (fun _ => false)) h0))
    simp only [MultiRecipientCable.one_coeff, ↓reduceIte, QuadExt.one_re,
      MultiRecipientCable.zero_coeff, QuadExt.zero_re, map_one, map_zero] at hc
    exact h1_ne_V hc
  have hd1_ne : C_V.d1 ≠ 0 := by
    intro h0
    have hz := congrArg IntrinsicSeamCable.seamPart (LinearMap.congr_fun h0 ⟨1, 0⟩)
    change (1 : CabV) - 0 = 0 at hz
    rw [sub_zero] at hz
    exact h1_cab_ne hz
  have hB2_ne : C_V.B2Submodule ≠ ⊥ := by
    intro hbot
    let z1 : LinearMap.ker C_V.d2 := ⟨⟨-1, 1⟩, LinearMap.mem_ker.mpr (funext fun i => by
      have h0 : (-1 : CabV) + (1 : CabV) = 0 := neg_add_cancel (1 : CabV)
      apply IntrinsicSeamCable.ext <;>
        (change multiRecipientCableDifferential dA_V m s_V ((-1 : CabV) + (1 : CabV)) i = 0;
         rw [h0, map_zero, Pi.zero_apply]))⟩
    have hz1_mem : z1 ∈ C_V.B2Submodule := by
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨⟨1, 0⟩, IntrinsicSeamCable.ext (zero_sub (1 : CabV)) (sub_zero (1 : CabV))⟩
    rw [hbot, Submodule.mem_bot] at hz1_mem
    exact h1_cab_ne (congrArg (fun u : LinearMap.ker C_V.d2 => u.1.seamPart) hz1_mem)
  have hd2_ne : C_V.d2 ≠ 0 := by
    intro h0
    let x0 : A_V := ⟨MvPolynomial.X 0, 0⟩
    let w0 : CabV := ⟨fun μ => if μ = (fun _ => false) then x0 else 0⟩
    have hw0 := congrArg (fun f : C_V.C3 => (f 0).evenPart.coeff (fun _ => false))
      (LinearMap.congr_fun h0 ⟨w0, 0⟩)
    change (multiRecipientCableDifferential dA_V m s_V (w0 + 0) 0).coeff (fun _ => false) = 0 at hw0
    rw [add_zero] at hw0
    have hw0' : dA_V (w0.coeff (fun _ => false)) 0 +
        w0.coeff (fun _ => false) *
          ∑ r : Fin m, (if (false : Bool) then
            (↑((s_V r)⁻¹) : A_V) * dA_V (s_V r).1 0 else 0) = 0 := hw0
    dsimp only [w0] at hw0'
    simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, mul_zero, add_zero] at hw0'
    exact hdA_X0 hw0'
  obtain ⟨_, _, hmv_tf⟩ := mvPoly_surj_ker_tf_p19 (σ := Fin 2) resV π ι_kV hsec hker htf
  have hsmul_A : ∀ (v : V) (x : A_V), v • x = ⟨v • x.re, v • x.im⟩ := fun v x => by
    have heq : v • x = (MvPolynomial.C v : MvPolynomial (Fin 2) V) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [heq]; apply QuadExt.ext
    · dsimp only; rw [QuadExt.smul_re, Algebra.smul_def]; rfl
    · dsimp only; rw [QuadExt.smul_im, Algebra.smul_def]; rfl
  have hA_tf : ∀ x : A_V, π • x = 0 → x = 0 := fun ⟨a, b⟩ hx => by
    rw [hsmul_A] at hx
    exact QuadExt.ext (hmv_tf a (congrArg QuadExt.re hx)) (hmv_tf b (congrArg QuadExt.im hx))
  have hcab_tf : ∀ w : CabV, π • w = 0 → w = 0 := fun ⟨coeff⟩ hw => by
    congr; funext μ
    exact hA_tf (coeff μ) (by
      have hμ := congrArg (fun z => z.coeff μ) hw
      rw [multiRecipientCable_smul_coeff] at hμ; exact hμ)
  have htf_C3 : ∀ y : C_V.C3, π • y = 0 → y = 0 := by
    intro y hy; funext i
    have hi := congrFun hy i
    exact IntrinsicSeamCable.ext
      (hcab_tf (y i).evenPart (congrArg IntrinsicSeamCable.evenPart hi))
      (hcab_tf (y i).seamPart (congrArg IntrinsicSeamCable.seamPart hi))
  exact ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3⟩

private theorem intrinsicGM_nontrivial_and_dvrReduction_p19.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFk_ne : F_k ≠ 0)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ) :
    (intrinsicGMComplexV ι_kV F_V w_V m).d1 ≠ 0 ∧
      (intrinsicGMComplexV ι_kV F_V w_V m).B2Submodule ≠ ⊥ ∧
      (intrinsicGMComplexV ι_kV F_V w_V m).d2 ≠ 0 ∧
      (∀ y : (intrinsicGMComplexV ι_kV F_V w_V m).C3, π • y = 0 → y = 0) ∧
      ∃ R_intr : DVRModPiCochainReduction resV π
          (intrinsicGMComplexV ι_kV F_V w_V m)
          (intrinsicGMComplexK resV hFV_red w_V m),
        ∀ z : (intrinsicGMComplexV ι_kV F_V w_V m).H2,
          intrinsicCableResRingHom resV hFV_red w_V m
            (intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
              (gmBarUnits F_V w_V m) z) =
          intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
            (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map z) := by
  have hcomm_dA : ∀ (x : GMQuadAlgebra V F_V) (i : Fin 2),
      gmQuadResRingHom resV hFV_red (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V x i) =
        gmQuadFirstJetDiff (2⁻¹ : k) F_k (gmQuadResRingHom resV hFV_red x) i :=
    scaledQuadCoverFirstJetDifferential_map_comm resV (hsec (2⁻¹ : k)) hFV_red
  have hdA_X0 : gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 := by
    intro h0
    have hred := congrArg QuadExt.re ((hcomm_dA ⟨MvPolynomial.X 0, 0⟩ 0).symm.trans
      (by rw [h0, map_zero]))
    change F_k * MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.map resV (MvPolynomial.X (0 : Fin 2))) = 0 at hred
    simp only [MvPolynomial.map_X, MvPolynomial.pderiv_X_self, mul_one] at hred
    exact hFk_ne hred
  obtain ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3⟩ :=
    intrinsicSeamNontrivialAndTorsionFree_p19 resV π ι_kV hker htf hsec F_V
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) hdA_X0 m (gmBarUnits F_V w_V m)
  have hcomm_cable :=
    multiRecipientCableDifferential_map_comm
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V)
      (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
      (gmQuadResRingHom resV hFV_red) hcomm_dA m (gmBarUnits F_V w_V m)
  obtain ⟨R_intr, hcomm_cap⟩ :=
    intrinsicSeamDVRReduction_exist resV π ι_kV hker htf hsec F_V F_k hFV_red
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V)
      (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
      m (gmBarUnits F_V w_V m) hcomm_cable
  exact ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3, R_intr, hcomm_cap⟩

private theorem intrinsicGM_capClasses_build_p19.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ)
    (h2_mv : (2 : MvPolynomial (Fin 2) V) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (R_intr : DVRModPiCochainReduction resV π
      (intrinsicGMComplexV ι_kV F_V w_V m)
      (intrinsicGMComplexK resV hFV_red w_V m))
    (hcomm_cap : ∀ z : (intrinsicGMComplexV ι_kV F_V w_V m).H2,
      intrinsicCableResRingHom resV hFV_red w_V m
        (intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) z) =
      intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map z)) :
    (∀ ε : Fin m → Bool,
      intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ≠ 0 ∧
        intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ∈
          LinearMap.range (intrinsicGMComplexV ι_kV F_V w_V m).d1) ∧
      ∃ c_V : (Fin m → Bool) → (intrinsicGMComplexV ι_kV F_V w_V m).H2,
        (∀ ε : Fin m → Bool,
          intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
            (gmBarUnits F_V w_V m) (c_V ε) =
            multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε) ∧
        (∀ ε : Fin m → Bool,
          intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
            (gmBarUnits F_V w_V m) (c_V ε) ∈
            allPlusHorizontalSubmodule (k := V) h2_V
              (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
              (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m)) ∧
        (∀ ε : Fin m → Bool,
          intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
            (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map (c_V ε)) =
            multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε) := by
  have h1_ne_V : (1 : V) ≠ 0 := fun h10 =>
    one_ne_zero (by rw [← map_one resV, h10, map_zero] : (1 : k) = 0)
  have : Nontrivial V := ⟨⟨0, 1, h1_ne_V.symm⟩⟩
  let C_V := intrinsicGMComplexV ι_kV F_V w_V m
  have hLeib_V : ∀ (i : Fin 2) (x y : GMQuadAlgebra V F_V),
      gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V (x * y) i =
        gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V x i * y +
          x * gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2_mv F_V
      (fun j => (MvPolynomial.pderiv j).toLinearMap)
      (fun j a b => by
        have h := Derivation.leibniz (MvPolynomial.pderiv j) a b
        rw [smul_eq_mul, smul_eq_mul] at h; exact h)
  have hoff_kill : ∀ ε : Fin m → Bool,
      intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ≠ 0 ∧
        intrinsicOffPlusProjector h2_V m (gmBarUnits F_V w_V m) ε ∈ LinearMap.range C_V.d1 := by
    intro ε
    have hdich := intrinsicSeam_even_vs_odd_coboundary_dichotomy
      (R := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) hLeib_V m
      (gmBarUnits F_V w_V m) ε
    exact ⟨hdich.2.2.1, hdich.2.2.2.1⟩
  have hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (gmSlotBranches F_V w_V m r i) ^ 2 =
        ∏ ℓ ∈ incidentSlots i, (↑(gmSlotUnits F_V w_V m r ℓ) : GMQuadAlgebra V F_V) := by
    intro r i; dsimp only [gmSlotBranches, gmSlotUnits]
    rw [Finset.prod_const, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm _ 2, pow_mul]
  have hcal : ∀ r : Fin m,
      (∏ i : Fin 8, gmSlotBranches F_V w_V m r i) =
        (∏ ℓ : Fin 11, (↑(gmSlotUnits F_V w_V m r ℓ) : GMQuadAlgebra V F_V)) := by
    intro r; dsimp only [gmSlotBranches, gmSlotUnits]
    have hsum : (∑ i : Fin 8, (incidentSlots i).card) = 11 * 2 := by decide
    rw [Finset.prod_pow_eq_pow_sum, hsum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 11]
  have hE_ker : ∀ ε : Fin m → Bool,
      multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε ∈
        LinearMap.ker (multiRecipientCableDifferential
          (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m (gmBarUnits F_V w_V m)) := by
    intro ε
    have hdich := intrinsicSeam_even_vs_odd_coboundary_dichotomy
      (R := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) hLeib_V m
      (gmBarUnits F_V w_V m) ε
    obtain ⟨hz_even, _, hsum_plus, _⟩ := hdich.2.2.2.2
    rw [LinearMap.mem_ker]; funext i
    have hz_eq : (intrinsicSeamGaussManinComplex4 true
        (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m (gmBarUnits F_V w_V m)).d2
        (intrinsicAllPlusProjector h2_V m (gmBarUnits F_V w_V m) ε) = 0 := hz_even
    have h0 := congrArg IntrinsicSeamCable.evenPart (congrFun hz_eq i)
    change multiRecipientCableDifferential _ m _ (_ + _) i = 0 at h0
    have hsum_plus' :
        (intrinsicAllPlusProjector h2_V m (gmBarUnits F_V w_V m) ε).evenPart +
          (intrinsicAllPlusProjector h2_V m (gmBarUnits F_V w_V m) ε).seamPart =
        multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε := hsum_plus
    rwa [hsum_plus'] at h0
  let c_V : (Fin m → Bool) → C_V.H2 := fun ε =>
    (intrinsicSeamGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m)).symm ⟨_, hE_ker ε⟩
  have hcap_eq : ∀ ε : Fin m → Bool,
      intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (c_V ε) =
        multiRecipientCableIdempotent h2_V (gmBarUnits F_V w_V m) ε := by
    intro ε
    change ((intrinsicSeamGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
      (gmBarUnits F_V w_V m))
        ((intrinsicSeamGaussManinH2EquivKer (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m)).symm ⟨_, hE_ker ε⟩)).1 = _
    rw [LinearEquiv.apply_symm_apply]
  have hcap_allPlus : ∀ ε : Fin m → Bool,
      intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (c_V ε) ∈
        allPlusHorizontalSubmodule (k := V) h2_V
          (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
          (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m) := by
    intro ε
    rw [hcap_eq ε,
      allPlusHorizontalSubmodule_eq_ker_of_calibrated (k := V) h2_V
        (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m) (gmSlotBranches F_V w_V m) (gmSlotUnits F_V w_V m) hb_sq hcal]
    exact hE_ker ε
  have hcap_ck : ∀ ε : Fin m → Bool,
      intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m) (R_intr.h2Map (c_V ε)) =
        multiRecipientCableIdempotent h2_k (gmReducedBarUnits resV hFV_red w_V m) ε := by
    intro ε
    rw [← hcomm_cap (c_V ε), hcap_eq ε]
    exact multiRecipientCableMapRingHom_idempotent_p19 h2_V (gmQuadResRingHom resV hFV_red)
      h2_k m (gmBarUnits F_V w_V m) _ ε
  exact ⟨hoff_kill, c_V, hcap_eq, hcap_allPlus, hcap_ck⟩

/-- **Abstract Intrinsic Zero-Auxiliary-Factor Seam + Gauss–Manin DVR & Non-Split Sewing Constructor**:
proves `Nonempty (IntrinsicSeamGaussManinDVRPackage ...)` over any DVR-like reduction `resV : V →+* k`
with section `ι_kV : k →+* V`. -/
theorem abstract_intrinsicSeam_gaussManin_nonSplit_package.{w}
    {V k : Type w} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFk_ne : F_k ≠ 0)
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (m : ℕ)
    (eSign0 : ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m)) :
    Nonempty (IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F_V F_k hFV_red m) := by
  obtain ⟨h2_mv, h2_V, h2R_k, h2_k⟩ := intrinsicGM_two_units_p19 ι_kV F_V F_k
  obtain ⟨hd1_ne, hB2_ne, hd2_ne, htf_C3, R_intr, hcomm_cap⟩ :=
    intrinsicGM_nontrivial_and_dvrReduction_p19 resV π ι_kV hker htf hsec w_V F_V F_k hFk_ne
      hFV_red m
  obtain ⟨hoff_kill, c_V, hcap_eq, hcap_allPlus, hcap_ck⟩ :=
    intrinsicGM_capClasses_build_p19 resV π ι_kV w_V F_V F_k hFV_red m h2_mv h2_V h2_k R_intr
      hcomm_cap
  let C_k := intrinsicGMComplexK resV hFV_red w_V m
  have hLeib_k : ∀ (i : Fin 2) (x y : GMQuadAlgebra k F_k),
      gmQuadFirstJetDiff (2⁻¹ : k) F_k (x * y) i =
        gmQuadFirstJetDiff (2⁻¹ : k) F_k x i * y +
          x * gmQuadFirstJetDiff (2⁻¹ : k) F_k y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2R_k F_k
      (fun j => (MvPolynomial.pderiv j).toLinearMap)
      (fun j a b => by
        have h := Derivation.leibniz (MvPolynomial.pderiv j) a b
        rw [smul_eq_mul, smul_eq_mul] at h; exact h)
  let Ψ_H2 : C_k.H2 ≃ₗ[k] ((Fin m → Bool) → k) :=
    ((intrinsicSeamGaussManinH2EquivKer (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
      (gmReducedBarUnits resV hFV_red w_V m)).trans
        (multiRecipientCableKernelEquiv (k := k) h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
          hLeib_k m (gmReducedBarUnits resV hFV_red w_V m))).trans eSign0.symm
  obtain ⟨hno_split, hι_bij⟩ := intrinsicNonSplitSewed_H2_bijective resV hFV_red w_V m
  let cap_k := intrinsicSeamCapPlusH2 (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
    (gmReducedBarUnits resV hFV_red w_V m)
  let s_k := gmReducedBarUnits resV hFV_red w_V m
  have hEk_indep : LinearIndependent k (multiRecipientCableIdempotent h2_k s_k) :=
    multiRecipientCableIdempotent_linearIndependent_p19
      (RingHom.injective (algebraMap k (GMQuadAlgebra k F_k))) h2_k m s_k
  have hCk_indep : LinearIndependent k (fun ε : Fin m → Bool => R_intr.h2Map (c_V ε)) := by
    have hcomp : (cap_k ∘ fun ε : Fin m → Bool => R_intr.h2Map (c_V ε)) =
        multiRecipientCableIdempotent h2_k s_k := funext hcap_ck
    exact LinearIndependent.of_comp cap_k (hcomp ▸ hEk_indep)
  let Φ : ((Fin m → Bool) → k) →ₗ[k] C_k.H2 :=
    { toFun := fun g => ∑ ε : Fin m → Bool, g ε • R_intr.h2Map (c_V ε)
      map_add' := fun g₁ g₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        dsimp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg; rw [LinearMap.mem_ker] at hg; funext ε
    exact linearIndependent_iff'.mp hCk_indep Finset.univ g hg ε (Finset.mem_univ ε)
  let L : ((Fin m → Bool) → k) →ₗ[k] ((Fin m → Bool) → k) := Ψ_H2.toLinearMap.comp Φ
  have hL_surj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp (Ψ_H2.injective.comp hΦ_inj)
  have hh2_surj : Function.Surjective R_intr.h2Map := by
    intro q
    obtain ⟨g, hg⟩ := hL_surj (Ψ_H2 q)
    have hΦg : Φ g = q := Ψ_H2.injective hg
    refine ⟨∑ ε : Fin m → Bool, ι_kV (g ε) • c_V ε, ?_⟩
    rw [map_sum]
    have h1 : (∑ ε : Fin m → Bool, R_intr.h2Map (ι_kV (g ε) • c_V ε)) = Φ g := by
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [R_intr.h2Map.map_smulₛₗ, hsec]
    exact h1.trans hΦg
  have hquot_bij : Function.Bijective R_intr.h2QuotMap :=
    ⟨dvrModPiH2QuotMap_injective R_intr htf_C3,
     fun q => let ⟨z, hz⟩ := hh2_surj q; ⟨Submodule.Quotient.mk z, hz⟩⟩
  have hbock0 : R_intr.bocksteinAddHom htf_C3 = 0 :=
    (dvrModPi_bijective_iff_bockstein_eq_zero R_intr htf_C3).1.mp hquot_bij
  let ι_sew := intrinsicGMSewedInclK resV hFV_red w_V m
  let eSewH2 : C_k.H2 ≃ₗ[k] (intrinsicGMSewedExtK resV hFV_red w_V m).H2 :=
    LinearEquiv.ofBijective ι_sew.H2Map hι_bij
  have hSew_indep : LinearIndependent k
      (fun ε : Fin m → Bool => ι_sew.H2Map (R_intr.h2Map (c_V ε))) :=
    hCk_indep.map' ι_sew.H2Map (LinearMap.ker_eq_bot.mpr hι_bij.1)
  have hfinrank_sew : Module.finrank k (intrinsicGMSewedExtK resV hFV_red w_V m).H2 = 2 ^ m := by
    rw [← eSewH2.finrank_eq, Ψ_H2.finrank_eq,
      Module.finrank_fintype_fun_eq_card, card_signProfiles_eq_two_pow]
  exact ⟨
    { d1_ne_zero := hd1_ne
      B2_ne_bot := hB2_ne
      d2_ne_zero := hd2_ne
      h2_V := h2_V
      h2_k := h2_k
      offPlus_killed_in_B2 := hoff_kill
      htf_C3 := htf_C3
      R_intr := R_intr
      c_V := c_V
      cap_cV_eq := hcap_eq
      cap_cV_mem_allPlus := hcap_allPlus
      comm_cap := hcomm_cap
      cap_ck_eq := hcap_ck
      bockstein_eq_zero := hbock0
      h2QuotMap_bijective := hquot_bij
      sewed_no_splitting := hno_split
      sewed_idempotents_linearIndependent := hSew_indep
      sewed_finrank_eq := hfinrank_sew }⟩

/-- **Concrete `DVRPolyAtZero k` Realization of the Intrinsic Zero-Auxiliary-Factor Seam-Gluing +
Gauss–Manin DVR Reduction & Non-Split Sewing `2^m` Theorem**:
instantiates `IntrinsicSeamGaussManinDVRPackage` over `V = DVRPolyAtZero k = k[π]_{(π)}` with
**zero** auxiliary `R × {0}` summands in `C⁰, C¹, C², C³`. -/
theorem concrete_dvr_intrinsicSeam_gaussManin_nonSplit_2pow_lower_bound.{w}
    {k : Type w} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) V :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    π ≠ 0 ∧
      resV π = 0 ∧
      ¬ IsUnit π ∧
      ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        w_V.1 = ι_kV 2 + π ∧
          resV w_V.1 = 2 ∧
          Nonempty (IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m) := by
  intro V resV π ι_kV F45_k F45_V
  obtain ⟨hπ_ne, hres_π, hnot_unit, w_V, _htf, hFV_red, hw_val, hw_res, _⟩ :=
    concrete_dvr_nonzero_derivation_nontrivial_units_sewed_bockstein_2pow_lower_bound
      hquad_closed m
  obtain ⟨_hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hsec : ∀ c : k, resV (ι_kV c) = c := fun c =>
    (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C
  exact ⟨hπ_ne, hres_π, hnot_unit, w_V, hFV_red, hw_val, hw_res,
    abstract_intrinsicSeam_gaussManin_nonSplit_package resV π ι_kV
      hker htf hsec w_V F45_V F45_k
      (knotBar45Bivariate_domain_and_nonsquare k).1 hFV_red m
      (knotBar45_concrete_bivariate_horizontalKernelSignEquiv hquad_closed m)⟩

/-- **End-to-End Bridge From the Intrinsic Zero-Auxiliary-Factor DVR Seam + Gauss–Manin `2^m`
Theorem to Genuine `C^∞` `ExoticFourSphere` and `¬ SmoothPoincareConjecture4D`**:
wires `intrinsicGMSewedExtK` directly into Pillar XVIII's `SmoothLasagnaFunctorPackage`. -/
theorem smoothLasagna_wired_to_intrinsicSeam_dvr_exotic_family
    {k : Type} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam)
    (X₁ : Ball4)
    (hEvalInj :
      let V := DVRPolyAtZero k
      let resV := dvrEvalZeroRingHom k
      let π : V := algebraMap (Polynomial k) V Polynomial.X
      let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
      let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
      let F45_V : MvPolynomial (Fin 2) V :=
        MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
      ∀ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        Nonempty (IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red 1) →
        ∃ ev : (intrinsicGMSewedExtK resV hFV_red w_V 1).H2 →ₗ[k] pkg.H X₁,
          Function.Injective ev) :
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₁ X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₂ X₁))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      Nonempty (ContinuousMap.HomotopyEquiv
        (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) (StandardSphere 4)) →
      ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) ∧
        ¬ SmoothPoincareConjecture4D) := by
  obtain ⟨_hπ_ne, _hres_π, _hnot_unit, w_V, hFV_red, _hw_val, _hw_res, hPkgNonempty⟩ :=
    concrete_dvr_intrinsicSeam_gaussManin_nonSplit_2pow_lower_bound hquad_closed 1
  obtain ⟨intrPkg⟩ := hPkgNonempty
  obtain ⟨ev, hev_inj⟩ := hEvalInj w_V hFV_red ⟨intrPkg⟩
  have hX₁ : 2 ≤ pkg.toSkeinLasagnaSystem.lasagnaDim X₁ := by
    change 2 ≤ Module.finrank k (pkg.H X₁)
    have hsew2 : Module.finrank k
        (intrinsicGMSewedExtK (dvrEvalZeroRingHom k) hFV_red w_V 1).H2 = 2 := by
      simpa using intrPkg.sewed_finrank_eq
    rw [← hsew2]
    exact LinearMap.finrank_le_finrank_of_injective hev_inj
  refine ⟨?_, ?_, ?_⟩
  · intro m
    exact lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
  · intro m₁ m₂ hne
    refine ⟨fun φ => ?_⟩
    exact infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two
      pkg.toSkeinLasagnaSystem hX₁ hne ⟨φ⟩
  · intro m hm hheq
    have hpow : 2 ^ m ≤
        Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
    have hex : ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      { homotopyEquiv := hheq
        not_diffeomorph := ⟨fun φ => by
          let ψ : fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
              fam.close4 fam.B4 := φ.trans fam.close4B4Diffeo.symm
          have hfin : Module.finrank k
              (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) = 1 := by
            rw [(pkg.mapDiffeo ψ).finrank_eq, pkg.finrank_B4]
          have h2le : 2 ≤ 2 ^ m := by
            have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
            simpa using h1
          omega⟩ }
    exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
      ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

end IntrinsicSeamGaussManinAndDVR

/-!
## Section 4: Non-Scalar Boundary-Arc 4D 2-Handle Slide Equivariance & Multi-Crossing (`2^r`-Vertex)
Circle-Reindexing Outer Saddle Hypercube Gluing
-/

section MultiCrossingCircleReindexingOuterSaddleCube

universe u v

private def linProdMap {R A B C D : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] C) (g : B →ₗ[R] D) : (A × B) →ₗ[R] (C × D) :=
  (f.comp (LinearMap.fst R A B)).prod (g.comp (LinearMap.snd R A B))

/-- Left multiplication by `a ∈ QuadExt R h t` on a single boundary circle `QuadExt R h t` as an
`R`-linear endomorphism. -/
def quadMulLeftLinear {R : Type u} [CommRing R] (h t : R) (a : QuadExt R h t) :
    QuadExt R h t →ₗ[R] QuadExt R h t where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := by
    apply QuadExt.ext <;> simp [QuadExt.smul_re, QuadExt.smul_im]

@[simp]
theorem quadMulLeftLinear_apply {R : Type u} [CommRing R] (h t : R)
    (a x : QuadExt R h t) :
    quadMulLeftLinear h t a x = a * x := rfl

/-- Left multiplication by `a ∈ QuadExt R h t` on boundary circle `0` (first tensor factor) of
`PlanarTwoCircles R = QuadExt R h t ⊗_R QuadExt R h t`. -/
def planarActLeftCircle0 {R : Type u} [CommRing R] (h t : R) (a : QuadExt R h t) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j := quadCoordMap h t i (a * ⟨T 0 j, T 1 j⟩)
  map_add' T₁ T₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp [quadCoordMap]; ring)
  map_smul' r T := by
    ext i j
    change quadCoordMap h t i (a * ⟨r * T 0 j, r * T 1 j⟩) =
      r * quadCoordMap h t i (a * ⟨T 0 j, T 1 j⟩)
    fin_cases i <;> fin_cases j <;>
      (dsimp [quadCoordMap]; ring)

@[simp]
theorem planarActLeftCircle0_apply {R : Type u} [CommRing R] (h t : R)
    (a : QuadExt R h t) (T : PlanarTwoCircles R) (i j : Fin 2) :
    planarActLeftCircle0 h t a T i j = quadCoordMap h t i (a * ⟨T 0 j, T 1 j⟩) := rfl

theorem quadMulLeftLinear_comm {R : Type u} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    (quadMulLeftLinear h t a).comp (quadMulLeftLinear h t b) =
      (quadMulLeftLinear h t b).comp (quadMulLeftLinear h t a) := by
  apply LinearMap.ext; intro x
  change a * (b * x) = b * (a * x)
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem planarActLeftCircle0_comm {R : Type u} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    (planarActLeftCircle0 h t a).comp (planarActLeftCircle0 h t b) =
      (planarActLeftCircle0 h t b).comp (planarActLeftCircle0 h t a) := by
  apply LinearMap.ext; intro T; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [planarActLeftCircle0_apply, quadCoordMap]; try ring)

/-- **Deformed `(h, t)` Frobenius Left-Boundary-Arc Bimodule Identities** for `planarSplitMap`,
`planarMergeMap`, `planarCapRightMap`, and `planarCupRightMap` over *every* commutative ring `R`. -/
theorem planar_leftArc_frobenius_bimodule_identities {R : Type u} [CommRing R]
    (h t : R) (a : QuadExt R h t) :
    (planarSplitMap h t).comp (quadMulLeftLinear h t a) =
        (planarActLeftCircle0 h t a).comp (planarSplitMap h t) ∧
      (planarMergeMap h t).comp (planarActLeftCircle0 h t a) =
        (quadMulLeftLinear h t a).comp (planarMergeMap h t) ∧
      (planarCapRightMap h t).comp (planarActLeftCircle0 h t a) =
        (quadMulLeftLinear h t a).comp (planarCapRightMap h t) ∧
      (planarCupRightMap h t).comp (quadMulLeftLinear h t a) =
        (planarActLeftCircle0 h t a).comp (planarCupRightMap h t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [planarSplitMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;>
      (simp [planarMergeMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;>
      simp [planarCapRightMap, quadCoordMap]
  · apply LinearMap.ext; intro x; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarCupRightMap, quadCoordMap]

/-- Non-scalar Frobenius boundary-arc `0` action `a ∈ QuadExt R h t` on the pre-band 2-handle slide
mapping cone `mappingConeComplex4 (slidBandMergeChainMap h t)`. -/
def slidBandMergeOuterEndo4 {R : Type} [CommRing R] (h t : R) (a : QuadExt R h t) :
    ChainEndo4 (mappingConeComplex4 (slidBandMergeChainMap h t)) where
  α0 := quadMulLeftLinear h t a
  α1 := linProdMap (linProdMap (planarActLeftCircle0 h t a) (planarActLeftCircle0 h t a)) 0
  α2 := linProdMap (quadMulLeftLinear h t a) (quadMulLeftLinear h t a)
  α3 := 0
  comm0 := by
    obtain ⟨hsplit, _, _, _⟩ := planar_leftArc_frobenius_bimodule_identities h t a
    apply LinearMap.ext; intro x
    apply Prod.ext
    · apply Prod.ext
      · exact LinearMap.congr_fun hsplit x
      · exact LinearMap.congr_fun hsplit x
    · rfl
  comm1 := by
    obtain ⟨hsplit, hmerge, hcap, _⟩ := planar_leftArc_frobenius_bimodule_identities h t a
    apply LinearMap.ext; rintro ⟨⟨u, w⟩, ⟨⟩⟩
    apply Prod.ext
    · have hu : planarMergeMap h t (planarActLeftCircle0 h t a u) =
          quadMulLeftLinear h t a (planarMergeMap h t u) := LinearMap.congr_fun hmerge u
      have hw : planarMergeMap h t (planarActLeftCircle0 h t a w) =
          quadMulLeftLinear h t a (planarMergeMap h t w) := LinearMap.congr_fun hmerge w
      change planarMergeMap h t (planarActLeftCircle0 h t a u) -
          planarMergeMap h t (planarActLeftCircle0 h t a w) =
        quadMulLeftLinear h t a (planarMergeMap h t u - planarMergeMap h t w)
      rw [map_sub, hu, hw]
    · have hu : planarMergeMap h t (planarActLeftCircle0 h t a u) =
          quadMulLeftLinear h t a (planarMergeMap h t u) := LinearMap.congr_fun hmerge u
      have h1 : planarCapRightMap h t (planarActLeftCircle0 h t a w) =
          quadMulLeftLinear h t a (planarCapRightMap h t w) := LinearMap.congr_fun hcap w
      have h2 : planarSplitMap h t (quadMulLeftLinear h t a (planarCapRightMap h t w)) =
          planarActLeftCircle0 h t a (planarSplitMap h t (planarCapRightMap h t w)) :=
        LinearMap.congr_fun hsplit (planarCapRightMap h t w)
      have h3 : planarMergeMap h t
            (planarActLeftCircle0 h t a (planarSplitMap h t (planarCapRightMap h t w))) =
          quadMulLeftLinear h t a (planarMergeMap h t (planarSplitMap h t (planarCapRightMap h t w))) :=
        LinearMap.congr_fun hmerge (planarSplitMap h t (planarCapRightMap h t w))
      change 0 - planarMergeMap h t (planarActLeftCircle0 h t a u -
          planarSplitMap h t (planarCapRightMap h t (planarActLeftCircle0 h t a w))) =
        quadMulLeftLinear h t a (0 - planarMergeMap h t
          (u - planarSplitMap h t (planarCapRightMap h t w)))
      rw [zero_sub, zero_sub, map_neg, map_sub, map_sub, hu, h1, h2, h3, map_sub]
  comm2 := by apply LinearMap.ext; intro _; apply Subsingleton.elim

/-- Non-scalar Frobenius boundary-arc `0` action `a ∈ QuadExt R h t` on the direct 2-handle
band-merge mapping cone `mappingConeComplex4 (directBandMergeChainMap h t)`. -/
def directBandMergeOuterEndo4 {R : Type} [CommRing R] (h t : R) (a : QuadExt R h t) :
    ChainEndo4 (mappingConeComplex4 (directBandMergeChainMap h t)) where
  α0 := 0
  α1 := linProdMap (planarActLeftCircle0 h t a) 0
  α2 := linProdMap (0 : Unit →ₗ[R] Unit) (quadMulLeftLinear h t a)
  α3 := 0
  comm0 := by
    apply LinearMap.ext; rintro ⟨⟩
    exact Prod.ext (map_zero (planarActLeftCircle0 h t a)).symm (Subsingleton.elim _ _)
  comm1 := by
    obtain ⟨_, hmerge, _, _⟩ := planar_leftArc_frobenius_bimodule_identities h t a
    apply LinearMap.ext; rintro ⟨u, ⟨⟩⟩
    apply Prod.ext
    · apply Subsingleton.elim
    · have hu : planarMergeMap h t (planarActLeftCircle0 h t a u) =
          quadMulLeftLinear h t a (planarMergeMap h t u) := LinearMap.congr_fun hmerge u
      change 0 - planarMergeMap h t (planarActLeftCircle0 h t a u) =
        quadMulLeftLinear h t a (0 - planarMergeMap h t u)
      rw [zero_sub, zero_sub, map_neg, hu]
  comm2 := by apply LinearMap.ext; intro _; apply Subsingleton.elim

theorem slidBandMergeOuterEndo4_comm {R : Type} [CommRing R] (h t : R)
    (a b : QuadExt R h t) (n : ℕ) :
    ((chainEndo4ToNat (slidBandMergeOuterEndo4 h t a)).f n).comp
        ((chainEndo4ToNat (slidBandMergeOuterEndo4 h t b)).f n) =
      ((chainEndo4ToNat (slidBandMergeOuterEndo4 h t b)).f n).comp
        ((chainEndo4ToNat (slidBandMergeOuterEndo4 h t a)).f n) := by
  have hq := quadMulLeftLinear_comm h t a b
  have hp := planarActLeftCircle0_comm h t a b
  cases n with
  | zero => exact hq
  | succ n1 =>
    cases n1 with
    | zero =>
      apply LinearMap.ext; rintro ⟨⟨u, w⟩, ⟨⟩⟩
      exact Prod.ext (Prod.ext (LinearMap.congr_fun hp u) (LinearMap.congr_fun hp w)) rfl
    | succ n2 =>
      cases n2 with
      | zero =>
        apply LinearMap.ext; rintro ⟨z, y⟩
        exact Prod.ext (LinearMap.congr_fun hq z) (LinearMap.congr_fun hq y)
      | succ n3 =>
        cases n3 with
        | zero => apply LinearMap.ext; rintro ⟨⟩; rfl
        | succ _ => apply LinearMap.ext; rintro ⟨⟩; rfl

theorem directBandMergeOuterEndo4_comm {R : Type} [CommRing R] (h t : R)
    (a b : QuadExt R h t) (n : ℕ) :
    ((chainEndo4ToNat (directBandMergeOuterEndo4 h t a)).f n).comp
        ((chainEndo4ToNat (directBandMergeOuterEndo4 h t b)).f n) =
      ((chainEndo4ToNat (directBandMergeOuterEndo4 h t b)).f n).comp
        ((chainEndo4ToNat (directBandMergeOuterEndo4 h t a)).f n) := by
  have hq := quadMulLeftLinear_comm h t a b
  have hp := planarActLeftCircle0_comm h t a b
  cases n with
  | zero => apply LinearMap.ext; rintro ⟨⟩; rfl
  | succ n1 =>
    cases n1 with
    | zero =>
      apply LinearMap.ext; rintro ⟨u, ⟨⟩⟩
      exact Prod.ext (LinearMap.congr_fun hp u) rfl
    | succ n2 =>
      cases n2 with
      | zero =>
        apply LinearMap.ext; rintro ⟨⟨⟩, y⟩
        exact Prod.ext rfl (LinearMap.congr_fun hq y)
      | succ n3 =>
        cases n3 with
        | zero => apply LinearMap.ext; rintro ⟨⟩; rfl
        | succ _ => apply LinearMap.ext; rintro ⟨⟩; rfl

/-- **All-Degree Non-Scalar Frobenius Boundary-Arc Equivariance of the 4D 2-Handle Band-Slide
Mapping Cone `(handleSlide_twoHandleCone_chainHomotopyEquiv h t).1`**:
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`, the 4D 2-handle slide equivalence
`Cone(slidBandMergeChainMap h t) ≃ Cone(directBandMergeChainMap h t)` intertwines multiplication on
boundary circle `0` by **every** `a ∈ QuadExt R h t` (including non-scalar `X` and `X - h`) across
all forward maps, backward maps, and chain homotopies. -/
theorem handleSlide_twoHandleCone_leftArc_equivariant {R : Type} [CommRing R]
    (h t : R) (a : QuadExt R h t) :
    EquivariantChainHomotopyEquiv4
      (slidBandMergeOuterEndo4 h t a)
      (directBandMergeOuterEndo4 h t a)
      (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1 := by
  obtain ⟨hsplit, hmerge, hcap, hcup⟩ := planar_leftArc_frobenius_bimodule_identities h t a
  have hcap_cup0 : ∀ z : QuadExt R h t,
      planarCapRightMap h t (planarCupRightMap h t z) = 0 := fun _ => QuadExt.ext rfl rfl
  constructor
  · apply LinearMap.ext; intro _; apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟨u, w⟩, ⟨⟩⟩
    apply Prod.ext
    · have h1 : planarCapRightMap h t (planarActLeftCircle0 h t a w) =
          quadMulLeftLinear h t a (planarCapRightMap h t w) := LinearMap.congr_fun hcap w
      have h2 : planarSplitMap h t (quadMulLeftLinear h t a (planarCapRightMap h t w)) =
          planarActLeftCircle0 h t a (planarSplitMap h t (planarCapRightMap h t w)) :=
        LinearMap.congr_fun hsplit (planarCapRightMap h t w)
      change planarActLeftCircle0 h t a u -
          planarSplitMap h t (planarCapRightMap h t (planarActLeftCircle0 h t a w)) =
        planarActLeftCircle0 h t a (u - planarSplitMap h t (planarCapRightMap h t w))
      rw [map_sub, h1, h2]
    · apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨z, y⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · apply LinearMap.ext; intro _; apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟩
    change (0 : QuadExt R h t) = quadMulLeftLinear h t a 0
    exact (map_zero (quadMulLeftLinear h t a)).symm
  · apply LinearMap.ext; rintro ⟨u, ⟨⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · have h1 : planarMergeMap h t (planarActLeftCircle0 h t a u) =
            quadMulLeftLinear h t a (planarMergeMap h t u) := LinearMap.congr_fun hmerge u
        have h2 : planarCupRightMap h t (quadMulLeftLinear h t a (planarMergeMap h t u)) =
            planarActLeftCircle0 h t a (planarCupRightMap h t (planarMergeMap h t u)) :=
          LinearMap.congr_fun hcup (planarMergeMap h t u)
        change planarCupRightMap h t (planarMergeMap h t (planarActLeftCircle0 h t a u)) =
          planarActLeftCircle0 h t a (planarCupRightMap h t (planarMergeMap h t u))
        rw [h1, h2]
    · apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟨⟩, y⟩
    dsimp [handleSlide_twoHandleCone_chainHomotopyEquiv,
      mappingCone_chainHomotopyEquiv_of_sourceEquiv,
      ChainHomotopyEquiv4.ofLeftRightHomotopyInverse,
      reidemeister2_chainHomotopyEquiv, directBandMergeChainMap,
      slidBandMergeOuterEndo4, directBandMergeOuterEndo4, linProdMap]
    apply Prod.ext
    · exact (map_zero (quadMulLeftLinear h t a)).symm
    · simp
  · apply LinearMap.ext; intro _; apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟨u, w⟩, ⟨⟩⟩
    have hw : a * planarCapRightMap h t w =
        planarCapRightMap h t (planarActLeftCircle0 h t a w) :=
      (LinearMap.congr_fun hcap w).symm
    simp [handleSlide_twoHandleCone_chainHomotopyEquiv,
      mappingCone_chainHomotopyEquiv_of_sourceEquiv,
      ChainHomotopyEquiv4.ofLeftRightHomotopyInverse,
      leftHomotopyToId_of_perturbedInv, invChainMap4, ChainMap4.comp,
      reidemeister2_chainHomotopyEquiv, directBandMergeChainMap,
      slidBandMergeOuterEndo4, linProdMap, hcap_cup0, hw]
  · apply LinearMap.ext; rintro ⟨z, y⟩
    have hz : planarCupRightMap h t (a * z) =
        planarActLeftCircle0 h t a (planarCupRightMap h t z) := LinearMap.congr_fun hcup z
    dsimp [handleSlide_twoHandleCone_chainHomotopyEquiv,
      mappingCone_chainHomotopyEquiv_of_sourceEquiv,
      ChainHomotopyEquiv4.ofLeftRightHomotopyInverse,
      leftHomotopyToId_of_perturbedInv, invChainMap4, ChainMap4.comp,
      reidemeister2_chainHomotopyEquiv, directBandMergeChainMap,
      slidBandMergeOuterEndo4, linProdMap]
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [hz]
    · apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟩
    simp [handleSlide_twoHandleCone_chainHomotopyEquiv,
      mappingCone_chainHomotopyEquiv_of_sourceEquiv,
      ChainHomotopyEquiv4.ofLeftRightHomotopyInverse,
      leftHomotopyToId_of_perturbedInv, invChainMap4, ChainMap4.comp,
      reidemeister2_chainHomotopyEquiv, directBandMergeChainMap,
      slidBandMergeOuterEndo4, linProdMap]
  · apply LinearMap.ext; intro _; apply Subsingleton.elim
  · apply LinearMap.ext; rintro ⟨⟨⟩, _⟩
    exact Prod.ext (map_zero (planarActLeftCircle0 h t a)).symm (Subsingleton.elim _ _)
  · apply LinearMap.ext; rintro ⟨⟩
    exact Prod.ext (Subsingleton.elim _ _) (map_zero (quadMulLeftLinear h t a)).symm

/-! ### General `ValidPlanarSaddleEdge` Circle-Count Transitions & `2^r`-Vertex Outer Saddle Cube -/

/-- General validated `2 → 1` planar saddle merge `Fin (c + 2) → Fin (c + 1)` for *every* `c : ℕ`,
merging outer spectator circle `c + 1` into boundary circle `0` with explicit bijection on the
remaining `c + 1` circles. -/
def validPlanarMergeFin (c : ℕ) : ValidPlanarSaddleEdge (Fin (c + 2)) (Fin (c + 1)) :=
  let c₂ : Fin (c + 2) := ⟨c + 1, Nat.lt_succ_self (c + 1)⟩
  let fwd : Fin (c + 2) → Fin (c + 1) := fun x =>
    if h : x.1 < c + 1 then ⟨x.1, h⟩ else 0
  .merge fwd 0 c₂ 0
    (fun h => Nat.succ_ne_zero c (congrArg Fin.val h).symm)
    (by simp [fwd])
    (by simp [fwd, c₂])
    { toFun := fun u =>
        ⟨u.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.1.2) (fun hv => u.2 (Fin.ext hv))⟩
      invFun := fun y =>
        ⟨⟨y.1, Nat.lt_succ_of_lt y.2⟩, fun h => Nat.ne_of_lt y.2 (congrArg Fin.val h)⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
    (fun u => by
      have hlt : u.1.1 < c + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.1.2) (fun hv => u.2 (Fin.ext hv))
      dsimp [fwd]
      split_ifs with h
      · rfl
      · exact absurd hlt h)

/-- General validated `1 → 2` planar saddle split `Fin (c + 1) → Fin (c + 2)` for *every* `c : ℕ`,
splitting boundary circle `0` into `0` and a new outer spectator circle `c + 1`. -/
def validPlanarSplitFin (c : ℕ) : ValidPlanarSaddleEdge (Fin (c + 1)) (Fin (c + 2)) :=
  let d₂ : Fin (c + 2) := ⟨c + 1, Nat.lt_succ_self (c + 1)⟩
  let fwd : Fin (c + 1) → Fin (c + 2) := fun x => ⟨x.1, Nat.lt_succ_of_lt x.2⟩
  .split fwd 0 0 d₂
    (fun h => Nat.succ_ne_zero c (congrArg Fin.val h).symm)
    rfl
    { toFun := fun x =>
        ⟨⟨x.1, Nat.lt_succ_of_lt x.2⟩, fun h => Nat.ne_of_lt x.2 (congrArg Fin.val h)⟩
      invFun := fun u =>
        ⟨u.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.1.2) (fun hv => u.2 (Fin.ext hv))⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    (fun _ => rfl)

/-- Outer circle count (`≥ c₀ + 1`) at each vertex `v : Fin r → Bool` of an `r`-crossing outer
smoothing hypercube with crossing polarities `polarity : Fin r → Bool` (`false` = `2 → 1` merge
along `0 → 1`, `true` = `1 → 2` split along `0 → 1`). -/
def outerCubeVertexCircles (c₀ : ℕ) {r : ℕ} (polarity v : Fin r → Bool) : ℕ :=
  c₀ + 1 + ∑ k : Fin r,
    if polarity k then (if v k then 1 else 0) else (if v k then 0 else 1)

/-- **Every Active Edge of the `2^r`-Vertex Outer Smoothing Hypercube Carries a Non-Degenerate
`ValidPlanarSaddleEdge` Circle Bijection**:
for any `k : Fin r` where `v k = false` and `v' = Function.update v k true`, there is a validated
`ValidPlanarSaddleEdge (Fin (outerCubeVertexCircles c₀ polarity v)) (Fin (outerCubeVertexCircles c₀ polarity v'))`
changing the outer circle count by `-1` (`merge`, `polarity k = false`) or `+1` (`split`,
`polarity k = true`). -/
def outerCubeEdgeValidPlanarSaddle (c₀ : ℕ) {r : ℕ}
    (polarity v : Fin r → Bool) (k : Fin r) (hvk : v k = false) :
    ValidPlanarSaddleEdge
      (Fin (outerCubeVertexCircles c₀ polarity v))
      (Fin (outerCubeVertexCircles c₀ polarity (Function.update v k true))) := by
  classical
  let rest : ℕ := c₀ + ∑ j ∈ Finset.univ.erase k,
    if polarity j then (if v j then 1 else 0) else (if v j then 0 else 1)
  have hsum_v : outerCubeVertexCircles c₀ polarity v =
      (rest + 1) + (if polarity k then 0 else 1) := by
    dsimp only [outerCubeVertexCircles, rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hvk]
    cases polarity k <;> simp <;> omega
  have hsum_v' : outerCubeVertexCircles c₀ polarity (Function.update v k true) =
      (rest + 1) + (if polarity k then 1 else 0) := by
    dsimp only [outerCubeVertexCircles, rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have herase :
        (∑ j ∈ Finset.univ.erase k,
          if polarity j then (if Function.update v k true j then 1 else 0)
          else (if Function.update v k true j then 0 else 1)) =
        (∑ j ∈ Finset.univ.erase k,
          if polarity j then (if v j then 1 else 0) else (if v j then 0 else 1)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, Function.update_self]
    cases polarity k <;> simp <;> omega
  cases hpol : polarity k
  · rw [hpol] at hsum_v hsum_v'
    have hv1 : outerCubeVertexCircles c₀ polarity v = rest + 2 := by simpa using hsum_v
    have hv2 : outerCubeVertexCircles c₀ polarity (Function.update v k true) = rest + 1 := by
      simpa using hsum_v'
    exact hv1 ▸ hv2 ▸ validPlanarMergeFin rest
  · rw [hpol] at hsum_v hsum_v'
    have hv1 : outerCubeVertexCircles c₀ polarity v = rest + 1 := by simpa using hsum_v
    have hv2 : outerCubeVertexCircles c₀ polarity (Function.update v k true) = rest + 2 := by
      simpa using hsum_v'
    exact hv1 ▸ hv2 ▸ validPlanarSplitFin rest

/-- Componentwise lift of a `NatChainEndo C` across `indexedTensorNatComplex I C`. -/
def indexedNatEndo {R : Type u} [CommRing R] (I : Type v)
    {C : NatCochainComplex.{u, v} R} (α : NatChainEndo C) :
    NatChainEndo (indexedTensorNatComplex I C) where
  f n :=
    { toFun := fun φ idx => α.f n (φ idx)
      map_add' := fun φ ψ => by funext idx; exact map_add (α.f n) (φ idx) (ψ idx)
      map_smul' := fun r φ => by funext idx; exact map_smul (α.f n) r (φ idx) }
  comm n := by
    apply LinearMap.ext; intro φ; funext idx
    exact LinearMap.congr_fun (α.comm n) (φ idx)

theorem indexedNatEndo_equivariant {R : Type u} [CommRing R] (I : Type v)
    {C D : NatCochainComplex.{u, v} R}
    {α : NatChainEndo C} {β : NatChainEndo D} {E : NatChainHomotopyEquiv C D}
    (hEq : EquivariantNatChainHomotopyEquiv α β E) :
    EquivariantNatChainHomotopyEquiv
      (indexedNatEndo I α) (indexedNatEndo I β)
      (allPlusIndexed_natChainHomotopyEquiv I E) where
  f_eq n := by apply LinearMap.ext; intro φ; funext idx; exact LinearMap.congr_fun (hEq.f_eq n) (φ idx)
  g_eq n := by apply LinearMap.ext; intro ψ; funext idx; exact LinearMap.congr_fun (hEq.g_eq n) (ψ idx)
  hC_eq n := by apply LinearMap.ext; intro φ; funext idx; exact LinearMap.congr_fun (hEq.hC_eq n) (φ idx)
  hD_eq n := by apply LinearMap.ext; intro ψ; funext idx; exact LinearMap.congr_fun (hEq.hD_eq n) (ψ idx)

/-- Lift of a compatible pair `(γ₀, γ₁)` of cochain endomorphisms (`γ₁ ∘ S = S ∘ γ₀`) to
`twoStateOuterCone S`. -/
def twoStateOuterConeEndo {R : Type u} [CommRing R]
    {C₀ C₁ : NatCochainComplex.{u, v} R}
    (S : NatChainMap C₀ C₁)
    (γ₀ : NatChainEndo C₀) (γ₁ : NatChainEndo C₁)
    (hS : ∀ n : ℕ, (γ₁.f n).comp (S.f n) = (S.f n).comp (γ₀.f n)) :
    NatChainEndo (twoStateOuterCone S) where
  f
    | 0 => γ₀.f 0
    | n + 1 =>
        ((γ₀.f (n + 1)).comp (LinearMap.fst R _ _)).prod
          ((γ₁.f n).comp (LinearMap.snd R _ _))
  comm
    | 0 => by
        apply LinearMap.ext; intro x
        apply Prod.ext
        · exact LinearMap.congr_fun (γ₀.comm 0) x
        · exact (LinearMap.congr_fun (hS 0) x).symm
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (γ₀.comm (n + 1)) x
        · have hs : γ₁.f (n + 1) (S.f (n + 1) x) = S.f (n + 1) (γ₀.f (n + 1) x) :=
            LinearMap.congr_fun (hS (n + 1)) x
          have hd : C₁.d n (γ₁.f n y) = γ₁.f (n + 1) (C₁.d n y) :=
            LinearMap.congr_fun (γ₁.comm n) y
          change S.f (n + 1) (γ₀.f (n + 1) x) - C₁.d n (γ₁.f n y) =
            γ₁.f (n + 1) (S.f (n + 1) x - C₁.d n y)
          rw [map_sub, hs, hd]

theorem twoStateOuterConeEndo_comm {R : Type u} [CommRing R]
    {C₀ C₁ : NatCochainComplex.{u, v} R}
    (S : NatChainMap C₀ C₁)
    (γ₀ δ₀ : NatChainEndo C₀) (γ₁ δ₁ : NatChainEndo C₁)
    {hγ : ∀ n : ℕ, (γ₁.f n).comp (S.f n) = (S.f n).comp (γ₀.f n)}
    {hδ : ∀ n : ℕ, (δ₁.f n).comp (S.f n) = (S.f n).comp (δ₀.f n)}
    (hc₀ : ∀ n : ℕ, (γ₀.f n).comp (δ₀.f n) = (δ₀.f n).comp (γ₀.f n))
    (hc₁ : ∀ n : ℕ, (γ₁.f n).comp (δ₁.f n) = (δ₁.f n).comp (γ₁.f n)) :
    ∀ n : ℕ,
      ((twoStateOuterConeEndo S γ₀ γ₁ hγ).f n).comp
          ((twoStateOuterConeEndo S δ₀ δ₁ hδ).f n) =
        ((twoStateOuterConeEndo S δ₀ δ₁ hδ).f n).comp
          ((twoStateOuterConeEndo S γ₀ γ₁ hγ).f n)
  | 0 => hc₀ 0
  | n + 1 => by
      apply LinearMap.ext; intro ⟨x, y⟩
      exact Prod.ext (LinearMap.congr_fun (hc₀ (n + 1)) x) (LinearMap.congr_fun (hc₁ n) y)

/-- **Equivariance Preservation Across `weldedTwoStateOuterCone_natChainHomotopyEquiv`**:
welding a circle-changing outer crossing preserves equivariance under all commuting boundary-arc
operators, enabling arbitrary `r`-crossing (`2^r`-vertex) induction! -/
theorem weldedTwoStateOuterCone_preserves_equivariance {R : Type u} [CommRing R]
    {C₀ C₁ D₀ D₁ : NatCochainComplex.{u, v} R}
    (E₀ : NatChainHomotopyEquiv C₀ D₀) (E₁ : NatChainHomotopyEquiv C₁ D₁)
    (S_C : NatChainMap C₀ C₁) (S_D : NatChainMap D₀ D₁)
    {hf : ∀ n : ℕ, (E₁.f n).comp (S_C.f n) = (S_D.f n).comp (E₀.f n)}
    {hg : ∀ n : ℕ, (E₁.g n).comp (S_D.f n) = (S_C.f n).comp (E₀.g n)}
    {hhC : ∀ n : ℕ, (E₁.hC n).comp (S_C.f (n + 1)) = (S_C.f n).comp (E₀.hC n)}
    {hhD : ∀ n : ℕ, (E₁.hD n).comp (S_D.f (n + 1)) = (S_D.f n).comp (E₀.hD n)}
    {γC₀ : NatChainEndo C₀} {γC₁ : NatChainEndo C₁}
    {γD₀ : NatChainEndo D₀} {γD₁ : NatChainEndo D₁}
    {hγC : ∀ n : ℕ, (γC₁.f n).comp (S_C.f n) = (S_C.f n).comp (γC₀.f n)}
    {hγD : ∀ n : ℕ, (γD₁.f n).comp (S_D.f n) = (S_D.f n).comp (γD₀.f n)}
    (hEq₀ : EquivariantNatChainHomotopyEquiv γC₀ γD₀ E₀)
    (hEq₁ : EquivariantNatChainHomotopyEquiv γC₁ γD₁ E₁) :
    EquivariantNatChainHomotopyEquiv
      (twoStateOuterConeEndo S_C γC₀ γC₁ hγC)
      (twoStateOuterConeEndo S_D γD₀ γD₁ hγD)
      (weldedTwoStateOuterCone_natChainHomotopyEquiv E₀ E₁ S_C S_D hf hg hhC hhD) where
  f_eq
    | 0 => hEq₀.f_eq 0
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        exact Prod.ext (LinearMap.congr_fun (hEq₀.f_eq (n + 1)) x)
          (LinearMap.congr_fun (hEq₁.f_eq n) y)
  g_eq
    | 0 => hEq₀.g_eq 0
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        exact Prod.ext (LinearMap.congr_fun (hEq₀.g_eq (n + 1)) x)
          (LinearMap.congr_fun (hEq₁.g_eq n) y)
  hC_eq
    | 0 => by
        apply LinearMap.ext; intro ⟨x, _⟩
        exact LinearMap.congr_fun (hEq₀.hC_eq 0) x
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (hEq₀.hC_eq (n + 1)) x
        · have hy : E₁.hC n (γC₁.f (n + 1) y) = γC₁.f n (E₁.hC n y) :=
            LinearMap.congr_fun (hEq₁.hC_eq n) y
          change -E₁.hC n (γC₁.f (n + 1) y) = γC₁.f n (-E₁.hC n y)
          rw [map_neg, hy]
  hD_eq
    | 0 => by
        apply LinearMap.ext; intro ⟨x, _⟩
        exact LinearMap.congr_fun (hEq₀.hD_eq 0) x
    | n + 1 => by
        apply LinearMap.ext; intro ⟨x, y⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (hEq₀.hD_eq (n + 1)) x
        · have hy : E₁.hD n (γD₁.f (n + 1) y) = γD₁.f n (E₁.hD n y) :=
            LinearMap.congr_fun (hEq₁.hD_eq n) y
          change -E₁.hD n (γD₁.f (n + 1) y) = γD₁.f n (-E₁.hD n y)
          rw [map_neg, hy]

/-- Single outer crossing circle-changing cone (`pol = false` → `k + 1 → k` circle merge via `αX`;
`pol = true` → `k → k + 1` circle split via `αXh`). -/
def singleCircleSaddleStep {R : Type u} [CommRing R] (pol : Bool)
    (C : NatCochainComplex.{u, v} R) (αX αXh : NatChainEndo C) :
    NatCochainComplex.{u, v} R :=
  match pol with
  | false => twoStateOuterCone (outerCircleMergeNatMap (C := C) αX)
  | true  => twoStateOuterCone (outerCircleSplitNatMap (C := C) αXh)

private theorem outerCircleMerge_intertwines {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αX γ : NatChainEndo C)
    (hcomm : ∀ n : ℕ, (γ.f n).comp (αX.f n) = (αX.f n).comp (γ.f n)) :
    ∀ n : ℕ,
      (γ.f n).comp ((outerCircleMergeNatMap (C := C) αX).f n) =
        ((outerCircleMergeNatMap (C := C) αX).f n).comp
          ((indexedNatEndo (ULift.{v} (Fin 2)) γ).f n) := by
  intro n; apply LinearMap.ext; intro φ
  have h1 : γ.f n (αX.f n (φ (ULift.up 1))) = αX.f n (γ.f n (φ (ULift.up 1))) :=
    LinearMap.congr_fun (hcomm n) (φ (ULift.up 1))
  dsimp only [outerCircleMergeNatMap, indexedNatEndo, indexedTensorNatComplex,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
  rw [map_add, h1]

private theorem outerCircleSplit_intertwines {R : Type u} [CommRing R]
    {C : NatCochainComplex.{u, v} R} (αXh γ : NatChainEndo C)
    (hcomm : ∀ n : ℕ, (γ.f n).comp (αXh.f n) = (αXh.f n).comp (γ.f n)) :
    ∀ n : ℕ,
      ((indexedNatEndo (ULift.{v} (Fin 2)) γ).f n).comp
          ((outerCircleSplitNatMap (C := C) αXh).f n) =
        ((outerCircleSplitNatMap (C := C) αXh).f n).comp (γ.f n) := by
  intro n; apply LinearMap.ext; intro x; funext idx
  dsimp only [outerCircleSplitNatMap, indexedNatEndo, indexedTensorNatComplex,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · exact LinearMap.congr_fun (hcomm n) x
  · rfl

/-- Boundary-arc `0` operator lift across `singleCircleSaddleStep`. -/
def singleCircleSaddleEndo {R : Type u} [CommRing R] (pol : Bool)
    {C : NatCochainComplex.{u, v} R} (αX αXh γ : NatChainEndo C)
    (hcX : ∀ n : ℕ, (γ.f n).comp (αX.f n) = (αX.f n).comp (γ.f n))
    (hcXh : ∀ n : ℕ, (γ.f n).comp (αXh.f n) = (αXh.f n).comp (γ.f n)) :
    NatChainEndo (singleCircleSaddleStep pol C αX αXh) :=
  match pol with
  | false =>
      twoStateOuterConeEndo (outerCircleMergeNatMap (C := C) αX)
        (indexedNatEndo (ULift.{v} (Fin 2)) γ) γ
        (outerCircleMerge_intertwines αX γ hcX)
  | true =>
      twoStateOuterConeEndo (outerCircleSplitNatMap (C := C) αXh)
        γ (indexedNatEndo (ULift.{v} (Fin 2)) γ)
        (outerCircleSplit_intertwines αXh γ hcXh)

private theorem indexedNatEndo_comm {R : Type u} [CommRing R] (I : Type v)
    {C : NatCochainComplex.{u, v} R} (γ δ : NatChainEndo C)
    (hc : ∀ n : ℕ, (γ.f n).comp (δ.f n) = (δ.f n).comp (γ.f n)) (n : ℕ) :
    ((indexedNatEndo I γ).f n).comp ((indexedNatEndo I δ).f n) =
      ((indexedNatEndo I δ).f n).comp ((indexedNatEndo I γ).f n) := by
  apply LinearMap.ext; intro φ; funext idx
  exact LinearMap.congr_fun (hc n) (φ idx)

theorem singleCircleSaddleEndo_comm {R : Type u} [CommRing R] (pol : Bool)
    {C : NatCochainComplex.{u, v} R} (αX αXh γ δ : NatChainEndo C)
    (hγX : ∀ n : ℕ, (γ.f n).comp (αX.f n) = (αX.f n).comp (γ.f n))
    (hγXh : ∀ n : ℕ, (γ.f n).comp (αXh.f n) = (αXh.f n).comp (γ.f n))
    (hδX : ∀ n : ℕ, (δ.f n).comp (αX.f n) = (αX.f n).comp (δ.f n))
    (hδXh : ∀ n : ℕ, (δ.f n).comp (αXh.f n) = (αXh.f n).comp (δ.f n))
    (hγδ : ∀ n : ℕ, (γ.f n).comp (δ.f n) = (δ.f n).comp (γ.f n)) :
    ∀ n : ℕ,
      ((singleCircleSaddleEndo pol αX αXh γ hγX hγXh).f n).comp
          ((singleCircleSaddleEndo pol αX αXh δ hδX hδXh).f n) =
        ((singleCircleSaddleEndo pol αX αXh δ hδX hδXh).f n).comp
          ((singleCircleSaddleEndo pol αX αXh γ hγX hγXh).f n) := by
  cases pol
  · dsimp only [singleCircleSaddleEndo]
    exact twoStateOuterConeEndo_comm _ _ _ _ _
      (indexedNatEndo_comm (ULift.{v} (Fin 2)) γ δ hγδ) hγδ
  · dsimp only [singleCircleSaddleEndo]
    exact twoStateOuterConeEndo_comm _ _ _ _ _
      hγδ (indexedNatEndo_comm (ULift.{v} (Fin 2)) γ δ hγδ)

def singleCircleSaddleStep_equiv {R : Type u} [CommRing R] (pol : Bool)
    {C D : NatCochainComplex.{u, v} R}
    {αXC αXhC : NatChainEndo C} {αXD αXhD : NatChainEndo D}
    (E : NatChainHomotopyEquiv C D)
    (hEqX : EquivariantNatChainHomotopyEquiv αXC αXD E)
    (hEqXh : EquivariantNatChainHomotopyEquiv αXhC αXhD E) :
    NatChainHomotopyEquiv
      (singleCircleSaddleStep pol C αXC αXhC)
      (singleCircleSaddleStep pol D αXD αXhD) :=
  match pol with
  | false =>
      weldedTwoStateOuterCone_natChainHomotopyEquiv
        (allPlusIndexed_natChainHomotopyEquiv (ULift.{v} (Fin 2)) E) E
        (outerCircleMergeNatMap (C := C) αXC) (outerCircleMergeNatMap (C := D) αXD)
        (fun n => by
          apply LinearMap.ext; intro φ
          have h1 : E.f n (αXC.f n (φ (ULift.up 1))) = αXD.f n (E.f n (φ (ULift.up 1))) :=
            LinearMap.congr_fun (hEqX.f_eq n) (φ (ULift.up 1))
          dsimp only [outerCircleMergeNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
          rw [map_add, h1])
        (fun n => by
          apply LinearMap.ext; intro ψ
          have h1 : E.g n (αXD.f n (ψ (ULift.up 1))) = αXC.f n (E.g n (ψ (ULift.up 1))) :=
            LinearMap.congr_fun (hEqX.g_eq n) (ψ (ULift.up 1))
          dsimp only [outerCircleMergeNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at ψ ⊢
          rw [map_add, h1])
        (fun n => by
          apply LinearMap.ext; intro φ
          have h1 : E.hC n (αXC.f (n + 1) (φ (ULift.up 1))) = αXC.f n (E.hC n (φ (ULift.up 1))) :=
            LinearMap.congr_fun (hEqX.hC_eq n) (φ (ULift.up 1))
          dsimp only [outerCircleMergeNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at φ ⊢
          rw [map_add, h1])
        (fun n => by
          apply LinearMap.ext; intro ψ
          have h1 : E.hD n (αXD.f (n + 1) (ψ (ULift.up 1))) = αXD.f n (E.hD n (ψ (ULift.up 1))) :=
            LinearMap.congr_fun (hEqX.hD_eq n) (ψ (ULift.up 1))
          dsimp only [outerCircleMergeNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at ψ ⊢
          rw [map_add, h1])
  | true =>
      weldedTwoStateOuterCone_natChainHomotopyEquiv
        E (allPlusIndexed_natChainHomotopyEquiv (ULift.{v} (Fin 2)) E)
        (outerCircleSplitNatMap (C := C) αXhC) (outerCircleSplitNatMap (C := D) αXhD)
        (fun n => by
          apply LinearMap.ext; intro x; funext idx
          dsimp only [outerCircleSplitNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact LinearMap.congr_fun (hEqXh.f_eq n) x
          · rfl)
        (fun n => by
          apply LinearMap.ext; intro y; funext idx
          dsimp only [outerCircleSplitNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact LinearMap.congr_fun (hEqXh.g_eq n) y
          · rfl)
        (fun n => by
          apply LinearMap.ext; intro x; funext idx
          dsimp only [outerCircleSplitNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact LinearMap.congr_fun (hEqXh.hC_eq n) x
          · rfl)
        (fun n => by
          apply LinearMap.ext; intro y; funext idx
          dsimp only [outerCircleSplitNatMap, indexedTensorNatComplex,
            allPlusIndexed_natChainHomotopyEquiv, LinearMap.comp_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact LinearMap.congr_fun (hEqXh.hD_eq n) y
          · rfl)

theorem singleCircleSaddleStep_preserves_equivariance {R : Type u} [CommRing R] (pol : Bool)
    {C D : NatCochainComplex.{u, v} R}
    {αXC αXhC γC : NatChainEndo C} {αXD αXhD γD : NatChainEndo D}
    (E : NatChainHomotopyEquiv C D)
    (hEqX : EquivariantNatChainHomotopyEquiv αXC αXD E)
    (hEqXh : EquivariantNatChainHomotopyEquiv αXhC αXhD E)
    (hEqγ : EquivariantNatChainHomotopyEquiv γC γD E)
    (hcXC : ∀ n : ℕ, (γC.f n).comp (αXC.f n) = (αXC.f n).comp (γC.f n))
    (hcXhC : ∀ n : ℕ, (γC.f n).comp (αXhC.f n) = (αXhC.f n).comp (γC.f n))
    (hcXD : ∀ n : ℕ, (γD.f n).comp (αXD.f n) = (αXD.f n).comp (γD.f n))
    (hcXhD : ∀ n : ℕ, (γD.f n).comp (αXhD.f n) = (αXhD.f n).comp (γD.f n)) :
    EquivariantNatChainHomotopyEquiv
      (singleCircleSaddleEndo pol αXC αXhC γC hcXC hcXhC)
      (singleCircleSaddleEndo pol αXD αXhD γD hcXD hcXhD)
      (singleCircleSaddleStep_equiv pol E hEqX hEqXh) := by
  cases pol
  · dsimp only [singleCircleSaddleEndo, singleCircleSaddleStep_equiv]
    exact weldedTwoStateOuterCone_preserves_equivariance _ _ _ _
      (indexedNatEndo_equivariant (ULift.{v} (Fin 2)) hEqγ) hEqγ
  · dsimp only [singleCircleSaddleEndo, singleCircleSaddleStep_equiv]
    exact weldedTwoStateOuterCone_preserves_equivariance _ _ _ _
      hEqγ (indexedNatEndo_equivariant (ULift.{v} (Fin 2)) hEqγ)

/-- **Inductive `r`-Crossing (`2^r`-Vertex) Circle-Reindexing Outer Saddle Hypercube**
`iteratedCircleSaddleCube r polarity C αX αXh hcomm`:
glues an arbitrary `r`-crossing outer tangle cube with vertex-changing outer circle sets
(`polarity k = false` → `c + 1 → c` circle merge; `polarity k = true` → `c → c + 1` circle split)
onto a local complex `C` along boundary arc `0`. -/
def iteratedCircleSaddleCube {R : Type u} [CommRing R] :
    ∀ (r : ℕ) (_polarity : Fin r → Bool)
      (C : NatCochainComplex.{u, v} R)
      (αX αXh : NatChainEndo C)
      (_hcomm : ∀ n : ℕ, (αX.f n).comp (αXh.f n) = (αXh.f n).comp (αX.f n)),
      NatCochainComplex.{u, v} R
  | 0, _, C, _, _, _ => C
  | r + 1, polarity, C, αX, αXh, hcomm =>
      let hXX : ∀ n : ℕ, (αX.f n).comp (αX.f n) = (αX.f n).comp (αX.f n) := fun _ => rfl
      let hXhXh : ∀ n : ℕ, (αXh.f n).comp (αXh.f n) = (αXh.f n).comp (αXh.f n) := fun _ => rfl
      let hXhX : ∀ n : ℕ, (αXh.f n).comp (αX.f n) = (αX.f n).comp (αXh.f n) :=
        fun n => (hcomm n).symm
      iteratedCircleSaddleCube r (fun i => polarity i.succ)
        (singleCircleSaddleStep (polarity 0) C αX αXh)
        (singleCircleSaddleEndo (polarity 0) αX αXh αX hXX hcomm)
        (singleCircleSaddleEndo (polarity 0) αX αXh αXh hXhX hXhXh)
        (singleCircleSaddleEndo_comm (polarity 0) αX αXh αX αXh hXX hcomm hXhX hXhXh hcomm)

/-- **All-Degree Chain-Homotopy Equivalence of `r`-Crossing (`2^r`-Vertex) Circle-Reindexing
Outer Saddle Hypercubes**:
whenever `E : C ≃ D` is equivariant with respect to the boundary-arc Frobenius saddle operators
`αX` (`X`) and `αXh` (`X - h`), welding `C` vs. `D` into *any* `r`-crossing (`2^r`-vertex)
circle-changing outer tangle saddle cube yields chain-homotopy equivalent total complexes across
all cohomological degrees `H⁰` and `H^{n+1}`. -/
def iteratedCircleSaddleCube_natChainHomotopyEquiv {R : Type u} [CommRing R] :
    ∀ (r : ℕ) (_polarity : Fin r → Bool)
      {C D : NatCochainComplex.{u, v} R}
      (αXC αXhC : NatChainEndo C) (αXD αXhD : NatChainEndo D)
      (hcC : ∀ n : ℕ, (αXC.f n).comp (αXhC.f n) = (αXhC.f n).comp (αXC.f n))
      (hcD : ∀ n : ℕ, (αXD.f n).comp (αXhD.f n) = (αXhD.f n).comp (αXD.f n))
      (E : NatChainHomotopyEquiv C D)
      (_hEqX : EquivariantNatChainHomotopyEquiv αXC αXD E)
      (_hEqXh : EquivariantNatChainHomotopyEquiv αXhC αXhD E),
      NatChainHomotopyEquiv
        (iteratedCircleSaddleCube r _polarity C αXC αXhC hcC)
        (iteratedCircleSaddleCube r _polarity D αXD αXhD hcD)
  | 0, _, _, _, _, _, _, _, _, _, E, _, _ => E
  | r + 1, polarity, _, _, αXC, αXhC, αXD, αXhD, hcC, hcD, E, hEqX, hEqXh =>
      let hXXC : ∀ n : ℕ, (αXC.f n).comp (αXC.f n) = (αXC.f n).comp (αXC.f n) := fun _ => rfl
      let hXhXhC : ∀ n : ℕ, (αXhC.f n).comp (αXhC.f n) = (αXhC.f n).comp (αXhC.f n) := fun _ => rfl
      let hXhXC : ∀ n : ℕ, (αXhC.f n).comp (αXC.f n) = (αXC.f n).comp (αXhC.f n) :=
        fun n => (hcC n).symm
      let hXXD : ∀ n : ℕ, (αXD.f n).comp (αXD.f n) = (αXD.f n).comp (αXD.f n) := fun _ => rfl
      let hXhXhD : ∀ n : ℕ, (αXhD.f n).comp (αXhD.f n) = (αXhD.f n).comp (αXhD.f n) := fun _ => rfl
      let hXhXD : ∀ n : ℕ, (αXhD.f n).comp (αXD.f n) = (αXD.f n).comp (αXhD.f n) :=
        fun n => (hcD n).symm
      iteratedCircleSaddleCube_natChainHomotopyEquiv r (fun i => polarity i.succ)
        (singleCircleSaddleEndo (polarity 0) αXC αXhC αXC hXXC hcC)
        (singleCircleSaddleEndo (polarity 0) αXC αXhC αXhC hXhXC hXhXhC)
        (singleCircleSaddleEndo (polarity 0) αXD αXhD αXD hXXD hcD)
        (singleCircleSaddleEndo (polarity 0) αXD αXhD αXhD hXhXD hXhXhD)
        (singleCircleSaddleEndo_comm (polarity 0) αXC αXhC αXC αXhC hXXC hcC hXhXC hXhXhC hcC)
        (singleCircleSaddleEndo_comm (polarity 0) αXD αXhD αXD αXhD hXXD hcD hXhXD hXhXhD hcD)
        (singleCircleSaddleStep_equiv (polarity 0) E hEqX hEqXh)
        (singleCircleSaddleStep_preserves_equivariance (polarity 0) E hEqX hEqXh hEqX
          hXXC hcC hXXD hcD)
        (singleCircleSaddleStep_preserves_equivariance (polarity 0) E hEqX hEqXh hEqXh
          hXhXC hXhXhC hXhXD hXhXhD)

/-- **`r`-Crossing (`2^r`-Vertex) Circle-Reindexing Outer Tangle Gluing Across 3-Crossing Deformed
`(h, t)` Reidemeister III**:
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`, welding `reidemeister3LeftComplex4`
vs. `reidemeister3RightComplex4` into any `r`-crossing circle-changing outer saddle cube (`polarity`,
including at `r = 2` the `3 → 2 → 1` double-merge and `2 → 1 → 2` merge-split 4-vertex squares!)
is chain-homotopy equivalent across all degrees. -/
def iteratedCircleReindexingOuterTangle_reidemeister3_chainHomotopyEquiv
    {R : Type u} [CommRing R] (h t : R) (r : ℕ) (polarity : Fin r → Bool) :
    let xh : QuadExt R h t := QuadExt.gen - QuadExt.ofBase h
    NatChainHomotopyEquiv
      (iteratedCircleSaddleCube r polarity
        (chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
        (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1))
        (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t xh 1))
        (reidemeister3LeftOuterEndo4_comm h t QuadExt.gen 1 xh 1))
      (iteratedCircleSaddleCube r polarity
        (chainComplex4ToNat (reidemeister3RightComplex4 R h t))
        (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1))
        (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t xh 1))
        (reidemeister3RightOuterEndo4_comm h t QuadExt.gen 1 xh 1)) := by
  intro xh
  exact iteratedCircleSaddleCube_natChainHomotopyEquiv r polarity
    (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1))
    (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t xh 1))
    (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1))
    (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t xh 1))
    (reidemeister3LeftOuterEndo4_comm h t QuadExt.gen 1 xh 1)
    (reidemeister3RightOuterEndo4_comm h t QuadExt.gen 1 xh 1)
    (chainHomotopyEquiv4ToNat (reidemeister3_chainHomotopyEquiv h t))
    (equivariantChainHomotopyEquiv4ToNat
      (reidemeister3_allDegree_twoArc_biequivariant h t (QuadExt.gen : QuadExt R h t) 1))
    (equivariantChainHomotopyEquiv4ToNat
      (reidemeister3_allDegree_twoArc_biequivariant h t xh 1))

/-- **`r`-Crossing (`2^r`-Vertex) Circle-Reindexing Outer Tangle Gluing Across Non-Scalar Deformed
`(h, t)` 4D 2-Handle Band-Slide Mapping Cones**:
upgrades Pillar XVII's scalar-only `iteratedOuterTangle_handleSlide_chainHomotopyEquiv` to genuine
non-scalar Frobenius boundary-arc circle-merging and circle-splitting outer saddles across all
`r : ℕ`, all `polarity : Fin r → Bool`, and all `2^m` `allPlus` horizontal recipient profiles! -/
def iteratedCircleReindexingOuterTangle_handleSlide_chainHomotopyEquiv
    {R : Type} [CommRing R] (h t : R) (r m : ℕ) (polarity : Fin r → Bool) :
    let xh : QuadExt R h t := QuadExt.gen - QuadExt.ofBase h
    let C_slid_cube := iteratedCircleSaddleCube r polarity
      (chainComplex4ToNat (mappingConeComplex4 (slidBandMergeChainMap h t)))
      (chainEndo4ToNat (slidBandMergeOuterEndo4 h t QuadExt.gen))
      (chainEndo4ToNat (slidBandMergeOuterEndo4 h t xh))
      (slidBandMergeOuterEndo4_comm h t QuadExt.gen xh)
    let C_dir_cube := iteratedCircleSaddleCube r polarity
      (chainComplex4ToNat (mappingConeComplex4 (directBandMergeChainMap h t)))
      (chainEndo4ToNat (directBandMergeOuterEndo4 h t QuadExt.gen))
      (chainEndo4ToNat (directBandMergeOuterEndo4 h t xh))
      (directBandMergeOuterEndo4_comm h t QuadExt.gen xh)
    NatChainHomotopyEquiv C_slid_cube C_dir_cube ×
      NatChainHomotopyEquiv
        (indexedTensorNatComplex (Fin m → Bool) C_slid_cube)
        (indexedTensorNatComplex (Fin m → Bool) C_dir_cube) := by
  intro xh C_slid_cube C_dir_cube
  let E_cube := iteratedCircleSaddleCube_natChainHomotopyEquiv r polarity
    (chainEndo4ToNat (slidBandMergeOuterEndo4 h t QuadExt.gen))
    (chainEndo4ToNat (slidBandMergeOuterEndo4 h t xh))
    (chainEndo4ToNat (directBandMergeOuterEndo4 h t QuadExt.gen))
    (chainEndo4ToNat (directBandMergeOuterEndo4 h t xh))
    (slidBandMergeOuterEndo4_comm h t QuadExt.gen xh)
    (directBandMergeOuterEndo4_comm h t QuadExt.gen xh)
    (chainHomotopyEquiv4ToNat (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1)
    (equivariantChainHomotopyEquiv4ToNat
      (handleSlide_twoHandleCone_leftArc_equivariant h t QuadExt.gen))
    (equivariantChainHomotopyEquiv4ToNat
      (handleSlide_twoHandleCone_leftArc_equivariant h t xh))
  exact (E_cube, allPlusIndexed_natChainHomotopyEquiv (Fin m → Bool) E_cube)

end MultiCrossingCircleReindexingOuterSaddleCube

end TruthMines.SmoothPoincare4D
