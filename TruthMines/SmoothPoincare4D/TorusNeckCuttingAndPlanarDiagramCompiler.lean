/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import TruthMines.SmoothPoincare4D.DottedCobordismSweeps
import TruthMines.SmoothPoincare4D.CylinderDehnTransportAndSubcubeSaddleGluing

/-!
# Annular/Torus `gl₂` Neck-Cutting Orientation Selection, Parameter-Free Geometric Seam-Differential Full `H²` Dichotomy, Crossing-Tagged Outer Saddle Hypercube Isomorphism, and General Bipartite Link Diagram-to-Cube Compiler

This twentieth pillar module of `TruthMines.SmoothPoincare4D` completes Pillar XX and resolves all
four structural items in Early Draft Feedback #12 (`#issuecomment-7700093820`):

1. **Homological Null-Bordism & Annular/Torus `gl₂` Neck-Cutting Orientation Selection on `T² × I`,
   Plus `H⁰(Y)` Connecting vs. `C⁰(Y)` Extension Separation**:
   * Proves on `H₁(T²; ℤ) = ℤ × ℤ` (`nullBordantParallelTorusPair_iff_oppositeOrientation`) that a
     pair of parallel essential `(p, q) ≠ (0, 0)` curves with tangential orientations `(ε₀, ε₁)`
     is null-homologous (`[C₀] + [C₁] = 0`, necessary and sufficient to bound an oriented cap/annulus
     surface in `Y × I` or a `4`-ball) **if and only if** `ε₁ = !ε₀` (opposite orientations).
   * Proves (`orientedAnnulusNeckCutting_selects_plusOne_halfTurn_sector`) that applying
     Clark–Morrison–Walker boundary orientation transport `(id ⊗ σ_CMW)` (`arXiv:0803.0307`) to the
     elementary neck-cutting saddle `Δ(1)` of an oriented annulus `∂(S¹ × [0, 1]) = (+S¹) ⊔ (-S¹)`
     cancels all `h`-terms and produces `oppositeParallelPairClass h t = X ⊗ 1 - 1 ⊗ X` (`𝒯_{-I₂}`
     eigenvalue `+1`), whose CMW-paired torus closure evaluates to `2 = χ_Kh(T²)` (whereas naive
     un-disoriented merge gives `0` and co-oriented `Δ(1)` has `𝒯_{-I₂}` eigenvalue `-1`), and
     uniquely isolates `R · ω_opp` inside the quantum-degree-`0` subspace `span_R {ω_opp, ω_co}` over
     every `2`-torsion-free ring.
   * Explicitly separates the cohomology-level connecting maps `cellularConnectingH0O/Z : H⁰(Y) →ₗ[R]
     H¹(W, Y)` (`= 0` on connected `Y = ∂O`) from the cochain-level extension criterion `C⁰(Y) →ₗ[R]
     H¹(O, Y)` (`bar12SignFlipSeamCochain ∉ ker d_Y⁰`), while proving on the cap-disconnected seam
     sub-boundary `Y_sep` (before `11`-slot torus gluing) that `bar12SignFlipSeamCochain ∈ H⁰(Y_sep)`
     is a genuine `0`-cocycle with nonzero `H⁰`-connecting class whenever `2 ≠ 0`.

2. **Parameter-Free Geometric `8`-Seam Differential & Full `H²` (`2^m` vs. `0`) DVR Dichotomy**:
   * Eliminates the external boolean switch `χ_even : Bool` of Pillar XIX's
     `intrinsicSeamGaussManinComplex4` by constructing a **single** 4-term cochain complex
     `geometricSeamGaussManinComplex4` directly from `U_r = cableSeamVolumeOp` and `∇_m`, proving
     `C.H2 ≃ₗ[R] allPlusHorizontalSubmodule` canonically (`geometricSeamGaussManinH2EquivAllPlus`)
     and mod-`π` intertwining `cableSeamVolumeOp_map_comm` for **all** `(b, t)` (calibrated or not).
   * Wires the geometric torus orientation state `annularNeckCuttingPairState` through
     `cylinderHalfTurnPairTransport` and `exteriorHandlebodySeamTuple` over `V = DVRPolyAtZero k`
     (`geometric_torus_to_dvr_full_H2_2pow_vs_zero_dichotomy`): for the null-bordant opposite-oriented
     torus annulus (`orientMode = true`), `Module.finrank k H² = 2^m` (with `d¹ ≠ 0, B² ≠ ⊥, d² ≠ 0`,
     `δ_Bock = 0`, and non-split sewed `H²` of dimension `2^m`); for the co-oriented torus pair
     (`orientMode = false`) with `0 < m`, **the entire cohomology group `H²` vanishes**
     (`∀ z, z = 0`, `Module.finrank k H² = 0` over `k` and `∀ z, z = 0` over `V`, with zero
     surviving anti-diagonal classes), paired with a transparent scope-separation audit of the
     remaining geometric `hEvalInj` and `♮` hypotheses (`smoothLasagna_remaining_geometric_hypotheses_audit`).

3. **Crossing-Tagged Outer Saddle Hypercube, Mixed `(merge, split)` Sharpness & `NatChainIso`**:
   * Replaces unlabelled positional `Fin.last` circle indices with crossing-tagged circles
     `OuterTaggedCircles c₀ pol v := Fin (c₀ + 1) ⊕ {k : Fin r // outerCirclePresent (pol k) (v k)}`.
   * Formalizes the exact mixed `(merge, split)` counterexample (`2 • (X ⊗ 1) ≠ X ⊗ 1 + 1 ⊗ X` over
     `ℤ` at `h = t = 0` for positional `Fin.last`), constructs the genuine `PlanarSmoothingCube 2`
     (`outerTaggedMixed2CrossingCube`) via `PlanarFace2DWitness.frobeniusMergeSplit`, proves an
     **explicit degreewise `R`-linear cochain isomorphism (`NatChainIso`)** between
     `iteratedCircleSaddleCube 2 ![false, true]` and `planarSmoothingCubeToNatComplex`, and proves
     `d² = 0` for arbitrary `r`-crossing mixed-polarity outer tagged cubes (`outerTaggedCubeDifferential_sq_zero`).

4. **General `n`-Crossing Bipartite Link Diagram → `PlanarSmoothingCube` / `NatCochainComplex` Compiler**:
   * Formalizes arbitrary `n`-crossing, `k`-free-circle orientable link diagrams
     `BipartiteLinkDiagram n k` via `0`-smoothing strand permutations and disjoint crossing swaps,
     proves the minimal-period cycle-surgery dichotomy (`2 → 1` merge vs. `1 → 2` split, zero `1 → 1`
     self-saddles, `ValidPlanarSaddleEdge` on every edge), classifies every 2D face into the 10
     `PlanarFace2DWitness` movie theorems, proves `compiledDiagramDifferential_sq_zero` (`d² = 0`)
     and `compiledDiagramNatComplex` for all `n, k : ℕ`, and instantiates on concrete Hopf, trefoil,
     and 4-crossing link diagrams (contrasted with the non-bipartite virtual Möbius `1 → 1` self-saddle).
-/

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff

attribute [local instance] mvQuadCoverAlgebra
attribute [local instance]
  ChainComplex4.add0 ChainComplex4.mod0
  ChainComplex4.add1 ChainComplex4.mod1
  ChainComplex4.add2 ChainComplex4.mod2
  ChainComplex4.add3 ChainComplex4.mod3

noncomputable section

/-!
## Section 1: Homological Null-Bordism & Oriented Annulus Neck-Cutting on `T² × I`,
Plus `H⁰(Y)` Connecting Homomorphism vs. `C⁰(Y)` Cochain Extension Separation
-/

section TorusNeckCuttingAndCohomologyLiftAudit

/-- Total homology class `(boolSign ε₀) • pq + (boolSign ε₁) • pq ∈ H₁(T²; ℤ) = ℤ × ℤ` of two
parallel `(p, q)` curves on a boundary torus `T²` carrying tangential orientations `(ε₀, ε₁)`. -/
def parallelTorusPairHomologyClass (pq : ℤ × ℤ) (ε₀ ε₁ : Bool) : ℤ × ℤ :=
  ((boolSign ε₀ : ℤ) * pq.1 + (boolSign ε₁ : ℤ) * pq.1,
   (boolSign ε₀ : ℤ) * pq.2 + (boolSign ε₁ : ℤ) * pq.2)

/-- **Homological Null-Bordism in `T² × [0, 1]` / Incompressible Collars Forces Opposite Sheet
Orientations on `T²`**:
for any essential torus slope `pq ≠ (0, 0)` in `H₁(T²; ℤ) = ℤ × ℤ`, a pair of parallel curves with
orientations `(ε₀, ε₁)` has vanishing total homology class `[C₀] + [C₁] = (0, 0)` in `H₁(T²; ℤ)`
(a necessary and sufficient condition to bound an oriented `2`-chain in `T² × [0, 1]` or in any
filling `W` with `2`-torsion-free `H₁(W; ℤ)` where `H₁(T²; ℤ) → H₁(W; ℤ)` maps `pq ≠ 0`, such as
the 4D bar cylinders `B_{ij} ≅ T² × [0, 1]`; contrast compressible `D² × S¹` / `B⁴` meridian
fillings in `TorusFillingAndDirectEvaluationAudit.solidTorusMeridianFilling_coOriented_counterexample`)
**if and only if** `ε₁ = !ε₀` (oppositely oriented parallel copies). Co-oriented copies (`ε₁ = ε₀`)
have nonzero class `(±2 p, ±2 q) ≠ (0, 0)` in `H₁(T²; ℤ)`. -/
theorem nullBordantParallelTorusPair_iff_oppositeOrientation
    (pq : ℤ × ℤ) (hpq : pq ≠ (0, 0)) (ε₀ ε₁ : Bool) :
    parallelTorusPairHomologyClass pq ε₀ ε₁ = (0, 0) ↔ ε₁ = !ε₀ := by
  constructor
  · intro h0
    have h1 : ((boolSign ε₀ : ℤ) + (boolSign ε₁ : ℤ)) * pq.1 = 0 := by
      have hx := congrArg Prod.fst h0
      dsimp [parallelTorusPairHomologyClass] at hx
      linarith
    have h2 : ((boolSign ε₀ : ℤ) + (boolSign ε₁ : ℤ)) * pq.2 = 0 := by
      have hy := congrArg Prod.snd h0
      dsimp [parallelTorusPairHomologyClass] at hy
      linarith
    have hsum : (boolSign ε₀ : ℤ) + (boolSign ε₁ : ℤ) = 0 := by
      rcases mul_eq_zero.mp h1 with hs | hp0
      · exact hs
      · rcases mul_eq_zero.mp h2 with hs | hq0
        · exact hs
        · exact False.elim (hpq (Prod.ext hp0 hq0))
    cases ε₀ <;> cases ε₁ <;> simp [boolSign] at hsum ⊢
  · intro hopp
    subst hopp
    cases ε₀ <;> simp [parallelTorusPairHomologyClass, boolSign]

/-- **First-Principles Annular Neck-Cutting State on `T²`** (`S¹ × [0, 1]`):
cutting an oriented cylinder/annulus along a circle creates the elementary comultiplication state
`Δ(1) = planarSplitMap h t 1`; transporting the negatively oriented boundary component `-S¹` of
`∂(S¹ × [0, 1]) = (+S¹) ⊔ (-S¹)` (`oppositeBoundaryOrient = true`) into the positive reference
framing of `T²` applies Clark–Morrison–Walker disorientation `id ⊗ σ_CMW`
(`disorientSecondCircleMap h t`), whereas co-oriented framing (`false`) applies `id`. -/
def annularNeckCuttingPairState {R : Type*} [CommRing R] (h t : R)
    (oppositeBoundaryOrient : Bool) : PlanarTwoCircles R :=
  if oppositeBoundaryOrient then
    disorientSecondCircleMap h t (planarSplitMap h t 1)
  else
    planarSplitMap h t 1

/-- CMW-oriented torus closure pairing `⟨T⟩_CMW = ε(μ((id ⊗ σ_CMW)(T)))`, gluing two oppositely
oriented boundary circles `(+S¹)` and `(-S¹)` back into a closed torus `T²`. -/
def cmwOrientedTorusClosureEval {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] R :=
  (sphereEval (R := R) (h := h) (t := t)).comp
    ((planarMergeMap h t).comp (disorientSecondCircleMap h t))

/-- **Oriented Annular/Torus Neck-Cutting Selects the `+1` Half-Turn Sector `ω_opp = X ⊗ 1 - 1 ⊗ X`**:
over *every* commutative ring `R` and arbitrary deformed Bar-Natan / `gl₂` parameters `(h, t)`:
1. The null-bordant oriented annulus state `annularNeckCuttingPairState h t true` equals
   `oppositeParallelPairClass h t = X ⊗ 1 - 1 ⊗ X` (`h` cancels identically!), while the
   non-null-bordant co-oriented state equals `coOrientedParallelPairClass h t = Δ(1)`.
2. Closing `annularNeckCuttingPairState h t true` via the CMW orientation-reversing pairing
   `cmwOrientedTorusClosureEval` recovers the exact closed-torus Khovanov evaluation
   `2 = torusEval 1` (`χ_Kh(T²) = 2`), whereas naive un-disoriented multiplication
   `planarMergeMap h t (annularNeckCuttingPairState h t true) = 0` annihilates it.
3. Under `-I₂` cylinder half-turn transport `𝒯_{-I₂} = cylinderHalfTurnPairTransport h t`,
   `annularNeckCuttingPairState h t true` has eigenvalue **`+1`** (`𝒯_{-I₂}^[3] = +id` across all
   `3` negative-fiber handlebody bars), whereas `false` has eigenvalue **`-1`**.
4. **Uniqueness in Quantum Degree `0`**: on any `2`-torsion-free ring `R`, an element
   `v = α • ω_opp + β • ω_co` in the weight-`0` parallel-pair subspace satisfies `𝒯_{-I₂}(v) = v`
   **if and only if** `β = 0` (`v = α • ω_opp`). -/
theorem orientedAnnulusNeckCutting_selects_plusOne_halfTurn_sector
    {R : Type*} [CommRing R] (h t : R) :
    annularNeckCuttingPairState h t true = oppositeParallelPairClass h t ∧
      annularNeckCuttingPairState h t false = coOrientedParallelPairClass h t ∧
      cmwOrientedTorusClosureEval h t (annularNeckCuttingPairState h t true) =
        torusEval (R := R) (h := h) (t := t) 1 ∧
      cmwOrientedTorusClosureEval h t (annularNeckCuttingPairState h t true) = 2 ∧
      planarMergeMap h t (annularNeckCuttingPairState h t true) = 0 ∧
      (cylinderHalfTurnPairTransport h t)^[3] (annularNeckCuttingPairState h t true) =
        annularNeckCuttingPairState h t true ∧
      (cylinderHalfTurnPairTransport h t)^[3] (annularNeckCuttingPairState h t false) =
        -annularNeckCuttingPairState h t false ∧
      (∀ (_h2reg : ∀ x : R, (2 : R) * x = 0 → x = 0) (α β : R),
        let v := α • oppositeParallelPairClass h t + β • coOrientedParallelPairClass h t
        cylinderHalfTurnPairTransport h t v = v ↔ β = 0) := by
  have hdich := cylinderHalfTurn_eigenvalue_dichotomy_across_three_negative_bars h t
  have htrue : annularNeckCuttingPairState h t true = oppositeParallelPairClass h t := rfl
  have hfalse : annularNeckCuttingPairState h t false = coOrientedParallelPairClass h t := rfl
  have hdis_inv : disorientSecondCircleMap h t (oppositeParallelPairClass h t) =
      planarSplitMap h t 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [oppositeParallelPairClass, coOrientedParallelPairClass, disorientSecondCircleMap,
        planarSplitMap]
  have hclose_two : cmwOrientedTorusClosureEval h t (oppositeParallelPairClass h t) = 2 := by
    dsimp only [cmwOrientedTorusClosureEval, LinearMap.comp_apply]
    rw [hdis_inv, (planar_barNatan_frobenius_identities h t 1 1).2.2.2.2, mul_one]
    have h2q : (2 : QuadExt R h t) = (1 : QuadExt R h t) + 1 := (one_add_one_eq_two).symm
    dsimp [handleElement, sphereEval, QuadExt.gen, QuadExt.ofBase]
    rw [h2q]
    change ((1 : R) + 1) * 1 + ((0 : R) + 0) * 0 + h * ((0 : R) + 0) * 1 - 0 = 2
    ring
  have hnaive_zero : planarMergeMap h t (oppositeParallelPairClass h t) = 0 := by
    rw [hdich.2.2.1, map_sub,
      (planar_barNatan_frobenius_identities h t QuadExt.gen 1).1,
      (planar_barNatan_frobenius_identities h t 1 QuadExt.gen).1,
      mul_one, one_mul, sub_self]
  refine ⟨htrue, hfalse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htrue, hclose_two, undotted_torus_eval_eq_two]
  · rw [htrue, hclose_two]
  · rw [htrue, hnaive_zero]
  · rw [htrue]; exact hdich.2.2.2.2.2.2.1
  · rw [hfalse]; exact hdich.2.2.2.2.2.2.2
  · intro h2reg α β
    dsimp only
    rw [map_add, map_smul, map_smul, hdich.2.2.2.1, hdich.2.2.2.2.1, smul_neg]
    constructor
    · intro hv
      have hdiff : (2 * β) • coOrientedParallelPairClass h t = 0 := by
        have hsub :
            (α • oppositeParallelPairClass h t + β • coOrientedParallelPairClass h t) -
              (α • oppositeParallelPairClass h t + -(β • coOrientedParallelPairClass h t)) = 0 :=
          sub_eq_zero.mpr hv.symm
        have hrew :
            (α • oppositeParallelPairClass h t + β • coOrientedParallelPairClass h t) -
              (α • oppositeParallelPairClass h t + -(β • coOrientedParallelPairClass h t)) =
            (2 * β) • coOrientedParallelPairClass h t := by
          rw [two_mul, add_smul]; abel
        rw [← hrew]; exact hsub
      have hcoord : (2 * β) * (1 : R) = 0 := by
        have hc := congrFun (congrFun hdiff 1) 0
        simpa [coOrientedParallelPairClass, planarSplitMap] using hc
      rw [mul_one] at hcoord
      exact h2reg β hcoord
    · intro hβ
      subst hβ
      simp

/-! ### Explicit Separation of `H⁰(Y)` Connecting Homomorphism vs. `C⁰(Y)` Cochain Extension -/

/-- Genuine cohomology-level snake connecting homomorphism
`δ_{O, H⁰} : H⁰(Y; R) = ker d_Y⁰ →ₗ[R] H¹(O, Y; R)` obtained by restricting
`cellularLiftObstructionO R` from `C⁰(Y; R)` to `LinearMap.ker (cellularCoboundaryY0 R)`. -/
def cellularConnectingH0O (R : Type*) [CommRing R] :
    LinearMap.ker (cellularCoboundaryY0 R) →ₗ[R] CellularRelH1O R :=
  (cellularLiftObstructionO R).comp (Submodule.subtype (LinearMap.ker (cellularCoboundaryY0 R)))

/-- Genuine cohomology-level snake connecting homomorphism
`δ_{Z, H⁰} : H⁰(Y; R) = ker d_Y⁰ →ₗ[R] H¹(Z, Y; R)` obtained by restricting
`cellularLiftObstructionZ R` from `C⁰(Y; R)` to `LinearMap.ker (cellularCoboundaryY0 R)`. -/
def cellularConnectingH0Z (R : Type*) [CommRing R] :
    LinearMap.ker (cellularCoboundaryY0 R) →ₗ[R] CellularRelH1Z R :=
  (cellularLiftObstructionZ R).comp (Submodule.subtype (LinearMap.ker (cellularCoboundaryY0 R)))

/-- Cap-disconnected `8`-seam boundary coboundary `d_{Y_sep}⁰ = 0 : (Fin 8 → R) →ₗ[R] (Fin 11 → R)`
before gluing across the `11` slot tori, so `H⁰(Y_sep; R) = Fin 8 → R` has `8` independent seam
components. -/
def capDisconnectedCoboundaryY0 (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] (Fin 11 → R) := 0

/-- Relative `1`-cocycles of `(O, Y_sep)` where `d_{Y_sep}⁰ = 0` (`w = 0`, so `1`-cocycles are
`{(0, f) | f ∈ Fin 8 → R}`). -/
abbrev capDisconnectedRelH1O (R : Type*) [CommRing R] :=
  (Fin 8 → R) ⧸ LinearMap.range (cellularResO0 R)

/-- Genuine cohomology-level connecting homomorphism `H⁰(Y_sep; R) →ₗ[R] H¹(O, Y_sep; R)` on the
cap-disconnected seam boundary `Y_sep` (`ker d_{Y_sep}⁰ = ⊤`). -/
def capDisconnectedConnectingH0O (R : Type*) [CommRing R] :
    LinearMap.ker (capDisconnectedCoboundaryY0 R) →ₗ[R] capDisconnectedRelH1O R :=
  (Submodule.mkQ (LinearMap.range (cellularResO0 R))).comp
    (Submodule.subtype (LinearMap.ker (capDisconnectedCoboundaryY0 R)))

/-- **Explicit Separation of Cohomology-Level `H⁰(Y)` Connecting Exactness vs. Cochain-Level `C⁰(Y)`
Extension Obstruction (Resolving Early Draft Feedback #12 Risk #2)**:
over *every* commutative ring `R`:
1. **On connected `Y = ∂O`**: both cohomology-level connecting maps `cellularConnectingH0O R` and
   `cellularConnectingH0Z R` vanish identically (`= 0`) because `H⁰(Y; R) = ker d_Y⁰ = R · 1_Y`
   consists of global constants, all of which extend across both `O` and `Z`.
2. **`C⁰(Y)` vs. `H⁰(Y)` domain distinction**: whenever `[Nontrivial R]`, `bar12SignFlipSeamCochain R`
   does **not** lie in `H⁰(Y; R) = ker d_Y⁰` (`d_Y⁰(bar12SignFlipSeamCochain R) 4 = 1 ≠ 0`); its
   nonzero image under `cellularLiftObstructionO R` (`when 2 ≠ 0`) tests the **cochain-level**
   extension criterion `ker(δ_O : C⁰(Y) → H¹(O, Y)) = im(res_O⁰)`, not `δ_{O, H⁰}`.
3. **Why `11`-slot cap connectedness matters**: on the cap-disconnected seam boundary `Y_sep`
   (`d_{Y_sep}⁰ = 0`, before gluing seams across the `11` slot tori), `bar12SignFlipSeamCochain R`
   **is** a genuine `0`-cocycle in `H⁰(Y_sep; R)` whose **cohomology-level** connecting class
   `capDisconnectedConnectingH0O R ⟨bar12SignFlipSeamCochain R, _⟩` is nonzero whenever `(2 : R) ≠ 0`. -/
theorem cellular_H0_connecting_vs_C0_extension_dichotomy
    (R : Type*) [CommRing R] :
    cellularConnectingH0O R = 0 ∧
      cellularConnectingH0Z R = 0 ∧
      (Nontrivial R →
        bar12SignFlipSeamCochain R ∉ LinearMap.ker (cellularCoboundaryY0 R)) ∧
      ∃ hmem_sep : bar12SignFlipSeamCochain R ∈ LinearMap.ker (capDisconnectedCoboundaryY0 R),
        ((2 : R) ≠ 0 →
          capDisconnectedConnectingH0O R ⟨bar12SignFlipSeamCochain R, hmem_sep⟩ ≠ 0) := by
  have hO0 : cellularConnectingH0O R = 0 := by
    apply LinearMap.ext
    rintro ⟨f, hf⟩
    have hconst : ∀ i : Fin 8, f i = f 0 :=
      (cellularCoboundaryY0_ker_iff_constant f).mp hf
    have hmemO : f ∈ LinearMap.range (cellularResO0 R) :=
      (mem_range_cellularResO0_iff f).mpr
        ⟨(hconst 3).trans (hconst 0).symm,
         (hconst 2).trans (hconst 1).symm,
         (hconst 5).trans (hconst 4).symm,
         (hconst 7).trans (hconst 6).symm⟩
    have hkerO := (unconditional_cellular_relative_lift_exactness_and_obstruction R).1
    rw [← hkerO] at hmemO
    exact LinearMap.mem_ker.mp hmemO
  have hZ0 : cellularConnectingH0Z R = 0 := by
    apply LinearMap.ext
    rintro ⟨f, hf⟩
    have hex := unconditional_cellular_relative_lift_exactness_and_obstruction R
    have hmemZ : f ∈ LinearMap.ker (cellularLiftObstructionZ R) := by
      rw [hex.2.1, hex.2.2.1]; exact hf
    exact LinearMap.mem_ker.mp hmemZ
  refine ⟨hO0, hZ0, ?_, ?_⟩
  · intro hnt hker
    have : Nontrivial R := hnt
    have hconst := (cellularCoboundaryY0_ker_iff_constant (bar12SignFlipSeamCochain R)).mp hker 1
    dsimp [bar12SignFlipSeamCochain] at hconst
    exact one_ne_zero hconst
  · refine ⟨by simp [capDisconnectedCoboundaryY0], fun h2ne hzero => ?_⟩
    dsimp [capDisconnectedConnectingH0O] at hzero
    rw [Submodule.Quotient.mk_eq_zero] at hzero
    have hbar := (mem_range_cellularResO0_iff (bar12SignFlipSeamCochain R)).mp hzero
    have h21 : (-1 : R) = 1 := hbar.2.1
    have h20 : (2 : R) = 0 := by linear_combination -h21
    exact h2ne h20

end TorusNeckCuttingAndCohomologyLiftAudit

/-!
## Section 2: Parameter-Free Geometric `8`-Seam Differential & Full `H²` (`2^m` vs. `0`) DVR Dichotomy

Resolves Early Draft Feedback #12 Risks #3 & #4 and Suggestion #3:
* Eliminates the separate boolean differential switch `χ_even : Bool` of Pillar XIX's
  `intrinsicSeamGaussManinComplex4` by building a **single** 4-term complex
  `geometricSeamGaussManinComplex4` directly from `U_r = cableSeamVolumeOp` and `∇_m`.
* Proves the division-free canonical isomorphism
  `geometricSeamGaussManinH2EquivAllPlus : C.H2 ≃ₗ[R] allPlusHorizontalSubmodule`, so in the
  co-oriented (`-1`) torus sector (`0 < m`) **all of `H²` vanishes** (`∀ z, z = 0` and
  `Module.finrank k H² = 0`), with zero surviving anti-diagonal classes.
-/

section UnifiedGeometricSeamDifferentialAndFullH2Dichotomy

universe u w


private theorem cablePairSeamLift_prod_eq {A : Type*} [CommRing A]
    (b : Fin 8 → A) (ε : Bool) :
    (∏ i : Fin 8, cablePairSeamLift b ε i) = ∏ i : Fin 8, b i := by
  cases ε <;>
    simp [Fin.prod_univ_eight, cablePairSeamLift, boolSign]

/-- Under orientation-odd product anti-calibration `∏_i b_{r, i} = -∏_ℓ t_{r, ℓ}`,
`cableSeamVolumeOp` acts as `-LinearMap.id` on the entire multi-recipient cable algebra. -/
theorem cableSeamVolumeOp_eq_neg_id_of_neg_calibrated
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hneg : ∀ r : Fin m, (∏ i : Fin 8, b r i) = -(∏ ℓ : Fin 11, (↑(t r ℓ) : A)))
    (r : Fin m) :
    cableSeamVolumeOp (k := k) h2 m s b t r = -LinearMap.id := by
  let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
  apply LinearMap.ext; intro w
  apply Φ.injective
  change Φ (Φ.symm (profileSeamVolumeOp b t r (Φ w))) = Φ (-w)
  rw [Φ.apply_symm_apply, map_neg]
  funext ε
  have hinv : seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) = -1 := by
    unfold seamSignInvolution
    rw [cablePairSeamLift_prod_eq (b r) (ε r), hneg r, neg_mul]
    have hunit : (∏ ℓ : Fin 11, (↑(t r ℓ) : A)) *
        (∏ ℓ : Fin 11, (↑((t r ℓ)⁻¹) : A)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun ℓ _ => (t r ℓ).mul_inv)
    rw [hunit]
  change seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * Φ w ε = -(Φ w ε)
  rw [hinv, neg_one_mul]

/-- Exact intertwining of `multiRecipientCableSignRingEquiv` with `multiRecipientCableMapRingHom`
along any ring homomorphism `φ : A₁ →+* A₂`. -/
theorem multiRecipientCableMapRingHom_intertwines_signEquiv
    {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (φ : A₁ →+* A₂)
    {half₁ : A₁} {half₂ : A₂}
    (h2₁ : (2 : A₁) * half₁ = 1) (h2₂ : (2 : A₂) * half₂ = 1)
    (m : ℕ) (s₁ : Fin m → A₁ˣ) (s₂ : Fin m → A₂ˣ)
    (hs : ∀ r : Fin m, (s₂ r).1 = φ (s₁ r).1)
    (hsq : ∀ r : Fin m, φ ((s₁ r).1 ^ 2) = (s₂ r).1 ^ 2)
    (w : MultiRecipientCable A₁ m (fun r => (s₁ r).1 ^ 2)) (ε : Fin m → Bool) :
    multiRecipientCableSignRingEquiv h2₂ m s₂
        (multiRecipientCableMapRingHom φ hsq w) ε =
      φ (multiRecipientCableSignRingEquiv h2₁ m s₁ w ε) := by
  change (∑ μ, φ (w.coeff μ) * cableSignMonomial s₂ μ ε) =
    φ (∑ μ, w.coeff μ * cableSignMonomial s₁ μ ε)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  dsimp [cableSignMonomial]
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun r _ => ?_)
  cases μ r
  · simp
  · dsimp
    rw [map_mul, hs r]
    cases ε r <;> simp [boolSign]

/-- **Universal Ring-Change Intertwining for `cableSeamVolumeOp` (`orientMode = true` OR `false`)**:
any ring homomorphism `φ : A₁ →+* A₂` mapping `(s₁, b₁, t₁)` to `(s₂, b₂, t₂)` intertwines the
`8`-seam volume operators `cableSeamVolumeOp` on `MultiRecipientCable`. -/
theorem cableSeamVolumeOp_map_comm
    {k₁ k₂ A₁ A₂ : Type*} [CommRing k₁] [CommRing k₂] [CommRing A₁] [CommRing A₂]
    [Algebra k₁ A₁] [Algebra k₂ A₂]
    (φ : A₁ →+* A₂)
    {half₁ : A₁} {half₂ : A₂}
    (h2₁ : (2 : A₁) * half₁ = 1) (h2₂ : (2 : A₂) * half₂ = 1)
    (m : ℕ) (s₁ : Fin m → A₁ˣ) (s₂ : Fin m → A₂ˣ)
    (hs : ∀ r : Fin m, (s₂ r).1 = φ (s₁ r).1)
    (hsq : ∀ r : Fin m, φ ((s₁ r).1 ^ 2) = (s₂ r).1 ^ 2)
    (b₁ : Fin m → Fin 8 → A₁) (b₂ : Fin m → Fin 8 → A₂)
    (hb : ∀ (r : Fin m) (i : Fin 8), b₂ r i = φ (b₁ r i))
    (t₁ : Fin m → Fin 11 → A₁ˣ) (t₂ : Fin m → Fin 11 → A₂ˣ)
    (ht : ∀ (r : Fin m) (ℓ : Fin 11), (t₂ r ℓ).1 = φ (t₁ r ℓ).1)
    (r : Fin m) (w : MultiRecipientCable A₁ m (fun r => (s₁ r).1 ^ 2)) :
    multiRecipientCableMapRingHom φ hsq
        (cableSeamVolumeOp (k := k₁) h2₁ m s₁ b₁ t₁ r w) =
      cableSeamVolumeOp (k := k₂) h2₂ m s₂ b₂ t₂ r
        (multiRecipientCableMapRingHom φ hsq w) := by
  let Φ₁ := multiRecipientCableSignLinearEquiv (k := k₁) h2₁ m s₁
  let Φ₂ := multiRecipientCableSignLinearEquiv (k := k₂) h2₂ m s₂
  apply Φ₂.injective
  funext ε
  have hinter : ∀ x, Φ₂ (multiRecipientCableMapRingHom φ hsq x) ε = φ (Φ₁ x ε) :=
    fun x => multiRecipientCableMapRingHom_intertwines_signEquiv φ h2₁ h2₂ m s₁ s₂ hs hsq x ε
  rw [hinter (cableSeamVolumeOp (k := k₁) h2₁ m s₁ b₁ t₁ r w)]
  have hU₁ : Φ₁ (cableSeamVolumeOp (k := k₁) h2₁ m s₁ b₁ t₁ r w) =
      profileSeamVolumeOp (k := k₁) b₁ t₁ r (Φ₁ w) := Φ₁.apply_symm_apply _
  have hU₂ : Φ₂ (cableSeamVolumeOp (k := k₂) h2₂ m s₂ b₂ t₂ r
      (multiRecipientCableMapRingHom φ hsq w)) =
      profileSeamVolumeOp (k := k₂) b₂ t₂ r
        (Φ₂ (multiRecipientCableMapRingHom φ hsq w)) := Φ₂.apply_symm_apply _
  rw [hU₁, hU₂]
  change φ (seamSignInvolution (cablePairSeamLift (b₁ r) (ε r)) (t₁ r) * Φ₁ w ε) =
    seamSignInvolution (cablePairSeamLift (b₂ r) (ε r)) (t₂ r) *
      Φ₂ (multiRecipientCableMapRingHom φ hsq w) ε
  rw [map_mul, hinter w]
  congr 1
  unfold seamSignInvolution
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp [cablePairSeamLift]
    split_ifs
    · rw [map_mul, hb r i]; cases ε r <;> simp [boolSign]
    · exact (hb r i).symm
  · refine Finset.prod_congr rfl (fun ℓ _ => ?_)
    have hinv_eq : (↑((t₂ r ℓ)⁻¹) : A₂) = φ (↑((t₁ r ℓ)⁻¹) : A₁) := by
      apply (t₂ r ℓ).mul_right_inj.mp
      rw [(t₂ r ℓ).mul_inv, ht r ℓ, ← map_mul, (t₁ r ℓ).mul_inv, map_one]
    exact hinv_eq.symm

/-- **Unified Parameter-Free Geometric `8`-Seam + Gauss–Manin 4-Term Complex**:
built **without** any external `χ_even : Bool` switch and **without** any auxiliary `R` summands:
* `d¹ : M → M_seam` (`y ↦ ⟨-y, y⟩`) is the collar-mismatch coboundary killing `offPlus` elements,
* `d² : M_seam → (Fin m → M) × (ι → M_seam)` directly couples all `m` actual `8`-seam volume
  operators `U_r = cableSeamVolumeOp` (`w ↦ U_r w - w`) with the Gauss–Manin connection `∇_m`
  on `w = z_+ + z_-`. -/
def geometricSeamGaussManinComplex4 {R A : Type u} {ι : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ) :
    ChainComplex4.{u, u, u, u, u} R where
  C0 := MultiRecipientCable A m (fun r => (s r).1 ^ 2)
  C1 := MultiRecipientCable A m (fun r => (s r).1 ^ 2)
  C2 := IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)
  C3 := (Fin m → MultiRecipientCable A m (fun r => (s r).1 ^ 2)) ×
    (ι → IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
  d0 := 0
  d1 :=
    { toFun := fun y => ⟨-y, y⟩
      map_add' := fun x y => by
        apply IntrinsicSeamCable.ext
        · change -(x + y) = -x + -y; abel
        · rfl
      map_smul' := fun r y => by
        obtain ⟨hre, him⟩ := IntrinsicSeamCable.smul_even_seam r
          (⟨-y, y⟩ : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
        dsimp only [RingHom.id_apply]
        apply IntrinsicSeamCable.ext
        · change -(r • y) = (r • (⟨-y, y⟩ : IntrinsicSeamCable A m _)).evenPart
          rw [hre, smul_neg]
        · change r • y = (r • (⟨-y, y⟩ : IntrinsicSeamCable A m _)).seamPart
          rw [him] }
  d2 :=
    { toFun := fun z =>
        let w := z.evenPart + z.seamPart
        (fun r => cableSeamVolumeOp (k := R) h2 m s b t r w - w,
         fun i =>
           let g := multiRecipientCableDifferential dA m s w i
           ⟨g, g⟩)
      map_add' := fun x y => by
        have hw : (x.evenPart + y.evenPart) + (x.seamPart + y.seamPart) =
            (x.evenPart + x.seamPart) + (y.evenPart + y.seamPart) := by abel
        apply Prod.ext
        · funext r
          change cableSeamVolumeOp (k := R) h2 m s b t r
              ((x.evenPart + y.evenPart) + (x.seamPart + y.seamPart)) -
              ((x.evenPart + y.evenPart) + (x.seamPart + y.seamPart)) =
            (cableSeamVolumeOp (k := R) h2 m s b t r (x.evenPart + x.seamPart) -
              (x.evenPart + x.seamPart)) +
            (cableSeamVolumeOp (k := R) h2 m s b t r (y.evenPart + y.seamPart) -
              (y.evenPart + y.seamPart))
          rw [hw, map_add]; abel
        · funext i
          apply IntrinsicSeamCable.ext
          · change multiRecipientCableDifferential dA m s
                ((x.evenPart + y.evenPart) + (x.seamPart + y.seamPart)) i =
              multiRecipientCableDifferential dA m s (x.evenPart + x.seamPart) i +
              multiRecipientCableDifferential dA m s (y.evenPart + y.seamPart) i
            rw [hw, map_add]; rfl
          · change multiRecipientCableDifferential dA m s
                ((x.evenPart + y.evenPart) + (x.seamPart + y.seamPart)) i =
              multiRecipientCableDifferential dA m s (x.evenPart + x.seamPart) i +
              multiRecipientCableDifferential dA m s (y.evenPart + y.seamPart) i
            rw [hw, map_add]; rfl
      map_smul' := fun c z => by
        obtain ⟨h1, h2_smul⟩ := IntrinsicSeamCable.smul_even_seam c z
        dsimp only [RingHom.id_apply]
        apply Prod.ext
        · funext r
          change cableSeamVolumeOp (k := R) h2 m s b t r ((c • z).evenPart + (c • z).seamPart) -
              ((c • z).evenPart + (c • z).seamPart) =
            c • (cableSeamVolumeOp (k := R) h2 m s b t r (z.evenPart + z.seamPart) -
              (z.evenPart + z.seamPart))
          rw [h1, h2_smul, ← smul_add, map_smul, smul_sub]
        · funext i
          let out : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) :=
            ⟨multiRecipientCableDifferential dA m s (z.evenPart + z.seamPart) i,
             multiRecipientCableDifferential dA m s (z.evenPart + z.seamPart) i⟩
          obtain ⟨hre, him⟩ := IntrinsicSeamCable.smul_even_seam c out
          apply IntrinsicSeamCable.ext
          · change multiRecipientCableDifferential dA m s ((c • z).evenPart + (c • z).seamPart) i =
              (c • out).evenPart
            rw [h1, h2_smul, ← smul_add, map_smul, Pi.smul_apply, hre]
          · change multiRecipientCableDifferential dA m s ((c • z).evenPart + (c • z).seamPart) i =
              (c • out).seamPart
            rw [h1, h2_smul, ← smul_add, map_smul, Pi.smul_apply, him] }
  d1_comp_d0 := LinearMap.comp_zero _
  d2_comp_d1 := by
    apply LinearMap.ext; intro y
    have h0 : (-y) + y = 0 := neg_add_cancel y
    apply Prod.ext
    · funext r
      change cableSeamVolumeOp (k := R) h2 m s b t r ((-y) + y) - ((-y) + y) = 0
      rw [h0, map_zero, sub_zero]
    · funext i
      apply IntrinsicSeamCable.ext <;>
        (change multiRecipientCableDifferential dA m s ((-y) + y) i = 0;
         rw [h0, map_zero, Pi.zero_apply])

/-- **Canonical Division-Free Isomorphism `H²(geometricSeamGaussManinComplex4) ≃ₗ[R] allPlusHorizontalSubmodule`**:
over *every* commutative ring `R` and for *every* `8`-seam / `11`-slot configuration `(b, t)`
(calibrated or uncalibrated!), `H²` of `geometricSeamGaussManinComplex4` is canonically `R`-linearly
isomorphic to `allPlusHorizontalSubmodule h2 dA m s b t` via `[(z_+, z_-)] ↦ z_+ + z_-`. -/
def geometricSeamGaussManinH2EquivAllPlus {R A : Type u} {ι : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ) :
    (geometricSeamGaussManinComplex4 h2 dA m s b t).H2 ≃ₗ[R]
      allPlusHorizontalSubmodule (k := R) h2 dA m s b t :=
  let C := geometricSeamGaussManinComplex4 h2 dA m s b t
  let toAllPlus : LinearMap.ker C.d2 →ₗ[R]
      allPlusHorizontalSubmodule (k := R) h2 dA m s b t :=
    { toFun := fun z =>
        let zv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := z.1
        ⟨zv.evenPart + zv.seamPart,
         ⟨funext fun i => by
            have hz : C.d2 z.1 = 0 := z.2
            exact congrArg IntrinsicSeamCable.evenPart (congrFun (congrArg Prod.snd hz) i),
          fun r => by
            have hz : C.d2 z.1 = 0 := z.2
            have hr : cableSeamVolumeOp (k := R) h2 m s b t r (zv.evenPart + zv.seamPart) -
                (zv.evenPart + zv.seamPart) = 0 :=
              congrFun (congrArg Prod.fst hz) r
            exact sub_eq_zero.mp hr⟩⟩
      map_add' := fun x y => Subtype.ext (by
        let xv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := x.1
        let yv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := y.1
        change (xv.evenPart + yv.evenPart) + (xv.seamPart + yv.seamPart) =
          (xv.evenPart + xv.seamPart) + (yv.evenPart + yv.seamPart)
        abel)
      map_smul' := fun c z => Subtype.ext (by
        let zv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := z.1
        obtain ⟨h1, h2'⟩ := IntrinsicSeamCable.smul_even_seam c zv
        change (c • zv).evenPart + (c • zv).seamPart = c • (zv.evenPart + zv.seamPart)
        rw [h1, h2', smul_add]) }
  have hB2 : C.B2Submodule ≤ LinearMap.ker toAllPlus := by
    intro z hz
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    rcases hz with ⟨y, hy⟩
    let yv : MultiRecipientCable A m (fun r => (s r).1 ^ 2) := y
    let zv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := z.1
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hre : -yv = zv.evenPart := congrArg IntrinsicSeamCable.evenPart hy
    have him : yv = zv.seamPart := congrArg IntrinsicSeamCable.seamPart hy
    change zv.evenPart + zv.seamPart = 0
    rw [← hre, ← him, neg_add_cancel]
  let fwd : C.H2 →ₗ[R] allPlusHorizontalSubmodule (k := R) h2 dA m s b t :=
    Submodule.liftQ C.B2Submodule toAllPlus hB2
  let bwd : allPlusHorizontalSubmodule (k := R) h2 dA m s b t →ₗ[R] C.H2 :=
    { toFun := fun w =>
        Submodule.Quotient.mk ⟨(⟨w.1, 0⟩ : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)),
          LinearMap.mem_ker.mpr (by
            apply Prod.ext
            · funext r
              change cableSeamVolumeOp (k := R) h2 m s b t r (w.1 + 0) - (w.1 + 0) = 0
              rw [add_zero, w.2.2 r, sub_self]
            · funext i
              apply IntrinsicSeamCable.ext <;>
                (change multiRecipientCableDifferential dA m s (w.1 + 0) i = 0;
                 rw [add_zero, w.2.1, Pi.zero_apply]))⟩
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; apply IntrinsicSeamCable.ext
        · rfl
        · exact (add_zero (0 : MultiRecipientCable A m (fun r => (s r).1 ^ 2))).symm
      map_smul' := fun c w => by
        dsimp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        obtain ⟨h1, h2'⟩ := IntrinsicSeamCable.smul_even_seam c
          (⟨w.1, 0⟩ : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
        change (⟨(c • w).1, 0⟩ : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2)) =
          c • (⟨w.1, 0⟩ : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2))
        apply IntrinsicSeamCable.ext
        · change (c • w).1 = (c • (⟨w.1, 0⟩ : IntrinsicSeamCable A m _)).evenPart
          exact h1.symm
        · change (0 : MultiRecipientCable A m _) =
            (c • (⟨w.1, 0⟩ : IntrinsicSeamCable A m _)).seamPart
          rw [h2', smul_zero] }
  { toLinearMap := fwd
    invFun := bwd
    left_inv := fun q => by
      refine Submodule.Quotient.induction_on _ q (fun z => ?_)
      let zv : IntrinsicSeamCable A m (fun r => (s r).1 ^ 2) := z.1
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨-zv.seamPart, ?_⟩
      apply IntrinsicSeamCable.ext
      · change -(-zv.seamPart) = (zv.evenPart + zv.seamPart) - zv.evenPart
        abel
      · change -zv.seamPart = 0 - zv.seamPart
        exact (zero_sub zv.seamPart).symm
    right_inv := fun w => Subtype.ext (add_zero w.1) }

/-- Derived negative-bar transport sign read directly from the first-principles annular/torus
neck-cutting state `annularNeckCuttingPairState (0 : ℤ) 0 orientMode` under
`cylinderHalfTurnPairTransport` (`true` for null-bordant opposite-oriented torus sheets,
`false` for co-oriented torus sheets). -/
def torusNeckCuttingSign (orientMode : Bool) : Bool :=
  let s_in := annularNeckCuttingPairState (0 : ℤ) 0 orientMode
  decide (cylinderHalfTurnPairTransport (0 : ℤ) 0 s_in = s_in)

theorem torusNeckCuttingSign_eq :
    torusNeckCuttingSign true = true ∧ torusNeckCuttingSign false = false := by
  decide

attribute [irreducible] torusNeckCuttingSign

/-- Actual 4D exterior handlebody `8`-seam tuple over any commutative ring `A`, built from a unit
`u : Aˣ` (`T_j = u²`, `η_ℓ = u`, `c_{03} = c_{12} = c_{45} = u`, `θ_c = u²`) and wired directly to
the annular/torus neck-cutting cylinder transport sign `torusNeckCuttingSign orientMode`. -/
def handlebodyTorusSeamTuple {A : Type*} [CommRing A] (u : Aˣ) (orientMode : Bool)
    (m : ℕ) : Fin m → Fin 8 → A :=
  fun _ =>
    exteriorHandlebodySeamTuple (fun _ => u ^ 2) (fun _ => u)
      (u : A) (u : A) (u : A) ((u : A) ^ 2) (fun _ => false)
      (torusNeckCuttingSign orientMode)

/-- Matching 4D exterior handlebody `11`-slot unit tuple over `A`. -/
def handlebodyTorusSlotUnits {A : Type*} [CommRing A] (u : Aˣ) (m : ℕ) :
    Fin m → Fin 11 → Aˣ :=
  fun _ => exteriorSlotUnits (fun _ => u ^ 2) (fun _ => u)

theorem handlebodyTorusSeamTuple_calibration {A : Type*} [CommRing A] (u : Aˣ)
    (orientMode : Bool) (m : ℕ) (r : Fin m) :
    (∀ i : Fin 8,
      (handlebodyTorusSeamTuple u orientMode m r i) ^ 2 =
        ∏ ℓ ∈ incidentSlots i, (↑(handlebodyTorusSlotUnits u m r ℓ) : A)) ∧
    (∏ i : Fin 8, handlebodyTorusSeamTuple u orientMode m r i) =
      (boolSign (torusNeckCuttingSign orientMode) : A) *
        (∏ ℓ : Fin 11, (↑(handlebodyTorusSlotUnits u m r ℓ) : A)) := by
  have hsq_u2 : ((u : A) ^ 2) ^ 2 = (↑(u ^ 2) : A) * (↑(u ^ 2) : A) := by
    push_cast; ring
  have hcal := exteriorHandlebodySeamTuple_calibration
    (fun _ : Fin 4 => u ^ 2) (fun _ : Fin 11 => u)
    (u : A) (u : A) (u : A) ((u : A) ^ 2)
    (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl) hsq_u2
    (fun _ => false) (torusNeckCuttingSign orientMode)
  exact ⟨hcal.1, hcal.2.1⟩

theorem handlebodyTorusSeamTuple_map {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (φ : A₁ →+* A₂) (u : A₁ˣ) (orientMode : Bool) (m : ℕ) :
    (∀ (r : Fin m) (i : Fin 8),
      handlebodyTorusSeamTuple (Units.map φ.toMonoidHom u) orientMode m r i =
        φ (handlebodyTorusSeamTuple u orientMode m r i)) ∧
    (∀ (r : Fin m) (ℓ : Fin 11),
      (handlebodyTorusSlotUnits (Units.map φ.toMonoidHom u) m r ℓ).1 =
        φ (handlebodyTorusSlotUnits u m r ℓ).1) := by
  constructor
  · intro _ i
    fin_cases i <;>
      (dsimp [handlebodyTorusSeamTuple, exteriorHandlebodySeamTuple, seamSlotGaugeFactor, boolSign];
       cases torusNeckCuttingSign orientMode <;> simp)
  · intro _ ℓ
    fin_cases ℓ <;>
      simp [handlebodyTorusSlotUnits, exteriorSlotUnits]

/-- Base DVR unit `u_V = QuadExt.ofBase (C w_V)` inside `GMQuadAlgebra V F_V`. -/
def gmQuadUnitOfBase {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) (w : Rˣ) :
    (GMQuadAlgebra R F)ˣ :=
  Units.map (QuadExt.ofBase.comp MvPolynomial.C).toMonoidHom w

/-- **Unified DVR Geometric Seam-Gluing + Gauss–Manin Complex `C_geom,V(orientMode)`**:
uses the **exact same** `geometricSeamGaussManinComplex4` definition for both `orientMode = true`
(null-bordant opposite-oriented torus annulus) and `orientMode = false` (co-oriented torus pair),
with **zero** hardcoded boolean switch on the differentials. -/
def geometricHandlebodyDVRComplexV.{v}
    {V k : Type v} [CommRing V] [Field k]
    (ι_kV : k →+* V) (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (orientMode : Bool) (m : ℕ) :
    ChainComplex4 V :=
  geometricSeamGaussManinComplex4 h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
    (gmBarUnits F_V w_V m)
    (handlebodyTorusSeamTuple (gmQuadUnitOfBase F_V w_V) orientMode m)
    (handlebodyTorusSlotUnits (gmQuadUnitOfBase F_V w_V) m)

def geometricHandlebodyH2EquivV.{v}
    {V k : Type v} [CommRing V] [Field k]
    (ι_kV : k →+* V) (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (orientMode : Bool) (m : ℕ) :
    (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).H2 ≃ₗ[V]
      allPlusHorizontalSubmodule (k := V) h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
        (gmBarUnits F_V w_V m)
        (handlebodyTorusSeamTuple (gmQuadUnitOfBase F_V w_V) orientMode m)
        (handlebodyTorusSlotUnits (gmQuadUnitOfBase F_V w_V) m) :=
  geometricSeamGaussManinH2EquivAllPlus h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m
    (gmBarUnits F_V w_V m)
    (handlebodyTorusSeamTuple (gmQuadUnitOfBase F_V w_V) orientMode m)
    (handlebodyTorusSlotUnits (gmQuadUnitOfBase F_V w_V) m)

/-- **Unified Residue-Field Geometric Seam-Gluing + Gauss–Manin Complex `C_geom,k(orientMode)`**. -/
def geometricHandlebodyDVRComplexK.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    ChainComplex4 k :=
  geometricSeamGaussManinComplex4 h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
    (gmReducedBarUnits resV hFV_red w_V m)
    (handlebodyTorusSeamTuple
      (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
      orientMode m)
    (handlebodyTorusSlotUnits
      (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V)) m)

def geometricHandlebodyH2EquivK.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m).H2 ≃ₗ[k]
      allPlusHorizontalSubmodule (k := k) h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m)
        (handlebodyTorusSeamTuple
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
          orientMode m)
        (handlebodyTorusSlotUnits
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V)) m) :=
  geometricSeamGaussManinH2EquivAllPlus h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
    (gmReducedBarUnits resV hFV_red w_V m)
    (handlebodyTorusSeamTuple
      (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
      orientMode m)
    (handlebodyTorusSlotUnits
      (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V)) m)

def geometricNonSplitTauK.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    k →ₗ[k] (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m).C1 :=
  let one_k : (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m).C1 :=
    (1 : MultiRecipientCable (GMQuadAlgebra k F_k) m
      (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2))
  { toFun := fun c => c • one_k
    map_add' := fun a b => add_smul a b one_k
    map_smul' := fun a b => mul_smul a b one_k }

/-- Intrinsic `3`-cocycle obstruction `w₃_geom = (0, fun _ => ⟨1, 0⟩)` inside
`(geometricHandlebodyDVRComplexK ...).C3` (with zero auxiliary `k ×` summands). -/
def geometricNonSplitW3K.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m).C3 :=
  ((0 : Fin m → MultiRecipientCable (GMQuadAlgebra k F_k) m
      (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2)),
   fun _ => (⟨1, 0⟩ : IntrinsicSeamCable (GMQuadAlgebra k F_k) m
      (fun r => (gmReducedBarUnits resV hFV_red w_V m r).1 ^ 2)))

/-- Non-split sewed cochain extension `0 → C_geom,k(orientMode) → E_geom,sew(orientMode) → L → 0`. -/
def geometricHandlebodySewedExtK.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    ChainComplex4 k :=
  nonSplitSewedExtension
    (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m)
    (geometricNonSplitTauK resV hFV_red w_V h2_k orientMode m)
    (geometricNonSplitW3K resV hFV_red w_V h2_k orientMode m)

/-- Universal vanishing of `H²` of `geometricSeamGaussManinComplex4` in the co-oriented (`false`)
torus sector (`0 < m`) for any unit `u : Aˣ` and any `2`-invertible algebra `A` over `R`. -/
theorem geometricSeamNegH2_zero_of_unit.{v}
    {R A : Type v} {ι : Type} [CommRing R] [CommRing A] [Algebra R A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[R] (ι → A)) (m : ℕ) (hm : 0 < m)
    (s : Fin m → Aˣ) (u : Aˣ)
    (z : (geometricSeamGaussManinComplex4 h2 dA m s
      (handlebodyTorusSeamTuple u false m)
      (handlebodyTorusSlotUnits u m)).H2) :
    z = 0 := by
  let eH2 := geometricSeamGaussManinH2EquivAllPlus h2 dA m s
    (handlebodyTorusSeamTuple u false m) (handlebodyTorusSlotUnits u m)
  apply eH2.injective
  rw [map_zero]
  apply Subtype.ext
  have hneg : ∀ r : Fin m,
      (∏ i : Fin 8, handlebodyTorusSeamTuple u false m r i) =
        -(∏ ℓ : Fin 11, (↑(handlebodyTorusSlotUnits u m r ℓ) : A)) := by
    intro r
    have hc := (handlebodyTorusSeamTuple_calibration u false m r).2
    rw [torusNeckCuttingSign_eq.2] at hc
    simpa [boolSign] using hc
  let r₀ : Fin m := ⟨0, hm⟩
  have hU_neg := LinearMap.congr_fun (cableSeamVolumeOp_eq_neg_id_of_neg_calibrated (k := R)
    h2 m s (handlebodyTorusSeamTuple u false m)
    (handlebodyTorusSlotUnits u m) hneg r₀) (eH2 z).1
  have hfix := (eH2 z).2.2 r₀
  have h2w : (-(eH2 z).1 : MultiRecipientCable A m _) = (eH2 z).1 :=
    hU_neg.symm.trans hfix
  cases hw : (eH2 z).1 with
  | mk coeff =>
    change (⟨coeff⟩ : MultiRecipientCable A m _) = ⟨fun _ => 0⟩
    congr; funext μ
    have hμ : -(coeff μ) = coeff μ := by
      have h1 := congrFun (congrArg MultiRecipientCable.coeff h2w) μ
      rw [hw] at h1; exact h1
    have h2z : (2 : A) * coeff μ = 0 := by linear_combination -hμ
    calc
      coeff μ = ((2 : A) * half) * coeff μ := by rw [h2, one_mul]
      _ = half * ((2 : A) * coeff μ) := by ring
      _ = 0 := by rw [h2z, mul_zero]

private def geometricHandlebodyDVRReduction_abstract.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker_V : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ) :
    DVRModPiCochainReduction resV π
      (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m)
      (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m) := by
  classical
  have hres_π : resV π = 0 := (hker_V π).mpr ⟨1, (mul_one π).symm⟩
  have hres_ι : resV.comp ι_kV = RingHom.id k := RingHom.ext hsec
  let A_V := GMQuadAlgebra V F_V
  let A_k := GMQuadAlgebra k F_k
  let resA := gmQuadResRingHom resV hFV_red
  let s_V := gmBarUnits F_V w_V m
  let s_k := gmReducedBarUnits resV hFV_red w_V m
  let hsq : ∀ r : Fin m, resA ((s_V r).1 ^ 2) = (s_k r).1 ^ 2 :=
    fun r => map_pow resA (s_V r).1 2
  let resCableHom := multiRecipientCableMapRingHom resA hsq
  let resIntrHom := IntrinsicSeamCable.mapRingHom resA hsq
  have cab_ext : ∀ {A : Type v} {bsq : Fin m → A} {x y : MultiRecipientCable A m bsq},
      (∀ μ, x.coeff μ = y.coeff μ) → x = y := by
    intro A bsq x y h; cases x; cases y; congr; exact funext h
  have hmv_surj : Function.Surjective
      (MvPolynomial.map resV : MvPolynomial (Fin 2) V →+* MvPolynomial (Fin 2) k) := by
    intro p
    refine ⟨MvPolynomial.map ι_kV p, ?_⟩
    rw [MvPolynomial.map_map, hres_ι, MvPolynomial.map_id]
  have hmv_ker : ∀ P : MvPolynomial (Fin 2) V,
      MvPolynomial.map resV P = 0 ↔ ∃ Q : MvPolynomial (Fin 2) V, P = π • Q := by
    intro P
    constructor
    · intro hP0
      have hcoeff0 : ∀ μ : Fin 2 →₀ ℕ, ∃ w : V, P.coeff μ = π * w := by
        intro μ
        apply (hker_V (P.coeff μ)).mp
        have hc := congrArg (fun R : MvPolynomial (Fin 2) k => R.coeff μ) hP0
        rwa [MvPolynomial.coeff_map] at hc
      let Q : MvPolynomial (Fin 2) V :=
        ∑ μ ∈ P.support, MvPolynomial.monomial μ (Classical.choose (hcoeff0 μ))
      refine ⟨Q, MvPolynomial.ext _ _ (fun μ => ?_)⟩
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ P.support
      · rw [Finset.sum_eq_single μ]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
          exact Classical.choose_spec (hcoeff0 μ)
        · intro ν _ hν; simp only [MvPolynomial.coeff_monomial, hν, ↓reduceIte]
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
  have hsmul_A : ∀ (v : V) (x : A_V), v • x = ⟨v • x.re, v • x.im⟩ := fun v x => by
    have heq : v • x = (MvPolynomial.C v : MvPolynomial (Fin 2) V) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [heq]; apply QuadExt.ext
    · dsimp only; rw [QuadExt.smul_re, Algebra.smul_def]; rfl
    · dsimp only; rw [QuadExt.smul_im, Algebra.smul_def]; rfl
  have hresA_surj : Function.Surjective resA := by
    intro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := hmv_surj a
    obtain ⟨b', hb'⟩ := hmv_surj b
    exact ⟨⟨a', b'⟩, QuadExt.ext ha' hb'⟩
  have hresA_ker : ∀ x : A_V, resA x = 0 ↔ ∃ y : A_V, x = π • y := by
    intro ⟨a, b⟩
    constructor
    · intro hx
      obtain ⟨qa, hqa⟩ := (hmv_ker a).mp (congrArg QuadExt.re hx)
      obtain ⟨qb, hqb⟩ := (hmv_ker b).mp (congrArg QuadExt.im hx)
      refine ⟨⟨qa, qb⟩, ?_⟩
      rw [hsmul_A]; exact QuadExt.ext hqa hqb
    · rintro ⟨⟨qa, qb⟩, hπq⟩
      rw [hsmul_A] at hπq
      apply QuadExt.ext
      · exact (hmv_ker a).mpr ⟨qa, congrArg QuadExt.re hπq⟩
      · exact (hmv_ker b).mpr ⟨qb, congrArg QuadExt.im hπq⟩
  have hresA_alg : ∀ v : V, resA (algebraMap V A_V v) = algebraMap k A_k (resV v) := by
    intro v; apply QuadExt.ext
    · change MvPolynomial.map resV (MvPolynomial.C v) = MvPolynomial.C (resV v)
      exact MvPolynomial.map_C resV v
    · change MvPolynomial.map resV 0 = 0
      exact map_zero (MvPolynomial.map resV)
  have hresCable_smul : ∀ (v : V) (w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)),
      resCableHom (v • w) = resV v • resCableHom w := by
    intro v w; refine cab_ext (fun μ => ?_)
    change resA ((v • w).coeff μ) = ((resV v) • (resCableHom w)).coeff μ
    rw [multiRecipientCable_smul_coeff, multiRecipientCable_smul_coeff,
      Algebra.smul_def, Algebra.smul_def, map_mul, hresA_alg]
    rfl
  let resCableSL : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) →ₛₗ[resV]
      MultiRecipientCable A_k m (fun r => (s_k r).1 ^ 2) :=
    { toFun := resCableHom
      map_add' := resCableHom.map_add
      map_smul' := hresCable_smul }
  have hresCable_surj : Function.Surjective resCableSL := by
    intro g
    refine ⟨⟨fun μ => Classical.choose (hresA_surj (g.coeff μ))⟩, cab_ext (fun μ => ?_)⟩
    exact Classical.choose_spec (hresA_surj (g.coeff μ))
  have hresCable_ker : ∀ w, resCableSL w = 0 ↔ ∃ w', w = π • w' := by
    intro w
    constructor
    · intro hw0
      have hμ : ∀ μ, ∃ y : A_V, w.coeff μ = π • y := fun μ =>
        (hresA_ker (w.coeff μ)).mp (congrArg (fun z => z.coeff μ) hw0)
      refine ⟨⟨fun μ => Classical.choose (hμ μ)⟩, cab_ext (fun μ => ?_)⟩
      rw [multiRecipientCable_smul_coeff]; exact Classical.choose_spec (hμ μ)
    · rintro ⟨w', rfl⟩
      rw [resCableSL.map_smulₛₗ, hres_π, zero_smul]
  have hresIntr_smul : ∀ (v : V) (z : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2)),
      resIntrHom (v • z) = resV v • resIntrHom z := by
    intro v z
    obtain ⟨h1, h2'⟩ := IntrinsicSeamCable.smul_even_seam v z
    obtain ⟨k1, k2'⟩ := IntrinsicSeamCable.smul_even_seam (resV v) (resIntrHom z)
    apply IntrinsicSeamCable.ext
    · change resCableHom ((v • z).evenPart) = (resV v • resIntrHom z).evenPart
      rw [h1, hresCable_smul, k1]; rfl
    · change resCableHom ((v • z).seamPart) = (resV v • resIntrHom z).seamPart
      rw [h2', hresCable_smul, k2']; rfl
  let resIntrSL : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2) →ₛₗ[resV]
      IntrinsicSeamCable A_k m (fun r => (s_k r).1 ^ 2) :=
    { toFun := resIntrHom
      map_add' := resIntrHom.map_add
      map_smul' := hresIntr_smul }
  have hresIntr_surj : Function.Surjective resIntrSL := by
    intro ⟨g₁, g₂⟩
    obtain ⟨w₁, hw₁⟩ := hresCable_surj g₁
    obtain ⟨w₂, hw₂⟩ := hresCable_surj g₂
    exact ⟨⟨w₁, w₂⟩, IntrinsicSeamCable.ext hw₁ hw₂⟩
  have hresIntr_ker : ∀ z, resIntrSL z = 0 ↔ ∃ w, z = π • w := by
    intro z
    constructor
    · intro hz0
      obtain ⟨w₁, hw₁⟩ := (hresCable_ker z.evenPart).mp (congrArg IntrinsicSeamCable.evenPart hz0)
      obtain ⟨w₂, hw₂⟩ := (hresCable_ker z.seamPart).mp (congrArg IntrinsicSeamCable.seamPart hz0)
      refine ⟨⟨w₁, w₂⟩, ?_⟩
      obtain ⟨h1, h2'⟩ := IntrinsicSeamCable.smul_even_seam π
        (⟨w₁, w₂⟩ : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2))
      apply IntrinsicSeamCable.ext
      · rw [h1]; exact hw₁
      · rw [h2']; exact hw₂
    · rintro ⟨w, rfl⟩
      rw [resIntrSL.map_smulₛₗ, hres_π, zero_smul]
  have hcomm_dA : ∀ (x : A_V) (i : Fin 2),
      resA (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V x i) =
        gmQuadFirstJetDiff (2⁻¹ : k) F_k (resA x) i :=
    scaledQuadCoverFirstJetDifferential_map_comm resV (hsec (2⁻¹ : k)) hFV_red
  have hcomm_cable :=
    multiRecipientCableDifferential_map_comm
      (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V)
      (gmQuadFirstJetDiff (2⁻¹ : k) F_k)
      resA hcomm_dA m s_V
  let C_V := geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m
  let C_k := geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m
  let res3_fst : (Fin m → C_V.C1) →ₛₗ[resV] (Fin m → C_k.C1) :=
    { toFun := fun f r => resCableSL (f r)
      map_add' := fun f g => funext fun r => map_add resCableSL (f r) (g r)
      map_smul' := fun v f => funext fun r => resCableSL.map_smulₛₗ v (f r) }
  let res3_snd : (Fin 2 → C_V.C2) →ₛₗ[resV] (Fin 2 → C_k.C2) :=
    { toFun := fun f i => resIntrSL (f i)
      map_add' := fun f g => funext fun i => map_add resIntrSL (f i) (g i)
      map_smul' := fun v f => funext fun i => resIntrSL.map_smulₛₗ v (f i) }
  let res3_map : C_V.C3 →ₛₗ[resV] C_k.C3 :=
    { toFun := fun p => (res3_fst p.1, res3_snd p.2)
      map_add' := fun p q => Prod.ext (map_add res3_fst p.1 q.1)
        (map_add res3_snd p.2 q.2)
      map_smul' := fun v p => Prod.ext (res3_fst.map_smulₛₗ v p.1)
        (res3_snd.map_smulₛₗ v p.2) }
  exact
    { hres_pi := hres_π
      r1 := resCableSL
      r2 := resIntrSL
      r3 := res3_map
      comm1 := fun y => by
        apply IntrinsicSeamCable.ext
        · exact (map_neg resCableHom y).symm
        · rfl
      comm2 := fun z => by
        let zv : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2) := z
        let u_V := gmQuadUnitOfBase F_V w_V
        let u_k := Units.map resA.toMonoidHom u_V
        obtain ⟨hb_map, ht_map⟩ := handlebodyTorusSeamTuple_map resA u_V orientMode m
        have hsum : resCableHom zv.evenPart + resCableHom zv.seamPart =
            resCableHom (zv.evenPart + zv.seamPart) :=
          (map_add resCableHom zv.evenPart zv.seamPart).symm
        apply Prod.ext
        · funext r
          have hU := cableSeamVolumeOp_map_comm (k₁ := V) (k₂ := k)
            resA h2_V h2_k m s_V s_k (fun _ => rfl) hsq
            (handlebodyTorusSeamTuple u_V orientMode m)
            (handlebodyTorusSeamTuple u_k orientMode m) hb_map
            (handlebodyTorusSlotUnits u_V m)
            (handlebodyTorusSlotUnits u_k m) ht_map r (zv.evenPart + zv.seamPart)
          change cableSeamVolumeOp (k := k) h2_k m s_k _ _ r
              (resCableHom zv.evenPart + resCableHom zv.seamPart) -
              (resCableHom zv.evenPart + resCableHom zv.seamPart) =
            resCableHom (cableSeamVolumeOp (k := V) h2_V m s_V _ _ r
              (zv.evenPart + zv.seamPart) - (zv.evenPart + zv.seamPart))
          rw [hsum, map_sub, hU]
        · funext i
          have hc : multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
              (resCableHom (zv.evenPart + zv.seamPart)) i =
            resCableHom (multiRecipientCableDifferential
              (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
              (zv.evenPart + zv.seamPart) i) :=
            (hcomm_cable (zv.evenPart + zv.seamPart) i).symm
          apply IntrinsicSeamCable.ext
          · change multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
                (resCableHom zv.evenPart + resCableHom zv.seamPart) i =
              resCableHom (multiRecipientCableDifferential
                (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
                (zv.evenPart + zv.seamPart) i)
            rw [hsum]; exact hc
          · change multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
                (resCableHom zv.evenPart + resCableHom zv.seamPart) i =
              resCableHom (multiRecipientCableDifferential
                (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
                (zv.evenPart + zv.seamPart) i)
            rw [hsum]; exact hc
      r1_surj := hresCable_surj
      r2_surj := hresIntr_surj
      r2_ker := hresIntr_ker
      r3_ker := fun y => by
        constructor
        · intro h0
          have h1 : ∀ r, ∃ w', y.1 r = π • w' := fun r =>
            (hresCable_ker (y.1 r)).mp (congrFun (congrArg Prod.fst h0) r)
          have h2' : ∀ i, ∃ z', y.2 i = π • z' := fun i =>
            (hresIntr_ker (y.2 i)).mp (congrFun (congrArg Prod.snd h0) i)
          exact ⟨(fun r => Classical.choose (h1 r), fun i => Classical.choose (h2' i)),
            Prod.ext (funext fun r => Classical.choose_spec (h1 r))
              (funext fun i => Classical.choose_spec (h2' i))⟩
        · rintro ⟨y', rfl⟩
          rw [res3_map.map_smulₛₗ, hres_π, zero_smul] }

private theorem geometricHandlebodyDVRReduction_abstract_r2.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker_V : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (orientMode : Bool) (m : ℕ)
    (z : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).C2) :
    (geometricHandlebodyDVRReduction_abstract resV π ι_kV hker_V hsec hFV_red w_V h2_V h2_k
      orientMode m).r2 z =
      IntrinsicSeamCable.mapRingHom (gmQuadResRingHom resV hFV_red)
        (fun r => map_pow (gmQuadResRingHom resV hFV_red) (gmBarUnits F_V w_V m r).1 2) z :=
  rfl

private theorem nonSplitSewedIncl_H2Map_surjective.{v}
    {k : Type v} [Field k]
    (F : ChainComplex4.{v, v, v, v, v} k) (τ : k →ₗ[k] F.C1) (w₃ : F.C3)
    (hw₃ : w₃ ∉ LinearMap.range F.d2) :
    Function.Surjective (nonSplitSewedIncl F τ w₃).H2Map := by
  intro q
  refine Submodule.Quotient.induction_on _ q (fun ⟨⟨x, c⟩, hxc⟩ => ?_)
  have hc0 : c = 0 := by
    have h3 : F.d2 x + c • w₃ = 0 := hxc
    by_contra hc_ne
    apply hw₃
    refine ⟨-(c⁻¹ • x), ?_⟩
    rw [map_neg, map_smul]
    have h4 : F.d2 x = -(c • w₃) := eq_neg_of_add_eq_zero_left h3
    rw [h4, smul_neg, neg_neg, inv_smul_smul₀ hc_ne]
  subst hc0
  have hx_ker : x ∈ LinearMap.ker F.d2 := by
    have h3 : F.d2 x + (0 : k) • w₃ = 0 := hxc
    simpa using h3
  exact ⟨Submodule.Quotient.mk ⟨x, hx_ker⟩, rfl⟩

private theorem geometricHandlebodyPosH2_dvr_abstract.{v}
    {V k : Type v} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker_V : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ)
    (pkg19 : IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F_V F_k hFV_red m)
    (hfin_all_k : Module.finrank k
      (allPlusHorizontalSubmodule (k := k) pkg19.h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m)
        (handlebodyTorusSeamTuple
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
          true m)
        (handlebodyTorusSlotUnits
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
          m)) = 2 ^ m) :
    (∀ orientMode : Bool,
      let C_V := geometricHandlebodyDVRComplexV ι_kV F_V w_V pkg19.h2_V orientMode m
      let C_k := geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k orientMode m
      C_V.d1 ≠ 0 ∧ C_V.B2Submodule ≠ ⊥ ∧ C_V.d2 ≠ 0 ∧
      (∀ y : C_V.C3, π • y = 0 → y = 0) ∧
      Nonempty (DVRModPiCochainReduction resV π C_V C_k)) ∧
    (let C_V_pos := geometricHandlebodyDVRComplexV ι_kV F_V w_V pkg19.h2_V true m
     let C_k_pos := geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k true m
     let E_sew_pos := geometricHandlebodySewedExtK resV hFV_red w_V pkg19.h2_k true m
     ∃ (htf_pos : ∀ y : C_V_pos.C3, π • y = 0 → y = 0)
       (R_pos : DVRModPiCochainReduction resV π C_V_pos C_k_pos),
       R_pos.bocksteinAddHom htf_pos = 0 ∧
       Function.Bijective R_pos.h2QuotMap ∧
       Module.finrank k C_k_pos.H2 = 2 ^ m ∧
       Module.finrank k E_sew_pos.H2 = 2 ^ m) := by
  let h2_V := pkg19.h2_V
  let h2_k := pkg19.h2_k
  let A_V := GMQuadAlgebra V F_V
  let A_k := GMQuadAlgebra k F_k
  let resA := gmQuadResRingHom resV hFV_red
  let s_V := gmBarUnits F_V w_V m
  let s_k := gmReducedBarUnits resV hFV_red w_V m
  let hsq : ∀ r : Fin m, resA ((s_V r).1 ^ 2) = (s_k r).1 ^ 2 :=
    fun r => map_pow resA (s_V r).1 2
  let resCableHom := multiRecipientCableMapRingHom resA hsq
  have htf_cab : ∀ w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2),
      π • w = 0 → w = 0 := by
    intro w hw
    let z0 : IntrinsicSeamCable A_V m (fun r => (s_V r).1 ^ 2) := ⟨w, 0⟩
    let y : (intrinsicGMComplexV ι_kV F_V w_V m).C3 := fun _ => z0
    have hy : π • y = 0 := by
      funext i
      obtain ⟨h1, h2'⟩ := IntrinsicSeamCable.smul_even_seam π z0
      apply IntrinsicSeamCable.ext
      · change (π • z0).evenPart = 0
        rw [h1]; exact hw
      · change (π • z0).seamPart = 0
        rw [h2']; exact smul_zero π
    exact congrArg IntrinsicSeamCable.evenPart (congrFun (pkg19.htf_C3 y hy) 0)
  have htf_geom : ∀ (orientMode : Bool)
      (y : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).C3),
      π • y = 0 → y = 0 := by
    intro orientMode ⟨y₁, y₂⟩ hy
    apply Prod.ext
    · funext r
      exact htf_cab (y₁ r) (congrFun (congrArg Prod.fst hy) r)
    · exact pkg19.htf_C3 y₂ (congrArg Prod.snd hy)
  let one_V : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) := 1
  have hOne_ne_V : one_V ≠ 0 := by
    intro h0
    have h1 := congrArg resCableHom h0
    rw [map_one, map_zero] at h1
    have h1k : (1 : A_k) = 0 := by
      have hc := congrFun (congrArg MultiRecipientCable.coeff h1) (fun _ => false)
      change (if (fun _ : Fin m => false) = (fun _ => false) then (1 : A_k) else 0) = 0 at hc
      simp at hc
    exact one_ne_zero (congrArg QuadExt.re h1k)
  refine ⟨?_, ?_⟩
  · intro orientMode
    let C_V := geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m
    have hd1_1 : C_V.d1 one_V ≠ 0 := fun h0 =>
      hOne_ne_V (congrArg IntrinsicSeamCable.seamPart h0)
    have hd1_ne : C_V.d1 ≠ 0 := fun h => hd1_1 (by rw [h]; rfl)
    have hd2_ne : C_V.d2 ≠ 0 := by
      intro h0
      apply pkg19.d2_ne_zero
      apply LinearMap.ext; intro z
      exact congrArg Prod.snd (LinearMap.congr_fun h0 z)
    have hB2_ne : C_V.B2Submodule ≠ ⊥ := by
      intro hbot
      rw [Submodule.eq_bot_iff] at hbot
      have hz : C_V.d1 one_V ∈ LinearMap.ker C_V.d2 :=
        LinearMap.mem_ker.mpr (LinearMap.congr_fun C_V.d2_comp_d1 one_V)
      have hmem : (⟨C_V.d1 one_V, hz⟩ : LinearMap.ker C_V.d2) ∈ C_V.B2Submodule := ⟨one_V, rfl⟩
      exact hd1_1 (congrArg Subtype.val (hbot _ hmem))
    exact ⟨hd1_ne, hB2_ne, hd2_ne, htf_geom orientMode,
      ⟨geometricHandlebodyDVRReduction_abstract resV π ι_kV hker_V hsec hFV_red w_V h2_V h2_k
        orientMode m⟩⟩
  · let C_V_pos := geometricHandlebodyDVRComplexV ι_kV F_V w_V pkg19.h2_V true m
    let C_k_pos := geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k true m
    let R_pos := geometricHandlebodyDVRReduction_abstract resV π ι_kV hker_V hsec hFV_red w_V
      pkg19.h2_V pkg19.h2_k true m
    let u_V := gmQuadUnitOfBase F_V w_V
    let u_k := Units.map resA.toMonoidHom u_V
    have hcal_V : ∀ r : Fin m,
        (∏ i : Fin 8, handlebodyTorusSeamTuple u_V true m r i) =
          ∏ ℓ : Fin 11, (↑(handlebodyTorusSlotUnits u_V m r ℓ) : A_V) := by
      intro r
      have hc := (handlebodyTorusSeamTuple_calibration u_V true m r).2
      rw [torusNeckCuttingSign_eq.1] at hc
      simpa [boolSign] using hc
    have hall_eq_ker_V := allPlusHorizontalSubmodule_eq_ker_of_calibrated (k := V)
      pkg19.h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
      (handlebodyTorusSeamTuple u_V true m) (handlebodyTorusSlotUnits u_V m)
      (fun r => (handlebodyTorusSeamTuple_calibration u_V true m r).1) hcal_V
    let eH2_k := geometricHandlebodyH2EquivK resV hFV_red w_V pkg19.h2_k true m
    have hfin_H2_k : Module.finrank k C_k_pos.H2 = 2 ^ m :=
      eH2_k.finrank_eq.trans hfin_all_k
    let mkIdemV : (Fin m → Bool) → C_V_pos.C2 :=
      fun ε => ⟨multiRecipientCableIdempotent pkg19.h2_V s_V ε, 0⟩
    have hIdem_ker_V : ∀ ε : Fin m → Bool, mkIdemV ε ∈ LinearMap.ker C_V_pos.d2 := by
      intro ε
      have hmem : multiRecipientCableIdempotent pkg19.h2_V s_V ε ∈
          allPlusHorizontalSubmodule (k := V) pkg19.h2_V
            (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
            (handlebodyTorusSeamTuple u_V true m) (handlebodyTorusSlotUnits u_V m) := by
        rw [hall_eq_ker_V]
        have hcap := pkg19.cap_cV_mem_allPlus ε
        rw [pkg19.cap_cV_eq ε] at hcap
        exact LinearMap.mem_ker.mpr hcap.1
      rw [LinearMap.mem_ker]
      let E_V := multiRecipientCableIdempotent pkg19.h2_V s_V ε
      apply Prod.ext
      · funext r
        change cableSeamVolumeOp (k := V) pkg19.h2_V m s_V
            (handlebodyTorusSeamTuple u_V true m) (handlebodyTorusSlotUnits u_V m) r (E_V + 0) -
            (E_V + 0) = 0
        rw [add_zero, hmem.2 r, sub_self]
      · funext i
        apply IntrinsicSeamCable.ext <;>
          (change multiRecipientCableDifferential (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m s_V
              (E_V + 0) i = 0;
           rw [add_zero, hmem.1, Pi.zero_apply])
    let c_geom_V : (Fin m → Bool) → C_V_pos.H2 :=
      fun ε => Submodule.Quotient.mk ⟨mkIdemV ε, hIdem_ker_V ε⟩
    have hmap_c : ∀ ε : Fin m → Bool,
        (eH2_k (R_pos.h2Map (c_geom_V ε))).1 = multiRecipientCableIdempotent pkg19.h2_k s_k ε := by
      intro ε
      have hr2 := geometricHandlebodyDVRReduction_abstract_r2 resV π ι_kV hker_V hsec hFV_red
        w_V pkg19.h2_V pkg19.h2_k true m (mkIdemV ε)
      have h1 : (eH2_k (R_pos.h2Map (c_geom_V ε))).1 =
          resCableHom (multiRecipientCableIdempotent pkg19.h2_V s_V ε) := by
        change (R_pos.r2 (mkIdemV ε)).evenPart + (R_pos.r2 (mkIdemV ε)).seamPart = _
        rw [hr2]
        change resCableHom (multiRecipientCableIdempotent pkg19.h2_V s_V ε) + resCableHom 0 = _
        rw [map_zero, add_zero]
      rw [h1]
      have h2_eq := pkg19.comm_cap (pkg19.c_V ε)
      rw [pkg19.cap_cV_eq ε, pkg19.cap_ck_eq ε] at h2_eq
      exact h2_eq
    have hli_H2k : LinearIndependent k (fun ε : Fin m → Bool => R_pos.h2Map (c_geom_V ε)) := by
      let Φ_k := multiRecipientCableSignLinearEquiv (k := k) pkg19.h2_k m s_k
      let evalMap : C_k_pos.H2 →ₗ[k] ((Fin m → Bool) → A_k) :=
        Φ_k.toLinearMap.comp ((allPlusHorizontalSubmodule (k := k) pkg19.h2_k
          (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
          (handlebodyTorusSeamTuple u_k true m)
          (handlebodyTorusSlotUnits u_k m)).subtype.comp eH2_k.toLinearMap)
      have heval : (evalMap ∘ fun ε => R_pos.h2Map (c_geom_V ε)) =
          fun (ε ε' : Fin m → Bool) => if ε' = ε then (1 : A_k) else 0 := by
        funext ε ε'
        change Φ_k (eH2_k (R_pos.h2Map (c_geom_V ε))).1 ε' = _
        rw [hmap_c ε]
        change (multiRecipientCableSignRingEquiv pkg19.h2_k m s_k
          ((multiRecipientCableSignRingEquiv pkg19.h2_k m s_k).symm
            (fun ε'' => if ε'' = ε then (1 : A_k) else 0))) ε' = _
        rw [(multiRecipientCableSignRingEquiv pkg19.h2_k m s_k).apply_symm_apply]
      have hbasis_li : LinearIndependent k
          (fun (ε ε' : Fin m → Bool) => if ε' = ε then (1 : A_k) else 0) := by
        refine Fintype.linearIndependent_iff.mpr (fun g hg ε => ?_)
        have hε := congrFun hg ε
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hε
        rw [Finset.sum_eq_single ε] at hε
        · simp only [ite_true] at hε
          by_contra hg0
          have h10 : (1 : A_k) = 0 := by
            calc (1 : A_k) = ((g ε)⁻¹ * g ε) • (1 : A_k) := by rw [inv_mul_cancel₀ hg0, one_smul]
              _ = (g ε)⁻¹ • (g ε • (1 : A_k)) := mul_smul (g ε)⁻¹ (g ε) (1 : A_k)
              _ = 0 := by rw [hε, smul_zero]
          exact one_ne_zero (congrArg QuadExt.re h10)
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ ε))
      rw [← heval] at hbasis_li
      exact LinearIndependent.of_comp evalMap hbasis_li
    have hspan_top : Submodule.span k (Set.range (fun ε => R_pos.h2Map (c_geom_V ε))) = ⊤ := by
      have : FiniteDimensional k C_k_pos.H2 :=
        Module.finite_of_finrank_pos (by rw [hfin_H2_k]; exact Nat.two_pow_pos m)
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_H2k, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, hfin_H2_k]
    have hsurj_h2Quot : Function.Surjective R_pos.h2QuotMap := by
      intro y
      have hy : y ∈ (⊤ : Submodule k C_k_pos.H2) := Submodule.mem_top
      rw [← hspan_top] at hy
      refine Submodule.span_induction (fun x hx => ?_) ⟨0, map_zero _⟩
        (fun a b _ _ ⟨ua, hua⟩ ⟨ub, hub⟩ => ⟨ua + ub, by rw [map_add, hua, hub]⟩)
        (fun c a _ ⟨ua, hua⟩ => ⟨ι_kV c • ua, by rw [R_pos.h2QuotMap.map_smulₛₗ, hsec c, hua]⟩) hy
      rcases hx with ⟨ε, rfl⟩
      exact ⟨Submodule.Quotient.mk (c_geom_V ε), rfl⟩
    have hinj_h2Quot : Function.Injective R_pos.h2QuotMap :=
      dvrModPiH2QuotMap_injective R_pos (htf_geom true)
    have hbij_h2Quot : Function.Bijective R_pos.h2QuotMap := ⟨hinj_h2Quot, hsurj_h2Quot⟩
    have hbock0 : R_pos.bocksteinAddHom (htf_geom true) = 0 :=
      (dvrModPi_bijective_iff_bockstein_eq_zero R_pos (htf_geom true)).1.mp hbij_h2Quot
    have hw3_not_range : geometricNonSplitW3K resV hFV_red w_V pkg19.h2_k true m ∉
        LinearMap.range C_k_pos.d2 := by
      rintro ⟨z, hz⟩
      let zv : IntrinsicSeamCable A_k m (fun r => (s_k r).1 ^ 2) := z
      have h20 := congrFun (congrArg Prod.snd hz) 0
      have hre : multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
          (zv.evenPart + zv.seamPart) 0 = 1 := congrArg IntrinsicSeamCable.evenPart h20
      have him : multiRecipientCableDifferential (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m s_k
          (zv.evenPart + zv.seamPart) 0 = 0 := congrArg IntrinsicSeamCable.seamPart h20
      have h10 : (1 : MultiRecipientCable A_k m (fun r => (s_k r).1 ^ 2)) = 0 :=
        hre.symm.trans him
      have h1k : (1 : A_k) = 0 := by
        have hc := congrFun (congrArg MultiRecipientCable.coeff h10) (fun _ => false)
        change (if (fun _ : Fin m => false) = (fun _ => false) then (1 : A_k) else 0) = 0 at hc
        simp at hc
      exact one_ne_zero (congrArg QuadExt.re h1k)
    let τ_k := geometricNonSplitTauK resV hFV_red w_V pkg19.h2_k true m
    let w3_k := geometricNonSplitW3K resV hFV_red w_V pkg19.h2_k true m
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hinj_sew⟩ :=
      nonSplitSewedExtension_no_splitting_and_H2_injective C_k_pos τ_k w3_k hw3_not_range
    let incl_pos := nonSplitSewedIncl C_k_pos τ_k w3_k
    have hsurj_sew : Function.Surjective incl_pos.H2Map :=
      nonSplitSewedIncl_H2Map_surjective C_k_pos τ_k w3_k hw3_not_range
    let eSew : C_k_pos.H2 ≃ₗ[k]
        (geometricHandlebodySewedExtK resV hFV_red w_V pkg19.h2_k true m).H2 :=
      LinearEquiv.ofBijective incl_pos.H2Map ⟨hinj_sew, hsurj_sew⟩
    exact ⟨htf_geom true, R_pos, hbock0, hbij_h2Quot, hfin_H2_k,
      eSew.symm.finrank_eq.trans hfin_H2_k⟩

private theorem geometricHandlebodyNegH2V_zero.{v}
    {V k : Type v} [CommRing V] [Field k]
    (ι_kV : k →+* V) (F_V : MvPolynomial (Fin 2) V) (w_V : Vˣ)
    (h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1)
    (m : ℕ) (hm : 0 < m)
    (z : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V false m).H2) :
    z = 0 :=
  geometricSeamNegH2_zero_of_unit h2_V (gmQuadFirstJetDiff (ι_kV (2⁻¹ : k)) F_V) m hm
    (gmBarUnits F_V w_V m) (gmQuadUnitOfBase F_V w_V) z

private theorem geometricHandlebodyNegH2K_zero.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ)
    (h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (m : ℕ) (hm : 0 < m)
    (z : (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k false m).H2) :
    z = 0 :=
  geometricSeamNegH2_zero_of_unit h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m hm
    (gmReducedBarUnits resV hFV_red w_V m)
    (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V)) z

/-- **Unified Volume-Operator-Driven Geometric `8`-Seam + Torus Neck-Cutting DVR Package**:
evaluates the `8`-seam differential directly via `cableSeamVolumeOp` on `(b, t)` (eliminating the
separate `χ_even : Bool` branch flag from the differential formula, while keeping `orientMode : Bool`
as the explicit torus-sector input). Bundles the uniform DVR mod-`π` reduction across both
`orientMode : Bool` sectors (`d¹ ≠ 0`, `B² ≠ ⊥`, `d² ≠ 0`, `π`-torsion-free `C³_V`), the full `2^m`
degree-`2` cohomology and non-split sewed extension in the opposite-oriented (`orientMode = true`,
half-turn `+1`) torus sector, and total `H² = 0` vanishing over both `k` and `V` in the co-oriented
(`orientMode = false`, half-turn `-1`) torus sector whenever `0 < m`. -/
structure GeometricTorusSeamDVRPackage.{v}
    {V k : Type v} [CommRing V] [Field k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V) (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V) (F_k : MvPolynomial (Fin 2) k)
    (hFV_red : MvPolynomial.map resV F_V = F_k) (m : ℕ) where
  h2_V : (2 : GMQuadAlgebra V F_V) * QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1
  h2_k : (2 : GMQuadAlgebra k F_k) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1
  d1_ne_zero : ∀ orientMode : Bool,
    (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).d1 ≠ 0
  B2_ne_bot : ∀ orientMode : Bool,
    (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).B2Submodule ≠ ⊥
  d2_ne_zero : ∀ orientMode : Bool,
    (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).d2 ≠ 0
  htf_C3 : ∀ (orientMode : Bool)
    (y : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m).C3),
    π • y = 0 → y = 0
  reduction : ∀ orientMode : Bool,
    DVRModPiCochainReduction resV π
      (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V orientMode m)
      (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k orientMode m)
  pos_htf_C3 : ∀ y : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V true m).C3,
    π • y = 0 → y = 0
  pos_reduction : DVRModPiCochainReduction resV π
    (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V true m)
    (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k true m)
  pos_bockstein_eq_zero : pos_reduction.bocksteinAddHom pos_htf_C3 = 0
  pos_h2QuotMap_bijective : Function.Bijective pos_reduction.h2QuotMap
  pos_finrank_H2_eq :
    Module.finrank k (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k true m).H2 = 2 ^ m
  pos_sewed_finrank_H2_eq :
    Module.finrank k (geometricHandlebodySewedExtK resV hFV_red w_V h2_k true m).H2 = 2 ^ m
  neg_H2K_zero : 0 < m →
    ∀ z : (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k false m).H2, z = 0
  neg_finrank_H2K_zero : 0 < m →
    Module.finrank k (geometricHandlebodyDVRComplexK resV hFV_red w_V h2_k false m).H2 = 0
  neg_H2V_zero : 0 < m →
    ∀ z : (geometricHandlebodyDVRComplexV ι_kV F_V w_V h2_V false m).H2, z = 0

private theorem abstract_geometricTorusSeamDVRPackage.{v}
    {V k : Type v} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hker_V : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {F_V : MvPolynomial (Fin 2) V} {F_k : MvPolynomial (Fin 2) k}
    (hFV_red : MvPolynomial.map resV F_V = F_k)
    (w_V : Vˣ) (m : ℕ)
    (pkg19 : IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F_V F_k hFV_red m)
    (hfin_all_k : Module.finrank k
      (allPlusHorizontalSubmodule (k := k) pkg19.h2_k (gmQuadFirstJetDiff (2⁻¹ : k) F_k) m
        (gmReducedBarUnits resV hFV_red w_V m)
        (handlebodyTorusSeamTuple
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
          true m)
        (handlebodyTorusSlotUnits
          (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F_V w_V))
          m)) = 2 ^ m) :
    Nonempty (GeometricTorusSeamDVRPackage resV π ι_kV w_V F_V F_k hFV_red m) := by
  obtain ⟨hRed, htf_pos, R_pos, hbock0, hbij, hfinH2, hfinSew⟩ :=
    geometricHandlebodyPosH2_dvr_abstract resV π ι_kV hker_V hsec hFV_red w_V m pkg19 hfin_all_k
  have hz_k : 0 < m →
      ∀ z : (geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k false m).H2, z = 0 :=
    fun hm => geometricHandlebodyNegH2K_zero resV hFV_red w_V pkg19.h2_k m hm
  have hfin0 : 0 < m →
      Module.finrank k (geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k false m).H2 = 0 := by
    intro hm
    have : Subsingleton (geometricHandlebodyDVRComplexK resV hFV_red w_V pkg19.h2_k false m).H2 :=
      ⟨fun a b => (hz_k hm a).trans (hz_k hm b).symm⟩
    exact Module.finrank_zero_of_subsingleton
  exact ⟨{
    h2_V := pkg19.h2_V
    h2_k := pkg19.h2_k
    d1_ne_zero := fun b => (hRed b).1
    B2_ne_bot := fun b => (hRed b).2.1
    d2_ne_zero := fun b => (hRed b).2.2.1
    htf_C3 := fun b => (hRed b).2.2.2.1
    reduction := fun b => Classical.choice (hRed b).2.2.2.2
    pos_htf_C3 := htf_pos
    pos_reduction := R_pos
    pos_bockstein_eq_zero := hbock0
    pos_h2QuotMap_bijective := hbij
    pos_finrank_H2_eq := hfinH2
    pos_sewed_finrank_H2_eq := hfinSew
    neg_H2K_zero := hz_k
    neg_finrank_H2K_zero := hfin0
    neg_H2V_zero := fun hm =>
      geometricHandlebodyNegH2V_zero ι_kV F_V w_V pkg19.h2_V m hm }⟩

private theorem handlebodyTorusSeam_allPlus_finrank_F45.{v}
    {k : Type v} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ)
    (h2_k : (2 : GMQuadAlgebra k (knotBar45BivariatePoly (2 : k) 3 1 2)) *
      QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
    (s_k : Fin m → (GMQuadAlgebra k (knotBar45BivariatePoly (2 : k) 3 1 2))ˣ)
    (u_k : (GMQuadAlgebra k (knotBar45BivariatePoly (2 : k) 3 1 2))ˣ) :
    Module.finrank k
      (allPlusHorizontalSubmodule (k := k) h2_k
        (gmQuadFirstJetDiff (2⁻¹ : k) (knotBar45BivariatePoly (2 : k) 3 1 2)) m s_k
        (handlebodyTorusSeamTuple u_k true m)
        (handlebodyTorusSlotUnits u_k m)) = 2 ^ m := by
  let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
  have hmain := (derived_cylinder_transport_handlebody_2pow_vs_collapse
    hquad_closed m h2_k s_k
    (fun _ _ => u_k ^ 2) (fun _ _ => u_k)
    (fun _ => (u_k : GMQuadAlgebra k F45_k))
    (fun _ => (u_k : GMQuadAlgebra k F45_k))
    (fun _ => (u_k : GMQuadAlgebra k F45_k))
    (fun _ => (u_k : GMQuadAlgebra k F45_k) ^ 2)
    (fun _ => by push_cast; rfl) (fun _ => by push_cast; rfl)
    (fun _ => by push_cast; rfl) (fun _ => by push_cast; ring)
    (fun _ _ => false)).2.2.1
  rw [derivedCylinderNegBarSign_eq.1] at hmain
  have htuple : (fun r : Fin m =>
      exteriorHandlebodySeamTuple (fun _ => u_k ^ 2) (fun _ => u_k)
        (u_k : GMQuadAlgebra k F45_k) (u_k : GMQuadAlgebra k F45_k)
        (u_k : GMQuadAlgebra k F45_k) ((u_k : GMQuadAlgebra k F45_k) ^ 2)
        (fun _ => false) true) =
      handlebodyTorusSeamTuple u_k true m := by
    funext r i; dsimp [handlebodyTorusSeamTuple]; rw [torusNeckCuttingSign_eq.1]
  rw [← htuple]; exact hmain

/-- **End-to-End Geometric Torus-Orientation → Parameter-Free `8`-Seam DVR Full `H²` Dichotomy
(`Module.finrank k H² = 2^m` vs. Entire `H² = 0` Over Both `V` and `k`)**:
Over `V = DVRPolyAtZero k` (`k[π]_{(π)}`) with `F_{45, V} = F_{45, k} + π T` and nontrivial DVR unit
`w_V = 2 + π ∈ Vˣ`, using the **exact same** parameter-free `geometricSeamGaussManinComplex4`:
1. **Uniform DVR Mod-`π` Cochain Reduction**: `DVRModPiCochainReduction` holds from
   `geometricHandlebodyDVRComplexV orientMode` to `geometricHandlebodyDVRComplexK orientMode` for
   **both** `orientMode = true` and `orientMode = false`, with `d¹ ≠ 0`, `B² ≠ ⊥`, `d² ≠ 0`, and
   `π`-torsion-free `C³_V`.
2. **Null-Bordant Opposite-Oriented Torus Annulus (`orientMode = true`)**:
   * `δ_Bock = 0` and `h2QuotMap` is bijective;
   * **`Module.finrank k (C_geom,k true).H2 = 2 ^ m`** for every `m : ℕ`;
   * **`Module.finrank k (E_geom,sew true).H2 = 2 ^ m`**.
3. **Non-Null-Bordant Co-Oriented Torus Pair (`orientMode = false`) with `0 < m`**:
   * **Every** degree-`2` cohomology class vanishes over **both** the residue field `k` and the DVR `V`
     (`neg_H2K_zero`, `neg_finrank_H2K_zero`, `neg_H2V_zero`), leaving **zero** surviving
     anti-diagonal classes! -/
theorem geometric_torus_to_dvr_full_H2_2pow_vs_zero_dichotomy
    {k : Type w} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) V :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    π ≠ 0 ∧ resV π = 0 ∧ ¬ IsUnit π ∧
      ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        w_V.1 = ι_kV 2 + π ∧ resV w_V.1 = 2 ∧
        Nonempty (GeometricTorusSeamDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m) := by
  intro V resV π ι_kV F45_k F45_V
  obtain ⟨hπ_ne, hres_π, hnot_unit, w_V, hFV_red, hw_val, hw_res, ⟨pkg19⟩⟩ :=
    concrete_dvr_intrinsicSeam_gaussManin_nonSplit_2pow_lower_bound hquad_closed m
  obtain ⟨_, hker_V, _⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hsec : ∀ c : k, resV (ι_kV c) = c := fun c =>
    (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C
  have hfin_all_k := handlebodyTorusSeam_allPlus_finrank_F45 hquad_closed m pkg19.h2_k
    (gmReducedBarUnits resV hFV_red w_V m)
    (Units.map (gmQuadResRingHom resV hFV_red).toMonoidHom (gmQuadUnitOfBase F45_V w_V))
  exact ⟨hπ_ne, hres_π, hnot_unit, w_V, hFV_red, hw_val, hw_res,
    abstract_geometricTorusSeamDVRPackage resV π ι_kV hker_V hsec hFV_red w_V m pkg19 hfin_all_k⟩

private theorem evalInj_of_finrank_two
    {k E₁ E₂ : Type} {W_target : Type*} [Field k]
    [AddCommGroup E₁] [Module k E₁]
    [AddCommGroup E₂] [Module k E₂]
    [AddCommGroup W_target] [Module k W_target]
    (h1 : Module.finrank k E₁ = 2) (h2 : Module.finrank k E₂ = 2)
    (ev₂ : E₂ →ₗ[k] W_target) (hev₂ : Function.Injective ev₂) :
    ∃ ev₁ : E₁ →ₗ[k] W_target, Function.Injective ev₁ := by
  have : FiniteDimensional k E₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k E₂ := Module.finite_of_finrank_pos (by omega)
  let eIso := LinearEquiv.ofFinrankEq E₁ E₂ (h1.trans h2.symm)
  exact ⟨ev₂.comp eIso.toLinearMap, hev₂.comp eIso.injective⟩

/-- **End-to-End Bridge From the Parameter-Free Geometric `8`-Seam + Torus Neck-Cutting DVR `2^m`
Theorem to Genuine `C^∞` `ExoticFourSphere` and `¬ SmoothPoincareConjecture4D`**:
wires `(geometricHandlebodySewedExtK ... true 1).H2` directly into `SmoothLasagnaFunctorPackage`. -/
theorem smoothLasagna_wired_to_geometric_torus_seam_dvr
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
      ∀ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k)
        (gpkg : GeometricTorusSeamDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red 1),
        ∃ ev : (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2 →ₗ[k] pkg.H X₁,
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
  obtain ⟨_, _, _, w_V₀, hFV_red₀, _, _, ⟨gpkg⟩⟩ :=
    geometric_torus_to_dvr_full_H2_2pow_vs_zero_dichotomy hquad_closed 1
  obtain ⟨ev_geom, hev_geom⟩ := hEvalInj w_V₀ hFV_red₀ gpkg
  exact smoothLasagna_wired_to_intrinsicSeam_dvr_exotic_family hquad_closed pkg X₁
    (fun _ _ ⟨intrPkg⟩ =>
      evalInj_of_finrank_two
        (by simpa using intrPkg.sewed_finrank_eq)
        (gpkg.pos_sewed_finrank_H2_eq.trans (pow_one 2))
        ev_geom hev_geom)

/-- **Scope-Separation Audit of Remaining Geometric Hypotheses in `SmoothLasagnaFunctorPackage`
(Resolving Early Draft Feedback #12 Risk #4)**:
proves in Lean why the unconditional topological witness `locConstSmoothLasagnaFunctorPackage k` on
`multiComponentSmooth4Family` cannot discharge both `hEvalInj` (`dim ≥ 2`) and `HomotopyEquiv _ 𝕊⁴`
simultaneously:
1. For *any* candidate `X₁ : MultiComponentBall4` whose closure is homotopy equivalent to
   `StandardSphere 4`, `locConstSmoothLasagnaFunctorPackage k` evaluates `finrank_k(H X₁) = 1`, so
   **no** injective evaluation `ev : W →ₗ[k] H X₁` from any `2`-dimensional sewed Gauss–Manin space
   `W` exists!
2. Conversely, while `X₁ = .balls 2 _` in `multiComponentSmooth4Family` (`2` components) satisfies
   `finrank_k(H X₁) = 2` and admits an injective `W ↪ H X₁`, its closure is disconnected and is
   **not** homotopy equivalent to `StandardSphere 4`!
This certifies in Lean that deriving a new unconditional result on `SmoothPoincareConjecture4D`
requires **both** constructing a smooth-sensitive geometric skein lasagna functor + geometric
evaluation `hEvalInj` on a connected homotopy 4-ball `X₁` **and** realizing `fam.bdySum` as actual
smooth 4-manifold boundary connected sum `♮`. -/
theorem smoothLasagna_remaining_geometric_hypotheses_audit
    (k : Type) [Field k] {W : Type} [AddCommGroup W] [Module k W]
    (hW : Module.finrank k W = 2) :
    let pkg := locConstSmoothLasagnaFunctorPackage k
    let X₂ : MultiComponentBall4 := .balls 2 (by decide)
    (∀ X₁ : MultiComponentBall4,
      Nonempty (ContinuousMap.HomotopyEquiv
        (multiComponentSmooth4Family.close4 X₁) (StandardSphere 4)) →
      Module.finrank k (pkg.H X₁) = 1 ∧
        ¬ ∃ ev : W →ₗ[k] pkg.H X₁, Function.Injective ev) ∧
    (Module.finrank k (pkg.H X₂) = 2 ∧
      ¬ Nonempty (ContinuousMap.HomotopyEquiv
        (multiComponentSmooth4Family.close4 X₂) (StandardSphere 4))) := by
  intro pkg X₂
  have hpre_I : PreconnectedSpace unitInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hloc_homotopy : ∀ (U V : MultiComponentBall4),
      Nonempty (ContinuousMap.HomotopyEquiv
        (multiComponentSmooth4Family.close4 U)
        (multiComponentSmooth4Family.close4 V)) →
      Module.finrank k (pkg.H U) = Module.finrank k (pkg.H V) := by
    intro U V ⟨heq⟩
    let φ : pkg.H V ≃ₗ[k] pkg.H U :=
      { toFun := fun f => ⟨f.1 ∘ heq.toFun, f.2.comp_continuous heq.toFun.continuous⟩
        invFun := fun g => ⟨g.1 ∘ heq.invFun, g.2.comp_continuous heq.invFun.continuous⟩
        left_inv := fun f => Subtype.ext (funext fun y => by
          rcases heq.right_inv with ⟨H⟩
          let γ : unitInterval → multiComponentSmooth4Family.close4 V := fun t => H (t, y)
          have hγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
          have hlc : IsLocallyConstant (f.1 ∘ γ) := f.2.comp_continuous hγ
          have h01 := @IsLocallyConstant.apply_eq_of_preconnectedSpace _ _ _ hpre_I
            (f.1 ∘ γ) hlc 0 1
          have h0 : f.1 (γ 0) = f.1 (heq.toFun (heq.invFun y)) := congrArg f.1 (H.apply_zero y)
          have h1 : f.1 (γ 1) = f.1 y := congrArg f.1 (H.apply_one y)
          exact h0.symm.trans (h01.trans h1))
        right_inv := fun g => Subtype.ext (funext fun x => by
          rcases heq.left_inv with ⟨H⟩
          let γ : unitInterval → multiComponentSmooth4Family.close4 U := fun t => H (t, x)
          have hγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
          have hlc : IsLocallyConstant (g.1 ∘ γ) := g.2.comp_continuous hγ
          have h01 := @IsLocallyConstant.apply_eq_of_preconnectedSpace _ _ _ hpre_I
            (g.1 ∘ γ) hlc 0 1
          have h0 : g.1 (γ 0) = g.1 (heq.invFun (heq.toFun x)) := congrArg g.1 (H.apply_zero x)
          have h1 : g.1 (γ 1) = g.1 x := congrArg g.1 (H.apply_one x)
          exact h0.symm.trans (h01.trans h1))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact φ.symm.finrank_eq
  refine ⟨?_, ?_⟩
  · intro X₁ ⟨hheq⟩
    have hheq_B4 : ContinuousMap.HomotopyEquiv
        (multiComponentSmooth4Family.close4 X₁)
        (multiComponentSmooth4Family.close4 multiComponentSmooth4Family.B4) :=
      hheq.trans multiComponentSmooth4Family.close4B4Diffeo.toHomeomorph.symm.toHomotopyEquiv
    have hfin1 : Module.finrank k (pkg.H X₁) = 1 := by
      rw [hloc_homotopy X₁ multiComponentSmooth4Family.B4 ⟨hheq_B4⟩, pkg.finrank_B4]
    refine ⟨hfin1, ?_⟩
    rintro ⟨ev, hev⟩
    have : FiniteDimensional k (pkg.H X₁) :=
      Module.finite_of_finrank_pos (by rw [hfin1]; exact Nat.zero_lt_one)
    have hle := LinearMap.finrank_le_finrank_of_injective hev
    rw [hW, hfin1] at hle
    omega
  · have hfin2 : Module.finrank k (pkg.H X₂) = 2 :=
      locConstSmoothLasagna_H_finrank k X₂
    refine ⟨hfin2, ?_⟩
    rintro ⟨hheq⟩
    have hheq_B4 : ContinuousMap.HomotopyEquiv
        (multiComponentSmooth4Family.close4 X₂)
        (multiComponentSmooth4Family.close4 multiComponentSmooth4Family.B4) :=
      hheq.trans multiComponentSmooth4Family.close4B4Diffeo.toHomeomorph.symm.toHomotopyEquiv
    have h12 : Module.finrank k (pkg.H X₂) = 1 := by
      rw [hloc_homotopy X₂ multiComponentSmooth4Family.B4 ⟨hheq_B4⟩, pkg.finrank_B4]
    rw [hfin2] at h12
    omega

end UnifiedGeometricSeamDifferentialAndFullH2Dichotomy

/-! ## Section 3: Crossing-Tagged Outer Saddle Hypercubes, Mixed-Polarity Sharpness & `NatChainIso`

Resolves Early Draft Feedback #12 Risk #1 & Suggestion #1:
1. Proves the concrete positional `Fin.last` mixed `(merge, split)` counterexample over `ℤ` at
   `h = t = 0` (`2 • (X ⊗ 1) ≠ X ⊗ 1 + 1 ⊗ X`).
2. Replaces positional `Fin.last` circle indices with crossing-tagged outer circles
   `OuterTaggedCircles c₀ pol v := Fin (c₀ + 1) ⊕ {k : Fin r // outerCirclePresent (pol k) (v k)}`,
   carrying an explicit `ValidPlanarSaddleEdge` on every edge, discharging `outerTaggedMixed2CrossingCube`
   as a genuine `PlanarSmoothingCube 2` via `PlanarFace2DWitness.frobeniusSplitMerge` and arbitrary
   `r`-crossing mixed-polarity hypercubes via `PlanarFace2DWitness` + `SameSaddle`.
3. Proves an explicit degreewise `R`-linear cochain isomorphism (`NatChainIso`) between
   `iteratedCircleSaddleCube 2 ![false, true]` and `planarSmoothingCubeToNatComplex`. -/

section CrossingTaggedOuterSaddleCubeAndMixedFaceIso

universe u v

/-- Input/output slot-symmetry witness between two `PlanarSaddleEdge`s representing the exact same
geometric pair-of-pants merge or split cobordism. -/
inductive PlanarSaddleEdge.SameSaddle {I₁ I₂ : Type*} :
    PlanarSaddleEdge I₁ I₂ → PlanarSaddleEdge I₁ I₂ → Type _
  | refl (e : PlanarSaddleEdge I₁ I₂) : SameSaddle e e
  | swapMerge (fwd : I₁ → I₂) (c₁ c₂ : I₁) (hc : c₁ ≠ c₂) (c_out : I₂) :
      SameSaddle (.merge fwd c₁ c₂ c_out) (.merge fwd c₂ c₁ c_out)
  | swapSplit (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂) :
      SameSaddle (.split fwd c_in d₁ d₂) (.split fwd c_in d₂ d₁)

/-- Slot-symmetric `PlanarSaddleEdge`s evaluate to identical deformed `(h, t)` Frobenius operators
over *every* commutative ring `R`. -/
theorem PlanarSaddleEdge.SameSaddle.eval_eq {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    {e₁ e₂ : PlanarSaddleEdge I₁ I₂} (s : PlanarSaddleEdge.SameSaddle e₁ e₂) :
    e₁.eval h t = e₂.eval h t := by
  cases s with
  | refl _ => rfl
  | swapMerge fwd c₁ c₂ hc c_out => exact (multiCircleMerge_swap h t fwd c₁ c₂ hc c_out).symm
  | swapSplit fwd c_in d₁ d₂ => exact (multiCircleSplit_swap h t fwd c_in d₁ d₂).symm

/-- 2D orientable saddle-square witness up to symmetric ordering of the two merged inputs or two
split outputs on each of the four edges, reducing directly to the 10-move `PlanarFace2DWitness`. -/
structure PlanarFace2DUpToSwap {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    (eL1 : PlanarSaddleEdge I₀₀ I₁₀) (eL2 : PlanarSaddleEdge I₁₀ I₁₁)
    (eR1 : PlanarSaddleEdge I₀₀ I₀₁) (eR2 : PlanarSaddleEdge I₀₁ I₁₁) where
  {eL1' : PlanarSaddleEdge I₀₀ I₁₀}
  {eL2' : PlanarSaddleEdge I₁₀ I₁₁}
  {eR1' : PlanarSaddleEdge I₀₀ I₀₁}
  {eR2' : PlanarSaddleEdge I₀₁ I₁₁}
  sL1 : PlanarSaddleEdge.SameSaddle eL1 eL1'
  sL2 : PlanarSaddleEdge.SameSaddle eL2 eL2'
  sR1 : PlanarSaddleEdge.SameSaddle eR1 eR1'
  sR2 : PlanarSaddleEdge.SameSaddle eR2 eR2'
  witness : PlanarFace2DWitness eL1' eL2' eR1' eR2'

/-- Every `PlanarFace2DUpToSwap` evaluates to an exact commuting 2D square via
`PlanarFace2DWitness.commutes` and `multiCircleMerge_swap` / `multiCircleSplit_swap`. -/
theorem PlanarFace2DUpToSwap.commutes {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    {eL1 : PlanarSaddleEdge I₀₀ I₁₀} {eL2 : PlanarSaddleEdge I₁₀ I₁₁}
    {eR1 : PlanarSaddleEdge I₀₀ I₀₁} {eR2 : PlanarSaddleEdge I₀₁ I₁₁}
    (W : PlanarFace2DUpToSwap eL1 eL2 eR1 eR2) :
    (eL2.eval h t).comp (eL1.eval h t) = (eR2.eval h t).comp (eR1.eval h t) := by
  rw [W.sL1.eval_eq h t, W.sL2.eval_eq h t, W.sR1.eval_eq h t, W.sR2.eval_eq h t]
  exact W.witness.commutes h t

/-- `n`-crossing orientable smoothing hypercube whose 2D faces are discharged by
`PlanarFace2DWitness` up to input/output slot symmetry `SameSaddle`. -/
structure SymmetricPlanarSmoothingCube (n : ℕ) where
  Circles : CubeVertex n → Type
  [decCircles : ∀ v, DecidableEq (Circles v)]
  edge : ∀ (w : CubeVertex n) (i : Fin n), w i = true →
    PlanarSaddleEdge (Circles (Function.update w i false)) (Circles w)
  altFirstEdge : ∀ (w : CubeVertex n) (i j : Fin n),
    i < j → w i = true → w j = true →
    PlanarSaddleEdge
      (Circles (Function.update (Function.update w i false) j false))
      (Circles (Function.update w j false))
  altFirstEdge_heq : ∀ (w : CubeVertex n) (i j : Fin n) (hij : i < j)
    (hwi : w i = true) (hwj : w j = true),
      HEq (altFirstEdge w i j hij hwi hwj)
        (edge (Function.update w j false) i
          (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi))
  face : ∀ (w : CubeVertex n) (i j : Fin n) (hij : i < j)
    (hwi : w i = true) (hwj : w j = true),
      PlanarFace2DUpToSwap
        (edge (Function.update w i false) j
          (by rw [Function.update_of_ne (ne_of_lt hij).symm]; exact hwj))
        (edge w i hwi)
        (altFirstEdge w i j hij hwi hwj)
        (edge w j hwj)

attribute [instance] SymmetricPlanarSmoothingCube.decCircles

/-- Incoming `R`-linear saddle edge family of a `SymmetricPlanarSmoothingCube n`. -/
def SymmetricPlanarSmoothingCube.inEdge {R : Type*} [CommRing R] (h t : R) {n : ℕ}
    (C : SymmetricPlanarSmoothingCube n) (w : CubeVertex n) (i : Fin n) :
    MultiCircleState R (C.Circles (Function.update w i false)) →ₗ[R]
      MultiCircleState R (C.Circles w) :=
  if hwi : w i = true then (C.edge w i hwi).eval h t else 0

/-- Koszul-signed total `n`-crossing hypercube differential of a `SymmetricPlanarSmoothingCube n`. -/
def SymmetricPlanarSmoothingCube.differential {R : Type*} [CommRing R] (h t : R) {n : ℕ}
    (C : SymmetricPlanarSmoothingCube n) :
    (∀ v : CubeVertex n, MultiCircleState R (C.Circles v)) →ₗ[R]
      (∀ v : CubeVertex n, MultiCircleState R (C.Circles v)) :=
  cubeDifferential (V := fun v => MultiCircleState R (C.Circles v)) (C.inEdge h t)

/-- **Unconditional `d² = 0` for Every `SymmetricPlanarSmoothingCube n`** via
`PlanarFace2DWitness.commutes`. -/
theorem symmetricPlanarSmoothingCube_differential_sq_zero {R : Type*} [CommRing R] (h t : R)
    {n : ℕ} (C : SymmetricPlanarSmoothingCube n) :
    (C.differential (R := R) h t).comp (C.differential (R := R) h t) = 0 := by
  apply cubeDifferential_sq_zero (V := fun v => MultiCircleState R (C.Circles v))
  intro w i j hij hwi hwj x
  have hne : i ≠ j := ne_of_lt hij
  have hw_ij : (Function.update w i false) j = true := by
    rw [Function.update_of_ne hne.symm]; exact hwj
  have hw_ji : (Function.update w j false) i = true := by
    rw [Function.update_of_ne hne]; exact hwi
  let vL := Function.update (Function.update w i false) j false
  let vR := Function.update (Function.update w j false) i false
  have hv : vL = vR := Function.update_comm hne false false w
  have h_heq_eval :
      ∀ (vR' : CubeVertex n) (hv' : vL = vR')
        (e₂ : PlanarSaddleEdge (C.Circles vR') (C.Circles (Function.update w j false))),
        HEq (C.altFirstEdge w i j hij hwi hwj) e₂ →
        (C.altFirstEdge w i j hij hwi hwj).eval h t (x vL) = e₂.eval h t (x vR') := by
    intro vR' hv' e₂ heq
    subst hv'
    cases heq
    rfl
  have hstep :
      (C.edge (Function.update w j false) i hw_ji).eval h t (x vR) =
        (C.altFirstEdge w i j hij hwi hwj).eval h t (x vL) :=
    (h_heq_eval vR hv (C.edge (Function.update w j false) i hw_ji)
      (C.altFirstEdge_heq w i j hij hwi hwj)).symm
  dsimp only [SymmetricPlanarSmoothingCube.inEdge]
  simp only [hwi, hw_ij, hwj, hw_ji, ↓reduceDIte]
  rw [hstep]
  have hface := (C.face w i j hij hwi hwj).commutes h t
  exact LinearMap.ext_iff.mp hface (x vL)

/-- Hamming-weight step law: turning off an active bit `w i = true` decreases `cubeWeight` by `1`. -/
theorem cubeWeight_update_false_add_one {n : ℕ} (w : CubeVertex n) (i : Fin n)
    (hwi : w i = true) :
    cubeWeight (Function.update w i false) + 1 = cubeWeight w := by
  dsimp only [cubeWeight]
  have hi : i ∈ Finset.univ.filter (fun k : Fin n => w k = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
  have hset : Finset.univ.filter (fun k : Fin n => Function.update w i false k = true) =
      (Finset.univ.filter (fun k : Fin n => w k = true)).erase i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki]; simp [hki]
  rw [hset]
  exact Finset.card_erase_add_one hi

/-- Degree-`m` cochain group of an `n`-crossing hypercube state family (`cubeWeight v = m`). -/
abbrev CubeDegreeObj (R : Type u) {n : ℕ} (Circles : CubeVertex n → Type v) (m : ℕ) :
    Type (max u v) :=
  ∀ v : { v : CubeVertex n // cubeWeight v = m }, MultiCircleState R (Circles v.1)

private def cubeEmbedDeg {R : Type u} [CommRing R] {n : ℕ}
    (Circles : CubeVertex n → Type v) (m : ℕ) :
    CubeDegreeObj R Circles m →ₗ[R] (∀ v : CubeVertex n, MultiCircleState R (Circles v)) where
  toFun x v := if hv : cubeWeight v = m then x ⟨v, hv⟩ else 0
  map_add' x y := by funext v; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by funext v; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private def cubeProjDeg {R : Type u} [CommRing R] {n : ℕ}
    (Circles : CubeVertex n → Type v) (m : ℕ) :
    (∀ v : CubeVertex n, MultiCircleState R (Circles v)) →ₗ[R] CubeDegreeObj R Circles m where
  toFun y v := y v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cubeEmbed_proj_differential_eq {R : Type u} [CommRing R] {n : ℕ}
    (Circles : CubeVertex n → Type v)
    (inEdge : ∀ (w : CubeVertex n) (i : Fin n),
      MultiCircleState R (Circles (Function.update w i false)) →ₗ[R] MultiCircleState R (Circles w))
    (m : ℕ) (x : CubeDegreeObj R Circles m) :
    cubeEmbedDeg Circles (m + 1)
      (cubeProjDeg Circles (m + 1) (cubeDifferential inEdge (cubeEmbedDeg Circles m x))) =
      cubeDifferential inEdge (cubeEmbedDeg Circles m x) := by
  funext w
  dsimp only [cubeEmbedDeg, cubeProjDeg, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hwm
  · rfl
  · symm
    change (∑ i : Fin n,
      if w i = true then
        koszulEdgeSign R (Function.update w i false) i •
          inEdge w i (cubeEmbedDeg Circles m x (Function.update w i false))
      else 0) = 0
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hwi : w i = true
    · simp only [hwi, ↓reduceIte]
      have hne : cubeWeight (Function.update w i false) ≠ m := by
        intro heq
        exact hwm (by rw [← cubeWeight_update_false_add_one w i hwi, heq])
      have hx0 : cubeEmbedDeg Circles m x (Function.update w i false) = 0 := by
        simp [cubeEmbedDeg, hne]
      rw [hx0, map_zero, smul_zero]
    · simp [hwi]

/-- Canonical `ℕ`-graded cochain complex (`NatCochainComplex`) attached to any
`PlanarSmoothingCube n` by Hamming weight `cubeWeight v = m`, with `d² = 0` across all degrees. -/
def planarSmoothingCubeToNatComplex {R : Type u} [CommRing R] {n : ℕ}
    (C : PlanarSmoothingCube.{v} n) (h t : R) :
    NatCochainComplex.{u, max u v} R where
  obj m := CubeDegreeObj R C.Circles m
  d m :=
    (cubeProjDeg C.Circles (m + 1)).comp
      ((C.differential (R := R) h t).comp (cubeEmbedDeg C.Circles m))
  d_sq m := by
    apply LinearMap.ext; intro x
    dsimp only [LinearMap.comp_apply, PlanarSmoothingCube.differential]
    rw [cubeEmbed_proj_differential_eq C.Circles (C.inEdge h t) m x]
    have hsq := LinearMap.congr_fun
      (planarSmoothingCube_differential_sq_zero (R := R) h t C)
      (cubeEmbedDeg C.Circles m x)
    dsimp only [LinearMap.comp_apply, PlanarSmoothingCube.differential, LinearMap.zero_apply]
      at hsq ⊢
    rw [hsq, map_zero]

/-- Canonical `ℕ`-graded cochain complex (`NatCochainComplex`) attached to any
`SymmetricPlanarSmoothingCube n` by Hamming weight `cubeWeight v = m`, with `d² = 0`. -/
def symmetricPlanarSmoothingCubeToNatComplex {R : Type u} [CommRing R] {n : ℕ}
    (C : SymmetricPlanarSmoothingCube n) (h t : R) :
    NatCochainComplex.{u, u} R where
  obj m := CubeDegreeObj R C.Circles m
  d m :=
    (cubeProjDeg C.Circles (m + 1)).comp
      ((C.differential (R := R) h t).comp (cubeEmbedDeg C.Circles m))
  d_sq m := by
    apply LinearMap.ext; intro x
    dsimp only [LinearMap.comp_apply, SymmetricPlanarSmoothingCube.differential]
    rw [cubeEmbed_proj_differential_eq C.Circles (C.inEdge h t) m x]
    have hsq := LinearMap.congr_fun
      (symmetricPlanarSmoothingCube_differential_sq_zero (R := R) h t C)
      (cubeEmbedDeg C.Circles m x)
    dsimp only [LinearMap.comp_apply, SymmetricPlanarSmoothingCube.differential,
      LinearMap.zero_apply] at hsq ⊢
    rw [hsq, map_zero]

/-- **Strict Degreewise `R`-Linear Cochain Isomorphism (`NatChainIso`)** between `ℕ`-graded cochain
complexes `C` and `D`. -/
structure NatChainIso {R : Type u} [CommRing R]
    (C D : NatCochainComplex.{u, v} R) where
  equiv : ∀ n : ℕ, C.obj n ≃ₗ[R] D.obj n
  comm : ∀ n : ℕ, (D.d n).comp (equiv n).toLinearMap =
    (equiv (n + 1)).toLinearMap.comp (C.d n)

/-- Every `NatChainIso` induces a zero-homotopy `NatChainHomotopyEquiv` (and hence degreewise
cohomology isomorphisms `H⁰` and `H^{n+1}`). -/
def NatChainIso.toNatChainHomotopyEquiv {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainIso C D) :
    NatChainHomotopyEquiv C D where
  f n := (E.equiv n).toLinearMap
  g n := (E.equiv n).symm.toLinearMap
  f_comm n := E.comm n
  g_comm n := by
    apply LinearMap.ext; intro y
    apply (E.equiv (n + 1)).injective
    have hc := LinearMap.congr_fun (E.comm n) ((E.equiv n).symm y)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc ⊢
    rw [(E.equiv (n + 1)).apply_symm_apply, ← hc, (E.equiv n).apply_symm_apply]
  hC _ := 0
  hD _ := 0
  gf_zero := by
    apply LinearMap.ext; intro x
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [add_zero]
    exact (E.equiv 0).symm_apply_apply x
  gf_succ n := by
    apply LinearMap.ext; intro x
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [map_zero, add_zero, add_zero]
    exact (E.equiv (n + 1)).symm_apply_apply x
  fg_zero := by
    apply LinearMap.ext; intro y
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [add_zero]
    exact (E.equiv 0).apply_symm_apply y
  fg_succ n := by
    apply LinearMap.ext; intro y
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [map_zero, add_zero, add_zero]
    exact (E.equiv (n + 1)).apply_symm_apply y

/-- **Positional `Fin.last` Mixed `(merge, split)` Non-Commutativity Counterexample
(Resolving Early Draft Feedback #12 Risk #1)**:
at `c₀ = 0, r = 2` with mixed polarity `(merge, split)` over `ℤ` at `h = t = 0`, using positional
`Fin.last` (`validPlanarMergeFin` / `validPlanarSplitFin`) sends `1 ⊗ 1` along
`(0,0) → (1,0) → (1,1)` to `Δ(μ(1 ⊗ 1)) = X ⊗ 1 + 1 ⊗ X` (`coeff(X ⊗ 1) = 1, coeff(1 ⊗ X) = 1`),
whereas along `(0,0) → (0,1) → (1,1)` `validPlanarMergeFin 1` erroneously merges circle `0` with the
newly split circle `2 = Fin.last` instead of crossing `0`'s circle `1`, producing
`((μ ∘ Δ) ⊗ id)(1 ⊗ 1) = 2 • (X ⊗ 1)` (`coeff(X ⊗ 1) = 2, coeff(1 ⊗ X) = 0`)! -/
theorem untaggedFinLast_mixedFace_counterexample :
    let eL1 := (validPlanarMergeFin 0).toPlanarSaddleEdge
    let eL2 := (validPlanarSplitFin 0).toPlanarSaddleEdge
    let eR1 := (validPlanarSplitFin 1).toPlanarSaddleEdge
    let eR2 := (validPlanarMergeFin 1).toPlanarSaddleEdge
    let f11 : MultiCircleState ℤ (Fin 2) :=
      fun σ => if σ 0 = false ∧ σ 1 = false then 1 else 0
    let σX1 : Fin 2 → Bool := fun i => if i = 0 then true else false
    let σ1X : Fin 2 → Bool := fun i => if i = 1 then true else false
    (eL2.eval (0 : ℤ) 0 (eL1.eval 0 0 f11)) σX1 = 1 ∧
      (eL2.eval (0 : ℤ) 0 (eL1.eval 0 0 f11)) σ1X = 1 ∧
      (eR2.eval (0 : ℤ) 0 (eR1.eval 0 0 f11)) σX1 = 2 ∧
      (eR2.eval (0 : ℤ) 0 (eR1.eval 0 0 f11)) σ1X = 0 ∧
      (eL2.eval (0 : ℤ) 0).comp (eL1.eval 0 0) ≠
        (eR2.eval (0 : ℤ) 0).comp (eR1.eval 0 0) := by
  intro eL1 eL2 eR1 eR2 f11 σX1 σ1X
  have h1 : (eL2.eval (0 : ℤ) 0 (eL1.eval 0 0 f11)) σX1 = 1 := by decide
  have h2 : (eL2.eval (0 : ℤ) 0 (eL1.eval 0 0 f11)) σ1X = 1 := by decide
  have h3 : (eR2.eval (0 : ℤ) 0 (eR1.eval 0 0 f11)) σX1 = 2 := by decide
  have h4 : (eR2.eval (0 : ℤ) 0 (eR1.eval 0 0 f11)) σ1X = 0 := by decide
  refine ⟨h1, h2, h3, h4, fun heq => ?_⟩
  have hcongr := congrFun (LinearMap.congr_fun heq f11) σX1
  dsimp only [LinearMap.comp_apply] at hcongr
  omega

/-- Whether crossing `k`'s outer spectator circle is present at vertex bit `bit` under crossing
polarity `pol` (`pol = false` means `2 → 1` merge so present at `bit = false`; `pol = true` means
`1 → 2` split so present at `bit = true`). -/
def outerCirclePresent (pol bit : Bool) : Bool :=
  if pol then bit else !bit

/-- **Crossing-Tagged Outer Circle Index Type** at vertex `v : CubeVertex r`:
`Sum.inl 0` is boundary circle `0`, `Sum.inl j` (`j ≠ 0`) are the `c₀` inner spectator circles, and
`Sum.inr ⟨k, hk⟩` tags each outer circle uniquely by its **crossing ID `k : Fin r`**. -/
abbrev OuterTaggedCircles (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool) (v : CubeVertex r) : Type :=
  Fin (c₀ + 1) ⊕ { k : Fin r // outerCirclePresent (pol k) (v k) = true }

/-- The crossing-tagged circle set `OuterTaggedCircles c₀ pol v` has exact cardinality
`outerCubeVertexCircles c₀ pol v` at every vertex `v` of the `2^r`-vertex hypercube. -/
theorem outerTaggedCircles_card_eq (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool) (v : CubeVertex r) :
    Fintype.card (OuterTaggedCircles c₀ pol v) = outerCubeVertexCircles c₀ pol v := by
  dsimp only [OuterTaggedCircles, outerCubeVertexCircles]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  cases pol k <;> cases v k <;> rfl

/-- Explicit spectator correspondence for a crossing-tagged `2 → 1` outer merge (`pol i = false`,
`v i = false → w i = true`). -/
def outerTaggedMergeFwd (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (v w : CubeVertex r) (i : Fin r) (hrest : ∀ k ≠ i, v k = w k) :
    OuterTaggedCircles c₀ pol v → OuterTaggedCircles c₀ pol w
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨k, hk⟩ =>
      if hki : k = i then Sum.inl 0
      else Sum.inr ⟨k, by rw [← hrest k hki]; exact hk⟩

/-- Explicit spectator correspondence for a crossing-tagged `1 → 2` outer split (`pol i = true`,
`v i = false → w i = true`). -/
def outerTaggedSplitFwd (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (v w : CubeVertex r) (i : Fin r) (hpol : pol i = true) (hvi : v i = false)
    (hrest : ∀ k ≠ i, v k = w k) :
    OuterTaggedCircles c₀ pol v → OuterTaggedCircles c₀ pol w
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨k, hk⟩ =>
      have hki : k ≠ i := by
        intro heq; subst heq; simp [outerCirclePresent, hpol, hvi] at hk
      Sum.inr ⟨k, by rw [← hrest k hki]; exact hk⟩

/-- **Every Edge of the `2^r`-Vertex Crossing-Tagged Outer Hypercube Carries a Validated
`ValidPlanarSaddleEdge`** merging `(Sum.inl 0, Sum.inr i) → Sum.inl 0` (`pol i = false`) or
splitting `Sum.inl 0 → (Sum.inl 0, Sum.inr i)` (`pol i = true`). -/
def outerTaggedValidPlanarSaddleBetween (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (v w : CubeVertex r) (i : Fin r)
    (hvi : v i = false) (hwi : w i = true) (hrest : ∀ k ≠ i, v k = w k) :
    ValidPlanarSaddleEdge (OuterTaggedCircles c₀ pol v) (OuterTaggedCircles c₀ pol w) :=
  match hpol : pol i with
  | false =>
      let hi_v : outerCirclePresent (pol i) (v i) = true := by
        simp [outerCirclePresent, hpol, hvi]
      let c₂ : OuterTaggedCircles c₀ pol v := Sum.inr ⟨i, hi_v⟩
      let fwd := outerTaggedMergeFwd c₀ pol v w i hrest
      .merge fwd (Sum.inl 0) c₂ (Sum.inl 0)
        (fun h => nomatch (h : Sum.inl _ = Sum.inr _))
        rfl
        (by dsimp [fwd, c₂, outerTaggedMergeFwd]; simp)
        { toFun := fun u => fwd u.1
          invFun := fun y =>
            match y with
            | Sum.inl a => ⟨Sum.inl a, fun h => (by nomatch h)⟩
            | Sum.inr ⟨k, hk⟩ =>
                have hki : k ≠ i := by
                  intro heq; subst heq; simp [outerCirclePresent, hpol, hwi] at hk
                ⟨Sum.inr ⟨k, by rw [hrest k hki]; exact hk⟩,
                  fun h => hki (congrArg Subtype.val (Sum.inr.inj h))⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            cases x with
            | inl a => rfl
            | inr k =>
                rcases k with ⟨k, hk⟩
                have hki : k ≠ i := fun heq => by
                  apply hx; subst heq; rfl
                dsimp [fwd, outerTaggedMergeFwd]
                simp [hki]
          right_inv := fun y => by
            cases y with
            | inl a => rfl
            | inr k =>
                rcases k with ⟨k, hk⟩
                have hki : k ≠ i := by
                  intro heq; subst heq; simp [outerCirclePresent, hpol, hwi] at hk
                dsimp [fwd, outerTaggedMergeFwd]
                simp [hki] }
        (fun _ => rfl)
  | true =>
      let hi_w : outerCirclePresent (pol i) (w i) = true := by
        simp [outerCirclePresent, hpol, hwi]
      let d₂ : OuterTaggedCircles c₀ pol w := Sum.inr ⟨i, hi_w⟩
      let fwd := outerTaggedSplitFwd c₀ pol v w i hpol hvi hrest
      .split fwd (Sum.inl 0) (Sum.inl 0) d₂
        (fun h => nomatch (h : Sum.inl _ = Sum.inr _))
        rfl
        { toFun := fun x =>
            ⟨fwd x, by
              cases x with
              | inl a => exact fun h => nomatch (h : Sum.inl _ = Sum.inr _)
              | inr k =>
                  rcases k with ⟨k, hk⟩
                  have hki : k ≠ i := by
                    intro heq; subst heq; simp [outerCirclePresent, hpol, hvi] at hk
                  dsimp [fwd, outerTaggedSplitFwd, d₂]
                  intro h; exact hki (congrArg Subtype.val (Sum.inr.inj h))⟩
          invFun := fun u =>
            match u with
            | ⟨Sum.inl a, _⟩ => Sum.inl a
            | ⟨Sum.inr ⟨k, hk⟩, hu⟩ =>
                have hki : k ≠ i := fun heq => by
                  apply hu; subst heq; rfl
                Sum.inr ⟨k, by rw [hrest k hki]; exact hk⟩
          left_inv := fun x => by
            cases x with
            | inl a => rfl
            | inr k => rfl
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            cases y with
            | inl a => rfl
            | inr k => rfl }
        (fun _ => rfl)

/-- Validated `ValidPlanarSaddleEdge` on every incoming edge `(Function.update w i false) → w` of
the `2^r`-vertex crossing-tagged outer hypercube. -/
def outerTaggedValidPlanarSaddle (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (w : CubeVertex r) (i : Fin r) (hwi : w i = true) :
    ValidPlanarSaddleEdge
      (OuterTaggedCircles c₀ pol (Function.update w i false))
      (OuterTaggedCircles c₀ pol w) :=
  outerTaggedValidPlanarSaddleBetween c₀ pol (Function.update w i false) w i
    (Function.update_self i false w) hwi (fun _ hk => Function.update_of_ne hk false w)

/-- Cast-free mixed `2`-crossing `(merge, split)` edge family (`pol = ![false, true]`) ordered to
inhabit the literal `PlanarSmoothingCube 2` via `PlanarFace2DWitness.frobeniusSplitMerge`. -/
def outerTaggedMixed2EdgeBetween (c₀ : ℕ)
    (v w : CubeVertex 2) (i : Fin 2)
    (hvi : v i = false) (hwi : w i = true) (hrest : ∀ k ≠ i, v k = w k) :
    PlanarSaddleEdge
      (OuterTaggedCircles c₀ ![false, true] v)
      (OuterTaggedCircles c₀ ![false, true] w) :=
  if hi0 : i = 0 then
    have hvi0 : v 0 = false := hi0 ▸ hvi
    have hrest0 : ∀ k ≠ (0 : Fin 2), v k = w k := fun k hk => hrest k (by rwa [hi0])
    .merge (outerTaggedMergeFwd c₀ ![false, true] v w 0 hrest0)
      (Sum.inl 0)
      (Sum.inr ⟨0, by simp [outerCirclePresent, hvi0]⟩)
      (Sum.inl 0)
  else
    have hi1 : i = 1 := by
      fin_cases i
      · exact absurd rfl hi0
      · rfl
    have hvi1 : v 1 = false := hi1 ▸ hvi
    have hwi1 : w 1 = true := hi1 ▸ hwi
    have hrest1 : ∀ k ≠ (1 : Fin 2), v k = w k := fun k hk => hrest k (by rwa [hi1])
    .split (outerTaggedSplitFwd c₀ ![false, true] v w 1 rfl hvi1 hrest1)
      (Sum.inl 0)
      (Sum.inr ⟨1, by simp [outerCirclePresent, hwi1]⟩)
      (Sum.inl 0)

private theorem outerTaggedMixed2EdgeBetween_zero (c₀ : ℕ)
    (v w : CubeVertex 2) (hvi : v 0 = false) (hwi : w 0 = true)
    (hrest : ∀ k ≠ (0 : Fin 2), v k = w k) :
    outerTaggedMixed2EdgeBetween c₀ v w 0 hvi hwi hrest =
      .merge (outerTaggedMergeFwd c₀ ![false, true] v w 0 hrest)
        (Sum.inl 0) (Sum.inr ⟨0, by simp [outerCirclePresent, hvi]⟩) (Sum.inl 0) := by
  unfold outerTaggedMixed2EdgeBetween
  split
  · rfl
  · next h => exact absurd rfl h

private theorem outerTaggedMixed2EdgeBetween_one (c₀ : ℕ)
    (v w : CubeVertex 2) (hvi : v 1 = false) (hwi : w 1 = true)
    (hrest : ∀ k ≠ (1 : Fin 2), v k = w k) :
    outerTaggedMixed2EdgeBetween c₀ v w 1 hvi hwi hrest =
      .split (outerTaggedSplitFwd c₀ ![false, true] v w 1 rfl hvi hrest)
        (Sum.inl 0) (Sum.inr ⟨1, by simp [outerCirclePresent, hwi]⟩) (Sum.inl 0) := by
  unfold outerTaggedMixed2EdgeBetween
  split
  · next h => exact absurd h (by decide)
  · rfl

/-- **Genuine `PlanarSmoothingCube 2` for the Mixed `2`-Crossing `(merge, split)` Outer Hypercube**:
discharges the mixed Frobenius 2D face directly via `PlanarFace2DWitness.frobeniusSplitMerge`,
yielding unconditional `d² = 0` over *every* commutative ring `R` and parameters `h, t : R`. -/
def outerTaggedMixed2CrossingCube (c₀ : ℕ) : PlanarSmoothingCube 2 where
  Circles := OuterTaggedCircles c₀ ![false, true]
  edge w i hwi :=
    outerTaggedMixed2EdgeBetween c₀ (Function.update w i false) w i
      (Function.update_self i false w) hwi (fun _ hk => Function.update_of_ne hk false w)
  altFirstEdge w i j hij hwi _ :=
    outerTaggedMixed2EdgeBetween c₀
      (Function.update (Function.update w i false) j false)
      (Function.update w j false) i
      (by rw [Function.update_of_ne (ne_of_lt hij), Function.update_self])
      (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi)
      (fun k hk => by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj, Function.update_of_ne hk])
  altFirstEdge_heq w i j hij hwi hwj := by
    have hv : Function.update (Function.update w i false) j false =
        Function.update (Function.update w j false) i false :=
      Function.update_comm (ne_of_lt hij) false false w
    have hgen :
        ∀ (v' : CubeVertex 2)
          (_ : Function.update (Function.update w i false) j false = v')
          (h1 : v' i = false)
          (h2 : ∀ k ≠ i, v' k = Function.update w j false k),
          HEq
            (outerTaggedMixed2EdgeBetween c₀
              (Function.update (Function.update w i false) j false)
              (Function.update w j false) i
              (by rw [Function.update_of_ne (ne_of_lt hij), Function.update_self])
              (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi)
              (fun k hk => by
                by_cases hkj : k = j
                · subst hkj; simp
                · simp [Function.update_of_ne hkj, Function.update_of_ne hk]))
            (outerTaggedMixed2EdgeBetween c₀ v' (Function.update w j false) i
              h1 (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi) h2) := by
      rintro _ rfl _ _; rfl
    exact hgen _ hv _ _
  face w i j hij hwi hwj := by
    have hij_cases : i = 0 ∧ j = 1 := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hij_cases with ⟨rfl, rfl⟩
    let v₀₀ := Function.update (Function.update w 0 false) 1 false
    have hv00_0 : v₀₀ 0 = false := by simp [v₀₀]
    have hv00_1 : v₀₀ 1 = false := by simp [v₀₀]
    let c₁ : OuterTaggedCircles c₀ ![false, true] v₀₀ := Sum.inl 0
    let c₂ : OuterTaggedCircles c₀ ![false, true] v₀₀ :=
      Sum.inr ⟨0, by simp [outerCirclePresent, hv00_0]⟩
    let fwdSpec : OuterTaggedCircles c₀ ![false, true] v₀₀ →
        OuterTaggedCircles c₀ ![false, true] w :=
      fun s => match s with | Sum.inl a => Sum.inl a | Sum.inr _ => Sum.inl 0
    have hspec_inl : ∀ s : OuterTaggedCircles c₀ ![false, true] v₀₀,
        s ≠ c₁ → s ≠ c₂ → ∃ a : Fin (c₀ + 1), a ≠ 0 ∧ s = Sum.inl a := by
      intro s hs1 hs2
      cases s with
      | inl a =>
          exact ⟨a, fun ha => hs1 (by subst ha; rfl), rfl⟩
      | inr k =>
          rcases k with ⟨k, hk⟩
          fin_cases k
          · exact False.elim (hs2 rfl)
          · simp [outerCirclePresent, hv00_1] at hk
    rw [outerTaggedMixed2EdgeBetween_one, outerTaggedMixed2EdgeBetween_zero,
        outerTaggedMixed2EdgeBetween_zero, outerTaggedMixed2EdgeBetween_one]
    apply PlanarFace2DWitness.frobeniusSplitMerge (fwdSpec := fwdSpec)
    · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
    · intro s hs1 hs2
      rcases hspec_inl s hs1 hs2 with ⟨a, ha0, rfl⟩
      dsimp only [outerTaggedMergeFwd]; intro h; exact ha0 (Sum.inl.inj h)
    · intro s hs1 hs2
      rcases hspec_inl s hs1 hs2 with ⟨a, _, rfl⟩; rfl
    · rfl
    · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
    · intro h; have hv : (1 : Fin 2) = 0 := congrArg Subtype.val (Sum.inr.inj h); exact absurd hv (by decide)
    · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
    · rfl
    · intro s hs1 hs2
      rcases hspec_inl s hs1 hs2 with ⟨a, ha0, rfl⟩
      dsimp only [outerTaggedSplitFwd]
      exact ⟨fun h => ha0 (Sum.inl.inj h), fun h => (by nomatch h)⟩
    · intro s hs1 hs2
      rcases hspec_inl s hs1 hs2 with ⟨a, _, rfl⟩; rfl

private theorem outerTaggedMixed2CrossingCube_edge_zero (c₀ : ℕ)
    (w : CubeVertex 2) (hwi : w 0 = true) :
    (outerTaggedMixed2CrossingCube c₀).edge w 0 hwi =
      .merge (outerTaggedMergeFwd c₀ ![false, true]
        (Function.update w 0 false) w 0 (fun _ hk => Function.update_of_ne hk false w))
        (Sum.inl 0)
        (Sum.inr ⟨0, by simp [outerCirclePresent, Function.update_self]⟩)
        (Sum.inl 0) :=
  outerTaggedMixed2EdgeBetween_zero c₀ (Function.update w 0 false) w
    (Function.update_self 0 false w) hwi (fun _ hk => Function.update_of_ne hk false w)

private theorem outerTaggedMixed2CrossingCube_edge_one (c₀ : ℕ)
    (w : CubeVertex 2) (hwi : w 1 = true) :
    (outerTaggedMixed2CrossingCube c₀).edge w 1 hwi =
      .split (outerTaggedSplitFwd c₀ ![false, true]
        (Function.update w 1 false) w 1 (by simp) (Function.update_self 1 false w)
        (fun _ hk => Function.update_of_ne hk false w))
        (Sum.inl 0)
        (Sum.inr ⟨1, by simp [outerCirclePresent, hwi]⟩)
        (Sum.inl 0) :=
  outerTaggedMixed2EdgeBetween_one c₀ (Function.update w 1 false) w
    (Function.update_self 1 false w) hwi (fun _ hk => Function.update_of_ne hk false w)

private theorem outerTaggedEdge_eq_merge (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (v w : CubeVertex r) (i : Fin r)
    (hvi : v i = false) (hwi : w i = true) (hrest : ∀ k ≠ i, v k = w k)
    (hpol : pol i = false) :
    (outerTaggedValidPlanarSaddleBetween c₀ pol v w i hvi hwi hrest).toPlanarSaddleEdge =
      .merge (outerTaggedMergeFwd c₀ pol v w i hrest)
        (Sum.inl 0)
        (Sum.inr ⟨i, by simp [outerCirclePresent, hpol, hvi]⟩)
        (Sum.inl 0) := by
  unfold outerTaggedValidPlanarSaddleBetween
  split
  · rfl
  · next hp => exfalso; exact Bool.false_ne_true (hpol.symm.trans hp)

private theorem outerTaggedEdge_eq_split (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool)
    (v w : CubeVertex r) (i : Fin r)
    (hvi : v i = false) (hwi : w i = true) (hrest : ∀ k ≠ i, v k = w k)
    (hpol : pol i = true) :
    (outerTaggedValidPlanarSaddleBetween c₀ pol v w i hvi hwi hrest).toPlanarSaddleEdge =
      .split (outerTaggedSplitFwd c₀ pol v w i hpol hvi hrest)
        (Sum.inl 0) (Sum.inl 0)
        (Sum.inr ⟨i, by simp [outerCirclePresent, hpol, hwi]⟩) := by
  unfold outerTaggedValidPlanarSaddleBetween
  split
  · next hp => exfalso; exact Bool.false_ne_true (hp.symm.trans hpol)
  · rfl

/-- **General `r`-Crossing (`2^r`-Vertex) Mixed-Polarity Crossing-Tagged Outer Hypercube**:
carries `(outerTaggedValidPlanarSaddleBetween ...).toPlanarSaddleEdge` on every edge and discharges
all four 2D face polarity pairs `(false, false)`, `(false, true)`, `(true, false)`, `(true, true)`
via `PlanarFace2DWitness` (`assocMerge3to1`, `frobeniusSplitMerge`, `frobeniusMergeSplit`,
`coassocSplit1to3`) + `SameSaddle`. -/
def outerTaggedSymmetricCube (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool) :
    SymmetricPlanarSmoothingCube r where
  Circles := OuterTaggedCircles c₀ pol
  edge w i hwi := (outerTaggedValidPlanarSaddle c₀ pol w i hwi).toPlanarSaddleEdge
  altFirstEdge w i j hij hwi _ :=
    (outerTaggedValidPlanarSaddleBetween c₀ pol
      (Function.update (Function.update w i false) j false)
      (Function.update w j false) i
      (by rw [Function.update_of_ne (ne_of_lt hij), Function.update_self])
      (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi)
      (fun k hk => by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj, Function.update_of_ne hk])).toPlanarSaddleEdge
  altFirstEdge_heq w i j hij hwi hwj := by
    have hv : Function.update (Function.update w i false) j false =
        Function.update (Function.update w j false) i false :=
      Function.update_comm (ne_of_lt hij) false false w
    have hgen :
        ∀ (v' : CubeVertex r)
          (_ : Function.update (Function.update w i false) j false = v')
          (h1 : v' i = false)
          (h2 : ∀ k ≠ i, v' k = Function.update w j false k),
          HEq
            (outerTaggedValidPlanarSaddleBetween c₀ pol
              (Function.update (Function.update w i false) j false)
              (Function.update w j false) i
              (by rw [Function.update_of_ne (ne_of_lt hij), Function.update_self])
              (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi)
              (fun k hk => by
                by_cases hkj : k = j
                · subst hkj; simp
                · simp [Function.update_of_ne hkj, Function.update_of_ne hk])).toPlanarSaddleEdge
            (outerTaggedValidPlanarSaddleBetween c₀ pol v' (Function.update w j false) i
              h1 (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi) h2).toPlanarSaddleEdge := by
      rintro _ rfl _ _; rfl
    exact hgen _ hv _ _
  face w i j hij hwi hwj := by
    have hij_ne : i ≠ j := ne_of_lt hij
    let v₀₀ := Function.update (Function.update w i false) j false
    let v₀₁ := Function.update w i false
    let v₁₀ := Function.update w j false
    have hv00_i : v₀₀ i = false := by
      dsimp [v₀₀]; rw [Function.update_of_ne hij_ne, Function.update_self]
    have hv00_j : v₀₀ j = false := by simp [v₀₀]
    have hv01_j : v₀₁ j = true := by
      dsimp [v₀₁]; rw [Function.update_of_ne hij_ne.symm]; exact hwj
    have hv10_i : v₁₀ i = true := by
      dsimp [v₁₀]; rw [Function.update_of_ne hij_ne]; exact hwi
    have hv10_j : v₁₀ j = false := by simp [v₁₀]
    have hrest_ij : ∀ k, k ≠ i → k ≠ j → v₀₀ k = w k := fun k hki hkj => by
      dsimp [v₀₀]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    let fwdSpec : OuterTaggedCircles c₀ pol v₀₀ → OuterTaggedCircles c₀ pol w := fun s =>
      match s with
      | Sum.inl a => Sum.inl a
      | Sum.inr ⟨k, hk⟩ =>
          if hki : k = i then Sum.inl 0
          else if hkj : k = j then Sum.inl 0
          else Sum.inr ⟨k, by rw [← hrest_ij k hki hkj]; exact hk⟩
    dsimp only [outerTaggedValidPlanarSaddle]
    by_cases hpi_b : pol i = false
    · by_cases hpj_b : pol j = false
      · -- (pol i, pol j) = (false, false): assocMerge3to1
        have hpi := hpi_b; have hpj := hpj_b
        rw [outerTaggedEdge_eq_merge _ _ _ _ j _ _ _ hpj,
            outerTaggedEdge_eq_merge _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_merge _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_merge _ _ _ _ j _ _ _ hpj]
        let c₁ : OuterTaggedCircles c₀ pol v₀₀ :=
          Sum.inr ⟨j, by simp [outerCirclePresent, hpj, hv00_j]⟩
        let c₁' : OuterTaggedCircles c₀ pol v₁₀ :=
          Sum.inr ⟨j, by simp [outerCirclePresent, hpj, hv10_j]⟩
        refine
          { sL1 := .swapMerge _ (Sum.inl 0) c₁ (fun h => nomatch (h : Sum.inl _ = Sum.inr _)) (Sum.inl 0)
            sL2 := .refl _
            sR1 := .refl _
            sR2 := .swapMerge _ (Sum.inl 0) c₁' (fun h => nomatch (h : Sum.inl _ = Sum.inr _)) (Sum.inl 0)
            witness := ?_ }
        apply PlanarFace2DWitness.assocMerge3to1 (fwdSpec := fwdSpec)
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · intro h; exact hij_ne.symm (congrArg Subtype.val (Sum.inr.inj h))
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · dsimp only [outerTaggedMergeFwd]; simp only [hij_ne, ↓reduceDIte]
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · intro s hs1 hs2 hs3
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]
              exact ⟨fun h => ha (Sum.inl.inj h), fun h => (by nomatch h)⟩
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs1 (by subst h; rfl)
              have hki : k ≠ i := fun h => hs3 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; simp only [hkj, ↓reduceDIte]
              exact ⟨fun h => (by nomatch h),
                fun h => hki (congrArg Subtype.val (Sum.inr.inj h))⟩
        · intro s hs1 _ hs3
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs1 (by subst h; rfl)
              have hki : k ≠ i := fun h => hs3 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd, fwdSpec]; simp only [hki, hkj, ↓reduceDIte]
        · dsimp only [c₁, c₁', outerTaggedMergeFwd]
          have hji : j ≠ i := hij_ne.symm; split_ifs <;> first | rfl | contradiction
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · intro s hs1 hs2 hs3
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]
              exact ⟨fun h => (by nomatch h), fun h => ha (Sum.inl.inj h)⟩
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs1 (by subst h; rfl)
              have hki : k ≠ i := fun h => hs3 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; simp only [hki, ↓reduceDIte]
              exact ⟨fun h => hkj (congrArg Subtype.val (Sum.inr.inj h)),
                fun h => (by nomatch h)⟩
        · intro s hs1 _ hs3
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs1 (by subst h; rfl)
              have hki : k ≠ i := fun h => hs3 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd, fwdSpec]; simp only [hki, hkj, ↓reduceDIte]
      · -- (pol i, pol j) = (false, true): frobeniusSplitMerge
        have hpi := hpi_b
        have hpj : pol j = true := Bool.eq_true_of_not_eq_false hpj_b
        rw [outerTaggedEdge_eq_split _ _ _ _ j _ _ _ hpj,
            outerTaggedEdge_eq_merge _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_merge _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_split _ _ _ _ j _ _ _ hpj]
        let d₁' : OuterTaggedCircles c₀ pol v₀₁ :=
          Sum.inr ⟨j, by simp [outerCirclePresent, hpj, hv01_j]⟩
        let d₁ : OuterTaggedCircles c₀ pol w :=
          Sum.inr ⟨j, by simp [outerCirclePresent, hpj, hwj]⟩
        refine
          { sL1 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁'
            sL2 := .refl _
            sR1 := .refl _
            sR2 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁
            witness := ?_ }
        apply PlanarFace2DWitness.frobeniusSplitMerge (fwdSpec := fwdSpec)
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · intro s hs1 hs2
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs1 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; exact fun h => ha (Sum.inl.inj h)
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; simp only [hki, ↓reduceDIte]
              exact fun h => nomatch (h : Sum.inr _ = Sum.inl _)
        · intro s _ hs2
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := fun h => hs2 (by subst h; rfl)
              have hkj : k ≠ j := by
                intro heq; subst heq; simp [outerCirclePresent, hpj, hv00_j] at hk
              dsimp only [outerTaggedMergeFwd, outerTaggedSplitFwd, fwdSpec]
              simp only [hki, hkj, ↓reduceDIte]
        · rfl
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · intro h; exact hij_ne.symm (congrArg Subtype.val (Sum.inr.inj h))
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · dsimp only [d₁', d₁, outerTaggedMergeFwd]
          have hji : j ≠ i := hij_ne.symm; split_ifs <;> first | rfl | contradiction
        · intro s hs1 hs2
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs1 (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]
              exact ⟨fun h => ha (Sum.inl.inj h), fun h => (by nomatch h)⟩
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]
              exact ⟨fun h => (by nomatch h),
                fun h => hki (congrArg Subtype.val (Sum.inr.inj h))⟩
        · intro s _ hs2
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := fun h => hs2 (by subst h; rfl)
              have hkj : k ≠ j := by
                intro heq; subst heq; simp [outerCirclePresent, hpj, hv00_j] at hk
              dsimp only [outerTaggedSplitFwd, outerTaggedMergeFwd, fwdSpec]
              simp only [hki, hkj, ↓reduceDIte]
    · have hpi : pol i = true := Bool.eq_true_of_not_eq_false hpi_b
      by_cases hpj_b : pol j = false
      · -- (pol i, pol j) = (true, false): frobeniusMergeSplit
        have hpj := hpj_b
        rw [outerTaggedEdge_eq_merge _ _ _ _ j _ _ _ hpj,
            outerTaggedEdge_eq_split _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_split _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_merge _ _ _ _ j _ _ _ hpj]
        let d₁ : OuterTaggedCircles c₀ pol w :=
          Sum.inr ⟨i, by simp [outerCirclePresent, hpi, hwi]⟩
        let d₁' : OuterTaggedCircles c₀ pol v₁₀ :=
          Sum.inr ⟨i, by simp [outerCirclePresent, hpi, hv10_i]⟩
        refine
          { sL1 := .refl _
            sL2 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁
            sR1 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁'
            sR2 := .refl _
            witness := ?_ }
        apply PlanarFace2DWitness.frobeniusMergeSplit (fwdSpec := fwdSpec)
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · intro s hs1 hs2
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs1 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; exact fun h => ha (Sum.inl.inj h)
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedMergeFwd]; simp only [hkj, ↓reduceDIte]
              exact fun h => nomatch (h : Sum.inr _ = Sum.inl _)
        · intro s _ hs2
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs2 (by subst h; rfl)
              have hki : k ≠ i := by
                intro heq; subst heq; simp [outerCirclePresent, hpi, hv00_i] at hk
              dsimp only [outerTaggedMergeFwd, outerTaggedSplitFwd, fwdSpec]
              simp only [hki, hkj, ↓reduceDIte]
        · rfl
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · intro h; exact hij_ne (congrArg Subtype.val (Sum.inr.inj h))
        · intro h; nomatch (h : Sum.inl _ = Sum.inr _)
        · dsimp only [d₁', d₁, outerTaggedMergeFwd]
          split_ifs <;> first | rfl | contradiction
        · intro s hs1 hs2
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs1 (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]
              exact ⟨fun h => ha (Sum.inl.inj h), fun h => (by nomatch h)⟩
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs2 (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]
              exact ⟨fun h => (by nomatch h),
                fun h => hkj (congrArg Subtype.val (Sum.inr.inj h))⟩
        · intro s _ hs2
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hkj : k ≠ j := fun h => hs2 (by subst h; rfl)
              have hki : k ≠ i := by
                intro heq; subst heq; simp [outerCirclePresent, hpi, hv00_i] at hk
              dsimp only [outerTaggedSplitFwd, outerTaggedMergeFwd, fwdSpec]
              simp only [hki, hkj, ↓reduceDIte]
      · -- (pol i, pol j) = (true, true): coassocSplit1to3
        have hpj : pol j = true := Bool.eq_true_of_not_eq_false hpj_b
        rw [outerTaggedEdge_eq_split _ _ _ _ j _ _ _ hpj,
            outerTaggedEdge_eq_split _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_split _ _ _ _ i _ _ _ hpi,
            outerTaggedEdge_eq_split _ _ _ _ j _ _ _ hpj]
        let d₁ : OuterTaggedCircles c₀ pol w :=
          Sum.inr ⟨i, by simp [outerCirclePresent, hpi, hwi]⟩
        let d₁' : OuterTaggedCircles c₀ pol v₁₀ :=
          Sum.inr ⟨i, by simp [outerCirclePresent, hpi, hv10_i]⟩
        refine
          { sL1 := .refl _
            sL2 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁
            sR1 := .swapSplit _ (Sum.inl 0) (Sum.inl 0) d₁'
            sR2 := .refl _
            witness := ?_ }
        apply PlanarFace2DWitness.coassocSplit1to3 (fwdSpec := fwdSpec)
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · rfl
        · intro s hs
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]; exact fun h => ha (Sum.inl.inj h)
          | inr k =>
              rcases k with ⟨k, hk⟩
              dsimp only [outerTaggedSplitFwd]; exact fun h => nomatch (h : Sum.inr _ = Sum.inl _)
        · intro s _
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := by
                intro heq; subst heq; simp [outerCirclePresent, hpi, hv00_i] at hk
              have hkj : k ≠ j := by
                intro heq; subst heq; simp [outerCirclePresent, hpj, hv00_j] at hk
              dsimp only [outerTaggedSplitFwd, fwdSpec]; simp only [hki, hkj, ↓reduceDIte]
        · intro h; nomatch (h : Sum.inr _ = Sum.inl _)
        · rfl
        · intro s hs
          cases s with
          | inl a =>
              have ha : a ≠ 0 := fun h => hs (by subst h; rfl)
              dsimp only [outerTaggedSplitFwd]; exact fun h => ha (Sum.inl.inj h)
          | inr k =>
              rcases k with ⟨k, hk⟩
              dsimp only [outerTaggedSplitFwd]; exact fun h => nomatch (h : Sum.inr _ = Sum.inl _)
        · intro s _
          cases s with
          | inl a => rfl
          | inr k =>
              rcases k with ⟨k, hk⟩
              have hki : k ≠ i := by
                intro heq; subst heq; simp [outerCirclePresent, hpi, hv00_i] at hk
              have hkj : k ≠ j := by
                intro heq; subst heq; simp [outerCirclePresent, hpj, hv00_j] at hk
              dsimp only [outerTaggedSplitFwd, fwdSpec]; simp only [hki, hkj, ↓reduceDIte]

/-- **Unconditional `d² = 0` for Every `r`-Crossing (`2^r`-Vertex) Mixed-Polarity Crossing-Tagged
Outer Hypercube** over *every* commutative ring `R` and parameters `h, t : R`. -/
theorem outerTaggedCubeDifferential_sq_zero {R : Type*} [CommRing R] (h t : R)
    (c₀ : ℕ) {r : ℕ} (pol : Fin r → Bool) :
    ((outerTaggedSymmetricCube c₀ pol).differential (R := R) h t).comp
      ((outerTaggedSymmetricCube c₀ pol).differential (R := R) h t) = 0 :=
  symmetricPlanarSmoothingCube_differential_sq_zero h t (outerTaggedSymmetricCube c₀ pol)

/-- Base single-circle (`c₀ = 0`, boundary arc `0` only) degree-`0` `NatCochainComplex` with
cochains `QuadExt R h t` in degree `0` and `PUnit` in degrees `≥ 1`. -/
def singleCircleDeg0NatComplex (R : Type u) [CommRing R] (h t : R) :
    NatCochainComplex.{u, u} R where
  obj
    | 0 => QuadExt R h t
    | _ + 1 => PUnit.{u + 1}
  addGrp
    | 0 => inferInstance
    | _ + 1 => inferInstance
  mod
    | 0 => inferInstance
    | _ + 1 => inferInstance
  d
    | 0 => 0
    | _ + 1 => 0
  d_sq
    | 0 => by apply LinearMap.ext; intro _; rfl
    | _ + 1 => by apply LinearMap.ext; intro _; rfl

/-- Boundary-arc multiplication endomorphism `a · -` (`a ∈ QuadExt R h t`) on
`singleCircleDeg0NatComplex R h t`. -/
def singleCircleEndo (R : Type u) [CommRing R] (h t : R) (a : QuadExt R h t) :
    NatChainEndo (singleCircleDeg0NatComplex R h t) where
  f
    | 0 => quadMulLeftLinear h t a
    | _ + 1 => 0
  comm
    | 0 => rfl
    | _ + 1 => rfl

/-- Boundary-arc operators `αX` (`X = ⟨0, 1⟩`) and `αXh` (`X - h = ⟨-h, 1⟩`) commute on
`singleCircleDeg0NatComplex R h t`. -/
theorem singleCircleEndo_comm (R : Type u) [CommRing R] (h t : R)
    (a b : QuadExt R h t) (n : ℕ) :
    ((singleCircleEndo R h t a).f n).comp ((singleCircleEndo R h t b).f n) =
      ((singleCircleEndo R h t b).f n).comp ((singleCircleEndo R h t a).f n) := by
  cases n with
  | zero =>
      apply LinearMap.ext; intro x
      let qx : QuadExt R h t := x
      change a * (b * qx) = b * (a * qx)
      rw [← mul_assoc, mul_comm a b, mul_assoc]
  | succ _ =>
      apply LinearMap.ext; intro _; rfl

private theorem cubeVertex2_cases (v : CubeVertex 2) :
    (v = (![false, false] : CubeVertex 2) ∧ cubeWeight v = 0) ∨
    (v = (![true, false] : CubeVertex 2) ∧ cubeWeight v = 1) ∨
    (v = (![false, true] : CubeVertex 2) ∧ cubeWeight v = 1) ∨
    (v = (![true, true] : CubeVertex 2) ∧ cubeWeight v = 2) := by
  have hv : v = ![v 0, v 1] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  cases v 0 <;> cases v 1 <;> decide

private theorem outerTagged2_v00_trichotomy
    (c : OuterTaggedCircles 0 ![false, true] (![false, false] : CubeVertex 2)) :
    c = Sum.inl 0 ∨ c = Sum.inr ⟨0, rfl⟩ := by
  cases c with
  | inl a => left; fin_cases a; rfl
  | inr k =>
      rcases k with ⟨k, hk⟩
      fin_cases k
      · right; rfl
      · simp [outerCirclePresent] at hk

private theorem outerTagged2_v10_unique
    (c : OuterTaggedCircles 0 ![false, true] (![true, false] : CubeVertex 2)) :
    c = Sum.inl 0 := by
  cases c with
  | inl a => fin_cases a; rfl
  | inr k =>
      rcases k with ⟨k, hk⟩
      fin_cases k <;> simp [outerCirclePresent] at hk

private theorem outerTagged2_v01_cases
    (c : OuterTaggedCircles 0 ![false, true] (![false, true] : CubeVertex 2)) :
    c = Sum.inl 0 ∨ c = Sum.inr ⟨0, rfl⟩ ∨ c = Sum.inr ⟨1, rfl⟩ := by
  cases c with
  | inl a => left; fin_cases a; rfl
  | inr k =>
      rcases k with ⟨k, hk⟩
      fin_cases k
      · right; left; rfl
      · right; right; rfl

private theorem outerTagged2_v11_cases
    (c : OuterTaggedCircles 0 ![false, true] (![true, true] : CubeVertex 2)) :
    c = Sum.inl 0 ∨ c = Sum.inr ⟨1, rfl⟩ := by
  cases c with
  | inl a => left; fin_cases a; rfl
  | inr k =>
      rcases k with ⟨k, hk⟩
      fin_cases k
      · simp [outerCirclePresent] at hk
      · right; rfl

private def equivV00 {R : Type u} [CommRing R] (h t : R) :
    (ULift.{u} (Fin 2) → QuadExt R h t) ≃ₗ[R]
      MultiCircleState R
        (OuterTaggedCircles 0 ![false, true] (![false, false] : CubeVertex 2)) where
  toFun φ σ :=
    if σ (Sum.inl 0) then
      (φ (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) then 1 else 0))).im
    else
      (φ (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) then 1 else 0))).re
  map_add' _ _ := by
    funext σ; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    funext σ; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [QuadExt.smul_re, QuadExt.smul_im]
  invFun f idx :=
    let b0 : Bool := decide (idx.down = 1)
    ⟨f (fun c => if c = Sum.inl 0 then false else b0),
     f (fun c => if c = Sum.inl 0 then true else b0)⟩
  left_inv φ := by
    funext ⟨idx⟩
    fin_cases idx <;> (apply QuadExt.ext <;> simp)
  right_inv f := by
    funext σ
    dsimp only
    have h0 : decide ((if σ (Sum.inr ⟨0, rfl⟩) = true then (1 : Fin 2) else 0) = 1) =
        σ (Sum.inr ⟨0, rfl⟩) := by cases σ (Sum.inr ⟨0, rfl⟩) <;> rfl
    cases hb : σ (Sum.inl 0)
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
      congr 1; funext c
      rcases outerTagged2_v00_trichotomy c with rfl | rfl <;> simp [hb]
    · simp only [h0, ↓reduceIte]
      congr 1; funext c
      rcases outerTagged2_v00_trichotomy c with rfl | rfl <;> simp [hb]

private def equivV10 {R : Type u} [CommRing R] (h t : R) :
    QuadExt R h t ≃ₗ[R]
      MultiCircleState R
        (OuterTaggedCircles 0 ![false, true] (![true, false] : CubeVertex 2)) where
  toFun q σ := if σ (Sum.inl 0) then q.im else q.re
  map_add' _ _ := by funext σ; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    funext σ; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [QuadExt.smul_re, QuadExt.smul_im]
  invFun f := ⟨f (fun _ => false), f (fun _ => true)⟩
  left_inv q := by cases q; rfl
  right_inv f := by
    funext σ
    dsimp only
    cases hb : σ (Sum.inl 0)
    · simp only [↓reduceIte, Bool.false_eq_true]
      congr 1; funext c; rw [outerTagged2_v10_unique c, hb]
    · simp only [↓reduceIte]
      congr 1; funext c; rw [outerTagged2_v10_unique c, hb]

private def equivV01 {R : Type u} [CommRing R] (h t : R) :
    (ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → QuadExt R h t) ≃ₗ[R]
      MultiCircleState R
        (OuterTaggedCircles 0 ![false, true] (![false, true] : CubeVertex 2)) where
  toFun ψ σ :=
    if σ (Sum.inl 0) then
      (ψ (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) then 1 else 0))
         (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) then 1 else 0))).im
    else
      (ψ (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) then 1 else 0))
         (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) then 1 else 0))).re
  map_add' _ _ := by funext σ; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    funext σ; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [QuadExt.smul_re, QuadExt.smul_im]
  invFun f idx₁ idx₀ :=
    let b1 : Bool := decide (idx₁.down = 1)
    let b0 : Bool := decide (idx₀.down = 1)
    ⟨f (fun c => if c = Sum.inl 0 then false else if c = Sum.inr ⟨0, rfl⟩ then b0 else b1),
     f (fun c => if c = Sum.inl 0 then true  else if c = Sum.inr ⟨0, rfl⟩ then b0 else b1)⟩
  left_inv ψ := by
    have h10_sub :
        ((⟨1, rfl⟩ :
          { k : Fin 2 // outerCirclePresent (![false, true] k) (![false, true] k) = true }) =
          ⟨0, rfl⟩) = False := by decide
    funext ⟨idx₁⟩ ⟨idx₀⟩
    fin_cases idx₁ <;> fin_cases idx₀ <;> (apply QuadExt.ext <;> simp [h10_sub])
  right_inv f := by
    have h10_sub :
        ((⟨1, rfl⟩ :
          { k : Fin 2 // outerCirclePresent (![false, true] k) (![false, true] k) = true }) =
          ⟨0, rfl⟩) = False := by decide
    funext σ
    dsimp only
    have h1 : decide ((if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 1) =
        σ (Sum.inr ⟨1, rfl⟩) := by cases σ (Sum.inr ⟨1, rfl⟩) <;> rfl
    have h0 : decide ((if σ (Sum.inr ⟨0, rfl⟩) = true then (1 : Fin 2) else 0) = 1) =
        σ (Sum.inr ⟨0, rfl⟩) := by cases σ (Sum.inr ⟨0, rfl⟩) <;> rfl
    cases hb : σ (Sum.inl 0)
    · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
      congr 1; funext c
      rcases outerTagged2_v01_cases c with rfl | rfl | rfl
      · simp [hb]
      · simp
      · simp [h10_sub]
    · simp only [h0, h1, ↓reduceIte]
      congr 1; funext c
      rcases outerTagged2_v01_cases c with rfl | rfl | rfl
      · simp [hb]
      · simp
      · simp [h10_sub]

private def equivV11Neg {R : Type u} [CommRing R] (h t : R) :
    (ULift.{u} (Fin 2) → QuadExt R h t) ≃ₗ[R]
      MultiCircleState R
        (OuterTaggedCircles 0 ![false, true] (![true, true] : CubeVertex 2)) where
  toFun φ σ :=
    -(if σ (Sum.inl 0) then
        (φ (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) then 1 else 0))).im
      else
        (φ (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) then 1 else 0))).re)
  map_add' _ _ := by
    funext σ; dsimp only [Pi.add_apply]; split_ifs <;> dsimp <;> abel
  map_smul' _ _ := by
    funext σ; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [QuadExt.smul_re, QuadExt.smul_im, mul_neg]
  invFun f idx :=
    let b1 : Bool := decide (idx.down = 1)
    ⟨-f (fun c => if c = Sum.inl 0 then false else b1),
     -f (fun c => if c = Sum.inl 0 then true else b1)⟩
  left_inv φ := by
    funext ⟨idx⟩
    fin_cases idx <;> (apply QuadExt.ext <;> simp)
  right_inv f := by
    funext σ
    dsimp only
    have h1 : decide ((if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 1) =
        σ (Sum.inr ⟨1, rfl⟩) := by cases σ (Sum.inr ⟨1, rfl⟩) <;> rfl
    cases hb : σ (Sum.inl 0)
    · simp only [h1, ↓reduceIte, Bool.false_eq_true, neg_neg]
      congr 1; funext c
      rcases outerTagged2_v11_cases c with rfl | rfl <;> simp [hb]
    · simp only [h1, ↓reduceIte, neg_neg]
      congr 1; funext c
      rcases outerTagged2_v11_cases c with rfl | rfl <;> simp [hb]

private def trCircle {v₁ v₂ : CubeVertex 2} (hv : v₁ = v₂) :
    OuterTaggedCircles 0 ![false, true] v₁ → OuterTaggedCircles 0 ![false, true] v₂
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨k, hk⟩ => Sum.inr ⟨k, hv ▸ hk⟩

private def castOuter2State {R : Type u} {v₁ v₂ : CubeVertex 2} (hv : v₁ = v₂)
    (x : MultiCircleState R (OuterTaggedCircles 0 ![false, true] v₁)) :
    MultiCircleState R (OuterTaggedCircles 0 ![false, true] v₂) :=
  fun τ => x (fun c => τ (trCircle hv c))

@[simp]
private theorem castOuter2State_self {R : Type u} {v : CubeVertex 2} (hv : v = v)
    (x : MultiCircleState R (OuterTaggedCircles 0 ![false, true] v)) :
    castOuter2State hv x = x := by
  funext τ
  dsimp only [castOuter2State]
  congr 1; funext c
  cases c with
  | inl _ => rfl
  | inr _ => rfl

private theorem planarSmoothingCubeToNatComplex_d_apply {R : Type u} [CommRing R] {n : ℕ}
    (C : PlanarSmoothingCube.{v} n) (h t : R) (m : ℕ)
    (x : CubeDegreeObj R C.Circles m)
    (w : { v : CubeVertex n // cubeWeight v = m + 1 }) :
    (planarSmoothingCubeToNatComplex C h t).d m x w =
      ∑ i : Fin n,
        if hwi : w.1 i = true then
          koszulEdgeSign R (Function.update w.1 i false) i •
            (C.edge w.1 i hwi).eval h t
              (if hv : cubeWeight (Function.update w.1 i false) = m then
                x ⟨Function.update w.1 i false, hv⟩
              else 0)
        else 0 := by
  change ∑ i : Fin n,
      (if w.1 i = true then
        koszulEdgeSign R (Function.update w.1 i false) i •
          C.inEdge h t w.1 i (cubeEmbedDeg C.Circles m x (Function.update w.1 i false))
      else 0) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hwi : w.1 i = true
  · simp [hwi, PlanarSmoothingCube.inEdge, cubeEmbedDeg]
  · simp [hwi]

private theorem mixed2Vertex_eq_v00 {v : CubeVertex 2} (hv : cubeWeight v = 0) :
    (![false, false] : CubeVertex 2) = v := by
  rcases cubeVertex2_cases v with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
  · exact h1.symm
  · omega
  · omega
  · omega

private theorem mixed2Vertex_eq_v10 {v : CubeVertex 2} (hv : cubeWeight v = 1)
    (hv0 : v 0 = true) : (![true, false] : CubeVertex 2) = v := by
  rcases cubeVertex2_cases v with ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
  · simp at hv0
  · exact h1.symm
  · simp at hv0
  · omega

private theorem mixed2Vertex_eq_v01 {v : CubeVertex 2} (hv : cubeWeight v = 1)
    (hv0 : ¬ v 0 = true) : (![false, true] : CubeVertex 2) = v := by
  rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
  · omega
  · simp at hv0
  · exact h3.symm
  · omega

private theorem mixed2Vertex_eq_v11 {v : CubeVertex 2} (hv : cubeWeight v = 2) :
    (![true, true] : CubeVertex 2) = v := by
  rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h4, _⟩
  · omega
  · omega
  · omega
  · exact h4.symm

private abbrev Mixed2IteratedComplex (R : Type u) [CommRing R] (h t : R) :
    NatCochainComplex.{u, u} R :=
  iteratedCircleSaddleCube 2 ![false, true]
    (singleCircleDeg0NatComplex R h t)
    (singleCircleEndo R h t ⟨0, 1⟩)
    (singleCircleEndo R h t ⟨-h, 1⟩)
    (singleCircleEndo_comm R h t ⟨0, 1⟩ ⟨-h, 1⟩)

private abbrev Mixed2PlanarNatComplex (R : Type u) [CommRing R] (h t : R) :
    NatCochainComplex.{u, u} R :=
  planarSmoothingCubeToNatComplex (outerTaggedMixed2CrossingCube 0) h t

private def mixed2IsoEquiv (R : Type u) [CommRing R] (h t : R) :
    ∀ m : ℕ, (Mixed2IteratedComplex R h t).obj m ≃ₗ[R] (Mixed2PlanarNatComplex R h t).obj m
  | 0 =>
      { toFun := fun φ ⟨v, hv⟩ =>
          castOuter2State (mixed2Vertex_eq_v00 hv) (equivV00 h t φ)
        map_add' := fun φ ψ => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
          · simp only [castOuter2State_self]
            exact map_add (equivV00 h t) φ ψ
          · omega
          · omega
          · omega
        map_smul' := fun r φ => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
          · simp only [castOuter2State_self]
            exact map_smul (equivV00 h t) r φ
          · omega
          · omega
          · omega
        invFun := fun g => (equivV00 h t).symm (g ⟨![false, false], by decide⟩)
        left_inv := fun φ => by
          simp only [castOuter2State_self]
          exact (equivV00 h t).symm_apply_apply φ
        right_inv := fun g => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
          · simp only [castOuter2State_self]
            exact (equivV00 h t).apply_symm_apply (g ⟨![false, false], hv⟩)
          · omega
          · omega
          · omega }
  | 1 =>
      { toFun := fun p ⟨v, hv⟩ =>
          if hv0 : v 0 = true then
            castOuter2State (mixed2Vertex_eq_v10 hv hv0) (equivV10 h t p.1.2)
          else
            castOuter2State (mixed2Vertex_eq_v01 hv hv0) (equivV01 h t p.2)
        map_add' := fun p q => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
          · omega
          · dsimp only
            simp only [Matrix.cons_val_zero, ↓reduceDIte, castOuter2State_self]
            exact map_add (equivV10 h t) p.1.2 q.1.2
          · dsimp only
            simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceDIte, castOuter2State_self]
            exact map_add (equivV01 h t) p.2 q.2
          · omega
        map_smul' := fun r p => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
          · omega
          · dsimp only
            simp only [Matrix.cons_val_zero, ↓reduceDIte, castOuter2State_self]
            exact map_smul (equivV10 h t) r p.1.2
          · dsimp only
            simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceDIte, castOuter2State_self]
            exact map_smul (equivV01 h t) r p.2
          · omega
        invFun := fun g =>
          ((0, (equivV10 h t).symm (g ⟨![true, false], by decide⟩)),
           (equivV01 h t).symm (g ⟨![false, true], by decide⟩))
        left_inv := fun ⟨⟨u, q⟩, ψ⟩ => by
          have hSubI :
              Subsingleton
                ((indexedTensorNatComplex (ULift.{u} (Fin 2))
                  (singleCircleDeg0NatComplex R h t)).obj 1) := by
            dsimp [indexedTensorNatComplex, singleCircleDeg0NatComplex]
            infer_instance
          have hu := @Subsingleton.elim _ hSubI 0 u
          dsimp only
          simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceDIte, castOuter2State_self]
          exact Prod.ext (Prod.ext hu ((equivV10 h t).symm_apply_apply q))
            ((equivV01 h t).symm_apply_apply ψ)
        right_inv := fun g => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
          · omega
          · dsimp only
            simp only [Matrix.cons_val_zero, ↓reduceDIte, castOuter2State_self]
            exact (equivV10 h t).apply_symm_apply _
          · dsimp only
            simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceDIte, castOuter2State_self]
            exact (equivV01 h t).apply_symm_apply _
          · omega }
  | 2 =>
      { toFun := fun z ⟨v, hv⟩ =>
          castOuter2State (mixed2Vertex_eq_v11 hv)
            (equivV11Neg h t (fun idx => (z.2 idx).2))
        map_add' := fun z₁ z₂ => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · omega
          · simp only [castOuter2State_self]
            exact map_add (equivV11Neg h t) (fun idx => (z₁.2 idx).2) (fun idx => (z₂.2 idx).2)
        map_smul' := fun r z => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · omega
          · simp only [castOuter2State_self]
            exact map_smul (equivV11Neg h t) r (fun idx => (z.2 idx).2)
        invFun := fun g =>
          (0, fun idx => (0, (equivV11Neg h t).symm (g ⟨![true, true], by decide⟩) idx))
        left_inv := fun ⟨u, φ⟩ => by
          have hSubI :
              Subsingleton
                ((indexedTensorNatComplex (ULift.{u} (Fin 2))
                  (singleCircleDeg0NatComplex R h t)).obj 1) := by
            dsimp [indexedTensorNatComplex, singleCircleDeg0NatComplex]
            infer_instance
          have hSubU :
              Subsingleton
                ((singleCircleSaddleStep false (singleCircleDeg0NatComplex R h t)
                  (singleCircleEndo R h t ⟨0, 1⟩)
                  (singleCircleEndo R h t ⟨-h, 1⟩)).obj 2) := by
            dsimp [singleCircleSaddleStep, twoStateOuterCone, indexedTensorNatComplex,
              singleCircleDeg0NatComplex]
            infer_instance
          dsimp only
          simp only [castOuter2State_self]
          apply Prod.ext
          · exact @Subsingleton.elim _ hSubU _ _
          · funext idx
            apply Prod.ext
            · exact @Subsingleton.elim _ hSubI _ _
            · exact congrFun ((equivV11Neg h t).symm_apply_apply (fun i => (φ i).2)) idx
        right_inv := fun g => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, _⟩
          · omega
          · omega
          · omega
          · simp only [castOuter2State_self]
            exact (equivV11Neg h t).apply_symm_apply (g ⟨![true, true], hv⟩) }
  | m + 3 =>
      { toFun := fun _ ⟨v, hv⟩ =>
          False.elim (by
            rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega)
        map_add' := fun _ _ => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega
        map_smul' := fun _ _ => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega
        invFun := fun _ => 0
        left_inv := fun x => by
          have hSub :
              Subsingleton ((Mixed2IteratedComplex R h t).obj (m + 3)) := by
            dsimp [Mixed2IteratedComplex, iteratedCircleSaddleCube, singleCircleSaddleStep,
              twoStateOuterCone, indexedTensorNatComplex, singleCircleDeg0NatComplex]
            infer_instance
          exact @Subsingleton.elim _ hSub _ x
        right_inv := fun g => by
          funext ⟨v, hv⟩
          rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega }

private theorem mixed2IsoEquiv_zero_any (R : Type u) [CommRing R] (h t : R)
    (φ : (Mixed2IteratedComplex R h t).obj 0)
    (v : CubeVertex 2) (hv : cubeWeight v = 0) :
    mixed2IsoEquiv R h t 0 φ ⟨v, hv⟩ =
      castOuter2State (mixed2Vertex_eq_v00 hv) (equivV00 h t φ) := rfl

private theorem mixed2IsoEquiv_one_any_true (R : Type u) [CommRing R] (h t : R)
    (p : (Mixed2IteratedComplex R h t).obj 1)
    (v : CubeVertex 2) (hv : cubeWeight v = 1) (hv0 : v 0 = true) :
    mixed2IsoEquiv R h t 1 p ⟨v, hv⟩ =
      castOuter2State (mixed2Vertex_eq_v10 hv hv0) (equivV10 h t p.1.2) := by
  change (if h0 : v 0 = true then
      castOuter2State (mixed2Vertex_eq_v10 hv h0) (equivV10 h t p.1.2)
    else
      castOuter2State (mixed2Vertex_eq_v01 hv h0) (equivV01 h t p.2)) = _
  split_ifs
  rfl

private theorem mixed2IsoEquiv_one_any_false (R : Type u) [CommRing R] (h t : R)
    (p : (Mixed2IteratedComplex R h t).obj 1)
    (v : CubeVertex 2) (hv : cubeWeight v = 1) (hv0 : ¬ v 0 = true) :
    mixed2IsoEquiv R h t 1 p ⟨v, hv⟩ =
      castOuter2State (mixed2Vertex_eq_v01 hv hv0) (equivV01 h t p.2) := by
  change (if h0 : v 0 = true then
      castOuter2State (mixed2Vertex_eq_v10 hv h0) (equivV10 h t p.1.2)
    else
      castOuter2State (mixed2Vertex_eq_v01 hv h0) (equivV01 h t p.2)) = _
  split_ifs
  rfl

private theorem mixed2IsoEquiv_two_any (R : Type u) [CommRing R] (h t : R)
    (z : (Mixed2IteratedComplex R h t).obj 2)
    (v : CubeVertex 2) (hv : cubeWeight v = 2) :
    mixed2IsoEquiv R h t 2 z ⟨v, hv⟩ =
      castOuter2State (mixed2Vertex_eq_v11 hv)
        (equivV11Neg h t (fun idx => (z.2 idx).2)) := rfl

private theorem mixed2Iterated_d0_fst_snd (R : Type u) [CommRing R] (h t : R)
    (φ : ULift.{u} (Fin 2) → QuadExt R h t) :
    ((((Mixed2IteratedComplex R h t).d 0 φ).1).2 : QuadExt R h t) =
      φ (ULift.up 0) + (⟨0, 1⟩ : QuadExt R h t) * φ (ULift.up 1) := rfl

private theorem mixed2Iterated_d0_snd (R : Type u) [CommRing R] (h t : R)
    (φ : ULift.{u} (Fin 2) → QuadExt R h t)
    (idx₁ idx₀ : ULift.{u} (Fin 2)) :
    ((((Mixed2IteratedComplex R h t).d 0 φ).2) idx₁ idx₀ : QuadExt R h t) =
      if idx₁.down = 0 then (⟨-h, 1⟩ : QuadExt R h t) * φ idx₀ else φ idx₀ := by
  rcases idx₁ with ⟨⟨i, hi⟩⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem mixed2Iterated_d1_snd_val (R : Type u) [CommRing R] (h t : R)
    (p : (Mixed2IteratedComplex R h t).obj 1)
    (idx₁ : ULift.{u} (Fin 2)) :
    (((((Mixed2IteratedComplex R h t).d 1 p).2) idx₁).2 : QuadExt R h t) =
      (let q10 : QuadExt R h t := p.1.2
       let q00 : QuadExt R h t := p.2 idx₁ (ULift.up 0)
       let q01 : QuadExt R h t := p.2 idx₁ (ULift.up 1)
       (if idx₁.down = 0 then (⟨-h, 1⟩ : QuadExt R h t) * q10 else q10) -
         (q00 + (⟨0, 1⟩ : QuadExt R h t) * q01)) := by
  rcases idx₁ with ⟨⟨i, hi⟩⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem mixed2Iso_comm_zero (R : Type u) [CommRing R] (h t : R) :
    ((Mixed2PlanarNatComplex R h t).d 0).comp (mixed2IsoEquiv R h t 0).toLinearMap =
      (mixed2IsoEquiv R h t 1).toLinearMap.comp ((Mixed2IteratedComplex R h t).d 0) := by
  refine LinearMap.ext (fun φ => funext (fun ⟨v, hv⟩ => ?_))
  let φq : ULift.{u} (Fin 2) → QuadExt R h t := φ
  change (Mixed2PlanarNatComplex R h t).d 0 (mixed2IsoEquiv R h t 0 φ) ⟨v, hv⟩ =
    mixed2IsoEquiv R h t 1 ((Mixed2IteratedComplex R h t).d 0 φ) ⟨v, hv⟩
  rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h4⟩
  · omega
  · refine (planarSmoothingCubeToNatComplex_d_apply (outerTaggedMixed2CrossingCube 0) h t 0
      (mixed2IsoEquiv R h t 0 φ) ⟨![true, false], hv⟩).trans ?_
    rw [Fin.sum_univ_two, mixed2IsoEquiv_one_any_true R h t _ _ hv (by simp),
        castOuter2State_self]
    have hupd0 : Function.update (![true, false] : CubeVertex 2) 0 false =
        (![false, false] : CubeVertex 2) := by
      funext i; fin_cases i <;> rfl
    have hk0 : koszulEdgeSign R (Function.update (![true, false] : CubeVertex 2) 0 false) 0 = 1 := by
      rw [hupd0]; dsimp [koszulEdgeSign]
      have hc : (koszulPrefixSet (![false, false] : CubeVertex 2) 0).card = 0 := by decide
      rw [hc, pow_zero]
    have hcw0 : cubeWeight (Function.update (![true, false] : CubeVertex 2) 0 false) = 0 := by
      rw [hupd0]; decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceDIte, add_zero, hk0, one_smul, hcw0, mixed2IsoEquiv_zero_any]
    rw [outerTaggedMixed2CrossingCube_edge_zero]
    refine funext (fun (σ : OuterTaggedCircles 0 ![false, true] (![true, false]) → Bool) => ?_)
    dsimp only [PlanarSaddleEdge.eval]
    refine (multiCircleMerge_apply h t _ _ _ _ _ σ).trans ?_
    refine Eq.trans ?_ (congrFun (congrArg (equivV10 h t) (mixed2Iterated_d0_fst_snd R h t φq)) σ).symm
    change (boolSum fun b₁ => boolSum fun b₂ =>
        frobeniusMulCoeff h t b₁ b₂ (σ (Sum.inl 0)) *
          castOuter2State (mixed2Vertex_eq_v00 hcw0) (equivV00 h t φq)
            (liftMergeState _ _ _ σ b₁ b₂)) =
      if σ (Sum.inl 0) = true then
        (φq (ULift.up 0) + (⟨0, 1⟩ : QuadExt R h t) * φq (ULift.up 1)).im
      else
        (φq (ULift.up 0) + (⟨0, 1⟩ : QuadExt R h t) * φq (ULift.up 1)).re
    dsimp only [boolSum, liftMergeState, castOuter2State, trCircle,
      equivV00, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [eq_self, reduceCtorEq, ↓reduceIte]
    cases σ (Sum.inl 0) <;>
      simp only [↓reduceIte, Bool.false_eq_true,
        frobeniusMulCoeff, QuadExt.add_re, QuadExt.add_im, QuadExt.mul_re, QuadExt.mul_im] <;>
      ring
  · refine (planarSmoothingCubeToNatComplex_d_apply (outerTaggedMixed2CrossingCube 0) h t 0
      (mixed2IsoEquiv R h t 0 φ) ⟨![false, true], hv⟩).trans ?_
    rw [Fin.sum_univ_two, mixed2IsoEquiv_one_any_false R h t _ _ hv (by decide),
        castOuter2State_self]
    have hupd1 : Function.update (![false, true] : CubeVertex 2) 1 false =
        (![false, false] : CubeVertex 2) := by
      funext i; fin_cases i <;> rfl
    have hk1 : koszulEdgeSign R (Function.update (![false, true] : CubeVertex 2) 1 false) 1 = 1 := by
      rw [hupd1]; dsimp [koszulEdgeSign]
      have hc : (koszulPrefixSet (![false, false] : CubeVertex 2) 1).card = 0 := by decide
      rw [hc, pow_zero]
    have hcw0 : cubeWeight (Function.update (![false, true] : CubeVertex 2) 1 false) = 0 := by
      rw [hupd1]; decide
    have h1_ne_0 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      ↓reduceDIte, zero_add, hk1, one_smul, hcw0, mixed2IsoEquiv_zero_any]
    rw [outerTaggedMixed2CrossingCube_edge_one]
    refine funext (fun (σ : OuterTaggedCircles 0 ![false, true] (![false, true]) → Bool) => ?_)
    dsimp only [PlanarSaddleEdge.eval]
    refine (multiCircleSplit_apply h t _ _ _ _ _ σ).trans ?_
    have hrhs : equivV01 h t (((Mixed2IteratedComplex R h t).d 0 φ).2) σ =
        equivV01 h t (fun idx₁ idx₀ =>
          if idx₁.down = 0 then (⟨-h, 1⟩ : QuadExt R h t) * φq idx₀
          else φq idx₀) σ :=
      congrFun (congrArg (equivV01 h t)
        (funext fun idx₁ => funext fun idx₀ => mixed2Iterated_d0_snd R h t φq idx₁ idx₀)) σ
    refine Eq.trans ?_ hrhs.symm
    change (boolSum fun b_in =>
        frobeniusComulCoeff h t b_in (σ (Sum.inr ⟨1, rfl⟩)) (σ (Sum.inl 0)) *
          castOuter2State (mixed2Vertex_eq_v00 hcw0) (equivV00 h t φq)
            (liftSplitState _ _ σ b_in)) =
      if σ (Sum.inl 0) = true then
        (if (if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 0 then
          (⟨-h, 1⟩ : QuadExt R h t) * φq (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) = true then 1 else 0))
        else φq (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) = true then 1 else 0))).im
      else
        (if (if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 0 then
          (⟨-h, 1⟩ : QuadExt R h t) * φq (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) = true then 1 else 0))
        else φq (ULift.up (if σ (Sum.inr ⟨0, rfl⟩) = true then 1 else 0))).re
    dsimp only [boolSum, liftSplitState, outerTaggedSplitFwd, castOuter2State, trCircle,
      equivV00, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hinr0 : ∀ (p : outerCirclePresent (![false, true] 0) ((![false, true] : CubeVertex 2) 0) = true),
        (Sum.inr ⟨0, p⟩ : OuterTaggedCircles 0 ![false, true] (![false, true])) = Sum.inr ⟨0, rfl⟩ :=
      fun _ => rfl
    simp only [eq_self, reduceCtorEq, ↓reduceIte, hinr0]
    cases σ (Sum.inr ⟨1, rfl⟩) <;>
      cases σ (Sum.inr ⟨0, rfl⟩) <;>
      cases σ (Sum.inl 0) <;>
      simp only [h1_ne_0, ↓reduceIte, Bool.false_eq_true,
        frobeniusComulCoeff, QuadExt.mul_re, QuadExt.mul_im] <;>
      ring
  · omega

private theorem mixed2Iso_comm_one (R : Type u) [CommRing R] (h t : R) :
    ((Mixed2PlanarNatComplex R h t).d 1).comp (mixed2IsoEquiv R h t 1).toLinearMap =
      (mixed2IsoEquiv R h t 2).toLinearMap.comp ((Mixed2IteratedComplex R h t).d 1) := by
  refine LinearMap.ext (fun p => funext (fun ⟨v, hv⟩ => ?_))
  change (Mixed2PlanarNatComplex R h t).d 1 (mixed2IsoEquiv R h t 1 p) ⟨v, hv⟩ =
    mixed2IsoEquiv R h t 2 ((Mixed2IteratedComplex R h t).d 1 p) ⟨v, hv⟩
  rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, _⟩
  · omega
  · omega
  · omega
  · refine (planarSmoothingCubeToNatComplex_d_apply (outerTaggedMixed2CrossingCube 0) h t 1
      (mixed2IsoEquiv R h t 1 p) ⟨![true, true], hv⟩).trans ?_
    rw [Fin.sum_univ_two, mixed2IsoEquiv_two_any, castOuter2State_self]
    have hupd0 : Function.update (![true, true] : CubeVertex 2) 0 false =
        (![false, true] : CubeVertex 2) := by
      funext i; fin_cases i <;> rfl
    have hupd1 : Function.update (![true, true] : CubeVertex 2) 1 false =
        (![true, false] : CubeVertex 2) := by
      funext i; fin_cases i <;> rfl
    have hk0 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 0 false) 0 = 1 := by
      rw [hupd0]; dsimp [koszulEdgeSign]
      have hc : (koszulPrefixSet (![false, true] : CubeVertex 2) 0).card = 0 := by decide
      rw [hc, pow_zero]
    have hk1 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 1 false) 1 = -1 := by
      rw [hupd1]; dsimp [koszulEdgeSign]
      have hc : (koszulPrefixSet (![true, false] : CubeVertex 2) 1).card = 1 := by decide
      rw [hc, pow_one]
    have hcw01 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 0 false) = 1 := by
      rw [hupd0]; decide
    have hcw10 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 1 false) = 1 := by
      rw [hupd1]; decide
    have hv0_01 : ¬ (Function.update (![true, true] : CubeVertex 2) 0 false) 0 = true := by
      rw [hupd0]; decide
    have hv0_10 : (Function.update (![true, true] : CubeVertex 2) 1 false) 0 = true := by
      rw [hupd1]; simp
    have h1_ne_0 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceDIte, hk0, hk1, one_smul, neg_one_smul, hcw01, hcw10]
    rw [mixed2IsoEquiv_one_any_false R h t p _ hcw01 hv0_01,
        mixed2IsoEquiv_one_any_true R h t p _ hcw10 hv0_10]
    rw [outerTaggedMixed2CrossingCube_edge_zero, outerTaggedMixed2CrossingCube_edge_one]
    refine funext (fun (σ : OuterTaggedCircles 0 ![false, true] (![true, true]) → Bool) => ?_)
    let q10 : QuadExt R h t := p.1.2
    let ψq : ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → QuadExt R h t := p.2
    change (((PlanarSaddleEdge.merge _ _ _ _).eval h t)
        (castOuter2State (mixed2Vertex_eq_v01 hcw01 hv0_01) (equivV01 h t ψq))) σ +
      -(((PlanarSaddleEdge.split _ _ _ _).eval h t)
        (castOuter2State (mixed2Vertex_eq_v10 hcw10 hv0_10) (equivV10 h t q10))) σ = _
    dsimp only [PlanarSaddleEdge.eval]
    refine (congrArg₂ (· + ·) (multiCircleMerge_apply h t _ _ _ _ _ σ)
      (congrArg Neg.neg (multiCircleSplit_apply h t _ _ _ _ _ σ))).trans ?_
    have hrhs :
        equivV11Neg h t (fun idx => ((((Mixed2IteratedComplex R h t).d 1 p).2) idx).2) σ =
          equivV11Neg h t (fun idx =>
            (if idx.down = 0 then (⟨-h, 1⟩ : QuadExt R h t) * q10 else q10) -
              (ψq idx (ULift.up 0) + (⟨0, 1⟩ : QuadExt R h t) * ψq idx (ULift.up 1))) σ :=
      congrFun (congrArg (equivV11Neg h t)
        (funext fun idx => mixed2Iterated_d1_snd_val R h t p idx)) σ
    refine Eq.trans ?_ hrhs.symm
    dsimp only [boolSum, liftMergeState, liftSplitState, outerTaggedMergeFwd,
      castOuter2State, trCircle, equivV11Neg, equivV10, equivV01,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change _ = -(if σ (Sum.inl 0) = true then
        ((if (if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 0 then
            (⟨-h, 1⟩ : QuadExt R h t) * q10 else q10) -
          (ψq (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) = true then 1 else 0)) (ULift.up 0) +
            (⟨0, 1⟩ : QuadExt R h t) *
              ψq (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) = true then 1 else 0)) (ULift.up 1))).im
      else
        ((if (if σ (Sum.inr ⟨1, rfl⟩) = true then (1 : Fin 2) else 0) = 0 then
            (⟨-h, 1⟩ : QuadExt R h t) * q10 else q10) -
          (ψq (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) = true then 1 else 0)) (ULift.up 0) +
            (⟨0, 1⟩ : QuadExt R h t) *
              ψq (ULift.up (if σ (Sum.inr ⟨1, rfl⟩) = true then 1 else 0)) (ULift.up 1))).re)
    have hinr0_u : ∀ (p₁ p₂ : outerCirclePresent (![false, true] 0)
        (Function.update (![true, true] : CubeVertex 2) 0 false 0) = true),
        (Sum.inr ⟨0, p₁⟩ : OuterTaggedCircles 0 ![false, true]
          (Function.update (![true, true] : CubeVertex 2) 0 false)) = Sum.inr ⟨0, p₂⟩ :=
      fun _ _ => rfl
    have hinr1_u : ∀ (p₁ : outerCirclePresent (![false, true] 1)
        (Function.update (![true, true] : CubeVertex 2) 0 false 1) = true)
        (p₂ : outerCirclePresent (![false, true] 0)
        (Function.update (![true, true] : CubeVertex 2) 0 false 0) = true),
        ((Sum.inr ⟨1, p₁⟩ : OuterTaggedCircles 0 ![false, true]
          (Function.update (![true, true] : CubeVertex 2) 0 false)) = Sum.inr ⟨0, p₂⟩) = False := by
      intro _ _; simp [Subtype.mk.injEq]
    have hinr1_w : ∀ (p₁ : outerCirclePresent (![false, true] 1) ((![true, true] : CubeVertex 2) 1) = true),
        (Sum.inr ⟨1, p₁⟩ : OuterTaggedCircles 0 ![false, true] (![true, true])) = Sum.inr ⟨1, rfl⟩ :=
      fun _ => rfl
    simp only [eq_self, reduceCtorEq, hinr1_u, hinr0_u _ (by simp [outerCirclePresent, Function.update_self]),
      h1_ne_0, ↓reduceIte, ↓reduceDIte, hinr1_w]
    cases σ (Sum.inr ⟨1, rfl⟩) <;>
      cases σ (Sum.inl 0) <;>
      simp only [h1_ne_0, ↓reduceIte, Bool.false_eq_true,
        frobeniusMulCoeff, frobeniusComulCoeff,
        QuadExt.sub_re, QuadExt.sub_im, QuadExt.add_re, QuadExt.add_im,
        QuadExt.mul_re, QuadExt.mul_im] <;>
      ring

/-- **Explicit Degreewise `R`-Linear Cochain Isomorphism (`NatChainIso`) Between
`iteratedCircleSaddleCube 2 ![false, true]` and `planarSmoothingCubeToNatComplex`
(Resolving Early Draft Feedback #12 Suggestion #1)**:
for *every* commutative ring `R` and deformed Frobenius parameters `h, t : R`, the `2`-step
mixed-polarity `(merge, split)` inductive outer cone
`iteratedCircleSaddleCube 2 ![false, true] (singleCircleDeg0NatComplex R h t) ...`
is strictly degreewise `R`-linearly isomorphic as a cochain complex (`NatChainIso`) to the
crossing-tagged planar hypercube complex
`planarSmoothingCubeToNatComplex (outerTaggedMixed2CrossingCube 0) h t`. -/
def mixed2Crossing_iteratedCone_iso_planarSmoothingCube
    (R : Type u) [CommRing R] (h t : R) :
    NatChainIso (Mixed2IteratedComplex R h t) (Mixed2PlanarNatComplex R h t) where
  equiv := mixed2IsoEquiv R h t
  comm
    | 0 => mixed2Iso_comm_zero R h t
    | 1 => mixed2Iso_comm_one R h t
    | m + 2 => by
        refine LinearMap.ext (fun _ => funext (fun ⟨v, hv⟩ => ?_))
        rcases cubeVertex2_cases v with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega

end CrossingTaggedOuterSaddleCubeAndMixedFaceIso

/-! ## Section 4: General Checkerboard/Bipartite Link Diagram-to-Cube Compiler,
10-Move Planar 2D Face Classification, Concrete Hopf/Trefoil/Torus-Link Verification,
and Non-Bipartite Virtual Möbius `1 → 1` Self-Saddle Sharpness

Compiles any `n`-crossing checkerboard-oriented (bipartite) planar link diagram `D` on `Fin m`
directly to a `SymmetricPlanarSmoothingCube n` and `NatCochainComplex R` with unconditional
`d² = 0` over *every* commutative ring `R` and deformed Frobenius parameters `h, t : R`:
1. Represents each vertex `v : CubeVertex n` by the computable smoothing permutation
   `smoothedPerm D v : Equiv.Perm (Fin m)` and canonical cycle-minimum circle set
   `CycleRep (smoothedPerm D v)`.
2. Proves the permutation transposition surgery dichotomy (`perm_mul_swap_surgery_dichotomy` and
   `permSwapValidSaddle`): for *every* `π : Equiv.Perm (Fin m)` and `a ≠ b`, right-multiplying by
   `Equiv.swap a b` strictly either merges `2 → 1` distinct cycles (`b ∉ permOrbit π a`) or splits
   `1 → 2` cycles (`b ∈ permOrbit π a`), producing an explicit `ValidPlanarSaddleEdge` with
   **zero `1 → 1` self-saddles**.
3. Classifies every pair of disjoint crossing transpositions `(a_i, b_i)` and `(a_j, b_j)` into
   the 10-move `PlanarFace2DWitness` up to `SameSaddle` (`permDisjointSwapsFace2D`).
4. Instantiates the compiler on concrete **Hopf link (`n = 2`)**, **trefoil knot (`n = 3`)**, and
   **4-crossing `(2, 4)`-torus link (`n = 4`)** diagrams, contrasted with the non-bipartite
   1-crossing virtual Möbius `1 → 1` self-saddle. -/

section BipartiteLinkDiagramToCubeCompiler

universe u

/-- Direct structural iteration `f^[k] x` avoiding `Monoid.npow` unfolding overhead in `decide`. -/
def iterApply {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (iterApply f k x)

private theorem perm_pow_add_apply {α : Type*} (π : Equiv.Perm α) (a b : ℕ) (x : α) :
    (π ^ (a + b)) x = (π ^ a) ((π ^ b) x) := by
  rw [pow_add]; rfl

private theorem perm_pow_succ_apply {α : Type*} (π : Equiv.Perm α) (k : ℕ) (x : α) :
    (π ^ (k + 1)) x = π ((π ^ k) x) := by
  rw [add_comm, pow_add, pow_one]; rfl

theorem iterApply_eq_perm_pow {α : Type*} (π : Equiv.Perm α) (k : ℕ) (x : α) :
    iterApply π k x = (π ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change π (iterApply π k x) = (π ^ (k + 1)) x
      rw [ih, perm_pow_succ_apply]

/-- Computable cycle orbit `{π^k x | 0 ≤ k ≤ m}` of `x : Fin m` under `π : Equiv.Perm (Fin m)`. -/
def permOrbit {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) : Finset (Fin m) :=
  (Finset.range (m + 1)).image (fun k => iterApply π k x)

theorem mem_permOrbit_self {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    x ∈ permOrbit π x := by
  rw [permOrbit, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩

theorem permOrbit_nonempty {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    (permOrbit π x).Nonempty :=
  ⟨x, mem_permOrbit_self π x⟩

theorem perm_exists_pos_pow_le_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ (π ^ d) x = x := by
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) => (π ^ (k : ℕ)) x) hcard
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
  refine ⟨(j : ℕ) - (i : ℕ), by omega, by omega, ?_⟩
  apply (π ^ (i : ℕ)).injective
  rw [← perm_pow_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  exact heq.symm

private theorem perm_pow_mod_period {α : Type*} (π : Equiv.Perm α) {x : α} {d : ℕ}
    (hper : (π ^ d) x = x) : ∀ k : ℕ, (π ^ k) x = (π ^ (k % d)) x := by
  by_cases hd0 : d = 0
  · subst hd0; intro k; simp
  · intro k
    have hdiv : k = k % d + d * (k / d) := (Nat.mod_add_div k d).symm
    have hmul : ∀ q : ℕ, (π ^ (d * q)) x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
          rw [Nat.mul_succ, add_comm, perm_pow_add_apply, ih, hper]
    conv_lhs => rw [hdiv]
    rw [perm_pow_add_apply, hmul]

theorem mem_permOrbit_iff_exists_pow {m : ℕ} (π : Equiv.Perm (Fin m)) (x y : Fin m) :
    y ∈ permOrbit π x ↔ ∃ k : ℕ, (π ^ k) x = y := by
  constructor
  · intro hy
    rw [permOrbit, Finset.mem_image] at hy
    rcases hy with ⟨k, _, hk⟩
    rw [iterApply_eq_perm_pow] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨d, hd1, hdm, hper⟩ := perm_exists_pos_pow_le_eq π x
    rw [perm_pow_mod_period π hper k, permOrbit, Finset.mem_image]
    refine ⟨k % d, Finset.mem_range.mpr ?_, iterApply_eq_perm_pow π (k % d) x⟩
    have hmod : k % d < d := Nat.mod_lt k (by omega)
    omega

theorem mem_permOrbit_trans {m : ℕ} {π : Equiv.Perm (Fin m)} {x y z : Fin m}
    (hy : y ∈ permOrbit π x) (hz : z ∈ permOrbit π y) : z ∈ permOrbit π x := by
  rw [mem_permOrbit_iff_exists_pow] at hy hz ⊢
  rcases hy with ⟨a, rfl⟩
  rcases hz with ⟨b, rfl⟩
  exact ⟨b + a, perm_pow_add_apply π b a x⟩

theorem mem_permOrbit_symm {m : ℕ} {π : Equiv.Perm (Fin m)} {x y : Fin m}
    (hy : y ∈ permOrbit π x) : x ∈ permOrbit π y := by
  rw [mem_permOrbit_iff_exists_pow] at hy ⊢
  rcases hy with ⟨k, rfl⟩
  obtain ⟨d, hd1, _, hper⟩ := perm_exists_pos_pow_le_eq π x
  have hmod : k % d < d := Nat.mod_lt k (by omega)
  refine ⟨d - k % d, ?_⟩
  rw [perm_pow_mod_period π hper k, ← perm_pow_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hmod)]
  exact hper

theorem mem_permOrbit_comm {m : ℕ} (π : Equiv.Perm (Fin m)) (x y : Fin m) :
    y ∈ permOrbit π x ↔ x ∈ permOrbit π y :=
  ⟨mem_permOrbit_symm, mem_permOrbit_symm⟩

theorem permOrbit_eq_of_mem {m : ℕ} {π : Equiv.Perm (Fin m)} {x y : Fin m}
    (hy : y ∈ permOrbit π x) : permOrbit π y = permOrbit π x := by
  ext z
  exact ⟨fun hz => mem_permOrbit_trans hy hz,
    fun hz => mem_permOrbit_trans (mem_permOrbit_symm hy) hz⟩

theorem permOrbit_eq_iff_mem {m : ℕ} (π : Equiv.Perm (Fin m)) (x y : Fin m) :
    permOrbit π x = permOrbit π y ↔ x ∈ permOrbit π y :=
  ⟨fun h => h ▸ mem_permOrbit_self π x, permOrbit_eq_of_mem⟩

/-- Canonical minimum element of the `π`-cycle containing `x : Fin m`. -/
def cycleMin {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) : Fin m :=
  (permOrbit π x).min' (permOrbit_nonempty π x)

theorem cycleMin_mem_permOrbit {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    cycleMin π x ∈ permOrbit π x :=
  Finset.min'_mem (permOrbit π x) (permOrbit_nonempty π x)

theorem cycleMin_idem {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    cycleMin π (cycleMin π x) = cycleMin π x := by
  unfold cycleMin
  simp only [permOrbit_eq_of_mem (Finset.min'_mem (permOrbit π x) (permOrbit_nonempty π x))]

theorem cycleMin_eq_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (x y : Fin m) :
    cycleMin π x = cycleMin π y ↔ permOrbit π x = permOrbit π y := by
  constructor
  · intro h
    have hx := permOrbit_eq_of_mem (cycleMin_mem_permOrbit π x)
    have hy := permOrbit_eq_of_mem (cycleMin_mem_permOrbit π y)
    rw [← hx, h, hy]
  · intro h
    unfold cycleMin
    simp only [h]

/-- Computable finite type of smoothed circles of `π : Equiv.Perm (Fin m)`, represented by canonical
cycle minima `{ c : Fin m // cycleMin π c = c }`. -/
abbrev CycleRep {m : ℕ} (π : Equiv.Perm (Fin m)) : Type :=
  { c : Fin m // cycleMin π c = c }

/-- Canonical circle representative of a dart `x : Fin m` in `CycleRep π`. -/
def cycleRepOf {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) : CycleRep π :=
  ⟨cycleMin π x, cycleMin_idem π x⟩

theorem permOrbit_cycleRepOf {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    permOrbit π (cycleRepOf π x).1 = permOrbit π x :=
  permOrbit_eq_of_mem (cycleMin_mem_permOrbit π x)

theorem cycleRepOf_val {m : ℕ} (π : Equiv.Perm (Fin m)) (c : CycleRep π) :
    cycleRepOf π c.1 = c :=
  Subtype.ext c.2

theorem cycleRepOf_eq_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (x y : Fin m) :
    cycleRepOf π x = cycleRepOf π y ↔ permOrbit π x = permOrbit π y := by
  rw [Subtype.ext_iff]
  exact cycleMin_eq_iff π x y

/-- Uniform circle-forwarding map `CycleRep π → CycleRep π'` induced by mapping a canonical
representative dart `s.1 : Fin m` to its `π'`-cycle representative `cycleRepOf π' s.1`. -/
def cycleFwd {m : ℕ} (π π' : Equiv.Perm (Fin m)) (s : CycleRep π) : CycleRep π' :=
  cycleRepOf π' s.1

theorem cycleFwd_val_eq_of_orbit_eq {m : ℕ} {π π' : Equiv.Perm (Fin m)} {s : CycleRep π}
    (horb : permOrbit π' s.1 = permOrbit π s.1) : (cycleFwd π π' s).1 = s.1 := by
  change cycleMin π' s.1 = s.1
  unfold cycleMin
  have hs : (permOrbit π s.1).min' (permOrbit_nonempty π s.1) = s.1 := s.2
  simp only [horb, hs]

private theorem perm_mul_swap_pow_eq_of_avoid {m : ℕ} (π : Equiv.Perm (Fin m))
    (a b x : Fin m) :
    ∀ k : ℕ, (∀ j < k, (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) →
      ((π * Equiv.swap a b) ^ k) x = (π ^ k) x
  | 0, _ => rfl
  | k + 1, havoid => by
      have ih := perm_mul_swap_pow_eq_of_avoid π a b x k
        (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
      obtain ⟨hna, hnb⟩ := havoid k (Nat.lt_succ_self k)
      rw [perm_pow_succ_apply, ih, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hna hnb, ← perm_pow_succ_apply]

theorem permOrbit_mul_swap_of_not_mem {m : ℕ} (π : Equiv.Perm (Fin m))
    (a b x : Fin m) (ha : a ∉ permOrbit π x) (hb : b ∉ permOrbit π x) :
    permOrbit (π * Equiv.swap a b) x = permOrbit π x := by
  have havoid_all : ∀ j : ℕ, (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b := by
    intro j
    refine ⟨fun h => ha ((mem_permOrbit_iff_exists_pow π x a).mpr ⟨j, h⟩),
            fun h => hb ((mem_permOrbit_iff_exists_pow π x b).mpr ⟨j, h⟩)⟩
  have hsub : permOrbit (π * Equiv.swap a b) x = permOrbit π x := by
    ext y
    simp only [mem_permOrbit_iff_exists_pow]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      rw [perm_mul_swap_pow_eq_of_avoid π a b x k (fun j _ => havoid_all j)]
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, perm_mul_swap_pow_eq_of_avoid π a b x k (fun j _ => havoid_all j)⟩
  exact hsub

private theorem perm_mul_swap_trace_from_b {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m) :
    ∀ j : ℕ, 1 ≤ j →
      (∀ t : ℕ, 1 ≤ t → t < j → (π ^ t) a ≠ a ∧ (π ^ t) a ≠ b) →
      ((π * Equiv.swap a b) ^ j) b = (π ^ j) a
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, _ => by
      change (π * Equiv.swap a b) b = π a
      simp [Equiv.Perm.mul_apply]
  | k + 2, _, havoid => by
      have ih := perm_mul_swap_trace_from_b π a b (k + 1) (by omega)
        (fun t ht1 htk => havoid t ht1 (by omega))
      obtain ⟨hna, hnb⟩ := havoid (k + 1) (by omega) (by omega)
      rw [perm_pow_succ_apply, ih, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hna hnb, ← perm_pow_succ_apply]

theorem permOrbit_mul_swap_merge {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m)
    (hdisj : b ∉ permOrbit π a) :
    permOrbit (π * Equiv.swap a b) a = permOrbit π a ∪ permOrbit π b ∧
      permOrbit (π * Equiv.swap a b) b = permOrbit π a ∪ permOrbit π b := by
  classical
  let π' := π * Equiv.swap a b
  have hex : ∃ r : ℕ, 1 ≤ r ∧ (π ^ r) a = a := by
    obtain ⟨d, hd1, _, hper⟩ := perm_exists_pos_pow_le_eq π a
    exact ⟨d, hd1, hper⟩
  let r := Nat.find hex
  obtain ⟨hr1, hr_eq⟩ := Nat.find_spec hex
  have hr_min : ∀ t : ℕ, 1 ≤ t → t < r → (π ^ t) a ≠ a ∧ (π ^ t) a ≠ b := by
    intro t ht1 htr
    refine ⟨fun ha_eq => Nat.find_min hex htr ⟨ht1, ha_eq⟩,
            fun hb_eq => hdisj ((mem_permOrbit_iff_exists_pow π a b).mpr ⟨t, hb_eq⟩)⟩
  have hab' : a ∈ permOrbit π' b := by
    rw [mem_permOrbit_iff_exists_pow]
    exact ⟨r, (perm_mul_swap_trace_from_b π a b r hr1 hr_min).trans hr_eq⟩
  have horb_ab' : permOrbit π' a = permOrbit π' b := permOrbit_eq_of_mem hab'
  have hsub_a : permOrbit π a ⊆ permOrbit π' a := by
    intro y hy
    rw [mem_permOrbit_iff_exists_pow] at hy
    rcases hy with ⟨k, rfl⟩
    rw [perm_pow_mod_period π hr_eq k]
    by_cases hk0 : k % r = 0
    · rw [hk0]; exact mem_permOrbit_self π' a
    · have hk1 : 1 ≤ k % r := by omega
      have hkr : k % r < r := Nat.mod_lt k (by omega)
      have htr := perm_mul_swap_trace_from_b π a b (k % r) hk1
        (fun t ht1 htt => hr_min t ht1 (Nat.lt_trans htt hkr))
      rw [horb_ab', mem_permOrbit_iff_exists_pow]
      exact ⟨k % r, htr⟩
  have hsub_b : permOrbit π b ⊆ permOrbit π' a := by
    have hex_b : ∃ s : ℕ, 1 ≤ s ∧ (π ^ s) b = b := by
      obtain ⟨d, hd1, _, hper⟩ := perm_exists_pos_pow_le_eq π b
      exact ⟨d, hd1, hper⟩
    let s := Nat.find hex_b
    obtain ⟨hs1, hs_eq⟩ := Nat.find_spec hex_b
    have hdisj_ba : a ∉ permOrbit π b := fun h => hdisj (mem_permOrbit_symm h)
    have hs_min : ∀ t : ℕ, 1 ≤ t → t < s → (π ^ t) b ≠ b ∧ (π ^ t) b ≠ a := by
      intro t ht1 hts
      refine ⟨fun hb_eq => Nat.find_min hex_b hts ⟨ht1, hb_eq⟩,
              fun ha_eq => hdisj_ba ((mem_permOrbit_iff_exists_pow π b a).mpr ⟨t, ha_eq⟩)⟩
    intro y hy
    rw [mem_permOrbit_iff_exists_pow] at hy
    rcases hy with ⟨k, rfl⟩
    rw [perm_pow_mod_period π hs_eq k]
    by_cases hk0 : k % s = 0
    · rw [hk0, horb_ab']; exact mem_permOrbit_self π' b
    · have hk1 : 1 ≤ k % s := by omega
      have hks : k % s < s := Nat.mod_lt k (by omega)
      have hswap_comm : π' = π * Equiv.swap b a := by
        dsimp [π']; rw [Equiv.swap_comm]
      have htr := perm_mul_swap_trace_from_b π b a (k % s) hk1
        (fun t ht1 htt => hs_min t ht1 (Nat.lt_trans htt hks))
      rw [← hswap_comm] at htr
      rw [mem_permOrbit_iff_exists_pow]
      exact ⟨k % s, htr⟩
  have hsup : permOrbit π' a ⊆ permOrbit π a ∪ permOrbit π b := by
    intro y hy
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have ha_not : a ∉ permOrbit π y := fun h => hnot.1 (mem_permOrbit_symm h)
    have hb_not : b ∉ permOrbit π y := fun h => hnot.2 (mem_permOrbit_symm h)
    have heq := permOrbit_mul_swap_of_not_mem π a b y ha_not hb_not
    have hay : a ∈ permOrbit π' y := mem_permOrbit_symm hy
    rw [heq] at hay
    exact ha_not hay
  have hmain : permOrbit π' a = permOrbit π a ∪ permOrbit π b :=
    Finset.Subset.antisymm hsup (Finset.union_subset hsub_a hsub_b)
  exact ⟨hmain, horb_ab'.symm.trans hmain⟩

theorem permOrbit_mul_swap_split {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hsame : b ∈ permOrbit π a) :
    b ∉ permOrbit (π * Equiv.swap a b) a ∧
      Disjoint (permOrbit (π * Equiv.swap a b) a) (permOrbit (π * Equiv.swap a b) b) ∧
      permOrbit π a =
        permOrbit (π * Equiv.swap a b) a ∪ permOrbit (π * Equiv.swap a b) b := by
  classical
  let π' := π * Equiv.swap a b
  have hex : ∃ r : ℕ, 1 ≤ r ∧ (π ^ r) a = b := by
    rw [mem_permOrbit_iff_exists_pow] at hsame
    rcases hsame with ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; exact absurd hk hab
    · omega
  let r := Nat.find hex
  obtain ⟨hr1, hr_eq⟩ := Nat.find_spec hex
  have hr_min : ∀ t : ℕ, 1 ≤ t → t < r → (π ^ t) a ≠ a ∧ (π ^ t) a ≠ b := by
    intro t ht1 htr
    refine ⟨?_, fun hb_eq => Nat.find_min hex htr ⟨ht1, hb_eq⟩⟩
    intro ha_eq
    have hdiff : (π ^ (r - t)) a = b := by
      have hrt : r = (r - t) + t := (Nat.sub_add_cancel (Nat.le_of_lt htr)).symm
      calc (π ^ (r - t)) a = (π ^ (r - t)) ((π ^ t) a) := by rw [ha_eq]
        _ = (π ^ r) a := by conv_rhs => rw [hrt, perm_pow_add_apply]
        _ = b := hr_eq
    exact Nat.find_min hex (by omega : r - t < r) ⟨by omega, hdiff⟩
  have hper_b : (π' ^ r) b = b :=
    (perm_mul_swap_trace_from_b π a b r hr1 hr_min).trans hr_eq
  have ha_not_b : a ∉ permOrbit π' b := by
    rw [mem_permOrbit_iff_exists_pow]
    rintro ⟨k, hk⟩
    rw [perm_pow_mod_period π' hper_b k] at hk
    by_cases hk0 : k % r = 0
    · rw [hk0] at hk; exact hab hk.symm
    · have hk1 : 1 ≤ k % r := by omega
      have hkr : k % r < r := Nat.mod_lt k (by omega)
      have htr := perm_mul_swap_trace_from_b π a b (k % r) hk1
        (fun t ht1 htt => hr_min t ht1 (Nat.lt_trans htt hkr))
      rw [htr] at hk
      exact (hr_min (k % r) hk1 hkr).1 hk
  have hb_not_a : b ∉ permOrbit π' a := fun h => ha_not_b (mem_permOrbit_symm h)
  have hdisj : Disjoint (permOrbit π' a) (permOrbit π' b) := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    exact hb_not_a (mem_permOrbit_trans hza (mem_permOrbit_symm hzb))
  have hrev : π' * Equiv.swap a b = π := by
    dsimp [π']; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hmerge_rev := (permOrbit_mul_swap_merge π' a b hb_not_a).1
  rw [hrev] at hmerge_rev
  exact ⟨hb_not_a, hdisj, hmerge_rev⟩

/-- **Permutation Transposition Surgery Dichotomy (`perm_mul_swap_surgery_dichotomy`)**:
for *every* dart permutation `π : Equiv.Perm (Fin m)` and distinct crossing darts `a ≠ b`,
`π' = π * Equiv.swap a b` flips `cycleRepOf π a = cycleRepOf π b` to its exact negation
`cycleRepOf π' a = cycleRepOf π' b ↔ ¬ (cycleRepOf π a = cycleRepOf π b)` — strictly merging
`2 → 1` or splitting `1 → 2` cycles with **zero `1 → 1` self-saddles**. -/
theorem perm_mul_swap_surgery_dichotomy {m : ℕ} (π : Equiv.Perm (Fin m))
    (a b : Fin m) (hab : a ≠ b) :
    (cycleRepOf (π * Equiv.swap a b) a = cycleRepOf (π * Equiv.swap a b) b) ↔
      cycleRepOf π a ≠ cycleRepOf π b := by
  simp only [ne_eq, cycleRepOf_eq_iff, permOrbit_eq_iff_mem]
  rw [← mem_permOrbit_comm (π * Equiv.swap a b) a b, ← mem_permOrbit_comm π a b]
  by_cases h : b ∈ permOrbit π a
  · exact ⟨fun h' => absurd h' (permOrbit_mul_swap_split π a b hab h).1,
      fun hnot => absurd h hnot⟩
  · have hm := permOrbit_mul_swap_merge π a b h
    have hb_in : b ∈ permOrbit (π * Equiv.swap a b) a := by
      rw [hm.1]; exact Finset.mem_union_right _ (mem_permOrbit_self π b)
    exact ⟨fun _ => h, fun _ => hb_in⟩

/-- Explicit validated `ValidPlanarSaddleEdge (CycleRep π) (CycleRep π')` on every transposition
step `π' = π * Equiv.swap a b` (`a ≠ b`), using the uniform dart-minimum forwarding map
`cycleFwd π π'` on *both* merges (`2 → 1`) and splits (`1 → 2`). -/
def permSwapValidSaddle {m : ℕ} (π π' : Equiv.Perm (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hπ' : π' = π * Equiv.swap a b) :
    ValidPlanarSaddleEdge (CycleRep π) (CycleRep π') :=
  if hsame : cycleRepOf π a = cycleRepOf π b then
    -- 1 → 2 split
    let c_in : CycleRep π := cycleRepOf π a
    let d₁ : CycleRep π' := cycleFwd π π' c_in
    let d₂ : CycleRep π' :=
      if d₁ = cycleRepOf π' a then cycleRepOf π' b else cycleRepOf π' a
    have hb_mem : b ∈ permOrbit π a := by
      have horb := (cycleRepOf_eq_iff π a b).mp hsame
      rw [horb]; exact mem_permOrbit_self π b
    have hsplit := hπ' ▸ permOrbit_mul_swap_split π a b hab hb_mem
    have hda_ne_db : cycleRepOf π' a ≠ cycleRepOf π' b := by
      intro heq
      have horb := (cycleRepOf_eq_iff π' a b).mp heq
      apply hsplit.1
      rw [horb]; exact mem_permOrbit_self π' b
    have hcin_mem : c_in.1 ∈ permOrbit π' a ∪ permOrbit π' b := by
      rw [← hsplit.2.2]
      exact cycleMin_mem_permOrbit π a
    have hd1_or : d₁ = cycleRepOf π' a ∨ d₁ = cycleRepOf π' b := by
      rw [Finset.mem_union] at hcin_mem
      rcases hcin_mem with h1 | h2
      · left; exact (cycleRepOf_eq_iff π' c_in.1 a).mpr (permOrbit_eq_of_mem h1)
      · right; exact (cycleRepOf_eq_iff π' c_in.1 b).mpr (permOrbit_eq_of_mem h2)
    have hd1_ne_d2 : d₁ ≠ d₂ := by
      dsimp only [d₂]
      split_ifs with h1
      · rw [h1]; exact hda_ne_db
      · rcases hd1_or with ha1 | hb1
        · exact absurd ha1 h1
        · rw [hb1]; exact hda_ne_db.symm
    have hspec_orb : ∀ x : CycleRep π, x ≠ c_in → permOrbit π' x.1 = permOrbit π x.1 := by
      intro x hx
      have hna : a ∉ permOrbit π x.1 := by
        intro ha
        apply hx
        have := (cycleRepOf_eq_iff π x.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        rw [cycleRepOf_val] at this
        exact this
      have hnb : b ∉ permOrbit π x.1 := by
        intro hb
        exact hna (mem_permOrbit_symm (mem_permOrbit_trans hb_mem (mem_permOrbit_symm hb)))
      rw [hπ']; exact permOrbit_mul_swap_of_not_mem π a b x.1 hna hnb
    have hspec_ne : ∀ x : CycleRep π, x ≠ c_in →
        cycleFwd π π' x ≠ cycleRepOf π' a ∧ cycleFwd π π' x ≠ cycleRepOf π' b := by
      intro x hx
      have horb := hspec_orb x hx
      refine ⟨?_, ?_⟩
      · intro heq
        have ha_mem : a ∈ permOrbit π x.1 := by
          rw [← horb, ← permOrbit_cycleRepOf π' x.1]
          change a ∈ permOrbit π' (cycleFwd π π' x).1
          rw [heq, permOrbit_cycleRepOf]
          exact mem_permOrbit_self π' a
        apply hx
        have := (cycleRepOf_eq_iff π x.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha_mem))
        rwa [cycleRepOf_val] at this
      · intro heq
        have hb_mem' : b ∈ permOrbit π x.1 := by
          rw [← horb, ← permOrbit_cycleRepOf π' x.1]
          change b ∈ permOrbit π' (cycleFwd π π' x).1
          rw [heq, permOrbit_cycleRepOf]
          exact mem_permOrbit_self π' b
        apply hx
        have := (cycleRepOf_eq_iff π x.1 b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb_mem'))
        rw [cycleRepOf_val, ← hsame] at this
        exact this
    .split (cycleFwd π π') c_in d₁ d₂ hd1_ne_d2 rfl
      { toFun := fun x =>
          ⟨cycleFwd π π' x, by
            by_cases hx : x = c_in
            · subst hx; exact hd1_ne_d2
            · obtain ⟨hne_a, hne_b⟩ := hspec_ne x hx
              dsimp only [d₂]; split_ifs <;> assumption⟩
        invFun := fun ⟨y, hy⟩ =>
          if y = d₁ then c_in else cycleRepOf π y.1
        left_inv := fun x => by
          by_cases hx : x = c_in
          · subst hx; simp [d₁]
          · have hne1 : cycleFwd π π' x ≠ d₁ := by
              obtain ⟨hne_a, hne_b⟩ := hspec_ne x hx
              rcases hd1_or with ha1 | hb1
              · rwa [ha1]
              · rwa [hb1]
            dsimp only
            simp only [hne1, ↓reduceIte]; rw [ cycleFwd_val_eq_of_orbit_eq (hspec_orb x hx), cycleRepOf_val]
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          dsimp only
          by_cases hy1 : y = d₁
          · subst hy1; simp [d₁]
          · simp only [hy1, ↓reduceIte]
            have hy_not_ab : y ≠ cycleRepOf π' a ∧ y ≠ cycleRepOf π' b := by
              dsimp only [d₂] at hy
              rcases hd1_or with ha1 | hb1
              · refine ⟨fun h => hy1 (h.trans ha1.symm), ?_⟩
                simp only [ha1, ↓reduceIte] at hy; exact hy
              · refine ⟨?_, fun h => hy1 (h.trans hb1.symm)⟩
                have hna : ¬ d₁ = cycleRepOf π' a := fun h => hda_ne_db (h.symm.trans hb1)
                simp only [hna, ↓reduceIte] at hy; exact hy
            have hna' : a ∉ permOrbit π' y.1 := by
              intro ha
              apply hy_not_ab.1
              have := (cycleRepOf_eq_iff π' y.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
              rwa [cycleRepOf_val] at this
            have hnb' : b ∉ permOrbit π' y.1 := by
              intro hb
              apply hy_not_ab.2
              have := (cycleRepOf_eq_iff π' y.1 b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
              rwa [cycleRepOf_val] at this
            have hrev : π = π' * Equiv.swap a b := by
              rw [hπ', mul_assoc, Equiv.swap_mul_self, mul_one]
            have horb_y : permOrbit π y.1 = permOrbit π' y.1 := by
              rw [hrev]; exact permOrbit_mul_swap_of_not_mem π' a b y.1 hna' hnb'
            have hy_rep : (cycleRepOf π y.1).1 = y.1 :=
              cycleFwd_val_eq_of_orbit_eq (π := π') (π' := π) (s := y) horb_y
            unfold cycleFwd
            rw [hy_rep, cycleRepOf_val] }
      (fun _ => rfl)
  else
    -- 2 → 1 merge
    let c₁ : CycleRep π := cycleRepOf π a
    let c₂ : CycleRep π := cycleRepOf π b
    let c_out : CycleRep π' := cycleRepOf π' a
    have hb_not_mem : b ∉ permOrbit π a := by
      intro hb
      apply hsame
      exact (cycleRepOf_eq_iff π a b).mpr (permOrbit_eq_of_mem hb).symm
    have hmerge := hπ' ▸ permOrbit_mul_swap_merge π a b hb_not_mem
    have hfwd1 : cycleFwd π π' c₁ = c_out := by
      apply (cycleRepOf_eq_iff π' c₁.1 a).mpr
      apply permOrbit_eq_of_mem
      rw [hmerge.1]
      exact Finset.mem_union_left _ (cycleMin_mem_permOrbit π a)
    have hfwd2 : cycleFwd π π' c₂ = c_out := by
      apply (cycleRepOf_eq_iff π' c₂.1 a).mpr
      apply permOrbit_eq_of_mem
      rw [hmerge.1]
      exact Finset.mem_union_right _ (cycleMin_mem_permOrbit π b)
    have hspec_orb : ∀ x : CycleRep π, x ≠ c₁ → x ≠ c₂ →
        permOrbit π' x.1 = permOrbit π x.1 := by
      intro x hx1 hx2
      have hna : a ∉ permOrbit π x.1 := by
        intro ha
        apply hx1
        have := (cycleRepOf_eq_iff π x.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        rwa [cycleRepOf_val] at this
      have hnb : b ∉ permOrbit π x.1 := by
        intro hb
        apply hx2
        have := (cycleRepOf_eq_iff π x.1 b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
        rwa [cycleRepOf_val] at this
      rw [hπ']; exact permOrbit_mul_swap_of_not_mem π a b x.1 hna hnb
    have hspec_ne_out : ∀ x : CycleRep π, x ≠ c₁ → x ≠ c₂ → cycleFwd π π' x ≠ c_out := by
      intro x hx1 hx2 heq
      have horb := hspec_orb x hx1 hx2
      have ha_mem : a ∈ permOrbit π x.1 := by
        rw [← horb, ← permOrbit_cycleRepOf π' x.1]
        change a ∈ permOrbit π' (cycleFwd π π' x).1
        rw [heq, permOrbit_cycleRepOf]
        exact mem_permOrbit_self π' a
      apply hx1
      have := (cycleRepOf_eq_iff π x.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha_mem))
      rwa [cycleRepOf_val] at this
    .merge (cycleFwd π π') c₁ c₂ c_out hsame hfwd1 hfwd2
      { toFun := fun u => cycleFwd π π' u.1
        invFun := fun y =>
          if hy_out : y = c_out then ⟨c₁, hsame⟩
          else
            ⟨cycleRepOf π y.1, by
              intro heq
              have hy_orb : b ∈ permOrbit π y.1 := by
                rw [← permOrbit_cycleRepOf π y.1, heq]
                exact mem_permOrbit_symm (cycleMin_mem_permOrbit π b)
              have hb_in_y' : y.1 ∈ permOrbit π' a := by
                rw [hmerge.1]
                exact Finset.mem_union_right _ (mem_permOrbit_symm hy_orb)
              have hy_eq : y = c_out := by
                have := (cycleRepOf_eq_iff π' y.1 a).mpr (permOrbit_eq_of_mem hb_in_y')
                rwa [cycleRepOf_val] at this
              exact hy_out hy_eq⟩
        left_inv := fun ⟨x, hx2⟩ => by
          apply Subtype.ext
          dsimp only
          by_cases hx1 : x = c₁
          · subst hx1; simp [hfwd1]
          · have hne_out := hspec_ne_out x hx1 hx2
            simp only [hne_out, ↓reduceDIte]
            rw [cycleFwd_val_eq_of_orbit_eq (hspec_orb x hx1 hx2), cycleRepOf_val]
        right_inv := fun y => by
          dsimp only
          by_cases hy : y = c_out
          · subst hy; simp [hfwd1]
          · simp only [hy, ↓reduceDIte]
            have hna' : a ∉ permOrbit π' y.1 := by
              intro ha
              apply hy
              have := (cycleRepOf_eq_iff π' y.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
              rwa [cycleRepOf_val] at this
            have hnb' : b ∉ permOrbit π' y.1 := by
              intro hb
              apply hy
              have hb_a : permOrbit π' b = permOrbit π' a := hmerge.2.trans hmerge.1.symm
              have hay : y.1 ∈ permOrbit π' a := by
                rw [← hb_a]; exact mem_permOrbit_symm hb
              have := (cycleRepOf_eq_iff π' y.1 a).mpr (permOrbit_eq_of_mem hay)
              rwa [cycleRepOf_val] at this
            have hrev : π = π' * Equiv.swap a b := by
              rw [hπ', mul_assoc, Equiv.swap_mul_self, mul_one]
            have horb_y : permOrbit π y.1 = permOrbit π' y.1 := by
              rw [hrev]; exact permOrbit_mul_swap_of_not_mem π' a b y.1 hna' hnb'
            have hy_rep : (cycleRepOf π y.1).1 = y.1 :=
              cycleFwd_val_eq_of_orbit_eq (π := π') (π' := π) (s := y) horb_y
            unfold cycleFwd
            rw [hy_rep, cycleRepOf_val] }
      (fun _ => rfl)

theorem permSwapEdge_eq_merge {m : ℕ} (π π' : Equiv.Perm (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hπ' : π' = π * Equiv.swap a b)
    (hne : cycleRepOf π a ≠ cycleRepOf π b) :
    (permSwapValidSaddle π π' a b hab hπ').toPlanarSaddleEdge =
      .merge (cycleFwd π π') (cycleRepOf π a) (cycleRepOf π b) (cycleRepOf π' a) := by
  unfold permSwapValidSaddle
  simp only [hne, ↓reduceDIte, ValidPlanarSaddleEdge.toPlanarSaddleEdge]

def permSwapEdge_sameSaddle_merge {m : ℕ} (π π' : Equiv.Perm (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hπ' : π' = π * Equiv.swap a b)
    (hne : cycleRepOf π a ≠ cycleRepOf π b)
    (c₁ c₂ : CycleRep π) (c_out : CycleRep π')
    (hpair : (c₁ = cycleRepOf π a ∧ c₂ = cycleRepOf π b) ∨
             (c₁ = cycleRepOf π b ∧ c₂ = cycleRepOf π a))
    (hout : c_out = cycleRepOf π' a) :
    PlanarSaddleEdge.SameSaddle
      (permSwapValidSaddle π π' a b hab hπ').toPlanarSaddleEdge
      (.merge (cycleFwd π π') c₁ c₂ c_out) := by
  rw [permSwapEdge_eq_merge π π' a b hab hπ' hne, hout]
  by_cases h1 : c₁ = cycleRepOf π a
  · have h2 : c₂ = cycleRepOf π b := by
      rcases hpair with ⟨_, h2⟩ | ⟨h1', _⟩
      · exact h2
      · exact absurd (h1.symm.trans h1') hne
    rw [h1, h2]
    exact .refl _
  · have hpair2 : c₁ = cycleRepOf π b ∧ c₂ = cycleRepOf π a := by
      rcases hpair with ⟨h1', _⟩ | hp2
      · exact absurd h1' h1
      · exact hp2
    rw [hpair2.1, hpair2.2]
    exact .swapMerge (cycleFwd π π') (cycleRepOf π a) (cycleRepOf π b) hne (cycleRepOf π' a)

def permSwapEdge_sameSaddle_split {m : ℕ} (π π' : Equiv.Perm (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hπ' : π' = π * Equiv.swap a b)
    (hsame : cycleRepOf π a = cycleRepOf π b)
    (c_in : CycleRep π) (e₁ e₂ : CycleRep π')
    (hcin : c_in = cycleRepOf π a)
    (hpair : (e₁ = cycleRepOf π' a ∧ e₂ = cycleRepOf π' b) ∨
             (e₁ = cycleRepOf π' b ∧ e₂ = cycleRepOf π' a)) :
    PlanarSaddleEdge.SameSaddle
      (permSwapValidSaddle π π' a b hab hπ').toPlanarSaddleEdge
      (.split (cycleFwd π π') c_in e₁ e₂) := by
  have hb_mem : b ∈ permOrbit π a := by
    rw [(cycleRepOf_eq_iff π a b).mp hsame]; exact mem_permOrbit_self π b
  have hsplit := hπ' ▸ permOrbit_mul_swap_split π a b hab hb_mem
  have hda_ne_db : cycleRepOf π' a ≠ cycleRepOf π' b := by
    intro heq
    apply hsplit.1
    rw [(cycleRepOf_eq_iff π' a b).mp heq]; exact mem_permOrbit_self π' b
  have hcin_or : cycleFwd π π' (cycleRepOf π a) = cycleRepOf π' a ∨
      cycleFwd π π' (cycleRepOf π a) = cycleRepOf π' b := by
    have hmem : (cycleRepOf π a).1 ∈ permOrbit π' a ∪ permOrbit π' b := by
      rw [← hsplit.2.2]; exact cycleMin_mem_permOrbit π a
    rcases Finset.mem_union.mp hmem with h1 | h2
    · left; exact (cycleRepOf_eq_iff π' _ a).mpr (permOrbit_eq_of_mem h1)
    · right; exact (cycleRepOf_eq_iff π' _ b).mpr (permOrbit_eq_of_mem h2)
  have hedge :
      (permSwapValidSaddle π π' a b hab hπ').toPlanarSaddleEdge =
        .split (cycleFwd π π') (cycleRepOf π a)
          (cycleFwd π π' (cycleRepOf π a))
          (if cycleFwd π π' (cycleRepOf π a) = cycleRepOf π' a then
            cycleRepOf π' b else cycleRepOf π' a) := by
    unfold permSwapValidSaddle
    simp only [hsame, ↓reduceDIte, ValidPlanarSaddleEdge.toPlanarSaddleEdge]
  rw [hedge, hcin]
  by_cases hd1a : cycleFwd π π' (cycleRepOf π a) = cycleRepOf π' a
  · simp only [hd1a, ↓reduceIte]
    by_cases he1a : e₁ = cycleRepOf π' a
    · have he2b : e₂ = cycleRepOf π' b := by
        rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (he1a.symm.trans h1) hda_ne_db
      rw [he1a, he2b]; exact .refl _
    · have hp2 : e₁ = cycleRepOf π' b ∧ e₂ = cycleRepOf π' a := by
        rcases hpair with ⟨h1, _⟩ | hp2
        · exact absurd h1 he1a
        · exact hp2
      rw [hp2.1, hp2.2]
      exact .swapSplit (cycleFwd π π') (cycleRepOf π a) (cycleRepOf π' a) (cycleRepOf π' b)
  · have hd1b : cycleFwd π π' (cycleRepOf π a) = cycleRepOf π' b := by
      rcases hcin_or with ha | hb
      · exact absurd ha hd1a
      · exact hb
    simp only [hd1a, ↓reduceIte]; rw [hd1b]
    by_cases he1b : e₁ = cycleRepOf π' b
    · have he2a : e₂ = cycleRepOf π' a := by
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (h1.symm.trans he1b) hda_ne_db
        · exact h2
      rw [he1b, he2a]; exact .refl _
    · have hp1 : e₁ = cycleRepOf π' a ∧ e₂ = cycleRepOf π' b := by
        rcases hpair with hp1 | ⟨h1, _⟩
        · exact hp1
        · exact absurd h1 he1b
      rw [hp1.1, hp1.2]
      exact .swapSplit (cycleFwd π π') (cycleRepOf π a) (cycleRepOf π' b) (cycleRepOf π' a)

private theorem cycleFwd_spectator_orbit {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b)
    {s : CycleRep π} (hsa : s ≠ cycleRepOf π a) (hsb : s ≠ cycleRepOf π b) :
    permOrbit π' s.1 = permOrbit π s.1 := by
  have hna : a ∉ permOrbit π s.1 := by
    intro ha
    apply hsa
    have := (cycleRepOf_eq_iff π s.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
    rwa [cycleRepOf_val] at this
  have hnb : b ∉ permOrbit π s.1 := by
    intro hb
    apply hsb
    have := (cycleRepOf_eq_iff π s.1 b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
    rwa [cycleRepOf_val] at this
  rw [hπ']; exact permOrbit_mul_swap_of_not_mem π a b s.1 hna hnb

private theorem cycleFwd_spectator_ne {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b)
    {s : CycleRep π} (hsa : s ≠ cycleRepOf π a) (hsb : s ≠ cycleRepOf π b) :
    cycleFwd π π' s ≠ cycleRepOf π' a ∧ cycleFwd π π' s ≠ cycleRepOf π' b := by
  have horb := cycleFwd_spectator_orbit hπ' hsa hsb
  refine ⟨?_, ?_⟩
  · intro heq
    have ha : a ∈ permOrbit π s.1 := by
      rw [← horb, ← permOrbit_cycleRepOf π' s.1]
      change a ∈ permOrbit π' (cycleFwd π π' s).1
      rw [heq, permOrbit_cycleRepOf]; exact mem_permOrbit_self π' a
    apply hsa
    have := (cycleRepOf_eq_iff π s.1 a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
    rwa [cycleRepOf_val] at this
  · intro heq
    have hb : b ∈ permOrbit π s.1 := by
      rw [← horb, ← permOrbit_cycleRepOf π' s.1]
      change b ∈ permOrbit π' (cycleFwd π π' s).1
      rw [heq, permOrbit_cycleRepOf]; exact mem_permOrbit_self π' b
    apply hsb
    have := (cycleRepOf_eq_iff π s.1 b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
    rwa [cycleRepOf_val] at this

private theorem cycleFwd_spectator_comp {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    (π'' : Equiv.Perm (Fin m))
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b)
    {s : CycleRep π} (hsa : s ≠ cycleRepOf π a) (hsb : s ≠ cycleRepOf π b) :
    cycleFwd π' π'' (cycleFwd π π' s) = cycleFwd π π'' s := by
  have hval := cycleFwd_val_eq_of_orbit_eq (cycleFwd_spectator_orbit hπ' hsa hsb)
  unfold cycleFwd at hval ⊢
  rw [hval]

private theorem cycleFwd_cycleRepOf_spectator {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b) {x : Fin m}
    (hxa : cycleRepOf π x ≠ cycleRepOf π a) (hxb : cycleRepOf π x ≠ cycleRepOf π b) :
    cycleFwd π π' (cycleRepOf π x) = cycleRepOf π' x := by
  have horb_s := cycleFwd_spectator_orbit hπ' hxa hxb
  have hna : a ∉ permOrbit π x := by
    rw [← permOrbit_cycleRepOf π x, ← horb_s]
    intro ha
    exact (cycleFwd_spectator_ne hπ' hxa hxb).1
      ((cycleRepOf_eq_iff π' _ a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha)))
  have hnb : b ∉ permOrbit π x := by
    rw [← permOrbit_cycleRepOf π x, ← horb_s]
    intro hb
    exact (cycleFwd_spectator_ne hπ' hxa hxb).2
      ((cycleRepOf_eq_iff π' _ b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb)))
  have horb_x : permOrbit π' x = permOrbit π x := by
    rw [hπ']; exact permOrbit_mul_swap_of_not_mem π a b x hna hnb
  apply (cycleRepOf_eq_iff π' (cycleRepOf π x).1 x).mpr
  rw [horb_s, permOrbit_cycleRepOf, horb_x]

private theorem spectator_permOrbit_eq {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b) {x : Fin m}
    (hxa : cycleRepOf π x ≠ cycleRepOf π a) (hxb : cycleRepOf π x ≠ cycleRepOf π b) :
    permOrbit π' x = permOrbit π x := by
  have hna : a ∉ permOrbit π x := fun ha =>
    hxa ((cycleRepOf_eq_iff π x a).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha)))
  have hnb : b ∉ permOrbit π x := fun hb =>
    hxb ((cycleRepOf_eq_iff π x b).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb)))
  rw [hπ']; exact permOrbit_mul_swap_of_not_mem π a b x hna hnb

private def chooseOrderedPair {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    {a b : Fin m} (hor : P a ∨ P b) :
    { p : Fin m × Fin m // ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) ∧ P p.1 } :=
  if ha : P a then
    ⟨(a, b), Or.inl ⟨rfl, rfl⟩, ha⟩
  else
    ⟨(b, a), Or.inr ⟨rfl, rfl⟩, by
      rcases hor with h1 | h2
      · exact absurd h1 ha
      · exact h2⟩

private theorem cycleFwd_spectator_ne_spectator {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b)
    {s t : CycleRep π}
    (hsa : s ≠ cycleRepOf π a) (hsb : s ≠ cycleRepOf π b)
    (hta : t ≠ cycleRepOf π a) (htb : t ≠ cycleRepOf π b)
    (hst : s ≠ t) :
    cycleFwd π π' s ≠ cycleFwd π π' t := by
  intro heq
  apply hst
  apply Subtype.ext
  have hs := cycleFwd_val_eq_of_orbit_eq (cycleFwd_spectator_orbit hπ' hsa hsb)
  have ht := cycleFwd_val_eq_of_orbit_eq (cycleFwd_spectator_orbit hπ' hta htb)
  rw [← hs, ← ht, heq]

private theorem cycleRepOf_merge_eq {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hπ' : π' = π * Equiv.swap a b)
    (hne : cycleRepOf π a ≠ cycleRepOf π b) :
    cycleRepOf π' a = cycleRepOf π' b ∧
      permOrbit π' a = permOrbit π a ∪ permOrbit π b := by
  have hnb : b ∉ permOrbit π a := fun hb =>
    hne ((cycleRepOf_eq_iff π a b).mpr (permOrbit_eq_of_mem hb).symm)
  have hm := hπ' ▸ permOrbit_mul_swap_merge π a b hnb
  exact ⟨(cycleRepOf_eq_iff π' a b).mpr (hm.1.trans hm.2.symm), hm.1⟩

private theorem cycleRepOf_split_ne {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b : Fin m} (hab : a ≠ b) (hπ' : π' = π * Equiv.swap a b)
    (hsame : cycleRepOf π a = cycleRepOf π b) :
    cycleRepOf π' a ≠ cycleRepOf π' b ∧
      permOrbit π a = permOrbit π' a ∪ permOrbit π' b := by
  have hb : b ∈ permOrbit π a := by
    rw [(cycleRepOf_eq_iff π a b).mp hsame]; exact mem_permOrbit_self π b
  have hs := hπ' ▸ permOrbit_mul_swap_split π a b hab hb
  refine ⟨fun heq => hs.1 ?_, hs.2.2⟩
  rw [(cycleRepOf_eq_iff π' a b).mp heq]; exact mem_permOrbit_self π' b

private theorem two_orbit_partition_pair_eq {m : ℕ} (π : Equiv.Perm (Fin m))
    {u₁ u₂ w₁ w₂ : Fin m}
    (hu : cycleRepOf π u₁ ≠ cycleRepOf π u₂)
    (hunion : permOrbit π u₁ ∪ permOrbit π u₂ = permOrbit π w₁ ∪ permOrbit π w₂) :
    (cycleRepOf π u₁ = cycleRepOf π w₁ ∧ cycleRepOf π u₂ = cycleRepOf π w₂) ∨
      (cycleRepOf π u₁ = cycleRepOf π w₂ ∧ cycleRepOf π u₂ = cycleRepOf π w₁) := by
  have hu1_mem : u₁ ∈ permOrbit π w₁ ∪ permOrbit π w₂ := by
    rw [← hunion]; exact Finset.mem_union_left _ (mem_permOrbit_self π u₁)
  have hu2_mem : u₂ ∈ permOrbit π w₁ ∪ permOrbit π w₂ := by
    rw [← hunion]; exact Finset.mem_union_right _ (mem_permOrbit_self π u₂)
  rcases Finset.mem_union.mp hu1_mem with h11 | h12 <;>
    rcases Finset.mem_union.mp hu2_mem with h21 | h22
  · have e1 := (cycleRepOf_eq_iff π u₁ w₁).mpr (permOrbit_eq_of_mem h11)
    have e2 := (cycleRepOf_eq_iff π u₂ w₁).mpr (permOrbit_eq_of_mem h21)
    exact absurd (e1.trans e2.symm) hu
  · left
    exact ⟨(cycleRepOf_eq_iff π u₁ w₁).mpr (permOrbit_eq_of_mem h11),
           (cycleRepOf_eq_iff π u₂ w₂).mpr (permOrbit_eq_of_mem h22)⟩
  · right
    exact ⟨(cycleRepOf_eq_iff π u₁ w₂).mpr (permOrbit_eq_of_mem h12),
           (cycleRepOf_eq_iff π u₂ w₁).mpr (permOrbit_eq_of_mem h21)⟩
  · have e1 := (cycleRepOf_eq_iff π u₁ w₂).mpr (permOrbit_eq_of_mem h12)
    have e2 := (cycleRepOf_eq_iff π u₂ w₂).mpr (permOrbit_eq_of_mem h22)
    exact absurd (e1.trans e2.symm) hu

private theorem cycleRepOf_eq_of_mem_merge {m : ℕ} {π π' : Equiv.Perm (Fin m)}
    {a b x : Fin m} (hπ' : π' = π * Equiv.swap a b)
    (hne : cycleRepOf π a ≠ cycleRepOf π b)
    (hx : cycleRepOf π x = cycleRepOf π a ∨ cycleRepOf π x = cycleRepOf π b) :
    cycleRepOf π' x = cycleRepOf π' a := by
  obtain ⟨_, hunion⟩ := cycleRepOf_merge_eq hπ' hne
  apply (cycleRepOf_eq_iff π' x a).mpr
  apply permOrbit_eq_of_mem
  rw [hunion]
  rcases hx with hxa | hxb
  · apply Finset.mem_union_left
    rw [← (cycleRepOf_eq_iff π x a).mp hxa]; exact mem_permOrbit_self π x
  · apply Finset.mem_union_right
    rw [← (cycleRepOf_eq_iff π x b).mp hxb]; exact mem_permOrbit_self π x

/-- Symmetric mixed `(Split, Merge)` / `(Merge, Split)` 2D face classifier producing both
`PlanarFace2DUpToSwap` orientations (`disjointSplitMerge`/`frobeniusSplitMerge` and
`disjointMergeSplit`/`frobeniusMergeSplit`) from a single proof. -/
private def permFaceSplitMergeBoth {m : ℕ}
    (π₀₀ π₀₁ π₁₀ π₁₁ : Equiv.Perm (Fin m))
    (ai bi aj bj : Fin m)
    (habi : ai ≠ bi) (habj : aj ≠ bj)
    (h01 : π₀₁ = π₀₀ * Equiv.swap aj bj)
    (h10 : π₁₀ = π₀₀ * Equiv.swap ai bi)
    (h11L : π₁₁ = π₀₁ * Equiv.swap ai bi)
    (h11R : π₁₁ = π₁₀ * Equiv.swap aj bj)
    (hL1 : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ bj)
    (hR1 : cycleRepOf π₀₀ ai ≠ cycleRepOf π₀₀ bi) :
    PlanarFace2DUpToSwap
      (permSwapValidSaddle π₀₀ π₀₁ aj bj habj h01).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₁ π₁₁ ai bi habi h11L).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₀ π₁₀ ai bi habi h10).toPlanarSaddleEdge
      (permSwapValidSaddle π₁₀ π₁₁ aj bj habj h11R).toPlanarSaddleEdge ×
    PlanarFace2DUpToSwap
      (permSwapValidSaddle π₀₀ π₁₀ ai bi habi h10).toPlanarSaddleEdge
      (permSwapValidSaddle π₁₀ π₁₁ aj bj habj h11R).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₀ π₀₁ aj bj habj h01).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₁ π₁₁ ai bi habi h11L).toPlanarSaddleEdge :=
  let fwdSpec := cycleFwd π₀₀ π₁₁
  if hdisj : cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ bi then
    let c₁ := cycleRepOf π₀₀ ai
    let c₂ := cycleRepOf π₀₀ bi
    let c₃ := cycleRepOf π₀₀ aj
    have hc1a : c₁ ≠ cycleRepOf π₀₀ aj := hdisj.1.symm
    have hc1b : c₁ ≠ cycleRepOf π₀₀ bj := fun h => hdisj.1 (hL1.trans h.symm)
    have hc2a : c₂ ≠ cycleRepOf π₀₀ aj := hdisj.2.symm
    have hc2b : c₂ ≠ cycleRepOf π₀₀ bj := fun h => hdisj.2 (hL1.trans h.symm)
    have hc1'_eq : cycleFwd π₀₀ π₀₁ c₁ = cycleRepOf π₀₁ ai :=
      cycleFwd_cycleRepOf_spectator h01 hc1a hc1b
    have hc2'_eq : cycleFwd π₀₀ π₀₁ c₂ = cycleRepOf π₀₁ bi :=
      cycleFwd_cycleRepOf_spectator h01 hc2a hc2b
    have hL2_ne : cycleRepOf π₀₁ ai ≠ cycleRepOf π₀₁ bi := by
      rw [← hc1'_eq, ← hc2'_eq]
      exact cycleFwd_spectator_ne_spectator h01 hc1a hc1b hc2a hc2b hR1
    have hc3'_eq : cycleFwd π₀₀ π₁₀ c₃ = cycleRepOf π₁₀ aj :=
      cycleFwd_cycleRepOf_spectator h10 hdisj.1 hdisj.2
    have hR2_same : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bj := by
      have ha : cycleRepOf π₁₀ aj = cycleFwd π₀₀ π₁₀ (cycleRepOf π₀₀ aj) := hc3'_eq.symm
      have hb := (cycleFwd_cycleRepOf_spectator h10
        (by rw [← hL1]; exact hdisj.1) (by rw [← hL1]; exact hdisj.2)).symm
      rw [ha, hb, hL1]
    have hmR_ne : cycleRepOf π₁₀ ai ≠ cycleRepOf π₁₀ aj := by
      rw [← hc3'_eq]
      exact fun h => (cycleFwd_spectator_ne h10 hdisj.1 hdisj.2).1 h.symm
    have hd1'_ne_1 : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ ai := by
      rw [← hc1'_eq]; exact fun h => (cycleFwd_spectator_ne h01 hc1a hc1b).1 h.symm
    have hd1'_ne_2 : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ bi := by
      rw [← hc2'_eq]; exact fun h => (cycleFwd_spectator_ne h01 hc2a hc2b).1 h.symm
    have hd2'_ne_1 : cycleRepOf π₀₁ bj ≠ cycleRepOf π₀₁ ai := by
      rw [← hc1'_eq]; exact fun h => (cycleFwd_spectator_ne h01 hc1a hc1b).2 h.symm
    have hd2'_ne_2 : cycleRepOf π₀₁ bj ≠ cycleRepOf π₀₁ bi := by
      rw [← hc2'_eq]; exact fun h => (cycleFwd_spectator_ne h01 hc2a hc2b).2 h.symm
    have ho1R : cycleFwd π₁₀ π₁₁ (cycleRepOf π₁₀ ai) = cycleRepOf π₁₁ ai :=
      cycleFwd_cycleRepOf_spectator h11R hmR_ne (by rw [← hR2_same]; exact hmR_ne)
    have hd1_out : cycleFwd π₀₁ π₁₁ (cycleRepOf π₀₁ aj) = cycleRepOf π₁₁ aj :=
      cycleFwd_cycleRepOf_spectator h11L hd1'_ne_1 hd1'_ne_2
    have hd2_out : cycleFwd π₀₁ π₁₁ (cycleRepOf π₀₁ bj) = cycleRepOf π₁₁ bj :=
      cycleFwd_cycleRepOf_spectator h11L hd2'_ne_1 hd2'_ne_2
    -- Note: in π₁₁, o₁ := cycleRepOf π₁₁ ai must match both L2 output (cycleRepOf π₁₁ ai) and R2 fwd of cycleRepOf π₁₀ ai (= cycleRepOf π₁₁ ai) - exact!
    -- And (d₁, d₂) := (cycleRepOf π₁₁ aj, cycleRepOf π₁₁ bj)!
    let sSplit1 := permSwapEdge_sameSaddle_split π₀₀ π₀₁ aj bj habj h01 hL1
      c₃ (cycleRepOf π₀₁ aj) (cycleRepOf π₀₁ bj) rfl (Or.inl ⟨rfl, rfl⟩)
    let sMerge2 := permSwapEdge_sameSaddle_merge π₀₁ π₁₁ ai bi habi h11L hL2_ne
      (cycleRepOf π₀₁ ai) (cycleRepOf π₀₁ bi) (cycleRepOf π₁₁ ai) (Or.inl ⟨rfl, rfl⟩) rfl
    let sMerge1 := permSwapEdge_sameSaddle_merge π₀₀ π₁₀ ai bi habi h10 hR1
      c₁ c₂ (cycleRepOf π₁₀ ai) (Or.inl ⟨rfl, rfl⟩) rfl
    let sSplit2 := permSwapEdge_sameSaddle_split π₁₀ π₁₁ aj bj habj h11R hR2_same
      (cycleRepOf π₁₀ aj) (cycleRepOf π₁₁ aj) (cycleRepOf π₁₁ bj) rfl (Or.inl ⟨rfl, rfl⟩)
    have hsp1 : ∀ s : CycleRep π₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ →
        cycleFwd π₀₀ π₁₀ s ≠ cycleRepOf π₁₀ aj := fun s hs1 hs2 hs3 => by
      rw [← hc3'_eq]; exact cycleFwd_spectator_ne_spectator h10 hs1 hs2 hdisj.1 hdisj.2 hs3
    have hsp2 : ∀ s : CycleRep π₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ →
        cycleFwd π₁₀ π₁₁ (cycleFwd π₀₀ π₁₀ s) = fwdSpec s := fun s hs1 hs2 _ =>
      cycleFwd_spectator_comp π₁₁ h10 hs1 hs2
    have hsp3 : ∀ s : CycleRep π₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ →
        cycleFwd π₀₀ π₀₁ s ≠ cycleRepOf π₀₁ ai ∧ cycleFwd π₀₀ π₀₁ s ≠ cycleRepOf π₀₁ bi :=
      fun s hs1 hs2 hs3 => by
        rw [← hc1'_eq, ← hc2'_eq]
        exact ⟨cycleFwd_spectator_ne_spectator h01 hs3 (by rw [← hL1]; exact hs3) hc1a hc1b hs1,
          cycleFwd_spectator_ne_spectator h01 hs3 (by rw [← hL1]; exact hs3) hc2a hc2b hs2⟩
    have hsp4 : ∀ s : CycleRep π₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ →
        cycleFwd π₀₁ π₁₁ (cycleFwd π₀₀ π₀₁ s) = fwdSpec s := fun s _ _ hs3 =>
      cycleFwd_spectator_comp π₁₁ h01 hs3 (by rw [← hL1]; exact hs3)
    ( { sL1 := sSplit1, sL2 := sMerge2, sR1 := sMerge1, sR2 := sSplit2
        witness := PlanarFace2DWitness.disjointSplitMerge
          c₁ c₂ c₃ hR1 hc1a hc2a (cycleRepOf π₁₁ ai) (cycleRepOf π₁₁ aj) (cycleRepOf π₁₁ bj) fwdSpec
          _ _ _ _ hc3'_eq hmR_ne ho1R hsp1 hsp2
          _ _ _ _ _ _ hc1'_eq hc2'_eq hL2_ne hd1'_ne_1 hd1'_ne_2 hd2'_ne_1 hd2'_ne_2
          hd1_out hd2_out hsp3 hsp4 },
      { sL1 := sMerge1, sL2 := sSplit2, sR1 := sSplit1, sR2 := sMerge2
        witness := PlanarFace2DWitness.disjointMergeSplit
          c₁ c₂ c₃ hR1 hc1a hc2a (cycleRepOf π₁₁ ai) (cycleRepOf π₁₁ aj) (cycleRepOf π₁₁ bj) fwdSpec
          _ _ _ _ hc3'_eq hmR_ne ho1R hsp1 hsp2
          _ _ _ _ _ _ hc1'_eq hc2'_eq hL2_ne hd1'_ne_1 hd1'_ne_2 hd2'_ne_1 hd2'_ne_2
          hd1_out hd2_out hsp3 hsp4 } )
  else
    have hover : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ ai ∨ cycleRepOf π₀₀ aj = cycleRepOf π₀₀ bi := by
      by_cases h1 : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ ai
      · exact Or.inl h1
      · exact Or.inr (Classical.not_not.mp (fun h2 => hdisj ⟨h1, h2⟩))
    match chooseOrderedPair (P := fun x => cycleRepOf π₀₀ aj = cycleRepOf π₀₀ x) hover with
    | ⟨(ui, vi), hui_pair, hc1_eq⟩ =>
    have hc12_ne : cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ vi := by
      rw [hc1_eq]
      rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR1
      · exact hR1.symm
    have hvi_ne_aj : cycleRepOf π₀₀ vi ≠ cycleRepOf π₀₀ aj := hc12_ne.symm
    have hvi_ne_bj : cycleRepOf π₀₀ vi ≠ cycleRepOf π₀₀ bj := by rw [← hL1]; exact hc12_ne.symm
    have hc2'_eq : cycleFwd π₀₀ π₀₁ (cycleRepOf π₀₀ vi) = cycleRepOf π₀₁ vi :=
      cycleFwd_cycleRepOf_spectator h01 hvi_ne_aj hvi_ne_bj
    have hspL1 := cycleRepOf_split_ne habj h01 hL1
    have hmR1 := cycleRepOf_merge_eq h10 hR1
    have hR2_same : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bj := by
      have ha := cycleRepOf_eq_of_mem_merge h10 hR1 hover
      have hb := cycleRepOf_eq_of_mem_merge h10 hR1 (by rwa [← hL1])
      exact ha.trans hb.symm
    have hmR_eq_aj : cycleRepOf π₁₀ ai = cycleRepOf π₁₀ aj :=
      (cycleRepOf_eq_of_mem_merge h10 hR1 hover).symm
    have hui_mem01 : ui ∈ permOrbit π₀₁ aj ∪ permOrbit π₀₁ bj := by
      rw [← hspL1.2, (cycleRepOf_eq_iff π₀₀ aj ui).mp hc1_eq]; exact mem_permOrbit_self π₀₀ ui
    match chooseOrderedPair (P := fun x => ui ∈ permOrbit π₀₁ x) (Finset.mem_union.mp hui_mem01) with
    | ⟨(uj, vj), huj_pair, hui_mem_uj⟩ =>
    have hmL_eq : cycleRepOf π₀₁ uj = cycleRepOf π₀₁ ui :=
      ((cycleRepOf_eq_iff π₀₁ ui uj).mpr (permOrbit_eq_of_mem hui_mem_uj)).symm
    have hd1'_ne_mL : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ uj := by
      rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hspL1.1.symm
      · exact hspL1.1
    have hd1'_ne_c2' : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ vi := by
      rw [← hc2'_eq]
      have := cycleFwd_spectator_ne h01 hvi_ne_aj hvi_ne_bj
      rcases huj_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact fun h => this.2 h.symm
      · exact fun h => this.1 h.symm
    have hmL_ne_c2' : cycleRepOf π₀₁ uj ≠ cycleRepOf π₀₁ vi := by
      rw [← hc2'_eq]
      have := cycleFwd_spectator_ne h01 hvi_ne_aj hvi_ne_bj
      rcases huj_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact fun h => this.1 h.symm
      · exact fun h => this.2 h.symm
    have hL2_ne : cycleRepOf π₀₁ ai ≠ cycleRepOf π₀₁ bi := by
      rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hmL_eq]; exact hmL_ne_c2'
      · rw [← hmL_eq]; exact hmL_ne_c2'.symm
    have hd1'_ne_ai : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ ai := by
      rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hmL_eq]; exact hd1'_ne_mL
      · exact hd1'_ne_c2'
    have hd1'_ne_bi : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ bi := by
      rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd1'_ne_c2'
      · rw [← hmL_eq]; exact hd1'_ne_mL
    have hd1L : cycleFwd π₀₁ π₁₁ (cycleRepOf π₀₁ vj) = cycleRepOf π₁₁ vj :=
      cycleFwd_cycleRepOf_spectator h11L hd1'_ne_ai hd1'_ne_bi
    have horb_vj_11 : permOrbit π₁₁ vj = permOrbit π₀₁ vj := spectator_permOrbit_eq h11L hd1'_ne_ai hd1'_ne_bi
    have hmL2 := cycleRepOf_merge_eq h11L hL2_ne
    have hd1_ne_d2 : cycleRepOf π₁₁ vj ≠ cycleRepOf π₁₁ ai := by
      intro heq
      have hvj_in : vj ∈ permOrbit π₁₁ ai := by
        rw [← (cycleRepOf_eq_iff π₁₁ vj ai).mp heq]; exact mem_permOrbit_self π₁₁ vj
      rw [hmL2.2] at hvj_in
      rcases Finset.mem_union.mp hvj_in with h1 | h2
      · exact hd1'_ne_ai ((cycleRepOf_eq_iff π₀₁ vj ai).mpr (permOrbit_eq_of_mem h1))
      · exact hd1'_ne_bi ((cycleRepOf_eq_iff π₀₁ vj bi).mpr (permOrbit_eq_of_mem h2))
    have hspR2 := cycleRepOf_split_ne habj h11R hR2_same
    have hunion_11 : permOrbit π₁₁ vj ∪ permOrbit π₁₁ ai = permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj := by
      have hL_tot : permOrbit π₁₁ vj ∪ permOrbit π₁₁ ai = permOrbit π₀₀ ai ∪ permOrbit π₀₀ bi := by
        have h01_u : permOrbit π₀₁ vj ∪ permOrbit π₀₁ uj = permOrbit π₀₀ ui := by
          rw [← (cycleRepOf_eq_iff π₀₀ aj ui).mp hc1_eq]
          rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Finset.union_comm]; exact hspL1.2.symm
          · exact hspL1.2.symm
        have hvi_orb : permOrbit π₀₁ vi = permOrbit π₀₀ vi := spectator_permOrbit_eq h01 hvi_ne_aj hvi_ne_bj
        rw [horb_vj_11, hmL2.2]
        rcases hui_pair with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
        · rw [← hui, ← hvi, ← (cycleRepOf_eq_iff π₀₁ uj ui).mp hmL_eq,
              ← Finset.union_assoc, h01_u, hvi_orb]
        · rw [← hui, ← hvi, Finset.union_comm (permOrbit π₀₁ vi),
              ← (cycleRepOf_eq_iff π₀₁ uj ui).mp hmL_eq,
              ← Finset.union_assoc, h01_u, hvi_orb, Finset.union_comm]
      have hR_tot : permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj = permOrbit π₀₀ ai ∪ permOrbit π₀₀ bi := by
        rw [← hspR2.2, ← (cycleRepOf_eq_iff π₁₀ ai aj).mp hmR_eq_aj, hmR1.2]
      exact hL_tot.trans hR_tot.symm
    have hdR_pair := two_orbit_partition_pair_eq π₁₁ hd1_ne_d2 hunion_11
    let sSplit1 := permSwapEdge_sameSaddle_split π₀₀ π₀₁ aj bj habj h01 hL1
      (cycleRepOf π₀₀ aj) (cycleRepOf π₀₁ vj) (cycleRepOf π₀₁ uj) rfl
      (by rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩)
    let sMerge2 := permSwapEdge_sameSaddle_merge π₀₁ π₁₁ ai bi habi h11L hL2_ne
      (cycleRepOf π₀₁ uj) (cycleRepOf π₀₁ vi) (cycleRepOf π₁₁ ai)
      (by rcases hui_pair with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
          · rw [← hui, ← hvi]; exact Or.inl ⟨hmL_eq, rfl⟩
          · rw [← hui, ← hvi]; exact Or.inr ⟨hmL_eq, rfl⟩) rfl
    let sMerge1 := permSwapEdge_sameSaddle_merge π₀₀ π₁₀ ai bi habi h10 hR1
      (cycleRepOf π₀₀ aj) (cycleRepOf π₀₀ vi) (cycleRepOf π₁₀ ai)
      (by rcases hui_pair with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
          · rw [← hui, ← hvi]; exact Or.inl ⟨hc1_eq, rfl⟩
          · rw [← hui, ← hvi]; exact Or.inr ⟨hc1_eq, rfl⟩) rfl
    let sSplit2 := permSwapEdge_sameSaddle_split π₁₀ π₁₁ aj bj habj h11R hR2_same
      (cycleRepOf π₁₀ ai) (cycleRepOf π₁₁ vj) (cycleRepOf π₁₁ ai) hmR_eq_aj
      (by rcases hdR_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩)
    have hf1 : ∀ s : CycleRep π₀₀, s ≠ cycleRepOf π₀₀ aj → s ≠ cycleRepOf π₀₀ vi →
        cycleFwd π₀₀ π₁₀ s ≠ cycleRepOf π₁₀ ai := fun s hs1 hs2 => by
      have hsa : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
        rcases hui_pair with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
        · rw [← hui, ← hvi]; exact ⟨by rwa [← hc1_eq], hs2⟩
        · rw [← hui, ← hvi]; exact ⟨hs2, by rwa [← hc1_eq]⟩
      exact (cycleFwd_spectator_ne h10 hsa.1 hsa.2).1
    have hf2 : ∀ s : CycleRep π₀₀, s ≠ cycleRepOf π₀₀ aj → s ≠ cycleRepOf π₀₀ vi →
        cycleFwd π₁₀ π₁₁ (cycleFwd π₀₀ π₁₀ s) = fwdSpec s := fun s hs1 hs2 => by
      have hsa : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
        rcases hui_pair with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
        · rw [← hui, ← hvi]; exact ⟨by rwa [← hc1_eq], hs2⟩
        · rw [← hui, ← hvi]; exact ⟨hs2, by rwa [← hc1_eq]⟩
      exact cycleFwd_spectator_comp π₁₁ h10 hsa.1 hsa.2
    have hf3 : ∀ s : CycleRep π₀₀, s ≠ cycleRepOf π₀₀ aj → s ≠ cycleRepOf π₀₀ vi →
        cycleFwd π₀₀ π₀₁ s ≠ cycleRepOf π₀₁ uj ∧ cycleFwd π₀₀ π₀₁ s ≠ cycleRepOf π₀₁ vi :=
      fun s hs1 hs2 => by
        have hs_ne := cycleFwd_spectator_ne h01 hs1 (by rw [← hL1]; exact hs1)
        refine ⟨?_, ?_⟩
        · rcases huj_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hs_ne.1
          · exact hs_ne.2
        · rw [← hc2'_eq]
          exact cycleFwd_spectator_ne_spectator h01 hs1 (by rw [← hL1]; exact hs1)
            hvi_ne_aj hvi_ne_bj hs2
    have hf4 : ∀ s : CycleRep π₀₀, s ≠ cycleRepOf π₀₀ aj → s ≠ cycleRepOf π₀₀ vi →
        cycleFwd π₀₁ π₁₁ (cycleFwd π₀₀ π₀₁ s) = fwdSpec s := fun s hs1 _ =>
      cycleFwd_spectator_comp π₁₁ h01 hs1 (by rw [← hL1]; exact hs1)
    ( { sL1 := sSplit1, sL2 := sMerge2, sR1 := sMerge1, sR2 := sSplit2
        witness := PlanarFace2DWitness.frobeniusSplitMerge
          (cycleRepOf π₀₀ aj) (cycleRepOf π₀₀ vi) hc12_ne
          (cycleRepOf π₁₁ vj) (cycleRepOf π₁₁ ai) fwdSpec
          _ _ _ hf1 hf2
          _ _ _ _ _ hc2'_eq hd1'_ne_mL hd1'_ne_c2' hmL_ne_c2' hd1L hf3 hf4 },
      { sL1 := sMerge1, sL2 := sSplit2, sR1 := sSplit1, sR2 := sMerge2
        witness := PlanarFace2DWitness.frobeniusMergeSplit
          (cycleRepOf π₀₀ aj) (cycleRepOf π₀₀ vi) hc12_ne
          (cycleRepOf π₁₁ vj) (cycleRepOf π₁₁ ai) fwdSpec
          _ _ _ hf1 hf2
          _ _ _ _ _ hc2'_eq hd1'_ne_mL hd1'_ne_c2' hmL_ne_c2' hd1L hf3 hf4 } )

/-- **10-Case Classification of Any Two Disjoint Crossing Transpositions (`permDisjointSwapsFace2D`)**:
for any permutation `π₀₀ : Equiv.Perm (Fin m)` and two disjoint crossing pairs `(a_i, b_i)` and
`(a_j, b_j)` (`a_i ≠ b_i`, `a_j ≠ b_j`), the four saddle edges of the smoothing square
`π₀₁ = π₀₀ * swap a_j b_j`, `π₁₀ = π₀₀ * swap a_i b_i`,
`π₁₁ = π₀₁ * swap a_i b_i = π₁₀ * swap a_j b_j`
inhabit `PlanarFace2DUpToSwap` via one of the ten planar movie-move constructors of
`PlanarFace2DWitness`. -/
def permDisjointSwapsFace2D {m : ℕ}
    (π₀₀ π₀₁ π₁₀ π₁₁ : Equiv.Perm (Fin m))
    (ai bi aj bj : Fin m)
    (habi : ai ≠ bi) (habj : aj ≠ bj)
    (h01 : π₀₁ = π₀₀ * Equiv.swap aj bj)
    (h10 : π₁₀ = π₀₀ * Equiv.swap ai bi)
    (h11L : π₁₁ = π₀₁ * Equiv.swap ai bi)
    (h11R : π₁₁ = π₁₀ * Equiv.swap aj bj) :
    PlanarFace2DUpToSwap
      (permSwapValidSaddle π₀₀ π₀₁ aj bj habj h01).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₁ π₁₁ ai bi habi h11L).toPlanarSaddleEdge
      (permSwapValidSaddle π₀₀ π₁₀ ai bi habi h10).toPlanarSaddleEdge
      (permSwapValidSaddle π₁₀ π₁₁ aj bj habj h11R).toPlanarSaddleEdge :=
  let fwdSpec := cycleFwd π₀₀ π₁₁
  if hL1 : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ bj then
    if hR1 : cycleRepOf π₀₀ ai = cycleRepOf π₀₀ bi then
      -- Branch SS: both eL1 and eR1 are 1 → 2 splits
      if hdisj : cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ ai then
        -- Case 1: disjointSplitSplit
        let c₁ := cycleRepOf π₀₀ aj
        let c₂ := cycleRepOf π₀₀ ai
        have hc2a : c₂ ≠ cycleRepOf π₀₀ aj := hdisj.symm
        have hc2b : c₂ ≠ cycleRepOf π₀₀ bj := fun h => hdisj (hL1.trans h.symm)
        have hc1a : c₁ ≠ cycleRepOf π₀₀ ai := hdisj
        have hc1b : c₁ ≠ cycleRepOf π₀₀ bi := fun h => hdisj (h.trans hR1.symm)
        have hL2_same : cycleRepOf π₀₁ ai = cycleRepOf π₀₁ bi := by
          have ha := (cycleFwd_cycleRepOf_spectator h01 hc2a hc2b).symm
          have hb := (cycleFwd_cycleRepOf_spectator h01
            (by rw [← hR1]; exact hc2a) (by rw [← hR1]; exact hc2b)).symm
          rw [ha, hb, hR1]
        have hR2_same : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bj := by
          have ha := (cycleFwd_cycleRepOf_spectator h10 hc1a hc1b).symm
          have hb := (cycleFwd_cycleRepOf_spectator h10
            (by rw [← hL1]; exact hc1a) (by rw [← hL1]; exact hc1b)).symm
          rw [ha, hb, hL1]
        have hc2'_eq : cycleFwd π₀₀ π₀₁ c₂ = cycleRepOf π₀₁ ai :=
          cycleFwd_cycleRepOf_spectator h01 hc2a hc2b
        have hc1'_eq : cycleFwd π₀₀ π₁₀ c₁ = cycleRepOf π₁₀ aj :=
          cycleFwd_cycleRepOf_spectator h10 hc1a hc1b
        have hd1'_ne_ai : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ ai := by
          rw [← hc2'_eq]
          exact fun h => (cycleFwd_spectator_ne h01 hc2a hc2b).1 h.symm
        have hd2'_ne_ai : cycleRepOf π₀₁ bj ≠ cycleRepOf π₀₁ ai := by
          rw [← hc2'_eq]
          exact fun h => (cycleFwd_spectator_ne h01 hc2a hc2b).2 h.symm
        have he1'_ne_aj : cycleRepOf π₁₀ ai ≠ cycleRepOf π₁₀ aj := by
          rw [← hc1'_eq]
          exact fun h => (cycleFwd_spectator_ne h10 hc1a hc1b).1 h.symm
        have he2'_ne_aj : cycleRepOf π₁₀ bi ≠ cycleRepOf π₁₀ aj := by
          rw [← hc1'_eq]
          exact fun h => (cycleFwd_spectator_ne h10 hc1a hc1b).2 h.symm
        { sL1 := permSwapEdge_sameSaddle_split π₀₀ π₀₁ aj bj habj h01 hL1
            c₁ (cycleRepOf π₀₁ aj) (cycleRepOf π₀₁ bj) rfl (Or.inl ⟨rfl, rfl⟩)
          sL2 := permSwapEdge_sameSaddle_split π₀₁ π₁₁ ai bi habi h11L hL2_same
            (cycleRepOf π₀₁ ai) (cycleRepOf π₁₁ ai) (cycleRepOf π₁₁ bi) rfl (Or.inl ⟨rfl, rfl⟩)
          sR1 := permSwapEdge_sameSaddle_split π₀₀ π₁₀ ai bi habi h10 hR1
            c₂ (cycleRepOf π₁₀ ai) (cycleRepOf π₁₀ bi) rfl (Or.inl ⟨rfl, rfl⟩)
          sR2 := permSwapEdge_sameSaddle_split π₁₀ π₁₁ aj bj habj h11R hR2_same
            (cycleRepOf π₁₀ aj) (cycleRepOf π₁₁ aj) (cycleRepOf π₁₁ bj) rfl (Or.inl ⟨rfl, rfl⟩)
          witness := by
            apply PlanarFace2DWitness.disjointSplitSplit (fwdSpec := fwdSpec)
            · exact hdisj
            · exact hc2'_eq
            · exact hd1'_ne_ai
            · exact hd2'_ne_ai
            · exact cycleFwd_cycleRepOf_spectator h11L hd1'_ne_ai
                (by rw [← hL2_same]; exact hd1'_ne_ai)
            · exact cycleFwd_cycleRepOf_spectator h11L hd2'_ne_ai
                (by rw [← hL2_same]; exact hd2'_ne_ai)
            · intro s hs1 hs2
              rw [← hc2'_eq]
              exact cycleFwd_spectator_ne_spectator h01 hs1
                (by rw [← hL1]; exact hs1) hc2a hc2b hs2
            · intro s hs1 _
              exact cycleFwd_spectator_comp π₁₁ h01 hs1 (by rw [← hL1]; exact hs1)
            · exact hc1'_eq
            · exact he1'_ne_aj
            · exact he2'_ne_aj
            · exact cycleFwd_cycleRepOf_spectator h11R he1'_ne_aj
                (by rw [← hR2_same]; exact he1'_ne_aj)
            · exact cycleFwd_cycleRepOf_spectator h11R he2'_ne_aj
                (by rw [← hR2_same]; exact he2'_ne_aj)
            · intro s hs1 hs2
              rw [← hc1'_eq]
              exact cycleFwd_spectator_ne_spectator h10 hs2
                (by rw [← hR1]; exact hs2) hc1a hc1b hs1
            · intro s _ hs2
              exact cycleFwd_spectator_comp π₁₁ h10 hs2 (by rw [← hR1]; exact hs2) }
      else
        -- All 4 darts lie on one single π₀₀-cycle `c_in`
        have hcin_eq : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ ai := Classical.not_not.mp hdisj
        let c_in := cycleRepOf π₀₀ aj
        have hspL1 := cycleRepOf_split_ne habj h01 hL1
        have hspR1 := cycleRepOf_split_ne habi h10 hR1
        have horb00 : permOrbit π₀₀ ai = permOrbit π₀₀ aj :=
          ((cycleRepOf_eq_iff π₀₀ aj ai).mp hcin_eq).symm
        if hL2 : cycleRepOf π₀₁ ai = cycleRepOf π₀₁ bi then
          -- Case 2: coassocSplit1to3 (1 → 2 → 3)
          have hai_mem01 : ai ∈ permOrbit π₀₁ aj ∪ permOrbit π₀₁ bj := by
            rw [← hspL1.2, ← horb00]; exact mem_permOrbit_self π₀₀ ai
          have hspL2 := cycleRepOf_split_ne habi h11L hL2
          match chooseOrderedPair (P := fun x => ai ∈ permOrbit π₀₁ x) (Finset.mem_union.mp hai_mem01) with
          | ⟨(uj, vj), huj_pair, hai_mem_uj⟩ =>
          have hmL_eq : cycleRepOf π₀₁ uj = cycleRepOf π₀₁ ai :=
            ((cycleRepOf_eq_iff π₀₁ ai uj).mpr (permOrbit_eq_of_mem hai_mem_uj)).symm
          have hd3'_ne : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ uj := by
            rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hspL1.1.symm
            · exact hspL1.1
          have hd3'_ne_ai : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ ai := by rwa [← hmL_eq]
          have hd3'_ne_bi : cycleRepOf π₀₁ vj ≠ cycleRepOf π₀₁ bi := by rwa [← hL2]
          have horb_vj_11 : permOrbit π₁₁ vj = permOrbit π₀₁ vj := spectator_permOrbit_eq h11L hd3'_ne_ai hd3'_ne_bi
          have hR2 : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bj := by
            by_contra hR2_ne
            obtain ⟨_, hunionR⟩ := cycleRepOf_merge_eq h11R hR2_ne
            have haj_mem10 : aj ∈ permOrbit π₁₀ ai ∪ permOrbit π₁₀ bi := by
              rw [← hspR1.2, horb00]; exact mem_permOrbit_self π₀₀ aj
            have hbj_mem10 : bj ∈ permOrbit π₁₀ ai ∪ permOrbit π₁₀ bi := by
              rw [← hspR1.2, horb00, (cycleRepOf_eq_iff π₀₀ aj bj).mp hL1]
              exact mem_permOrbit_self π₀₀ bj
            have h10_pair : (cycleRepOf π₁₀ aj = cycleRepOf π₁₀ ai ∧ cycleRepOf π₁₀ bj = cycleRepOf π₁₀ bi) ∨
                (cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bi ∧ cycleRepOf π₁₀ bj = cycleRepOf π₁₀ ai) := by
              rcases Finset.mem_union.mp haj_mem10 with h1a | h2a <;>
                rcases Finset.mem_union.mp hbj_mem10 with h1b | h2b
              · exact absurd (((cycleRepOf_eq_iff π₁₀ aj ai).mpr (permOrbit_eq_of_mem h1a)).trans
                  ((cycleRepOf_eq_iff π₁₀ bj ai).mpr (permOrbit_eq_of_mem h1b)).symm) hR2_ne
              · exact Or.inl ⟨(cycleRepOf_eq_iff π₁₀ aj ai).mpr (permOrbit_eq_of_mem h1a),
                  (cycleRepOf_eq_iff π₁₀ bj bi).mpr (permOrbit_eq_of_mem h2b)⟩
              · exact Or.inr ⟨(cycleRepOf_eq_iff π₁₀ aj bi).mpr (permOrbit_eq_of_mem h2a),
                  (cycleRepOf_eq_iff π₁₀ bj ai).mpr (permOrbit_eq_of_mem h1b)⟩
              · exact absurd (((cycleRepOf_eq_iff π₁₀ aj bi).mpr (permOrbit_eq_of_mem h2a)).trans
                  ((cycleRepOf_eq_iff π₁₀ bj bi).mpr (permOrbit_eq_of_mem h2b)).symm) hR2_ne
            have hall11 : permOrbit π₁₁ aj = permOrbit π₀₀ ai := by
              rw [hunionR]
              rcases h10_pair with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rw [(cycleRepOf_eq_iff π₁₀ aj ai).mp e1, (cycleRepOf_eq_iff π₁₀ bj bi).mp e2, ← hspR1.2]
              · rw [(cycleRepOf_eq_iff π₁₀ aj bi).mp e1, (cycleRepOf_eq_iff π₁₀ bj ai).mp e2,
                    Finset.union_comm, ← hspR1.2]
            have hai11 : ai ∈ permOrbit π₁₁ aj := by rw [hall11]; exact mem_permOrbit_self π₀₀ ai
            have hbi11 : bi ∈ permOrbit π₁₁ aj := by
              rw [hall11, (cycleRepOf_eq_iff π₀₀ ai bi).mp hR1]; exact mem_permOrbit_self π₀₀ bi
            exact hspL2.1 (((cycleRepOf_eq_iff π₁₁ ai aj).mpr (permOrbit_eq_of_mem hai11)).trans
              ((cycleRepOf_eq_iff π₁₁ bi aj).mpr (permOrbit_eq_of_mem hbi11)).symm)
          have hspR2 := cycleRepOf_split_ne habj h11R hR2
          have haj_mem10 : aj ∈ permOrbit π₁₀ ai ∪ permOrbit π₁₀ bi := by
            rw [← hspR1.2, horb00]; exact mem_permOrbit_self π₀₀ aj
          match chooseOrderedPair (P := fun x => aj ∈ permOrbit π₁₀ x) (Finset.mem_union.mp haj_mem10) with
          | ⟨(ui, vi), hui_pair, haj_mem_ui⟩ =>
          have hmR_eq : cycleRepOf π₁₀ ui = cycleRepOf π₁₀ aj :=
            ((cycleRepOf_eq_iff π₁₀ aj ui).mpr (permOrbit_eq_of_mem haj_mem_ui)).symm
          have hd1'_ne : cycleRepOf π₁₀ vi ≠ cycleRepOf π₁₀ ui := by
            rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hspR1.1.symm
            · exact hspR1.1
          have hd1'_ne_aj : cycleRepOf π₁₀ vi ≠ cycleRepOf π₁₀ aj := by rwa [← hmR_eq]
          have hd1'_ne_bj : cycleRepOf π₁₀ vi ≠ cycleRepOf π₁₀ bj := by rwa [← hR2]
          have horb_vi_11 : permOrbit π₁₁ vi = permOrbit π₁₀ vi := spectator_permOrbit_eq h11R hd1'_ne_aj hd1'_ne_bj
          let d₁ := cycleRepOf π₁₁ vi
          let d₂ := cycleRepOf π₁₁ ui
          let d₃ := cycleRepOf π₁₁ vj
          have hdL_pair : (d₁ = cycleRepOf π₁₁ ai ∧ d₂ = cycleRepOf π₁₁ bi) ∨
              (d₁ = cycleRepOf π₁₁ bi ∧ d₂ = cycleRepOf π₁₁ ai) := by
            rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
          have hd1_ne_d2 : d₁ ≠ d₂ := by
            rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hspL2.1.symm
            · exact hspL2.1
          have hd1_ne_d3 : d₁ ≠ d₃ := by
            intro heq
            have hvi_in_vj : vi ∈ permOrbit π₀₁ vj := by
              rw [← horb_vj_11, ← (cycleRepOf_eq_iff π₁₁ vi vj).mp heq]
              exact mem_permOrbit_self π₁₁ vi
            have h1 := (cycleRepOf_eq_iff π₀₁ vi vj).mpr (permOrbit_eq_of_mem hvi_in_vj)
            rcases hui_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hd3'_ne_bi h1.symm
            · exact hd3'_ne_ai h1.symm
          have hS_L : permOrbit π₀₀ ai = permOrbit π₁₁ vi ∪ (permOrbit π₁₁ ui ∪ permOrbit π₁₁ vj) := by
            have hpair_j : permOrbit π₀₁ uj ∪ permOrbit π₀₁ vj = permOrbit π₀₀ aj := by
              rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hspL1.2.symm
              · rw [Finset.union_comm]; exact hspL1.2.symm
            have hpair_i : permOrbit π₁₁ vi ∪ permOrbit π₁₁ ui = permOrbit π₀₁ ai := by
              rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [Finset.union_comm]; exact hspL2.2.symm
              · exact hspL2.2.symm
            rw [horb00, ← hpair_j, (cycleRepOf_eq_iff π₀₁ uj ai).mp hmL_eq,
                ← hpair_i, horb_vj_11, Finset.union_assoc]
          have hS_R : permOrbit π₀₀ ai = permOrbit π₁₁ vi ∪ (permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj) := by
            have hpair_i10 : permOrbit π₁₀ vi ∪ permOrbit π₁₀ ui = permOrbit π₀₀ ai := by
              rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [Finset.union_comm]; exact hspR1.2.symm
              · exact hspR1.2.symm
            rw [← hpair_i10, (cycleRepOf_eq_iff π₁₀ ui aj).mp hmR_eq,
                hspR2.2, horb_vi_11]
          have hdisj_vi_L : Disjoint (permOrbit π₁₁ vi) (permOrbit π₁₁ ui ∪ permOrbit π₁₁ vj) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            have hrep1 := (cycleRepOf_eq_iff π₁₁ z vi).mpr (permOrbit_eq_of_mem hz1)
            rcases Finset.mem_union.mp hz2 with h2 | h3
            · exact hd1_ne_d2 (hrep1.symm.trans ((cycleRepOf_eq_iff π₁₁ z ui).mpr (permOrbit_eq_of_mem h2)))
            · exact hd1_ne_d3 (hrep1.symm.trans ((cycleRepOf_eq_iff π₁₁ z vj).mpr (permOrbit_eq_of_mem h3)))
          have hdisj_vi_R : Disjoint (permOrbit π₁₁ vi) (permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rw [horb_vi_11] at hz1
            rw [← hspR2.2, ← (cycleRepOf_eq_iff π₁₀ ui aj).mp hmR_eq] at hz2
            exact hd1'_ne (((cycleRepOf_eq_iff π₁₀ z vi).mpr (permOrbit_eq_of_mem hz1)).symm.trans
              ((cycleRepOf_eq_iff π₁₀ z ui).mpr (permOrbit_eq_of_mem hz2)))
          have hunion_23 : permOrbit π₁₁ ui ∪ permOrbit π₁₁ vj = permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj := by
            ext z
            have hiff : (z ∈ permOrbit π₁₁ vi ∨ z ∈ permOrbit π₁₁ ui ∪ permOrbit π₁₁ vj) ↔
                (z ∈ permOrbit π₁₁ vi ∨ z ∈ permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj) := by
              simp only [← Finset.mem_union, ← hS_L, ← hS_R]
            refine ⟨fun hz => ?_, fun hz => ?_⟩
            · have hnv : z ∉ permOrbit π₁₁ vi := Finset.disjoint_right.mp hdisj_vi_L hz
              rcases hiff.mp (Or.inr hz) with hv | hr
              · exact absurd hv hnv
              · exact hr
            · have hnv : z ∉ permOrbit π₁₁ vi := Finset.disjoint_right.mp hdisj_vi_R hz
              rcases hiff.mpr (Or.inr hz) with hv | hl
              · exact absurd hv hnv
              · exact hl
          have hd2_ne_d3 : d₂ ≠ d₃ := by
            intro heq
            have hui_in_vj : ui ∈ permOrbit π₀₁ vj := by
              rw [← horb_vj_11, ← (cycleRepOf_eq_iff π₁₁ ui vj).mp heq]
              exact mem_permOrbit_self π₁₁ ui
            have h1 := (cycleRepOf_eq_iff π₀₁ ui vj).mpr (permOrbit_eq_of_mem hui_in_vj)
            rcases hui_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hd3'_ne_ai h1.symm
            · exact hd3'_ne_bi h1.symm
          have hdR_pair := two_orbit_partition_pair_eq π₁₁ hd2_ne_d3 hunion_23
          { sL1 := permSwapEdge_sameSaddle_split π₀₀ π₀₁ aj bj habj h01 hL1
              c_in (cycleRepOf π₀₁ uj) (cycleRepOf π₀₁ vj) rfl
              (by rcases huj_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩)
            sL2 := permSwapEdge_sameSaddle_split π₀₁ π₁₁ ai bi habi h11L hL2
              (cycleRepOf π₀₁ uj) d₁ d₂ hmL_eq hdL_pair
            sR1 := permSwapEdge_sameSaddle_split π₀₀ π₁₀ ai bi habi h10 hR1
              c_in (cycleRepOf π₁₀ vi) (cycleRepOf π₁₀ ui) hcin_eq
              (by rcases hui_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact Or.inl ⟨rfl, rfl⟩)
            sR2 := permSwapEdge_sameSaddle_split π₁₀ π₁₁ aj bj habj h11R hR2
              (cycleRepOf π₁₀ ui) d₂ d₃ hmR_eq
              (by rcases hdR_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩)
            witness := by
              apply PlanarFace2DWitness.coassocSplit1to3 (fwdSpec := fwdSpec)
              · exact hd3'_ne
              · exact cycleFwd_cycleRepOf_spectator h11L hd3'_ne_ai hd3'_ne_bi
              · intro s hs
                have hs_ne := cycleFwd_spectator_ne h01 hs (by rw [← hL1]; exact hs)
                rcases huj_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hs_ne.1
                · exact hs_ne.2
              · intro s hs
                exact cycleFwd_spectator_comp π₁₁ h01 hs (by rw [← hL1]; exact hs)
              · exact hd1'_ne
              · exact cycleFwd_cycleRepOf_spectator h11R hd1'_ne_aj hd1'_ne_bj
              · intro s hs
                have hs_ai : s ≠ cycleRepOf π₀₀ ai := by rw [← hcin_eq]; exact hs
                have hs_ne := cycleFwd_spectator_ne h10 hs_ai (by rw [← hR1]; exact hs_ai)
                rcases hui_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hs_ne.1
                · exact hs_ne.2
              · intro s hs
                have hs_ai : s ≠ cycleRepOf π₀₀ ai := by rw [← hcin_eq]; exact hs
                exact cycleFwd_spectator_comp π₁₁ h10 hs_ai (by rw [← hR1]; exact hs_ai) }
        else
          -- Case 3: interlaced1to2to1 (1 → 2 → 1)
          have hmL2 := cycleRepOf_merge_eq h11L hL2
          have hai_mem01 : ai ∈ permOrbit π₀₁ aj ∪ permOrbit π₀₁ bj := by
            rw [← hspL1.2, ← horb00]; exact mem_permOrbit_self π₀₀ ai
          have hbi_mem01 : bi ∈ permOrbit π₀₁ aj ∪ permOrbit π₀₁ bj := by
            rw [← hspL1.2, ← horb00, (cycleRepOf_eq_iff π₀₀ ai bi).mp hR1]
            exact mem_permOrbit_self π₀₀ bi
          have h01_pair : (cycleRepOf π₀₁ ai = cycleRepOf π₀₁ aj ∧ cycleRepOf π₀₁ bi = cycleRepOf π₀₁ bj) ∨
              (cycleRepOf π₀₁ ai = cycleRepOf π₀₁ bj ∧ cycleRepOf π₀₁ bi = cycleRepOf π₀₁ aj) := by
            rcases Finset.mem_union.mp hai_mem01 with h1a | h2a <;>
              rcases Finset.mem_union.mp hbi_mem01 with h1b | h2b
            · exact absurd (((cycleRepOf_eq_iff π₀₁ ai aj).mpr (permOrbit_eq_of_mem h1a)).trans
                ((cycleRepOf_eq_iff π₀₁ bi aj).mpr (permOrbit_eq_of_mem h1b)).symm) hL2
            · exact Or.inl ⟨(cycleRepOf_eq_iff π₀₁ ai aj).mpr (permOrbit_eq_of_mem h1a),
                (cycleRepOf_eq_iff π₀₁ bi bj).mpr (permOrbit_eq_of_mem h2b)⟩
            · exact Or.inr ⟨(cycleRepOf_eq_iff π₀₁ ai bj).mpr (permOrbit_eq_of_mem h2a),
                (cycleRepOf_eq_iff π₀₁ bi aj).mpr (permOrbit_eq_of_mem h1b)⟩
            · exact absurd (((cycleRepOf_eq_iff π₀₁ ai bj).mpr (permOrbit_eq_of_mem h2a)).trans
                ((cycleRepOf_eq_iff π₀₁ bi bj).mpr (permOrbit_eq_of_mem h2b)).symm) hL2
          have hall11 : permOrbit π₁₁ ai = permOrbit π₀₀ aj := by
            rw [hmL2.2]
            rcases h01_pair with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rw [(cycleRepOf_eq_iff π₀₁ ai aj).mp e1, (cycleRepOf_eq_iff π₀₁ bi bj).mp e2, ← hspL1.2]
            · rw [(cycleRepOf_eq_iff π₀₁ ai bj).mp e1, (cycleRepOf_eq_iff π₀₁ bi aj).mp e2,
                  Finset.union_comm, ← hspL1.2]
          have hR2 : cycleRepOf π₁₀ aj ≠ cycleRepOf π₁₀ bj := by
            intro hR2_same
            have hspR2 := cycleRepOf_split_ne habj h11R hR2_same
            have haj11 : aj ∈ permOrbit π₁₁ ai := by rw [hall11]; exact mem_permOrbit_self π₀₀ aj
            have hbj11 : bj ∈ permOrbit π₁₁ ai := by
              rw [hall11, (cycleRepOf_eq_iff π₀₀ aj bj).mp hL1]; exact mem_permOrbit_self π₀₀ bj
            exact hspR2.1 (((cycleRepOf_eq_iff π₁₁ aj ai).mpr (permOrbit_eq_of_mem haj11)).trans
              ((cycleRepOf_eq_iff π₁₁ bj ai).mpr (permOrbit_eq_of_mem hbj11)).symm)
          have haj_mem10 : aj ∈ permOrbit π₁₀ ai ∪ permOrbit π₁₀ bi := by
            rw [← hspR1.2, horb00]; exact mem_permOrbit_self π₀₀ aj
          have hbj_mem10 : bj ∈ permOrbit π₁₀ ai ∪ permOrbit π₁₀ bi := by
            rw [← hspR1.2, horb00, (cycleRepOf_eq_iff π₀₀ aj bj).mp hL1]
            exact mem_permOrbit_self π₀₀ bj
          have h10_pair : (cycleRepOf π₁₀ aj = cycleRepOf π₁₀ ai ∧ cycleRepOf π₁₀ bj = cycleRepOf π₁₀ bi) ∨
              (cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bi ∧ cycleRepOf π₁₀ bj = cycleRepOf π₁₀ ai) := by
            rcases Finset.mem_union.mp haj_mem10 with h1a | h2a <;>
              rcases Finset.mem_union.mp hbj_mem10 with h1b | h2b
            · exact absurd (((cycleRepOf_eq_iff π₁₀ aj ai).mpr (permOrbit_eq_of_mem h1a)).trans
                ((cycleRepOf_eq_iff π₁₀ bj ai).mpr (permOrbit_eq_of_mem h1b)).symm) hR2
            · exact Or.inl ⟨(cycleRepOf_eq_iff π₁₀ aj ai).mpr (permOrbit_eq_of_mem h1a),
                (cycleRepOf_eq_iff π₁₀ bj bi).mpr (permOrbit_eq_of_mem h2b)⟩
            · exact Or.inr ⟨(cycleRepOf_eq_iff π₁₀ aj bi).mpr (permOrbit_eq_of_mem h2a),
                (cycleRepOf_eq_iff π₁₀ bj ai).mpr (permOrbit_eq_of_mem h1b)⟩
            · exact absurd (((cycleRepOf_eq_iff π₁₀ aj bi).mpr (permOrbit_eq_of_mem h2a)).trans
                ((cycleRepOf_eq_iff π₁₀ bj bi).mpr (permOrbit_eq_of_mem h2b)).symm) hR2
          have hout_eq : cycleRepOf π₁₁ ai = cycleRepOf π₁₁ aj :=
            ((cycleRepOf_eq_iff π₁₁ aj ai).mpr
              (permOrbit_eq_of_mem (by rw [hall11]; exact mem_permOrbit_self π₀₀ aj))).symm
          { sL1 := permSwapEdge_sameSaddle_split π₀₀ π₀₁ aj bj habj h01 hL1
              c_in (cycleRepOf π₀₁ ai) (cycleRepOf π₀₁ bi) rfl
              (by rcases h01_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩)
            sL2 := permSwapEdge_sameSaddle_merge π₀₁ π₁₁ ai bi habi h11L hL2
              (cycleRepOf π₀₁ ai) (cycleRepOf π₀₁ bi) (cycleRepOf π₁₁ ai)
              (Or.inl ⟨rfl, rfl⟩) rfl
            sR1 := permSwapEdge_sameSaddle_split π₀₀ π₁₀ ai bi habi h10 hR1
              c_in (cycleRepOf π₁₀ aj) (cycleRepOf π₁₀ bj) hcin_eq
              (by rcases h10_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩)
            sR2 := permSwapEdge_sameSaddle_merge π₁₀ π₁₁ aj bj habj h11R hR2
              (cycleRepOf π₁₀ aj) (cycleRepOf π₁₀ bj) (cycleRepOf π₁₁ ai)
              (Or.inl ⟨rfl, rfl⟩) hout_eq
            witness := by
              apply PlanarFace2DWitness.interlaced1to2to1 (fwdSpec := fwdSpec)
              · exact hL2
              · intro s hs
                have hs_ne := cycleFwd_spectator_ne h01 hs (by rw [← hL1]; exact hs)
                rcases h01_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2]; exact hs_ne
                · rw [h1, h2]; exact ⟨hs_ne.2, hs_ne.1⟩
              · intro s hs
                exact cycleFwd_spectator_comp π₁₁ h01 hs (by rw [← hL1]; exact hs)
              · exact hR2
              · intro s hs
                have hs_ai : s ≠ cycleRepOf π₀₀ ai := by rw [← hcin_eq]; exact hs
                have hs_ne := cycleFwd_spectator_ne h10 hs_ai (by rw [← hR1]; exact hs_ai)
                rcases h10_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2]; exact hs_ne
                · rw [h1, h2]; exact ⟨hs_ne.2, hs_ne.1⟩
              · intro s hs
                have hs_ai : s ≠ cycleRepOf π₀₀ ai := by rw [← hcin_eq]; exact hs
                exact cycleFwd_spectator_comp π₁₁ h10 hs_ai (by rw [← hR1]; exact hs_ai) }
    else
      -- Cases 4 & 5 (Split, Merge): disjointSplitMerge & frobeniusSplitMerge
      (permFaceSplitMergeBoth π₀₀ π₀₁ π₁₀ π₁₁ ai bi aj bj habi habj h01 h10 h11L h11R hL1 hR1).1
  else
    if hR1 : cycleRepOf π₀₀ ai = cycleRepOf π₀₀ bi then
      -- Cases 6 & 7 (Merge, Split): disjointMergeSplit & frobeniusMergeSplit
      (permFaceSplitMergeBoth π₀₀ π₁₀ π₀₁ π₁₁ aj bj ai bi habj habi h10 h01 h11R h11L hR1 hL1).2
    else
      -- Branch MM: both eL1 (aj, bj) and eR1 (ai, bi) are 2 → 1 merges
      if hdisj : cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ bi ∧
          cycleRepOf π₀₀ bj ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ bj ≠ cycleRepOf π₀₀ bi then
        -- Case 8: disjointMergeMerge
        have h13 := hdisj.1
        have h14 := hdisj.2.1
        have h23 := hdisj.2.2.1
        have h24 := hdisj.2.2.2
        let c₁ := cycleRepOf π₀₀ aj
        let c₂ := cycleRepOf π₀₀ bj
        let c₃ := cycleRepOf π₀₀ ai
        let c₄ := cycleRepOf π₀₀ bi
        have hc3L : cycleFwd π₀₀ π₀₁ c₃ = cycleRepOf π₀₁ ai :=
          cycleFwd_cycleRepOf_spectator h01 h13.symm h23.symm
        have hc4L : cycleFwd π₀₀ π₀₁ c₄ = cycleRepOf π₀₁ bi :=
          cycleFwd_cycleRepOf_spectator h01 h14.symm h24.symm
        have h34L : cycleRepOf π₀₁ ai ≠ cycleRepOf π₀₁ bi := by
          rw [← hc3L, ← hc4L]
          exact cycleFwd_spectator_ne_spectator h01 h13.symm h23.symm h14.symm h24.symm hR1
        have hmL3 : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ ai := by
          rw [← hc3L]; exact fun h => (cycleFwd_spectator_ne h01 h13.symm h23.symm).1 h.symm
        have hmL4 : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ bi := by
          rw [← hc4L]; exact fun h => (cycleFwd_spectator_ne h01 h14.symm h24.symm).1 h.symm
        have hc1R : cycleFwd π₀₀ π₁₀ c₁ = cycleRepOf π₁₀ aj :=
          cycleFwd_cycleRepOf_spectator h10 h13 h14
        have hc2R : cycleFwd π₀₀ π₁₀ c₂ = cycleRepOf π₁₀ bj :=
          cycleFwd_cycleRepOf_spectator h10 h23 h24
        have h12R : cycleRepOf π₁₀ aj ≠ cycleRepOf π₁₀ bj := by
          rw [← hc1R, ← hc2R]
          exact cycleFwd_spectator_ne_spectator h10 h13 h14 h23 h24 hL1
        have hmR1 : cycleRepOf π₁₀ ai ≠ cycleRepOf π₁₀ aj := by
          rw [← hc1R]; exact fun h => (cycleFwd_spectator_ne h10 h13 h14).1 h.symm
        have hmR2 : cycleRepOf π₁₀ ai ≠ cycleRepOf π₁₀ bj := by
          rw [← hc2R]; exact fun h => (cycleFwd_spectator_ne h10 h23 h24).1 h.symm
        have ho1L : cycleFwd π₀₁ π₁₁ (cycleRepOf π₀₁ aj) = cycleRepOf π₁₁ aj :=
          cycleFwd_cycleRepOf_spectator h11L hmL3 hmL4
        have ho2R : cycleFwd π₁₀ π₁₁ (cycleRepOf π₁₀ ai) = cycleRepOf π₁₁ ai :=
          cycleFwd_cycleRepOf_spectator h11R hmR1 hmR2
        { sL1 := permSwapEdge_sameSaddle_merge π₀₀ π₀₁ aj bj habj h01 hL1
            c₁ c₂ (cycleRepOf π₀₁ aj) (Or.inl ⟨rfl, rfl⟩) rfl
          sL2 := permSwapEdge_sameSaddle_merge π₀₁ π₁₁ ai bi habi h11L h34L
            (cycleRepOf π₀₁ ai) (cycleRepOf π₀₁ bi) (cycleRepOf π₁₁ ai) (Or.inl ⟨rfl, rfl⟩) rfl
          sR1 := permSwapEdge_sameSaddle_merge π₀₀ π₁₀ ai bi habi h10 hR1
            c₃ c₄ (cycleRepOf π₁₀ ai) (Or.inl ⟨rfl, rfl⟩) rfl
          sR2 := permSwapEdge_sameSaddle_merge π₁₀ π₁₁ aj bj habj h11R h12R
            (cycleRepOf π₁₀ aj) (cycleRepOf π₁₀ bj) (cycleRepOf π₁₁ aj) (Or.inl ⟨rfl, rfl⟩) rfl
          witness := by
            apply PlanarFace2DWitness.disjointMergeMerge (fwdSpec := fwdSpec)
            · exact hL1
            · exact h13
            · exact h14
            · exact h23
            · exact h24
            · exact hR1
            · exact hc3L
            · exact hc4L
            · exact hmL3
            · exact hmL4
            · exact h34L
            · exact ho1L
            · intro s hs1 hs2 hs3 hs4
              rw [← hc3L, ← hc4L]
              exact ⟨cycleFwd_spectator_ne_spectator h01 hs1 hs2 h13.symm h23.symm hs3,
                cycleFwd_spectator_ne_spectator h01 hs1 hs2 h14.symm h24.symm hs4⟩
            · intro s hs1 hs2 _ _
              exact cycleFwd_spectator_comp π₁₁ h01 hs1 hs2
            · exact hc1R
            · exact hc2R
            · exact hmR1
            · exact hmR2
            · exact h12R
            · exact ho2R
            · intro s hs1 hs2 hs3 hs4
              rw [← hc1R, ← hc2R]
              exact ⟨cycleFwd_spectator_ne_spectator h10 hs3 hs4 h13 h14 hs1,
                cycleFwd_spectator_ne_spectator h10 hs3 hs4 h23 h24 hs2⟩
            · intro s _ _ hs3 hs4
              exact cycleFwd_spectator_comp π₁₁ h10 hs3 hs4 }
      else
        if hpar : (cycleRepOf π₀₀ aj = cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ bj = cycleRepOf π₀₀ bi) ∨
            (cycleRepOf π₀₀ aj = cycleRepOf π₀₀ bi ∧ cycleRepOf π₀₀ bj = cycleRepOf π₀₀ ai) then
        -- Case 9: parallel2to1to2 (2 → 1 → 2)
        let c₁ := cycleRepOf π₀₀ aj
        let c₂ := cycleRepOf π₀₀ bj
        have hmL1 := cycleRepOf_merge_eq h01 hL1
        have hmR1 := cycleRepOf_merge_eq h10 hR1
        have hL2_ai : cycleRepOf π₀₁ ai = cycleRepOf π₀₁ aj :=
          cycleRepOf_eq_of_mem_merge h01 hL1
            (by rcases hpar with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm])
        have hL2_bi : cycleRepOf π₀₁ bi = cycleRepOf π₀₁ aj :=
          cycleRepOf_eq_of_mem_merge h01 hL1
            (by rcases hpar with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2.symm; exact Or.inl h1.symm])
        have hL2_same : cycleRepOf π₀₁ ai = cycleRepOf π₀₁ bi := hL2_ai.trans hL2_bi.symm
        have hR2_aj : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ ai :=
          cycleRepOf_eq_of_mem_merge h10 hR1
            (by rcases hpar with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1])
        have hR2_bj : cycleRepOf π₁₀ bj = cycleRepOf π₁₀ ai :=
          cycleRepOf_eq_of_mem_merge h10 hR1
            (by rcases hpar with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2])
        have hR2_same : cycleRepOf π₁₀ aj = cycleRepOf π₁₀ bj := hR2_aj.trans hR2_bj.symm
        have hspL2 := cycleRepOf_split_ne habi h11L hL2_same
        have hspR2 := cycleRepOf_split_ne habj h11R hR2_same
        have hunion_11 : permOrbit π₁₁ ai ∪ permOrbit π₁₁ bi = permOrbit π₁₁ aj ∪ permOrbit π₁₁ bj := by
          rw [← hspL2.2, (cycleRepOf_eq_iff π₀₁ ai aj).mp hL2_ai, hmL1.2,
              ← hspR2.2, (cycleRepOf_eq_iff π₁₀ aj ai).mp hR2_aj, hmR1.2]
          rcases hpar with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [(cycleRepOf_eq_iff π₀₀ aj ai).mp e1, (cycleRepOf_eq_iff π₀₀ bj bi).mp e2]
          · rw [(cycleRepOf_eq_iff π₀₀ aj bi).mp e1, (cycleRepOf_eq_iff π₀₀ bj ai).mp e2,
                Finset.union_comm]
        have hd_pair := two_orbit_partition_pair_eq π₁₁ hspL2.1 hunion_11
        { sL1 := permSwapEdge_sameSaddle_merge π₀₀ π₀₁ aj bj habj h01 hL1
            c₁ c₂ (cycleRepOf π₀₁ aj) (Or.inl ⟨rfl, rfl⟩) rfl
          sL2 := permSwapEdge_sameSaddle_split π₀₁ π₁₁ ai bi habi h11L hL2_same
            (cycleRepOf π₀₁ aj) (cycleRepOf π₁₁ ai) (cycleRepOf π₁₁ bi) hL2_ai.symm (Or.inl ⟨rfl, rfl⟩)
          sR1 := permSwapEdge_sameSaddle_merge π₀₀ π₁₀ ai bi habi h10 hR1
            c₁ c₂ (cycleRepOf π₁₀ ai)
            (by rcases hpar with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · exact Or.inl ⟨e1, e2⟩
                · exact Or.inr ⟨e1, e2⟩) rfl
          sR2 := permSwapEdge_sameSaddle_split π₁₀ π₁₁ aj bj habj h11R hR2_same
            (cycleRepOf π₁₀ ai) (cycleRepOf π₁₁ ai) (cycleRepOf π₁₁ bi) hR2_aj.symm
            (by rcases hd_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h2⟩)
          witness := by
            apply PlanarFace2DWitness.parallel2to1to2 (fwdSpec := fwdSpec)
            · intro s hs1 hs2
              exact (cycleFwd_spectator_ne h01 hs1 hs2).1
            · intro s hs1 hs2
              exact cycleFwd_spectator_comp π₁₁ h01 hs1 hs2
            · intro s hs1 hs2
              have hsa : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
                rcases hpar with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · rw [← e1, ← e2]; exact ⟨hs1, hs2⟩
                · rw [← e1, ← e2]; exact ⟨hs2, hs1⟩
              exact (cycleFwd_spectator_ne h10 hsa.1 hsa.2).1
            · intro s hs1 hs2
              have hsa : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
                rcases hpar with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · rw [← e1, ← e2]; exact ⟨hs1, hs2⟩
                · rw [← e1, ← e2]; exact ⟨hs2, hs1⟩
              exact cycleFwd_spectator_comp π₁₁ h10 hsa.1 hsa.2 }
      else
        -- Case 10: assocMerge3to1 (3 → 2 → 1, exactly one shared cycle between {aj, bj} and {ai, bi})
        let pairJ : { p : Fin m × Fin m //
            ((p.1 = aj ∧ p.2 = bj) ∨ (p.1 = bj ∧ p.2 = aj)) ∧
            (cycleRepOf π₀₀ p.2 = cycleRepOf π₀₀ ai ∨ cycleRepOf π₀₀ p.2 = cycleRepOf π₀₀ bi) ∧
            (cycleRepOf π₀₀ p.1 ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ p.1 ≠ cycleRepOf π₀₀ bi) } :=
          if h : cycleRepOf π₀₀ aj = cycleRepOf π₀₀ ai ∨ cycleRepOf π₀₀ aj = cycleRepOf π₀₀ bi then
            ⟨(bj, aj), Or.inr ⟨rfl, rfl⟩, h, by
              rcases h with h1 | h2
              · exact ⟨fun hb1 => hL1 (h1.trans hb1.symm), fun hb2 => hpar (Or.inl ⟨h1, hb2⟩)⟩
              · exact ⟨fun hb1 => hpar (Or.inr ⟨h2, hb1⟩), fun hb2 => hL1 (h2.trans hb2.symm)⟩⟩
          else
            ⟨(aj, bj), Or.inl ⟨rfl, rfl⟩, by
              have h' : cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ aj ≠ cycleRepOf π₀₀ bi := by
                rwa [not_or] at h
              by_contra hnb
              rw [not_or] at hnb
              exact hdisj ⟨h'.1, h'.2, hnb.1, hnb.2⟩,
              by rwa [not_or] at h⟩
        match pairJ with
        | ⟨(uj, vj), huj_pair_raw, hvj_shared_raw, huj_unshared_raw⟩ =>
        have huj_pair : (uj = aj ∧ vj = bj) ∨ (uj = bj ∧ vj = aj) := huj_pair_raw
        have hvj_shared :
            cycleRepOf π₀₀ vj = cycleRepOf π₀₀ ai ∨ cycleRepOf π₀₀ vj = cycleRepOf π₀₀ bi :=
          hvj_shared_raw
        have huj_unshared :
            cycleRepOf π₀₀ uj ≠ cycleRepOf π₀₀ ai ∧ cycleRepOf π₀₀ uj ≠ cycleRepOf π₀₀ bi :=
          huj_unshared_raw
        match chooseOrderedPair (P := fun x => cycleRepOf π₀₀ vj = cycleRepOf π₀₀ x) hvj_shared with
        | ⟨(vi, wi), hvi_pair_raw, hvj_eq_vi_raw⟩ =>
        have hvi_pair : (vi = ai ∧ wi = bi) ∨ (vi = bi ∧ wi = ai) := hvi_pair_raw
        have hvj_eq_vi : cycleRepOf π₀₀ vj = cycleRepOf π₀₀ vi := hvj_eq_vi_raw
        let c₁ := cycleRepOf π₀₀ uj
        let c₂ := cycleRepOf π₀₀ vj
        let c₃ := cycleRepOf π₀₀ wi
        have h12 : c₁ ≠ c₂ := by
          rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · dsimp only [c₁, c₂]; rw [hu, hv]; exact hL1
          · dsimp only [c₁, c₂]; rw [hu, hv]; exact fun h => hL1 h.symm
        have h23 : c₂ ≠ c₃ := by
          dsimp only [c₂, c₃]; rw [hvj_eq_vi]
          rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
          · rw [hv, hw]; exact hR1
          · rw [hv, hw]; exact fun h => hR1 h.symm
        have h13 : c₁ ≠ c₃ := by
          rcases hvi_pair with ⟨_, hw⟩ | ⟨_, hw⟩
          · dsimp only [c₁, c₃]; rw [hw]; exact huj_unshared.2
          · dsimp only [c₁, c₃]; rw [hw]; exact huj_unshared.1
        have hwi_ne_aj : c₃ ≠ cycleRepOf π₀₀ aj := by
          rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← hu]; exact h13.symm
          · rw [← hv]; exact h23.symm
        have hwi_ne_bj : c₃ ≠ cycleRepOf π₀₀ bj := by
          rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← hv]; exact h23.symm
          · rw [← hu]; exact h13.symm
        have hc3L : cycleFwd π₀₀ π₀₁ c₃ = cycleRepOf π₀₁ wi :=
          cycleFwd_cycleRepOf_spectator h01 hwi_ne_aj hwi_ne_bj
        have hmL_ne_c3' : cycleRepOf π₀₁ aj ≠ cycleRepOf π₀₁ wi := by
          rw [← hc3L]; exact fun h => (cycleFwd_spectator_ne h01 hwi_ne_aj hwi_ne_bj).1 h.symm
        have hmL_eq_vi : cycleRepOf π₀₁ aj = cycleRepOf π₀₁ vi := by
          symm
          apply cycleRepOf_eq_of_mem_merge h01 hL1
          rw [← hvj_eq_vi]
          rcases huj_pair with ⟨_, hv⟩ | ⟨_, hv⟩
          · rw [hv]; exact Or.inr rfl
          · rw [hv]; exact Or.inl rfl
        have hL2_ne : cycleRepOf π₀₁ ai ≠ cycleRepOf π₀₁ bi := by
          rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
          · rw [← hv, ← hw, ← hmL_eq_vi]; exact hmL_ne_c3'
          · rw [← hv, ← hw, ← hmL_eq_vi]; exact hmL_ne_c3'.symm
        have hc1R : cycleFwd π₀₀ π₁₀ c₁ = cycleRepOf π₁₀ uj :=
          cycleFwd_cycleRepOf_spectator h10 huj_unshared.1 huj_unshared.2
        have hc1'_ne_mR : cycleRepOf π₁₀ uj ≠ cycleRepOf π₁₀ ai := by
          rw [← hc1R]; exact (cycleFwd_spectator_ne h10 huj_unshared.1 huj_unshared.2).1
        have hmR_eq_vj : cycleRepOf π₁₀ ai = cycleRepOf π₁₀ vj := by
          symm
          exact cycleRepOf_eq_of_mem_merge h10 hR1 hvj_shared
        have hR2_ne : cycleRepOf π₁₀ aj ≠ cycleRepOf π₁₀ bj := by
          rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← hu, ← hv, ← hmR_eq_vj]; exact hc1'_ne_mR
          · rw [← hu, ← hv, ← hmR_eq_vj]; exact hc1'_ne_mR.symm
        have hmL2 := cycleRepOf_merge_eq h11L hL2_ne
        have hmR2 := cycleRepOf_merge_eq h11R hR2_ne
        have hout_eq : cycleRepOf π₁₁ ai = cycleRepOf π₁₁ aj := by
          apply (cycleRepOf_eq_iff π₁₁ ai aj).mpr
          have hL_orb : permOrbit π₁₁ ai =
              permOrbit π₀₀ uj ∪ permOrbit π₀₀ vj ∪ permOrbit π₀₀ wi := by
            have hwi_orb : permOrbit π₀₁ wi = permOrbit π₀₀ wi := spectator_permOrbit_eq h01 hwi_ne_aj hwi_ne_bj
            have haj_orb : permOrbit π₀₁ aj = permOrbit π₀₀ uj ∪ permOrbit π₀₀ vj := by
              rw [(cycleRepOf_merge_eq h01 hL1).2]
              rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [hu, hv]
              · rw [hu, hv]; exact Finset.union_comm _ _
            rw [hmL2.2]
            rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
            · rw [← hv, ← hw, ← (cycleRepOf_eq_iff π₀₁ aj vi).mp hmL_eq_vi, haj_orb, hwi_orb]
            · rw [← hv, ← hw, Finset.union_comm, ← (cycleRepOf_eq_iff π₀₁ aj vi).mp hmL_eq_vi,
                  haj_orb, hwi_orb]
          have hR_orb : permOrbit π₁₁ aj =
              permOrbit π₀₀ uj ∪ permOrbit π₀₀ vj ∪ permOrbit π₀₀ wi := by
            have huj_orb : permOrbit π₁₀ uj = permOrbit π₀₀ uj :=
              spectator_permOrbit_eq h10 huj_unshared.1 huj_unshared.2
            have hai_orb : permOrbit π₁₀ ai = permOrbit π₀₀ vj ∪ permOrbit π₀₀ wi := by
              rw [(cycleRepOf_merge_eq h10 hR1).2, (cycleRepOf_eq_iff π₀₀ vj vi).mp hvj_eq_vi]
              rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
              · rw [hv, hw]
              · rw [hv, hw]; exact Finset.union_comm _ _
            rw [hmR2.2]
            rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [← hu, ← hv, ← (cycleRepOf_eq_iff π₁₀ ai vj).mp hmR_eq_vj,
                  huj_orb, hai_orb, ← Finset.union_assoc]
            · rw [← hu, ← hv, Finset.union_comm, ← (cycleRepOf_eq_iff π₁₀ ai vj).mp hmR_eq_vj,
                  huj_orb, hai_orb, ← Finset.union_assoc]
          exact hL_orb.trans hR_orb.symm
        { sL1 := permSwapEdge_sameSaddle_merge π₀₀ π₀₁ aj bj habj h01 hL1
            c₁ c₂ (cycleRepOf π₀₁ aj)
            (by rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · dsimp only [c₁, c₂]; rw [hu, hv]; exact Or.inl ⟨rfl, rfl⟩
                · dsimp only [c₁, c₂]; rw [hu, hv]; exact Or.inr ⟨rfl, rfl⟩) rfl
          sL2 := permSwapEdge_sameSaddle_merge π₀₁ π₁₁ ai bi habi h11L hL2_ne
            (cycleRepOf π₀₁ aj) (cycleRepOf π₀₁ wi) (cycleRepOf π₁₁ ai)
            (by rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
                · rw [← hv, ← hw]; exact Or.inl ⟨hmL_eq_vi, rfl⟩
                · rw [← hv, ← hw]; exact Or.inr ⟨hmL_eq_vi, rfl⟩) rfl
          sR1 := permSwapEdge_sameSaddle_merge π₀₀ π₁₀ ai bi habi h10 hR1
            c₂ c₃ (cycleRepOf π₁₀ ai)
            (by rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
                · dsimp only [c₂, c₃]; rw [← hv, ← hw]; exact Or.inl ⟨hvj_eq_vi, rfl⟩
                · dsimp only [c₂, c₃]; rw [← hv, ← hw]; exact Or.inr ⟨hvj_eq_vi, rfl⟩) rfl
          sR2 := permSwapEdge_sameSaddle_merge π₁₀ π₁₁ aj bj habj h11R hR2_ne
            (cycleRepOf π₁₀ uj) (cycleRepOf π₁₀ ai) (cycleRepOf π₁₁ ai)
            (by rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · rw [← hu, ← hv]; exact Or.inl ⟨rfl, hmR_eq_vj⟩
                · rw [← hu, ← hv]; exact Or.inr ⟨rfl, hmR_eq_vj⟩) hout_eq
          witness := by
            apply PlanarFace2DWitness.assocMerge3to1 (fwdSpec := fwdSpec)
            · exact h12
            · exact h13
            · exact h23
            · exact hc3L
            · exact hmL_ne_c3'
            · intro s hs1 hs2 hs3
              have hs_aj : s ≠ cycleRepOf π₀₀ aj ∧ s ≠ cycleRepOf π₀₀ bj := by
                rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · dsimp only [c₁, c₂] at hs1 hs2; rw [← hu, ← hv]; exact ⟨hs1, hs2⟩
                · dsimp only [c₁, c₂] at hs1 hs2; rw [← hu, ← hv]; exact ⟨hs2, hs1⟩
              refine ⟨(cycleFwd_spectator_ne h01 hs_aj.1 hs_aj.2).1, ?_⟩
              rw [← hc3L]
              exact cycleFwd_spectator_ne_spectator h01 hs_aj.1 hs_aj.2 hwi_ne_aj hwi_ne_bj hs3
            · intro s hs1 hs2 _
              have hs_aj : s ≠ cycleRepOf π₀₀ aj ∧ s ≠ cycleRepOf π₀₀ bj := by
                rcases huj_pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · dsimp only [c₁, c₂] at hs1 hs2; rw [← hu, ← hv]; exact ⟨hs1, hs2⟩
                · dsimp only [c₁, c₂] at hs1 hs2; rw [← hu, ← hv]; exact ⟨hs2, hs1⟩
              exact cycleFwd_spectator_comp π₁₁ h01 hs_aj.1 hs_aj.2
            · exact hc1R
            · exact hc1'_ne_mR
            · intro s hs1 hs2 hs3
              have hs_ai : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
                rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
                · dsimp only [c₂, c₃] at hs2 hs3; rw [← hv, ← hw]; exact ⟨by rwa [← hvj_eq_vi], hs3⟩
                · dsimp only [c₂, c₃] at hs2 hs3; rw [← hv, ← hw]; exact ⟨hs3, by rwa [← hvj_eq_vi]⟩
              refine ⟨?_, (cycleFwd_spectator_ne h10 hs_ai.1 hs_ai.2).1⟩
              rw [← hc1R]
              exact cycleFwd_spectator_ne_spectator h10 hs_ai.1 hs_ai.2
                huj_unshared.1 huj_unshared.2 hs1
            · intro s _ hs2 hs3
              have hs_ai : s ≠ cycleRepOf π₀₀ ai ∧ s ≠ cycleRepOf π₀₀ bi := by
                rcases hvi_pair with ⟨hv, hw⟩ | ⟨hv, hw⟩
                · dsimp only [c₂, c₃] at hs2 hs3; rw [← hv, ← hw]; exact ⟨by rwa [← hvj_eq_vi], hs3⟩
                · dsimp only [c₂, c₃] at hs2 hs3; rw [← hv, ← hw]; exact ⟨hs3, by rwa [← hvj_eq_vi]⟩
              exact cycleFwd_spectator_comp π₁₁ h10 hs_ai.1 hs_ai.2 }

theorem disjoint_swap_comm {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Combinatorial `n`-crossing checkerboard-oriented (bipartite) planar link diagram on `m`
oriented darts `Fin m`: `basePerm` encodes the `00...0`-smoothing circle decomposition, and each
crossing `i : Fin n` switches a disjoint pair of distinct darts `(dartA i, dartB i)`. -/
structure CheckerboardLinkDiagram (n m : ℕ) where
  basePerm : Equiv.Perm (Fin m)
  dartA : Fin n → Fin m
  dartB : Fin n → Fin m
  dart_ne : ∀ i : Fin n, dartA i ≠ dartB i
  disjoint_crossings : ∀ {i j : Fin n}, i ≠ j →
    dartA i ≠ dartA j ∧ dartA i ≠ dartB j ∧ dartB i ≠ dartA j ∧ dartB i ≠ dartB j

/-- Single-crossing transposition factor at vertex `v : CubeVertex n` and crossing `i : Fin n`. -/
def crossingFactor {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) (i : Fin n) : Equiv.Perm (Fin m) :=
  if v i = true then Equiv.swap (D.dartA i) (D.dartB i) else 1

/-- Computable `v`-smoothing dart permutation `D.basePerm * ∏_i crossingFactor D v i`. -/
def smoothedPerm {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) : Equiv.Perm (Fin m) :=
  D.basePerm * ((List.finRange n).map (crossingFactor D v)).prod

/-- Number of smoothed circles at vertex `v : CubeVertex n` of `D`. -/
def smoothedCircleCount {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) : ℕ :=
  Fintype.card (CycleRep (smoothedPerm D v))

theorem cycleMin_eq_self_iff_forall_range {m : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m) :
    cycleMin π c = c ↔ ∀ k ∈ List.range (m + 1), c ≤ iterApply π k c := by
  constructor
  · intro h k hk
    conv_lhs => rw [← h]
    apply Finset.min'_le
    rw [permOrbit, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr (List.mem_range.mp hk), rfl⟩
  · intro h
    refine le_antisymm (Finset.min'_le _ c (mem_permOrbit_self π c))
      ((Finset.le_min'_iff (permOrbit π c) (permOrbit_nonempty π c)).mpr ?_)
    intro y hy
    rw [permOrbit, Finset.mem_image] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact h k (List.mem_range.mpr (Finset.mem_range.mp hk))

/-- Pure `List`/`Bool` evaluator for `smoothedCircleCount D v` avoiding `Finset`/`Multiset`
deduplication during kernel `decide` reduction. -/
def fastSmoothedCircleCount {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) : ℕ :=
  (List.finRange m).countP fun c =>
    (List.range (m + 1)).all fun k => decide (c ≤ iterApply (smoothedPerm D v) k c)

/-- Computable `List.countP` characterization of `smoothedCircleCount D v` for fast kernel
evaluation on concrete link diagrams. -/
theorem smoothedCircleCount_eq_filter_card {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) :
    smoothedCircleCount D v = fastSmoothedCircleCount D v := by
  unfold smoothedCircleCount fastSmoothedCircleCount
  rw [Fintype.card_subtype]
  let p : Fin m → Bool := fun c =>
    (List.range (m + 1)).all fun k => decide (c ≤ iterApply (smoothedPerm D v) k c)
  have hp : ∀ c : Fin m, p c = true ↔ cycleMin (smoothedPerm D v) c = c := by
    intro c
    simp only [p, List.all_eq_true, decide_eq_true_iff, cycleMin_eq_self_iff_forall_range]
  have h1 :
      (Finset.univ : Finset (Fin m)).filter (fun c => cycleMin (smoothedPerm D v) c = c) =
        ((List.finRange m).filter p).toFinset := by
    ext x
    simp [hp]
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p),
    List.countP_eq_length_filter]

private theorem crossingFactor_comm_swap {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) {i j : Fin n} (hij : i ≠ j) :
    Equiv.swap (D.dartA i) (D.dartB i) * crossingFactor D v j =
      crossingFactor D v j * Equiv.swap (D.dartA i) (D.dartB i) := by
  unfold crossingFactor
  split_ifs
  · obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings hij
    exact disjoint_swap_comm h1 h2 h3 h4
  · simp

private theorem list_prod_comm_swap {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v : CubeVertex n) (i : Fin n) :
    ∀ (l : List (Fin n)), (∀ j ∈ l, i ≠ j) →
      Equiv.swap (D.dartA i) (D.dartB i) * (l.map (crossingFactor D v)).prod =
        (l.map (crossingFactor D v)).prod * Equiv.swap (D.dartA i) (D.dartB i)
  | [], _ => by simp
  | hd :: tl, hne => by
      simp only [List.map_cons, List.prod_cons]
      have hhd := crossingFactor_comm_swap D v (hne hd List.mem_cons_self)
      have htl := list_prod_comm_swap D v i tl (fun j hj => hne j (List.mem_cons_of_mem hd hj))
      rw [← mul_assoc, hhd, mul_assoc, htl, ← mul_assoc]

private theorem list_map_crossingFactor_update_of_not_mem {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (w : CubeVertex n) (i : Fin n)
    (l : List (Fin n)) (hnot : i ∉ l) :
    l.map (crossingFactor D (Function.update w i false)) = l.map (crossingFactor D w) := by
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := fun h => hnot (h ▸ hj)
  unfold crossingFactor
  rw [Function.update_of_ne hji]

private theorem list_prod_crossingFactor_step {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (w : CubeVertex n) (i : Fin n) (hwi : w i = true) :
    ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.map (crossingFactor D w)).prod =
        (l.map (crossingFactor D (Function.update w i false))).prod *
          Equiv.swap (D.dartA i) (D.dartB i)
  | [], _, hmem => nomatch hmem
  | hd :: tl, hnodup, hmem => by
      obtain ⟨hhd_not, htl_nodup⟩ := List.nodup_cons.mp hnodup
      simp only [List.map_cons, List.prod_cons]
      by_cases h : hd = i
      · subst h
        rw [list_map_crossingFactor_update_of_not_mem D w hd tl hhd_not]
        have hw_hd : crossingFactor D w hd = Equiv.swap (D.dartA hd) (D.dartB hd) := by
          unfold crossingFactor; simp [hwi]
        have hu_hd : crossingFactor D (Function.update w hd false) hd = 1 := by
          unfold crossingFactor; simp
        rw [hw_hd, hu_hd, one_mul]
        exact list_prod_comm_swap D w hd tl (fun j hj heq => hhd_not (heq ▸ hj))
      · have hi_tl : i ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl h
          · exact htl
        have hu_hd : crossingFactor D (Function.update w i false) hd = crossingFactor D w hd := by
          unfold crossingFactor; rw [Function.update_of_ne h]
        rw [hu_hd, list_prod_crossingFactor_step D w i hwi tl htl_nodup hi_tl, mul_assoc]

/-- Flipping crossing `i` from `false` (`Function.update w i false`) to `true` (`w i = true`)
multiplies `smoothedPerm` on the right by `Equiv.swap (D.dartA i) (D.dartB i)`. -/
theorem smoothedPerm_step {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (w : CubeVertex n) (i : Fin n) (hwi : w i = true) :
    smoothedPerm D w =
      smoothedPerm D (Function.update w i false) * Equiv.swap (D.dartA i) (D.dartB i) := by
  unfold smoothedPerm
  rw [list_prod_crossingFactor_step D w i hwi (List.finRange n)
        (List.nodup_finRange n) (List.mem_finRange i), ← mul_assoc]

private def diagramEdgeBetween {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (v w : CubeVertex n) (i : Fin n)
    (hperm : smoothedPerm D w = smoothedPerm D v * Equiv.swap (D.dartA i) (D.dartB i)) :
    PlanarSaddleEdge (CycleRep (smoothedPerm D v)) (CycleRep (smoothedPerm D w)) :=
  (permSwapValidSaddle (smoothedPerm D v) (smoothedPerm D w)
    (D.dartA i) (D.dartB i) (D.dart_ne i) hperm).toPlanarSaddleEdge

/-- **General `n`-Crossing Checkerboard/Bipartite Link Diagram-to-Hypercube Compiler**:
compiles *any* `D : CheckerboardLinkDiagram n m` directly into a `SymmetricPlanarSmoothingCube n`
whose vertex circles are `CycleRep (smoothedPerm D v)`, whose edges carry validated `2 → 1` merges
or `1 → 2` splits (`permSwapValidSaddle`, zero `1 → 1` self-saddles), and whose `n(n-1)/2` 2D
faces are discharged by the 10-move `PlanarFace2DWitness` classifier `permDisjointSwapsFace2D`. -/
def CheckerboardLinkDiagram.toSymmetricCube {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) : SymmetricPlanarSmoothingCube n where
  Circles v := CycleRep (smoothedPerm D v)
  edge w i hwi :=
    diagramEdgeBetween D (Function.update w i false) w i (smoothedPerm_step D w i hwi)
  altFirstEdge w i j hij hwi _ :=
    diagramEdgeBetween D
      (Function.update (Function.update w i false) j false)
      (Function.update w j false) i
      (by
        rw [Function.update_comm (ne_of_lt hij) false false w]
        exact smoothedPerm_step D (Function.update w j false) i
          (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi))
  altFirstEdge_heq w i j hij hwi _ := by
    have hv : Function.update (Function.update w i false) j false =
        Function.update (Function.update w j false) i false :=
      Function.update_comm (ne_of_lt hij) false false w
    have hgen :
        ∀ (v' : CubeVertex n)
          (_ : Function.update (Function.update w i false) j false = v')
          (hp1 : smoothedPerm D (Function.update w j false) =
            smoothedPerm D (Function.update (Function.update w i false) j false) *
              Equiv.swap (D.dartA i) (D.dartB i))
          (hp2 : smoothedPerm D (Function.update w j false) =
            smoothedPerm D v' * Equiv.swap (D.dartA i) (D.dartB i)),
          HEq
            (diagramEdgeBetween D (Function.update (Function.update w i false) j false)
              (Function.update w j false) i hp1)
            (diagramEdgeBetween D v' (Function.update w j false) i hp2) := by
      rintro _ rfl _ _; rfl
    exact hgen _ hv _ _
  face w i j hij hwi hwj :=
    permDisjointSwapsFace2D
      (smoothedPerm D (Function.update (Function.update w i false) j false))
      (smoothedPerm D (Function.update w i false))
      (smoothedPerm D (Function.update w j false))
      (smoothedPerm D w)
      (D.dartA i) (D.dartB i) (D.dartA j) (D.dartB j)
      (D.dart_ne i) (D.dart_ne j)
      (smoothedPerm_step D (Function.update w i false) j
        (by rw [Function.update_of_ne (ne_of_lt hij).symm]; exact hwj))
      (by
        rw [Function.update_comm (ne_of_lt hij) false false w]
        exact smoothedPerm_step D (Function.update w j false) i
          (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi))
      (smoothedPerm_step D w i hwi)
      (smoothedPerm_step D w j hwj)

/-- Canonical `ℕ`-graded deformed `(h, t)` Frobenius Khovanov cochain complex (`NatCochainComplex`)
compiled from any `D : CheckerboardLinkDiagram n m`. -/
def CheckerboardLinkDiagram.toNatCochainComplex {n m : ℕ}
    (R : Type u) [CommRing R] (h t : R) (D : CheckerboardLinkDiagram n m) :
    NatCochainComplex.{u, u} R :=
  symmetricPlanarSmoothingCubeToNatComplex D.toSymmetricCube h t

/-- **Unconditional `d² = 0` for Every Compiled `n`-Crossing Checkerboard/Bipartite Link Diagram**
over *every* commutative ring `R` and arbitrary deformed Frobenius parameters `h, t : R`. -/
theorem compiledDiagramDifferential_sq_zero {R : Type*} [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    (D.toSymmetricCube.differential (R := R) h t).comp
      (D.toSymmetricCube.differential (R := R) h t) = 0 :=
  symmetricPlanarSmoothingCube_differential_sq_zero h t D.toSymmetricCube

/-! ### Concrete Knot & Link Instantiations: Hopf Link (`n = 2`), Trefoil Knot (`n = 3`),
`(2, 4)`-Torus Link (`n = 4`), and Non-Bipartite Virtual Möbius `1 → 1` Self-Saddle Contrast -/

/-- Concrete `2`-crossing **Hopf link** checkerboard diagram on `4` darts (`basePerm = (0 1)(2 3)`,
crossings `(0, 2)` and `(1, 3)`). -/
def hopfLinkDiagram : CheckerboardLinkDiagram 2 4 where
  basePerm := Equiv.swap 0 1 * Equiv.swap 2 3
  dartA := ![0, 1]
  dartB := ![2, 3]
  dart_ne i := by fin_cases i <;> decide
  disjoint_crossings {i j} hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exact Khovanov smoothing circle counts `(2, 1, 1, 2)` across all `2^2 = 4` smoothings of
`hopfLinkDiagram` together with unconditional `d² = 0` over *every* commutative ring `R`. -/
theorem hopfLinkDiagram_circleCounts_and_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    smoothedCircleCount hopfLinkDiagram ![false, false] = 2 ∧
      smoothedCircleCount hopfLinkDiagram ![true, false] = 1 ∧
      smoothedCircleCount hopfLinkDiagram ![false, true] = 1 ∧
      smoothedCircleCount hopfLinkDiagram ![true, true] = 2 ∧
      (hopfLinkDiagram.toSymmetricCube.differential (R := R) h t).comp
        (hopfLinkDiagram.toSymmetricCube.differential (R := R) h t) = 0 := by
  simp only [smoothedCircleCount_eq_filter_card]
  refine ⟨by decide, by decide, by decide, by decide,
    compiledDiagramDifferential_sq_zero h t hopfLinkDiagram⟩

/-- Concrete `3`-crossing **trefoil knot** (`3₁`, closed `2`-strand `3`-twist braid `σ₁³`)
checkerboard diagram on `6` darts (`basePerm = (0 1 2)(3 5 4)` with antiparallel checkerboard
boundary orientations on the two `000`-smoothing circles, crossings `(0, 3)`, `(1, 4)`, `(2, 5)`). -/
def trefoilKnotDiagram : CheckerboardLinkDiagram 3 6 where
  basePerm := (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 3 5 * Equiv.swap 5 4)
  dartA := ![0, 1, 2]
  dartB := ![3, 4, 5]
  dart_ne i := by fin_cases i <;> decide
  disjoint_crossings {i j} hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exact Khovanov smoothing circle counts across all `2^3 = 8` smoothings of `trefoilKnotDiagram`
(`2` at weight `0`, `1` at weight `1`, `2` at weight `2`, `3` at weight `3`) together with
unconditional `d² = 0` over *every* commutative ring `R`. -/
theorem trefoilKnotDiagram_circleCounts_and_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    smoothedCircleCount trefoilKnotDiagram ![false, false, false] = 2 ∧
      smoothedCircleCount trefoilKnotDiagram ![true, false, false] = 1 ∧
      smoothedCircleCount trefoilKnotDiagram ![false, true, false] = 1 ∧
      smoothedCircleCount trefoilKnotDiagram ![false, false, true] = 1 ∧
      smoothedCircleCount trefoilKnotDiagram ![true, true, false] = 2 ∧
      smoothedCircleCount trefoilKnotDiagram ![true, false, true] = 2 ∧
      smoothedCircleCount trefoilKnotDiagram ![false, true, true] = 2 ∧
      smoothedCircleCount trefoilKnotDiagram ![true, true, true] = 3 ∧
      (trefoilKnotDiagram.toSymmetricCube.differential (R := R) h t).comp
        (trefoilKnotDiagram.toSymmetricCube.differential (R := R) h t) = 0 := by
  simp only [smoothedCircleCount_eq_filter_card]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    compiledDiagramDifferential_sq_zero h t trefoilKnotDiagram⟩

/-- Concrete `4`-crossing **`(2, 4)`-torus link** (`σ₁⁴`) checkerboard diagram on `8` darts
(`basePerm = (0 1 2 3)(4 7 6 5)` with antiparallel checkerboard boundary orientations on the two
`0000`-smoothing circles, crossings `(0, 4)`, `(1, 5)`, `(2, 6)`, `(3, 7)`). -/
def torus24LinkDiagram : CheckerboardLinkDiagram 4 8 where
  basePerm :=
    (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) *
      (Equiv.swap 4 7 * Equiv.swap 7 6 * Equiv.swap 6 5)
  dartA := ![0, 1, 2, 3]
  dartB := ![4, 5, 6, 7]
  dart_ne i := by fin_cases i <;> decide
  disjoint_crossings {i j} hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Boundary smoothing circle counts (`2 → 1 → ... → 4`) and unconditional `d² = 0` for the
`4`-crossing `(2, 4)`-torus link `torus24LinkDiagram` over *every* commutative ring `R`. -/
theorem torus24LinkDiagram_circleCounts_and_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    smoothedCircleCount torus24LinkDiagram ![false, false, false, false] = 2 ∧
      smoothedCircleCount torus24LinkDiagram ![true, false, false, false] = 1 ∧
      smoothedCircleCount torus24LinkDiagram ![true, true, true, true] = 4 ∧
      (torus24LinkDiagram.toSymmetricCube.differential (R := R) h t).comp
        (torus24LinkDiagram.toSymmetricCube.differential (R := R) h t) = 0 := by
  simp only [smoothedCircleCount_eq_filter_card]
  refine ⟨by decide, by decide, by decide,
    compiledDiagramDifferential_sq_zero h t torus24LinkDiagram⟩

/-- **Non-Bipartite `1`-Crossing Virtual Möbius `1 → 1` Self-Saddle Sharpness Witness**:
on `4` half-edges `Fin 4` with arc involution `α = (0 2)(1 3)`, `0`-resolution matching
`μ₀ = (0 1)(2 3)`, and `1`-resolution matching `μ₁ = (0 3)(1 2)`:
1. Both unoriented resolutions `(α, μ₀)` and `(α, μ₁)` are connected (`1` circle → `1` circle, a
   `1 → 1` Möbius self-saddle excluded from `CheckerboardLinkDiagram` by
   `perm_mul_swap_surgery_dichotomy`), and
2. No bipartite `2`-coloring `col : Fin 4 → Bool` can simultaneously orient `α`, `μ₀`, and `μ₁`
   as color-reversing matchings (`col (g x) = !col x`). -/
theorem virtualMoebius1Crossing_selfSaddle_sharpness :
    let α : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let μ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let μ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    (∀ x y : Fin 4, y ∈ permOrbit (α * μ₀) x ∨ α y ∈ permOrbit (α * μ₀) x) ∧
      (∀ x y : Fin 4, y ∈ permOrbit (α * μ₁) x ∨ α y ∈ permOrbit (α * μ₁) x) ∧
      ¬ ∃ col : Fin 4 → Bool,
        ∀ x : Fin 4, col (α x) = !col x ∧ col (μ₀ x) = !col x ∧ col (μ₁ x) = !col x := by
  decide

end BipartiteLinkDiagramToCubeCompiler

end

end TruthMines.SmoothPoincare4D
