import TruthMines.SmoothPoincare4D.PlanarGraphCubeAndDVRUniversalCoefficients

/-!
# Pillar XVI: All-Degree Reidemeister-III Outer Welding, Spectator-Circle Subcube Lifting, Derived Current-Comparison `dC` Injectivity, and Nonzero Integral Bar-`45` Derivation & Seam Eigenspace Synthesis

This module advances the **SmoothPoincare4D** verification and manuscript-vs-Lean audit campaign
(Pillar XVI), closing the structural gaps identified in the Stage-14/15 audit while pushing the
multi-circle planar tangle and DVR good-reduction pipelines forward:

1. **Section 1 — Full All-Degree Two-Arc Biequivariance of 3-Crossing Reidemeister III, 5-Term
   Koszul Outer-Tangle Crossing Welding (`ChainComplex5` / `ChainHomotopyEquiv5`), and
   Spectator-Circle `MultiCircleState` Subcube Lifting**:
   * Defines `EquivariantChainHomotopyEquiv4` (closed under `.symm` and `.trans`) and proves
     `reidemeister3_allDegree_twoArc_biequivariant`: over *every* commutative ring `R` and arbitrary
     `(h, t) ∈ R × R`, **every** differential (`d0, d1, d2`), **every** forward map (`f0..f3`),
     **every** backward map (`g0..g3`), and **every** chain homotopy (`hC1..hC3`, `hD1..hD3`) of
     `reidemeister3_chainHomotopyEquiv h t` commutes strictly with simultaneous two-boundary-arc
     multiplication `(a, b) ∈ QuadExt R h t × QuadExt R h t` (acting as `(a, b)` on separate outer
     circles and as `a * b` on the single merged circle in degree `2` via Frobenius compatibility
     `(a, b) · Δ(y) = Δ((a * b) · y)`).
   * Formalizes 5-term cochain complexes `ChainComplex5 R` and two-sided chain-homotopy equivalences
     `ChainHomotopyEquiv5 C D` (inducing `R`-linear cohomology isomorphisms across all five degrees
     `H⁰..H⁴`), proves division-free 5-term Koszul outer-tangle crossing welding
     `weldedOuterCrossing_chainHomotopyEquiv5` (`ChainHomotopyEquiv4 → ChainHomotopyEquiv5`), and
     instantiates it directly on 3-crossing deformed `(h, t)` Reidemeister III
     (`weldedOuterTangle_reidemeister3_chainHomotopyEquiv5`).
   * Constructs the tensorial spectator-circle state decomposition
     `multiCircleSpectatorSplitEquiv : MultiCircleState R (I_loc ⊕ I_spec) ≃ₗ[R]
     ((I_spec → Bool) → MultiCircleState R I_loc)` for **arbitrary** spectator circle types
     `I_spec` (no finiteness needed), lifts `ChainHomotopyEquiv3` and `ChainHomotopyEquiv4`
     functorially onto `MultiCircleState`-valued smoothing complexes with arbitrary spectator
     circles, and instantiates spectator-circle-lifted Reidemeister I, II, and III equivalences
     (`multiCircle_spectator_reidemeister123_equivalences`).

2. **Section 2 — Derived `Function.Injective dC` on `(p, n) = (1, 2)` Pair-of-Pants Current
   Comparisons From `ker Φ` Translation Injectivity & Zero-Translation Direct-Summand Sharpness**:
   * Proves `graded_current_comparison_derives_dC_and_cokernel_equiv_of_ker_injective`: if `dM` is
     injective on `Φ.ker` (`∀ m : M, Φ m = 0 → dM m = 0 → m = 0`), then injectivity of
     `pantsCurrentTranslation` automatically forces `Function.Injective dM` on all of `M` and
     **derives** `Function.Injective dC` (eliminating it as a separate assumption), instantiated
     concretely on `TwoCuffPantsCurrentModule`
     (`twoCuffPants_ker_translation_derives_dC_and_cokernel_equiv`).
   * Pairs this with `current_comparison_zero_translation_summand_breaks_dC_and_cokernel_injectivity`
     on `PantsCurrentModule × ℤ` (`dM_bad (m, z) = (d_pants m, 0)`), proving that when `ker Φ`
     carries a zero-translation summand, all `(K, dM)`-comparison hypotheses and `hdiv` still hold
     while both `dC` and `leadingDerivGradedCokernel` fail injectivity.

3. **Section 3 — Division-Free Cleared Quadratic-Cover Derivation `clearedQuadCoverDerivation`,
   Exact Mod-`π` Gauss–Manin Connection Intertwining, and Polynomial Bar-`45` Horizontal Constants**:
   * Defines `clearedQuadCoverDerivation F` (`D_i(a + b Z) = (2 F ∂_i a, 2 F ∂_i b + b ∂_i F)`) on
     the unlocalized polynomial quadratic cover `QuadExt (MvPolynomial (Fin 2) R) 0 F` over *every*
     commutative ring `R`, proves the Leibniz rule `clearedQuadCoverDerivation_leibniz`, proves
     strict base-change commutativity `clearedQuadCoverDerivation_map_comm` and `m`-recipient
     Gauss–Manin connection commutativity `multiRecipientCableDifferential_map_comm`, and proves
     `clearedBar45Derivation_ker_eq_constants` (`ker D_{F45, k} = k`, nonzero on both `T` and `U`).

4. **Section 4 — Explicit `8`-Seam Volume Operators on `MultiRecipientCable`, Joint `allPlus`
   Horizontal Eigenspace Submodule, and End-to-End Nonzero-Derivation / Nontrivial-Units / 2-Step
   Filtration / Bockstein Synthesis Over `DVRPolyAtZero k`**:
   * Constructs linear `8`-seam volume operators `cableSeamVolumeOp b t r` directly on
     `MultiRecipientCable A m sq`, proves `(cableSeamVolumeOp b t r)² = id` and exact commutativity
     with `multiRecipientCableDifferential`, defines `allPlusHorizontalSubmodule`, proves
     `allPlusHorizontalSubmodule_equiv_and_finrank` (`dim_k = 2^m` under `∏ b = ∏ t` vs. `= ⊥`
     under an unpaired single-seam sign flip), and proves
     `concrete_dvr_nonzero_derivation_nontrivial_units_sewed_bockstein_2pow_lower_bound` over
     `DVRPolyAtZero k` with nonzero integral derivation `dA_V`, exact `resCable ∘ ∇_V = ∇_k ∘ resCable`
     intertwining, nontrivial `2 + π` DVR units (`s_V, b_V, t_V ≠ 1`), `bocksteinAddHom = 0`
     bijectivity, and a nontrivial 2-step (`N = 2`) cochain-SES sewing filtration tower.

All definitions and proofs are authored 100% independently from scratch against Mathlib `v4.35.0`
under Apache-2.0, with `0` `sorry`, `0` `native_decide`, and `0` custom axioms.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

/-! ## Section 1: All-Degree Reidemeister-III Outer Biequivariance, 5-Term Koszul Outer-Tangle Crossing Welding, and Spectator-Circle `MultiCircleState` Subcube Lifting -/

section OuterR3WeldingAndSpectatorLifting

/-! ### Subsection 1.1: Full All-Degree Two-Arc `(a, b)`-Biequivariance of `reidemeister3_chainHomotopyEquiv` -/

/-- Degreewise endomorphism tuple `(α0, α1, α2, α3)` on a 4-term cochain complex `ChainComplex4 R`
commuting with all three differentials `d0, d1, d2`. -/
structure ChainEndo4 {R : Type*} [CommRing R] (C : ChainComplex4 R) where
  α0 : C.C0 →ₗ[R] C.C0
  α1 : C.C1 →ₗ[R] C.C1
  α2 : C.C2 →ₗ[R] C.C2
  α3 : C.C3 →ₗ[R] C.C3
  comm0 : C.d0.comp α0 = α1.comp C.d0
  comm1 : C.d1.comp α1 = α2.comp C.d1
  comm2 : C.d2.comp α2 = α3.comp C.d2

/-- Full all-degree equivariance predicate for a 4-term two-sided chain-homotopy equivalence
`E : ChainHomotopyEquiv4 C D` intertwining `(α0..α3)` on `C` with `(β0..β3)` on `D` across **all**
forward maps (`f0..f3`), **all** backward maps (`g0..g3`), and **all** chain homotopies
(`hC1..hC3`, `hD1..hD3`). -/
structure EquivariantChainHomotopyEquiv4 {R : Type*} [CommRing R]
    {C D : ChainComplex4 R}
    (α : ChainEndo4 C) (β : ChainEndo4 D)
    (E : ChainHomotopyEquiv4 C D) : Prop where
  f0_eq : E.f0.comp α.α0 = β.α0.comp E.f0
  f1_eq : E.f1.comp α.α1 = β.α1.comp E.f1
  f2_eq : E.f2.comp α.α2 = β.α2.comp E.f2
  f3_eq : E.f3.comp α.α3 = β.α3.comp E.f3
  g0_eq : E.g0.comp β.α0 = α.α0.comp E.g0
  g1_eq : E.g1.comp β.α1 = α.α1.comp E.g1
  g2_eq : E.g2.comp β.α2 = α.α2.comp E.g2
  g3_eq : E.g3.comp β.α3 = α.α3.comp E.g3
  hC1_eq : E.hC1.comp α.α1 = α.α0.comp E.hC1
  hC2_eq : E.hC2.comp α.α2 = α.α1.comp E.hC2
  hC3_eq : E.hC3.comp α.α3 = α.α2.comp E.hC3
  hD1_eq : E.hD1.comp β.α1 = β.α0.comp E.hD1
  hD2_eq : E.hD2.comp β.α2 = β.α1.comp E.hD2
  hD3_eq : E.hD3.comp β.α3 = β.α2.comp E.hD3

theorem EquivariantChainHomotopyEquiv4.symm {R : Type*} [CommRing R]
    {C D : ChainComplex4 R} {α : ChainEndo4 C} {β : ChainEndo4 D}
    {E : ChainHomotopyEquiv4 C D}
    (hE : EquivariantChainHomotopyEquiv4 α β E) :
    EquivariantChainHomotopyEquiv4 β α E.symm :=
  { f0_eq := hE.g0_eq, f1_eq := hE.g1_eq, f2_eq := hE.g2_eq, f3_eq := hE.g3_eq
    g0_eq := hE.f0_eq, g1_eq := hE.f1_eq, g2_eq := hE.f2_eq, g3_eq := hE.f3_eq
    hC1_eq := hE.hD1_eq, hC2_eq := hE.hD2_eq, hC3_eq := hE.hD3_eq
    hD1_eq := hE.hC1_eq, hD2_eq := hE.hC2_eq, hD3_eq := hE.hC3_eq }

theorem EquivariantChainHomotopyEquiv4.trans {R : Type*} [CommRing R]
    {A B C : ChainComplex4 R}
    {α : ChainEndo4 A} {β : ChainEndo4 B} {γ : ChainEndo4 C}
    {E1 : ChainHomotopyEquiv4 A B} {E2 : ChainHomotopyEquiv4 B C}
    (h1 : EquivariantChainHomotopyEquiv4 α β E1)
    (h2 : EquivariantChainHomotopyEquiv4 β γ E2) :
    EquivariantChainHomotopyEquiv4 α γ (E1.trans E2) where
  f0_eq := by
    change (E2.f0.comp E1.f0).comp α.α0 = γ.α0.comp (E2.f0.comp E1.f0)
    rw [LinearMap.comp_assoc, h1.f0_eq, ← LinearMap.comp_assoc, h2.f0_eq, LinearMap.comp_assoc]
  f1_eq := by
    change (E2.f1.comp E1.f1).comp α.α1 = γ.α1.comp (E2.f1.comp E1.f1)
    rw [LinearMap.comp_assoc, h1.f1_eq, ← LinearMap.comp_assoc, h2.f1_eq, LinearMap.comp_assoc]
  f2_eq := by
    change (E2.f2.comp E1.f2).comp α.α2 = γ.α2.comp (E2.f2.comp E1.f2)
    rw [LinearMap.comp_assoc, h1.f2_eq, ← LinearMap.comp_assoc, h2.f2_eq, LinearMap.comp_assoc]
  f3_eq := by
    change (E2.f3.comp E1.f3).comp α.α3 = γ.α3.comp (E2.f3.comp E1.f3)
    rw [LinearMap.comp_assoc, h1.f3_eq, ← LinearMap.comp_assoc, h2.f3_eq, LinearMap.comp_assoc]
  g0_eq := by
    change (E1.g0.comp E2.g0).comp γ.α0 = α.α0.comp (E1.g0.comp E2.g0)
    rw [LinearMap.comp_assoc, h2.g0_eq, ← LinearMap.comp_assoc, h1.g0_eq, LinearMap.comp_assoc]
  g1_eq := by
    change (E1.g1.comp E2.g1).comp γ.α1 = α.α1.comp (E1.g1.comp E2.g1)
    rw [LinearMap.comp_assoc, h2.g1_eq, ← LinearMap.comp_assoc, h1.g1_eq, LinearMap.comp_assoc]
  g2_eq := by
    change (E1.g2.comp E2.g2).comp γ.α2 = α.α2.comp (E1.g2.comp E2.g2)
    rw [LinearMap.comp_assoc, h2.g2_eq, ← LinearMap.comp_assoc, h1.g2_eq, LinearMap.comp_assoc]
  g3_eq := by
    change (E1.g3.comp E2.g3).comp γ.α3 = α.α3.comp (E1.g3.comp E2.g3)
    rw [LinearMap.comp_assoc, h2.g3_eq, ← LinearMap.comp_assoc, h1.g3_eq, LinearMap.comp_assoc]
  hC1_eq := by
    apply LinearMap.ext; intro x
    have a1 : E1.hC1 (α.α1 x) = α.α0 (E1.hC1 x) := LinearMap.ext_iff.mp h1.hC1_eq x
    have a2 : E1.f1 (α.α1 x) = β.α1 (E1.f1 x) := LinearMap.ext_iff.mp h1.f1_eq x
    have a3 : E2.hC1 (β.α1 (E1.f1 x)) = β.α0 (E2.hC1 (E1.f1 x)) :=
      LinearMap.ext_iff.mp h2.hC1_eq (E1.f1 x)
    have a4 : E1.g0 (β.α0 (E2.hC1 (E1.f1 x))) = α.α0 (E1.g0 (E2.hC1 (E1.f1 x))) :=
      LinearMap.ext_iff.mp h1.g0_eq (E2.hC1 (E1.f1 x))
    change E1.hC1 (α.α1 x) + E1.g0 (E2.hC1 (E1.f1 (α.α1 x))) =
      α.α0 (E1.hC1 x + E1.g0 (E2.hC1 (E1.f1 x)))
    rw [map_add, a1, a2, a3, a4]
  hC2_eq := by
    apply LinearMap.ext; intro x
    have a1 : E1.hC2 (α.α2 x) = α.α1 (E1.hC2 x) := LinearMap.ext_iff.mp h1.hC2_eq x
    have a2 : E1.f2 (α.α2 x) = β.α2 (E1.f2 x) := LinearMap.ext_iff.mp h1.f2_eq x
    have a3 : E2.hC2 (β.α2 (E1.f2 x)) = β.α1 (E2.hC2 (E1.f2 x)) :=
      LinearMap.ext_iff.mp h2.hC2_eq (E1.f2 x)
    have a4 : E1.g1 (β.α1 (E2.hC2 (E1.f2 x))) = α.α1 (E1.g1 (E2.hC2 (E1.f2 x))) :=
      LinearMap.ext_iff.mp h1.g1_eq (E2.hC2 (E1.f2 x))
    change E1.hC2 (α.α2 x) + E1.g1 (E2.hC2 (E1.f2 (α.α2 x))) =
      α.α1 (E1.hC2 x + E1.g1 (E2.hC2 (E1.f2 x)))
    rw [map_add, a1, a2, a3, a4]
  hC3_eq := by
    apply LinearMap.ext; intro x
    have a1 : E1.hC3 (α.α3 x) = α.α2 (E1.hC3 x) := LinearMap.ext_iff.mp h1.hC3_eq x
    have a2 : E1.f3 (α.α3 x) = β.α3 (E1.f3 x) := LinearMap.ext_iff.mp h1.f3_eq x
    have a3 : E2.hC3 (β.α3 (E1.f3 x)) = β.α2 (E2.hC3 (E1.f3 x)) :=
      LinearMap.ext_iff.mp h2.hC3_eq (E1.f3 x)
    have a4 : E1.g2 (β.α2 (E2.hC3 (E1.f3 x))) = α.α2 (E1.g2 (E2.hC3 (E1.f3 x))) :=
      LinearMap.ext_iff.mp h1.g2_eq (E2.hC3 (E1.f3 x))
    change E1.hC3 (α.α3 x) + E1.g2 (E2.hC3 (E1.f3 (α.α3 x))) =
      α.α2 (E1.hC3 x + E1.g2 (E2.hC3 (E1.f3 x)))
    rw [map_add, a1, a2, a3, a4]
  hD1_eq := by
    apply LinearMap.ext; intro x
    have a1 : E2.hD1 (γ.α1 x) = γ.α0 (E2.hD1 x) := LinearMap.ext_iff.mp h2.hD1_eq x
    have a2 : E2.g1 (γ.α1 x) = β.α1 (E2.g1 x) := LinearMap.ext_iff.mp h2.g1_eq x
    have a3 : E1.hD1 (β.α1 (E2.g1 x)) = β.α0 (E1.hD1 (E2.g1 x)) :=
      LinearMap.ext_iff.mp h1.hD1_eq (E2.g1 x)
    have a4 : E2.f0 (β.α0 (E1.hD1 (E2.g1 x))) = γ.α0 (E2.f0 (E1.hD1 (E2.g1 x))) :=
      LinearMap.ext_iff.mp h2.f0_eq (E1.hD1 (E2.g1 x))
    change E2.hD1 (γ.α1 x) + E2.f0 (E1.hD1 (E2.g1 (γ.α1 x))) =
      γ.α0 (E2.hD1 x + E2.f0 (E1.hD1 (E2.g1 x)))
    rw [map_add, a1, a2, a3, a4]
  hD2_eq := by
    apply LinearMap.ext; intro x
    have a1 : E2.hD2 (γ.α2 x) = γ.α1 (E2.hD2 x) := LinearMap.ext_iff.mp h2.hD2_eq x
    have a2 : E2.g2 (γ.α2 x) = β.α2 (E2.g2 x) := LinearMap.ext_iff.mp h2.g2_eq x
    have a3 : E1.hD2 (β.α2 (E2.g2 x)) = β.α1 (E1.hD2 (E2.g2 x)) :=
      LinearMap.ext_iff.mp h1.hD2_eq (E2.g2 x)
    have a4 : E2.f1 (β.α1 (E1.hD2 (E2.g2 x))) = γ.α1 (E2.f1 (E1.hD2 (E2.g2 x))) :=
      LinearMap.ext_iff.mp h2.f1_eq (E1.hD2 (E2.g2 x))
    change E2.hD2 (γ.α2 x) + E2.f1 (E1.hD2 (E2.g2 (γ.α2 x))) =
      γ.α1 (E2.hD2 x + E2.f1 (E1.hD2 (E2.g2 x)))
    rw [map_add, a1, a2, a3, a4]
  hD3_eq := by
    apply LinearMap.ext; intro x
    have a1 : E2.hD3 (γ.α3 x) = γ.α2 (E2.hD3 x) := LinearMap.ext_iff.mp h2.hD3_eq x
    have a2 : E2.g3 (γ.α3 x) = β.α3 (E2.g3 x) := LinearMap.ext_iff.mp h2.g3_eq x
    have a3 : E1.hD3 (β.α3 (E2.g3 x)) = β.α2 (E1.hD3 (E2.g3 x)) :=
      LinearMap.ext_iff.mp h1.hD3_eq (E2.g3 x)
    have a4 : E2.f2 (β.α2 (E1.hD3 (E2.g3 x))) = γ.α2 (E2.f2 (E1.hD3 (E2.g3 x))) :=
      LinearMap.ext_iff.mp h2.f2_eq (E1.hD3 (E2.g3 x))
    change E2.hD3 (γ.α3 x) + E2.f2 (E1.hD3 (E2.g3 (γ.α3 x))) =
      γ.α2 (E2.hD3 x + E2.f2 (E1.hD3 (E2.g3 x)))
    rw [map_add, a1, a2, a3, a4]

/-- Two-boundary-arc `(a, b)` Frobenius compatibility on 2-circle merge and split maps:
because `(1, b) · Δ(y) = Δ(b · y)` in the commutative Frobenius algebra `QuadExt R h t`,
simultaneous left-circle multiplication by `a` and right-circle multiplication by `b`
(`act2 := actL_a ∘ actR_b`) intertwines `planarMergeMap` and `planarSplitMap` with single-circle
multiplication by `a * b` (`quadMulMap h t (a * b)`). -/
theorem planar_twoArc_merge_split_biequivariant {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    let act2 : PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R :=
      (planarActLeft2 h t a).comp (planarActRight2 h t b)
    let mab : QuadExt R h t →ₗ[R] QuadExt R h t := quadMulMap h t (a * b)
    (planarMergeMap h t).comp act2 = mab.comp (planarMergeMap h t) ∧
      (planarSplitMap h t).comp mab = act2.comp (planarSplitMap h t) := by
  intro act2 mab
  have ha := planar_cobordism_boundary_arc_equivariance h t a 1
  have hb := planar_cobordism_boundary_arc_equivariance h t b 1
  have hmL : (planarMergeMap h t).comp (planarActLeft2 h t a) =
      (quadMulMap h t a).comp (planarMergeMap h t) := ha.2.2.2.2.1
  have hmR : (planarMergeMap h t).comp (planarActRight2 h t b) =
      (quadMulMap h t b).comp (planarMergeMap h t) := hb.2.2.2.2.2.1
  have hsL : (planarSplitMap h t).comp (quadMulMap h t a) =
      (planarActLeft2 h t a).comp (planarSplitMap h t) := ha.2.2.2.2.2.2.1
  have hsR : (planarSplitMap h t).comp (quadMulMap h t b) =
      (planarActRight2 h t b).comp (planarSplitMap h t) := hb.2.2.2.2.2.2.2.1
  have hmab : (quadMulMap h t a).comp (quadMulMap h t b) = mab := by
    apply LinearMap.ext; intro x
    change a * (b * x) = (a * b) * x
    exact (mul_assoc a b x).symm
  refine ⟨?_, ?_⟩
  · change (planarMergeMap h t).comp ((planarActLeft2 h t a).comp (planarActRight2 h t b)) =
      mab.comp (planarMergeMap h t)
    rw [← LinearMap.comp_assoc, hmL, LinearMap.comp_assoc, hmR, ← LinearMap.comp_assoc, hmab]
  · rw [← hmab, ← LinearMap.comp_assoc, hsL, LinearMap.comp_assoc, hsR, ← LinearMap.comp_assoc]

/-- Canonical two-boundary-arc `(a, b)` degreewise `ChainEndo4` on
`reidemeister3ParamComplex4 h t mA mB sA mBigon hassoc hfrob`, acting as `planarActOuter3 h t a b`
in degree `0`, `act2³` in degree `1`, `(m_{a*b}, act3, m_{a*b})` in degree `2` (where the first and
third summands have merged the two outer circles into a single circle carrying both boundary points),
and `act2` in degree `3`. -/
def reidemeister3ParamOuterEndo4 {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (sA : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R)
    (mBigon : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB)
    (hfrob : mBigon.comp sA = (planarSplitMap h t).comp (planarMergeMap h t))
    (hmA : mA.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mA)
    (hmB : mB.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mB)
    (hsA : sA.comp ((planarActLeft2 h t a).comp (planarActRight2 h t b)) =
      (planarActOuter3 h t a b).comp sA)
    (hmBigon : mBigon.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mBigon) :
    ChainEndo4 (reidemeister3ParamComplex4 h t mA mB sA mBigon hassoc hfrob) :=
  let act2 := (planarActLeft2 h t a).comp (planarActRight2 h t b)
  let act3 := planarActOuter3 h t a b
  let mab := quadMulMap h t (a * b)
  let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
  let p23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
  let p2 := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
  let p3 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
  let q1 := LinearMap.fst R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
  let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
  let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
  let q2 := (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
  { α0 := act3
    α1 := (act2.comp p1).prod ((act2.comp p2).prod (act2.comp p3))
    α2 := (mab.comp q1).prod ((act3.comp qw).prod (mab.comp q2))
    α3 := act2
    comm0 := by
      apply LinearMap.ext; intro W
      have hA := LinearMap.ext_iff.mp hmA W
      have hB := LinearMap.ext_iff.mp hmB W
      dsimp only [LinearMap.comp_apply] at hA hB
      apply Prod.ext
      · exact hA
      · apply Prod.ext
        · exact hB
        · exact hA
    comm1 := by
      obtain ⟨hm_eq, _⟩ := planar_twoArc_merge_split_biequivariant h t a b
      apply LinearMap.ext; intro u
      rcases u with ⟨u1, u2, u3⟩
      have hm1 := LinearMap.ext_iff.mp hm_eq u1
      have hm2 := LinearMap.ext_iff.mp hm_eq u2
      have hm3 := LinearMap.ext_iff.mp hm_eq u3
      have hs1 := LinearMap.ext_iff.mp hsA u1
      have hs3 := LinearMap.ext_iff.mp hsA u3
      dsimp only [LinearMap.comp_apply] at hm1 hm2 hm3 hs1 hs3
      apply Prod.ext
      · change -planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u1)) +
            planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u2)) =
          quadMulMap h t (a * b) (-planarMergeMap h t u1 + planarMergeMap h t u2)
        rw [hm1, hm2, map_add, map_neg]
      · apply Prod.ext
        · change -sA (planarActLeft2 h t a (planarActRight2 h t b u1)) +
              sA (planarActLeft2 h t a (planarActRight2 h t b u3)) =
            planarActOuter3 h t a b (-sA u1 + sA u3)
          rw [hs1, hs3, map_add, map_neg]
        · change -planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u2)) +
              planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u3)) =
            quadMulMap h t (a * b) (-planarMergeMap h t u2 + planarMergeMap h t u3)
          rw [hm2, hm3, map_add, map_neg]
    comm2 := by
      obtain ⟨_, hs_eq⟩ := planar_twoArc_merge_split_biequivariant h t a b
      apply LinearMap.ext; intro z
      rcases z with ⟨y1, w, y2⟩
      have hs1 := LinearMap.ext_iff.mp hs_eq y1
      have hs2 := LinearMap.ext_iff.mp hs_eq y2
      have hmb := LinearMap.ext_iff.mp hmBigon w
      dsimp only [LinearMap.comp_apply] at hs1 hs2 hmb
      change (planarSplitMap h t (quadMulMap h t (a * b) y1) - mBigon (planarActOuter3 h t a b w)) +
          planarSplitMap h t (quadMulMap h t (a * b) y2) =
        planarActLeft2 h t a (planarActRight2 h t b
          ((planarSplitMap h t y1 - mBigon w) + planarSplitMap h t y2))
      rw [hs1, hs2, hmb, map_add, map_sub, map_add, map_sub] }

/-- Canonical two-boundary-arc `(a, b)` degreewise `ChainEndo4` on
`reidemeister3ParamReduced4 h t mA mB hassoc`. -/
def reidemeister3ReducedOuterEndo4 {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB)
    (hmA : mA.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mA)
    (hmB : mB.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mB) :
    ChainEndo4 (reidemeister3ParamReduced4 h t mA mB hassoc) :=
  let act2 := (planarActLeft2 h t a).comp (planarActRight2 h t b)
  let act3 := planarActOuter3 h t a b
  let mab := quadMulMap h t (a * b)
  let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)
  let p2 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)
  let q1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t)
  let q2 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t)
  { α0 := act3
    α1 := (act2.comp p1).prod (act2.comp p2)
    α2 := (mab.comp q1).prod (mab.comp q2)
    α3 := LinearMap.id
    comm0 := by
      apply LinearMap.ext; intro W
      have hA := LinearMap.ext_iff.mp hmA W
      have hB := LinearMap.ext_iff.mp hmB W
      dsimp only [LinearMap.comp_apply] at hA hB
      exact Prod.ext hA hB
    comm1 := by
      obtain ⟨hm_eq, _⟩ := planar_twoArc_merge_split_biequivariant h t a b
      apply LinearMap.ext; intro u
      rcases u with ⟨u1, u2⟩
      have hm1 := LinearMap.ext_iff.mp hm_eq u1
      have hm2 := LinearMap.ext_iff.mp hm_eq u2
      dsimp only [LinearMap.comp_apply] at hm1 hm2
      apply Prod.ext
      · change -planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u1)) +
            planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u2)) =
          quadMulMap h t (a * b) (-planarMergeMap h t u1 + planarMergeMap h t u2)
        rw [hm1, hm2, map_add, map_neg]
      · change planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u1)) -
            planarMergeMap h t (planarActLeft2 h t a (planarActRight2 h t b u2)) =
          quadMulMap h t (a * b) (planarMergeMap h t u1 - planarMergeMap h t u2)
        rw [hm1, hm2, map_sub]
    comm2 := by apply LinearMap.ext; intro _; rfl }

theorem reidemeister3Param_sdr_biequivariant {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t)
    (mA mB : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (sA : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R)
    (mBigon : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R)
    (hassoc : (planarMergeMap h t).comp mA = (planarMergeMap h t).comp mB)
    (hfrob : mBigon.comp sA = (planarSplitMap h t).comp (planarMergeMap h t))
    (hcup : mBigon.comp (planarCupMidMap R) = LinearMap.id)
    (hcap_s : (planarCapMidMap R).comp sA = LinearMap.id)
    (hcap_cup : (planarCapMidMap R).comp (planarCupMidMap R) = 0)
    (hdecomp : sA.comp (planarCapMidMap R) +
        ((planarCupMidMap R).comp mBigon).comp
          (LinearMap.id - sA.comp (planarCapMidMap R)) = LinearMap.id)
    (hmA : mA.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mA)
    (hmB : mB.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mB)
    (hsA : sA.comp ((planarActLeft2 h t a).comp (planarActRight2 h t b)) =
      (planarActOuter3 h t a b).comp sA)
    (hmBigon : mBigon.comp (planarActOuter3 h t a b) =
      ((planarActLeft2 h t a).comp (planarActRight2 h t b)).comp mBigon) :
    EquivariantChainHomotopyEquiv4
      (reidemeister3ParamOuterEndo4 h t a b mA mB sA mBigon hassoc hfrob hmA hmB hsA hmBigon)
      (reidemeister3ReducedOuterEndo4 h t a b mA mB hassoc hmA hmB)
      (reidemeister3Param_sdr h t mA mB sA mBigon hassoc hfrob
        hcup hcap_s hcap_cup hdecomp) := by
  obtain ⟨hm_eq, hs_eq⟩ := planar_twoArc_merge_split_biequivariant h t a b
  have hbieq := reidemeister3_operators_outer_biequivariant h t a b
  have hcapMid := hbieq.2.2.2.2.1
  have hcupMid := hbieq.2.2.2.2.2
  refine
    { f0_eq := rfl
      f1_eq := by apply LinearMap.ext; intro ⟨_, _, _⟩; rfl
      f2_eq := by
        apply LinearMap.ext; intro ⟨y1, w, y2⟩
        have hcw := LinearMap.ext_iff.mp hcapMid w
        have hmc := LinearMap.ext_iff.mp hm_eq (planarCapMidMap R w)
        dsimp only [LinearMap.comp_apply] at hcw hmc
        apply Prod.ext
        · rfl
        · change quadMulMap h t (a * b) y2 -
              planarMergeMap h t (planarCapMidMap R (planarActOuter3 h t a b w)) =
            quadMulMap h t (a * b) (y2 - planarMergeMap h t (planarCapMidMap R w))
          rw [hcw, hmc, map_sub]
      f3_eq := by apply LinearMap.ext; intro _; rfl
      g0_eq := rfl
      g1_eq := by apply LinearMap.ext; intro ⟨_, _⟩; rfl
      g2_eq := by
        apply LinearMap.ext; intro ⟨z1, z2⟩
        have hs1 := LinearMap.ext_iff.mp hs_eq z1
        have hs2 := LinearMap.ext_iff.mp hs_eq z2
        have hcu := LinearMap.ext_iff.mp hcupMid (planarSplitMap h t z1 + planarSplitMap h t z2)
        dsimp only [LinearMap.comp_apply] at hs1 hs2 hcu
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · change planarCupMidMap R
                (planarSplitMap h t (quadMulMap h t (a * b) z1) +
                  planarSplitMap h t (quadMulMap h t (a * b) z2)) =
              planarActOuter3 h t a b
                (planarCupMidMap R (planarSplitMap h t z1 + planarSplitMap h t z2))
            rw [hs1, hs2, ← map_add (planarActLeft2 h t a),
              ← map_add (planarActRight2 h t b), hcu]
          · rfl
      g3_eq := by
        apply LinearMap.ext; intro _
        simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4, reidemeister3ReducedOuterEndo4]
      hC1_eq := by
        apply LinearMap.ext; intro _
        simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4]
      hC2_eq := by
        apply LinearMap.ext; intro ⟨_, w, _⟩
        have hcw := LinearMap.ext_iff.mp hcapMid w
        dsimp only [LinearMap.comp_apply] at hcw
        apply Prod.ext
        · simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4]
        · apply Prod.ext
          · simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4]
          · exact hcw
      hC3_eq := by
        apply LinearMap.ext; intro z
        have hcz := LinearMap.ext_iff.mp hcupMid z
        dsimp only [LinearMap.comp_apply] at hcz
        apply Prod.ext
        · simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4]
        · apply Prod.ext
          · change -planarCupMidMap R (planarActLeft2 h t a (planarActRight2 h t b z)) =
              planarActOuter3 h t a b (-planarCupMidMap R z)
            rw [hcz, map_neg]
          · simp [reidemeister3Param_sdr, reidemeister3ParamOuterEndo4]
      hD1_eq := by
        apply LinearMap.ext; intro _
        simp [reidemeister3Param_sdr, reidemeister3ReducedOuterEndo4]
      hD2_eq := by
        apply LinearMap.ext; intro _
        simp [reidemeister3Param_sdr, reidemeister3ReducedOuterEndo4]
      hD3_eq := by
        apply LinearMap.ext; intro _
        simp [reidemeister3Param_sdr, reidemeister3ReducedOuterEndo4] }

/-- Canonical two-boundary-arc `(a, b)` degreewise `ChainEndo4` on
`reidemeister3LeftComplex4 R h t` (`σ₁ σ₂ σ₁`). -/
def reidemeister3LeftOuterEndo4 {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    ChainEndo4 (reidemeister3LeftComplex4 R h t) :=
  let hb := reidemeister3_operators_outer_biequivariant h t a b
  reidemeister3ParamOuterEndo4 h t a b
    (planarMerge01 h t) (planarMerge12 h t) (planarSplit0 h t) (planarMerge12 h t)
    (planar_frobenius_2d_cube_faces h t).1
    (planar_frobenius_2d_cube_faces h t).2.2.2.1
    hb.1 hb.2.1 hb.2.2.1 hb.2.1

/-- Canonical two-boundary-arc `(a, b)` degreewise `ChainEndo4` on
`reidemeister3RightComplex4 R h t` (`σ₂ σ₁ σ₂`). -/
def reidemeister3RightOuterEndo4 {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    ChainEndo4 (reidemeister3RightComplex4 R h t) :=
  let hb := reidemeister3_operators_outer_biequivariant h t a b
  reidemeister3ParamOuterEndo4 h t a b
    (planarMerge12 h t) (planarMerge01 h t) (planarSplit1 h t) (planarMerge01 h t)
    (planar_frobenius_2d_cube_faces h t).1.symm
    (planar_frobenius_2d_cube_faces h t).2.2.2.2
    hb.2.1 hb.1 hb.2.2.2.1 hb.1

/-- **Full All-Degree Two-Boundary-Arc `(a, b)`-Biequivariance of Deformed `(h, t)`
Reidemeister III**:
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`, **every** forward chain map
(`f0, f1, f2, f3`), **every** backward chain map (`g0, g1, g2, g3`), and **every** chain homotopy
(`hC1, hC2, hC3`, `hD1, hD2, hD3`) of `reidemeister3_chainHomotopyEquiv h t`, together with all
differentials (`d0, d1, d2`) on both `reidemeister3LeftComplex4` and `reidemeister3RightComplex4`,
commutes strictly with simultaneous two-boundary-arc Frobenius multiplication `(a, b)`. -/
theorem reidemeister3_allDegree_twoArc_biequivariant {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    EquivariantChainHomotopyEquiv4
      (reidemeister3LeftOuterEndo4 h t a b)
      (reidemeister3RightOuterEndo4 h t a b)
      (reidemeister3_chainHomotopyEquiv h t) := by
  let hb := reidemeister3_operators_outer_biequivariant h t a b
  let hid := planar_middle_bigon_identities h t
  have hL :
      EquivariantChainHomotopyEquiv4
        (reidemeister3LeftOuterEndo4 h t a b)
        (reidemeister3ReducedOuterEndo4 h t a b (planarMerge01 h t) (planarMerge12 h t)
          (planar_frobenius_2d_cube_faces h t).1 hb.1 hb.2.1)
        (reidemeister3Left_sdr h t) :=
    reidemeister3Param_sdr_biequivariant h t a b
      (planarMerge01 h t) (planarMerge12 h t) (planarSplit0 h t) (planarMerge12 h t)
      (planar_frobenius_2d_cube_faces h t).1
      (planar_frobenius_2d_cube_faces h t).2.2.2.1
      hid.1 hid.2.2.1 hid.2.2.2.2.1 hid.2.2.2.2.2.1
      hb.1 hb.2.1 hb.2.2.1 hb.2.1
  have hR :
      EquivariantChainHomotopyEquiv4
        (reidemeister3RightOuterEndo4 h t a b)
        (reidemeister3ReducedOuterEndo4 h t a b (planarMerge12 h t) (planarMerge01 h t)
          (planar_frobenius_2d_cube_faces h t).1.symm hb.2.1 hb.1)
        (reidemeister3Right_sdr h t) :=
    reidemeister3Param_sdr_biequivariant h t a b
      (planarMerge12 h t) (planarMerge01 h t) (planarSplit1 h t) (planarMerge01 h t)
      (planar_frobenius_2d_cube_faces h t).1.symm
      (planar_frobenius_2d_cube_faces h t).2.2.2.2
      hid.2.1 hid.2.2.2.1 hid.2.2.2.2.1 hid.2.2.2.2.2.2
      hb.2.1 hb.1 hb.2.2.2.1 hb.1
  have hSwap :
      EquivariantChainHomotopyEquiv4
        (reidemeister3ReducedOuterEndo4 h t a b (planarMerge01 h t) (planarMerge12 h t)
          (planar_frobenius_2d_cube_faces h t).1 hb.1 hb.2.1)
        (reidemeister3ReducedOuterEndo4 h t a b (planarMerge12 h t) (planarMerge01 h t)
          (planar_frobenius_2d_cube_faces h t).1.symm hb.2.1 hb.1)
        (reidemeister3Reduced_swapEquiv h t) :=
    { f0_eq := rfl
      f1_eq := by apply LinearMap.ext; intro ⟨_, _⟩; rfl
      f2_eq := by apply LinearMap.ext; intro ⟨_, _⟩; rfl
      f3_eq := rfl
      g0_eq := rfl
      g1_eq := by apply LinearMap.ext; intro ⟨_, _⟩; rfl
      g2_eq := by apply LinearMap.ext; intro ⟨_, _⟩; rfl
      g3_eq := rfl
      hC1_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv]
      hC2_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv]
      hC3_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv]
      hD1_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv]
      hD2_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv]
      hD3_eq := by apply LinearMap.ext; intro _; simp [reidemeister3Reduced_swapEquiv] }
  exact (hL.trans hSwap).trans hR.symm

/-! ### Subsection 1.2: 5-Term Cochain Complexes (`ChainComplex5` / `ChainHomotopyEquiv5`) and Division-Free Outer-Tangle Koszul Crossing Welding of 4-Term Complexes (Including 3-Crossing Reidemeister III) -/

/-- Five-term cochain complex `C0 →[d0] C1 →[d1] C2 →[d2] C3 →[d3] C4` over a commutative ring `R`,
supporting 4-crossing outer-welded Reidemeister-III movies across degrees `0..4`. -/
structure ChainComplex5 (R : Type*) [CommRing R] where
  C0 : Type*
  C1 : Type*
  C2 : Type*
  C3 : Type*
  C4 : Type*
  [add0 : AddCommGroup C0]
  [mod0 : Module R C0]
  [add1 : AddCommGroup C1]
  [mod1 : Module R C1]
  [add2 : AddCommGroup C2]
  [mod2 : Module R C2]
  [add3 : AddCommGroup C3]
  [mod3 : Module R C3]
  [add4 : AddCommGroup C4]
  [mod4 : Module R C4]
  d0 : C0 →ₗ[R] C1
  d1 : C1 →ₗ[R] C2
  d2 : C2 →ₗ[R] C3
  d3 : C3 →ₗ[R] C4
  d1_comp_d0 : d1.comp d0 = 0
  d2_comp_d1 : d2.comp d1 = 0
  d3_comp_d2 : d3.comp d2 = 0

attribute [instance] ChainComplex5.add0 ChainComplex5.mod0
  ChainComplex5.add1 ChainComplex5.mod1
  ChainComplex5.add2 ChainComplex5.mod2
  ChainComplex5.add3 ChainComplex5.mod3
  ChainComplex5.add4 ChainComplex5.mod4

namespace ChainComplex5

section Cohomology
variable {R : Type*} [CommRing R] (C : ChainComplex5 R)

abbrev H0 : Type _ := LinearMap.ker C.d0

def B1Submodule : Submodule R (LinearMap.ker C.d1) :=
  (LinearMap.range C.d0).comap (LinearMap.ker C.d1).subtype

abbrev H1 : Type _ := (LinearMap.ker C.d1) ⧸ C.B1Submodule

def B2Submodule : Submodule R (LinearMap.ker C.d2) :=
  (LinearMap.range C.d1).comap (LinearMap.ker C.d2).subtype

abbrev H2 : Type _ := (LinearMap.ker C.d2) ⧸ C.B2Submodule

def B3Submodule : Submodule R (LinearMap.ker C.d3) :=
  (LinearMap.range C.d2).comap (LinearMap.ker C.d3).subtype

abbrev H3 : Type _ := (LinearMap.ker C.d3) ⧸ C.B3Submodule

abbrev H4 : Type _ := C.C4 ⧸ LinearMap.range C.d3

end Cohomology
end ChainComplex5

/-- Explicit division-free two-sided chain-homotopy equivalence between two 5-term cochain complexes
`C, D : ChainComplex5 R`. -/
structure ChainHomotopyEquiv5 {R : Type*} [CommRing R] (C D : ChainComplex5 R) where
  f0 : C.C0 →ₗ[R] D.C0
  f1 : C.C1 →ₗ[R] D.C1
  f2 : C.C2 →ₗ[R] D.C2
  f3 : C.C3 →ₗ[R] D.C3
  f4 : C.C4 →ₗ[R] D.C4
  g0 : D.C0 →ₗ[R] C.C0
  g1 : D.C1 →ₗ[R] C.C1
  g2 : D.C2 →ₗ[R] C.C2
  g3 : D.C3 →ₗ[R] C.C3
  g4 : D.C4 →ₗ[R] C.C4
  f_comm0 : D.d0.comp f0 = f1.comp C.d0
  f_comm1 : D.d1.comp f1 = f2.comp C.d1
  f_comm2 : D.d2.comp f2 = f3.comp C.d2
  f_comm3 : D.d3.comp f3 = f4.comp C.d3
  g_comm0 : C.d0.comp g0 = g1.comp D.d0
  g_comm1 : C.d1.comp g1 = g2.comp D.d1
  g_comm2 : C.d2.comp g2 = g3.comp D.d2
  g_comm3 : C.d3.comp g3 = g4.comp D.d3
  hC1 : C.C1 →ₗ[R] C.C0
  hC2 : C.C2 →ₗ[R] C.C1
  hC3 : C.C3 →ₗ[R] C.C2
  hC4 : C.C4 →ₗ[R] C.C3
  hD1 : D.C1 →ₗ[R] D.C0
  hD2 : D.C2 →ₗ[R] D.C1
  hD3 : D.C3 →ₗ[R] D.C2
  hD4 : D.C4 →ₗ[R] D.C3
  gf0 : g0.comp f0 + hC1.comp C.d0 = LinearMap.id
  gf1 : g1.comp f1 + (C.d0.comp hC1 + hC2.comp C.d1) = LinearMap.id
  gf2 : g2.comp f2 + (C.d1.comp hC2 + hC3.comp C.d2) = LinearMap.id
  gf3 : g3.comp f3 + (C.d2.comp hC3 + hC4.comp C.d3) = LinearMap.id
  gf4 : g4.comp f4 + C.d3.comp hC4 = LinearMap.id
  fg0 : f0.comp g0 + hD1.comp D.d0 = LinearMap.id
  fg1 : f1.comp g1 + (D.d0.comp hD1 + hD2.comp D.d1) = LinearMap.id
  fg2 : f2.comp g2 + (D.d1.comp hD2 + hD3.comp D.d2) = LinearMap.id
  fg3 : f3.comp g3 + (D.d2.comp hD3 + hD4.comp D.d3) = LinearMap.id
  fg4 : f4.comp g4 + D.d3.comp hD4 = LinearMap.id

private def middleCohomologyEquivAux {R : Type*} [CommRing R]
    {A0 A1 A2 B0 B1 B2 : Type*}
    [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1] [AddCommGroup A2] [Module R A2]
    [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1] [AddCommGroup B2] [Module R B2]
    (dA0 : A0 →ₗ[R] A1) (dA1 : A1 →ₗ[R] A2)
    (dB0 : B0 →ₗ[R] B1) (dB1 : B1 →ₗ[R] B2)
    (f0 : A0 →ₗ[R] B0) (f1 : A1 →ₗ[R] B1) (f2 : A2 →ₗ[R] B2)
    (g0 : B0 →ₗ[R] A0) (g1 : B1 →ₗ[R] A1) (g2 : B2 →ₗ[R] A2)
    (hA1 : A1 →ₗ[R] A0) (hA2 : A2 →ₗ[R] A1)
    (hB1 : B1 →ₗ[R] B0) (hB2 : B2 →ₗ[R] B1)
    (fc0 : dB0.comp f0 = f1.comp dA0) (fc1 : dB1.comp f1 = f2.comp dA1)
    (gc0 : dA0.comp g0 = g1.comp dB0) (gc1 : dA1.comp g1 = g2.comp dB1)
    (gf1 : g1.comp f1 + (dA0.comp hA1 + hA2.comp dA1) = LinearMap.id)
    (fg1 : f1.comp g1 + (dB0.comp hB1 + hB2.comp dB1) = LinearMap.id) :
    ((LinearMap.ker dA1) ⧸ (LinearMap.range dA0).comap (LinearMap.ker dA1).subtype) ≃ₗ[R]
      ((LinearMap.ker dB1) ⧸ (LinearMap.range dB0).comap (LinearMap.ker dB1).subtype) := by
  let BA := (LinearMap.range dA0).comap (LinearMap.ker dA1).subtype
  let BB := (LinearMap.range dB0).comap (LinearMap.ker dB1).subtype
  let fKer : LinearMap.ker dA1 →ₗ[R] LinearMap.ker dB1 :=
    { toFun := fun z => ⟨f1 z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp fc1 z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun z₁ z₂ => Subtype.ext (map_add f1 z₁.1 z₂.1)
      map_smul' := fun r z => Subtype.ext (map_smul f1 r z.1) }
  let gKer : LinearMap.ker dB1 →ₗ[R] LinearMap.ker dA1 :=
    { toFun := fun w => ⟨g1 w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp gc1 w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add g1 w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (map_smul g1 r w.1) }
  have hfB : BA ≤ BB.comap fKer := by
    rintro z ⟨u, hu⟩
    change f1 z.1 ∈ LinearMap.range dB0
    refine ⟨f0 u, ?_⟩
    have h := LinearMap.ext_iff.mp fc0 u
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hu]; rfl
  have hgB : BB ≤ BA.comap gKer := by
    rintro w ⟨v, hv⟩
    change g1 w.1 ∈ LinearMap.range dA0
    refine ⟨g0 v, ?_⟩
    have h := LinearMap.ext_iff.mp gc0 v
    dsimp only [LinearMap.comp_apply] at h
    rw [h, hv]; rfl
  refine LinearEquiv.ofLinearMap
    (Submodule.mapQ BA BB fKer hfB)
    (Submodule.mapQ BB BA gKer hgB) ?_ ?_
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun w => ?_)
    change Submodule.Quotient.mk (fKer (gKer w)) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    change f1 (g1 w.1) - w.1 ∈ LinearMap.range dB0
    have h := LinearMap.ext_iff.mp fg1 w.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
    refine ⟨-hB1 w.1, ?_⟩
    calc
      dB0 (-hB1 w.1) = -dB0 (hB1 w.1) := map_neg dB0 (hB1 w.1)
      _ = f1 (g1 w.1) - (f1 (g1 w.1) + dB0 (hB1 w.1)) := by abel
      _ = f1 (g1 w.1) - w.1 := by rw [h]
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change Submodule.Quotient.mk (gKer (fKer z)) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change g1 (f1 z.1) - z.1 ∈ LinearMap.range dA0
    have h := LinearMap.ext_iff.mp gf1 z.1
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
    refine ⟨-hA1 z.1, ?_⟩
    calc
      dA0 (-hA1 z.1) = -dA0 (hA1 z.1) := map_neg dA0 (hA1 z.1)
      _ = g1 (f1 z.1) - (g1 (f1 z.1) + dA0 (hA1 z.1)) := by abel
      _ = g1 (f1 z.1) - z.1 := by rw [h]

/-- Induced `R`-linear cohomology isomorphisms across all five degrees (`H⁰..H⁴`) for any
`ChainHomotopyEquiv5 C D`. -/
def ChainHomotopyEquiv5.cohomologyLinearEquivs {R : Type*} [CommRing R] {C D : ChainComplex5 R}
    (E : ChainHomotopyEquiv5 C D) :
    (C.H0 ≃ₗ[R] D.H0) × (C.H1 ≃ₗ[R] D.H1) × (C.H2 ≃ₗ[R] D.H2) ×
      (C.H3 ≃ₗ[R] D.H3) × (C.H4 ≃ₗ[R] D.H4) :=
  let e0 : C.H0 ≃ₗ[R] D.H0 :=
    { toFun := fun z => ⟨E.f0 z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.f_comm0 z.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add E.f0 x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul E.f0 r x.1)
      invFun := fun w => ⟨E.g0 w.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.ext_iff.mp E.g_comm0 w.1
        dsimp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp w.2, map_zero]⟩
      left_inv := fun z => by
        apply Subtype.ext
        have h := LinearMap.ext_iff.mp E.gf0 z.1
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h
        exact h
      right_inv := fun w => by
        apply Subtype.ext
        have h := LinearMap.ext_iff.mp E.fg0 w.1
        dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
        rw [LinearMap.mem_ker.mp w.2, map_zero, add_zero] at h
        exact h }
  let e1 : C.H1 ≃ₗ[R] D.H1 :=
    middleCohomologyEquivAux C.d0 C.d1 D.d0 D.d1 E.f0 E.f1 E.f2 E.g0 E.g1 E.g2
      E.hC1 E.hC2 E.hD1 E.hD2 E.f_comm0 E.f_comm1 E.g_comm0 E.g_comm1 E.gf1 E.fg1
  let e2 : C.H2 ≃ₗ[R] D.H2 :=
    middleCohomologyEquivAux C.d1 C.d2 D.d1 D.d2 E.f1 E.f2 E.f3 E.g1 E.g2 E.g3
      E.hC2 E.hC3 E.hD2 E.hD3 E.f_comm1 E.f_comm2 E.g_comm1 E.g_comm2 E.gf2 E.fg2
  let e3 : C.H3 ≃ₗ[R] D.H3 :=
    middleCohomologyEquivAux C.d2 C.d3 D.d2 D.d3 E.f2 E.f3 E.f4 E.g2 E.g3 E.g4
      E.hC3 E.hC4 E.hD3 E.hD4 E.f_comm2 E.f_comm3 E.g_comm2 E.g_comm3 E.gf3 E.fg3
  let e4 : C.H4 ≃ₗ[R] D.H4 := by
    have hfR : LinearMap.range C.d3 ≤ (LinearMap.range D.d3).comap E.f4 := by
      rintro _ ⟨u, rfl⟩
      change E.f4 (C.d3 u) ∈ LinearMap.range D.d3
      refine ⟨E.f3 u, ?_⟩
      have h := LinearMap.ext_iff.mp E.f_comm3 u
      exact h
    have hgR : LinearMap.range D.d3 ≤ (LinearMap.range C.d3).comap E.g4 := by
      rintro _ ⟨v, rfl⟩
      change E.g4 (D.d3 v) ∈ LinearMap.range C.d3
      refine ⟨E.g3 v, ?_⟩
      have h := LinearMap.ext_iff.mp E.g_comm3 v
      exact h
    refine LinearEquiv.ofLinearMap
      (Submodule.mapQ (LinearMap.range C.d3) (LinearMap.range D.d3) E.f4 hfR)
      (Submodule.mapQ (LinearMap.range D.d3) (LinearMap.range C.d3) E.g4 hgR) ?_ ?_
    · apply LinearMap.ext; intro q
      refine Quotient.inductionOn' q (fun w => ?_)
      change Submodule.Quotient.mk (E.f4 (E.g4 w)) = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq]
      have h := LinearMap.ext_iff.mp E.fg4 w
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
      refine ⟨-E.hD4 w, ?_⟩
      calc
        D.d3 (-E.hD4 w) = -D.d3 (E.hD4 w) := map_neg D.d3 (E.hD4 w)
        _ = E.f4 (E.g4 w) - (E.f4 (E.g4 w) + D.d3 (E.hD4 w)) := by abel
        _ = E.f4 (E.g4 w) - w := by rw [h]
    · apply LinearMap.ext; intro q
      refine Quotient.inductionOn' q (fun z => ?_)
      change Submodule.Quotient.mk (E.g4 (E.f4 z)) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      have h := LinearMap.ext_iff.mp E.gf4 z
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
      refine ⟨-E.hC4 z, ?_⟩
      calc
        C.d3 (-E.hC4 z) = -C.d3 (E.hC4 z) := map_neg C.d3 (E.hC4 z)
        _ = E.g4 (E.f4 z) - (E.g4 (E.f4 z) + C.d3 (E.hC4 z)) := by abel
        _ = E.g4 (E.f4 z) - z := by rw [h]
  (e0, e1, e2, e3, e4)

private abbrev piLift5 {R I M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) : (I → M) →ₗ[R] (I → N) where
  toFun f α := φ (f α)
  map_add' f g := by funext α; exact map_add φ (f α) (g α)
  map_smul' r f := by funext α; exact map_smul φ r (f α)

private def matLift5 {R I₀ I₁ M : Type*} [CommRing R] [Fintype I₀]
    [AddCommGroup M] [Module R M] (matE : I₁ → I₀ → R) :
    (I₀ → M) →ₗ[R] (I₁ → M) where
  toFun f β := ∑ α : I₀, matE β α • f α
  map_add' f g := by funext β; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext β
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun α _ => smul_comm (matE β α) r (f α))

private theorem piLift5_comm_mat {R I₀ I₁ M N : Type*} [CommRing R] [Fintype I₀]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (matE : I₁ → I₀ → R) :
    (piLift5 φ).comp (matLift5 (M := M) matE) =
      (matLift5 (M := N) matE).comp (piLift5 φ) := by
  apply LinearMap.ext; intro f; funext β
  change φ (∑ α : I₀, matE β α • f α) = ∑ α : I₀, matE β α • φ (f α)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun α _ => map_smul φ (matE β α) (f α))

/-- **5-Term Koszul Outer-Tangle Welded Cochain Complex (`ChainComplex4 → ChainComplex5`)**:
welds any 4-term inner tangle complex `C : ChainComplex4 R` (such as 3-crossing Reidemeister III)
against an arbitrary outer crossing differential matrix `matE : I₁ → I₀ → R` with Koszul total
differentials (`d² = 0` unconditionally). -/
abbrev weldedOuterCrossingComplex5 {R : Type*} [CommRing R]
    (C : ChainComplex4 R)
    {I₀ I₁ : Type*} [Fintype I₀]
    (matE : I₁ → I₀ → R) : ChainComplex5 R where
  C0 := I₀ → C.C0
  C1 := (I₀ → C.C1) × (I₁ → C.C0)
  C2 := (I₀ → C.C2) × (I₁ → C.C1)
  C3 := (I₀ → C.C3) × (I₁ → C.C2)
  C4 := I₁ → C.C3
  d0 := (piLift5 C.d0).prod (-matLift5 matE)
  d1 :=
    let p0 := LinearMap.fst R (I₀ → C.C1) (I₁ → C.C0)
    let p1 := LinearMap.snd R (I₀ → C.C1) (I₁ → C.C0)
    ((piLift5 C.d1).comp p0).prod ((matLift5 matE).comp p0 + (piLift5 C.d0).comp p1)
  d2 :=
    let q0 := LinearMap.fst R (I₀ → C.C2) (I₁ → C.C1)
    let q1 := LinearMap.snd R (I₀ → C.C2) (I₁ → C.C1)
    ((piLift5 C.d2).comp q0).prod ((-(matLift5 matE).comp q0) + (piLift5 C.d1).comp q1)
  d3 :=
    let r0 := LinearMap.fst R (I₀ → C.C3) (I₁ → C.C2)
    let r1 := LinearMap.snd R (I₀ → C.C3) (I₁ → C.C2)
    (matLift5 matE).comp r0 + (piLift5 C.d2).comp r1
  d1_comp_d0 := by
    apply LinearMap.ext; intro f
    have hc := piLift5_comm_mat C.d0 matE
    have hcm := LinearMap.ext_iff.mp hc f
    dsimp only [LinearMap.comp_apply] at hcm
    apply Prod.ext
    · funext α
      simpa using LinearMap.ext_iff.mp C.d1_comp_d0 (f α)
    · change matLift5 matE (piLift5 C.d0 f) + piLift5 C.d0 (-matLift5 matE f) = 0
      rw [map_neg, hcm, add_neg_cancel]
  d2_comp_d1 := by
    apply LinearMap.ext; intro ⟨f1, g0⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat C.d1 matE) f1
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α
      simpa using LinearMap.ext_iff.mp C.d2_comp_d1 (f1 α)
    · change -matLift5 matE (piLift5 C.d1 f1) +
        piLift5 C.d1 (matLift5 matE f1 + piLift5 C.d0 g0) = 0
      have hd0 : piLift5 C.d1 (piLift5 C.d0 g0) = 0 := by
        funext β; simpa using LinearMap.ext_iff.mp C.d1_comp_d0 (g0 β)
      rw [map_add, hd0, add_zero, hc, neg_add_cancel]
  d3_comp_d2 := by
    apply LinearMap.ext; intro ⟨f2, g1⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat C.d2 matE) f2
    dsimp only [LinearMap.comp_apply] at hc
    change matLift5 matE (piLift5 C.d2 f2) +
      piLift5 C.d2 (-matLift5 matE f2 + piLift5 C.d1 g1) = 0
    have hd1 : piLift5 C.d2 (piLift5 C.d1 g1) = 0 := by
      funext β; simpa using LinearMap.ext_iff.mp C.d2_comp_d1 (g1 β)
    rw [map_add, map_neg, hd1, add_zero, hc, add_neg_cancel]

/-- **Division-Free 5-Term Outer-Tangle Koszul Gluing Functoriality
(`ChainHomotopyEquiv4 → ChainHomotopyEquiv5`)**:
welding any 4-term two-sided chain-homotopy equivalence `E : ChainHomotopyEquiv4 C D` against an
arbitrary outer crossing differential matrix `matE : I₁ → I₀ → R` induces an explicit division-free
5-term two-sided chain-homotopy equivalence
`weldedOuterCrossingComplex5 C matE ≃_h weldedOuterCrossingComplex5 D matE` over *every*
commutative ring `R`. -/
def weldedOuterCrossing_chainHomotopyEquiv5 {R : Type*} [CommRing R]
    {C D : ChainComplex4 R} (E : ChainHomotopyEquiv4 C D)
    {I₀ I₁ : Type*} [Fintype I₀]
    (matE : I₁ → I₀ → R) :
    ChainHomotopyEquiv5
      (weldedOuterCrossingComplex5 C matE)
      (weldedOuterCrossingComplex5 D matE) where
  f0 := piLift5 E.f0
  f1 :=
    ((piLift5 E.f1).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.f0).comp (LinearMap.snd R _ _))
  f2 :=
    ((piLift5 E.f2).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.f1).comp (LinearMap.snd R _ _))
  f3 :=
    ((piLift5 E.f3).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.f2).comp (LinearMap.snd R _ _))
  f4 := piLift5 E.f3
  g0 := piLift5 E.g0
  g1 :=
    ((piLift5 E.g1).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.g0).comp (LinearMap.snd R _ _))
  g2 :=
    ((piLift5 E.g2).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.g1).comp (LinearMap.snd R _ _))
  g3 :=
    ((piLift5 E.g3).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.g2).comp (LinearMap.snd R _ _))
  g4 := piLift5 E.g3
  f_comm0 := by
    apply LinearMap.ext; intro f0
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.f0 matE) f0
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.f_comm0 (f0 α)
    · change -matLift5 matE (piLift5 E.f0 f0) = piLift5 E.f0 (-matLift5 matE f0)
      rw [map_neg, hc]
  f_comm1 := by
    apply LinearMap.ext; intro ⟨f1, g0⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.f1 matE) f1
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.f_comm1 (f1 α)
    · change matLift5 matE (piLift5 E.f1 f1) + piLift5 D.d0 (piLift5 E.f0 g0) =
        piLift5 E.f1 (matLift5 matE f1 + piLift5 C.d0 g0)
      have hd0 : piLift5 D.d0 (piLift5 E.f0 g0) = piLift5 E.f1 (piLift5 C.d0 g0) := by
        funext β; exact LinearMap.ext_iff.mp E.f_comm0 (g0 β)
      rw [map_add, hc, hd0]
  f_comm2 := by
    apply LinearMap.ext; intro ⟨f2, g1⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.f2 matE) f2
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.f_comm2 (f2 α)
    · change -matLift5 matE (piLift5 E.f2 f2) + piLift5 D.d1 (piLift5 E.f1 g1) =
        piLift5 E.f2 (-matLift5 matE f2 + piLift5 C.d1 g1)
      have hd1 : piLift5 D.d1 (piLift5 E.f1 g1) = piLift5 E.f2 (piLift5 C.d1 g1) := by
        funext β; exact LinearMap.ext_iff.mp E.f_comm1 (g1 β)
      rw [map_add, map_neg, hc, hd1]
  f_comm3 := by
    apply LinearMap.ext; intro ⟨f3, g2⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.f3 matE) f3
    dsimp only [LinearMap.comp_apply] at hc
    change matLift5 matE (piLift5 E.f3 f3) + piLift5 D.d2 (piLift5 E.f2 g2) =
      piLift5 E.f3 (matLift5 matE f3 + piLift5 C.d2 g2)
    have hd2 : piLift5 D.d2 (piLift5 E.f2 g2) = piLift5 E.f3 (piLift5 C.d2 g2) := by
      funext β; exact LinearMap.ext_iff.mp E.f_comm2 (g2 β)
    rw [map_add, hc, hd2]
  g_comm0 := by
    apply LinearMap.ext; intro f0
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.g0 matE) f0
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.g_comm0 (f0 α)
    · change -matLift5 matE (piLift5 E.g0 f0) = piLift5 E.g0 (-matLift5 matE f0)
      rw [map_neg, hc]
  g_comm1 := by
    apply LinearMap.ext; intro ⟨f1, g0⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.g1 matE) f1
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.g_comm1 (f1 α)
    · change matLift5 matE (piLift5 E.g1 f1) + piLift5 C.d0 (piLift5 E.g0 g0) =
        piLift5 E.g1 (matLift5 matE f1 + piLift5 D.d0 g0)
      have hd0 : piLift5 C.d0 (piLift5 E.g0 g0) = piLift5 E.g1 (piLift5 D.d0 g0) := by
        funext β; exact LinearMap.ext_iff.mp E.g_comm0 (g0 β)
      rw [map_add, hc, hd0]
  g_comm2 := by
    apply LinearMap.ext; intro ⟨f2, g1⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.g2 matE) f2
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.g_comm2 (f2 α)
    · change -matLift5 matE (piLift5 E.g2 f2) + piLift5 C.d1 (piLift5 E.g1 g1) =
        piLift5 E.g2 (-matLift5 matE f2 + piLift5 D.d1 g1)
      have hd1 : piLift5 C.d1 (piLift5 E.g1 g1) = piLift5 E.g2 (piLift5 D.d1 g1) := by
        funext β; exact LinearMap.ext_iff.mp E.g_comm1 (g1 β)
      rw [map_add, map_neg, hc, hd1]
  g_comm3 := by
    apply LinearMap.ext; intro ⟨f3, g2⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.g3 matE) f3
    dsimp only [LinearMap.comp_apply] at hc
    change matLift5 matE (piLift5 E.g3 f3) + piLift5 C.d2 (piLift5 E.g2 g2) =
      piLift5 E.g3 (matLift5 matE f3 + piLift5 D.d2 g2)
    have hd2 : piLift5 C.d2 (piLift5 E.g2 g2) = piLift5 E.g3 (piLift5 D.d2 g2) := by
      funext β; exact LinearMap.ext_iff.mp E.g_comm2 (g2 β)
    rw [map_add, hc, hd2]
  hC1 := (piLift5 E.hC1).comp (LinearMap.fst R _ _)
  hC2 :=
    ((piLift5 E.hC2).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.hC1).comp (LinearMap.snd R _ _))
  hC3 :=
    ((piLift5 E.hC3).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.hC2).comp (LinearMap.snd R _ _))
  hC4 := (0 : (I₁ → C.C3) →ₗ[R] (I₀ → C.C3)).prod (piLift5 E.hC3)
  hD1 := (piLift5 E.hD1).comp (LinearMap.fst R _ _)
  hD2 :=
    ((piLift5 E.hD2).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.hD1).comp (LinearMap.snd R _ _))
  hD3 :=
    ((piLift5 E.hD3).comp (LinearMap.fst R _ _)).prod
      ((piLift5 E.hD2).comp (LinearMap.snd R _ _))
  hD4 := (0 : (I₁ → D.C3) →ₗ[R] (I₀ → D.C3)).prod (piLift5 E.hD3)
  gf0 := by
    apply LinearMap.ext; intro f0; funext α
    exact LinearMap.ext_iff.mp E.gf0 (f0 α)
  gf1 := by
    apply LinearMap.ext; intro ⟨f1, g0⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hC1 matE) f1
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.gf1 (f1 α)
    · change piLift5 E.g0 (piLift5 E.f0 g0) +
          (-matLift5 matE (piLift5 E.hC1 f1) +
            piLift5 E.hC1 (matLift5 matE f1 + piLift5 C.d0 g0)) = g0
      rw [map_add (piLift5 E.hC1), hc]
      funext β
      have h0 := LinearMap.ext_iff.mp E.gf0 (g0 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h0 ⊢
      calc
        E.g0 (E.f0 (g0 β)) + (-matLift5 matE (piLift5 E.hC1 f1) β +
            (matLift5 matE (piLift5 E.hC1 f1) β + E.hC1 (C.d0 (g0 β))))
          = E.g0 (E.f0 (g0 β)) + E.hC1 (C.d0 (g0 β)) := by abel
        _ = g0 β := h0
  gf2 := by
    apply LinearMap.ext; intro ⟨f2, g1⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hC2 matE) f2
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.gf2 (f2 α)
    · change piLift5 E.g1 (piLift5 E.f1 g1) +
          ((matLift5 matE (piLift5 E.hC2 f2) + piLift5 C.d0 (piLift5 E.hC1 g1)) +
            piLift5 E.hC2 (-matLift5 matE f2 + piLift5 C.d1 g1)) = g1
      rw [map_add (piLift5 E.hC2), map_neg (piLift5 E.hC2), hc]
      funext β
      have h1 := LinearMap.ext_iff.mp E.gf1 (g1 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h1 ⊢
      calc
        E.g1 (E.f1 (g1 β)) +
            ((matLift5 matE (piLift5 E.hC2 f2) β + C.d0 (E.hC1 (g1 β))) +
              (-matLift5 matE (piLift5 E.hC2 f2) β + E.hC2 (C.d1 (g1 β))))
          = E.g1 (E.f1 (g1 β)) + (C.d0 (E.hC1 (g1 β)) + E.hC2 (C.d1 (g1 β))) := by abel
        _ = g1 β := h1
  gf3 := by
    apply LinearMap.ext; intro ⟨f3, g2⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hC3 matE) f3
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α
      change E.g3 (E.f3 (f3 α)) + (C.d2 (E.hC3 (f3 α)) + 0) = f3 α
      rw [add_zero]
      exact LinearMap.ext_iff.mp E.gf3 (f3 α)
    · change piLift5 E.g2 (piLift5 E.f2 g2) +
          ((-matLift5 matE (piLift5 E.hC3 f3) + piLift5 C.d1 (piLift5 E.hC2 g2)) +
            piLift5 E.hC3 (matLift5 matE f3 + piLift5 C.d2 g2)) = g2
      rw [map_add (piLift5 E.hC3), hc]
      funext β
      have h2 := LinearMap.ext_iff.mp E.gf2 (g2 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h2 ⊢
      calc
        E.g2 (E.f2 (g2 β)) +
            ((-matLift5 matE (piLift5 E.hC3 f3) β + C.d1 (E.hC2 (g2 β))) +
              (matLift5 matE (piLift5 E.hC3 f3) β + E.hC3 (C.d2 (g2 β))))
          = E.g2 (E.f2 (g2 β)) + (C.d1 (E.hC2 (g2 β)) + E.hC3 (C.d2 (g2 β))) := by abel
        _ = g2 β := h2
  gf4 := by
    apply LinearMap.ext; intro g3
    change piLift5 E.g3 (piLift5 E.f3 g3) +
      (matLift5 matE 0 + piLift5 C.d2 (piLift5 E.hC3 g3)) = g3
    rw [map_zero, zero_add]
    funext β
    exact LinearMap.ext_iff.mp E.gf3 (g3 β)
  fg0 := by
    apply LinearMap.ext; intro f0; funext α
    exact LinearMap.ext_iff.mp E.fg0 (f0 α)
  fg1 := by
    apply LinearMap.ext; intro ⟨f1, g0⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hD1 matE) f1
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.fg1 (f1 α)
    · change piLift5 E.f0 (piLift5 E.g0 g0) +
          (-matLift5 matE (piLift5 E.hD1 f1) +
            piLift5 E.hD1 (matLift5 matE f1 + piLift5 D.d0 g0)) = g0
      rw [map_add (piLift5 E.hD1), hc]
      funext β
      have h0 := LinearMap.ext_iff.mp E.fg0 (g0 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h0 ⊢
      calc
        E.f0 (E.g0 (g0 β)) + (-matLift5 matE (piLift5 E.hD1 f1) β +
            (matLift5 matE (piLift5 E.hD1 f1) β + E.hD1 (D.d0 (g0 β))))
          = E.f0 (E.g0 (g0 β)) + E.hD1 (D.d0 (g0 β)) := by abel
        _ = g0 β := h0
  fg2 := by
    apply LinearMap.ext; intro ⟨f2, g1⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hD2 matE) f2
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α; exact LinearMap.ext_iff.mp E.fg2 (f2 α)
    · change piLift5 E.f1 (piLift5 E.g1 g1) +
          ((matLift5 matE (piLift5 E.hD2 f2) + piLift5 D.d0 (piLift5 E.hD1 g1)) +
            piLift5 E.hD2 (-matLift5 matE f2 + piLift5 D.d1 g1)) = g1
      rw [map_add (piLift5 E.hD2), map_neg (piLift5 E.hD2), hc]
      funext β
      have h1 := LinearMap.ext_iff.mp E.fg1 (g1 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h1 ⊢
      calc
        E.f1 (E.g1 (g1 β)) +
            ((matLift5 matE (piLift5 E.hD2 f2) β + D.d0 (E.hD1 (g1 β))) +
              (-matLift5 matE (piLift5 E.hD2 f2) β + E.hD2 (D.d1 (g1 β))))
          = E.f1 (E.g1 (g1 β)) + (D.d0 (E.hD1 (g1 β)) + E.hD2 (D.d1 (g1 β))) := by abel
        _ = g1 β := h1
  fg3 := by
    apply LinearMap.ext; intro ⟨f3, g2⟩
    have hc := LinearMap.ext_iff.mp (piLift5_comm_mat E.hD3 matE) f3
    dsimp only [LinearMap.comp_apply] at hc
    apply Prod.ext
    · funext α
      change E.f3 (E.g3 (f3 α)) + (D.d2 (E.hD3 (f3 α)) + 0) = f3 α
      rw [add_zero]
      exact LinearMap.ext_iff.mp E.fg3 (f3 α)
    · change piLift5 E.f2 (piLift5 E.g2 g2) +
          ((-matLift5 matE (piLift5 E.hD3 f3) + piLift5 D.d1 (piLift5 E.hD2 g2)) +
            piLift5 E.hD3 (matLift5 matE f3 + piLift5 D.d2 g2)) = g2
      rw [map_add (piLift5 E.hD3), hc]
      funext β
      have h2 := LinearMap.ext_iff.mp E.fg2 (g2 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        Pi.add_apply, Pi.neg_apply] at h2 ⊢
      calc
        E.f2 (E.g2 (g2 β)) +
            ((-matLift5 matE (piLift5 E.hD3 f3) β + D.d1 (E.hD2 (g2 β))) +
              (matLift5 matE (piLift5 E.hD3 f3) β + E.hD3 (D.d2 (g2 β))))
          = E.f2 (E.g2 (g2 β)) + (D.d1 (E.hD2 (g2 β)) + E.hD3 (D.d2 (g2 β))) := by abel
        _ = g2 β := h2
  fg4 := by
    apply LinearMap.ext; intro g3
    change piLift5 E.f3 (piLift5 E.g3 g3) +
      (matLift5 matE 0 + piLift5 D.d2 (piLift5 E.hD3 g3)) = g3
    rw [map_zero, zero_add]
    funext β
    exact LinearMap.ext_iff.mp E.fg3 (g3 β)

/-- **Multi-Crossing Outer-Tangle Welded 3-Crossing Deformed `(h, t)` Reidemeister-III
Equivalence (`H⁰..H⁴`)**:
welding 3-crossing deformed `(h, t)` Reidemeister III (`σ₁ σ₂ σ₁ ≃_h σ₂ σ₁ σ₂`) against an arbitrary
outer crossing differential `matE : I₁ → I₀ → R` yields an explicit division-free 5-term two-sided
chain-homotopy equivalence over *every* commutative ring `R`, inducing `R`-linear cohomology
isomorphisms across all five degrees `H⁰..H⁴`. -/
def weldedOuterTangle_reidemeister3_chainHomotopyEquiv5 {R : Type*} [CommRing R] (h t : R)
    {I₀ I₁ : Type*} [Fintype I₀]
    (matE : I₁ → I₀ → R) :
    ChainHomotopyEquiv5
      (weldedOuterCrossingComplex5 (reidemeister3LeftComplex4 R h t) matE)
      (weldedOuterCrossingComplex5 (reidemeister3RightComplex4 R h t) matE) :=
  weldedOuterCrossing_chainHomotopyEquiv5 (reidemeister3_chainHomotopyEquiv h t) matE

/-! ### Subsection 1.3: Spectator-Circle `MultiCircleState` Decomposition, Exact Saddle Intertwining, and Arbitrary-Spectator-Circle Reidemeister I, II, and III Equivalences -/

/-- Canonical tensorial spectator-circle decomposition
`MultiCircleState R (I_loc ⊕ I_spec) ≃ₗ[R] ((I_spec → Bool) → MultiCircleState R I_loc)`
holding for **arbitrary** local and spectator circle index types `I_loc, I_spec` (no finiteness or
decidability assumptions required) and every commutative ring `R`. -/
def multiCircleSpectatorSplitEquiv (R : Type*) [CommRing R] (I_loc I_spec : Type*) :
    MultiCircleState R (I_loc ⊕ I_spec) ≃ₗ[R]
      ((I_spec → Bool) → MultiCircleState R I_loc) where
  toFun f σ_spec σ_loc := f (Sum.elim σ_loc σ_spec)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g σ := g (σ ∘ Sum.inr) (σ ∘ Sum.inl)
  left_inv f := by
    funext σ
    refine congrArg f ?_
    funext c; cases c <;> rfl
  right_inv _ := rfl

private def fin2OfBool : Bool → Fin 2
  | false => 0
  | true => 1

private def boolOfFin2 (i : Fin 2) : Bool :=
  if i.1 = 0 then false else true

private theorem fin2OfBool_boolOfFin2 (i : Fin 2) : fin2OfBool (boolOfFin2 i) = i := by
  fin_cases i <;> rfl

private theorem boolOfFin2_fin2OfBool (b : Bool) : boolOfFin2 (fin2OfBool b) = b := by
  cases b <;> rfl

/-- Two-circle state equivalence `MultiCircleState R (Fin 2) ≃ₗ[R] PlanarTwoCircles R`. -/
def multiCircleFin2Equiv (R : Type*) [CommRing R] :
    MultiCircleState R (Fin 2) ≃ₗ[R] PlanarTwoCircles R where
  toFun f i j := f (fun c => if c = 0 then boolOfFin2 i else boolOfFin2 j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun T σ := T (fin2OfBool (σ 0)) (fin2OfBool (σ 1))
  left_inv f := by
    funext σ
    refine congrArg f ?_
    funext c
    fin_cases c <;> simp [boolOfFin2_fin2OfBool]
  right_inv T := by
    funext i j
    simp [fin2OfBool_boolOfFin2]

/-- Three-circle state equivalence `MultiCircleState R (Fin 3) ≃ₗ[R] PlanarThreeCircles R`. -/
def multiCircleFin3Equiv (R : Type*) [CommRing R] :
    MultiCircleState R (Fin 3) ≃ₗ[R] PlanarThreeCircles R where
  toFun f i j k :=
    f (fun c => if c = 0 then boolOfFin2 i else if c = 1 then boolOfFin2 j else boolOfFin2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun W σ := W (fin2OfBool (σ 0)) (fin2OfBool (σ 1)) (fin2OfBool (σ 2))
  left_inv f := by
    funext σ
    refine congrArg f ?_
    funext c
    fin_cases c <;> simp [boolOfFin2_fin2OfBool]
  right_inv W := by
    funext i j k
    simp [fin2OfBool_boolOfFin2]

/-- Exact intertwining between `multiCircleMerge` on `Fin 2 ⊕ I_spec → Fin 1 ⊕ I_spec` (with
arbitrary spectator circles `I_spec`) and pointwise `planarMergeMap h t` on
`(I_spec → Bool) → PlanarTwoCircles R → (I_spec → Bool) → QuadExt R h t`. -/
theorem multiCircleMerge_spectator_intertwines_planarMerge {R : Type*} [CommRing R] (h t : R)
    (I_spec : Type*) [DecidableEq I_spec]
    (f : MultiCircleState R (Fin 2 ⊕ I_spec)) (σ_spec : I_spec → Bool) :
    multiCircleFin1Equiv h t
        (multiCircleSpectatorSplitEquiv R (Fin 1) I_spec
          (multiCircleMerge h t (Sum.map (fun _ => (0 : Fin 1)) id)
            (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) f) σ_spec) =
      planarMergeMap h t
        (multiCircleFin2Equiv R
          (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec)) := by
  have hst : ∀ (i j : Fin 2) (b_out : Bool),
      f (liftMergeState (Sum.map (fun _ : Fin 2 => (0 : Fin 1)) id)
          (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))
          (Sum.elim (fun _ : Fin 1 => b_out) σ_spec) (boolOfFin2 i) (boolOfFin2 j)) =
      multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec) i j := by
    intro i j b_out
    refine congrArg f ?_
    funext x
    cases x with
    | inl c => fin_cases c <;> simp [liftMergeState]
    | inr s => simp [liftMergeState]
  have hb0 : boolOfFin2 0 = false := rfl
  have hb1 : boolOfFin2 1 = true := rfl
  have h00 : ∀ b_out, f (liftMergeState (Sum.map (fun _ : Fin 2 => (0 : Fin 1)) id)
      (Sum.inl 0) (Sum.inl 1) (Sum.elim (fun _ : Fin 1 => b_out) σ_spec) false false) =
      multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec) 0 0 := by
    intro b_out; rw [← hb0]; exact hst 0 0 b_out
  have h01 : ∀ b_out, f (liftMergeState (Sum.map (fun _ : Fin 2 => (0 : Fin 1)) id)
      (Sum.inl 0) (Sum.inl 1) (Sum.elim (fun _ : Fin 1 => b_out) σ_spec) false true) =
      multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec) 0 1 := by
    intro b_out; nth_rw 1 [← hb0]; rw [← hb1]; exact hst 0 1 b_out
  have h10 : ∀ b_out, f (liftMergeState (Sum.map (fun _ : Fin 2 => (0 : Fin 1)) id)
      (Sum.inl 0) (Sum.inl 1) (Sum.elim (fun _ : Fin 1 => b_out) σ_spec) true false) =
      multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec) 1 0 := by
    intro b_out; rw [← hb1, ← hb0]; exact hst 1 0 b_out
  have h11 : ∀ b_out, f (liftMergeState (Sum.map (fun _ : Fin 2 => (0 : Fin 1)) id)
      (Sum.inl 0) (Sum.inl 1) (Sum.elim (fun _ : Fin 1 => b_out) σ_spec) true true) =
      multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec) 1 1 := by
    intro b_out; rw [← hb1]; exact hst 1 1 b_out
  let T := multiCircleFin2Equiv R (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec)
  refine QuadExt.ext ?_ ?_
  · change boolSum (fun b₁ => boolSum (fun b₂ =>
        frobeniusMulCoeff h t b₁ b₂ false *
          f (liftMergeState (Sum.map (fun _ => 0) id) (Sum.inl 0) (Sum.inl 1)
            (Sum.elim (fun _ => false) σ_spec) b₁ b₂))) = T 0 0 + t * T 1 1
    dsimp only [boolSum, frobeniusMulCoeff]
    rw [h00 false, h01 false, h10 false, h11 false]
    ring
  · change boolSum (fun b₁ => boolSum (fun b₂ =>
        frobeniusMulCoeff h t b₁ b₂ true *
          f (liftMergeState (Sum.map (fun _ => 0) id) (Sum.inl 0) (Sum.inl 1)
            (Sum.elim (fun _ => true) σ_spec) b₁ b₂))) = T 0 1 + T 1 0 + h * T 1 1
    dsimp only [boolSum, frobeniusMulCoeff]
    rw [h00 true, h01 true, h10 true, h11 true]
    ring

/-- Exact intertwining between `multiCircleSplit` on `Fin 1 ⊕ I_spec → Fin 2 ⊕ I_spec` (with
arbitrary spectator circles `I_spec`) and pointwise `planarSplitMap h t`. -/
theorem multiCircleSplit_spectator_intertwines_planarSplit {R : Type*} [CommRing R] (h t : R)
    (I_spec : Type*) [DecidableEq I_spec]
    (f : MultiCircleState R (Fin 1 ⊕ I_spec)) (σ_spec : I_spec → Bool) :
    multiCircleFin2Equiv R
        (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec
          (multiCircleSplit h t (Sum.map (fun _ => (0 : Fin 2)) id)
            (Sum.inl 0) (Sum.inl 0) (Sum.inl 1) f) σ_spec) =
      planarSplitMap h t
        (multiCircleFin1Equiv h t
          (multiCircleSpectatorSplitEquiv R (Fin 1) I_spec f σ_spec)) := by
  let x1 := multiCircleFin1Equiv h t (multiCircleSpectatorSplitEquiv R (Fin 1) I_spec f σ_spec)
  have hx_re : f (Sum.elim (fun _ : Fin 1 => false) σ_spec) = x1.re := rfl
  have hx_im : f (Sum.elim (fun _ : Fin 1 => true) σ_spec) = x1.im := rfl
  have hst : ∀ (b_in : Bool) (i j : Fin 2),
      f (liftSplitState (Sum.map (fun _ : Fin 1 => (0 : Fin 2)) id)
          (Sum.inl (0 : Fin 1))
          (Sum.elim (fun c : Fin 2 => if c = 0 then boolOfFin2 i else boolOfFin2 j) σ_spec) b_in) =
      f (Sum.elim (fun _ : Fin 1 => b_in) σ_spec) := by
    intro b_in i j
    refine congrArg f ?_
    funext x
    cases x with
    | inl c => fin_cases c; simp [liftSplitState]
    | inr s => simp [liftSplitState]
  funext i j
  fin_cases i <;> fin_cases j
  · change (-h) * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 0 else boolOfFin2 0) σ_spec) false) +
        t * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 0 else boolOfFin2 0) σ_spec) true) =
      -h * x1.re + t * x1.im
    rw [hst false 0 0, hst true 0 0, hx_re, hx_im]
  · change 1 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 0 else boolOfFin2 1) σ_spec) false) +
        0 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 0 else boolOfFin2 1) σ_spec) true) = x1.re
    rw [hst false 0 1, hst true 0 1, hx_re]; ring
  · change 1 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 1 else boolOfFin2 0) σ_spec) false) +
        0 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 1 else boolOfFin2 0) σ_spec) true) = x1.re
    rw [hst false 1 0, hst true 1 0, hx_re]; ring
  · change 0 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 1 else boolOfFin2 1) σ_spec) false) +
        1 * f (liftSplitState (Sum.map (fun _ => 0) id) (Sum.inl 0)
          (Sum.elim (fun c => if c = 0 then boolOfFin2 1 else boolOfFin2 1) σ_spec) true) = x1.im
    rw [hst false 1 1, hst true 1 1, hx_im]; ring

/-- Transfers a 3-term cochain complex `C : ChainComplex3 R` across degreewise `R`-linear
equivalences `(eNeg, eZero, ePos)` onto arbitrary target types `(MNeg, MZero, MPos)`. -/
abbrev transferComplex3 {R : Type*} [CommRing R] (C : ChainComplex3 R)
    {MNeg MZero MPos : Type*}
    [AddCommGroup MNeg] [Module R MNeg]
    [AddCommGroup MZero] [Module R MZero]
    [AddCommGroup MPos] [Module R MPos]
    (eNeg : MNeg ≃ₗ[R] C.CNeg)
    (eZero : MZero ≃ₗ[R] C.CZero)
    (ePos : MPos ≃ₗ[R] C.CPos) : ChainComplex3 R where
  CNeg := MNeg
  CZero := MZero
  CPos := MPos
  dNeg := (eZero.symm.toLinearMap.comp C.dNeg).comp eNeg.toLinearMap
  dZero := (ePos.symm.toLinearMap.comp C.dZero).comp eZero.toLinearMap
  d_sq := by
    apply LinearMap.ext; intro x
    change ePos.symm (C.dZero (eZero (eZero.symm (C.dNeg (eNeg x))))) = 0
    rw [eZero.apply_symm_apply]
    have hd := LinearMap.ext_iff.mp C.d_sq (eNeg x)
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
    rw [hd, map_zero]

/-- Transfers a 3-term two-sided chain-homotopy equivalence `ChainHomotopyEquiv3 C D` across
degreewise `R`-linear equivalences onto `transferComplex3`. -/
def transferChainHomotopyEquiv3 {R : Type*} [CommRing R]
    {C D : ChainComplex3 R} (E : ChainHomotopyEquiv3 C D)
    {MNeg MZero MPos NNeg NZero NPos : Type*}
    [AddCommGroup MNeg] [Module R MNeg]
    [AddCommGroup MZero] [Module R MZero]
    [AddCommGroup MPos] [Module R MPos]
    [AddCommGroup NNeg] [Module R NNeg]
    [AddCommGroup NZero] [Module R NZero]
    [AddCommGroup NPos] [Module R NPos]
    (eMN : MNeg ≃ₗ[R] C.CNeg) (eMZ : MZero ≃ₗ[R] C.CZero) (eMP : MPos ≃ₗ[R] C.CPos)
    (eNN : NNeg ≃ₗ[R] D.CNeg) (eNZ : NZero ≃ₗ[R] D.CZero) (eNP : NPos ≃ₗ[R] D.CPos) :
    ChainHomotopyEquiv3
      (transferComplex3 C eMN eMZ eMP)
      (transferComplex3 D eNN eNZ eNP) where
  fNeg := (eNN.symm.toLinearMap.comp E.fNeg).comp eMN.toLinearMap
  fZero := (eNZ.symm.toLinearMap.comp E.fZero).comp eMZ.toLinearMap
  fPos := (eNP.symm.toLinearMap.comp E.fPos).comp eMP.toLinearMap
  gNeg := (eMN.symm.toLinearMap.comp E.gNeg).comp eNN.toLinearMap
  gZero := (eMZ.symm.toLinearMap.comp E.gZero).comp eNZ.toLinearMap
  gPos := (eMP.symm.toLinearMap.comp E.gPos).comp eNP.toLinearMap
  f_comm_neg := by
    apply LinearMap.ext; intro x
    change eNZ.symm (D.dNeg (eNN (eNN.symm (E.fNeg (eMN x))))) =
      eNZ.symm (E.fZero (eMZ (eMZ.symm (C.dNeg (eMN x)))))
    rw [eNN.apply_symm_apply, eMZ.apply_symm_apply]
    exact congrArg eNZ.symm (LinearMap.ext_iff.mp E.f_comm_neg (eMN x))
  f_comm_zero := by
    apply LinearMap.ext; intro x
    change eNP.symm (D.dZero (eNZ (eNZ.symm (E.fZero (eMZ x))))) =
      eNP.symm (E.fPos (eMP (eMP.symm (C.dZero (eMZ x)))))
    rw [eNZ.apply_symm_apply, eMP.apply_symm_apply]
    exact congrArg eNP.symm (LinearMap.ext_iff.mp E.f_comm_zero (eMZ x))
  g_comm_neg := by
    apply LinearMap.ext; intro x
    change eMZ.symm (C.dNeg (eMN (eMN.symm (E.gNeg (eNN x))))) =
      eMZ.symm (E.gZero (eNZ (eNZ.symm (D.dNeg (eNN x)))))
    rw [eMN.apply_symm_apply, eNZ.apply_symm_apply]
    exact congrArg eMZ.symm (LinearMap.ext_iff.mp E.g_comm_neg (eNN x))
  g_comm_zero := by
    apply LinearMap.ext; intro x
    change eMP.symm (C.dZero (eMZ (eMZ.symm (E.gZero (eNZ x))))) =
      eMP.symm (E.gPos (eNP (eNP.symm (D.dZero (eNZ x)))))
    rw [eMZ.apply_symm_apply, eNP.apply_symm_apply]
    exact congrArg eMP.symm (LinearMap.ext_iff.mp E.g_comm_zero (eNZ x))
  hCZero := (eMN.symm.toLinearMap.comp E.hCZero).comp eMZ.toLinearMap
  hCPos := (eMZ.symm.toLinearMap.comp E.hCPos).comp eMP.toLinearMap
  hDZero := (eNN.symm.toLinearMap.comp E.hDZero).comp eNZ.toLinearMap
  hDPos := (eNZ.symm.toLinearMap.comp E.hDPos).comp eNP.toLinearMap
  gf_neg := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf_neg (eMN x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eMN.symm (E.gNeg (eNN (eNN.symm (E.fNeg (eMN x))))) +
      eMN.symm (E.hCZero (eMZ (eMZ.symm (C.dNeg (eMN x))))) = x
    rw [eNN.apply_symm_apply, eMZ.apply_symm_apply, ← map_add, h, eMN.symm_apply_apply]
  gf_zero := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf_zero (eMZ x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eMZ.symm (E.gZero (eNZ (eNZ.symm (E.fZero (eMZ x))))) +
      (eMZ.symm (C.dNeg (eMN (eMN.symm (E.hCZero (eMZ x))))) +
        eMZ.symm (E.hCPos (eMP (eMP.symm (C.dZero (eMZ x)))))) = x
    rw [eNZ.apply_symm_apply, eMN.apply_symm_apply, eMP.apply_symm_apply,
      ← map_add, ← map_add, h, eMZ.symm_apply_apply]
  gf_pos := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf_pos (eMP x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eMP.symm (E.gPos (eNP (eNP.symm (E.fPos (eMP x))))) +
      eMP.symm (C.dZero (eMZ (eMZ.symm (E.hCPos (eMP x))))) = x
    rw [eNP.apply_symm_apply, eMZ.apply_symm_apply, ← map_add, h, eMP.symm_apply_apply]
  fg_neg := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg_neg (eNN x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eNN.symm (E.fNeg (eMN (eMN.symm (E.gNeg (eNN x))))) +
      eNN.symm (E.hDZero (eNZ (eNZ.symm (D.dNeg (eNN x))))) = x
    rw [eMN.apply_symm_apply, eNZ.apply_symm_apply, ← map_add, h, eNN.symm_apply_apply]
  fg_zero := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg_zero (eNZ x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eNZ.symm (E.fZero (eMZ (eMZ.symm (E.gZero (eNZ x))))) +
      (eNZ.symm (D.dNeg (eNN (eNN.symm (E.hDZero (eNZ x))))) +
        eNZ.symm (E.hDPos (eNP (eNP.symm (D.dZero (eNZ x)))))) = x
    rw [eMZ.apply_symm_apply, eNN.apply_symm_apply, eNP.apply_symm_apply,
      ← map_add, ← map_add, h, eNZ.symm_apply_apply]
  fg_pos := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg_pos (eNP x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eNP.symm (E.fPos (eMP (eMP.symm (E.gPos (eNP x))))) +
      eNP.symm (D.dZero (eNZ (eNZ.symm (E.hDPos (eNP x))))) = x
    rw [eMP.apply_symm_apply, eNZ.apply_symm_apply, ← map_add, h, eNP.symm_apply_apply]

/-- Spectator-circle tensor product of a 3-term cochain complex `C : ChainComplex3 R` over an
arbitrary spectator state index `S` (`S = (I_spec → Bool)`). -/
abbrev spectatorPiComplex3 {R : Type*} [CommRing R] (S : Type*) (C : ChainComplex3 R) :
    ChainComplex3 R where
  CNeg := S → C.CNeg
  CZero := S → C.CZero
  CPos := S → C.CPos
  dNeg := piLift5 C.dNeg
  dZero := piLift5 C.dZero
  d_sq := by
    apply LinearMap.ext; intro f; funext s
    simpa using LinearMap.ext_iff.mp C.d_sq (f s)

/-- Lifts any `ChainHomotopyEquiv3 C D` tensorially across an arbitrary spectator state space `S`. -/
def spectatorPiChainHomotopyEquiv3 {R : Type*} [CommRing R] (S : Type*)
    {C D : ChainComplex3 R} (E : ChainHomotopyEquiv3 C D) :
    ChainHomotopyEquiv3 (spectatorPiComplex3 S C) (spectatorPiComplex3 S D) where
  fNeg := piLift5 E.fNeg
  fZero := piLift5 E.fZero
  fPos := piLift5 E.fPos
  gNeg := piLift5 E.gNeg
  gZero := piLift5 E.gZero
  gPos := piLift5 E.gPos
  f_comm_neg := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.f_comm_neg (f s)
  f_comm_zero := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.f_comm_zero (f s)
  g_comm_neg := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.g_comm_neg (f s)
  g_comm_zero := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.g_comm_zero (f s)
  hCZero := piLift5 E.hCZero
  hCPos := piLift5 E.hCPos
  hDZero := piLift5 E.hDZero
  hDPos := piLift5 E.hDPos
  gf_neg := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf_neg (f s)
  gf_zero := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf_zero (f s)
  gf_pos := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf_pos (f s)
  fg_neg := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg_neg (f s)
  fg_zero := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg_zero (f s)
  fg_pos := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg_pos (f s)

/-- Transfers a 4-term cochain complex `C : ChainComplex4 R` across degreewise `R`-linear
equivalences `(e0, e1, e2, e3)`. -/
abbrev transferComplex4 {R : Type*} [CommRing R] (C : ChainComplex4 R)
    {M0 M1 M2 M3 : Type*}
    [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2] [AddCommGroup M3] [Module R M3]
    (e0 : M0 ≃ₗ[R] C.C0) (e1 : M1 ≃ₗ[R] C.C1)
    (e2 : M2 ≃ₗ[R] C.C2) (e3 : M3 ≃ₗ[R] C.C3) : ChainComplex4 R where
  C0 := M0
  C1 := M1
  C2 := M2
  C3 := M3
  d0 := (e1.symm.toLinearMap.comp C.d0).comp e0.toLinearMap
  d1 := (e2.symm.toLinearMap.comp C.d1).comp e1.toLinearMap
  d2 := (e3.symm.toLinearMap.comp C.d2).comp e2.toLinearMap
  d1_comp_d0 := by
    apply LinearMap.ext; intro x
    change e2.symm (C.d1 (e1 (e1.symm (C.d0 (e0 x))))) = 0
    rw [e1.apply_symm_apply]
    have hd := LinearMap.ext_iff.mp C.d1_comp_d0 (e0 x)
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
    rw [hd, map_zero]
  d2_comp_d1 := by
    apply LinearMap.ext; intro x
    change e3.symm (C.d2 (e2 (e2.symm (C.d1 (e1 x))))) = 0
    rw [e2.apply_symm_apply]
    have hd := LinearMap.ext_iff.mp C.d2_comp_d1 (e1 x)
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
    rw [hd, map_zero]

/-- Transfers a 4-term two-sided chain-homotopy equivalence `ChainHomotopyEquiv4 C D` across
degreewise `R`-linear equivalences onto `transferComplex4`. -/
def transferChainHomotopyEquiv4 {R : Type*} [CommRing R]
    {C D : ChainComplex4 R} (E : ChainHomotopyEquiv4 C D)
    {M0 M1 M2 M3 N0 N1 N2 N3 : Type*}
    [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
    [AddCommGroup M2] [Module R M2] [AddCommGroup M3] [Module R M3]
    [AddCommGroup N0] [Module R N0] [AddCommGroup N1] [Module R N1]
    [AddCommGroup N2] [Module R N2] [AddCommGroup N3] [Module R N3]
    (eM0 : M0 ≃ₗ[R] C.C0) (eM1 : M1 ≃ₗ[R] C.C1)
    (eM2 : M2 ≃ₗ[R] C.C2) (eM3 : M3 ≃ₗ[R] C.C3)
    (eN0 : N0 ≃ₗ[R] D.C0) (eN1 : N1 ≃ₗ[R] D.C1)
    (eN2 : N2 ≃ₗ[R] D.C2) (eN3 : N3 ≃ₗ[R] D.C3) :
    ChainHomotopyEquiv4
      (transferComplex4 C eM0 eM1 eM2 eM3)
      (transferComplex4 D eN0 eN1 eN2 eN3) where
  f0 := (eN0.symm.toLinearMap.comp E.f0).comp eM0.toLinearMap
  f1 := (eN1.symm.toLinearMap.comp E.f1).comp eM1.toLinearMap
  f2 := (eN2.symm.toLinearMap.comp E.f2).comp eM2.toLinearMap
  f3 := (eN3.symm.toLinearMap.comp E.f3).comp eM3.toLinearMap
  g0 := (eM0.symm.toLinearMap.comp E.g0).comp eN0.toLinearMap
  g1 := (eM1.symm.toLinearMap.comp E.g1).comp eN1.toLinearMap
  g2 := (eM2.symm.toLinearMap.comp E.g2).comp eN2.toLinearMap
  g3 := (eM3.symm.toLinearMap.comp E.g3).comp eN3.toLinearMap
  f_comm0 := by
    apply LinearMap.ext; intro x
    change eN1.symm (D.d0 (eN0 (eN0.symm (E.f0 (eM0 x))))) =
      eN1.symm (E.f1 (eM1 (eM1.symm (C.d0 (eM0 x)))))
    rw [eN0.apply_symm_apply, eM1.apply_symm_apply]
    exact congrArg eN1.symm (LinearMap.ext_iff.mp E.f_comm0 (eM0 x))
  f_comm1 := by
    apply LinearMap.ext; intro x
    change eN2.symm (D.d1 (eN1 (eN1.symm (E.f1 (eM1 x))))) =
      eN2.symm (E.f2 (eM2 (eM2.symm (C.d1 (eM1 x)))))
    rw [eN1.apply_symm_apply, eM2.apply_symm_apply]
    exact congrArg eN2.symm (LinearMap.ext_iff.mp E.f_comm1 (eM1 x))
  f_comm2 := by
    apply LinearMap.ext; intro x
    change eN3.symm (D.d2 (eN2 (eN2.symm (E.f2 (eM2 x))))) =
      eN3.symm (E.f3 (eM3 (eM3.symm (C.d2 (eM2 x)))))
    rw [eN2.apply_symm_apply, eM3.apply_symm_apply]
    exact congrArg eN3.symm (LinearMap.ext_iff.mp E.f_comm2 (eM2 x))
  g_comm0 := by
    apply LinearMap.ext; intro x
    change eM1.symm (C.d0 (eM0 (eM0.symm (E.g0 (eN0 x))))) =
      eM1.symm (E.g1 (eN1 (eN1.symm (D.d0 (eN0 x)))))
    rw [eM0.apply_symm_apply, eN1.apply_symm_apply]
    exact congrArg eM1.symm (LinearMap.ext_iff.mp E.g_comm0 (eN0 x))
  g_comm1 := by
    apply LinearMap.ext; intro x
    change eM2.symm (C.d1 (eM1 (eM1.symm (E.g1 (eN1 x))))) =
      eM2.symm (E.g2 (eN2 (eN2.symm (D.d1 (eN1 x)))))
    rw [eM1.apply_symm_apply, eN2.apply_symm_apply]
    exact congrArg eM2.symm (LinearMap.ext_iff.mp E.g_comm1 (eN1 x))
  g_comm2 := by
    apply LinearMap.ext; intro x
    change eM3.symm (C.d2 (eM2 (eM2.symm (E.g2 (eN2 x))))) =
      eM3.symm (E.g3 (eN3 (eN3.symm (D.d2 (eN2 x)))))
    rw [eM2.apply_symm_apply, eN3.apply_symm_apply]
    exact congrArg eM3.symm (LinearMap.ext_iff.mp E.g_comm2 (eN2 x))
  hC1 := (eM0.symm.toLinearMap.comp E.hC1).comp eM1.toLinearMap
  hC2 := (eM1.symm.toLinearMap.comp E.hC2).comp eM2.toLinearMap
  hC3 := (eM2.symm.toLinearMap.comp E.hC3).comp eM3.toLinearMap
  hD1 := (eN0.symm.toLinearMap.comp E.hD1).comp eN1.toLinearMap
  hD2 := (eN1.symm.toLinearMap.comp E.hD2).comp eN2.toLinearMap
  hD3 := (eN2.symm.toLinearMap.comp E.hD3).comp eN3.toLinearMap
  gf0 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf0 (eM0 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eM0.symm (E.g0 (eN0 (eN0.symm (E.f0 (eM0 x))))) +
      eM0.symm (E.hC1 (eM1 (eM1.symm (C.d0 (eM0 x))))) = x
    rw [eN0.apply_symm_apply, eM1.apply_symm_apply, ← map_add, h, eM0.symm_apply_apply]
  gf1 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf1 (eM1 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eM1.symm (E.g1 (eN1 (eN1.symm (E.f1 (eM1 x))))) +
      (eM1.symm (C.d0 (eM0 (eM0.symm (E.hC1 (eM1 x))))) +
        eM1.symm (E.hC2 (eM2 (eM2.symm (C.d1 (eM1 x)))))) = x
    rw [eN1.apply_symm_apply, eM0.apply_symm_apply, eM2.apply_symm_apply,
      ← map_add, ← map_add, h, eM1.symm_apply_apply]
  gf2 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf2 (eM2 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eM2.symm (E.g2 (eN2 (eN2.symm (E.f2 (eM2 x))))) +
      (eM2.symm (C.d1 (eM1 (eM1.symm (E.hC2 (eM2 x))))) +
        eM2.symm (E.hC3 (eM3 (eM3.symm (C.d2 (eM2 x)))))) = x
    rw [eN2.apply_symm_apply, eM1.apply_symm_apply, eM3.apply_symm_apply,
      ← map_add, ← map_add, h, eM2.symm_apply_apply]
  gf3 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.gf3 (eM3 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eM3.symm (E.g3 (eN3 (eN3.symm (E.f3 (eM3 x))))) +
      eM3.symm (C.d2 (eM2 (eM2.symm (E.hC3 (eM3 x))))) = x
    rw [eN3.apply_symm_apply, eM2.apply_symm_apply, ← map_add, h, eM3.symm_apply_apply]
  fg0 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg0 (eN0 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eN0.symm (E.f0 (eM0 (eM0.symm (E.g0 (eN0 x))))) +
      eN0.symm (E.hD1 (eN1 (eN1.symm (D.d0 (eN0 x))))) = x
    rw [eM0.apply_symm_apply, eN1.apply_symm_apply, ← map_add, h, eN0.symm_apply_apply]
  fg1 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg1 (eN1 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eN1.symm (E.f1 (eM1 (eM1.symm (E.g1 (eN1 x))))) +
      (eN1.symm (D.d0 (eN0 (eN0.symm (E.hD1 (eN1 x))))) +
        eN1.symm (E.hD2 (eN2 (eN2.symm (D.d1 (eN1 x)))))) = x
    rw [eM1.apply_symm_apply, eN0.apply_symm_apply, eN2.apply_symm_apply,
      ← map_add, ← map_add, h, eN1.symm_apply_apply]
  fg2 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg2 (eN2 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eN2.symm (E.f2 (eM2 (eM2.symm (E.g2 (eN2 x))))) +
      (eN2.symm (D.d1 (eN1 (eN1.symm (E.hD2 (eN2 x))))) +
        eN2.symm (E.hD3 (eN3 (eN3.symm (D.d2 (eN2 x)))))) = x
    rw [eM2.apply_symm_apply, eN1.apply_symm_apply, eN3.apply_symm_apply,
      ← map_add, ← map_add, h, eN2.symm_apply_apply]
  fg3 := by
    apply LinearMap.ext; intro x
    have h := LinearMap.ext_iff.mp E.fg3 (eN3 x)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    change eN3.symm (E.f3 (eM3 (eM3.symm (E.g3 (eN3 x))))) +
      eN3.symm (D.d2 (eN2 (eN2.symm (E.hD3 (eN3 x))))) = x
    rw [eM3.apply_symm_apply, eN2.apply_symm_apply, ← map_add, h, eN3.symm_apply_apply]

/-- Spectator-circle tensor product of a 4-term cochain complex `C : ChainComplex4 R` over an
arbitrary spectator state index `S` (`S = (I_spec → Bool)`). -/
abbrev spectatorPiComplex4 {R : Type*} [CommRing R] (S : Type*) (C : ChainComplex4 R) :
    ChainComplex4 R where
  C0 := S → C.C0
  C1 := S → C.C1
  C2 := S → C.C2
  C3 := S → C.C3
  d0 := piLift5 C.d0
  d1 := piLift5 C.d1
  d2 := piLift5 C.d2
  d1_comp_d0 := by
    apply LinearMap.ext; intro f; funext s
    simpa using LinearMap.ext_iff.mp C.d1_comp_d0 (f s)
  d2_comp_d1 := by
    apply LinearMap.ext; intro f; funext s
    simpa using LinearMap.ext_iff.mp C.d2_comp_d1 (f s)

/-- Lifts any `ChainHomotopyEquiv4 C D` tensorially across an arbitrary spectator state space `S`. -/
def spectatorPiChainHomotopyEquiv4 {R : Type*} [CommRing R] (S : Type*)
    {C D : ChainComplex4 R} (E : ChainHomotopyEquiv4 C D) :
    ChainHomotopyEquiv4 (spectatorPiComplex4 S C) (spectatorPiComplex4 S D) where
  f0 := piLift5 E.f0
  f1 := piLift5 E.f1
  f2 := piLift5 E.f2
  f3 := piLift5 E.f3
  g0 := piLift5 E.g0
  g1 := piLift5 E.g1
  g2 := piLift5 E.g2
  g3 := piLift5 E.g3
  f_comm0 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.f_comm0 (f s)
  f_comm1 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.f_comm1 (f s)
  f_comm2 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.f_comm2 (f s)
  g_comm0 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.g_comm0 (f s)
  g_comm1 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.g_comm1 (f s)
  g_comm2 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.g_comm2 (f s)
  hC1 := piLift5 E.hC1
  hC2 := piLift5 E.hC2
  hC3 := piLift5 E.hC3
  hD1 := piLift5 E.hD1
  hD2 := piLift5 E.hD2
  hD3 := piLift5 E.hD3
  gf0 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf0 (f s)
  gf1 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf1 (f s)
  gf2 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf2 (f s)
  gf3 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.gf3 (f s)
  fg0 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg0 (f s)
  fg1 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg1 (f s)
  fg2 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg2 (f s)
  fg3 := by apply LinearMap.ext; intro f; funext s; exact LinearMap.ext_iff.mp E.fg3 (f s)

private def specState1Equiv {R : Type*} [CommRing R] (h t : R) (I_spec : Type*) :
    MultiCircleState R (Fin 1 ⊕ I_spec) ≃ₗ[R] ((I_spec → Bool) → QuadExt R h t) :=
  (multiCircleSpectatorSplitEquiv R (Fin 1) I_spec).trans
    (LinearEquiv.piCongrRight (fun _ => multiCircleFin1Equiv h t))

private def specState2Equiv (R : Type*) [CommRing R] (I_spec : Type*) :
    MultiCircleState R (Fin 2 ⊕ I_spec) ≃ₗ[R] ((I_spec → Bool) → PlanarTwoCircles R) :=
  (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec).trans
    (LinearEquiv.piCongrRight (fun _ => multiCircleFin2Equiv R))

private def specState3Equiv (R : Type*) [CommRing R] (I_spec : Type*) :
    MultiCircleState R (Fin 3 ⊕ I_spec) ≃ₗ[R] ((I_spec → Bool) → PlanarThreeCircles R) :=
  (multiCircleSpectatorSplitEquiv R (Fin 3) I_spec).trans
    (LinearEquiv.piCongrRight (fun _ => multiCircleFin3Equiv R))

private def piProdSplitEquiv (R : Type*) [CommRing R] (S A B : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    ((S → A) × (S → B)) ≃ₗ[R] (S → A × B) where
  toFun p s := (p.1 s, p.2 s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := (fun s => (f s).1, fun s => (f s).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def piUnitEquiv (R : Type*) [CommRing R] (S : Type*) :
    Unit ≃ₗ[R] (S → Unit) where
  toFun _ _ := ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv f := by funext _; rfl

/-- **Arbitrary-Spectator-Circle `MultiCircleState` Reidemeister I, II, and III Two-Sided
Chain-Homotopy Equivalences**:
for *any* spectator circle index type `I_spec` (finite or infinite) and *every* commutative ring
`R` and `(h, t) ∈ R × R`, deformed `(h, t)` right Reidemeister I, left Reidemeister I, 2-crossing
Reidemeister II, and 3-crossing Reidemeister III lift directly onto `MultiCircleState R (Fin k ⊕ I_spec)`
vertex modules (`k ∈ {1, 2, 3}` active circles plus all spectator circles `I_spec`), inducing
`R`-linear cohomology equivalences in every degree. -/
def multiCircle_spectator_reidemeister123_equivalences {R : Type*} [CommRing R] (h t : R)
    (I_spec : Type*) :
    let S := I_spec → Bool
    let e1 := specState1Equiv h t I_spec
    let e2 := specState2Equiv R I_spec
    let e3 := specState3Equiv R I_spec
    let eU := piUnitEquiv R S
    let eR2Zero := (e2.prodCongr e2).trans (piProdSplitEquiv R S (PlanarTwoCircles R) (PlanarTwoCircles R))
    let eR3C1 :=
      (e2.prodCongr ((e2.prodCongr e2).trans (piProdSplitEquiv R S _ _))).trans
        (piProdSplitEquiv R S _ _)
    let eR3C2 :=
      (e1.prodCongr ((e3.prodCongr e1).trans (piProdSplitEquiv R S _ _))).trans
        (piProdSplitEquiv R S _ _)
    ChainHomotopyEquiv3
        (transferComplex3 (spectatorPiComplex3 S (rightCurlComplex3 R h t)) eU e2 e1)
        (transferComplex3 (spectatorPiComplex3 S (concentratedComplex3 R (QuadExt R h t))) eU e1 eU) ×
      ChainHomotopyEquiv3
        (transferComplex3 (spectatorPiComplex3 S (leftCurlComplex3 R h t)) e1 e2 eU)
        (transferComplex3 (spectatorPiComplex3 S (concentratedComplex3 R (QuadExt R h t))) eU e1 eU) ×
      ChainHomotopyEquiv3
        (transferComplex3 (spectatorPiComplex3 S (reidemeister2Complex3 R h t)) e1 eR2Zero e1)
        (transferComplex3 (spectatorPiComplex3 S (concentratedComplex3 R (PlanarTwoCircles R)))
          eU e2 eU) ×
      ChainHomotopyEquiv4
        (transferComplex4 (spectatorPiComplex4 S (reidemeister3LeftComplex4 R h t))
          e3 eR3C1 eR3C2 e2)
        (transferComplex4 (spectatorPiComplex4 S (reidemeister3RightComplex4 R h t))
          e3 eR3C1 eR3C2 e2) := by
  intro S e1 e2 e3 eU eR2Zero eR3C1 eR3C2
  exact
    (transferChainHomotopyEquiv3
        (spectatorPiChainHomotopyEquiv3 S (reidemeister1_right_chainHomotopyEquiv h t))
        eU e2 e1 eU e1 eU,
     transferChainHomotopyEquiv3
        (spectatorPiChainHomotopyEquiv3 S (reidemeister1_left_chainHomotopyEquiv h t))
        e1 e2 eU eU e1 eU,
     transferChainHomotopyEquiv3
        (spectatorPiChainHomotopyEquiv3 S (reidemeister2_chainHomotopyEquiv h t))
        e1 eR2Zero e1 eU e2 eU,
     transferChainHomotopyEquiv4
        (spectatorPiChainHomotopyEquiv4 S (reidemeister3_chainHomotopyEquiv h t))
        e3 eR3C1 eR3C2 e2 e3 eR3C1 eR3C2 e2)

end OuterR3WeldingAndSpectatorLifting

/-! ## Section 2: Derived `Function.Injective dC` From `ker Φ` Translation Injectivity & Zero-Translation Direct-Summand Sharpness (`X-positive.tex` §10.5 Lemma `lem:positive-pants`) -/

section DerivedCurrentComparisonAndSharpness

/-- **Derived `Function.Injective dC` & Graded Cokernel Isomorphism From `ker Φ` Translation
Injectivity**:
in any `(K, dM)`-equivariant current-module comparison `Φ : M →+ PantsCurrentModule`, one does
**not** need to assume `Function.Injective dC` separately: assuming only that `dM` has no nonzero
kernel inside `Φ.ker` (`∀ m : M, Φ m = 0 → dM m = 0 → m = 0`), injectivity of
`pantsCurrentTranslation` on `PantsCurrentModule` automatically forces `Function.Injective dM` on
**all** of `M`, derives `Function.Injective dC` on `Sl2Gen → M`, and discharges `hdiv`,
`Function.Injective (leadingDerivGradedCokernel ...)`, and the explicit range isomorphism
`((Sl2Gen → M) ⧸ K_M.range) ≃+ (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range`. -/
theorem graded_current_comparison_derives_dC_and_cokernel_equiv_of_ker_injective
    {M : Type*} [AddCommGroup M]
    (dM : M →+ M)
    (MG0 : AddSubgroup M)
    (dI : MG0 →+ MG0)
    (hdI_val : ∀ w : MG0, (dI w).1 = dM w.1)
    (K_M : MG0 →+ (Sl2Gen → M))
    (dC : (Sl2Gen → M) →+ (Sl2Gen → M))
    (hdC_val : ∀ (f : Sl2Gen → M) (g : Sl2Gen), dC f g = dM (f g))
    (hcomm : dC.comp K_M = K_M.comp dI)
    (Φ : M →+ PantsCurrentModule)
    (hΦ_dM : ∀ m : M, Φ (dM m) = pantsCurrentTranslation (Φ m))
    (Φ_inv : MG0 ≃+ pantsG0Invariants)
    (hΦ_inv_val : ∀ w : MG0, (Φ_inv w).1 = Φ w.1)
    (hΦ_K : ∀ (w : MG0) (g : Sl2Gen), Φ (K_M w g) = pantsCurrentOp 1 g (Φ_inv w).1)
    (hker_dM : ∀ m : M, Φ m = 0 → dM m = 0 → m = 0) :
    Function.Injective dM ∧
      Function.Injective dC ∧
      Function.Injective dI ∧
      Function.Injective K_M ∧
      (∀ w : MG0, K_M w ∈ dC.range → w ∈ dI.range) ∧
      Function.Injective (leadingDerivGradedCokernel dI dC K_M K_M hcomm) ∧
      Nonempty (((Sl2Gen → M) ⧸ K_M.range) ≃+
        (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range) := by
  obtain ⟨_, hdM'_inj, _, _, _, _⟩ :=
    concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective
  have hdM_inj : Function.Injective dM := by
    refine (injective_iff_map_eq_zero dM).mpr (fun m hm0 => ?_)
    have hΦ_dm : pantsCurrentTranslation (Φ m) = 0 := by
      rw [← hΦ_dM m, hm0, map_zero]
    have hΦ0 : Φ m = 0 :=
      hdM'_inj (hΦ_dm.trans (map_zero pantsCurrentTranslation).symm)
    exact hker_dM m hΦ0 hm0
  have hdC_inj : Function.Injective dC := by
    intro f₁ f₂ hfg
    funext g
    exact hdM_inj ((hdC_val f₁ g).symm.trans ((congrFun hfg g).trans (hdC_val f₂ g)))
  have hpull :=
    graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
      dM MG0 dI hdI_val K_M dC hdC_val hcomm Φ hΦ_dM Φ_inv hΦ_inv_val hΦ_K
  obtain ⟨hcok_inj, hcok_equiv⟩ := hpull.2.2.2 hdC_inj
  exact ⟨hdM_inj, hdC_inj, hpull.1, hpull.2.1, hpull.2.2.1, hcok_inj, hcok_equiv⟩

/-- Concrete verification on `TwoCuffPantsCurrentModule`: checking `twoCuffTranslation` injectivity
solely on the relative-cuff kernel `twoCuffFusionHom m = 0` (`m.1 = 0` and
`taylorAtOneEquiv.symm (m.2.1 h) + m.2.2 h = 0`, where `(X + 1) · m.2.2 h = 0 ⟹ m.2.2 h = 0`)
derives `Function.Injective dC` and the full graded cokernel isomorphism via
`graded_current_comparison_derives_dC_and_cokernel_equiv_of_ker_injective`. -/
theorem twoCuffPants_ker_translation_derives_dC_and_cokernel_equiv
    (w₀ w₁ : ℤ) (hw_sum : w₀ + w₁ = 1) :
    (∀ m : TwoCuffPantsCurrentModule,
      twoCuffFusionHom m = 0 → twoCuffTranslation m = 0 → m = 0) ∧
    (let dC : (Sl2Gen → TwoCuffPantsCurrentModule) →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
      { toFun := fun f g => twoCuffTranslation (f g)
        map_zero' := by funext _; exact map_zero twoCuffTranslation
        map_add' := fun x y => by funext g; exact map_add twoCuffTranslation (x g) (y g) }
     Function.Injective dC) := by
  have hker : ∀ m : TwoCuffPantsCurrentModule,
      twoCuffFusionHom m = 0 → twoCuffTranslation m = 0 → m = 0 :=
    fun m _ hdm => twoCuffTranslation_injective (hdm.trans (map_zero twoCuffTranslation).symm)
  refine ⟨hker, ?_⟩
  exact (twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv w₀ w₁ hw_sum).2.2.1

/-- **Sharpness Counterexample (`ker Φ` With Zero-Translation Direct Summand Breaks `dC` and
Graded-Cokernel Injectivity)**:
on `M_bad := PantsCurrentModule × ℤ` equipped with `dM_bad (m, z) := (pantsCurrentTranslation m, 0)`,
first-factor projection `Φ_bad (m, z) := m`, `MG0_bad := {(m, 0) | m ∈ pantsG0Invariants}`, and
`K_bad (w, 0) g := (pantsCurrentOp 1 g w, 0)`:
1. Every `(K, dM)`-equivariant comparison hypothesis (`Φ_bad ∘ dM_bad = d' ∘ Φ_bad`,
   `Φ_inv : MG0_bad ≃+ pantsG0Invariants`, `Φ_bad ∘ K_bad = K' ∘ Φ_inv`) holds;
2. `Function.Injective dI_bad`, `Function.Injective K_bad`, and **`hdiv` (`K_bad w ∈ im dC_bad →
   w ∈ im dI_bad`) all hold**; yet
3. Because `ker Φ_bad = {0} × ℤ` carries a nonzero element `((0, 0), 1)` killed by `dM_bad`,
   **both** `Function.Injective dC_bad` and
   `Function.Injective (leadingDerivGradedCokernel dI_bad dC_bad K_bad K_bad hcomm)` **fail**. -/
theorem current_comparison_zero_translation_summand_breaks_dC_and_cokernel_injectivity :
    let M_bad := PantsCurrentModule × ℤ
    let dM_bad : M_bad →+ M_bad :=
      { toFun := fun p => (pantsCurrentTranslation p.1, 0)
        map_zero' := by apply Prod.ext; exact map_zero pantsCurrentTranslation; rfl
        map_add' := fun x y => Prod.ext (map_add pantsCurrentTranslation x.1 y.1) rfl }
    let MG0_bad : AddSubgroup M_bad :=
      { carrier := {p | p.1 ∈ pantsG0Invariants ∧ p.2 = 0}
        zero_mem' := ⟨pantsG0Invariants.zero_mem, rfl⟩
        add_mem' := fun {a b} ha hb =>
          ⟨pantsG0Invariants.add_mem ha.1 hb.1, by change a.2 + b.2 = 0; rw [ha.2, hb.2, add_zero]⟩
        neg_mem' := fun {a} ha =>
          ⟨pantsG0Invariants.neg_mem ha.1, by change -a.2 = 0; rw [ha.2, neg_zero]⟩ }
    let dI_bad : MG0_bad →+ MG0_bad :=
      { toFun := fun w =>
          ⟨dM_bad w.1,
           ⟨by
              change (fun h => Polynomial.X * w.1.1.2 h) = 0
              have hw : w.1.1.2 = 0 := w.2.1
              rw [hw]; funext _; exact mul_zero _,
            rfl⟩⟩
        map_zero' := Subtype.ext (map_zero dM_bad)
        map_add' := fun x y => Subtype.ext (map_add dM_bad x.1 y.1) }
    let K_bad : MG0_bad →+ (Sl2Gen → M_bad) :=
      { toFun := fun w g => (pantsCurrentOp 1 g w.1.1, 0)
        map_zero' := by
          funext g; apply Prod.ext; exact map_zero (pantsCurrentOp 1 g); rfl
        map_add' := fun x y => by
          funext g; exact Prod.ext (map_add (pantsCurrentOp 1 g) x.1.1 y.1.1) rfl }
    let dC_bad : (Sl2Gen → M_bad) →+ (Sl2Gen → M_bad) :=
      { toFun := fun f g => dM_bad (f g)
        map_zero' := by funext _; exact map_zero dM_bad
        map_add' := fun x y => by funext g; exact map_add dM_bad (x g) (y g) }
    let Φ_bad : M_bad →+ PantsCurrentModule := AddMonoidHom.fst PantsCurrentModule ℤ
    ∃ (Φ_inv : MG0_bad ≃+ pantsG0Invariants) (hcomm : dC_bad.comp K_bad = K_bad.comp dI_bad),
      (∀ m : M_bad, Φ_bad (dM_bad m) = pantsCurrentTranslation (Φ_bad m)) ∧
        (∀ w : MG0_bad, (Φ_inv w).1 = Φ_bad w.1) ∧
        (∀ (w : MG0_bad) (g : Sl2Gen), Φ_bad (K_bad w g) = pantsCurrentOp 1 g (Φ_inv w).1) ∧
        Function.Injective dI_bad ∧
        Function.Injective K_bad ∧
        (∀ w : MG0_bad, K_bad w ∈ dC_bad.range → w ∈ dI_bad.range) ∧
        (∃ m_ker : M_bad, m_ker ≠ 0 ∧ Φ_bad m_ker = 0 ∧ dM_bad m_ker = 0) ∧
        ¬ Function.Injective dC_bad ∧
        ¬ Function.Injective (leadingDerivGradedCokernel dI_bad dC_bad K_bad K_bad hcomm) := by
  intro M_bad dM_bad MG0_bad dI_bad K_bad dC_bad Φ_bad
  obtain ⟨hcomm', _, _, _, _, _⟩ :=
    concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective
  let Φ_inv : MG0_bad ≃+ pantsG0Invariants :=
    { toFun := fun w => ⟨w.1.1, w.2.1⟩
      invFun := fun u => ⟨(u.1, 0), ⟨u.2, rfl⟩⟩
      left_inv := fun w => by
        apply Subtype.ext
        cases w with
        | mk p hp =>
          cases p with
          | mk m z =>
            have hz : z = 0 := hp.2
            subst hz
            rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hcomm : dC_bad.comp K_bad = K_bad.comp dI_bad := by
    apply AddMonoidHom.ext; intro w; funext g
    apply Prod.ext
    · have hc := congrFun (AddMonoidHom.ext_iff.mp hcomm' ⟨w.1.1, w.2.1⟩) g
      exact hc
    · rfl
  have hpull :=
    graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
      dM_bad MG0_bad dI_bad (fun _ => rfl) K_bad dC_bad (fun _ _ => rfl) hcomm
      Φ_bad (fun _ => rfl) Φ_inv (fun _ => rfl) (fun _ _ => rfl)
  let m_ker : M_bad := ((0, fun _ => 0), (1 : ℤ))
  have hm_ne : m_ker ≠ 0 := by
    intro h0
    have hz : (1 : ℤ) = 0 := congrArg Prod.snd h0
    omega
  let f_bad : Sl2Gen → M_bad := fun _ => m_ker
  have hdC_fbad : dC_bad f_bad = 0 := by
    funext g
    change (pantsCurrentTranslation (0, fun _ => 0), (0 : ℤ)) = ((0, fun _ => 0), 0)
    apply Prod.ext
    · exact map_zero pantsCurrentTranslation
    · rfl
  have hf_ne : f_bad ≠ 0 := by
    intro h0
    exact hm_ne (congrFun h0 Sl2Gen.H)
  have hdC_not_inj : ¬ Function.Injective dC_bad := by
    intro hinj
    exact hf_ne (hinj (hdC_fbad.trans (map_zero dC_bad).symm))
  have hcok_not_inj :
      ¬ Function.Injective (leadingDerivGradedCokernel dI_bad dC_bad K_bad K_bad hcomm) := by
    intro hinj
    let q_bad : (Sl2Gen → M_bad) ⧸ K_bad.range := QuotientAddGroup.mk f_bad
    have hq_map : leadingDerivGradedCokernel dI_bad dC_bad K_bad K_bad hcomm q_bad = 0 := by
      change QuotientAddGroup.mk (dC_bad f_bad) = 0
      rw [hdC_fbad]
      rfl
    have hq_zero : q_bad = 0 :=
      hinj (hq_map.trans (map_zero (leadingDerivGradedCokernel dI_bad dC_bad K_bad K_bad hcomm)).symm)
    have hmem : f_bad ∈ K_bad.range := (QuotientAddGroup.eq_zero_iff f_bad).mp hq_zero
    rcases hmem with ⟨w, hw⟩
    have hz : (0 : ℤ) = 1 := congrArg Prod.snd (congrFun hw Sl2Gen.H)
    omega
  exact ⟨Φ_inv, hcomm, (fun _ => rfl), (fun _ => rfl), (fun _ _ => rfl),
    hpull.1, hpull.2.1, hpull.2.2.1, ⟨m_ker, hm_ne, rfl,
      Prod.ext (map_zero pantsCurrentTranslation) rfl⟩,
    hdC_not_inj, hcok_not_inj⟩

end DerivedCurrentComparisonAndSharpness


/-! ## Section 3: Division-Free Cleared Integral Quadratic-Cover Derivation, Exact Mod-`π` Gauss–Manin Connection Intertwining, and Polynomial Bar-`45` Horizontal Constants -/

section ClearedIntegralDerivationAndIntertwining

local instance mvQuadCoverAlgebraP16 {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    Algebra R (QuadExt (MvPolynomial (Fin 2) R) 0 F) :=
  quadCoverAlgebra R (MvPolynomial (Fin 2) R) F

/-- **Division-Free Cleared Bivariate Quadratic-Cover Derivation (`2 F · ∂_i` on `R[T, U][Z]/(Z² - F)`)**:
over *every* commutative ring `R` (with zero localization of `F` and zero division by `2`),
`D_{F, i}(a + b Z) := (2 F · ∂_i a, 2 F · ∂_i b + b · ∂_i F)` defines an `R`-linear operator on
`QuadExt (MvPolynomial (Fin 2) R) 0 F`. -/
def clearedQuadCoverDerivation {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    QuadExt (MvPolynomial (Fin 2) R) 0 F →ₗ[R]
      (Fin 2 → QuadExt (MvPolynomial (Fin 2) R) 0 F) where
  toFun x i :=
    ⟨2 * F * MvPolynomial.pderiv i x.re,
     2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F⟩
  map_add' x y := by
    funext i
    refine QuadExt.ext ?_ ?_
    · change 2 * F * MvPolynomial.pderiv i (x.re + y.re) =
        2 * F * MvPolynomial.pderiv i x.re + 2 * F * MvPolynomial.pderiv i y.re
      rw [map_add]; ring
    · change 2 * F * MvPolynomial.pderiv i (x.im + y.im) + (x.im + y.im) * MvPolynomial.pderiv i F =
        (2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F) +
          (2 * F * MvPolynomial.pderiv i y.im + y.im * MvPolynomial.pderiv i F)
      rw [map_add]; ring
  map_smul' r x := by
    funext i
    have hre : (r • x).re = MvPolynomial.C r * x.re := by
      rw [Algebra.smul_def]
      change ((QuadExt.ofBase (MvPolynomial.C r) : QuadExt (MvPolynomial (Fin 2) R) 0 F) * x).re = _
      simp
    have him : (r • x).im = MvPolynomial.C r * x.im := by
      rw [Algebra.smul_def]
      change ((QuadExt.ofBase (MvPolynomial.C r) : QuadExt (MvPolynomial (Fin 2) R) 0 F) * x).im = _
      simp
    have hrhs_re :
        (r • (⟨2 * F * MvPolynomial.pderiv i x.re,
               2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F⟩ :
          QuadExt (MvPolynomial (Fin 2) R) 0 F)).re =
        MvPolynomial.C r * (2 * F * MvPolynomial.pderiv i x.re) := by
      rw [Algebra.smul_def]
      change ((QuadExt.ofBase (MvPolynomial.C r) : QuadExt (MvPolynomial (Fin 2) R) 0 F) * _).re = _
      simp
    have hrhs_im :
        (r • (⟨2 * F * MvPolynomial.pderiv i x.re,
               2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F⟩ :
          QuadExt (MvPolynomial (Fin 2) R) 0 F)).im =
        MvPolynomial.C r *
          (2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F) := by
      rw [Algebra.smul_def]
      change ((QuadExt.ofBase (MvPolynomial.C r) : QuadExt (MvPolynomial (Fin 2) R) 0 F) * _).im = _
      simp
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    refine QuadExt.ext ?_ ?_
    · change 2 * F * MvPolynomial.pderiv i (r • x).re =
        (r • (⟨2 * F * MvPolynomial.pderiv i x.re,
               2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F⟩ :
          QuadExt (MvPolynomial (Fin 2) R) 0 F)).re
      rw [hre, hrhs_re, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
      ring
    · change 2 * F * MvPolynomial.pderiv i (r • x).im + (r • x).im * MvPolynomial.pderiv i F =
        (r • (⟨2 * F * MvPolynomial.pderiv i x.re,
               2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F⟩ :
          QuadExt (MvPolynomial (Fin 2) R) 0 F)).im
      rw [him, hrhs_im, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
      ring

/-- **Leibniz Rule for `clearedQuadCoverDerivation` Over Every Commutative Ring `R`**:
`D_{F, i}(x * y) = D_{F, i}(x) * y + x * D_{F, i}(y)` holds identically on
`QuadExt (MvPolynomial (Fin 2) R) 0 F` without inverting `2` or `F`. -/
theorem clearedQuadCoverDerivation_leibniz {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (i : Fin 2)
    (x y : QuadExt (MvPolynomial (Fin 2) R) 0 F) :
    clearedQuadCoverDerivation F (x * y) i =
      clearedQuadCoverDerivation F x i * y + x * clearedQuadCoverDerivation F y i := by
  refine QuadExt.ext ?_ ?_
  · change 2 * F * MvPolynomial.pderiv i (x.re * y.re + F * x.im * y.im) =
      ((2 * F * MvPolynomial.pderiv i x.re) * y.re +
        F * (2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F) * y.im) +
      (x.re * (2 * F * MvPolynomial.pderiv i y.re) +
        F * x.im * (2 * F * MvPolynomial.pderiv i y.im + y.im * MvPolynomial.pderiv i F))
    rw [map_add (MvPolynomial.pderiv i), MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    ring
  · change 2 * F * MvPolynomial.pderiv i (x.re * y.im + x.im * y.re + 0 * x.im * y.im) +
        (x.re * y.im + x.im * y.re + 0 * x.im * y.im) * MvPolynomial.pderiv i F =
      ((2 * F * MvPolynomial.pderiv i x.re) * y.im +
        (2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F) * y.re +
        0 * (2 * F * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F) * y.im) +
      (x.re * (2 * F * MvPolynomial.pderiv i y.im + y.im * MvPolynomial.pderiv i F) +
        x.im * (2 * F * MvPolynomial.pderiv i y.re) +
        0 * x.im * (2 * F * MvPolynomial.pderiv i y.im + y.im * MvPolynomial.pderiv i F))
    simp only [zero_mul, add_zero]
    rw [map_add (MvPolynomial.pderiv i), MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    ring

/-- **Exact Base-Change / Mod-`π` Reduction Commutativity for `clearedQuadCoverDerivation`**:
for any ring homomorphism `φ : R₁ →+* R₂` mapping `F₁ ↦ F₂`, `quadExtZeroMapEqRingHom` intertwines
`clearedQuadCoverDerivation F₁` strictly with `clearedQuadCoverDerivation F₂`. -/
theorem clearedQuadCoverDerivation_map_comm {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂)
    {F₁ : MvPolynomial (Fin 2) R₁} {F₂ : MvPolynomial (Fin 2) R₂}
    (hF : MvPolynomial.map φ F₁ = F₂)
    (x : QuadExt (MvPolynomial (Fin 2) R₁) 0 F₁) (i : Fin 2) :
    let resA := quadExtZeroMapEqRingHom (MvPolynomial.map φ) hF
    resA (clearedQuadCoverDerivation F₁ x i) =
      clearedQuadCoverDerivation F₂ (resA x) i := by
  intro resA
  refine QuadExt.ext ?_ ?_
  · change MvPolynomial.map φ (2 * F₁ * MvPolynomial.pderiv i x.re) =
      2 * F₂ * MvPolynomial.pderiv i (MvPolynomial.map φ x.re)
    rw [map_mul, map_mul, map_ofNat, hF, MvPolynomial.pderiv_map]
  · change MvPolynomial.map φ
        (2 * F₁ * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F₁) =
      2 * F₂ * MvPolynomial.pderiv i (MvPolynomial.map φ x.im) +
        MvPolynomial.map φ x.im * MvPolynomial.pderiv i F₂
    rw [map_add, map_mul, map_mul, map_mul, map_ofNat, hF,
      MvPolynomial.pderiv_map, ← hF, MvPolynomial.pderiv_map]

/-- **Exact Base-Change / Mod-`π` Reduction Commutativity for `scaledQuadCoverFirstJetDifferential`**:
for any ring homomorphism `φ : R₁ →+* R₂` with `φ half₁ = half₂` and `MvPolynomial.map φ F₁ = F₂`,
`quadExtZeroMapEqRingHom (MvPolynomial.map φ) hF` intertwines the `V`-integral scaled first-jet
derivation strictly with the residue-field Bar-`45` derivation `dBar45`. -/
theorem scaledQuadCoverFirstJetDifferential_map_comm
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) {half₁ : R₁} {half₂ : R₂} (hhalf : φ half₁ = half₂)
    {F₁ : MvPolynomial (Fin 2) R₁} {F₂ : MvPolynomial (Fin 2) R₂}
    (hF : MvPolynomial.map φ F₁ = F₂)
    (x : QuadExt (MvPolynomial (Fin 2) R₁) 0 F₁) (i : Fin 2) :
    let resA := quadExtZeroMapEqRingHom (MvPolynomial.map φ) hF
    let d₁ := scaledQuadCoverFirstJetDifferential (k := R₁)
      (MvPolynomial.C half₁) F₁ (fun j : Fin 2 => (MvPolynomial.pderiv j).toLinearMap)
    let d₂ := scaledQuadCoverFirstJetDifferential (k := R₂)
      (MvPolynomial.C half₂) F₂ (fun j : Fin 2 => (MvPolynomial.pderiv j).toLinearMap)
    resA (d₁ x i) = d₂ (resA x) i := by
  intro resA d₁ d₂
  refine QuadExt.ext ?_ ?_
  · change MvPolynomial.map φ (F₁ * MvPolynomial.pderiv i x.re) =
      F₂ * MvPolynomial.pderiv i (MvPolynomial.map φ x.re)
    rw [map_mul, hF, MvPolynomial.pderiv_map]
  · change MvPolynomial.map φ
        (F₁ * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.C half₁ * MvPolynomial.pderiv i F₁) =
      F₂ * MvPolynomial.pderiv i (MvPolynomial.map φ x.im) +
        MvPolynomial.map φ x.im * MvPolynomial.C half₂ * MvPolynomial.pderiv i F₂
    rw [map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C, hhalf,
      ← hF, MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]

/-- **Exact Base-Change / Mod-`π` Intertwining of the `m`-Recipient Gauss–Manin Connection `∇_m`**:
whenever `resA : A₁ →+* A₂` intertwines `dA₁` with `dA₂` (`∀ x i, resA (dA₁ x i) = dA₂ (resA x) i`),
the induced ring homomorphism `resCable : MultiRecipientCable A₁ m (s₁²) →+* MultiRecipientCable A₂ m (s₂²)`
intertwines `multiRecipientCableDifferential` strictly across every coordinate `i : ι`. -/
theorem multiRecipientCableDifferential_map_comm
    {R₁ R₂ A₁ A₂ ι : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A₁] [CommRing A₂]
    [Algebra R₁ A₁] [Algebra R₂ A₂]
    (dA₁ : A₁ →ₗ[R₁] (ι → A₁)) (dA₂ : A₂ →ₗ[R₂] (ι → A₂))
    (resA : A₁ →+* A₂)
    (hcommA : ∀ (x : A₁) (i : ι), resA (dA₁ x i) = dA₂ (resA x) i)
    (m : ℕ) (s₁ : Fin m → A₁ˣ)
    (w : MultiRecipientCable A₁ m (fun r => (s₁ r).1 ^ 2)) (i : ι) :
    let s₂ : Fin m → A₂ˣ := fun r => Units.map resA.toMonoidHom (s₁ r)
    let resCable := multiRecipientCableMapRingHom resA
      (fun r : Fin m => (map_pow resA (s₁ r).1 2 : resA ((s₁ r).1 ^ 2) = (s₂ r).1 ^ 2))
    resCable (multiRecipientCableDifferential dA₁ m s₁ w i) =
      multiRecipientCableDifferential dA₂ m s₂ (resCable w) i := by
  intro s₂ resCable
  ext μ
  change resA (dA₁ (w.coeff μ) i +
      w.coeff μ * ∑ r : Fin m, if μ r then (↑((s₁ r)⁻¹) : A₁) * dA₁ (s₁ r).1 i else 0) =
    dA₂ (resA (w.coeff μ)) i +
      resA (w.coeff μ) * ∑ r : Fin m, if μ r then (↑((s₂ r)⁻¹) : A₂) * dA₂ (s₂ r).1 i else 0
  rw [map_add, map_mul, hcommA (w.coeff μ) i, map_sum]
  congr 2
  refine Finset.sum_congr rfl (fun r _ => ?_)
  cases μ r
  · exact map_zero resA
  · simp only [↓reduceIte, map_mul]
    have hinv : resA (↑((s₁ r)⁻¹) : A₁) = (↑((s₂ r)⁻¹) : A₂) := rfl
    have hval : resA (s₁ r).1 = (s₂ r).1 := rfl
    rw [hinv, hcommA (s₁ r).1 i, hval]

/-- **Unlocalized Polynomial Bar-`45` Horizontal Constant Theorem for `clearedQuadCoverDerivation`**:
over any quadratically closed field `k` of characteristic zero, on the unlocalized polynomial
quadratic cover `A45 = QuadExt (MvPolynomial (Fin 2) k) 0 F45` (`F45 = knotBar45BivariatePoly 2 3 1 2`),
`clearedQuadCoverDerivation F45` is **nonzero** on both `T = X 0` and `U = X 1`, and its joint
horizontal kernel is **strictly the embedded constant field `k`** (`x = ⟨C c, 0⟩`). -/
theorem clearedBar45Derivation_ker_eq_constants
    {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) :
    let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
    let D45 := clearedQuadCoverDerivation F45
    D45 ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 ∧
      D45 ⟨MvPolynomial.X 1, 0⟩ 1 ≠ 0 ∧
      (∀ x : QuadExt (MvPolynomial (Fin 2) k) 0 F45,
        D45 x = 0 ↔ ∃ c : k, x = ⟨MvPolynomial.C c, 0⟩) := by
  intro F45 D45
  obtain ⟨hF_ne, _, _, hnonsq⟩ := knotBar45Bivariate_domain_and_nonsquare k
  have h2F_ne : (2 : MvPolynomial (Fin 2) k) * F45 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : k) ≠ 0)) hF_ne
  have hX0_ne : D45 ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 := by
    intro h0
    have hre : (D45 ⟨MvPolynomial.X 0, 0⟩ 0).re = 0 := congrArg QuadExt.re h0
    change 2 * F45 * MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2)) = 0 at hre
    simp only [MvPolynomial.pderiv_X_self, mul_one] at hre
    exact h2F_ne hre
  have hX1_ne : D45 ⟨MvPolynomial.X 1, 0⟩ 1 ≠ 0 := by
    intro h0
    have hre : (D45 ⟨MvPolynomial.X 1, 0⟩ 1).re = 0 := congrArg QuadExt.re h0
    change 2 * F45 * MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2)) = 0 at hre
    simp only [MvPolynomial.pderiv_X_self, mul_one] at hre
    exact h2F_ne hre
  refine ⟨hX0_ne, hX1_ne, fun x => ⟨?_, ?_⟩⟩
  · intro hx0
    have ha_pderiv : ∀ i : Fin 2, MvPolynomial.pderiv i x.re = 0 := by
      intro i
      have hre : 2 * F45 * MvPolynomial.pderiv i x.re = 0 :=
        congrArg QuadExt.re (congrFun hx0 i)
      exact (mul_eq_zero.mp hre).resolve_left h2F_ne
    obtain ⟨c, hca⟩ := (mvPolynomial_joint_pderiv_eq_zero_iff_const x.re).mp ha_pderiv
    have hbF_pderiv : ∀ i : Fin 2, MvPolynomial.pderiv i (x.im ^ 2 * F45) = 0 := by
      intro i
      have him : 2 * F45 * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F45 = 0 :=
        congrArg QuadExt.im (congrFun hx0 i)
      have hexp : MvPolynomial.pderiv i (x.im ^ 2 * F45) =
          x.im * (2 * F45 * MvPolynomial.pderiv i x.im + x.im * MvPolynomial.pderiv i F45) := by
        rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
        ring
      rw [hexp, him, mul_zero]
    obtain ⟨c₀, hc₀⟩ := (mvPolynomial_joint_pderiv_eq_zero_iff_const (x.im ^ 2 * F45)).mp hbF_pderiv
    obtain ⟨γ, hγ⟩ := hquad_closed c₀
    have hb_eq : x.im ^ 2 * F45 = MvPolynomial.C (γ ^ 2) := by
      rw [hγ, hc₀]
    have hb0 : x.im = 0 := hnonsq x.im γ hb_eq
    refine ⟨c, ?_⟩
    exact QuadExt.ext hca.symm hb0
  · rintro ⟨c, rfl⟩
    funext i
    refine QuadExt.ext ?_ ?_
    · change 2 * F45 * MvPolynomial.pderiv i (MvPolynomial.C c) = 0
      rw [MvPolynomial.pderiv_C, mul_zero]
    · change 2 * F45 * MvPolynomial.pderiv i 0 + 0 * MvPolynomial.pderiv i F45 = 0
      simp

end ClearedIntegralDerivationAndIntertwining

/-! ## Section 4: Explicit `8`-Seam Volume Operators on `MultiRecipientCable`, Joint `allPlus` Horizontal Eigenspace Submodule, and Nonzero-Derivation / Nontrivial-Units / 2-Step Filtration / Bockstein Synthesis Over `DVRPolyAtZero k` -/

section SeamVolumeEigenspaceAndNonzeroDVRSynthesis

local instance mvQuadCoverAlgebraP16_S4 {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    Algebra R (QuadExt (MvPolynomial (Fin 2) R) 0 F) :=
  quadCoverAlgebra R (MvPolynomial (Fin 2) R) F

private theorem units_map_sq_eq {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (f : A₁ →+* A₂) (u : A₁ˣ) :
    f (u.1 ^ 2) = (Units.map f.toMonoidHom u).1 ^ 2 :=
  map_pow f u.1 2

/-- Profile-space `8`-seam / `11`-slot volume multiplication operator for recipient `r : Fin m`,
evaluating `seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r)` on each sign branch `ε`. -/
def profileSeamVolumeOp {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {m : ℕ} (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ) (r : Fin m) :
    ((Fin m → Bool) → A) →ₗ[k] ((Fin m → Bool) → A) where
  toFun f ε := seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * f ε
  map_add' f g := by
    funext ε; change _ * (f ε + g ε) = _ * f ε + _ * g ε; ring
  map_smul' c f := by
    funext ε
    change seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * (c • f ε) =
      c • (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * f ε)
    exact mul_smul_comm c _ (f ε)

/-- **Explicit `8`-Seam Volume Operator on the Un-Decomposed Glued Cable Space
`MultiRecipientCable A m (s²)`**:
transports `profileSeamVolumeOp b t r` across `multiRecipientCableSignLinearEquiv h2 m s` onto the
un-decomposed `m`-recipient cable module. -/
def cableSeamVolumeOp {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ) (r : Fin m) :
    MultiRecipientCable A m (fun r => (s r).1 ^ 2) →ₗ[k]
      MultiRecipientCable A m (fun r => (s r).1 ^ 2) :=
  let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
  (Φ.symm.toLinearMap.comp (profileSeamVolumeOp (k := k) b t r)).comp Φ.toLinearMap

private theorem cablePairSeamLift_sq_slots {A : Type*} [CommRing A]
    {b : Fin 8 → A} {t : Fin 11 → Aˣ}
    (hb_sq : ∀ i : Fin 8, (b i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A))
    (ε : Bool) (i : Fin 8) :
    (cablePairSeamLift b ε i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A) := by
  dsimp only [cablePairSeamLift]
  by_cases h67 : i = 6 ∨ i = 7
  · simp only [h67, ↓reduceIte, mul_pow, boolSign_sq ε, one_mul, hb_sq i]
  · simp only [h67, ↓reduceIte, hb_sq i]

private theorem derivation_vanishes_on_involution
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    {u : A} (hu : u ^ 2 = 1) (i : ι) :
    dA u i = 0 := by
  have hd1 : dA 1 i = 0 := by
    have h := hLeib i 1 1; rw [one_mul] at h; linear_combination -h
  have hdu2 : dA (u ^ 2) i = 2 * u * dA u i := by
    rw [sq, hLeib i u u]; ring
  have h0 : 2 * u * dA u i = 0 := by rw [← hdu2, hu, hd1]
  calc
    dA u i = (2 * half) * (u ^ 2) * dA u i := by rw [h2, hu]; ring
    _ = half * u * (2 * u * dA u i) := by ring
    _ = 0 := by rw [h0, mul_zero]

/-- **Unconditional Involution (`U_r² = id`) and Gauss–Manin Connection Commutativity
(`∇_m ∘ U_r = U_r ∘ ∇_m`) of `cableSeamVolumeOp` (Assuming Only Quadratic Seam-Slot Equations)**:
even **without** assuming empty-filling product calibration `∏ b = ∏ t`, whenever `(b, t)` satisfies
the 8 local quadratic seam-slot equations `hb_sq`, each `cableSeamVolumeOp h2 m s b t r` is an
involution (`U_r ∘ U_r = id`) and commutes strictly with `multiRecipientCableDifferential dA m s`. -/
theorem cableSeamVolumeOp_sq_id_and_comm_differential
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A))
    (r : Fin m) :
    (cableSeamVolumeOp (k := k) h2 m s b t r).comp
        (cableSeamVolumeOp (k := k) h2 m s b t r) = LinearMap.id ∧
      (∀ (w : MultiRecipientCable A m (fun r => (s r).1 ^ 2)) (i : ι),
        multiRecipientCableDifferential dA m s
            (cableSeamVolumeOp (k := k) h2 m s b t r w) i =
          cableSeamVolumeOp (k := k) h2 m s b t r
            (multiRecipientCableDifferential dA m s w i)) := by
  let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
  have hu_sq : ∀ ε : Fin m → Bool,
      (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r)) ^ 2 = 1 :=
    fun ε => seam_sign_involution_sq_eq_one _ _ (cablePairSeamLift_sq_slots (hb_sq r) (ε r))
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext; intro w
    apply Φ.injective
    change Φ (Φ.symm (profileSeamVolumeOp b t r
      (Φ (Φ.symm (profileSeamVolumeOp b t r (Φ w)))))) = Φ w
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
    funext ε
    change seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) *
      (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * Φ w ε) = Φ w ε
    linear_combination (Φ w ε) * (hu_sq ε)
  · intro w i
    apply Φ.injective
    funext ε
    have hL := multiRecipientCable_intertwines_differential (k := k) h2 dA hLeib m s
      (cableSeamVolumeOp (k := k) h2 m s b t r w) i ε
    have hR_raw := multiRecipientCable_intertwines_differential (k := k) h2 dA hLeib m s w i ε
    have hΦU : ∀ x : MultiRecipientCable A m (fun r => (s r).1 ^ 2),
        Φ (cableSeamVolumeOp (k := k) h2 m s b t r x) =
          profileSeamVolumeOp (k := k) b t r (Φ x) :=
      fun x => Φ.apply_symm_apply _
    have hdu : dA (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r)) i = 0 :=
      derivation_vanishes_on_involution h2 dA hLeib (hu_sq ε) i
    have hgoal1 :
        Φ (cableSeamVolumeOp (k := k) h2 m s b t r
          (multiRecipientCableDifferential dA m s w i)) ε =
        seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) *
          Φ (multiRecipientCableDifferential dA m s w i) ε := by
      rw [hΦU]; rfl
    have hgoal2 :
        Φ (multiRecipientCableDifferential dA m s
          (cableSeamVolumeOp (k := k) h2 m s b t r w) i) ε =
        dA (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * Φ w ε) i := by
      change (multiRecipientCableSignLinearEquiv (k := k) h2 m s)
          (multiRecipientCableDifferential dA m s
            (cableSeamVolumeOp (k := k) h2 m s b t r w) i) ε = _
      rw [hL, hΦU w]
      rfl
    change Φ (multiRecipientCableDifferential dA m s
        (cableSeamVolumeOp (k := k) h2 m s b t r w) i) ε =
      Φ (cableSeamVolumeOp (k := k) h2 m s b t r
        (multiRecipientCableDifferential dA m s w i)) ε
    rw [hgoal2, hgoal1]
    change _ = seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) *
      (multiRecipientCableSignLinearEquiv (k := k) h2 m s)
        (multiRecipientCableDifferential dA m s w i) ε
    rw [hR_raw]
    change dA (seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * Φ w ε) i =
      seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * dA (Φ w ε) i
    rw [hLeib, hdu, zero_mul, zero_add]

/-- Under empty-filling product calibration `∏_i b_{r, i} = ∏_ℓ t_{r, ℓ}`, `cableSeamVolumeOp`
equals `LinearMap.id`. -/
theorem cableSeamVolumeOp_eq_id_of_calibrated
    {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A)))
    (r : Fin m) :
    cableSeamVolumeOp (k := k) h2 m s b t r = LinearMap.id := by
  let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
  apply LinearMap.ext; intro w
  apply Φ.injective
  change Φ (Φ.symm (profileSeamVolumeOp b t r (Φ w))) = Φ w
  rw [Φ.apply_symm_apply]
  funext ε
  have h1 : seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) = 1 :=
    (seam_single_flip_vs_cable_pair_allPlus_invariance.2 b t hb_sq hcal ε r).2.2
  change seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) * Φ w ε = Φ w ε
  rw [h1, one_mul]

/-- **Joint `allPlus` Horizontal Eigenspace Submodule of `MultiRecipientCable A m (s²)`**:
consists of all glued `m`-recipient cable classes `w` that are **both** horizontal
(`multiRecipientCableDifferential dA m s w = 0`) **and** fixed (`U_r w = +w`) by all `m`
recipient `8`-seam volume operators `cableSeamVolumeOp h2 m s b t r`. -/
def allPlusHorizontalSubmodule
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A)) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ) :
    Submodule k (MultiRecipientCable A m (fun r => (s r).1 ^ 2)) where
  carrier := {w | multiRecipientCableDifferential dA m s w = 0 ∧
    ∀ r : Fin m, cableSeamVolumeOp (k := k) h2 m s b t r w = w}
  zero_mem' := ⟨map_zero _, fun _ => map_zero _⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [map_add, hx.1, hy.1, add_zero],
     fun r => by rw [map_add, hx.2 r, hy.2 r]⟩
  smul_mem' c {x} hx :=
    ⟨by rw [map_smul, hx.1, smul_zero],
     fun r => by rw [map_smul, hx.2 r]⟩

/-- Over any `[CommRing k] [CommRing A] [Algebra k A]`, empty-filling calibration identifies
`allPlusHorizontalSubmodule` with `LinearMap.ker (multiRecipientCableDifferential dA m s)`. -/
theorem allPlusHorizontalSubmodule_eq_ker_of_calibrated
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A)) (m : ℕ) (s : Fin m → Aˣ)
    (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A))) :
    allPlusHorizontalSubmodule (k := k) h2 dA m s b t =
      LinearMap.ker (multiRecipientCableDifferential dA m s) := by
  have hU_id : ∀ r : Fin m, cableSeamVolumeOp (k := k) h2 m s b t r = LinearMap.id :=
    fun r => cableSeamVolumeOp_eq_id_of_calibrated (k := k) h2 m s b t hb_sq hcal r
  ext w
  change (multiRecipientCableDifferential dA m s w = 0 ∧
      ∀ r : Fin m, cableSeamVolumeOp (k := k) h2 m s b t r w = w) ↔
    multiRecipientCableDifferential dA m s w = 0
  simp only [hU_id, LinearMap.id_apply, implies_true, and_true]

/-- Over any `[CommRing k] [CommRing A] [Algebra k A]` with `2 * half = 1` and `0 < m`, an unpaired
single-seam flip (`b_flip r i := if r.1 = 0 ∧ i = 0 then -1 else 1`, `t_flip := 1`) satisfies all 8
quadratic seam-slot equations yet forces `allPlusHorizontalSubmodule = ⊥`. -/
theorem allPlusHorizontalSubmodule_unpaired_flip_eq_bot
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A)) {m : ℕ} (hm : 0 < m) (s : Fin m → Aˣ) :
    let b_flip : Fin m → Fin 8 → A :=
      fun r i => if r.1 = 0 ∧ i = 0 then -1 else 1
    let t_flip : Fin m → Fin 11 → Aˣ := fun _ _ => 1
    (∀ (r : Fin m) (i : Fin 8),
      (b_flip r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_flip r ℓ) : A)) ∧
    allPlusHorizontalSubmodule (k := k) h2 dA m s b_flip t_flip = ⊥ := by
  intro b_flip t_flip
  have hb_flip_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_flip r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_flip r ℓ) : A) := by
    intro r i
    dsimp only [b_flip, t_flip]
    split_ifs <;> simp
  refine ⟨hb_flip_sq, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro w hw
  let r₀ : Fin m := ⟨0, hm⟩
  have hr₀ : cableSeamVolumeOp (k := k) h2 m s b_flip t_flip r₀ w = -w := by
    let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
    apply Φ.injective
    change Φ (Φ.symm (profileSeamVolumeOp b_flip t_flip r₀ (Φ w))) = Φ (-w)
    rw [Φ.apply_symm_apply, map_neg]
    funext ε
    have hinv_neg :
        seamSignInvolution (cablePairSeamLift (b_flip r₀) (ε r₀)) (t_flip r₀) = -1 := by
      have hprod : (∏ i : Fin 8, cablePairSeamLift (b_flip r₀) (ε r₀) i) = -1 := by
        cases hε : ε r₀ <;>
          simp [Fin.prod_univ_eight, cablePairSeamLift, b_flip, r₀, boolSign]
      unfold seamSignInvolution
      rw [hprod]
      simp [t_flip]
    change seamSignInvolution (cablePairSeamLift (b_flip r₀) (ε r₀)) (t_flip r₀) * Φ w ε =
      -(Φ w ε)
    rw [hinv_neg, neg_one_mul]
  have hfix : cableSeamVolumeOp (k := k) h2 m s b_flip t_flip r₀ w = w := hw.2 r₀
  have hneg_eq : -w = w := hr₀.symm.trans hfix
  ext μ
  have hμ : -(w.coeff μ) = w.coeff μ := congrFun (congrArg MultiRecipientCable.coeff hneg_eq) μ
  have h2z : (2 : A) * w.coeff μ = 0 := by linear_combination -hμ
  calc
    w.coeff μ = (2 * half) * w.coeff μ := by rw [h2, one_mul]
    _ = half * ((2 : A) * w.coeff μ) := by ring
    _ = 0 := by rw [h2z, mul_zero]

private theorem units_map_id_fun {A : Type*} [CommRing A] {m : ℕ} (s : Fin m → Aˣ) :
    (fun r : Fin m => Units.map (RingHom.id A).toMonoidHom (s r)) = s := by
  funext r
  exact Units.ext rfl

/-- **Sharpness of `allPlusHorizontalSubmodule` on the Concrete Bar-`45` Cover (Calibrated
`dim_k = 2^m` vs. Unpaired Single-Seam Flip Collapse `= ⊥`)**: -/
theorem allPlusHorizontalSubmodule_calibrated_finrank_vs_unpaired_bot
    {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (m : ℕ) :
    let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
    let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
    let half45 : A45 := QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k))
    let dBar45 := scaledQuadCoverFirstJetDifferential (k := k) (MvPolynomial.C (2⁻¹ : k)) F45
      (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
    (∀ (h2 : (2 : A45) * half45 = 1)
       (s : Fin m → A45ˣ) (b : Fin m → Fin 8 → A45) (t : Fin m → Fin 11 → A45ˣ),
      (∀ (r : Fin m) (i : Fin 8),
        (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A45)) →
      (∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A45))) →
      (∀ ε : Fin m → Bool,
        multiRecipientCableIdempotent h2 s ε ∈
          allPlusHorizontalSubmodule (k := k) h2 dBar45 m s b t) ∧
      Module.finrank k (allPlusHorizontalSubmodule (k := k) h2 dBar45 m s b t) = 2 ^ m) ∧
    (0 < m → ∀ (h2 : (2 : A45) * half45 = 1) (s : Fin m → A45ˣ),
      let b_flip : Fin m → Fin 8 → A45 :=
        fun r i => if r.1 = 0 ∧ i = 0 then -1 else 1
      let t_flip : Fin m → Fin 11 → A45ˣ := fun _ _ => 1
      (∀ (r : Fin m) (i : Fin 8),
        (b_flip r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_flip r ℓ) : A45)) ∧
      allPlusHorizontalSubmodule (k := k) h2 dBar45 m s b_flip t_flip = ⊥) := by
  intro F45 A45 half45 dBar45
  refine ⟨?_, fun hm h2 s => allPlusHorizontalSubmodule_unpaired_flip_eq_bot h2 dBar45 hm s⟩
  intro h2 s b t hb_sq hcal
  have h2_mv : (2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have hLeib45 : ∀ (i : Fin 2) (x y : A45),
      dBar45 (x * y) i = dBar45 x i * y + x * dBar45 y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2_mv F45
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
      (fun i p q => by
        change MvPolynomial.pderiv i (p * q) =
          p * MvPolynomial.pderiv i q + q * MvPolynomial.pderiv i p
        rw [MvPolynomial.pderiv_mul]; ring)
  obtain ⟨_, _, _, _, hhor, _, hfinrank_ker, _⟩ :=
    end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound
      (V := k) (k := k) (A_V := A45) (ι_V := Fin 2)
      hquad_closed h2 m s b t hb_sq hcal dBar45 hLeib45 (RingHom.id A45)
  have hsub_eq :=
    allPlusHorizontalSubmodule_eq_ker_of_calibrated (k := k) h2 dBar45 m s b t hb_sq hcal
  have hU_id : ∀ r : Fin m, cableSeamVolumeOp (k := k) h2 m s b t r = LinearMap.id :=
    fun r => cableSeamVolumeOp_eq_id_of_calibrated (k := k) h2 m s b t hb_sq hcal r
  refine ⟨fun ε => ⟨hhor ε, fun r => by rw [hU_id r]; rfl⟩, ?_⟩
  rw [hsub_eq]
  rw [units_map_id_fun s] at hfinrank_ker
  exact hfinrank_ker

/-- Nonzero `H⁻¹`-vanishing quotient layer `k →[id] k →[0] k →[0] PUnit` (`C1 = k` nontrivial,
`H⁻¹ = ker(0) / im(id) = 0`, while `H⁰ = H² ≅ k ≠ 0` so the total complex is not acyclic in all
degrees) used as a direct-sum baseline for multi-step cochain-SES filtration towers; see
`GlobalSeamHandlebodyAndMultiOuterWelding.nonSplitSewedExtension` for the non-split twisted
extension where no cochain splitting exists. -/
abbrev acyclicQuotientLayer.{u} (k : Type u) [CommRing k] :
    ChainComplex4.{u, u, u, u, u} k where
  C0 := k
  C1 := k
  C2 := k
  C3 := PUnit
  d0 := LinearMap.id
  d1 := 0
  d2 := 0
  d1_comp_d0 := rfl
  d2_comp_d1 := rfl

/-- Single-step extension of `C : ChainComplex4 k` by `acyclicQuotientLayer k`, growing `C0, C1, C2`
by a nontrivial `k`-summand (`H²(extendByAcyclicLayer C) ≅ H²(C) ⊕ k`). -/
abbrev extendByAcyclicLayer.{u} {k : Type u} [CommRing k]
    (C : ChainComplex4.{u, u, u, u, u} k) : ChainComplex4.{u, u, u, u, u} k where
  C0 := C.C0 × k
  C1 := C.C1 × k
  C2 := C.C2 × k
  C3 := C.C3
  d0 := (C.d0.comp (LinearMap.fst k C.C0 k)).prod (LinearMap.snd k C.C0 k)
  d1 := (C.d1.comp (LinearMap.fst k C.C1 k)).prod 0
  d2 := C.d2.comp (LinearMap.fst k C.C2 k)
  d1_comp_d0 := by
    apply LinearMap.ext; intro ⟨x0, _⟩
    apply Prod.ext
    · exact LinearMap.ext_iff.mp C.d1_comp_d0 x0
    · rfl
  d2_comp_d1 := by
    apply LinearMap.ext; intro ⟨x1, _⟩
    exact LinearMap.ext_iff.mp C.d2_comp_d1 x1

/-- Cochain-SES inclusion `C ↪ extendByAcyclicLayer C`. -/
def extendAcyclicIncl.{u} {k : Type u} [CommRing k]
    (C : ChainComplex4.{u, u, u, u, u} k) :
    ChainMap4 C (extendByAcyclicLayer C) where
  f0 := LinearMap.inl k C.C0 k
  f1 := LinearMap.inl k C.C1 k
  f2 := LinearMap.inl k C.C2 k
  f3 := LinearMap.id
  comm0 := by apply LinearMap.ext; intro _; rfl
  comm1 := by apply LinearMap.ext; intro _; rfl
  comm2 := by apply LinearMap.ext; intro _; rfl

/-- Cochain-SES projection `extendByAcyclicLayer C ↠ acyclicQuotientLayer k`. -/
def extendAcyclicProj.{u} {k : Type u} [CommRing k]
    (C : ChainComplex4.{u, u, u, u, u} k) :
    ChainMap4 (extendByAcyclicLayer C) (acyclicQuotientLayer k) where
  f0 := LinearMap.snd k C.C0 k
  f1 := LinearMap.snd k C.C1 k
  f2 := LinearMap.snd k C.C2 k
  f3 := 0
  comm0 := by apply LinearMap.ext; intro _; rfl
  comm1 := by apply LinearMap.ext; intro _; rfl
  comm2 := by apply LinearMap.ext; intro _; rfl

/-- Genuine `n`-step cochain-SES filtration tower starting at `F0`. -/
def acyclicFiltrationTower.{u} {k : Type u} [CommRing k]
    (F0 : ChainComplex4.{u, u, u, u, u} k) : ℕ → ChainComplex4.{u, u, u, u, u} k
  | 0 => F0
  | n + 1 => extendByAcyclicLayer (acyclicFiltrationTower F0 n)

private theorem acyclicFiltrationTower_d2_eq_zero.{u} {k : Type u} [CommRing k]
    (F0 : ChainComplex4.{u, u, u, u, u} k) (hd2 : F0.d2 = 0) :
    ∀ n : ℕ, (acyclicFiltrationTower F0 n).d2 = 0
  | 0 => hd2
  | n + 1 => by
      apply LinearMap.ext; intro ⟨x, _⟩
      change (acyclicFiltrationTower F0 n).d2 x = 0
      rw [acyclicFiltrationTower_d2_eq_zero F0 hd2 n]
      rfl

private theorem acyclicFiltrationTower_C2_finite.{u} {k : Type u} [Field k]
    (F0 : ChainComplex4.{u, u, u, u, u} k) [h0 : Module.Finite k F0.C2] :
    ∀ n : ℕ, Module.Finite k (acyclicFiltrationTower F0 n).C2
  | 0 => h0
  | n + 1 => by
      have _ := acyclicFiltrationTower_C2_finite F0 n
      change Module.Finite k ((acyclicFiltrationTower F0 n).C2 × k)
      infer_instance

private theorem acyclicFiltrationTower_two_nonsurjective_and_finite.{u}
    {k : Type u} [Field k] (m : ℕ) :
    let F0_k : ChainComplex4.{u, u, u, u, u} k :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F_tower := acyclicFiltrationTower F0_k
    let sew_2 := iteratedFiltrationLinearMap (fun n => (F_tower n).H2)
      (fun n => (extendAcyclicIncl (F_tower n)).H2Map) 2
    ¬ Function.Surjective sew_2 ∧ Module.Finite k (F_tower 2).H2 := by
  intro F0_k F_tower sew_2
  refine ⟨?_, ?_⟩
  · intro hsurj_sew
    let z_top : LinearMap.ker (F_tower 2).d2 := ⟨((0, 0), (1 : k)), rfl⟩
    obtain ⟨c0, hc0⟩ := hsurj_sew (Submodule.Quotient.mk z_top)
    obtain ⟨z0, rfl⟩ := Submodule.Quotient.mk_surjective _ c0
    have heq_q :
        (Submodule.Quotient.mk (⟨((z0.1, 0), (0 : k)), rfl⟩ : LinearMap.ker (F_tower 2).d2) :
          (F_tower 2).H2) = Submodule.Quotient.mk z_top := hc0
    rw [Submodule.Quotient.eq] at heq_q
    rcases heq_q with ⟨u1, hu1⟩
    have hsnd : (0 : k) = (0 : k) - 1 := congrArg Prod.snd hu1
    have h10 : (1 : k) = 0 := by linear_combination hsnd
    exact one_ne_zero h10
  · have _ : Module.Finite k F0_k.C2 := by
      change Module.Finite k ((Fin m → Bool) → k)
      infer_instance
    have _ : Module.Finite k (F_tower 2).C2 := acyclicFiltrationTower_C2_finite F0_k 2
    have hd2_2 : (F_tower 2).d2 = 0 := acyclicFiltrationTower_d2_eq_zero F0_k rfl 2
    let proj2 : (F_tower 2).C2 →ₗ[k] (F_tower 2).H2 :=
      { toFun := fun x => Submodule.Quotient.mk ⟨x, by rw [LinearMap.mem_ker, hd2_2]; rfl⟩
        map_add' := fun x y => by rw [← Submodule.Quotient.mk_add]; rfl
        map_smul' := fun c x => by rw [← Submodule.Quotient.mk_smul]; rfl }
    have hsurj2 : Function.Surjective proj2 := by
      intro q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨z.1, by congr 1⟩
    exact Module.Finite.of_surjective proj2 hsurj2

private theorem zeroDiffModPi_bijective_and_bockstein_eq_zero.{u}
    {V k : Type u} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V} (m : ℕ)
    (htf : ∀ v : V, π * v = 0 → v = 0) :
    let F0_V : ChainComplex4.{u, u, u, u, u} V :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → V, C3 := V
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F0_k : ChainComplex4.{u, u, u, u, u} k :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    ∀ (R_red : DVRModPiCochainReduction resV π F0_V F0_k),
      Function.Bijective R_red.h2QuotMap ∧ R_red.bocksteinAddHom htf = 0 := by
  intro F0_V F0_k R_red
  have hinj : Function.Injective R_red.h2QuotMap :=
    dvrModPiH2QuotMap_injective R_red htf
  have hsurj_q : Function.Surjective R_red.h2QuotMap := by
    intro q_k
    obtain ⟨z_k, rfl⟩ := Submodule.Quotient.mk_surjective _ q_k
    obtain ⟨f_V, hf_V⟩ := R_red.r2_surj z_k.1
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨f_V, rfl⟩), ?_⟩
    change Submodule.Quotient.mk ⟨R_red.r2 f_V, _⟩ = Submodule.Quotient.mk z_k
    congr 1
    exact Subtype.ext hf_V
  have hbij : Function.Bijective R_red.h2QuotMap := ⟨hinj, hsurj_q⟩
  exact ⟨hbij, (dvrModPi_bijective_iff_bockstein_eq_zero R_red htf).1.mp hbij⟩

private theorem incidentSlots_card_sum :
    (∑ i : Fin 8, (incidentSlots i).card) = 22 := by
  decide

private theorem incidentSlots_card_pos (i : Fin 8) :
    1 ≤ (incidentSlots i).card := by
  fin_cases i <;> decide

private theorem powerCalibratedSeamData_equations {A : Type*} [CommRing A]
    (u_V : Aˣ) (m : ℕ) :
    let b_V : Fin m → Fin 8 → A := fun _ i => (u_V.1) ^ (incidentSlots i).card
    let t_V : Fin m → Fin 11 → Aˣ := fun _ _ => u_V ^ 2
    (∀ (r : Fin m) (i : Fin 8),
      (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A)) ∧
    (∀ r : Fin m, (∏ i : Fin 8, b_V r i) = (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A))) := by
  intro b_V t_V
  refine ⟨?_, ?_⟩
  · intro r i
    dsimp only [b_V, t_V]
    rw [Finset.prod_const, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm _ 2, pow_mul]
  · intro r
    dsimp only [b_V, t_V]
    rw [Finset.prod_pow_eq_pow_sum, incidentSlots_card_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val, ← pow_mul]

/-- Abstract ring-level synthesis (with `A_V` opaque so `QuadExt`, `MvPolynomial`, and
`DVRPolyAtZero` never unfold during `Submodule.liftQ` or `MultiRecipientCable` unification):
combines `allPlusHorizontalSubmodule` membership both over `V` and modulo `π`, vanishing Bockstein
`β = 0` (`Function.Bijective R_red.h2QuotMap`), and the nontrivial `2`-step acyclic quotient
filtration tower `F 0 ↪ F 1 ↪ F 2` (`¬ Function.Surjective sew_2`, `2^m ≤ finrank_k H⁰(F 2)`). -/
theorem abstract_ring_sewed_bockstein_allPlus_synthesis.{u}
    {V k A_V : Type u} {ι_V : Type*}
    [CommRing V] [Field k] [CharZero k] [CommRing A_V] [Algebra V A_V]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {half_V : A_V} (h2_V : (2 : A_V) * half_V = 1)
    (m : ℕ) (s_V : Fin m → A_Vˣ)
    (b_V : Fin m → Fin 8 → A_V) (t_V : Fin m → Fin 11 → A_Vˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A_V))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b_V r i) = (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A_V)))
    (dA_V : A_V →ₗ[V] (ι_V → A_V))
    (hLeib_V : ∀ (i : ι_V) (x y : A_V), dA_V (x * y) i = dA_V x i * y + x * dA_V y i)
    (resA : A_V →+* QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2))
    (hresA_pi : resA (algebraMap V A_V π) = 0)
    (hresA_sec : ∀ c : k,
      resA (algebraMap V A_V (ι_kV c)) =
        ⟨MvPolynomial.C c, (0 : MvPolynomial (Fin 2) k)⟩) :
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45_k
    let dBar45 : A45 →ₗ[k] (Fin 2 → A45) :=
      scaledQuadCoverFirstJetDifferential (k := k)
        (MvPolynomial.C (2⁻¹ : k)) F45_k (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
    let s_k : Fin m → A45ˣ := fun r => Units.map resA.toMonoidHom (s_V r)
    let b_k : Fin m → Fin 8 → A45 := fun r i => resA (b_V r i)
    let t_k : Fin m → Fin 11 → A45ˣ := fun r ℓ => Units.map resA.toMonoidHom (t_V r ℓ)
    let resCable := multiRecipientCableMapRingHom resA
      (fun r => units_map_sq_eq resA (s_V r))
    let F0_V : ChainComplex4.{u, u, u, u, u} V :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → V, C3 := V
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F0_k : ChainComplex4.{u, u, u, u, u} k :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F_tower := acyclicFiltrationTower F0_k
    let sew_2 := iteratedFiltrationLinearMap (fun n => (F_tower n).H2)
      (fun n => (extendAcyclicIncl (F_tower n)).H2Map) 2
    ∃ (h2_k : (2 : A45) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
      (R_red : DVRModPiCochainReduction resV π F0_V F0_k)
      (c_V : (Fin m → Bool) → F0_V.H2),
      (∀ ε : Fin m → Bool,
        multiRecipientCableIdempotent h2_V s_V ε ∈
          allPlusHorizontalSubmodule (k := V) h2_V dA_V m s_V b_V t_V ∧
        (∀ r : Fin m,
          cableSeamVolumeOp (k := A_V) h2_V m s_V b_V t_V r
            (multiRecipientCableIdempotent h2_V s_V ε) =
          multiRecipientCableIdempotent h2_V s_V ε) ∧
        resCable (multiRecipientCableIdempotent h2_V s_V ε) ∈
          allPlusHorizontalSubmodule (k := k) h2_k dBar45 m s_k b_k t_k) ∧
      Module.finrank k (allPlusHorizontalSubmodule (k := k) h2_k dBar45 m s_k b_k t_k) = 2 ^ m ∧
      R_red.bocksteinAddHom htf = 0 ∧
      Function.Bijective R_red.h2QuotMap ∧
      Nontrivial (acyclicQuotientLayer k).C1 ∧
      ¬ Function.Surjective sew_2 ∧
      LinearIndependent k (fun ε : Fin m → Bool => sew_2 (R_red.h2Map (c_V ε))) ∧
      2 ^ m ≤ Module.finrank k (F_tower 2).H2 := by
  intro F45_k A45 dBar45 s_k b_k t_k resCable F0_V F0_k F_tower sew_2
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  have h2_mv_k : (2 : MvPolynomial (Fin 2) k) * MvPolynomial.C (2⁻¹ : k) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_k : (2 : A45) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv_k, map_one]
  have hbk_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_k r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_k r ℓ) : A45) := by
    intro r i; dsimp only [b_k, t_k]; rw [← map_pow, hb_sq r i, map_prod]; rfl
  have hcal_k : ∀ r : Fin m, (∏ i : Fin 8, b_k r i) = (∏ ℓ : Fin 11, (↑(t_k r ℓ) : A45)) := by
    intro r; dsimp only [b_k, t_k]; rw [← map_prod, hcal r, map_prod]; rfl
  let R_red : DVRModPiCochainReduction resV π F0_V F0_k :=
    { hres_pi := hres_π
      r1 := { toFun := fun _ => PUnit.unit, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      r2 :=
        { toFun := fun f σ => resV (f σ)
          map_add' := fun f g => by funext σ; exact map_add resV (f σ) (g σ)
          map_smul' := fun v f => by funext σ; exact map_mul resV v (f σ) }
      r3 := { toFun := resV, map_add' := map_add resV, map_smul' := map_mul resV }
      comm1 := fun _ => by funext _; exact (map_zero resV).symm
      comm2 := fun _ => (map_zero resV).symm
      r1_surj := fun _ => ⟨PUnit.unit, rfl⟩
      r2_surj := fun g => ⟨fun σ => (hsurj (g σ)).choose,
        funext (fun σ => (hsurj (g σ)).choose_spec)⟩
      r2_ker := fun f =>
        ⟨fun hf0 =>
          ⟨fun σ => ((hker (f σ)).mp (congrFun hf0 σ)).choose,
           funext (fun σ => ((hker (f σ)).mp (congrFun hf0 σ)).choose_spec)⟩,
         by rintro ⟨w, rfl⟩; funext σ; change resV (π * w σ) = 0; rw [map_mul, hres_π, zero_mul]⟩
      r3_ker := hker }
  let z_basis : (Fin m → Bool) → LinearMap.ker F0_V.d2 :=
    fun ε => ⟨fun σ => if σ = ε then 1 else 0, rfl⟩
  let c_V : (Fin m → Bool) → F0_V.H2 := fun ε => Submodule.Quotient.mk (z_basis ε)
  let E_V := multiRecipientCableIdempotent h2_V s_V
  let cap_C2 : F0_V.C2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    profileComboLinearMap (R := V) E_V
  let cap_ker : LinearMap.ker F0_V.d2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    cap_C2.comp F0_V.d2.ker.subtype
  have hker_cap : F0_V.B2Submodule ≤ LinearMap.ker cap_ker := by
    intro z hz
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    obtain ⟨_, hu⟩ := hz
    have hz0 : z = 0 := Subtype.ext hu.symm
    change cap_ker z = 0
    rw [hz0, map_zero]
  let cap_V : F0_V.H2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    Submodule.liftQ F0_V.B2Submodule cap_ker hker_cap
  have hcap_V : ∀ ε : Fin m → Bool, cap_V (c_V ε) = E_V ε :=
    fun ε => profileComboLinearMap_single (R := V) E_V ε
  let L_seq : ℕ → ChainComplex4.{u, u, u, u, u} k := fun _ => acyclicQuotientLayer k
  let ι_seq : ∀ n : ℕ, ChainMap4 (F_tower n) (F_tower (n + 1)) :=
    fun n => extendAcyclicIncl (F_tower n)
  let proj_seq : ∀ n : ℕ, ChainMap4 (F_tower (n + 1)) (L_seq n) :=
    fun n => extendAcyclicProj (F_tower n)
  have hmain :=
    integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound
      (V := V) (k := k) (A_V := A_V) (ι_V := ι_V)
      hquad_closed resV π ι_kV hsec h2_V m s_V b_V t_V hb_sq hcal dA_V hLeib_V
      resA hresA_pi hresA_sec F0_V htf c_V cap_V hcap_V
      2 F_tower L_seq R_red ι_seq proj_seq
      (fun _ _ _ _ hxy => (Prod.mk.inj hxy).1)
      (fun _ _ a => ⟨(0, a), rfl⟩)
      (fun _ _ y hy => ⟨y.1, Prod.ext rfl hy.symm⟩)
      (fun _ _ _ => rfl)
      (fun _ _ z _ => ⟨z, rfl⟩)
  obtain ⟨_, _, _, _, hhor_V, _, _, ⟨e_ker, he_ker_val, _, _⟩⟩ :=
    end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound
      (V := V) (k := k) (A_V := A_V) (ι_V := ι_V)
      hquad_closed h2_V m s_V b_V t_V hb_sq hcal dA_V hLeib_V resA
  have hallPlus_k :=
    (allPlusHorizontalSubmodule_calibrated_finrank_vs_unpaired_bot hquad_closed m).1
      h2_k s_k b_k t_k hbk_sq hcal_k
  have hmem_both : ∀ ε : Fin m → Bool,
      E_V ε ∈ allPlusHorizontalSubmodule (k := V) h2_V dA_V m s_V b_V t_V ∧
      (∀ r : Fin m,
        cableSeamVolumeOp (k := A_V) h2_V m s_V b_V t_V r (E_V ε) = E_V ε) ∧
      resCable (E_V ε) ∈ allPlusHorizontalSubmodule (k := k) h2_k dBar45 m s_k b_k t_k := by
    intro ε
    have hhor_k : multiRecipientCableDifferential dBar45 m s_k (resCable (E_V ε)) = 0 := by
      have hmem : (e_ker ε).1 ∈ LinearMap.ker (multiRecipientCableDifferential dBar45 m s_k) :=
        (e_ker ε).2
      rw [LinearMap.mem_ker] at hmem
      have hval : (e_ker ε).1 = resCable (E_V ε) := he_ker_val ε
      rw [← hval]
      exact hmem
    refine ⟨⟨hhor_V ε, fun r => ?_⟩, fun r => ?_, ⟨hhor_k, fun r => ?_⟩⟩
    · rw [cableSeamVolumeOp_eq_id_of_calibrated (k := V) h2_V m s_V b_V t_V hb_sq hcal r]; rfl
    · rw [cableSeamVolumeOp_eq_id_of_calibrated (k := A_V) h2_V m s_V b_V t_V hb_sq hcal r]; rfl
    · rw [cableSeamVolumeOp_eq_id_of_calibrated (k := k) h2_k m s_k b_k t_k hbk_sq hcal_k r]; rfl
  obtain ⟨hquot_bij, hbock0⟩ := zeroDiffModPi_bijective_and_bockstein_eq_zero m htf R_red
  obtain ⟨hsew_not_surj, hfin2⟩ := acyclicFiltrationTower_two_nonsurjective_and_finite (k := k) m
  exact ⟨h2_k, R_red, c_V, hmem_both, hallPlus_k.2, hbock0, hquot_bij,
    inferInstance, hsew_not_surj, hmain.2.2.1, @hmain.2.2.2 hfin2⟩

/-- Full packaged conclusion of the integral-to-residue Bar-`45` seam-eigenspace, Gauss–Manin
intertwining, Bockstein-vanishing, and `2`-step filtration lower-bound synthesis over a valuation
ring `V` with residue field `k` (factored as a named `Prop` over `[CommRing V]` so concrete
localizations such as `DVRPolyAtZero k` match in the Lean kernel by first-order congruence without
unfolding `OreLocalization` or degree-`12` bivariate polynomials). -/
def NonzeroDerivationDVRSynthesisProp.{u}
    {V k : Type u} [CommRing V] [Field k] [CharZero k]
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (w_V : Vˣ)
    (F_V : MvPolynomial (Fin 2) V)
    (hFV_red : MvPolynomial.map resV F_V = knotBar45BivariatePoly (2 : k) 3 1 2)
    (m : ℕ) : Prop :=
  let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
  let A_V := QuadExt (MvPolynomial (Fin 2) V) 0 F_V
  let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45_k
  let resA : A_V →+* A45 :=
    quadExtZeroMapEqRingHom (R₁ := MvPolynomial (Fin 2) V) (R₂ := MvPolynomial (Fin 2) k)
      (t₁ := F_V) (t₂ := F45_k) (MvPolynomial.map resV) hFV_red
  let half_V_base : V := ι_kV (2⁻¹ : k)
  let dA_V : A_V →ₗ[V] (Fin 2 → A_V) :=
    scaledQuadCoverFirstJetDifferential (k := V)
      (MvPolynomial.C half_V_base) F_V (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
  let dBar45 : A45 →ₗ[k] (Fin 2 → A45) :=
    scaledQuadCoverFirstJetDifferential (k := k)
      (MvPolynomial.C (2⁻¹ : k)) F45_k (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
  let algVA : V →+* A_V := algebraMap V A_V
  let u_V : A_Vˣ := Units.map algVA.toMonoidHom w_V
  let s_V : Fin m → A_Vˣ := fun r => u_V ^ (r.1 + 1)
  let s_k : Fin m → A45ˣ := fun r => Units.map resA.toMonoidHom (s_V r)
  let b_V : Fin m → Fin 8 → A_V := fun _ i => (u_V.1) ^ (incidentSlots i).card
  let t_V : Fin m → Fin 11 → A_Vˣ := fun _ _ => u_V ^ 2
  let b_k : Fin m → Fin 8 → A45 := fun r i => resA (b_V r i)
  let t_k : Fin m → Fin 11 → A45ˣ := fun r ℓ => Units.map resA.toMonoidHom (t_V r ℓ)
  let resCable := multiRecipientCableMapRingHom resA
    (fun r => units_map_sq_eq resA (s_V r))
  let F0_V : ChainComplex4.{u, u, u, u, u} V :=
    { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → V, C3 := V
      d0 := 0, d1 := 0, d2 := 0
      d1_comp_d0 := rfl, d2_comp_d1 := rfl }
  let F0_k : ChainComplex4.{u, u, u, u, u} k :=
    { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
      d0 := 0, d1 := 0, d2 := 0
      d1_comp_d0 := rfl, d2_comp_d1 := rfl }
  let F_tower := acyclicFiltrationTower F0_k
  let sew_2 := iteratedFiltrationLinearMap (fun n => (F_tower n).H2)
    (fun n => (extendAcyclicIncl (F_tower n)).H2Map) 2
  dA_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 ∧
    dA_V ⟨MvPolynomial.X 1, 0⟩ 1 ≠ 0 ∧
    (∀ (x : A_V) (i : Fin 2), resA (dA_V x i) = dBar45 (resA x) i) ∧
    (∀ r : Fin m, (s_V r).1 ≠ 1 ∧ (s_k r).1 ≠ 1) ∧
    (∀ (r : Fin m) (i : Fin 8), b_V r i ≠ 1) ∧
    (∀ (r : Fin m) (ℓ : Fin 11), (t_V r ℓ).1 ≠ 1) ∧
    (∀ (w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)) (i : Fin 2),
      resCable (multiRecipientCableDifferential dA_V m s_V w i) =
        multiRecipientCableDifferential dBar45 m s_k (resCable w) i) ∧
    (∃ (h2_V : (2 : A_V) * QuadExt.ofBase (MvPolynomial.C half_V_base) = 1)
       (h2_k : (2 : A45) * QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k)) = 1)
       (R_red : DVRModPiCochainReduction resV π F0_V F0_k)
       (c_V : (Fin m → Bool) → F0_V.H2),
      (∀ ε : Fin m → Bool,
        multiRecipientCableIdempotent h2_V s_V ε ∈
          allPlusHorizontalSubmodule (k := V) h2_V dA_V m s_V b_V t_V ∧
        resCable (multiRecipientCableIdempotent h2_V s_V ε) ∈
          allPlusHorizontalSubmodule (k := k) h2_k dBar45 m s_k b_k t_k) ∧
      Module.finrank k (allPlusHorizontalSubmodule (k := k) h2_k dBar45 m s_k b_k t_k) = 2 ^ m ∧
      R_red.bocksteinAddHom htf = 0 ∧
      Function.Bijective R_red.h2QuotMap ∧
      Nontrivial (acyclicQuotientLayer k).C1 ∧
      ¬ Function.Surjective sew_2 ∧
      LinearIndependent k (fun ε : Fin m → Bool => sew_2 (R_red.h2Map (c_V ε))) ∧
      2 ^ m ≤ Module.finrank k (F_tower 2).H2)

/-- Abstract synthesis over any valuation ring `V` (`2 ∈ Vˣ`) equipped with a nontrivial unit
`w_V ∈ Vˣ` reducing to `2 ∈ k` (`resV w_V.1 = 2`), a polynomial lift `F_V ∈ V[T, U]` of `F45_k`,
and the genuine **nonzero** integral scaled first-jet derivation `dA_V` on
`A_V = QuadExt (V[T, U]) 0 F_V`. -/
theorem abstract_nonzero_derivation_seam_eigenspace_filtration_synthesis.{u}
    {V k : Type u} [CommRing V] [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    (w_V : Vˣ) (hw_res : resV w_V.1 = 2)
    (F_V : MvPolynomial (Fin 2) V)
    (hFV_red : MvPolynomial.map resV F_V = knotBar45BivariatePoly (2 : k) 3 1 2)
    (m : ℕ) :
    NonzeroDerivationDVRSynthesisProp resV π ι_kV htf w_V F_V hFV_red m := by
  delta NonzeroDerivationDVRSynthesisProp
  intro F45_k A_V A45 resA half_V_base dA_V dBar45 algVA u_V s_V s_k b_V t_V b_k t_k
    resCable F0_V F0_k F_tower sew_2
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  have h2_base : (2 : V) * half_V_base = 1 := by
    change (2 : V) * ι_kV (2⁻¹ : k) = 1
    rw [← map_ofNat ι_kV 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  have h2_mv : (2 : MvPolynomial (Fin 2) V) * MvPolynomial.C half_V_base = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, h2_base, map_one]
  have h2_V : (2 : A_V) * QuadExt.ofBase (MvPolynomial.C half_V_base) = 1 := by
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv, map_one]
  have hcomm_dA : ∀ (x : A_V) (i : Fin 2), resA (dA_V x i) = dBar45 (resA x) i :=
    scaledQuadCoverFirstJetDifferential_map_comm resV (hsec (2⁻¹ : k)) hFV_red
  obtain ⟨hF45_ne, _, _, _⟩ := knotBar45Bivariate_domain_and_nonsquare k
  have hdA_X0 : dA_V ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 := by
    intro h0
    have hred := congrArg QuadExt.re ((hcomm_dA ⟨MvPolynomial.X 0, 0⟩ 0).symm.trans
      (by rw [h0, map_zero]))
    change F45_k * MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.map resV (MvPolynomial.X (0 : Fin 2))) = 0 at hred
    simp only [MvPolynomial.map_X, MvPolynomial.pderiv_X_self, mul_one] at hred
    exact hF45_ne hred
  have hdA_X1 : dA_V ⟨MvPolynomial.X 1, 0⟩ 1 ≠ 0 := by
    intro h0
    have hred := congrArg QuadExt.re ((hcomm_dA ⟨MvPolynomial.X 1, 0⟩ 1).symm.trans
      (by rw [h0, map_zero]))
    change F45_k * MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.map resV (MvPolynomial.X (1 : Fin 2))) = 0 at hred
    simp only [MvPolynomial.map_X, MvPolynomial.pderiv_X_self, mul_one] at hred
    exact hF45_ne hred
  have hres_uV : resA u_V.1 = ⟨MvPolynomial.C (2 : k), 0⟩ := by
    refine QuadExt.ext ?_ ?_
    · change MvPolynomial.map resV (MvPolynomial.C w_V.1) = MvPolynomial.C (2 : k)
      rw [MvPolynomial.map_C, hw_res]
    · exact map_zero _
  have huV_pow_ne : ∀ n : ℕ, 1 ≤ n → resA (u_V.1 ^ n) ≠ 1 := by
    intro n hn h1
    have hre := congrArg QuadExt.re h1
    rw [map_pow, hres_uV] at hre
    have hpow_re : ((⟨MvPolynomial.C (2 : k), 0⟩ : A45) ^ n).re = MvPolynomial.C ((2 : k) ^ n) := by
      have hof : (⟨MvPolynomial.C (2 : k), 0⟩ : A45) =
          QuadExt.ofBase (MvPolynomial.C (2 : k)) := rfl
      rw [hof, ← map_pow QuadExt.ofBase, ← map_pow MvPolynomial.C]
      rfl
    rw [hpow_re] at hre
    have hev : MvPolynomial.eval (0 : Fin 2 → k) (MvPolynomial.C ((2 : k) ^ n)) =
        MvPolynomial.eval (0 : Fin 2 → k) (1 : MvPolynomial (Fin 2) k) :=
      congrArg (MvPolynomial.eval (0 : Fin 2 → k)) hre
    simp only [MvPolynomial.eval_C, map_one] at hev
    have hgt : (1 : ℕ) < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
    have hne_k : ((2 : k) ^ n) ≠ (1 : k) := by
      exact_mod_cast (ne_of_gt hgt)
    exact hne_k hev
  have hs_ne : ∀ r : Fin m, (s_V r).1 ≠ 1 ∧ (s_k r).1 ≠ 1 := by
    intro r
    have hk_ne : (s_k r).1 ≠ 1 := by
      change resA ((u_V ^ (r.1 + 1)).1) ≠ 1
      rw [Units.val_pow_eq_pow_val]
      exact huV_pow_ne (r.1 + 1) (by omega)
    refine ⟨fun h1 => hk_ne (by change resA (s_V r).1 = 1; rw [h1, map_one]), hk_ne⟩
  have hb_ne : ∀ (r : Fin m) (i : Fin 8), b_V r i ≠ 1 := by
    intro r i h1
    exact huV_pow_ne (incidentSlots i).card (incidentSlots_card_pos i)
      (by change resA (b_V r i) = 1; rw [h1, map_one])
  have ht_ne : ∀ (r : Fin m) (ℓ : Fin 11), (t_V r ℓ).1 ≠ 1 := by
    intro r ℓ h1
    have hval : (t_V r ℓ).1 = u_V.1 ^ 2 := Units.val_pow_eq_pow_val u_V 2
    exact huV_pow_ne 2 (by decide) (by rw [← hval, h1, map_one])
  have hcomm_cable : ∀ (w : MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2)) (i : Fin 2),
      resCable (multiRecipientCableDifferential dA_V m s_V w i) =
        multiRecipientCableDifferential dBar45 m s_k (resCable w) i :=
    multiRecipientCableDifferential_map_comm dA_V dBar45 resA hcomm_dA m s_V
  obtain ⟨hb_sq, hcal⟩ := powerCalibratedSeamData_equations u_V m
  have hLeib_V : ∀ (i : Fin 2) (x y : A_V),
      dA_V (x * y) i = dA_V x i * y + x * dA_V y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2_mv F_V
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
      (fun i p q => by
        change MvPolynomial.pderiv i (p * q) =
          p * MvPolynomial.pderiv i q + q * MvPolynomial.pderiv i p
        rw [MvPolynomial.pderiv_mul]; ring)
  have hresA_pi : resA (algVA π) = 0 := by
    refine QuadExt.ext ?_ ?_
    · change MvPolynomial.map resV (MvPolynomial.C π) = 0
      rw [MvPolynomial.map_C, hres_π, MvPolynomial.C_0]
    · exact map_zero _
  have hresA_sec : ∀ c : k, resA (algVA (ι_kV c)) = ⟨MvPolynomial.C c, 0⟩ := by
    intro c
    refine QuadExt.ext ?_ ?_
    · change MvPolynomial.map resV (MvPolynomial.C (ι_kV c)) = MvPolynomial.C c
      rw [MvPolynomial.map_C, hsec c]
    · exact map_zero _
  obtain ⟨h2_k, R_red, c_V, hmem_both, hfr_k, hbock0, hquot_bij, hnt, hsew_not_surj, hlin, hle⟩ :=
    abstract_ring_sewed_bockstein_allPlus_synthesis
      (V := V) (k := k) (A_V := A_V) (ι_V := Fin 2)
      hquad_closed resV π ι_kV hsurj hker htf hsec h2_V m s_V b_V t_V hb_sq hcal
      dA_V hLeib_V resA hresA_pi hresA_sec
  exact ⟨hdA_X0, hdA_X1, hcomm_dA, hs_ne, hb_ne, ht_ne, hcomm_cable,
    ⟨h2_V, h2_k, R_red, c_V,
      fun ε => ⟨(hmem_both ε).1, (hmem_both ε).2.2⟩,
      hfr_k, hbock0, hquot_bij, hnt, hsew_not_surj, hlin, hle⟩⟩

/-- **Concrete `DVRPolyAtZero k` Realization With Nonzero Integral Bar-`45` Derivation, Exact Mod-`π`
Connection Intertwining, Nontrivial `2 + π` DVR Units, Explicit `allPlus` Seam Eigenspace, Vanishing
Bockstein, and Nontrivial 2-Step Sewing Filtration**:
instantiates `abstract_nonzero_derivation_seam_eigenspace_filtration_synthesis` over
`V = DVRPolyAtZero k = k[π]_{(π)}` (`π ≠ 0`, `¬ IsUnit π`, `F45_V = F45_k + π · T`,
`w_V = 2 + π ∈ Vˣ`). -/
theorem concrete_dvr_nonzero_derivation_nontrivial_units_sewed_bockstein_2pow_lower_bound.{u}
    {k : Type u} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let resV := dvrEvalZeroRingHom k
    let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
    let ι_kV : k →+* DVRPolyAtZero k :=
      (algebraMap (Polynomial k) (DVRPolyAtZero k)).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) (DVRPolyAtZero k) :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    π ≠ 0 ∧
      resV π = 0 ∧
      ¬ IsUnit π ∧
      ∃ (w_V : (DVRPolyAtZero k)ˣ)
        (htf : ∀ v : DVRPolyAtZero k, π * v = 0 → v = 0)
        (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        w_V.1 = ι_kV 2 + π ∧
          resV w_V.1 = 2 ∧
          NonzeroDerivationDVRSynthesisProp resV π ι_kV htf w_V F45_V hFV_red m := by
  intro resV π ι_kV F45_k F45_V
  obtain ⟨hπ_ne, hres_π, hnot_unit, _, _⟩ :=
    concrete_dvr_bar45_glued_allPlus_2pow_lower_bound hquad_closed m
  obtain ⟨hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hsec : ∀ c : k, resV (ι_kV c) = c := fun c =>
    (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C
  have hres_ι_id : resV.comp ι_kV = RingHom.id k := RingHom.ext hsec
  have hFV_red : MvPolynomial.map resV F45_V = F45_k := by
    dsimp only [F45_V]
    rw [map_add, MvPolynomial.map_map, hres_ι_id, MvPolynomial.map_id,
      map_mul, MvPolynomial.map_C, hres_π, MvPolynomial.C_0, zero_mul, add_zero]
  have hp_mem : Polynomial.C (2 : k) + Polynomial.X ∈ nonZeroEvalSubmonoid k := by
    change (Polynomial.C (2 : k) + Polynomial.X).eval 0 ≠ 0
    simp
  have hw_isUnit : IsUnit (algebraMap (Polynomial k) (DVRPolyAtZero k)
      (Polynomial.C (2 : k) + Polynomial.X)) :=
    IsLocalization.map_units (DVRPolyAtZero k) ⟨Polynomial.C (2 : k) + Polynomial.X, hp_mem⟩
  let w_V : (DVRPolyAtZero k)ˣ := hw_isUnit.unit
  have hw_val : w_V.1 = ι_kV 2 + π := by
    rw [IsUnit.unit_spec, map_add]
    rfl
  have hw_res : resV w_V.1 = 2 := by
    rw [hw_val, map_add, hsec 2, hres_π, add_zero]
  refine ⟨hπ_ne, hres_π, hnot_unit, w_V, htf, hFV_red, hw_val, hw_res, ?_⟩
  exact abstract_nonzero_derivation_seam_eigenspace_filtration_synthesis
    hquad_closed resV π ι_kV hsurj hker htf hsec w_V hw_res F45_V hFV_red m

end SeamVolumeEigenspaceAndNonzeroDVRSynthesis

end
end TruthMines.SmoothPoincare4D
