/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import TruthMines.Core.AlgebraicTopology.Hurewicz.HurewiczHom
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.SphereSimplyConnected

/-!
# Hurewicz's First Theorem and Applications

This module proves Hurewicz's First Theorem (Hurewicz 1935; Hatcher, *Algebraic Topology*,
§2A, Theorem 2A.1): for any path-connected topological space `X` with basepoint `x₀ : X`, the
abelianized Hurewicz homomorphism induces a natural isomorphism

`Additive (Abelianization (FundamentalGroup X x₀)) ≃+ H₁(X; ℤ)`

where `H₁(X; ℤ) := ((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)).obj X`.

## Main results

* `hurewiczAbHom_bijective`: bijectivity of the abelianized Hurewicz homomorphism for any
  path-connected space `X`.
* `hurewiczAddEquiv`, `hurewiczIso`: explicit `AddEquiv` and `AddCommGrpCat` `Iso` directly
  between `AddCommGrpCat.of (Additive (Abelianization (FundamentalGroup X x₀)))` and Mathlib's
  `((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)).obj X`.
* `hurewiczIso_natural`: naturality of `hurewiczIso` with respect to pointed continuous maps.
* `hurewiczHom_surjective`, `hurewiczHom_ker`: surjectivity of `hurewiczHom` and exact kernel
  `ker(hurewiczHom) = commutator (FundamentalGroup X x₀)`.
* `subsingleton_singularHomology₁_of_simplyConnectedSpace`,
  `isZero_singularHomology₁_of_simplyConnectedSpace`: vanishing of `H₁(X; ℤ)` for simply
  connected spaces.
* `isZero_singularHomology₁_sphere`, `isZero_singularHomology₁_unitSphere_euclidean`:
  `H₁(Sⁿ; ℤ) = 0` for `n ≥ 2` (reusing `SeifertVanKampen.SphereSimplyConnected`).
* `singularHomology₁AddCircleIso`, `singularHomology₁CircleIso`: `H₁(S¹; ℤ) ≅ ℤ` for both
  `AddCircle p` (`0 < p`) and `Circle` (reusing `AddCircle.windingNumberIso`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicTopology.Hurewicz

open CategoryTheory Limits _root_.AlgebraicTopology Convexity
open scoped Simplicial unitInterval

section SpanningTreeInverse

/-- Chosen spanning tree of paths from `x₀` to every point `x : X`, normalized so that
`spanningPath X x₀ x₀ = Path.refl x₀`. -/
private def spanningPath (X : TopCat.{0}) [PathConnectedSpace X] (x₀ x : X) : Path x₀ x := by
  classical
  exact if h : x = x₀ then (Path.refl x₀).cast rfl h else PathConnectedSpace.somePath x₀ x

private lemma spanningPath_self (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    spanningPath X x₀ x₀ = Path.refl x₀ := by
  classical
  simp [spanningPath]

/-- Loop at `x₀` associated to a singular `1`-simplex `s` via the spanning tree `spanningPath`:
`p(s(0)) * s * p(s(1))⁻¹`. -/
private def loopOfSimplex (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (s : SingularSimplex X 1) : Path x₀ x₀ :=
  ((spanningPath X x₀ (simplex1Source s)).trans (simplex1ToPath s)).trans
    (spanningPath X x₀ (simplex1Target s)).symm

/-- Chain-level homomorphism `Ψ : C₁(X) →+ Additive (Abelianization (FundamentalGroup X x₀))`
mapping each singular `1`-simplex `s` to the abelianized class of `loopOfSimplex X x₀ s`. -/
private def chainToAb (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    SingularChain X 1 →+ Additive (Abelianization (FundamentalGroup X x₀)) :=
  Finsupp.liftAddHom (fun s ↦
    zmultiplesHom (Additive (Abelianization (FundamentalGroup X x₀)))
      (Additive.ofMul (Abelianization.of (.of (.mk (loopOfSimplex X x₀ s))))))

private lemma chainToAb_single_one (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (s : SingularSimplex X 1) :
    chainToAb X x₀ (Finsupp.single s 1) =
      Additive.ofMul (Abelianization.of (.of (.mk (loopOfSimplex X x₀ s)))) := by
  simp [chainToAb]

private def homeomorphISymmMap : C(I, StdSimplex ℝ (Fin 2)) :=
  ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩

/-- Edge `0` (`v₁ → v₂`) of the standard topological `2`-simplex `StdSimplex ℝ (Fin 3)`. -/
private def stdEdge0 :
    Path (StdSimplex.single (R := ℝ) (1 : Fin 3)) (StdSimplex.single (R := ℝ) (2 : Fin 3)) where
  toContinuousMap := (stdSimplexFace (0 : Fin 3)).comp homeomorphISymmMap
  source' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl
  target' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl

/-- Edge `1` (`v₀ → v₂`) of the standard topological `2`-simplex `StdSimplex ℝ (Fin 3)`. -/
private def stdEdge1 :
    Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (StdSimplex.single (R := ℝ) (2 : Fin 3)) where
  toContinuousMap := (stdSimplexFace (1 : Fin 3)).comp homeomorphISymmMap
  source' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl
  target' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl

/-- Edge `2` (`v₀ → v₁`) of the standard topological `2`-simplex `StdSimplex ℝ (Fin 3)`. -/
private def stdEdge2 :
    Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (StdSimplex.single (R := ℝ) (1 : Fin 3)) where
  toContinuousMap := (stdSimplexFace (2 : Fin 3)).comp homeomorphISymmMap
  source' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl
  target' := by
    simp [homeomorphISymmMap, stdSimplexFace_apply, StdSimplex.map_single]
    rfl

/-- Straight-line convex path homotopy `(stdEdge2.trans stdEdge0) ≃ stdEdge1` inside the
standard `2`-simplex `StdSimplex ℝ (Fin 3)`. -/
private lemma stdEdge2_trans_stdEdge0_homotopic :
    (stdEdge2.trans stdEdge0).Homotopic stdEdge1 := by
  refine ⟨{
    toFun := fun p ↦
      Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        ((stdEdge2.trans stdEdge0) p.2) (stdEdge1 p.2)
    continuous_toFun := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun p : I × I ↦
        (Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
          (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
          ((stdEdge2.trans stdEdge0) p.2) (stdEdge1 p.2)).weights i)
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
      fun_prop
    map_zero_left := fun t ↦ by
      rw [← StdSimplex.weights_inj]
      ext i
      simp
    map_one_left := fun t ↦ by
      rw [← StdSimplex.weights_inj]
      ext i
      simp
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · rw [← StdSimplex.weights_inj]
        ext i
        change (Convexity.convexCombPair (R := ℝ) (unitInterval.symm s) s
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            ((stdEdge2.trans stdEdge0) 0) (stdEdge1 0)).weights i =
          ((stdEdge2.trans stdEdge0) 0).weights i
        simp only [StdSimplex.weights_convexCombPair, (stdEdge2.trans stdEdge0).source,
          stdEdge1.source, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
        ring
      · rw [← StdSimplex.weights_inj]
        ext i
        change (Convexity.convexCombPair (R := ℝ) (unitInterval.symm s) s
            (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
            ((stdEdge2.trans stdEdge0) 1) (stdEdge1 1)).weights i =
          ((stdEdge2.trans stdEdge0) 1).weights i
        simp only [StdSimplex.weights_convexCombPair, (stdEdge2.trans stdEdge0).target,
          stdEdge1.target, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
        ring
  }⟩

private lemma simplex1ToPath_δ_zero_eq {X : TopCat.{0}} (τ : SingularSimplex X 2) :
    simplex1ToPath ((TopCat.toSSet.obj X).δ 0 τ) =
      (stdEdge0.map (simplexEquiv X 2 τ).continuous).cast
        (by
          simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]
          rfl)
        (by
          simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]
          rfl) := by
  ext t
  rw [simplex1ToPath_apply, simplex1Equiv_apply]
  exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), X) ↦ f (StdSimplex.homeomorphI.symm t))
    (simplexEquiv_δ 0 τ)

private lemma simplex1ToPath_δ_one_eq {X : TopCat.{0}} (τ : SingularSimplex X 2) :
    simplex1ToPath ((TopCat.toSSet.obj X).δ 1 τ) =
      (stdEdge1.map (simplexEquiv X 2 τ).continuous).cast
        (by
          simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]
          rfl)
        (by
          simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]
          rfl) := by
  ext t
  rw [simplex1ToPath_apply, simplex1Equiv_apply]
  exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), X) ↦ f (StdSimplex.homeomorphI.symm t))
    (simplexEquiv_δ 1 τ)

private lemma simplex1ToPath_δ_two_eq {X : TopCat.{0}} (τ : SingularSimplex X 2) :
    simplex1ToPath ((TopCat.toSSet.obj X).δ 2 τ) =
      (stdEdge2.map (simplexEquiv X 2 τ).continuous).cast
        (by
          simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]
          rfl)
        (by
          simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
            stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]
          rfl) := by
  ext t
  rw [simplex1ToPath_apply, simplex1Equiv_apply]
  exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), X) ↦ f (StdSimplex.homeomorphI.symm t))
    (simplexEquiv_δ 2 τ)

private lemma spanningLoop_eq_of_eq {X : TopCat.{0}} [PathConnectedSpace X] (x₀ : X)
    {a b a' b' : X} (ha : a = a') (hb : b = b')
    (q : Path a b) (q' : Path a' b') (hqq : ∀ u, q u = q' u) :
    ((spanningPath X x₀ a).trans q).trans (spanningPath X x₀ b).symm =
      ((spanningPath X x₀ a').trans q').trans (spanningPath X x₀ b').symm := by
  subst ha; subst hb
  rw [Path.ext (funext hqq)]

private lemma chainToAb_boundary₂_single (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (τ : SingularSimplex X 2) :
    chainToAb X x₀ (boundary₂ X (Finsupp.single τ 1)) = 0 := by
  rw [boundary₂_single_one, map_add, map_sub, chainToAb_single_one, chainToAb_single_one,
    chainToAb_single_one]
  let F := simplexEquiv X 2 τ
  let e0 : Path (F (.single 1)) (F (.single 2)) := stdEdge0.map F.continuous
  let e1 : Path (F (.single 0)) (F (.single 2)) := stdEdge1.map F.continuous
  let e2 : Path (F (.single 0)) (F (.single 1)) := stdEdge2.map F.continuous
  let p0 : Path x₀ (F (.single 0)) := spanningPath X x₀ (F (.single 0))
  let p1 : Path x₀ (F (.single 1)) := spanningPath X x₀ (F (.single 1))
  let p2 : Path x₀ (F (.single 2)) := spanningPath X x₀ (F (.single 2))
  have hloop0 : loopOfSimplex X x₀ ((TopCat.toSSet.obj X).δ 0 τ) =
      (p1.trans e0).trans p2.symm := by
    have hs : simplex1Source ((TopCat.toSSet.obj X).δ 0 τ) = F (.single 1) := by
      simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single, F]
      rfl
    have ht : simplex1Target ((TopCat.toSSet.obj X).δ 0 τ) = F (.single 2) := by
      simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single, F]
      rfl
    exact spanningLoop_eq_of_eq x₀ hs ht _ _ (fun u ↦ by rw [simplex1ToPath_δ_zero_eq τ]; rfl)
  have hloop1 : loopOfSimplex X x₀ ((TopCat.toSSet.obj X).δ 1 τ) =
      (p0.trans e1).trans p2.symm := by
    have hs : simplex1Source ((TopCat.toSSet.obj X).δ 1 τ) = F (.single 0) := by
      simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single, F]
      rfl
    have ht : simplex1Target ((TopCat.toSSet.obj X).δ 1 τ) = F (.single 2) := by
      simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single, F]
      rfl
    exact spanningLoop_eq_of_eq x₀ hs ht _ _ (fun u ↦ by rw [simplex1ToPath_δ_one_eq τ]; rfl)
  have hloop2 : loopOfSimplex X x₀ ((TopCat.toSSet.obj X).δ 2 τ) =
      (p0.trans e2).trans p1.symm := by
    have hs : simplex1Source ((TopCat.toSSet.obj X).δ 2 τ) = F (.single 0) := by
      simp only [simplex1Source, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single, F]
      rfl
    have ht : simplex1Target ((TopCat.toSSet.obj X).δ 2 τ) = F (.single 1) := by
      simp only [simplex1Target, simplex1Equiv_apply, simplexEquiv_δ, ContinuousMap.comp_apply,
        stdSimplexFace_apply, StdSimplex.homeomorphI_symm_one, StdSimplex.map_single, F]
      rfl
    exact spanningLoop_eq_of_eq x₀ hs ht _ _ (fun u ↦ by rw [simplex1ToPath_δ_two_eq τ]; rfl)
  rw [hloop0, hloop1, hloop2]
  have hedge : (e2.trans e0).Homotopic e1 := by
    have hmap := stdEdge2_trans_stdEdge0_homotopic.map F
    have heq : (stdEdge2.trans stdEdge0).map F.continuous = e2.trans e0 :=
      Path.map_trans stdEdge2 stdEdge0 F.continuous
    rwa [heq] at hmap
  let g0 : FundamentalGroup X x₀ := .of (.mk ((p1.trans e0).trans p2.symm))
  let g1 : FundamentalGroup X x₀ := .of (.mk ((p0.trans e1).trans p2.symm))
  let g2 : FundamentalGroup X x₀ := .of (.mk ((p0.trans e2).trans p1.symm))
  have hmul : g0 * g2 = g1 := by
    ext : 1
    change (Path.Homotopic.Quotient.mk ((p0.trans e2).trans p1.symm)).trans
        (Path.Homotopic.Quotient.mk ((p1.trans e0).trans p2.symm)) =
      Path.Homotopic.Quotient.mk ((p0.trans e1).trans p2.symm)
    have hmk : ∀ {a b c : X} (u : Path a b) (v : Path b c),
        Path.Homotopic.Quotient.mk (u.trans v) =
          (Path.Homotopic.Quotient.mk u).trans (Path.Homotopic.Quotient.mk v) := fun _ _ ↦ rfl
    have he : (Path.Homotopic.Quotient.mk e2).trans (Path.Homotopic.Quotient.mk e0) =
        Path.Homotopic.Quotient.mk e1 := Quotient.sound hedge
    have hcancel : (Path.Homotopic.Quotient.mk p1.symm).trans (Path.Homotopic.Quotient.mk p1) =
        Path.Homotopic.Quotient.refl (F (.single 1)) :=
      Quotient.sound (Path.Homotopic.symm_trans p1)
    rw [hmk, hmk, hmk, hmk, hmk]
    calc
      (((Path.Homotopic.Quotient.mk p0).trans (Path.Homotopic.Quotient.mk e2)).trans
          (Path.Homotopic.Quotient.mk p1.symm)).trans
          (((Path.Homotopic.Quotient.mk p1).trans (Path.Homotopic.Quotient.mk e0)).trans
            (Path.Homotopic.Quotient.mk p2.symm))
          = ((Path.Homotopic.Quotient.mk p0).trans (Path.Homotopic.Quotient.mk e2)).trans
              (((Path.Homotopic.Quotient.mk p1.symm).trans (Path.Homotopic.Quotient.mk p1)).trans
                ((Path.Homotopic.Quotient.mk e0).trans (Path.Homotopic.Quotient.mk p2.symm))) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = ((Path.Homotopic.Quotient.mk p0).trans (Path.Homotopic.Quotient.mk e2)).trans
            ((Path.Homotopic.Quotient.mk e0).trans (Path.Homotopic.Quotient.mk p2.symm)) := by
            rw [hcancel, Path.Homotopic.Quotient.refl_trans]
      _ = ((Path.Homotopic.Quotient.mk p0).trans
            ((Path.Homotopic.Quotient.mk e2).trans (Path.Homotopic.Quotient.mk e0))).trans
            (Path.Homotopic.Quotient.mk p2.symm) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = ((Path.Homotopic.Quotient.mk p0).trans (Path.Homotopic.Quotient.mk e1)).trans
            (Path.Homotopic.Quotient.mk p2.symm) := by
            rw [he]
  have hab : Additive.ofMul (Abelianization.of g0) + Additive.ofMul (Abelianization.of g2) =
      Additive.ofMul (Abelianization.of g1) := by
    rw [← ofMul_mul, ← map_mul, hmul]
  change Additive.ofMul (Abelianization.of g0) - Additive.ofMul (Abelianization.of g1) +
      Additive.ofMul (Abelianization.of g2) = 0
  calc
    Additive.ofMul (Abelianization.of g0) - Additive.ofMul (Abelianization.of g1) +
        Additive.ofMul (Abelianization.of g2)
        = (Additive.ofMul (Abelianization.of g0) + Additive.ofMul (Abelianization.of g2)) -
            Additive.ofMul (Abelianization.of g1) := by abel
    _ = 0 := by rw [hab, sub_self]

private lemma chainToAb_comp_boundary₂ (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    (chainToAb X x₀).comp (boundary₂ X) = 0 := by
  apply Finsupp.addHom_ext
  intro τ k
  have h1 : (chainToAb X x₀) (boundary₂ X (Finsupp.single τ 1)) = 0 :=
    chainToAb_boundary₂_single X x₀ τ
  have hk : Finsupp.single τ k = k • Finsupp.single τ (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.zero_apply]
  rw [hk, map_zsmul, map_zsmul, h1, smul_zero]

/-- The inverse homomorphism `H₁(X; ℤ) →+ Additive (Abelianization (FundamentalGroup X x₀))`
induced by `chainToAb`. -/
private def hurewiczInv (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    singularHomology₁ X →+ Additive (Abelianization (FundamentalGroup X x₀)) :=
  (QuotientAddGroup.lift (boundaries₁ X) ((chainToAb X x₀).comp (cycles₁ X).subtype)
    (fun z hz ↦ by
      rw [mem_boundaries₁_iff] at hz
      obtain ⟨c, hc⟩ := hz
      change chainToAb X x₀ z.1 = 0
      rw [← hc]
      exact congr_arg (fun φ : SingularChain X 2 →+ _ ↦ φ c) (chainToAb_comp_boundary₂ X x₀))).comp
    (singularHomology₁AddEquiv X).toAddMonoidHom

private lemma hurewiczInv_toH₁ (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) (z : cycles₁ X) :
    hurewiczInv X x₀ (toH₁ X z) = chainToAb X x₀ z.1 := by
  simp [hurewiczInv, singularHomology₁AddEquiv_toH₁]

private lemma hurewiczInv_hurewiczAbHom (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (a : Additive (Abelianization (FundamentalGroup X x₀))) :
    hurewiczInv X x₀ (hurewiczAbHom X x₀ a) = a := by
  induction a using Additive.rec with
  | ofMul g =>
    refine QuotientGroup.induction_on g fun γ ↦ ?_
    obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀, γ = .of (.mk p) := by
      rcases Quotient.exists_rep γ.asHom with ⟨p, hp⟩
      exact ⟨p, by ext : 1; exact hp.symm⟩
    change hurewiczInv X x₀ (toH₁ X (loopToCycle p)) =
      Additive.ofMul (Abelianization.of (.of (.mk p)))
    rw [hurewiczInv_toH₁, loopToCycle_coe, pathToChain, chainToAb_single_one]
    congr 2
    ext : 1
    apply Quotient.sound
    have hloop : loopOfSimplex X x₀ (pathToSimplex p) =
        ((Path.refl x₀).trans p).trans (Path.refl x₀).symm := by
      have hs : simplex1Source (pathToSimplex p) = x₀ := simplex1Source_pathToSimplex p
      have ht : simplex1Target (pathToSimplex p) = x₀ := simplex1Target_pathToSimplex p
      simpa [loopOfSimplex, spanningPath_self] using
        spanningLoop_eq_of_eq x₀ hs ht _ p (fun u ↦ by simp)
    rw [hloop]
    have h1 : (((Path.refl x₀).trans p).trans (Path.refl x₀).symm).Homotopic
        ((Path.refl x₀).trans p) := by
      simpa using Path.Homotopic.trans_refl ((Path.refl x₀).trans p)
    exact h1.trans (Path.Homotopic.refl_trans p)

/-- Chain-level map sending each `1`-simplex `s` to the `1`-chain of its spanning-tree loop
`loopOfSimplex X x₀ s`. -/
private def loopChain (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    SingularChain X 1 →+ SingularChain X 1 :=
  Finsupp.liftAddHom (fun s ↦ zmultiplesHom _ (pathToChain (loopOfSimplex X x₀ s)))

private lemma boundary₁_loopChain (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (c : SingularChain X 1) :
    boundary₁ X (loopChain X x₀ c) = 0 := by
  have h : (boundary₁ X).comp (loopChain X x₀) = 0 := by
    apply Finsupp.addHom_ext
    intro s k
    simp [loopChain]
  exact congr_arg (fun φ : SingularChain X 1 →+ _ ↦ φ c) h

private def loopCycle (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    SingularChain X 1 →+ cycles₁ X where
  toFun c := ⟨loopChain X x₀ c, boundary₁_loopChain X x₀ c⟩
  map_zero' := by ext : 1; simp
  map_add' c₁ c₂ := by ext : 1; simp

private lemma hurewiczAbHom_chainToAb (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (c : SingularChain X 1) :
    hurewiczAbHom X x₀ (chainToAb X x₀ c) = toH₁ X (loopCycle X x₀ c) := by
  have h : (hurewiczAbHom X x₀).comp (chainToAb X x₀) =
      (toH₁ X).comp (loopCycle X x₀) := by
    apply Finsupp.addHom_ext
    intro s k
    have hk : Finsupp.single s k = k • Finsupp.single s (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hk, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [chainToAb_single_one, hurewiczAbHom_of_mk]
    congr 1
    ext : 1
    simp [loopCycle, loopChain]
  exact congr_arg (fun φ : SingularChain X 1 →+ _ ↦ φ c) h

/-- Chain-level map sending a `0`-chain `x` to the `1`-chain of the spanning path
`spanningPath X x₀ x`. -/
private def spanChain (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    (X →₀ ℤ) →+ SingularChain X 1 :=
  Finsupp.liftAddHom (fun x ↦ zmultiplesHom _ (pathToChain (spanningPath X x₀ x)))

private lemma loopChain_sub_add_spanChain_mem_range_boundary₂
    (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) (c : SingularChain X 1) :
    loopChain X x₀ c - c + spanChain X x₀ (boundary₁ X c) ∈ (boundary₂ X).range := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp
  | add c₁ c₂ h₁ h₂ =>
    have hsum := add_mem h₁ h₂
    convert hsum using 1
    simp only [map_add]
    abel
  | single s k =>
    have hk : Finsupp.single s k = k • Finsupp.single s (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hk, map_zsmul, map_zsmul, map_zsmul, ← smul_sub, ← smul_add]
    refine zsmul_mem ?_ k
    let p0 := spanningPath X x₀ (simplex1Source s)
    let p1 := spanningPath X x₀ (simplex1Target s)
    let γ := simplex1ToPath s
    have h1 := pathToChain_trans_sub_mem_range_boundary₂ (p0.trans γ) p1.symm
    have h2 := pathToChain_trans_sub_mem_range_boundary₂ p0 γ
    have h3 := pathToChain_symm_add_mem_range_boundary₂ p1
    have hsum := add_mem (add_mem h1 h2) h3
    convert hsum using 1
    simp only [loopChain, spanChain, boundary₁_single_one, map_sub,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    rw [← pathToChain_simplex1ToPath s]
    change pathToChain ((p0.trans γ).trans p1.symm) - pathToChain γ +
        (pathToChain p1 - pathToChain p0) =
      (pathToChain ((p0.trans γ).trans p1.symm) - pathToChain (p0.trans γ) - pathToChain p1.symm) +
        (pathToChain (p0.trans γ) - pathToChain p0 - pathToChain γ) +
        (pathToChain p1.symm + pathToChain p1)
    abel

private lemma hurewiczAbHom_hurewiczInv (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (h : singularHomology₁ X) :
    hurewiczAbHom X x₀ (hurewiczInv X x₀ h) = h := by
  obtain ⟨z, rfl⟩ := toH₁_surjective X h
  rw [hurewiczInv_toH₁, hurewiczAbHom_chainToAb, toH₁_eq_iff]
  have hmem := loopChain_sub_add_spanChain_mem_range_boundary₂ X x₀ z.1
  have hz : boundary₁ X z.1 = 0 := z.2
  rw [hz, map_zero, add_zero] at hmem
  exact hmem

end SpanningTreeInverse

section HurewiczTheorem

/-- **Hurewicz's First Theorem** (bijectivity; Hurewicz 1935; Hatcher *Algebraic Topology*
§2A, Theorem 2A.1): for any path-connected space `X` with basepoint `x₀ : X`, the abelianized
Hurewicz homomorphism `hurewiczAbHom X x₀` is bijective. -/
theorem hurewiczAbHom_bijective (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    Function.Bijective (hurewiczAbHom X x₀) :=
  ⟨Function.LeftInverse.injective (hurewiczInv_hurewiczAbHom X x₀),
   Function.RightInverse.surjective (hurewiczAbHom_hurewiczInv X x₀)⟩

/-- **Hurewicz's First Theorem** (`AddEquiv` form): for any path-connected space `X` with
basepoint `x₀ : X`, the abelianized Hurewicz homomorphism is an isomorphism of abelian groups
`Additive (Abelianization (FundamentalGroup X x₀)) ≃+ H₁(X; ℤ)`. -/
def hurewiczAddEquiv (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    Additive (Abelianization (FundamentalGroup X x₀)) ≃+ singularHomology₁ X :=
  AddEquiv.ofBijective (hurewiczAbHom X x₀) (hurewiczAbHom_bijective X x₀)

/-- **Hurewicz's First Theorem** (`AddCommGrpCat` `Iso` form): canonical isomorphism directly
between `AddCommGrpCat.of (Additive (Abelianization (FundamentalGroup X x₀)))` and Mathlib's
`((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of ℤ)).obj X`. -/
def hurewiczIso (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    AddCommGrpCat.of (Additive (Abelianization (FundamentalGroup X x₀))) ≅ singularHomology₁ X :=
  (hurewiczAddEquiv X x₀).toAddCommGrpIso

@[simp]
lemma hurewiczAddEquiv_apply (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X)
    (a : Additive (Abelianization (FundamentalGroup X x₀))) :
    hurewiczAddEquiv X x₀ a = hurewiczAbHom X x₀ a := rfl

@[simp]
lemma hurewiczIso_hom (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    (hurewiczIso X x₀).hom = hurewiczAbMorph X x₀ := rfl

/-- Naturality of `hurewiczAddEquiv` with respect to pointed continuous maps `f : X ⟶ Y`
with `h : f x₀ = y₀`. -/
lemma hurewiczAddEquiv_natural {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) {x₀ : X} {y₀ : Y} (h : f x₀ = y₀)
    (a : Additive (Abelianization (FundamentalGroup X x₀))) :
    singularHomology₁Map f (hurewiczAddEquiv X x₀ a) =
      hurewiczAddEquiv Y y₀
        (Additive.ofMul
          (Abelianization.map (FundamentalGroup.mapOfEq f.hom h) (Additive.toMul a))) :=
  hurewiczAbHom_natural_ofEq f h a

/-- Categorical naturality square for `hurewiczIso` in `AddCommGrpCat.{0}`. -/
lemma hurewiczIso_natural {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) {x₀ : X} {y₀ : Y} (h : f x₀ = y₀) :
    (hurewiczIso X x₀).hom ≫ singularHomology₁Map f =
      AddCommGrpCat.ofHom
        (Abelianization.map (FundamentalGroup.mapOfEq f.hom h)).toAdditive ≫
      (hurewiczIso Y y₀).hom :=
  hurewiczAbMorph_natural f h

/-- For a path-connected space `X`, the Hurewicz homomorphism `π₁(X, x₀) →* Multiplicative H₁(X; ℤ)`
is surjective. -/
theorem hurewiczHom_surjective (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (hurewiczHom X x₀) := by
  intro y
  obtain ⟨a, ha⟩ := (hurewiczAddEquiv X x₀).surjective (Multiplicative.toAdd y)
  induction a using Additive.rec with
  | ofMul g =>
    refine QuotientGroup.induction_on g (fun γ hγ ↦ ⟨γ, ?_⟩) ha
    have h1 : Multiplicative.toAdd (hurewiczHom X x₀ γ) = Multiplicative.toAdd y := hγ
    exact Multiplicative.toAdd.injective h1

/-- For a path-connected space `X`, the kernel of the Hurewicz homomorphism is precisely the
commutator subgroup `[π₁(X, x₀), π₁(X, x₀)]`. -/
theorem hurewiczHom_ker (X : TopCat.{0}) [PathConnectedSpace X] (x₀ : X) :
    (hurewiczHom X x₀).ker = commutator (FundamentalGroup X x₀) := by
  ext γ
  rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker]
  constructor
  · intro hγ
    have hzero : hurewiczAddEquiv X x₀ (Additive.ofMul (Abelianization.of γ)) = 0 := by
      change Multiplicative.toAdd (hurewiczHom X x₀ γ) = 0
      rw [hγ]
      rfl
    have h0 := (hurewiczAddEquiv X x₀).map_eq_zero_iff.mp hzero
    exact Additive.ofMul.injective h0
  · intro hγ
    have h0 : hurewiczAddEquiv X x₀ (Additive.ofMul (Abelianization.of γ)) = 0 := by
      rw [hγ]
      exact map_zero (hurewiczAddEquiv X x₀)
    change Multiplicative.toAdd (hurewiczHom X x₀ γ) = 0 at h0
    exact Multiplicative.toAdd.injective h0

/-- The first singular homology group `H₁(X; ℤ)` of any simply connected space is trivial
(`Subsingleton`). -/
theorem subsingleton_singularHomology₁_of_simplyConnectedSpace
    (X : TopCat.{0}) [SimplyConnectedSpace X] :
    Subsingleton (singularHomology₁ X) := by
  obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace X).nonempty
  have : Subsingleton (Abelianization (FundamentalGroup X x₀)) :=
    ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦
      congr_arg Abelianization.of (Subsingleton.elim x y)⟩
  have : Subsingleton (Additive (Abelianization (FundamentalGroup X x₀))) :=
    Additive.toMul.subsingleton
  exact (hurewiczAddEquiv X x₀).symm.injective.subsingleton

/-- The first singular homology group `H₁(X; ℤ)` of any simply connected space is a zero object
in `AddCommGrpCat.{0}`. -/
theorem isZero_singularHomology₁_of_simplyConnectedSpace
    (X : TopCat.{0}) [SimplyConnectedSpace X] :
    Limits.IsZero (singularHomology₁ X) := by
  have : Subsingleton (singularHomology₁ X) :=
    subsingleton_singularHomology₁_of_simplyConnectedSpace X
  rw [Limits.IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.hom_ext
  ext x
  exact Subsingleton.elim _ _

end HurewiczTheorem

section Applications

open TruthMines.Core.AlgebraicTopology.SeifertVanKampen

/-- For any finite-dimensional real inner product space `E` with `3 ≤ finrank ℝ E`, center `c`,
and radius `0 < r`, the sphere `Metric.sphere c r` has trivial first singular homology
`H₁(S; ℤ) = 0`. -/
theorem isZero_singularHomology₁_sphere
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    Limits.IsZero (singularHomology₁ (TopCat.of (Metric.sphere c r))) := by
  have : SimplyConnectedSpace (Metric.sphere c r) :=
    simplyConnectedSpace_sphere hdim c hr
  exact isZero_singularHomology₁_of_simplyConnectedSpace (TopCat.of (Metric.sphere c r))

/-- The standard unit sphere `S^{n + 2} ⊆ ℝ^{n + 3}` has trivial first singular homology
`H₁(S^{n+2}; ℤ) = 0` for all `n : ℕ`. -/
theorem isZero_singularHomology₁_unitSphere_euclidean (n : ℕ) :
    Limits.IsZero
      (singularHomology₁ (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1))) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
    simplyConnectedSpace_unitSphere_euclidean n
  exact isZero_singularHomology₁_of_simplyConnectedSpace
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1))

/-- The first singular homology group of `AddCircle p` (`0 < p`) is isomorphic to `ℤ`
(`AddEquiv` form), combining `hurewiczAddEquiv` with Mathlib's `AddCircle.windingNumberIso`. -/
def singularHomology₁AddCircleAddEquiv (p : ℝ) [Fact (0 < p)] :
    singularHomology₁ (TopCat.of (AddCircle p)) ≃+ ℤ :=
  (hurewiczAddEquiv (TopCat.of (AddCircle p)) (0 : AddCircle p)).symm.trans <|
    (MulEquiv.toAdditive
      ((AddCircle.windingNumberIso (p := p) (0 : AddCircle p)).abelianizationCongr.trans
        Abelianization.equivOfComm.symm)).trans
      { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
        invFun := fun n ↦ Additive.ofMul (Multiplicative.ofAdd n)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }

/-- The first singular homology group of `AddCircle p` (`0 < p`) is isomorphic to `ℤ` in
`AddCommGrpCat.{0}`. -/
def singularHomology₁AddCircleIso (p : ℝ) [Fact (0 < p)] :
    singularHomology₁ (TopCat.of (AddCircle p)) ≅ AddCommGrpCat.of ℤ :=
  (singularHomology₁AddCircleAddEquiv p).toAddCommGrpIso

/-- The first singular homology group of the unit circle `Circle` is isomorphic to `ℤ`
(`AddEquiv` form), via `AddCircle.homeomorphCircle`. -/
def singularHomology₁CircleAddEquiv :
    singularHomology₁ (TopCat.of Circle) ≃+ ℤ :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e : TopCat.of (AddCircle (1 : ℝ)) ≅ TopCat.of Circle :=
    TopCat.isoOfHomeo (AddCircle.homeomorphCircle one_ne_zero)
  (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).mapIso e).symm.addCommGroupIsoToAddEquiv.trans
    (singularHomology₁AddCircleAddEquiv 1)

/-- The first singular homology group of the unit circle `Circle` is isomorphic to `ℤ` in
`AddCommGrpCat.{0}`. -/
def singularHomology₁CircleIso :
    singularHomology₁ (TopCat.of Circle) ≅ AddCommGrpCat.of ℤ :=
  singularHomology₁CircleAddEquiv.toAddCommGrpIso

end Applications

end TruthMines.Core.AlgebraicTopology.Hurewicz
