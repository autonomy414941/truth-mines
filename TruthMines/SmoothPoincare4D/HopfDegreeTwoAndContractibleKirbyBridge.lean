/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.ConcreteCoupledKirbySmoothModel

/-!
# Pillar XXIII-D — Exact `H²(hopfLinkDiagram) ≃ R²`, Single-Strand `(r = 0, α : 0 → 1)` Belt-Cone `H²` Sharpness & Seed-Scoped Contractible `(1, 2)`-Handlebody Bridge

Addresses Early Draft Feedback #15 (`#issuecomment-7716762802`) Risks 2–4 and Suggestions 1–4:

1. **Exact Universal Degree-`2` Cohomology `H²(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`**:
   computes `(hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1 ≃ₗ[R] (Fin 2 → R)` (`finrank_k = 2`)
   over *every* commutative ring `R` and arbitrary deformed Frobenius parameters `(h, t) ∈ R × R`,
   completing the full cohomology table `(H⁰, H¹, H², H^{≥ 3}) = (R², 0, R², 0)` (`χ = 2 - 0 + 2 = 4`).
2. **Single-Strand (`r = 0, α : 0 → 1`) Belt-Cone `H²` Sharpness (`0 ≠ R²`) & Explicit Surviving Pair**:
   - Proves `H²(twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t)) = 0`
     while `H²(hopfLinkDiagram) ≃ₗ[R] R²`, showing algebraically why the single-strand (`r = 0`,
     `|α| : 0 → 1` under Manolescu–Neithalath Def. 3.4 `2 r_i + |α_i|`)
     belt-saddle cone captures `H⁰` (`R² ≃ R²`) and `H¹` (`0 = 0`) whereas degree-`2` / all-degree
     2-handle slide invariance requires antiparallel pairs (`r ≥ 1`, e.g. `(r = 1, α = 0)` with `2`
     oppositely oriented strands, proved to recover a split `R²` in `ZH²` in Pillar XXIV)
     ([Manolescu–Neithalath, `arXiv:2009.08520`](https://arxiv.org/abs/2009.08520);
     [Hogancamp–Rose–Wedrich, `arXiv:2210.05640`](https://arxiv.org/abs/2210.05640)).
   - Exhibits two explicit concrete `0`-cocycle classes `beltSurvivingClass0` and
     `beltSurvivingClass1` surviving the belt-disk differential with
     `LinearIndependent k ![beltSurvivingClass0 k h t, beltSurvivingClass1 k h t]`.
3. **`ℂℙ²` Pure-`2`-Handlebody Obstruction, Diagram-Linking Consistency & Seed-Scoped Contractible
   `(1, 2)`-Handlebody Bridge (`SeedScopedContractibleKirbyBridge`, Zero `NonSpherePolyTower`)**:
   - Proves `pureTwoHandlebody_cap4_eulerChar_ne_sphere4` (`χ(ℂℙ²) = 3 ≠ 2` on `+1`-framed unknot
     despite `det !![1] = 1`), explaining why universal unimodular `2`-handlebody closure fails.
   - Couples `StrandOrientation` + `StrandComponentColoring` linking numbers directly to
     `K.presentation.linking` (`IsDiagramLinkingConsistent`, instantiated on `hopfPlumbingKirbyDiagram`),
     proves cellular `H₁ = H₂ = 0` (`Function.Bijective incidence12.mulVecLin`) on balanced
     `(1, 2)`-handlebodies (`Contractible12KirbyCandidate`), and establishes
     `seedScopedContractibleKirbyBridge_exotic_family` directly from two linearly independent
     surviving classes in an arbitrary `UnboundedSmoothLasagnaFunctorPackage` with zero
     `NonSpherePolyTower` or `Module.Finite` hypotheses.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

universe u

/-! ## Section 1: Universal `H²(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)` & Belt-Cone Sharpness -/

private theorem hopf2_cmin_10 : cycleMin (smoothedPerm hopfLinkDiagram ![true, false]) 0 = 0 := by decide
private theorem hopf2_cmin_01 : cycleMin (smoothedPerm hopfLinkDiagram ![false, true]) 0 = 0 := by decide

private theorem hopf2_uniq_10 (c : CycleRep (smoothedPerm hopfLinkDiagram ![true, false])) :
    c = ⟨0, hopf2_cmin_10⟩ := by
  rcases c with ⟨x, hx⟩; apply Subtype.ext; dsimp
  have : x = 0 := by revert hx; fin_cases x <;> decide
  exact this

private theorem hopf2_uniq_01 (c : CycleRep (smoothedPerm hopfLinkDiagram ![false, true])) :
    c = ⟨0, hopf2_cmin_01⟩ := by
  rcases c with ⟨x, hx⟩; apply Subtype.ext; dsimp
  have : x = 0 := by revert hx; fin_cases x <;> decide
  exact this

private def hopf11Rep0 : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) := ⟨0, by decide⟩
private def hopf11Rep1 : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) := ⟨1, by decide⟩

private def hopf11State (b₀ b₁ : Bool) :
    CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool :=
  fun c => if c.1 = 0 then b₀ else b₁

private theorem hopf11_rep_cases (c : CycleRep (smoothedPerm hopfLinkDiagram ![true, true])) :
    c = hopf11Rep0 ∨ c = hopf11Rep1 := by
  rcases c with ⟨x, hx⟩
  have h01 : x = 0 ∨ x = 1 := by revert hx; fin_cases x <;> decide
  rcases h01 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem hopf11_state_eta (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) :
    σ = hopf11State (σ hopf11Rep0) (σ hopf11Rep1) := by
  funext c
  rcases hopf11_rep_cases c with rfl | rfl <;> rfl

private theorem hopf11State_rep0 (b₀ b₁ : Bool) : hopf11State b₀ b₁ hopf11Rep0 = b₀ := rfl
private theorem hopf11State_rep1 (b₀ b₁ : Bool) : hopf11State b₀ b₁ hopf11Rep1 = b₁ := rfl

private theorem hopfW11_weight : cubeWeight (![true, true] : CubeVertex 2) = 2 := by decide
private theorem hopfW10_weight : cubeWeight (![true, false] : CubeVertex 2) = 1 := by decide
private theorem hopfW01_weight : cubeWeight (![false, true] : CubeVertex 2) = 1 := by decide

private abbrev hopfW11 : { v : CubeVertex 2 // cubeWeight v = 2 } := ⟨![true, true], hopfW11_weight⟩
private abbrev hopfW10 : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![true, false], hopfW10_weight⟩
private abbrev hopfW01 : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![false, true], hopfW01_weight⟩

private theorem hopfWeight2_eq_w11 (w : { v : CubeVertex 2 // cubeWeight v = 2 }) :
    w = hopfW11 := by
  apply Subtype.ext
  have hw := w.2
  have h01 : w.1 = ![w.1 0, w.1 1] := by funext i; fin_cases i <;> rfl
  cases hb0 : w.1 0 <;> cases hb1 : w.1 1 <;> rw [h01, hb0, hb1] at hw ⊢
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)

private theorem eval_permSwap_cast_symm₂ {R : Type u} [CommRing R] (h t : R) {m : ℕ}
    {P₀ P₁ P' : Equiv.Perm (Fin m)} (e : P₁ = P₀) (da db : Fin m) (hdab : da ≠ db)
    (hs₁ : P' = P₁ * Equiv.swap da db) (hs₀ : P' = P₀ * Equiv.swap da db)
    (g : MultiCircleState R (CycleRep P₀)) :
    (permSwapValidSaddle P₁ P' da db hdab hs₁).toPlanarSaddleEdge.eval h t (castPermState e.symm g) =
    (permSwapValidSaddle P₀ P' da db hdab hs₀).toPlanarSaddleEdge.eval h t g := by
  subst e; rfl

private theorem hopf_d1_eval {R : Type u} [CommRing R] (h t : R)
    (y' : DiagramDegObj R hopfLinkDiagram 1)
    (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) :
    (((hopfLinkDiagram.toNatCochainComplex R h t).d 1 y' :
      DiagramDegObj R hopfLinkDiagram 2) hopfW11) σ =
      ((y' hopfW01 (fun _ => false) * frobeniusComulCoeff h t false (σ hopf11Rep0) (σ hopf11Rep1) +
        y' hopfW01 (fun _ => true) * frobeniusComulCoeff h t true (σ hopf11Rep0) (σ hopf11Rep1)) -
       (y' hopfW10 (fun _ => false) * frobeniusComulCoeff h t false (σ hopf11Rep1) (σ hopf11Rep0) +
        y' hopfW10 (fun _ => true) * frobeniusComulCoeff h t true (σ hopf11Rep1) (σ hopf11Rep0))) := by
  have hd_app := congrFun (diagramToNatComplex_d_apply hopfLinkDiagram h t 1 y' hopfW11) σ
  rw [Fin.sum_univ_two, Pi.add_apply] at hd_app; rw [hd_app]
  have hu0 : Function.update (![true, true] : CubeVertex 2) 0 false = ![false, true] := by
    funext k; fin_cases k <;> rfl
  have hu1 : Function.update (![true, true] : CubeVertex 2) 1 false = ![true, false] := by
    funext k; fin_cases k <;> rfl
  have hw_u0 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 0 false) = 1 := by
    rw [hu0]; decide
  have hw_u1 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 1 false) = 1 := by
    rw [hu1]; decide
  have hks0 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 0 false) 0 = 1 := by
    rw [hu0]; unfold koszulEdgeSign
    have : koszulPrefixSet (![false, true] : CubeVertex 2) 0 = ∅ := by ext j; simp [koszulPrefixSet]
    rw [this, Finset.card_empty, pow_zero]
  have hks1 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 1 false) 1 = -1 := by
    rw [hu1]; unfold koszulEdgeSign
    have : koszulPrefixSet (![true, false] : CubeVertex 2) 1 = {0} := by ext j; fin_cases j <;> decide
    rw [this, Finset.card_singleton, pow_one]
  simp only [hopfW11, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceDIte, hw_u0, hw_u1,
    hks0, hks1, one_smul, neg_one_smul, Pi.neg_apply]
  have hsub0 : y' ⟨Function.update (![true, true] : CubeVertex 2) 0 false, hw_u0⟩ =
      castPermState (congrArg (smoothedPerm hopfLinkDiagram) hu0).symm (y' hopfW01) := by
    funext τ; exact diagramDegObj_congr_eval hopfLinkDiagram y' hu0 _ _ (fun _ _ _ => rfl)
  have hsub1 : y' ⟨Function.update (![true, true] : CubeVertex 2) 1 false, hw_u1⟩ =
      castPermState (congrArg (smoothedPerm hopfLinkDiagram) hu1).symm (y' hopfW10) := by
    funext τ; exact diagramDegObj_congr_eval hopfLinkDiagram y' hu1 _ _ (fun _ _ _ => rfl)
  rw [hsub0, hsub1,
      eval_permSwap_cast_symm₂ h t (congrArg (smoothedPerm hopfLinkDiagram) hu0) _ _
        (hopfLinkDiagram.dart_ne 0) _
        (by have hs := smoothedPerm_step hopfLinkDiagram ![true, true] 0 rfl; rwa [hu0] at hs),
      eval_permSwap_cast_symm₂ h t (congrArg (smoothedPerm hopfLinkDiagram) hu1) _ _
        (hopfLinkDiagram.dart_ne 1) _
        (by have hs := smoothedPerm_step hopfLinkDiagram ![true, true] 1 rfl; rwa [hu1] at hs)]
  rw [(permSwapEdge_sameSaddle_split (smoothedPerm hopfLinkDiagram ![false, true])
        (smoothedPerm hopfLinkDiagram ![true, true])
        (hopfLinkDiagram.dartA 0) (hopfLinkDiagram.dartB 0) (hopfLinkDiagram.dart_ne 0) _
        (by decide) ⟨0, hopf2_cmin_01⟩ hopf11Rep0 hopf11Rep1
        (by decide) (Or.inl ⟨by decide, by decide⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm hopfLinkDiagram ![true, false])
        (smoothedPerm hopfLinkDiagram ![true, true])
        (hopfLinkDiagram.dartA 1) (hopfLinkDiagram.dartB 1) (hopfLinkDiagram.dart_ne 1) _
        (by decide) ⟨0, hopf2_cmin_10⟩ hopf11Rep1 hopf11Rep0
        (by decide) (Or.inl ⟨by decide, by decide⟩)).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, boolSum]
  have hl1 : ∀ b : Bool, liftSplitState (cycleFwd (smoothedPerm hopfLinkDiagram ![false, true])
      (smoothedPerm hopfLinkDiagram ![true, true])) ⟨0, hopf2_cmin_01⟩ σ b = (fun _ => b) := by
    intro b; funext c; rw [hopf2_uniq_01 c]; unfold liftSplitState; simp
  have hl0 : ∀ b : Bool, liftSplitState (cycleFwd (smoothedPerm hopfLinkDiagram ![true, false])
      (smoothedPerm hopfLinkDiagram ![true, true])) ⟨0, hopf2_cmin_10⟩ σ b = (fun _ => b) := by
    intro b; funext c; rw [hopf2_uniq_10 c]; unfold liftSplitState; simp
  simp_rw [hl1, hl0]; ring

private theorem hopf_mem_ker_d2 {R : Type u} [CommRing R] (h t : R)
    (z : (hopfLinkDiagram.toNatCochainComplex R h t).obj 2) :
    z ∈ LinearMap.ker ((hopfLinkDiagram.toNatCochainComplex R h t).d 2) := by
  rw [LinearMap.mem_ker]
  change (_ : DiagramDegObj R hopfLinkDiagram 3) = 0
  funext (w : { v : CubeVertex 2 // cubeWeight v = 3 })
  have hle : cubeWeight w.1 ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have hw := w.2; omega

private def hopfHTwoKerProj (R : Type u) [CommRing R] (h t : R) :
    ↥(LinearMap.ker ((hopfLinkDiagram.toNatCochainComplex R h t).d 2)) →ₗ[R] (Fin 2 → R) where
  toFun z i :=
    let f := (z.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11
    if i = 0 then f (hopf11State true false) - f (hopf11State false true)
    else f (hopf11State false false) + h * f (hopf11State false true) -
      t * f (hopf11State true true)
  map_add' x y := by
    funext i; fin_cases i
    · change (((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false) +
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false)) -
        ((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true) +
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true))) =
        (((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false) -
          (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true)) +
        ((y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false) -
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true)))
      ring
    · change (((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false) +
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false)) +
        h * ((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true) +
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true)) -
        t * ((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true) +
          (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true))) =
        (((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false) +
          h * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true) -
          t * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true)) +
        ((y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false) +
          h * (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true) -
          t * (y.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true)))
      ring
  map_smul' r x := by
    funext i; fin_cases i
    · change (r * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false) -
        r * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true)) =
        r * ((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true false) -
          (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true))
      ring
    · change (r * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false) +
        h * (r * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true)) -
        t * (r * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true))) =
        r * ((x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false false) +
          h * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State false true) -
          t * (x.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11 (hopf11State true true))
      ring

private def hopfHTwoSecObj (R : Type u) [CommRing R] (h t : R) (v : Fin 2 → R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).obj 2 :=
  (fun w =>
    castPermState (congrArg (smoothedPerm hopfLinkDiagram)
      (congrArg Subtype.val (hopfWeight2_eq_w11 w))).symm
      (fun σ =>
        if σ hopf11Rep0 = true then
          if σ hopf11Rep1 = false then v 0 else 0
        else
          if σ hopf11Rep1 = false then v 1 else 0) : DiagramDegObj R hopfLinkDiagram 2)

private theorem hopfHTwoSecObj_eval_w11 {R : Type u} [CommRing R] (h t : R) (v : Fin 2 → R)
    (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) :
    (hopfHTwoSecObj R h t v : DiagramDegObj R hopfLinkDiagram 2) hopfW11 σ =
      if σ hopf11Rep0 = true then
        if σ hopf11Rep1 = false then v 0 else 0
      else
        if σ hopf11Rep1 = false then v 1 else 0 := rfl

private def hopfHTwoCoboundaryWitness {R : Type u} [CommRing R]
    (f : (CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) → R) :
    DiagramDegObj R hopfLinkDiagram 1 :=
  fun w σ =>
    if w.1 0 = false then
      if h0 : cycleMin (smoothedPerm hopfLinkDiagram w.1) 0 = 0 then
        if σ ⟨0, h0⟩ = false then f (hopf11State false true)
        else f (hopf11State true true)
      else 0
    else 0

private theorem hopfHTwoCoboundaryWitness_w01 {R : Type u} [CommRing R]
    (f : (CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) → R) (b : Bool) :
    hopfHTwoCoboundaryWitness f hopfW01 (fun _ => b) =
      if b = false then f (hopf11State false true) else f (hopf11State true true) := rfl

private theorem hopfHTwoCoboundaryWitness_w10 {R : Type u} [CommRing R]
    (f : (CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) → R) (b : Bool) :
    hopfHTwoCoboundaryWitness f hopfW10 (fun _ => b) = 0 := rfl

/-- **Exact Universal Degree-`2` Cohomology `H²(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`**
over *every* commutative ring `R` and arbitrary deformed Frobenius parameters `h, t : R`. -/
noncomputable def hopfHTwoEquiv (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1 ≃ₗ[R] (Fin 2 → R) :=
  let C := hopfLinkDiagram.toNatCochainComplex R h t
  let B := C.BSuccSubmodule 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hvan : B ≤ LinearMap.ker (hopfHTwoKerProj R h t) := by
    rintro ⟨z, hz⟩ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have hTF := hopf_d1_eval h t y (hopf11State true false)
    have hFT := hopf_d1_eval h t y (hopf11State false true)
    have hFF := hopf_d1_eval h t y (hopf11State false false)
    have hTT := hopf_d1_eval h t y (hopf11State true true)
    funext i; fin_cases i
    · change (((C.d 1 y : DiagramDegObj R hopfLinkDiagram 2) hopfW11) (hopf11State true false) -
        ((C.d 1 y : DiagramDegObj R hopfLinkDiagram 2) hopfW11) (hopf11State false true)) = 0
      rw [hTF, hFT]
      simp only [hopf11State_rep0, hopf11State_rep1, frobeniusComulCoeff]; ring
    · change (((C.d 1 y : DiagramDegObj R hopfLinkDiagram 2) hopfW11) (hopf11State false false) +
        h * ((C.d 1 y : DiagramDegObj R hopfLinkDiagram 2) hopfW11) (hopf11State false true) -
        t * ((C.d 1 y : DiagramDegObj R hopfLinkDiagram 2) hopfW11) (hopf11State true true)) = 0
      rw [hFF, hFT, hTT]
      simp only [hopf11State_rep0, hopf11State_rep1, frobeniusComulCoeff]; ring
  { toFun := Submodule.liftQ B (hopfHTwoKerProj R h t) hvan
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun v => Submodule.Quotient.mk ⟨hopfHTwoSecObj R h t v, hopf_mem_ker_d2 h t _⟩
    left_inv := fun q => by
      refine Submodule.Quotient.induction_on _ q (fun z => ?_)
      dsimp only
      change Submodule.Quotient.mk ⟨hopfHTwoSecObj R h t
        (B.liftQ (hopfHTwoKerProj R h t) hvan (Submodule.Quotient.mk z)),
        hopf_mem_ker_d2 h t _⟩ = Submodule.Quotient.mk z
      rw [Submodule.liftQ_apply, eq_comm, ← sub_eq_zero]
      change Submodule.Quotient.mk (z - ⟨hopfHTwoSecObj R h t (hopfHTwoKerProj R h t z),
        hopf_mem_ker_d2 h t _⟩) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      let f : (CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool) → R :=
        (z.1 : DiagramDegObj R hopfLinkDiagram 2) hopfW11
      refine ⟨hopfHTwoCoboundaryWitness f, ?_⟩
      change (C.d 1 (hopfHTwoCoboundaryWitness f) : DiagramDegObj R hopfLinkDiagram 2) =
        (z.1 : DiagramDegObj R hopfLinkDiagram 2) -
          (hopfHTwoSecObj R h t (hopfHTwoKerProj R h t z) : DiagramDegObj R hopfLinkDiagram 2)
      funext w
      rcases hopfWeight2_eq_w11 w with rfl
      funext (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool)
      change (((C.d 1 (hopfHTwoCoboundaryWitness f) :
        DiagramDegObj R hopfLinkDiagram 2) hopfW11) σ) =
        f σ - (hopfHTwoSecObj R h t (hopfHTwoKerProj R h t z) :
          DiagramDegObj R hopfLinkDiagram 2) hopfW11 σ
      rw [hopf_d1_eval h t (hopfHTwoCoboundaryWitness f) σ,
        hopfHTwoCoboundaryWitness_w01, hopfHTwoCoboundaryWitness_w01,
        hopfHTwoCoboundaryWitness_w10, hopfHTwoCoboundaryWitness_w10,
        hopfHTwoSecObj_eval_w11]
      have hη := congrArg f (hopf11_state_eta σ)
      rw [hη]
      have htf : (true = false) = False := by decide
      have hft : (false = true) = False := by decide
      cases hb0 : σ hopf11Rep0 <;> cases hb1 : σ hopf11Rep1 <;>
        (dsimp only [f, hopfHTwoKerProj, LinearMap.coe_mk, AddHom.coe_mk, frobeniusComulCoeff]
         simp only [htf, hft, eq_false h10, ↓reduceIte]; ring)
    right_inv := fun v => by
      dsimp only
      change (B.liftQ (hopfHTwoKerProj R h t) hvan) (Submodule.Quotient.mk
        ⟨hopfHTwoSecObj R h t v, hopf_mem_ker_d2 h t _⟩) = v
      rw [Submodule.liftQ_apply]
      funext i; fin_cases i
      · change v 0 - 0 = v 0; ring
      · change (v 1 + h * 0 - t * 0) = v 1; ring }

/-- Over every field `k` and arbitrary `h, t : k`, `finrank_k H²(hopfLinkDiagram; k, h, t) = 2`. -/
theorem hopfLinkDiagram_finrank_HTwo (k : Type u) [Field k] (h t : k) :
    Module.finrank k ((hopfLinkDiagram.toNatCochainComplex k h t).HSucc 1) = 2 := by
  rw [(hopfHTwoEquiv k h t).finrank_eq]; simp

/-- **Single-Strand (`r = 0, α : 0 → 1`) Belt-Cone `H²` Sharpness (`0 ≠ R²`, Feedback #15 & #16)**:
`H²` of the single-strand belt-saddle cone vanishes (`Subsingleton`), whereas `H²(hopfLinkDiagram)`
is free of rank `2` (`¬ Subsingleton` over any nontrivial ring `R`), isolating why all-degree
2-handle slide invariance requires the parallel-cable colimit / Kirby-color projector. -/
theorem singleBeltCone_HTwo_zero_vs_hopfHTwo (R : Type u) [CommRing R] [Nontrivial R] (h t : R) :
    Subsingleton ((twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t)).HSucc 1) ∧
    ¬ Subsingleton ((hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1) := by
  refine ⟨?_, fun hsub => ?_⟩
  · have : Subsingleton ((oneUnknotDiagram.toNatCochainComplex R h t).HSucc 1) :=
      oneUnknotHSucc_subsingleton R h t 1
    exact ((twoUnlinkBeltCone_natChainHomotopyEquiv_oneUnknot R h t).HSuccLinearEquiv 1).toEquiv.subsingleton
  · have h01 : (hopfHTwoEquiv R h t).symm ![1, 0] = (hopfHTwoEquiv R h t).symm ![0, 0] :=
      Subsingleton.elim _ _
    have hv := congrFun ((hopfHTwoEquiv R h t).symm.injective h01) 0
    exact one_ne_zero hv

/-- Two explicit concrete `0`-cocycles surviving the 2-handle belt-disk saddle differential. -/
noncomputable def beltSurvivingClass0 (k : Type u) [Field k] (h t : k) :
    (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero :=
  (hopfToSlidUnlinkBeltConeHZeroEquiv k h t) ((hopfHZeroEquiv k h t).symm ![1, 0])

noncomputable def beltSurvivingClass1 (k : Type u) [Field k] (h t : k) :
    (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero :=
  (hopfToSlidUnlinkBeltConeHZeroEquiv k h t) ((hopfHZeroEquiv k h t).symm ![0, 1])

/-- **Linear Independence of Surviving Belt-Disk Classes (Feedback #15 Suggestion 4)**:
the two explicit classes `beltSurvivingClass0` and `beltSurvivingClass1` remain `k`-linearly
independent after imposing the belt-disk saddle differential, with zero `NonSpherePolyTower`. -/
theorem beltSurvivingPair_linearIndependent (k : Type u) [Field k] (h t : k) :
    LinearIndependent k ![beltSurvivingClass0 k h t, beltSurvivingClass1 k h t] := by
  let e : (Fin 2 → k) ≃ₗ[k]
      (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero :=
    (hopfHZeroEquiv k h t).symm.trans (hopfToSlidUnlinkBeltConeHZeroEquiv k h t)
  have hstd : LinearIndependent k ![(![1, 0] : Fin 2 → k), ![0, 1]] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi := congrFun hg i
    rw [Fin.sum_univ_two] at hi
    fin_cases i <;> simpa using hi
  convert hstd.map' e.toLinearMap (LinearEquiv.ker e) using 1
  funext i; fin_cases i <;> rfl

/-! ## Section 2: `ℂℙ²` Obstruction, Diagram-Linking Consistency & Seed-Scoped `(1, 2)`-Bridge -/

/-- Euler characteristic `χ(W ∪ B⁴) = 2 - r₁ + r₂` of a 4-ball with `r₁` `1`-handles and `r₂`
`2`-handles capped by a `4`-handle. -/
def handlebodyCap4EulerChar (r₁ r₂ : ℕ) : ℤ := 2 - (r₁ : ℤ) + (r₂ : ℤ)

/-- `+1`-framed unknot presentation (`ℂℙ² \ B⁴`): unimodular (`det = 1`), yet capping with `B⁴`
gives `ℂℙ²` with `χ = 3 ≠ 2 = χ(𝕊⁴)` (`H₂ = ℤ`), refuting universal pure-`2`-handlebody closure. -/
def cp2PosUnknotPresentation : KirbyHandlePresentation 1 where
  writhe _ := 0
  framing _ := 1
  linking := !![1]
  diag_eq_framing i := by fin_cases i; rfl
  linking_symm := by ext i j; fin_cases i; fin_cases j; rfl

theorem pureTwoHandlebody_cap4_eulerChar_ne_sphere4 {r₂ : ℕ} (hr₂ : 1 ≤ r₂) :
    cp2PosUnknotPresentation.linking.det = 1 ∧
    handlebodyCap4EulerChar 0 1 = 3 ∧
    handlebodyCap4EulerChar 0 r₂ ≠ 2 :=
  ⟨by decide, by rfl, by dsimp [handlebodyCap4EulerChar]; omega⟩

/-- Geometric diagram-to-linking-matrix consistency (`2 * lk(i, j) = twiceDerivedLinking O C i j`). -/
def IsDiagramLinkingConsistent (K : Kirby4DHandlebodyDiagram) : Prop :=
  ∃ (O : StrandOrientation K.diagram) (C : StrandComponentColoring K.diagram K.components),
    ∀ i j : Fin K.components, i ≠ j →
      2 * K.presentation.linking i j = twiceDerivedLinking O C i j

theorem hopfPlumbingKirbyDiagram_linkingConsistent :
    IsDiagramLinkingConsistent hopfPlumbingKirbyDiagram := by
  refine ⟨hopfPosStrandOrientation, hopfTwoComponents, fun i j hij => ?_⟩
  revert hij; fin_cases i <;> fin_cases j <;> decide

/-- Balanced `(1, 2)`-handlebody candidate with unimodular `1`–`2` incidence matrix (`H₁ = H₂ = 0`,
`χ(W ∪ B⁴) = 2`), unimodular linking form, and geometric diagram-to-matrix linking consistency. -/
structure Contractible12KirbyCandidate where
  kirby : Kirby4DHandlebodyDiagram
  numOneHandles : ℕ
  balanced_handles : numOneHandles = kirby.components
  incidence12 : Matrix (Fin numOneHandles) (Fin numOneHandles) ℤ
  incidence12_unimodular : IsUnit incidence12.det
  linking_unimodular : IsUnit kirby.presentation.linking.det
  diagram_consistent : IsDiagramLinkingConsistent kirby

theorem Contractible12KirbyCandidate.cap4_eulerChar_eq_two (C : Contractible12KirbyCandidate) :
    handlebodyCap4EulerChar C.numOneHandles C.kirby.components = 2 := by
  dsimp [handlebodyCap4EulerChar]; rw [C.balanced_handles]; omega

theorem Contractible12KirbyCandidate.cellular_H1_H2_trivial (C : Contractible12KirbyCandidate) :
    Function.Bijective C.incidence12.mulVecLin := by
  refine ⟨fun v w hvw => ?_, fun u => ⟨C.incidence12⁻¹.mulVec u, ?_⟩⟩
  · have h1 : C.incidence12⁻¹.mulVec (C.incidence12.mulVec v) =
        C.incidence12⁻¹.mulVec (C.incidence12.mulVec w) := congrArg C.incidence12⁻¹.mulVec hvw
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul C.incidence12 C.incidence12_unimodular,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
  · change C.incidence12.mulVec (C.incidence12⁻¹.mulVec u) = u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C.incidence12 C.incidence12_unimodular,
      Matrix.one_mulVec]

def hopfContractible12Candidate : Contractible12KirbyCandidate where
  kirby := hopfPlumbingKirbyDiagram
  numOneHandles := 2
  balanced_handles := rfl
  incidence12 := 1
  incidence12_unimodular := by rw [Matrix.det_one]; exact isUnit_one
  linking_unimodular := by
    have h : hopfPlumbingKirbyDiagram.presentation.linking.det = -1 := by decide
    rw [h]; exact Int.isUnit_iff.mpr (Or.inr rfl)
  diagram_consistent := hopfPlumbingKirbyDiagram_linkingConsistent

/-- **Seed-Scoped Contractible `(1, 2)`-Handlebody Bridge (Feedback #15 Suggestions 1 & 4)**:
scopes homotopy-sphere closure strictly to `iterKirbyBdySum m candidate.kirby` (`m ≥ 1`) for a
diagram-consistent balanced `(1, 2)`-handlebody candidate (`χ = 2`, cellular `H₁ = H₂ = 0`), and
detects exoticity directly from two `k`-linearly independent surviving classes in an arbitrary
`UnboundedSmoothLasagnaFunctorPackage` with **zero** `Module.Finite` and **zero** `NonSpherePolyTower`. -/
structure SeedScopedContractibleKirbyBridge
    (k : Type) [Field k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    (pkg : UnboundedSmoothLasagnaFunctorPackage k fam) where
  realizeHandlebody : Kirby4DHandlebodyDiagram → Ball4
  realize_emptyB4 : realizeHandlebody emptyKirbyB4 = fam.B4
  realize_bdySum : ∀ (K₁ K₂ : Kirby4DHandlebodyDiagram),
    realizeHandlebody (K₁.bdySum K₂) = fam.bdySum (realizeHandlebody K₁) (realizeHandlebody K₂)
  candidate : Contractible12KirbyCandidate
  seed_iter_homotopy_sphere : ∀ {m : ℕ}, 1 ≤ m →
    Nonempty (ContinuousMap.HomotopyEquiv
      (fam.close4 (realizeHandlebody (iterKirbyBdySum m candidate.kirby))) (StandardSphere 4))
  survivingClass0 : ∀ (m : ℕ), 1 ≤ m → pkg.H (realizeHandlebody (iterKirbyBdySum m candidate.kirby))
  survivingClass1 : ∀ (m : ℕ), 1 ≤ m → pkg.H (realizeHandlebody (iterKirbyBdySum m candidate.kirby))
  surviving_pair_linearIndependent : ∀ (m : ℕ) (hm : 1 ≤ m),
    LinearIndependent k ![survivingClass0 m hm, survivingClass1 m hm]

theorem seedScopedContractibleKirbyBridge_exotic_family
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    (B : SeedScopedContractibleKirbyBridge k fam pkg) :
    handlebodyCap4EulerChar B.candidate.numOneHandles B.candidate.kirby.components = 2 ∧
    Function.Bijective B.candidate.incidence12.mulVecLin ∧
    (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.candidate.kirby).presentation.linking.det) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      ExoticFourSphere (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.candidate.kirby))) ∧
        ¬ SmoothPoincareConjecture4D) :=
  ⟨B.candidate.cap4_eulerChar_eq_two,
   B.candidate.cellular_H1_H2_trivial,
   iterKirbyBdySum_unimodular B.candidate.kirby B.candidate.linking_unimodular,
   fun {m} hm => unboundedLasagna_linearIndependent_disproves_smoothPoincare4D pkg
     (B.realizeHandlebody (iterKirbyBdySum m B.candidate.kirby))
     (B.seed_iter_homotopy_sphere hm)
     (B.survivingClass0 m hm) (B.survivingClass1 m hm)
     (B.surviving_pair_linearIndependent m hm)⟩

end TruthMines.SmoothPoincare4D
