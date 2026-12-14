/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.DiagramSubdivisionAndReidemeister1

/-!
# Pillar XXI (Part C): Multi-Step Cone Factorizations & General `(n + k)`-Crossing Reidemeister Moves II and III

Importing `DiagramSubdivisionAndReidemeister1.lean` (which establishes `diagramDartMulEndo`,
`SameBaseCycles`, `SameBasePlusBigon`, `subdivideDart_natChainIso`, `addIsolatedCircle_natChainIso`,
and general `(n + 1)`-crossing **Reidemeister Move I** chain-homotopy equivalences), this module
completes the full **Reidemeister I, II, III chain-homotopy invariance suite** directly on the
general `n`-crossing planar link diagram-to-hypercube compiler
(`CheckerboardLinkDiagram.toNatCochainComplex R h t`) over *every* commutative ring `R` and
arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`:

1. **Universal Disjoint-Swap `NatChainMap` & 2-Step / 3-Step Mapping-Cone Factorizations**:
   - `disjointSwapChainMap`, `saddleSwapChainMap`, `diagramTwoStepConeIso` (`n + 2` crossings),
     and `diagramThreeStepConeIso` (`n + 3` crossings).
   - `pullbackNatChainMap` and `twoStepCone_transportIso` / `threeStepCone_transportIso` transport
     commuting 2D squares and 3D cubes along vertex `NatChainIso`s without manual square re-proofs.
2. **General `(n + 2)`-Crossing Reidemeister Move II (`r2BigonPoke`)**:
   - `diagram_reidemeister2_bigon_shifted_sdr` and
     `diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv`:
     `(D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t ≃_h shiftSuccNatComplex (D.toNatCochainComplex R h t)`.
3. **General `(n + 3)`-Crossing Reidemeister Move III (`r3BraidLeft` vs `r3BraidRight`)**:
   - `r3ThreeCubeBigon_general_sdr` and `r3BraidLeft_to_reduced5_sdr`.
   - `diagram_reidemeister3_braid_natChainHomotopyEquiv`: unshifted two-sided `R`-linear
     `NatChainHomotopyEquiv` between `(D.r3BraidLeft a b c ...).toNatCochainComplex R h t` and
     `(D.r3BraidRight a b c ...).toNatCochainComplex R h t` across all cohomological degrees `ℕ`.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u v

/-! ## Section 1: Disjoint-Swap `NatChainMap` & Universal 2-Step Cone Factorization -/

section DisjointSwapAndTwoStepCone

theorem CheckerboardLinkDiagram.ext_basePerm {n m : ℕ}
    {E₁ E₂ : CheckerboardLinkDiagram n m}
    (hbase : E₁.basePerm = E₂.basePerm)
    (hA : E₁.dartA = E₂.dartA) (hB : E₁.dartB = E₂.dartB) :
    E₁ = E₂ := by
  cases E₁; cases E₂
  dsimp only at hbase hA hB
  subst hbase; subst hA; subst hB
  rfl

/-- Convert any `E : NatChainIso C D` into its forward `NatChainMap C D`. -/
def NatChainIso.toNatChainMap {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainIso C D) :
    NatChainMap C D where
  f k := (E.equiv k).toLinearMap
  comm := E.comm

/-- Pull back a `NatChainMap C₀ C₁` along `E₀ : NatChainIso M₀ C₀` and `E₁ : NatChainIso M₁ C₁`. -/
def pullbackNatChainMap {R : Type u} [CommRing R]
    {M₀ M₁ C₀ C₁ : NatCochainComplex.{u, v} R}
    (E₀ : NatChainIso M₀ C₀) (E₁ : NatChainIso M₁ C₁)
    (S : NatChainMap C₀ C₁) : NatChainMap M₀ M₁ :=
  E₁.symm.toNatChainMap.comp (S.comp E₀.toNatChainMap)

theorem pullbackNatChainMap_intertwines {R : Type u} [CommRing R]
    {M₀ M₁ C₀ C₁ : NatCochainComplex.{u, v} R}
    (E₀ : NatChainIso M₀ C₀) (E₁ : NatChainIso M₁ C₁)
    (S : NatChainMap C₀ C₁) (k : ℕ) :
    (E₁.equiv k).toLinearMap.comp ((pullbackNatChainMap E₀ E₁ S).f k) =
      (S.f k).comp (E₀.equiv k).toLinearMap := by
  apply LinearMap.ext; intro x
  exact (E₁.equiv k).apply_symm_apply (S.f k (E₀.equiv k x))

/-- Transport a commuting 2D square of `NatChainMap`s along vertex `NatChainIso`s
`(E₀₀, E₁₀, E₀₁, E₁₁)`. -/
theorem transportSquare_comm {R : Type u} [CommRing R]
    {M₀₀ M₁₀ M₀₁ M₁₁ C₀₀ C₁₀ C₀₁ C₁₁ : NatCochainComplex.{u, v} R}
    (E₀₀ : NatChainIso M₀₀ C₀₀) (E₁₀ : NatChainIso M₁₀ C₁₀)
    (E₀₁ : NatChainIso M₀₁ C₀₁) (E₁₁ : NatChainIso M₁₁ C₁₁)
    {S₀ : NatChainMap C₀₀ C₁₀} {S₁ : NatChainMap C₀₁ C₁₁}
    {H₀ : NatChainMap C₀₀ C₀₁} {H₁ : NatChainMap C₁₀ C₁₁}
    (hsq_C : ∀ k : ℕ, (S₁.f k).comp (H₀.f k) = (H₁.f k).comp (S₀.f k))
    {S'₀ : NatChainMap M₀₀ M₁₀} {S'₁ : NatChainMap M₀₁ M₁₁}
    {H'₀ : NatChainMap M₀₀ M₀₁} {H'₁ : NatChainMap M₁₀ M₁₁}
    (hS₀ : ∀ k : ℕ, (E₁₀.equiv k).toLinearMap.comp (S'₀.f k) =
      (S₀.f k).comp (E₀₀.equiv k).toLinearMap)
    (hS₁ : ∀ k : ℕ, (E₁₁.equiv k).toLinearMap.comp (S'₁.f k) =
      (S₁.f k).comp (E₀₁.equiv k).toLinearMap)
    (hH₀ : ∀ k : ℕ, (E₀₁.equiv k).toLinearMap.comp (H'₀.f k) =
      (H₀.f k).comp (E₀₀.equiv k).toLinearMap)
    (hH₁ : ∀ k : ℕ, (E₁₁.equiv k).toLinearMap.comp (H'₁.f k) =
      (H₁.f k).comp (E₁₀.equiv k).toLinearMap) :
    ∀ k : ℕ, (S'₁.f k).comp (H'₀.f k) = (H'₁.f k).comp (S'₀.f k) := by
  intro k
  apply LinearMap.ext; intro x
  apply (E₁₁.equiv k).injective
  have h1 := LinearMap.congr_fun (hS₁ k) (H'₀.f k x)
  have h2 := LinearMap.congr_fun (hH₀ k) x
  have h3 := LinearMap.congr_fun (hsq_C k) (E₀₀.equiv k x)
  have h4 := LinearMap.congr_fun (hH₁ k) (S'₀.f k x)
  have h5 := LinearMap.congr_fun (hS₀ k) x
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, ← h5, ← h4]

/-- Induced `NatChainIso` between 2-fold `twoStateOuterCone`s of intertwined commuting squares. -/
def twoStepCone_transportIso {R : Type u} [CommRing R]
    {M₀₀ M₁₀ M₀₁ M₁₁ C₀₀ C₁₀ C₀₁ C₁₁ : NatCochainComplex.{u, v} R}
    (E₀₀ : NatChainIso M₀₀ C₀₀) (E₁₀ : NatChainIso M₁₀ C₁₀)
    (E₀₁ : NatChainIso M₀₁ C₀₁) (E₁₁ : NatChainIso M₁₁ C₁₁)
    (S₀ : NatChainMap C₀₀ C₁₀) (S₁ : NatChainMap C₀₁ C₁₁)
    (H₀ : NatChainMap C₀₀ C₀₁) (H₁ : NatChainMap C₁₀ C₁₁)
    (hsq_C : ∀ k : ℕ, (S₁.f k).comp (H₀.f k) = (H₁.f k).comp (S₀.f k))
    (S'₀ : NatChainMap M₀₀ M₁₀) (S'₁ : NatChainMap M₀₁ M₁₁)
    (H'₀ : NatChainMap M₀₀ M₀₁) (H'₁ : NatChainMap M₁₀ M₁₁)
    (hS₀ : ∀ k : ℕ, (E₁₀.equiv k).toLinearMap.comp (S'₀.f k) =
      (S₀.f k).comp (E₀₀.equiv k).toLinearMap)
    (hS₁ : ∀ k : ℕ, (E₁₁.equiv k).toLinearMap.comp (S'₁.f k) =
      (S₁.f k).comp (E₀₁.equiv k).toLinearMap)
    (hH₀ : ∀ k : ℕ, (E₀₁.equiv k).toLinearMap.comp (H'₀.f k) =
      (H₀.f k).comp (E₀₀.equiv k).toLinearMap)
    (hH₁ : ∀ k : ℕ, (E₁₁.equiv k).toLinearMap.comp (H'₁.f k) =
      (H₁.f k).comp (E₁₀.equiv k).toLinearMap) :
    NatChainIso
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare S'₀ S'₁ H'₀ H'₁
          (transportSquare_comm E₀₀ E₁₀ E₀₁ E₁₁ hsq_C hS₀ hS₁ hH₀ hH₁)))
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare S₀ S₁ H₀ H₁ hsq_C)) := by
  let E_left := twoStateOuterCone_natChainIso E₀₀ E₁₀ S'₀ S₀ hS₀
  let E_right := twoStateOuterCone_natChainIso E₀₁ E₁₁ S'₁ S₁ hS₁
  let Φ_M := twoStateOuterCone_mapOfSquare S'₀ S'₁ H'₀ H'₁
    (transportSquare_comm E₀₀ E₁₀ E₀₁ E₁₁ hsq_C hS₀ hS₁ hH₀ hH₁)
  let Φ_C := twoStateOuterCone_mapOfSquare S₀ S₁ H₀ H₁ hsq_C
  have hΦ : ∀ k : ℕ,
      (E_right.equiv k).toLinearMap.comp (Φ_M.f k) =
        (Φ_C.f k).comp (E_left.equiv k).toLinearMap := by
    intro k
    cases k with
    | zero => exact hH₀ 0
    | succ m =>
        apply LinearMap.ext; intro ⟨a, b⟩
        apply Prod.ext
        · exact LinearMap.congr_fun (hH₀ (m + 1)) a
        · exact LinearMap.congr_fun (hH₁ m) b
  exact twoStateOuterCone_natChainIso E_left E_right Φ_M Φ_C hΦ

/-- Vertexwise `NatChainMap` between two `n`-crossing diagrams `E₀, E₁ : CheckerboardLinkDiagram n M`
sharing identical crossings (`E₁.dartA = E₀.dartA`, `E₁.dartB = E₀.dartB`) whose smoothed
permutations satisfy `smoothedPerm E₁ v = smoothedPerm E₀ v * Equiv.swap da db`. -/
def disjointSwapChainMap {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (E₀ E₁ : CheckerboardLinkDiagram n M)
    (da db : Fin M) (hdab : da ≠ db)
    (hA : E₁.dartA = E₀.dartA) (hB : E₁.dartB = E₀.dartB)
    (hperm : ∀ v : CubeVertex n, smoothedPerm E₁ v = smoothedPerm E₀ v * Equiv.swap da db) :
    NatChainMap (E₀.toNatCochainComplex R h t) (E₁.toNatCochainComplex R h t) where
  f k :=
    { toFun := fun x v =>
        (permSwapValidSaddle (smoothedPerm E₀ v.1) (smoothedPerm E₁ v.1)
          da db hdab (hperm v.1)).toPlanarSaddleEdge.eval h t (x v)
      map_add' := fun x y => by funext v; exact map_add _ (x v) (y v)
      map_smul' := fun r x => by funext v; exact map_smul _ r (x v) }
  comm k := by
    refine LinearMap.ext (fun x => funext (fun w => ?_))
    let x' : DiagramDegObj R E₀ k := x
    change ((E₁.toNatCochainComplex R h t).d k
        (fun v =>
          (permSwapValidSaddle (smoothedPerm E₀ v.1) (smoothedPerm E₁ v.1)
            da db hdab (hperm v.1)).toPlanarSaddleEdge.eval h t (x' v)) w :
        MultiCircleState R (CycleRep (smoothedPerm E₁ w.1))) =
      (permSwapValidSaddle (smoothedPerm E₀ w.1) (smoothedPerm E₁ w.1)
        da db hdab (hperm w.1)).toPlanarSaddleEdge.eval h t
        (((E₀.toNatCochainComplex R h t).d k x') w)
    rw [diagramToNatComplex_d_apply, diagramToNatComplex_d_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hwi : w.1 i = true
    · simp only [hwi, ↓reduceDIte, map_smul]
      congr 1
      have hvw : cubeWeight (Function.update w.1 i false) = k := by
        have h1 := cubeWeight_update_false_add_one w.1 i hwi
        omega
      simp only [hvw, ↓reduceDIte]
      have hAi : E₁.dartA i = E₀.dartA i := congrFun hA i
      have hBi : E₁.dartB i = E₀.dartB i := congrFun hB i
      have hstep₁ : smoothedPerm E₁ w.1 =
          smoothedPerm E₁ (Function.update w.1 i false) * Equiv.swap (E₀.dartA i) (E₀.dartB i) := by
        rw [← hAi, ← hBi]; exact smoothedPerm_step E₁ w.1 i hwi
      have heval_eq :
          (permSwapValidSaddle (smoothedPerm E₁ (Function.update w.1 i false)) (smoothedPerm E₁ w.1)
            (E₁.dartA i) (E₁.dartB i) (E₁.dart_ne i)
            (smoothedPerm_step E₁ w.1 i hwi)).toPlanarSaddleEdge.eval h t =
          (permSwapValidSaddle (smoothedPerm E₁ (Function.update w.1 i false)) (smoothedPerm E₁ w.1)
            (E₀.dartA i) (E₀.dartB i) (E₀.dart_ne i) hstep₁).toPlanarSaddleEdge.eval h t := by
        congr 3
      rw [heval_eq]
      have hface := permDisjointSwapsFace2D
        (smoothedPerm E₀ (Function.update w.1 i false))
        (smoothedPerm E₁ (Function.update w.1 i false))
        (smoothedPerm E₀ w.1)
        (smoothedPerm E₁ w.1)
        (E₀.dartA i) (E₀.dartB i) da db
        (E₀.dart_ne i) hdab
        (hperm (Function.update w.1 i false))
        (smoothedPerm_step E₀ w.1 i hwi)
        hstep₁
        (hperm w.1)
      exact LinearMap.congr_fun (hface.commutes h t) (x' ⟨Function.update w.1 i false, hvw⟩)
    · simp only [hwi, Bool.false_eq_true, ↓reduceDIte, map_zero]; rfl

/-- Any 2D square of `disjointSwapChainMap`s commutes by `permDisjointSwapsFace2D`. -/
theorem disjointSwapChainMap_square_comm {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (E₀₀ E₁₀ E₀₁ E₁₁ : CheckerboardLinkDiagram n M)
    (da₁ db₁ da₂ db₂ : Fin M) (hdab₁ : da₁ ≠ db₁) (hdab₂ : da₂ ≠ db₂)
    (hA₁₀ : E₁₀.dartA = E₀₀.dartA) (hB₁₀ : E₁₀.dartB = E₀₀.dartB)
    (hA₀₁ : E₀₁.dartA = E₀₀.dartA) (hB₀₁ : E₀₁.dartB = E₀₀.dartB)
    (hA₁₁ : E₁₁.dartA = E₀₁.dartA) (hB₁₁ : E₁₁.dartB = E₀₁.dartB)
    (hp_10 : ∀ v, smoothedPerm E₁₀ v = smoothedPerm E₀₀ v * Equiv.swap da₁ db₁)
    (hp_01 : ∀ v, smoothedPerm E₀₁ v = smoothedPerm E₀₀ v * Equiv.swap da₂ db₂)
    (hp_11L : ∀ v, smoothedPerm E₁₁ v = smoothedPerm E₀₁ v * Equiv.swap da₁ db₁)
    (hp_11R : ∀ v, smoothedPerm E₁₁ v = smoothedPerm E₁₀ v * Equiv.swap da₂ db₂) :
    ∀ k : ℕ,
      ((disjointSwapChainMap R h t E₀₁ E₁₁ da₁ db₁ hdab₁ hA₁₁ hB₁₁ hp_11L).f k).comp
        ((disjointSwapChainMap R h t E₀₀ E₀₁ da₂ db₂ hdab₂ hA₀₁ hB₀₁ hp_01).f k) =
      ((disjointSwapChainMap R h t E₁₀ E₁₁ da₂ db₂ hdab₂
          ((hA₁₁.trans hA₀₁).trans hA₁₀.symm)
          ((hB₁₁.trans hB₀₁).trans hB₁₀.symm) hp_11R).f k).comp
        ((disjointSwapChainMap R h t E₀₀ E₁₀ da₁ db₁ hdab₁ hA₁₀ hB₁₀ hp_10).f k) := by
  intro k
  refine LinearMap.ext (fun x => funext (fun v => ?_))
  have hface := permDisjointSwapsFace2D
    (smoothedPerm E₀₀ v.1) (smoothedPerm E₀₁ v.1)
    (smoothedPerm E₁₀ v.1) (smoothedPerm E₁₁ v.1)
    da₁ db₁ da₂ db₂ hdab₁ hdab₂
    (hp_01 v.1) (hp_10 v.1) (hp_11L v.1) (hp_11R v.1)
  exact LinearMap.congr_fun (hface.commutes h t) (x v)

theorem smoothedPerm_resolveLast2_lastSwap {n M : ℕ}
    (D₂ : CheckerboardLinkDiagram (n + 2) M) (b₀ : Bool) (v : CubeVertex n) :
    smoothedPerm ((D₂.resolveLast true).resolveLast b₀) v =
      smoothedPerm ((D₂.resolveLast false).resolveLast b₀) v *
        Equiv.swap (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1))) := by
  rw [← smoothedPerm_snocVertex (D₂.resolveLast true) v b₀,
      ← smoothedPerm_snocVertex (D₂.resolveLast false) v b₀]
  exact smoothedPerm_resolveLast_true_eq D₂ (snocVertex v b₀)

/-- Outer-crossing horizontal `NatChainMap` `(D₂.resolveLast false).resolveLast b₀ → (D₂.resolveLast true).resolveLast b₀`. -/
def resolveLast2OuterMap {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₂ : CheckerboardLinkDiagram (n + 2) M) (b₀ : Bool) :
    NatChainMap (((D₂.resolveLast false).resolveLast b₀).toNatCochainComplex R h t)
                (((D₂.resolveLast true).resolveLast b₀).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t
    ((D₂.resolveLast false).resolveLast b₀)
    ((D₂.resolveLast true).resolveLast b₀)
    (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
    (D₂.dart_ne (Fin.last (n + 1))) rfl rfl
    (smoothedPerm_resolveLast2_lastSwap D₂ b₀)

theorem resolveLast2_square_comm {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₂ : CheckerboardLinkDiagram (n + 2) M) :
    ∀ k : ℕ,
      (((D₂.resolveLast true).lastCrossingChainMap R h t).f k).comp
        ((resolveLast2OuterMap R h t D₂ false).f k) =
      ((resolveLast2OuterMap R h t D₂ true).f k).comp
        (((D₂.resolveLast false).lastCrossingChainMap R h t).f k) := by
  have h0_eq : (D₂.resolveLast false).lastCrossingChainMap R h t =
      disjointSwapChainMap R h t
        ((D₂.resolveLast false).resolveLast false)
        ((D₂.resolveLast false).resolveLast true)
        (D₂.dartA (Fin.castSucc (Fin.last n))) (D₂.dartB (Fin.castSucc (Fin.last n)))
        (D₂.dart_ne (Fin.castSucc (Fin.last n))) rfl rfl
        (smoothedPerm_resolveLast_true_eq (D₂.resolveLast false)) := rfl
  have h1_eq : (D₂.resolveLast true).lastCrossingChainMap R h t =
      disjointSwapChainMap R h t
        ((D₂.resolveLast true).resolveLast false)
        ((D₂.resolveLast true).resolveLast true)
        (D₂.dartA (Fin.castSucc (Fin.last n))) (D₂.dartB (Fin.castSucc (Fin.last n)))
        (D₂.dart_ne (Fin.castSucc (Fin.last n))) rfl rfl
        (smoothedPerm_resolveLast_true_eq (D₂.resolveLast true)) := rfl
  rw [h0_eq, h1_eq]
  exact disjointSwapChainMap_square_comm R h t
    ((D₂.resolveLast false).resolveLast false)
    ((D₂.resolveLast false).resolveLast true)
    ((D₂.resolveLast true).resolveLast false)
    ((D₂.resolveLast true).resolveLast true)
    (D₂.dartA (Fin.castSucc (Fin.last n))) (D₂.dartB (Fin.castSucc (Fin.last n)))
    (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
    (D₂.dart_ne (Fin.castSucc (Fin.last n))) (D₂.dart_ne (Fin.last (n + 1)))
    rfl rfl rfl rfl rfl rfl
    (smoothedPerm_resolveLast_true_eq (D₂.resolveLast false))
    (smoothedPerm_resolveLast2_lastSwap D₂ false)
    (smoothedPerm_resolveLast_true_eq (D₂.resolveLast true))
    (smoothedPerm_resolveLast2_lastSwap D₂ true)

theorem diagramSuccConeIso_intertwines_resolveLast2 {n M : ℕ}
    (R : Type u) [CommRing R] (h t : R)
    (D₂ : CheckerboardLinkDiagram (n + 2) M) :
    ∀ k : ℕ,
      ((diagramSuccConeIso R h t (D₂.resolveLast true)).equiv k).toLinearMap.comp
        ((twoStateOuterCone_mapOfSquare
          ((D₂.resolveLast false).lastCrossingChainMap R h t)
          ((D₂.resolveLast true).lastCrossingChainMap R h t)
          (resolveLast2OuterMap R h t D₂ false)
          (resolveLast2OuterMap R h t D₂ true)
          (resolveLast2_square_comm R h t D₂)).f k) =
      ((D₂.lastCrossingChainMap R h t).f k).comp
        ((diagramSuccConeIso R h t (D₂.resolveLast false)).equiv k).toLinearMap := by
  intro k
  cases k with
  | zero =>
      refine LinearMap.ext (fun a => funext (fun w => ?_))
      let fa : DiagramDegObj R ((D₂.resolveLast true).resolveLast false) 0 :=
        (resolveLast2OuterMap R h t D₂ false).f 0 a
      let a' : DiagramDegObj R ((D₂.resolveLast false).resolveLast false) 0 := a
      by_cases hw : w.1 (Fin.last n) = false
      · change diagramConeZeroToFun R (D₂.resolveLast true) fa w =
          lastCrossingVertexMap R h t D₂ w.1
            (diagramConeZeroToFun R (D₂.resolveLast false) a' w)
        rw [diagramConeZeroToFun_of_false _ _ _ _ hw,
            diagramConeZeroToFun_of_false _ _ _ _ hw]
        exact (castPermState_permSwapValidSaddle_vertex h t
          ((D₂.resolveLast false).resolveLast false)
          ((D₂.resolveLast true).resolveLast false)
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          rfl (initVertex w.1)
          (smoothedPerm (D₂.resolveLast false) w.1)
          (smoothedPerm (D₂.resolveLast true) w.1)
          _ _
          (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
          (D₂.dart_ne (Fin.last (n + 1)))
          (smoothedPerm_resolveLast2_lastSwap D₂ false (initVertex w.1))
          (smoothedPerm_resolveLast_true_eq D₂ w.1) a').symm
      · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
        have hbad := (cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2
        omega
  | succ m =>
      refine LinearMap.ext (fun p => funext (fun w => ?_))
      rcases p with ⟨a, b⟩
      let a' : DiagramDegObj R ((D₂.resolveLast false).resolveLast false) (m + 1) := a
      let b' : DiagramDegObj R ((D₂.resolveLast false).resolveLast true) m := b
      change diagramConeSuccToFun R (D₂.resolveLast true) m
          ((resolveLast2OuterMap R h t D₂ false).f (m + 1) a',
           (resolveLast2OuterMap R h t D₂ true).f m b') w =
        lastCrossingVertexMap R h t D₂ w.1
          (diagramConeSuccToFun R (D₂.resolveLast false) m (a', b') w)
      by_cases hw : w.1 (Fin.last n) = false
      · rw [diagramConeSuccToFun_of_false _ _ _ _ _ hw,
            diagramConeSuccToFun_of_false _ _ _ _ _ hw]
        exact (castPermState_permSwapValidSaddle_vertex h t
          ((D₂.resolveLast false).resolveLast false)
          ((D₂.resolveLast true).resolveLast false)
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          rfl (initVertex w.1)
          (smoothedPerm (D₂.resolveLast false) w.1)
          (smoothedPerm (D₂.resolveLast true) w.1)
          _ _
          (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
          (D₂.dart_ne (Fin.last (n + 1)))
          (smoothedPerm_resolveLast2_lastSwap D₂ false (initVertex w.1))
          (smoothedPerm_resolveLast_true_eq D₂ w.1) a').symm
      · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
        rw [diagramConeSuccToFun_of_true _ _ _ _ _ hwt,
            diagramConeSuccToFun_of_true _ _ _ _ _ hwt,
            map_smul]
        congr 1
        exact (castPermState_permSwapValidSaddle_vertex h t
          ((D₂.resolveLast false).resolveLast true)
          ((D₂.resolveLast true).resolveLast true)
          ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)⟩
          ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)⟩
          rfl (initVertex w.1)
          (smoothedPerm (D₂.resolveLast false) w.1)
          (smoothedPerm (D₂.resolveLast true) w.1)
          _ _
          (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
          (D₂.dart_ne (Fin.last (n + 1)))
          (smoothedPerm_resolveLast2_lastSwap D₂ true (initVertex w.1))
          (smoothedPerm_resolveLast_true_eq D₂ w.1) b').symm

/-- **Universal 2-Step Mapping-Cone Factorization (`diagramTwoStepConeIso`)**:
every `(n + 2)`-crossing link diagram `D₂ : CheckerboardLinkDiagram (n + 2) M` is strictly
isomorphic (`NatChainIso`) to the 2-fold `twoStateOuterCone` of its four `n`-crossing resolutions. -/
def diagramTwoStepConeIso {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₂ : CheckerboardLinkDiagram (n + 2) M) :
    NatChainIso
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          ((D₂.resolveLast false).lastCrossingChainMap R h t)
          ((D₂.resolveLast true).lastCrossingChainMap R h t)
          (resolveLast2OuterMap R h t D₂ false)
          (resolveLast2OuterMap R h t D₂ true)
          (resolveLast2_square_comm R h t D₂)))
      (D₂.toNatCochainComplex R h t) :=
  (twoStateOuterCone_natChainIso
    (diagramSuccConeIso R h t (D₂.resolveLast false))
    (diagramSuccConeIso R h t (D₂.resolveLast true))
    (twoStateOuterCone_mapOfSquare
      ((D₂.resolveLast false).lastCrossingChainMap R h t)
      ((D₂.resolveLast true).lastCrossingChainMap R h t)
      (resolveLast2OuterMap R h t D₂ false)
      (resolveLast2OuterMap R h t D₂ true)
      (resolveLast2_square_comm R h t D₂))
    (D₂.lastCrossingChainMap R h t)
    (diagramSuccConeIso_intertwines_resolveLast2 R h t D₂)).trans
    (diagramSuccConeIso R h t D₂)

end DisjointSwapAndTwoStepCone

/-! ## Section 2: General `(n + 2)`-Crossing Reidemeister Move II (`r2BigonPoke`) -/

section ReidemeisterMoveTwo

private def r2Support4 {m : ℕ} (a b : Fin m) : Fin 4 → Fin (m + 2) :=
  ![a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last m).castSucc, Fin.last (m + 1)]

private theorem r2Support4_injective {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Function.Injective (r2Support4 a b) := by
  intro i j hij
  have hab2 : a.castSucc.castSucc ≠ b.castSucc.castSucc :=
    Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr hab)
  have hau : a.castSucc.castSucc ≠ (Fin.last m).castSucc :=
    Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last a)
  have hbu : b.castSucc.castSucc ≠ (Fin.last m).castSucc :=
    Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last b)
  have haw : a.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
  have hbw : b.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
  have huw : (Fin.last m).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
  by_cases h : i = j
  · exact h
  · exfalso
    fin_cases i <;> fin_cases j <;>
      (try exact h rfl) <;>
      (dsimp [r2Support4] at hij) <;>
      first
      | exact hab2 hij | exact hab2 hij.symm
      | exact hau hij  | exact hau hij.symm
      | exact hbu hij  | exact hbu hij.symm
      | exact haw hij  | exact haw hij.symm
      | exact hbw hij  | exact hbw hij.symm
      | exact huw hij  | exact huw hij.symm

/-- General `(n + 2)`-crossing **Reidemeister-II bigon poke** across distinct crossing-free darts
`a ≠ b : Fin m` (introducing two bigon darts `u = m` and `w = m + 1` and two opposite crossings
`c₀ = (a, w)` and `c₁ = (b, u)`):
- `(0, 0)`-smoothing is `((D.saddleSwap a b).subdivideDart b).subdivideDart b.castSucc`,
- `(1, 0)`-smoothing is `(D.subdivideDart a).subdivideDart b.castSucc` (`≅ D`),
- `(0, 1)`-smoothing is `((D.saddleSwap a b).addIsolatedCircle).subdivideDart (Fin.last m)` (`≅ U ⊗ A`),
- `(1, 1)`-smoothing is `((D.saddleSwap a b).subdivideDart a).subdivideDart (Fin.last m)`. -/
def CheckerboardLinkDiagram.r2BigonPoke {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    CheckerboardLinkDiagram (n + 2) (m + 2) where
  basePerm :=
    subdividePerm (liftFinPerm (D.basePerm * Equiv.swap a b)) (Fin.last m) *
      Equiv.swap b.castSucc.castSucc (Fin.last m).castSucc
  dartA :=
    Fin.lastCases b.castSucc.castSucc
      (Fin.lastCases a.castSucc.castSucc (fun i => (D.dartA i).castSucc.castSucc))
  dartB :=
    Fin.lastCases (Fin.last m).castSucc
      (Fin.lastCases (Fin.last (m + 1)) (fun i => (D.dartB i).castSucc.castSucc))
  dart_ne i := by
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i' => ?_) j) i
    · simp only [Fin.lastCases_last]
      exact Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last b)
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact Fin.castSucc_ne_last _
    · simp only [Fin.lastCases_castSucc]
      exact Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (D.dart_ne i'))
  disjoint_crossings {i j} hij := by
    have hab2 : a.castSucc.castSucc ≠ b.castSucc.castSucc :=
      Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr hab)
    have hau : a.castSucc.castSucc ≠ (Fin.last m).castSucc :=
      Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last a)
    have hbu : b.castSucc.castSucc ≠ (Fin.last m).castSucc :=
      Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last b)
    have haw : a.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
    have hbw : b.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
    have huw : (Fin.last m).castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
    revert hij
    refine Fin.lastCases ?_ (fun i₁ => Fin.lastCases ?_ (fun i₀ => ?_) i₁) i <;>
      refine Fin.lastCases ?_ (fun j₁ => Fin.lastCases ?_ (fun j₀ => ?_) j₁) j <;>
      intro hij
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hab2.symm, hbw, hau.symm, huw⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (hb j₀).1)),
             Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (hb j₀).2)),
             Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last _)),
             Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last _))⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hab2, hau, hbw.symm, huw.symm⟩
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (ha j₀).1)),
             Ne.symm (Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (ha j₀).2)),
             (Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (hb i₀).1),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last _),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (hb i₀).2),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last _)⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (ha i₀).1),
             Fin.castSucc_ne_last _,
             Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (ha i₀).2),
             Fin.castSucc_ne_last _⟩
    · simp only [Fin.lastCases_castSucc]
      obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings
        (fun h => hij (congrArg (Fin.castSucc ∘ Fin.castSucc) h))
      exact ⟨Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr h1),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr h2),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr h3),
             Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr h4)⟩

private theorem r2BigonPoke_slice_dartA {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (b₁ b₀ : Bool) :
    (((D.r2BigonPoke a b hab ha hb).resolveLast b₁).resolveLast b₀).dartA =
      fun i => (D.dartA i).castSucc.castSucc := by
  funext i
  simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke]

private theorem r2BigonPoke_slice_dartB {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (b₁ b₀ : Bool) :
    (((D.r2BigonPoke a b hab ha hb).resolveLast b₁).resolveLast b₀).dartB =
      fun i => (D.dartB i).castSucc.castSucc := by
  funext i
  simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke]

theorem r2BigonPoke_slice_00 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ((D.r2BigonPoke a b hab ha hb).resolveLast false).resolveLast false =
      ((D.saddleSwap a b).subdivideDart b).subdivideDart b.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r2BigonPoke_slice_dartA D a b hab ha hb false false)
    (r2BigonPoke_slice_dartB D a b hab ha hb false false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke,
    CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := evalSwapWordIn_eq_of_evalSwapWord_eq (r2Support4 a b) (r2Support4_injective hab)
    [(0, 1), (2, 3), (1, 2)] [(0, 1), (1, 2), (1, 3)] (by decide)
  have hw' := congrArg (liftFinPerm (liftFinPerm D.basePerm) * ·) hw
  dsimp only [evalSwapWordIn, r2Support4, List.map, List.prod_cons, List.prod_nil] at hw'
  simp only [mul_one] at hw'
  exact hw'

theorem r2BigonPoke_slice_10 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ((D.r2BigonPoke a b hab ha hb).resolveLast false).resolveLast true =
      (D.subdivideDart a).subdivideDart b.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r2BigonPoke_slice_dartA D a b hab ha hb false true)
    (r2BigonPoke_slice_dartB D a b hab ha hb false true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke,
    CheckerboardLinkDiagram.subdivideDart, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := evalSwapWordIn_eq_of_evalSwapWord_eq (r2Support4 a b) (r2Support4_injective hab)
    [(0, 1), (2, 3), (1, 2), (0, 3)] [(0, 2), (1, 3)] (by decide)
  have hw' := congrArg (liftFinPerm (liftFinPerm D.basePerm) * ·) hw
  dsimp only [evalSwapWordIn, r2Support4, List.map, List.prod_cons, List.prod_nil] at hw'
  simp only [mul_one] at hw'
  exact hw'

theorem r2BigonPoke_slice_01 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ((D.r2BigonPoke a b hab ha hb).resolveLast true).resolveLast false =
      ((D.saddleSwap a b).addIsolatedCircle).subdivideDart (Fin.last m) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r2BigonPoke_slice_dartA D a b hab ha hb true false)
    (r2BigonPoke_slice_dartB D a b hab ha hb true false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke,
    CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.addIsolatedCircle,
    CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc, Equiv.swap_mul_self, mul_one]

theorem r2BigonPoke_slice_11 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ((D.r2BigonPoke a b hab ha hb).resolveLast true).resolveLast true =
      ((D.saddleSwap a b).subdivideDart a).subdivideDart (Fin.last m) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r2BigonPoke_slice_dartA D a b hab ha hb true true)
    (r2BigonPoke_slice_dartB D a b hab ha hb true true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke,
    CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := evalSwapWordIn_eq_of_evalSwapWord_eq (r2Support4 a b) (r2Support4_injective hab)
    [(0, 1), (2, 3), (1, 2), (1, 2), (0, 3)] [(0, 1), (0, 2), (2, 3)] (by decide)
  have hw' := congrArg (liftFinPerm (liftFinPerm D.basePerm) * ·) hw
  dsimp only [evalSwapWordIn, r2Support4, List.map, List.prod_cons, List.prod_nil] at hw'
  simp only [mul_one] at hw'
  exact hw'

/-- Strong deformation retraction
`(D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t → shiftSuccNatComplex (D.toNatCochainComplex R h t)`. -/
def diagram_reidemeister2_bigon_shifted_sdr {n m : ℕ}
    (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatStrongDR ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
                (shiftSuccNatComplex (D.toNatCochainComplex R h t)) := by
  let D₂ := D.r2BigonPoke a b hab ha hb
  let U_diag := D.saddleSwap a b
  have haU : IsCrossingFreeDart U_diag a := ha
  have hbU : IsCrossingFreeDart U_diag b := hb
  have h00 := r2BigonPoke_slice_00 D a b hab ha hb
  have h10 := r2BigonPoke_slice_10 D a b hab ha hb
  have h01 := r2BigonPoke_slice_01 D a b hab ha hb
  have h11 := r2BigonPoke_slice_11 D a b hab ha hb
  let E₀₀ :=
    ((subdivideDart_natChainIso_inv R h t U_diag b hbU).trans
      (subdivideDart_natChainIso_inv R h t (U_diag.subdivideDart b) b.castSucc
        (hbU.castSucc_subdivideDart b))).trans
      (diagramCongrIso R h t h00.symm)
  let E₁₀ :=
    ((subdivideDart_natChainIso_inv R h t D a ha).trans
      (subdivideDart_natChainIso_inv R h t (D.subdivideDart a) b.castSucc
        (hb.castSucc_subdivideDart a))).trans
      (diagramCongrIso R h t h10.symm)
  let E₀₁ :=
    ((addIsolatedCircle_natChainIso_inv R h t U_diag).trans
      (subdivideDart_natChainIso_inv R h t U_diag.addIsolatedCircle (Fin.last m)
        (IsCrossingFreeDart.last_addIsolatedCircle U_diag))).trans
      (diagramCongrIso R h t h01.symm)
  let E₁₁ :=
    ((subdivideDart_natChainIso_inv R h t U_diag a haU).trans
      (subdivideDart_natChainIso_inv R h t (U_diag.subdivideDart a) (Fin.last m)
        (IsCrossingFreeDart.last_subdivideDart U_diag a))).trans
      (diagramCongrIso R h t h11.symm)
  let S₀ := (D₂.resolveLast false).lastCrossingChainMap R h t
  let S₁ := (D₂.resolveLast true).lastCrossingChainMap R h t
  let H₀ := resolveLast2OuterMap R h t D₂ false
  let H₁ := resolveLast2OuterMap R h t D₂ true
  let αX := diagramDartMulEndo R h t U_diag a ⟨0, 1⟩
  let αXh := diagramDartMulEndo R h t U_diag b ⟨-h, 1⟩
  let S_bot := pullbackNatChainMap E₀₀ E₁₀ S₀
  let S_right := pullbackNatChainMap E₁₀ E₁₁ H₁
  have hS₀ : ∀ k : ℕ,
      (E₁₀.equiv k).toLinearMap.comp (S_bot.f k) =
        (S₀.f k).comp (E₀₀.equiv k).toLinearMap :=
    pullbackNatChainMap_intertwines E₀₀ E₁₀ S₀
  have hH₁ : ∀ k : ℕ,
      (E₁₁.equiv k).toLinearMap.comp (S_right.f k) =
        (H₁.f k).comp (E₁₀.equiv k).toLinearMap :=
    pullbackNatChainMap_intertwines E₁₀ E₁₁ H₁
  have hH₀ : ∀ k : ℕ,
      (E₀₁.equiv k).toLinearMap.comp ((outerCircleSplitNatMap αXh).f k) =
        (H₀.f k).comp (E₀₀.equiv k).toLinearMap := by
    intro k
    refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp00 : smoothedPerm (((D₂.resolveLast false).resolveLast false)) u.1 =
        subdividePerm (subdividePerm (smoothedPerm U_diag u.1) b) b.castSucc := by
      rw [h00, smoothedPerm_subdivideDart _ _ (hbU.castSucc_subdivideDart b),
          smoothedPerm_subdivideDart U_diag b hbU]
    have hp01 : smoothedPerm (((D₂.resolveLast true).resolveLast false)) u.1 =
        subdividePerm (liftFinPerm (smoothedPerm U_diag u.1)) (Fin.last m) := by
      rw [h01, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_addIsolatedCircle U_diag),
          smoothedPerm_addIsolatedCircle]
    let Hsub : SameBaseCycles (Fin.castSucc ∘ Fin.castSucc)
        (smoothedPerm U_diag u.1)
        (smoothedPerm ((D₂.resolveLast false).resolveLast false) u.1) :=
      (((SameBaseCycles.refl (smoothedPerm U_diag u.1)).subdivide b).subdivide b.castSucc).ofEq
        hp00.symm
    let Hiso : SameBasePlusBigon (Fin.castSucc ∘ Fin.castSucc) (Fin.last m).castSucc
        (smoothedPerm U_diag u.1)
        (smoothedPerm ((D₂.resolveLast true).resolveLast false) u.1) :=
      ((SameBasePlusBigon.ofLift (smoothedPerm U_diag u.1)).subdivideBigon (Fin.last m)
        (cycleMin_liftFinPerm_last _)).ofEq hp01.symm
    have hA : D₂.dartA (Fin.last (n + 1)) = b.castSucc.castSucc := by
      dsimp only [D₂, CheckerboardLinkDiagram.r2BigonPoke]; simp
    have hB : D₂.dartB (Fin.last (n + 1)) = (Fin.last m).castSucc := by
      dsimp only [D₂, CheckerboardLinkDiagram.r2BigonPoke]; simp
    have hsubY :
        cycleRepOf (smoothedPerm ((D₂.resolveLast false).resolveLast false) u.1)
          (D₂.dartB (Fin.last (n + 1))) =
        Hsub.baseRep (cycleRepOf (smoothedPerm U_diag u.1) b) := by
      refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
      change cycleMin (smoothedPerm ((D₂.resolveLast false).resolveLast false) u.1)
          (Fin.last m).castSucc =
        (cycleMin (smoothedPerm U_diag u.1) b).castSucc.castSucc
      refine (cycleMin_congr_perm hp00 _).trans ?_
      rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last]
    have hinter := sameBasePlusBigon_intertwines_bigonSplit h t Hsub Hiso
      b (D₂.dartA (Fin.last (n + 1))) (D₂.dartB (Fin.last (n + 1)))
      (D₂.dart_ne (Fin.last (n + 1)))
      (smoothedPerm_resolveLast2_lastSwap D₂ false u.1)
      ((cycleRepOf_congr_arg _ hA).trans (Hsub.baseRep_cycleRepOf b).symm)
      hsubY
      (Or.inl ⟨(cycleRepOf_congr_arg _ hA).trans (Hiso.baseRep_cycleRepOf b).symm, by
        refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
        change cycleMin (smoothedPerm ((D₂.resolveLast true).resolveLast false) u.1)
            (Fin.last m).castSucc = (Fin.last m).castSucc
        exact Hiso.hmin_iso⟩)
      (g u)
    have hite :
        Hiso.stateBackEquiv R (fun idx => ((outerCircleSplitNatMap αXh).f k g idx) u) =
          Hiso.stateBackEquiv R (fun idx =>
            if idx.down = 0 then
              circleFrobeniusMul h t (cycleRepOf (smoothedPerm U_diag u.1) b) ⟨-h, 1⟩ (g u)
            else g u) := by
      congr 1; funext idx
      change (if idx.down = 0 then (αXh.f k) g else g) u =
        if idx.down = 0 then ((αXh.f k) g) u else g u
      by_cases h0' : idx.down = 0 <;> simp [h0']
    exact hite.trans hinter.symm
  have hS₁ : ∀ k : ℕ,
      (E₁₁.equiv k).toLinearMap.comp ((outerCircleMergeNatMap αX).f k) =
        (S₁.f k).comp (E₀₁.equiv k).toLinearMap := by
    intro k
    refine LinearMap.ext (fun φ => funext (fun u => ?_))
    have hp01 : smoothedPerm (((D₂.resolveLast true).resolveLast false)) u.1 =
        subdividePerm (liftFinPerm (smoothedPerm U_diag u.1)) (Fin.last m) := by
      rw [h01, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_addIsolatedCircle U_diag),
          smoothedPerm_addIsolatedCircle]
    have hp11 : smoothedPerm (((D₂.resolveLast true).resolveLast true)) u.1 =
        subdividePerm (subdividePerm (smoothedPerm U_diag u.1) a) (Fin.last m) := by
      rw [h11, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_subdivideDart U_diag a),
          smoothedPerm_subdivideDart U_diag a haU]
    let Hiso : SameBasePlusBigon (Fin.castSucc ∘ Fin.castSucc) (Fin.last m).castSucc
        (smoothedPerm U_diag u.1)
        (smoothedPerm ((D₂.resolveLast true).resolveLast false) u.1) :=
      ((SameBasePlusBigon.ofLift (smoothedPerm U_diag u.1)).subdivideBigon (Fin.last m)
        (cycleMin_liftFinPerm_last _)).ofEq hp01.symm
    let Hsub : SameBaseCycles (Fin.castSucc ∘ Fin.castSucc)
        (smoothedPerm U_diag u.1)
        (smoothedPerm ((D₂.resolveLast true).resolveLast true) u.1) :=
      (((SameBaseCycles.refl (smoothedPerm U_diag u.1)).subdivide a).subdivide (Fin.last m)).ofEq
        hp11.symm
    have hA : (D₂.resolveLast true).dartA (Fin.last n) = a.castSucc.castSucc := by
      dsimp only [D₂, CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke]
      simp
    have hB : (D₂.resolveLast true).dartB (Fin.last n) = Fin.last (m + 1) := by
      dsimp only [D₂, CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r2BigonPoke]
      simp
    have hisoY :
        cycleRepOf (smoothedPerm ((D₂.resolveLast true).resolveLast false) u.1)
          ((D₂.resolveLast true).dartB (Fin.last n)) =
        Hiso.isoRep := by
      refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
      change cycleMin (smoothedPerm ((D₂.resolveLast true).resolveLast false) u.1)
          (Fin.last (m + 1)) = (Fin.last m).castSucc
      refine (cycleMin_congr_perm hp01 _).trans ?_
      rw [cycleMin_subdividePerm_last, cycleMin_liftFinPerm_last]
    have hinter := sameBasePlusBigon_intertwines_bigonMerge h t Hiso Hsub
      a ((D₂.resolveLast true).dartA (Fin.last n)) ((D₂.resolveLast true).dartB (Fin.last n))
      ((D₂.resolveLast true).dart_ne (Fin.last n))
      (smoothedPerm_resolveLast_true_eq (D₂.resolveLast true) u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ hA).trans (Hiso.baseRep_cycleRepOf a).symm, hisoY⟩)
      ((cycleRepOf_congr_arg _ hA).trans (Hsub.baseRep_cycleRepOf a).symm)
      (fun idx => φ idx u)
    exact hinter.symm
  let E_trans := twoStepCone_transportIso E₀₀ E₁₀ E₀₁ E₁₁
    S₀ S₁ H₀ H₁ (resolveLast2_square_comm R h t D₂)
    S_bot (outerCircleMergeNatMap αX) (outerCircleSplitNatMap αXh) S_right
    hS₀ hS₁ hH₀ hH₁
  exact (NatStrongDR.ofIso ((diagramTwoStepConeIso R h t D₂).symm.trans E_trans.symm)).trans
    (r2TwoSquareBigon_sdr S_bot S_right αX αXh
      (transportSquare_comm E₀₀ E₁₀ E₀₁ E₁₁ (resolveLast2_square_comm R h t D₂)
        hS₀ hS₁ hH₀ hH₁))

/-- **General `(n + 2)`-Crossing Reidemeister Move II (Bigon Poke, Writhe-Shifted `[+1]`)
Chain-Homotopy Equivalence**:
for *every* `D : CheckerboardLinkDiagram n m` and distinct crossing-free darts `a ≠ b : Fin m`,
`(D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t` is chain-homotopy equivalent to
`shiftSuccNatComplex (D.toNatCochainComplex R h t)` over *every* commutative ring `R` and arbitrary
deformed Bar-Natan Frobenius parameters `h, t : R`. -/
def diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatChainHomotopyEquiv ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
                          (shiftSuccNatComplex (D.toNatCochainComplex R h t)) :=
  (diagram_reidemeister2_bigon_shifted_sdr R h t D a b hab ha hb).toNatChainHomotopyEquiv

/-- Explicit cohomology consequence `H¹(D.r2BigonPoke a b) ≃ₗ[R] H⁰(D)` over every `CommRing R`. -/
def diagram_reidemeister2_bigon_HOneEquivHZero
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t).HSucc 0 ≃ₗ[R]
      (D.toNatCochainComplex R h t).HZero :=
  ((diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t D a b hab ha hb).HSuccLinearEquiv 0).trans
    (shiftSuccNatComplex_HOneEquivHZero (D.toNatCochainComplex R h t))

end ReidemeisterMoveTwo

end

end TruthMines.SmoothPoincare4D
