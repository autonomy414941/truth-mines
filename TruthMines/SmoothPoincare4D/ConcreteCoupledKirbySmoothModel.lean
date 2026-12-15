/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.InfiniteLasagnaSubfunctorAndKirbyRealization

/-!
# Pillar XXIII-C — Concrete `C^∞` Realization of the Coupled Kirby Handlebody Bridge & Connected-Closure Sharpness

Compact micro-module (~295 lines) establishing concrete non-vacuity and surgical sharpness for
`CoupledKirbySmoothRealizationBridge`:

1. **Monoidal `B⁴` Idempotence Audit & `monoidalMultiComponentSmooth4Family`**:
   - Proves `emptyKirbyB4.bdySum emptyKirbyB4 = emptyKirbyB4`, so any monoidal `realizeHandlebody`
     forces `fam.bdySum fam.B4 fam.B4 = fam.B4` (which `multiComponentSmooth4Family` violates).
   - Upgrades `MultiComponentBall4` with unit-preserving `monoidalBdySum` (`.sphere4` as strict
     two-sided unit) over genuine Hausdorff `C^∞` 4-manifolds (`multiComponentClose4`).
2. **Exact Two-Half Factorization (`CoupledKirbyHandlebodyFunctorBridge`) & Infinite-Dimensional
   `C^∞` Instantiations (`det = -1` Hopf Plumbing & `12 × 12` `det = 1` Marked-Exterior Gram)**:
   - Factors `CoupledKirbySmoothRealizationBridge` into `CoupledKirbyHandlebodyFunctorBridge` +
     `unimodular_closure_homotopy_sphere`, and unconditionally inhabits the handlebody-functor half
     inside the infinite-dimensional `polynomialTowerUnboundedPackage` for both unimodular seeds.
3. **`ConnectedSpace` Surgery-Closure Sharpness (`multiBallManifold4D_not_homotopyEquiv_sphere4`)**:
   - Proves `IsEmpty (ContinuousMap.HomotopyEquiv (multiBallManifold4D d) (StandardSphere 4))` for
     every `d ≥ 2`, isolating connected smooth 4D 2-handle surgery closure as the exact remaining
     geometric hypothesis separating `CoupledKirbyHandlebodyFunctorBridge` from `ExoticFourSphere`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

/-! ## Section 1: Monoidal `B⁴` Idempotence Audit & `monoidalMultiComponentSmooth4Family` -/

/-- `emptyKirbyB4` is strictly idempotent under `Kirby4DHandlebodyDiagram.bdySum`. -/
theorem emptyKirbyB4_bdySum_self : emptyKirbyB4.bdySum emptyKirbyB4 = emptyKirbyB4 := by
  dsimp [Kirby4DHandlebodyDiagram.bdySum, emptyKirbyB4]
  congr 1
  · cases hd : emptyCheckerboardDiagram.disjointUnion emptyCheckerboardDiagram with
    | mk bp dA dB dne hdisj =>
      have hbp : bp = 1 := Equiv.ext fun x => Fin.elim0 x
      have hdA : dA = emptyCheckerboardDiagram.dartA := funext fun i => Fin.elim0 i
      have hdB : dB = emptyCheckerboardDiagram.dartB := funext fun i => Fin.elim0 i
      subst hbp; subst hdA; subst hdB; rfl
  · cases hp : emptyKirbyPresentation.bdySum emptyKirbyPresentation with
    | mk wr fr lk hdiag hsymm =>
      have hwr : wr = emptyKirbyPresentation.writhe := funext fun i => Fin.elim0 i
      have hfr : fr = emptyKirbyPresentation.framing := funext fun i => Fin.elim0 i
      have hlk : lk = emptyKirbyPresentation.linking := Matrix.ext fun i _ => Fin.elim0 i
      subst hwr; subst hfr; subst hlk; rfl

/-- Any monoidal handlebody realization `realize : Kirby4DHandlebodyDiagram → Ball4` mapping
`emptyKirbyB4 ↦ fam.B4` and `bdySum ↦ fam.bdySum` forces `fam.bdySum fam.B4 fam.B4 = fam.B4`. -/
theorem monoidalRealize_forces_bdySum_B4_idempotent
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    (realize : Kirby4DHandlebodyDiagram → Ball4)
    (hB4 : realize emptyKirbyB4 = fam.B4)
    (hsum : ∀ K₁ K₂, realize (K₁.bdySum K₂) = fam.bdySum (realize K₁) (realize K₂)) :
    fam.bdySum fam.B4 fam.B4 = fam.B4 := by
  rw [← hB4, ← hsum emptyKirbyB4 emptyKirbyB4, emptyKirbyB4_bdySum_self]

theorem multiComponentSmooth4Family_not_bdySum_B4_idempotent :
    multiComponentSmooth4Family.bdySum multiComponentSmooth4Family.B4
      multiComponentSmooth4Family.B4 ≠ multiComponentSmooth4Family.B4 := by
  dsimp [multiComponentSmooth4Family]; intro h; nomatch h

/-- Strict commutative-monoid boundary sum on `MultiComponentBall4` with two-sided identity `.sphere4`. -/
def monoidalBdySum : MultiComponentBall4 → MultiComponentBall4 → MultiComponentBall4
  | .sphere4, v => v
  | .balls d₁ h₁, .sphere4 => .balls d₁ h₁
  | .balls d₁ h₁, .balls d₂ h₂ => .balls (d₁ * d₂) (Nat.mul_le_mul h₁ h₂)

theorem monoidalBdySum_numComp (u v : MultiComponentBall4) :
    (monoidalBdySum u v).numComp = u.numComp * v.numComp := by
  cases u <;> cases v <;> simp [monoidalBdySum, MultiComponentBall4.numComp]

/-- Genuine Hausdorff `C^∞` 4-manifold family on `MultiComponentBall4` with strict monoidal `B4`. -/
noncomputable def monoidalMultiComponentSmooth4Family :
    SmoothClosed4ManifoldFamily MultiComponentBall4 where
  B4 := .sphere4
  bdySum := monoidalBdySum
  close4 := multiComponentClose4
  close4B4Diffeo := standardSphere4DiffeomorphRefl

noncomputable def monoidalLocConstSmoothLasagnaPackage (k : Type*) [Field k] :
    SmoothLasagnaFunctorPackage k monoidalMultiComponentSmooth4Family where
  H := MultiComponentClose4H k
  instAddCommGroup u := instAddCommGroupLocConst4D k (multiComponentClose4 u)
  instModule u := instModuleLocConst4D k (multiComponentClose4 u)
  instFinite u := instFiniteLocConstMultiComponent k u
  mapDiffeo {u v} φ := @locConstMapDiffeo k _ (multiComponentClose4 u) (multiComponentClose4 v)
    (instTopMultiComponentClose4 u) (instChartMultiComponentClose4 u)
    (instTopMultiComponentClose4 v) (instChartMultiComponentClose4 v) φ
  mapDiffeo_refl _ := LinearEquiv.ext (fun _ => Subtype.ext (funext fun _ => rfl))
  mapDiffeo_trans _ _ := LinearEquiv.ext (fun _ => Subtype.ext (funext fun _ => rfl))
  finrank_B4 := locConstSmoothLasagna_finrank k .sphere4
  kunnethInj u v :=
    let eCast : (Fin (u.numComp * v.numComp) → k) ≃ₗ[k] (Fin (monoidalBdySum u v).numComp → k) :=
      LinearEquiv.funCongrLeft k k (finCongr (monoidalBdySum_numComp u v))
    (locConstMultiComponentEquiv k (monoidalBdySum u v)).symm.toLinearMap.comp
      (eCast.toLinearMap.comp ((finFunTensorInj k u.numComp v.numComp).comp
        (TensorProduct.map (locConstMultiComponentEquiv k u).toLinearMap
          (locConstMultiComponentEquiv k v).toLinearMap)))
  kunnethInj_injective u v := by
    let eCast : (Fin (u.numComp * v.numComp) → k) ≃ₗ[k] (Fin (monoidalBdySum u v).numComp → k) :=
      LinearEquiv.funCongrLeft k k (finCongr (monoidalBdySum_numComp u v))
    exact (locConstMultiComponentEquiv k (monoidalBdySum u v)).symm.injective.comp
      (eCast.injective.comp ((finFunTensorInj_injective k u.numComp v.numComp).comp
        (TensorProduct.congr (locConstMultiComponentEquiv k u)
          (locConstMultiComponentEquiv k v)).injective))

/-! ## Section 2: `CoupledKirbyHandlebodyFunctorBridge` & Infinite-Dimensional `C^∞` Realizations -/

/-- Exact handlebody-functor half of `CoupledKirbySmoothRealizationBridge`, separating monoidal
handlebody realization + unimodular seed + DVR Gauss–Manin evaluation from connected surgery closure. -/
structure CoupledKirbyHandlebodyFunctorBridge
    (k : Type) [Field k] [CharZero k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    (sub : FiniteHorizontalSubfunctor pkg) where
  realizeHandlebody : Kirby4DHandlebodyDiagram → Ball4
  realize_emptyB4 : realizeHandlebody emptyKirbyB4 = fam.B4
  realize_bdySum : ∀ (K₁ K₂ : Kirby4DHandlebodyDiagram),
    realizeHandlebody (K₁.bdySum K₂) = fam.bdySum (realizeHandlebody K₁) (realizeHandlebody K₂)
  kirbySeed : Kirby4DHandlebodyDiagram
  kirbySeed_unimodular : IsUnit kirbySeed.presentation.linking.det
  eval_kirbySeed_dvr :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) V :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    ∀ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k)
      (gpkg : GeometricTorusSeamDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red 1),
      ∃ ev : (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2 →ₗ[k]
          sub.H_fin (realizeHandlebody kirbySeed),
        Function.Injective ev

/-- Exact factorization: `CoupledKirbyHandlebodyFunctorBridge` + `unimodular_closure_homotopy_sphere`
assembles `CoupledKirbySmoothRealizationBridge`. -/
def CoupledKirbyHandlebodyFunctorBridge.toFullBridge
    {k : Type} [Field k] [CharZero k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    {sub : FiniteHorizontalSubfunctor pkg}
    (B : CoupledKirbyHandlebodyFunctorBridge k fam sub)
    (hclose : ∀ (K : Kirby4DHandlebodyDiagram), IsUnit K.presentation.linking.det →
      Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 (B.realizeHandlebody K)) (StandardSphere 4))) :
    CoupledKirbySmoothRealizationBridge k fam sub :=
  { B with unimodular_closure_homotopy_sphere := hclose }

theorem CoupledKirbyHandlebodyFunctorBridge.realize_iterKirbyBdySum
    {k : Type} [Field k] [CharZero k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    {sub : FiniteHorizontalSubfunctor pkg}
    (B : CoupledKirbyHandlebodyFunctorBridge k fam sub) (K : Kirby4DHandlebodyDiagram) :
    ∀ m : ℕ, B.realizeHandlebody (iterKirbyBdySum m K) =
      iterBdySum sub.toSmoothLasagnaFunctorPackage.toSkeinLasagnaSystem m (B.realizeHandlebody K)
  | 0 => B.realize_emptyB4
  | m + 1 => by
      change B.realizeHandlebody (K.bdySum (iterKirbyBdySum m K)) = _
      rw [B.realize_bdySum, B.realize_iterKirbyBdySum K m]; rfl

/-- Unconditional `2^m` horizontal growth and pairwise `C^∞` non-diffeomorphism from
`CoupledKirbyHandlebodyFunctorBridge` alone (independent of connected surgery closure). -/
theorem CoupledKirbyHandlebodyFunctorBridge.unbounded_growth_and_nondiffeo
    {k : Type} [Field k] [CharZero k] (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam} {sub : FiniteHorizontalSubfunctor pkg}
    (B : CoupledKirbyHandlebodyFunctorBridge k fam sub) :
    (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.kirbySeed).presentation.linking.det) ∧
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (sub.H_fin (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed)))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m₁ B.kirbySeed)) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        fam.close4 (B.realizeHandlebody (iterKirbyBdySum m₂ B.kirbySeed)))) := by
  obtain ⟨hpow, hnodiff, _⟩ := smoothLasagna_wired_to_geometric_torus_seam_dvr hquad_closed
    sub.toSmoothLasagnaFunctorPackage (B.realizeHandlebody B.kirbySeed) B.eval_kirbySeed_dvr
  refine ⟨iterKirbyBdySum_unimodular B.kirbySeed B.kirbySeed_unimodular, fun m => ?_,
    fun {m₁ m₂} hne => ?_⟩
  · rw [B.realize_iterKirbyBdySum B.kirbySeed m]; exact hpow m
  · rw [B.realize_iterKirbyBdySum B.kirbySeed m₁, B.realize_iterKirbyBdySum B.kirbySeed m₂]
    exact hnodiff hne

def hopfPlumbingKirbyDiagram : Kirby4DHandlebodyDiagram where
  crossings := 2
  darts := 4
  components := 2
  diagram := hopfLinkDiagram
  presentation := hopfPlumbingPresentation

def sixHopfCheckerboardDiagram : CheckerboardLinkDiagram 12 24 :=
  ((hopfLinkDiagram.disjointUnion hopfLinkDiagram).disjointUnion
    (hopfLinkDiagram.disjointUnion hopfLinkDiagram)).disjointUnion
    (hopfLinkDiagram.disjointUnion hopfLinkDiagram)

def markedExteriorGramKirbyDiagram : Kirby4DHandlebodyDiagram where
  crossings := 12
  darts := 24
  components := 12
  diagram := sixHopfCheckerboardDiagram
  presentation := markedExteriorGramKirbyPresentation

def monoidalRealizeHandlebody (K : Kirby4DHandlebodyDiagram) : MultiComponentBall4 :=
  match K.components with
  | 0 => .sphere4
  | c + 1 => .balls (2 ^ (c + 1)) Nat.one_le_two_pow

theorem monoidalRealizeHandlebody_bdySum (K₁ K₂ : Kirby4DHandlebodyDiagram) :
    monoidalRealizeHandlebody (K₁.bdySum K₂) =
      monoidalBdySum (monoidalRealizeHandlebody K₁) (monoidalRealizeHandlebody K₂) := by
  dsimp [monoidalRealizeHandlebody, Kirby4DHandlebodyDiagram.bdySum]
  cases c₁ : K₁.components <;> cases c₂ : K₂.components
  · rfl
  · simp [monoidalBdySum]
  · simp [monoidalBdySum]
  · simp [monoidalBdySum, Nat.pow_add]; ring

private def finTwoExtendLinearMap (k : Type*) [Field k] (d : ℕ) :
    (Fin 2 → k) →ₗ[k] (Fin d → k) where
  toFun f i := if h : i.1 < 2 then f ⟨i.1, h⟩ else 0
  map_add' f g := funext fun i => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r f := funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private theorem finTwoExtendLinearMap_injective (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (finTwoExtendLinearMap k d) := by
  intro f g hfg; funext j
  have hc := congrFun hfg ⟨j.1, lt_of_lt_of_le j.2 hd⟩
  dsimp [finTwoExtendLinearMap] at hc
  simp only [j.2, ↓reduceIte] at hc; exact hc

noncomputable def mkMonoidalCoupledHandlebodyBridge (k : Type) [Field k] [CharZero k]
    (K : Kirby4DHandlebodyDiagram) (huni : IsUnit K.presentation.linking.det)
    (hc : 1 ≤ K.components) :
    CoupledKirbyHandlebodyFunctorBridge k monoidalMultiComponentSmooth4Family
      (horizontalSubfunctorOfPolynomialTower (monoidalLocConstSmoothLasagnaPackage k)) where
  realizeHandlebody := monoidalRealizeHandlebody
  realize_emptyB4 := rfl
  realize_bdySum := monoidalRealizeHandlebody_bdySum
  kirbySeed := K
  kirbySeed_unimodular := huni
  eval_kirbySeed_dvr w_V hFV_red gpkg := by
    let M := (geometricHandlebodySewedExtK (dvrEvalZeroRingHom k) hFV_red w_V gpkg.h2_k true 1).H2
    have hM2 : Module.finrank k M = 2 := by simpa using gpkg.pos_sewed_finrank_H2_eq
    have : FiniteDimensional k M := FiniteDimensional.of_finrank_pos (by omega)
    let eM : M ≃ₗ[k] (Fin 2 → k) := LinearEquiv.ofFinrankEq M (Fin 2 → k) (by rw [hM2]; simp)
    let base := monoidalLocConstSmoothLasagnaPackage k
    let u := monoidalRealizeHandlebody K
    let eSub : base.H u ≃ₗ[k] (horizontalSubfunctorOfPolynomialTower base).H_fin u :=
      LinearEquiv.ofInjective
        (LinearMap.inl k (base.H u) (NonSpherePolyTower k monoidalMultiComponentSmooth4Family u))
        (fun _ _ h => congrArg Prod.fst h)
    have hd : 2 ≤ u.numComp := by
      dsimp [u, monoidalRealizeHandlebody]
      rcases Nat.exists_eq_add_of_le' hc with ⟨c, hKc⟩
      rw [hKc]; dsimp [MultiComponentBall4.numComp]
      change 2 ^ 1 ≤ 2 ^ (c + 1); exact Nat.pow_le_pow_right (by decide) (by omega)
    let ev := eSub.toLinearMap.comp ((locConstMultiComponentEquiv k u).symm.toLinearMap.comp
      ((finTwoExtendLinearMap k u.numComp).comp eM.toLinearMap))
    exact ⟨ev, eSub.injective.comp ((locConstMultiComponentEquiv k u).symm.injective.comp
      ((finTwoExtendLinearMap_injective k hd).comp eM.injective))⟩

/-- Concrete `C^∞` coupled Kirby handlebody bridge seeded by unimodular `hopfPlumbingKirbyDiagram`
(`2 × 2`, `det = -1`). -/
noncomputable def concreteHopfCoupledHandlebodyBridge (k : Type) [Field k] [CharZero k] :
    CoupledKirbyHandlebodyFunctorBridge k monoidalMultiComponentSmooth4Family
      (horizontalSubfunctorOfPolynomialTower (monoidalLocConstSmoothLasagnaPackage k)) :=
  mkMonoidalCoupledHandlebodyBridge k hopfPlumbingKirbyDiagram
    (by
      have h : hopfPlumbingKirbyDiagram.presentation.linking.det = -1 := by decide
      rw [h]; exact Int.isUnit_iff.mpr (Or.inr rfl))
    (by decide)

/-- Concrete `C^∞` coupled Kirby handlebody bridge seeded by unimodular
`markedExteriorGramKirbyDiagram` (`12 × 12`, `det = 1`). -/
noncomputable def concreteMarkedExteriorCoupledHandlebodyBridge (k : Type) [Field k] [CharZero k] :
    CoupledKirbyHandlebodyFunctorBridge k monoidalMultiComponentSmooth4Family
      (horizontalSubfunctorOfPolynomialTower (monoidalLocConstSmoothLasagnaPackage k)) :=
  mkMonoidalCoupledHandlebodyBridge k markedExteriorGramKirbyDiagram
    (by
      change IsUnit markedExteriorGramKirbyPresentation.linking.det
      rw [markedExteriorGramKirbyPresentation_det_eq_one]; exact isUnit_one)
    (by decide)

/-! ## Section 3: Infinite-Dimensional Ambient Space & `ConnectedSpace` Surgery-Closure Sharpness -/

/-- For every `K` with `1 ≤ K.components`, the ambient `C^∞` lasagna module on
`monoidalRealizeHandlebody K` is strictly **infinite-dimensional** (`¬ Module.Finite`). -/
theorem concreteMonoidalAmbient_infinite_dimensional (k : Type) [Field k]
    (K : Kirby4DHandlebodyDiagram) (hc : 1 ≤ K.components) :
    ¬ Module.Finite k
      ((polynomialTowerUnboundedPackage (monoidalLocConstSmoothLasagnaPackage k)).H
        (monoidalRealizeHandlebody K)) := by
  apply polynomialTowerUnboundedPackage_not_finite_of_not_diffeo_B4
  rintro ⟨φ⟩
  let base := monoidalLocConstSmoothLasagnaPackage k
  have h1 := (base.mapDiffeo φ).finrank_eq
  rw [base.finrank_B4] at h1
  change Module.finrank k (MultiComponentClose4H k (monoidalRealizeHandlebody K)) = 1 at h1
  rw [locConstSmoothLasagna_finrank k] at h1
  rcases Nat.exists_eq_add_of_le' hc with ⟨c, hKc⟩
  simp only [monoidalRealizeHandlebody, hKc, MultiComponentBall4.numComp] at h1
  have h2 : 2 ≤ 2 ^ (c + 1) := by
    change 2 ^ 1 ≤ 2 ^ (c + 1); exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Disconnected `C^∞` 4-Manifold Non-Homotopy-Sphere Theorem**:
for every `d ≥ 2`, `multiBallManifold4D d` has **no** homotopy equivalence to `StandardSphere 4`. -/
theorem multiBallManifold4D_not_homotopyEquiv_sphere4 {d : ℕ} (hd : 2 ≤ d) :
    IsEmpty (ContinuousMap.HomotopyEquiv (multiBallManifold4D d) (StandardSphere 4)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨H⟩ := e.left_inv
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hidx : ∀ i : Fin d,
      multiBallComponentIdx (e.invFun (e.toFun (multiBallPoint4D i))) = i := by
    intro i
    let γ : unitInterval → Fin d := fun t => multiBallComponentIdx (H (t, multiBallPoint4D i))
    have hγ : IsLocallyConstant γ :=
      (multiBallComponentIdx_locallyConstant d).comp_continuous
        (H.continuous.comp (continuous_id.prodMk continuous_const))
    have h01 := hγ.apply_eq_of_preconnectedSpace 0 1
    simpa [γ, ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one,
      (multiBallComponentIdx_eq_iff (multiBallPoint4D i) i).mpr
        (Metric.mem_ball_self zero_lt_one)] using h01
  have hconst : IsLocallyConstant (multiBallComponentIdx ∘ e.invFun) :=
    (multiBallComponentIdx_locallyConstant d).comp_continuous e.invFun.continuous
  have heq := hconst.apply_eq_of_preconnectedSpace
    (e.toFun (multiBallPoint4D i₀)) (e.toFun (multiBallPoint4D i₁))
  change multiBallComponentIdx (e.invFun (e.toFun (multiBallPoint4D i₀))) =
    multiBallComponentIdx (e.invFun (e.toFun (multiBallPoint4D i₁))) at heq
  rw [hidx i₀, hidx i₁] at heq
  have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-- **Surgery-Closure Sharpness Theorem**: although `monoidalMultiComponentSmooth4Family`
unconditionally realizes `CoupledKirbyHandlebodyFunctorBridge` on genuine Hausdorff `C^∞`
4-manifolds with infinite-dimensional lasagna spaces, `2^m` horizontal growth, and pairwise smooth
non-diffeomorphism, no multi-component witness (`1 ≤ K.components`) can satisfy
`unimodular_closure_homotopy_sphere` (`≃ 𝕊⁴`), isolating connected smooth 4D 2-handlebody surgery
closure as the exact remaining geometric bridge hypothesis. -/
theorem concreteMonoidalRealization_cannot_close_to_homotopySphere
    (K : Kirby4DHandlebodyDiagram) (hc : 1 ≤ K.components) :
    IsEmpty (ContinuousMap.HomotopyEquiv
      (monoidalMultiComponentSmooth4Family.close4 (monoidalRealizeHandlebody K))
      (StandardSphere 4)) := by
  rcases Nat.exists_eq_add_of_le' hc with ⟨c, hKc⟩
  have hreal : monoidalRealizeHandlebody K = .balls (2 ^ (c + 1)) Nat.one_le_two_pow := by
    simp [monoidalRealizeHandlebody, hKc]
  rw [hreal]
  have hd : 2 ≤ 2 ^ (c + 1) := by
    change 2 ^ 1 ≤ 2 ^ (c + 1); exact Nat.pow_le_pow_right (by decide) (by omega)
  exact multiBallManifold4D_not_homotopyEquiv_sphere4 hd

end TruthMines.SmoothPoincare4D
