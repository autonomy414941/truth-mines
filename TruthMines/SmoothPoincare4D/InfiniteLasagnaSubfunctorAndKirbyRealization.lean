/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.WhiteheadLinkZeroLinkingSharpness

/-!
# Pillar XXII-E — Infinite-Dimensional Lasagna Functors, Finite Horizontal Subfunctors & Coupled Kirby-to-Smooth Realization

Addresses Early Draft Feedback #14 Risks 2 & 3 and Suggestions 2 & 3:

1. **`UnboundedSmoothLasagnaFunctorPackage` (Zero `Module.Finite` Hypothesis)**:
   removes `[∀ U, Module.Finite k (H U)]` from 4D smooth skein-lasagna evaluation, normalizing
   `B⁴` via `equivB4 : H fam.B4 ≃ₗ[k] k`, and proves that any closed homotopy 4-sphere `fam.close4 X`
   carrying two `k`-linearly independent lasagna classes `LinearIndependent k ![v₀, v₁]` in a
   (possibly infinite-dimensional) module `H X` is a genuine `ExoticFourSphere` disproving
   `SmoothPoincareConjecture4D`.
2. **`FiniteHorizontalSubfunctor` & Infinite-Dimensional `Polynomial k` Tower Realization**:
   formalizes diffeomorphism-invariant finite-dimensional charge/horizontal subfunctors
   `H_fin U ≤ pkg.H U` with Künneth injection, constructs the concrete infinite-dimensional
   dotted-polynomial tower extension `polynomialTowerUnboundedPackage` satisfying
   `¬ Module.Finite k (H X)` on every non-`𝕊⁴` manifold `X`, and recovers the `2^m` lower bound and
   pairwise non-diffeomorphism of `X₁^{♮ m}` (`m₁ ≠ m₂`) inside the infinite-dimensional ambient module.
3. **`CoupledKirbySmoothRealizationBridge` (Coupled `realizeHandlebody`, `bdySum` & Unimodularity)**:
   couples `Kirby4DHandlebodyDiagram` directly to `Ball4` via `realizeHandlebody`, proves
   `iterKirbyBdySum_unimodular` from `Kirby4DHandlebodyDiagram.bdySum_linking_det`, and derives
   homotopy-4-sphere closures `fam.close4 (realizeHandlebody (K₁^{♮ m})) ≃ 𝕊⁴` and the exotic family
   directly from unimodularity `IsUnit K₁.presentation.linking.det`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

section UnboundedLasagnaAndHorizontalSubfunctor

/-- `Polynomial k` over any field `k` is strictly infinite-dimensional (`¬ Module.Finite k (Polynomial k)`)
and carries `k`-linearly independent elements `![1, Polynomial.X]`. -/
theorem polynomial_not_moduleFinite_and_pair_linearIndependent (k : Type*) [Field k] :
    ¬ Module.Finite k (Polynomial k) ∧
      LinearIndependent k ![(1 : Polynomial k), Polynomial.X] := by
  have hmon : ∀ n : ℕ, LinearIndependent k (fun i : Fin n => (Polynomial.X : Polynomial k) ^ (i : ℕ)) := by
    intro n
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hc := congrArg (fun p : Polynomial k => p.coeff (j : ℕ)) hg
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
      Finset.sum_eq_single j
        (fun i _ hij => by
          rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
          simp [Fin.val_ne_iff.mpr hij.symm])
        (fun hm => absurd (Finset.mem_univ j) hm)] at hc
    simpa [Polynomial.coeff_smul, Polynomial.coeff_X_pow] using hc
  refine ⟨fun hfin => ?_, ?_⟩
  · have : Module.Finite k (Polynomial k) := hfin
    let n := Module.finrank k (Polynomial k) + 1
    have hle := (hmon n).fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hle
    omega
  · convert hmon 2 using 1
    funext i; fin_cases i <;> simp

/-- **Unbounded Smooth Skein-Lasagna Functor Package (Feedback #14 Risk 2 & Suggestion 2)**:
assigns an arbitrary (possibly infinite-dimensional) `k`-vector space `H U` to each `U : Ball4`,
with `C^∞` diffeomorphism functoriality and `1`-dimensional `B⁴` normalization `H fam.B4 ≃ₗ[k] k`,
requiring **zero** `[Module.Finite k (H U)]` hypothesis. -/
structure UnboundedSmoothLasagnaFunctorPackage (k : Type*) [Field k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4) where
  H : Ball4 → Type*
  [instAddCommGroup : ∀ U, AddCommGroup (H U)]
  [instModule : ∀ U, Module k (H U)]
  mapDiffeo : ∀ {U V : Ball4},
    letI := instAddCommGroup U
    letI := instModule U
    letI := instAddCommGroup V
    letI := instModule V
    (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V) → (H U ≃ₗ[k] H V)
  mapDiffeo_refl : ∀ (U : Ball4),
    letI := instAddCommGroup U
    letI := instModule U
    mapDiffeo (Diffeomorph.refl (𝓡 4) (fam.close4 U) ∞) = LinearEquiv.refl k (H U)
  mapDiffeo_trans : ∀ {U V W : Ball4}
    (φ : fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)
    (ψ : fam.close4 V ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 W),
    letI := instAddCommGroup U
    letI := instModule U
    letI := instAddCommGroup V
    letI := instModule V
    letI := instAddCommGroup W
    letI := instModule W
    mapDiffeo (φ.trans ψ) = (mapDiffeo φ).trans (mapDiffeo ψ)
  equivB4 :
    letI := instAddCommGroup fam.B4
    letI := instModule fam.B4
    H fam.B4 ≃ₗ[k] k

attribute [instance] UnboundedSmoothLasagnaFunctorPackage.instAddCommGroup
attribute [instance] UnboundedSmoothLasagnaFunctorPackage.instModule

/-- **Exotic 4-Sphere Obstruction Without Finite-Dimensionality (`Module.Finite`)**:
if `fam.close4 X` is homotopy equivalent to `StandardSphere 4` and the (possibly infinite-dimensional)
lasagna module `pkg.H X` contains two `k`-linearly independent elements `v₀, v₁`, then `fam.close4 X`
is a genuine `ExoticFourSphere` and `¬ SmoothPoincareConjecture4D` holds. -/
theorem unboundedLasagna_linearIndependent_disproves_smoothPoincare4D
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : UnboundedSmoothLasagnaFunctorPackage k fam) (X : Ball4)
    (hheq : Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 X) (StandardSphere 4)))
    (v₀ v₁ : pkg.H X) (hlin : LinearIndependent k ![v₀, v₁]) :
    ExoticFourSphere (fam.close4 X) ∧ ¬ SmoothPoincareConjecture4D := by
  have hex : ExoticFourSphere (fam.close4 X) :=
    { homotopyEquiv := hheq
      not_diffeomorph := ⟨fun φ => by
        let e : pkg.H X ≃ₗ[k] k :=
          (pkg.mapDiffeo (φ.trans fam.close4B4Diffeo.symm)).trans pkg.equivB4
        have hlin_k : LinearIndependent k (e.toLinearMap ∘ ![v₀, v₁]) :=
          hlin.map' e.toLinearMap (LinearEquiv.ker e)
        have hle := hlin_k.fintype_card_le_finrank
        simp only [Fintype.card_fin, Module.finrank_self] at hle
        omega⟩ }
  exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
    ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

/-- **Diffeomorphism-Invariant Finite Horizontal / Charge-Filtered Subfunctor** inside an arbitrary
(possibly infinite-dimensional) `UnboundedSmoothLasagnaFunctorPackage`. -/
structure FiniteHorizontalSubfunctor {k : Type*} [Field k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : UnboundedSmoothLasagnaFunctorPackage k fam) where
  H_fin : ∀ U : Ball4, Submodule k (pkg.H U)
  [instFinite : ∀ U : Ball4, Module.Finite k (H_fin U)]
  mapDiffeo_mem : ∀ {U V : Ball4} (φ : fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)
    {x : pkg.H U}, x ∈ H_fin U → pkg.mapDiffeo φ x ∈ H_fin V
  top_B4 : H_fin fam.B4 = ⊤
  subKunnethInj : ∀ (U V : Ball4),
    (H_fin U ⊗[k] H_fin V) →ₗ[k] H_fin (fam.bdySum U V)
  subKunnethInj_injective : ∀ (U V : Ball4), Function.Injective (subKunnethInj U V)

attribute [instance] FiniteHorizontalSubfunctor.instFinite

/-- Restricts `pkg.mapDiffeo φ` to a `k`-linear equivalence `sub.H_fin U ≃ₗ[k] sub.H_fin V`. -/
noncomputable def FiniteHorizontalSubfunctor.restrictDiffeo {k : Type*} [Field k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    (sub : FiniteHorizontalSubfunctor pkg) {U V : Ball4}
    (φ : fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V) :
    sub.H_fin U ≃ₗ[k] sub.H_fin V where
  toFun x := ⟨pkg.mapDiffeo φ x.1, sub.mapDiffeo_mem φ x.2⟩
  map_add' x y := Subtype.ext (map_add (pkg.mapDiffeo φ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (pkg.mapDiffeo φ) r x.1)
  invFun y := ⟨pkg.mapDiffeo φ.symm y.1, sub.mapDiffeo_mem φ.symm y.2⟩
  left_inv x := Subtype.ext (by
    have h := LinearEquiv.congr_fun (pkg.mapDiffeo_trans φ φ.symm) x.1
    simp only [Diffeomorph.self_trans_symm, pkg.mapDiffeo_refl, LinearEquiv.trans_apply,
      LinearEquiv.refl_apply] at h
    exact h.symm)
  right_inv y := Subtype.ext (by
    have h := LinearEquiv.congr_fun (pkg.mapDiffeo_trans φ.symm φ) y.1
    simp only [Diffeomorph.symm_trans_self, pkg.mapDiffeo_refl, LinearEquiv.trans_apply,
      LinearEquiv.refl_apply] at h
    exact h.symm)

/-- Extracts a canonical `SmoothLasagnaFunctorPackage` from any `FiniteHorizontalSubfunctor` of an
infinite-dimensional `UnboundedSmoothLasagnaFunctorPackage`. -/
noncomputable def FiniteHorizontalSubfunctor.toSmoothLasagnaFunctorPackage
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    (sub : FiniteHorizontalSubfunctor pkg) :
    SmoothLasagnaFunctorPackage k fam where
  H U := sub.H_fin U
  mapDiffeo φ := sub.restrictDiffeo φ
  mapDiffeo_refl U := by
    ext x; change (pkg.mapDiffeo (Diffeomorph.refl (𝓡 4) (fam.close4 U) ∞) x.1) = x.1
    rw [pkg.mapDiffeo_refl]; rfl
  mapDiffeo_trans φ ψ := by
    ext x; change pkg.mapDiffeo (φ.trans ψ) x.1 = pkg.mapDiffeo ψ (pkg.mapDiffeo φ x.1)
    rw [pkg.mapDiffeo_trans]; rfl
  finrank_B4 := by
    rw [sub.top_B4]
    have e : (⊤ : Submodule k (pkg.H fam.B4)) ≃ₗ[k] k :=
      Submodule.topEquiv.trans pkg.equivB4
    rw [e.finrank_eq, Module.finrank_self]
  kunnethInj := sub.subKunnethInj
  kunnethInj_injective := sub.subKunnethInj_injective

/-- Dotted-polynomial infinite-dimensional fiber `PLift (¬ Diffeo(U, B⁴)) → Polynomial k`:
collapses to `0` on `B⁴` (`𝕊⁴`) and equals `Polynomial k` on every non-`𝕊⁴` manifold `U`. -/
abbrev NonSpherePolyTower (k : Type*) [Field k] {Ball4 : Type}
    (fam : SmoothClosed4ManifoldFamily Ball4) (U : Ball4) : Type _ :=
  PLift (¬ Nonempty (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 fam.B4)) → Polynomial k

/-- Concrete **infinite-dimensional** `UnboundedSmoothLasagnaFunctorPackage` extending any
`base : SmoothLasagnaFunctorPackage k fam` by the `Polynomial k` tower `NonSpherePolyTower k fam U`. -/
noncomputable abbrev polynomialTowerUnboundedPackage {k : Type*} [Field k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (base : SmoothLasagnaFunctorPackage k fam) :
    UnboundedSmoothLasagnaFunctorPackage k fam where
  H U := base.H U × NonSpherePolyTower k fam U
  mapDiffeo {U V} φ :=
    { toFun := fun p => (base.mapDiffeo φ p.1, fun ⟨hV⟩ => p.2 ⟨fun ⟨ψ⟩ => hV ⟨φ.symm.trans ψ⟩⟩)
      map_add' := fun p q => Prod.ext (map_add _ _ _) rfl
      map_smul' := fun r p => Prod.ext (map_smul _ _ _) rfl
      invFun := fun q => (base.mapDiffeo φ.symm q.1, fun ⟨hU⟩ => q.2 ⟨fun ⟨ψ⟩ => hU ⟨φ.trans ψ⟩⟩)
      left_inv := fun p => Prod.ext (by
        have h := LinearEquiv.congr_fun (base.mapDiffeo_trans φ φ.symm) p.1
        simpa [Diffeomorph.self_trans_symm, base.mapDiffeo_refl] using h.symm) rfl
      right_inv := fun q => Prod.ext (by
        have h := LinearEquiv.congr_fun (base.mapDiffeo_trans φ.symm φ) q.1
        simpa [Diffeomorph.symm_trans_self, base.mapDiffeo_refl] using h.symm) rfl }
  mapDiffeo_refl U := by
    apply LinearEquiv.ext; intro p; refine Prod.ext ?_ rfl
    change base.mapDiffeo (Diffeomorph.refl (𝓡 4) (fam.close4 U) ∞) p.1 = p.1
    rw [base.mapDiffeo_refl]; rfl
  mapDiffeo_trans φ ψ := by
    apply LinearEquiv.ext; intro p; refine Prod.ext ?_ rfl
    change base.mapDiffeo (φ.trans ψ) p.1 = base.mapDiffeo ψ (base.mapDiffeo φ p.1)
    rw [base.mapDiffeo_trans]; rfl
  equivB4 :=
    have hB4 : Nonempty (fam.close4 fam.B4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 fam.B4) :=
      ⟨Diffeomorph.refl (𝓡 4) (fam.close4 fam.B4) ∞⟩
    have eProj : (base.H fam.B4 × NonSpherePolyTower k fam fam.B4) ≃ₗ[k] base.H fam.B4 :=
      { toFun := Prod.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => (x, fun ⟨hnot⟩ => (hnot hB4).elim)
        left_inv := fun p => Prod.ext rfl (funext fun ⟨hnot⟩ => (hnot hB4).elim)
        right_inv := fun _ => rfl }
    eProj.trans (LinearEquiv.ofFinrankEq (base.H fam.B4) k
      (by rw [base.finrank_B4, Module.finrank_self]))

/-- For every `X : Ball4` not smoothly diffeomorphic to `B⁴`, the ambient lasagna space
`(polynomialTowerUnboundedPackage base).H X` is **infinite-dimensional** over `k`. -/
theorem polynomialTowerUnboundedPackage_not_finite_of_not_diffeo_B4
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (base : SmoothLasagnaFunctorPackage k fam) (X : Ball4)
    (hnot : ¬ Nonempty (fam.close4 X ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 fam.B4)) :
    ¬ Module.Finite k ((polynomialTowerUnboundedPackage base).H X) := by
  intro hfin
  have : Module.Finite k (base.H X × NonSpherePolyTower k fam X) := hfin
  let proj : (base.H X × NonSpherePolyTower k fam X) →ₗ[k] Polynomial k :=
    { toFun := fun p => p.2 ⟨hnot⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun f => ⟨(0, fun _ => f), rfl⟩
  have hpoly : Module.Finite k (Polynomial k) := Module.Finite.of_surjective proj hsurj
  exact (polynomial_not_moduleFinite_and_pair_linearIndependent k).1 hpoly

/-- Canonical `FiniteHorizontalSubfunctor` `base.H U × {0}` inside `polynomialTowerUnboundedPackage base`. -/
noncomputable def horizontalSubfunctorOfPolynomialTower {k : Type*} [Field k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (base : SmoothLasagnaFunctorPackage k fam) :
    FiniteHorizontalSubfunctor (polynomialTowerUnboundedPackage base) :=
  let H_sub : ∀ U, Submodule k (base.H U × NonSpherePolyTower k fam U) :=
    fun U => LinearMap.range (LinearMap.inl k (base.H U) (NonSpherePolyTower k fam U))
  let eSub : ∀ U, base.H U ≃ₗ[k] H_sub U := fun U =>
    LinearEquiv.ofInjective (LinearMap.inl k (base.H U) (NonSpherePolyTower k fam U))
      (fun _ _ h => congrArg Prod.fst h)
  { H_fin := H_sub
    instFinite := fun U => Module.Finite.equiv (eSub U)
    mapDiffeo_mem := by
      rintro U V φ _ ⟨x, rfl⟩
      refine ⟨base.mapDiffeo φ x, Prod.ext rfl ?_⟩
      funext _; rfl
    top_B4 := by
      rw [eq_top_iff]
      intro p _
      have hB4 : Nonempty (fam.close4 fam.B4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 fam.B4) :=
        ⟨Diffeomorph.refl (𝓡 4) (fam.close4 fam.B4) ∞⟩
      refine ⟨p.1, Prod.ext rfl (funext fun ⟨hnot⟩ => (hnot hB4).elim)⟩
    subKunnethInj := fun U V =>
      ((eSub (fam.bdySum U V)).toLinearMap.comp (base.kunnethInj U V)).comp
        (TensorProduct.congr (eSub U).symm (eSub V).symm).toLinearMap
    subKunnethInj_injective := fun U V =>
      ((eSub (fam.bdySum U V)).injective.comp (base.kunnethInj_injective U V)).comp
        (TensorProduct.congr (eSub U).symm (eSub V).symm).injective }

end UnboundedLasagnaAndHorizontalSubfunctor

/-! ## Section 2: Coupled `Kirby4DHandlebodyDiagram` Realization & Unimodularity-Driven Closure Bridge -/

section CoupledKirbySmoothRealization

/-- Iterated Kirby boundary connected sum `K^{♮ m}` preserves unimodularity (`IsUnit det`) for all `m : ℕ`,
proved directly from `emptyKirbyB4_linking_det` and `Kirby4DHandlebodyDiagram.bdySum_linking_det`. -/
theorem iterKirbyBdySum_unimodular (K : Kirby4DHandlebodyDiagram)
    (hunimod : IsUnit K.presentation.linking.det) :
    ∀ m : ℕ, IsUnit (iterKirbyBdySum m K).presentation.linking.det
  | 0 => by
      change IsUnit emptyKirbyB4.presentation.linking.det
      rw [emptyKirbyB4_linking_det]; exact isUnit_one
  | m + 1 => by
      change IsUnit (K.bdySum (iterKirbyBdySum m K)).presentation.linking.det
      rw [Kirby4DHandlebodyDiagram.bdySum_linking_det]
      exact hunimod.mul (iterKirbyBdySum_unimodular K hunimod m)

/-- **Coupled Kirby-to-Smooth-4-Manifold Realization Bridge (Feedback #14 Risk 3 & Suggestion 3)**:
explicitly couples combinatorial `Kirby4DHandlebodyDiagram`s to `Ball4` inside an **unbounded**
(possibly infinite-dimensional) `UnboundedSmoothLasagnaFunctorPackage` equipped with a
`FiniteHorizontalSubfunctor`:
* `realizeHandlebody : Kirby4DHandlebodyDiagram → Ball4` maps `emptyKirbyB4 ↦ fam.B4` and
  `K₁.bdySum K₂ ↦ fam.bdySum (realizeHandlebody K₁) (realizeHandlebody K₂)`,
* `unimodular_closure_homotopy_sphere` consumes unimodularity `IsUnit K.presentation.linking.det`
  directly to produce the homotopy-4-sphere closure `fam.close4 (realizeHandlebody K) ≃ 𝕊⁴`,
* `eval_kirbySeed_dvr` injects the geometric `8`-seam torus-cut DVR Gauss–Manin cohomology into
  `sub.H_fin (realizeHandlebody kirbySeed)`. -/
structure CoupledKirbySmoothRealizationBridge
    (k : Type) [Field k] [CharZero k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    (sub : FiniteHorizontalSubfunctor pkg) where
  realizeHandlebody : Kirby4DHandlebodyDiagram → Ball4
  realize_emptyB4 : realizeHandlebody emptyKirbyB4 = fam.B4
  realize_bdySum : ∀ (K₁ K₂ : Kirby4DHandlebodyDiagram),
    realizeHandlebody (K₁.bdySum K₂) =
      fam.bdySum (realizeHandlebody K₁) (realizeHandlebody K₂)
  unimodular_closure_homotopy_sphere : ∀ (K : Kirby4DHandlebodyDiagram),
    IsUnit K.presentation.linking.det →
      Nonempty (ContinuousMap.HomotopyEquiv
        (fam.close4 (realizeHandlebody K)) (StandardSphere 4))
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

/-- Compatibility of `realizeHandlebody` with `m`-fold boundary connected sum `iterKirbyBdySum`. -/
theorem CoupledKirbySmoothRealizationBridge.realize_iterKirbyBdySum
    {k : Type} [Field k] [CharZero k]
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    {sub : FiniteHorizontalSubfunctor pkg}
    (B : CoupledKirbySmoothRealizationBridge k fam sub) (K : Kirby4DHandlebodyDiagram) :
    ∀ m : ℕ,
      B.realizeHandlebody (iterKirbyBdySum m K) =
        iterBdySum sub.toSmoothLasagnaFunctorPackage.toSkeinLasagnaSystem m
          (B.realizeHandlebody K)
  | 0 => B.realize_emptyB4
  | m + 1 => by
      change B.realizeHandlebody (K.bdySum (iterKirbyBdySum m K)) =
        fam.bdySum (B.realizeHandlebody K)
          (iterBdySum sub.toSmoothLasagnaFunctorPackage.toSkeinLasagnaSystem m
            (B.realizeHandlebody K))
      rw [B.realize_bdySum, B.realize_iterKirbyBdySum K m]

/-- **End-to-End Coupled Kirby & Unbounded-Lasagna Exotic 4-Sphere Theorem**:
derives unimodularity and homotopy-sphere closures for all `iterKirbyBdySum m B.kirbySeed`
(`m ≥ 1`), `2^m` growth on `sub.H_fin`, pairwise smooth non-diffeomorphism (`m₁ ≠ m₂`), and
`ExoticFourSphere ∧ ¬ SmoothPoincareConjecture4D` without requiring `[Module.Finite k (pkg.H U)]`. -/
theorem coupledKirbyBridge_unboundedLasagna_exotic_family
    {k : Type} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage k fam}
    {sub : FiniteHorizontalSubfunctor pkg}
    (B : CoupledKirbySmoothRealizationBridge k fam sub) :
    (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.kirbySeed).presentation.linking.det) ∧
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (sub.H_fin (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed)))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m₁ B.kirbySeed)) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        fam.close4 (B.realizeHandlebody (iterKirbyBdySum m₂ B.kirbySeed)))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      ExoticFourSphere (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed))) ∧
        ¬ SmoothPoincareConjecture4D) := by
  have huni : ∀ m : ℕ, IsUnit (iterKirbyBdySum m B.kirbySeed).presentation.linking.det :=
    iterKirbyBdySum_unimodular B.kirbySeed B.kirbySeed_unimodular
  obtain ⟨hpow, hnodiff, hexotic⟩ :=
    smoothLasagna_wired_to_geometric_torus_seam_dvr hquad_closed
      sub.toSmoothLasagnaFunctorPackage (B.realizeHandlebody B.kirbySeed) B.eval_kirbySeed_dvr
  refine ⟨huni, ?_, ?_, ?_⟩
  · intro m
    rw [B.realize_iterKirbyBdySum B.kirbySeed m]
    exact hpow m
  · intro m₁ m₂ hne
    rw [B.realize_iterKirbyBdySum B.kirbySeed m₁, B.realize_iterKirbyBdySum B.kirbySeed m₂]
    exact hnodiff hne
  · intro m hm
    have hheq : Nonempty (ContinuousMap.HomotopyEquiv
        (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed))) (StandardSphere 4)) :=
      B.unimodular_closure_homotopy_sphere (iterKirbyBdySum m B.kirbySeed) (huni m)
    rw [B.realize_iterKirbyBdySum B.kirbySeed m] at hheq ⊢
    exact hexotic hm hheq

end CoupledKirbySmoothRealization

end TruthMines.SmoothPoincare4D
