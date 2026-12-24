module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.TensorProduct.Maps
public import TruthMines.Core.Geometry.EtaleMotives.EtaleSite
public import TruthMines.Core.Geometry.EtaleMotives.KummerSheaf

/-!
# Étale cohomology of fields, Hilbert's Theorem 90, and Kummer theory over fields

For fields in universe `u`:
1. **Acyclicity of separably closed fields** (`subsingleton_etaleH_succ_of_isSepClosed`):
   for `[Field Ω] [IsSepClosed Ω]`, global sections on `Spec Ω` are exact on étale abelian
   sheaves (`globalSections_surjective_of_epi_isSepClosed`), hence `H^{q+1}_ét(Spec Ω, F) = 0`
   for all `q : ℕ` and every étale abelian sheaf `F`.
2. **Finite Galois refinement & Galois descent** (`etaleCover_exists_galois_mem`,
   `galoisTensorEquivPi`, `galois_descent_existsUnique`, `galois_descent_invariant`,
   `galois_descent_iff`): every étale cover of `Spec k` is refined by `Spec L ⟶ Spec k` for a
   finite Galois extension `L/k`, and a section over `Spec L` descends (uniquely) along
   `Spec L ⟶ Spec k` if and only if it is invariant under `Gal(L/k)`.
3. **Hilbert's Theorem 90 for étale cohomology** (`subsingleton_etaleH1_gm_spec_field`):
   `H¹_ét(Spec k, 𝔾_m) = 0` for every field `k : Type u`.
4. **Kummer isomorphism over fields** (`kummerFieldEquiv`): for any field `k` and `n : ℕ` with
   `(n : k) ≠ 0`, `kˣ / (kˣ)^n ≃* Multiplicative H¹_ét(Spec k, μ_n)`.
5. **Non-vacuous witnesses**: `nontrivial_etaleH1_mu_two_rat` (`H¹_ét(Spec ℚ, μ_2) ≠ 0`,
   witnessed by `-1`) and `subsingleton_etaleH1_mu_of_isSepClosed` (`H¹_ét(Spec Ω, μ_n) = 0`).

References:
- J. S. Milne, *Étale Cohomology*, Ch. III, §§1, 4 (Prop. 4.9).
- The Stacks Project, Tag 03PL (Lemma 59.28.1), Tag 03QU (Lemma 59.59.2), Tag 03QV (Example 59.59.3).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry TensorProduct

namespace TruthMines.Core.Geometry.EtaleMotives

/-! ### Helper: finite separable field extensions yield étale covers of `Spec k` -/

/-- A finite separable field extension `L/k` gives an étale `k`-algebra. -/
lemma algebraEtale_of_finite_isSeparable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [Algebra.IsSeparable k L] : Algebra.Etale k L :=
  (Algebra.Etale.iff_exists_algEquiv_prod (K := k) (A := L)).mpr
    ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ L, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      { toFun := fun x _ ↦ x, invFun := fun f ↦ f PUnit.unit, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ funext fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl },
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- For a finite separable field extension `L/k`, `Spec L ⟶ Spec k` is étale. -/
lemma etale_spec_of_finite_isSeparable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [Algebra.IsSeparable k L] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr (algebraEtale_of_finite_isSeparable k L)

/-- The object `Spec L ⟶ Spec k` in `(Spec k).Etale` for a finite Galois extension `L/k`. -/
noncomputable abbrev galoisSpecObj (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L] : (Spec (.of k)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (etale_spec_of_finite_isSeparable k L)

/-- The structure morphism `Spec L ⟶ Spec k` in `(Spec k).Etale`. -/
noncomputable abbrev galoisStructMor (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L] :
    galoisSpecObj k L ⟶ terminalEtale (Spec (.of k)) :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k L))) (by
    show Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ 𝟙 _ = Spec.map _
    simp)

/-- The automorphism of `galoisSpecObj k L` in `(Spec k).Etale` induced by `σ : Gal(L/k)`. -/
noncomputable abbrev galoisAutMor (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L] (σ : Gal(L/k)) :
    galoisSpecObj k L ⟶ galoisSpecObj k L :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    show Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k L))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact σ.toAlgHom.comp_algebraMap)

/-! ### Helper: canonical short exact sequence `0 ⟶ F ⟶ Injective.under F ⟶ cokernel ⟶ 0` -/

private noncomputable def injectiveShortComplex {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

private lemma injectiveShortComplex_shortExact {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (injectiveShortComplex F).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := by dsimp [injectiveShortComplex]; infer_instance
  epi_g := by dsimp [injectiveShortComplex]; infer_instance

/-! ### Part 1: Acyclicity of separably closed fields -/

/-- Over a separably closed field `Ω`, global sections on `Spec Ω` preserve epimorphisms of
étale abelian sheaves. -/
theorem globalSections_surjective_of_epi_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    {F G : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u}}
    (p : F ⟶ G) [Epi p] :
    Function.Surjective (p.hom.app (op (terminalEtale (Spec (.of Ω))))) := by
  have : Sheaf.IsLocallySurjective p :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} p).mpr inferInstance
  intro g
  have hmem := Presheaf.imageSieve_mem (Spec (.of Ω)).smallEtaleTopology p.hom g
  obtain ⟨𝒰, h𝒰, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hmem
  obtain ⟨i, ⟨y, hy⟩⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 (default : Spec (.of Ω))
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (𝒰.f i) (𝟙 (Spec (.of Ω))) y
    (by rw [hy]; rfl)
  let _ : (𝒰.X i).Over (Spec (.of Ω)) := h𝒰.over i
  let _ : (𝒰.f i).IsOver (Spec (.of Ω)) := h𝒰.isOver_map i
  let Z : (Spec (.of Ω)).Etale := @Scheme.asOverProp @Etale (𝒰.X i) (Spec (.of Ω)) (h𝒰.over i) (hP i)
  let f : Z ⟶ terminalEtale (Spec (.of Ω)) :=
    @Scheme.Hom.asOverProp @Etale (𝒰.X i) (Spec (.of Ω)) (𝒰.f i) (Spec (.of Ω))
      (h𝒰.over i) ⟨𝟙 (Spec (.of Ω))⟩ (h𝒰.isOver_map i) (hP i)
      (inferInstance : Etale (𝟙 (Spec (.of Ω))))
  have hf_eq : (𝒰.X i ↘ Spec (.of Ω)) = 𝒰.f i := by
    have hcomp := (h𝒰.isOver_map i).1
    exact hcomp.symm.trans (Category.comp_id (𝒰.f i))
  let l' : terminalEtale (Spec (.of Ω)) ⟶ Z := MorphismProperty.Over.homMk l (by
    show l ≫ (𝒰.X i ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω))
    rw [hf_eq]
    exact hl)
  have hf_mem : Presheaf.imageSieve p.hom g f := hle _ _ (@Presieve.ofArrows.mk (Spec (.of Ω)).Etale inferInstance _ _ _ _ i)
  have hid_mem : Presheaf.imageSieve p.hom g (𝟙 (terminalEtale (Spec (.of Ω)))) := by
    have hcomp : l' ≫ f = 𝟙 (terminalEtale (Spec (.of Ω))) := by
      apply MorphismProperty.Over.Hom.ext
      exact hl
    simpa [hcomp] using Sieve.downward_closed _ hf_mem l'
  obtain ⟨x, hx⟩ := hid_mem
  refine ⟨x, ?_⟩
  simpa using hx

/-- **Acyclicity of separably closed fields** (Milne Ch. III, §1; cf. Tag 03QU):
for any separably closed field `Ω`, every `q : ℕ`, and every étale abelian sheaf `F` on `Spec Ω`,
`H^{q+1}_ét(Spec Ω, F) = 0`. -/
theorem subsingleton_etaleH_succ_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    ∀ (q : ℕ) (F : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u}),
      Subsingleton (etaleH (Spec (.of Ω)) F (q + 1)) := by
  intro q
  induction q with
  | zero =>
    intro F
    refine subsingleton_of_forall_eq 0 fun α ↦ ?_
    let S := injectiveShortComplex F
    have hS : S.ShortExact := injectiveShortComplex_shortExact F
    have hzero : CategoryTheory.Sheaf.H.map S.f 1 α = 0 :=
      Subsingleton.elim (α := etaleH (Spec (.of Ω)) (Injective.under F) 1) _ _
    obtain ⟨β, hβ⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS α hzero rfl
    let e₀ := CategoryTheory.Sheaf.H.equiv₀ S.X₃ (isTerminalEtale (Spec (.of Ω)))
    have : Epi S.g := hS.epi_g
    obtain ⟨y, hy⟩ := globalSections_surjective_of_epi_isSepClosed Ω S.g (e₀ β)
    have heq : β = CategoryTheory.Sheaf.H.map S.g 0
        ((CategoryTheory.Sheaf.H.equiv₀ S.X₂ (isTerminalEtale (Spec (.of Ω)))).symm y) := by
      apply e₀.injective
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality (isTerminalEtale (Spec (.of Ω))) S.g]
      simpa using hy.symm
    rw [← hβ, heq]
    exact congrArg (fun f ↦ f.hom
      ((CategoryTheory.Sheaf.H.equiv₀ S.X₂ (isTerminalEtale (Spec (.of Ω)))).symm y))
      ((CategoryTheory.Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1)
  | succ q ih =>
    intro F
    refine subsingleton_of_forall_eq 0 fun α ↦ ?_
    let S := injectiveShortComplex F
    have hS : S.ShortExact := injectiveShortComplex_shortExact F
    have hzero : CategoryTheory.Sheaf.H.map S.f (q + 2) α = 0 :=
      Subsingleton.elim (α := etaleH (Spec (.of Ω)) (Injective.under F) (q + 2)) _ _
    obtain ⟨β, hβ⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS α hzero rfl
    have hβ0 : β = 0 := @Subsingleton.elim _ (ih S.X₃) β 0
    rw [← hβ, hβ0, map_zero]
    rfl

/-! ### Part 2: Finite Galois refinement of étale covers of `Spec k` -/

/-- Every covering sieve of `Spec k` in the small étale site contains `Spec L ⟶ Spec k` for
some finite Galois extension `L/k` in universe `u`. -/
theorem etaleCover_exists_galois_mem (k : Type u) [Field k]
    (R : Sieve (terminalEtale (Spec (.of k))))
    (hR : R ∈ (Spec (.of k)).smallEtaleTopology (terminalEtale (Spec (.of k)))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L) (_ : IsGalois k L),
      R (galoisStructMor k L) := by
  obtain ⟨𝒰, h𝒰, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hR
  obtain ⟨i, ⟨y, _⟩⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 (default : Spec (.of k))
  let j := (𝒰.X i).affineCover.idx y
  let U := (𝒰.X i).affineCover.X j
  obtain ⟨y₀, _⟩ := (𝒰.X i).affineCover.covers y
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  let g : Spec (.of Γ(U, ⊤)) ⟶ Spec (.of k) := U.isoSpec.inv ≫ (𝒰.X i).affineCover.f j ≫ 𝒰.f i
  have hg_etale : Etale g := by
    have : Etale ((𝒰.X i).affineCover.f j ≫ 𝒰.f i) :=
      Etale.etale_comp ((𝒰.X i).affineCover.f j) (𝒰.f i)
    exact Etale.etale_comp U.isoSpec.inv ((𝒰.X i).affineCover.f j ≫ 𝒰.f i)
  let φ : CommRingCat.of k ⟶ CommRingCat.of Γ(U, ⊤) := (Spec.fullyFaithful.preimage g).unop
  have hφ : Spec.map φ = g := Spec.fullyFaithful.map_preimage g
  let A := Γ(U, ⊤)
  algebraize [φ.hom]
  have hA_etale : Algebra.Etale k A := by
    have : Etale (Spec.map φ) := hφ.symm ▸ hg_etale
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at this
    exact RingHom.etale_algebraMap.mp this
  obtain ⟨I, _, Ai, _, _, e, hAi⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := k) (A := A)).mp hA_etale
  have hI_ne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton A := e.toEquiv.subsingleton
    let p : PrimeSpectrum A := U.isoSpec.hom y₀
    exact p.2.ne_top (Subsingleton.elim _ _)
  obtain ⟨t₀⟩ := hI_ne
  obtain ⟨_, _⟩ := hAi t₀
  let ι : Ai t₀ →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let eι : Ai t₀ ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : Algebra.IsSeparable k ι.fieldRange :=
    Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl k) eι.toRingEquiv
      (by ext x; exact congrArg Subtype.val (eι.commutes x).symm)
  have : Module.Finite k ι.fieldRange := Module.Finite.equiv eι.toLinearEquiv
  let L : IntermediateField k (AlgebraicClosure k) :=
    IntermediateField.normalClosure k ι.fieldRange (AlgebraicClosure k)
  have : Module.Finite k L := inferInstance
  have : IsGalois k L :=
    IsGalois.normalClosure_of_isSeparable k ι.fieldRange (AlgebraicClosure k)
  let α : A →ₐ[k] L :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure ι.fieldRange)).comp
      (ι.rangeRestrict.comp ((Pi.evalAlgHom k Ai t₀).comp e.toAlgHom))
  have hα_comp : φ ≫ CommRingCat.ofHom α.toRingHom = CommRingCat.ofHom (algebraMap k L) := by
    apply CommRingCat.hom_ext
    exact α.comp_algebraMap
  let _ : (𝒰.X i).Over (Spec (.of k)) := h𝒰.over i
  let _ : (𝒰.f i).IsOver (Spec (.of k)) := h𝒰.isOver_map i
  have hf_eq : (𝒰.X i ↘ Spec (.of k)) = 𝒰.f i :=
    (h𝒰.isOver_map i).1.symm.trans (Category.comp_id (𝒰.f i))
  let Z : (Spec (.of k)).Etale := @Scheme.asOverProp @Etale (𝒰.X i) (Spec (.of k)) (h𝒰.over i) (hP i)
  let f : Z ⟶ terminalEtale (Spec (.of k)) :=
    @Scheme.Hom.asOverProp @Etale (𝒰.X i) (Spec (.of k)) (𝒰.f i) (Spec (.of k))
      (h𝒰.over i) ⟨𝟙 (Spec (.of k))⟩ (h𝒰.isOver_map i) (hP i)
      (inferInstance : Etale (𝟙 (Spec (.of k))))
  let h : galoisSpecObj k L ⟶ Z :=
    MorphismProperty.Over.homMk
      (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ U.isoSpec.inv ≫ (𝒰.X i).affineCover.f j)
      (by
        show (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ U.isoSpec.inv ≫
            (𝒰.X i).affineCover.f j) ≫ (𝒰.X i ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom (algebraMap k L))
        rw [hf_eq]
        exact (Category.assoc (Spec.map (CommRingCat.ofHom α.toRingHom))
            (U.isoSpec.inv ≫ (𝒰.X i).affineCover.f j) (𝒰.f i)).trans
          ((congrArg (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ ·)
              (Category.assoc U.isoSpec.inv ((𝒰.X i).affineCover.f j) (𝒰.f i))).trans
            ((congrArg (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ ·) hφ.symm).trans
              ((Spec.map_comp φ (CommRingCat.ofHom α.toRingHom)).symm.trans
                (congrArg Spec.map hα_comp)))))
  have hf_mem : R f := hle _ _ (@Presieve.ofArrows.mk (Spec (.of k)).Etale inferInstance _ _ _ _ i)
  have hfac : h ≫ f = galoisStructMor k L := by
    apply MorphismProperty.Over.Hom.ext
    show (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ U.isoSpec.inv ≫
        (𝒰.X i).affineCover.f j) ≫ 𝒰.f i =
      Spec.map (CommRingCat.ofHom (algebraMap k L))
    rw [Category.assoc, Category.assoc]
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫ g = _
    rw [← hφ, ← Spec.map_comp, hα_comp]
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    hfac ▸ Sieve.downward_closed R hf_mem h⟩

/-! ### Part 3: Galois tensor isomorphism and Galois descent -/

/-- For a finite Galois extension `L/k`, `L ⊗[k] L ≃ₐ[L] (Gal(L/k) → L)` via
`a ⊗ₜ b ↦ fun σ ↦ a * σ b`. -/
noncomputable def galoisTensorEquivPi (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] :
    (L ⊗[k] L) ≃ₐ[L] (Gal(L/k) → L) :=
  let _ : DecidableEq Gal(L/k) := Classical.decEq _
  let ψ : (L ⊗[k] L) →ₐ[L] (Gal(L/k) → L) :=
    Algebra.TensorProduct.lift (Algebra.ofId L (Gal(L/k) → L))
      (AlgHom.pi (fun σ : Gal(L/k) ↦ σ.toAlgHom))
      (fun _ _ ↦ Commute.all _ _)
  have hsurj : Function.Surjective ψ.toLinearMap := by
    by_contra hns
    have hne : LinearMap.range ψ.toLinearMap ≠ ⊤ := fun htop ↦
      hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨v, hv⟩ : ∃ v : Gal(L/k) → L, v ∉ LinearMap.range ψ.toLinearMap := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨lam, hlam_v, hlam_range⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let c : Gal(L/k) → L := fun σ ↦ lam (Pi.single (M := fun _ : Gal(L/k) ↦ L) σ 1)
    have hlam_apply : ∀ w : Gal(L/k) → L, lam w = ∑ σ : Gal(L/k), c σ * w σ := by
      intro w
      have hw : w = ∑ σ : Gal(L/k), w σ • Pi.single (M := fun _ : Gal(L/k) ↦ L) σ (1 : L) := by
        ext τ
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    have hlin_zero : ∀ y : L, ∑ σ : Gal(L/k), c σ • (σ : L → L) y = 0 := by
      intro y
      have hmem : ψ (1 ⊗ₜ[k] y) ∈ LinearMap.range ψ.toLinearMap := ⟨1 ⊗ₜ[k] y, rfl⟩
      have h0 : lam (ψ (1 ⊗ₜ[k] y)) = 0 := by
        have := congrArg (fun S : Submodule L L ↦ lam (ψ (1 ⊗ₜ[k] y)) ∈ S) hlam_range
        simpa using (Submodule.mem_bot L).mp (hlam_range ▸ ⟨ψ (1 ⊗ₜ[k] y), hmem, rfl⟩)
      rw [hlam_apply] at h0
      simpa [ψ, Algebra.TensorProduct.lift_tmul, smul_eq_mul] using h0
    have hli : LinearIndependent L (fun σ : Gal(L/k) ↦ (σ : L → L)) :=
      (linearIndependent_monoidHom L L).comp (fun σ : Gal(L/k) ↦ (σ : L →* L))
        (fun σ τ h ↦ AlgEquiv.ext fun x ↦ DFunLike.ext_iff.mp h x)
    have hc_zero : ∀ σ : Gal(L/k), c σ = 0 := by
      have hsum : ∑ σ : Gal(L/k), c σ • (σ : L → L) = 0 := funext fun y ↦ by
        simpa [Finset.sum_apply] using hlin_zero y
      exact (Fintype.linearIndependent_iff.mp hli) c hsum
    apply hlam_v
    rw [hlam_apply]
    simp [hc_zero]
  have hfinrank : Module.finrank L (L ⊗[k] L) = Module.finrank L (Gal(L/k) → L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
    exact (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank k L)).symm
  have hbij : Function.Bijective ψ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj, hsurj⟩
  AlgEquiv.ofBijective ψ hbij

@[simp]
lemma galoisTensorEquivPi_tmul (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] (a b : L) (σ : Gal(L/k)) :
    galoisTensorEquivPi k L (a ⊗ₜ[k] b) σ = a * σ b := by
  change (Algebra.TensorProduct.lift (Algebra.ofId L (Gal(L/k) → L))
    (AlgHom.pi (fun τ : Gal(L/k) ↦ τ.toAlgHom))
    (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[k] b)) σ = a * σ b
  simp [Algebra.TensorProduct.lift_tmul]

/-- The morphisms `Spec L ⟶ Spec (Gal(L/k) → L)` induced by evaluation at each `σ ∈ Gal(L/k)`
are jointly surjective. -/
private lemma spec_pi_eval_surjective (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] :
    ⋃ σ : Gal(L/k), Set.range (Spec.map (CommRingCat.ofHom
      (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ))) = Set.univ := by
  classical
  ext p
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let p' : PrimeSpectrum (Gal(L/k) → L) := p
  have hprod : (∏ σ : Gal(L/k), (1 - Pi.single σ (1 : L))) ∈ p'.asIdeal := by
    have hz : (∏ σ : Gal(L/k), (1 - Pi.single σ (1 : L)) : Gal(L/k) → L) = 0 := by
      ext τ
      rw [Finset.prod_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ τ) ?_
      simp
    rw [hz]
    exact p'.asIdeal.zero_mem
  obtain ⟨σ, _, hσ⟩ := p'.isPrime.prod_mem_iff.mp hprod
  refine ⟨σ, (default : Spec (.of L)), ?_⟩
  apply PrimeSpectrum.ext
  have hker : RingHom.ker (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ) ≤ p'.asIdeal := by
    intro x hx
    have hxσ : x σ = 0 := hx
    have hmul : x = x * (1 - Pi.single σ (1 : L)) := by
      ext τ
      by_cases h : τ = σ
      · subst h; simp [hxσ]
      · simp [Pi.single_eq_of_ne h]
    rw [hmul]
    exact p'.asIdeal.mul_mem_left x hσ
  have hmax : (RingHom.ker (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (Function.surjective_eval σ)
  change RingHom.ker (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ) = p'.asIdeal
  exact hmax.eq_of_le p'.isPrime.ne_top hker

private lemma spec_eval_comp_tensorEquiv_includeLeft (k L : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] (σ : Gal(L/k)) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫
      Spec.map (CommRingCat.ofHom (galoisTensorEquivPi k L).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := k) (A := L) (B := L))) = 𝟙 (Spec (.of L)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of L)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change galoisTensorEquivPi k L (a ⊗ₜ[k] 1) σ = a
  simp [galoisTensorEquivPi_tmul]

private lemma spec_eval_comp_tensorEquiv_includeRight (k L : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] (σ : Gal(L/k)) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫
      Spec.map (CommRingCat.ofHom (galoisTensorEquivPi k L).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := k) (A := L) (B := L)).toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change galoisTensorEquivPi k L (1 ⊗ₜ[k] b) σ = σ b
  simp [galoisTensorEquivPi_tmul]

/-- **Galois descent for étale abelian sheaves** over `Spec k`: for any finite Galois extension
`L/k` and any `y ∈ F(Spec L)` fixed by every `σ ∈ Gal(L/k)`, there exists a unique `x ∈ F(Spec k)`
restricting to `y`. -/
theorem galois_descent_existsUnique (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L]
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u})
    (y : F.obj.obj (op (galoisSpecObj k L)))
    (hy : ∀ σ : Gal(L/k), F.obj.map (galoisAutMor k L σ).op y = y) :
    ∃! x : F.obj.obj (op (terminalEtale (Spec (.of k)))),
      F.obj.map (galoisStructMor k L).op x = y := by
  let X := Spec (.of k)
  let Z := galoisSpecObj k L
  let π := galoisStructMor k L
  have : Surjective π.left :=
    ⟨fun _ ↦ ⟨(default : Spec (.of L)), Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have hcov : Sieve.ofArrows (fun _ : PUnit.{1} ↦ Z) (fun _ ↦ π) ∈
      X.smallEtaleTopology (terminalEtale X) :=
    ofArrows_singleton_mem_smallEtaleTopology π
  have hF_type : Presieve.IsSheaf X.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology F.obj (forget AddCommGrpCat.{u}) F.2)
  have hsf := hF_type _ hcov
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_arrows_iff_pullbacks] at hsf
  have hcompat : Presieve.Arrows.PullbackCompatible (F.obj ⋙ forget AddCommGrpCat.{u})
      (fun _ : PUnit.{1} ↦ π) (fun _ ↦ y) := by
    intro _ _
    let P := pullback π π
    let p₁ : P ⟶ Z := pullback.fst π π
    let p₂ : P ⟶ Z := pullback.snd π π
    let isoRing : CommRingCat.of (L ⊗[k] L) ≅ CommRingCat.of (Gal(L/k) → L) :=
      { hom := CommRingCat.ofHom (galoisTensorEquivPi k L).toRingHom
        inv := CommRingCat.ofHom (galoisTensorEquivPi k L).symm.toRingHom
        hom_inv_id := by
          apply CommRingCat.hom_ext; apply RingHom.ext
          exact (galoisTensorEquivPi k L).symm_apply_apply
        inv_hom_id := by
          apply CommRingCat.hom_ext; apply RingHom.ext
          exact (galoisTensorEquivPi k L).apply_symm_apply }
    let e1 := PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X) π π
    let e2 := pullbackSpecIso k L L
    let e3 := (Scheme.Spec.mapIso isoRing.op).symm
    let hP_iso : P.left ≅ Spec (.of (Gal(L/k) → L)) := e1 ≪≫ e2 ≪≫ e3
    have h1 : hP_iso.inv ≫ p₁.left =
        Spec.map (CommRingCat.ofHom (galoisTensorEquivPi k L).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := k) (A := L) (B := L))) :=
      (Category.assoc (e3.inv ≫ e2.inv) e1.inv p₁.left).trans
        ((congrArg ((e3.inv ≫ e2.inv) ≫ ·)
            (PreservesPullback.iso_inv_fst (Scheme.Etale.forget X ⋙ Over.forget X) π π)).trans
          ((Category.assoc e3.inv e2.inv _).trans
            (congrArg (e3.inv ≫ ·) (pullbackSpecIso_inv_fst k L L))))
    have h2 : hP_iso.inv ≫ p₂.left =
        Spec.map (CommRingCat.ofHom (galoisTensorEquivPi k L).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := k) (A := L) (B := L)).toRingHom) :=
      (Category.assoc (e3.inv ≫ e2.inv) e1.inv p₂.left).trans
        ((congrArg ((e3.inv ≫ e2.inv) ≫ ·)
            (PreservesPullback.iso_inv_snd (Scheme.Etale.forget X ⋙ Over.forget X) π π)).trans
          ((Category.assoc e3.inv e2.inv _).trans
            (congrArg (e3.inv ≫ ·) (pullbackSpecIso_inv_snd k L L))))
    have hfst (σ : Gal(L/k)) :
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫
          hP_iso.inv ≫ p₁.left = 𝟙 (Spec (.of L)) :=
      (congrArg (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫ ·) h1).trans
        (spec_eval_comp_tensorEquiv_includeLeft k L σ)
    let ev (σ : Gal(L/k)) :=
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ))
    have hp1w : P.hom = p₁.left ≫ π.left := p₁.w.symm
    let ι (σ : Gal(L/k)) : Z ⟶ P :=
      MorphismProperty.Over.homMk (ev σ ≫ hP_iso.inv)
        ((congrArg ((ev σ ≫ hP_iso.inv) ≫ ·) hp1w).trans
          ((Category.assoc (ev σ) hP_iso.inv (p₁.left ≫ π.left)).trans
            ((congrArg (ev σ ≫ ·) (Category.assoc hP_iso.inv p₁.left π.left).symm).trans
              ((Category.assoc (ev σ) (hP_iso.inv ≫ p₁.left) π.left).symm.trans
                ((congrArg (· ≫ π.left) (hfst σ)).trans (Category.id_comp π.left))))))
    have hι_cov : Sieve.ofArrows (fun _ : Gal(L/k) ↦ Z) ι ∈ X.smallEtaleTopology P := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      have hsurj := spec_pi_eval_surjective k L
      ext w
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      have hw : hP_iso.hom w ∈ Set.univ := Set.mem_univ _
      rw [← hsurj, Set.mem_iUnion] at hw
      obtain ⟨σ, z, hz⟩ := hw
      refine ⟨σ, z, ?_⟩
      change hP_iso.inv (Spec.map (CommRingCat.ofHom
        (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) z) = w
      rw [hz]
      change (hP_iso.hom ≫ hP_iso.inv) w = w
      simp
    apply (hF_type.isSeparated _ hι_cov).ext
    rintro W f ⟨_, h, _, ⟨σ⟩, rfl⟩
    have hι_p₁ : ι σ ≫ p₁ = 𝟙 Z := by
      apply MorphismProperty.Over.Hom.ext
      show (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫
          hP_iso.inv) ≫ p₁.left = 𝟙 (Spec (.of L))
      rw [Category.assoc, hfst σ]
    have hι_p₂ : ι σ ≫ p₂ = galoisAutMor k L σ := by
      apply MorphismProperty.Over.Hom.ext
      show (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫
          hP_iso.inv) ≫ p₂.left = Spec.map (CommRingCat.ofHom σ.toRingHom)
      exact (Category.assoc _ _ _).trans
        ((congrArg (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Gal(L/k) ↦ L) σ)) ≫ ·) h2).trans
          (spec_eval_comp_tensorEquiv_includeRight k L σ))
    have hagree : F.obj.map (ι σ).op (F.obj.map p₁.op y) =
        F.obj.map (ι σ).op (F.obj.map p₂.op y) := by
      rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, hι_p₁, op_id,
        F.obj.map_id, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, hι_p₂]
      exact (hy σ).symm
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [op_comp, F.obj.map_comp]
    exact congrArg (F.obj.map h.op) hagree
  obtain ⟨x, hx, huniq⟩ := hsf (fun _ ↦ y) hcompat
  exact ⟨x, hx PUnit.unit, fun x' hx' ↦ huniq x' (fun _ ↦ hx')⟩

/-- Every section of an étale abelian sheaf over `Spec k` restricts to a `Gal(L/k)`-invariant
section over `Spec L`. -/
lemma galois_descent_invariant (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L]
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u})
    (x : F.obj.obj (op (terminalEtale (Spec (.of k)))))
    (σ : Gal(L/k)) :
    F.obj.map (galoisAutMor k L σ).op (F.obj.map (galoisStructMor k L).op x) =
      F.obj.map (galoisStructMor k L).op x := by
  have hcomp : galoisAutMor k L σ ≫ galoisStructMor k L = galoisStructMor k L :=
    MorphismProperty.Over.Hom.ext (galoisAutMor k L σ).w
  rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, hcomp]

/-- A section `y ∈ F(Spec L)` descends (uniquely) along `Spec L ⟶ Spec k` if and only if it is
invariant under `Gal(L/k)`. -/
theorem galois_descent_iff (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsGalois k L]
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u})
    (y : F.obj.obj (op (galoisSpecObj k L))) :
    (∃! x : F.obj.obj (op (terminalEtale (Spec (.of k)))),
      F.obj.map (galoisStructMor k L).op x = y) ↔
    ∀ σ : Gal(L/k), F.obj.map (galoisAutMor k L σ).op y = y :=
  ⟨fun ⟨x, hx, _⟩ σ ↦ hx ▸ galois_descent_invariant k L F x σ,
    galois_descent_existsUnique k L F y⟩

/-! ### Part 4: Hilbert's Theorem 90 for étale cohomology -/

/-- **Hilbert's Theorem 90 for étale cohomology** (Milne Ch. III, Prop. 4.9 / Tag 03QV):
for every field `k : Type u`, `H¹_ét(Spec k, 𝔾_m) = 0`. -/
theorem subsingleton_etaleH1_gm_spec_field (k : Type u) [Field k] :
    Subsingleton (etaleH (Spec (.of k)) (gmSheaf (Spec (.of k))) 1) := by
  let X := Spec (.of k)
  let S := injectiveShortComplex (gmSheaf X)
  have hS : S.ShortExact := injectiveShortComplex_shortExact (gmSheaf X)
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  have hzero : CategoryTheory.Sheaf.H.map S.f 1 α = 0 :=
    Subsingleton.elim (α := etaleH X (Injective.under (gmSheaf X)) 1) _ _
  obtain ⟨β, hβ⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁ hS α hzero rfl
  let eQ := CategoryTheory.Sheaf.H.equiv₀ S.X₃ (isTerminalEtale X)
  let q : S.X₃.obj.obj (op (terminalEtale X)) := eQ β
  have : Epi S.g := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} S.g).mpr inferInstance
  have hmem := Presheaf.imageSieve_mem X.smallEtaleTopology S.g.hom q
  obtain ⟨L, _, _, _, _, hL_mem⟩ := etaleCover_exists_galois_mem k _ hmem
  let Z := galoisSpecObj k L
  let π := galoisStructMor k L
  obtain ⟨z, hz⟩ := hL_mem
  have hker_fork : IsLimit (KernelFork.ofι (S.f.hom.app (op Z))
      (show S.f.hom.app (op Z) ≫ S.g.hom.app (op Z) = 0 from
        congrArg (fun φ ↦ φ.hom.app (op Z)) S.zero)) := by
    have : Mono S.f := hS.mono_f
    have hK : IsLimit (KernelFork.ofι S.f S.zero) := hS.exact.fIsKernel
    let G := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op Z)
    have hK_ev : IsLimit (G.mapCone (KernelFork.ofι S.f S.zero)) :=
      isLimitOfPreserves G hK
    let eD : parallelPair (S.g.hom.app (op Z)) 0 ≅ parallelPair S.g 0 ⋙ G :=
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp [G]) (by simp [G])
    let c₀ := KernelFork.ofι (S.f.hom.app (op Z))
      (show S.f.hom.app (op Z) ≫ S.g.hom.app (op Z) = 0 from
        congrArg (fun φ ↦ φ.hom.app (op Z)) S.zero)
    let c₁ := G.mapCone (KernelFork.ofι S.f S.zero)
    exact (IsLimit.postcomposeHomEquiv eD c₀)
      (hK_ev.ofIsoLimit (Cone.ext (c := c₁) (c' := (Cone.postcompose eD.hom).obj c₀)
        (Iso.refl _) fun j ↦ by
          cases j
          · simp [c₁, c₀, eD, G]
          · simp [c₁, c₀, eD, G]
            exact (congrArg (fun φ ↦ φ.hom.app (op Z)) S.zero).symm))
  have hf_inj : Function.Injective (S.f.hom.app (op Z)) := by
    have : Mono (S.f.hom.app (op Z)) := Limits.mono_of_isLimit_fork hker_fork
    exact (AddCommGrpCat.mono_iff_injective _).mp this
  let isoL : CommRingCat.of L ≅ Γ(Z.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of L)).symm
  let unitEquivL : Lˣ ≃* (Γ(Z.left, ⊤))ˣ :=
    { toFun := Units.map isoL.hom.hom.toMonoidHom
      invFun := Units.map isoL.inv.hom.toMonoidHom
      left_inv := fun u ↦ by
        apply Units.ext
        change (isoL.hom ≫ isoL.inv).hom (u : L) = (u : L)
        simp
      right_inv := fun u ↦ by
        apply Units.ext
        change (isoL.inv ≫ isoL.hom).hom (u : Γ(Z.left, ⊤)) = (u : Γ(Z.left, ⊤))
        simp
      map_mul' := map_mul _ }
  have hunitEquivL_nat : ∀ (σ : Gal(L/k)) (u : Lˣ),
      Units.map (galoisAutMor k L σ).left.appTop.hom.toMonoidHom (unitEquivL u) =
        unitEquivL (σ • u) := by
    intro σ u
    apply Units.ext
    have hcomm := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingHom)
    have h := congrArg (fun φ : CommRingCat.of L ⟶ Γ(Spec (.of L), ⊤) ↦ φ.hom (u : L)) hcomm
    exact h.symm
  have hex_cocycle : ∀ σ : Gal(L/k), ∃ u : Lˣ,
      S.f.hom.app (op Z) (Additive.ofMul (unitEquivL u)) =
        S.X₂.obj.map (galoisAutMor k L σ).op z - z := by
    intro σ
    have hcomp : galoisAutMor k L σ ≫ π = π := by
      apply MorphismProperty.Over.Hom.ext
      exact (galoisAutMor k L σ).w
    have hp_zero : S.g.hom.app (op Z) (S.X₂.obj.map (galoisAutMor k L σ).op z - z) = 0 := by
      rw [map_sub]
      have hnat : (S.g.hom.app (op Z)) (S.X₂.obj.map (galoisAutMor k L σ).op z) =
          (S.X₃.obj.map (galoisAutMor k L σ).op) ((S.g.hom.app (op Z)) z) :=
        congrArg (fun φ ↦ φ.hom z) (S.g.hom.naturality (galoisAutMor k L σ).op)
      rw [hnat, hz, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, hcomp, sub_self]
    let d : S.X₂.obj.obj (op Z) := S.X₂.obj.map (galoisAutMor k L σ).op z - z
    let liftHom : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ S.X₂.obj.obj (op Z) :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n ↦ n.down • d)
        (fun m n ↦ add_zsmul d m.down n.down))
    have hcond : liftHom ≫ S.g.hom.app (op Z) = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      change (S.g.hom.app (op Z)) (n.down • d) = 0
      rw [map_zsmul, hp_zero, zsmul_zero]
    let kfork : KernelFork (S.g.hom.app (op Z)) := KernelFork.ofι liftHom hcond
    let w : Additive (Γ(Z.left, ⊤)ˣ) := (hker_fork.lift kfork).hom (ULift.up 1)
    refine ⟨unitEquivL.symm (Additive.toMul w), ?_⟩
    have hw : S.f.hom.app (op Z) w = d := by
      have hfac := congrArg (fun φ ↦ φ.hom (ULift.up 1)) (hker_fork.fac kfork .zero)
      simpa [liftHom, kfork] using hfac
    have hww : Additive.ofMul (unitEquivL (unitEquivL.symm (Additive.toMul w))) = w := by
      rw [unitEquivL.apply_symm_apply]
      rfl
    exact (congrArg (S.f.hom.app (op Z)) hww).trans hw
  choose f hf using hex_cocycle
  let f_app : Additive (Γ(Z.left, ⊤)ˣ) →+ S.X₂.obj.obj (op Z) := (S.f.hom.app (op Z)).hom
  have hcocycle : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply unitEquivL.injective
    apply Additive.ofMul.injective
    apply hf_inj
    have hσ_nat : ∀ a : Lˣ,
        S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (σ • a))) =
          S.X₂.obj.map (galoisAutMor k L σ).op
            (S.f.hom.app (op Z) (Additive.ofMul (unitEquivL a))) := by
      intro a
      have hnat : (S.f.hom.app (op Z))
            (S.X₁.obj.map (galoisAutMor k L σ).op (Additive.ofMul (unitEquivL a))) =
          (S.X₂.obj.map (galoisAutMor k L σ).op)
            ((S.f.hom.app (op Z)) (Additive.ofMul (unitEquivL a))) :=
        congrArg (fun φ ↦ φ.hom (Additive.ofMul (unitEquivL a)))
          (S.f.hom.naturality (galoisAutMor k L σ).op)
      rw [← hnat]
      congr 1
      exact congrArg Additive.ofMul (hunitEquivL_nat σ a).symm
    have hmul_mor : galoisAutMor k L (σ * τ) = galoisAutMor k L σ ≫ galoisAutMor k L τ := by
      apply MorphismProperty.Over.Hom.ext
      show Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
      rw [← Spec.map_comp]
      rfl
    have h1 := hf (σ * τ)
    have h2 : f_app (Additive.ofMul (unitEquivL (σ • f τ * f σ))) =
        f_app (Additive.ofMul (unitEquivL (σ • f τ))) +
        f_app (Additive.ofMul (unitEquivL (f σ))) := by
      rw [map_mul unitEquivL, ofMul_mul, map_add f_app]
    change f_app (Additive.ofMul (unitEquivL (f (σ * τ)))) =
      f_app (Additive.ofMul (unitEquivL (σ • f τ * f σ)))
    rw [h2]
    change S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (f (σ * τ)))) =
      S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (σ • f τ))) +
      S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (f σ)))
    rw [h1, hσ_nat (f τ), hf τ, hf σ, map_sub,
      ← CategoryTheory.Functor.map_comp_apply, ← op_comp, ← hmul_mor]
    abel
  obtain ⟨γ, hγ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcocycle
  let z' : S.X₂.obj.obj (op Z) := z - S.f.hom.app (op Z) (Additive.ofMul (unitEquivL γ))
  have hz'_g : S.g.hom.app (op Z) z' = S.X₃.obj.map π.op q := by
    rw [map_sub, hz]
    have h0 : S.g.hom.app (op Z) (S.f.hom.app (op Z) (Additive.ofMul (unitEquivL γ))) = 0 :=
      congrArg (fun φ : S.X₁.obj.obj (op Z) ⟶ S.X₃.obj.obj (op Z) ↦
        φ.hom (Additive.ofMul (unitEquivL γ))) (congrArg (fun ψ ↦ ψ.hom.app (op Z)) S.zero)
    rw [h0, sub_zero]
  have hz'_inv : ∀ σ : Gal(L/k), S.X₂.obj.map (galoisAutMor k L σ).op z' = z' := by
    intro σ
    apply sub_eq_zero.mp
    rw [map_sub]
    have hσ_nat : S.X₂.obj.map (galoisAutMor k L σ).op
        (S.f.hom.app (op Z) (Additive.ofMul (unitEquivL γ))) =
        S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (σ • γ))) := by
      have hnat : (S.f.hom.app (op Z))
            (S.X₁.obj.map (galoisAutMor k L σ).op (Additive.ofMul (unitEquivL γ))) =
          (S.X₂.obj.map (galoisAutMor k L σ).op)
            ((S.f.hom.app (op Z)) (Additive.ofMul (unitEquivL γ))) :=
        congrArg (fun φ ↦ φ.hom (Additive.ofMul (unitEquivL γ)))
          (S.f.hom.naturality (galoisAutMor k L σ).op)
      rw [← hnat]
      congr 1
      exact congrArg Additive.ofMul (hunitEquivL_nat σ γ)
    rw [hσ_nat]
    have hdiff : S.X₂.obj.map (galoisAutMor k L σ).op z - z =
        f_app (Additive.ofMul (unitEquivL (σ • γ))) -
        f_app (Additive.ofMul (unitEquivL γ)) := by
      rw [← hf σ, ← hγ σ]
      change f_app (Additive.ofMul (unitEquivL (σ • γ / γ))) =
        f_app (Additive.ofMul (unitEquivL (σ • γ))) - f_app (Additive.ofMul (unitEquivL γ))
      rw [map_div unitEquivL, ofMul_div, map_sub f_app]
    calc (S.X₂.obj.map (galoisAutMor k L σ).op z -
            S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (σ • γ)))) -
          (z - S.f.hom.app (op Z) (Additive.ofMul (unitEquivL γ)))
        = (S.X₂.obj.map (galoisAutMor k L σ).op z - z) -
          (S.f.hom.app (op Z) (Additive.ofMul (unitEquivL (σ • γ))) -
            S.f.hom.app (op Z) (Additive.ofMul (unitEquivL γ))) := by abel
      _ = 0 := sub_eq_zero.mpr hdiff
  obtain ⟨y, hy, _⟩ := galois_descent_existsUnique k L S.X₂ z' hz'_inv
  have hpy : S.g.hom.app (op (terminalEtale X)) y = q := by
    have : Surjective π.left :=
      ⟨fun _ ↦ ⟨(default : Spec (.of L)), Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} ↦ Z) (fun _ ↦ π) ∈
        X.smallEtaleTopology (terminalEtale X) :=
      ofArrows_singleton_mem_smallEtaleTopology π
    have hQ_type : Presieve.IsSheaf X.smallEtaleTopology
        (S.X₃.obj ⋙ forget AddCommGrpCat.{u}) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        (Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology S.X₃.obj
          (forget AddCommGrpCat.{u}) S.X₃.2)
    apply (hQ_type.isSeparated _ hcov).ext
    rintro W f ⟨_, h, _, ⟨_⟩, rfl⟩
    have hbase : S.X₃.obj.map π.op (S.g.hom.app (op (terminalEtale X)) y) =
        S.X₃.obj.map π.op q := by
      have hnat := congrArg (fun φ ↦ φ y) (S.g.hom.naturality π.op)
      dsimp at hnat
      rw [← hnat, hy, hz'_g]
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [op_comp, Functor.map_comp]
    exact congrArg (S.X₃.obj.map h.op) hbase
  have hβ_eq : β = CategoryTheory.Sheaf.H.map S.g 0
      ((CategoryTheory.Sheaf.H.equiv₀ S.X₂ (isTerminalEtale X)).symm y) := by
    apply eQ.injective
    rw [← CategoryTheory.Sheaf.H.equiv₀_naturality (isTerminalEtale X) S.g]
    simpa [q] using hpy.symm
  rw [← hβ, hβ_eq]
  exact congrArg (fun f ↦ f.hom
    ((CategoryTheory.Sheaf.H.equiv₀ S.X₂ (isTerminalEtale X)).symm y))
    ((CategoryTheory.Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1)

/-! ### Part 5: Kummer isomorphism over fields and non-vacuous witnesses -/

/-- Helper: `n : ℕ` with `(n : k) ≠ 0` is invertible in `Γ(Spec k, ⊤)`. -/
lemma isUnit_spec_natCast (k : Type u) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) :
    IsUnit (n : Γ(Spec (.of k), ⊤)) := by
  have := (Ne.isUnit hn).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  simpa using this

/-- **Kummer isomorphism over a field** (Milne Ch. III, §4 / Tag 03PL, Tag 03QV):
for any field `k : Type u` and `n : ℕ` with `(n : k) ≠ 0`,
`kˣ / (kˣ)^n ≃* Multiplicative H¹_ét(Spec k, μ_n)`. -/
noncomputable def kummerFieldEquiv (k : Type u) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) :
    (kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range) ≃*
      Multiplicative (etaleH (Spec (.of k)) (muSheaf (Spec (.of k)) n) 1) :=
  let X := Spec (.of k)
  let hnX := isUnit_spec_natCast k n hn
  let isoΓ : kˣ ≃* (Γ(X, ⊤))ˣ :=
    { toFun := Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom
      invFun := Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.toMonoidHom
      left_inv := fun u ↦ by
        apply Units.ext
        change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom (u : k) = (u : k)
        simp
      right_inv := fun u ↦ by
        apply Units.ext
        change ((Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom (u : Γ(X, ⊤)) = (u : Γ(X, ⊤))
        simp
      map_mul' := map_mul _ }
  let φ : kˣ →* Multiplicative (etaleH X (muSheaf X n) 1) :=
    (AddMonoidHom.toMultiplicative (kummerConnecting X n hnX)).comp isoΓ.toMonoidHom
  have hker : φ.ker = (powMonoidHom n : kˣ →* kˣ).range := by
    ext u
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range, powMonoidHom_apply]
    change kummerConnecting X n hnX (Additive.ofMul (isoΓ u)) = 0 ↔ ∃ v : kˣ, v ^ n = u
    rw [kummerConnecting_eq_zero_iff]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨isoΓ.symm v, by rw [← map_pow, hv, isoΓ.symm_apply_apply]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨isoΓ v, (map_pow isoΓ v n).symm⟩
  have hsurj : Function.Surjective φ := by
    intro α
    have hzero : CategoryTheory.Sheaf.H.map (muToGm X n) 1 (Multiplicative.toAdd α) = 0 :=
      @Subsingleton.elim _ (subsingleton_etaleH1_gm_spec_field k) _ _
    obtain ⟨u, hu⟩ := (kummer_exact_at_H1_mu X n hnX (Multiplicative.toAdd α)).mp hzero
    refine ⟨isoΓ.symm u, ?_⟩
    change Multiplicative.ofAdd
      (kummerConnecting X n hnX (Additive.ofMul (isoΓ (isoΓ.symm u)))) = α
    simp [hu]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Evaluation of `kummerFieldEquiv` on the class of a unit `u ∈ kˣ`. -/
@[simp]
lemma kummerFieldEquiv_apply_mk (k : Type u) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) (u : kˣ) :
    kummerFieldEquiv k n hn (QuotientGroup.mk u) =
      Multiplicative.ofAdd (kummerConnecting (Spec (.of k)) n (isUnit_spec_natCast k n hn)
        (Additive.ofMul
          (Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom u))) :=
  rfl

/-- Concrete non-vacuous witness: `H¹_ét(Spec ℚ, μ₂)` is nontrivial (since `-1 ∈ ℚˣ` is not a
square). -/
theorem nontrivial_etaleH1_mu_two_rat :
    Nontrivial (etaleH (Spec (.of ℚ)) (muSheaf (Spec (.of ℚ)) 2) 1) := by
  have hn : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  let e := kummerFieldEquiv ℚ 2 hn
  have hne : (QuotientGroup.mk (-1 : ℚˣ) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff] at h
    obtain ⟨v, hv⟩ := h
    have hsq : (v : ℚ) ^ 2 = -1 := by simpa using congrArg Units.val hv
    have hnn : (0 : ℚ) ≤ (v : ℚ) ^ 2 := sq_nonneg (v : ℚ)
    linarith
  exact ⟨⟨Multiplicative.toAdd (e (QuotientGroup.mk (-1 : ℚˣ))), 0, fun heq ↦
    hne (e.injective (by simpa using congrArg Multiplicative.ofAdd heq))⟩⟩

/-- Concrete vanishing witness: over any separably closed field `Ω`, `H¹_ét(Spec Ω, μ_n) = 0`. -/
theorem subsingleton_etaleH1_mu_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (n : ℕ) : Subsingleton (etaleH (Spec (.of Ω)) (muSheaf (Spec (.of Ω)) n) 1) :=
  subsingleton_etaleH_succ_of_isSepClosed Ω 0 (muSheaf (Spec (.of Ω)) n)

end TruthMines.Core.Geometry.EtaleMotives
