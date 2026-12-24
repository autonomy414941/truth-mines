/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.UnitarySatakeRoots
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalParameterCriterion

/-! # The continuous Hilbert contragredient of the entire adelic action

Unlike the full smooth algebraic dual of one local restriction, this is a
single global representation by bounded operators. Its action on Satake
parameters is a statement in the native adelic predicate. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation CompactOpenHecke Global TruthMines.Core.NumberTheory.Arith Filter
open scoped BigOperators InnerProductSpace ComplexConjugate

variable {U E : Type*} [Group U] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The genuine inverse-precomposition action on the continuous dual,
defined even before imposing unitarity or strong continuity. -/
def hilbertContragredient (ρ : U →* (E →L[ℂ] E)) :
    U →* (StrongDual ℂ E →L[ℂ] StrongDual ℂ E) where
  toFun g := ContinuousLinearMap.precomp ℂ (ρ g⁻¹)
  map_one' := by ext f x; change f (ρ (1:U)⁻¹ x) = f x; simp
  map_mul' g h := by
    ext f x
    change f (ρ (g*h)⁻¹ x) = f (ρ h⁻¹ (ρ g⁻¹ x))
    rw [mul_inv_rev, map_mul]; rfl

theorem hilbertContragredient_apply (ρ : U →* (E →L[ℂ] E)) (g : U) (f : StrongDual ℂ E) (x : E) :
    hilbertContragredient ρ g f x = f (ρ g⁻¹ x) := rfl

variable [CompleteSpace E]

/-- The usual Hilbert structure on the strong complex dual, with
the usual norm and complex scalar action. Riesz is conjugate-linear. -/
scoped instance strongDualInnerProductSpace : InnerProductSpace ℂ (StrongDual ℂ E) where
  __ := (inferInstance : NormedSpace ℂ (StrongDual ℂ E))
  inner x y := inner ℂ ((InnerProductSpace.toDual ℂ E).symm y) ((InnerProductSpace.toDual ℂ E).symm x)
  norm_sq_eq_re_inner x := by
    rw [show ‖x‖ = ‖(InnerProductSpace.toDual ℂ E).symm x‖ from ((InnerProductSpace.toDual ℂ E).symm.norm_map x).symm]
    exact (inner_self_eq_norm_sq _).symm
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by simp only [map_add, inner_add_right]
  smul_left x y r := by
    change inner ℂ ((InnerProductSpace.toDual ℂ E).symm y) ((InnerProductSpace.toDual ℂ E).symm (r • x)) =
      (starRingEnd ℂ r) * inner ℂ ((InnerProductSpace.toDual ℂ E).symm y) ((InnerProductSpace.toDual ℂ E).symm x)
    rw [(InnerProductSpace.toDual ℂ E).symm.map_smulₛₗ]
    exact inner_smul_right _ _ _

/-- Riesz intertwines a unitary action with the actual adelic inverse
precomposition on bounded functionals; it conjugates scalars. -/
theorem hilbertContragredient_riesz (ρ : U →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (g : U) (x : E) :
    hilbertContragredient ρ g (InnerProductSpace.toDual ℂ E x) =
      InnerProductSpace.toDual ℂ E (ρ g x) := by
  ext y
  change inner ℂ x (ρ g⁻¹ y) = inner ℂ (ρ g x) y
  rw [← hu, ContinuousLinearMap.adjoint_inner_right]

/-- The actual global continuous dual of a unitary representation is
unitary for the standard dual Hilbert structure. -/
theorem hilbertContragredient_unitary (ρ : U →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (g : U) :
    (hilbertContragredient ρ g).adjoint = hilbertContragredient ρ g⁻¹ := by
  let J := InnerProductSpace.toDual ℂ E
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨x,rfl⟩ := J.surjective f
  apply ext_inner_right ℂ
  intro l
  obtain ⟨y,rfl⟩ := J.surjective l
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (InnerProductSpace.toDual ℂ E x) (hilbertContragredient ρ g (InnerProductSpace.toDual ℂ E y)) =
    inner ℂ (hilbertContragredient ρ g⁻¹ (InnerProductSpace.toDual ℂ E x)) (InnerProductSpace.toDual ℂ E y)
  rw [hilbertContragredient_riesz ρ hu, hilbertContragredient_riesz ρ hu]
  change inner ℂ (J.symm (J (ρ g y))) (J.symm (J x)) = inner ℂ (J.symm (J y)) (J.symm (J (ρ g⁻¹ x)))
  simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [← hu, ContinuousLinearMap.adjoint_inner_right]

theorem hilbertContragredient_strongContinuous [TopologicalSpace U] (ρ : U →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (hcont : ∀ x : E, Continuous fun g => ρ g x)
    (f : StrongDual ℂ E) : Continuous fun g => hilbertContragredient ρ g f := by
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective f
  simp_rw [hilbertContragredient_riesz ρ hu]
  exact (InnerProductSpace.toDual ℂ E).continuous.comp (hcont x)

/-- Riesz transports the irreducibility criterion used by the native
adelic API, namely density of the complex span of every nonzero orbit. -/
theorem hilbertContragredient_irreducible (ρ : U →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hirr : ∀ x : E, x ≠ 0 → (Submodule.span ℂ (Set.range fun g : U => ρ g x)).topologicalClosure = ⊤)
    (f : StrongDual ℂ E) (hf : f ≠ 0) :
    (Submodule.span ℂ (Set.range fun g : U => hilbertContragredient ρ g f)).topologicalClosure = ⊤ := by
  let J := InnerProductSpace.toDual ℂ E
  obtain ⟨x,rfl⟩ := J.surjective f
  have hx : x ≠ 0 := fun h => hf (by rw [h, map_zero])
  let A := Submodule.span ℂ (Set.range fun g : U => hilbertContragredient ρ g (J x))
  let B := A.topologicalClosure
  let S := B.comap J.toLinearEquiv.toLinearMap
  have hle : Submodule.span ℂ (Set.range fun g : U => ρ g x) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change J (ρ g x) ∈ B
    rw [← hilbertContragredient_riesz ρ hu]
    exact A.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self g))
  have hclosed : IsClosed (S : Set E) := A.isClosed_topologicalClosure.preimage J.continuous
  have ht := Submodule.topologicalClosure_minimal _ hle hclosed
  rw [hirr x hx] at ht
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := J.surjective y
  exact ht (Submodule.mem_top (R := ℂ) (x := z))

/-- Riesz is bijective on the true fixed subspaces of a representation
and its global Hilbert contragredient, without assuming finite dimension. -/
def hilbertFixedRiesz (ρ : U →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (H : Subgroup U) :
    hilbertFixed ρ H ≃ₛₗ[starRingEnd ℂ] hilbertFixed (hilbertContragredient ρ) H where
  toFun x := ⟨InnerProductSpace.toDual ℂ E x.val, fun u =>
    (hilbertContragredient_riesz ρ hu u.val x.val).trans (congrArg (InnerProductSpace.toDual ℂ E) (x.property u))⟩
  invFun f := ⟨(InnerProductSpace.toDual ℂ E).symm f.val, fun u => by
    apply (InnerProductSpace.toDual ℂ E).injective
    change (InnerProductSpace.toDual ℂ E) (ρ u.val ((InnerProductSpace.toDual ℂ E).symm f.val)) = _
    rw [← hilbertContragredient_riesz ρ hu, LinearIsometryEquiv.apply_symm_apply]
    exact f.property u⟩
  left_inv x := Subtype.ext ((InnerProductSpace.toDual ℂ E).symm_apply_apply x.val)
  right_inv f := Subtype.ext ((InnerProductSpace.toDual ℂ E).apply_symm_apply f.val)
  map_add' x y := Subtype.ext (map_add (InnerProductSpace.toDual ℂ E) x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ (InnerProductSpace.toDual ℂ E) c x.val)

omit [CompleteSpace E] in
theorem hilbertContragredient_comp {T : Type*} [Group T] (ρ : U →* (E →L[ℂ] E)) (j : T →* U) :
    hilbertContragredient (ρ.comp j) = (hilbertContragredient ρ).comp j := by
  apply MonoidHom.ext
  intro t
  ext f x
  change f (ρ (j t⁻¹) x) = f (ρ (j t)⁻¹ x)
  rw [map_inv]

theorem doubleCoset_hilbertRiesz (ρ : U →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (H : Subgroup U) (g : U) (hf : (doubleCosetSupport H g).Finite)
    (w : hilbertFixed ρ H) :
    (doubleCosetOperator H g hf (underlyingRepresentation (hilbertContragredient ρ))
      (hilbertFixedRiesz ρ hu H w)).val =
      InnerProductSpace.toDual ℂ E (doubleCosetOperator H g hf (underlyingRepresentation ρ) w).val := by
  classical
  change (∑ c ∈ hf.toFinset, hilbertContragredient ρ (Quotient.out c) (InnerProductSpace.toDual ℂ E w.val)) =
    InnerProductSpace.toDual ℂ E (∑ c ∈ hf.toFinset, ρ (Quotient.out c) w.val)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun c _ => hilbertContragredient_riesz ρ hu (Quotient.out c) w.val)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem IsLocalSatakeParameter.hilbertDual_coset
    {v : FinPlace K} {τ : FinitePlaceGL (n+1) v →* (E →L[ℂ] E)} (hu : ∀ g, (τ g).adjoint = τ g⁻¹)
    {a : SatakeParameter (n+1)} (ha : IsLocalSatakeParameter v (underlyingRepresentation τ) a)
    (g : FinitePlaceGL (n+1) v) (x : hilbertFixed (hilbertContragredient τ) (Hyperspecial (n+1) v)) :
    doubleCosetOperator (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g)
      (underlyingRepresentation (hilbertContragredient τ)) x =
      star (parameterCharacter a (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g)))) • x := by
  let H := Hyperspecial (n+1) v
  obtain ⟨w,rfl⟩ := (hilbertFixedRiesz τ hu H).surjective x
  apply Subtype.ext
  calc
    _ = InnerProductSpace.toDual ℂ E (doubleCosetOperator H g (sphericalCosetSupport_finite v g)
        (underlyingRepresentation τ) w).val := doubleCoset_hilbertRiesz τ hu H g _ w
    _ = _ := by
      rw [ha.cosetAction g w]
      exact map_smulₛₗ (InnerProductSpace.toDual ℂ E) _ w.val

theorem IsLocalSatakeParameter.hilbertDual
    {v : FinPlace K} {τ : FinitePlaceGL (n+1) v →* (E →L[ℂ] E)} (hu : ∀ g, (τ g).adjoint = τ g⁻¹)
    {a : SatakeParameter (n+1)} (ha : IsLocalSatakeParameter v (underlyingRepresentation τ) a) :
    IsLocalSatakeParameter v (underlyingRepresentation (hilbertContragredient τ)) a.conj := by
  let H := Hyperspecial (n+1) v
  let : Nontrivial (hilbertFixed τ H) := ha.1
  refine ⟨(hilbertFixedRiesz τ hu H).symm.toEquiv.nontrivial,?_⟩
  let D := underlyingRepresentation (hilbertContragredient τ)
  have gen (h : AscendingWeight (n+1))
      (he : parameterCharacter a.conj (finitePlaceNormalizedSatake n v (cartanOperator v h)) =
        star (parameterCharacter a (finitePlaceNormalizedSatake n v (cartanOperator v h)))) :
      localHeckeAction v D (cartanOperator v h) =
        algebraMap ℂ (Module.End ℂ (sphericalInvariants v D))
          (parameterCharacter a.conj (finitePlaceNormalizedSatake n v (cartanOperator v h))) := by
    let g := uniformizerDiagonal v h.val
    apply LinearMap.ext
    intro x
    exact (trueDoubleCoset_acts H g (sphericalCosetSupport_finite v g) D x).trans
      ((ha.hilbertDual_coset hu g x).trans (congrArg (fun z : ℂ => z • x) he.symm))
  apply localHeckeHom_ext_generators
  · apply gen
    rw [finitePlaceNormalizedSatake_central, ← elementaryLaurent_top, parameterCharacter_conj_elementary]
  · intro i
    apply gen
    rw [finitePlaceNormalizedSatake_minuscule, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      parameterCharacter_conj_elementary, star_mul, star_satakeNormalizationUnit, mul_comm]

/-- The genuine **global** continuous dual has the conjugate Satake multiset
in the same native adelic predicate used for the original representation. -/
theorem IsAdelicSatakeParameter.hilbertContragredient
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    IsAdelicSatakeParameter (Spherical.hilbertContragredient ρ) v a.conj := by
  let j := placeGLEmbed (n+1) (.fin v)
  have hu' (g : FinitePlaceGL (n+1) v) : ((ρ.comp j) g).adjoint = (ρ.comp j) g⁻¹ := by
    simpa only [MonoidHom.comp_apply, map_inv] using hu (j g)
  have hl := ((adelicSatake_iff_local ρ v a).mp ha).hilbertDual hu'
  apply (adelicSatake_iff_local _ v a.conj).mpr
  simpa only [hilbertContragredient_comp] using hl

/-- The global Hilbert contragredient has a **unique** native parameter at
every unramified place of the original unitary action. -/
theorem IsAdelicSatakeParameter.existsUnique_hilbertDual
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    ∃! b : SatakeParameter (n+1), IsAdelicSatakeParameter (Spherical.hilbertContragredient ρ) v b := by
  let σ := Spherical.hilbertContragredient ρ
  have hd := ha.hilbertContragredient hu
  refine ⟨a.conj, hd, fun b hb => ?_⟩
  exact ((adelicSatake_iff_local σ v b).mp hb).unique ((adelicSatake_iff_local σ v a.conj).mp hd)

/-- A single bounded representation of the whole adele group represents
the reciprocal smooth-dual parameter at all its unramified places. -/
theorem IsAdelicSatakeParameter.hilbertDual_reciprocal
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a) :
    IsAdelicSatakeParameter (Spherical.hilbertContragredient ρ) v a.reciprocal := by
  rw [← ha.conj_eq_reciprocal hu]
  exact ha.hilbertContragredient hu

/-- The original and its one global Hilbert contragredient have their native
reciprocal Satake parameters simultaneously at almost all finite places. -/
theorem eventually_adelicSatake_with_hilbertContragredient [Nontrivial E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hcont : ∀ x : E, Continuous fun g => ρ g x)
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hirr : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤) :
    ∀ᶠ v : FinPlace K in Filter.cofinite, ∃! a : SatakeParameter (n+1),
      IsAdelicSatakeParameter ρ v a ∧
      IsAdelicSatakeParameter (Spherical.hilbertContragredient ρ) v a.reciprocal := by
  filter_upwards [eventually_existsUnique_adelicSatakeParameter ρ hcont hu hirr] with v hv
  obtain ⟨a,ha,uniq⟩ := hv.2
  exact ⟨a, ⟨ha,ha.hilbertDual_reciprocal hu⟩, fun b hb => uniq b hb.1⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical
