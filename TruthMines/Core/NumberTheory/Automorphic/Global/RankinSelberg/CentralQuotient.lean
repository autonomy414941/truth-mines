/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalPetersson

/-! # The actual full central automorphic quotient and its idele class fiber
Normalize the determinant modulus using the canonical split center. The leftover central
fiber on the rational norm-one quotient is precisely the norm-one idele class group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Topology MeasureTheory Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global

private def mapCosets {G L : Type*} [Group G] [Group L] (H : Subgroup G)
    (J : Subgroup L) (f : G →* L) (hf : H ≤ J.comap f) :
    G ⧸ H → L ⧸ J :=
  Quotient.map' f (fun x y h => by
    apply QuotientGroup.leftRel_apply.mpr
    have hh := hf (QuotientGroup.leftRel_apply.mp h)
    change f (x⁻¹ * y) ∈ J at hh
    simpa only [map_inv, map_mul] using hh)

private theorem continuous_mapCosets {G L : Type*} [Group G] [Group L]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L]
    (H : Subgroup G) (J : Subgroup L) (f : G →* L) (hf : H ≤ J.comap f) (hc : Continuous f) :
    Continuous (mapCosets H J f hf) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    ((QuotientGroup.continuous_mk (N := J)).comp hc)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The subgroup in the genuine Jacquet–Shalika quotient Z(A)GL_n(K)\GL_n(A). -/
def rationalFullCenter (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (AdelicGL n K) := (rationalGL n K).range ⊔ (scalarAdelicGL n (K := K)).range

abbrev fullCenterQuotient (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  AdelicGL n K ⧸ rationalFullCenter n K

abbrev restrictedFullCenter (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (rationalFullCenter n K).subgroupOf (normOneGL n K)

private theorem splitCenter_mem_rationalFullCenter (n : ℕ) (t : ℝ) :
    splitCenter (K := K) n t ∈ rationalFullCenter n K :=
  (show (scalarAdelicGL n (K := K)).range ≤ rationalFullCenter n K from le_sup_right)
    ⟨_,rfl⟩

private theorem projection_preserves_fullCenter (hn : 0 < n) :
    rationalFullCenter n K ≤ (restrictedFullCenter n K).comap (normOneProjection hn) := by
  intro g hg
  change g * (splitCenter (K := K) n (Real.log (determinantModulus n K g)))⁻¹ ∈ rationalFullCenter n K
  exact (rationalFullCenter n K).mul_mem hg
    ((rationalFullCenter n K).inv_mem (splitCenter_mem_rationalFullCenter _ _))

/-- Passing to norm one removes exactly the split real direction, even with
the full adelic center already divided out. -/
def fullCenterQuotientHomeomorph (hn : 0 < n) :
    (normOneGL n K ⧸ restrictedFullCenter n K) ≃ₜ fullCenterQuotient n K where
  toFun := mapCosets _ _ (normOneGL n K).subtype le_rfl
  invFun := mapCosets _ _ (normOneProjection hn) (projection_preserves_fullCenter hn)
  continuous_toFun := continuous_mapCosets _ _ _ _ continuous_subtype_val
  continuous_invFun := continuous_mapCosets _ _ _ _ (continuous_normOneProjection hn)
  left_inv := Quotient.ind' fun x => by
    change QuotientGroup.mk (normOneProjection hn x.val) = QuotientGroup.mk x
    rw [normOneProjection_normOne]
  right_inv := Quotient.ind' fun x => by
    change QuotientGroup.mk (normOneProjection hn x).val = QuotientGroup.mk x
    apply QuotientGroup.eq.mpr
    change (x * (splitCenter (K := K) n (Real.log (determinantModulus n K x)))⁻¹)⁻¹ * x ∈ _
    simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
      using splitCenter_mem_rationalFullCenter (K := K) n (Real.log (determinantModulus n K x))

private theorem rational_le_restrictedFullCenter :
    (rationalNormOneGL n K).range ≤ restrictedFullCenter n K := by
  rintro _ ⟨γ,rfl⟩
  exact (show (rationalGL n K).range ≤ rationalFullCenter n K from le_sup_left) ⟨γ,rfl⟩

/-- The canonical projection of the actual Petersson quotient into the
full-center quotient of the global Rankin–Selberg integral. -/
def normOneToFullCenter (hn : 0 < n) :
    normOneAutomorphicQuotient n K → fullCenterQuotient n K :=
  fullCenterQuotientHomeomorph hn ∘ mapCosets _ _ (MonoidHom.id _) rational_le_restrictedFullCenter

@[simp] theorem normOneToFullCenter_inverseCoset (hn : 0 < n) (g : normOneGL n K) :
    normOneToFullCenter hn (inverseCoset (rationalNormOneGL n K).range g) =
      inverseCoset (rationalFullCenter n K) g.val := rfl

theorem continuous_normOneToFullCenter (hn : 0 < n) :
    Continuous (normOneToFullCenter (K := K) hn) :=
  (QuotientGroup.isQuotientMap_mk (rationalNormOneGL n K).range).continuous_iff.mpr
    ((QuotientGroup.continuous_mk (N := rationalFullCenter n K)).comp continuous_subtype_val)

/-- Unit-modulus scalar ideles act on the canonical norm-one group. -/
def unitIdeleScalar (n : ℕ) :
    (Idele.moduleCharacter (K := K)).ker →* normOneGL n K :=
  ((scalarAdelicGL n).comp (Idele.moduleCharacter (K := K)).ker.subtype).codRestrict _
    (fun t => by
      change determinantModulus n K (GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv t.val)) = 1
      rw [determinantModulus_scalar,show Idele.moduleCharacter t.val = 1 from t.property,one_pow])

private instance scalarAdelicGL_range_normal : (scalarAdelicGL n (K := K)).range.Normal where
  conj_mem z hz g := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,by
      rw [← (show Commute (scalarAdelicGL n t) g from GeneralLinearGroup.scalar_commute _ _).eq,
        mul_inv_cancel_right]⟩

/-- Inside determinant norm one the full rational-center subgroup is genuinely the
rational diagonal times precisely the norm-one ideles; no isogeny hypotheses are needed. -/
theorem mem_restrictedFullCenter_iff (hn : 0 < n) (g : normOneGL n K) :
    g ∈ restrictedFullCenter n K ↔
      ∃ (γ : GeneralLinearGroup (Fin n) K) (t : (Idele.moduleCharacter (K := K)).ker),
        rationalNormOneGL n K γ * unitIdeleScalar n t = g := by
  change g.val ∈ (rationalGL n K).range ⊔ (scalarAdelicGL n).range ↔ _
  rw [Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨_,⟨γ,rfl⟩,_,⟨t,rfl⟩,h⟩
    have he := congrArg (determinantModulus n K) h
    rw [map_mul,determinantModulus_rational,one_mul,
      show determinantModulus n K (scalarAdelicGL n t) = _ from determinantModulus_scalar n t,
      show determinantModulus n K g.val = 1 from g.property] at he
    refine ⟨γ,⟨t,(pow_eq_one_iff_of_nonneg (Idele.moduleCharacter_pos t).le hn.ne').mp he⟩,?_⟩
    exact Subtype.ext h
  · rintro ⟨γ,t,h⟩
    exact ⟨_,⟨γ,rfl⟩,_,⟨t.val,rfl⟩,congrArg Subtype.val h⟩

/-- Two representatives determine the same actual full-center orbit if and only if
their rational quotient classes differ by a unit-modulus scalar idele. -/
theorem normOneToFullCenter_eq_iff (hn : 0 < n) (x y : normOneGL n K) :
    normOneToFullCenter hn (inverseCoset (rationalNormOneGL n K).range x) =
        normOneToFullCenter hn (inverseCoset (rationalNormOneGL n K).range y) ↔
      ∃ t : (Idele.moduleCharacter (K := K)).ker,
        inverseCoset (rationalNormOneGL n K).range (unitIdeleScalar n t * x) =
          inverseCoset (rationalNormOneGL n K).range y := by
  change fullCenterQuotientHomeomorph hn (inverseCoset (restrictedFullCenter n K) x) =
      fullCenterQuotientHomeomorph hn (inverseCoset (restrictedFullCenter n K) y) ↔ _
  rw [(fullCenterQuotientHomeomorph hn).injective.eq_iff,inverseCoset_eq_iff]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨γ,t,ht⟩ := (mem_restrictedFullCenter_iff hn u.val).mp u.property
    refine ⟨t,(inverseCoset_eq_iff _ _ _).mpr ⟨⟨_,⟨γ,rfl⟩⟩,?_⟩⟩
    rw [hu,←ht,mul_assoc]
  · rintro ⟨t,ht⟩
    obtain ⟨γ,hγ⟩ := (inverseCoset_eq_iff _ _ _).mp ht
    obtain ⟨a,ha⟩ := γ.property
    have hv : rationalNormOneGL n K a * unitIdeleScalar n t ∈ restrictedFullCenter n K :=
      (mem_restrictedFullCenter_iff hn _).mpr ⟨a,t,rfl⟩
    exact ⟨⟨_,hv⟩,by simpa only [ha,mul_assoc] using hγ⟩

/-- The stabilizer of the norm-one idelic scalar action is the actual group of
principal ideles, even at general rank, not a putative nth-root enlargement. -/
theorem unitIdeleScalar_mem_rational_iff (hn : 0 < n)
    (t : (Idele.moduleCharacter (K := K)).ker) :
    unitIdeleScalar n t ∈ (rationalNormOneGL n K).range ↔ ∃ a : Kˣ, Idele.diag a = t.val := by
  constructor
  · rintro ⟨γ,hγ⟩
    let i : Fin n := ⟨0,hn⟩
    have he := congrArg (fun g : normOneGL n K => g.val i i) hγ
    change rationalGL n K γ i i = (Matrix.scalar (Fin n) ((Idele.unitsEquiv t.val : (Adele K)ˣ) : Adele K)) i i at he
    rw [rationalGL_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq,Idele.unitsEquiv_val] at he
    have hz : γ i i ≠ 0 := by
      intro h0
      rw [h0,map_zero] at he
      exact (Idele.unitsEquiv t.val).ne_zero he.symm
    exact ⟨Units.mk0 (γ i i) hz,Idele.toAdele_injective (by simpa using he)⟩
  · rintro ⟨z,hz⟩
    refine ⟨Gn.scalar n z,Subtype.ext ?_⟩
    change Gn.map (algebraMap K (Adele K)) (Gn.scalar n z) =
      Gn.scalar n (Idele.unitsEquiv t.val)
    rw [Gn.map_scalar,←hz]
    exact congrArg (Gn.scalar n) ((Idele.unitsEquiv (K := K)).apply_symm_apply _).symm

theorem normOneToFullCenter_projection (hn : 0 < n) (g : AdelicGL n K) :
    normOneToFullCenter hn (inverseCoset (rationalNormOneGL n K).range (normOneProjection hn g)) =
      inverseCoset (rationalFullCenter n K) g := by
  rw [normOneToFullCenter_inverseCoset]
  apply (inverseCoset_eq_iff _ _ _).mpr
  let t := Real.log (determinantModulus n K g)
  refine ⟨⟨splitCenter n t,splitCenter_mem_rationalFullCenter n t⟩,?_⟩
  change g = splitCenter n t * (g * (splitCenter n t)⁻¹)
  rw [←mul_assoc,splitCenter_central n t g,mul_assoc,mul_inv_cancel,mul_one]

theorem measurable_normOneToFullCenter (hn : 0 < n) :
    Measurable (normOneToFullCenter (K := K) hn) :=
  QuotientGroup.measurable_from_quotient.mpr (QuotientGroup.measurable_coe.comp measurable_subtype_coe)

end TruthMines.Core.NumberTheory.Automorphic.Global
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable (K : Type*) [Field K] [NumberField K]

/-- Determinant, as a homomorphism into actual ideles rather than its scalar modulus. -/
def ideleDet (n : ℕ) : AdelicGL n K →* Idele K :=
  Idele.unitsEquiv.symm.toMonoidHom.comp GeneralLinearGroup.det

@[simp] theorem ideleDet_rational (n : ℕ) (γ : GeneralLinearGroup (Fin n) K) :
    ideleDet K n (rationalGL n K γ) = Idele.diag (GeneralLinearGroup.det γ) := by
  change Idele.unitsEquiv.symm (GeneralLinearGroup.det _) = _
  rw [rationalGL, GeneralLinearGroup.map_det]
  rfl

@[simp] theorem ideleDet_scalar_rankOne (t : Idele K) :
    ideleDet K 1 (scalarAdelicGL 1 t) = t := by
  change Idele.unitsEquiv.symm (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) _)) = t
  rw [GeneralLinearGroup.det_scalar]
  simp

def normOneIdeleDet (n : ℕ) :
    normOneGL n K →* (Idele.moduleCharacter (K := K)).ker where
  toFun g := ⟨ideleDet K n g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def principalNormOneIdele : Kˣ →* (Idele.moduleCharacter (K := K)).ker :=
  Idele.diag.codRestrict _ (fun x => Idele.moduleCharacter_diag x)

abbrev normOneIdeleClass := (Idele.moduleCharacter (K := K)).ker ⧸ (principalNormOneIdele K).range

theorem continuous_normOneIdeleDet (n : ℕ) : Continuous (normOneIdeleDet K n) :=
  ((Idele.continuous_unitsEquiv_symm.comp GeneralLinearGroup.continuous_det).comp
      continuous_subtype_val).subtype_mk _

theorem normOneIdeleDet_rankOne_surjective : Function.Surjective (normOneIdeleDet K 1) := by
  intro t
  let g : normOneGL 1 K := ⟨scalarAdelicGL 1 t.val, by
    change determinantModulus 1 K (GeneralLinearGroup.scalar (Fin 1) (Idele.unitsEquiv t.val)) = 1
    rw [determinantModulus_scalar]
    rw [pow_one]; exact t.property⟩
  exact ⟨g, Subtype.ext (ideleDet_scalar_rankOne K t.val)⟩

/-- No compactness input beyond the actual rank-one automorphic quotient. -/
theorem compactSpace_normOneIdeleClass_of_rankOne
    [CompactSpace (normOneAutomorphicQuotient 1 K)] : CompactSpace (normOneIdeleClass K) := by
  let H := (rationalNormOneGL 1 K).range
  let P := (principalNormOneIdele K).range
  let F : normOneGL 1 K → normOneIdeleClass K := inverseCoset P ∘ normOneIdeleDet K 1
  have hF : Continuous F := (continuous_inverseCoset P).comp (continuous_normOneIdeleDet K 1)
  have hInv (u : H) (x : normOneGL 1 K) : F (u.val*x) = F x := by
    obtain ⟨γ,hγ⟩ := u.property
    have hmem : normOneIdeleDet K 1 u.val ∈ P := by
      refine ⟨GeneralLinearGroup.det γ,?_⟩
      apply Subtype.ext
      rw [← hγ]
      exact (ideleDet_rational K 1 γ).symm
    change inverseCoset P (normOneIdeleDet K 1 (u.val*x)) = _
    rw [map_mul, inverseCoset_subgroup_mul P ⟨_,hmem⟩]; rfl
  let f := descend H F hInv
  have he (g : normOneGL 1 K) : f (inverseCoset H g) = F g := descend_inverseCoset H F hInv g
  have hq : Topology.IsQuotientMap (inverseCoset H) :=
    (isOpenMap_inverseCoset H).isQuotientMap (continuous_inverseCoset H) (inverseCoset_surj H)
  have hc : Continuous f := hq.continuous_iff.mpr (by simpa only [Function.comp_def,he] using hF)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨t,rfl⟩ := inverseCoset_surj P q
    obtain ⟨g,rfl⟩ := normOneIdeleDet_rankOne_surjective K t
    exact ⟨inverseCoset H g,he g⟩
  exact hsurj.compactSpace hc

end TruthMines.Core.NumberTheory.Automorphic.Global
