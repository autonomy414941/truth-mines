import CasselsWeierstrassRestrictedTwistScratch
import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints
import TruthMines.Core.NumberTheory.Arith.Relative
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option autoImplicit false
noncomputable section

namespace CasselsGlobalPointFiniteStageScratch

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.Transcendence
open CasselsWeierstrassRestrictedTwistScratch
open WeierstrassCurve Affine
open Filter
open scoped Classical

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable (W : WeierstrassCurve K) [W.IsElliptic]

attribute [local instance] qbAlg

abbrev stageDecidableEq (E : IntermediateField ℚ ℂ) : DecidableEq E := Classical.decEq _
attribute [local instance] stageDecidableEq

def pointInclusion (h : K ≤ C) :
    letI := incAlg h
    Affine.Point (W.toAffine.baseChange C) →+ GeometricPoints W :=
  letI := incAlg h
  letI := tower_qb h
  Point.map (W' := W.toAffine) (IsScalarTower.toAlgHom K C qbar)

theorem pointInclusion_injective (h : K ≤ C) :
    letI := incAlg h
    Function.Injective (pointInclusion W h) := by
  letI := incAlg h
  letI := tower_qb h
  exact Point.map_injective (W' := W.toAffine) (IsScalarTower.toAlgHom K C qbar)

private theorem pointInclusion_equivariant (h : K ≤ C) [(GKrel K C).Normal] (g : GK K) :
    letI := incAlg h
    ∀ P : Affine.Point (W.toAffine.baseChange C),
      pointInclusion W h (CasselsWeierstrassTwistScratch.pointCoeff W.toAffine (restrictRel h g) P) =
        pointGaloisMap W g (pointInclusion W h P) := by
  letI := incAlg h
  letI := tower_qb h
  let ν := IsScalarTower.toAlgHom K C qbar
  intro P
  have he : ν.comp (restrictRel h g).toAlgHom = (GKEquiv K g).toAlgHom.comp ν := by
    apply AlgHom.ext
    intro y
    exact inclAlg_restrictRel h g y
  change Point.map ν (Point.map (restrictRel h g).toAlgHom P) =
    Point.map (GKEquiv K g).toAlgHom (Point.map ν P)
  rw [Point.map_map,Point.map_map,he]

/-- Fixed coordinates descend to exactly the indicated finite field,
using Core's actual fixed-field theorem for the canonical GK model. -/
theorem exists_point_of_relative_fixed (h : K ≤ C) (P : GeometricPoints W)
    (hP : ∀ g : GK C, pointGaloisMap W (Subgroup.inclusion (GK_antitone h) g) P = P) :
    letI := incAlg h
    ∃ Q : Affine.Point (W.toAffine.baseChange C), pointInclusion W h Q = P := by
  letI := incAlg h
  letI := tower_qb h
  let ν := IsScalarTower.toAlgHom K C qbar
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    have hFixed (g : GK C) : (g : GQ) x = x ∧ (g : GQ) y = y := by
      have e := hP g
      simp only [pointGaloisMap,Point.map_some,Point.some.injEq,AlgEquiv.coe_toAlgHom,
        GKEquiv_apply,Subgroup.coe_inclusion] at e
      exact e
    let a : C := ⟨x,(forall_GK_apply_eq_iff C).1 (fun g hg => (hFixed ⟨g,hg⟩).1)⟩
    let b : C := ⟨y,(forall_GK_apply_eq_iff C).1 (fun g hg => (hFixed ⟨g,hg⟩).2)⟩
    have ha : ν a = x := Subtype.ext rfl
    have hb : ν b = y := Subtype.ext rfl
    have hn : (W.toAffine.baseChange C).Nonsingular a b := by
      apply (W.toAffine.baseChange_nonsingular ν.injective a b).1
      simpa only [ha,hb] using hxy
    refine ⟨Point.some a b hn,?_⟩
    change Point.map ν (Point.some a b hn) = Point.some x y hxy
    simp only [Point.map_some,ha,hb]

theorem cocycle_factors_with_vanishing
    (z : GK K → GeometricPoints W)
    (hz : ∀ g h, z (g*h) = z g + pointGaloisMap W g (z h))
    (h : K ≤ C) [(GKrel K C).Normal] (hZ : ∀ g ∈ GKrel K C, z g = 0) :
    letI := incAlg h
    letI := galoisRel h
    ∃ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
      ∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g := by
  letI := incAlg h
  letI := galoisRel h
  let q := restrictRel h
  have hk : q.ker = GKrel K C := ker_restrictRel h
  have hf (g j : GK K) (he : q g = q j) : z g = z j := by
    have hn : g⁻¹ * j ∈ q.ker := by
      change q (g⁻¹*j) = 1
      rw [map_mul,map_inv,he,inv_mul_cancel]
    have hn' : g⁻¹*j ∈ GKrel K C := by rw [← hk]; exact hn
    have H := hZ _ hn'
    have hm : g*(g⁻¹*j) = j := by simp [← mul_assoc]
    have hh := hz g (g⁻¹*j)
    rw [hm,H,map_zero,add_zero] at hh
    exact hh.symm
  have hLoc (g : GK K) : ∃ P, pointInclusion W h P = z g := by
    apply exists_point_of_relative_fixed W h
    intro s
    let f := Subgroup.inclusion (GK_antitone h) s
    have hmem : f ∈ GKrel K C := s.prop
    have hq : q f = 1 := (hk.symm ▸ hmem : f ∈ q.ker)
    have he := hz f g
    rw [hZ f hmem,zero_add] at he
    exact he.symm.trans (hf (f*g) g (by rw [map_mul,hq,one_mul]))
  have hpre (s : Gal(C/K)) :
      ∃ P, ∀ g : GK K, q g = s → pointInclusion W h P = z g := by
    obtain ⟨g,rfl⟩ := restrictRel_surjective h s
    obtain ⟨P,hP⟩ := hLoc g
    exact ⟨P,fun j hj => hP.trans (hf j g hj).symm⟩
  choose A hA using hpre
  have ha (g : GK K) : pointInclusion W h (A (q g)) = z g := hA (q g) g rfl
  refine ⟨⟨A,?_⟩,ha⟩
  intro g j
  apply pointInclusion_injective W h
  obtain ⟨g,rfl⟩ := restrictRel_surjective h g
  obtain ⟨j,rfl⟩ := restrictRel_surjective h j
  change pointInclusion W h (A (q g * q j)) = pointInclusion W h
    (A (q g) + CasselsWeierstrassTwistScratch.pointCoeff W.toAffine (q g) (A (q j)))
  rw [← map_mul q,ha,map_add,pointInclusion_equivariant,ha,ha,hz]

/-- A locally constant absolute point cocycle on the actual curve has
one finite Galois field of definition. No Kummer level is selected;
the open normal subgroup is chosen inside the zero fibre. -/
theorem exists_finite_global_point_cocycle
    (z : GK K → GeometricPoints W) (hLC : IsLocallyConstant z)
    (hz : ∀ g h, z (g*h) = z g + pointGaloisMap W g (z h)) :
    ∃ C : IntermediateField ℚ ℂ, ∃ hC : NumberField C, ∃ h : K ≤ C, ∃ hN : (GKrel K C).Normal,
      letI := hC
      letI := hN
      letI := incAlg h
      letI := galoisRel h
      ∃ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
        ∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g := by
  have hOne : z 1 = 0 := by
    have hh := hz 1 1
    rw [one_mul,pointGaloisMap_one] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (z 1)).symm)
  have hOpen : IsOpen {g | z g = 0} := hLC {P | P = 0}
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOpen hOne
  obtain ⟨C,hC,hKC,hEq⟩ := exists_GKrel_eq N.toSubgroup N.isOpen
  letI := hC
  letI hNormal : (GKrel K C).Normal := by rw [hEq]; infer_instance
  refine ⟨C,hC,hKC,hNormal,cocycle_factors_with_vanishing W z hz hKC ?_⟩
  intro g hg
  have hmem : g ∈ N.toSubgroup := by rw [← hEq]; exact hg
  exact hN hmem

/-- Both inputs to the pairing can be represented over the same
genuine finite Galois stage, using the intersection of their zero
fibres rather than making a torsion-level assumption. -/
theorem exists_common_finite_global_point_cocycles
    (z z' : GK K → GeometricPoints W)
    (hLC : IsLocallyConstant z) (hLC' : IsLocallyConstant z')
    (hz : ∀ g h, z (g*h) = z g + pointGaloisMap W g (z h))
    (hz' : ∀ g h, z' (g*h) = z' g + pointGaloisMap W g (z' h)) :
    ∃ C : IntermediateField ℚ ℂ, ∃ hC : NumberField C, ∃ h : K ≤ C, ∃ hN : (GKrel K C).Normal,
      letI := hC
      letI := hN
      letI := incAlg h
      letI := galoisRel h
      ∃ a b : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
        (∀ g : GK K, pointInclusion W h (a.toFun (restrictRel h g)) = z g) ∧
        (∀ g : GK K, pointInclusion W h (b.toFun (restrictRel h g)) = z' g) := by
  have one_zero (f : GK K → GeometricPoints W)
      (hf : ∀ g h, f (g*h) = f g + pointGaloisMap W g (f h)) : f 1 = 0 := by
    have hh := hf 1 1
    rw [one_mul,pointGaloisMap_one] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (f 1)).symm)
  let U : Set (GK K) := {g | z g = 0} ∩ {g | z' g = 0}
  have hU : IsOpen U := (hLC {P | P = 0}).inter (hLC' {P | P = 0})
  have h1 : 1 ∈ U := ⟨one_zero z hz,one_zero z' hz'⟩
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  obtain ⟨C,hC,hKC,hEq⟩ := exists_GKrel_eq N.toSubgroup N.isOpen
  letI := hC
  letI hNormal : (GKrel K C).Normal := by rw [hEq]; infer_instance
  letI := incAlg hKC
  letI := galoisRel hKC
  have hBoth (g : GK K) (hg : g ∈ GKrel K C) : z g = 0 ∧ z' g = 0 := by
    have hmem : g ∈ N.toSubgroup := by rw [← hEq]; exact hg
    exact hN hmem
  obtain ⟨a,ha⟩ := cocycle_factors_with_vanishing W z hz hKC (fun g hg => (hBoth g hg).1)
  obtain ⟨b,hb⟩ := cocycle_factors_with_vanishing W z' hz' hKC (fun g hg => (hBoth g hg).2)
  exact ⟨C,hC,hKC,hNormal,a,b,ha,hb⟩

#print axioms exists_common_finite_global_point_cocycles
#print axioms exists_finite_global_point_cocycle

end CasselsGlobalPointFiniteStageScratch
