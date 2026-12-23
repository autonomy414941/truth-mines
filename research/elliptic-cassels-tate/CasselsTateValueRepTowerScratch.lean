import CasselsTateActualValueScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateValueRepTowerScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsGlobalPointFiniteStageScratch
open CasselsCorrectedLineCocycleScratch CasselsTateActualValueScratch
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] qbAlg stageDecidableEq

section Tower

variable {K C T : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField T]
variable (W : WeierstrassCurve K) [W.IsElliptic]

private theorem quotient_restrictRel (h : K ≤ C) (j : C ≤ T)
    [(GKrel K C).Normal] [(GKrel K T).Normal] (g : GK K) :
    letI := incAlg h
    letI := incAlg j
    letI := incAlg (h.trans j)
    letI := tower_inc h j
    letI := galoisRel h
    AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g) = restrictRel h g := by
  letI := incAlg h
  letI := incAlg j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := galoisRel h
  apply AlgEquiv.ext
  intro c
  apply Subtype.ext
  have e := AlgEquiv.restrictNormal_commutes (restrictRel (h.trans j) g) C c
  have e' := congrArg (fun t : T => (t : ℂ)) e
  change ((AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g) c : C) : ℂ) =
    ((restrictRel (h.trans j) g (inc j c) : T) : ℂ) at e'
  rw [e',coe_restrictRel,coe_restrictRel]
  rfl

theorem pointInclusion_extend (h : K ≤ C) (j : C ≤ T)
    [(GKrel K C).Normal] [(GKrel K T).Normal] :
    letI := incAlg h
    letI := galoisRel h
    letI := incAlg j
    letI := incAlg (h.trans j)
    letI := tower_inc h j
    letI := galoisRel (h.trans j)
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    ∀ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)), ∀ g : GK K,
      pointInclusion W (h.trans j)
        ((extendPointCocycle W.toAffine (T := T) a).toFun (restrictRel (h.trans j) g)) =
        pointInclusion W h (a.toFun (restrictRel h g)) := by
  letI := incAlg h
  letI := galoisRel h
  letI := incAlg j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := galoisRel (h.trans j)
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  letI := tower_qb h
  letI := tower_qb (h.trans j)
  intro a g
  let e := IsScalarTower.toAlgHom K C T
  let i := IsScalarTower.toAlgHom K T qbar
  let i₀ := IsScalarTower.toAlgHom K C qbar
  have he : i.comp e = i₀ := by ext c; rfl
  have hq := quotient_restrictRel h j g
  change Point.map i (Point.map e (a.toFun (AlgEquiv.restrictNormalHom C (restrictRel (h.trans j) g)))) =
    Point.map i₀ (a.toFun (restrictRel h g))
  rw [hq,Point.map_map,he]

theorem represents_extend (h : K ≤ C) (j : C ≤ T)
    [(GKrel K C).Normal] [(GKrel K T).Normal] (x : pointSha K W) :
    letI := incAlg h
    letI := galoisRel h
    letI := incAlg j
    letI := incAlg (h.trans j)
    letI := tower_inc h j
    letI := galoisRel (h.trans j)
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    ∀ a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K)),
      Represents W h x a →
      Represents W (h.trans j) x (extendPointCocycle W.toAffine (C := C) (T := T) a) := by
  letI := incAlg h
  letI := galoisRel h
  letI := incAlg j
  letI := incAlg (h.trans j)
  letI := tower_inc h j
  letI := galoisRel (h.trans j)
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro a ha
  obtain ⟨z,hz,hZa⟩ := ha
  exact ⟨z,hz,fun g => (pointInclusion_extend W h j a g).trans (hZa g)⟩

end Tower

#print axioms represents_extend

end CasselsTateValueRepTowerScratch
