import CasselsClassBocksteinTowerScratch
import CasselsNativeScalarLiftScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarInflationNativeScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch CasselsIdeleClassTowerScratch
open CasselsClassBocksteinTowerScratch CasselsNativeClassKernelScratch CasselsNativeScalarLiftScratch
open CasselsScalarObstructionLiftScratch
open scoped Classical

variable (K C W : Type) [Field K] [Field C] [Field W]
variable [NumberField K] [NumberField C] [NumberField W]
variable [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
variable [IsGalois K C] [IsGalois K W] [IsGalois C W]

private abbrev q := quotientOnAut K C W

private abbrev A (L : Type) [Field L] [Algebra K L] := Rep.ofAlgebraAutOnUnits K L

/-- Genuine inclusion of field units as Galois coefficients. -/
def principalInflationCoeff :
    res (q K C W) (A K C) ⟶ A K W :=
  Rep.ofHom ⟨(Units.map (algebraMap C W).toMonoidHom).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro a
    apply congrArg Additive.ofMul
    apply Units.ext
    exact g.restrictNormal_commutes C (Additive.toMul a).val⟩

/-- Genuine extension of idèles as Galois coefficients. -/
def ideleInflationCoeff :
    res (q K C W) (ideleRep K C) ⟶ ideleRep K W :=
  Rep.ofHom ⟨(Idele.map (algebraMap C W)).toAdditive.toIntLinearMap,fun g => by
    apply LinearMap.ext
    intro a
    let x : Idele C := (show Additive (Idele C) from a).toMul
    apply congrArg Additive.ofMul
    change Idele.map (algebraMap C W) ((q K C W g) • x) =
      g • Idele.map (algebraMap C W) x
    rw [Idele.smul_def,Idele.smul_def]
    change ((Idele.map (algebraMap C W)).comp (Idele.map (q K C W g : C →+* C))) x =
      ((Idele.map (g : W →+* W)).comp (Idele.map (algebraMap C W))) x
    rw [← Idele.map_comp,← Idele.map_comp]
    exact congrArg (fun i : C →+* W => Idele.map i x)
      (RingHom.ext (fun r => g.restrictNormal_commutes C r))⟩

private theorem ideleInflation_of_principal (a : A K C) :
    (ideleInflationCoeff K C W).hom ((principalRepMap (K := K) (L := C)).hom a) =
      (principalRepMap (K := K) (L := W)).hom ((principalInflationCoeff K C W).hom a) :=
  congrArg Additive.ofMul (Idele.map_diag _ a.toMul)

private theorem ideleInflation_project (a : ideleRep K C) :
    (classRepMap (K := K) (L := W)).hom ((ideleInflationCoeff K C W).hom a) =
      (classInflationCoeff K C W).hom ((classRepMap (K := K) (L := C)).hom a) :=
  congrArg Additive.ofMul (classMap_project a.toMul).symm

/-- The class-lift criterion works with the real diagonal inclusion and
the canonical inflation of cochains at a finite Galois tower. -/
theorem scalar_lift_after_inflation_of_class_image
    (U : Gal(C/K) → Gal(C/K) → Gal(C/K) → A K C)
    (J : Gal(C/K) → Gal(C/K) → ideleRep K C)
    (hJ : ∀ g h k, d₂ (action (ideleRep K C)) J g h k =
      (principalRepMap (K := K) (L := C)).hom (U g h k))
    (v : H2 (ideleRep K W))
    (hv : toClassH2 K W v =
      (HInfRes (classRep K W) (kernelOnAut K C W) 2).f
        ((towerLowerIso K C W 2).hom (H2π (classRep K C) (projectedPrimitive K C U J hJ)))) :
    ∃ t : Gal(W/K) → Gal(W/K) → A K W,
      ∀ g h k, d₂ (action (A K W)) t g h k =
        (principalInflationCoeff K C W).hom (U (q K C W g) (q K C W h) (q K C W k)) := by
  let s := q K C W
  let i := principalInflationCoeff K C W
  let j := ideleInflationCoeff K C W
  let p := classInflationCoeff K C W
  let U' (g h k : Gal(W/K)) := i.hom (U (s g) (s h) (s k))
  let J' (g h : Gal(W/K)) := j.hom (J (s g) (s h))
  have hJ' (g h k : Gal(W/K)) : d₂ (action (ideleRep K W)) J' g h k =
      (principalRepMap (K := K) (L := W)).hom (U' g h k) := by
    exact (map_inflation_d2 s j J g h k).trans
      ((congrArg (fun a : ideleRep K C => j.hom a) (hJ (s g) (s h) (s k))).trans
        (ideleInflation_of_principal K C W (U (s g) (s h) (s k))))
  let c := projectedPrimitive K C U J hJ
  let c' := projectedPrimitive K W U' J' hJ'
  have hc : c' = mapCocycles₂ s p c := by
    apply cocycles₂_ext
    intro g h
    exact ideleInflation_project K C W (J (s g) (s h))
  have hI :
      (HInfRes (classRep K W) (kernelOnAut K C W) 2).f
        ((towerLowerIso K C W 2).hom (H2π (classRep K C) c)) =
      groupCohomology.map s p 2 (H2π (classRep K C) c) :=
    congrArg (fun f => f (H2π (classRep K C) c)) (classInflation_eq_map K C W)
  have huv : toClassH2 K W v = H2π (classRep K W) c' :=
    hv.trans (hI.trans ((H2π_comp_map_apply s p c).trans (congrArg (H2π (classRep K W)) hc.symm)))
  exact scalar_lift_of_projected_class K W U' J' hJ' v huv

#print axioms scalar_lift_after_inflation_of_class_image

end CasselsScalarInflationNativeScratch
