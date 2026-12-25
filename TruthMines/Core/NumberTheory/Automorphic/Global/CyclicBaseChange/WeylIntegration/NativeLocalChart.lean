/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.LocalChartExistence
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.NormPatches

@[expose] public section
noncomputable section

open Set Metric Matrix Module NumberField MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped Matrix.Norms.Operator ENNReal Classical

open TruthMines.Core.MeasureTheory.NonarchimedeanHaar

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {E : Type*} [NontriviallyNormedField E] [NormedAlgebra v.place.Completion E]
  [CompleteSpace E] [FiniteDimensional v.place.Completion E] [IsGalois v.place.Completion E]
variable {n : ℕ}
local notation "F" => v.place.Completion
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

variable [MeasurableSpace (GeneralLinearGroup (Fin n) E)] [BorelSpace (GeneralLinearGroup (Fin n) E)]
variable [SecondCountableTopology (GeneralLinearGroup (Fin n) E)]

set_option maxHeartbeats 800000 in
/-- The local twisted Weyl chart over the native finite completion,
with the exact ordinary discriminant and no unproved analytic input. -/
theorem exists_nativeLocalWeylChart (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u)
    [MeasurableSpace (torusAlgebra u)ˣ] [BorelSpace (torusAlgebra u)ˣ]
    [SecondCountableTopology (torusAlgebra u)ˣ]
    (H K₀ : Subgroup G) [BorelSpace (G⧸H)] [SecondCountableTopology (G⧸H)]
    (hH : H=twistedCentralizer σ n δ) (hclosed : IsClosed (H:Set G))
    (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (θ : (torusAlgebra u)ˣ ≃ₜ* H)
    (hθ : ∀ a, (θ a).val=φ (torusAlgebraUnitsEquiv u a).val)
    (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
    (τ : Measure (torusAlgebra u)ˣ) [τ.IsHaarMeasure] [SigmaFinite τ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η] (hη : η=τ.map θ)
    (S : Set (torusAlgebra u)ˣ) (hS : IsOpen S) (hS₁ : 1∈S)
    (L : (torusAlgebra u)ˣ × (G⧸H)→G)
    (hL : ∀ a∈S, ∀ g : G, L (a^(orderOf σ),(g:G⧸H)) =
      twistedOrbitValue σ (δ*φ (torusAlgebraUnitsEquiv u a).val) g * δ⁻¹) :
    ∃ U : Set ((torusAlgebra u)ˣ × (G⧸H)), IsOpen U ∧ (1,inverseCoset H 1)∈U ∧
      ∃ Y : Set G, IsOpen Y ∧ 1∈Y ∧
        ∃ c : U≃ₜ Y, (∀ x : U, (c x).val=L x.val) ∧
          μ.restrict Y = ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant u)) •
            (((τ.prod (quotientMeasure H K₀ μ η)).restrict U).map L) := by
  let V := Fin (finrank F (torusAlgebra u)) → F
  let W := Fin (finrank F (twistedComplement σ δ)) → F
  let e := adaptedTorusCoords σ hσ δ u hu hN
  let et := torusCoords u
  let P := torusPowerCoordinate u (orderOf σ)
  let O := orbitCoordinate σ hσ δ u hu hN
  let : @CompleteSpace ME PseudoMetricSpace.toUniformSpace := by
    let : UniformSpace ME := PseudoMetricSpace.toUniformSpace
    exact FiniteDimensional.complete F ME
  let : @CompleteSpace (torusAlgebra u) PseudoMetricSpace.toUniformSpace := by
    let : UniformSpace (torusAlgebra u) := PseudoMetricSpace.toUniformSpace
    exact FiniteDimensional.complete F _
  let : IsUltrametricDist (V×W) := ultraProd
  let ν : Measure V := Measure.pi fun _ => v.place.dx
  let ω : Measure W := Measure.pi fun _ => v.place.dx
  let : ν.IsAddHaarMeasure := inferInstanceAs ((Measure.pi fun _ : Fin (finrank F (torusAlgebra u)) => v.place.dx).IsAddHaarMeasure)
  let : ω.IsAddHaarMeasure := inferInstanceAs ((Measure.pi fun _ : Fin (finrank F (twistedComplement σ δ)) => v.place.dx).IsAddHaarMeasure)
  let de := (LinearEquiv.smulOfNeZero F V (orderOf σ:F)
    (Nat.cast_ne_zero.mpr (orderOf_pos σ).ne')).toContinuousLinearEquiv
  let J := ENNReal.ofReal (v.place.moduleCharacter ((orderOf σ:F)^finrank F (torusAlgebra u)))
  let D := ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant u))
  have hJ : 0<v.place.moduleCharacter ((orderOf σ:F)^finrank F (torusAlgebra u)) := by
    rw [Place.moduleCharacter_def]
    exact pow_pos (norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (orderOf_pos σ).ne'))) _
  have hD : 0<v.place.moduleCharacter (ordinaryWeylDiscriminant u) := by
    rw [Place.moduleCharacter_def]
    exact pow_pos (norm_pos_iff.mpr (ordinaryWeylDiscriminant_ne_zero u hu)) _
  have hdetP : LinearMap.det de.toLinearEquiv.toLinearMap=(orderOf σ:F)^finrank F (torusAlgebra u) := by
    change ((orderOf σ:F) • (LinearMap.id : End F V)).det=_
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,(torusCoords u).toLinearEquiv.finrank_eq]
  have hderP : HasStrictFDerivAt P de.toContinuousLinearMap 0 :=
    torusPowerCoordinate_strictDerivative u (orderOf σ)
  obtain ⟨pR,hpR,hp⟩ := local_vectorHaar_jacobian v ν de hderP
  rw [hdetP,ENNReal.ofReal_inv_of_pos hJ] at hp
  have hdetO : v.place.moduleCharacter (LinearMap.det
      (orbitCoordinateEquiv σ hσ δ u hu hN).toLinearEquiv.toLinearMap)=
      v.place.moduleCharacter ((orderOf σ:F)^finrank F (torusAlgebra u)) *
      v.place.moduleCharacter (ordinaryWeylDiscriminant u) := by
    rw [orbitCoordinate_det,twistedWeylDiscriminant_exact σ hσ δ u hu hN,map_mul,(torusLieEquiv u).finrank_eq]
  obtain ⟨oR,hoR,ho⟩ := local_vectorHaar_jacobian v (ν.prod ω)
    (orbitCoordinateEquiv σ hσ δ u hu hN) (orbitCoordinate_strictDerivative σ hσ δ u hu hN)
  rw [hdetO,ENNReal.ofReal_inv_of_pos (mul_pos hJ hD),ENNReal.ofReal_mul hJ.le] at ho
  have hc (a : (torusAlgebra u)ˣ) : unitCoord e (θ a).val=(unitCoord et a,0) := by
    apply e.injective
    change e (e.symm ((θ a).val.val-1)) = e (et.symm (a.val-1),0)
    rw [e.apply_symm_apply,show e (et.symm (a.val-1),0) =
      matrixScalarExtension (E:=E) (et (et.symm (a.val-1))).val + (complementCoords σ δ 0).val from
      adaptedTorusCoords_apply σ hσ δ u hu hN _,
      et.apply_symm_apply,map_zero,Submodule.coe_zero,add_zero,hθ]
    change a.val.val.map (algebraMap F E)-1 = (a.val.val-1).map (algebraMap F E)
    rw [Matrix.map_sub,Matrix.map_one] <;> simp
  have hH' (g : G) : g∈H ↔ (unitCoord e g).2=0 := by
    rw [hH]; exact mem_twistedCentralizer_iff_coordinate_snd σ hσ δ u hu hN g
  have hPres (r) (h : SmallUnitBallData et r) : P '' closedBall 0 r⊆closedBall 0 r := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show P x=unitCoord et ((coordUnit et x)^(orderOf σ)) from torusPowerCoordinate_unit u h _ hx]
    have hh : coordUnit et x∈coordinateUnitBall et h := by
      change unitCoord et (coordUnit et x)∈closedBall 0 r
      rw [unitCoord_coordUnit et h hx]; exact hx
    exact (coordinateUnitBall et h).pow_mem hh _
  have hzeroP : P 0=0 := by
    change et.symm ((1+et 0)^(orderOf σ)-1)=0
    rw [map_zero,add_zero,one_pow,sub_self,map_zero]
  have hzeroO : O 0=0 := by
    change e.symm (orbitMatrixChart σ δ (e 0))=0
    rw [map_zero,orbitMatrixChart_zero,map_zero]
  have hAB : BorelSpace (torusAlgebra u)ˣ := inferInstance
  have hSC : SecondCountableTopology (torusAlgebra u)ˣ := inferInstance
  have hGB : BorelSpace G := inferInstance
  have hGSC : SecondCountableTopology G := inferInstance
  have hQB : BorelSpace (G⧸H) := inferInstance
  have hQSC : SecondCountableTopology (G⧸H) := inferInstance
  have hμH : μ.IsHaarMeasure := inferInstance
  have hτH : τ.IsHaarMeasure := inferInstance
  have hηH : η.IsHaarMeasure := inferInstance
  have hηR : η.IsMulRightInvariant := inferInstance
  refine @exists_localHaarChart F (torusAlgebra u) ME V W
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact hAB) (by exact hSC) _ (by exact hGB) (by exact hGSC)
    e et H K₀ (by exact hQB) (by exact hQSC) hclosed hKo hKc θ hc hH' μ (by exact hμH) _ τ (by exact hτH) _ η (by exact hηH) (by exact hηR) _ hη ν _ ω _ P O J D
    (by exact (ENNReal.ofReal_pos.mpr hJ).ne') ENNReal.ofReal_ne_top
    (by exact (ENNReal.ofReal_pos.mpr hD).ne') ENNReal.ofReal_ne_top
    hzeroP hzeroO (orbitCoordinate_strictDerivative σ hσ δ u hu hN).continuousAt hPres
    ⟨pR,hpR,hp⟩ ⟨oR,hoR,ho⟩ S hS hS₁ L ?_
  intro r h ht p hp' ha
  have hp₁ : p.1∈closedBall (0:V) r := by
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same] at hp'
    exact hp'.1
  have hPeq : coordUnit et (P p.1)=(coordUnit et p.1)^(orderOf σ) := by
    rw [show P p.1=unitCoord et ((coordUnit et p.1)^(orderOf σ)) from torusPowerCoordinate_unit u ht _ hp₁]
    exact coordUnit_unitCoord et _
  rw [hPeq]
  change L ((coordUnit et p.1)^(orderOf σ),
    ((coordUnit e (0,-p.2))⁻¹:G))=coordUnit e (O p)
  rw [hL _ ha,show O p=unitCoord e
    (twistedOrbitValue σ (δ*φ (torusAlgebraUnitsEquiv u (coordUnit et p.1)).val)
      (coordUnit e (0,-p.2))⁻¹*δ⁻¹) from orbitCoordinate_unit σ hσ δ u hu hN h ht hp']
  exact (coordUnit_unitCoord e _).symm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
