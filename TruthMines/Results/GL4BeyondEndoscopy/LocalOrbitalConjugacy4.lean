-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RegularCentralizerUnitCompact4
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.VectorAverage

/-! # Exact transport of the native regular orbital integral

The actual characteristic-coefficient unit locus is preserved under
conjugation. Its compactness and the mass-one calibration identify
the pushed-forward centralizer Haar, then the existing global Weil
transport identifies the quotient measure, with no change of density. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped Classical Matrix ENNReal Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem gl4_groupConj_charpoly {F : Type*} [Field F]
    (g a : Matrix.GeneralLinearGroup (Fin 4) F) :
    (g*a*g⁻¹).val.charpoly = a.val.charpoly := by
  simp only [Units.val_mul,Matrix.GeneralLinearGroup.coe_inv,Matrix.charpoly_units_conj]

/-- Native conjugation on the completed group. -/
def finitePlaceInner4 (v : FinPlace ℚ) (t : FinitePlaceGL 4 v) :
    FinitePlaceGL 4 v ≃ₜ* FinitePlaceGL 4 v where
  toMulEquiv := MulAut.conj t
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

theorem embedFinitePlaceGL4_conj (v : FinPlace ℚ)
    (r γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    embedFinitePlaceGL4 v (r*γ*r⁻¹) =
      embedFinitePlaceGL4 v r * embedFinitePlaceGL4 v γ * (embedFinitePlaceGL4 v r)⁻¹ := by
  unfold embedFinitePlaceGL4
  rw [map_mul,map_mul,map_inv]

theorem localCentralizerTransportMem4 (v : FinPlace ℚ) (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (g : FinitePlaceGL 4 v) :
    g ∈ localCentralizerGL4 v γ ↔
      finitePlaceInner4 v (embedFinitePlaceGL4 v r) g ∈ localCentralizerGL4 v (r*γ*r⁻¹) := by
  let e := finitePlaceInner4 v (embedFinitePlaceGL4 v r)
  have he : e (embedFinitePlaceGL4 v γ) = embedFinitePlaceGL4 v (r*γ*r⁻¹) :=
    (embedFinitePlaceGL4_conj v r γ).symm
  change g ∈ Subgroup.centralizer ({embedFinitePlaceGL4 v γ} : Set (FinitePlaceGL 4 v)) ↔
    e g ∈ Subgroup.centralizer ({embedFinitePlaceGL4 v (r*γ*r⁻¹)} : Set (FinitePlaceGL 4 v))
  rw [Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_centralizer_singleton_iff,←he]
  change g*embedFinitePlaceGL4 v γ = embedFinitePlaceGL4 v γ*g ↔
    e g * e (embedFinitePlaceGL4 v γ) = e (embedFinitePlaceGL4 v γ) * e g
  rw [← map_mul,← map_mul,e.injective.eq_iff]

def localCentralizerTransport4 (v : FinPlace ℚ) (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    localCentralizerGL4 v γ ≃ₜ* localCentralizerGL4 v (r*γ*r⁻¹) :=
  restrictedTransport (finitePlaceInner4 v (embedFinitePlaceGL4 v r)) (localCentralizerTransportMem4 v γ r)

theorem localCentralizerTransport4_val (v : FinPlace ℚ) (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (c : localCentralizerGL4 v γ) :
    (localCentralizerTransport4 v γ r c).val =
      embedFinitePlaceGL4 v r * c.val * (embedFinitePlaceGL4 v r)⁻¹ := rfl

theorem integralCentralizerUnits4_preimage_conj (v : FinPlace ℚ)
    (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    localCentralizerTransport4 v γ r ⁻¹' integralCentralizerUnits4 v (r*γ*r⁻¹) =
      integralCentralizerUnits4 v γ := by
  ext c
  have hpoly : (localCentralizerTransport4 v γ r c).val.val.charpoly = c.val.val.charpoly := by
    rw [localCentralizerTransport4_val]
    exact gl4_groupConj_charpoly (embedFinitePlaceGL4 v r) c.val
  have hdet : (localCentralizerTransport4 v γ r c).val.val.det = c.val.val.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff,Matrix.det_eq_sign_charpoly_coeff,hpoly]
  change ((∀ j, ‖(localCentralizerTransport4 v γ r c).val.val.charpoly.coeff j‖ ≤ 1) ∧
    ‖(localCentralizerTransport4 v γ r c).val.val.det‖ = 1) ↔
    ((∀ j, ‖c.val.val.charpoly.coeff j‖ ≤ 1) ∧ ‖c.val.val.det‖ = 1)
  rw [hpoly,hdet]

theorem isRegularEllipticGL4Q_conj (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) : IsRegularEllipticGL4Q (r*γ*r⁻¹) := by
  change Irreducible (r*γ*r⁻¹).val.charpoly
  rwa [gl4_groupConj_charpoly]

/-- Haar is normalized on exactly the same mass-one compact open set
after the actual conjugating isomorphism. -/
theorem localCentralizerHaar4_map_conj (v : FinPlace ℚ)
    (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ) (hγ : IsRegularEllipticGL4Q γ) :
    (localCentralizerHaar4 v γ).map (localCentralizerTransport4 v γ r) =
      localCentralizerHaar4 v (r*γ*r⁻¹) := by
  let G := FinitePlaceGL 4 v
  let γ' := r*γ*r⁻¹
  let C := localCentralizerGL4 v γ
  let D := localCentralizerGL4 v γ'
  let e := localCentralizerTransport4 v γ r
  let μ := localCentralizerHaar4 v γ
  let η := localCentralizerHaar4 v γ'
  let η' := μ.map e
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace D := (localCentralizerClosed4 v γ').isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace C := Subtype.borelSpace _
  let : BorelSpace D := Subtype.borelSpace _
  let : IsHaarMeasure μ := localCentralizerHaar4_isHaar v γ
  let : IsHaarMeasure η := localCentralizerHaar4_isHaar v γ'
  let : IsHaarMeasure η' := e.isHaarMeasure_map μ
  let S := integralCentralizerUnits4 v γ'
  have hγ' : IsRegularEllipticGL4Q γ' := isRegularEllipticGL4Q_conj γ r hγ
  have hSc := integralCentralizerUnits4_isCompact v γ' hγ'
  have hSo := integralCentralizerUnits4_isOpen v γ'
  let K : PositiveCompacts D :=
    ⟨⟨S,hSc⟩,by rw [hSo.interior_eq]; exact integralCentralizerUnits4_nonempty v γ'⟩
  have hmass : η K = 1 := localCentralizerHaar4_unitMass v γ' hγ'
  have hmass' : η' K = 1 := by
    change μ.map e S = 1
    have heM : Measurable (fun c : C => e c) := e.continuous.measurable
    change μ.map (fun c : C => e c) S = 1
    rw [Measure.map_apply heM hSo.measurableSet]
    change μ (localCentralizerTransport4 v γ r ⁻¹' integralCentralizerUnits4 v γ') = 1
    rw [integralCentralizerUnits4_preimage_conj]
    exact localCentralizerHaar4_unitMass v γ hγ
  exact ((haarMeasure_eq_iff K η').mpr hmass').symm.trans ((haarMeasure_eq_iff K η).mpr hmass)

theorem localCentralizerHaar4_rightInvariant (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) : IsMulRightInvariant (localCentralizerHaar4 v γ) := by
  let C := localCentralizerGL4 v γ
  let μ := localCentralizerHaar4 v γ
  let a := embedFinitePlaceGL4 v γ
  let : IsHaarMeasure μ := localCentralizerHaar4_isHaar v γ
  have hreg := embedFinitePlaceGL4_separable v γ hγ
  have hcomm (c d : C) : c*d = d*c := by
    apply Subtype.ext
    apply Units.ext
    change c.val.val*d.val.val = d.val.val*c.val.val
    exact (commute_matrix_of_charpoly_separable a.val c.val.val d.val.val hreg
      (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp c.property))
      (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp d.property))).eq
  constructor
  intro c
  rw [show (fun d : C => d*c) = (fun d : C => c*d) from funext fun d => hcomm d c,
    map_mul_left_eq_self]

theorem orbitalTest_leftInvariant4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (f : FinitePlaceGL 4 v → ℂ) (c : localCentralizerGL4 v γ) (g : FinitePlaceGL 4 v) :
    f ((c.val*g)⁻¹*embedFinitePlaceGL4 v γ*(c.val*g)) =
      f (g⁻¹*embedFinitePlaceGL4 v γ*g) := by
  let a := embedFinitePlaceGL4 v γ
  have hc : Commute c.val a := Subgroup.mem_centralizer_singleton_iff.mp c.property
  congr 1
  change (c.val*g)⁻¹*a*(c.val*g) = g⁻¹*a*g
  calc
    _ = g⁻¹*(c.val⁻¹*(a*c.val))*g := by rw [_root_.mul_inv_rev]; simp only [mul_assoc]
    _ = g⁻¹*(c.val⁻¹*(c.val*a))*g := by rw [hc.eq]
    _ = _ := by simp

/-- Representative independence of the actual local orbital integral,
valid at every finite place and for every measurable complex test. -/
theorem padicOrbitalIntegral4_conj (v : FinPlace ℚ) (γ r : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) (f : FinitePlaceGL 4 v → ℂ) (hf : Measurable f) :
    padicOrbitalIntegral4 v γ f = padicOrbitalIntegral4 v (r*γ*r⁻¹) f := by
  let G := FinitePlaceGL 4 v
  let γ' := r*γ*r⁻¹
  let C := localCentralizerGL4 v γ
  let D := localCentralizerGL4 v γ'
  let a := embedFinitePlaceGL4 v γ
  let b := embedFinitePlaceGL4 v γ'
  let t := embedFinitePlaceGL4 v r
  let e := localCentralizerTransport4 v γ r
  let μ := finitePlaceSphericalHaar 4 v
  let η := localCentralizerHaar4 v γ
  let η' := localCentralizerHaar4 v γ'
  let H := Hyperspecial 4 v
  have hγ' := isRegularEllipticGL4Q_conj γ r hγ
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace D := (localCentralizerClosed4 v γ').isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : BorelSpace C := Subtype.borelSpace _
  let : BorelSpace D := Subtype.borelSpace _
  let : IsHaarMeasure η := localCentralizerHaar4_isHaar v γ
  let : IsHaarMeasure η' := localCentralizerHaar4_isHaar v γ'
  let : IsMulRightInvariant η := localCentralizerHaar4_rightInvariant v γ hγ
  let : IsMulRightInvariant η' := localCentralizerHaar4_rightInvariant v γ' hγ'
  have he (c : C) : (e c : G) = t*c.val*t⁻¹ := localCentralizerTransport4_val v γ r c
  have hη : MeasurePreserving e η η' := ⟨e.continuous.measurable,localCentralizerHaar4_map_conj v γ r hγ⟩
  have hQ := map_quotientMeasure_leftTranslate t e he μ η η' hη
    (localCentralizerClosed4 v γ) (localCentralizerClosed4 v γ')
    (finitePlaceIntegralSubgroup_isOpen 4 v) (finitePlaceIntegralSubgroup_isCompact 4 v)
  let F : G ⧸ C → ℂ := descend C (fun g => f (g⁻¹*a*g)) (orbitalTest_leftInvariant4 v γ f)
  let F' : G ⧸ D → ℂ := descend D (fun g => f (g⁻¹*b*g)) (orbitalTest_leftInvariant4 v γ' f)
  have hF' : Measurable F' := measurable_descend D
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable) _
  have hcomp : F' ∘ translateQuotient t e he = F := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C q
    rw [Function.comp_apply]
    dsimp only [F,F']
    rw [translateQuotient_inverseCoset,descend_inverseCoset,descend_inverseCoset]
    change f ((t*g)⁻¹*b*(t*g)) = f (g⁻¹*a*g)
    have hb : b = t*a*t⁻¹ := embedFinitePlaceGL4_conj v r γ
    rw [hb]
    congr 1
    rw [_root_.mul_inv_rev]
    simp only [mul_assoc,inv_mul_cancel_left]
  change (∫ q, F q ∂quotientMeasure C H μ η) = ∫ q, F' q ∂quotientMeasure D H μ η'
  rw [←hQ,integral_map (measurable_translateQuotient t e he).aemeasurable hF'.aestronglyMeasurable]
  change _ = ∫ q, (F' ∘ translateQuotient t e he) q ∂quotientMeasure C H μ η
  rw [hcomp]

theorem detShellMatrixIndicator4_measurable (v : FinPlace ℚ) (r : ℕ) :
    Measurable (detShellMatrixIndicator4 v r) := by
  have h : MeasurableSet (GodementJacquet.integralMatrixTest (n:=4) v ∩
      {g | v.ord (Matrix.GeneralLinearGroup.det g) = (r:ℤ)}) :=
    (GodementJacquet.integralMatrixTest_measurable v).inter
      (isClosed_eq (v.continuous_ord.comp Matrix.GeneralLinearGroup.continuous_det) continuous_const).measurableSet
  let U : Set (FinitePlaceGL 4 v) := GodementJacquet.integralMatrixTest v ∩
      {g | v.ord (Matrix.GeneralLinearGroup.det g) = (r:ℤ)}
  have he : detShellMatrixIndicator4 v r = U.indicator (fun _ => (1:ℂ)) := by
    funext g
    by_cases hg : g ∈ U
    · rw [Set.indicator_of_mem hg,detShellMatrixIndicator4]
      exact ite_eq_left (show g ∈ GodementJacquet.integralMatrixTest v ∧
        v.ord (Matrix.GeneralLinearGroup.det g) = (r:ℤ) from hg)
    · rw [Set.indicator_of_notMem hg,detShellMatrixIndicator4]
      exact ite_eq_right (show ¬ (g ∈ GodementJacquet.integralMatrixTest v ∧
        v.ord (Matrix.GeneralLinearGroup.det g) = (r:ℤ)) from hg)
  rw [he]
  exact (measurable_const : Measurable (fun _ : FinitePlaceGL 4 v => (1:ℂ))).indicator h

theorem beLocalTestFunction4_measurable (p : ℕ) (hp : p.Prime) (k : ℕ) (v : FinPlace ℚ) :
    Measurable (beLocalTestFunction4 p hp k v) := by
  by_cases hv : v = ratPlaceOfPrime p hp
  · have he : beLocalTestFunction4 p hp k v = fun g =>
        ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3*k) : ℂ)) * detShellMatrixIndicator4 v k g := by
      funext g
      rw [beLocalTestFunction4,ite_eq_left hv]
    rw [he]
    exact measurable_const.mul (detShellMatrixIndicator4_measurable v k)
  · have he : beLocalTestFunction4 p hp k v = detShellMatrixIndicator4 v 0 := by
      funext g
      rw [beLocalTestFunction4,ite_eq_right hv]
    rw [he]
    exact detShellMatrixIndicator4_measurable v 0

end TruthMines.Results.GL4BeyondEndoscopy
