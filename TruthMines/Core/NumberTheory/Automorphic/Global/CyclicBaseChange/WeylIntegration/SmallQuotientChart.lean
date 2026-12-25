/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.SmallProductChart

/-!
# Haar disintegration in an adapted quotient chart

The quotient is the native homogeneous space (using inversion to
represent left cosets). The quotient density follows from the existing
Weil formula and from multiplication of the two actual unit factors.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped NNReal ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {k A V W : Type*} [NontriviallyNormedField k]
variable [NormedRing A] [NormedAlgebra k A] [CompleteSpace A]
variable [NormedAddCommGroup V] [NormedSpace k V]
variable [NormedAddCommGroup W] [NormedSpace k W]
variable [IsUltrametricDist (V×W)] [CompleteSpace V] [CompleteSpace W]
variable [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] [SecondCountableTopology W]
variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] [SecondCountableTopology Aˣ]
variable (e : (V×W) ≃L[k] A)

def productUnit (p : V×W) : Aˣ := coordUnit e (p.1,0) * coordUnit e (0,p.2)

omit [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] in
theorem measurable_productUnit : Measurable (productUnit e) :=
  ((measurable_coordUnit e).comp (measurable_fst.prodMk measurable_const)).mul
    ((measurable_coordUnit e).comp (measurable_const.prodMk measurable_snd))

omit [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] [SecondCountableTopology W] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology Aˣ] in
theorem ae_coordUnit_unitCoord {r : ℝ} (h : SmallUnitBallData e r) (μ : Measure Aˣ) :
    (coordUnit e ∘ unitCoord e) =ᵐ[μ.restrict (coordinateUnitBall e h : Set Aˣ)] id := by
  filter_upwards [ae_restrict_mem (isOpen_coordinateUnitBall e h).measurableSet] with g hg
  exact unitCoord_injective e (unitCoord_coordUnit e h hg)

theorem map_productUnit_restrict {r : ℝ} (h : SmallUnitBallData e r)
    (μ : Measure Aˣ) [μ.IsHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (ω : Measure W) [ω.IsAddHaarMeasure] :
    μ.restrict (coordinateUnitBall e h : Set Aˣ) =
      (μ (coordinateUnitBall e h : Set Aˣ) / (ν.prod ω) (closedBall 0 r)) •
        (((ν.prod ω).restrict (closedBall 0 r)).map (productUnit e)) := by
  let B := closedBall (0:V×W) r
  let K := coordinateUnitBall e h
  let m := ν.prod ω
  have hm : (m.restrict B).map (coordinateProduct e) = m.restrict B := by
    have hb := coordinateProduct_ball_bijective e h
    simpa only [coordinateProduct_zero e] using
      map_restrict_closedBall_of_isometric_surj m (coordinateProduct e) 0 r h.pos.le hb.1
        (by simpa only [coordinateProduct_zero e] using hb.2.surjOn)
  have hcont : Continuous (coordinateProduct e) := by
    unfold coordinateProduct coordMul
    exact continuous_id.add (e.symm.continuous.comp
      ((e.continuous.comp (continuous_fst.prodMk continuous_const)).mul
       (e.continuous.comp (continuous_const.prodMk continuous_snd))))
  have hmap : (m.restrict B).map (productUnit e) = (m.restrict B).map (coordUnit e) := by
    have h₁ : (productUnit e) =ᵐ[m.restrict B] (coordUnit e ∘ coordinateProduct e) := by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with p hp
      apply unitCoord_injective e
      rw [show unitCoord e (productUnit e p) = coordinateProduct e p from unitCoord_product e h hp]
      exact (unitCoord_coordUnit e h ((coordinateProduct_ball_bijective e h).2.mapsTo hp)).symm
    rw [Measure.map_congr h₁,← Measure.map_map (measurable_coordUnit e) hcont.measurable,hm]
  have hcoord : Measurable (unitCoord e) :=
    (e.symm.continuous.comp (Units.continuous_val.sub continuous_const)).measurable
  have hμ := map_restrict_coordinateUnitBall e h μ m
  have he : (μ.restrict (K:Set Aˣ)).map (coordUnit e ∘ unitCoord e) =
      μ.restrict (K:Set Aˣ) := by rw [Measure.map_congr (ae_coordUnit_unitCoord e h μ),Measure.map_id]
  rw [← Measure.map_map (measurable_coordUnit e) hcoord,hμ,
    Measure.map_smul _ (measurable_coordUnit e).aemeasurable] at he
  rw [← hmap] at he
  exact he.symm

/-- A local section of the left coset quotient, using the second adapted
coordinate factor. -/
def quotientCoord (H : Subgroup Aˣ) (y : W) : Aˣ ⧸ H :=
  inverseCoset H (coordUnit e (0,y))

omit [IsUltrametricDist (V × W)] [CompleteSpace V] [CompleteSpace W] [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] [SecondCountableTopology Aˣ] in
theorem measurable_quotientCoord (H : Subgroup Aˣ) : Measurable (quotientCoord e H) :=
  (measurable_inverseCoset H).comp ((measurable_coordUnit e).comp (measurable_const.prodMk measurable_id))

/-- The exact adapted quotient chart. Membership in the small portion
of the closed subgroup is equivalent to vanishing complement
coordinate. This is supplied below by the actual fixed Lie algebra. -/
omit [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] [SecondCountableTopology W] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [SecondCountableTopology Aˣ] in
theorem quotientCoord_ball_bijective (H : Subgroup Aˣ) {r : ℝ} (h : SmallUnitBallData e r)
    (hH : ∀ g : Aˣ, g ∈ coordinateUnitBall e h → (g ∈ H ↔ (unitCoord e g).2=0)) :
    Set.BijOn (quotientCoord e H) (closedBall 0 r)
      (inverseCoset H '' (coordinateUnitBall e h : Set Aˣ)) := by
  let K := coordinateUnitBall e h
  have hl (x : V) (hx : x ∈ closedBall 0 r) : (x,(0:W)) ∈ closedBall (0:V×W) r := by
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨hx,mem_closedBall_self h.pos.le⟩
  have hr (y : W) (hy : y ∈ closedBall 0 r) : ((0:V),y) ∈ closedBall (0:V×W) r := by
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨mem_closedBall_self h.pos.le,hy⟩
  have hmem {p : V×W} (hp : p ∈ closedBall 0 r) : coordUnit e p ∈ K := by
    change unitCoord e (coordUnit e p) ∈ closedBall 0 r
    rw [unitCoord_coordUnit e h hp]; exact hp
  have hh (x : V) (hx : x ∈ closedBall 0 r) : coordUnit e (x,0) ∈ H :=
    (hH _ (hmem (hl x hx))).2 (by rw [unitCoord_coordUnit e h (hl x hx)])
  refine ⟨?_,?_,?_⟩
  · intro y hy
    exact ⟨coordUnit e (0,y),hmem (hr y hy),rfl⟩
  · intro y hy z hz he
    obtain ⟨u,hu⟩ := (inverseCoset_eq_iff H _ _).mp he
    have hu' : u.val = coordUnit e (0,z)*(coordUnit e (0,y))⁻¹ := by
      change coordUnit e (0,z)=u.val*coordUnit e (0,y) at hu
      rw [hu,mul_assoc,mul_inv_cancel,mul_one]
    have huK : u.val∈K := by rw [hu']; exact K.mul_mem (hmem (hr z hz)) (K.inv_mem (hmem (hr y hy)))
    let x := (unitCoord e u.val).1
    have hsnd := (hH _ huK).1 u.prop
    have huc : unitCoord e u.val = (x,0) := Prod.ext rfl hsnd
    have hx : x∈closedBall (0:V) r := by
      have h' : unitCoord e u.val∈closedBall (0:V×W) r := huK
      rw [huc,show (0:V×W)=(0,0) from rfl,← closedBall_prod_same] at h'
      exact h'.1
    have huval : u.val=coordUnit e (x,0) :=
      unitCoord_injective e (by rw [unitCoord_coordUnit e h (hl x hx),huc])
    have hxy : (x,y) ∈ closedBall (0:V×W) r := by
      rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]; exact ⟨hx,hy⟩
    have he' : coordinateProduct e (x,y) = coordinateProduct e (0,z) := by
      rw [← unitCoord_product e h hxy,← unitCoord_product e h (hr z hz),← huval]
      have hzero : coordUnit e (0:V×W)=1 := unitCoord_injective e (by
        rw [unitCoord_coordUnit e h (mem_closedBall_self h.pos.le)]; simp [unitCoord])
      change unitCoord e (u.val*coordUnit e (0,y)) =
        unitCoord e (coordUnit e (0:V×W) * coordUnit e (0,z))
      rw [hzero,one_mul,hu]
    exact congrArg Prod.snd ((coordinateProduct_ball_bijective e h).2.injOn hxy (hr z hz) he')
  · rintro q ⟨g,hg,rfl⟩
    obtain ⟨p,hp,hpg⟩ := (coordinateProduct_ball_bijective e h).2.surjOn
      (show unitCoord e g∈closedBall (0:V×W) r from hg)
    have hp' : p.1∈closedBall (0:V) r ∧ p.2∈closedBall (0:W) r := by
      rwa [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same] at hp
    have he : productUnit e p = g := unitCoord_injective e ((unitCoord_product e h hp).trans hpg)
    refine ⟨p.2,hp'.2,?_⟩
    rw [← he]
    exact (inverseCoset_subgroup_mul H ⟨coordUnit e (p.1,0),hh p.1 hp'.1⟩ _).symm

/-- The exact measure of the quotient chart: group Haar divided by the
stabilizer Haar, with the first-coordinate mass canceled. -/
theorem map_quotientCoord_restrict (H : Subgroup Aˣ) (hclosed : IsClosed (H : Set Aˣ))
    {r : ℝ} (h : SmallUnitBallData e r)
    (hH : ∀ g : Aˣ, g ∈ coordinateUnitBall e h → (g ∈ H ↔ (unitCoord e g).2=0))
    (μ : Measure Aˣ) [μ.IsHaarMeasure] [SigmaFinite μ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η]
    (ν : Measure V) [ν.IsAddHaarMeasure] (ω : Measure W) [ω.IsAddHaarMeasure] :
    (quotientMeasure H (coordinateUnitBall e h) μ η).restrict
      (inverseCoset H '' (coordinateUnitBall e h : Set Aˣ)) =
      ((η (compactStabilizer H (coordinateUnitBall e h) 1))⁻¹ *
        (μ (coordinateUnitBall e h : Set Aˣ) / (ν.prod ω) (closedBall 0 r)) * ν (closedBall 0 r)) •
          ((ω.restrict (closedBall 0 r)).map (quotientCoord e H)) := by
  let K := coordinateUnitBall e h
  let B := closedBall (0:V×W) r
  let B₁ := closedBall (0:V) r
  let B₂ := closedBall (0:W) r
  have hB : B=B₁×ˢB₂ := (closedBall_prod_same (0:V) (0:W) r).symm
  have hmap : ((ν.prod ω).restrict B).map (inverseCoset H ∘ productUnit e) =
      ν B₁ • ((ω.restrict B₂).map (quotientCoord e H)) := by
    have he : (inverseCoset H ∘ productUnit e) =ᵐ[(ν.prod ω).restrict B] (quotientCoord e H ∘ Prod.snd) := by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with p hp
      have hp' : p.1∈B₁ ∧ p.2∈B₂ := by rwa [hB] at hp
      have hp₁ : (p.1,(0:W))∈B := by rw [hB]; exact ⟨hp'.1,mem_closedBall_self h.pos.le⟩
      have hg : coordUnit e (p.1,0)∈K := by
        change unitCoord e (coordUnit e (p.1,0))∈B
        rw [unitCoord_coordUnit e h hp₁]; exact hp₁
      have hgH : coordUnit e (p.1,0)∈H := (hH _ hg).2 (by rw [unitCoord_coordUnit e h hp₁])
      exact inverseCoset_subgroup_mul H ⟨coordUnit e (p.1,0),hgH⟩ (coordUnit e (0,p.2))
    rw [Measure.map_congr he,hB,← Measure.prod_restrict,← Measure.map_map (measurable_quotientCoord e H) measurable_snd,
      Measure.map_snd_prod,Measure.restrict_apply_univ,
      Measure.map_smul _ (measurable_quotientCoord e H).aemeasurable]
  have hslice : compactSlice K (1:Aˣ) = (K:Set Aˣ) := by ext g; simp [compactSlice]
  have hw := quotientMeasure_restrict_compactSlice μ η (K:=K) hclosed
    (isOpen_coordinateUnitBall e h) (isCompact_coordinateUnitBall e h) 1
  rw [hslice,map_productUnit_restrict e h μ ν ω,Measure.map_smul _ (measurable_inverseCoset H).aemeasurable,
    Measure.map_map (measurable_inverseCoset H) (measurable_productUnit e),hmap,
    smul_smul,smul_smul] at hw
  exact hw

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
