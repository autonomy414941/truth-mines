module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongWellPosedness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-slab transport of strong wave solutions and the true pivot derivative
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.Coordinates
variable {B V H:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Continuity of the actual velocity upgrades the original weak kinematic
equation to the classical pivot derivative, including one-sided endpoint derivatives. -/
theorem pivotStrongDerivative_of_primitive {J:V→L[ℝ]H} {s t:ℝ} (st:s<t)
    {u₀:V} {w:TimeL2 H s t} {u:TimeL2 V s t}
    (kin:(fun r=>J (u r)) =ᵐ[slab s t] fun r=>J u₀ + ∫y in s..r,w y) {U:ℝ→V} {W:ℝ→H} (cU:Continuous U) (cW:Continuous W)
    (aeU:(u:ℝ→V)=ᵐ[slab s t] U) (aeW:(w:ℝ→H)=ᵐ[slab s t] W) :
    ∀r∈Icc s t,HasDerivWithinAt (fun q=>J (U q)) (W r) (Icc s t) r := by
  let T (r:ℝ) := J u₀ + ∫y in s..r,W y
  have dT (r:ℝ) : HasDerivAt T (W r) r := by
    exact (intervalIntegral.integral_hasDerivAt_right (cW.intervalIntegrable _ _)
      cW.stronglyMeasurable.stronglyMeasurableAtFilter cW.continuousAt).const_add _
  have changeW (r:ℝ) (hr:r∈Icc s t) : (∫y in s..r, w y)=∫y in s..r,W y := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hr.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) aeW
  have ae : (fun r=>J (U r)) =ᵐ[slab s t] T := by
    filter_upwards [aeU,kin,
      ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r h₁ h₂ hr
    exact (congrArg J h₁.symm).trans (h₂.trans (congrArg (J u₀ + ·) (changeW r (Ioc_subset_Icc_self hr))))
  change (fun r=>J (U r)) =ᵐ[(volume:Measure ℝ).restrict (Ioc s t)] T at ae
  rw [restrict_Ioc_eq_restrict_Icc] at ae
  have eqOn := (volume:Measure ℝ).eqOn_Icc_of_ae_eq st.ne ae (J.continuous.comp cU).continuousOn
    (continuous_iff_continuousAt.mpr fun r=>(dT r).continuousAt).continuousOn
  exact fun r hr=>(dT r).hasDerivWithinAt.congr_of_mem (fun q hq=>eqOn hq) hr

theorem pivotStrongDerivative {J:V→L[ℝ]H} {s t:ℝ} (st:s<t)
    {G:PrincipalForms J s t} {u₀:V} {w₀:H} {f w:TimeL2 H s t} {u:TimeL2 V s t}
    (weak:IsEnergySolution G u₀ w₀ f u w) {U:ℝ→V} {W:ℝ→H} (cU:Continuous U) (cW:Continuous W)
    (aeU:(u:ℝ→V)=ᵐ[slab s t] U) (aeW:(w:ℝ→H)=ᵐ[slab s t] W) :
    ∀r∈Icc s t,HasDerivWithinAt (fun q=>J (U q)) (W r) (Icc s t) r :=
  pivotStrongDerivative_of_primitive st (pivot_primitive_from_solution st.le weak) cU cW aeU aeW

theorem velocityOfClassifiedTrajectory {J:V→L[ℝ]H} {s t:ℝ} (st:s<t)
    (G:PrincipalForms J s t) (L:B≃L[ℝ]V) (u₀:B) (w₀:H) (f:TimeL2 H s t)
    (pair:C(Icc s t,B)×C(Icc s t,H))
    (cls:∀u w,IsEnergySolution G (L u₀) w₀ f u w ↔
      (⇑u =ᵐ[slab s t] fun r=>L (IccExtend st.le pair.1 r)) ∧
      (⇑w =ᵐ[slab s t] IccExtend st.le pair.2)) :
    ∀r∈Icc s t,HasDerivWithinAt (fun q=>J (L (IccExtend st.le pair.1 q)))
      (IccExtend st.le pair.2 r) (Icc s t) r := by
  let X:C(Icc s t,V) := ⟨fun r=>L (pair.1 r),L.continuous.comp pair.1.continuous⟩
  let u:=continuousSlabToLp st.le X
  let w:=continuousSlabToLp st.le pair.2
  have eu : (u:ℝ→V)=ᵐ[slab s t] fun r=>L (IccExtend st.le pair.1 r) :=
    continuousSlabToLp_ae st.le X
  have ew : (w:ℝ→H)=ᵐ[slab s t] IccExtend st.le pair.2 := continuousSlabToLp_ae st.le pair.2
  exact pivotStrongDerivative st ((cls u w).2 ⟨eu,ew⟩)
    (L.continuous.comp ((continuous_IccExtend_iff (h:=st.le)).2 pair.1.continuous))
    ((continuous_IccExtend_iff (h:=st.le)).2 pair.2.continuous) eu ew

def TransportSpec (J:V→L[ℝ]H) (L:B≃L[ℝ]V) (s t:ℝ) (st:s<t) (G:PrincipalForms J s t) : Prop :=
    ∃ S:(B × H × TimeL2 H s t) →L[ℝ] C(Icc s t,B) × C(Icc s t,H),
      ∀ (u₀:B) (w₀:H) (f:TimeL2 H s t),
        let pair := S (u₀,w₀,f)
        let U := IccExtend st.le (fun a=>pair.1 a)
        let W := IccExtend st.le (fun a=>pair.2 a)
        let energy (r:ℝ) := (G.mass r (W r) (W r)+G.stiffness r (L (U r)) (L (U r)))/2
        U s = u₀ ∧ W s = w₀ ∧
        (∀ (u:TimeL2 V s t) (w:TimeL2 H s t),
          IsEnergySolution G (L u₀) w₀ f u w ↔
            (⇑u =ᵐ[slab s t] fun r=>L (U r)) ∧ (⇑w =ᵐ[slab s t] W)) ∧
        (∀r∈Icc s t,HasDerivWithinAt (fun q=>J (L (U q))) (W r) (Icc s t) r) ∧
        ∀ a∈Icc s t,∀ b∈Icc s t,energy b-energy a =
          ∫ r in a..b,inner ℝ (f r) (W r) +
            (deriv G.stiffness r (L (U r)) (L (U r)) - deriv G.mass r (W r) (W r))/2

theorem waveTransport (J:V→L[ℝ]H) (inj:Function.Injective J) (den:DenseRange J)
    (L:B≃L[ℝ]V) (s t:ℝ) (st:s<t) (G:PrincipalForms J s t) :
    TransportSpec J L s t st G := by
  obtain ⟨S0,h0⟩ := variationalWaveStrongEnergy_holds V H J inj den s t st G
  let pre := L.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (H × TimeL2 H s t))
  let post := (L.symm.toContinuousLinearMap.compLeftContinuous ℝ (Icc s t)).prodMap
    (ContinuousLinearMap.id ℝ C(Icc s t,H))
  let S := post.comp (S0.comp pre)
  refine ⟨S,?_⟩
  intro u₀ w₀ f
  let src:=S0 (L u₀,w₀,f)
  let dst:=S (u₀,w₀,f)
  let U := IccExtend st.le (fun a=>dst.1 a)
  let W := IccExtend st.le (fun a=>dst.2 a)
  let U0 := IccExtend st.le (fun a=>src.1 a)
  have rel (r:ℝ) : L (U r)=U0 r := L.apply_symm_apply _
  have hv : IccExtend st.le (fun a=>src.2 a) = W := rfl
  obtain ⟨hu,hw,kl,work⟩ := h0 (L u₀) w₀ f
  change U0 s = L u₀ at hu
  change W s = w₀ at hw
  have cls : ∀ (u:TimeL2 V s t) (w:TimeL2 H s t),
      IsEnergySolution G (L u₀) w₀ f u w ↔
        (⇑u =ᵐ[slab s t] fun r=>L (U r)) ∧ (⇑w =ᵐ[slab s t] W) := by
    intro u w
    simp_rw [rel]
    exact kl u w
  refine ⟨L.injective ((rel s).trans hu),hw,cls,
    velocityOfClassifiedTrajectory st G L u₀ w₀ f dst cls,?_⟩
  · intro a ha b hb
    change (G.mass b (W b) (W b) + G.stiffness b (L (U b)) (L (U b)))/2 -
      (G.mass a (W a) (W a)+G.stiffness a (L (U a)) (L (U a)))/2 =
      ∫ r in a..b, inner ℝ (f r) (W r) +
        (deriv G.stiffness r (L (U r)) (L (U r))-deriv G.mass r (W r) (W r))/2
    simp_rw [rel]
    exact work a ha b hb

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.Coordinates
