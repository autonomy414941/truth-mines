/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedDriftModeZero
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongScalar
import Mathlib.Tactic

/-! # A genuine weak drift mode has a classical representative

The existing finite-slab absolutely continuous representative theorem
is applied twice, to the mode and its weighted derivative. The actual
increments then have continuous right hand sides. On overlapping
open slabs the representatives agree by uniqueness of continuous
functions equal almost everywhere. Their common C² representative
satisfies the genuine classical drift equation and hence the existing
whole-line bounded-mode vanishing theorem applies.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem hasDerivAt_of_continuous_increments {s t:ℝ} {E W:ℝ→ℝ}
    (hW:ContinuousOn W (Icc s t))
    (hinc:∀x∈Icc s t,E x-E s=∫y in s..x,W y)
    {x:ℝ}(hx:x∈Ioo s t) : HasDerivAt E (W x) x := by
  have hi : IntervalIntegrable W volume s x :=
    (hW.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hmeas := (hW.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
    (μ:=volume) isOpen_Ioo x hx
  have hc : ContinuousAt W x := hW.continuousAt (Icc_mem_nhds_iff.mpr hx)
  have D := intervalIntegral.integral_hasDerivAt_right hi hmeas hc
  have e : E=ᶠ[𝓝 x] (fun z=>E s+∫y in s..z,W y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have H := hinc y (Ioo_subset_Icc_self hy)
    linarith
  exact (D.const_add (E s)).congr_of_eventuallyEq e

private structure DriftSlabRep (H h g:ℝ→ℝ)(lam s t:ℝ) where
  E : ℝ→ℝ
  F : ℝ→ℝ
  continuousE : ContinuousOn E (Icc s t)
  continuousF : ContinuousOn F (Icc s t)
  aeE : h=ᵐ[slab s t] E
  aeF : (fun x=>H x*g x)=ᵐ[slab s t] F
  derivativeE : ∀x∈Ioo s t,HasDerivAt E (F x/H x) x
  derivativeF : ∀x∈Ioo s t,HasDerivAt F (lam*H x*E x) x

private theorem exists_drift_slab_rep {lam s t:ℝ} (hst:s<t)
    (H h g:ℝ→ℝ) (hH:Continuous H)(hpos:∀x,0<H x)
    (hi:Integrable h (slab s t))(gi:Integrable g (slab s t))
    (bal:∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*h x ∂slab s t)=∫x,η x*g x ∂slab s t)
    (balF:∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*(H x*g x) ∂slab s t)=∫x,η x*(lam*H x*h x) ∂slab s t) :
    Nonempty (DriftSlabRep H h g lam s t) := by
  have hgi : Integrable (fun x=>H x*g x) (slab s t) :=
    IntegrableOn.continuousOn_mul_of_subset hH.continuousOn gi isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
  have hhi : Integrable (fun x=>lam*H x*h x) (slab s t) :=
    IntegrableOn.continuousOn_mul_of_subset (continuous_const.mul hH).continuousOn hi
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  obtain ⟨E,hE,aeE,incE⟩:=slab_ac_of_distributional_derivative hst h g hi gi bal
  obtain ⟨F,hF,aeF,incF⟩:=slab_ac_of_distributional_derivative hst
    (fun x=>H x*g x) (fun x=>lam*H x*h x) hgi hhi balF
  have hEc : ContinuousOn E (Icc s t) := by
    simpa only [uIcc_of_le hst.le] using hE.continuousOn
  have hFc : ContinuousOn F (Icc s t) := by
    simpa only [uIcc_of_le hst.le] using hF.continuousOn
  have aeg : g=ᵐ[slab s t] (fun x=>F x/H x) := by
    filter_upwards [aeF] with x hx
    exact (eq_div_iff (hpos x).ne').mpr (by simpa only [mul_comm] using hx)
  have aeg' := (ae_restrict_iff' measurableSet_Ioc).mp aeg
  have aeh' := (ae_restrict_iff' measurableSet_Ioc).mp aeE
  have Einc (x:ℝ)(hx:x∈Icc s t) : E x-E s=∫y in s..x,F y/H y := by
    rw [incE s ⟨le_rfl,hst.le⟩ x hx]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [aeg'] with y hy hI
    rw [uIoc_of_le hx.1] at hI
    exact hy ⟨hI.1,hI.2.trans hx.2⟩
  have Finc (x:ℝ)(hx:x∈Icc s t) : F x-F s=∫y in s..x,lam*H y*E y := by
    rw [incF s ⟨le_rfl,hst.le⟩ x hx]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [aeh'] with y hy hI
    rw [uIoc_of_le hx.1] at hI
    rw [hy ⟨hI.1,hI.2.trans hx.2⟩]
  exact ⟨⟨E,F,hEc,hFc,aeE,aeF,
    fun x hx=>hasDerivAt_of_continuous_increments
      (hFc.div hH.continuousOn (fun y _=>(hpos y).ne')) Einc hx,
    fun x hx=>hasDerivAt_of_continuous_increments
      ((continuous_const.mul hH).continuousOn.mul hEc) Finc hx⟩⟩

/-- The genuine weak scalar equation with positive smooth density has
a whole-line C² representative. Both the original mode and its weak
derivative equal the actual classical mode and derivative a.e. -/
theorem weak_drift_mode_classical_representative {lam:ℝ}
    (H h g:ℝ→ℝ) (hH:ContDiff ℝ ∞ H)(hpos:∀x,0<H x)
    (hi:∀s t:ℝ,s<t→Integrable h (slab s t))
    (gi:∀s t:ℝ,s<t→Integrable g (slab s t))
    (bal:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*h x ∂slab s t)=∫x,η x*g x ∂slab s t)
    (balF:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*(H x*g x) ∂slab s t)=∫x,η x*(lam*H x*h x) ∂slab s t) :
    ∃ E:ℝ→ℝ,ContDiff ℝ 2 E∧h=ᵐ[volume] E∧g=ᵐ[volume] deriv E∧
      ∀x,deriv (deriv E) x+(deriv H x/H x)*deriv E x-lam*E x=0 := by
  classical
  let s (n:ℕ) : ℝ := -((n:ℝ)+1)
  let t (n:ℕ) : ℝ := (n:ℝ)+1
  have hst(n:ℕ) : s n<t n := by dsimp [s,t];linarith [Nat.cast_nonneg (α:=ℝ) n]
  let I (n:ℕ) := Ioo (s n) (t n)
  let D (n:ℕ) : DriftSlabRep H h g lam (s n) (t n) :=
    Classical.choice (exists_drift_slab_rep (lam:=lam) (hst n) H h g hH.continuous hpos
      (hi _ _ (hst n)) (gi _ _ (hst n)) (bal _ _ (hst n)) (balF _ _ (hst n)))
  let E₀ (n:ℕ) := (D n).E
  let F₀ (n:ℕ) := (D n).F
  have hEae(n:ℕ) : ∀ᵐ x ∂(volume:Measure ℝ), x∈I n→h x=E₀ n x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (D n).aeE] with x hx hI
    exact hx ⟨hI.1,hI.2.le⟩
  have hFae(n:ℕ) : ∀ᵐ x ∂(volume:Measure ℝ), x∈I n→H x*g x=F₀ n x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (D n).aeF] with x hx hI
    exact hx ⟨hI.1,hI.2.le⟩
  have agreeE(i j:ℕ) : EqOn (E₀ i) (E₀ j) (I i∩I j) := by
    have hopen : IsOpen (I i∩I j) := isOpen_Ioo.inter isOpen_Ioo
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ hopen
      ((D i).continuousE.mono (fun _ hx=>Ioo_subset_Icc_self hx.1))
      ((D j).continuousE.mono (fun _ hx=>Ioo_subset_Icc_self hx.2))
    apply (ae_restrict_iff' hopen.measurableSet).mpr
    filter_upwards [hEae i,hEae j] with x hi' hj' hx
    exact (hi' hx.1).symm.trans (hj' hx.2)
  have agreeF(i j:ℕ) : EqOn (F₀ i) (F₀ j) (I i∩I j) := by
    have hopen : IsOpen (I i∩I j) := isOpen_Ioo.inter isOpen_Ioo
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ hopen
      ((D i).continuousF.mono (fun _ hx=>Ioo_subset_Icc_self hx.1))
      ((D j).continuousF.mono (fun _ hx=>Ioo_subset_Icc_self hx.2))
    apply (ae_restrict_iff' hopen.measurableSet).mpr
    filter_upwards [hFae i,hFae j] with x hi' hj' hx
    exact (hi' hx.1).symm.trans (hj' hx.2)
  have cover(x:ℝ) : ∃n:ℕ,x∈I n := by
    obtain ⟨n,hn⟩:=exists_nat_gt |x|
    refine ⟨n,?_⟩
    change -((n:ℝ)+1)<x∧x<(n:ℝ)+1
    constructor <;> linarith [le_abs_self x,neg_abs_le x]
  let idx(x:ℝ):ℕ := Classical.choose (cover x)
  have hidx(x:ℝ) : x∈I (idx x) := Classical.choose_spec (cover x)
  let E(x:ℝ):ℝ := E₀ (idx x) x
  let F(x:ℝ):ℝ := F₀ (idx x) x
  have glueE(n:ℕ) : EqOn E (E₀ n) (I n) := fun x hx=>agreeE (idx x) n ⟨hidx x,hx⟩
  have glueF(n:ℕ) : EqOn F (F₀ n) (I n) := fun x hx=>agreeF (idx x) n ⟨hidx x,hx⟩
  have hAE : h=ᵐ[volume] E := by
    filter_upwards [ae_all_iff.mpr hEae] with x hx
    exact hx (idx x) (hidx x)
  have fAE : (fun x=>H x*g x)=ᵐ[volume] F := by
    filter_upwards [ae_all_iff.mpr hFae] with x hx
    exact hx (idx x) (hidx x)
  have hEd(x:ℝ) : HasDerivAt E (F x/H x) x := by
    have e : E=ᶠ[𝓝 x] E₀ (idx x) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hidx x)] with y hy
      exact glueE (idx x) hy
    rw [glueF (idx x) (hidx x)]
    exact ((D (idx x)).derivativeE x (hidx x)).congr_of_eventuallyEq e
  have hFd(x:ℝ) : HasDerivAt F (lam*H x*E x) x := by
    have e : F=ᶠ[𝓝 x] F₀ (idx x) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hidx x)] with y hy
      exact glueF (idx x) hy
    rw [glueE (idx x) (hidx x)]
    exact ((D (idx x)).derivativeF x (hidx x)).congr_of_eventuallyEq e
  have ec : Continuous E := continuous_iff_continuousAt.mpr fun x=>(hEd x).continuousAt
  have eEd : deriv E=fun x=>F x/H x := funext fun x=>(hEd x).deriv
  have eFd : deriv F=fun x=>lam*H x*E x := funext fun x=>(hFd x).deriv
  have hdH : Differentiable ℝ H := hH.differentiable (by simp)
  have hF1 : ContDiff ℝ 1 F := (contDiff_one_iff_deriv).mpr
    ⟨fun x=>(hFd x).differentiableAt,by rw [eFd]; exact (continuous_const.mul hH.continuous).mul ec⟩
  have hE2 : ContDiff ℝ 2 E := by
    rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun x=>(hEd x).differentiableAt,by simp,?_⟩
    rw [eEd]
    exact hF1.div (hH.of_le (by simp)) (fun x=>(hpos x).ne')
  have gAE : g=ᵐ[volume] deriv E := by
    filter_upwards [fAE] with x hx
    rw [eEd]
    exact (eq_div_iff (hpos x).ne').mpr (by simpa only [mul_comm] using hx)
  refine ⟨E,hE2,hAE,gAE,?_⟩
  intro x
  have hdd : deriv (deriv E) x=(lam*H x*E x*H x-F x*deriv H x)/(H x)^2 := by
    rw [eEd]
    exact ((hFd x).div ((hdH x).hasDerivAt) (hpos x).ne').deriv
  rw [hdd,eEd]
  field_simp [(hpos x).ne']
  ring

/-- A weak homogeneous mode with positive smooth density, drift
bounded by two, spectral parameter greater than three, and an a.e.
whole-line bound vanishes a.e. -/
theorem bounded_weak_drift_positive_mode_zero {lam M:ℝ}(hlam:3<lam)
    (H h g:ℝ→ℝ) (hH:ContDiff ℝ ∞ H)(hpos:∀x,0<H x)
    (hdrift:∀x,|deriv H x/H x|≤2)
    (hi:∀s t:ℝ,s<t→Integrable h (slab s t))
    (gi:∀s t:ℝ,s<t→Integrable g (slab s t))
    (bal:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*h x ∂slab s t)=∫x,η x*g x ∂slab s t)
    (balF:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*(H x*g x) ∂slab s t)=∫x,η x*(lam*H x*h x) ∂slab s t)
    (hbound:∀ᵐ x ∂(volume:Measure ℝ),|h x|≤M) :
    h=ᵐ[volume] (fun _=>0) := by
  obtain ⟨E,hE,hAE,_,hEq⟩:=weak_drift_mode_classical_representative
    (lam:=lam) H h g hH hpos hi gi bal balF
  have hmaxae : (fun x=>max |E x| M)=ᵐ[volume] (fun _=>M) := by
    filter_upwards [hAE,hbound] with x hx hb
    rw [←hx,max_eq_right hb]
  have hmax : (fun x=>max |E x| M)=(fun _=>M) :=
    Measure.eq_of_ae_eq hmaxae (hE.continuous.abs.max continuous_const) continuous_const
  have hEb(x:ℝ) : |E x|≤M := max_eq_right_iff.mp (congrFun hmax x)
  have hz : E=fun _=>0 :=
    bounded_drift_positive_mode_zero hlam hE hEb hdrift hEq
  rwa [hz] at hAE

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
