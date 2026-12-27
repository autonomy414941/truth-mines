module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaDistanceCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Arc subdivision in the collapsed area metric

Although the metric density can vanish on the axes, length remains
additive under restriction and changes of parameter. No strict positivity
of the density or regularity of a distance minimizer is assumed here. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

theorem areaSpeed_nonneg (μ : ℝ) (F : Fields) (p v : OrbitPlane) :
    0≤areaSpeed μ F p v := by unfold areaSpeed; positivity

theorem areaSpeed_smul (μ : ℝ) (F : Fields) (p v : OrbitPlane) {c : ℝ} (hc : 0≤c) :
    areaSpeed μ F p (c•v)=c*areaSpeed μ F p v := by
  unfold areaSpeed
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show (μ*(c*v.1))^2+(c*v.2)^2=c^2*((μ*v.1)^2+v.2^2) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  ring

private theorem speed_continuous (μ : ℝ) (F : Fields) {D : Set OrbitPlane} {γ : ℝ→OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D)
    (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hD : MapsTo γ (Icc 0 1) D) :
    ContinuousOn (fun t=>areaSpeed μ F (γ t) (deriv γ t)) (Icc 0 1) := by
  have C : ContinuousOn γ (Icc (0:ℝ) 1) := fun t ht=>(h t ht).continuousAt.continuousWithinAt
  have V : ContinuousOn (deriv γ) (Icc (0:ℝ) 1) := by
    have k : ContDiffOn ℝ 1 γ (Icc (0:ℝ) 1) := fun t ht=>(h t ht).contDiffWithinAt
    have u := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)
    refine (k.continuousOn_derivWithin u le_rfl).congr ?_
    intro t ht
    exact (((h t ht).differentiableAt (by norm_num)).derivWithin (u t ht)).symm
  have F0:ContinuousOn (fun t=>completionDensity F (γ t)) (Icc (0:ℝ) 1) :=
    hF.comp C hD
  unfold areaSpeed
  exact F0.abs.mul (((continuousOn_const.mul V.fst).pow 2).add (V.snd.pow 2)).sqrt

theorem areaArcLength_eq_integral (μ : ℝ) (F : Fields) {D : Set OrbitPlane} {γ : ℝ→OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D)
    (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hD : MapsTo γ (Icc 0 1) D) :
    areaArcLength μ F γ=ENNReal.ofReal (∫ t in (0:ℝ)..1,areaSpeed μ F (γ t) (deriv γ t)) := by
  have i := (speed_continuous μ F hF h hD).integrableOn_Icc (μ:=volume)
  rw [areaArcLength,intervalIntegral.integral_of_le zero_le_one,←restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact i.mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ fun t=>areaSpeed_nonneg μ F (γ t) (deriv γ t)

def arcSection (γ : ℝ→OrbitPlane) (a b : ℝ) : ℝ→OrbitPlane :=
  fun t=>γ ((b-a)*t+a)

private theorem argument_mem {a b t : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a≤b) (ht : t∈Icc (0:ℝ) 1) :
    (b-a)*t+a∈Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) ht.1) ha
  · calc _ ≤ (b-a)*1+a := by gcongr; exact ht.2
       _ ≤ 1 := by linarith

private theorem section_regular {γ : ℝ→OrbitPlane} {a b : ℝ}
    (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (ha : 0≤a) (hb : b≤1) (hab : a≤b) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (arcSection γ a b) t := by
  exact (h _ (argument_mem ha hb hab ht)).comp t ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)

private theorem section_image {γ : ℝ→OrbitPlane} {D : Set OrbitPlane} {a b : ℝ}
    (hD : MapsTo γ (Icc 0 1) D) (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    MapsTo (arcSection γ a b) (Icc 0 1) D := fun _ ht=>hD (argument_mem ha hb hab ht)

theorem section_length (μ : ℝ) (F : Fields) {D : Set OrbitPlane} {γ : ℝ→OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D)
    (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hD : MapsTo γ (Icc 0 1) D) {a b : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    areaArcLength μ F (arcSection γ a b)=ENNReal.ofReal
      (∫ t in a..b,areaSpeed μ F (γ t) (deriv γ t)) := by
  rw [areaArcLength_eq_integral μ F hF (section_regular h ha hb hab) (section_image hD ha hb hab)]
  congr 1
  let f:=fun t=>areaSpeed μ F (γ t) (deriv γ t)
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      areaSpeed μ F (arcSection γ a b t) (deriv (arcSection γ a b) t)=(b-a)*f ((b-a)*t+a) := by
    rw [uIcc_of_le zero_le_one] at ht
    have c:=(((hasDerivAt_id t).const_mul (b-a)).add_const a)
    have dg:HasDerivAt γ (deriv γ ((b-a)*t+a)) ((b-a)*t+a) :=
      ((h _ (argument_mem ha hb hab ht)).differentiableAt (by norm_num)).hasDerivAt
    have ds:HasDerivAt (arcSection γ a b) ((b-a)•deriv γ ((b-a)*t+a)) t := by
      change HasDerivAt (fun s:ℝ=>γ ((b-a)*s+a)) _ t
      simpa only [one_mul,mul_one,Function.comp_def,id_eq] using dg.scomp t c
    rw [ds.deriv,areaSpeed_smul μ F _ _ (sub_nonneg.mpr hab)]
    rfl
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul]
  change (b-a) • (∫ t in (0:ℝ)..1,f ((b-a)*t+a))=_
  rw [intervalIntegral.smul_integral_comp_mul_add]; simp [f]

/-- Any real arclength fraction of a smooth arc is attained by a subdivision,
including the case where the speed vanishes on a whole boundary interval. -/
theorem split_arc (μ : ℝ) (F : Fields) {D : Set OrbitPlane} {γ : ℝ→OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D)
    (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hD : MapsTo γ (Icc 0 1) D) {l : ℝ≥0∞} (hl : l≤areaArcLength μ F γ) :
    ∃ q∈D, HasAreaChain μ F D (γ 0) q l ∧
      HasAreaChain μ F D q (γ 1) (areaArcLength μ F γ-l) := by
  let f:=fun t=>areaSpeed μ F (γ t) (deriv γ t)
  let A:=fun t=>∫ s in (0:ℝ)..t,f s
  have C:=speed_continuous μ F hF h hD
  have I:=C.intervalIntegrable_of_Icc (μ:=volume) (by norm_num : (0:ℝ)≤1)
  have L:areaArcLength μ F γ=ENNReal.ofReal (A 1) := areaArcLength_eq_integral μ F hF h hD
  have ne:areaArcLength μ F γ≠⊤ := L ▸ ENNReal.ofReal_ne_top
  have ln:l≠⊤ := ne_top_of_le_ne_top ne hl
  have low:0≤A 1 := intervalIntegral.integral_nonneg zero_le_one (fun s _=>areaSpeed_nonneg μ F _ _)
  have hreal:l.toReal≤A 1 := by
    simpa only [L,ENNReal.toReal_ofReal low] using ENNReal.toReal_mono ne hl
  have CA : ContinuousOn A (Icc (0:ℝ) 1) :=
    uIcc_of_le (by norm_num : (0:ℝ)≤1) ▸ intervalIntegral.continuousOn_primitive_interval' I left_mem_uIcc
  obtain ⟨t,ht,hAt⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) CA
      (show l.toReal∈Icc (A 0) (A 1) by simpa [A] using And.intro (ENNReal.toReal_nonneg (a:=l)) hreal)
  have p := section_length μ F hF h hD (a:=0) (b:=t) le_rfl ht.2 ht.1
  have q := section_length μ F hF h hD (a:=t) (b:=1) ht.1 le_rfl ht.2
  have h1 : areaArcLength μ F (arcSection γ 0 t)=l := by
    rw [p,show (∫ s in (0:ℝ)..t,f s)=A t by rfl,hAt,ENNReal.ofReal_toReal ln]
  have ht' : t∈uIcc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
  have add : A t+(∫ s in t..1,f s)=A 1 :=
    intervalIntegral.integral_add_adjacent_intervals
      (I.mono_set (uIcc_subset_uIcc_left ht')) (I.mono_set (uIcc_subset_uIcc_right ht'))
  have nonneg : 0≤∫ s in t..1,f s :=
    intervalIntegral.integral_nonneg ht.2 (fun s _=>areaSpeed_nonneg μ F _ _)
  have h2 : areaArcLength μ F (arcSection γ t 1)=areaArcLength μ F γ-l := by
    rw [←h1,q,p,L,←add]
    change ENNReal.ofReal _=ENNReal.ofReal (A t+_) - ENNReal.ofReal (A t)
    rw [ENNReal.ofReal_add (intervalIntegral.integral_nonneg ht.1 (fun s _=>areaSpeed_nonneg μ F _ _)) nonneg]
    exact (ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top).symm
  refine ⟨γ t,hD ht,?_,?_⟩
  · rw [←h1]; simpa [arcSection] using HasAreaChain.arc (arcSection γ 0 t) (section_regular h le_rfl ht.2 ht.1)
      (section_image hD le_rfl ht.2 ht.1)
  · rw [←h2]; simpa [arcSection] using HasAreaChain.arc (arcSection γ t 1) (section_regular h ht.1 le_rfl ht.2)
      (section_image hD ht.1 le_rfl ht.2)

theorem HasAreaChain.endpoints {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    {p q : OrbitPlane} {l : ℝ≥0∞} (h : HasAreaChain μ F D p q l) :
    p∈D ∧ q∈D := by
  induction h with
  | stationary h => exact ⟨h,h⟩
  | arc γ h hD => exact ⟨hD (by simp),hD (by simp)⟩
  | reverse _ ih => exact ih.symm
  | join _ _ ih ih' => exact ⟨ih.1,ih'.2⟩

theorem HasAreaChain.finite {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D) {p q : OrbitPlane} {l : ℝ≥0∞}
    (h : HasAreaChain μ F D p q l) : l≠⊤ := by
  induction h with
  | stationary _ => simp
  | arc γ h hD => rw [areaArcLength_eq_integral μ F hF h hD]; exact ENNReal.ofReal_ne_top
  | reverse _ ih => exact ih
  | join _ _ ih ih' => exact ENNReal.add_ne_top.mpr ⟨ih,ih'⟩

theorem HasAreaChain.split {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D) {p q : OrbitPlane} {l : ℝ≥0∞}
    (h : HasAreaChain μ F D p q l) {t : ℝ≥0∞} (ht : t≤l) :
    ∃ z∈D, HasAreaChain μ F D p z t ∧ HasAreaChain μ F D z q (l-t) := by
  induction h generalizing t with
  | stationary hp =>
    have : t=0 := nonpos_iff_eq_zero.mp ht
    subst t
    exact ⟨_,hp,.stationary hp,by simpa using HasAreaChain.stationary (μ:=μ) (F:=F) hp⟩
  | arc γ h hD => exact split_arc μ F hF h hD ht
  | @reverse p q l h ih =>
    obtain ⟨z,hz,g1,g2⟩:= ih (t:=l-t) tsub_le_self
    have e : l-(l-t)=t := ENNReal.sub_eq_of_eq_add_rev' (h.finite hF) (tsub_add_cancel_of_le ht).symm
    exact ⟨z,hz,e ▸ g2.reverse,g1.reverse⟩
  | @join p q r l m h g ih ih' =>
    by_cases s:t≤l
    · obtain ⟨z,hz,g1,g2⟩:=ih s
      have e := ENNReal.sub_add_eq_add_sub (c:=m) s (ne_top_of_le_ne_top (h.finite hF) s)
      exact ⟨z,hz,g1,e ▸ g2.join g⟩
    · have lt:l≤t := le_of_not_ge s
      have tm:t-l≤m := tsub_le_iff_right.mpr (by simpa [add_comm] using ht)
      obtain ⟨z,hz,g1,g2⟩:=ih' tm
      have e:l+(t-l)=t := add_tsub_cancel_of_le lt
      have e' : m-(t-l)=l+m-t := by
        calc _ = m+l-((t-l)+l) := (ENNReal.add_sub_add_eq_sub_right (h.finite hF)).symm
             _ = _ := by rw [tsub_add_cancel_of_le lt,add_comm m l]
      exact ⟨z,hz,e ▸ h.join g1,e' ▸ g2⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
