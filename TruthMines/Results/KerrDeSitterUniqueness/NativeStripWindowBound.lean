/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripDefectTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare

/-! # Product-strip window bound from a fixed trace

The reverse trace bound is just vertical FTC and the actual product
integral. Passing to the strong local limit gives the uniform bounds
on every unit window needed for the entire-strip argument.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- The reverse unweighted trace estimate. Any single horizontal slice
and the actual transverse derivative control the entire strip mass. -/
theorem reverse_trace_le {u : OrbitPlane→ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell edge : ℝ} (hell : 0<ell) (he : edge∈Icc 0 ell) :
    (∫p in rect a b ell,|u p|)≤
      ell*((∫x in Icc a b,|u (x,edge)|)+(∫p in rect a b ell,|orbD 1 u p|)) := by
  let V (x : ℝ) := ∫y in Icc 0 ell,|orbD 1 u (x,y)|
  let F (x : ℝ) := |u (x,edge)|+V x
  have hV : Continuous V := continuous_parametric_integral_of_continuous
    (f:=fun x y=>|orbD 1 u (x,y)|) (orbD_smooth hu 1).continuous.abs isCompact_Icc
  have hT : Continuous (fun x:ℝ=>|u (x,edge)|) :=
    hu.continuous.abs.comp (continuous_id.prodMk continuous_const)
  have hF : Continuous F := hT.add hV
  have hpt (p : OrbitPlane) (hp : p∈rect a b ell) : |u p|≤F p.1 := by
    have R := line_oscillation
      ((orbD_smooth hu 1).continuous.comp (continuous_const.prodMk continuous_id))
      (fun t=>sliceY_hasDeriv hu p.1 t) hp.2 he
    change |u p-u (p.1,edge)|≤V p.1 at R
    have H := abs_add_le (u p-u (p.1,edge)) (u (p.1,edge))
    rw [sub_add_cancel] at H
    exact H.trans (by unfold F; linarith)
  have H := setIntegral_mono_on (intR hu.continuous.abs a b ell)
    (intR (hF.comp continuous_fst) a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) hpt
  change (∫p in rect a b ell,|u p|)≤∫p in rect a b ell,F p.1 at H
  rw [integral_fst hF hell.le] at H
  have HV : (∫p in rect a b ell,|orbD 1 u p|)=∫x in Icc a b,V x :=
    fubiniR (orbD_smooth hu 1).continuous.abs a b ell
  unfold F at H
  rw [integral_add (intI hT a b) (intI hV a b),←HV] at H
  exact H

/-- For each unit window the strong local limit has an actual L¹ bound
with one uniform bound on the transverse derivative and one common
constant trace. No common convergence rate in the window position
is required. -/
theorem unitWindow_abs_limit_bound_of_constant_trace {ell A : ℝ} (hell : 0<ell)
    (u : ℕ→OrbitPlane→ℝ) (v : OrbitPlane→ℝ) (hu : ∀n,ContDiff ℝ ∞ (u n)) (C : ℝ)
    (hlocal : ∀s:ℝ,IntegrableOn v (rect s (s+1) ell) ∧
      Tendsto (fun n=>∫p in rect s (s+1) ell,|u n p-v p|) atTop (𝓝 0))
    (hgrad : ∀s:ℝ,∀ᶠ n in atTop,(∫p in rect s (s+1) ell,|orbD 1 (u n) p|)≤A)
    (htrace : ∀s:ℝ,Tendsto (fun n=>∫x in Icc s (s+1),|u n (x,0)-C|) atTop (𝓝 0)) :
    ∀s:ℝ,(∫p in rect s (s+1) ell,|v p|)≤ell*(|C|+A) := by
  intro s
  let R := rect s (s+1) ell
  obtain ⟨hv,hL⟩ := hlocal s
  have hi (n : ℕ) : IntegrableOn (u n) R := intR (hu n).continuous s (s+1) ell
  have hI : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hbulk (n : ℕ) : (∫p in R,|v p|)≤(∫p in R,|u n p|)+(∫p in R,|u n p-v p|) := by
    have H := setIntegral_mono_on hv.abs ((hi n).abs.add (((hi n).sub hv).abs)) hI
      (fun p _=>by
        change |v p|≤|u n p|+|u n p-v p|
        have H := abs_add_le (u n p) (v p-u n p)
        rw [abs_sub_comm (v p) (u n p)] at H
        rw [show u n p+(v p-u n p)=v p by ring] at H
        exact H)
    change (∫p in R,|v p|)≤∫p in R,|u n p|+|(u n-v) p| at H
    rw [integral_add (hi n).abs (((hi n).sub hv).abs)] at H
    simpa only [Pi.sub_apply] using H
  have htr (n : ℕ) : (∫x in Icc s (s+1),|u n (x,0)|)≤
      |C|+∫x in Icc s (s+1),|u n (x,0)-C| := by
    have hT : Continuous (fun x:ℝ=>u n (x,0)) :=
      (hu n).continuous.comp (continuous_id.prodMk continuous_const)
    have hiT := intI (f:=fun x:ℝ=>|u n (x,0)-C|) (hT.sub continuous_const).abs s (s+1)
    have hiC := intI (f:=fun _:ℝ=>|C|) continuous_const s (s+1)
    have H := setIntegral_mono_on (intI hT.abs s (s+1)) (hiC.add hiT) measurableSet_Icc
      (fun x _=>by
        have H := abs_add_le C (u n (x,0)-C)
        rw [show C+(u n (x,0)-C)=u n (x,0) by ring] at H
        exact H)
    change (∫x in Icc s (s+1),|u n (x,0)|)≤∫x in Icc s (s+1),|C|+|u n (x,0)-C| at H
    rw [integral_add hiC hiT,constI (by linarith : s≤s+1),show s+1-s=1 by ring,one_mul] at H
    exact H
  have he : (0:ℝ)∈Icc 0 ell := ⟨le_rfl,hell.le⟩
  have Hlim : Tendsto (fun n=>ell*(|C|+A)+ell*(∫x in Icc s (s+1),|u n (x,0)-C|)+
      (∫p in R,|u n p-v p|)) atTop (𝓝 (ell*(|C|+A))) := by
    have H := (tendsto_const_nhds : Tendsto (fun _:ℕ=>ell*(|C|+A)) atTop
      (𝓝 (ell*(|C|+A)))).add ((htrace s).const_mul ell)
    simpa only [mul_zero,add_zero] using H.add hL
  apply le_of_tendsto_of_tendsto tendsto_const_nhds Hlim
  filter_upwards [hgrad s] with n hn
  have hrev := reverse_trace_le (hu n) (a:=s) (b:=s+1) hell he
  have hboth := mul_le_mul_of_nonneg_left (add_le_add (htr n) hn) hell.le
  change (∫p in R,|v p|)≤ell*(|C|+A)+ell*(∫x in Icc s (s+1),|u n (x,0)-C|)+
    (∫p in R,|u n p-v p|)
  change (∫p in R,|u n p|)≤ell*((∫x in Icc s (s+1),|u n (x,0)|)+
    (∫p in R,|orbD 1 (u n) p|)) at hrev
  linarith [hbulk n,hrev,hboth]

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
