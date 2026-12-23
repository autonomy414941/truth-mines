module


public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Piecewise
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology Interval

namespace OSWPositiveFrequencyUniqueness
set_option maxHeartbeats 480000

private def upper : Set ℂ := {z | 0<z.im}
private def closedUpper : Set ℂ := {z | 0≤z.im}
private def strip (a b : ℝ) : Set ℂ := {z | z.re∈Ioo a b}

private def zeroBelow (F : ℂ→ℂ) (z : ℂ) := if 0≤z.im then F z else 0

private theorem upOpen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

private theorem upClosed : IsClosed closedUpper := isClosed_le continuous_const Complex.continuous_im

private theorem edge_frontier {z : ℂ} (hz : z∈frontier closedUpper) : z.im=0 := by
  have h0 : 0≤z.im := by
    have hh := hz.1
    rwa [upClosed.closure_eq] at hh
  by_contra h
  have h1 : z∈upper := lt_of_le_of_ne h0 (Ne.symm h)
  have he : upper⊆closedUpper := by
    intro x h
    change 0<x.im at h
    change 0≤x.im
    exact h.le
  exact hz.2 (interior_maximal he upOpen h1)

private theorem ofReal_re_of_im_zero {z : ℂ} (hz : z.im=0) : ((z.re:ℝ):ℂ)=z := by
  apply Complex.ext <;> simp [hz]

private theorem zeroBelow_continuous_on_strip {F : ℂ→ℂ} {a b : ℝ}
    (hF : ContinuousOn F closedUpper) (h0 : ∀ x∈Ioo a b,F (x:ℂ)=0) :
    ContinuousOn (zeroBelow F) (strip a b) := by
  unfold zeroBelow
  apply ContinuousOn.if
  · intro z hz
    have h := edge_frontier hz.2
    simpa only [ofReal_re_of_im_zero h] using h0 z.re hz.1
  · exact hF.mono (fun z hz => by
      have hh : z∈closure closedUpper := hz.2
      rwa [upClosed.closure_eq] at hh)
  · exact continuousOn_const

private def boundaryIntegral (F : ℂ→ℂ) (z w : ℂ) :=
  wedgeIntegral z w F+wedgeIntegral w z F

private theorem boundary_swap (F : ℂ→ℂ) (z w : ℂ) :
    boundaryIntegral F z w=boundaryIntegral F w z := add_comm _ _

private theorem boundary_zero_above {F : ℂ→ℂ} {a b : ℝ}
    (hGC : ContinuousOn (zeroBelow F) (strip a b))
    (hF : DifferentiableOn ℂ F upper) (z w : ℂ)
    (hz : 0≤z.im) (hw : 0≤w.im) (hR : Rectangle z w ⊆ strip a b) :
    boundaryIntegral (zeroBelow F) z w=0 := by
  rw [boundaryIntegral,wedgeIntegral_add_wedgeIntegral_eq]
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn _ _ _ (hGC.mono hR)
  intro x hx
  have h0 : 0<x.im := (le_min hz hw).trans_lt hx.2.1
  have hX : x∈upper := h0
  have hDiff := (hF x hX).differentiableAt (upOpen.mem_nhds hX)
  have he : zeroBelow F=ᶠ[𝓝 x] F := by
    filter_upwards [upOpen.mem_nhds hX] with q hq
    simp [zeroBelow,le_of_lt (show 0<q.im from hq)]
  exact (hDiff.congr_of_eventuallyEq he).differentiableWithinAt

private theorem boundary_zero_below {F : ℂ→ℂ} {a b : ℝ}
    (hGC : ContinuousOn (zeroBelow F) (strip a b)) (z w : ℂ)
    (hz : z.im≤0) (hw : w.im≤0) (hR : Rectangle z w ⊆ strip a b) :
    boundaryIntegral (zeroBelow F) z w=0 := by
  rw [boundaryIntegral,wedgeIntegral_add_wedgeIntegral_eq]
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn _ _ _ (hGC.mono hR)
  intro x hx
  have h0 : x.im<0 := hx.2.2.trans_le (max_le hz hw)
  have he : zeroBelow F=ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h0] with q hq
    simp [zeroBelow,not_le.mpr (show q.im<0 from hq)]
  exact (differentiableAt_const (c:=(0:ℂ)).congr_of_eventuallyEq he).differentiableWithinAt

private theorem vertical_edge_integrable {G : ℂ→ℂ} {a b : ℝ} (hGC : ContinuousOn G (strip a b))
    {z w : ℂ} (hR : Rectangle z w ⊆ strip a b)
    (x : ℝ) (hx : x∈uIcc z.re w.re) :
    ContinuousOn (fun y : ℝ => G ((x:ℂ)+y*I)) (uIcc z.im w.im) := by
  apply hGC.comp (by fun_prop)
  intro y hy
  apply hR
  simpa only [Rectangle,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,add_zero,sub_zero,zero_add] using And.intro hx hy

private theorem boundary_split_at_edge {G : ℂ→ℂ} {a b : ℝ} (hGC : ContinuousOn G (strip a b))
    {z w : ℂ} (hR : Rectangle z w ⊆ strip a b) (hz : z.im≤0) (hw : 0≤w.im) :
    boundaryIntegral G z w =
      boundaryIntegral G z ((w.re:ℝ):ℂ) + boundaryIntegral G ((z.re:ℝ):ℂ) w := by
  have e (x : ℝ) (hx : x∈uIcc z.re w.re) :
      (∫ y in z.im..w.im,G ((x:ℂ)+y*I)) =
        (∫ y in z.im..0,G ((x:ℂ)+y*I)) + (∫ y in (0:ℝ)..w.im,G ((x:ℂ)+y*I)) := by
    have hc := vertical_edge_integrable hGC hR x hx
    have hzw : z.im≤w.im := hz.trans hw
    have hL : uIcc z.im 0⊆uIcc z.im w.im := by
      rw [uIcc_of_le hz,uIcc_of_le hzw]
      exact Icc_subset_Icc le_rfl hw
    have hU : uIcc 0 w.im⊆uIcc z.im w.im := by
      rw [uIcc_of_le hw,uIcc_of_le hzw]
      exact Icc_subset_Icc hz le_rfl
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.mono hL).intervalIntegrable (hc.mono hU).intervalIntegrable).symm
  simp only [boundaryIntegral,wedgeIntegral_add_wedgeIntegral_eq,ofReal_re,ofReal_im]
  rw [e z.re left_mem_uIcc,e w.re right_mem_uIcc]
  simp only [smul_add]
  abel

private theorem zeroBelow_holomorphic_on_strip {F : ℂ→ℂ} {a b : ℝ}
    (hGC : ContinuousOn (zeroBelow F) (strip a b)) (hF : DifferentiableOn ℂ F upper) :
    DifferentiableOn ℂ (zeroBelow F) (strip a b) := by
  have hU : IsOpen (strip a b) := isOpen_Ioo.preimage Complex.continuous_re
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1
  refine ⟨?_,hGC⟩
  have hOrdered (z w : ℂ) (hR : Rectangle z w ⊆ strip a b) (hzw : z.im≤w.im) :
      boundaryIntegral (zeroBelow F) z w=0 := by
    rcases le_or_gt 0 z.im with hz|hz
    · exact boundary_zero_above hGC hF z w hz (hz.trans hzw) hR
    rcases le_or_gt w.im 0 with hw|hw
    · exact boundary_zero_below hGC z w hz.le hw hR
    have hR_L : Rectangle z ((w.re:ℝ):ℂ)⊆Rectangle z w := by
      intro x hx
      change x.re∈uIcc z.re w.re ∧ x.im∈uIcc z.im w.im
      change x.re∈uIcc z.re w.re ∧ x.im∈uIcc z.im 0 at hx
      rw [uIcc_of_le hz.le] at hx
      rw [uIcc_of_le hzw]
      exact ⟨hx.1,hx.2.1,hx.2.2.trans hw.le⟩
    have hR_U : Rectangle ((z.re:ℝ):ℂ) w⊆Rectangle z w := by
      intro x hx
      change x.re∈uIcc z.re w.re ∧ x.im∈uIcc z.im w.im
      change x.re∈uIcc z.re w.re ∧ x.im∈uIcc 0 w.im at hx
      rw [uIcc_of_le hw.le] at hx
      rw [uIcc_of_le hzw]
      exact ⟨hx.1,hz.le.trans hx.2.1,hx.2.2⟩
    rw [boundary_split_at_edge hGC hR hz.le hw.le,
      boundary_zero_below hGC z _ hz.le (by simp) (hR_L.trans hR),
      boundary_zero_above hGC hF _ w (by simp) hw.le (hR_U.trans hR),add_zero]
  intro z w hR
  rw [←add_eq_zero_iff_eq_neg]
  change boundaryIntegral _ z w=0
  rcases le_total z.im w.im with hzw|hwz
  · exact hOrdered z w hR hzw
  · rw [boundary_swap]
    have e : Rectangle w z=Rectangle z w := by
      unfold Rectangle
      rw [uIcc_comm w.re z.re,uIcc_comm w.im z.im]
    exact hOrdered w z (e ▸ hR) hwz

/-- Boundary uniqueness for the one-variable positive-frequency
matrix elements needed to propagate adjacent locality past arbitrary
spectators. The statement assumes ordinary continuous boundary
values, not a distributional reflection principle. -/
theorem continuous_upper_boundary_zero_on_interval {F : ℂ→ℂ} {a b : ℝ} (hab : a<b)
    (hF : ContinuousOn F {z | 0≤z.im}) (hH : DifferentiableOn ℂ F {z | 0<z.im})
    (h0 : ∀ x∈Ioo a b,F (x:ℂ)=0) : ∀ x : ℝ,F (x:ℂ)=0 := by
  let c := (a+b)/2
  have hc : c∈Ioo a b := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  have hStrip : IsOpen (strip a b) := isOpen_Ioo.preimage Complex.continuous_re
  have hConn : IsPreconnected (strip a b) :=
    ((convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hAnal := (zeroBelow_holomorphic_on_strip (zeroBelow_continuous_on_strip hF h0) hH).analyticOnNhd hStrip
  let p : ℂ := (c:ℂ)-I
  have hp : p∈strip a b := by simpa [p,strip,Complex.sub_re] using hc
  have hpI : p.im<0 := by simp [p,Complex.sub_im]
  have hpE : zeroBelow F =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hpI] with q hq
    simp [zeroBelow,not_le.mpr (show q.im<0 from hq)]
  have hAll := hAnal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConn hp hpE
  let q : ℂ := (c:ℂ)+I
  have hq : q∈strip a b ∩ upper := by
    refine ⟨?_,?_⟩
    · simpa [q,strip,Complex.add_re] using hc
    · simp [q,upper,Complex.add_im]
  have hqE : F =ᶠ[𝓝 q] 0 := by
    filter_upwards [(hStrip.inter upOpen).mem_nhds hq] with z hz
    have h := hAll hz.1
    simpa [zeroBelow,le_of_lt (show 0<z.im from hz.2)] using h
  have hUp : IsPreconnected upper :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hZero := (hH.analyticOnNhd upOpen).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUp hq.2 hqE
  intro x
  let A (s : ℝ) : ℂ := (x:ℂ)+s*I
  have hA : Continuous A := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hA0 : A 0=(x:ℂ) := by simp [A]
  have hT : Tendsto A (𝓝[>] (0:ℝ)) (𝓝[closedUpper] (x:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · exact hA0 ▸ (hA.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with s hs
      simpa [A,closedUpper,Complex.add_im,Complex.mul_im] using (le_of_lt hs)
  have hx : (x:ℂ)∈closedUpper := by simp [closedUpper]
  have hF0 := (hF (x:ℂ) hx).tendsto.comp hT
  have hC : (fun s : ℝ => F (A s)) =ᶠ[𝓝[>] (0:ℝ)] fun _=>0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with s hs
    exact hZero (by simpa [A,upper,Complex.add_im,Complex.mul_im] using hs)
  exact tendsto_nhds_unique hF0 (tendsto_const_nhds.congr' hC.symm)

end OSWPositiveFrequencyUniqueness
