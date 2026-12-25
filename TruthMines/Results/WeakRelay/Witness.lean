module

public import TruthMines.Results.WeakRelay.Envelope

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Filter Topology
variable {s u : ℝ}

/-- A correlation of order u can make the destination cut active.
The eigenvalue constraint is consistent with a positive gain on this scale. -/
theorem room {z r : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hz' : (1+s)*z^2 < s) (hgap : r^2 < (1+s)*z) :
    ∀ᶠ u in 𝓝 (0 : ℝ), Outer s (u^4) (Real.log (1+s+u^4+2*(r*u)*u^2)/2) := by
  have hc (v : ℝ) : Continuous (fun u => gapPoly s u (r*u) v) := by
    unfold gapPoly
    fun_prop
  have h1 : gapPoly s 0 (r*0) z < 0 := by simpa [gapPoly] using sub_neg.mpr hz'
  have h2 : 0 < gapPoly s 0 (r*0) 2 := by unfold gapPoly; nlinarith
  have hz2 : z ≤ 2 := by nlinarith [mul_pos hs (sq_pos_of_pos hz)]
  have h3 : Continuous (fun u : ℝ => (1+s-(r*u)^2)*z - (r^2+u^2+2*r*u)) := by fun_prop
  have h4 : Continuous (fun u : ℝ => (r*u)^2) := by fun_prop
  filter_upwards [(hc z).continuousAt.eventually (gt_mem_nhds h1),
    (hc 2).continuousAt.eventually (lt_mem_nhds h2),
    h3.continuousAt.eventually (lt_mem_nhds (show 0 < (1+s-(r*0)^2)*z - (r^2+0^2+2*r*0)
      by simpa using sub_pos.mpr hgap)),
    h4.continuousAt.eventually (gt_mem_nhds (show (r*0)^2 < s by simpa using hs))]
    with u hneg hpos hslack hx
  have cont : Continuous (gapPoly s u (r*u)) := by unfold gapPoly; fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hz2 cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (gapPoly s u (r*u) z) (gapPoly s u (r*u) 2)
      from ⟨le_of_lt hneg, le_of_lt hpos⟩)
  have hy' : 0 < y := hz.trans_le hy.1
  refine ⟨r*u,1+u^2*y,le_of_lt hx,by positivity,?_,?_,?_⟩
  · rw [reduced_eq,he,mul_zero]
  · rw [sqrt_fourth]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log
  · nlinarith [sq_nonneg (u^2+r*u)]
  have hh : r^2+u^2+2*r*u ≤ (1+s-(r*u)^2)*y :=
    (sub_pos.mp hslack).le.trans (mul_le_mul_of_nonneg_left hy.1 (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]

namespace Profile
variable (F : Profile)

theorem slack (hs : 0 < s) (h : F.Admissible s) :
    ∃ r z : ℝ, F.a*F.c < r ∧ 0 < z ∧ (1+s)*z^2 < s ∧ r^2 < (1+s)*z := by
  have ha := h.a_pos
  have hc := h.c_pos
  have hb : F.b ≤ 1 := by nlinarith [h.power,sq_nonneg F.c, mul_nonneg (sq_nonneg F.b) hs.le]
  have hc' : F.c ≤ 1 := by nlinarith [h.power,show 0 ≤ F.b^2*(1+s) from by positivity]
  have ha' : F.a < Real.sqrt (s/2) := by
    apply (Real.lt_sqrt ha.le).mpr
    nlinarith [h.split]
  obtain ⟨r,h1,h2⟩ := exists_between ((mul_le_of_le_one_right ha.le hc').trans_lt ha')
  let z := s / (2*(1+s))
  have hz : 0 < z := by unfold z; positivity
  have he : (1+s)*z = s/2 := by unfold z; field_simp
  have hz' : z < 1 := by nlinarith
  refine ⟨r,z,h1,hz,?_,?_⟩
  · nlinarith only [congrArg (fun x => x*z) he,mul_lt_mul_of_pos_left hz' hs,hs]
  rw [he]
  exact (Real.lt_sqrt (le_of_lt (lt_trans (mul_pos ha hc) h1))).mp h2

theorem consistent (hs : 0 < s) (h : F.Admissible s) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Outer s (u^4) (F.design s u).rate := by
  obtain ⟨r,z,h1,h2,h3,h4⟩ := F.slack hs h
  have hr : 0 < r := (mul_pos h.a_pos h.c_pos).trans h1
  have h5 : F.jointTerm s 0 < 4*(1+s)*r := by
    rw [joint_zero, mul_assoc (4*(1+s))]
    gcongr
  filter_upwards [near_pos,F.eventually_joint hs h,
    (room hs h2 h3 h4).filter_mono nhdsWithin_le_nhds,
    ((F.joint_cont s).continuousAt.eventually (gt_mem_nhds h5)).filter_mono nhdsWithin_le_nhds,
    (F.dominates hs h).filter_mono nhdsWithin_le_nhds] with u hu hf ho hj hd
  obtain ⟨x,L,hx,hL,he,hc,hl⟩ := ho
  have hle : (F.design s u).rate ≤ Real.log (1+s+u^4+2*(r*u)*u^2)/2 := by
    rw [hf.2]
    have hm := hd.1
    have hc' : (1+s)^2 + u^3 * F.jointTerm s u ≤ (1+s+u^4+2*(r*u)*u^2)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt hj) (show 0 ≤ u^3 by positivity),
        sq_nonneg (u^4+2*r*u^3),show 0 ≤ (1+s)*u^4 from by positivity]
    have hl' := Real.log_le_log (by positivity) hc'
    rw [Real.log_pow] at hl'
    push_cast at hl'
    linarith
  exact ⟨x,L,hx,hL,he,hle.trans hc,hle.trans hl⟩

end Profile

end TruthMines.Results.WeakRelay
