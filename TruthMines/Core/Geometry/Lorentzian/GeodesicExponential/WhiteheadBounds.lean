module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative chart estimates for Whitehead convex neighborhoods

A velocity bound is a consequence of confinement, not a hypothesis on
competing geodesic segments. Squared chart radius is convex along solutions
of the geodesic equation in a ball with bounded connection symbol.
-/

@[expose] public section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.WhiteheadBounds

variable {E : Type*} [NormedAddCommGroup E]

section Normed
variable [NormedSpace ℝ E]

/-- A curve whose acceleration is bounded quadratically by its speed cannot
remain in a sufficiently small ball for one unit of affine time with large
initial velocity. The proof uses a scaled-time first exit and the mean-value
estimate for the actual velocity and displacement. -/
theorem initialSpeed_lt_of_confined {x v acc : ℝ → E} {p : E} {K r a σ : ℝ}
    (hK : 0 ≤ K) (ha : 0 < a) (hσ : 0 < σ) (hσa : σ ≤ a)
    (hsmall : K * σ ≤ 1/16) (hr : 8*r < σ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (acc t) t)
    (hacc : ∀ t ∈ Icc (0:ℝ) 1, ‖acc t‖ ≤ K * ‖v t‖^2)
    (confined : ∀ t ∈ Icc (0:ℝ) 1, ‖x t-p‖ < r) :
    ‖v 0‖ < a := by
  by_contra! bad
  let w := ‖v 0‖
  have hw : 0 < w := ha.trans_le bad
  let d := σ/w
  have hd : 0 < d := div_pos hσ hw
  have hd1 : d ≤ 1 := (div_le_one₀ hw).2 (hσa.trans bad)
  have hdw : d*w = σ := div_mul_cancel₀ _ hw.ne'
  have sub : Icc (0:ℝ) d ⊆ Icc 0 1 := Icc_subset_Icc_right hd1
  let f (t : ℝ) := ‖v t-v 0‖
  have f0 : f 0 = 0 := by simp [f]
  have vc : ContinuousOn v (Icc 0 d) := fun t ht => (hv t (sub ht)).continuousAt.continuousWithinAt
  have fc : ContinuousOn f (Icc 0 d) := (vc.sub continuousOn_const).norm
  have crossing (t : ℝ) (ht : t ∈ Icc 0 d) (hft : w/2 ≤ f t) :
      ∃ s ∈ Icc 0 t, f s = w/2 := by
    exact intermediate_value_Icc ht.1 (fc.mono (Icc_subset_Icc_right ht.2))
      ⟨by rw [f0]; positivity,hft⟩
  have close : ∀ t ∈ Icc 0 d, f t ≤ w/2 := by
    intro t ht
    by_contra! h
    obtain ⟨s,hs,fs⟩ := crossing t ht h.le
    let C : Set ℝ := Icc 0 d ∩ f ⁻¹' {w/2}
    have Cne : C.Nonempty := ⟨s,⟨hs.1,hs.2.trans ht.2⟩,fs⟩
    have Cclosed : IsClosed C := by
      apply (isClosed_Icc.inter_preimage_val_iff).mp
      exact isClosed_singleton.preimage fc.domRestrict
    have Ccomp : IsCompact C := isCompact_Icc.of_isClosed_subset Cclosed inter_subset_left
    obtain ⟨m,hm⟩ := Ccomp.exists_isLeast Cne
    have hmI : m ∈ Icc 0 d := hm.1.1
    have hfm : f m = w/2 := hm.1.2
    have prev (u : ℝ) (hu : u ∈ Ico 0 m) : f u < w/2 := by
      by_contra! hfu
      obtain ⟨z,hz,fz⟩ := crossing u ⟨hu.1,hu.2.le.trans hmI.2⟩ hfu
      have zC : z ∈ C := ⟨⟨hz.1,hz.2.trans (hu.2.le.trans hmI.2)⟩,fz⟩
      exact (not_lt_of_ge (hm.2 zC)) (hz.2.trans_lt hu.2)
    have hvel (u : ℝ) (hu : u ∈ Ico 0 m) : ‖v u‖ ≤ 2*w := by
      calc
        ‖v u‖ = ‖(v u-v 0)+v 0‖ := by rw [sub_add_cancel]
        _ ≤ f u + w := norm_add_le _ _
        _ ≤ 2*w := by linarith [prev u hu]
    have bound (u : ℝ) (hu : u ∈ Ico 0 m) : ‖acc u‖ ≤ 4*K*w^2 := by
      calc
        _ ≤ K * ‖v u‖^2 := hacc u (sub ⟨hu.1,hu.2.le.trans hmI.2⟩)
        _ ≤ K * (2*w)^2 := by gcongr; exact hvel u hu
        _ = _ := by ring
    have mean := norm_image_sub_le_of_norm_deriv_le_segment'
      (a:=0) (b:=m) (fun u hu => (hv u (sub ⟨hu.1,hu.2.trans hmI.2⟩)).hasDerivWithinAt)
      bound m ⟨hmI.1,le_rfl⟩
    change f m ≤ 4*K*w^2*(m-0) at mean
    rw [hfm,sub_zero] at mean
    have prod : 4*K*w^2*m ≤ 4*K*w^2*d := by gcongr; exact hmI.2
    have rewrite : 4*K*w^2*d = 4*(K*σ)*w := by
      calc
        _ = 4*K*w*(d*w) := by ring
        _ = _ := by rw [hdw]; ring
    rw [rewrite] at prod
    have less : 4*(K*σ)*w ≤ w/4 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hw.le]
    linarith
  let z (t : ℝ) := x t - t • v 0
  have dz (t : ℝ) (ht : t ∈ Icc 0 d) : HasDerivAt z (v t-v 0) t := by
    change HasDerivAt (x - fun s : ℝ => s • v 0) (v t-v 0) t
    simpa using (hx t (sub ht)).sub ((hasDerivAt_id t).smul_const (v 0))
  have err := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=d)
    (fun t ht => (dz t ht).hasDerivWithinAt)
    (fun t ht => close t ⟨ht.1,ht.2.le⟩) d ⟨hd.le,le_rfl⟩
  rw [sub_zero] at err
  have disp : ‖x d-x 0‖ ≤ 2*r := by
    calc
      _ = ‖(x d-p)+(p-x 0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x d-p‖ + ‖p-x 0‖ := norm_add_le _ _
      _ ≤ 2*r := by
        rw [norm_sub_rev p (x 0)]
        linarith [confined d (sub ⟨hd.le,le_rfl⟩),confined 0 ⟨le_rfl,zero_le_one⟩]
  have vel : ‖d • v 0‖ = σ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]; exact hdw
  have eq : d • v 0 = (x d-x 0)-(z d-z 0) := by simp [z]
  rw [eq] at vel
  have hnorm := norm_sub_le (x d-x 0) (z d-z 0)
  rw [vel] at hnorm
  have ed : w/2*d = σ/2 := by rw [←hdw]; ring
  rw [ed] at err
  linarith

end Normed

section Inner
variable [InnerProductSpace ℝ E]

/-- If a curve stays in a chart ball where acceleration is quadratically
bounded, the squared chart radius is convex provided the radius times
the connection bound is at most one. Smaller endpoint radii therefore
confine the entire segment to the smaller ball. -/
theorem chart_segment_confined {x v acc : ℝ → E} {p : E} {K R r : ℝ}
    (hR : 0 ≤ R) (hKR : K*R ≤ 1) (hr : 0 < r)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (acc t) t)
    (hacc : ∀ t ∈ Icc (0:ℝ) 1, ‖acc t‖ ≤ K * ‖v t‖^2)
    (hball : ∀ t ∈ Icc (0:ℝ) 1, ‖x t-p‖ ≤ R)
    (start : ‖x 0-p‖ < r) (finish : ‖x 1-p‖ < r) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖x t-p‖ < r := by
  let q (t : ℝ) := ‖x t-p‖^2
  let q' (t : ℝ) := 2*⟪x t-p,v t⟫_ℝ
  let q'' (t : ℝ) := 2*(⟪x t-p,acc t⟫_ℝ + ‖v t‖^2)
  have d1 (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt q (q' t) t := by
    have a := ((hx t ht).sub_const p).inner ℝ ((hx t ht).sub_const p)
    simpa [q,q',real_inner_self_eq_norm_sq,real_inner_comm,two_mul] using a
  have d2 (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt q' (q'' t) t := by
    have a := ((hx t ht).sub_const p).inner ℝ (hv t ht)
    simpa [q',q'',real_inner_self_eq_norm_sq] using a.const_mul 2
  have ne (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ q'' t := by
    have hinner : -‖x t-p‖ * ‖acc t‖ ≤ ⟪x t-p,acc t⟫_ℝ := by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm (x t-p) (acc t))
      simpa [neg_mul] using h
    have hb : ‖x t-p‖ * ‖acc t‖ ≤ R * (K * ‖v t‖^2) := by gcongr; exact hball t ht; exact hacc t ht
    have b : R * (K * ‖v t‖^2) ≤ ‖v t‖^2 := by
      rw [←mul_assoc,mul_comm R K]
      exact mul_le_of_le_one_left (sq_nonneg _) hKR
    dsimp [q'']
    linarith
  have d2' (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt (deriv q) (q'' t) t := by
    have ev : deriv q =ᶠ[𝓝 t] q' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (d1 u (Ioo_subset_Icc_self hu)).deriv
    exact (d2 t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq ev
  have conv : ConvexOn ℝ (Icc 0 1) q := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    · exact fun t ht => (d1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (d1 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (d2' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0 ≤ deriv (deriv q) t
      rw [(d2' t ht).deriv]
      exact ne t (Ioo_subset_Icc_self ht)
  intro t ht
  have hb := conv.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at hb
  have hstart : q 0 < r^2 := by dsimp [q]; nlinarith [norm_nonneg (x 0-p)]
  have hfinish : q 1 < r^2 := by dsimp [q]; nlinarith [norm_nonneg (x 1-p)]
  have hq : q t < r^2 := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [←h]; exact hstart
    rcases eq_or_lt_of_le ht.2 with h'|h'
    · rw [h']; exact hfinish
    have h₁ := mul_lt_mul_of_pos_left hstart (sub_pos.mpr h')
    have h₂ := mul_lt_mul_of_pos_left hfinish h
    nlinarith
  dsimp [q] at hq
  nlinarith [norm_nonneg (x t-p)]

end Inner
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.WhiteheadBounds
