module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildMetric
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Global hyperbolicity and the logarithmic Cauchy section

Both Cartesian time and the horizon-crossing time t - log(r)/2 increase on
all future causal curves. The latter controls Cartesian speed and, jointly
with Cartesian time, prevents a point of a bounded causal tail from
approaching the removed singularity. Compactness is proved in the actual
open manifold, with no causal-order replacement.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)

local notation "axis" => TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM

theorem radius_continuous : Continuous radius :=
  Real.continuous_sqrt.comp radiusSq_smooth.continuous

theorem radius_hasFDerivAt {x : V₄} (hx : x ∈ domain) :
    HasFDerivAt radius (radialCovector x) x := by
  have hR : HasFDerivAt radiusSq (∑ i : Fin 3, (2*x i.succ) • axis i.succ) x := by
    unfold radiusSq
    have h := HasFDerivAt.sum (x := x) (u := Finset.univ)
      (A := fun i : Fin 3 => fun y : V₄ => (axis i.succ y)^2)
      (A' := fun i : Fin 3 => (2*x i.succ) • axis i.succ)
      (fun i _ => by
        have h := ((axis i.succ).hasFDerivAt (x := x)).pow 2
        simpa [TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM, pow_succ, mul_comm] using h)
    have he : (∑ i : Fin 3, fun y : V₄ => (axis i.succ y)^2) =
        (fun y : V₄ => ∑ i : Fin 3, (y i.succ)^2) := by
      funext y
      simp [Finset.sum_apply,TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM]
    rw [he] at h
    exact h
  have h := hR.sqrt (show radiusSq x ≠ 0 from ne_of_gt hx)
  apply h.congr_fderiv
  ext v
  simp only [radialCovector_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (1/(2*radius x)) * ((2*x i.succ) * v i.succ) =
    radialDir x i * v i.succ
  unfold radialDir
  field_simp [(radius_pos hx).ne']

/-- A global time function whose zero level crosses the future horizon. -/
def sectionTime (x : V₄) : ℝ := x 0 - Real.log (radius x)/2

theorem sectionTime_hasFDerivAt {x : V₄} (hx : x ∈ domain) :
    HasFDerivAt sectionTime (axis 0 - (1/(2*radius x)) • radialCovector x) x := by
  have hf := (axis 0).hasFDerivAt.sub
    ((radius_hasFDerivAt hx).log (radius_pos hx).ne' |>.const_smul (1/2:ℝ))
  have hfun : (⇑(axis 0) - (1/2:ℝ) • fun y => Real.log (radius y)) = sectionTime := by
    funext y
    change y 0 - (1/2)*Real.log (radius y) = y 0 - Real.log (radius y)/2
    ring
  rw [hfun] at hf
  apply hf.congr_fderiv
  ext v
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  field_simp [(radius_pos hx).ne']

theorem sectionTime_continuousOn : ContinuousOn sectionTime domain := fun x hx =>
  (sectionTime_hasFDerivAt hx).continuousAt.continuousWithinAt

theorem radius_from_times {x : V₄} (hx : x ∈ domain) :
    radius x = Real.exp (2*(x 0-sectionTime x)) := by
  unfold sectionTime
  rw [show 2 * (x 0 - (x 0 - Real.log (radius x) / 2)) = Real.log (radius x) by ring,
    Real.exp_log (radius_pos hx)]

private theorem sectionTime_speed {x v : V₄} (hx : x ∈ domain)
    (ht : 0 ≤ v 0) (hc : metricForm x v v ≤ 0) :
    v 0 / 2 ≤ (axis 0 - (1/(2*radius x)) • radialCovector x) v := by
  have hr := radius_pos hx
  have hrad := future_radial_bound hx ht hc
  have hs : radialCovector x v ≤ radius x * v 0 := by
    have h := mul_nonneg (show 0 ≤ (radius x)^2+1 by positivity) ht
    have hs' : (radius x+1) * (radius x*v 0-radialCovector x v) ≥ 0 := by
      nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs' (by linarith))
  change v 0 / 2 ≤ v 0 - (1/(2*radius x)) * radialCovector x v
  have h := (div_le_iff₀ (show 0 < 2*radius x by positivity)).2
    (show radialCovector x v ≤ (v 0/2)*(2*radius x) by linarith)
  rw [div_eq_inv_mul] at h
  rw [one_div]
  linarith

private theorem coord_speed {x v : V₄} (hx : x ∈ domain)
    (ht : 0 ≤ v 0) (hc : metricForm x v v ≤ 0) (i : Fin 4) :
    |v i| ≤ v 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [abs_of_nonneg ht] using le_rfl (a := v 0)
  · apply abs_le_of_sq_le_sq _ ht
    exact (Finset.single_le_sum (f := fun j : Fin 3 => (v j.succ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (causal_cartesian_bound hx hc)

private theorem deriv_le_piece {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (d : ℝ → ℝ) (hd : ∀ s ∈ Icc a b, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Icc a b, 0 ≤ d s) : f a ≤ f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    exact hn s (interior_subset hs)
  · exact ⟨le_rfl,hab.le⟩
  · exact ⟨hab.le,le_rfl⟩
  · exact hab.le

private theorem deriv_lt_piece {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (d : ℝ → ℝ) (hd : ∀ s ∈ Icc a b, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Icc a b, 0 < d s) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    exact hn s (interior_subset hs)
  · exact ⟨le_rfl,hab.le⟩
  · exact ⟨hab.le,le_rfl⟩
  · exact hab

private theorem piece_times {p q : domain} (c : SmoothCurvePiece I₄ p q)
    (hc : c.IsFutureCausal orientation) :
    p.1 0 < q.1 0 ∧
    (q.1 0-p.1 0)/2 ≤ sectionTime q.1-sectionTime p.1 ∧
    (∀ i : Fin 4, |q.1 i-p.1 i| ≤ q.1 0-p.1 0) := by
  let u : ℝ → V₄ := fun s => (c.curve s).1
  let w : ℝ → V₄ := deriv u
  have hd (s) (hs : s ∈ Icc c.start c.finish) : HasDerivAt u (w s) s := by
    have h := (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth
      domain (c.curve s)).comp s (c.smooth s hs)
    exact ((contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt
  have hv (s) (hs : s ∈ Icc c.start c.finish) :
      metricForm (u s) (w s) (w s) ≤ 0 ∧ 0 < w s 0 := by
    have h := (futureCausal_nonzero_iff (c.curve s)
      (curveVelocity (I := I₄) c.curve s)).1 (hc s hs)
    rw [TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_curveVelocity_eq_deriv
      domain (c.smooth s hs)] at h
    exact h
  have hcoord (i : Fin 4) (s) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt (fun t => u t i) (w s i) s :=
    (axis i).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  have hsec (s) (hs : s ∈ Icc c.start c.finish) :
      HasDerivAt (fun t => sectionTime (u t))
        ((axis 0 - (1/(2*radius (u s))) • radialCovector (u s)) (w s)) s :=
    (sectionTime_hasFDerivAt (x := u s) (c.curve s).2).comp_hasDerivAt s (hd s hs)
  have ht := deriv_lt_piece c.ordered (fun s => w s 0) (hcoord 0)
    (fun s hs => (hv s hs).2)
  have hm := deriv_le_piece c.ordered _
    (fun s hs => (hsec s hs).sub ((hcoord 0 s hs).div_const 2))
    (fun s hs => sub_nonneg.mpr
      (sectionTime_speed (c.curve s).2 (hv s hs).2.le (hv s hs).1))
  have hb (i : Fin 4) : |u c.finish i-u c.start i| ≤ u c.finish 0-u c.start 0 := by
    have hplus := deriv_le_piece c.ordered _
      (fun s hs => (hcoord 0 s hs).add (hcoord i s hs))
      (fun s hs => by
        have h := abs_le.mp (coord_speed (c.curve s).2 (hv s hs).2.le (hv s hs).1 i)
        linarith)
    have hminus := deriv_le_piece c.ordered _
      (fun s hs => (hcoord 0 s hs).sub (hcoord i s hs))
      (fun s hs => by
        have h := abs_le.mp (coord_speed (c.curve s).2 (hv s hs).2.le (hv s hs).1 i)
        linarith)
    simp only [Pi.add_apply] at hplus
    simp only [Pi.sub_apply] at hminus
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hu1 : u c.start = p.1 := congrArg Subtype.val c.start_eq
  have hu2 : u c.finish = q.1 := congrArg Subtype.val c.finish_eq
  simp only [Pi.sub_apply] at hm
  rw [hu1,hu2] at ht hm hb
  exact ⟨ht,by linarith,hb⟩

/-- Uniform coordinate control on every native finite causal concatenation. -/
theorem causal_times {p q : domain} (h : orientation.Causal p q) :
    p.1 0 ≤ q.1 0 ∧
    (q.1 0-p.1 0)/2 ≤ sectionTime q.1-sectionTime p.1 ∧
    (∀ i : Fin 4, |q.1 i-p.1 i| ≤ q.1 0-p.1 0) := by
  induction h with
  | refl => simp
  | @tail r q _ hstep ih =>
    obtain ⟨c,hc⟩ := hstep
    obtain ⟨ht,hT,hc⟩ := piece_times c hc
    refine ⟨ih.1.trans ht.le,by linarith [ih.2.1],fun i => ?_⟩
    calc
      |q.1 i-p.1 i| = |(q.1 i-r.1 i)+(r.1 i-p.1 i)| := by congr 1; ring
      _ ≤ |q.1 i-r.1 i|+|r.1 i-p.1 i| := abs_add_le _ _
      _ ≤ q.1 0-p.1 0 := by linarith [hc i,ih.2.2 i]

theorem causal_norm {p q : domain} (h : orientation.Causal p q) :
    ‖q.1-p.1‖ ≤ 2*(q.1 0-p.1 0) := by
  have ht := (causal_times h).1
  have hsq (i : Fin 4) : (q.1 i-p.1 i)^2 ≤ (q.1 0-p.1 0)^2 := by
    have h := abs_le.mp ((causal_times h).2.2 i)
    nlinarith
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  refine ⟨by linarith,?_⟩
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsq i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow, show (2:ℝ)^2 = 4 by norm_num] using hs

theorem sectionTime_mono {p q : domain} (h : orientation.Causal p q) :
    sectionTime p.1 ≤ sectionTime q.1 := by
  linarith [(causal_times h).1,(causal_times h).2.1]

theorem sectionTime_strict {p q : domain} (h : orientation.Chronological p q) :
    sectionTime p.1 < sectionTime q.1 := by
  induction h with
  | single h =>
    obtain ⟨c,hc⟩ := h
    have hs := piece_times c hc.isFutureCausal
    linarith [hs.1,hs.2.1]
  | tail _ _ ih =>
    obtain ⟨c,hc⟩ := ‹orientation.TimelikePiece _ _›
    have hs := piece_times c hc.isFutureCausal
    linarith [hs.1,hs.2.1]

private theorem compact_enclosure (center : V₄) (B lo hi : ℝ) :
    ∃ K : Set domain, IsCompact K ∧
      ∀ x : domain, ‖x.1-center‖ ≤ B → lo ≤ x.1 0 →
        sectionTime x.1 ≤ hi → x ∈ K := by
  let e : ℝ := Real.exp (2*(lo-hi))
  let K₀ : Set V₄ := Metric.closedBall center B ∩ {x | e ≤ radius x}
  have o : IsCompact K₀ :=
    (isCompact_closedBall center B).of_isClosed_subset
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const radius_continuous)) inter_subset_left
  have sub : K₀ ⊆ domain := by
    intro x hx
    have he := Real.exp_pos (2*(lo-hi))
    have hr : 0 < radius x := he.trans_le hx.2
    change 0 < radiusSq x
    rw [← radius_sq]
    positivity
  let K : Set domain := Subtype.val ⁻¹' K₀
  have him : Subtype.val '' K = K₀ := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hx; exact ⟨⟨x,sub hx⟩,hx,rfl⟩
  refine ⟨K,Topology.IsInducing.subtypeVal.isCompact_iff.mpr (him.symm ▸ o),?_⟩
  intro x hB hlo hhi
  change x.1 ∈ K₀
  refine ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hB,?_⟩
  change e ≤ radius x.1
  rw [radius_from_times x.2]
  apply Real.exp_le_exp.mpr
  dsimp [e]; linarith

theorem globallyHyperbolic : IsGloballyHyperbolic orientation := by
  refine ⟨stronglyCausal,?_⟩
  have hpre (p q : domain) : ∃ K : Set domain, IsCompact K ∧
      orientation.causalDiamond p q ⊆ K := by
    obtain ⟨K,hK,hmem⟩ := compact_enclosure p.1 (2*(q.1 0-p.1 0)) (p.1 0) (sectionTime q.1)
    refine ⟨K,hK,?_⟩
    intro x hx
    apply hmem x
    · exact (causal_norm hx.1).trans (by linarith [(causal_times hx.2).1])
    · exact (causal_times hx.1).1
    · exact sectionTime_mono hx.2
  have hclosed : IsClosed {pq : domain × domain | orientation.Causal pq.1 pq.2} :=
    TruthMines.Results.StationaryKillingPrehorizonExclusion.isClosed_coreCausal_of_precompact
      domain.isOpen metricMatrix_smooth metricMatrix_signature
      (axis 0).contDiff.contDiffOn (fun _ hx => time_temporal hx) hpre
  intro p q
  obtain ⟨K,hK,hsub⟩ := hpre p q
  exact hK.of_isClosed_subset
    ((hclosed.preimage (continuous_const.prodMk continuous_id)).inter
      (hclosed.preimage (continuous_id.prodMk continuous_const))) hsub

/-- The native logarithmic time zero level. -/
def cauchySection : Set domain := {p | sectionTime p.1 = 0}

theorem cauchySection_achronal : CauchySplitting.Achronal orientation cauchySection := by
  intro p hp q hq h
  have hlt := sectionTime_strict h
  exact (not_lt_of_ge (by rw [show sectionTime p.1=0 from hp, show sectionTime q.1=0 from hq])) hlt

private theorem timed_curve_chronological {J : Set ℝ} (oJ : IsOpen J) (ord : J.OrdConnected)
    {γ : ℝ → domain} (hf : orientation.IsFutureTimelikeCurveOn J γ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) :
    orientation.Chronological (γ s) (γ t) := by
  have sm : ∀ r ∈ Icc s t, ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ γ r := fun r hr =>
    hf.1.contMDiffAt (oJ.mem_nhds (ord.out hs ht hr))
  let c : SmoothCurvePiece I₄ (γ s) (γ t) :=
    ⟨s,t,hst,γ,rfl,rfl,sm⟩
  exact Relation.TransGen.single ⟨c, hf.mono (ord.out hs ht)⟩

theorem cauchySection_isCauchy : orientation.IsCauchyOn cauchySection univ := by
  refine ⟨subset_univ _,?_⟩
  intro J ne oj ord γ future _ free
  letI : Nonempty J := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  let g : J → domain := fun t => γ t.1
  have mono {a b : J} (hab : a ≤ b) : orientation.Causal (g a) (g b) := by
    rcases hab.eq_or_lt with h|h
    · subst b; exact Relation.ReflTransGen.refl
    exact (timed_curve_chronological oj ord future a.2 b.2 h).causal
  have strict : StrictMono (fun t : J => sectionTime (g t).1) := fun s t h =>
    sectionTime_strict (timed_curve_chronological oj ord future s.2 t.2 h)
  let s : J := Classical.choice inferInstance
  have high : ∀ B : ℝ, ∃ t : J, B < sectionTime (g t).1 := by
    intro B
    by_contra! hB
    let A : ℝ := sectionTime (g s).1
    obtain ⟨K,hK,hmem⟩ := compact_enclosure (g s).1 (4*(B-A)) ((g s).1 0) B
    have inside : ∀ᶠ t in atTop, g t ∈ K := (eventually_ge_atTop s).mono fun t ht => by
      have h := mono ht
      have htime := (causal_times h).2.1
      have hb := hB t
      apply hmem
      · exact (causal_norm h).trans (by dsimp [A]; linarith)
      · exact (causal_times h).1
      · exact hb
    obtain ⟨x,_,cluster⟩ := hK.exists_mapClusterPt_of_frequently inside.frequently
    exact (free x (mem_univ x)).2 (stronglyCausal_future_cluster_endpoint stronglyCausal mono cluster)
  have low : ∀ B : ℝ, ∃ t : J, sectionTime (g t).1 < B := by
    intro B
    by_contra! hB
    let A : ℝ := sectionTime (g s).1
    let lo : ℝ := (g s).1 0 - 2*(A-B)
    obtain ⟨K,hK,hmem⟩ := compact_enclosure (g s).1 (4*(A-B)) lo A
    have inside : ∀ᶠ t in atBot, g t ∈ K := (eventually_le_atBot s).mono fun t ht => by
      have h := mono ht
      have htime := (causal_times h).2.1
      have hb := hB t
      apply hmem
      · rw [norm_sub_rev]
        exact (causal_norm h).trans (by dsimp [A]; linarith)
      · dsimp [lo,A]; linarith
      · exact sectionTime_mono h
    obtain ⟨x,_,cluster⟩ := hK.exists_mapClusterPt_of_frequently inside.frequently
    exact (free x (mem_univ x)).1 (stronglyCausal_past_cluster_endpoint stronglyCausal mono cluster)
  obtain ⟨a,ha⟩ := low 0
  obtain ⟨b,hb⟩ := high 0
  have hab : a < b := by
    by_contra! h
    have hm := sectionTime_mono (mono h)
    linarith
  have sub : Icc a.1 b.1 ⊆ J := ord.out a.2 b.2
  have hcont : ContinuousOn (fun t => sectionTime (γ t).1) (Icc a.1 b.1) :=
    sectionTime_continuousOn.comp
      (continuous_subtype_val.comp_continuousOn (future.1.continuousOn.mono sub))
      (fun t _ => (γ t).2)
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le,hb.le⟩
  refine ⟨t,⟨sub ht,heq⟩,?_⟩
  rintro r ⟨hr,hzero⟩
  exact congrArg Subtype.val (strict.injective (show sectionTime (g ⟨r,hr⟩).1 =
    sectionTime (g ⟨t,sub ht⟩).1 from hzero.trans heq.symm))

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
