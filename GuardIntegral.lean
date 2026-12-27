module
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Integrating good coordinates in a global supporting inequality

The integration domain is an iterated product of intervals. Integrating
a comparison against distant values of a remaining variable only requires
one derivative at the base point, as the path argument below shows.
-/

@[expose] public section
namespace GuardIntegral
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def mass (f : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ s in a..x, f s

theorem mass_der {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (mass f a) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem mass_cont {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (mass f a) := continuous_iff_continuousAt.mpr fun _ =>
  (mass_der hf a _).continuousAt

@[simp] theorem mass_id (f : ℝ → ℝ) (a : ℝ) : mass f a a = 0 := by
  simp [mass]

theorem mass_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (hp : ∀ x ∈ Ioo a b, 0 < f x) : 0 < mass f a b := by
  have h : StrictMonoOn (mass f a) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (mass_cont hf a).continuousOn
    rw [interior_Icc]
    exact fun x hx => (mass_der hf a x).deriv.symm ▸ hp x hx
  simpa using h (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- Continuous inverse CDF, differentiable on the open probability interval. -/
theorem quantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (hp : ∀ x ∈ Ioo a b, 0 < f x) :
    ∃ q : ℝ → ℝ, ContinuousOn q (Icc 0 1) ∧ q 0 = a ∧ q 1 = b ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, q t ∈ Ioo a b ∧ HasDerivAt q (mass f a b / f (q t)) t := by
  let F := fun x => mass f a x / mass f a b
  have hF : Continuous F := (mass_cont hf a).div_const _
  have hpos := mass_pos hab hf hp
  have h0 : F a = 0 := by simp [F]
  have h1 : F b = 1 := div_self hpos.ne'
  have hder (x : ℝ) : HasDerivAt F (f x / mass f a b) x :=
    (mass_der hf a x).div_const _
  have hmono : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(hder x).deriv]
    exact div_pos (hp x hx) hpos
  have hs : SurjOn F (Icc a b) (Icc 0 1) := by
    have h := intermediate_value_Icc hab.le hF.continuousOn
    rw [h0,h1] at h
    exact h
  let q := Function.invFunOn F (Icc a b)
  have hm : MapsTo q (Icc 0 1) (Icc a b) := hs.mapsTo_invFunOn
  have hl : LeftInvOn q F (Icc a b) := hmono.injOn.leftInvOn_invFunOn
  have hr : RightInvOn q F (Icc 0 1) := hs.rightInvOn_invFunOn
  have hc : ContinuousOn q (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro A hA
    refine ⟨F '' (Icc a b ∩ A), ((isCompact_Icc.inter_right hA).image hF).isClosed, ?_⟩
    ext t
    refine ⟨fun ⟨h1',h2⟩ => ⟨⟨q t, ⟨hm h2,h1'⟩,hr h2⟩,h2⟩, ?_⟩
    rintro ⟨⟨x,⟨hx,hx'⟩,rfl⟩,ht⟩
    exact ⟨show q (F x) ∈ A by rw [hl hx]; exact hx',ht⟩
  refine ⟨q,hc,by rw [← h0,hl (left_mem_Icc.mpr hab.le)],
    by rw [← h1,hl (right_mem_Icc.mpr hab.le)], ?_⟩
  intro t ht
  have htt := Ioo_subset_Icc_self ht
  have hqt : q t ∈ Ioo a b := by
    have he := hr htt
    obtain ⟨h,h'⟩ := hm htt
    exact ⟨h.lt_of_ne (fun heq => by rw [← heq,h0] at he; exact ht.1.ne he),
      h'.lt_of_ne (fun heq => by rw [heq,h1] at he; exact ht.2.ne' he)⟩
  refine ⟨hqt, ?_⟩
  have hnh := Icc_mem_nhds ht.1 ht.2
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse (hc.continuousAt hnh) (hder (q t))
    (div_pos (hp _ hqt) hpos).ne' (Filter.eventually_of_mem hnh fun _ h => hr h)

theorem geometric {u v s t A B f g h : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1)
    (hA : 0 < A) (hB : 0 < B) (hf : 0 < f) (hg : 0 < g)
    (hs : s=A/f) (ht : t=B/g) (hh : f^u*g^v ≤ h) :
    A^u * B^v ≤ h * (u*s+v*t) := by
  subst s t
  have h1 := Real.geom_mean_le_arith_mean2_weighted hu hv
    (div_pos hA hf).le (div_pos hB hg).le hw
  calc
    A^u * B^v = (f^u*g^v)*((A/f)^u*(B/g)^v) := by
      rw [Real.div_rpow hA.le hf.le,Real.div_rpow hB.le hg.le]
      have ef := Real.rpow_pos_of_pos hf u
      have eg := Real.rpow_pos_of_pos hg v
      field_simp
    _ ≤ h * (u*(A/f)+v*(B/g)) :=
      mul_le_mul hh h1 (by positivity) ((by positivity : 0 ≤ f^u*g^v).trans hh)

/-- Prékopa–Leindler, with variable interval endpoints. The densities
may vanish at the endpoints but are positive on the open intervals. -/
theorem interval_PL {a b c d u v : ℝ} {f g h : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpf : ∀ x ∈ Ioo a b, 0 < f x) (hpg : ∀ y ∈ Ioo c d, 0 < g y)
    (hpl : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, (f x)^u*(g y)^v ≤ h (u*x+v*y)) :
    (mass f a b)^u * (mass g c d)^v ≤ mass h (u*a+v*c) (u*b+v*d) := by
  obtain ⟨q,cq,hq0,hq1,hq⟩ := quantile hab hf hpf
  obtain ⟨r,cr,hr0,hr1,hr⟩ := quantile hcd hg hpg
  let Z := fun t => u*q t + v*r t
  let L := mass h (u*a+v*c)
  let C := (mass f a b)^u * (mass g c d)^v
  let K := fun t => L (Z t) - C*t
  have cZ : ContinuousOn Z (Icc 0 1) :=
    (continuousOn_const.mul cq).add (continuousOn_const.mul cr)
  have cK : ContinuousOn K (Icc 0 1) := ((mass_cont hh _).comp_continuousOn cZ).sub
    (continuousOn_const.mul continuousOn_id)
  have hdK (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
      ∃ m : ℝ, HasDerivAt K m t ∧ 0 ≤ m := by
    rw [interior_Icc] at ht
    have hD := (mass_der hh (u*a+v*c) (Z t)).comp t
      (show HasDerivAt Z _ t from
        (((hq t ht).2.const_mul u).add ((hr t ht).2.const_mul v)))
    have hT := hD.sub ((hasDerivAt_id' t).const_mul C)
    refine ⟨_, hT, ?_⟩
    rw [mul_one]
    apply sub_nonneg.mpr
    exact geometric hu hv hw (mass_pos hab hf hpf) (mass_pos hcd hg hpg)
      (hpf _ (hq t ht).1) (hpg _ (hr t ht).1) rfl rfl
      (hpl _ (hq t ht).1 _ (hr t ht).1)
  have hm : MonotoneOn K (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cK ?_ ?_
    · intro x hx
      obtain ⟨_,H,_⟩ := hdK x hx
      exact H.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,H,hm⟩ := hdK x hx
      rw [H.deriv]
      exact hm
  have res := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [K,L,Z,hq0,hq1,hr0,hr1,C, sub_nonneg] using res

def soft (a b : ℝ) (f : ℝ → ℝ) := -Real.log (mass (fun s => Real.exp (-f s)) a b)

theorem soft_cont {a b : ℝ} (hab : a < b)
    {E : Type*} [TopologicalSpace E] {f : E × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => soft a b (fun s => f (x,s))) := by
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x t => Real.exp (-f (x,t)))
    (show Continuous (fun p : E × ℝ => Real.exp (-f p)) from hf.neg.rexp) a b
  exact (hi.log fun x => (mass_pos hab
    ((hf.comp ((continuous_const (y := x)).prodMk continuous_id)).neg.rexp)
    (fun _ _ => Real.exp_pos _)).ne').neg

/-- Preservation of the pointwise comparison, including a constant shift. -/
def Preserves {E : Type*} [TopologicalSpace E] [Add E] [SMul ℝ E]
    (D : Set E) (Ψ : (E → ℝ) → ℝ) : Prop :=
  ∀ {u v C : ℝ} {f g h : E → ℝ}, 0 ≤ u → 0 ≤ v → u+v=1 →
    Continuous f → Continuous g → Continuous h →
    (∀ x ∈ D, ∀ y ∈ D, h (u • x + v • y) ≤ u*f x + v*g y + C) →
    Ψ h ≤ u*Ψ f + v*Ψ g + C

theorem interval_preserves {a b : ℝ} (hab : a < b) : Preserves (Ioo a b) (soft a b) := by
  intro u v C f g h hu hv hw hf hg hh hpl
  have q := interval_PL (f := fun x => Real.exp (-f x)) (g := fun x => Real.exp (-g x))
    (h := fun x => Real.exp C * Real.exp (-h x)) hab hab hu hv hw
    hf.neg.rexp hg.neg.rexp (continuous_const.mul hh.neg.rexp)
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) (by
      intro x hx y hy
      have he := hpl x hx y hy
      simp only [smul_eq_mul] at he
      rw [← Real.exp_add,← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith))
  have e (x : ℝ) : u*x+v*x=x := by rw [← add_mul,hw,one_mul]
  rw [e a,e b] at q
  have mc : mass (fun x => Real.exp C * Real.exp (-h x)) a b =
      Real.exp C * mass (fun x => Real.exp (-h x)) a b :=
    intervalIntegral.integral_const_mul _ _
  rw [mc] at q
  have pf : 0 < mass (fun x => Real.exp (-f x)) a b := mass_pos hab hf.neg.rexp (fun _ _ => Real.exp_pos _)
  have pg : 0 < mass (fun x => Real.exp (-g x)) a b := mass_pos hab hg.neg.rexp (fun _ _ => Real.exp_pos _)
  have ph : 0 < mass (fun x => Real.exp (-h x)) a b := mass_pos hab hh.neg.rexp (fun _ _ => Real.exp_pos _)
  have ef := Real.rpow_pos_of_pos pf u
  have eg := Real.rpow_pos_of_pos pg v
  have q' := Real.log_le_log (mul_pos ef eg) q
  rw [Real.log_mul ef.ne' eg.ne', Real.log_mul (Real.exp_pos _).ne' ph.ne',
    Real.log_exp, Real.log_rpow pf, Real.log_rpow pg] at q'
  unfold soft
  linarith

/-- Tensorization. This operation can be repeated for any finite box. -/
theorem extend_preserves {a b : ℝ} (hab : a < b)
    {E : Type*} [TopologicalSpace E] [Add E] [SMul ℝ E]
    {D : Set E} {Ψ : (E → ℝ) → ℝ} (hΨ : Preserves D Ψ) :
    Preserves (D ×ˢ Ioo a b)
      (fun f : E × ℝ → ℝ => Ψ fun x => soft a b fun y => f (x,y)) := by
  intro u v C f g h hu hv hw hf hg hh hpl
  refine hΨ hu hv hw (soft_cont hab hf) (soft_cont hab hg) (soft_cont hab hh) ?_
  intro x hx y hy
  refine interval_preserves hab hu hv hw
    (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id))
    (hh.comp (continuous_const.prodMk continuous_id)) ?_
  intro w hw z hz
  exact hpl (x,w) ⟨hx,hw⟩ (y,z) ⟨hy,hz⟩

/-- Integrating out the good variables loses none of the constant k.
Here k may already contain the squared distance between two fixed
configurations. Only positive times tending to zero are used. -/
theorem retain {E : Type*} [TopologicalSpace E] [Add E] [SMul ℝ E]
    {D : Set E} {Ψ : (E → ℝ) → ℝ} (hΨ : Preserves D Ψ)
    {F : ℝ → E → ℝ} {G L : E → ℝ} {M : E → E → ℝ} {k C d : ℝ}
    (hf0 : Continuous (F 0)) (hg : Continuous G)
    (ht : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧
      ∀ x ∈ D, ∀ y ∈ D, F t ((1-t) • x + t • y) ≤ F 0 x + t*(L x + M x y) + C*t^2)
    (hs : ∀ x ∈ D, ∀ y ∈ D, F 0 x + L x + M x y + k ≤ G y)
    (hd : HasDerivAt (fun t => Ψ (F t)) d 0) :
    Ψ (F 0) + d + k ≤ Ψ G := by
  have hlim : Tendsto (fun t => Ψ G - Ψ (F 0) - k + C*t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Ψ G - Ψ (F 0) - k)) := by
    have hcont : Continuous (fun t : ℝ => Ψ G - Ψ (F 0) - k + C*t) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have hle : d ≤ Ψ G - Ψ (F 0) - k := by
    apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right hlim
    filter_upwards [ht, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with t h ht0 ht1
    change 0 < t at ht0
    change t < 1 at ht1
    have hmix := hΨ (C := C*t^2-t*k) (sub_nonneg.mpr ht1.le) ht0.le
      (by ring) hf0 hg h.1 (by
        intro x hx y hy
        linarith only [h.2 x hx y hy, mul_le_mul_of_nonneg_left (hs x hx y hy) ht0.le])
    simp only [smul_eq_mul,zero_add]
    rw [inv_mul_le_iff₀ ht0]
    linarith only [hmix]
  linarith
end
end GuardIntegral
