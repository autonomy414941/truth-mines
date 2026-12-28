module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Two estimates on a fixed short interval. The first bounds the initial
logarithmic derivative with just one-sided existence. The second propagates
smallness without dividing by a limiting value. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.StationaryNullConfinement

private theorem right_test {f : ℝ → ℝ} {d a b x : ℝ} (h : x ∈ Icc a b)
    (right : x < b) (low : IsMinOn f (Icc a b) x) (df : HasDerivAt f d x) :
    0 ≤ d := by
  apply ge_of_tendsto df.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr right))] with y hy ty
  have py : 0 < y := hy
  have xy : x + y ∈ Icc a b :=
    ⟨h.1.trans (le_add_of_nonneg_right py.le), (by change y < b-x at ty; linarith)⟩
  exact smul_nonneg (inv_nonneg.mpr py.le) (sub_nonneg.mpr (low xy))

/-- Test (b-t)w at its minimum, including the possible left endpoint. -/
theorem riccati_floor {b C : ℝ} {w : ℝ → ℝ} (hb : 0 < b) (hc : 0 ≤ C)
    (hw : ∀ t ∈ Icc 0 b, ∃ r : ℝ, r ≤ C ∧ HasDerivAt w (r-w t^2) t) :
    -(b^2*C+1)/b ≤ w 0 := by
  let f : ℝ → ℝ := fun t => (b-t)*w t
  have cont : ContinuousOn f (Icc 0 b) := by
    intro t ht
    obtain ⟨_,_,d⟩ := hw t ht
    exact ((continuousAt_const.sub continuousAt_id).mul d.continuousAt).continuousWithinAt
  obtain ⟨t,ht,low⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) cont
  by_contra! neg
  have h0 : f 0 < -(b^2*C+1) := by
    simpa only [f,sub_zero,mul_comm b] using (lt_div_iff₀ hb).mp neg
  have hn := (low (left_mem_Icc.mpr hb.le)).trans_lt h0
  have bn := mul_nonneg (sq_nonneg b) hc
  have ht' : t < b := ht.2.lt_of_ne fun e => by
    rw [e] at hn
    simp only [f,sub_self,zero_mul] at hn
    linarith
  obtain ⟨r,hr,d⟩ := hw t ht
  have test := right_test ht ht' low (((hasDerivAt_id' t).const_sub b).mul d)
  have upper : (b-t)^2*r ≤ b^2*C :=
    (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
        (sub_le_self _ ht.1) 2) hc)
  have a : f t ^ 2 + f t ≤ b^2*C := by
    dsimp only [f]
    nlinarith only [upper,mul_nonneg (sub_nonneg.mpr ht.2) test]
  nlinarith only [a,hn,sq_nonneg (f t + 1)]

theorem drop_bound {b C : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, ∃ d : ℝ, d ≤ C ∧ HasDerivAt f d t) :
    f b - f 0 ≤ C*b := by
  have dif : DifferentiableOn ℝ f (Icc 0 b) := fun t ht =>
    (h t ht).choose_spec.2.differentiableAt.differentiableWithinAt
  have bd (s) (hs : s ∈ interior (Icc 0 b)) : deriv f s ≤ C := by
    obtain ⟨d,le,eq⟩ := h s (interior_subset hs)
    exact eq.deriv.trans_le le
  simpa only [sub_zero] using (convex_Icc 0 b).image_sub_le_mul_sub_of_deriv_le
    dif.continuousOn (dif.mono interior_subset) bd 0 (left_mem_Icc.mpr hb)
      b (right_mem_Icc.mpr hb) hb

theorem growth_bound {b C : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, 0 < f t ∧ ∃ w : ℝ, w ≤ C ∧ HasDerivAt f (2*w*f t) t) :
    f b ≤ Real.exp (2*C*b)*f 0 := by
  have a : Real.log (f b) - Real.log (f 0) ≤ 2*C*b := by
    apply drop_bound (f := fun t => Real.log (f t)) hb
    intro t ht
    obtain ⟨hp,w,hw,d⟩ := h t ht
    exact ⟨_,by rw [mul_div_cancel_right₀ _ hp.ne']; linarith, d.log hp.ne'⟩
  have x := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp a)
  rwa [Real.exp_log (h _ (right_mem_Icc.mpr hb)).1,Real.exp_add,
    Real.exp_log (h _ (left_mem_Icc.mpr hb)).1] at x

/-- A one-sided window of control for the two actual scalar functions.
Its size is independent of the initial value of the Killing norm. -/
def Window (x w : ℝ → ℝ) (b C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, 0 < x t ∧ HasDerivAt x (2*w t*x t) t ∧
    ∃ r : ℝ, r ≤ C ∧ HasDerivAt w (r - w t ^ 2) t

theorem Window.diff {x w : ℝ → ℝ} {b C s : ℝ}
    (win : Window x w b C) (h : s ∈ Icc 0 b) : w s - w 0 ≤ C*s := by
  refine drop_bound h.1 ?_
  intro t dt
  obtain ⟨r,hr,d⟩ := (win t ⟨dt.1,dt.2.trans h.2⟩).2.2
  exact ⟨_,(sub_le_self _ (sq_nonneg _)).trans hr,d⟩

theorem Window.growth {x w : ℝ → ℝ} {b C s R : ℝ}
    (win : Window x w b C) (h : s ∈ Icc 0 b) (upper : w 0 ≤ R) :
    x s ≤ Real.exp (2*(R+|C| *s)*s)*x 0 := by
  apply growth_bound h.1
  intro t dt
  have mem : t ∈ Icc 0 b := ⟨dt.1,dt.2.trans h.2⟩
  refine ⟨(win t mem).1,_,?_,(win t mem).2.1⟩
  linarith only [win.diff mem,upper,mul_le_mul (le_abs_self C) dt.2 dt.1 (abs_nonneg C)]

theorem Window.floor {x w : ℝ → ℝ} {b C : ℝ} (hb : 0 < b)
    (win : Window x w b C) : -(b^2*|C|+1)/b ≤ w 0 := by
  refine riccati_floor hb (abs_nonneg _) ?_
  intro t ht
  obtain ⟨r,hr,d⟩ := (win t ht).2.2
  exact ⟨r,hr.trans (le_abs_self C),d⟩

/-! Minimize over the boundary at x = 0 of the scalar image of
a family. Compactifying only the objective allows its boundedness to
be proved locally after the initial sequence has been chosen. -/

def Cluster {Y : Type*} (A : Set Y) (x f : Y → ℝ) (r : ℝ) : Prop :=
  ∃ v : ℕ → Y, (∀ n, v n ∈ A) ∧ Tendsto (fun n => x (v n)) atTop (𝓝 0) ∧
    Tendsto (fun n => f (v n)) atTop (𝓝 r)

theorem gap_of_descent {Y : Type*} {A : Set Y} {x f : Y → ℝ}
    (pos : ∀ y ∈ A, 0 < x y)
    (drop : ∀ u : ℕ → Y, (∀ n, u n ∈ A) → Tendsto (x ∘ u) atTop (𝓝 0) →
      ∃ r s : ℝ, s < r ∧ (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => f (u (φ n))) atTop (𝓝 r)) ∧ Cluster A x f s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ A, ε ≤ x y := by
  let I := Icc (-(Real.pi / 2)) (Real.pi / 2)
  have bound (r : ℝ) : Real.arctan r ∈ I :=
    ⟨by simpa only [neg_div] using (Real.neg_pi_div_two_lt_arctan r).le,
      (Real.arctan_lt_pi_div_two r).le⟩
  let F := fun y => (x y,Real.arctan (f y))
  let K := I ∩ (fun r => ((0 : ℝ),r)) ⁻¹' closure (F '' A)
  have compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
  have mem {r : ℝ} (hr : Cluster A x f r) : Real.arctan r ∈ K := by
    obtain ⟨v,hv,cx,cf⟩ := hr
    have t : Tendsto (F ∘ v) atTop (𝓝 (0,Real.arctan r)) :=
      cx.prodMk_nhds (Real.continuous_arctan.continuousAt.tendsto.comp cf)
    exact ⟨bound r,mem_closure_of_tendsto t (Eventually.of_forall
      fun n => mem_image_of_mem F (hv n))⟩
  by_contra! hn
  have ne : K.Nonempty := by
    choose v hv xv using fun n : ℕ =>
      hn (1 / ((n : ℝ) + 1)) (by positivity)
    have tv : Tendsto (x ∘ v) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (pos _ (hv n)).le)
        (fun n => (xv n).le)
    obtain ⟨_,s,_,_,cs⟩ := drop v hv tv
    exact ⟨_,mem cs⟩
  obtain ⟨a,ha,low⟩ := compact.exists_isMinOn ne continuous_id.continuousOn
  obtain ⟨v,im,cv⟩ := mem_closure_iff_seq_limit.mp ha.2
  choose u hu eq using im
  have t : Tendsto (F ∘ u) atTop (𝓝 (0,a)) := cv.congr fun n => (eq n).symm
  obtain ⟨r,s,lt,⟨φ,hφ,tφ⟩,cs⟩ := drop u hu t.fst_nhds
  have val : a = Real.arctan r := tendsto_nhds_unique (t.snd_nhds.comp hφ.tendsto_atTop)
    (Real.continuous_arctan.continuousAt.tendsto.comp tφ)
  have le : a ≤ Real.arctan s := low (mem cs)
  exact (Real.arctan_strictMono lt).not_ge (val ▸ le)

end TruthMines.Results.StationaryNullConfinement
