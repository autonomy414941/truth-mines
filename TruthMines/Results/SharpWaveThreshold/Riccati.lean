/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Statement
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

open scoped NNReal

private theorem upper {f g : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t) (h0 : f a ≤ c)
    (hg : ∀ t ∈ Ico a b, f t = c → g t < 0) {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ c :=
  image_le_of_deriv_right_lt_deriv_boundary
    (fun _ hx => (h _ hx).continuousWithinAt)
    (fun x hx => (h x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
    h0 (fun x => hasDerivAt_const x c) hg ht

private theorem lower {f g : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t) (h0 : c ≤ f a)
    (hg : ∀ t ∈ Ico a b, f t = c → 0 < g t) {t : ℝ} (ht : t ∈ Icc a b) : c ≤ f t := by
  have he := upper (f := -f) (g := -g) (c := -c) (fun x hx => (h x hx).neg)
    (neg_le_neg h0) (fun x hx ex => neg_neg_of_pos (hg x hx (neg_inj.mp ex))) ht
  exact neg_le_neg_iff.mp he

/-- Use a globally Lipschitz truncation for existence even on an interval
much longer than the inverse frequency. Invariant bounds then remove it. -/
private theorem solve {q : ℝ → ℝ} {a b B : ℝ} (hab : a < b) (hB : 0 < B)
    (hc : ContDiff ℝ ∞ q) (hq : ∀ t ∈ Icc a b, B^2/20000 ≤ q t ∧ q t ≤ 12*B^2) :
    ∃ f : ℝ → ℝ, f a = B ∧ ContDiffOn ℝ ∞ f (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (q t - (f t)^2) (Icc a b) t ∧
        B/200 ≤ f t ∧ f t ≤ 4*B := by
  let h (x : ℝ) := min (max x 0) (4*B)
  have hl : LipschitzWith 1 h := (LipschitzWith.id.max_const 0).min_const _
  have hh (x : ℝ) : 0 ≤ h x ∧ h x ≤ 4*B :=
    ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩
  let F (t x : ℝ) := q t - (h x)^2
  let M : ℝ≥0 := ⟨30*B^2,by positivity⟩
  let K : ℝ≥0 := ⟨8*B,by positivity⟩
  let d : ℝ≥0 := ⟨M*(b-a),mul_nonneg M.coe_nonneg (sub_nonneg.mpr hab.le)⟩
  have hp : IsPicardLindelof F (⟨a,left_mem_Icc.mpr hab.le⟩ : Icc a b) B d 0 M K := by
    refine ⟨fun t _ => LipschitzWith.lipschitzOnWith ?_,fun x _ => ?_,?_,?_⟩
    · apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      have hxy := hl.dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hxy
      have hsum : |h y+h x| ≤ 8*B := by
        obtain ⟨h1,h2⟩ := hh x
        obtain ⟨h3,h4⟩ := hh y
        rw [abs_le]
        constructor <;> linarith
      rw [Real.dist_eq, Real.dist_eq, show F t x-F t y = (h y+h x)*(h y-h x) by unfold F; ring,
        abs_mul, abs_sub_comm (h y)]
      exact mul_le_mul hsum hxy (abs_nonneg _) (by positivity)
    · exact hc.continuous.continuousOn.sub continuousOn_const
    · intro t ht x _
      obtain ⟨h1,h2⟩ := hh x
      obtain ⟨h3,h4⟩ := hq t ht
      change ‖q t-(h x)^2‖ ≤ 30*B^2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    · change (M:ℝ) * max (b-a) (a-a) ≤ (M:ℝ)*(b-a) - 0
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab.le), sub_zero]
  obtain ⟨f,hf,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change f a = B at hf
  have hlo (t : ℝ) (ht : t ∈ Icc a b) : B/200 ≤ f t := by
    refine lower hd (by linarith) ?_ ht
    intro x hx he
    have h1 := (hq x (Ico_subset_Icc_self hx)).1
    have h2 : h (f x) = B/200 := by
      unfold h
      rw [he, max_eq_left (by positivity), min_eq_left (by linarith)]
    unfold F
    rw [h2]
    nlinarith
  have hup (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ 4*B := by
    refine upper hd (by linarith) ?_ ht
    intro x hx he
    have h1 := (hq x (Ico_subset_Icc_self hx)).2
    unfold F
    unfold h
    rw [he, max_eq_left (by positivity), min_self]
    nlinarith
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt f (q t - (f t)^2) (Icc a b) t := by
    have h0 : 0 ≤ f t := (by positivity : 0 ≤ B/200).trans (hlo t ht)
    simpa only [F,h,max_eq_left h0,min_eq_left (hup t ht)] using hd t ht
  refine ⟨f,hf,?_,fun t ht => ⟨he t ht, hlo t ht, hup t ht⟩⟩
  exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun t x => q t-x^2)
    ((hc.comp contDiff_fst).sub (contDiff_snd.pow 2)).contDiffOn he (mapsTo_univ _ _)

/-- Restrict smoothness to a smaller closed interval with a globally
smooth representative that agrees on a neighborhood of every point. -/
private theorem localize {a b c d : ℝ} {f : ℝ → ℝ} (hac : a < c) (hdb : d < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t ∈ Icc c d, g =ᶠ[𝓝 t] f := by
  let l := (2*a+c)/3
  let r := (a+2*c)/3
  let u := (2*d+b)/3
  let v := (d+2*b)/3
  let χ (t : ℝ) := smoothTransition ((t-l)/(r-l)) * smoothTransition ((v-t)/(v-u))
  have hl : a < l := by unfold l; linarith
  have h1 : l < r := by unfold l r; linarith
  have h2 : r < c := by unfold r; linarith
  have hu : d < u := by unfold u; linarith
  have h3 : u < v := by unfold u v; linarith
  have h4 : v < b := by unfold v; linarith
  have hχ : ContDiff ℝ ∞ χ := by
    unfold χ
    exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  refine ⟨fun t => χ t * f t,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases hi : t ∈ Ioo a b
    · exact hχ.contDiffAt.mul (hf.contDiffAt (Icc_mem_nhds hi.1 hi.2))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    rcases le_or_gt t a with ha | ha
    · filter_upwards [gt_mem_nhds (ha.trans_lt hl)] with x hx
      simp [χ,smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr h1.le))]
    · have hv : v < t := h4.trans_le (le_of_not_gt (fun h => hi ⟨ha,h⟩))
      filter_upwards [lt_mem_nhds hv] with x hx
      simp [χ,smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr h3.le))]
  · intro t ht
    filter_upwards [Ioo_mem_nhds (h2.trans_le ht.1) (ht.2.trans_lt hu)] with x hx
    have h5 : 1 ≤ (x-l)/(r-l) := (one_le_div (sub_pos.mpr h1)).mpr (by linarith [hx.1])
    have h6 : 1 ≤ (v-x)/(v-u) := (one_le_div (sub_pos.mpr h3)).mpr (by linarith [hx.2])
    simp [χ,smoothTransition.one_of_one_le h5,smoothTransition.one_of_one_le h6]


/-- On an interval of width d, with Bd large, the logarithmic slope has time
to relax to a small value at the right edge. The uniform one-sided gap to the
next slope is what will make switching modes exponentially inexpensive. -/
theorem riccati_stage {s d B : ℝ} {q : ℝ → ℝ}
    (hd : 0 < d) (hB : 0 < B) (hlarge : 10^12 ≤ B*d)
    (hc : ContDiff ℝ ∞ q)
    (hq : ∀ t ∈ Icc (s-d-d/100000) (s+d/100000), B^2/20000 ≤ q t ∧ q t ≤ 12*B^2)
    (hl : ∀ t ∈ Icc (s-d-d/100000) (s-9*d/10), B^2/2 ≤ q t)
    (hr : ∀ t ∈ Icc (s-d/10000) (s+d/100000), q t ≤ B^2/1000) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ t ∈ Icc (s-d-d/200000) (s+d/200000),
        HasDerivAt g (q t-(g t)^2) t ∧ B/200 ≤ g t ∧ g t ≤ 4*B ∧
        (t ≤ s-9*d/10 → B/2 ≤ g t) ∧ (s-d/100000 ≤ t → g t ≤ B/16) := by
  let a := s-d-d/100000
  let b := s+d/100000
  let x := s-d/10000
  let y := s-d/100000
  have ha : a < x := by unfold a x; linarith
  have hxy : x < y := by unfold x y; linarith
  have hb : y < b := by unfold b y; linarith
  obtain ⟨f,hf0,hf1,hf⟩ := solve (a := a) (b := b) (by linarith) hB hc hq
  have hsub : Icc x y ⊆ Ioo a b := fun t ht =>
    ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (fun t => q t - (f t)^2) hxy
    (hf1.continuousOn.mono (hsub.trans Ioo_subset_Icc_self)) (fun t ht => by
      have hi := hsub (Ioo_subset_Icc_self ht)
      exact (hf t (Ioo_subset_Icc_self hi)).1.hasDerivAt (Icc_mem_nhds hi.1 hi.2))
  have hz' := hsub (Ioo_subset_Icc_self hz)
  have hz0 : f z ≤ B/16 := by
    have h1 := (hf x ⟨ha.le,hxy.le.trans hb.le⟩).2.2
    have h2 := (hf y ⟨ha.le.trans hxy.le,hb.le⟩).2.1
    have h3 := hr z ⟨hz.1.le,hz'.2.le⟩
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    have hy : y-x = 9*d/100000 := by unfold x y; ring
    rw [hy] at he
    by_contra! hg
    have h4 : (f z)^2 > B^2/256 := by nlinarith
    linarith only [h1,h2,he,mul_le_mul_of_nonneg_right h3 hd.le,
      mul_lt_mul_of_pos_right h4 hd,mul_le_mul_of_nonneg_left hlarge hB.le,hB]
  obtain ⟨g,hg,hg'⟩ := localize
    (show a < s-d-d/200000 by unfold a; linarith)
    (show s+d/200000 < b by unfold b; linarith) hf1
  refine ⟨g,hg,fun t ht => ?_⟩
  have ht' : t ∈ Ioo a b := by
    unfold a b
    constructor <;> linarith [ht.1,ht.2]
  have hx := hg' t ht
  obtain ⟨htd,htl,htu⟩ := hf t (Ioo_subset_Icc_self ht')
  rw [hx.eq_of_nhds]
  refine ⟨(htd.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).congr_of_eventuallyEq hx,
    htl,htu,?_,?_⟩
  · intro ht0
    have his : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht'.2.le
    refine lower (g := fun w => q w - (f w)^2)
      (fun w hw => (hf w (his hw)).1.mono his) (by linarith) ?_
      (right_mem_Icc.mpr ht'.1.le)
    intro w hw hwe
    have hw' := hl w ⟨hw.1,hw.2.le.trans ht0⟩
    rw [hwe]
    nlinarith
  · intro ht0
    have his : Icc z t ⊆ Icc a b := Icc_subset_Icc hz'.1.le ht'.2.le
    refine upper (g := fun w => q w - (f w)^2)
      (fun w hw => (hf w (his hw)).1.mono his) hz0 ?_
      (right_mem_Icc.mpr (hz.2.le.trans ht0))
    intro w hw hwe
    have hw' := hr w ⟨hz.1.le.trans hw.1,hw.2.le.trans ht'.2.le⟩
    rw [hwe]
    nlinarith

end TruthMines.Results.SharpWaveThreshold
