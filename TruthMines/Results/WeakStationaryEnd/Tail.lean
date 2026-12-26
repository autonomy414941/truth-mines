module

public import TruthMines.Results.WeakStationaryEnd.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # The upper endpoint of the circle comparison

Only an upper bound is used. The square of the angular lift defect has
a favorable sign and can be dropped without integrating any of its
derivatives at infinity.
-/

variable {ι : Type*} {l : Filter ι} {s : Scale l} {g : Sym2Field4} {a R q : ℝ}

private lemma tendsto_by_decay {r f : ι → ℝ} (ht : Tendsto r l atTop)
    (hq : q < a) (h : ∀ᶠ i in l, |f i| ≤ exp (-a * r i)) :
    Tendsto (fun i => f i / exp (-(q*r i))) l (𝓝 0) := by
  have he := (falloff_zero (sub_pos.mpr hq)).comp ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε), h] with i hi hf
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (exp_pos _)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hf (exp_pos _).le) ?_
  rw [← Real.exp_sub, show -a*r i - -(q*r i) = -(a-q)*r i by ring]
  exact hi

namespace End
variable (h : End g R a) (hs : Far s)
include h hs

theorem verticalRate {d : ι → ℝ} (hd : ∀ i j : Ix, Ratio s d 1 (pderiv4 i (α g j)) 0) :
    Ratio s d 1 (tw g 3) 0 := by
  have hc (i j : Ix) : Ratio s d 1 (curl g i j) 0 := by
    simpa using! (hd i j).sub (hd j i)
  have hu : Ratio s d 1 (u g 1) 0 := by
    simpa using! (hd 1 0).add ((hd 3 0).left (h.beta1 hs))
  have hv : Ratio s d 1 (u g 2) 0 := by
    simpa using! (hd 2 0).add ((hd 3 0).left (h.beta2 hs))
  have hw : Ratio s d 1 (twistScreen g) 0 := by
    simpa using! ((hc 1 2).add ((hc 1 3).left (h.beta2 hs))).sub ((hc 2 3).left (h.beta1 hs))
  have ha := (((hc 2 3).left (h.normJet hs)).sub (hv.left (h.transJet hs))).left (h.m1 hs)
  have hb := ((hu.left (h.transJet hs)).sub ((hc 1 3).left (h.normJet hs))).left (h.m2 hs)
  have hi := (((hw.left (h.coeffJet hs).neg).add ha).add hb).div (h.densityJet hs) one_ne_zero
  simp only [mul_zero, sub_zero, add_zero, zero_div] at hi
  apply hi.congr
  filter_upwards [h.regular hs] with i hr
  rw [div_eq_iff (h.stat.density_pos hr.mem).ne', mul_comm (tw g 3 _), h.stat.tw_vertical hr]
  rfl

omit hs in
theorem decayLimit {r : ι → ℝ} (ht : Tendsto r l atTop) (hq : q < a)
    (hr : s.r = fun i => exp (r i)) (hp : ∀ᶠ i in l, s.r i ≤ 2 * radius (s.p i)) :
    Far s ∧ Tendsto (fun i => X g (s.p i) / exp (-(q*r i))) l (𝓝 0) ∧
    ∀ j k : Ix, Ratio s (fun i => exp (-(q*r i))) 1 (pderiv4 j (α g k)) 0 := by
  have hfa : Far s := by
    constructor
    · apply tendsto_atTop.2
      intro b
      filter_upwards [(tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (2*b)),
        hp] with i hi hh
      change 2*b ≤ exp (r i) at hi
      rw [hr] at hh
      linarith
    · filter_upwards [hp] with i hi
      rw [hr, abs_of_pos (exp_pos _)]
      rwa [hr] at hi
  refine ⟨hfa, tendsto_by_decay ht hq ?_, ?_⟩
  · filter_upwards [ht.eventually h.decay, hp] with i hi hm
    rw [hr] at hm
    simpa [flat] using! (hi (s.p i) hm 0 0 0 0).1
  · intro j k
    apply tendsto_by_decay ht hq
    filter_upwards [ht.eventually h.decay, hp] with i hi hm
    rw [hr] at hm
    rw [hr, pow_one]
    exact (hi (s.p i) hm k 0 j 0).2.1

omit hs in
theorem topLimit {r θ : ι → ℝ} {t : ℝ} (ht : Tendsto r l atTop) (hq : q < a)
    (hr : s.r = fun i => exp (r i)) (hp : ∀ᶠ i in l, s.r i ≤ 2 * radius (s.p i))
    (hθ : Tendsto θ l (𝓝 t)) :
    Tendsto (fun i => exp (q*r i) * flux g (s.r i) (θ i) (s.p i) 0) l (𝓝 0) := by
  obtain ⟨hf,hx,hd⟩ := h.decayLimit ht hq hr hp
  have hu : Tendsto (fun i => ux g (s.r i) (s.p i) / exp (-(q*r i))) l (𝓝 0) := by
    simpa only [Ratio, pow_one] using! hd 3 0
  have hv : Tendsto (fun i => vy g (s.r i) (s.p i) / exp (-(q*r i))) l (𝓝 0) := by
    simpa only [Ratio, pow_one] using! h.verticalRate hf hd
  have hu' : Tendsto (fun i => ux g (s.r i) (s.p i)) l (𝓝 0) := (h.metricPart hf 3 0).val1
  have hv' : Tendsto (fun i => vy g (s.r i) (s.p i)) l (𝓝 0) := (h.vertical hf).val1
  have hm := ((h.mcLim hf hθ).mul hx).neg
  have hh := ((hv.mul hv').sub ((((h.maLim hf hθ).const_mul 2).mul hu).mul hv')).sub (hu.mul hu')
  have hb := hm.add (hh.const_mul 8)
  simp only [mul_zero, zero_sub, neg_zero, zero_add] at hb
  apply hb.congr
  intro i
  simp only [Real.exp_neg, div_inv_eq_mul, flux, quadratic]
  ring

omit hs in
theorem upper (hq : q < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ p : Vec4, exp t ≤ 2 * radius p →
      ∀ θ ∈ Icc 0 (2*π), ∀ e : ℝ, exp (q*t) * flux g (exp t) θ p e ≤ ε := by
  rw [eventually_atTop]
  by_contra! hn
  choose t ht p hp θ hθ e he using hn
  let l := Ultrafilter.of (atTop : Filter ℝ)
  let s : Scale (l : Filter ℝ) := ⟨p,fun i => exp (t i)⟩
  have ht' : Tendsto t (l : Filter ℝ) atTop :=
    (tendsto_atTop_mono (f := id) ht tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨b,hb⟩ := compactValue l (f := θ) (a := 0) (b := 2*π) (Eventually.of_forall hθ)
  have hl := h.topLimit (s := s) ht' hq rfl (Eventually.of_forall hp) hb
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  have hw : flux g (exp (t i)) (θ i) (p i) (e i) ≤ flux g (exp (t i)) (θ i) (p i) 0 := by
    unfold flux
    nlinarith [sq_nonneg (e i)]
  exact (he i).not_ge ((mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans hi.le)

end End
end TruthMines.Results.WeakStationaryEnd
