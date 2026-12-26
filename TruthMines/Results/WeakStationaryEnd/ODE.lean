module

public import TruthMines.Results.StationaryPrehorizonClosure.RadialFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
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

/-! # Complete radial lifts of a bounded horizontal plane field -/

open Metric TruthMines.Core.Analysis.ODE
open scoped NNReal

namespace Radial

abbrev Coeff := Plane × ℝ → ℝ

structure Bounded (b c : Coeff) : Prop where
  sb : ContDiff ℝ ∞ b
  sc : ContDiff ℝ ∞ c
  bb : ∀ p, |b p| ≤ 1/8
  bc : ∀ p, |c p| ≤ 1/8

def V (b c : Coeff) (p : ℝ × ℝ × Plane) : ℝ :=
  p.2.2.1 * b (p.1 • p.2.2,p.2.1) + p.2.2.2 * c (p.1 • p.2.2,p.2.1)

variable {b c : Coeff} (h : Bounded b c)
include h

lemma smooth : ContDiff ℝ ∞ (V b c) := by
  have hs := h.sb
  have ht := h.sc
  have hj : ContDiff ℝ ∞ (fun p : ℝ × ℝ × Plane => (p.1 • p.2.2,p.2.1)) := by fun_prop
  exact (contDiff_snd.snd.fst.mul (hs.comp hj)).add
    (contDiff_snd.snd.snd.mul (ht.comp hj))

lemma estimate (w : Plane) (t z : ℝ) :
    ‖V b c (t,z,w)‖ ≤ (|w.1| + |w.2|)/8 := by
  change |w.1 * b (t • w,z) + w.2 * c (t • w,z)| ≤ _
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  linarith [mul_le_mul_of_nonneg_left (h.bb (t • w,z)) (abs_nonneg w.1),
    mul_le_mul_of_nonneg_left (h.bc (t • w,z)) (abs_nonneg w.2)]

abbrev times : Set ℝ := Ioo (-2) 2

lemma solution (w : Plane) {t₀ : ℝ} (ht : t₀ ∈ times) (x : ℝ) :
    ∃ z : ℝ → ℝ, z t₀ = x ∧ ∀ t ∈ times, HasDerivAt z (V b c (t,z t,w)) t := by
  let L : ℝ≥0 := ⟨(|w.1| + |w.2|)/8, by positivity⟩
  let a : ℝ≥0 := 4 * L
  let v : ℝ × ℝ → ℝ := fun p => V b c (p.1,p.2,w)
  have hv : ContDiff ℝ ∞ v := (smooth h).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1,p.2,w)) by fun_prop)
  obtain ⟨K,hK⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc (-2 : ℝ) 2).prod (convex_closedBall x (a : ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  have H : IsPicardLindelof (fun t z => V b c (t,z,w))
      (⟨t₀,Ioo_subset_Icc_self ht⟩ : Icc (-2 : ℝ) 2) x a 0 L K := by
    constructor
    · intro t ht'
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz y hy
      have hb := hK.dist_le_mul (x := (t,z)) ⟨ht', hz⟩ (y := (t,y)) ⟨ht',hy⟩
      simpa [Prod.dist_eq] using! hb
    · intro z _
      have hs := (smooth h).continuous
      fun_prop
    · exact fun t _ z _ => estimate h w t z
    · change (L : ℝ) * max (2 - t₀) (t₀ - -2) ≤ (a : ℝ) - ((0 : ℝ≥0) : ℝ)
      simp only [a, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_zero, sub_zero]
      rw [mul_comm (4 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      exact max_le (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨z,hz,hd⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨z,hz,fun t ht' => (hd _ (Ioo_subset_Icc_self ht')).hasDerivAt
    (Icc_mem_nhds ht'.1 ht'.2)⟩

structure Lines (b c : Coeff) (l : ℝ) (y : ℝ → Plane → ℝ) : Prop where
  init : ∀ w, y 0 w = l
  deriv : ∀ w, ∀ t ∈ times, HasDerivAt (fun s => y s w) (V b c (t,y t w,w)) t
  whole : ContDiff ℝ ∞ (y 1)

lemma lines (l : ℝ) : ∃ y, Lines b c l y := by
  have hall (s x : ℝ) (w : Plane) : ∃ z : ℝ → ℝ, s ∈ times → z s = x ∧
      ∀ t ∈ times, HasDerivAt z (V b c (t,z t,w)) t := by
    by_cases hs : s ∈ times
    · obtain ⟨z,hz⟩ := solution h w hs x
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0, fun hm => (hs hm).elim⟩
  choose z hz using hall
  let Φ := fun t s x w => z s x w t
  have hΦ := contDiffOn_flow_of_hasDerivAt (n := ∞) (by simp) le_rfl (Φ := Φ)
    (U := univ) (W_x := univ) (W_p := univ) (a := -2) (b := 2)
    isOpen_univ (smooth h).contDiffOn isOpen_univ isOpen_univ
    (fun _ _ _ _ => mem_univ _) (fun hs _ _ => (hz _ _ _ hs).1)
    (fun ht hs _ _ => (hz _ _ _ hs).2 _ ht)
  have h0 : (0 : ℝ) ∈ times := by norm_num [times]
  have h1 : (1 : ℝ) ∈ times := by norm_num [times]
  refine ⟨fun t w => Φ t 0 l w, fun w => (hz 0 l w h0).1,
    fun w => (hz 0 l w h0).2, ?_⟩
  have hs : ContDiff ℝ ∞ (fun w : Plane => ((1:ℝ),(0:ℝ),l,w)) := by fun_prop
  exact contDiffOn_univ.mp (hΦ.comp hs.contDiffOn
    (fun _ _ => ⟨h1,h0,mem_univ _,mem_univ _⟩))

variable {y : ℝ → Plane → ℝ} {l : ℝ} (hy : Lines b c l y)
include hy

lemma scale (w : Plane) {r : ℝ} (hr : r ∈ Ioo (-(5/4)) (5/4)) :
    y 1 (r • w) = y r w := by
  let v := fun p : ℝ × ℝ => V b c (p.1,p.2,r • w)
  have hs : ContDiffOn ℝ 1 v univ := by
    have hv : ContDiff ℝ 1 (V b c) := (smooth h).of_le (by simp)
    unfold v
    fun_prop
  have ht {t : ℝ} (ht : t ∈ Ioo (-(5/4)) (5/4)) : t ∈ times :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : EqOn (fun t => y t (r • w)) (fun t => y (r*t) w) (Ioo (-(5/4)) (5/4)) := by
    refine eqOn_of_hasDerivAt_Ioo isOpen_univ hs (t₀ := 0) (by norm_num)
      (fun t ht' => ⟨hy.deriv _ t (ht ht'), mem_univ _⟩) ?_ ?_
    · intro t ht'
      have hrt : r*t ∈ times := by
        have hk : |r*t| < 2 := by
          rw [abs_mul]
          exact (mul_lt_mul' (abs_lt.mpr hr).le (abs_lt.mpr ht')
            (abs_nonneg _) (by norm_num)).trans (by norm_num)
        exact abs_lt.mp hk
      refine ⟨?_,mem_univ _⟩
      have hd := (hy.deriv w (r*t) hrt).comp t ((hasDerivAt_id' t).const_mul r)
      refine hd.congr_deriv ?_
      simp only [v,V,smul_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      rw [mul_comm t r]
      ring
    · simp only [mul_zero,hy.init]
  simpa using he (show (1:ℝ) ∈ Ioo (-(5/4)) (5/4) by norm_num)

lemma radial (w : Plane) (t : ℝ) (ht : t ∈ Ioo (-(5/4)) (5/4)) :
    fderiv ℝ (y 1) (t • w) w = w.1 * b (t • w, y 1 (t • w)) +
      w.2 * c (t • w, y 1 (t • w)) := by
  have he : (fun r : ℝ => y 1 (r • w)) =ᶠ[𝓝 t] fun r => y r w :=
    (isOpen_Ioo.eventually_mem ht).mono (fun _ hi => scale h hy w hi)
  have hw : HasDerivAt (fun r : ℝ => r • w) w t := by
    simpa using (hasDerivAt_id' t).smul_const w
  have hd := (hy.whole.differentiable (by simp) (t • w)).hasFDerivAt.comp_hasDerivAt t hw
  have ht' : t ∈ times := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [scale h hy w ht]
  exact (hd.congr_of_eventuallyEq he.symm).unique (hy.deriv w t ht')

structure Lift (b c : Coeff) (l : ℝ) (Z : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Z
  bound : ∀ w : Plane, |Z w - l| ≤ (|w.1| + |w.2|)/8
  origin : ∀ w : Plane, fderiv ℝ Z 0 w = w.1 * b (0,Z 0) + w.2 * c (0,Z 0)
  direction : ∀ w : Plane, fderiv ℝ Z w w = w.1 * b (w,Z w) + w.2 * c (w,Z w)

omit hy in
theorem exists_lift (l : ℝ) : ∃ Z, Lift b c l Z := by
  obtain ⟨y,hy⟩ := lines h l
  refine ⟨y 1, hy.whole, ?_, ?_, ?_⟩
  · intro w
    have ht {t : ℝ} (ht : t ∈ Icc 0 1) : t ∈ times :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => y t w) (f' := fun t => V b c (t,y t w,w))
      (fun t hs => (hy.deriv w t (ht hs)).hasDerivWithinAt)
      (fun t _ => estimate h w t (y t w))
    simpa [hy.init] using hm
  · intro w
    simpa using radial h hy w 0 (by norm_num)
  · intro w
    simpa using radial h hy w 1 (by norm_num)

end Radial
end TruthMines.Results.WeakStationaryEnd
