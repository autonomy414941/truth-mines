module

public import TruthMines.Results.TwoPoint.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Two cones covering a strip, and the part with no narrow chord -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

def Pure (E : Set Plane) :=
  ∀ (m : ℝ) (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f → volume (graph m f ⁻¹' E) = 0

def narrow (p q : Plane) (m δ : ℝ) := |level m q - level m p| < δ/8 * |q.1-p.1|

def active (A : Set Plane) (m δ : ℝ) := {p ∈ A | ∃ q ∈ A, narrow p q m δ}

variable {A : Set Plane} {B : ℝ}

theorem inactive_null (h : Pure E) (ha : A ⊆ E) (m : ℝ) (hδ : 0 < δ) :
    volume (level m '' (A \ active A m δ)) = 0 := by
  let T := A \ active A m δ
  let f := fun b => (Function.invFunOn (level m) T b).1
  have hn (p : Plane) (hp : p ∈ T) (q : Plane) (hq : q ∈ T) :
      δ/8 * |p.1-q.1| ≤ |level m p - level m q| :=
    le_of_not_gt fun hh => hq.2 ⟨hq.1,p,hp.1,hh⟩
  have hf : LipschitzOnWith ⟨8/δ,by positivity⟩ f (level m '' T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    obtain ⟨hp,he⟩ := Function.invFunOn_pos ha
    obtain ⟨hq,he'⟩ := Function.invFunOn_pos hb
    have hh := hn _ hp _ hq
    rw [he, he'] at hh
    rw [Real.dist_eq, Real.dist_eq]
    change |f a - f b| ≤ (8/δ) * |a-b|
    change δ/8 * |f a - f b| ≤ |a-b| at hh
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  obtain ⟨g,hg,he⟩ := hf.extend_real
  refine measure_mono_null ?_ (h m _ g hg)
  intro b hb
  obtain ⟨hp,he'⟩ := Function.invFunOn_pos hb
  let p := Function.invFunOn (level m) T b
  have hv : level m p = b := he'
  have hg' : g b = p.1 := (he hb).symm
  have heq : graph m g b = p := by
    unfold graph
    rw [hg']
    exact Prod.ext rfl (by change b + m * p.1 = p.2; unfold level at hv; linarith)
  rw [mem_preimage, heq]
  exact ha hp.1

theorem long_chord (hb : ∀ p ∈ A, |p.1| ≤ B) (hp : p ∈ active A m δ) :
    ∃ q ∈ A, narrow p q m δ ∧ 0 < |q.1-p.1| ∧ |q.1-p.1| ≤ 2*B ∧
      ∀ z ∈ A, narrow p z m δ → |z.1-p.1| ≤ 2*|q.1-p.1| := by
  let D := (fun z : Plane => |z.1-p.1|) '' {z ∈ A | narrow p z m δ}
  have hh (q : Plane) (hq : q ∈ A) : |q.1-p.1| ≤ 2*B :=
    (abs_sub _ _).trans (by linarith [hb p hp.1, hb q hq])
  have hd : BddAbove D := ⟨2*B, by rintro _ ⟨q,hq,rfl⟩; exact hh q hq.1⟩
  obtain ⟨w,hw,hn⟩ := hp.2
  have hw' : 0 < |w.1-p.1| := abs_pos.mpr fun he => by
    unfold narrow at hn
    rw [he, abs_zero, mul_zero] at hn
    exact (abs_nonneg _).not_gt hn
  have hwD : |w.1-p.1| ∈ D := ⟨w,⟨hw,hn⟩,rfl⟩
  have hpos := hw'.trans_le (le_csSup hd hwD)
  obtain ⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,hg⟩ := exists_lt_of_lt_csSup ⟨_,hwD⟩
    (show sSup D / 2 < sSup D by linarith)
  exact ⟨q,hq,hq',by linarith,hh q hq,fun z hz hzn =>
    (le_csSup hd (show |z.1-p.1| ∈ D from ⟨z,⟨hz,hzn⟩,rfl⟩)).trans (by linarith)⟩

theorem two_cones (ha : A ⊆ E) (hδ : 0 < δ) (hn : narrow p q m δ)
    (hr : 0 < r) (he : |q.1-p.1| = r)
    (hmax : ∀ z ∈ A, narrow p z m δ → |z.1-p.1| ≤ 2*r) :
    A ∩ level m ⁻¹' ball (level m p) (4*(δ*r/64)) ⊆
      wedge E p m δ (4*r) ∪ wedge E q m δ (4*r) := by
  rintro z ⟨hz,hs⟩
  rw [mem_preimage, mem_ball, Real.dist_eq] at hs
  unfold narrow at hn
  rw [he] at hn
  have hpos := mul_pos hδ hr
  have hu : |z.1-p.1| ≤ 2*r := by
    by_contra! h
    have hh : narrow p z m δ := by
      unfold narrow
      linarith [mul_lt_mul_of_pos_left h hδ]
    exact h.not_ge (hmax z hz hh)
  by_cases hx : r/2 ≤ |z.1-p.1|
  · exact .inl ⟨ha hz,by linarith [mul_le_mul_of_nonneg_left hx hδ.le],by linarith⟩
  · have h₁ := abs_sub_le q.1 z.1 p.1
    rw [he, abs_sub_comm q.1] at h₁
    have h₂ := abs_sub_le z.1 p.1 q.1
    rw [abs_sub_comm p.1, he] at h₂
    have h₃ := abs_sub_le (level m z) (level m p) (level m q)
    rw [abs_sub_comm (level m p)] at h₃
    have h₄ : r/2 ≤ |z.1-q.1| := by linarith
    exact .inr ⟨ha hz,by linarith [mul_le_mul_of_nonneg_left h₄ hδ.le],by linarith⟩

end Projection

end TruthMines.Results.TwoPoint
