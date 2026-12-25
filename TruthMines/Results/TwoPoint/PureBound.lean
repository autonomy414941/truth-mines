module

public import TruthMines.Results.TwoPoint.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Small conical densities force small projected length off graphs -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

variable {A : Set Plane} {B : ℝ}

theorem chord_cost (he : MeasurableSet E) (hm : |m| ≤ 1) (ha : A ⊆ E)
    (hk : 0 ≤ K) (hε : 0 < ε) (hδ : 0 < δ)
    (hw : ∀ p ∈ A, ∀ r : ℝ, 0 < r →
      length.restrict E (wedge E p m δ r) ≤ ENNReal.ofReal (5*K*ε*δ*r))
    (hp : p ∈ A) (hq : q ∈ A) (hn : narrow p q m δ) (hr : 0 < r) (heq : |q.1-p.1| = r)
    (hmax : ∀ z ∈ A, narrow p z m δ → |z.1-p.1| ≤ 2*r) :
    volume (level m '' active A m δ ∩ id ⁻¹' ball (level m p) (4*(δ*r/64))) ≤
      ENNReal.ofReal (2560*K*ε) * volume (ball (level m p) (δ*r/64)) := by
  let T := ball (level m p) (4*(δ*r/64))
  have hs : level m '' active A m δ ∩ id ⁻¹' T ⊆ level m '' (A ∩ level m ⁻¹' T) := by
    rintro _ ⟨⟨z,hz,rfl⟩,ht⟩
    exact ⟨z,⟨hz.1,ht⟩,rfl⟩
  have hh := two_cones ha hδ hn hr heq hmax
  refine (measure_mono hs).trans ((image_le_restrict hm he
    (inter_subset_left.trans ha)).trans ?_)
  refine (mul_le_mul_right ((measure_mono hh).trans ((measure_union_le _ _).trans
    (add_le_add (hw p hp _ (by positivity)) (hw q hq _ (by positivity))))) _).trans ?_
  rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by apply le_of_eq; ring)

theorem pure_bound (he : MeasurableSet E) (hu : Pure E) (hm : |m| ≤ 1)
    (hk : 0 ≤ K) (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ p ∈ A, |p.1| ≤ B ∧ |level m p| ≤ B)
    (hg : ∀ p ∈ A, m ∈ good (length.restrict E) E K p)
    (hs : ∀ p ∈ A, volume (exceptional (good (length.restrict E) E K p) m δ) <
      ENNReal.ofReal (ε*δ)) :
    volume (level m '' A) ≤ ENNReal.ofReal (2560*K*ε*(2*(4*B))) := by
  have ha : A ⊆ E := fun p hp => (hg p hp).1.1
  have hw (p : Plane) (hp : p ∈ A) (r : ℝ) (hr : 0 < r) :=
    wedge_bound hk hr hδ (hg p hp) (hs p hp)
  have hc (p : Plane) (hp : p ∈ active A m δ) :=
    long_chord (fun z hz => (hb z hz).1) hp
  choose! Q hQ hn hpos hle hmax using hc
  let R := fun p : Plane => δ * |(Q p).1 - p.1| / 64
  have hR : ∀ p ∈ active A m δ, 0 < R p ∧ R p ≤ 2*B ∧ ball (level m p) (R p) ⊆
      ball (0:ℝ) (4*B) := by
    intro p hp
    have hr := hpos p hp
    have h₀ : R p ≤ 2*B := by
      unfold R
      nlinarith [hle p hp]
    refine ⟨by unfold R; positivity,h₀,?_⟩
    intro b hb'
    have h₁ := (hb p hp.1).2
    have hh := dist_triangle b (level m p) 0
    rw [Real.dist_eq (level m p) 0, sub_zero] at hh
    exact mem_ball.mpr (by linarith [mem_ball.mp hb'])
  have had := interval_bound volume (level m '' active A m δ) id (active A m δ)
    (level m) R hR (fun _ hx => by obtain ⟨p,hp,rfl⟩ := hx; exact ⟨p,hp,rfl⟩)
    (fun p hp => chord_cost he hm ha hk hε hδ hw hp.1 (hQ p hp) (hn p hp)
      (hpos p hp) rfl (hmax p hp))
  rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)] at had
  have hs' : A ⊆ (A \ active A m δ) ∪ active A m δ := by
    intro p hp
    by_cases h : p ∈ active A m δ
    · exact .inr h
    · exact .inl ⟨hp,h⟩
  refine (measure_mono (image_mono hs' (f := level m))).trans ?_
  rw [image_union]
  refine (measure_union_le _ _).trans ?_
  rw [inactive_null hu ha m hδ, zero_add]
  exact had

end Projection

end TruthMines.Results.TwoPoint
