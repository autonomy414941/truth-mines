module

public import TruthMines.Results.WilsonSlabOverlap.Commutator
public import TruthMines.Results.WilsonSlabOverlap.SmallBall

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

/-- At least one imaginary axis gives a small total squared commutator. -/
def weakPair (a : ℝ) (x y : ℍ) : Prop :=
  ∃ w : ℍ, w.re = 0 ∧ ‖w‖ = 1 ∧
    ‖bracket w x‖ ^ 2 + ‖bracket w y‖ ^ 2 < a ^ 2

def weakSide (a : ℝ) (x y : ℍ) : Prop := weakPair a x y ∧ ‖x‖ ≤ ‖y‖

theorem weak_or {a : ℝ} {x y : ℍ} (h : weakPair a x y) :
    weakSide a x y ∨ weakSide a y x := by
  rcases le_total ‖x‖ ‖y‖ with h' | h'
  · exact Or.inl ⟨h,h'⟩
  · obtain ⟨w,hw,hn,he⟩ := h
    exact Or.inr ⟨⟨w,hw,hn,by rwa [add_comm]⟩,h'⟩

theorem weak_strip {a : ℝ} {x y d : ℍ} (ha : 0 ≤ a)
    (hx : x.re = 0) (hy : y.re = 0)
    (hd : ‖d‖ = 1) (ho : ⟪d,y⟫ = 0) (h : weakSide a x y) : |⟪d,x⟫| ≤ a := by
  obtain ⟨⟨w,hw,hn,hb⟩,hle⟩ := h
  have h₁ := (mul_le_mul_of_nonneg_right hle (abs_nonneg ⟪d,w⟫)).trans
    (perpendicular_le hw hy hn hd ho)
  refine (projection_le hw hx hn hd).trans ?_
  nlinarith [sq_nonneg (‖bracket w x‖ - ‖bracket w y‖)]

theorem weak_open {Ω : Type} [TopologicalSpace Ω] {X Y : Ω → ℍ}
    (hx : Continuous X) (hy : Continuous Y) (a : ℝ) :
    IsOpen {p | weakPair a (X p) (Y p)} := by
  rw [show {p | weakPair a (X p) (Y p)} =
      ⋃ w : ℍ, ⋃ (_ : w.re = 0), ⋃ (_ : ‖w‖ = 1),
        {p | ‖bracket w (X p)‖ ^ 2 + ‖bracket w (Y p)‖ ^ 2 < a ^ 2} by ext; simp [weakPair,and_left_comm]]
  refine isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_iUnion fun _ => ?_
  refine isOpen_lt ?_ continuous_const
  unfold bracket
  fun_prop

theorem weak_measurable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {X Y : Ω → ℍ} (hx : Continuous X) (hy : Continuous Y) (a : ℝ) :
    MeasurableSet {p | weakSide a (X p) (Y p)} :=
  (weak_open hx hy a).measurableSet.inter (measurableSet_le hx.norm.measurable hy.norm.measurable)

variable {n M : ℕ} [NeZero n]

/-- Unfreeze only the first edge in one of two lower plaquettes.
All other factors and the comparison vector can depend on the exterior. -/
theorem weak_peels (hn : 2 ≤ n) (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t) (e : Edge n)
    {X Y : Field n → ℍ} (hx : Continuous X) (hy : Continuous Y)
    (hy0 : ∀ W, (Y W).re = 0)
    (h : ∀ U, ∃ p r : G, ∀ W, Off {e} W U →
      X W = (quat (p * W e * r)).im ∧ Y W = Y U) :
    Peels (t^2) (6 * Real.exp 6 / M) {e} {W | weakSide (level M / t) (X W) (Y W)} := by
  refine strip_peels hn hM ht e (weak_measurable hx hy _) fun U => ?_
  obtain ⟨p,r,h⟩ := h U
  obtain ⟨d,hd,hd',ho⟩ := perpendicular (Y U)
  refine ⟨quat r * star d * quat p, by simp [norm_mul,hd'],fun W hW hb => ?_⟩
  obtain ⟨h₁,h₂⟩ := h W hW
  have hn' : 0 ≤ level M / t := by
    have : 0 < t := by linarith
    unfold level
    positivity
  have h₀ : (X W).re = 0 := by simp [h₁]
  have hh := weak_strip hn' h₀ (hy0 W) hd' (by rw [h₂,ho]) hb
  have he : ⟪d,X W⟫ = (quat (W e) * (quat r * star d * quat p)).re := by
    rw [h₁,real_inner_comm,Quaternion.inner_def]
    have im (x : ℍ) : (x.im * star d).re = (x * star d).re := by simp [hd]
    rw [im,quat_mul,quat_mul,show quat p * quat (W e) * quat r * star d =
      quat p * (quat (W e) * (quat r * star d)) by simp [mul_assoc],re_swap,mul_assoc]
  rwa [he] at hh

end TruthMines.Results.WilsonSlabOverlap
