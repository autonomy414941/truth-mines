module

public import TruthMines.Results.MixedSlicing.Testing

/-!
# Splitting the angular error between two Lipschitz estimates
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma combine {u v z M N w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ u+v)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hm : z ≤ M*w) (hn : z ≤ N*w) :
    z ≤ M*u + N*v := by
  rcases le_total M N with h|h
  · refine (hm.trans (mul_le_mul_of_nonneg_left hw hM)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h hv)
  refine (hn.trans (mul_le_mul_of_nonneg_left hw hN)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h hu) le_rfl

lemma split_integral {X : Type*} [MeasurableSpace X] {ρ : Measure X} {M N : ℝ}
    {u v w E z : X → ℝ} (hz : Integrable z ρ) (hE : Integrable E ρ) (h0 : ∀ x, 0 ≤ E x)
    (hu : Integrable u ρ) (hv : Integrable (fun x => v x ^ 2) ρ) (hu0 : ∀ x, 0 ≤ u x)
    (hv0 : ∀ x, 0 ≤ v x) (hw : ∀ x, w x ≤ u x + v x)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hm : ∀ x, |z x| ≤ M * w x)
    (hn : ∀ x, |z x| ≤ N * √(E x) * w x) :
    |∫ x, z x ∂ρ| ≤ M * (∫ x, u x ∂ρ) +
      N * √(∫ x, E x ∂ρ) * √(∫ x, v x ^ 2 ∂ρ) := by
  have ha := roots h0 (fun x => sq_nonneg (v x)) hE hv
  simp only [Real.sqrt_sq (hv0 _)] at ha
  obtain ⟨hi,hj⟩ := ha
  refine (abs_integral_le_integral_abs ..).trans
    ((integral_mono hz.abs ((hu.const_mul M).add (hi.const_mul N)) (fun x => ?_)).trans ?_)
  · simp only [← mul_assoc]
    exact combine (hu0 x) (hv0 x) (hw x) hM (by positivity) (hm x) (hn x)
  simp only [Pi.add_apply]
  rw [integral_add (hu.const_mul M) (hi.const_mul N),integral_const_mul,
    integral_const_mul,mul_assoc N]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hN)

variable [NeZero d]

structure Partition (μ ν : Measure (Space d)) (u v : Orth d → ℝ) : Prop where
  large : Integrable u (orthHaar d)
  small : Integrable (fun g => v g^2) (orthHaar d)
  left : ∀ g, 0 ≤ u g
  right : ∀ g, 0 ≤ v g
  sum : ∀ g, line μ ν (axis g) ≤ u g + v g

variable {u v : Orth d → ℝ}

lemma split_difference (hμ : First μ) (hν : First ν) (ha : 0 ≤ a)
    (h : Partition μ ν u v) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ {e}, ‖e‖ = 1 → LipschitzTest (beam F G e) B)
    (hc : ∀ {e}, ‖e‖ = 1 → LipschitzTest (beam F G e) (C * √(rayEnergy (d-1) (𝓕 G) e))) :
    |∫ g, difference μ ν a F G (axis g) ∂orthHaar d| ≤
      B * a * (∫ g, u g ∂orthHaar d) + C * a *
        √(∫ g, rayEnergy (d-1) (𝓕 G) (axis g) ∂orthHaar d) * √(∫ g, v g^2 ∂orthHaar d) := by
  refine split_integral
    ((polar_observation (dilation μ a) F G).1.sub (polar_observation (dilation ν a) F G).1)
    (polar_energy G).1 (fun _ => rayEnergy_nn ..) h.large h.small h.left h.right h.sum
    (by positivity) (by positivity)
    (fun g => difference_le hμ hν (axis_norm g) ha hB (hb (axis_norm g))) (fun g => ?_)
  rw [mul_right_comm C a]
  exact difference_le hμ hν (axis_norm g) ha (by positivity) (hc (axis_norm g))

end TruthMines.MixedSlicing
