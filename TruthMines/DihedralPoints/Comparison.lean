import TruthMines.DihedralPoints.Light

/-!
# Comparing each large block with its own auxiliary height

This summation step needs only two bounds on finite subfamilies. The
first comes from the fixed-label count, the second from the abc estimate.
-/

open Finset SquarefulTriples Real

noncomputable section

namespace DihedralPoints

structure Comparison (m : ℝ → Form → ℝ) (a : Form → ℝ) (L C η τ : ℝ) : Prop where
  pos : ∀ T f, 0 ≤ m T f
  main : ∀ f, 0 ≤ a f
  hL : 0 < L
  hC : 0 < C
  hη : 0 < η
  hτ : τ ≤ 1
  small : ∀ {T : ℝ} {S : Finset Form}, 1 ≤ T → (∀ f ∈ S, (f.weight : ℝ) ≤ T) →
    ∑ f ∈ S, |m T f - a f| ≤ L / T
  large : ∀ T D : ℝ, 1 ≤ T → 1 ≤ D → ∀ S : Finset Form, (∀ f ∈ S, D ≤ f.weight) →
    ∑ f ∈ S, m T f ≤ C * T^η / D^τ

namespace Comparison

variable {m : ℝ → Form → ℝ} {a : Form → ℝ} {L C T D σ η τ : ℝ} {S : Finset Form}
  (h : Comparison m a L C η τ)

include h

lemma block (hT : 1 ≤ T) (hD : T ≤ D) (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2*D) :
    ∑ f ∈ S, |m T f - a f| ≤ (2*C + L) * (2*D)^η / D^τ := by
  have hd := hT.trans hD
  have ht : 1 ≤ 2*D := by linarith
  have hu : D^τ ≤ 2*D :=
    (Real.rpow_le_rpow_of_exponent_le hd h.hτ).trans (by rw [Real.rpow_one]; linarith)
  have he := le_mul_of_one_le_right h.hL.le (Real.one_le_rpow ht h.hη.le)
  have hp := h.hC
  have hη := h.hη
  have hd' := zero_lt_one.trans_le hd
  have hl (f) (hf : f ∈ S) := (hS f hf).1
  have h₁ : ∑ f ∈ S, m T f ≤ C * (2*D)^η / D^τ :=
    (h.large T D hT hd S hl).trans (by gcongr; linarith)
  have h₂ := h.large (2*D) D ht hd S hl
  have h₃ : ∑ f ∈ S, |m (2*D) f - a f| ≤ L * (2*D)^η / D^τ := by
    refine (h.small ht (fun f hf => (hS f hf).2)).trans ?_
    have hL := h.hL
    gcongr
  have hh : ∑ f ∈ S, |m T f - a f| ≤
      ∑ f ∈ S, (m T f + m (2*D) f + |m (2*D) f - a f|) := by
    apply sum_le_sum
    intro f _
    have ha := h.pos T f
    have hb := h.pos (2*D) f
    have hc := h.main f
    have h₄ := neg_le_abs (m (2*D) f - a f)
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib,sum_add_distrib] at hh
  exact hh.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

omit h in
lemma weight (hσ : 0 ≤ σ) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ D) :
    ∑ f ∈ S, (f.weight : ℝ)^σ * |m T f - a f| ≤ D^σ * ∑ f ∈ S, |m T f - a f| := by
  rw [mul_sum]
  exact sum_le_sum (fun f hf =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hS f hf) hσ) (abs_nonneg _))

lemma weighted_block (hσ : 0 ≤ σ)
    (hT : 1 ≤ T) (hD : T ≤ D) (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2*D) :
    ∑ f ∈ S, (f.weight : ℝ)^σ * |m T f - a f| ≤ (2*C + L) * 2^(σ+η) * D^(σ+η-τ) := by
  have hd := zero_lt_one.trans_le (hT.trans hD)
  refine (weight hσ (fun f hf => (hS f hf).2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.block hT hD hS)
    (by positivity : 0 ≤ (2*D)^σ)).trans_eq ?_
  rw [Real.rpow_sub hd,Real.rpow_add hd,Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
  ring

end Comparison

end DihedralPoints
