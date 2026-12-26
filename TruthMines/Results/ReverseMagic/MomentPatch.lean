module

public import TruthMines.Results.ReverseMagic.MomentFlow
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression to the local vacuum in the moment estimate

The projection onto the distinguished inputs of a patch gives the same
first and second moments there as on the full product vector. This module
uses exactly these compression conditions. A complex Hilbert space may
be viewed as a real Hilbert space for all these estimates.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Moment

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι]

/-- Exact local data used by the estimate. The first two identities concern
the measurement restricted to the subspace with a clean patch. -/
structure Patch (A P : EndR E) (v : E) : Prop where
  first : ∀ u, inner ℝ (P u) (A (P u)) = inner ℝ v (A v) * ‖P u‖^2
  second : ∀ u, ‖A (P u)‖^2 = ‖A v‖^2 * ‖P u‖^2
  balance : ∀ u, ‖P u‖^2 + ‖u - P u‖^2 = ‖u‖^2
  symmetric : ∀ u w, inner ℝ u (A w) = inner ℝ (A u) w
  contract : ‖A‖ ≤ 1

namespace Patch

variable {A P : EndR E} {v : E}

theorem bound (p : Patch A P v) (u : E) : ‖A u‖ ≤ ‖u‖ :=
  (A.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right p.contract (norm_nonneg u))

theorem clean (p : Patch A P v) (u : E) : ‖A (P u)‖ ≤ ‖A v‖ * ‖u‖ := by
  have e := mul_le_mul_of_nonneg_left
    (show ‖P u‖^2 ≤ ‖u‖^2 by linarith [p.balance u, sq_nonneg ‖u-P u‖])
    (sq_nonneg ‖A v‖)
  have h : ‖A (P u)‖^2 ≤ (‖A v‖ * ‖u‖)^2 := by
    rw [p.second, mul_pow]
    exact e
  nlinarith only [h, norm_nonneg (A (P u)), mul_nonneg (norm_nonneg (A v)) (norm_nonneg u)]

theorem local_sq (p : Patch A P v) (u : E) :
    ‖A u‖^2 ≤ 6/5 * (‖A v‖^2 * ‖u‖^2) + 6 * ‖u - P u‖^2 := by
  have h : ‖A u‖ ≤ ‖A v‖ * ‖u‖ + ‖u - P u‖ := by
    apply (norm_le_norm_sub_add (A u) (A (P u))).trans
    rw [← map_sub, add_comm]
    exact add_le_add (p.clean u) (p.bound _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖A v‖ * ‖u‖ - 5 * ‖u - P u‖)]

theorem local_mean (p : Patch A P v) (hv : ‖v‖ = 1) (u : E) :
    inner ℝ u (A u) - inner ℝ v (A v) * ‖u‖^2 ≤
      2 * (‖A v‖ * ‖u‖) * ‖u - P u‖ + 2 * ‖u - P u‖^2 := by
  let x := u - P u
  have hvc : -1 ≤ inner ℝ v (A v) := by
    have h := norm_inner_le_norm (𝕜 := ℝ) v (A v)
    rw [Real.norm_eq_abs, hv, one_mul] at h
    linarith [p.bound v, (abs_le.mp h).1]
  have h₁ : inner ℝ x (A x) ≤ ‖x‖^2 := by
    have h := norm_inner_le_norm (𝕜 := ℝ) x (A x)
    rw [Real.norm_eq_abs] at h
    linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left (p.bound x) (norm_nonneg x)]
  have h₂ : inner ℝ x (A (P u)) ≤ ‖A v‖ * ‖u‖ * ‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) x (A (P u))
    rw [Real.norm_eq_abs] at h
    linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left (p.clean u) (norm_nonneg x)]
  have e : inner ℝ u (A u) =
      inner ℝ x (A x) + 2 * inner ℝ x (A (P u)) + inner ℝ (P u) (A (P u)) := by
    have he : x + P u = u := sub_add_cancel _ _
    calc
      _ = inner ℝ (x + P u) (A (x + P u)) := by rw [he]
      _ = _ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, p.symmetric (P u) x,
          real_inner_comm x (A (P u))]
        ring
  rw [e, p.first, ← p.balance u]
  change inner ℝ x (A x) + 2 * inner ℝ x (A (P u)) + inner ℝ v (A v) * ‖P u‖ ^ 2 -
    inner ℝ v (A v) * (‖P u‖ ^ 2 + ‖x‖ ^ 2) ≤
    2 * (‖A v‖ * ‖u‖) * ‖x‖ + 2 * ‖x‖ ^ 2
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hvc (sq_nonneg ‖x‖)]

end Patch

theorem leakage_scalar (b μ a z : ℝ) (hb : 0 ≤ b) (hμ : 0 ≤ μ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/100)
    (ha : a ≤ 6/5 * μ + 6 * b) (hleak : b ≤ 64 * z^2 * a) :
    b ≤ 81 * z^2 * μ := by
  have hsmall : z^2 ≤ (1/100:ℝ)^2 := pow_le_pow_left₀ hz hz' 2
  linarith only [hleak, mul_le_mul_of_nonneg_left ha (sq_nonneg z),
    mul_le_mul_of_nonneg_right hsmall hb, mul_nonneg (sq_nonneg z) hμ]

theorem local_sum (A P : ι → EndR E) (v u : E) (hv : ‖v‖ = 1)
    (hp : ∀ i, Patch (A i) (P i) v) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/100)
    (hleak : (∑ i, ‖u - P i u‖^2) ≤ 64 * z^2 * ∑ i, ‖A i u‖^2) :
    inner ℝ u ((∑ i, A i) u) - inner ℝ v ((∑ i, A i) v) * ‖u‖^2 ≤
      20 * z * ((∑ i, ‖A i v‖^2) * ‖u‖^2) := by
  let b := ∑ i, ‖u - P i u‖^2
  let μ := (∑ i, ‖A i v‖^2) * ‖u‖^2
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hsq := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).local_sq u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hsq
  have hb := leakage_scalar b μ _ z (by unfold b; positivity) hμ hz hz' hsq hleak
  let d := ∑ i, (‖A i v‖ * ‖u‖) * ‖u - P i u‖
  have hcs : d^2 ≤ μ * b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖A i v‖ * ‖u‖) (fun i => ‖u - P i u‖)
    simp only [mul_pow, ← Finset.sum_mul] at h
    exact h
  have hd : d ≤ 9*z*μ := by
    have h : d^2 ≤ (9*z*μ)^2 := by
      linarith only [hcs, mul_le_mul_of_nonneg_left hb hμ]
    nlinarith only [h, show 0 ≤ 9*z*μ by positivity]
  have hmean := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).local_mean hv u
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    mul_assoc (2:ℝ), ← Finset.mul_sum] at hmean
  rw [sum_apply, sum_apply, inner_sum, inner_sum]
  have hsm := mul_le_mul_of_nonneg_right hz' (mul_nonneg hz hμ)
  have hnn := mul_nonneg hz hμ
  unfold d b μ at *
  linarith only [hmean, hd, hb, hsm, hnn]

end TruthMines.Results.ReverseMagic.Moment
