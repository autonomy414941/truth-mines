module

public import TruthMines.Results.SandglassCoupling.Preserve

/-!
# Entropy cost of perturbing a doubly stochastic kernel

Suppose R(z,w)=K(z,w)D(z,w) for a Markov kernel R and a doubly
stochastic K. The entropy loss in applying R is bounded by the
expectation of D−1 under the actual transition. This estimate only
uses the column sums of K and remains valid when probabilities vanish.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω : Type} [Fintype Ω]

private theorem weighted_log {a b k d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (he : r = k * d) (hp : 0 < a → 0 < r → 0 < b) :
    a * r * (-log a + log b) ≤ k*b - a*r + a*r*(d-1) := by
  rcases ha.eq_or_lt with hz | ha
  · simpa [← hz] using mul_nonneg hk hb
  rcases hr.eq_or_lt with hz | hr
  · simpa [← hz] using mul_nonneg hk hb
  have hb' := hp ha hr
  have hd : 0 < d := pos_of_mul_pos_right (he ▸ hr : 0 < k*d) hk
  have hl := log_le_sub_one_of_pos (div_pos hb' (mul_pos ha hd))
  rw [log_div hb'.ne' (mul_pos ha hd).ne',log_mul ha.ne' hd.ne'] at hl
  have ht := mul_le_mul_of_nonneg_left hl (mul_pos ha hr).le
  rw [mul_sub,mul_sub,mul_one,show a*r*(b/(a*d)) = k*b by rw [he]; field_simp] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hd) (mul_pos ha hr).le]

theorem transport (p : Law Ω) (R : Ω → Law Ω) (K D : Ω → Ω → ℝ)
    (hk : ∀ a b, 0 ≤ K a b) (hc : ∀ b, ∑ a, K a b = 1)
    (he : ∀ a b, (R a).w b = K a b * D a b) :
    p.entropy - (mix p R).entropy ≤ p.mean (fun a ↦ (R a).mean (fun b ↦ D a b - 1)) := by
  let q := mix p R
  have hp (a b : Ω) (ha : 0 < p.w a) (hb : 0 < (R a).w b) : 0 < q.w b :=
    lt_of_lt_of_le (mul_pos ha hb)
      (single_le_sum (f := fun z ↦ p.w z * (R z).w b)
        (fun z _ ↦ mul_nonneg (p.nonneg z) ((R z).nonneg b)) (mem_univ a))
  have hs (a b : Ω) := weighted_log (p.nonneg a) (q.nonneg b) (hk a b)
    ((R a).nonneg b) (he a b) (hp a b)
  have h := sum_le_sum (s := univ) (fun a _ ↦ sum_le_sum (s := univ) (fun b _ ↦ hs a b))
  have hcol : ∑ a, ∑ b, K a b*q.w b = 1 := by
    rw [sum_comm]
    simp only [← sum_mul,hc,one_mul,q.total]
  simp only [mul_add,sum_add_distrib,sum_sub_distrib] at h
  rw [hcol] at h
  have hl (a : Ω) : ∑ b, p.w a*(R a).w b*(-log (p.w a)) = p.w a*(-log (p.w a)) := by
    rw [← sum_mul,← mul_sum,(R a).total,mul_one]
  simp only [hl,← mul_sum (s := univ) (f := (R _).w),Law.total,mul_one] at h
  have hu : ∑ a, ∑ b, p.w a * (R a).w b * log (q.w b) = -q.entropy := by
    rw [sum_comm]
    simp only [← sum_mul,Law.entropy,Law.mean,mul_neg,sum_neg_distrib,neg_neg]
    rfl
  rw [hu] at h
  change p.entropy + -q.entropy ≤ _ at h
  rw [sub_eq_add_neg]
  refine h.trans_eq ?_
  simp only [sub_self,zero_add,Law.mean,mul_sum,← mul_assoc]


end TruthMines.RecoveringSets
