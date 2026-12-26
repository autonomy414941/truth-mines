module

public import TruthMines.Results.DyadicFractions.Rank

/-!
# Primitive coordinates of a polynomial vector

Extract the common divisor using the principal ideal property.
Bézout coefficients allow common divisibility to be detected without
choosing any factorization, even after a substitution.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open Polynomial

variable {V K : Type} [Fintype V] [Field K] {P Q : V → K[X]}

def SpansUnit (P : V → K[X]) := ∃ c : V → K[X], ∑ v, c v * P v = 1

theorem primitive_exists (hn : ∃ v, P v ≠ 0) :
    ∃ (Q : V → K[X]) (d : K[X]), d ≠ 0 ∧ SpansUnit Q ∧ ∀ v, P v = d * Q v := by
  obtain ⟨d,hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range P))
  change Ideal.span (Set.range P) = Ideal.span {d} at hd
  have hm (v : V) : d ∣ P v := by
    rw [← Ideal.mem_span_singleton,← hd]
    exact Ideal.subset_span (Set.mem_range_self v)
  choose Q hQ using hm
  obtain ⟨v,hv⟩ := hn
  have hd' : d ≠ 0 := left_ne_zero_of_mul (hQ v ▸ hv : d * Q v ≠ 0)
  refine ⟨Q,d,hd',?_,hQ⟩
  have hg : d ∈ Ideal.span (Set.range P) := by
    rw [hd,Ideal.mem_span_singleton]
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
  refine ⟨c,mul_left_cancel₀ hd' ?_⟩
  simpa only [hQ,mul_left_comm (c _) d,← mul_sum,mul_one] using hc

theorem SpansUnit.some (h : SpansUnit P) (x : K) : ∃ i, (P i).eval x ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  have he := congrArg (eval x) hc
  rw [eval_finsetSum,eval_one] at he
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  rw [eval_mul] at hi
  exact ⟨i,right_ne_zero_of_mul hi⟩

theorem SpansUnit.map (h : SpansUnit P) (f : K[X] →+* K[X]) : SpansUnit (fun v => f (P v)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun v => f (c v),by simpa only [map_sum,map_mul,map_one] using congrArg f hc⟩

theorem SpansUnit.dvd (h : SpansUnit P) {a b : K[X]} (he : ∀ v, a ∣ b * P v) :
    a ∣ b := by
  obtain ⟨c,hc⟩ := h
  rw [← mul_one b,← hc,mul_sum]
  exact Finset.dvd_sum fun v _ => by
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (he v) _

theorem SpansUnit.degree (h : SpansUnit P) {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ v, a * Q v = b * P v) (v : V) :
    (P v).natDegree ≤ (Q v).natDegree := by
  obtain ⟨d,hd⟩ := h.dvd (a := a) (b := b) fun i => ⟨Q i,(he i).symm⟩
  by_cases hv : Q v = 0
  · have hh : P v = 0 := (mul_eq_zero.mp (by rw [← he,hv,mul_zero] : b * P v = 0)).resolve_left hb
    simp [hh]
  refine natDegree_le_of_dvd ⟨d, mul_left_cancel₀ ha ?_⟩ hv
  rw [he,hd,mul_assoc,mul_comm d]

theorem remove_power {N : ℕ} (h : ∀ d : K[X], (∀ v, d ∣ P v) → d ∣ X^N) :
    ∃ (Q : V → K[X]) (m : ℕ), SpansUnit Q ∧ ∀ v, P v = X^m * Q v := by
  have hn : ∃ v, P v ≠ 0 := by
    by_contra! hz
    have := h 0 (fun v => by simp [hz])
    exact pow_ne_zero N X_ne_zero (zero_dvd_iff.mp this)
  obtain ⟨Q,d,_,hu,hq⟩ := primitive_exists hn
  obtain ⟨m,_,hm⟩ := (dvd_prime_pow prime_X N).mp (h d fun v => ⟨Q v,hq v⟩)
  obtain ⟨u,he⟩ := hm.symm
  refine ⟨fun v => u.val * Q v,m,?_,fun v => by rw [← mul_assoc,he,hq]⟩
  obtain ⟨c,hc⟩ := hu
  refine ⟨fun v => (↑u⁻¹ : K[X]) * c v,?_⟩
  convert hc using 1
  refine sum_congr rfl fun v _ => ?_
  rw [mul_mul_mul_comm,Units.inv_mul,one_mul]

end TruthMines.DyadicFractions
