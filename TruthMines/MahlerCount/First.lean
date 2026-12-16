module

public import TruthMines.MahlerCount.Roots

/-!
# Integrality at the first discrepancy
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


def ZeroBelow (n : ℕ) (u : Series) : Prop := ∀ j < n, coeff j u = 0

theorem ZeroBelow.nth {n : ℕ} {u : Series} (h : ZeroBelow n u) (v : Series) :
    coeff n (u * v) = coeff n u * constantCoeff v := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i u * coeff j v), sum_range_succ]
  rw [sum_eq_zero (fun k hk => by rw [h k (mem_range.mp hk), zero_mul])]
  simp

theorem zeroBelow_of_mul {n : ℕ} {u v : Series} (hv : constantCoeff v ≠ 0)
    (h : ZeroBelow n (u*v)) : ZeroBelow n u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hu : ZeroBelow k u := fun j hj => ih j hj (hj.trans hk)
    exact (mul_eq_zero.mp ((hu.nth v).symm.trans (h _ hk))).resolve_right hv

private theorem leading {f g u v : Series} {n : ℕ} (h : ZeroBelow n (f-g))
    (hf : constantCoeff f ≠ 0) (hv : constantCoeff v = 0)
    (hu : f*u = -euler f) (hw : g*v = -euler g) (b : Series) :
    coeff n (b*(u-v)) * constantCoeff f =
    -(coeff n (f-g) * n) * constantCoeff b := by
  have he : (u-v)*f = -euler (f-g) - (f-g)*v := by
    rw [show euler (f-g) = euler f - euler g by simp [euler, mul_sub]]
    linear_combination hu - hw
  have hc : ∀ i, ZeroBelow i (f-g) →
      coeff i ((u-v)*f) = -(coeff i (f-g) * i) := by
    intro i hi
    rw [he, map_sub, map_neg, coeff_euler, hi.nth, hv, mul_zero, sub_zero]
  have h' : ZeroBelow n (u-v) := by
    apply zeroBelow_of_mul hf
    intro j hj
    rw [hc _ (fun k hk => h k (hk.trans hj)), h j hj, zero_mul, neg_zero]
  have hh := hc n h
  rw [h'.nth f] at hh
  rw [mul_comm b, h'.nth, ← hh]
  ring

theorem first_difference {d n : ℕ} {T : ℝ} {p q : Polynomial ℤ}
    (P : RootData d T p) (Q : RootData d T q) (b : Series)
    (hn : n ≤ d) (he : ∀ k < n, p.coeff (d-k) = q.coeff (d-k)) :
    ‖coeff n (b * (powers P.z - powers Q.z))‖ * ‖(p.leadingCoeff : ℂ)‖ =
      |((p.coeff (d-n) - q.coeff (d-n) : ℤ) : ℝ)| * n * ‖constantCoeff b‖ := by
  have h : ZeroBelow n (reciprocal p - reciprocal q) := by
    intro j hj
    rw [map_sub, reciprocal_coeff P.degree (hj.le.trans hn),
      reciprocal_coeff Q.degree (hj.le.trans hn), he j hj, sub_self]
  have hc : constantCoeff (reciprocal p) ≠ 0 := by
    rw [reciprocal_constant]
    exact_mod_cast P.lead
  have hz : constantCoeff (powers Q.z) = 0 := by
    simp [powers, ← coeff_zero_eq_constantCoeff, coeff_moment]
  have hh := congrArg (fun x : ℂ => ‖x‖) (leading h hc hz P.trace_eq Q.trace_eq b)
  rw [reciprocal_constant, map_sub, reciprocal_coeff P.degree hn,
    reciprocal_coeff Q.degree hn, ← Int.cast_sub] at hh
  simpa only [norm_mul, norm_neg, Complex.norm_intCast, Complex.norm_natCast] using hh

theorem initial_index {d : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree = d) (hq : q.natDegree = d)
    (hl : p.leadingCoeff = q.leadingCoeff) (hne : p ≠ q) :
    ∃ n, 0 < n ∧ n ≤ d ∧ p.coeff (d-n) ≠ q.coeff (d-n) ∧
      ∀ k < n, p.coeff (d-k) = q.coeff (d-k) := by
  have hex : ∃ n, n ≤ d ∧ p.coeff (d-n) ≠ q.coeff (d-n) := by
    by_contra! h
    apply hne
    ext i
    by_cases hi : i ≤ d
    · simpa [Nat.sub_sub_self hi] using h (d-i) (Nat.sub_le _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hs.1, hs.2, fun j hj => ?_⟩
  · apply Nat.pos_of_ne_zero
    intro h0
    apply hs.2
    rw [h0, Nat.sub_zero]
    simpa [Polynomial.leadingCoeff, hp, hq] using hl
  · by_contra h
    exact (Nat.not_lt_of_le (Nat.find_min' hex ⟨hj.le.trans hs.1, h⟩)) hj

end TruthMines.MahlerCount
