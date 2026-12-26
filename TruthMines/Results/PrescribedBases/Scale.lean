module

public import TruthMines.Results.PrescribedBases.Accuracy
public import TruthMines.Results.FixedOrderBases.Limit

/-! # Fitting a prescribed integer between successive scales -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {q k d g : ℕ}

private lemma progression {C p : ℕ} (hc : 0 < C) (hp : 0 < p) (hd : 0 < d) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ≥ K, d ∣ x ∧ C * x ^ p ≤ n ∧ n < C * (x+d) ^ p := by
  refine ⟨C * (d*K)^p, fun n hn => ?_⟩
  have H : ∃ r : ℕ, n < C * (d*r)^p := by
    refine ⟨n+1, ?_⟩
    exact (Nat.lt_succ_self _).trans_le (((Nat.le_mul_of_pos_left _ hd).trans
      (Nat.le_self_pow hp.ne' _)).trans (Nat.le_mul_of_pos_left _ hc))
  let r := Nat.find H
  have hr : n < C * (d*r)^p := Nat.find_spec H
  have hl : K < r := by
    by_contra! h
    exact hr.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)).trans hn)
  refine ⟨d*(r-1), (show K ≤ r-1 by omega).trans (Nat.le_mul_of_pos_left _ hd),
    dvd_mul_right .., le_of_not_gt (Nat.find_min H (m := r-1) (by change r-1 < r; omega)), ?_⟩
  rwa [← Nat.mul_succ, show (r-1).succ = r by omega]

lemma bracket (hq : 0 < q) (hg : 0 < g) (hd : 0 < d) (k K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ≥ K, d ∣ x ∧
      q * (g * x^(k+1)) ^ dim q k ≤ n ∧ n ≤ q * (g * (x+d)^(k+1)) ^ dim q k := by
  have he (x : ℕ) : q * (g * x^(k+1)) ^ dim q k =
      q * g ^ dim q k * x ^ ((k+1) * dim q k) := by
    rw [mul_pow, pow_mul, mul_assoc]
  obtain ⟨N,hN⟩ := progression (show 0 < q * g ^ dim q k by positivity)
    (show 0 < (k+1)*dim q k by unfold dim; positivity) hd K
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨x,hx,hdiv,h₁,h₂⟩ := hN n hn
  exact ⟨x,hx,hdiv,by rwa [he],by rw [he]; exact h₂.le⟩

lemma compare {t n x y a : ℕ} {u v : ℝ} (hv : 0 < v) (hg : 0 < g)
    (ht : (t + 1 : ℝ) ^ (k+1) ≤ u * g)
    (hxy : u * (y : ℝ) ^ ((k+1) * dim q k) ≤ v * (x : ℝ) ^ ((k+1) * dim q k))
    (hn : q * (g * x ^ (k+1)) ^ dim q k ≤ n)
    (ha : a ^ (k+1) ≤ (t+1) ^ (k+1) * q * copies q k g (y-1) ^ (k+1)) (hy : 0 < y) :
    (a : ℝ) ^ (k+1) ≤ v * n := by
  have h₁ : (a : ℝ) ^ (k+1) ≤
      (t+1 : ℝ) ^ (k+1) * q * (copies q k g (y-1) : ℝ) ^ (k+1) := by exact_mod_cast ha
  have h₂ : (q : ℝ) * (g * (x : ℝ) ^ (k+1)) ^ dim q k ≤ n := by exact_mod_cast hn
  have h₃ : (g : ℝ) * (copies q k g (y-1) : ℝ) ^ (k+1) =
      (g * (y : ℝ) ^ (k+1)) ^ dim q k := by
    have hh := copies_power q k g (y-1)
    rw [Lift.width, Nat.sub_add_cancel hy] at hh
    exact_mod_cast hh
  apply h₁.trans
  calc
    _ ≤ u * g * q * (copies q k g (y-1) : ℝ) ^ (k+1) := by gcongr
    _ = (q : ℝ) * u * ((g : ℝ) * (copies q k g (y-1) : ℝ) ^ (k+1)) := by ring
    _ = (q : ℝ) * g ^ dim q k * (u * (y : ℝ) ^ ((k+1) * dim q k)) := by
      rw [h₃, mul_pow, pow_mul]; ring
    _ ≤ (q : ℝ) * g ^ dim q k * (v * (x : ℝ) ^ ((k+1) * dim q k)) := by gcongr
    _ = v * ((q : ℝ) * (g * (x : ℝ) ^ (k+1)) ^ dim q k) := by
      rw [mul_pow, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hv.le

end TruthMines.Results.PrescribedBases
