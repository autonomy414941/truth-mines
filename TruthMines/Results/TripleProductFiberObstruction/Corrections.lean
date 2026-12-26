/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.PrimeRemoval

/-! # The effect on exceptional factors and both Euler arguments -/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Subst

open Polynomial

variable {φ : ℚ →*₀ ℂ}

public lemma constant (c : ℂ) : Subst φ (fun _ => c) c := by
  simpa using term (φ := φ) c 1 one_ne_zero

private lemma sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (n : ℕ)
    (hf : ∀ i ∈ s, Subst φ (f i) (f i n)) :
    Subst φ (∑ i ∈ s, f i) (∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- The stride m lets each identity be restricted to a common progression. -/
public lemma away {a : ℕ → ℂ} (ha : Away a) (m n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    Subst (specialize n t ht) (fun j => a (m * j)) (a (m * n)) := by
  obtain ⟨s,c,hs,h⟩ := ha
  let f : ℚ → ℕ → ℂ := fun r j => c r * (r : ℂ) ^ (m*j)
  have he : (fun j => a (m*j)) = ∑ r ∈ s, f r := by
    funext j
    rw [Finset.sum_apply, h]
  rw [he, h]
  apply sum s f n
  intro r hr
  have hu := specialize_away n ht (hs r hr).1 (hs r hr).2
  have hh := term (φ := specialize n t ht) (c r) _ (pow_ne_zero m (hs r hr).1)
  simpa only [f, Rat.cast_pow, map_pow, hu, ← pow_mul, Nat.mul_comm n m] using hh

public lemma conductor (k : ℤ) :
    Subst φ (fun n : ℕ => ((19 : ℂ) ^ k) ^ n) (φ 19 ^ k) := by
  have hn : (19 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  simpa [map_zpow₀] using term (φ := φ) 1 _ hn

private lemma pow {f : ℕ → ℂ} {g : ℂ} (hf : Subst φ f g) (n : ℕ) :
    Subst φ (fun i => f i ^ n) (g ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (φ := φ) 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

private lemma eval {f : ℕ → ℂ} {g : ℂ} (hf : Subst φ f g) (P : ℂ[X]) :
    Subst φ (fun n => P.eval (f n)) (P.eval g) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    simp only [eval_add]
    exact ih.add jh
  | monomial n c =>
    simp only [eval_monomial]
    exact (constant c).mul (hf.pow n)

public lemma forward (d : ℕ) (P : ℂ[X]) :
    Subst φ (fun n => P.eval (((19 : ℂ) ^ (d * n))⁻¹)) (P.eval ((φ 19 ^ d)⁻¹)) := by
  have h := conductor (φ := φ) (-(d : ℤ))
  simp only [zpow_neg, zpow_natCast, inv_pow, ← pow_mul] at h
  exact h.eval P

public lemma reflected (d : ℕ) (P : ℂ[X]) :
    Subst φ (fun n => P.eval ((19 : ℂ) ^ (d * n) / 19)) (P.eval (φ 19 ^ d / 19)) := by
  have h := conductor (φ := φ) (d : ℤ)
  simp only [zpow_natCast, ← pow_mul] at h
  simp only [div_eq_mul_inv]
  exact (h.mul (constant (19 : ℂ)⁻¹)).eval P

end TruthMines.Results.TripleProductFiberObstruction.Subst
