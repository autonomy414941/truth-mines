/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.PrimeRemoval

/-! # The effect on exceptional factors and both Euler arguments -/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Removes

open Polynomial

public lemma constant (c : ℂ) : Removes (fun _ => c) (fun _ => c) := by
  simpa using term c 1 one_ne_zero

private lemma sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Removes (f i) (f i)) :
    Removes (∑ i ∈ s, f i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

public lemma away {a : ℕ → ℂ} (ha : Away a) : Removes a a := by
  obtain ⟨s,c,hs,h⟩ := ha
  let f : ℚ → ℕ → ℂ := fun r n => c r * (r : ℂ) ^ n
  have he : a = ∑ r ∈ s, f r := by
    funext n
    rw [Finset.sum_apply, h]
  rw [he]
  apply sum
  intro r hr
  have hn := hs r hr
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, padicNorm.zero] at hn
    exact zero_ne_one hn
  have hu : strip r = r := by
    change r * padicNorm 19 r = r
    rw [hn, mul_one]
  simpa only [hu] using term (c r) r hr0

public lemma conductor (k : ℤ) :
    Removes (fun n : ℕ => ((19 : ℂ) ^ k) ^ n) (fun _ => 1) := by
  have hn : (19 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  simpa [map_zpow₀, strip_prime] using term 1 _ hn

private lemma pow {f g : ℕ → ℂ} (hf : Removes f g) (n : ℕ) :
    Removes (fun i => f i ^ n) (fun i => g i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

private lemma eval {f g : ℕ → ℂ} (hf : Removes f g) (P : ℂ[X]) :
    Removes (fun n => P.eval (f n)) (fun n => P.eval (g n)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    simp only [eval_add]
    exact ih.add jh
  | monomial n c =>
    simp only [eval_monomial]
    exact (constant c).mul (hf.pow n)

public lemma forward (d : ℕ) (P : ℂ[X]) :
    Removes (fun n => P.eval (((19 : ℂ) ^ (d * n))⁻¹)) (fun _ => P.eval 1) := by
  have h := conductor (-(d : ℤ))
  simp only [zpow_neg, zpow_natCast, inv_pow, ← pow_mul] at h
  exact h.eval P

public lemma reflected (d : ℕ) (P : ℂ[X]) :
    Removes (fun n => P.eval ((19 : ℂ) ^ (d * n) / 19)) (fun _ => P.eval (1 / 19)) := by
  have h := conductor (d : ℤ)
  simp only [zpow_natCast, ← pow_mul] at h
  simp only [div_eq_mul_inv]
  exact (h.mul (constant (19 : ℂ)⁻¹)).eval P

end TruthMines.Results.TripleProductFiberObstruction.Removes
