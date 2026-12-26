module

public import TruthMines.Results.TorusShaping.Geometry
public import TruthMines.Results.TorusShaping.Tables

/-!
# Coordinate rounding with a common prime

The multilinear form has an arbitrary real coefficient at each cube point.
The loss is independent of the coefficients. A single prime order is fixed
throughout the induction on the remaining coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex TruthMines.Results.TorusPolynomialBounds

open scoped ComplexConjugate

variable {n : ℕ}

def form (v : Cube n → ℝ) (U : Fin n → ℂ) : ℂ :=
  ∑ x, (v x : ℂ) * ∏ i ∈ onesFinset x, U i

private lemma affine (v : Cube n → ℝ) (U : Fin n → ℂ) (i : Fin n) :
    ∃ a b : ℂ, ∀ z : ℂ, form v (Function.update U i z) = a + b*z := by
  let c (x : Cube n) := (v x : ℂ) * ∏ j ∈ (onesFinset x).erase i, U j
  refine ⟨∑ x, if i ∈ onesFinset x then 0 else c x,
    ∑ x, if i ∈ onesFinset x then c x else 0, fun z => ?_⟩
  rw [form, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h : ∏ j ∈ (onesFinset x).erase i, Function.update U i z j =
      ∏ j ∈ (onesFinset x).erase i, U j :=
    prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  by_cases hi : i ∈ onesFinset x
  · rw [← prod_erase_mul _ _ hi, h, Function.update_self, ite_eq_left hi, ite_eq_left hi, zero_add]
    exact (mul_assoc _ _ _).symm
  · rw [erase_eq_of_notMem hi] at h
    simp only [h, hi, ↓reduceIte, zero_mul, add_zero, c, erase_eq_of_notMem hi]

theorem round_form {z : ℂ} {p : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (step : ∀ a b : ℂ, ∃ j : ℕ, ‖a + b*z‖ ≤ D * ‖a + b*pt p j‖) (v : Cube n → ℝ) :
    ∃ a : Fin n → ℕ, ‖∑ x, (v x : ℂ) * z ^ hammingWeight x‖ ≤
      D^n * ‖∑ x, (v x : ℂ) * pt p (bitSum a x)‖ := by
  have aux (s : Finset (Fin n)) (U : Fin n → ℂ)
      (hon : ∀ i ∈ s, U i = z) (hoff : ∀ i ∉ s, ∃ j, U i = pt p j) :
      ∃ a : Fin n → ℕ, ‖form v U‖ ≤ D^s.card * ‖form v (fun i => pt p (a i))‖ := by
    induction s using Finset.induction_on generalizing U with
    | empty =>
      choose a ha using fun i => hoff i (notMem_empty _)
      refine ⟨a,?_⟩
      rw [funext ha, card_empty, pow_zero, one_mul]
    | @insert i s hi ih =>
      obtain ⟨a,b,hab⟩ := affine v U i
      obtain ⟨j,hj⟩ := step a b
      let W := Function.update U i (pt p j)
      have hon' : ∀ k ∈ s, W k = z := by
        intro k hk
        have hn : k ≠ i := by rintro rfl; contradiction
        exact (Function.update_of_ne hn _ _).trans (hon k (mem_insert_of_mem hk))
      have hoff' : ∀ k ∉ s, ∃ r, W k = pt p r := by
        intro k hk
        by_cases hki : k = i
        · subst k; exact ⟨j, Function.update_self _ _ _⟩
        · rw [show W k = U k from Function.update_of_ne hki _ _]
          exact hoff k (by simp [hki, hk])
      obtain ⟨t,ht⟩ := ih W hon' hoff'
      refine ⟨t,?_⟩
      have huv : Function.update U i z = U := by
        rw [← hon i (mem_insert_self _ _), Function.update_eq_self]
      rw [← hab z, huv, ← hab (pt p j)] at hj
      rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact hj.trans (mul_le_mul_of_nonneg_left ht hD)
  obtain ⟨a,ha⟩ := aux univ (fun _ => z) (fun _ _ => rfl) (by simp)
  refine ⟨a,?_⟩
  simpa only [form, prod_const, hammingWeight, card_univ, Fintype.card_fin,
    pt, bitSum, prod_pow_eq_pow_sum] using ha

lemma rotate (u : Cube n → ℂ) (v : Cube n → ℝ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖∑ x, (v x:ℂ) * u x‖ = ∑ x, v x * (w * u x).re := by
  let c := ∑ x, (v x:ℂ) * u x
  obtain ⟨w,hw,he⟩ := phase c
  refine ⟨conj w, by rw [norm_conj, hw],?_⟩
  have h : conj w * c = (‖c‖ : ℂ) := by
    calc
      _ = conj w * ((‖c‖ : ℂ) * w) := by rw [he]
      _ = _ := by rw [mul_left_comm, conj_mul', hw]; simp
  have hr := congrArg Complex.re h.symm
  rw [ofReal_re] at hr
  unfold c at hr
  rw [hr, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_left_comm, re_ofReal_mul]

theorem round_atom {z : ℂ} {p q : ℕ} {D : ℝ} (hp : p ∈ primes q) (hD : 0 ≤ D)
    (step : ∀ a b : ℂ, ∃ j : ℕ, ‖a + b*z‖ ≤ D * ‖a + b*pt p j‖) (v : Cube n → ℝ) :
    ∃ f : Cube n → ℝ, Atom q f ∧ 0 ≤ ∑ x, v x * f x ∧
      ‖∑ x, (v x:ℂ) * z ^ hammingWeight x‖ ≤ D^n * ∑ x, v x * f x := by
  obtain ⟨a,ha⟩ := round_form hD step v
  obtain ⟨w,hw,he⟩ := rotate (fun x => pt p (bitSum a x)) v
  rw [he] at ha
  obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
  refine ⟨fun x => (w * pt p (bitSum a x)).re, ⟨?_,p,h₁,h₂,h₃,a,fun j => (w * pt p j).re,?_⟩,
    (norm_nonneg _).trans_eq he,ha⟩
  · intro x
    exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, hw, norm_pt, one_mul])
  · intro x
    simp only [pt]
    rw [pow_eq_pow_mod (bitSum a x) (root_primitive h₃.pos).pow_eq_one]


end TruthMines.Results.TorusShaping

end
