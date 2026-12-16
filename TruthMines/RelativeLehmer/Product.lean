module

public import TruthMines.RelativeLehmer.Distance

/-!
# Amplification along a common power

If a product of chordal distances already saves p, then powering
both sides by p saves another p on the product. No individual
distance has to be as small as 1/p.
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open TotallyPadic Finset
open scoped Classical

variable {ι : Type*} {p : ℕ} [hp : Fact p.Prime]

private lemma truncate {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, d i ≤ 1) (h : ∏ i ∈ s, d i ≤ u) :
    ∏ i ∈ s, max u (d i) ≤ u := by
  by_cases H : ∀ i ∈ s, u ≤ d i
  · rwa [prod_congr rfl (fun i hi ↦ max_eq_right (H i hi))]
  push Not at H
  obtain ⟨j,hj,hj'⟩ := H
  have hh : ∏ i ∈ s, max u (d i) ≤ ∏ i ∈ s, if i = j then u else 1 := by
    refine prod_le_prod₀ (fun _ _ ↦ hu.trans (le_max_left ..)) ?_
    intro i hi
    split
    · subst i; exact (max_eq_left hj'.le).le
    · exact max_le hu' (hd i hi)
  simpa only [prod_ite_eq',ite_eq_left hj] using hh

theorem amplify (s : Finset ι) (x : PadicAlgCl p) (y : ι → PadicAlgCl p)
    (h : ∏ i ∈ s, chord x (y i) ≤ 1/(p:ℝ)) (k : ℕ) :
    ∏ i ∈ s, chord (x^(p^k)) ((y i)^(p^k)) ≤ (1/(p:ℝ))^(k+1) := by
  induction k with
  | zero => simpa only [pow_zero,pow_one,zero_add] using h
  | succ k ih =>
    have hu : 1/(p:ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hp.out.one_lt.le) (by positivity)
    have ht := truncate (by positivity) hu s (fun i ↦ chord (x^(p^k)) ((y i)^(p^k)))
      (fun i _ ↦ chord_le ..) (ih.trans (pow_le_of_le_one (by positivity) hu (Nat.succ_ne_zero _)))
    rw [pow_succ (1/(p:ℝ)) (k+1),pow_succ p k]
    simp_rw [pow_mul]
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ chord_nonneg ..)
      (fun i _ ↦ chord_step (x^(p^k)) ((y i)^(p^k)))) ?_
    rw [prod_mul_distrib]
    exact mul_le_mul ih ht (prod_nonneg fun _ _ ↦ (by positivity : 0 ≤ 1/(p:ℝ)).trans
      (le_max_left ..)) (by positivity)

open Core.NumberTheory.Arith
attribute [local instance] primes_fact

variable {q : Nat.Primes} {x y : A}

private lemma first (σ : A →+* PadicAlgCl q.val) (x : A) (r : ℕ) :
    ∏ z ∈ conjugates q x, chord (σ x ^ (q.val^r)) (σ z) ≤ 1/(q.val:ℝ) := by
  have h := local_gain_iterate r q σ x
  rw [map_prod,norm_prod] at h
  simp only [map_sub,map_pow] at h
  simp only [chord,prod_div_distrib,prod_mul_distrib,prod_const,card_conjugates]
  have hmax : max 1 ‖σ x ^ (q.val^r)‖ = max 1 ‖σ x‖ ^ (q.val^r) := by
    rw [norm_pow]
    rcases le_total ‖σ x‖ 1 with h|h
    · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
    · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
  rw [hmax, pow_right_comm (max 1 ‖σ x‖),div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem row_product (σ : A →+* PadicAlgCl q.val) (hy : y ∈ conjugates q x)
    {i j : ℕ} (hij : j ≤ i) :
    ∏ z ∈ conjugates q x, chord (σ (y^(q.val^i))) (σ (z^(q.val^j))) ≤
      (1/(q.val:ℝ))^(j+1) := by
  have hs : conjugates q x = conjugates q y := by
    have he := mem_conjugates.mp hy
    rw [isConjRoot_def] at he
    rw [conjugates,conjugates,he]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [hs,add_comm j,pow_add]
  simp only [map_pow,pow_mul]
  exact amplify _ _ σ (first σ y r) j

end TruthMines.RelativeLehmer
