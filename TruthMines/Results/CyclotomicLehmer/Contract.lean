module

public import TruthMines.Results.CyclotomicLehmer.Congruences

/-!
# From a cyclotomic difference to a full factor of p

In the ramified case an initial coefficient congruence can be
much weaker than divisibility by p. Until reaching 1/p, each
common powering multiplies the valuation of the product by p.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

section
variable {q : ℕ} [hq : Fact q.Prime]

private lemma frobenius_error {x y : PadicAlgCl q} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x^q - y^q‖ ≤ max (1/(q:ℝ)) (‖x-y‖^q) := by
  have hd : ‖x-y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact ((PadicAlgCl.isNonarchimedean q) _ _).trans (max_le hx (by rwa [norm_neg]))
  let c : Fin 3 → PadicAlgCl q := ![1,-1,-1]
  let a : Fin 3 → PadicAlgCl q := ![x,y,x-y]
  have H := linear_frobenius c a (s := univ) zero_le_one
    (by intro i _; fin_cases i <;> simp [c])
    (by intro i _; fin_cases i <;> simp [c])
    (by intro i _; fin_cases i <;> simp [a,hx,hy,hd])
    (by simp [Fin.sum_univ_three,c,a]; ring)
  simp [Fin.sum_univ_three,c,a,← sub_eq_add_neg] at H
  have H' := PadicAlgCl.isNonarchimedean q (x^q - y^q - (x-y)^q) ((x-y)^q)
  rw [sub_add_cancel,norm_pow] at H'
  rw [one_div]
  exact H'.trans (max_le_max H le_rfl)

private lemma contract (x y : PadicAlgCl q) :
    chord (x^q) (y^q) ≤ max (1/(q:ℝ)) (chord x y ^ q) := by
  obtain ⟨a,ha⟩ := Core.NumberTheory.TotallyPadic.normalize x
  obtain ⟨b,hb⟩ := Core.NumberTheory.TotallyPadic.normalize y
  have hn : ‖a*b‖ = max 1 ‖x‖ * max 1 ‖y‖ := by rw [norm_mul,ha,hb]
  have hx : ‖x/(a*b)‖ ≤ 1 := by
    rw [norm_div,hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  have hy : ‖y/(a*b)‖ ≤ 1 := by
    rw [norm_div,hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  have H := frobenius_error hx hy
  rw [div_pow,div_pow,← sub_div,← sub_div,norm_div,norm_div,norm_pow,hn,mul_pow] at H
  unfold chord
  rw [max_power,max_power]
  exact H

lemma contract_product {ι : Type*} (s : Finset ι) {x : PadicAlgCl q} {y : ι → PadicAlgCl q}
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (h : ∏ i ∈ s, chord x (y i) ≤ u) (k : ℕ) :
    ∏ i ∈ s, chord (x^(q^k)) ((y i)^(q^k)) ≤ max (1/(q:ℝ)) (u^(q^k)) := by
  have hp : 1/(q:ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hq.out.one_lt.le) (by positivity)
  induction k with
  | zero =>
    simp only [pow_zero,pow_one]
    exact h.trans (le_max_right ..)
  | succ k ih =>
    let d := fun i ↦ chord (x^(q^k)) ((y i)^(q^k))
    let v := max (1/(q:ℝ)) (u^(q^k.succ))
    have hv : 0 ≤ v := by unfold v; positivity
    have h1 : v ≤ 1 := max_le hp (pow_le_one₀ hu hu')
    have h2 : ∏ i ∈ s, d i ^ q ≤ v := by
      rw [prod_pow]
      refine (pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ chord_nonneg ..) ih q).trans ?_
      rcases le_total (1/(q:ℝ)) (u^(q^k)) with h0|h0
      · rw [max_eq_right h0,← pow_mul,← pow_succ]
        exact le_max_right ..
      · rw [max_eq_left h0]
        exact (pow_le_of_le_one (by positivity) hp hq.out.ne_zero).trans (le_max_left ..)
    have H := truncate hv h1 s (fun i ↦ d i ^ q)
      (fun i _ ↦ pow_le_one₀ (chord_nonneg ..) (chord_le ..)) h2
    rw [pow_succ q k]
    simp_rw [pow_mul]
    change _ ≤ max _ ((u^(q^k))^q)
    rw [← pow_mul u,← pow_succ]
    refine le_trans (prod_le_prod₀ (fun _ _ ↦ chord_nonneg ..) ?_) H
    intro i _
    exact (contract _ _).trans (max_le_max (le_max_left ..) le_rfl)

end

theorem ramified_row {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (σ τ : Place p)
    (h : ∀ a ∈ base p, σ a = τ a) {ζ : A} (hζ : IsPrimitiveRoot ζ (p.val^t))
    (he : (τ ζ)^(p.val^m) = (σ ζ)^(p.val^m)) (hy : y ∈ orbit (level p t) x) :
    ∏ z ∈ orbit (level p t) x, chord ((σ y)^(p.val^m)) ((τ z)^(p.val^m)) ≤ 1/(p.val:ℝ) := by
  obtain ⟨u,hu,hu',hv⟩ := inertia_match ht hm σ τ h hζ he
  have H := hu.row hy
  rw [pow_zero,pow_one] at H
  exact (contract_product _ ((by positivity : 0 ≤ 1/(p.val:ℝ)).trans hu.lower) hu' H m).trans
    (max_le le_rfl hv)

end TruthMines.Results.CyclotomicLehmer
