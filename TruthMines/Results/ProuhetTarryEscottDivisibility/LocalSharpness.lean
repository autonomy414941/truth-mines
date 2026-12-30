module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PadicComposition
public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowerBounds
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Sharp uniform thresholds over the p-adic integers

At every positive level t we construct an ideal pair of size threshold p t,
with distinct entries in each list and a nonzero constant failing divisibility
by p^t times the factorial of one less than the size.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.Padic

open Polynomial Finset Core.Algebra.IdealPte

variable {p n t : ℕ}

private lemma factorial_step (hp : 0 < p) (n : ℕ) :
    p^(n-1) * (n-1).factorial ∣ (n*p-1).factorial := by
  let f (i : ℕ) := (i+1)*p - 1
  have he (i : ℕ) : f i + 1 = (i+1)*p :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos i) hp)
  have hi : Function.Injective f := by
    intro i j h
    have h' : (i+1)*p = (j+1)*p := by rw [← he, ← he, h]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp h')
  have hs : (range (n-1)).image f ⊆ range (n*p-1) := by
    intro j hj
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi'
    have hlt := Nat.mul_lt_mul_of_pos_right (show i+1 < n by omega) hp
    rw [mem_range]
    have := he i
    omega
  have hd := prod_dvd_prod_of_subset _ _ (fun j => j+1) hs
  rw [prod_image hi.injOn] at hd
  simp only [he, prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial] at hd
  rwa [mul_comm]

private def Counterexample (p t n : ℕ) [Fact p.Prime] : Prop :=
  ∃ (x y : Fin n → ℤ_[p]) (c : ℤ_[p]), Function.Injective x ∧ Function.Injective y ∧
    IsIdealPtePolyPair x y c ∧ ¬ (p : ℤ_[p])^t * (n-1).factorial ∣ c

variable [Fact p.Prime]

private lemma counterexample_step (hn : 0 < n) (h : Counterexample p t n) :
    Counterexample p (t+1) (n*p) := by
  obtain ⟨x, y, c, hx, hy, hxy, hd⟩ := h
  obtain ⟨u, v, hu, hv, he⟩ := compose hx hy hxy
  refine ⟨u, v, p^n * c, hu, hv, he, fun hdiv => hd ?_⟩
  have hp := (Fact.out : p.Prime).pos
  have hp' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hf : (p : ℤ_[p])^(n-1) * (n-1).factorial ∣ ((n*p-1).factorial : ℤ_[p]) := by
    simpa only [map_mul, map_pow, Nat.coe_castRingHom] using
      map_dvd (Nat.castRingHom ℤ_[p]) (factorial_step hp n)
  apply (mul_dvd_mul_iff_left (pow_ne_zero n hp')).mp
  have h := (mul_dvd_mul_left ((p : ℤ_[p])^(t+1)) hf).trans hdiv
  rwa [← mul_assoc, ← pow_add, show t+1+(n-1) = n+t by omega, pow_add, mul_assoc] at h

private lemma first_large (hp : 5 ≤ p) : Counterexample p 1 (p-1) := by
  let x (i : Fin (p-1)) : ℤ_[p] := p * (i.val : ℤ_[p])
  have hi : Function.Injective x := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀
      (show (p : ℤ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)) h))
  let P := monicTuplePoly x - C 1
  have hd : (monicTuplePoly x).natDegree = p-1 := by
    rw [monicTuplePoly, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  have hm : (monicTuplePoly x).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hm' : P.Monic := hm.sub_of_left (degree_lt_degree (by rw [hd, natDegree_C]; omega))
  have hd' : P.natDegree = p-1 := by rw [show P = _ from rfl, natDegree_sub_C, hd]
  have he : P.map PadicInt.toZMod = X^(p-1) - 1 := by
    simp [P, monicTuplePoly, Polynomial.map_prod, x]
  let e : Fin (p-1) ≃ (ZMod p)ˣ := Fintype.equivOfCardEq (by simp [Fintype.card_units])
  let a (i : Fin (p-1)) := (e i : ZMod p)
  have hu (i : Fin (p-1)) : a i ≠ 0 := (e i).ne_zero
  have h₁ (i : Fin (p-1)) : (P.map PadicInt.toZMod).eval (a i) = 0 := by
    simp [he, ZMod.pow_card_sub_one_eq_one (hu i)]
  have h₂ (i : Fin (p-1)) : (derivative (P.map PadicInt.toZMod)).eval (a i) ≠ 0 := by
    simp [he, derivative_X_pow, Nat.cast_sub (show 1 ≤ p by omega), hu i]
  obtain ⟨y, hy, hxy, _⟩ := split_simple P hm' hd' a (Units.val_injective.comp e.injective) h₁ h₂
  refine ⟨x, y, 1, hi, hy, ⟨one_ne_zero, ?_⟩, fun hdiv => ?_⟩
  · rw [hxy, show P = monicTuplePoly x - C 1 from rfl, sub_sub_cancel]
  · have h : (p : ℤ_[p]) ∣ 1 := (dvd_mul_right _ _).trans (by simpa using hdiv)
    rw [← mod_p_zero, map_one] at h
    exact one_ne_zero h

private lemma integer_seed {k w : ℕ} (a b : Fin (k+1) → ℤ)
    (ha : ∀ i j, a i = a j → i = j) (hb : ∀ i j, b i = b j → i = j)
    (hm : ∀ j : Fin (k+1), 0 < j.val → (∑ i, a i ^ j.val) = ∑ i, b i ^ j.val)
    (hw : (p : ℤ)^w ∣ (p : ℤ)^t * k.factorial)
    (hd : ¬ (p : ℤ)^w ∣ constant a b) : Counterexample p t (k+1) := by
  let σ := Int.castRingHom ℤ_[p]
  have hi : Function.Injective σ := Int.cast_injective
  have he : Moments a b := fun j hj hj' => hm ⟨j, hj'⟩ hj
  have hc : ¬ (p : ℤ_[p])^t * k.factorial ∣ σ ((-1 : ℤ)^(k+1) * constant a b) := by
    intro h
    have hw' : (p : ℤ_[p])^w ∣ (p : ℤ_[p])^t * k.factorial := by
      simpa [σ] using map_dvd σ hw
    have h' := (PadicInt.pow_p_dvd_int_iff w _).mp (hw'.trans h)
    exact hd (((isUnit_one.neg.pow (k+1)).dvd_mul_left).mp h')
  refine ⟨σ ∘ a, σ ∘ b, σ ((-1 : ℤ)^(k+1) * constant a b),
    hi.comp (fun i j => ha i j), hi.comp (fun i j => hb i j), ⟨?_, ?_⟩, ?_⟩
  · intro h
    apply hc
    rw [h]
    exact dvd_zero _
  · simpa only [monicTuplePoly, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C,
      Function.comp_apply] using congrArg (Polynomial.map σ) he.product_identity
  · exact hc

private lemma first_two : Counterexample 2 1 2 :=
  integer_seed (k := 1) (w := 1) ![0, 4] ![1, 3] (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

private lemma second_two : Counterexample 2 2 5 :=
  integer_seed (k := 4) (w := 5) ![-9, -5, -1, 7, 8] ![9, 5, 1, -7, -8] (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

private lemma first_three : Counterexample 3 1 3 :=
  integer_seed (k := 2) (w := 1) ![1, 4, -5] ![-1, -4, 5] (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

private lemma iterate_seed (hn : 0 < n) (h : Counterexample p t n) (s : ℕ) :
    Counterexample p (s+t) (p^s * n) := by
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [Nat.succ_add, pow_succ, mul_right_comm]
    exact counterexample_step (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hn) ih

/-- Each positive threshold fails one degree earlier, even for simple roots. -/
theorem threshold_counterexample (ht : 0 < t) :
    ∃ (x y : Fin (threshold p t) → ℤ_[p]) (c : ℤ_[p]),
      Function.Injective x ∧ Function.Injective y ∧ IsIdealPtePolyPair x y c ∧
        ¬ (p : ℤ_[p])^t * (threshold p t - 1).factorial ∣ c := by
  change Counterexample p t (threshold p t)
  cases t with
  | zero => omega
  | succ s =>
    by_cases h : p = 2
    · subst p
      cases s with
      | zero => exact first_two
      | succ s =>
        simpa [threshold, mul_comm 5] using iterate_seed (by decide) second_two s
    by_cases h' : p = 3
    · subst p
      simpa [threshold, pow_succ] using iterate_seed (by decide) first_three s
    have hp : 5 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      have h₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) Fact.out
      omega
    simpa [threshold, h, h'] using iterate_seed (by omega) (first_large hp) s

/-- The least degree from which all higher degrees satisfy the divisibility
bound. The reverse implication even holds without the injectivity hypotheses. -/
theorem threshold_iff (p : ℕ) [Fact p.Prime] (t l : ℕ) :
    (∀ k ≥ l, ∀ (x y : Fin (k+1) → ℤ_[p]) (c : ℤ_[p]), Function.Injective x →
      Function.Injective y → IsIdealPtePolyPair x y c → (p : ℤ_[p])^t * k.factorial ∣ c) ↔
      threshold p t ≤ l := by
  refine ⟨fun h => ?_, fun h _ hk _ _ _ _ _ he => threshold_factorial he.2 (h.trans hk)⟩
  by_contra! hlt
  have ht : 0 < t := by
    cases t with
    | zero => simp [threshold] at hlt
    | succ => omega
  have hw := threshold_counterexample (p := p) ht
  generalize threshold p t = n at hw hlt
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨x, y, c, hx, hy, he, hd⟩ := hw
    exact hd (h n (by omega) x y c hx hy he)

end TruthMines.Results.ProuhetTarryEscottDivisibility.Padic
