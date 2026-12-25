module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Truncated-Ring Derivation Identity for Frobenius-Bidegree Determinants

Over `P := MvPolynomial (Fin (e + 2)) (ZMod p)` (for a prime `p ≥ 2` and any `e : ℕ`),
consider the ideal predicate `inIdeal p f` meaning every monomial in `f` is divisible by
`X b ^ p` for some `b : Fin (e + 2)`, and the `ZMod p`-derivation

    shiftDeriv f = ∑ j : Fin (e + 1), ((j + 1 : ℕ) : P) * X j.castSucc * pderiv j.succ f.

This module proves that for `u = X 1 ^ (p - 2) * ∏_{b = 2}^{e + 1} X b ^ (p - 1)`,
the `(p - 1)`-st iterate `(shiftDeriv)^[p - 1] u` lies in `inIdeal p`.

When specialized along the commuting endomorphisms `X b ↦ mulLinLM L̃_b` on `SqFree M S`
(where `L̃_b i = (X i - X 0)^b` for `i ≠ 0` and `0` at `i = 0`), `(mulLinLM L̃_b)^p = 0` kills
`inIdeal p` and `shiftDeriv` intertwines `- pderiv 0`, yielding `(pderiv 0)^[p - 1] F = 0`
in `DeterminantIdentity.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FrobeniusBidegreeNrcBarrier

open Finset MvPolynomial

section TruncatedDerivation

variable {p e : ℕ}

/-- Monomial ideal predicate: every monomial in `f.support` has some exponent `≥ p`. -/
def inIdeal (p : ℕ) {σ : Type*} {R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : Prop :=
  ∀ d ∈ f.support, ∃ b : σ, p ≤ d b

theorem inIdeal_zero (p : ℕ) {σ R : Type*} [CommSemiring R] :
    inIdeal p (0 : MvPolynomial σ R) := by
  intro d hd
  simp at hd

theorem inIdeal_add {σ R : Type*} [CommSemiring R] {f g : MvPolynomial σ R}
    (hf : inIdeal p f) (hg : inIdeal p g) : inIdeal p (f + g) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hf d h
  · exact hg d h

theorem inIdeal_neg {σ R : Type*} [CommRing R] {f : MvPolynomial σ R}
    (hf : inIdeal p f) : inIdeal p (-f) := by
  intro d hd
  exact hf d (by simpa [MvPolynomial.mem_support_iff] using hd)

theorem inIdeal_sum {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (F : ι → MvPolynomial σ R) (hF : ∀ i ∈ s, inIdeal p (F i)) :
    inIdeal p (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inIdeal_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inIdeal_add (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem inIdeal_mul_left {σ R : Type*} [CommSemiring R] (g : MvPolynomial σ R)
    {f : MvPolynomial σ R} (hf : inIdeal p f) : inIdeal p (g * f) := by
  classical
  intro d hd
  have hmem := MvPolynomial.support_mul g f hd
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨d₁, _, d₂, hd₂, rfl⟩
  rcases hf d₂ hd₂ with ⟨b, hb⟩
  exact ⟨b, le_trans hb (Nat.le_add_left _ _)⟩

theorem inIdeal_mul_right {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    (hf : inIdeal p f) (g : MvPolynomial σ R) : inIdeal p (f * g) := by
  rw [mul_comm]
  exact inIdeal_mul_left g hf

theorem inIdeal_X_pow (p : ℕ) {σ R : Type*} [CommSemiring R] (b : σ) :
    inIdeal p ((X b : MvPolynomial σ R) ^ p) := by
  intro d hd
  rw [MvPolynomial.X_pow_eq_monomial] at hd
  have hsub := MvPolynomial.support_monomial_subset hd
  rw [Finset.mem_singleton] at hsub
  subst hsub
  exact ⟨b, by simp⟩

/-- The shift derivation `∑_{j=0}^e (j + 1) X_j ∂/∂X_{j+1}` on `MvPolynomial (Fin (e + 2)) (ZMod p)`. -/
noncomputable def shiftDeriv (p e : ℕ) (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    MvPolynomial (Fin (e + 2)) (ZMod p) :=
  ∑ j : Fin (e + 1), (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
    X j.castSucc) * pderiv j.succ f

theorem shiftDeriv_zero : shiftDeriv p e 0 = 0 := by
  simp [shiftDeriv]

theorem shiftDeriv_add (f g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    shiftDeriv p e (f + g) = shiftDeriv p e f + shiftDeriv p e g := by
  simp [shiftDeriv, map_add, mul_add, Finset.sum_add_distrib]

theorem shiftDeriv_C (a : ZMod p) : shiftDeriv p e (C a) = 0 := by
  simp [shiftDeriv]

theorem shiftDeriv_mul (f g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    shiftDeriv p e (f * g) = shiftDeriv p e f * g + f * shiftDeriv p e g := by
  simp only [shiftDeriv, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem shiftDeriv_smul (a : ZMod p) (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    shiftDeriv p e (a • f) = a • shiftDeriv p e f := by
  rw [← C_mul', ← C_mul', shiftDeriv_mul, shiftDeriv_C, zero_mul, zero_add]

theorem shiftDeriv_natCast_mul (n : ℕ) (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    shiftDeriv p e ((n : MvPolynomial (Fin (e + 2)) (ZMod p)) * f) =
      (n : MvPolynomial (Fin (e + 2)) (ZMod p)) * shiftDeriv p e f := by
  rw [shiftDeriv_mul]
  have h0 : shiftDeriv p e (n : MvPolynomial (Fin (e + 2)) (ZMod p)) = 0 := by
    rw [← map_natCast C n]
    exact shiftDeriv_C (n : ZMod p)
  rw [h0, zero_mul, zero_add]

theorem shiftDeriv_iterate_zero (n : ℕ) : (shiftDeriv p e)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, shiftDeriv_zero]

theorem shiftDeriv_iterate_add (n : ℕ) (f g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[n] (f + g) = (shiftDeriv p e)^[n] f + (shiftDeriv p e)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, shiftDeriv_add]

theorem shiftDeriv_iterate_C (n : ℕ) (hn : n ≠ 0) (a : ZMod p) :
    (shiftDeriv p e)^[n] (C a) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Function.iterate_succ_apply, shiftDeriv_C, shiftDeriv_iterate_zero]

theorem shiftDeriv_iterate_natCast_mul (n m : ℕ) (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[n] ((m : MvPolynomial (Fin (e + 2)) (ZMod p)) * f) =
      (m : MvPolynomial (Fin (e + 2)) (ZMod p)) * (shiftDeriv p e)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shiftDeriv_natCast_mul]

/-- General Leibniz rule for `(shiftDeriv p e)^[n] (f * g)`. -/
theorem shiftDeriv_iterate_mul (n : ℕ) (f g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n - k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    -- Apply `shiftDeriv` across the finite sum
    have hsum : ∀ (s : Finset ℕ) (F : ℕ → MvPolynomial (Fin (e + 2)) (ZMod p)),
        shiftDeriv p e (∑ k ∈ s, F k) = ∑ k ∈ s, shiftDeriv p e (F k) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simpa using shiftDeriv_zero
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftDeriv_add, ihs]
    rw [hsum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        shiftDeriv p e ((n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
            ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n - k] g)) =
        (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
            ((shiftDeriv p e)^[k + 1] f * (shiftDeriv p e)^[n - k] g) +
        (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
            ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n - k + 1] g) := by
      intro k _
      rw [shiftDeriv_natCast_mul, shiftDeriv_mul, mul_add]
      simp only [Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex the first sum by `k ↦ k + 1` and combine with Pascal's identity
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
              ((shiftDeriv p e)^[k + 1] f * (shiftDeriv p e)^[n - k] g) =
        ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then 0 else (n.choose (k - 1) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
              ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n + 1 - k] g)) := by
      symm
      rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      rw [hsub]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
              ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n - k + 1] g) =
        ∑ k ∈ Finset.range (n + 2),
            (if k = n + 1 then 0 else (n.choose k : MvPolynomial (Fin (e + 2)) (ZMod p)) *
              ((shiftDeriv p e)^[k] f * (shiftDeriv p e)^[n + 1 - k] g)) := by
      symm
      rw [show n + 2 = (n + 1) + 1 by rfl, Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      have hne : k ≠ n + 1 := ne_of_lt hklt
      have hsub : n + 1 - k = n - k + 1 := by omega
      simp [hne, hsub]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · by_cases hkn : k = n + 1
      · subst hkn
        simp
      · simp only [hk0, hkn, ↓reduceIte]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [show j.succ - 1 = j by omega, Nat.choose_succ_succ, Nat.cast_add]
        ring

/-- In prime characteristic `p`, `(shiftDeriv p e)^[p]` is a derivation. -/
theorem shiftDeriv_iterate_p_mul [Fact p.Prime] (f g : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[p] (f * g) =
      (shiftDeriv p e)^[p] f * g + f * (shiftDeriv p e)^[p] g := by
  have hp : p.Prime := Fact.out
  rw [shiftDeriv_iterate_mul, Finset.sum_range_succ]
  have hmid :
      ∑ k ∈ Finset.range (p - 1),
        (p.choose (k + 1) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          ((shiftDeriv p e)^[k + 1] f * (shiftDeriv p e)^[p - (k + 1)] g) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      have := hp.two_le
      omega
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hklt
    have hzero : (p.choose (k + 1) : MvPolynomial (Fin (e + 2)) (ZMod p)) = 0 := by
      rw [← map_natCast C, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, map_zero]
    rw [hzero, zero_mul]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hsplit :
      ∑ x ∈ Finset.range p,
        (p.choose x : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          ((shiftDeriv p e)^[x] f * (shiftDeriv p e)^[p - x] g) =
      (∑ x ∈ Finset.range (p - 1),
        (p.choose (x + 1) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          ((shiftDeriv p e)^[x + 1] f * (shiftDeriv p e)^[p - (x + 1)] g)) +
      (p.choose 0 : MvPolynomial (Fin (e + 2)) (ZMod p)) *
        ((shiftDeriv p e)^[0] f * (shiftDeriv p e)^[p - 0] g) := by
    have hrange : Finset.range p = Finset.range (p - 1 + 1) := by rw [hp1]
    rw [hrange, Finset.sum_range_succ']
  rw [hsplit, hmid]
  simp [add_comm]

theorem shiftDeriv_X_zero :
    shiftDeriv p e (X (0 : Fin (e + 2))) = 0 := by
  simp only [shiftDeriv]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : j.succ ≠ (0 : Fin (e + 2)) := Fin.succ_ne_zero j
  rw [pderiv_X_of_ne hne.symm, mul_zero]

theorem shiftDeriv_X_succ (j : Fin (e + 1)) :
    shiftDeriv p e (X j.succ) =
      ((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * X j.castSucc := by
  simp only [shiftDeriv]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
    rw [pderiv_X_of_ne hne.symm, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ j))

theorem shiftDeriv_iterate_X (k : ℕ) (b : Fin (e + 2)) :
    (shiftDeriv p e)^[k] (X b) =
      if h : k ≤ b.val then
        ((b.val.descFactorial k : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          X ⟨b.val - k, by omega⟩
      else 0 := by
  induction k generalizing b with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · rw [shiftDeriv_X_zero, shiftDeriv_iterate_zero]
      simp
    · rw [shiftDeriv_X_succ, shiftDeriv_iterate_natCast_mul, ih j.castSucc]
      by_cases h : k ≤ j.val
      · have h' : k ≤ j.castSucc.val := by simpa using h
        have hk1 : k + 1 ≤ j.succ.val := by simp [Fin.val_succ]; omega
        simp only [h', hk1, ↓reduceDIte]
        have hdesc : (j.val + 1) * j.val.descFactorial k = (j.val + 1).descFactorial (k + 1) := by
          rw [Nat.succ_descFactorial_succ]
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [← mul_assoc, ← Nat.cast_mul, hdesc]
        congr 2
        ext
        simp only
        omega
      · have h' : ¬ k ≤ j.castSucc.val := by simpa using h
        have hk1 : ¬ k + 1 ≤ j.succ.val := by simp [Fin.val_succ]; omega
        simp only [h', hk1, ↓reduceDIte, mul_zero]

/-- In prime characteristic `p`, `(shiftDeriv p e)^[p]` is identically zero on all polynomials. -/
theorem shiftDeriv_iterate_p_eq_zero [Fact p.Prime] (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[p] f = 0 := by
  have hp : p.Prime := Fact.out
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact shiftDeriv_iterate_C p hp.ne_zero a
  | add f g ihf ihg =>
    rw [shiftDeriv_iterate_add, ihf, ihg, add_zero]
  | mul_X f b ihf =>
    rw [shiftDeriv_iterate_p_mul, ihf, zero_mul, zero_add]
    have hXb : (shiftDeriv p e)^[p] (X b) = 0 := by
      rw [shiftDeriv_iterate_X]
      split_ifs with h
      · have hdvd : p ∣ b.val.descFactorial p := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos le_rfl) _
        have hzero : ((b.val.descFactorial p : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) = 0 := by
          rw [← map_natCast C, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, map_zero]
        rw [hzero, zero_mul]
      · rfl
    rw [hXb, mul_zero]

/-- `pderiv b` preserves `inIdeal p` over `ZMod p`. -/
theorem inIdeal_pderiv {σ : Type*} (b : σ) {f : MvPolynomial σ (ZMod p)}
    (hf : inIdeal p f) : inIdeal p (pderiv b f) := by
  classical
  intro d hd
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  have hf_supp : d + Finsupp.single b 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hne
    exact hne rfl
  rcases hf (d + Finsupp.single b 1) hf_supp with ⟨c, hc⟩
  by_cases hcb : c = b
  · subst hcb
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hc
    have hneq : d c + 1 ≠ p := by
      intro heq
      have hcast : ((d c : ZMod p) + 1) = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, heq, ZMod.natCast_self]
      rw [hcast, mul_zero] at hne
      exact hne rfl
    exact ⟨c, by omega⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hcb, add_zero] at hc
    exact ⟨c, hc⟩

theorem inIdeal_shiftDeriv {f : MvPolynomial (Fin (e + 2)) (ZMod p)}
    (hf : inIdeal p f) : inIdeal p (shiftDeriv p e f) := by
  refine inIdeal_sum Finset.univ _ fun j _ => ?_
  exact inIdeal_mul_left _ (inIdeal_pderiv j.succ hf)

theorem inIdeal_shiftDeriv_iterate (n : ℕ) {f : MvPolynomial (Fin (e + 2)) (ZMod p)}
    (hf : inIdeal p f) : inIdeal p ((shiftDeriv p e)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact inIdeal_shiftDeriv ih

theorem shiftDeriv_iterate_X_zero_mul (n : ℕ) (f : MvPolynomial (Fin (e + 2)) (ZMod p)) :
    (shiftDeriv p e)^[n] (X (0 : Fin (e + 2)) * f) =
      X (0 : Fin (e + 2)) * (shiftDeriv p e)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shiftDeriv_mul,
      shiftDeriv_X_zero, zero_mul, zero_add]

/-- The target monomial `u = X 1 ^ (p - 2) * ∏_{b ∈ univ.erase 0} X b.succ ^ (p - 1)`. -/
noncomputable def truncTarget (p e : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p) :=
  (X (⟨1, by omega⟩ : Fin (e + 2))) ^ (p - 2) *
    ∏ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0, (X b.succ) ^ (p - 1)

/-- The parent monomial `v = ∏_{b : Fin (e + 1)} X b.succ ^ (p - 1)`. -/
noncomputable def truncParent (p e : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p) :=
  ∏ b : Fin (e + 1), (X b.succ) ^ (p - 1)

/-- `shiftDeriv v + X 0 * u` lies in `inIdeal p` (for prime `p ≥ 2`). -/
theorem inIdeal_shiftDeriv_truncParent_add [Fact p.Prime] :
    inIdeal p (shiftDeriv p e (truncParent p e) + X (0 : Fin (e + 2)) * truncTarget p e) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Compute `pderiv j.succ (truncParent p e)` explicitly.
  have hpderiv_parent : ∀ j : Fin (e + 1),
      pderiv j.succ (truncParent p e) =
        ((p - 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * (X j.succ) ^ (p - 2) *
          ∏ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase j, (X b.succ) ^ (p - 1) := by
    intro j
    unfold truncParent
    rw [← Finset.mul_prod_erase Finset.univ (fun b : Fin (e + 1) => (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1)) (Finset.mem_univ j)]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hrest : pderiv j.succ
        (∏ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase j,
          (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1)) = 0 := by
      have hprod : ∀ (s : Finset (Fin (e + 1))), j ∉ s →
          pderiv j.succ (∏ b ∈ s, (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hjs
          rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          have hja : a ≠ j := fun h => hjs (h ▸ Finset.mem_insert_self a s)
          have hjs' : j ∉ s := fun h => hjs (Finset.mem_insert_of_mem h)
          rw [ih hjs', mul_zero, zero_add]
          rw [Derivation.leibniz_pow, pderiv_X_of_ne (fun h => hja (Fin.succ_inj.mp h))]
          simp
      exact hprod _ (Finset.notMem_erase j _)
    rw [hrest, mul_zero, zero_add, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one,
      nsmul_eq_mul]
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub]
    ring
  have hcast_pred : ((p - 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) = -1 := by
    rw [← map_natCast C]
    have h1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [h1, map_neg, map_one]
  -- Split `shiftDeriv (truncParent p e)` at `j = 0` vs `j ∈ univ.erase 0`.
  unfold shiftDeriv
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (e + 1)))]
  have hzero_term :
      (((0 : Fin (e + 1)).val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          X (0 : Fin (e + 1)).castSucc * pderiv (0 : Fin (e + 1)).succ (truncParent p e) +
        X (0 : Fin (e + 2)) * truncTarget p e = 0 := by
    rw [hpderiv_parent 0, hcast_pred]
    have h0succ : (0 : Fin (e + 1)).succ = ⟨1, by omega⟩ := rfl
    have h0cast : (0 : Fin (e + 1)).castSucc = (0 : Fin (e + 2)) := rfl
    rw [h0succ, h0cast]
    unfold truncTarget
    simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul]
    ring
  have hrew :
      ((((0 : Fin (e + 1)).val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          X (0 : Fin (e + 1)).castSucc * pderiv (0 : Fin (e + 1)).succ (truncParent p e) +
        ∑ j ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0,
          (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
            X j.castSucc) * pderiv j.succ (truncParent p e)) +
        X (0 : Fin (e + 2)) * truncTarget p e =
      ∑ j ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0,
        (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
          X j.castSucc) * pderiv j.succ (truncParent p e) := by
    rw [add_right_comm, hzero_term, zero_add]
  rw [hrew]
  refine inIdeal_sum _ _ fun j hj => ?_
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
  let j' : Fin (e + 1) := ⟨j.val - 1, by omega⟩
  have hj'_ne : j' ≠ j := by
    intro heq
    have : j'.val = j.val := congrArg Fin.val heq
    dsimp only [j'] at this
    omega
  have hj'_mem : j' ∈ (Finset.univ : Finset (Fin (e + 1))).erase j :=
    Finset.mem_erase.mpr ⟨hj'_ne, Finset.mem_univ j'⟩
  have hj'_succ : j'.succ = j.castSucc := by
    ext
    simp [j', Fin.val_castSucc]
    omega
  rw [hpderiv_parent j]
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin (e + 1))).erase j)
    (fun b : Fin (e + 1) => (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1)) hj'_mem]
  rw [hj'_succ]
  have hpow : X j.castSucc * (X j.castSucc : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1) =
      (X j.castSucc) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  have hfactor :
      (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * X j.castSucc) *
        (((p - 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * (X j.succ) ^ (p - 2) *
          ((X j.castSucc) ^ (p - 1) *
            ∏ b ∈ ((Finset.univ : Finset (Fin (e + 1))).erase j).erase j', (X b.succ) ^ (p - 1))) =
      (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) *
        ((p - 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * (X j.succ) ^ (p - 2) *
        ∏ b ∈ ((Finset.univ : Finset (Fin (e + 1))).erase j).erase j', (X b.succ) ^ (p - 1)) *
        (X j.castSucc) ^ p := by
    rw [← hpow]
    ring
  rw [hfactor]
  exact inIdeal_mul_left _ (inIdeal_X_pow p j.castSucc)

/-- Weight invariant: `shiftDeriv` increases `2 * d 0 + d 1` by at most `1`. -/
theorem shiftDeriv_weight_step (w : ℕ) {f : MvPolynomial (Fin (e + 2)) (ZMod p)}
    (hf : ∀ d ∈ f.support, 2 * d (0 : Fin (e + 2)) + d ⟨1, by omega⟩ ≤ w) :
    ∀ d ∈ (shiftDeriv p e f).support, 2 * d (0 : Fin (e + 2)) + d ⟨1, by omega⟩ ≤ w + 1 := by
  classical
  intro d hd
  have hmem := MvPolynomial.support_sum hd
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨j, _, hdj⟩
  -- Unpack support of `(c * X j.castSucc) * pderiv j.succ f`
  have hmul1 := MvPolynomial.support_mul _ _ hdj
  rw [Finset.mem_add] at hmul1
  rcases hmul1 with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  -- `d₁` comes from `(j + 1) * X j.castSucc`, so `d₁ = single j.castSucc 1`
  have hd₁_eq : d₁ = Finsupp.single j.castSucc 1 := by
    have hcast : (((j.val + 1 : ℕ) : MvPolynomial (Fin (e + 2)) (ZMod p)) * X j.castSucc) =
        monomial (Finsupp.single j.castSucc 1) ((j.val + 1 : ℕ) : ZMod p) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_eq, ← map_natCast C, MvPolynomial.monomial_eq]
      simp
    rw [hcast] at hd₁
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₁)
  subst hd₁_eq
  -- `d₂ ∈ (pderiv j.succ f).support` implies `d₂ + single j.succ 1 ∈ f.support`
  have hne := MvPolynomial.mem_support_iff.mp hd₂
  rw [MvPolynomial.coeff_pderiv] at hne
  have hf_mem : d₂ + Finsupp.single j.succ 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hne
    exact hne rfl
  have hbound := hf (d₂ + Finsupp.single j.succ 1) hf_mem
  simp only [Finsupp.add_apply, Finsupp.single_apply] at hbound ⊢
  have h0c : (j.castSucc = (0 : Fin (e + 2))) ↔ j.val = 0 := by
    rw [Fin.ext_iff]; simp
  have h1c : (j.castSucc = (⟨1, by omega⟩ : Fin (e + 2))) ↔ j.val = 1 := by
    rw [Fin.ext_iff]; simp
  have h0s : j.succ ≠ (0 : Fin (e + 2)) := Fin.succ_ne_zero j
  have h1s : (j.succ = (⟨1, by omega⟩ : Fin (e + 2))) ↔ j.val = 0 := by
    rw [Fin.ext_iff]; simp
  split_ifs at hbound ⊢ <;> simp_all <;> omega

theorem truncTarget_weight :
    ∀ d ∈ (truncTarget p e).support, 2 * d (0 : Fin (e + 2)) + d ⟨1, by omega⟩ ≤ p - 2 := by
  classical
  -- Express `truncTarget p e` as a single monomial so its support is at most `{d₀}`.
  let d₀ : Fin (e + 2) →₀ ℕ :=
    Finsupp.single (⟨1, by omega⟩ : Fin (e + 2)) (p - 2) +
      ∑ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0, Finsupp.single b.succ (p - 1)
  have hmono : truncTarget p e = monomial d₀ (1 : ZMod p) := by
    unfold truncTarget
    have hprod : ∀ s : Finset (Fin (e + 1)),
        ∏ b ∈ s, (X b.succ : MvPolynomial (Fin (e + 2)) (ZMod p)) ^ (p - 1) =
          monomial (∑ b ∈ s, Finsupp.single b.succ (p - 1)) (1 : ZMod p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [MvPolynomial.X_pow_eq_monomial, hprod, MvPolynomial.monomial_mul_monomial, one_mul]
  intro d hd
  rw [hmono] at hd
  have heq : d = d₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst heq
  have h0 : d₀ (0 : Fin (e + 2)) = 0 := by
    simp only [d₀, Finsupp.add_apply, Finsupp.finsetSum_apply]
    have h01 : (⟨1, by omega⟩ : Fin (e + 2)) ≠ (0 : Fin (e + 2)) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h1 : Finsupp.single (⟨1, by omega⟩ : Fin (e + 2)) (p - 2) (0 : Fin (e + 2)) = 0 :=
      Finsupp.single_eq_of_ne h01.symm
    have h2 : ∑ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0,
        Finsupp.single b.succ (p - 1) (0 : Fin (e + 2)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (Fin.succ_ne_zero b).symm
    rw [h1, h2, add_zero]
  have h1 : d₀ (⟨1, by omega⟩ : Fin (e + 2)) = p - 2 := by
    simp only [d₀, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_eq_same]
    have h2 : ∑ b ∈ (Finset.univ : Finset (Fin (e + 1))).erase 0,
        Finsupp.single b.succ (p - 1) (⟨1, by omega⟩ : Fin (e + 2)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have hne : b.succ ≠ (⟨1, by omega⟩ : Fin (e + 2)) := by
        intro heq
        apply hb0
        ext
        have := congrArg Fin.val heq
        simp [Fin.val_succ] at this
        simpa using this
      exact Finsupp.single_eq_of_ne hne.symm
    rw [h2, add_zero]
  rw [h0, h1]
  omega

theorem shiftDeriv_iterate_truncTarget_weight (r : ℕ) :
    ∀ d ∈ ((shiftDeriv p e)^[r] (truncTarget p e)).support,
      2 * d (0 : Fin (e + 2)) + d ⟨1, by omega⟩ ≤ (p - 2) + r := by
  induction r with
  | zero => simpa using truncTarget_weight
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact shiftDeriv_weight_step ((p - 2) + r) ih

/-- **Main Truncated-Ring Derivation Theorem**: for every prime `p` and `e : ℕ`,
`(shiftDeriv p e)^[p - 1] (truncTarget p e)` lies in the ideal `(X_0^p, ..., X_{e+1}^p)`. -/
theorem inIdeal_shiftDeriv_pred_truncTarget [Fact p.Prime] :
    inIdeal p ((shiftDeriv p e)^[p - 1] (truncTarget p e)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Apply `(shiftDeriv p e)^[p - 1]` to `shiftDeriv (truncParent) + X 0 * truncTarget ∈ inIdeal p`.
  have h1 : inIdeal p ((shiftDeriv p e)^[p - 1]
      (shiftDeriv p e (truncParent p e) + X (0 : Fin (e + 2)) * truncTarget p e)) :=
    inIdeal_shiftDeriv_iterate (p - 1) inIdeal_shiftDeriv_truncParent_add
  rw [shiftDeriv_iterate_add, ← Function.iterate_succ_apply,
    show (p - 1).succ = p by omega, shiftDeriv_iterate_p_eq_zero, zero_add,
    shiftDeriv_iterate_X_zero_mul] at h1
  -- Cancel the `X 0` factor using the weight bound `2 * d 0 ≤ 2 * p - 3`, i.e. `d 0 + 1 < p`.
  intro d hd
  have hd_mul : d + Finsupp.single (0 : Fin (e + 2)) 1 ∈
      (X (0 : Fin (e + 2)) * (shiftDeriv p e)^[p - 1] (truncTarget p e)).support := by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    rw [mul_comm, MvPolynomial.coeff_mul_X]
    exact hd
  rcases h1 (d + Finsupp.single (0 : Fin (e + 2)) 1) hd_mul with ⟨b, hb⟩
  by_cases hb0 : b = (0 : Fin (e + 2))
  · subst hb0
    have hw := shiftDeriv_iterate_truncTarget_weight (p := p) (e := e) (p - 1) d hd
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hb
    omega
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hb0, add_zero] at hb
    exact ⟨b, hb⟩

end TruncatedDerivation

end TruthMines.Results.FrobeniusBidegreeNrcBarrier
