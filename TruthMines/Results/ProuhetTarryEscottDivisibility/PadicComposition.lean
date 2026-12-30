module

public import TruthMines.Core.Algebra.IdealPte
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplying the size of an ideal PTE pair by p

Every fibre of (X^p − X)/p on the p-adic integers has p distinct elements,
one in each residue class. Pulling back two split monic polynomials of
degree n along this map and clearing p^n preserves constant difference.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.Padic

open Polynomial Core.Algebra.IdealPte

variable {p n : ℕ} [Fact p.Prime]

lemma mod_p_zero (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

/-- Lift a simple residue root while retaining its residue class. -/
lemma lift_simple (P : (ℤ_[p])[X]) (a : ZMod p)
    (hz : (P.map PadicInt.toZMod).eval a = 0)
    (hd : (derivative (P.map PadicInt.toZMod)).eval a ≠ 0) :
    ∃ z : ℤ_[p], P.eval z = 0 ∧ PadicInt.toZMod z = a := by
  let b := (a.val : ℤ_[p])
  have hb : PadicInt.toZMod b = a := by simp [b]
  have hv : ‖aeval b P‖ < 1 := by
    rw [coe_aeval_eq_eval, PadicInt.norm_lt_one_iff_dvd, ← mod_p_zero, ← eval_map_apply, hb]
    exact hz
  have hu : ‖aeval b (derivative P)‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [coe_aeval_eq_eval, PadicInt.norm_lt_one_iff_dvd, ← mod_p_zero, ← eval_map_apply,
      ← derivative_map, hb]
    exact hd
  obtain ⟨z, hr, hc, _⟩ := hensels_lemma (F := P) (a := b) (by rwa [hu, one_pow])
  rw [hu, PadicInt.norm_lt_one_iff_dvd, ← mod_p_zero, map_sub, hb, sub_eq_zero] at hc
  exact ⟨z, by rwa [coe_aeval_eq_eval] at hr, hc⟩

/-- Distinct simple residue roots give a splitting over the p-adic integers. -/
theorem split_simple (P : (ℤ_[p])[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (a : Fin n → ZMod p) (hi : Function.Injective a)
    (hz : ∀ i, (P.map PadicInt.toZMod).eval (a i) = 0)
    (hu : ∀ i, (derivative (P.map PadicInt.toZMod)).eval (a i) ≠ 0) :
    ∃ x : Fin n → ℤ_[p], Function.Injective x ∧ monicTuplePoly x = P ∧ ∀ i, P.eval (x i) = 0 := by
  choose x hr hc using fun i => lift_simple P (a i) (hz i) (hu i)
  have hinj : Function.Injective x := by
    intro i j h
    apply hi
    rw [← hc i, ← hc j, h]
  exact ⟨x, hinj, monicTuplePoly_eq_of_roots hm hd hinj hr, hr⟩

private lemma fibre (u : ℤ_[p]) :
    ∃ x : Fin p → ℤ_[p], Function.Injective x ∧
      monicTuplePoly x = X^p - (X + C (p * u)) ∧ ∀ i, x i ^ p - x i = p * u := by
  let P : (ℤ_[p])[X] := X^p - (X + C (p * u))
  have hl : (X + C (p * u)).natDegree < p := by
    rw [natDegree_X_add_C]
    exact (Fact.out : p.Prime).one_lt
  have hm : P.Monic :=
    monic_X_pow_sub (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hl))
  have hd : P.natDegree = p := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using hl), natDegree_X_pow]
  let a : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by simp)
  have he : P.map PadicInt.toZMod = X^p - X := by simp [P]
  have hz (i : Fin p) : (P.map PadicInt.toZMod).eval (a i) = 0 := by
    simp [he, ZMod.pow_card]
  have hu (i : Fin p) : (derivative (P.map PadicInt.toZMod)).eval (a i) ≠ 0 := by
    simp [he, derivative_X_pow]
  obtain ⟨x, hi, hx, hr⟩ := split_simple P hm hd a a.injective hz hu
  refine ⟨x, hi, hx, fun i => ?_⟩
  have h := hr i
  simp only [P, eval_sub, eval_pow, eval_X, eval_add, eval_C, sub_eq_zero] at h
  rw [h, add_sub_cancel_left]

private lemma pullback (x : Fin n → ℤ_[p]) (hi : Function.Injective x) :
    ∃ y : Fin (n*p) → ℤ_[p], Function.Injective y ∧
      ∀ z u : ℤ_[p], z^p - z = p * u →
        (monicTuplePoly y).eval z = p^n * (monicTuplePoly x).eval u := by
  choose v hv he hr using fun i => fibre (x i)
  let e := (finProdFinEquiv (m := n) (n := p)).symm
  let f (ij : Fin n × Fin p) := v ij.1 ij.2
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    change v i j = v i' j' at h
    have hc := hr i j
    rw [h, hr] at hc
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hii := hi (mul_left_cancel₀ hp hc.symm)
    subst i'
    rw [hv i h]
  refine ⟨f ∘ e, hf.comp e.injective, fun z u hzu => ?_⟩
  have hfac (i : Fin n) : (∏ j, (z - v i j)) = p * (u - x i) := by
    rw [← eval_monicTuplePoly, he, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C,
      ← sub_sub, hzu, mul_sub]
  rw [eval_monicTuplePoly, Fintype.prod_equiv e (fun i => z - (f ∘ e) i) (fun ij => z - f ij) (fun _ => rfl),
    Fintype.prod_prod_type, eval_monicTuplePoly]
  simp only [f, hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Pullback preserves distinct roots and multiplies the constant by p^n. -/
theorem compose {x y : Fin n → ℤ_[p]} {c : ℤ_[p]}
    (hx : Function.Injective x) (hy : Function.Injective y) (h : IsIdealPtePolyPair x y c) :
    ∃ X Y : Fin (n*p) → ℤ_[p], Function.Injective X ∧ Function.Injective Y ∧
      IsIdealPtePolyPair X Y (p^n * c) := by
  obtain ⟨x', hx', h₁⟩ := pullback x hx
  obtain ⟨y', hy', h₂⟩ := pullback y hy
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let : Infinite ℤ_[p] := Infinite.of_injective _ (Nat.cast_injective (R := ℤ_[p]))
  refine ⟨x', y', hx', hy', mul_ne_zero (pow_ne_zero _ hp) h.1, Polynomial.funext fun z => ?_⟩
  have hdiv : (p : ℤ_[p]) ∣ z^p - z := by
    rw [← mod_p_zero, map_sub, map_pow, ZMod.pow_card, sub_self]
  obtain ⟨u, hu⟩ := hdiv
  rw [eval_sub, h₁ z u hu, h₂ z u hu, ← mul_sub, ← eval_sub, h.2, eval_C, eval_C]

end TruthMines.Results.ProuhetTarryEscottDivisibility.Padic
