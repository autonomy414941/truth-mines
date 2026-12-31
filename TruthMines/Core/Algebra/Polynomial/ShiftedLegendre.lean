/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real shifted Legendre polynomials: equation and simple interior zeros

The existing integer shifted Legendre polynomial is used directly, after
mapping its coefficients to the real field. The sign convention is
(P_k(1-2x)). Rodrigues' identity yields the shifted differential
equation and, by Rolle's theorem on the successive derivatives of
(x^k(1-x)^k), all of its distinct simple roots in ((0,1)).
See DLMF 18.5(ii), 18.2(vi), and 14.2.1.
-/

@[expose] public noncomputable section

open Polynomial Set Finset
namespace TruthMines.Core.Algebra.Polynomial.ShiftedLegendre

/-- Real coefficient realization of Mathlib's shifted Legendre polynomial. -/
abbrev shiftedLegendreReal (k : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre k).map (Int.castRingHom ℝ)

private def weight : ℝ[X] := X * (1-X)

private theorem weight_deriv : derivative weight = 1-2*X := by
  simp [weight, derivative_mul, derivative_sub]
  ring

private theorem weight_deriv₂ : derivative (1-2*(X:ℝ[X])) = -2 := by
  simp [derivative_sub, derivative_mul]

private theorem rodrigues (k : ℕ) :
    (k.factorial : ℝ[X]) * shiftedLegendreReal k = derivative^[k] (weight^k) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq k)
  rw [← Polynomial.iterate_derivative_map] at h
  simpa [weight, shiftedLegendreReal, mul_pow] using h

private theorem L_degree (k : ℕ) : (shiftedLegendreReal k).natDegree = k := by
  rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α:=ℝ)),
    Polynomial.natDegree_shiftedLegendre]

private theorem L_ne (k : ℕ) : shiftedLegendreReal k ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp [shiftedLegendreReal, Polynomial.coeff_shiftedLegendre] at h0

private theorem L_zero_eval (k : ℕ) : (shiftedLegendreReal k).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp [shiftedLegendreReal, Polynomial.coeff_shiftedLegendre]

private theorem seed_identity (k : ℕ) :
    weight * derivative (weight^k) =
      (k : ℝ[X]) * (1-2*X) * weight^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow_succ,weight_deriv, pow_succ, Nat.cast_succ]
    simp only [map_add, C_eq_natCast, map_one]
    ring

private theorem derivative_identity (k j : ℕ) :
    let q := derivative^[j] (weight^k)
    weight * derivative (derivative q) +
      ((j:ℝ[X])+1-(k:ℝ[X]))*(1-2*X)*derivative q +
      ((j:ℝ[X])+1)*(2*(k:ℝ[X])-(j:ℝ[X]))*q = 0 := by
  induction j with
  | zero =>
    dsimp
    have h := congrArg derivative (seed_identity k)
    simp only [derivative_mul, weight_deriv, weight_deriv₂,
      derivative_natCast, zero_mul, zero_add] at h
    linear_combination h
  | succ j ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    have h := congrArg derivative ih
    simp only [derivative_add, derivative_mul, derivative_sub,
      derivative_natCast, derivative_one, zero_add, add_zero,
      sub_zero, zero_sub, zero_mul, mul_zero, weight_deriv,
      derivative_zero, derivative_X] at h
    have htwo : derivative (2:ℝ[X]) = 0 := by simp
    rw [htwo] at h
    simp only [zero_mul,zero_add,mul_zero] at h
    push_cast
    linear_combination h

/-- The exact shifted Legendre ODE, as an identity of real polynomials. -/
theorem shiftedLegendre_equation (k : ℕ) :
    X*(1-X) * derivative (derivative (shiftedLegendreReal k)) +
      (1-2*X)*derivative (shiftedLegendreReal k) + (k:ℝ[X])*((k:ℝ[X])+1)*shiftedLegendreReal k = 0 := by
  have h := derivative_identity k k
  dsimp only at h
  rw [← rodrigues] at h
  simp only [derivative_mul, derivative_natCast, zero_mul, zero_add] at h
  have hk : (k.factorial : ℝ[X]) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hz : (k.factorial : ℝ[X]) * (X*(1-X) * derivative (derivative (shiftedLegendreReal k)) +
      (1-2*X)*derivative (shiftedLegendreReal k) + (k:ℝ[X])*((k:ℝ[X])+1)*shiftedLegendreReal k) = 0 := by
    unfold weight at h
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left hk

/-- Normalization of the real polynomial at the endpoint zero. -/
theorem shiftedLegendre_eval_zero (k : ℕ) : (shiftedLegendreReal k).eval 0 = 1 :=
  L_zero_eval k

private theorem iter_ne (k j : ℕ) (hj : j ≤ k) :
    derivative^[j] (weight^k) ≠ 0 := by
  intro h
  have hz : derivative^[k] (weight^k) = 0 := by
    calc
      derivative^[k] (weight^k) = derivative^[(k-j)+j] (weight^k) := by congr 1; omega
      _ = 0 := by rw [Function.iterate_add_apply,h]; simp
  rw [← rodrigues] at hz
  exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (L_ne k)) hz

private theorem iter_endpoints (k j : ℕ) (hj : j < k) :
    let q := derivative^[j] (weight^k)
    q.eval 0 = 0 ∧ q.eval 1 = 0 := by
  let q := derivative^[j] (weight^k)
  have hd0 : (X:ℝ[X])^k ∣ weight^k := by
    rw [weight,mul_pow]
    exact dvd_mul_right _ _
  have hd1 : (1-X:ℝ[X])^k ∣ weight^k := by
    rw [weight,mul_pow]
    exact dvd_mul_left _ _
  obtain ⟨g,hg⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hd0
  obtain ⟨h,hh⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hd1
  have hpos : k-j ≠ 0 := by omega
  change q.eval 0 = 0 ∧ q.eval 1 = 0
  constructor
  · change (derivative^[j] (weight^k)).eval 0 = 0
    simp [hg,hpos]
  · change (derivative^[j] (weight^k)).eval 1 = 0
    simp [hh,hpos]

private def innerRoots (q : ℝ[X]) : Finset ℝ :=
  q.roots.toFinset.filter (fun x => x ∈ Ioo (0:ℝ) 1)

private theorem innerRoots_mem {q : ℝ[X]} (hq : q ≠ 0) (x : ℝ) :
    x ∈ innerRoots q ↔ q.eval x = 0 ∧ x ∈ Ioo (0:ℝ) 1 := by
  simp [innerRoots, Polynomial.mem_roots hq, Polynomial.IsRoot]

private theorem innerRoots_iter_card (k j : ℕ) (hj : j ≤ k) :
    j ≤ (innerRoots (derivative^[j] (weight^k))).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    let q := derivative^[j] (weight^k)
    let s := innerRoots q
    let t := innerRoots (derivative q)
    have hq : q ≠ 0 := iter_ne k j (by omega)
    have hd : derivative q ≠ 0 := by
      simpa [q,Function.iterate_succ_apply'] using iter_ne k (j+1) hj
    have he := iter_endpoints k j (by omega)
    change q.eval 0 = 0 ∧ q.eval 1 = 0 at he
    have h0 : (0:ℝ) ∉ s := by simp [s,innerRoots]
    have h1 : (1:ℝ) ∉ s := by simp [s,innerRoots]
    have h0' : (0:ℝ) ∉ insert 1 s := by simp [h0]
    let S := insert (0:ℝ) (insert 1 s)
    have hS (x : ℝ) (hx : x ∈ S) : q.eval x = 0 ∧ 0 ≤ x ∧ x ≤ 1 := by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨he.1,by norm_num,by norm_num⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨he.2,by norm_num,by norm_num⟩
      have ha := (innerRoots_mem hq x).mp hx
      exact ⟨ha.1,ha.2.1.le,ha.2.2.le⟩
    have hcard : S.card ≤ t.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hx' := hS x hx
      have hy' := hS y hy
      obtain ⟨z,hz,hzero⟩ := exists_deriv_eq_zero hxy q.continuousOn (hx'.1.trans hy'.1.symm)
      refine ⟨z,(innerRoots_mem hd z).mpr ⟨?_,hx'.2.1.trans_lt hz.1,hz.2.trans_le hy'.2.2⟩,hz⟩
      simpa only [q.deriv] using hzero
    have hSCard : S.card = s.card+2 := by simp [S,h0',h1,Nat.add_assoc]
    have hj' := ih (by omega)
    change j ≤ s.card at hj'
    rw [Function.iterate_succ_apply']
    change j+1 ≤ t.card
    omega

/-- The real shifted Legendre polynomial has its full degree worth of
distinct roots strictly between zero and one. The multiset identity
also states that no root occurs with multiplicity greater than one. -/
theorem shiftedLegendre_simple_roots (k : ℕ) :
    ∃ s : Finset ℝ, s.card = k ∧ (∀ x∈s, x∈Ioo (0:ℝ) 1) ∧ (shiftedLegendreReal k).roots = s.val := by
  let s := innerRoots (shiftedLegendreReal k)
  have hs (x : ℝ) (hx : x ∈ s) := (innerRoots_mem (L_ne k) x).mp hx
  have he : innerRoots (derivative^[k] (weight^k)) = s := by
    ext x
    rw [innerRoots_mem (iter_ne k k le_rfl), innerRoots_mem (L_ne k)]
    rw [← rodrigues,eval_mul,eval_natCast]
    have hn : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp [hn]
  have hc : k ≤ s.card := he ▸ innerRoots_iter_card k k le_rfl
  have hroots : (shiftedLegendreReal k).roots = s.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
      (fun x hx => (hs x hx).1) (by rwa [L_degree]) (L_ne k)
  have hcard := Polynomial.card_roots' (shiftedLegendreReal k)
  rw [hroots,L_degree] at hcard
  exact ⟨s,le_antisymm (by simpa using hcard) hc,(fun x hx => (hs x hx).2),hroots⟩

end TruthMines.Core.Algebra.Polynomial.ShiftedLegendre
end
