module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PadicComposition
public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowerBounds

/-!
# Ideal Prouhet–Tarry–Escott pairs of every size over every ℤ_[p]

Take consecutive roots 0, …, k for the first polynomial. For p^s > k,
every shift by a multiple of p^s k! still splits into distinct linear factors.
After rescaling around each root, the polynomial to solve is linear modulo p.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.Padic

open Polynomial Finset Core.Algebra.IdealPte

variable {p k s : ℕ} [Fact p.Prime]

private lemma separation (hs : k < p^s) (i j : Fin (k+1))
    (h : (p : ℤ_[p])^s ∣ (i.val : ℤ_[p]) - j.val) : i = j := by
  have hd : (p : ℤ)^s ∣ (i.val : ℤ) - j.val := by
    rw [← PadicInt.pow_p_dvd_int_iff]
    push_cast
    exact h
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    omega)
  exact Fin.ext (by omega)

private lemma ratio {z : ℤ_[p]} (h : ¬ (p : ℤ_[p])^s ∣ z) :
    ∃ d : ℤ_[p], z * d = p^s ∧ PadicInt.toZMod d = 0 := by
  obtain ⟨d, hd⟩ := (ValuationRing.dvd_total ((p : ℤ_[p])^s) z).resolve_left h
  refine ⟨d, hd.symm, ?_⟩
  rw [mod_p_zero, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
  intro hu
  apply h
  rw [hd]
  simpa only [mul_one] using mul_dvd_mul_left z (hu.dvd (a := 1))

/-- At each of the k+1 consecutive points, the product of the other
k differences divides k!. Apply the k-th forward difference to the
monic polynomial with precisely those k other roots. -/
private lemma factorial_at_root (i : Fin (k+1)) :
    (∏ j ∈ univ.erase i, ((i.val : ℤ_[p]) - j.val)) ∣ (k.factorial : ℤ_[p]) := by
  let P : (ℤ_[p])[X] := ∏ j ∈ univ.erase i, (X - C (j.val : ℤ_[p]))
  have hm : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : P.natDegree = k := by
    unfold P
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have he := congrFun P.fwdDiff_iter_degree_eq_factorial (0 : ℤ_[p])
  rw [hd, fwdDiff_iter_eq_sum_shift, hm.leadingCoeff, Pi.smul_apply, one_smul, Pi.natCast_apply] at he
  rw [← he]
  apply Finset.dvd_sum
  intro j hj
  let l : Fin (k+1) := ⟨j, mem_range.mp hj⟩
  simp only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  change _ ∣ P.eval (l.val : ℤ_[p])
  simp only [P, eval_prod, eval_sub, eval_X, eval_C]
  by_cases h : l = i
  · rw [h]
  · rw [Finset.prod_eq_zero (f := fun x => (l.val : ℤ_[p]) - x.val) (mem_erase.mpr ⟨h, mem_univ l⟩) (by simp)]
    exact dvd_zero _

private lemma shifted_root (hs : k < p^s) (c : ℤ_[p])
    (hc : (p : ℤ_[p])^s * k.factorial ∣ c) (i : Fin (k+1)) :
    ∃ z : ℤ_[p], (p : ℤ_[p])^s ∣ z - i.val ∧
      (∏ j : Fin (k+1), (z - j.val)) = c := by
  let T := univ.erase i
  let δ (j : Fin (k+1)) := (i.val : ℤ_[p]) - j.val
  have hex (j : Fin (k+1)) : ∃ d : ℤ_[p],
      j ∈ T → δ j * d = p^s ∧ PadicInt.toZMod d = 0 := by
    by_cases h : j ∈ T
    · obtain ⟨d, hd⟩ := ratio (show ¬ (p : ℤ_[p])^s ∣ δ j from
        fun h' => (mem_erase.mp h).1 (separation hs i j h').symm)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose d hd using hex
  obtain ⟨u, hu⟩ := (mul_dvd_mul_left ((p : ℤ_[p])^s) (factorial_at_root i)).trans hc
  let Q : (ℤ_[p])[X] := X * (∏ j ∈ T, (1 + C (d j) * X)) - C u
  have hr : Q.map PadicInt.toZMod = X - C (PadicInt.toZMod u) := by
    have hprod : (∏ j ∈ T, (1 + C (d j) * X)).map PadicInt.toZMod = 1 := by
      rw [Polynomial.map_prod]
      exact prod_eq_one fun j hj => by simp [(hd j hj).2]
    rw [show Q = _ from rfl, Polynomial.map_sub, Polynomial.map_mul, hprod, mul_one, map_X, map_C]
  obtain ⟨v, hv, _⟩ := lift_simple Q (PadicInt.toZMod u) (by simp [hr]) (by simp [hr])
  simp only [Q, eval_sub, eval_mul, eval_X, eval_prod, eval_add, eval_C, eval_one,
    sub_eq_zero] at hv
  refine ⟨i.val + p^s * v, by rw [add_sub_cancel_left]; exact dvd_mul_right _ _, ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ i), add_sub_cancel_left]
  have hfac (j) (hj : j ∈ T) :
      (i.val : ℤ_[p]) + p^s * v - j.val = δ j * (1 + d j * v) := by
    rw [mul_add, mul_one, ← mul_assoc, (hd j hj).1]
    unfold δ
    ring
  rw [prod_congr (s₂ := T) rfl hfac, prod_mul_distrib, hu, ← hv]
  unfold T δ
  ring

/-- For every multiple of p^s k! with k < p^s, the corresponding shift of
the consecutive-root polynomial of degree k+1 splits with simple roots. -/
theorem consecutive_shift (hs : k < p^s) (c : ℤ_[p]) (hc : (p : ℤ_[p])^s * k.factorial ∣ c) :
    ∃ y : Fin (k+1) → ℤ_[p], Function.Injective y ∧
      (∀ i, (p : ℤ_[p])^s ∣ y i - i.val) ∧
      monicTuplePoly (fun i : Fin (k+1) => (i.val : ℤ_[p])) - monicTuplePoly y = C c := by
  choose y hy hr using shifted_root hs c hc
  have hi : Function.Injective y := by
    intro i j h
    have hh := dvd_sub (hy j) (hy i)
    rw [h, sub_sub_sub_cancel_left] at hh
    exact separation hs i j hh
  let x (i : Fin (k+1)) := (i.val : ℤ_[p])
  have hd : (monicTuplePoly x).natDegree = k+1 := by
    rw [monicTuplePoly, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  have hm : (monicTuplePoly x).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hm' := hm.sub_of_left (degree_lt_degree
    (show (C c).natDegree < (monicTuplePoly x).natDegree by rw [natDegree_C, hd]; omega))
  refine ⟨y, hi, hy, ?_⟩
  have he : monicTuplePoly y = monicTuplePoly x - C c := by
    refine monicTuplePoly_eq_of_roots hm' (by rwa [natDegree_sub_C]) hi fun i => ?_
    rw [eval_sub, eval_monicTuplePoly, eval_C, sub_eq_zero]
    exact hr i
  rw [he, sub_sub_cancel]

/-- Every size admits a distinct-root ideal pair over every ring of p-adic
integers with a prescribed nonzero constant divisible by p^s k! for p^s > k. -/
theorem all_sizes (hs : k < p^s) {c : ℤ_[p]} (hn : c ≠ 0)
    (hc : (p : ℤ_[p])^s * k.factorial ∣ c) :
    ∃ x y : Fin (k+1) → ℤ_[p], Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c := by
  obtain ⟨y, hi, _, he⟩ := consecutive_shift hs c hc
  exact ⟨_, y, Nat.cast_injective.comp Fin.val_injective, hi, hn, he⟩

/-- A nonzero ideal pair of every positive size, including p ≤ k+1. -/
theorem exists_pair (p k : ℕ) [Fact p.Prime] :
    ∃ (x y : Fin (k+1) → ℤ_[p]) (c : ℤ_[p]), Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c := by
  have hp := (Fact.out : p.Prime)
  have hn : (p : ℤ_[p])^(Nat.log p k + 1) * k.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨x, y, hx, hy, he⟩ := all_sizes (Nat.lt_pow_succ_log_self hp.one_lt k) hn dvd_rfl
  exact ⟨x, y, _, hx, hy, he⟩

/-- Complete description of the possible nonzero constants throughout the
interval from φ(p^s) to p^s − 1 for p ≥ 5 (and whenever the two inequalities
hold). Every allowed value is attained with simple roots. -/
theorem constant_iff (ht : threshold p s ≤ k) (hs : k < p^s) {c : ℤ_[p]} (hn : c ≠ 0) :
    (∃ x y : Fin (k+1) → ℤ_[p], Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c) ↔ (p : ℤ_[p])^s * k.factorial ∣ c := by
  refine ⟨?_, all_sizes hs hn⟩
  rintro ⟨_, _, _, _, he⟩
  exact threshold_factorial he.2 ht

end TruthMines.Results.ProuhetTarryEscottDivisibility.Padic
