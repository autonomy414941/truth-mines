module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Gauss sums under relatively prime squarefree level extensions

The induced character has the native Mathlib conductor and level. A single new prime is
handled by a vanishing complete additive sum, with the prime-multiple terms giving the
primitive-level Gauss sum. This provides the character weights in Gallagher's pre-sifted
large sieve.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open Finset Complex DirichletCharacter

private theorem sum_residues_as_range {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A]
    (F : ZMod q → A) : (∑ a : ZMod q, F a) = ∑ a ∈ range q, F (a : ZMod q) := by
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q)) (fun a _ => a.val)
    (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ ?_
  · intro a ha
    exact ZMod.val_cast_of_lt (mem_range.mp ha)
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intros; rfl

private theorem lift_prime_apply_nat {q p : ℕ} (hp : p.Prime)
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.changeLevel (dvd_mul_right q p) (n : ZMod (q*p)) =
      if p ∣ n then 0 else χ (n : ZMod q) := by
  by_cases h : p ∣ n
  · rw [ite_eq_left h]
    apply MulChar.map_nonunit
    intro hu
    have hc := (ZMod.isUnit_iff_coprime n (q*p)).mp hu
    exact ((hp.coprime_iff_not_dvd).mp (Nat.coprime_mul_iff_right.mp hc).2.symm) h
  · rw [ite_eq_right h]
    by_cases hq : n.Coprime q
    · have hn : n.Coprime (q*p) := Nat.coprime_mul_iff_right.mpr
        ⟨hq, ((hp.coprime_iff_not_dvd).mpr h).symm⟩
      rw [← ZMod.coe_unitOfCoprime n hn, changeLevel_eq_cast_of_dvd,
        ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_right q p)]
    · rw [χ.map_nonunit (fun h => hq ((ZMod.isUnit_iff_coprime n q).mp h)),
        MulChar.map_nonunit]
      intro hu
      exact hq (Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime n (q*p)).mp hu)).1

private theorem sum_unrestricted_extension_zero {q p : ℕ} [NeZero q] [NeZero (q*p)]
    (hp : p.Prime) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ range (q*p), χ (n : ZMod q) * ZMod.stdAddChar (n : ZMod (q*p))) = 0 := by
  let c := ZMod.castHom (dvd_mul_right q p) (ZMod q)
  let e := ZMod.stdAddChar (N := q*p)
  let F : ZMod (q*p) → ℂ := fun a => χ (c a) * e a
  have he : e (q : ZMod (q*p)) ≠ 1 := by
    intro h
    have hz : (q : ZMod (q*p)) = 0 := ZMod.injective_stdAddChar
      (h.trans (AddChar.map_zero_eq_one _).symm)
    have hd := (ZMod.natCast_eq_zero_iff q (q*p)).mp hz
    have hh := Nat.le_of_dvd (NeZero.pos q) hd
    nlinarith [hp.one_lt, NeZero.pos q]
  have hshift (a : ZMod (q*p)) : F (a+(q : ZMod (q*p))) = F a * e (q : ZMod (q*p)) := by
    have hc : c (q : ZMod (q*p)) = 0 := by simp [c]
    simp [F, map_add, hc, AddChar.map_add_eq_mul, mul_assoc]
  have hsum : (∑ a, F a) = ∑ a, F (a+(q : ZMod (q*p))) := by
    exact (Fintype.sum_equiv (Equiv.addRight (q : ZMod (q*p))) _ _ (fun _ => rfl)).symm
  simp_rw [hshift, ← Finset.sum_mul] at hsum
  have hz : (∑ a, F a) = 0 := by
    by_contra hn
    exact he (mul_left_cancel₀ hn (by simpa only [mul_one] using hsum.symm))
  rw [sum_residues_as_range F] at hz
  simpa [F,c,e] using hz

/-- Increasing the level from q to qp for a prime p multiplies the Gauss sum
by -χ(p). The proof holds for any character of level q. -/
theorem gaussSum_changeLevel_prime {q p : ℕ} [NeZero q] [NeZero (q*p)]
    (hp : p.Prime) (χ : DirichletCharacter ℂ q) :
    gaussSum (χ.changeLevel (dvd_mul_right q p)) (ZMod.stdAddChar (N := q*p)) =
      -χ (p : ZMod q) * gaussSum χ (ZMod.stdAddChar (N := q)) := by
  classical
  let F : ℕ → ℂ := fun n => χ (n : ZMod q) * ZMod.stdAddChar (n : ZMod (q*p))
  let U := range (q*p)
  have hzero : (∑ n ∈ U, F n) = 0 := sum_unrestricted_extension_zero hp χ
  have hmult : (∑ n ∈ U.filter (fun n => p ∣ n), F n) =
      χ (p : ZMod q) * gaussSum χ (ZMod.stdAddChar (N := q)) := by
    rw [gaussSum, sum_residues_as_range, Finset.mul_sum]
    refine Finset.sum_bij' (fun n _ => n/p) (fun a _ => p*a) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := (mem_filter.mp hn).1
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [U] using hn'))
    · intro a ha
      exact mem_filter.mpr ⟨mem_range.mpr (by
        simpa [mul_comm p q] using Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hp.pos), dvd_mul_right _ _⟩
    · intro n hn
      exact Nat.mul_div_cancel' (mem_filter.mp hn).2
    · intro a _
      rw [Nat.mul_comm, Nat.mul_div_cancel _ hp.pos]
    · intro n hn
      have hn' : n = p*(n/p) := (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      have hadd : ZMod.stdAddChar (n : ZMod (q*p)) =
          ZMod.stdAddChar ((n/p : ℕ) : ZMod q) := by
        have he1 := ZMod.stdAddChar_coe (N := q*p) (n : ℤ)
        have he2 := ZMod.stdAddChar_coe (N := q) ((n/p : ℕ) : ℤ)
        simp only [Int.cast_natCast, Nat.cast_mul] at he1 he2
        rw [he1, he2]
        congr 1
        have hnc : (n:ℂ) = (p:ℂ) * ((n/p:ℕ):ℂ) := by exact_mod_cast hn'
        rw [hnc]
        have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
        field_simp
      change F n = _
      dsimp [F]
      rw [hadd]
      have hncast : (n : ZMod q) = (p : ZMod q) * ((n/p : ℕ) : ZMod q) := by
        rw [← Nat.cast_mul, ← hn']
      rw [hncast, map_mul]
      ring
  rw [gaussSum, sum_residues_as_range]
  have hsum : (∑ n ∈ U, F n) = (∑ n ∈ U.filter (fun n => p ∣ n), F n) +
      ∑ n ∈ U.filter (fun n => ¬p ∣ n), F n := (sum_filter_add_sum_filter_not U (fun n => p ∣ n) F).symm
  have hrestrict : (∑ n ∈ range (q*p), χ.changeLevel (dvd_mul_right q p) (n : ZMod (q*p)) *
      ZMod.stdAddChar (n : ZMod (q*p))) = ∑ n ∈ U.filter (fun n => ¬p ∣ n), F n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [lift_prime_apply_nat hp]
    split_ifs <;> simp_all [F]
  rw [hrestrict, neg_mul, ← hmult]
  rw [hzero] at hsum
  linear_combination -hsum


private theorem gaussSum_changeLevel_congr {q m n : ℕ} [NeZero m] [NeZero n]
    (h : m = n) (χ : DirichletCharacter ℂ q) (hm : q ∣ m) (hn : q ∣ n) :
    gaussSum (χ.changeLevel hm) (ZMod.stdAddChar (N := m)) =
      gaussSum (χ.changeLevel hn) (ZMod.stdAddChar (N := n)) := by
  subst n
  rfl

/-- The classical induced Gauss sum formula for a squarefree cofactor coprime
to the original level. It holds for every character, not just primitive ones. -/
theorem gaussSum_changeLevel_squarefree (r : ℕ) :
    ∀ (q : ℕ) [NeZero q] [NeZero (q*r)] (χ : DirichletCharacter ℂ q),
      Squarefree r → q.Coprime r →
      gaussSum (χ.changeLevel (dvd_mul_right q r)) (ZMod.stdAddChar (N := q*r)) =
        (ArithmeticFunction.moebius r : ℂ) * χ (r : ZMod q) *
          gaussSum χ (ZMod.stdAddChar (N := q)) := by
  induction r using Nat.recOnPrimeCoprime with
  | zero =>
      intro q _ _ χ h _
      exact (not_squarefree_zero h).elim
  | prime_pow p k hp =>
      intro q _ _ χ hs hcop
      rcases eq_or_ne k 0 with rfl | hk
      · rw [gaussSum_changeLevel_congr (show q*p^0 = q by simp) χ _ (dvd_refl q),
          changeLevel_self]
        simp
      · have hk1 : k = 1 := (Nat.squarefree_pow_iff hp.ne_one hk).mp hs |>.2
        subst k
        let _ : NeZero (q*p) := ⟨Nat.mul_ne_zero (NeZero.ne q) hp.ne_zero⟩
        rw [gaussSum_changeLevel_congr (show q*p^1 = q*p by simp) χ _ (dvd_mul_right q p),
          gaussSum_changeLevel_prime hp]
        simp [ArithmeticFunction.moebius_apply_prime hp]
  | coprime a b ha hb hab iha ihb =>
      intro q _ _ χ hsq hcop
      have hq0 : q ≠ 0 := NeZero.ne q
      have hqa : q.Coprime a := (Nat.coprime_mul_iff_right.mp hcop).1
      have hqb : q.Coprime b := (Nat.coprime_mul_iff_right.mp hcop).2
      have hsa : Squarefree a := (Nat.squarefree_mul hab).mp hsq |>.1
      have hsb : Squarefree b := (Nat.squarefree_mul hab).mp hsq |>.2
      let _ : NeZero (q*a) := ⟨Nat.mul_ne_zero hq0 (by omega)⟩
      let _ : NeZero ((q*a)*b) := ⟨Nat.mul_ne_zero (NeZero.ne (q*a)) (by omega)⟩
      have hqab : (q*a).Coprime b := Nat.coprime_mul_iff_left.mpr ⟨hqb,hab⟩
      have hqa' := iha q χ hsa hqa
      have hqb' := ihb (q*a) (χ.changeLevel (dvd_mul_right q a)) hsb hqab
      rw [gaussSum_changeLevel_congr (Nat.mul_assoc q a b).symm χ _
          (dvd_trans (dvd_mul_right q a) (dvd_mul_right (q*a) b)),
        changeLevel_trans χ (dvd_mul_right q a) (dvd_mul_right (q*a) b), hqb',hqa']
      have heval : χ.changeLevel (dvd_mul_right q a) (b : ZMod (q*a)) = χ (b : ZMod q) := by
        simpa only [Int.cast_natCast] using
          changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q a) hqab.symm.isCoprime
      rw [heval, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
        Int.cast_mul, Nat.cast_mul, map_mul]
      ring

/-- A coprime squarefree cofactor leaves the squared Gauss-sum norm of a primitive
character equal to its original conductor. -/
theorem norm_gaussSum_sq_changeLevel {q r : ℕ} [NeZero q] [NeZero (q*r)]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hr : Squarefree r)
    (hcop : q.Coprime r) :
    ‖gaussSum (χ.changeLevel (dvd_mul_right q r)) (ZMod.stdAddChar (N := q*r))‖ ^ 2 = q := by
  have hmu : ‖(ArithmeticFunction.moebius r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr, Int.cast_one]
  have hn : ‖χ (r : ZMod q)‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime r hcop.symm, DirichletCharacter.unit_norm_eq_one]
  rw [gaussSum_changeLevel_squarefree r q χ hr hcop, norm_mul, norm_mul,
    hmu,hn,one_mul,one_mul]
  exact norm_gaussSum_sq hχ

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
