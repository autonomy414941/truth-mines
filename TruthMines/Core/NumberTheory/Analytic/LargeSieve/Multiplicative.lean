module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Farey

/-!
# The multiplicative large sieve

For arbitrary complex coefficients supported on `N` consecutive integers,
`∑_{q ≤ Q} q / φ(q) ∑*_{χ mod q} |∑_{M < n ≤ M + N} a n χ(n)|² ≤ (N - 1 + Q²) ∑ |a n|²`,
where `∑*` runs over the primitive Dirichlet characters modulo `q` (`multiplicative_large_sieve`).
Gauss sums (`norm_gaussSum_sq`) and Parseval's identity on `(ℤ / q)ˣ` reduce it to the large sieve
at Farey fractions.

This is the mean-value input for the Bombieri–Vinogradov theorem and for zero-density estimates.

## References

* E. Bombieri, *On the large sieve*, Mathematika 12 (1965).
* H. Davenport, *Multiplicative Number Theory*, §27.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Theorem 7.13.
-/

@[expose] public section

open Finset ComplexConjugate

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

/-- A sum over residues of a function supported on units. -/
private lemma sum_eq_sum_units {q : ℕ} [NeZero q] {G : ZMod q → ℂ} (hG : ∀ a, ¬ IsUnit a → G a = 0) :
    ∑ a, G a = ∑ a : (ZMod q)ˣ, G a := by
  symm
  refine sum_of_injOn (fun a : (ZMod q)ˣ => (a : ZMod q)) Units.val_injective.injOn
    (by simp) (fun a _ ha => ?_) (fun _ _ => rfl)
  exact hG a fun hu => ha ⟨hu.unit, by simp, hu.unit_spec⟩

private lemma sum_norm_char_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ a : ZMod q, ‖χ a‖ ^ 2 = q.totient := by
  have h : ((∑ a : ZMod q, ‖χ a‖ ^ 2 : ℝ) : ℂ) = (q.totient : ℂ) := by
    push_cast
    rw [sum_eq_sum_units (fun a ha => by rw [χ.map_nonunit ha]; simp)]
    simp [DirichletCharacter.unit_norm_eq_one χ, ZMod.card_units_eq_totient]
  exact_mod_cast h

/-- The Gauss sum of a primitive Dirichlet character modulo `q` has absolute value `√q`. -/
theorem norm_gaussSum_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 = q := by
  classical
  have hconj (a : ZMod q) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [AddChar.map_neg_eq_conj]
  have h1 : ∑ n : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift n)‖ ^ 2 =
      q.totient * ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 := by
    simp only [gaussSum_mulShift_of_isPrimitive _ hχ, norm_mul, mul_pow, ← sum_mul,
      sum_norm_char_sq]
  have h2 : ((∑ n : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift n)‖ ^ 2 : ℝ) : ℂ) =
      ((q * q.totient : ℝ) : ℂ) := by
    calc ((∑ n : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift n)‖ ^ 2 : ℝ) : ℂ)
        = ∑ n : ZMod q, ∑ a, ∑ b, χ a * conj (χ b) * ZMod.stdAddChar (n * (a - b)) := by
          push_cast
          refine sum_congr rfl fun n _ => ?_
          rw [← Complex.mul_conj', gaussSum, map_sum, sum_mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [map_mul, AddChar.mulShift_apply, AddChar.mulShift_apply, hconj, mul_sub,
            sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ a, ∑ b, χ a * conj (χ b) * ∑ n : ZMod q, ZMod.stdAddChar (n * (a - b)) := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => by rw [mul_sum]
      _ = ∑ a, (q : ℂ) * ((‖χ a‖ ^ 2 : ℝ) : ℂ) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, ZMod.card]
          rw [sum_eq_single a (fun b _ hb => by simp [hb.symm]) (by simp)]
          rw [Complex.mul_conj']
          simp [mul_comm]
      _ = _ := by
          rw [← mul_sum, ← Complex.ofReal_sum, sum_norm_char_sq]
          push_cast
          ring
  have h3 : (q : ℝ) * q.totient = q.totient * ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 := by
    rw [← h1]
    exact_mod_cast h2.symm
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have : (q.totient : ℝ) * ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 = q.totient * q := by
    linarith
  exact mul_left_cancel₀ hpos.ne' this

/-- Parseval for Dirichlet characters. -/
private lemma sum_char_parseval {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, χ a * F a‖ ^ 2 =
      q.totient * ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 := by
  classical
  have : ((∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, χ a * F a‖ ^ 2 : ℝ) : ℂ) =
      ((q.totient * ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 : ℝ) : ℂ) := by
    calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ,
          F a * conj (F b) * (χ (b : ZMod q)⁻¹ * χ a) := by
          push_cast
          refine sum_congr rfl fun χ _ => ?_
          rw [← Complex.mul_conj', map_sum, sum_mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [map_mul, ← Complex.star_def, MulChar.star_apply', MulChar.inv_apply,
            Ring.inverse_unit, ZMod.inv_coe_unit]
          ring
      _ = ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, F a * conj (F b) *
          ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q)⁻¹ * χ a := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => by rw [mul_sum]
      _ = ∑ a : (ZMod q)ˣ, (q.totient : ℂ) * ((‖F a‖ ^ 2 : ℝ) : ℂ) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj]
          rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
          rw [Complex.mul_conj']
          simp [mul_comm]
      _ = _ := by push_cast; rw [mul_sum]
  exact_mod_cast this

open Classical in
/-- Primitive character sums modulo one `q` are dominated by exponential sums at `a / q`. -/
private lemma sum_primitive_le {q : ℕ} [NeZero q] (S : Finset ℤ) (c : ℤ → ℂ) :
    (q / q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ S, c n * χ (n : ZMod q)‖ ^ 2 ≤
      ∑ a : (ZMod q)ˣ, ‖∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))‖ ^ 2 := by
  set F : ZMod q → ℂ := fun a => ∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod q) * a) with hF
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have key {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ n ∈ S, c n * χ (n : ZMod q)‖ ^ 2 = ‖∑ a : (ZMod q)ˣ, χ⁻¹ a * F a‖ ^ 2 := by
    have hinv : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact hχ
    rw [← norm_gaussSum_sq hinv, ← mul_pow, ← norm_mul]
    congr 2
    calc _ = ∑ n ∈ S, c n * gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          rw [gaussSum_mulShift_of_isPrimitive _ hinv, inv_inv]
          ring
      _ = ∑ a : ZMod q, χ⁻¹ a * F a := by
          simp only [gaussSum, hF, mul_sum, AddChar.mulShift_apply]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun n _ => by ring
      _ = _ := by
          exact sum_eq_sum_units fun a ha => by rw [(χ⁻¹).map_nonunit ha, zero_mul]
  have h1 : (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ S, c n * χ (n : ZMod q)‖ ^ 2 ≤ q.totient * ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 := by
    rw [mul_sum, sum_congr rfl fun χ hχ => key (mem_filter.1 hχ).2, ← sum_char_parseval F]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans_eq
      ?_
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun χ => rfl
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

/-- Exponential sums over the units modulo `q` are exponential sums over reduced fractions. -/
private lemma sum_units_eq_sum_coprime {q : ℕ} [NeZero q] (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))‖ ^ 2 =
      ∑ b ∈ range q with b.Coprime q,
        ‖∑ n ∈ S, c n * fourier n ((b / q : ℝ) : UnitAddCircle)‖ ^ 2 := by
  refine sum_nbij (fun a => (a : ZMod q).val) (fun a _ => ?_) (fun a _ b _ hab => ?_)
    (fun b hb => ?_) fun a _ => ?_
  · rw [mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime a⟩
  · exact Units.ext (ZMod.val_injective q hab)
  · rw [mem_coe, mem_filter, mem_range] at hb
    exact ⟨ZMod.unitOfCoprime b hb.2, by simp, by
      simp [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hb.1]⟩
  · congr 2
    refine sum_congr rfl fun n _ => ?_
    congr 1
    have h : (n : ZMod q) * (a : ZMod q) = ((n * (a : ZMod q).val : ℤ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h, ZMod.stdAddChar_coe, fourier_coe_apply]
    congr 1
    push_cast
    ring

open Classical in
/-- **The multiplicative large sieve inequality** over primitive Dirichlet characters of conductor
at most `Q`, with the constant `N - 1 + Q²`. -/
theorem multiplicative_large_sieve (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q / q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Ioc M (M + N), a n * χ (n : ZMod q)‖ ^ 2 ≤
      (N - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  refine (sum_le_sum fun q hq => ?_).trans (farey_large_sieve Q M N a)
  have : NeZero q := ⟨(Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hq).1)⟩
  exact (sum_primitive_le _ a).trans_eq (sum_units_eq_sum_coprime _ a)

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
