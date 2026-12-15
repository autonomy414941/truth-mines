import TruthMines.UnconditionalPrimeGaps.AdditiveLargeSieve
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional Multiplicative Large Sieve Inequality

Lifts `TruthMines.UnconditionalPrimeGaps.additive_large_sieve` to primitive Dirichlet characters
via primitive Gauss sums (`‖gaussSum χ (stdAddCharZMod q)‖^2 = q`) and character orthogonality:

`∑_{q=1}^Q (q / φ(q)) * ∑*_{χ mod q} ‖∑_{n=M+1}^{M+N} a_n χ(n)‖^2 ≤ (Q^2 + 2π N) ∑_{n=M+1}^{M+N} ‖a_n‖^2`.
-/

set_option autoImplicit false

open scoped BigOperators
open DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-- Standard primitive additive character `x ↦ e(x.val / q)` on `ZMod q` for `NeZero q`. -/
noncomputable def stdAddCharZMod (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ where
  toFun x := eChar ((x.val : ℝ) / (q : ℝ))
  map_zero_eq_one' := by simp [eChar]
  map_add_eq_mul' x y := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    let k : ℤ := -(((x.val + y.val) / q : ℕ) : ℤ)
    have hmod : (x + y).val + q * ((x.val + y.val) / q) = x.val + y.val := by
      rw [ZMod.val_add, Nat.mod_add_div]
    have hmodR : ((x + y).val : ℝ) + (q : ℝ) * (((x.val + y.val) / q : ℕ) : ℝ) =
        (x.val : ℝ) + (y.val : ℝ) := by exact_mod_cast hmod
    have hkR : (k : ℝ) = -(((x.val + y.val) / q : ℕ) : ℝ) := by simp only [k, Int.cast_neg, Int.cast_natCast]
    have hdiv : ((x + y).val : ℝ) / (q : ℝ) =
        ((x.val : ℝ) / (q : ℝ) + (y.val : ℝ) / (q : ℝ)) + (k : ℝ) := by
      rw [hkR]
      field_simp [hq]
      linarith
    rw [hdiv, eChar_add, eChar_int k, mul_one, eChar_add]

lemma stdAddCharZMod_apply_nat (q : ℕ) [NeZero q] (n : ℕ) :
    stdAddCharZMod q (n : ZMod q) = eChar ((n : ℝ) / (q : ℝ)) := by
  change eChar ((((n : ZMod q).val : ℝ) / (q : ℝ))) = eChar ((n : ℝ) / (q : ℝ))
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let k : ℤ := -((n / q : ℕ) : ℤ)
  have hmod : (n : ZMod q).val + q * (n / q) = n := by
    rw [ZMod.val_natCast, Nat.mod_add_div]
  have hmodR : ((n : ZMod q).val : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hmod
  have hkR : (k : ℝ) = -((n / q : ℕ) : ℝ) := by simp only [k, Int.cast_neg, Int.cast_natCast]
  have hdiv : (((n : ZMod q).val : ℝ) / (q : ℝ)) = (n : ℝ) / (q : ℝ) + (k : ℝ) := by
    rw [hkR]
    field_simp [hq]
    linarith
  rw [hdiv, eChar_add, eChar_int k, mul_one]

lemma stdAddCharZMod_isPrimitive (q : ℕ) [NeZero q] :
    (stdAddCharZMod q).IsPrimitive := by
  intro a ha h1
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have hval_lt : a.val < q := ZMod.val_lt a
  have hev : (stdAddCharZMod q).mulShift a 1 = 1 := by rw [h1]; rfl
  simp only [AddChar.mulShift_apply, mul_one] at hev
  change eChar ((a.val : ℝ) / (q : ℝ)) = 1 at hev
  unfold eChar at hev
  have hexp : Complex.exp ((((a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    convert hev using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.I_ne_zero
  have hcast : (((a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hk
  have hreal : (a.val : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hcast
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlt1 : (a.val : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hval_lt)
  have hgt0 : 0 < (a.val : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast hval_pos) hqpos
  have hk0 : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hk1 : k < 1 := by
    have : (k : ℝ) < (1 : ℝ) := by linarith
    exact_mod_cast this
  omega

lemma star_stdAddCharZMod (q : ℕ) [NeZero q] (x : ZMod q) :
    star (stdAddCharZMod q x) = stdAddCharZMod q (-x) := by
  have h := (stdAddCharZMod q).map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one] at h
  have hnorm : ‖stdAddCharZMod q x‖ = 1 := norm_eChar _
  have hmul : stdAddCharZMod q x * star (stdAddCharZMod q x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  have hne : stdAddCharZMod q x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans h)

lemma sum_stdAddCharZMod_mul (q : ℕ) [NeZero q] (d : ZMod q) :
    (∑ a : ZMod q, stdAddCharZMod q (d * a)) = if d = 0 then (q : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp [ZMod.card]
  · have hne : (stdAddCharZMod q).mulShift d ≠ 1 := stdAddCharZMod_isPrimitive q hd
    have hsum : ∑ a : ZMod q, (stdAddCharZMod q).mulShift d a = 0 :=
      AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply, mul_comm] using hsum

lemma star_dirichletChar_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by
      have hpow : χ a ^ (Fintype.card (ZMod q)ˣ) = 1 := by
        rcases ha with ⟨u, rfl⟩
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnp : ‖χ a‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnp
    have hmul : χ a * star (χ a) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
    have hne : χ a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    have hinv : χ a * χ⁻¹ a = 1 := by
      rcases ha with ⟨u, rfl⟩
      rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ hne]
    exact mul_left_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, star_zero]

lemma norm_sq_dirichletChar_eq_ite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ^ 2 = if IsUnit a then 1 else 0 := by
  by_cases ha : IsUnit a
  · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)]
    have hstar := star_dirichletChar_eq_inv χ a
    have hmul : χ a * χ⁻¹ a = 1 := by
      rcases ha with ⟨u, rfl⟩
      have hne : χ u ≠ 0 := by
        intro h0
        have : χ 1 = 0 := by rw [← u.mul_inv, map_mul, h0, zero_mul]
        rw [map_one] at this; exact one_ne_zero this
      rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ hne]
    have hsq : ((‖χ a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hstar, hmul]
    exact Complex.ofReal_injective hsq
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha), MulChar.map_nonunit χ ha, norm_zero,
      zero_pow (by norm_num)]

lemma sum_norm_sq_dirichletChar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, ‖χ a‖ ^ 2) = (Nat.totient q : ℝ) := by
  simp_rw [norm_sq_dirichletChar_eq_ite]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun a : ZMod q => IsUnit a)).card = Nat.totient q := by
    rw [← ZMod.card_units_eq_totient]
    exact (Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      (fun u _ => by simp)
      (fun _ _ _ _ h => Units.ext h)
      (fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_univ u, rfl⟩)).symm
  exact_mod_cast hcard

/-- Exact norm squared of a primitive Gauss sum: `‖gaussSum χ (stdAddCharZMod q)‖^2 = q`. -/
theorem norm_sq_gaussSum_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (stdAddCharZMod q)‖ ^ 2 = (q : ℝ) := by
  have hparseval : (∑ a : ZMod q, ‖gaussSum χ ((stdAddCharZMod q).mulShift a)‖ ^ 2) =
      (q : ℝ) * (Nat.totient q : ℝ) := by
    have hC : ((∑ a : ZMod q, ‖gaussSum χ ((stdAddCharZMod q).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
        (((q : ℝ) * (Nat.totient q : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hexp : ∀ a : ZMod q, ((‖gaussSum χ ((stdAddCharZMod q).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
          ∑ b : ZMod q, ∑ c : ZMod q,
            (χ b * star (χ c)) * stdAddCharZMod q ((b - c) * a) := by
        intro a
        rw [Complex.ofReal_pow, ← Complex.mul_conj', gaussSum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [AddChar.mulShift_apply, starRingEnd_apply, star_mul', star_stdAddCharZMod]
        have hsub : (b - c) * a = a * b + -(a * c) := by ring
        rw [hsub, AddChar.map_add_eq_mul]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc (∑ b : ZMod q, ∑ a : ZMod q, ∑ c : ZMod q,
              (χ b * star (χ c)) * stdAddCharZMod q ((b - c) * a))
          = ∑ b : ZMod q, ∑ c : ZMod q,
              (χ b * star (χ c)) * (∑ a : ZMod q, stdAddCharZMod q ((b - c) * a)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ b : ZMod q, ((q : ℂ) * ((‖χ b‖ ^ 2 : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hinner : ∀ c : ZMod q,
                (χ b * star (χ c)) * (∑ a : ZMod q, stdAddCharZMod q ((b - c) * a)) =
                  if c = b then (q : ℂ) * ((‖χ b‖ ^ 2 : ℝ) : ℂ) else 0 := by
              intro c
              rw [sum_stdAddCharZMod_mul]
              by_cases hcb : c = b
              · subst hcb
                simp only [sub_self, ↓reduceIte]
                rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]; ring
              · have hne : b - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcb)
                simp [hne, hcb]
            simp_rw [hinner]
            simp
        _ = (q : ℂ) * ((Nat.totient q : ℝ) : ℂ) := by
            rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_norm_sq_dirichletChar]
        _ = (((q : ℝ) * (Nat.totient q : ℝ) : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective hC
  have hlhs : (∑ a : ZMod q, ‖gaussSum χ ((stdAddCharZMod q).mulShift a)‖ ^ 2) =
      (Nat.totient q : ℝ) * ‖gaussSum χ (stdAddCharZMod q)‖ ^ 2 := by
    have hpt : ∀ a : ZMod q, ‖gaussSum χ ((stdAddCharZMod q).mulShift a)‖ ^ 2 =
        ‖χ⁻¹ a‖ ^ 2 * ‖gaussSum χ (stdAddCharZMod q)‖ ^ 2 := by
      intro a
      rw [gaussSum_mulShift_of_isPrimitive (stdAddCharZMod q) hχ a, norm_mul, mul_pow]
    simp_rw [hpt]
    rw [← Finset.sum_mul, sum_norm_sq_dirichletChar]
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  nlinarith

/-- Single-modulus reduction from primitive character sums to Farey exponential sums. -/
theorem sum_primitive_char_sq_le_farey (q M N : ℕ) [NeZero q] (a : ℕ → ℂ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2) ≤
    ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
      ‖trigPoly M N (fun n => star (a n)) ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
  let b : ℕ → ℂ := fun n => star (a n)
  let c : ZMod q → ℂ := fun r => trigPoly M N b ((r.val : ℝ) / (q : ℝ))
  have hprim_eq : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2 =
        ‖∑ r : ZMod q, χ r * c r‖ ^ 2 := by
    intro χ hχ
    have hstar_sum : ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ =
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ⁻¹ (n : ZMod q)‖ := by
      rw [← norm_star, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul', star_dirichletChar_eq_inv, mul_comm]
    rw [hstar_sum, ← norm_sq_gaussSum_of_isPrimitive hχ, mul_comm, ← mul_pow, ← norm_mul]
    congr 2
    rw [Finset.sum_mul]
    have hterm : ∀ n ∈ Finset.Icc (M + 1) (M + N),
        (b n * χ⁻¹ (n : ZMod q)) * gaussSum χ (stdAddCharZMod q) =
          ∑ r : ZMod q, χ r * (b n * eChar ((n : ℝ) * ((r.val : ℝ) / (q : ℝ)))) := by
      intro n _
      rw [mul_assoc, ← gaussSum_mulShift_of_isPrimitive (stdAddCharZMod q) hχ (n : ZMod q),
        gaussSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [AddChar.mulShift_apply]
      have hchar : stdAddCharZMod q ((n : ZMod q) * r) =
          eChar ((n : ℝ) * ((r.val : ℝ) / (q : ℝ))) := by
        have hnr : (n : ZMod q) * r = ((n * r.val : ℕ) : ZMod q) := by
          push_cast; simp
        rw [hnr, stdAddCharZMod_apply_nat]
        congr 1; push_cast; ring
      rw [hchar]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have hsum_all : (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ r * c r‖ ^ 2) =
      (Nat.totient q : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : ZMod q => IsUnit r), ‖c r‖ ^ 2 := by
    have hC : ((∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ r * c r‖ ^ 2 : ℝ) : ℂ) =
        (((Nat.totient q : ℝ) *
          ∑ r ∈ Finset.univ.filter (fun r : ZMod q => IsUnit r), ‖c r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hexp : ∀ χ : DirichletCharacter ℂ q, ((‖∑ r : ZMod q, χ r * c r‖ ^ 2 : ℝ) : ℂ) =
          ∑ r : ZMod q, ∑ s : ZMod q, (c r * star (c s)) * (χ⁻¹ s * χ r) := by
        intro χ
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [starRingEnd_apply, star_mul', star_dirichletChar_eq_inv]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc (∑ r : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ s : ZMod q,
              (c r * star (c s)) * (χ⁻¹ s * χ r))
          = ∑ r : ZMod q, ∑ s : ZMod q,
              (c r * star (c s)) * (∑ χ : DirichletCharacter ℂ q, (χ s)⁻¹ * χ r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => ?_
            by_cases hs : IsUnit s
            · rcases hs with ⟨u, rfl⟩
              rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
            · rw [MulChar.map_nonunit χ hs, MulChar.map_nonunit χ⁻¹ hs, inv_zero]
        _ = ∑ r : ZMod q, if IsUnit r then ((Nat.totient q : ℂ) * ((‖c r‖ ^ 2 : ℝ) : ℂ)) else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : IsUnit r
            · rw [ite_eq_left_iff.mpr (fun h => absurd hr h)]
              have hinner : ∀ s : ZMod q,
                  (c r * star (c s)) * (∑ χ : DirichletCharacter ℂ q, (χ s)⁻¹ * χ r) =
                    if s = r then (Nat.totient q : ℂ) * ((‖c r‖ ^ 2 : ℝ) : ℂ) else 0 := by
                intro s
                by_cases hs : IsUnit s
                · have hinv_s : ∀ χ : DirichletCharacter ℂ q, (χ s)⁻¹ = χ s⁻¹ := by
                    intro χ
                    have hmul : χ s * χ s⁻¹ = 1 := by
                      rw [← map_mul, ZMod.mul_inv_of_unit s hs, map_one]
                    have hne : χ s ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
                    exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
                  simp_rw [hinv_s]
                  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hs r]
                  split_ifs with hsr
                  · subst hsr
                    rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]; ring
                  · ring
                · have hne : s ≠ r := fun h => hs (h ▸ hr)
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
                  have hz : (∑ χ : DirichletCharacter ℂ q, (χ s)⁻¹ * χ r) = 0 := by
                    refine Finset.sum_eq_zero fun χ _ => ?_
                    rw [MulChar.map_nonunit χ hs, inv_zero, zero_mul]
                  rw [hz, mul_zero]
              simp_rw [hinner]
              simp
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
              refine Finset.sum_eq_zero fun s _ => ?_
              have hz : (∑ χ : DirichletCharacter ℂ q, (χ s)⁻¹ * χ r) = 0 := by
                refine Finset.sum_eq_zero fun χ _ => ?_
                rw [MulChar.map_nonunit χ hr, mul_zero]
              rw [hz, mul_zero]
        _ = (((Nat.totient q : ℝ) *
              ∑ r ∈ Finset.univ.filter (fun r : ZMod q => IsUnit r), ‖c r‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum, ← Complex.ofReal_sum]
            push_cast; ring
    exact Complex.ofReal_injective hC
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : ZMod q => IsUnit r), ‖c r‖ ^ 2) =
      ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
        ‖trigPoly M N b ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt r, (ZMod.isUnit_iff_coprime r.val q).mp (by simpa using hr)⟩
    · intro r₁ _ r₂ _ h
      exact ZMod.val_injective q h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r : ZMod q), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ZMod.isUnit_iff_coprime r q).mpr hr.2
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr.1]
    · intro r _; rfl
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hbound : (q : ℝ) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2) ≤
      (Nat.totient q : ℝ) * ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
        ‖trigPoly M N b ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hrew : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2) =
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ r : ZMod q, χ r * c r‖ ^ 2 :=
      Finset.sum_congr rfl fun χ hχ => hprim_eq χ (Finset.mem_filter.mp hχ).2
    rw [hrew, ← hbij, ← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi_pos]
  linarith

/-- **Unconditional Multiplicative Large Sieve Inequality**:
for any `Q ≥ 1`, `M, N : ℕ`, and `a : ℕ → ℂ`,
`∑_{q=1}^Q (q / φ(q)) * ∑*_{χ mod q} ‖∑_{n=M+1}^{M+N} a_n χ(n)‖^2 ≤ (Q^2 + 2π N) ∑_{n=M+1}^{M+N} ‖a_n‖^2`. -/
theorem multiplicative_large_sieve (Q M N : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2)) ≤
    ((Q : ℝ) ^ 2 + 2 * Real.pi * (N : ℝ)) *
      ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  calc (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc (M + 1) (M + N), a n * χ (n : ZMod q)‖ ^ 2))
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
          ‖trigPoly M N (fun n => star (a n)) ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
        exact sum_primitive_char_sq_le_farey q M N a
    _ ≤ ((Q : ℝ) ^ 2 + 2 * Real.pi * (N : ℝ)) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖star (a n)‖ ^ 2 :=
        additive_large_sieve Q M N hQ (fun n => star (a n))
    _ = ((Q : ℝ) ^ 2 + 2 * Real.pi * (N : ℝ)) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
        simp_rw [norm_star]

end TruthMines.UnconditionalPrimeGaps
