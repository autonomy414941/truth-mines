/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TruthMines.GoldbachConjecture.LogarithmicDerivativeAndExplicitFormula

/-!
# Primitive Dirichlet Gauss Sums, Induced Factorization, and Small-Modulus Real-Axis Positivity

Establishes the exact Gauss-sum algebra and small-conductor real-axis positivity required to retain
any possible Landau–Siegel exceptional real quadratic character directly inside the binary Goldbach
major-arc formula (cf. H. L. Montgomery & R. C. Vaughan, *The exceptional set in Goldbach's
problem*, Acta Arith. 27 (1975), 353–370; G. Bhowmik & L. Grimmelt, arXiv:2607.27282):

1. **Concrete Dirichlet Gauss Sums & Mathlib `AddChar` Bridge**
   (`dirichletGaussSum`, `dirichletGaussSum_eq_sum_coprime`, `dirichletGaussSum_one_neg`,
   `dirichletGaussSum_one_coprime`, `dirichletGaussSum_eq_mathlib_gaussSum`):
   * Connects `dirichletGaussSum χ m = ∑_{b = 0}^{q - 1} χ(b) e_q(m b)` directly to Ramanujan sums
     at `χ = 1` and to Mathlib's `gaussSum χ ((stdAddCharZMod q).mulShift (m : ZMod q))`.
2. **Primitive Separability, General-Conductor Modulus `‖τ(χ)‖² = r`, and Quadratic Square
   `τ(χ̃)² = χ̃(-1) r`**
   (`dirichletGaussSum_of_isPrimitive`, `norm_sq_dirichletGaussSum_of_isPrimitive`,
   `dirichletGaussSum_sq_of_isPrimitive_quadratic`):
   * Proves `τ(χ, m) = χ⁻¹(m) τ(χ, 1)` for **all** `m : ℤ` whenever `χ` is primitive, and combines
     it with additive Parseval on `ℤ / rℤ` to prove `‖τ(χ, 1)‖ ^ 2 = r` and (when `χ ^ 2 = 1`)
     `τ(χ, 1) ^ 2 = χ(-1) r` for **every** prime or composite conductor `r ≥ 1`.
3. **Induced Gauss-Sum Factorization Across All Multiples `r ∣ q`**
   (`dirichletGaussSum_changeLevel`, `sum_coprime_char_mul_eChar_neg_of_dvd`):
   * Proves unconditionally for **every** multiple `q` of `r` (`r ∣ q`) and every reduced residue
     `a` (`q.Coprime a`) — whether `r` and `q / r` are coprime or share prime factors — that
     `τ(changeLevel hdvd χ, a) = c_{q / r}(1) · χ(q / r) · χ⁻¹(a) · τ(χ, 1)`, and evaluates the
     reduced-residue Fourier transform `χ(q / r) ∑_{(a, q) = 1} χ⁻¹(a) e_q(-a N)` in closed form
     for every target integer `N : ℕ`.
4. **Unconditional Real-Axis Positivity at Moduli `q ≤ 4` (`five_le_conductor_of_real_zero`)**:
   * Proves `(L(σ, χ)).re > 0` for all real `σ > 0` and all nontrivial characters `χ ≠ 1` of
     modulus `1 ≤ q ≤ 4`, certifying unconditionally that any primitive Dirichlet character with a
     positive real zero must have conductor `r ≥ 5`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset MeasureTheory
open scoped BigOperators

/-! ### Section 1: Concrete Dirichlet Gauss Sums & Standard Additive Character on `ZMod q` -/

/-- Concrete Dirichlet Gauss sum at integer shift `m : ℤ`:
`τ(χ, m) = ∑_{b = 0}^{q - 1} χ(b) e_q(m b)`. -/
def dirichletGaussSum {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) : ℂ :=
  ∑ b ∈ range q, χ (b : ZMod q) * eChar q (m * (b : ℤ))

/-- Non-coprime residues contribute `0` to `dirichletGaussSum`, so the sum restricts identically to
reduced residues `(range q).filter q.Coprime`. -/
theorem dirichletGaussSum_eq_sum_coprime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m : ℤ) :
    dirichletGaussSum χ m =
      ∑ b ∈ (range q).filter q.Coprime, χ (b : ZMod q) * eChar q (m * (b : ℤ)) := by
  unfold dirichletGaussSum
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hcop : q.Coprime b
  · simp [hcop]
  · have hnu : ¬ IsUnit (b : ZMod q) :=
      fun hu => hcop ((ZMod.isUnit_iff_coprime b q).mp hu).symm
    simp [hcop, MulChar.map_nonunit χ hnu]

/-- At the principal character `χ = 1`, `τ(1_q, -N)` equals `(ramanujanSum q N : ℂ)`. -/
theorem dirichletGaussSum_one_neg {q : ℕ} [NeZero q] (N : ℕ) :
    dirichletGaussSum (1 : DirichletCharacter ℂ q) (-(N : ℤ)) = (ramanujanSum q N : ℂ) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [dirichletGaussSum_eq_sum_coprime]
  have hram := sum_coprime_eChar_neg_eq_ramanujanSum hq_pos hq_pos dvd_rfl N
  rw [Nat.div_self hq_pos] at hram
  rw [← hram]
  refine sum_congr rfl fun b hb => ?_
  have hu : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2.symm
  rw [MulChar.one_apply hu, one_mul]
  congr 1
  push_cast
  ring

/-- At the principal character `χ = 1` and any reduced residue `a` (`q.Coprime a`),
`τ(1_q, a) = (ramanujanSum q 1 : ℂ)`. -/
theorem dirichletGaussSum_one_coprime {q : ℕ} [NeZero q] {a : ℕ} (ha : q.Coprime a) :
    dirichletGaussSum (1 : DirichletCharacter ℂ q) (a : ℤ) = (ramanujanSum q 1 : ℂ) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [dirichletGaussSum_eq_sum_coprime]
  have hram := sum_coprime_eChar_mul_eq_ramanujanSum_one hq_pos hq_pos dvd_rfl ha
  rw [Nat.div_self hq_pos, mul_one] at hram
  rw [← hram]
  refine sum_congr rfl fun b hb => ?_
  have hu : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2.symm
  rw [MulChar.one_apply hu, one_mul]

/-- `eChar q 1 = exp(2πi / q)` is a primitive `q`-th root of unity for every `q ≥ 1`. -/
theorem isPrimitiveRoot_eChar_one (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (eChar q 1) q := by
  have heq : eChar q 1 = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := by
    unfold eChar
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)

/-- Standard primitive additive character `x ↦ exp(2πi x / q)` on `ZMod q`. -/
def stdAddCharZMod (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ :=
  AddChar.zmodChar q ((IsPrimitiveRoot.iff_def (eChar q 1) q).mp (isPrimitiveRoot_eChar_one q)).1

theorem isPrimitive_stdAddCharZMod (q : ℕ) [NeZero q] :
    (stdAddCharZMod q).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root q (isPrimitiveRoot_eChar_one q)

/-- Exact identification of `dirichletGaussSum χ m` with Mathlib's
`gaussSum χ ((stdAddCharZMod q).mulShift (m : ZMod q))`. -/
theorem dirichletGaussSum_eq_mathlib_gaussSum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m : ℤ) :
    dirichletGaussSum χ m =
      gaussSum χ ((stdAddCharZMod q).mulShift (m : ZMod q)) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold dirichletGaussSum gaussSum
  refine Finset.sum_bij (fun b _ => (b : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro b₁ hb₁ b₂ hb₂ heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hb₁),
      ZMod.val_natCast_of_lt (mem_range.mp hb₂)] at hv
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro b _
    congr 1
    rw [AddChar.mulShift_apply]
    unfold stdAddCharZMod
    rw [AddChar.zmodChar_apply]
    set x : ZMod q := (m : ZMod q) * (b : ZMod q)
    have hpow : (eChar q 1) ^ x.val = eChar q (x.val : ℤ) := by
      rw [← eChar_nat_mul q x.val 1, mul_one]
    rw [hpow]
    have hdvd : (q : ℤ) ∣ ((x.val : ℤ) - m * (b : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      dsimp [x]
      rw [ZMod.natCast_zmod_val, sub_self]
    rcases hdvd with ⟨c, hc⟩
    have hlin : (x.val : ℤ) = m * (b : ℤ) + c * (q : ℤ) := by linarith
    rw [hlin, eChar_add_int_mul q hq_pos]

/-! ### Section 2: Primitive Separability, `‖τ(χ, 1)‖² = r`, and Quadratic `τ(χ̃, 1)² = χ̃(-1) r` -/

/-- **Exact Gauss-Sum Separability for Primitive Dirichlet Characters**:
for **every** conductor `r ≥ 1` (`[NeZero r]`), **every** primitive character
`χ : DirichletCharacter ℂ r` (`χ.IsPrimitive`), and **every** integer `m : ℤ` (whether coprime to
`r` or not),
`dirichletGaussSum χ m = χ⁻¹ (m : ZMod r) * dirichletGaussSum χ 1`. -/
theorem dirichletGaussSum_of_isPrimitive {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (m : ℤ) :
    dirichletGaussSum χ m = χ⁻¹ (m : ZMod r) * dirichletGaussSum χ 1 := by
  have h1 : dirichletGaussSum χ 1 = gaussSum χ (stdAddCharZMod r) := by
    rw [dirichletGaussSum_eq_mathlib_gaussSum χ 1, Int.cast_one, AddChar.mulShift_one]
  rw [dirichletGaussSum_eq_mathlib_gaussSum χ m,
    gaussSum_mulShift_of_isPrimitive (stdAddCharZMod r) hχ (m : ZMod r), ← h1]

/-- Every complex Dirichlet character mod `r` has modulus `1` on integers coprime to `r` and `0`
otherwise. -/
theorem norm_dirichletCharacter_natCast {r : ℕ} [NeZero r]
    (ψ : DirichletCharacter ℂ r) (m : ℕ) :
    ‖ψ (m : ZMod r)‖ = if r.Coprime m then 1 else 0 := by
  split_ifs with hcop
  · let u : (ZMod r)ˣ := ZMod.unitOfCoprime m hcop.symm
    have hu_coe : ((u : (ZMod r)ˣ) : ZMod r) = (m : ZMod r) := ZMod.coe_unitOfCoprime m hcop.symm
    rw [← hu_coe]
    have hpow : (ψ (u : ZMod r)) ^ Fintype.card (ZMod r)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  · have hnu : ¬ IsUnit (m : ZMod r) :=
      fun hu => hcop ((ZMod.isUnit_iff_coprime m r).mp hu).symm
    rw [MulChar.map_nonunit ψ hnu, norm_zero]

/-- Pointwise complex conjugation of a complex Dirichlet character equals `ψ⁻¹` across all of
`ZMod r` (both units and non-units). -/
theorem conj_dirichletCharacter_apply {r : ℕ} [NeZero r]
    (ψ : DirichletCharacter ℂ r) (x : ZMod r) :
    starRingEnd ℂ (ψ x) = ψ⁻¹ x := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (ψ (u : ZMod r)) ^ Fintype.card (ZMod r)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm1 : ‖ψ (u : ZMod r)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
    have hne : ψ (u : ZMod r) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
    have h1 : starRingEnd ℂ (ψ (u : ZMod r)) * ψ (u : ZMod r) = 1 := by
      rw [Complex.conj_mul', hnorm1]; simp
    have h2 : ψ⁻¹ (u : ZMod r) * ψ (u : ZMod r) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit ψ⁻¹ hu, map_zero]

/-- Sum of `‖ψ (m : ZMod r)‖ ^ 2` over `m ∈ range r` equals `(r.totient : ℝ)`. -/
theorem sum_range_norm_sq_dirichletCharacter {r : ℕ} [NeZero r]
    (ψ : DirichletCharacter ℂ r) :
    ∑ m ∈ range r, ‖ψ (m : ZMod r)‖ ^ 2 = (r.totient : ℝ) := by
  have hpt : ∀ m ∈ range r, ‖ψ (m : ZMod r)‖ ^ 2 = if r.Coprime m then (1 : ℝ) else 0 := by
    intro m _
    rw [norm_dirichletCharacter_natCast ψ m]
    split_ifs <;> norm_num
  rw [sum_congr rfl hpt, ← sum_filter]
  simp [Nat.totient_eq_card_coprime]

/-- **General-Conductor Primitive Gauss-Sum Modulus Identity (`‖τ(χ, 1)‖² = r`)**:
for **every** conductor `r ≥ 1` (`[NeZero r]`, whether prime or composite) and **every** primitive
Dirichlet character `χ : DirichletCharacter ℂ r` (`χ.IsPrimitive`),
`‖dirichletGaussSum χ 1‖ ^ 2 = (r : ℝ)`. -/
theorem norm_sq_dirichletGaussSum_of_isPrimitive {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) :
    ‖dirichletGaussSum χ 1‖ ^ 2 = (r : ℝ) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have htot_pos : (0 : ℝ) < (r.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hr_pos)
  -- Evaluate `∑ m ∈ range r, ‖dirichletGaussSum χ (m : ℤ)‖ ^ 2` in two ways.
  have hlhs :
      ∑ m ∈ range r, ‖dirichletGaussSum χ (m : ℤ)‖ ^ 2 =
        (r.totient : ℝ) * ‖dirichletGaussSum χ 1‖ ^ 2 := by
    have hpt : ∀ m ∈ range r,
        ‖dirichletGaussSum χ (m : ℤ)‖ ^ 2 =
          ‖χ⁻¹ (m : ZMod r)‖ ^ 2 * ‖dirichletGaussSum χ 1‖ ^ 2 := by
      intro m _
      rw [dirichletGaussSum_of_isPrimitive hχ (m : ℤ), Int.cast_natCast, norm_mul, mul_pow]
    rw [sum_congr rfl hpt, ← sum_mul, sum_range_norm_sq_dirichletCharacter χ⁻¹]
  have hrhs :
      ∑ m ∈ range r, ‖dirichletGaussSum χ (m : ℤ)‖ ^ 2 =
        (r : ℝ) * (r.totient : ℝ) := by
    apply Complex.ofReal_inj.mp
    push_cast
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = starRingEnd ℂ z * z :=
      fun z => (Complex.conj_mul' z).symm
    simp_rw [hnorm_sq]
    have hexp : ∀ m ∈ range r,
        starRingEnd ℂ (dirichletGaussSum χ (m : ℤ)) * dirichletGaussSum χ (m : ℤ) =
          ∑ b₁ ∈ range r, ∑ b₂ ∈ range r,
            (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
              eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ))) := by
      intro m _
      unfold dirichletGaussSum
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun b₁ _ => ?_
      rw [map_mul, conj_eChar, mul_sum]
      refine sum_congr rfl fun b₂ _ => ?_
      have he : eChar r (-((m : ℤ) * (b₁ : ℤ))) * eChar r ((m : ℤ) * (b₂ : ℤ)) =
          eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ))) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (starRingEnd ℂ (χ (b₁ : ZMod r)) * eChar r (-((m : ℤ) * (b₁ : ℤ)))) *
            (χ (b₂ : ZMod r) * eChar r ((m : ℤ) * (b₂ : ℤ)))
            = (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
                (eChar r (-((m : ℤ) * (b₁ : ℤ))) * eChar r ((m : ℤ) * (b₂ : ℤ))) := by ring
        _ = (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
                eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ))) := by rw [he]
    rw [sum_congr rfl hexp, Finset.sum_comm]
    have hswap :
        (∑ b₁ ∈ range r, ∑ m ∈ range r, ∑ b₂ ∈ range r,
            (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
              eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ)))) =
          ∑ b₁ ∈ range r, ∑ b₂ ∈ range r,
            (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
              (∑ m ∈ range r, eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ)))) := by
      refine sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b₂ _ => (mul_sum _ _ _).symm
    rw [hswap]
    have hinner : ∀ b₁ ∈ range r,
        ∑ b₂ ∈ range r,
          (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
            (∑ m ∈ range r, eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ)))) =
          (r : ℂ) * ((‖χ (b₁ : ZMod r)‖ : ℂ) ^ 2) := by
      intro b₁ hb₁
      have hb₁_lt : b₁ < r := mem_range.mp hb₁
      have hpt2 : ∀ b₂ ∈ range r,
          (starRingEnd ℂ (χ (b₁ : ZMod r)) * χ (b₂ : ZMod r)) *
              (∑ m ∈ range r, eChar r ((m : ℤ) * ((b₂ : ℤ) - (b₁ : ℤ)))) =
            if b₂ = b₁ then (r : ℂ) * ((‖χ (b₁ : ZMod r)‖ : ℂ) ^ 2) else 0 := by
        intro b₂ hb₂
        have hb₂_lt : b₂ < r := mem_range.mp hb₂
        have habs : |(b₂ : ℤ) - (b₁ : ℤ)| < (r : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_range_eChar hr_pos habs]
        by_cases hbb : b₂ = b₁
        · subst hbb; simp [hnorm_sq]; ring
        · have hne : (b₂ : ℤ) - (b₁ : ℤ) ≠ 0 := by omega
          simp [hne, hbb]
      rw [sum_congr rfl hpt2, Finset.sum_ite_eq' (range r) b₁]
      simp [hb₁]
    rw [sum_congr rfl hinner, ← mul_sum]
    have htot_cast :
        ∑ b₁ ∈ range r, ((‖χ (b₁ : ZMod r)‖ : ℂ) ^ 2) = (r.totient : ℂ) := by
      exact_mod_cast sum_range_norm_sq_dirichletCharacter χ
    rw [htot_cast]
  nlinarith [hlhs, hrhs, htot_pos]

/-- **General-Conductor Quadratic Gauss-Sum Square Identity (`τ(χ̃, 1)² = χ̃(-1) r`)**:
for **every** conductor `r ≥ 1` (`[NeZero r]`) and **every** primitive quadratic Dirichlet character
`χ : DirichletCharacter ℂ r` (`χ.IsPrimitive`, `χ ^ 2 = 1`),
`(dirichletGaussSum χ 1) ^ 2 = χ (-1 : ZMod r) * (r : ℂ)`. -/
theorem dirichletGaussSum_sq_of_isPrimitive_quadratic {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hquad : χ ^ 2 = 1) :
    (dirichletGaussSum χ 1) ^ 2 = χ (-1 : ZMod r) * (r : ℂ) := by
  have hinv : χ⁻¹ = χ :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hquad)
  have hconj : starRingEnd ℂ (dirichletGaussSum χ 1) =
      χ (-1 : ZMod r) * dirichletGaussSum χ 1 := by
    have hc : starRingEnd ℂ (dirichletGaussSum χ 1) = dirichletGaussSum χ (-1) := by
      unfold dirichletGaussSum
      rw [map_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [map_mul, conj_dirichletCharacter_apply, hinv, conj_eChar]
      exact congrArg (fun k : ℤ => χ (b : ZMod r) * eChar r k) (by ring)
    rw [hc, dirichletGaussSum_of_isPrimitive hχ (-1), hinv, Int.cast_neg]
    exact congrArg (· * dirichletGaussSum χ 1) (by simp)
  have hneg1_sq : (χ (-1 : ZMod r)) ^ 2 = 1 := by
    have hu : IsUnit (-1 : ZMod r) := IsUnit.neg isUnit_one
    rw [sq, ← MulChar.mul_apply, ← sq, hquad, MulChar.one_apply hu]
  have hprod :
      χ (-1 : ZMod r) * (dirichletGaussSum χ 1) ^ 2 = (r : ℂ) := by
    calc
      χ (-1 : ZMod r) * (dirichletGaussSum χ 1) ^ 2
          = (χ (-1 : ZMod r) * dirichletGaussSum χ 1) * dirichletGaussSum χ 1 := by ring
      _ = starRingEnd ℂ (dirichletGaussSum χ 1) * dirichletGaussSum χ 1 := by rw [hconj]
      _ = ((‖dirichletGaussSum χ 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']; norm_cast
      _ = (r : ℂ) := by
            exact_mod_cast norm_sq_dirichletGaussSum_of_isPrimitive hχ
  calc
    (dirichletGaussSum χ 1) ^ 2
        = 1 * (dirichletGaussSum χ 1) ^ 2 := by ring
    _ = (χ (-1 : ZMod r)) ^ 2 * (dirichletGaussSum χ 1) ^ 2 := by rw [hneg1_sq]
    _ = χ (-1 : ZMod r) * (χ (-1 : ZMod r) * (dirichletGaussSum χ 1) ^ 2) := by ring
    _ = χ (-1 : ZMod r) * (r : ℂ) := by rw [hprod]

/-! ### Section 3: Induced Gauss-Sum Factorization Across All Multiples `r ∣ q` -/

/-- Chinese Remainder Theorem reduced-residue bijection `(u, v) ↦ (u * k + v * r) % (r * k)` for
coprime `r` and `k`. -/
private lemma crt_coprime_image_eq {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hcop : r.Coprime k) :
    let Sr := (range r).filter r.Coprime
    let Sk := (range k).filter k.Coprime
    let ψ : ℕ × ℕ → ℕ := fun uv => (uv.1 * k + uv.2 * r) % (r * k)
    Set.InjOn ψ (((Sr ×ˢ Sk : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) ∧
      (Sr ×ˢ Sk).image ψ = (range (r * k)).filter (r * k).Coprime := by
  have hq_pos : 0 < r * k := Nat.mul_pos hr hk
  let Sr := (range r).filter r.Coprime
  let Sk := (range k).filter k.Coprime
  let Sq := (range (r * k)).filter (r * k).Coprime
  let ψ : ℕ × ℕ → ℕ := fun uv => (uv.1 * k + uv.2 * r) % (r * k)
  have hmaps : ∀ uv ∈ Sr ×ˢ Sk, ψ uv ∈ Sq := by
    rintro ⟨u, v⟩ huv
    rcases mem_product.mp huv with ⟨hu, hv⟩
    rcases mem_filter.mp hu with ⟨_, hu_cop⟩
    rcases mem_filter.mp hv with ⟨_, hv_cop⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
    dsimp only [ψ]
    set w : ℕ := u * k + v * r
    have hw_div : w % (r * k) + (r * k) * (w / (r * k)) = w := by
      have h := Nat.div_add_mod w (r * k); linarith
    have hr_cop_mod : r.Coprime (w % (r * k)) := by
      have h1 : r.Coprime w := by
        dsimp [w]
        rw [Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime]
        exact hu_cop.mul_right hcop
      have h2 : w = w % (r * k) + (k * (w / (r * k))) * r := by linarith
      rw [h2, Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime] at h1
      exact h1
    have hk_cop_mod : k.Coprime (w % (r * k)) := by
      have h1 : k.Coprime w := by
        have hw' : w = v * r + u * k := by dsimp [w]; ring
        rw [hw', Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime]
        exact hv_cop.mul_right hcop.symm
      have h2 : w = w % (r * k) + (r * (w / (r * k))) * k := by linarith
      rw [h2, Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime] at h1
      exact h1
    exact Nat.Coprime.mul_left hr_cop_mod hk_cop_mod
  have hinj : Set.InjOn ψ (((Sr ×ˢ Sk : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    rcases mem_product.mp (mem_coe.mp h₁) with ⟨hu₁, hv₁⟩
    rcases mem_product.mp (mem_coe.mp h₂) with ⟨hu₂, hv₂⟩
    have hu₁_lt : u₁ < r := mem_range.mp (mem_filter.mp hu₁).1
    have hu₂_lt : u₂ < r := mem_range.mp (mem_filter.mp hu₂).1
    have hv₁_lt : v₁ < k := mem_range.mp (mem_filter.mp hv₁).1
    have hv₂_lt : v₂ < k := mem_range.mp (mem_filter.mp hv₂).1
    dsimp only [ψ] at heq
    have hdvd_rk :
        ((r * k : ℕ) : ℤ) ∣
          (((u₁ * k + v₁ * r : ℕ) : ℤ) - ((u₂ * k + v₂ * r : ℕ) : ℤ)) := by
      have h1 := Int.emod_add_mul_ediv ((u₁ * k + v₁ * r : ℕ) : ℤ) ((r * k : ℕ) : ℤ)
      have h2 := Int.emod_add_mul_ediv ((u₂ * k + v₂ * r : ℕ) : ℤ) ((r * k : ℕ) : ℤ)
      have hmodZ :
          ((u₁ * k + v₁ * r : ℕ) : ℤ) % ((r * k : ℕ) : ℤ) =
            ((u₂ * k + v₂ * r : ℕ) : ℤ) % ((r * k : ℕ) : ℤ) := by
        exact_mod_cast heq
      refine ⟨((u₁ * k + v₁ * r : ℕ) : ℤ) / ((r * k : ℕ) : ℤ) -
        ((u₂ * k + v₂ * r : ℕ) : ℤ) / ((r * k : ℕ) : ℤ), ?_⟩
      linarith
    rcases hdvd_rk with ⟨c, hc⟩
    have hdvd_r : (r : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (k : ℤ) := by
      refine ⟨c * (k : ℤ) - ((v₁ : ℤ) - (v₂ : ℤ)), ?_⟩
      push_cast at hc
      linarith
    have hu_dvd : (r : ℤ) ∣ (u₁ : ℤ) - (u₂ : ℤ) :=
      hcop.isCoprime.dvd_of_dvd_mul_right hdvd_r
    rcases hu_dvd with ⟨cu, hcu⟩
    have hcu0 : cu = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |cu| := Int.one_le_abs hne
      have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
      have hge : (r : ℤ) ≤ |(u₁ : ℤ) - (u₂ : ℤ)| := by
        rw [hcu, abs_mul, abs_of_pos hrZ]; nlinarith
      have hlt : |(u₁ : ℤ) - (u₂ : ℤ)| < (r : ℤ) := by rw [abs_lt]; omega
      omega
    have hu_eq : u₁ = u₂ := by rw [hcu0, mul_zero] at hcu; omega
    have hdvd_k : (k : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) * (r : ℤ) := by
      refine ⟨c * (r : ℤ) - ((u₁ : ℤ) - (u₂ : ℤ)), ?_⟩
      push_cast at hc
      linarith
    have hv_dvd : (k : ℤ) ∣ (v₁ : ℤ) - (v₂ : ℤ) :=
      hcop.symm.isCoprime.dvd_of_dvd_mul_right hdvd_k
    rcases hv_dvd with ⟨cv, hcv⟩
    have hcv0 : cv = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |cv| := Int.one_le_abs hne
      have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      have hge : (k : ℤ) ≤ |(v₁ : ℤ) - (v₂ : ℤ)| := by
        rw [hcv, abs_mul, abs_of_pos hkZ]; nlinarith
      have hlt : |(v₁ : ℤ) - (v₂ : ℤ)| < (k : ℤ) := by rw [abs_lt]; omega
      omega
    have hv_eq : v₁ = v₂ := by rw [hcv0, mul_zero] at hcv; omega
    exact Prod.ext hu_eq hv_eq
  refine ⟨hinj, ?_⟩
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  have hc_r : Sr.card = r.totient := (Nat.totient_eq_card_coprime r).symm
  have hc_k : Sk.card = k.totient := (Nat.totient_eq_card_coprime k).symm
  have hc_q : Sq.card = (r * k).totient := (Nat.totient_eq_card_coprime (r * k)).symm
  rw [hc_r, hc_k, hc_q, Nat.totient_mul hcop]

/-- Additive character CRT splitting on `(u * k + v * r) % (r * k)`. -/
private lemma eChar_crt_split {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (z : ℤ) (u v : ℕ) :
    eChar (r * k) (z * (((u * k + v * r) % (r * k) : ℕ) : ℤ)) =
      eChar r (z * (u : ℤ)) * eChar k (z * (v : ℤ)) := by
  have hq_pos : 0 < r * k := Nat.mul_pos hr hk
  set w : ℕ := u * k + v * r
  have hw_eq :
      z * ((w % (r * k) : ℕ) : ℤ) =
        z * (w : ℤ) + (-(z * ((w / (r * k) : ℕ) : ℤ))) * ((r * k : ℕ) : ℤ) := by
    have hnat : w % (r * k) + (r * k) * (w / (r * k)) = w := by
      have h := Nat.div_add_mod w (r * k); linarith
    have hZ : ((w % (r * k) : ℕ) : ℤ) =
        (w : ℤ) - ((r * k : ℕ) : ℤ) * ((w / (r * k) : ℕ) : ℤ) := by
      have hZ0 : ((w % (r * k) : ℕ) : ℤ) +
          ((r * k : ℕ) : ℤ) * ((w / (r * k) : ℕ) : ℤ) = (w : ℤ) := by
        exact_mod_cast hnat
      linarith
    rw [hZ]; ring
  rw [hw_eq, eChar_add_int_mul (r * k) hq_pos]
  have hsplit :
      z * (w : ℤ) = z * (u : ℤ) * (k : ℤ) + z * (v : ℤ) * (r : ℤ) := by
    dsimp [w]; ring
  rw [hsplit, eChar_add]
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  congr 1
  · unfold eChar
    congr 1
    have h1 : 2 * Real.pi * ((z * (u : ℤ) * (k : ℤ) : ℤ) : ℝ) / ((r * k : ℕ) : ℝ) =
        2 * Real.pi * ((z * (u : ℤ) : ℤ) : ℝ) / (r : ℝ) := by
      push_cast; field_simp [hrR, hkR]
    rw [h1]
  · unfold eChar
    congr 1
    have h2 : 2 * Real.pi * ((z * (v : ℤ) * (r : ℤ) : ℤ) : ℝ) / ((r * k : ℕ) : ℝ) =
        2 * Real.pi * ((z * (v : ℤ) : ℤ) : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hrR, hkR]
    rw [h2]

/-- **Exact Induced Gauss-Sum Factorization Across All Multiples `r ∣ q`**:
for **every** conductor `r ≥ 1` (`[NeZero r]`), **every** multiple `q ≥ 1` (`[NeZero q]`,
`hdvd : r ∣ q`), **every** primitive character `χ : DirichletCharacter ℂ r` (`χ.IsPrimitive`),
and **every** reduced residue `a : ℕ` (`q.Coprime a`) — whether `r` and `q / r` are coprime or
share prime factors —
`dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ) =
  (ramanujanSum (q / r) 1 : ℂ) * χ ((q / r : ℕ) : ZMod r) *
    χ⁻¹ (a : ZMod r) * dirichletGaussSum χ 1`. -/
theorem dirichletGaussSum_changeLevel {r q : ℕ} [NeZero r] [NeZero q]
    (hdvd : r ∣ q) {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive)
    {a : ℕ} (ha_cop : q.Coprime a) :
    dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ) =
      (ramanujanSum (q / r) 1 : ℂ) * χ ((q / r : ℕ) : ZMod r) *
        χ⁻¹ (a : ZMod r) * dirichletGaussSum χ 1 := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set k : ℕ := q / r
  have hrk : r * k = q := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
    rw [hk0, mul_zero] at hrk; exact (NeZero.ne q) hrk.symm
  by_cases hcop_rk : r.Coprime k
  · -- Coprime CRT factorization `q = r * k`.
    rw [dirichletGaussSum_eq_sum_coprime]
    obtain ⟨hinj, himg⟩ := crt_coprime_image_eq hr_pos hk_pos hcop_rk
    have hSq_eq : (range q).filter q.Coprime =
        (((range r).filter r.Coprime) ×ˢ ((range k).filter k.Coprime)).image
          (fun uv => (uv.1 * k + uv.2 * r) % (r * k)) := by
      simpa only [hrk] using himg.symm
    rw [hSq_eq, Finset.sum_image hinj, Finset.sum_product]
    have hpt : ∀ u ∈ (range r).filter r.Coprime, ∀ v ∈ (range k).filter k.Coprime,
        (DirichletCharacter.changeLevel hdvd χ)
            ((((u * k + v * r) % (r * k) : ℕ) : ZMod q)) *
          eChar q ((a : ℤ) * (((u * k + v * r) % (r * k) : ℕ) : ℤ)) =
          χ (k : ZMod r) * (χ (u : ZMod r) * eChar r ((a : ℤ) * (u : ℤ))) *
            eChar k ((a : ℤ) * (v : ℤ)) := by
      intro u hu v hv
      set b : ℕ := (u * k + v * r) % (r * k)
      have hb_mem : b ∈ (range (r * k)).filter (r * k).Coprime := by
        rw [← himg]
        exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      have hb_cop_q : q.Coprime b := by
        rw [← hrk]; exact (mem_filter.mp hb_mem).2
      have hb_iscop : IsCoprime (b : ℤ) (q : ℤ) := hb_cop_q.symm.isCoprime
      have hchg :
          (DirichletCharacter.changeLevel hdvd χ) (b : ZMod q) = χ (b : ZMod r) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hdvd hb_iscop
      have hb_zmod : (b : ZMod r) = (k : ZMod r) * (u : ZMod r) := by
        have hdiv : b + (r * k) * ((u * k + v * r) / (r * k)) = u * k + v * r := by
          dsimp [b]; have h := Nat.div_add_mod (u * k + v * r) (r * k); linarith
        have hcast := congrArg (fun n : ℕ => (n : ZMod r)) hdiv
        push_cast at hcast
        simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hcast
        rw [hcast]; ring
      rw [hchg, hb_zmod, map_mul]
      have he : eChar q ((a : ℤ) * (b : ℤ)) =
          eChar r ((a : ℤ) * (u : ℤ)) * eChar k ((a : ℤ) * (v : ℤ)) := by
        rw [← hrk]
        exact eChar_crt_split hr_pos hk_pos (a : ℤ) u v
      rw [he]; ring
    have hsum_u :
        (∑ u ∈ (range r).filter r.Coprime,
          ∑ v ∈ (range k).filter k.Coprime,
            (DirichletCharacter.changeLevel hdvd χ)
                ((((u * k + v * r) % (r * k) : ℕ) : ZMod q)) *
              eChar q ((a : ℤ) * (((u * k + v * r) % (r * k) : ℕ) : ℤ))) =
          χ (k : ZMod r) *
            (∑ u ∈ (range r).filter r.Coprime, χ (u : ZMod r) * eChar r ((a : ℤ) * (u : ℤ))) *
            (∑ v ∈ (range k).filter k.Coprime, eChar k ((a : ℤ) * (v : ℤ))) := by
      calc
        _ = ∑ u ∈ (range r).filter r.Coprime,
              (χ (k : ZMod r) * (χ (u : ZMod r) * eChar r ((a : ℤ) * (u : ℤ)))) *
                (∑ v ∈ (range k).filter k.Coprime, eChar k ((a : ℤ) * (v : ℤ))) := by
              refine sum_congr rfl fun u hu => ?_
              rw [sum_congr rfl (fun v hv => hpt u hu v hv), ← mul_sum]
        _ = (∑ u ∈ (range r).filter r.Coprime,
              χ (k : ZMod r) * (χ (u : ZMod r) * eChar r ((a : ℤ) * (u : ℤ)))) *
              (∑ v ∈ (range k).filter k.Coprime, eChar k ((a : ℤ) * (v : ℤ))) :=
              (sum_mul _ _ _).symm
        _ = _ := by rw [← mul_sum]
    rw [hsum_u, ← dirichletGaussSum_eq_sum_coprime χ (a : ℤ),
      dirichletGaussSum_of_isPrimitive hχ (a : ℤ), Int.cast_natCast]
    have ha_cop_k : k.Coprime a := ha_cop.coprime_dvd_left ⟨r, by rw [← hrk, mul_comm]⟩
    have hram_k := sum_coprime_eChar_mul_eq_ramanujanSum_one hk_pos hk_pos dvd_rfl ha_cop_k
    rw [Nat.div_self hk_pos, mul_one] at hram_k
    rw [hram_k]
    ring
  · -- Non-coprime case `¬ r.Coprime k`: both sides vanish identically.
    have hnu_k : ¬ IsUnit (k : ZMod r) :=
      fun hu => hcop_rk ((ZMod.isUnit_iff_coprime k r).mp hu).symm
    have hχk_zero : χ (k : ZMod r) = 0 := MulChar.map_nonunit χ hnu_k
    rw [hχk_zero]
    simp only [mul_zero, zero_mul]
    -- Pick a common prime factor `p` of `r` and `k`.
    have hgcd_ne1 : Nat.gcd r k ≠ 1 := hcop_rk
    obtain ⟨p, hp, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
    have hp_dvd_r : p ∣ r := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left r k)
    have hp_dvd_k : p ∣ k := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right r k)
    have hp_dvd_q : p ∣ q := by rw [← hrk]; exact dvd_mul_of_dvd_left hp_dvd_r k
    set d : ℕ := q / p
    have hpd : p * d = q := Nat.mul_div_cancel' hp_dvd_q
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
      rw [hd0, mul_zero] at hpd; exact (NeZero.ne q) hpd.symm
    have hr_dvd_d : r ∣ d := by
      rcases hp_dvd_k with ⟨k', hk'⟩
      refine ⟨k', ?_⟩
      have h1 : p * d = p * (r * k') := by rw [hpd, ← hrk, hk']; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hp_dvd_d : p ∣ d := dvd_trans hp_dvd_r hr_dvd_d
    have hcop_iff : ∀ b : ℕ, q.Coprime b ↔ d.Coprime b := by
      intro b
      rw [← hpd]
      exact ⟨fun h => h.coprime_dvd_left ⟨p, mul_comm p d⟩,
        fun hd_cop => Nat.Coprime.mul_left (hd_cop.coprime_dvd_left hp_dvd_d) hd_cop⟩
    rw [dirichletGaussSum_eq_sum_coprime]
    let Sd := (range d).filter d.Coprime
    let Sq := (range q).filter q.Coprime
    let φ : ℕ × ℕ → ℕ := fun uj => uj.1 + uj.2 * d
    have hbij : Sq = (Sd ×ˢ range p).image φ := by
      ext b
      simp only [Sq, Sd, mem_filter, mem_range, mem_image, mem_product, φ]
      constructor
      · rintro ⟨hb_lt, hcop_b⟩
        have hd_cop : d.Coprime b := (hcop_iff b).mp hcop_b
        refine ⟨(b % d, b / d), ⟨⟨Nat.mod_lt b hd_pos, ?_⟩, ?_⟩, ?_⟩
        · rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hd_cop
        · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpd])
        · dsimp only; have hdiv := Nat.div_add_mod b d; linarith
      · rintro ⟨⟨u, j⟩, ⟨⟨hu_lt, hu_cop⟩, hj_lt⟩, rfl⟩
        dsimp only
        refine ⟨?_, ?_⟩
        · have h1 : u + j * d < (j + 1) * d := by nlinarith
          have h2 : (j + 1) * d ≤ p * d := Nat.mul_le_mul_right d hj_lt
          rw [hpd] at h2; omega
        · rw [hcop_iff]
          rwa [Nat.Coprime, Nat.gcd_add_mul_right_right, ← Nat.Coprime]
    have hinj : Set.InjOn φ (((Sd ×ˢ range p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
      rintro ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ heq
      have hu₁ : u₁ < d := mem_range.mp (mem_filter.mp (mem_product.mp (mem_coe.mp h₁)).1).1
      have hu₂ : u₂ < d := mem_range.mp (mem_filter.mp (mem_product.mp (mem_coe.mp h₂)).1).1
      dsimp only [φ] at heq
      have hm₁ : (u₁ + j₁ * d) % d = u₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₁]
      have hm₂ : (u₂ + j₂ * d) % d = u₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₂]
      have hu_eq : u₁ = u₂ := by rw [← hm₁, heq, hm₂]
      subst hu_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel heq))
    have hroot_sum : ∑ j ∈ range p, eChar p ((a : ℤ) * (j : ℤ)) = 0 := by
      set ζ : ℂ := eChar p (a : ℤ)
      have hpow : ∀ j : ℕ, eChar p ((a : ℤ) * (j : ℤ)) = ζ ^ j := by
        intro j
        rw [mul_comm (a : ℤ) (j : ℤ), eChar_nat_mul]
      simp_rw [hpow]
      have hgeom : (ζ - 1) * ∑ j ∈ range p, ζ ^ j = ζ ^ p - 1 := mul_geom_sum ζ p
      have hζp : ζ ^ p = 1 := by
        rw [← hpow p, mul_comm (a : ℤ) (p : ℤ)]
        have hpz : (p : ℤ) * (a : ℤ) = 0 + (a : ℤ) * (p : ℤ) := by ring
        rw [hpz, eChar_add_int_mul p hp.pos, eChar_zero]
      rw [hζp, sub_self] at hgeom
      have hζ_ne : ζ - 1 ≠ 0 := by
        intro h0
        have hp_cop_a : p.Coprime a := ha_cop.coprime_dvd_left hp_dvd_q
        set am : ℕ := a % p
        have ham_lt : am < p := Nat.mod_lt a hp.pos
        have ham_pos : 0 < am := by
          by_contra ham0
          have hdvd_pa : p ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
          exact hp.not_dvd_one (hp_cop_a.dvd_of_dvd_mul_left (by simpa using hdvd_pa))
        have hζ_am : ζ = eChar p (am : ℤ) := by
          dsimp only [ζ, am]
          have hdiv : (a : ℤ) = ((a % p : ℕ) : ℤ) + ((a / p : ℕ) : ℤ) * (p : ℤ) := by
            have hnat : a % p + (a / p) * p = a := by
              have h := Nat.div_add_mod a p; linarith
            exact_mod_cast hnat.symm
          rw [hdiv, eChar_add_int_mul p hp.pos]
        by_cases h2am : 2 * am ≤ p
        · have hge := norm_eChar_sub_one_ge hp.pos (k := (am : ℤ))
            (by rw [abs_of_pos (by exact_mod_cast ham_pos)]; exact_mod_cast ham_pos)
            (by rw [abs_of_pos (by exact_mod_cast ham_pos)]; exact_mod_cast h2am)
          rw [← hζ_am, sub_eq_zero.mp h0, sub_self, norm_zero] at hge
          have hpos : (0 : ℝ) < 4 * ((|(am : ℤ)| : ℤ) : ℝ) / (p : ℝ) := by
            rw [abs_of_pos (by exact_mod_cast ham_pos), Int.cast_natCast]
            exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr ham_pos))
              (Nat.cast_pos.mpr hp.pos)
          linarith
        · push Not at h2am
          set am' : ℕ := p - am
          have ham'_pos : 0 < am' := by omega
          have h2am' : 2 * am' ≤ p := by omega
          have hζ_am' : ζ = eChar p (-(am' : ℤ)) := by
            rw [hζ_am]
            have hlin : (am : ℤ) = -(am' : ℤ) + 1 * (p : ℤ) := by dsimp [am']; omega
            rw [hlin, eChar_add_int_mul p hp.pos]
          have hge := norm_eChar_sub_one_ge hp.pos (k := -(am' : ℤ))
            (by rw [abs_neg, abs_of_pos (by exact_mod_cast ham'_pos)]; exact_mod_cast ham'_pos)
            (by rw [abs_neg, abs_of_pos (by exact_mod_cast ham'_pos)]; exact_mod_cast h2am')
          rw [← hζ_am', sub_eq_zero.mp h0, sub_self, norm_zero] at hge
          have hpos : (0 : ℝ) < 4 * ((|-(am' : ℤ)| : ℤ) : ℝ) / (p : ℝ) := by
            rw [abs_neg, abs_of_pos (by exact_mod_cast ham'_pos), Int.cast_natCast]
            exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr ham'_pos))
              (Nat.cast_pos.mpr hp.pos)
          linarith
      exact (mul_eq_zero.mp hgeom).resolve_left hζ_ne
    change ∑ b ∈ Sq, (DirichletCharacter.changeLevel hdvd χ) (b : ZMod q) *
      eChar q ((a : ℤ) * (b : ℤ)) = 0
    rw [hbij, Finset.sum_image hinj, Finset.sum_product]
    refine sum_eq_zero fun u hu => ?_
    have hu_cop_d : d.Coprime u := (mem_filter.mp hu).2
    have hu_cop_q : q.Coprime u := (hcop_iff u).mpr hu_cop_d
    have hpt_j : ∀ j ∈ range p,
        (DirichletCharacter.changeLevel hdvd χ) ((φ (u, j) : ℕ) : ZMod q) *
          eChar q ((a : ℤ) * ((φ (u, j) : ℕ) : ℤ)) =
          (χ (u : ZMod r) * eChar q ((a : ℤ) * (u : ℤ))) *
            eChar p ((a : ℤ) * (j : ℤ)) := by
      intro j hj
      have hφ_cop_q : q.Coprime (φ (u, j)) := by
        have hmem : φ (u, j) ∈ Sq := by
          rw [hbij]; exact mem_image.mpr ⟨(u, j), mem_product.mpr ⟨hu, hj⟩, rfl⟩
        exact (mem_filter.mp hmem).2
      have hchg :
          (DirichletCharacter.changeLevel hdvd χ) ((φ (u, j) : ℕ) : ZMod q) =
            χ ((φ (u, j) : ℕ) : ZMod r) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hdvd
          hφ_cop_q.symm.isCoprime
      have hzmod_r : ((φ (u, j) : ℕ) : ZMod r) = (u : ZMod r) := by
        dsimp only [φ]
        rcases hr_dvd_d with ⟨m_r, hm_r⟩
        rw [hm_r]
        push_cast
        simp
      rw [hchg, hzmod_r]
      dsimp only [φ]
      have he : eChar q ((a : ℤ) * ((u + j * d : ℕ) : ℤ)) =
          eChar q ((a : ℤ) * (u : ℤ)) * eChar p ((a : ℤ) * (j : ℤ)) := by
        have h1 : (a : ℤ) * ((u + j * d : ℕ) : ℤ) =
            (a : ℤ) * (u : ℤ) + (a : ℤ) * (j : ℤ) * (d : ℤ) := by push_cast; ring
        rw [h1, eChar_add]
        congr 1
        unfold eChar
        congr 1
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hqR : (q : ℝ) = (p : ℝ) * (d : ℝ) := by exact_mod_cast hpd.symm
        have hcancel :
            2 * Real.pi * (((a : ℤ) * (j : ℤ) * (d : ℤ) : ℤ) : ℝ) / (q : ℝ) =
              2 * Real.pi * (((a : ℤ) * (j : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          rw [hqR]; push_cast; field_simp [hpR, hdR]
        rw [hcancel]
      rw [he]; ring
    rw [sum_congr rfl hpt_j, ← mul_sum, hroot_sum, mul_zero]

/-- **Closed-Form Reduced-Residue Fourier Transform of Induced Quadratic Gauss Sums**:
for **every** conductor `r ≥ 1` (`[NeZero r]`), **every** multiple `q ≥ 1` (`[NeZero q]`,
`hdvd : r ∣ q`), **every** primitive quadratic character `χ : DirichletCharacter ℂ r`
(`χ.IsPrimitive`, `χ ^ 2 = 1`), and **every** target `N : ℕ`:
1. `∑_{(a, q) = 1} τ(changeLevel hdvd χ, a) e_q(-a N) =
     (if r.Coprime (q / r) then (r : ℂ) else 0) *
       (ramanujanSum (q / r) 1 : ℂ) * (ramanujanSum (q / r) N : ℂ) * χ (N : ZMod r)`.
2. `∑_{(a, q) = 1} τ(changeLevel hdvd χ, a) ^ 2 e_q(-a N) =
     (if r.Coprime (q / r) then (r : ℂ) else 0) * χ (-1 : ZMod r) *
       (ramanujanSum r N : ℂ) * ((ramanujanSum (q / r) 1 : ℂ) ^ 2 * (ramanujanSum (q / r) N : ℂ))`. -/
theorem sum_coprime_inducedGaussSum_quadratic {r q : ℕ} [NeZero r] [NeZero q]
    (hdvd : r ∣ q) {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hquad : χ ^ 2 = 1)
    (N : ℕ) :
    (∑ a ∈ (range q).filter q.Coprime,
        dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ) *
          eChar q (-((a : ℤ) * (N : ℤ))) =
      (if r.Coprime (q / r) then (r : ℂ) else 0) *
        (ramanujanSum (q / r) 1 : ℂ) * (ramanujanSum (q / r) N : ℂ) * χ (N : ZMod r)) ∧
    (∑ a ∈ (range q).filter q.Coprime,
        (dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ)) ^ 2 *
          eChar q (-((a : ℤ) * (N : ℤ))) =
      (if r.Coprime (q / r) then (r : ℂ) else 0) * χ (-1 : ZMod r) *
        (ramanujanSum r N : ℂ) *
        ((ramanujanSum (q / r) 1 : ℂ) ^ 2 * (ramanujanSum (q / r) N : ℂ))) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hinv : χ⁻¹ = χ :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hquad)
  set k : ℕ := q / r
  have hrk : r * k = q := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
    rw [hk0, mul_zero] at hrk; exact (NeZero.ne q) hrk.symm
  split_ifs with hcop_rk
  · have hχk_sq : (χ (k : ZMod r)) ^ 2 = 1 := by
      have hu_k : IsUnit (k : ZMod r) := (ZMod.isUnit_iff_coprime k r).mpr hcop_rk.symm
      rw [sq, ← MulChar.mul_apply, ← sq, hquad, MulChar.one_apply hu_k]
    constructor
    · -- First identity: linear sum over `a`.
      have hpt1 : ∀ a ∈ (range q).filter q.Coprime,
          dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ) *
            eChar q (-((a : ℤ) * (N : ℤ))) =
            ((ramanujanSum k 1 : ℂ) * χ (k : ZMod r) * dirichletGaussSum χ 1) *
              (χ (a : ZMod r) * eChar q (-((a : ℤ) * (N : ℤ)))) := by
        intro a ha
        rw [dirichletGaussSum_changeLevel hdvd hχ (mem_filter.mp ha).2, hinv]
        change ((ramanujanSum k 1 : ℂ) * χ (k : ZMod r) * χ (a : ZMod r) *
          dirichletGaussSum χ 1) * eChar q (-((a : ℤ) * (N : ℤ))) = _
        ring
      rw [sum_congr rfl hpt1, ← mul_sum]
      obtain ⟨hinj, himg⟩ := crt_coprime_image_eq hr_pos hk_pos hcop_rk
      have hSq_eq : (range q).filter q.Coprime =
          (((range r).filter r.Coprime) ×ˢ ((range k).filter k.Coprime)).image
            (fun uv => (uv.1 * k + uv.2 * r) % (r * k)) := by
        simpa only [hrk] using himg.symm
      rw [hSq_eq, Finset.sum_image hinj, Finset.sum_product]
      have hpt_uv : ∀ u ∈ (range r).filter r.Coprime, ∀ v ∈ (range k).filter k.Coprime,
          χ ((((u * k + v * r) % (r * k) : ℕ) : ZMod r)) *
            eChar q (-((((u * k + v * r) % (r * k) : ℕ) : ℤ) * (N : ℤ))) =
            χ (k : ZMod r) * (χ (u : ZMod r) * eChar r (-(N : ℤ) * (u : ℤ))) *
              eChar k (-(N : ℤ) * (v : ℤ)) := by
        intro u _ v _
        set b : ℕ := (u * k + v * r) % (r * k)
        have hb_zmod : (b : ZMod r) = (k : ZMod r) * (u : ZMod r) := by
          have hdiv : b + (r * k) * ((u * k + v * r) / (r * k)) = u * k + v * r := by
            dsimp [b]; have h := Nat.div_add_mod (u * k + v * r) (r * k); linarith
          have hcast := congrArg (fun n : ℕ => (n : ZMod r)) hdiv
          push_cast at hcast
          simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hcast
          rw [hcast]; ring
        have he : eChar q (-((b : ℤ) * (N : ℤ))) =
            eChar r (-(N : ℤ) * (u : ℤ)) * eChar k (-(N : ℤ) * (v : ℤ)) := by
          rw [show -((b : ℤ) * (N : ℤ)) = -(N : ℤ) * (b : ℤ) by ring, ← hrk]
          exact eChar_crt_split hr_pos hk_pos (-(N : ℤ)) u v
        rw [hb_zmod, map_mul, he]; ring
      have hprod_sum :
          (∑ u ∈ (range r).filter r.Coprime,
            ∑ v ∈ (range k).filter k.Coprime,
              χ ((((u * k + v * r) % (r * k) : ℕ) : ZMod r)) *
                eChar q (-((((u * k + v * r) % (r * k) : ℕ) : ℤ) * (N : ℤ)))) =
            χ (k : ZMod r) * dirichletGaussSum χ (-(N : ℤ)) * (ramanujanSum k N : ℂ) := by
        calc
          _ = ∑ u ∈ (range r).filter r.Coprime,
                (χ (k : ZMod r) * (χ (u : ZMod r) * eChar r (-(N : ℤ) * (u : ℤ)))) *
                  (∑ v ∈ (range k).filter k.Coprime, eChar k (-(N : ℤ) * (v : ℤ))) := by
                refine sum_congr rfl fun u hu => ?_
                rw [sum_congr rfl (fun v hv => hpt_uv u hu v hv), ← mul_sum]
          _ = χ (k : ZMod r) *
                (∑ u ∈ (range r).filter r.Coprime, χ (u : ZMod r) * eChar r (-(N : ℤ) * (u : ℤ))) *
                (∑ v ∈ (range k).filter k.Coprime, eChar k (-(N : ℤ) * (v : ℤ))) := by
                rw [← sum_mul, ← mul_sum]
          _ = _ := by
                rw [← dirichletGaussSum_eq_sum_coprime χ (-(N : ℤ))]
                have hram_k := sum_coprime_eChar_neg_eq_ramanujanSum hk_pos hk_pos dvd_rfl N
                rw [Nat.div_self hk_pos] at hram_k
                have hram_k' :
                    ∑ v ∈ (range k).filter k.Coprime, eChar k (-(N : ℤ) * (v : ℤ)) =
                      (ramanujanSum k N : ℂ) := by
                  rw [← hram_k]
                  refine sum_congr rfl fun v _ => by congr 1; push_cast; ring
                rw [hram_k']
      rw [hprod_sum, dirichletGaussSum_of_isPrimitive hχ (-(N : ℤ)), hinv]
      have hnegN : χ ((-((N : ℤ) : ZMod r))) = χ (-1 : ZMod r) * χ (N : ZMod r) := by
        have hz : (-((N : ℤ) : ZMod r)) = (-1 : ZMod r) * (N : ZMod r) := by push_cast; ring
        rw [hz, map_mul]
      have hneg1_sq : (χ (-1 : ZMod r)) ^ 2 = 1 := by
        have hu : IsUnit (-1 : ZMod r) := IsUnit.neg isUnit_one
        rw [sq, ← MulChar.mul_apply, ← sq, hquad, MulChar.one_apply hu]
      calc
        _ = (ramanujanSum k 1 : ℂ) * (ramanujanSum k N : ℂ) *
              (χ (k : ZMod r)) ^ 2 * χ ((-((N : ℤ) : ZMod r))) *
              (dirichletGaussSum χ 1) ^ 2 := by
            rw [Int.cast_neg]; ring
        _ = (ramanujanSum k 1 : ℂ) * (ramanujanSum k N : ℂ) * 1 *
              (χ (-1 : ZMod r) * χ (N : ZMod r)) * (χ (-1 : ZMod r) * (r : ℂ)) := by
            rw [hχk_sq, hnegN, dirichletGaussSum_sq_of_isPrimitive_quadratic hχ hquad]
        _ = (r : ℂ) * (ramanujanSum k 1 : ℂ) * (ramanujanSum k N : ℂ) *
              ((χ (-1 : ZMod r)) ^ 2 * χ (N : ZMod r)) := by ring
        _ = (r : ℂ) * (ramanujanSum k 1 : ℂ) * (ramanujanSum k N : ℂ) * χ (N : ZMod r) := by
            rw [hneg1_sq, one_mul]
    · -- Second identity: squared sum over `a`.
      have hpt2 : ∀ a ∈ (range q).filter q.Coprime,
          (dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ)) ^ 2 *
            eChar q (-((a : ℤ) * (N : ℤ))) =
            ((r : ℂ) * χ (-1 : ZMod r) * (ramanujanSum k 1 : ℂ) ^ 2) *
              eChar q (-((a : ℤ) * (N : ℤ))) := by
        intro a ha
        have ha_cop_q : q.Coprime a := (mem_filter.mp ha).2
        have ha_cop_r : r.Coprime a := ha_cop_q.coprime_dvd_left hdvd
        have hχa_sq : (χ (a : ZMod r)) ^ 2 = 1 := by
          have hu_a : IsUnit (a : ZMod r) := (ZMod.isUnit_iff_coprime a r).mpr ha_cop_r.symm
          rw [sq, ← MulChar.mul_apply, ← sq, hquad, MulChar.one_apply hu_a]
        rw [dirichletGaussSum_changeLevel hdvd hχ ha_cop_q, hinv]
        change ((ramanujanSum k 1 : ℂ) * χ (k : ZMod r) * χ (a : ZMod r) *
          dirichletGaussSum χ 1) ^ 2 * eChar q (-((a : ℤ) * (N : ℤ))) = _
        calc
          ((ramanujanSum k 1 : ℂ) * χ (k : ZMod r) * χ (a : ZMod r) * dirichletGaussSum χ 1) ^ 2 *
              eChar q (-((a : ℤ) * (N : ℤ)))
              = (ramanujanSum k 1 : ℂ) ^ 2 * (χ (k : ZMod r)) ^ 2 * (χ (a : ZMod r)) ^ 2 *
                  (dirichletGaussSum χ 1) ^ 2 * eChar q (-((a : ℤ) * (N : ℤ))) := by ring
          _ = ((r : ℂ) * χ (-1 : ZMod r) * (ramanujanSum k 1 : ℂ) ^ 2) *
                  eChar q (-((a : ℤ) * (N : ℤ))) := by
                rw [hχk_sq, hχa_sq, dirichletGaussSum_sq_of_isPrimitive_quadratic hχ hquad]; ring
      rw [sum_congr rfl hpt2, ← mul_sum]
      have hram_q := sum_coprime_eChar_neg_eq_ramanujanSum hq_pos hq_pos dvd_rfl N
      rw [Nat.div_self hq_pos] at hram_q
      have hram_q' :
          ∑ a ∈ (range q).filter q.Coprime, eChar q (-((a : ℤ) * (N : ℤ))) =
            (ramanujanSum q N : ℂ) := by
        rw [← hram_q]
        refine sum_congr rfl fun a _ => by congr 1; push_cast; ring
      rw [hram_q', ← hrk, ramanujanSum_mul_of_coprime hcop_rk N]
      push_cast; ring
  · -- Non-coprime case `¬ r.Coprime k`: every summand vanishes since `χ (k : ZMod r) = 0`.
    simp only [zero_mul]
    have hnu_k : ¬ IsUnit (k : ZMod r) :=
      fun hu => hcop_rk ((ZMod.isUnit_iff_coprime k r).mp hu).symm
    have hχk_zero : χ ((q / r : ℕ) : ZMod r) = 0 := MulChar.map_nonunit χ hnu_k
    have hterm_zero : ∀ a ∈ (range q).filter q.Coprime,
        dirichletGaussSum (DirichletCharacter.changeLevel hdvd χ) (a : ℤ) = 0 := by
      intro a ha
      rw [dirichletGaussSum_changeLevel hdvd hχ (mem_filter.mp ha).2, hχk_zero]
      ring
    constructor
    · refine sum_eq_zero fun a ha => by rw [hterm_zero a ha, zero_mul]
    · refine sum_eq_zero fun a ha => by rw [hterm_zero a ha, sq, zero_mul, zero_mul]

/-! ### Section 4: Unconditional Real-Axis Positivity for `q ≤ 4` & `r ≥ 5` Conductor Lower Bound -/

/-- **Unconditional Real-Axis Positivity of `L(σ, χ)` Across All Moduli `1 ≤ q ≤ 4`**:
for **every** modulus `1 ≤ q ≤ 4` (`[NeZero q]`), **every** nontrivial Dirichlet character
`χ : DirichletCharacter ℂ q` (`χ ≠ 1`), and **every** real `σ > 0`,
`0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re` (and hence
`DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0`). -/
theorem LFunction_re_pos_of_le_four {q : ℕ} [NeZero q] (hq4 : q ≤ 4)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) :
    0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hs_re : 0 < ((σ : ℂ)).re := by simp [hσ]
  interval_cases q
  · -- `q = 1`: no nontrivial Dirichlet character exists.
    exfalso
    apply hχ
    apply DFunLike.ext
    intro x
    rw [Subsingleton.elim x (1 : ZMod 1), map_one, map_one]
  · -- `q = 2`: no nontrivial Dirichlet character exists.
    exfalso
    apply hχ
    apply DFunLike.ext
    intro x
    have hx_lt : x.val < 2 := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x]
    set v := x.val
    interval_cases v
    · have hnu0 : ¬ IsUnit (0 : ZMod 2) :=
        fun hu => absurd ((ZMod.isUnit_iff_coprime 0 2).mp hu) (by decide)
      change χ 0 = (1 : DirichletCharacter ℂ 2) 0
      exact (MulChar.map_nonunit χ hnu0).trans (MulChar.map_nonunit 1 hnu0).symm
    · simp
  · -- `q = 3`: unique nontrivial character satisfies `χ 1 = 1, χ 2 = -1, χ 0 = 0`.
    have hnu0 : ¬ IsUnit (0 : ZMod 3) :=
      fun hu => absurd ((ZMod.isUnit_iff_coprime 0 3).mp hu) (by decide)
    have hχ0 : χ (0 : ZMod 3) = 0 := MulChar.map_nonunit χ hnu0
    have hχ1 : χ (1 : ZMod 3) = 1 := map_one χ
    have hχ2 : χ (2 : ZMod 3) = -1 := by
      have hsq : (χ (2 : ZMod 3)) ^ 2 = 1 := by
        rw [sq, ← map_mul]
        have h22 : (2 : ZMod 3) * 2 = 1 := by decide
        rw [h22, map_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        apply hχ
        apply DFunLike.ext
        intro x
        have hx_lt : x.val < 3 := ZMod.val_lt x
        rw [← ZMod.natCast_zmod_val x]
        set v := x.val
        interval_cases v
        · change χ 0 = (1 : DirichletCharacter ℂ 3) 0
          exact hχ0.trans (MulChar.map_nonunit 1 hnu0).symm
        · simp
        · have hu2 : IsUnit (2 : ZMod 3) :=
            (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
          change χ 2 = (1 : DirichletCharacter ℂ 3) 2
          exact h1.trans (MulChar.one_apply hu2).symm
      · exact hm1
    have hstep : ∀ N : ℕ,
        ∑ k ∈ Icc 1 N, χ (k : ZMod 3) = ((if N % 3 = 1 then (1 : ℝ) else 0) : ℂ) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
        have hmod : ((n + 1 : ℕ) : ZMod 3) = (((n + 1) % 3 : ℕ) : ZMod 3) :=
          (ZMod.natCast_mod (n + 1) 3).symm
        rw [hmod]
        have hr_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
        have hadd_mod : (n + 1) % 3 = (n % 3 + 1) % 3 := Nat.add_mod n 1 3
        rw [hadd_mod]
        set r := n % 3
        interval_cases r <;> simp [hχ0, hχ1, hχ2]
    have htail := LFunction_eq_sum_Icc_add_tail hχ hs_re (U := 2) (by decide)
    have hsum2 :
        ∑ n ∈ (Icc 1 2 : Finset ℕ), χ (n : ZMod 3) * (n : ℂ) ^ (-(σ : ℂ)) =
          ((1 - (2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      have hIcc2 : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
      rw [hIcc2, sum_pair (by decide)]
      have h1pow : ((1 : ℕ) : ℂ) ^ (-(σ : ℂ)) = 1 := by simp
      have h2pow : ((2 : ℕ) : ℂ) ^ (-(σ : ℂ)) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h1pow, h2pow]
      have hc1 : ((1 : ℕ) : ZMod 3) = 1 := rfl
      have hc2 : ((2 : ℕ) : ZMod 3) = 2 := rfl
      rw [hc1, hc2, hχ1, hχ2]
      push_cast; ring
    have hpart2 : ∑ n ∈ (Icc 1 2 : Finset ℕ), χ (n : ZMod 3) = 0 := by
      rw [hstep 2]; norm_num
    rw [hsum2, hpart2, zero_mul, sub_zero] at htail
    let g : ℝ → ℝ := fun t =>
      if 2 < t then (if Nat.floor t % 3 = 1 then (1 : ℝ) else 0) * t ^ (-(σ + 1)) else 0
    have hint_eq :
        (∫ t in Set.Ioi ((2 : ℕ) : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod 3)) * (t : ℂ) ^ (-((σ : ℂ) + 1))) =
          ((∫ t in Set.Ioi ((2 : ℕ) : ℝ), g t : ℝ) : ℂ) := by
      refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans
        (_root_.integral_ofReal (𝕜 := ℂ) (f := g))
      have ht2 : 2 < t := by simpa using Set.mem_Ioi.mp ht
      have ht0 : 0 ≤ t := by linarith
      rw [hstep (Nat.floor t)]
      have hpow_t : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
        rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0]
      rw [hpow_t]
      by_cases hmod : Nat.floor t % 3 = 1 <;> simp [g, ht2, hmod]
    rw [hint_eq] at htail
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
      intro t
      dsimp [g]
      split_ifs with ht2 hmod
      · exact mul_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)
      · simp
      · rfl
    have hint_nn : 0 ≤ ∫ t in Set.Ioi ((2 : ℕ) : ℝ), g t :=
      MeasureTheory.integral_nonneg hg_nn
    have hmain_pos : 0 < 1 - (2 : ℝ) ^ (-σ) := by
      have hlt : (2 : ℝ) ^ (-σ) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [Real.rpow_zero] at hlt
      linarith
    have hre :
        (DirichletCharacter.LFunction χ (σ : ℂ)).re =
          (1 - (2 : ℝ) ^ (-σ)) + σ * ∫ t in Set.Ioi ((2 : ℕ) : ℝ), g t := by
      rw [htail]
      have hc :
          ((1 - (2 : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (σ : ℂ) * ((∫ t in Set.Ioi ((2 : ℕ) : ℝ), g t : ℝ) : ℂ) =
            (((1 - (2 : ℝ) ^ (-σ)) + σ * ∫ t in Set.Ioi ((2 : ℕ) : ℝ), g t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hre]
    nlinarith [mul_nonneg hσ.le hint_nn]
  · -- `q = 4`: unique nontrivial character satisfies `χ 1 = 1, χ 3 = -1, χ 0 = χ 2 = 0`.
    have hnu0 : ¬ IsUnit (0 : ZMod 4) :=
      fun hu => absurd ((ZMod.isUnit_iff_coprime 0 4).mp hu) (by decide)
    have hnu2 : ¬ IsUnit (2 : ZMod 4) :=
      fun hu => absurd ((ZMod.isUnit_iff_coprime 2 4).mp hu) (by decide)
    have hχ0 : χ (0 : ZMod 4) = 0 := MulChar.map_nonunit χ hnu0
    have hχ2 : χ (2 : ZMod 4) = 0 := MulChar.map_nonunit χ hnu2
    have hχ1 : χ (1 : ZMod 4) = 1 := map_one χ
    have hχ3 : χ (3 : ZMod 4) = -1 := by
      have hsq : (χ (3 : ZMod 4)) ^ 2 = 1 := by
        rw [sq, ← map_mul]
        have h33 : (3 : ZMod 4) * 3 = 1 := by decide
        rw [h33, map_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        apply hχ
        apply DFunLike.ext
        intro x
        have hx_lt : x.val < 4 := ZMod.val_lt x
        rw [← ZMod.natCast_zmod_val x]
        set v := x.val
        interval_cases v
        · change χ 0 = (1 : DirichletCharacter ℂ 4) 0
          exact hχ0.trans (MulChar.map_nonunit 1 hnu0).symm
        · simp
        · change χ 2 = (1 : DirichletCharacter ℂ 4) 2
          exact hχ2.trans (MulChar.map_nonunit 1 hnu2).symm
        · have hu3 : IsUnit (3 : ZMod 4) :=
            (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
          change χ 3 = (1 : DirichletCharacter ℂ 4) 3
          exact h1.trans (MulChar.one_apply hu3).symm
      · exact hm1
    have hstep : ∀ N : ℕ,
        ∑ k ∈ Icc 1 N, χ (k : ZMod 4) =
          ((if N % 4 = 1 ∨ N % 4 = 2 then (1 : ℝ) else 0) : ℂ) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
        have hmod : ((n + 1 : ℕ) : ZMod 4) = (((n + 1) % 4 : ℕ) : ZMod 4) :=
          (ZMod.natCast_mod (n + 1) 4).symm
        rw [hmod]
        have hr_lt : n % 4 < 4 := Nat.mod_lt n (by decide)
        have hadd_mod : (n + 1) % 4 = (n % 4 + 1) % 4 := Nat.add_mod n 1 4
        rw [hadd_mod]
        set r := n % 4
        interval_cases r <;> simp [hχ0, hχ1, hχ2, hχ3]
    have htail := LFunction_eq_sum_Icc_add_tail hχ hs_re (U := 3) (by decide)
    have hsum3 :
        ∑ n ∈ (Icc 1 3 : Finset ℕ), χ (n : ZMod 4) * (n : ℂ) ^ (-(σ : ℂ)) =
          ((1 - (3 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      have hIcc3 : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
      rw [hIcc3]
      simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        sum_pair (by decide : (2 : ℕ) ≠ 3)]
      have h1pow : ((1 : ℕ) : ℂ) ^ (-(σ : ℂ)) = 1 := by simp
      have h3pow : ((3 : ℕ) : ℂ) ^ (-(σ : ℂ)) = (((3 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [show ((3 : ℕ) : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
          show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
      rw [h1pow, h3pow]
      have hc1 : ((1 : ℕ) : ZMod 4) = 1 := rfl
      have hc2 : ((2 : ℕ) : ZMod 4) = 2 := rfl
      have hc3 : ((3 : ℕ) : ZMod 4) = 3 := rfl
      rw [hc1, hc2, hc3, hχ1, hχ2, hχ3]
      push_cast; ring
    have hpart3 : ∑ n ∈ (Icc 1 3 : Finset ℕ), χ (n : ZMod 4) = 0 := by
      rw [hstep 3]; norm_num
    rw [hsum3, hpart3, zero_mul, sub_zero] at htail
    let g : ℝ → ℝ := fun t =>
      if 3 < t then
        (if Nat.floor t % 4 = 1 ∨ Nat.floor t % 4 = 2 then (1 : ℝ) else 0) * t ^ (-(σ + 1))
      else 0
    have hint_eq :
        (∫ t in Set.Ioi ((3 : ℕ) : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod 4)) * (t : ℂ) ^ (-((σ : ℂ) + 1))) =
          ((∫ t in Set.Ioi ((3 : ℕ) : ℝ), g t : ℝ) : ℂ) := by
      refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans
        (_root_.integral_ofReal (𝕜 := ℂ) (f := g))
      have ht3 : 3 < t := by simpa using Set.mem_Ioi.mp ht
      have ht0 : 0 ≤ t := by linarith
      rw [hstep (Nat.floor t)]
      have hpow_t : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
        rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0]
      rw [hpow_t]
      by_cases hmod : Nat.floor t % 4 = 1 ∨ Nat.floor t % 4 = 2 <;> simp [g, ht3, hmod]
    rw [hint_eq] at htail
    have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
      intro t
      dsimp [g]
      split_ifs with ht3 hmod
      · exact mul_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)
      · simp
      · rfl
    have hint_nn : 0 ≤ ∫ t in Set.Ioi ((3 : ℕ) : ℝ), g t :=
      MeasureTheory.integral_nonneg hg_nn
    have hmain_pos : 0 < 1 - (3 : ℝ) ^ (-σ) := by
      have hlt : (3 : ℝ) ^ (-σ) < (3 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [Real.rpow_zero] at hlt
      linarith
    have hre :
        (DirichletCharacter.LFunction χ (σ : ℂ)).re =
          (1 - (3 : ℝ) ^ (-σ)) + σ * ∫ t in Set.Ioi ((3 : ℕ) : ℝ), g t := by
      rw [htail]
      have hc :
          ((1 - (3 : ℝ) ^ (-σ) : ℝ) : ℂ) +
              (σ : ℂ) * ((∫ t in Set.Ioi ((3 : ℕ) : ℝ), g t : ℝ) : ℂ) =
            (((1 - (3 : ℝ) ^ (-σ)) + σ * ∫ t in Set.Ioi ((3 : ℕ) : ℝ), g t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hre]
    nlinarith [mul_nonneg hσ.le hint_nn]

/-- **Unconditional Conductor Lower Bound `5 ≤ r` for Any Real Zero on `(0, +∞)`**:
any nontrivial Dirichlet character `χ : DirichletCharacter ℂ r` (`[NeZero r]`, `χ ≠ 1`) satisfying
`DirichletCharacter.LFunction χ (β : ℂ) = 0` for some real `β > 0` must have modulus `5 ≤ r`. -/
theorem five_le_modulus_of_LFunction_real_zero {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {β : ℝ} (hβ : 0 < β)
    (hzero : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    5 ≤ r := by
  by_contra hlt5
  have hr4 : r ≤ 4 := by omega
  have hpos := LFunction_re_pos_of_le_four hr4 hχ hβ
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end TruthMines.GoldbachConjecture

end
