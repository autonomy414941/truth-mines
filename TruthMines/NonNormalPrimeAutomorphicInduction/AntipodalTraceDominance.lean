-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.Positivity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal `SatakeParameter` Trace-Square Dominance and Rigidity at Inert Places

At an unramified base place `v` of `F` that is inert of prime residue degree `ℓ ∈ {2, 3}` in the
cyclic intermediate field `K = L^{C_p}` of a non-normal extension `E / F` (`Gal(L / F) ≅ C_p ⋊ C_d`),
unramified base change fixes the `ℓ`-th powers `B.pow ℓ = A.pow ℓ` of a candidate `SatakeParameter`
`B` against the induced target `A`, while central-character pinning fixes `satakeDet B = satakeDet A`.

Unlike `Lemma 16.1` of B. Liu (`arXiv:2612.28560v1`, p. 58), which requires `|tr(A^j)| = 1` for all
`m_tot ∤ j` and therefore fails at `j = ℓ` on non-normal monomial inductions (`m_rel ≥ 2`),
`B.pow ℓ = A.pow ℓ` already forces `satakePowerTrace B j = satakePowerTrace A j` whenever `ℓ ∣ j`.
This module proves, directly on `SatakeParameter`:
1. `dihedralQuadratic_satake_dominance_and_rigidity` (`ℓ = 2, m = 2`, odd ranks `2*(aPos + aNeg) + 1`),
2. `dihedralCubic_satake_dominance_and_rigidity` (`ℓ = 2, m = 3`, odd ranks `2*(n0 + n1 + n2) + 1`),
3. `metacyclicCubicQuadratic_satake_dominance_and_rigidity` (`ℓ = 3, m = 2`, ranks `3*(aPos + aNeg) + 1`),
4. `frobenius20Quadratic_satake_dominance_and_rigidity` (`p = 5, F_{20}, ℓ = 2, m = 2`, primitive 8th-root fiber),
5. `frobenius20Cubic_satake_dominance_and_rigidity` (`p = 5, F_{20}, ℓ = 2, m = 3`, primitive 12th-root fiber),
6. `agl1SevenQuadratic_satake_dominance_and_rigidity` (`p = 7, AGL_1(𝔽_7), ℓ = 2, m = 2` along `K_1 / F`),
showing in each family that `B.pow ℓ = A.pow ℓ` and `satakeDet B = satakeDet A` imply
`‖satakePowerTrace A j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2` for every `j ≥ 1`, with equality across
`j ≥ 1` holding if and only if `B = A` (the `ξ = 1` inert fibers of `F_{20}` and `AGL_1(𝔽_7)` are
directly special cases `(aPos, aNeg) = (1, 1)` and `(n0, n1, n2) = (1, 1, 1)` of items 1 and 2).
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/-- Determinant of a rank-`n` `SatakeParameter`, defined as the product of its unit eigenvalues. -/
def satakeDet {n : ℕ} (a : SatakeParameter n) : ℂˣ :=
  a.eigenvalues.prod

/-- `j`-th power trace of a `SatakeParameter`, matching `RankinSelberg.powerTrace`. -/
def satakePowerTrace {n : ℕ} (a : SatakeParameter n) (j : ℕ) : ℂ :=
  powerTrace a.complexEigenvalues j

/-- Whenever `B.pow ℓ = A.pow ℓ`, every `j` divisible by `ℓ` automatically has identical power
traces `satakePowerTrace B j = satakePowerTrace A j`. -/
theorem satakePowerTrace_eq_of_pow_eq_of_dvd {n ℓ j : ℕ}
    {A B : SatakeParameter n} (hpow : B.pow ℓ = A.pow ℓ) (hdvd : ℓ ∣ j) :
    satakePowerTrace B j = satakePowerTrace A j := by
  rcases hdvd with ⟨k, rfl⟩
  have heig : B.1.map (fun α : ℂˣ => α ^ ℓ) = A.1.map (fun α : ℂˣ => α ^ ℓ) :=
    congrArg Subtype.val hpow
  unfold satakePowerTrace powerTrace SatakeParameter.complexEigenvalues SatakeParameter.eigenvalues
  have hmap : ∀ M : Multiset ℂˣ,
      (M.map Units.val).map (fun z : ℂ => z ^ (ℓ * k)) =
        ((M.map fun α : ℂˣ => α ^ ℓ).map Units.val).map (fun z : ℂ => z ^ k) := by
    intro M
    simp only [Multiset.map_map, Function.comp_def, Units.val_pow_eq_pow_val, pow_mul]
  rw [hmap B.1, hmap A.1, heig]

/-- Twisting a `SatakeParameter` by a unit-norm scalar `u : ℂˣ` (`‖(u : ℂ)‖ = 1`) preserves
`‖satakePowerTrace a j‖` for every `j`. -/
theorem norm_satakePowerTrace_twist {n : ℕ} (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1)
    (a : SatakeParameter n) (j : ℕ) :
    ‖satakePowerTrace (a.twist u) j‖ = ‖satakePowerTrace a j‖ := by
  have hfactor : ∀ M : Multiset ℂˣ,
      (((M.map fun α => u * α).map Units.val).map (fun z : ℂ => z ^ j)).sum =
        (u : ℂ) ^ j * ((M.map Units.val).map (fun z : ℂ => z ^ j)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Units.val_mul, mul_pow]
      rw [ih, mul_add]
  unfold satakePowerTrace powerTrace SatakeParameter.complexEigenvalues
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  rw [hfactor a.1, norm_mul, norm_pow, hu, one_pow, one_mul]

private theorem twist_pow {n : ℕ} (u : ℂˣ) (a : SatakeParameter n) (ℓ : ℕ) :
    (a.twist u).pow ℓ = (a.pow ℓ).twist (u ^ ℓ) := by
  apply Subtype.ext
  simp [SatakeParameter.twist, SatakeParameter.pow, SatakeParameter.eigenvalues,
    Multiset.map_map, mul_pow]

private theorem twist_twist {n : ℕ} (u v : ℂˣ) (a : SatakeParameter n) :
    (a.twist v).twist u = a.twist (u * v) := by
  apply Subtype.ext
  simp [SatakeParameter.twist, SatakeParameter.eigenvalues, Multiset.map_map, mul_assoc]

private theorem twist_one {n : ℕ} (a : SatakeParameter n) :
    a.twist 1 = a := by
  apply Subtype.ext
  simp [SatakeParameter.twist, SatakeParameter.eigenvalues]

private theorem twist_injective {n : ℕ} (u : ℂˣ) :
    Function.Injective (SatakeParameter.twist u (n := n)) := by
  intro a b h
  have := congrArg (SatakeParameter.twist u⁻¹) h
  simpa [twist_twist, twist_one] using this

private theorem satakeDet_twist {n : ℕ} (u : ℂˣ) (a : SatakeParameter n) :
    satakeDet (a.twist u) = u ^ n * satakeDet a := by
  have hM : ∀ M : Multiset ℂˣ, (M.map fun α => u * α).prod = u ^ M.card * M.prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      rw [ih]
      ac_rfl
  unfold satakeDet SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  rw [hM a.1, a.2]

/-! ### Section 1: Fourth and sixth roots of unity in `ℂˣ` -/

/-- The imaginary unit `i` as a unit in `ℂˣ`. -/
def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

@[simp] theorem coe_unitI : ((unitI : ℂˣ) : ℂ) = Complex.I := rfl

theorem unitI_sq : unitI ^ 2 = (-1 : ℂˣ) := by
  apply Units.ext
  simp [unitI, sq]

/-- Primitive cube root of unity `ω = (-1 + i √3) / 2` in `ℂ`. -/
def omegaComplex : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private theorem sq_sqrt_three_complex : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

theorem omegaComplex_sq_add_omega_add_one :
    omegaComplex ^ 2 + omegaComplex + 1 = 0 := by
  unfold omegaComplex
  ring_nf
  rw [sq_sqrt_three_complex, Complex.I_sq]
  norm_num

theorem omegaComplex_cube : omegaComplex ^ 3 = 1 := by
  have h := omegaComplex_sq_add_omega_add_one
  linear_combination (omegaComplex - 1) * h

theorem omegaComplex_ne_zero : omegaComplex ≠ 0 := by
  intro h0
  have : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = omegaComplex ^ 3 := omegaComplex_cube.symm
      _ = 0 := by simp [h0]
  exact one_ne_zero this

/-- Primitive cube root of unity `ω = (-1 + i √3) / 2` as an element of `ℂˣ`. -/
def unitOmega : ℂˣ := Units.mk0 omegaComplex omegaComplex_ne_zero

@[simp] theorem coe_unitOmega : ((unitOmega : ℂˣ) : ℂ) = omegaComplex := rfl

theorem unitOmega_cube : unitOmega ^ 3 = 1 := by
  apply Units.ext
  simpa [Units.val_pow_eq_pow_val] using omegaComplex_cube

private theorem omegaComplex_re_im :
    omegaComplex.re = -1 / 2 ∧ omegaComplex.im = Real.sqrt 3 / 2 := by
  unfold omegaComplex
  constructor <;> simp

private theorem omegaComplex_sq_re_im :
    (omegaComplex ^ 2).re = -1 / 2 ∧ (omegaComplex ^ 2).im = -(Real.sqrt 3 / 2) := by
  have h : omegaComplex ^ 2 = -1 - omegaComplex := by
    linear_combination omegaComplex_sq_add_omega_add_one
  rw [h]
  obtain ⟨hre, him⟩ := omegaComplex_re_im
  constructor
  · simp [hre]; ring
  · simp [him]

private theorem normSq_eisenstein_int (a b c : ℤ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * omegaComplex + (c : ℂ) * omegaComplex ^ 2) =
      (((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 : ℤ) : ℝ) / 2 := by
  obtain ⟨wre, wim⟩ := omegaComplex_re_im
  obtain ⟨w2re, w2im⟩ := omegaComplex_sq_re_im
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, wre, wim, w2re, w2im]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (1 / 4 * ((b : ℝ) - (c : ℝ)) ^ 2) * hsq3

private theorem normSq_eisenstein_int_conj (a b c : ℤ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * omegaComplex ^ 2 + (c : ℂ) * omegaComplex) =
      (((a - c) ^ 2 + (c - b) ^ 2 + (b - a) ^ 2 : ℤ) : ℝ) / 2 := by
  have : (a : ℂ) + (b : ℂ) * omegaComplex ^ 2 + (c : ℂ) * omegaComplex =
      (a : ℂ) + (c : ℂ) * omegaComplex + (b : ℂ) * omegaComplex ^ 2 := by ring
  rw [this, normSq_eisenstein_int]

/-! ### Section 2: Multiset root-fiber extraction in `ℂˣ` -/

private lemma units_sq_eq_iff (α u : ℂˣ) :
    α ^ 2 = u ^ 2 ↔ α = u ∨ α = -u := by
  constructor
  · intro h
    have hc : (α : ℂ) ^ 2 = (u : ℂ) ^ 2 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h1 | h2
    · left; exact Units.ext h1
    · right; exact Units.ext (by simpa using h2)
  · rintro (rfl | rfl) <;> simp

private lemma units_cube_eq_iff (α u : ℂˣ) :
    α ^ 3 = u ^ 3 ↔ α = u ∨ α = unitOmega * u ∨ α = unitOmega ^ 2 * u := by
  constructor
  · intro h
    have hc : (α : ℂ) ^ 3 - (u : ℂ) ^ 3 = 0 := by
      have hv : (α : ℂ) ^ 3 = (u : ℂ) ^ 3 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
      exact sub_eq_zero.mpr hv
    have hfac : ((α : ℂ) - u) * ((α : ℂ) - omegaComplex * u) *
        ((α : ℂ) - omegaComplex ^ 2 * u) = 0 := by
      have hw := omegaComplex_sq_add_omega_add_one
      have hw3 : omegaComplex ^ 3 - 1 = 0 := sub_eq_zero.mpr omegaComplex_cube
      linear_combination hc - ((u : ℂ) * (α : ℂ) ^ 2 - (u : ℂ) ^ 2 * (α : ℂ)) * hw +
        ((u : ℂ) ^ 2 * (α : ℂ) - (u : ℂ) ^ 3) * hw3
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact Units.ext (sub_eq_zero.mp h1)
      · right; left; exact Units.ext (by simpa using sub_eq_zero.mp h2)
    · right; right; exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h3)
  · rintro (rfl | rfl | rfl)
    · rfl
    · rw [mul_pow, unitOmega_cube, one_mul]
    · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by ring, pow_mul, unitOmega_cube, one_pow, one_mul]

private lemma multiset_sq_eq_replicate (u : ℂˣ) :
    ∀ {m : ℕ} {M : Multiset ℂˣ},
      M.map (fun α : ℂˣ => α ^ 2) = Multiset.replicate m (u ^ 2) →
      ∃ k ≤ m, M = Multiset.replicate (m - k) u + Multiset.replicate k (-u) := by
  intro m M
  induction M using Multiset.induction_on generalizing m with
  | empty =>
    intro h
    have hm : m = 0 := by
      have := congrArg Multiset.card h
      simpa using this.symm
    subst hm
    exact ⟨0, le_rfl, by simp⟩
  | cons α M ih =>
    intro h
    cases m with
    | zero =>
      have := congrArg Multiset.card h
      simp at this
    | succ m' =>
      rw [Multiset.map_cons, Multiset.replicate_succ] at h
      have hα_mem : α ^ 2 ∈ (u ^ 2) ::ₘ Multiset.replicate m' (u ^ 2) := by
        rw [← h]; exact Multiset.mem_cons_self _ _
      have hα_sq : α ^ 2 = u ^ 2 := by
        rcases Multiset.mem_cons.mp hα_mem with h1 | h2
        · exact h1
        · exact Multiset.eq_of_mem_replicate h2
      rw [hα_sq, Multiset.cons_inj_right] at h
      obtain ⟨k', hk', hM'⟩ := ih h
      rcases (units_sq_eq_iff α u).mp hα_sq with rfl | rfl
      · refine ⟨k', Nat.le_succ_of_le hk', ?_⟩
        rw [Nat.succ_sub hk', Multiset.replicate_succ, hM', Multiset.cons_add]
      · refine ⟨k' + 1, Nat.succ_le_succ hk', ?_⟩
        rw [Nat.succ_sub_succ, Multiset.replicate_succ, hM', add_comm (Multiset.replicate _ u),
          ← Multiset.cons_add, add_comm]

private lemma multiset_cube_eq_replicate (u : ℂˣ) :
    ∀ {m : ℕ} {M : Multiset ℂˣ},
      M.map (fun α : ℂˣ => α ^ 3) = Multiset.replicate m (u ^ 3) →
      ∃ c0 c1 c2 : ℕ, c0 + c1 + c2 = m ∧
        M = Multiset.replicate c0 u + Multiset.replicate c1 (unitOmega * u) +
          Multiset.replicate c2 (unitOmega ^ 2 * u) := by
  intro m M
  induction M using Multiset.induction_on generalizing m with
  | empty =>
    intro h
    have hm : m = 0 := by
      have := congrArg Multiset.card h
      simpa using this.symm
    subst hm
    exact ⟨0, 0, 0, rfl, by simp⟩
  | cons α M ih =>
    intro h
    cases m with
    | zero =>
      have := congrArg Multiset.card h
      simp at this
    | succ m' =>
      rw [Multiset.map_cons, Multiset.replicate_succ] at h
      have hα_mem : α ^ 3 ∈ (u ^ 3) ::ₘ Multiset.replicate m' (u ^ 3) := by
        rw [← h]; exact Multiset.mem_cons_self _ _
      have hα_cb : α ^ 3 = u ^ 3 := by
        rcases Multiset.mem_cons.mp hα_mem with h1 | h2
        · exact h1
        · exact Multiset.eq_of_mem_replicate h2
      rw [hα_cb, Multiset.cons_inj_right] at h
      obtain ⟨c0, c1, c2, hsum, hM'⟩ := ih h
      rcases (units_cube_eq_iff α u).mp hα_cb with rfl | rfl | rfl
      · refine ⟨c0 + 1, c1, c2, by omega, ?_⟩
        rw [hM', Multiset.replicate_succ, Multiset.cons_add, Multiset.cons_add]
      · refine ⟨c0, c1 + 1, c2, by omega, ?_⟩
        rw [hM', Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]
        abel
      · refine ⟨c0, c1, c2 + 1, by omega, ?_⟩
        rw [hM', Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]
        abel

private lemma filter_replicate_eq {α : Type*} [DecidableEq α] (m : ℕ) (c d : α) :
    (Multiset.replicate m c).filter (fun x => x = d) =
      if c = d then Multiset.replicate m c else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons, ih]
    split_ifs with h <;> simp [h]

private lemma multiset_split_two_fibers (f : ℂˣ → ℂˣ) {c1 c2 : ℂˣ} (h12 : c1 ≠ c2)
    {m1 m2 : ℕ} {M : Multiset ℂˣ}
    (hmap : M.map f = Multiset.replicate m1 c1 + Multiset.replicate m2 c2) :
    M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) ∧
      (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 ∧
      (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 := by
  have h1 : (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c1) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, filter_replicate_eq, filter_replicate_eq]
    simp [h12.symm]
  have h2 : (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c2) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, filter_replicate_eq, filter_replicate_eq]
    simp [h12]
  have hmem : ∀ x ∈ M, f x = c1 ∨ f x = c2 := by
    intro x hx
    have hfx : f x ∈ Multiset.replicate m1 c1 + Multiset.replicate m2 c2 := by
      rw [← hmap]; exact Multiset.mem_map_of_mem f hx
    rcases Multiset.mem_add.mp hfx with hA | hB
    · left; exact Multiset.eq_of_mem_replicate hA
    · right; exact Multiset.eq_of_mem_replicate hB
  have hdecomp : M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) := by
    ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases hx : x ∈ M
    · rcases hmem x hx with hc1 | hc2
      · simp [hc1, h12]
      · simp [hc2, h12.symm]
    · have hc0 : Multiset.count x M = 0 := Multiset.count_eq_zero.mpr hx
      split_ifs <;> simp [hc0]
  exact ⟨hdecomp, h1, h2⟩

private lemma multiset_split_three_fibers (f : ℂˣ → ℂˣ) {c1 c2 c3 : ℂˣ}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    {m1 m2 m3 : ℕ} {M : Multiset ℂˣ}
    (hmap : M.map f =
      Multiset.replicate m1 c1 + Multiset.replicate m2 c2 + Multiset.replicate m3 c3) :
    M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) +
        M.filter (fun x => f x = c3) ∧
      (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 ∧
      (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 ∧
      (M.filter (fun x => f x = c3)).map f = Multiset.replicate m3 c3 := by
  have hf1 : (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c1) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h12.symm, h13.symm]
  have hf2 : (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c2) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h12, h23.symm]
  have hf3 : (M.filter (fun x => f x = c3)).map f = Multiset.replicate m3 c3 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c3) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h13, h23]
  have hmem : ∀ x ∈ M, f x = c1 ∨ f x = c2 ∨ f x = c3 := by
    intro x hx
    have hfx : f x ∈
        Multiset.replicate m1 c1 + Multiset.replicate m2 c2 + Multiset.replicate m3 c3 := by
      rw [← hmap]; exact Multiset.mem_map_of_mem f hx
    rcases Multiset.mem_add.mp hfx with hAB | hC
    · rcases Multiset.mem_add.mp hAB with hA | hB
      · left; exact Multiset.eq_of_mem_replicate hA
      · right; left; exact Multiset.eq_of_mem_replicate hB
    · right; right; exact Multiset.eq_of_mem_replicate hC
  have hdecomp : M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) +
      M.filter (fun x => f x = c3) := by
    ext x
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases hx : x ∈ M
    · rcases hmem x hx with hc1 | hc2 | hc3
      · simp [hc1, h12, h13]
      · simp [hc2, h12.symm, h23]
      · simp [hc3, h13.symm, h23.symm]
    · have hc0 : Multiset.count x M = 0 := Multiset.count_eq_zero.mpr hx
      split_ifs <;> simp [hc0]
  exact ⟨hdecomp, hf1, hf2, hf3⟩

/-! ### Section 3: `SatakeParameter`-level dominance and spectrum rigidity -/

private lemma int_sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have hpos : (1 : ℕ) ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)
  have hsq : (1 : ℤ) ≤ (z.natAbs : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast hpos
    nlinarith
  simpa [Int.natAbs_sq] using hsq

private lemma powerTrace_replicate_unit (m : ℕ) (u : ℂˣ) (j : ℕ) :
    powerTrace ((Multiset.replicate m u).map Units.val) j = (m : ℂ) * (u : ℂ) ^ j := by
  simp [powerTrace]

private lemma powerTrace_add (M N : Multiset ℂ) (j : ℕ) :
    powerTrace (M + N) j = powerTrace M j + powerTrace N j := by
  simp [powerTrace]

private lemma neg_one_units_ne_one : (-1 : ℂˣ) ≠ (1 : ℂˣ) := by
  intro h
  have : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at this

private lemma neg_one_pow_eq_neg_one_iff_odd (k : ℕ) :
    (-1 : ℂˣ) ^ k = (1 : ℂˣ) ↔ k % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
    simp [pow_mul, h0]
  · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
    rw [pow_add, pow_mul]
    simp only [neg_one_sq, one_pow, pow_one, one_mul, h1]
    exact ⟨fun h => absurd h neg_one_units_ne_one, fun h => by omega⟩

private lemma neg_one_pow_eq_iff_mod2 (a b : ℕ) :
    (-1 : ℂˣ) ^ a = (-1 : ℂˣ) ^ b ↔ a % 2 = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have h1 := (neg_one_pow_eq_neg_one_iff_odd a).mpr ha
    have h2 := (neg_one_pow_eq_neg_one_iff_odd b).mpr hb
    simp [h1, h2, ha, hb]
  · obtain ⟨qa, rfl⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
    obtain ⟨qb, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, ha, hb]
    exact ⟨fun h => absurd h.symm neg_one_units_ne_one, fun h => by omega⟩
  · obtain ⟨qa, rfl⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
    obtain ⟨qb, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, ha, hb]
    exact ⟨fun h => absurd h neg_one_units_ne_one, fun h => by omega⟩
  · obtain ⟨qa, rfl⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
    obtain ⟨qb, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨b / 2, by omega⟩
    simp [pow_add, pow_mul, ha, hb]

/-- Induced `SatakeParameter` at an inert place of `K / F` in the dihedral quadratic family
(`d = 2, m = 2`, `G ≅ D_{2p}`): one fixed-point eigenvalue `u0`, `aPos` pairs `{u0, -u0}` of square
`u0²`, and `aNeg` pairs `{i u0, -i u0}` of square `-u0²`. -/
def dihedralQuadraticInertSatake (u0 : ℂˣ) (aPos aNeg : ℕ) :
    SatakeParameter ((2 * aPos + 1) + 2 * aNeg) :=
  (SatakeParameter.twist u0
    ⟨Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos (-1 : ℂˣ) +
      (Multiset.replicate aNeg unitI + Multiset.replicate aNeg (-unitI)), by
      simp; omega⟩)

/-- **Dihedral quadratic (`d = 2, m = 2`) `SatakeParameter` dominance and spectrum rigidity.**
For any unitary base scalar `u0` (`‖(u0 : ℂ)‖ = 1`), let
`A = dihedralQuadraticInertSatake u0 aPos aNeg`. Any `B : SatakeParameter _` satisfying
`B.pow 2 = A.pow 2` and `satakeDet B = satakeDet A` obeys
`‖satakePowerTrace A j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2` for every `j ≥ 1`, and equality at
`j = 1` (hence across all `j ≥ 1`) holds if and only if `B = A`. -/
theorem dihedralQuadratic_satake_dominance_and_rigidity
    (u0 : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (aPos aNeg : ℕ)
    (B : SatakeParameter ((2 * aPos + 1) + 2 * aNeg))
    (hpow : B.pow 2 = (dihedralQuadraticInertSatake u0 aPos aNeg).pow 2)
    (hdet : satakeDet B = satakeDet (dihedralQuadraticInertSatake u0 aPos aNeg)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (dihedralQuadraticInertSatake u0 aPos aNeg) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (dihedralQuadraticInertSatake u0 aPos aNeg) j‖ ^ 2) ↔
        B = dihedralQuadraticInertSatake u0 aPos aNeg) := by
  let A0 : SatakeParameter ((2 * aPos + 1) + 2 * aNeg) :=
    ⟨Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos (-1 : ℂˣ) +
      (Multiset.replicate aNeg unitI + Multiset.replicate aNeg (-unitI)), by simp; omega⟩
  have hA_eq : dihedralQuadraticInertSatake u0 aPos aNeg = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 2 = A0.pow 2 := by
    dsimp [B0]
    rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]
    simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hA0_sq : A0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * aPos + 1) (1 : ℂˣ) + Multiset.replicate (2 * aNeg) (-1 : ℂˣ) := by
    change (Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos (-1 : ℂˣ) +
      (Multiset.replicate aNeg unitI + Multiset.replicate aNeg (-unitI))).map
        (fun α : ℂˣ => α ^ 2) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow,
      neg_sq, unitI_sq, ← Multiset.replicate_add]
    rw [show aPos + 1 + aPos = 2 * aPos + 1 by omega, show aNeg + aNeg = 2 * aNeg by omega]
  have hB0_sq : B0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * aPos + 1) (1 : ℂˣ) + Multiset.replicate (2 * aNeg) (-1 : ℂˣ) := by
    exact (congrArg Subtype.val hpow0).trans hA0_sq
  obtain ⟨hsplit, hfib1, hfib2⟩ :=
    multiset_split_two_fibers (fun α : ℂˣ => α ^ 2) neg_one_units_ne_one.symm hB0_sq
  have hfib1' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = 1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * aPos + 1) ((1 : ℂˣ) ^ 2) := by
    simpa using hfib1
  have hfib2' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * aNeg) (unitI ^ 2) := by
    simpa [unitI_sq] using hfib2
  obtain ⟨kPos, hkPos, hM1⟩ := multiset_sq_eq_replicate (1 : ℂˣ) hfib1'
  obtain ⟨kNeg, hkNeg, hM2⟩ := multiset_sq_eq_replicate unitI hfib2'
  have hB0_val : B0.1 =
      (Multiset.replicate (2 * aPos + 1 - kPos) (1 : ℂˣ) + Multiset.replicate kPos (-1 : ℂˣ)) +
      (Multiset.replicate (2 * aNeg - kNeg) unitI + Multiset.replicate kNeg (-unitI)) :=
    hsplit.trans (congrArg₂ (· + ·) hM1 hM2)
  -- Evaluate determinants of B0 and A0 to extract `(kPos + kNeg) % 2 = (aPos + aNeg) % 2`.
  have hprod_calc : ∀ (kp kn : ℕ), kp ≤ 2 * aPos + 1 → kn ≤ 2 * aNeg →
      ((Multiset.replicate (2 * aPos + 1 - kp) (1 : ℂˣ) + Multiset.replicate kp (-1 : ℂˣ)) +
        (Multiset.replicate (2 * aNeg - kn) unitI + Multiset.replicate kn (-unitI))).prod =
        (-1 : ℂˣ) ^ (kp + kn) * unitI ^ (2 * aNeg) := by
    intro kp kn _ hkn
    simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul]
    have hnegI : (-unitI) ^ kn = (-1 : ℂˣ) ^ kn * unitI ^ kn := by
      rw [show (-unitI : ℂˣ) = (-1 : ℂˣ) * unitI by simp, mul_pow]
    rw [hnegI]
    calc (-1 : ℂˣ) ^ kp * (unitI ^ (2 * aNeg - kn) * ((-1 : ℂˣ) ^ kn * unitI ^ kn))
        = ((-1 : ℂˣ) ^ kp * (-1 : ℂˣ) ^ kn) * (unitI ^ (2 * aNeg - kn) * unitI ^ kn) := by ac_rfl
      _ = (-1 : ℂˣ) ^ (kp + kn) * unitI ^ (2 * aNeg) := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hkn]
  have hdetB0 : satakeDet B0 = (-1 : ℂˣ) ^ (kPos + kNeg) * unitI ^ (2 * aNeg) := by
    unfold satakeDet SatakeParameter.eigenvalues
    rw [hB0_val]
    exact hprod_calc kPos kNeg hkPos hkNeg
  have hdetA0 : satakeDet A0 = (-1 : ℂˣ) ^ (aPos + aNeg) * unitI ^ (2 * aNeg) := by
    unfold satakeDet SatakeParameter.eigenvalues
    dsimp [A0]
    have hA_rep : 2 * aPos + 1 - aPos = aPos + 1 ∧ 2 * aNeg - aNeg = aNeg := by omega
    have := hprod_calc aPos aNeg (by omega) (by omega)
    rw [hA_rep.1, hA_rep.2] at this
    exact this
  have hpar : (kPos + kNeg) % 2 = (aPos + aNeg) % 2 := by
    have heq_pow : (-1 : ℂˣ) ^ (kPos + kNeg) = (-1 : ℂˣ) ^ (aPos + aNeg) := by
      apply mul_right_cancel (b := unitI ^ (2 * aNeg))
      rw [← hdetB0, ← hdetA0, hdet0]
    exact (neg_one_pow_eq_iff_mod2 _ _).mp heq_pow
  -- Odd-power trace formula for any `(kp, kn)`
  have htrace_odd : ∀ (kp kn j : ℕ), kp ≤ 2 * aPos + 1 → kn ≤ 2 * aNeg → j % 2 = 1 →
      ‖powerTrace ((((Multiset.replicate (2 * aPos + 1 - kp) (1 : ℂˣ) +
          Multiset.replicate kp (-1 : ℂˣ)) +
        (Multiset.replicate (2 * aNeg - kn) unitI +
          Multiset.replicate kn (-unitI)))).map Units.val) j‖ ^ 2 =
        (((2 * (aPos : ℤ) + 1 - 2 * (kp : ℤ)) ^ 2 +
          (2 * (aNeg : ℤ) - 2 * (kn : ℤ)) ^ 2 : ℤ) : ℝ) := by
    intro kp kn j hkp hkn hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, coe_unitI]
    have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hI_neg : (-Complex.I) ^ (2 * m + 1) = -(Complex.I ^ (2 * m + 1)) := by
      rw [show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by ring, mul_pow, h1, neg_one_mul]
    have hI_pow : Complex.I ^ (2 * m + 1) = ((-1 : ℝ) ^ m : ℝ) * Complex.I := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one]
      push_cast; ring
    rw [one_pow, h1, hI_neg, hI_pow]
    set S0 : ℝ := (2 * (aPos : ℝ) + 1) - 2 * (kp : ℝ)
    set S1 : ℝ := ((-1 : ℝ) ^ m) * (2 * (aNeg : ℝ) - 2 * (kn : ℝ))
    have hcast_p : ((2 * aPos + 1 - kp : ℕ) : ℂ) * 1 + (kp : ℂ) * (-1) = (S0 : ℂ) := by
      rw [Nat.cast_sub hkp]; push_cast [S0]; ring
    have hcast_n : ((2 * aNeg - kn : ℕ) : ℂ) * (((-1 : ℝ) ^ m : ℝ) * Complex.I) +
        (kn : ℂ) * -(((-1 : ℝ) ^ m : ℝ) * Complex.I) = (S1 : ℂ) * Complex.I := by
      rw [Nat.cast_sub hkn]; push_cast [S1]; ring
    rw [hcast_p, hcast_n, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hS1_sq : S1 ^ 2 = (2 * (aNeg : ℝ) - 2 * (kn : ℝ)) ^ 2 := by
      dsimp [S1]
      rw [mul_pow, ← pow_mul, show m * 2 = 2 * m by ring, pow_mul]
      norm_num
    rw [hS1_sq]
    dsimp [S0]
    push_cast
    ring
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j,
      ‖satakePowerTrace (dihedralQuadraticInertSatake u0 aPos aNeg) j‖ =
        ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have hA0_odd : ∀ j, j % 2 = 1 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    have hrep : 2 * aPos + 1 - aPos = aPos + 1 ∧ 2 * aNeg - aNeg = aNeg := by omega
    have h := htrace_odd aPos aNeg j (by omega) (by omega) hj
    rw [hrep.1, hrep.2] at h
    change ‖powerTrace ((Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos (-1 : ℂˣ) +
      (Multiset.replicate aNeg unitI + Multiset.replicate aNeg (-unitI))).map Units.val) j‖ ^ 2 = 1
    rw [h]; push_cast; ring
  have hB0_odd : ∀ j, j % 2 = 1 →
      ‖satakePowerTrace B0 j‖ ^ 2 =
        (((2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) ^ 2 +
          (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 : ℤ) : ℝ) := by
    intro j hj
    change ‖powerTrace (B0.1.map Units.val) j‖ ^ 2 = _
    rw [hB0_val]
    exact htrace_odd kPos kNeg j hkPos hkNeg hj
  have hge_int : (1 : ℤ) ≤
      (2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) ^ 2 + (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 := by
    have h0 := int_sq_ge_one_of_ne_zero (z := 2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) (by omega)
    have h1 : (0 : ℤ) ≤ (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 := sq_nonneg _
    linarith
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hdvd : 2 ∣ j := Nat.dvd_of_mod_eq_zero hj0
      rw [satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 hdvd]
    · rw [hA0_odd j hj1, hB0_odd j hj1]
      exact_mod_cast hge_int
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      rw [hnorm_B, hnorm_A, hA0_odd 1 rfl, hB0_odd 1 rfl] at h1
      have hint : (2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) ^ 2 +
          (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 = 1 := by
        exact Int.cast_injective (α := ℝ) (by simpa using h1)
      have hS0_ge : (1 : ℤ) ≤ (2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) ^ 2 :=
        int_sq_ge_one_of_ne_zero (by omega)
      have hS1_ge : (0 : ℤ) ≤ (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 := sq_nonneg _
      have hS1_sq0 : (2 * (aNeg : ℤ) - 2 * (kNeg : ℤ)) ^ 2 = 0 := by linarith
      have hS1_z : 2 * (aNeg : ℤ) - 2 * (kNeg : ℤ) = 0 := sq_eq_zero_iff.mp hS1_sq0
      have hkNeg_eq : kNeg = aNeg := by omega
      have hS0_1 : (2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) ^ 2 = 1 := by linarith
      have hS0_pm : 2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ) = 1 ∨
          2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ) = -1 := by
        have : ((2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) - 1) *
            ((2 * (aPos : ℤ) + 1 - 2 * (kPos : ℤ)) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      have hkPos_eq : kPos = aPos := by rcases hS0_pm with h | h <;> omega
      have hB0_eq_A0 : B0 = A0 := by
        apply Subtype.ext
        change B0.1 = _
        rw [hB0_val, hkPos_eq, hkNeg_eq,
          show 2 * aPos + 1 - aPos = aPos + 1 by omega,
          show 2 * aNeg - aNeg = aNeg by omega]
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma unitOmega_ne_one : unitOmega ≠ (1 : ℂˣ) := by
  intro h
  have him : omegaComplex.im = (1 : ℂ).im := congrArg Complex.im (congrArg Units.val h)
  rw [omegaComplex_re_im.2, Complex.one_im] at him
  exact sqrt_three_ne_zero (by linarith)

private lemma unitOmega_sq_ne_one : unitOmega ^ 2 ≠ (1 : ℂˣ) := by
  intro h
  have hv : omegaComplex ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  have him : (omegaComplex ^ 2).im = (1 : ℂ).im := congrArg Complex.im hv
  rw [omegaComplex_sq_re_im.2, Complex.one_im] at him
  exact sqrt_three_ne_zero (by linarith)

private lemma unitOmega_ne_unitOmega_sq : unitOmega ≠ unitOmega ^ 2 := by
  intro h
  have hv : omegaComplex = omegaComplex ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  have him : omegaComplex.im = (omegaComplex ^ 2).im := congrArg Complex.im hv
  rw [omegaComplex_re_im.2, omegaComplex_sq_re_im.2] at him
  exact sqrt_three_ne_zero (by linarith)

private lemma unitOmega_pow_mod3 (j : ℕ) :
    (j % 3 = 0 → omegaComplex ^ j = 1 ∧ (omegaComplex ^ 2) ^ j = 1) ∧
    (j % 3 = 1 → omegaComplex ^ j = omegaComplex ∧ (omegaComplex ^ 2) ^ j = omegaComplex ^ 2) ∧
    (j % 3 = 2 → omegaComplex ^ j = omegaComplex ^ 2 ∧ (omegaComplex ^ 2) ^ j = omegaComplex) := by
  have hdiv : j = 3 * (j / 3) + j % 3 := (Nat.div_add_mod j 3).symm
  have h1 : omegaComplex ^ (3 * (j / 3)) = 1 := by
    rw [pow_mul, omegaComplex_cube, one_pow]
  have h2 : (omegaComplex ^ 2) ^ (3 * (j / 3)) = 1 := by
    rw [← pow_mul, show 2 * (3 * (j / 3)) = 3 * (2 * (j / 3)) by ring, pow_mul,
      omegaComplex_cube, one_pow]
  have hw4 : omegaComplex ^ 4 = omegaComplex := by
    calc omegaComplex ^ 4 = omegaComplex ^ 3 * omegaComplex := by ring
      _ = omegaComplex := by rw [omegaComplex_cube, one_mul]
  refine ⟨fun h0 => ?_, fun h1' => ?_, fun h2' => ?_⟩
  · refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdiv, h0, add_zero]
      exact h1
    · conv_lhs => rw [hdiv, h0, add_zero]
      exact h2
  · refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdiv, h1']
      rw [pow_add, h1, one_mul, pow_one]
    · conv_lhs => rw [hdiv, h1']
      rw [pow_add, h2, one_mul, pow_one]
  · refine ⟨?_, ?_⟩
    · conv_lhs => rw [hdiv, h2']
      rw [pow_add, h1, one_mul]
    · conv_lhs => rw [hdiv, h2']
      rw [pow_add, h2, one_mul, ← pow_mul, hw4]

private lemma unitOmega_pow_eq_one_iff (r : ℕ) :
    unitOmega ^ r = (1 : ℂˣ) ↔ r % 3 = 0 := by
  have hdiv : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  have h3 : unitOmega ^ (3 * (r / 3)) = 1 := by
    rw [pow_mul, unitOmega_cube, one_pow]
  have hrem : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · refine ⟨fun _ => h0, fun _ => ?_⟩
    rw [hdiv, h0, add_zero, h3]
  · refine ⟨fun h => ?_, fun h => by omega⟩
    rw [hdiv, h1, pow_add, h3, one_mul, pow_one] at h
    exact absurd h unitOmega_ne_one
  · refine ⟨fun h => ?_, fun h => by omega⟩
    rw [hdiv, h2, pow_add, h3, one_mul] at h
    exact absurd h unitOmega_sq_ne_one

/-- Induced `SatakeParameter` at an inert place of `K / F` in the dihedral cubic family
(`d = 2, m = 3`, `G ≅ D_{2p}`): one fixed-point eigenvalue `u0`, `n0` pairs `{u0, -u0}` of square
`u0²`, `n1` pairs `{ω² u0, -ω² u0}` of square `ω u0²`, and `n2` pairs `{ω u0, -ω u0}` of square
`ω² u0²`. -/
def dihedralCubicInertSatake (u0 : ℂˣ) (n0 n1 n2 : ℕ) :
    SatakeParameter ((2 * n0 + 1) + 2 * n1 + 2 * n2) :=
  SatakeParameter.twist u0
    ⟨(Multiset.replicate (n0 + 1) (1 : ℂˣ) + Multiset.replicate n0 (-1 : ℂˣ)) +
      (Multiset.replicate n1 (unitOmega ^ 2) + Multiset.replicate n1 (-(unitOmega ^ 2))) +
      (Multiset.replicate n2 unitOmega + Multiset.replicate n2 (-unitOmega)), by
      simp; omega⟩

/-- **Dihedral cubic (`d = 2, m = 3`) `SatakeParameter` dominance and spectrum rigidity.**
For any unitary base scalar `u0` (`‖(u0 : ℂ)‖ = 1`), let
`A = dihedralCubicInertSatake u0 n0 n1 n2`. Any `B : SatakeParameter _` satisfying
`B.pow 2 = A.pow 2` and `satakeDet B = satakeDet A` obeys
`‖satakePowerTrace A j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2` for every `j ≥ 1`, and equality across
`j ≥ 1` (specifically at `j = 1` and `j = 3`) holds if and only if `B = A`. -/
theorem dihedralCubic_satake_dominance_and_rigidity
    (u0 : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (n0 n1 n2 : ℕ)
    (B : SatakeParameter ((2 * n0 + 1) + 2 * n1 + 2 * n2))
    (hpow : B.pow 2 = (dihedralCubicInertSatake u0 n0 n1 n2).pow 2)
    (hdet : satakeDet B = satakeDet (dihedralCubicInertSatake u0 n0 n1 n2)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (dihedralCubicInertSatake u0 n0 n1 n2) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (dihedralCubicInertSatake u0 n0 n1 n2) j‖ ^ 2) ↔
        B = dihedralCubicInertSatake u0 n0 n1 n2) := by
  let A0 : SatakeParameter ((2 * n0 + 1) + 2 * n1 + 2 * n2) :=
    ⟨(Multiset.replicate (n0 + 1) (1 : ℂˣ) + Multiset.replicate n0 (-1 : ℂˣ)) +
      (Multiset.replicate n1 (unitOmega ^ 2) + Multiset.replicate n1 (-(unitOmega ^ 2))) +
      (Multiset.replicate n2 unitOmega + Multiset.replicate n2 (-unitOmega)), by simp; omega⟩
  have hA_eq : dihedralCubicInertSatake u0 n0 n1 n2 = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 2 = A0.pow 2 := by
    dsimp [B0]; rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]; simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hw4_u : (unitOmega ^ 2) ^ 2 = unitOmega := by
    calc (unitOmega ^ 2) ^ 2 = unitOmega ^ 3 * unitOmega := by group
      _ = unitOmega := by rw [unitOmega_cube, one_mul]
  have hA0_sq : A0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * n0 + 1) (1 : ℂˣ) + Multiset.replicate (2 * n1) unitOmega +
        Multiset.replicate (2 * n2) (unitOmega ^ 2) := by
    change (((Multiset.replicate (n0 + 1) (1 : ℂˣ) + Multiset.replicate n0 (-1 : ℂˣ)) +
      (Multiset.replicate n1 (unitOmega ^ 2) + Multiset.replicate n1 (-(unitOmega ^ 2))) +
      (Multiset.replicate n2 unitOmega + Multiset.replicate n2 (-unitOmega)))).map
        (fun α : ℂˣ => α ^ 2) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow, neg_sq, hw4_u,
      ← Multiset.replicate_add]
    rw [show n0 + 1 + n0 = 2 * n0 + 1 by omega, show n1 + n1 = 2 * n1 by omega,
      show n2 + n2 = 2 * n2 by omega]
  have hB0_sq : B0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * n0 + 1) (1 : ℂˣ) + Multiset.replicate (2 * n1) unitOmega +
        Multiset.replicate (2 * n2) (unitOmega ^ 2) :=
    (congrArg Subtype.val hpow0).trans hA0_sq
  obtain ⟨hsplit, hf0, hf1, hf2⟩ :=
    multiset_split_three_fibers (fun α : ℂˣ => α ^ 2)
      unitOmega_ne_one.symm unitOmega_sq_ne_one.symm unitOmega_ne_unitOmega_sq hB0_sq
  have hf0' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = 1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * n0 + 1) ((1 : ℂˣ) ^ 2) := by simpa using hf0
  have hf1' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = unitOmega)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * n1) ((unitOmega ^ 2) ^ 2) := by simpa [hw4_u] using hf1
  have hf2' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = unitOmega ^ 2)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate (2 * n2) (unitOmega ^ 2) := hf2
  obtain ⟨k0, hk0, hM0⟩ := multiset_sq_eq_replicate (1 : ℂˣ) hf0'
  obtain ⟨k1, hk1, hM1⟩ := multiset_sq_eq_replicate (unitOmega ^ 2) hf1'
  obtain ⟨k2, hk2, hM2⟩ := multiset_sq_eq_replicate unitOmega hf2'
  have hB0_val : B0.1 =
      (Multiset.replicate (2 * n0 + 1 - k0) (1 : ℂˣ) + Multiset.replicate k0 (-1 : ℂˣ)) +
      (Multiset.replicate (2 * n1 - k1) (unitOmega ^ 2) + Multiset.replicate k1 (-(unitOmega ^ 2))) +
      (Multiset.replicate (2 * n2 - k2) unitOmega + Multiset.replicate k2 (-unitOmega)) := by
    rw [hsplit, hM0, hM1, hM2]
  have hprod_calc : ∀ (a0 a1 a2 : ℕ), a0 ≤ 2 * n0 + 1 → a1 ≤ 2 * n1 → a2 ≤ 2 * n2 →
      (((Multiset.replicate (2 * n0 + 1 - a0) (1 : ℂˣ) + Multiset.replicate a0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 * n1 - a1) (unitOmega ^ 2) +
          Multiset.replicate a1 (-(unitOmega ^ 2))) +
        (Multiset.replicate (2 * n2 - a2) unitOmega + Multiset.replicate a2 (-unitOmega)))).prod =
        (-1 : ℂˣ) ^ (a0 + a1 + a2) * ((unitOmega ^ 2) ^ (2 * n1) * unitOmega ^ (2 * n2)) := by
    intro a0 a1 a2 _ ha1 ha2
    simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul]
    have hn1 : (-(unitOmega ^ 2)) ^ a1 = (-1 : ℂˣ) ^ a1 * (unitOmega ^ 2) ^ a1 := by
      rw [show (-(unitOmega ^ 2) : ℂˣ) = (-1 : ℂˣ) * (unitOmega ^ 2) by simp, mul_pow]
    have hn2 : (-unitOmega) ^ a2 = (-1 : ℂˣ) ^ a2 * unitOmega ^ a2 := by
      rw [show (-unitOmega : ℂˣ) = (-1 : ℂˣ) * unitOmega by simp, mul_pow]
    rw [hn1, hn2]
    calc (-1 : ℂˣ) ^ a0 * ((unitOmega ^ 2) ^ (2 * n1 - a1) * ((-1 : ℂˣ) ^ a1 * (unitOmega ^ 2) ^ a1)) *
          (unitOmega ^ (2 * n2 - a2) * ((-1 : ℂˣ) ^ a2 * unitOmega ^ a2))
        = ((-1 : ℂˣ) ^ a0 * (-1 : ℂˣ) ^ a1 * (-1 : ℂˣ) ^ a2) *
            (((unitOmega ^ 2) ^ (2 * n1 - a1) * (unitOmega ^ 2) ^ a1) *
              (unitOmega ^ (2 * n2 - a2) * unitOmega ^ a2)) := by ac_rfl
      _ = (-1 : ℂˣ) ^ (a0 + a1 + a2) * ((unitOmega ^ 2) ^ (2 * n1) * unitOmega ^ (2 * n2)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
            Nat.sub_add_cancel ha1, Nat.sub_add_cancel ha2]
  have hdetB0 : satakeDet B0 =
      (-1 : ℂˣ) ^ (k0 + k1 + k2) * ((unitOmega ^ 2) ^ (2 * n1) * unitOmega ^ (2 * n2)) := by
    unfold satakeDet SatakeParameter.eigenvalues; rw [hB0_val]
    exact hprod_calc k0 k1 k2 hk0 hk1 hk2
  have hdetA0 : satakeDet A0 =
      (-1 : ℂˣ) ^ (n0 + n1 + n2) * ((unitOmega ^ 2) ^ (2 * n1) * unitOmega ^ (2 * n2)) := by
    unfold satakeDet SatakeParameter.eigenvalues
    have h := hprod_calc n0 n1 n2 (by omega) (by omega) (by omega)
    rw [show 2 * n0 + 1 - n0 = n0 + 1 by omega, show 2 * n1 - n1 = n1 by omega,
      show 2 * n2 - n2 = n2 by omega] at h
    exact h
  have hpar : (k0 + k1 + k2) % 2 = (n0 + n1 + n2) % 2 := by
    have heq : (-1 : ℂˣ) ^ (k0 + k1 + k2) = (-1 : ℂˣ) ^ (n0 + n1 + n2) := by
      apply mul_right_cancel (b := (unitOmega ^ 2) ^ (2 * n1) * unitOmega ^ (2 * n2))
      rw [← hdetB0, ← hdetA0, hdet0]
    exact (neg_one_pow_eq_iff_mod2 _ _).mp heq
  have htrace_odd : ∀ (a0 a1 a2 j : ℕ), a0 ≤ 2 * n0 + 1 → a1 ≤ 2 * n1 → a2 ≤ 2 * n2 →
      j % 2 = 1 →
      let S0 : ℤ := 2 * (n0 : ℤ) + 1 - 2 * (a0 : ℤ)
      let S1 : ℤ := 2 * (n1 : ℤ) - 2 * (a1 : ℤ)
      let S2 : ℤ := 2 * (n2 : ℤ) - 2 * (a2 : ℤ)
      powerTrace (((((Multiset.replicate (2 * n0 + 1 - a0) (1 : ℂˣ) +
          Multiset.replicate a0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 * n1 - a1) (unitOmega ^ 2) +
          Multiset.replicate a1 (-(unitOmega ^ 2))) +
        (Multiset.replicate (2 * n2 - a2) unitOmega +
          Multiset.replicate a2 (-unitOmega)))).map Units.val)) j =
        (S0 : ℂ) + (S1 : ℂ) * (omegaComplex ^ 2) ^ j + (S2 : ℂ) * omegaComplex ^ j := by
    intro a0 a1 a2 j ha0 ha1 ha2 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    dsimp only
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, Units.val_pow_eq_pow_val, coe_unitOmega]
    have hneg1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hneg_pow : ∀ z : ℂ, (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      intro z; rw [show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow, hneg1, neg_one_mul]
    rw [one_pow, hneg1, hneg_pow, hneg_pow,
      Nat.cast_sub ha0, Nat.cast_sub ha1, Nat.cast_sub ha2]
    push_cast
    ring
  set S0 : ℤ := 2 * (n0 : ℤ) + 1 - 2 * (k0 : ℤ)
  set S1 : ℤ := 2 * (n1 : ℤ) - 2 * (k1 : ℤ)
  set S2 : ℤ := 2 * (n2 : ℤ) - 2 * (k2 : ℤ)
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j,
      ‖satakePowerTrace (dihedralCubicInertSatake u0 n0 n1 n2) j‖ =
        ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have hA0_odd : ∀ j, j % 2 = 1 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    have h := htrace_odd n0 n1 n2 j (by omega) (by omega) (by omega) hj
    rw [show 2 * n0 + 1 - n0 = n0 + 1 by omega, show 2 * n1 - n1 = n1 by omega,
      show 2 * n2 - n2 = n2 by omega] at h
    change ‖powerTrace (((Multiset.replicate (n0 + 1) (1 : ℂˣ) + Multiset.replicate n0 (-1 : ℂˣ)) +
      (Multiset.replicate n1 (unitOmega ^ 2) + Multiset.replicate n1 (-(unitOmega ^ 2))) +
      (Multiset.replicate n2 unitOmega + Multiset.replicate n2 (-unitOmega))).map Units.val) j‖ ^ 2 = 1
    rw [h]
    have hS : (2 * (n0 : ℤ) + 1 - 2 * (n0 : ℤ) : ℤ) = 1 ∧
        (2 * (n1 : ℤ) - 2 * (n1 : ℤ) : ℤ) = 0 ∧
        (2 * (n2 : ℤ) - 2 * (n2 : ℤ) : ℤ) = 0 := by omega
    rw [hS.1, hS.2.1, hS.2.2]
    simp
  have hB0_odd_mod3 : ∀ j, j % 2 = 1 →
      (j % 3 = 0 → ‖satakePowerTrace B0 j‖ ^ 2 = (((S0 + S1 + S2) ^ 2 : ℤ) : ℝ)) ∧
      (j % 3 = 1 → ‖satakePowerTrace B0 j‖ ^ 2 =
        (((S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 : ℤ) : ℝ) / 2) ∧
      (j % 3 = 2 → ‖satakePowerTrace B0 j‖ ^ 2 =
        (((S0 - S1) ^ 2 + (S1 - S2) ^ 2 + (S2 - S0) ^ 2 : ℤ) : ℝ) / 2) := by
    intro j hj
    have htr : satakePowerTrace B0 j =
        (S0 : ℂ) + (S1 : ℂ) * (omegaComplex ^ 2) ^ j + (S2 : ℂ) * omegaComplex ^ j := by
      change powerTrace (B0.1.map Units.val) j = _
      rw [hB0_val]
      exact htrace_odd k0 k1 k2 j hk0 hk1 hk2 hj
    obtain ⟨hm0, hm1, hm2⟩ := unitOmega_pow_mod3 j
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · rw [← Complex.normSq_eq_norm_sq, htr, (hm0 h0).1, (hm0 h0).2, mul_one, mul_one]
      have : ((S0 : ℂ) + (S1 : ℂ) + (S2 : ℂ)) = (((S0 + S1 + S2 : ℤ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.normSq_ofReal]
      push_cast; ring
    · rw [← Complex.normSq_eq_norm_sq, htr, (hm1 h1).1, (hm1 h1).2, normSq_eisenstein_int_conj]
    · rw [← Complex.normSq_eq_norm_sq, htr, (hm2 h2).1, (hm2 h2).2, normSq_eisenstein_int]
  have hge_eis1 : (2 : ℤ) ≤ (S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 := by
    have h02 := int_sq_ge_one_of_ne_zero (z := S0 - S2) (by omega)
    have h10 := int_sq_ge_one_of_ne_zero (z := S1 - S0) (by omega)
    have h21 : (0 : ℤ) ≤ (S2 - S1) ^ 2 := sq_nonneg _
    linarith
  have hge_eis2 : (2 : ℤ) ≤ (S0 - S1) ^ 2 + (S1 - S2) ^ 2 + (S2 - S0) ^ 2 := by
    linarith
  have hge_sum : (1 : ℤ) ≤ (S0 + S1 + S2) ^ 2 :=
    int_sq_ge_one_of_ne_zero (by omega)
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 (Nat.dvd_of_mod_eq_zero hj0))).symm.le
    · rw [hA0_odd j hj1]
      obtain ⟨hb0, hb1, hb2⟩ := hB0_odd_mod3 j hj1
      have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · rw [hb0 hr0]; exact_mod_cast hge_sum
      · rw [hb1 hr1]
        have : (2 : ℝ) ≤ (((S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast hge_eis1
        linarith
      · rw [hb2 hr2]
        have : (2 : ℝ) ≤ (((S0 - S1) ^ 2 + (S1 - S2) ^ 2 + (S2 - S0) ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast hge_eis2
        linarith
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      have h3 := hall 3 (by omega)
      rw [hnorm_B, hnorm_A, hA0_odd 1 rfl, (hB0_odd_mod3 1 rfl).2.1 rfl] at h1
      rw [hnorm_B, hnorm_A, hA0_odd 3 rfl, (hB0_odd_mod3 3 rfl).1 rfl] at h3
      have heis_eq : (S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 = 2 := by
        have hr : (((S0 - S2) ^ 2 + (S2 - S1) ^ 2 + (S1 - S0) ^ 2 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by
          push_cast at h1 ⊢; linarith
        exact Int.cast_injective hr
      have htr3_eq : (S0 + S1 + S2) ^ 2 = 1 :=
        Int.cast_injective (α := ℝ) (by simpa using h3)
      have h02 := int_sq_ge_one_of_ne_zero (z := S0 - S2) (by omega)
      have h10 := int_sq_ge_one_of_ne_zero (z := S1 - S0) (by omega)
      have h21_ge : (0 : ℤ) ≤ (S2 - S1) ^ 2 := sq_nonneg _
      have h21_z : (S2 - S1) ^ 2 = 0 := by linarith
      have hS2_eq : S2 = S1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h21_z)
      have h10_1 : (S1 - S0) ^ 2 = 1 := by linarith
      have h10_c : S1 - S0 = 1 ∨ S1 - S0 = -1 := by
        have : ((S1 - S0) - 1) * ((S1 - S0) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      have htr3_c : S0 + S1 + S2 = 1 ∨ S0 + S1 + S2 = -1 := by
        have : ((S0 + S1 + S2) - 1) * ((S0 + S1 + S2) + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      have hS_vals : S1 = 0 ∧ S2 = 0 ∧ (S0 = 1 ∨ S0 = -1) := by
        rcases h10_c with hc1 | hc1 <;> rcases htr3_c with hc3 | hc3 <;> omega
      rcases hS_vals with ⟨hS1_0, hS2_0, hS0_pm⟩
      have hk1_eq : k1 = n1 := by omega
      have hk2_eq : k2 = n2 := by omega
      have hk0_eq : k0 = n0 := by rcases hS0_pm with h | h <;> omega
      have hB0_eq_A0 : B0 = A0 := by
        apply Subtype.ext
        change B0.1 = _
        rw [hB0_val, hk0_eq, hk1_eq, hk2_eq,
          show 2 * n0 + 1 - n0 = n0 + 1 by omega,
          show 2 * n1 - n1 = n1 by omega,
          show 2 * n2 - n2 = n2 by omega]
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

private lemma eisenstein_mod3_one_bound (x0 x1 x2 q : ℤ) (hsum : x0 + x1 + x2 = 3 * q + 1) :
    (2 : ℤ) ≤ (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2 ∧
      ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2 = 2 ↔
        (x0 = q + 1 ∧ x1 = q ∧ x2 = q) ∨
        (x0 = q ∧ x1 = q + 1 ∧ x2 = q) ∨
        (x0 = q ∧ x1 = q ∧ x2 = q + 1)) := by
  set y0 : ℤ := 3 * x0 - (3 * q + 1)
  set y1 : ℤ := 3 * x1 - (3 * q + 1)
  set y2 : ℤ := 3 * x2 - (3 * q + 1)
  have hident : 3 * ((x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2) =
      y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
    dsimp only [y0, y1, y2]
    have hx2 : x2 = 3 * q + 1 - x0 - x1 := by linarith
    rw [hx2]; ring
  have hy_sum : y0 + y1 + y2 = 0 := by dsimp only [y0, y1, y2]; linarith
  have hy0_ge1 : (1 : ℤ) ≤ y0 ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have hy1_ge1 : (1 : ℤ) ≤ y1 ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have hy2_ge1 : (1 : ℤ) ≤ y2 ^ 2 := int_sq_ge_one_of_ne_zero (by omega)
  have hnot_all_neg1 : ¬ (y0 = -1 ∧ y1 = -1 ∧ y2 = -1) := by omega
  have hy_ge4 : ∀ x : ℤ, 3 * x - (3 * q + 1) ≠ -1 → (4 : ℤ) ≤ (3 * x - (3 * q + 1)) ^ 2 := by
    intro x hne
    have hgt1 : (2 : ℕ) ≤ (3 * x - (3 * q + 1)).natAbs := by omega
    have hsq : (4 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) := by exact_mod_cast hgt1
      nlinarith
    simpa [Int.natAbs_sq] using hsq
  have hsum_ge6 : (6 : ℤ) ≤ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
    by_cases h0 : y0 = -1
    · by_cases h1 : y1 = -1
      · have h2 : y2 ≠ -1 := fun h2 => hnot_all_neg1 ⟨h0, h1, h2⟩
        have := hy_ge4 x2 h2; linarith
      · have := hy_ge4 x1 h1; linarith
    · have := hy_ge4 x0 h0; linarith
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq2
    have hsum6 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 6 := by linarith
    have hsmall : ∀ x : ℤ, (3 * x - (3 * q + 1)) ^ 2 ≤ 4 →
        3 * x - (3 * q + 1) = -1 ∨ 3 * x - (3 * q + 1) = 2 := by
      intro x hle
      have hlt3 : (3 * x - (3 * q + 1)).natAbs ≤ 2 := by
        by_contra hgt
        have h3 : (3 : ℕ) ≤ (3 * x - (3 * q + 1)).natAbs := by omega
        have : (9 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) ^ 2 := by
          have : (3 : ℤ) ≤ ((3 * x - (3 * q + 1)).natAbs : ℤ) := by exact_mod_cast h3
          nlinarith
        rw [Int.natAbs_sq] at this; linarith
      omega
    have hy0_c := hsmall x0 (by linarith)
    have hy1_c := hsmall x1 (by linarith)
    have hy2_c := hsmall x2 (by linarith)
    rcases hy0_c with h0 | h0 <;> rcases hy1_c with h1 | h1 <;> rcases hy2_c with h2 | h2 <;>
      dsimp only [y0, y1, y2] at h0 h1 h2 hy_sum <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> ring

/-- Induced `SatakeParameter` at an inert place of `K / F` in the metacyclic cubic-complement
family (`d = 3, m = 2`, `G ≅ C_p ⋊ C_3`): one fixed-point eigenvalue `u0`, `aPos` triples
`{u0, ω u0, ω² u0}` of cube `u0³`, and `aNeg` triples `{-u0, -ω u0, -ω² u0}` of cube `-u0³`. -/
def metacyclicCubicQuadraticInertSatake (u0 : ℂˣ) (aPos aNeg : ℕ) :
    SatakeParameter ((3 * aPos + 1) + 3 * aNeg) :=
  SatakeParameter.twist u0
    ⟨(Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos unitOmega +
        Multiset.replicate aPos (unitOmega ^ 2)) +
      (Multiset.replicate aNeg (-1 : ℂˣ) + Multiset.replicate aNeg (unitOmega * (-1 : ℂˣ)) +
        Multiset.replicate aNeg (unitOmega ^ 2 * (-1 : ℂˣ))), by
      simp; omega⟩

/-- **Metacyclic cubic-complement (`d = 3, m = 2`) `SatakeParameter` dominance and rigidity.**
For any unitary base scalar `u0` (`‖(u0 : ℂ)‖ = 1`), let
`A = metacyclicCubicQuadraticInertSatake u0 aPos aNeg`. Any `B : SatakeParameter _` satisfying
`B.pow 3 = A.pow 3` and `satakeDet B = satakeDet A` obeys
`‖satakePowerTrace A j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2` for every `j ≥ 1`, and equality across
`j ≥ 1` (specifically at `j = 1` and `j = 2`) holds if and only if `B = A`. -/
theorem metacyclicCubicQuadratic_satake_dominance_and_rigidity
    (u0 : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (aPos aNeg : ℕ)
    (B : SatakeParameter ((3 * aPos + 1) + 3 * aNeg))
    (hpow : B.pow 3 = (metacyclicCubicQuadraticInertSatake u0 aPos aNeg).pow 3)
    (hdet : satakeDet B = satakeDet (metacyclicCubicQuadraticInertSatake u0 aPos aNeg)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (metacyclicCubicQuadraticInertSatake u0 aPos aNeg) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (metacyclicCubicQuadraticInertSatake u0 aPos aNeg) j‖ ^ 2) ↔
        B = metacyclicCubicQuadraticInertSatake u0 aPos aNeg) := by
  let A0 : SatakeParameter ((3 * aPos + 1) + 3 * aNeg) :=
    ⟨(Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos unitOmega +
        Multiset.replicate aPos (unitOmega ^ 2)) +
      (Multiset.replicate aNeg (-1 : ℂˣ) + Multiset.replicate aNeg (unitOmega * (-1 : ℂˣ)) +
        Multiset.replicate aNeg (unitOmega ^ 2 * (-1 : ℂˣ))), by simp; omega⟩
  have hA_eq : metacyclicCubicQuadraticInertSatake u0 aPos aNeg = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 3 = A0.pow 3 := by
    dsimp [B0]; rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]; simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hw6_u : (unitOmega ^ 2) ^ 3 = (1 : ℂˣ) := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by ring, pow_mul, unitOmega_cube, one_pow]
  have hneg1_cb : (-1 : ℂˣ) ^ 3 = (-1 : ℂˣ) := by
    apply Units.ext; norm_num
  have hA0_cb : A0.1.map (fun α : ℂˣ => α ^ 3) =
      Multiset.replicate (3 * aPos + 1) (1 : ℂˣ) + Multiset.replicate (3 * aNeg) (-1 : ℂˣ) := by
    change (((Multiset.replicate (aPos + 1) (1 : ℂˣ) + Multiset.replicate aPos unitOmega +
        Multiset.replicate aPos (unitOmega ^ 2)) +
      (Multiset.replicate aNeg (-1 : ℂˣ) + Multiset.replicate aNeg (unitOmega * (-1 : ℂˣ)) +
        Multiset.replicate aNeg (unitOmega ^ 2 * (-1 : ℂˣ))))).map (fun α : ℂˣ => α ^ 3) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow, mul_pow, unitOmega_cube,
      hw6_u, hneg1_cb, one_mul, ← Multiset.replicate_add]
    rw [show aPos + 1 + aPos + aPos = 3 * aPos + 1 by omega,
      show aNeg + aNeg + aNeg = 3 * aNeg by omega]
  have hB0_cb : B0.1.map (fun α : ℂˣ => α ^ 3) =
      Multiset.replicate (3 * aPos + 1) (1 : ℂˣ) + Multiset.replicate (3 * aNeg) (-1 : ℂˣ) :=
    (congrArg Subtype.val hpow0).trans hA0_cb
  obtain ⟨hsplit, hf1, hf2⟩ :=
    multiset_split_two_fibers (fun α : ℂˣ => α ^ 3) neg_one_units_ne_one.symm hB0_cb
  have hf1' : (B0.1.filter (fun x : ℂˣ => x ^ 3 = 1)).map (fun α : ℂˣ => α ^ 3) =
      Multiset.replicate (3 * aPos + 1) ((1 : ℂˣ) ^ 3) := by simpa using hf1
  have hf2' : (B0.1.filter (fun x : ℂˣ => x ^ 3 = -1)).map (fun α : ℂˣ => α ^ 3) =
      Multiset.replicate (3 * aNeg) ((-1 : ℂˣ) ^ 3) := by simpa [hneg1_cb] using hf2
  obtain ⟨c0, c1, c2, hc_sum, hM1⟩ := multiset_cube_eq_replicate (1 : ℂˣ) hf1'
  obtain ⟨d0, d1, d2, hd_sum, hM2⟩ := multiset_cube_eq_replicate (-1 : ℂˣ) hf2'
  simp only [mul_one] at hM1
  have hB0_val : B0.1 =
      (Multiset.replicate c0 (1 : ℂˣ) + Multiset.replicate c1 unitOmega +
        Multiset.replicate c2 (unitOmega ^ 2)) +
      (Multiset.replicate d0 (-1 : ℂˣ) + Multiset.replicate d1 (unitOmega * (-1 : ℂˣ)) +
        Multiset.replicate d2 (unitOmega ^ 2 * (-1 : ℂˣ))) :=
    hsplit.trans (congrArg₂ (· + ·) hM1 hM2)
  have hprod_calc : ∀ (p0 p1 p2 q0 q1 q2 : ℕ), q0 + q1 + q2 = 3 * aNeg →
      (((Multiset.replicate p0 (1 : ℂˣ) + Multiset.replicate p1 unitOmega +
          Multiset.replicate p2 (unitOmega ^ 2)) +
        (Multiset.replicate q0 (-1 : ℂˣ) + Multiset.replicate q1 (unitOmega * (-1 : ℂˣ)) +
          Multiset.replicate q2 (unitOmega ^ 2 * (-1 : ℂˣ))))).prod =
        (-1 : ℂˣ) ^ (3 * aNeg) * unitOmega ^ (p1 + q1 + 2 * (p2 + q2)) := by
    intro p0 p1 p2 q0 q1 q2 hq
    simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul, mul_pow, ← pow_mul]
    calc (unitOmega ^ p1 * unitOmega ^ (2 * p2)) *
          ((-1 : ℂˣ) ^ q0 * (unitOmega ^ q1 * (-1 : ℂˣ) ^ q1) *
            (unitOmega ^ (2 * q2) * (-1 : ℂˣ) ^ q2))
        = ((-1 : ℂˣ) ^ q0 * (-1 : ℂˣ) ^ q1 * (-1 : ℂˣ) ^ q2) *
            (unitOmega ^ p1 * unitOmega ^ q1 * unitOmega ^ (2 * p2) * unitOmega ^ (2 * q2)) := by
            ac_rfl
      _ = (-1 : ℂˣ) ^ (3 * aNeg) * unitOmega ^ (p1 + q1 + 2 * (p2 + q2)) := by
          rw [← pow_add, ← pow_add, hq, ← pow_add, ← pow_add, ← pow_add]
          congr 2; ring
  have hdetB0 : satakeDet B0 = (-1 : ℂˣ) ^ (3 * aNeg) * unitOmega ^ (c1 + d1 + 2 * (c2 + d2)) := by
    unfold satakeDet SatakeParameter.eigenvalues; rw [hB0_val]
    exact hprod_calc c0 c1 c2 d0 d1 d2 hd_sum
  have hdetA0 : satakeDet A0 = (-1 : ℂˣ) ^ (3 * aNeg) := by
    unfold satakeDet SatakeParameter.eigenvalues
    have h := hprod_calc (aPos + 1) aPos aPos aNeg aNeg aNeg (by omega)
    have hw3 : unitOmega ^ (aPos + aNeg + 2 * (aPos + aNeg)) = 1 :=
      (unitOmega_pow_eq_one_iff _).mpr (by omega)
    rw [hw3, mul_one] at h
    exact h
  have hmod3 : (c1 + d1 + 2 * (c2 + d2)) % 3 = 0 := by
    have hw1 : unitOmega ^ (c1 + d1 + 2 * (c2 + d2)) = 1 := by
      apply mul_left_cancel (a := (-1 : ℂˣ) ^ (3 * aNeg))
      rw [← hdetB0, hdet0, hdetA0, mul_one]
    exact (unitOmega_pow_eq_one_iff _).mp hw1
  have htrace_gen : ∀ (p0 p1 p2 q0 q1 q2 j : ℕ),
      powerTrace (((((Multiset.replicate p0 (1 : ℂˣ) + Multiset.replicate p1 unitOmega +
          Multiset.replicate p2 (unitOmega ^ 2)) +
        (Multiset.replicate q0 (-1 : ℂˣ) + Multiset.replicate q1 (unitOmega * (-1 : ℂˣ)) +
          Multiset.replicate q2 (unitOmega ^ 2 * (-1 : ℂˣ))))).map Units.val)) j =
        ((p0 : ℂ) + (-1 : ℂ) ^ j * (q0 : ℂ)) +
        ((p1 : ℂ) + (-1 : ℂ) ^ j * (q1 : ℂ)) * omegaComplex ^ j +
        ((p2 : ℂ) + (-1 : ℂ) ^ j * (q2 : ℂ)) * (omegaComplex ^ 2) ^ j := by
    intro p0 p1 p2 q0 q1 q2 j
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val, coe_unitOmega,
      one_pow, mul_pow]
    ring
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j,
      ‖satakePowerTrace (metacyclicCubicQuadraticInertSatake u0 aPos aNeg) j‖ =
        ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have hA0_not3 : ∀ j, j % 3 ≠ 0 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    change ‖powerTrace ((((Multiset.replicate (aPos + 1) (1 : ℂˣ) +
        Multiset.replicate aPos unitOmega + Multiset.replicate aPos (unitOmega ^ 2)) +
      (Multiset.replicate aNeg (-1 : ℂˣ) + Multiset.replicate aNeg (unitOmega * (-1 : ℂˣ)) +
        Multiset.replicate aNeg (unitOmega ^ 2 * (-1 : ℂˣ))))).map Units.val) j‖ ^ 2 = 1
    rw [htrace_gen]
    obtain ⟨_, hm1, hm2⟩ := unitOmega_pow_mod3 j
    have hw_z := omegaComplex_sq_add_omega_add_one
    have hrem : j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with hr1 | hr2
    · rw [(hm1 hr1).1, (hm1 hr1).2]
      have hval : ((((aPos + 1 : ℕ) : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) +
          ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * omegaComplex +
          ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * omegaComplex ^ 2) = 1 := by
        push_cast
        linear_combination ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * hw_z
      rw [hval, norm_one, one_pow]
    · rw [(hm2 hr2).1, (hm2 hr2).2]
      have hval : ((((aPos + 1 : ℕ) : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) +
          ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * omegaComplex ^ 2 +
          ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * omegaComplex) = 1 := by
        push_cast
        linear_combination ((aPos : ℂ) + (-1 : ℂ) ^ j * (aNeg : ℂ)) * hw_z
      rw [hval, norm_one, one_pow]
  set u_0 : ℤ := (c0 : ℤ) + d0
  set u_1 : ℤ := (c1 : ℤ) + d1
  set u_2 : ℤ := (c2 : ℤ) + d2
  set v_0 : ℤ := (c0 : ℤ) - d0
  set v_1 : ℤ := (c1 : ℤ) - d1
  set v_2 : ℤ := (c2 : ℤ) - d2
  have hu_sum : u_0 + u_1 + u_2 = 3 * ((aPos : ℤ) + aNeg) + 1 := by omega
  have hv_sum : v_0 + v_1 + v_2 = 3 * ((aPos : ℤ) - aNeg) + 1 := by omega
  obtain ⟨hu_ge, hu_eq⟩ := eisenstein_mod3_one_bound u_0 u_1 u_2 ((aPos : ℤ) + aNeg) hu_sum
  obtain ⟨hv_ge, hv_eq⟩ := eisenstein_mod3_one_bound v_0 v_1 v_2 ((aPos : ℤ) - aNeg) hv_sum
  have hB0_not3 : ∀ j, j % 3 ≠ 0 →
      (j % 2 = 0 → ‖satakePowerTrace B0 j‖ ^ 2 =
        (((u_0 - u_1) ^ 2 + (u_1 - u_2) ^ 2 + (u_2 - u_0) ^ 2 : ℤ) : ℝ) / 2) ∧
      (j % 2 = 1 → ‖satakePowerTrace B0 j‖ ^ 2 =
        (((v_0 - v_1) ^ 2 + (v_1 - v_2) ^ 2 + (v_2 - v_0) ^ 2 : ℤ) : ℝ) / 2) := by
    intro j hj
    have htr : satakePowerTrace B0 j =
        ((c0 : ℂ) + (-1 : ℂ) ^ j * (d0 : ℂ)) +
        ((c1 : ℂ) + (-1 : ℂ) ^ j * (d1 : ℂ)) * omegaComplex ^ j +
        ((c2 : ℂ) + (-1 : ℂ) ^ j * (d2 : ℂ)) * (omegaComplex ^ 2) ^ j := by
      change powerTrace (B0.1.map Units.val) j = _
      rw [hB0_val]; exact htrace_gen c0 c1 c2 d0 d1 d2 j
    obtain ⟨_, hm1, hm2⟩ := unitOmega_pow_mod3 j
    have hrem3 : j % 3 = 1 ∨ j % 3 = 2 := by omega
    refine ⟨fun hj0 => ?_, fun hj1 => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      have h1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [← Complex.normSq_eq_norm_sq, htr, h1, one_mul, one_mul, one_mul]
      have hcs : ((c0 : ℂ) + (d0 : ℂ)) = (u_0 : ℂ) ∧
          ((c1 : ℂ) + (d1 : ℂ)) = (u_1 : ℂ) ∧ ((c2 : ℂ) + (d2 : ℂ)) = (u_2 : ℂ) := by
        dsimp [u_0, u_1, u_2]; exact ⟨by push_cast; rfl, by push_cast; rfl, by push_cast; rfl⟩
      rw [hcs.1, hcs.2.1, hcs.2.2]
      rcases hrem3 with hr1 | hr2
      · rw [(hm1 hr1).1, (hm1 hr1).2, normSq_eisenstein_int]
      · rw [(hm2 hr2).1, (hm2 hr2).2, normSq_eisenstein_int_conj]
        congr 2; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
      have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [← Complex.normSq_eq_norm_sq, htr, h1]
      have hcs : ((c0 : ℂ) + -1 * (d0 : ℂ)) = (v_0 : ℂ) ∧
          ((c1 : ℂ) + -1 * (d1 : ℂ)) = (v_1 : ℂ) ∧
          ((c2 : ℂ) + -1 * (d2 : ℂ)) = (v_2 : ℂ) := by
        dsimp [v_0, v_1, v_2]
        exact ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
      rw [hcs.1, hcs.2.1, hcs.2.2]
      rcases hrem3 with hr1 | hr2
      · rw [(hm1 hr1).1, (hm1 hr1).2, normSq_eisenstein_int]
      · rw [(hm2 hr2).1, (hm2 hr2).2, normSq_eisenstein_int_conj]
        congr 2; ring
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    by_cases hj3 : j % 3 = 0
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 (Nat.dvd_of_mod_eq_zero hj3))).symm.le
    · rw [hA0_not3 j hj3]
      obtain ⟨hbe, hbo⟩ := hB0_not3 j hj3
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · rw [hbe hj0]
        have : (2 : ℝ) ≤ (((u_0 - u_1) ^ 2 + (u_1 - u_2) ^ 2 + (u_2 - u_0) ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast hu_ge
        linarith
      · rw [hbo hj1]
        have : (2 : ℝ) ≤ (((v_0 - v_1) ^ 2 + (v_1 - v_2) ^ 2 + (v_2 - v_0) ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast hv_ge
        linarith
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      have h2 := hall 2 (by omega)
      rw [hnorm_B, hnorm_A, hA0_not3 1 (by omega), (hB0_not3 1 (by omega)).2 rfl] at h1
      rw [hnorm_B, hnorm_A, hA0_not3 2 (by omega), (hB0_not3 2 (by omega)).1 rfl] at h2
      have hv2 : (v_0 - v_1) ^ 2 + (v_1 - v_2) ^ 2 + (v_2 - v_0) ^ 2 = 2 := by
        have hr : (((v_0 - v_1) ^ 2 + (v_1 - v_2) ^ 2 + (v_2 - v_0) ^ 2 : ℤ) : ℝ) =
            ((2 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith
        exact Int.cast_injective hr
      have hu2 : (u_0 - u_1) ^ 2 + (u_1 - u_2) ^ 2 + (u_2 - u_0) ^ 2 = 2 := by
        have hr : (((u_0 - u_1) ^ 2 + (u_1 - u_2) ^ 2 + (u_2 - u_0) ^ 2 : ℤ) : ℝ) =
            ((2 : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
        exact Int.cast_injective hr
      have hu_c := hu_eq.mp hu2
      have hv_c := hv_eq.mp hv2
      have hcd : c0 = aPos + 1 ∧ c1 = aPos ∧ c2 = aPos ∧ d0 = aNeg ∧ d1 = aNeg ∧ d2 = aNeg := by
        dsimp only [u_0, u_1, u_2, v_0, v_1, v_2] at hu_c hv_c
        rcases hu_c with ⟨hu0, hu1, hu2'⟩ | ⟨hu0, hu1, hu2'⟩ | ⟨hu0, hu1, hu2'⟩ <;>
          rcases hv_c with ⟨hv0, hv1, hv2'⟩ | ⟨hv0, hv1, hv2'⟩ | ⟨hv0, hv1, hv2'⟩ <;>
          omega
      rcases hcd with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hB0_eq_A0 : B0 = A0 := Subtype.ext hB0_val
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

/-! ### Four-fiber splitting and `F_{20}` / `AGL_1(𝔽_7)` quadratic-step `SatakeParameter` rigidity -/

private lemma multiset_split_four_fibers (f : ℂˣ → ℂˣ) {c1 c2 c3 c4 : ℂˣ}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4)
    (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4)
    {m1 m2 m3 m4 : ℕ} {M : Multiset ℂˣ}
    (hmap : M.map f = Multiset.replicate m1 c1 + Multiset.replicate m2 c2 +
        Multiset.replicate m3 c3 + Multiset.replicate m4 c4) :
    M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) +
        M.filter (fun x => f x = c3) + M.filter (fun x => f x = c4) ∧
      (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 ∧
      (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 ∧
      (M.filter (fun x => f x = c3)).map f = Multiset.replicate m3 c3 ∧
      (M.filter (fun x => f x = c4)).map f = Multiset.replicate m4 c4 := by
  have hf1 : (M.filter (fun x => f x = c1)).map f = Multiset.replicate m1 c1 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c1) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h12.symm, h13.symm, h14.symm]
  have hf2 : (M.filter (fun x => f x = c2)).map f = Multiset.replicate m2 c2 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c2) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h12, h23.symm, h24.symm]
  have hf3 : (M.filter (fun x => f x = c3)).map f = Multiset.replicate m3 c3 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c3) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h13, h23, h34.symm]
  have hf4 : (M.filter (fun x => f x = c4)).map f = Multiset.replicate m4 c4 := by
    have hfm := (Multiset.filter_map (fun y : ℂˣ => y = c4) f M).symm
    dsimp [Function.comp_def] at hfm
    rw [hfm, hmap, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    simp [h14, h24, h34]
  have hmem : ∀ x ∈ M, f x = c1 ∨ f x = c2 ∨ f x = c3 ∨ f x = c4 := by
    intro x hx
    have hfx : f x ∈ Multiset.replicate m1 c1 + Multiset.replicate m2 c2 +
        Multiset.replicate m3 c3 + Multiset.replicate m4 c4 := by
      rw [← hmap]; exact Multiset.mem_map_of_mem f hx
    rcases Multiset.mem_add.mp hfx with h123 | h4
    · rcases Multiset.mem_add.mp h123 with h12' | h3
      · rcases Multiset.mem_add.mp h12' with h1 | h2
        · exact Or.inl (Multiset.eq_of_mem_replicate h1)
        · exact Or.inr (Or.inl (Multiset.eq_of_mem_replicate h2))
      · exact Or.inr (Or.inr (Or.inl (Multiset.eq_of_mem_replicate h3)))
    · exact Or.inr (Or.inr (Or.inr (Multiset.eq_of_mem_replicate h4)))
  have hdecomp : M = M.filter (fun x => f x = c1) + M.filter (fun x => f x = c2) +
      M.filter (fun x => f x = c3) + M.filter (fun x => f x = c4) := by
    ext x
    simp only [Multiset.count_add, Multiset.count_filter]
    by_cases hx : x ∈ M
    · rcases hmem x hx with hc1 | hc2 | hc3 | hc4
      · simp [hc1, h12, h13, h14]
      · simp [hc2, h12.symm, h23, h24]
      · simp [hc3, h13.symm, h23.symm, h34]
      · simp [hc4, h14.symm, h24.symm, h34.symm]
    · have hc0 : Multiset.count x M = 0 := Multiset.count_eq_zero.mpr hx
      split_ifs <;> simp [hc0]
  exact ⟨hdecomp, hf1, hf2, hf3, hf4⟩

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sqrt_three_lt_seven_fourths : Real.sqrt 3 < 7 / 4 := by
  have hsq : Real.sqrt 3 ^ 2 < (7 / 4 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Primitive complex 8th root of unity `ζ₈ = (√2 + i √2) / 2`. -/
def zeta8Complex : ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I

private lemma zeta8Complex_re_im :
    zeta8Complex.re = Real.sqrt 2 / 2 ∧ zeta8Complex.im = Real.sqrt 2 / 2 := by
  dsimp [zeta8Complex]; simp

private lemma zeta8Complex_sq : zeta8Complex ^ 2 = Complex.I := by
  apply Complex.ext
  · simp [sq, zeta8Complex_re_im.1, zeta8Complex_re_im.2]
  · simp only [sq, Complex.mul_im, zeta8Complex_re_im.1, zeta8Complex_re_im.2, Complex.I_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith

/-- Primitive 8th root of unity in `ℂˣ`. -/
def unitZeta8 : ℂˣ where
  val := zeta8Complex
  inv := ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I
  val_inv := by
    apply Complex.ext
    · simp [zeta8Complex_re_im.1, zeta8Complex_re_im.2]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp [zeta8Complex_re_im.1, zeta8Complex_re_im.2]
  inv_val := by
    apply Complex.ext
    · simp [zeta8Complex_re_im.1, zeta8Complex_re_im.2]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp [zeta8Complex_re_im.1, zeta8Complex_re_im.2]

@[simp] private lemma coe_unitZeta8 : ((unitZeta8 : ℂˣ) : ℂ) = zeta8Complex := rfl

private lemma unitZeta8_sq : unitZeta8 ^ 2 = unitI := by
  apply Units.ext; simpa [Units.val_pow_eq_pow_val] using zeta8Complex_sq

private lemma unitI_ne_one : unitI ≠ (1 : ℂˣ) := by
  intro h
  have him : (unitI : ℂ).im = (1 : ℂ).im := congrArg Complex.im (congrArg Units.val h)
  simp at him

private lemma neg_unitI_ne_one : -unitI ≠ (1 : ℂˣ) := by
  intro h
  have him : ((-unitI : ℂˣ) : ℂ).im = (1 : ℂ).im := congrArg Complex.im (congrArg Units.val h)
  simp at him

private lemma unitI_ne_neg_unitI : unitI ≠ -unitI := by
  intro h
  have him : (unitI : ℂ).im = ((-unitI : ℂˣ) : ℂ).im := congrArg Complex.im (congrArg Units.val h)
  simp at him; norm_num at him

/-- Induced `SatakeParameter` at a degree-4 inert place in the `F_{20}` quadratic family
(`p = 5, d = 4, m = 2, ξ = -1`): `u0`-twist of `{1, ζ₈, -ζ₈, i ζ₈, -i ζ₈}`. -/
def frobenius20QuadraticInertSatake (u0 : ℂˣ) : SatakeParameter 5 :=
  SatakeParameter.twist u0
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitZeta8 + Multiset.replicate 1 (-unitZeta8)) +
      (Multiset.replicate 1 (unitI * unitZeta8) + Multiset.replicate 1 (-(unitI * unitZeta8))),
      by simp⟩

private lemma zeta8_odd_pow_signs (j : ℕ) (hj : j % 2 = 1) :
    ∃ s1 s2 sm : ℝ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (sm = 1 ∨ sm = -1) ∧
      Complex.I ^ j = (sm : ℂ) * Complex.I ∧
      zeta8Complex ^ j =
        ((s1 * (Real.sqrt 2 / 2) : ℝ) : ℂ) + ((s2 * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  have hI : Complex.I ^ (2 * m + 1) = ((-1 : ℂ) ^ m) * Complex.I := by
    rw [pow_add, pow_mul, Complex.I_sq, pow_one]
  have hz : zeta8Complex ^ (2 * m + 1) = Complex.I ^ m * zeta8Complex := by
    rw [pow_add, pow_mul, zeta8Complex_sq, pow_one]
  have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hdiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have hI4 : Complex.I ^ (4 * (m / 4)) = 1 := by
    rw [pow_mul, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have hneg4 : (-1 : ℂ) ^ (4 * (m / 4)) = 1 := by
    rw [pow_mul]; norm_num
  rcases hm4 with r0 | r1 | r2 | r3
  · refine ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · rw [hI, hdiv, r0, add_zero, hneg4]; push_cast; ring
    · rw [hz, hdiv, r0, add_zero, hI4, one_mul]; dsimp [zeta8Complex]; push_cast; ring
  · refine ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
    · rw [hI, hdiv, r1, pow_add, hneg4, one_mul, pow_one]; push_cast; ring
    · rw [hz, hdiv, r1, pow_add, hI4, one_mul, pow_one]
      dsimp [zeta8Complex]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · refine ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
    · rw [hI, hdiv, r2, pow_add, hneg4, one_mul]; norm_num
    · rw [hz, hdiv, r2, pow_add, hI4, one_mul, Complex.I_sq]
      dsimp [zeta8Complex]; push_cast; ring
  · refine ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_, ?_⟩
    · rw [hI, hdiv, r3, pow_add, hneg4, one_mul]; norm_num
    · rw [hz, hdiv, r3, pow_add, hI4, one_mul, show Complex.I ^ 3 = -Complex.I by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring]
      dsimp [zeta8Complex]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **`F_{20}` quadratic (`p = 5, d = 4, m = 2, ξ = -1`) `SatakeParameter` dominance and rigidity**
for the quadratic step `K_0 → F` (`ℓ = 2`). -/
theorem frobenius20Quadratic_satake_dominance_and_rigidity
    (u0 : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (B : SatakeParameter 5)
    (hpow : B.pow 2 = (frobenius20QuadraticInertSatake u0).pow 2)
    (hdet : satakeDet B = satakeDet (frobenius20QuadraticInertSatake u0)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (frobenius20QuadraticInertSatake u0) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (frobenius20QuadraticInertSatake u0) j‖ ^ 2) ↔
        B = frobenius20QuadraticInertSatake u0) := by
  let A0 : SatakeParameter 5 :=
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitZeta8 + Multiset.replicate 1 (-unitZeta8)) +
      (Multiset.replicate 1 (unitI * unitZeta8) + Multiset.replicate 1 (-(unitI * unitZeta8))),
      by simp⟩
  have hA_eq : frobenius20QuadraticInertSatake u0 = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 2 = A0.pow 2 := by
    dsimp [B0]; rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]; simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hiz_sq : (unitI * unitZeta8) ^ 2 = -unitI := by
    rw [mul_pow, unitI_sq, unitZeta8_sq]; simp
  have hA0_sq : A0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 unitI +
        Multiset.replicate 2 (-unitI) := by
    change (Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitZeta8 + Multiset.replicate 1 (-unitZeta8)) +
      (Multiset.replicate 1 (unitI * unitZeta8) +
        Multiset.replicate 1 (-(unitI * unitZeta8)))).map (fun α : ℂˣ => α ^ 2) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow, neg_sq, unitZeta8_sq,
      hiz_sq, ← Multiset.replicate_add]
  have hB0_sq : B0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 unitI +
        Multiset.replicate 2 (-unitI) :=
    (congrArg Subtype.val hpow0).trans hA0_sq
  obtain ⟨hsplit, hf1, hf2, hf3⟩ :=
    multiset_split_three_fibers (fun α : ℂˣ => α ^ 2)
      unitI_ne_one.symm neg_unitI_ne_one.symm unitI_ne_neg_unitI hB0_sq
  have hf1' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = 1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 ((1 : ℂˣ) ^ 2) := by rw [one_pow]; exact hf1
  have hf2' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = unitI)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 (unitZeta8 ^ 2) := by rw [unitZeta8_sq]; exact hf2
  have hf3' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -unitI)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 ((unitI * unitZeta8) ^ 2) := by rw [hiz_sq]; exact hf3
  obtain ⟨k0, hk0, hM0⟩ := multiset_sq_eq_replicate (1 : ℂˣ) hf1'
  obtain ⟨k1, hk1, hM1⟩ := multiset_sq_eq_replicate unitZeta8 hf2'
  obtain ⟨k2, hk2, hM2⟩ := multiset_sq_eq_replicate (unitI * unitZeta8) hf3'
  have hB0_val : B0.1 =
      (Multiset.replicate (1 - k0) (1 : ℂˣ) + Multiset.replicate k0 (-1 : ℂˣ)) +
      (Multiset.replicate (2 - k1) unitZeta8 + Multiset.replicate k1 (-unitZeta8)) +
      (Multiset.replicate (2 - k2) (unitI * unitZeta8) +
        Multiset.replicate k2 (-(unitI * unitZeta8))) :=
    hsplit.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hM0 hM1) hM2)
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j, ‖satakePowerTrace (frobenius20QuadraticInertSatake u0) j‖ =
      ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have htr_odd : ∀ (c0 c1 c2 j : ℕ), c0 ≤ 1 → c1 ≤ 2 → c2 ≤ 2 → j % 2 = 1 →
      powerTrace ((((Multiset.replicate (1 - c0) (1 : ℂˣ) + Multiset.replicate c0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - c1) unitZeta8 + Multiset.replicate c1 (-unitZeta8)) +
        (Multiset.replicate (2 - c2) (unitI * unitZeta8) +
          Multiset.replicate c2 (-(unitI * unitZeta8))))).map Units.val) j =
        (((1 : ℤ) - 2 * (c0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * ((((1 : ℤ) - (c1 : ℤ) : ℤ) : ℂ) +
          (((1 : ℤ) - (c2 : ℤ) : ℤ) : ℂ) * Complex.I ^ j) * zeta8Complex ^ j := by
    intro c0 c1 c2 j hc0 hc1 hc2 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hnegz : ∀ z : ℂ, (-z) ^ (2 * m + 1) = - (z ^ (2 * m + 1)) := fun z => by
      rw [neg_eq_neg_one_mul, mul_pow, hneg, neg_one_mul]
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, Units.val_mul, coe_unitZeta8, coe_unitI,
      one_pow, hneg, hnegz, mul_pow, Nat.cast_sub hc0, Nat.cast_sub hc1, Nat.cast_sub hc2]
    push_cast; ring
  have hA0_odd : ∀ j, j % 2 = 1 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    have h := htr_odd 0 1 1 j (by omega) (by omega) (by omega) hj
    change ‖powerTrace ((((Multiset.replicate (1 - 0) (1 : ℂˣ) + Multiset.replicate 0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - 1) unitZeta8 + Multiset.replicate 1 (-unitZeta8)) +
        (Multiset.replicate (2 - 1) (unitI * unitZeta8) +
          Multiset.replicate 1 (-(unitI * unitZeta8))))).map Units.val) j‖ ^ 2 = 1
    rw [h]; norm_num
  have hB0_bound : ∀ j, j % 2 = 1 →
      1 ≤ ‖satakePowerTrace B0 j‖ ^ 2 ∧
        (‖satakePowerTrace B0 j‖ ^ 2 = 1 → k1 = 1 ∧ k2 = 1) := by
    intro j hj
    rw [← Complex.normSq_eq_norm_sq]
    have htr : satakePowerTrace B0 j =
        (((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
          (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * Complex.I ^ j) * zeta8Complex ^ j := by
      change powerTrace (B0.1.map Units.val) j = _
      rw [hB0_val]; exact htr_odd k0 k1 k2 j hk0 hk1 hk2 hj
    rw [htr]
    obtain ⟨s1, s2, sm, hs1, hs2, hsm, hIj, hzj⟩ := zeta8_odd_pow_signs j hj
    rw [hIj, hzj]
    set eps : ℝ := (1 : ℝ) - 2 * (k0 : ℝ)
    set a : ℝ := (1 : ℝ) - (k1 : ℝ)
    set b : ℝ := (1 : ℝ) - (k2 : ℝ)
    have hre_im :
        ((((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
          (2 : ℂ) * ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
            (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * ((sm : ℂ) * Complex.I)) *
          (((s1 * (Real.sqrt 2 / 2) : ℝ) : ℂ) +
            ((s2 * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I)) =
        (((eps + Real.sqrt 2 * (a * s1 - b * sm * s2) : ℝ) : ℂ) +
          ((Real.sqrt 2 * (a * s2 + b * sm * s1) : ℝ) : ℂ) * Complex.I) := by
      dsimp [eps, a, b]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hre_im, Complex.normSq_add_mul_I]
    have hs1_sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2_sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have hsm_sq : sm ^ 2 = 1 := by rcases hsm with rfl | rfl <;> norm_num
    have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
    have hk1_c : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 := by omega
    have hk2_c : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by omega
    have heps_sq : eps ^ 2 = 1 := by rcases hk0_c with rfl | rfl <;> dsimp [eps] <;> norm_num
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsimp : (eps + Real.sqrt 2 * (a * s1 - b * sm * s2)) ^ 2 +
        (Real.sqrt 2 * (a * s2 + b * sm * s1)) ^ 2 =
        1 + 4 * (a ^ 2 + b ^ 2) + 2 * Real.sqrt 2 * eps * (a * s1 - b * sm * s2) := by
      calc (eps + Real.sqrt 2 * (a * s1 - b * sm * s2)) ^ 2 +
            (Real.sqrt 2 * (a * s2 + b * sm * s1)) ^ 2
          = eps ^ 2 + Real.sqrt 2 ^ 2 *
              ((a ^ 2 + b ^ 2 * sm ^ 2) * (s1 ^ 2 + s2 ^ 2)) +
              2 * Real.sqrt 2 * eps * (a * s1 - b * sm * s2) := by ring
        _ = 1 + 4 * (a ^ 2 + b ^ 2) + 2 * Real.sqrt 2 * eps * (a * s1 - b * sm * s2) := by
          rw [heps_sq, hsqrt2_sq, hsm_sq, hs1_sq, hs2_sq]; ring
    rw [hsimp]
    have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt_lt : Real.sqrt 2 < 3 / 2 := sqrt_two_lt_three_halves
    set q1 : ℝ := eps * s1
    set q2 : ℝ := -(eps * sm * s2)
    have hq1 : q1 = 1 ∨ q1 = -1 := sq_eq_one_iff.mp (by
      calc q1 ^ 2 = eps ^ 2 * s1 ^ 2 := by dsimp [q1]; ring
        _ = 1 := by rw [heps_sq, hs1_sq]; ring)
    have hq2 : q2 = 1 ∨ q2 = -1 := sq_eq_one_iff.mp (by
      calc q2 ^ 2 = eps ^ 2 * sm ^ 2 * s2 ^ 2 := by dsimp [q2]; ring
        _ = 1 := by rw [heps_sq, hsm_sq, hs2_sq]; ring)
    have hq_rw : 1 + 4 * (a ^ 2 + b ^ 2) + 2 * Real.sqrt 2 * eps * (a * s1 - b * sm * s2) =
        1 + 4 * (a ^ 2 + b ^ 2) + 2 * Real.sqrt 2 * (q1 * a + q2 * b) := by
      dsimp [q1, q2]; ring
    rw [hq_rw]
    refine ⟨?_, ?_⟩
    · rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
        rcases hq1 with hq1' | hq1' <;> rcases hq2 with hq2' | hq2' <;>
        rw [hq1', hq2'] <;> dsimp [a, b] <;> norm_num <;> linarith
    · intro h
      rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
        rcases hq1 with hq1' | hq1' <;> rcases hq2 with hq2' | hq2' <;>
        (rw [hq1', hq2'] at h; dsimp [a, b] at h; norm_num at h; try norm_num; try linarith)
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 (Nat.dvd_of_mod_eq_zero hj0))).symm.le
    · rw [hA0_odd j hj1]; exact (hB0_bound j hj1).1
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      rw [hnorm_B, hnorm_A, hA0_odd 1 rfl] at h1
      obtain ⟨rfl, rfl⟩ := (hB0_bound 1 rfl).2 h1
      have hk0_0 : k0 = 0 := by
        have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
        rcases hk0_c with rfl | rfl
        · rfl
        · exfalso
          have hd : satakeDet B0 = -satakeDet A0 := by
            unfold satakeDet SatakeParameter.eigenvalues
            rw [hB0_val]; dsimp [A0]
            simp only [Multiset.prod_add, Multiset.prod_zero, Multiset.prod_cons,
              Multiset.prod_singleton, one_mul]
            apply Units.ext
            simp only [Units.val_mul, Units.val_neg, Units.val_one]
            ring
          have h2z : ((satakeDet A0 : ℂˣ) : ℂ) = -((satakeDet A0 : ℂˣ) : ℂ) := by
            simpa using congrArg Units.val (hdet0.symm.trans hd)
          exact (satakeDet A0).ne_zero (by linear_combination h2z / 2)
      subst hk0_0
      have hB0_eq_A0 : B0 = A0 := Subtype.ext hB0_val
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

/-- Induced `SatakeParameter` at a degree-4 inert place in the `F_{20}` cubic family
(`p = 5, d = 4, m = 3`): `u0`-twist of `{1, η, -η, i η, -i η}` for `η ∈ {ω, ω²}`. -/
def frobenius20CubicInertSatake (u0 η : ℂˣ) : SatakeParameter 5 :=
  SatakeParameter.twist u0
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 η + Multiset.replicate 1 (-η)) +
      (Multiset.replicate 1 (unitI * η) + Multiset.replicate 1 (-(unitI * η))),
      by simp⟩

/-- **`F_{20}` cubic (`p = 5, d = 4, m = 3`) `SatakeParameter` dominance and rigidity** for the
quadratic step `K_0 → F` (`ℓ = 2`), for both primitive cube-root branches `η ∈ {ω, ω²}`. -/
theorem frobenius20Cubic_satake_dominance_and_rigidity
    (u0 η : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (hη : η = unitOmega ∨ η = unitOmega ^ 2)
    (B : SatakeParameter 5)
    (hpow : B.pow 2 = (frobenius20CubicInertSatake u0 η).pow 2)
    (hdet : satakeDet B = satakeDet (frobenius20CubicInertSatake u0 η)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (frobenius20CubicInertSatake u0 η) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (frobenius20CubicInertSatake u0 η) j‖ ^ 2) ↔
        B = frobenius20CubicInertSatake u0 η) := by
  let A0 : SatakeParameter 5 :=
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 η + Multiset.replicate 1 (-η)) +
      (Multiset.replicate 1 (unitI * η) + Multiset.replicate 1 (-(unitI * η))),
      by simp⟩
  have hA_eq : frobenius20CubicInertSatake u0 η = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 2 = A0.pow 2 := by
    dsimp [B0]; rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]; simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hiη_sq : (unitI * η) ^ 2 = -(η ^ 2) := by
    rw [mul_pow, unitI_sq]; simp
  have hη_sq_im_ne : ((η ^ 2 : ℂˣ) : ℂ).im ≠ 0 := by
    rcases hη with rfl | rfl
    · rw [Units.val_pow_eq_pow_val, coe_unitOmega, omegaComplex_sq_re_im.2]
      intro h; exact sqrt_three_ne_zero (by linarith)
    · have h4 : (unitOmega ^ 2) ^ 2 = unitOmega := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, unitOmega_cube, one_mul, pow_one]
      rw [h4, coe_unitOmega, omegaComplex_re_im.2]
      intro h; exact sqrt_three_ne_zero (by linarith)
  have h1_ne_η2 : (1 : ℂˣ) ≠ η ^ 2 := fun h =>
    hη_sq_im_ne (by simpa using congrArg Complex.im (congrArg Units.val h.symm))
  have h1_ne_negη2 : (1 : ℂˣ) ≠ -(η ^ 2) := fun h => by
    have him := congrArg Complex.im (congrArg Units.val h)
    simp at him; exact hη_sq_im_ne him
  have hη2_ne_neg : η ^ 2 ≠ -(η ^ 2) := fun h => by
    have him : ((η ^ 2 : ℂˣ) : ℂ).im = (((-(η ^ 2) : ℂˣ) : ℂ)).im :=
      congrArg Complex.im (congrArg Units.val h)
    rw [Units.val_neg, Complex.neg_im] at him
    exact hη_sq_im_ne (by linarith)
  have hA0_sq : A0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 (η ^ 2) +
        Multiset.replicate 2 (-(η ^ 2)) := by
    change (Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 η + Multiset.replicate 1 (-η)) +
      (Multiset.replicate 1 (unitI * η) +
        Multiset.replicate 1 (-(unitI * η)))).map (fun α : ℂˣ => α ^ 2) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow, neg_sq, hiη_sq,
      ← Multiset.replicate_add]
  have hB0_sq : B0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 (η ^ 2) +
        Multiset.replicate 2 (-(η ^ 2)) :=
    (congrArg Subtype.val hpow0).trans hA0_sq
  obtain ⟨hsplit, hf1, hf2, hf3⟩ :=
    multiset_split_three_fibers (fun α : ℂˣ => α ^ 2)
      h1_ne_η2 h1_ne_negη2 hη2_ne_neg hB0_sq
  have hf1' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = 1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 ((1 : ℂˣ) ^ 2) := by rw [one_pow]; exact hf1
  have hf3' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -(η ^ 2))).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 ((unitI * η) ^ 2) := by rw [hiη_sq]; exact hf3
  obtain ⟨k0, hk0, hM0⟩ := multiset_sq_eq_replicate (1 : ℂˣ) hf1'
  obtain ⟨k1, hk1, hM1⟩ := multiset_sq_eq_replicate η hf2
  obtain ⟨k2, hk2, hM2⟩ := multiset_sq_eq_replicate (unitI * η) hf3'
  have hB0_val : B0.1 =
      (Multiset.replicate (1 - k0) (1 : ℂˣ) + Multiset.replicate k0 (-1 : ℂˣ)) +
      (Multiset.replicate (2 - k1) η + Multiset.replicate k1 (-η)) +
      (Multiset.replicate (2 - k2) (unitI * η) + Multiset.replicate k2 (-(unitI * η))) :=
    hsplit.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hM0 hM1) hM2)
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j, ‖satakePowerTrace (frobenius20CubicInertSatake u0 η) j‖ =
      ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have htr_odd : ∀ (c0 c1 c2 j : ℕ), c0 ≤ 1 → c1 ≤ 2 → c2 ≤ 2 → j % 2 = 1 →
      powerTrace ((((Multiset.replicate (1 - c0) (1 : ℂˣ) + Multiset.replicate c0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - c1) η + Multiset.replicate c1 (-η)) +
        (Multiset.replicate (2 - c2) (unitI * η) +
          Multiset.replicate c2 (-(unitI * η))))).map Units.val) j =
        (((1 : ℤ) - 2 * (c0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * ((((1 : ℤ) - (c1 : ℤ) : ℤ) : ℂ) +
          (((1 : ℤ) - (c2 : ℤ) : ℤ) : ℂ) * Complex.I ^ j) * ((η : ℂ) ^ j) := by
    intro c0 c1 c2 j hc0 hc1 hc2 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hnegz : ∀ z : ℂ, (-z) ^ (2 * m + 1) = - (z ^ (2 * m + 1)) := fun z => by
      rw [neg_eq_neg_one_mul, mul_pow, hneg, neg_one_mul]
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, Units.val_mul, coe_unitI,
      one_pow, hneg, hnegz, mul_pow, Nat.cast_sub hc0, Nat.cast_sub hc1, Nat.cast_sub hc2]
    push_cast; ring
  have hA0_odd : ∀ j, j % 2 = 1 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    have h := htr_odd 0 1 1 j (by omega) (by omega) (by omega) hj
    change ‖powerTrace ((((Multiset.replicate (1 - 0) (1 : ℂˣ) + Multiset.replicate 0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - 1) η + Multiset.replicate 1 (-η)) +
        (Multiset.replicate (2 - 1) (unitI * η) +
          Multiset.replicate 1 (-(unitI * η))))).map Units.val) j‖ ^ 2 = 1
    rw [h]; norm_num
  have hB0_bound : ∀ j, j % 2 = 1 →
      1 ≤ ‖satakePowerTrace B0 j‖ ^ 2 ∧
        (j % 3 ≠ 0 → ‖satakePowerTrace B0 j‖ ^ 2 = 1 → k1 = 1 ∧ k2 = 1) := by
    intro j hj
    rw [← Complex.normSq_eq_norm_sq]
    have htr : satakePowerTrace B0 j =
        (((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
          (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * Complex.I ^ j) * ((η : ℂ) ^ j) := by
      change powerTrace (B0.1.map Units.val) j = _
      rw [hB0_val]; exact htr_odd k0 k1 k2 j hk0 hk1 hk2 hj
    rw [htr]
    obtain ⟨_, _, sm, _, _, hsm, hIj, _⟩ := zeta8_odd_pow_signs j hj
    rw [hIj]
    have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
    have hk1_c : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 := by omega
    have hk2_c : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by omega
    obtain ⟨hm0, hm1, hm2⟩ := unitOmega_pow_mod3 j
    by_cases hj3 : j % 3 = 0
    · have hηj : (η : ℂ) ^ j = 1 := by
        rcases hη with rfl | rfl
        · exact (hm0 hj3).1
        · simpa [Units.val_pow_eq_pow_val] using (hm0 hj3).2
      rw [hηj, mul_one]
      have hre : ((((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
          (2 : ℂ) * ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
            (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * ((sm : ℂ) * Complex.I))) =
          ((((1 : ℝ) - 2 * (k0 : ℝ) + 2 * (1 - (k1 : ℝ)) : ℝ) : ℂ) +
            ((2 * (1 - (k2 : ℝ)) * sm : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hre, Complex.normSq_add_mul_I]
      refine ⟨?_, fun h => absurd hj3 h⟩
      rcases hk0_c with rfl | rfl <;> rcases hk1_c with rfl | rfl | rfl <;>
        rcases hk2_c with rfl | rfl | rfl <;> rcases hsm with rfl | rfl <;> norm_num
    · have hη_cases : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
          (η : ℂ) ^ j = ((-1 / 2 : ℝ) : ℂ) + ((t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
        have hrem : j % 3 = 1 ∨ j % 3 = 2 := by omega
        have hw1 : omegaComplex =
            ((-1 / 2 : ℝ) : ℂ) + ((1 * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [omegaComplex_re_im.1, omegaComplex_re_im.2]
        have hw2 : omegaComplex ^ 2 =
            ((-1 / 2 : ℝ) : ℂ) + ((-1 * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [omegaComplex_sq_re_im.1, omegaComplex_sq_re_im.2]
        rcases hη with rfl | rfl <;> rcases hrem with hr1 | hr2
        · exact ⟨1, Or.inl rfl, (hm1 hr1).1.trans hw1⟩
        · exact ⟨-1, Or.inr rfl, (hm2 hr2).1.trans hw2⟩
        · refine ⟨-1, Or.inr rfl, ?_⟩
          rw [Units.val_pow_eq_pow_val, coe_unitOmega, (hm1 hr1).2, hw2]
        · refine ⟨1, Or.inl rfl, ?_⟩
          rw [Units.val_pow_eq_pow_val, coe_unitOmega, (hm2 hr2).2, hw1]
      obtain ⟨t, ht, hηj⟩ := hη_cases
      rw [hηj]
      set eps : ℝ := (1 : ℝ) - 2 * (k0 : ℝ)
      set a : ℝ := (1 : ℝ) - (k1 : ℝ)
      set b : ℝ := (1 : ℝ) - (k2 : ℝ)
      have hre : ((((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
          (2 : ℂ) * ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
            (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * ((sm : ℂ) * Complex.I)) *
          (((-1 / 2 : ℝ) : ℂ) + ((t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I)) =
          (((eps - a - sm * t * b * Real.sqrt 3 : ℝ) : ℂ) +
            ((t * a * Real.sqrt 3 - sm * b : ℝ) : ℂ) * Complex.I) := by
        dsimp [eps, a, b]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hre, Complex.normSq_add_mul_I]
      have ht_sq : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
      have hsm_sq : sm ^ 2 = 1 := by rcases hsm with rfl | rfl <;> norm_num
      have heps_sq : eps ^ 2 = 1 := by rcases hk0_c with rfl | rfl <;> dsimp [eps] <;> norm_num
      have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsimp : (eps - a - sm * t * b * Real.sqrt 3) ^ 2 +
          (t * a * Real.sqrt 3 - sm * b) ^ 2 =
          1 - 2 * eps * a + 4 * (a ^ 2 + b ^ 2) - 2 * sm * t * eps * b * Real.sqrt 3 := by
        calc (eps - a - sm * t * b * Real.sqrt 3) ^ 2 + (t * a * Real.sqrt 3 - sm * b) ^ 2
            = eps ^ 2 - 2 * eps * a + a ^ 2 * (1 + t ^ 2 * Real.sqrt 3 ^ 2) +
                b ^ 2 * sm ^ 2 * (1 + t ^ 2 * Real.sqrt 3 ^ 2) -
                2 * sm * t * eps * b * Real.sqrt 3 := by ring
          _ = 1 - 2 * eps * a + 4 * (a ^ 2 + b ^ 2) - 2 * sm * t * eps * b * Real.sqrt 3 := by
            rw [heps_sq, ht_sq, hsm_sq, hrt3_sq]; ring
      rw [hsimp]
      have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hrt3_lt : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
      refine ⟨?_, ?_⟩
      · rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
          rcases hk0_c with rfl | rfl <;> rcases ht with rfl | rfl <;>
          rcases hsm with rfl | rfl <;> dsimp [eps, a, b] <;> norm_num <;> linarith
      · intro _ h
        rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
          rcases hk0_c with rfl | rfl <;> rcases ht with rfl | rfl <;>
          rcases hsm with rfl | rfl <;>
          (dsimp [eps, a, b] at h; norm_num at h; try norm_num; try linarith)
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 (Nat.dvd_of_mod_eq_zero hj0))).symm.le
    · rw [hA0_odd j hj1]; exact (hB0_bound j hj1).1
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      rw [hnorm_B, hnorm_A, hA0_odd 1 rfl] at h1
      obtain ⟨rfl, rfl⟩ := (hB0_bound 1 rfl).2 (by omega) h1
      have hk0_0 : k0 = 0 := by
        have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
        rcases hk0_c with rfl | rfl
        · rfl
        · exfalso
          have hd : satakeDet B0 = -satakeDet A0 := by
            unfold satakeDet SatakeParameter.eigenvalues
            rw [hB0_val]; dsimp [A0]
            simp only [Multiset.prod_add, Multiset.prod_zero, Multiset.prod_cons,
              Multiset.prod_singleton, one_mul]
            apply Units.ext
            simp only [Units.val_mul, Units.val_neg, Units.val_one]
            ring
          have h2z : ((satakeDet A0 : ℂˣ) : ℂ) = -((satakeDet A0 : ℂˣ) : ℂ) := by
            simpa using congrArg Units.val (hdet0.symm.trans hd)
          exact (satakeDet A0).ne_zero (by linear_combination h2z / 2)
      subst hk0_0
      have hB0_eq_A0 : B0 = A0 := Subtype.ext hB0_val
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

/-- Induced `SatakeParameter` at a degree-6 inert place in the `AGL_1(𝔽_7)` quadratic family
(`p = 7, d = 6, m = 2, ξ = -1`): `u0`-twist of `{1, i, -i, i ω, -i ω, i ω², -i ω²}`. -/
def agl1SevenQuadraticInertSatake (u0 : ℂˣ) : SatakeParameter 7 :=
  SatakeParameter.twist u0
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitI + Multiset.replicate 1 (-unitI)) +
      (Multiset.replicate 1 (unitI * unitOmega) + Multiset.replicate 1 (-(unitI * unitOmega))) +
      (Multiset.replicate 1 (unitI * unitOmega ^ 2) +
        Multiset.replicate 1 (-(unitI * unitOmega ^ 2))),
      by simp⟩

/-- **`AGL_1(𝔽_7)` quadratic (`p = 7, d = 6, m = 2, ξ = -1`) `SatakeParameter` dominance and
rigidity** along the quadratic step `K_1 → F` (`ℓ = 2`, where `K_1 = K^{C_3}` has `[K_1 : F] = 2`
and `[K : K_1] = 3`). -/
theorem agl1SevenQuadratic_satake_dominance_and_rigidity
    (u0 : ℂˣ) (hu0 : ‖(u0 : ℂ)‖ = 1) (B : SatakeParameter 7)
    (hpow : B.pow 2 = (agl1SevenQuadraticInertSatake u0).pow 2)
    (hdet : satakeDet B = satakeDet (agl1SevenQuadraticInertSatake u0)) :
    (∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (agl1SevenQuadraticInertSatake u0) j‖ ^ 2 ≤
        ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace B j‖ ^ 2 =
          ‖satakePowerTrace (agl1SevenQuadraticInertSatake u0) j‖ ^ 2) ↔
        B = agl1SevenQuadraticInertSatake u0) := by
  let A0 : SatakeParameter 7 :=
    ⟨Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitI + Multiset.replicate 1 (-unitI)) +
      (Multiset.replicate 1 (unitI * unitOmega) + Multiset.replicate 1 (-(unitI * unitOmega))) +
      (Multiset.replicate 1 (unitI * unitOmega ^ 2) +
        Multiset.replicate 1 (-(unitI * unitOmega ^ 2))),
      by simp⟩
  have hA_eq : agl1SevenQuadraticInertSatake u0 = A0.twist u0 := rfl
  let B0 := B.twist u0⁻¹
  have hu0_inv : ‖((u0⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hu0]
  have hpow0 : B0.pow 2 = A0.pow 2 := by
    dsimp [B0]; rw [twist_pow, hpow, hA_eq, twist_pow, twist_twist]; simp [twist_one]
  have hdet0 : satakeDet B0 = satakeDet A0 := by
    dsimp [B0]
    rw [satakeDet_twist, hdet, hA_eq, satakeDet_twist, ← mul_assoc, ← mul_pow, inv_mul_cancel,
      one_pow, one_mul]
  have hiw_sq : (unitI * unitOmega) ^ 2 = -(unitOmega ^ 2) := by
    rw [mul_pow, unitI_sq]; simp
  have hiw2_sq : (unitI * unitOmega ^ 2) ^ 2 = -unitOmega := by
    have h4 : (unitOmega ^ 2) ^ 2 = unitOmega := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, unitOmega_cube, one_mul, pow_one]
    rw [mul_pow, unitI_sq, h4]; simp
  have h1_ne_nw2 : (1 : ℂˣ) ≠ -(unitOmega ^ 2) := fun h => by
    have him := congrArg Complex.im (congrArg Units.val h)
    simp only [Units.val_one, Complex.one_im, Units.val_neg, Complex.neg_im,
      Units.val_pow_eq_pow_val, coe_unitOmega, omegaComplex_sq_re_im.2, neg_neg] at him
    exact sqrt_three_ne_zero (by linarith)
  have h1_ne_nw : (1 : ℂˣ) ≠ -unitOmega := fun h => by
    have him := congrArg Complex.im (congrArg Units.val h)
    simp only [Units.val_one, Complex.one_im, Units.val_neg, Complex.neg_im,
      coe_unitOmega, omegaComplex_re_im.2] at him
    exact sqrt_three_ne_zero (by linarith)
  have hn1_ne_nw2 : (-1 : ℂˣ) ≠ -(unitOmega ^ 2) := fun h =>
    unitOmega_sq_ne_one (neg_inj.mp h).symm
  have hn1_ne_nw : (-1 : ℂˣ) ≠ -unitOmega := fun h =>
    unitOmega_ne_one (neg_inj.mp h).symm
  have hnw2_ne_nw : -(unitOmega ^ 2) ≠ -unitOmega := fun h =>
    unitOmega_ne_unitOmega_sq (neg_inj.mp h).symm
  have hA0_sq : A0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 (-1 : ℂˣ) +
        Multiset.replicate 2 (-(unitOmega ^ 2)) + Multiset.replicate 2 (-unitOmega) := by
    change (Multiset.replicate 1 (1 : ℂˣ) +
      (Multiset.replicate 1 unitI + Multiset.replicate 1 (-unitI)) +
      (Multiset.replicate 1 (unitI * unitOmega) + Multiset.replicate 1 (-(unitI * unitOmega))) +
      (Multiset.replicate 1 (unitI * unitOmega ^ 2) +
        Multiset.replicate 1 (-(unitI * unitOmega ^ 2)))).map (fun α : ℂˣ => α ^ 2) = _
    simp only [Multiset.map_add, Multiset.map_replicate, one_pow, neg_sq, unitI_sq,
      hiw_sq, hiw2_sq, ← Multiset.replicate_add]
  have hB0_sq : B0.1.map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 (1 : ℂˣ) + Multiset.replicate 2 (-1 : ℂˣ) +
        Multiset.replicate 2 (-(unitOmega ^ 2)) + Multiset.replicate 2 (-unitOmega) :=
    (congrArg Subtype.val hpow0).trans hA0_sq
  obtain ⟨hsplit, hf1, hf2, hf3, hf4⟩ :=
    multiset_split_four_fibers (fun α : ℂˣ => α ^ 2)
      neg_one_units_ne_one.symm h1_ne_nw2 h1_ne_nw hn1_ne_nw2 hn1_ne_nw hnw2_ne_nw hB0_sq
  have hf1' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = 1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 1 ((1 : ℂˣ) ^ 2) := by rw [one_pow]; exact hf1
  have hf2' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -1)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 (unitI ^ 2) := by rw [unitI_sq]; exact hf2
  have hf3' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -(unitOmega ^ 2))).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 ((unitI * unitOmega) ^ 2) := by rw [hiw_sq]; exact hf3
  have hf4' : (B0.1.filter (fun x : ℂˣ => x ^ 2 = -unitOmega)).map (fun α : ℂˣ => α ^ 2) =
      Multiset.replicate 2 ((unitI * unitOmega ^ 2) ^ 2) := by rw [hiw2_sq]; exact hf4
  obtain ⟨k0, hk0, hM0⟩ := multiset_sq_eq_replicate (1 : ℂˣ) hf1'
  obtain ⟨k1, hk1, hM1⟩ := multiset_sq_eq_replicate unitI hf2'
  obtain ⟨k2, hk2, hM2⟩ := multiset_sq_eq_replicate (unitI * unitOmega) hf3'
  obtain ⟨k3, hk3, hM3⟩ := multiset_sq_eq_replicate (unitI * unitOmega ^ 2) hf4'
  have hB0_val : B0.1 =
      (Multiset.replicate (1 - k0) (1 : ℂˣ) + Multiset.replicate k0 (-1 : ℂˣ)) +
      (Multiset.replicate (2 - k1) unitI + Multiset.replicate k1 (-unitI)) +
      (Multiset.replicate (2 - k2) (unitI * unitOmega) +
        Multiset.replicate k2 (-(unitI * unitOmega))) +
      (Multiset.replicate (2 - k3) (unitI * unitOmega ^ 2) +
        Multiset.replicate k3 (-(unitI * unitOmega ^ 2))) :=
    hsplit.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) hM0 hM1) hM2) hM3)
  have hnorm_B : ∀ j, ‖satakePowerTrace B j‖ = ‖satakePowerTrace B0 j‖ := fun j =>
    (norm_satakePowerTrace_twist u0⁻¹ hu0_inv B j).symm
  have hnorm_A : ∀ j, ‖satakePowerTrace (agl1SevenQuadraticInertSatake u0) j‖ =
      ‖satakePowerTrace A0 j‖ := fun j => by
    rw [hA_eq]; exact norm_satakePowerTrace_twist u0 hu0 A0 j
  have htr_odd : ∀ (c0 c1 c2 c3 j : ℕ),
      c0 ≤ 1 → c1 ≤ 2 → c2 ≤ 2 → c3 ≤ 2 → j % 2 = 1 →
      powerTrace (((((Multiset.replicate (1 - c0) (1 : ℂˣ) + Multiset.replicate c0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - c1) unitI + Multiset.replicate c1 (-unitI)) +
        (Multiset.replicate (2 - c2) (unitI * unitOmega) +
          Multiset.replicate c2 (-(unitI * unitOmega))) +
        (Multiset.replicate (2 - c3) (unitI * unitOmega ^ 2) +
          Multiset.replicate c3 (-(unitI * unitOmega ^ 2)))))).map Units.val) j =
        (((1 : ℤ) - 2 * (c0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * Complex.I ^ j *
          ((((1 : ℤ) - (c1 : ℤ) : ℤ) : ℂ) +
            (((1 : ℤ) - (c2 : ℤ) : ℤ) : ℂ) * omegaComplex ^ j +
            (((1 : ℤ) - (c3 : ℤ) : ℤ) : ℂ) * (omegaComplex ^ 2) ^ j) := by
    intro c0 c1 c2 c3 j hc0 hc1 hc2 hc3 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have hneg : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hnegz : ∀ z : ℂ, (-z) ^ (2 * m + 1) = - (z ^ (2 * m + 1)) := fun z => by
      rw [neg_eq_neg_one_mul, mul_pow, hneg, neg_one_mul]
    simp only [Multiset.map_add, powerTrace_add, powerTrace_replicate_unit,
      Units.val_one, Units.val_neg, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_unitI, coe_unitOmega, one_pow, hneg, hnegz, mul_pow,
      Nat.cast_sub hc0, Nat.cast_sub hc1, Nat.cast_sub hc2, Nat.cast_sub hc3]
    push_cast; ring
  have hA0_odd : ∀ j, j % 2 = 1 → ‖satakePowerTrace A0 j‖ ^ 2 = 1 := by
    intro j hj
    have h := htr_odd 0 1 1 1 j (by omega) (by omega) (by omega) (by omega) hj
    change ‖powerTrace (((((Multiset.replicate (1 - 0) (1 : ℂˣ) + Multiset.replicate 0 (-1 : ℂˣ)) +
        (Multiset.replicate (2 - 1) unitI + Multiset.replicate 1 (-unitI)) +
        (Multiset.replicate (2 - 1) (unitI * unitOmega) +
          Multiset.replicate 1 (-(unitI * unitOmega))) +
        (Multiset.replicate (2 - 1) (unitI * unitOmega ^ 2) +
          Multiset.replicate 1 (-(unitI * unitOmega ^ 2)))))).map Units.val) j‖ ^ 2 = 1
    rw [h]; norm_num
  have hB0_bound : ∀ j, j % 2 = 1 →
      1 ≤ ‖satakePowerTrace B0 j‖ ^ 2 ∧
        (j % 3 = 0 → ‖satakePowerTrace B0 j‖ ^ 2 = 1 → k1 + k2 + k3 = 3) ∧
        (j % 3 ≠ 0 → ‖satakePowerTrace B0 j‖ ^ 2 = 1 → k1 = k3 ∧ k2 = k3) := by
    intro j hj
    rw [← Complex.normSq_eq_norm_sq]
    have htr : satakePowerTrace B0 j =
        (((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
        (2 : ℂ) * Complex.I ^ j *
          ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
            (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) * omegaComplex ^ j +
            (((1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (omegaComplex ^ 2) ^ j) := by
      change powerTrace (B0.1.map Units.val) j = _
      rw [hB0_val]; exact htr_odd k0 k1 k2 k3 j hk0 hk1 hk2 hk3 hj
    rw [htr]
    obtain ⟨_, _, sm, _, _, hsm, hIj, _⟩ := zeta8_odd_pow_signs j hj
    rw [hIj]
    have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
    have hk1_c : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 := by omega
    have hk2_c : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by omega
    have hk3_c : k3 = 0 ∨ k3 = 1 ∨ k3 = 2 := by omega
    obtain ⟨hm0, hm1, hm2⟩ := unitOmega_pow_mod3 j
    by_cases hj3 : j % 3 = 0
    · rw [(hm0 hj3).1, (hm0 hj3).2, mul_one, mul_one]
      have hre : ((((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
          (2 : ℂ) * ((sm : ℂ) * Complex.I) *
            ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) + (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) +
              (((1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ))) =
          ((((1 : ℝ) - 2 * (k0 : ℝ) : ℝ) : ℂ) +
            ((2 * sm * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ))) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hre, Complex.normSq_add_mul_I]
      have hk0_sq : ((1 : ℝ) - 2 * (k0 : ℝ)) ^ 2 = 1 := by
        rcases hk0_c with rfl | rfl <;> norm_num
      have hsm_sq : sm ^ 2 = 1 := by rcases hsm with rfl | rfl <;> norm_num
      have hmod0_rw : ((1 : ℝ) - 2 * (k0 : ℝ)) ^ 2 +
          (2 * sm * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ)))) ^ 2 =
          1 + 4 * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ))) ^ 2 := by
        calc ((1 : ℝ) - 2 * (k0 : ℝ)) ^ 2 +
              (2 * sm * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ)))) ^ 2
            = ((1 : ℝ) - 2 * (k0 : ℝ)) ^ 2 +
              4 * sm ^ 2 * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ))) ^ 2 := by ring
          _ = 1 + 4 * (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ))) ^ 2 := by
            rw [hk0_sq, hsm_sq]; ring
      rw [hmod0_rw]
      refine ⟨by nlinarith [sq_nonneg (3 - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ)))], ?_,
        fun h => absurd hj3 h⟩
      intro _ h
      have hdiff0 : (3 : ℝ) - ((k1 : ℝ) + (k2 : ℝ) + (k3 : ℝ)) = 0 := by nlinarith
      have hsum_r : ((k1 + k2 + k3 : ℕ) : ℝ) = (3 : ℕ) := by push_cast; linarith
      exact Nat.cast_injective hsum_r
    · have hw_cases : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
          omegaComplex ^ j =
            ((-1 / 2 : ℝ) : ℂ) + ((t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I ∧
          (omegaComplex ^ 2) ^ j =
            ((-1 / 2 : ℝ) : ℂ) + ((-t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
        have hrem : j % 3 = 1 ∨ j % 3 = 2 := by omega
        have hw1 : omegaComplex =
            ((-1 / 2 : ℝ) : ℂ) + ((1 * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [omegaComplex_re_im.1, omegaComplex_re_im.2]
        have hw2 : omegaComplex ^ 2 =
            ((-1 / 2 : ℝ) : ℂ) + ((-1 * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [omegaComplex_sq_re_im.1, omegaComplex_sq_re_im.2]
        rcases hrem with hr1 | hr2
        · refine ⟨1, Or.inl rfl, (hm1 hr1).1.trans hw1, ?_⟩
          simpa using (hm1 hr1).2.trans hw2
        · refine ⟨-1, Or.inr rfl, (hm2 hr2).1.trans hw2, ?_⟩
          simpa using (hm2 hr2).2.trans hw1
      obtain ⟨t, ht, hwj1, hwj2⟩ := hw_cases
      rw [hwj1, hwj2]
      set eps : ℝ := (1 : ℝ) - 2 * (k0 : ℝ)
      set x : ℝ := (k3 : ℝ) - (k1 : ℝ)
      set y : ℝ := (k3 : ℝ) - (k2 : ℝ)
      have hre : ((((1 : ℤ) - 2 * (k0 : ℤ) : ℤ) : ℂ) +
          (2 : ℂ) * ((sm : ℂ) * Complex.I) *
            ((((1 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) +
              (((1 : ℤ) - (k2 : ℤ) : ℤ) : ℂ) *
                (((-1 / 2 : ℝ) : ℂ) + ((t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I) +
              (((1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) *
                (((-1 / 2 : ℝ) : ℂ) + ((-t * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I))) =
          (((eps - sm * t * Real.sqrt 3 * y : ℝ) : ℂ) +
            ((sm * (2 * x - y) : ℝ) : ℂ) * Complex.I) := by
        dsimp [eps, x, y]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hre, Complex.normSq_add_mul_I]
      have ht_sq : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
      have hsm_sq : sm ^ 2 = 1 := by rcases hsm with rfl | rfl <;> norm_num
      have heps_sq : eps ^ 2 = 1 := by rcases hk0_c with rfl | rfl <;> dsimp [eps] <;> norm_num
      have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsimp : (eps - sm * t * Real.sqrt 3 * y) ^ 2 + (sm * (2 * x - y)) ^ 2 =
          1 + 4 * (x ^ 2 - x * y + y ^ 2) - 2 * sm * t * eps * Real.sqrt 3 * y := by
        calc (eps - sm * t * Real.sqrt 3 * y) ^ 2 + (sm * (2 * x - y)) ^ 2
            = eps ^ 2 + sm ^ 2 * (2 * x - y) ^ 2 +
                sm ^ 2 * t ^ 2 * Real.sqrt 3 ^ 2 * y ^ 2 -
                2 * sm * t * eps * Real.sqrt 3 * y := by ring
          _ = 1 + 4 * (x ^ 2 - x * y + y ^ 2) - 2 * sm * t * eps * Real.sqrt 3 * y := by
            rw [heps_sq, hsm_sq, ht_sq, hrt3_sq]; ring
      rw [hsimp]
      have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hrt3_lt : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
      set q : ℝ := sm * t * eps
      have hq : q = 1 ∨ q = -1 := sq_eq_one_iff.mp (by
        calc q ^ 2 = sm ^ 2 * t ^ 2 * eps ^ 2 := by dsimp [q]; ring
          _ = 1 := by rw [hsm_sq, ht_sq, heps_sq]; ring)
      have hq_rw : 1 + 4 * (x ^ 2 - x * y + y ^ 2) - 2 * sm * t * eps * Real.sqrt 3 * y =
          1 + (2 * x - y) ^ 2 + (3 * y ^ 2 - 2 * q * Real.sqrt 3 * y) := by
        dsimp [q]; ring
      rw [hq_rw]
      refine ⟨?_, fun h => absurd h hj3, ?_⟩
      · rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
          rcases hk3_c with rfl | rfl | rfl <;> rcases hq with hq' | hq' <;>
          rw [hq'] <;> dsimp [x, y] <;> norm_num <;> linarith
      · intro _ h
        rcases hk1_c with rfl | rfl | rfl <;> rcases hk2_c with rfl | rfl | rfl <;>
          rcases hk3_c with rfl | rfl | rfl <;> rcases hq with hq' | hq' <;>
          (rw [hq'] at h; dsimp [x, y] at h; norm_num at h; try norm_num; try linarith)
  constructor
  · intro j _
    rw [hnorm_B, hnorm_A]
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · exact (congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (satakePowerTrace_eq_of_pow_eq_of_dvd hpow0 (Nat.dvd_of_mod_eq_zero hj0))).symm.le
    · rw [hA0_odd j hj1]; exact (hB0_bound j hj1).1
  · constructor
    · intro hall
      have h1 := hall 1 le_rfl
      have h3 := hall 3 (by omega)
      rw [hnorm_B, hnorm_A, hA0_odd 1 rfl] at h1
      rw [hnorm_B, hnorm_A, hA0_odd 3 rfl] at h3
      obtain ⟨hk13, hk23⟩ := (hB0_bound 1 rfl).2.2 (by omega) h1
      have hsum3 := (hB0_bound 3 rfl).2.1 rfl h3
      have hk_eq : k1 = 1 ∧ k2 = 1 ∧ k3 = 1 := by omega
      rcases hk_eq with ⟨rfl, rfl, rfl⟩
      have hk0_0 : k0 = 0 := by
        have hk0_c : k0 = 0 ∨ k0 = 1 := by omega
        rcases hk0_c with rfl | rfl
        · rfl
        · exfalso
          have hd : satakeDet B0 = -satakeDet A0 := by
            unfold satakeDet SatakeParameter.eigenvalues
            rw [hB0_val]; dsimp [A0]
            simp only [Multiset.prod_add, Multiset.prod_zero, Multiset.prod_cons,
              Multiset.prod_singleton, one_mul]
            apply Units.ext
            simp only [Units.val_mul, Units.val_neg, Units.val_one]
            ring
          have h2z : ((satakeDet A0 : ℂˣ) : ℂ) = -((satakeDet A0 : ℂˣ) : ℂ) := by
            simpa using congrArg Units.val (hdet0.symm.trans hd)
          exact (satakeDet A0).ne_zero (by linear_combination h2z / 2)
      subst hk0_0
      have hB0_eq_A0 : B0 = A0 := Subtype.ext hB0_val
      apply twist_injective u0⁻¹
      simpa [B0, hA_eq, twist_twist, twist_one] using hB0_eq_A0
    · rintro rfl j _; rfl

end TruthMines.NonNormalPrimeAutomorphicInduction
