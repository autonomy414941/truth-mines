/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import TruthMines.Core.NumberTheory.Arith.Thesis.Local

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Archimedean Quasicharacters and Additive Characters

This module defines the normalized archimedean absolute values, the standard
unitary additive characters `ψ_ℝ` and `ψ_ℂ` (and their `Fˣ`-scalings), and the
canonical quasicharacters `η_{δ, t}` of `ℝˣ` and `χ_{n, t}` of `ℂˣ`, and proves
their complete classification following:

* A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §2.
* J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §3.2.

All quasicharacters are defined without principal-branch complex powers:
`χ_{n, t}(z) = (z / ‖z‖)^n * exp (2 * t * log ‖z‖)` is globally continuous and
multiplicative on `ℂˣ`.
-/

@[expose] public section

open scoped Topology ComplexConjugate

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### Unitarity predicates -/

/-- A multiplicative character `χ : G →* ℂˣ` is unitary if it takes values in the unit circle. -/
def IsUnitaryChar {G : Type*} [Group G] (χ : G →* ℂˣ) : Prop :=
  ∀ g : G, ‖(χ g : ℂ)‖ = 1

/-- An additive character `ψ : AddChar A ℂ` is unitary if it takes values in the unit circle. -/
def IsUnitaryAddChar {A : Type*} [AddCommGroup A] (ψ : AddChar A ℂ) : Prop :=
  ∀ x : A, ‖ψ x‖ = 1

/-! ### Standard additive characters `ψ_ℝ`, `ψ_ℂ`, and their scalings -/

/-- The scaled additive character `ψ_{ℝ, a}(x) = ψ_ℝ(a x)` for `a ∈ ℝˣ`, built directly
on `TruthMines.Core.NumberTheory.Arith.Thesis.phase`. -/
noncomputable def psiRScale (a : ℝˣ) : AddChar ℝ ℂ where
  toFun x := TruthMines.Core.NumberTheory.Arith.Thesis.phase ((a : ℝ) * x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, AddChar.map_add_eq_mul]

@[simp] lemma psiRScale_apply (a : ℝˣ) (x : ℝ) :
    psiRScale a x = TruthMines.Core.NumberTheory.Arith.Thesis.phase ((a : ℝ) * x) := rfl

@[fun_prop] lemma continuous_psiRScale (a : ℝˣ) : Continuous (psiRScale a) := by
  change Continuous fun x : ℝ => TruthMines.Core.NumberTheory.Arith.Thesis.phase ((a : ℝ) * x)
  fun_prop

lemma isUnitaryAddChar_psiRScale (a : ℝˣ) : IsUnitaryAddChar (psiRScale a) :=
  fun x => TruthMines.Core.NumberTheory.Arith.Thesis.norm_phase ((a : ℝ) * x)

lemma psiRScale_ne_one (a : ℝˣ) : psiRScale a ≠ 1 := by
  intro h
  have := congrArg (fun ψ : AddChar ℝ ℂ => ψ ((4 * (a : ℝ))⁻¹)) h
  simp only [psiRScale_apply, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def,
    AddChar.one_apply] at this
  have harg : ((2 * Real.pi * ((a : ℝ) * (4 * (a : ℝ))⁻¹) : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I := by
    have ha : (a : ℝ) ≠ 0 := a.ne_zero
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I] at this
  have hI : Complex.I.im = (1 : ℂ).im := congrArg Complex.im this
  norm_num at hI

/-- The standard additive character `ψ_ℂ(z) = ψ_ℝ(Tr_{ℂ/ℝ}(z)) = e^{4πi Re(z)}` of `ℂ`,
built directly on `TruthMines.Core.NumberTheory.Arith.Thesis.phase`. -/
noncomputable def psiC : AddChar ℂ ℂ where
  toFun z := TruthMines.Core.NumberTheory.Arith.Thesis.phase (2 * z.re)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by simp [mul_add, AddChar.map_add_eq_mul]

lemma psiC_apply (z : ℂ) :
    psiC z = TruthMines.Core.NumberTheory.Arith.Thesis.phase (2 * z.re) := rfl

lemma psiC_eq_trace (z : ℂ) : psiC z = Complex.exp (2 * Real.pi * Complex.I * (z + conj z)) := by
  rw [psiC_apply, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
  congr 1
  have htr : z + conj z = (2 * z.re : ℝ) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [htr]; push_cast; ring

@[fun_prop] lemma continuous_psiC : Continuous psiC := by
  change Continuous fun z : ℂ => TruthMines.Core.NumberTheory.Arith.Thesis.phase (2 * z.re)
  fun_prop

lemma norm_psiC (z : ℂ) : ‖psiC z‖ = 1 :=
  TruthMines.Core.NumberTheory.Arith.Thesis.norm_phase _

lemma isUnitaryAddChar_psiC : IsUnitaryAddChar psiC := norm_psiC

lemma psiC_ne_zero (z : ℂ) : psiC z ≠ 0 :=
  TruthMines.Core.NumberTheory.Arith.Thesis.phase_ne_zero _

/-- The scaled additive character `ψ_{ℂ, a}(z) = ψ_ℂ(a z)` for `a ∈ ℂˣ`. -/
noncomputable def psiCScale (a : ℂˣ) : AddChar ℂ ℂ where
  toFun z := psiC ((a : ℂ) * z)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by rw [mul_add, AddChar.map_add_eq_mul]

@[simp] lemma psiCScale_apply (a : ℂˣ) (z : ℂ) : psiCScale a z = psiC ((a : ℂ) * z) := rfl

@[fun_prop] lemma continuous_psiCScale (a : ℂˣ) : Continuous (psiCScale a) := by
  change Continuous fun z : ℂ => psiC ((a : ℂ) * z)
  fun_prop

lemma isUnitaryAddChar_psiCScale (a : ℂˣ) : IsUnitaryAddChar (psiCScale a) :=
  fun z => norm_psiC ((a : ℂ) * z)

lemma psiCScale_ne_one (a : ℂˣ) : psiCScale a ≠ 1 := by
  intro h
  have := congrArg (fun ψ : AddChar ℂ ℂ => ψ ((8 : ℂ)⁻¹ * (a : ℂ)⁻¹)) h
  simp only [psiCScale_apply, psiC_apply,
    TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, AddChar.one_apply] at this
  have hmul : (a : ℂ) * ((8 : ℂ)⁻¹ * (a : ℂ)⁻¹) = (8 : ℂ)⁻¹ := by
    have ha : (a : ℂ) ≠ 0 := a.ne_zero
    field_simp
  rw [hmul] at this
  have hre : ((8 : ℂ)⁻¹).re = (8 : ℝ)⁻¹ := by norm_num
  rw [hre] at this
  have harg : ((2 * Real.pi * (2 * (8 : ℝ)⁻¹) : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I] at this
  have hI : Complex.I.im = (1 : ℂ).im := congrArg Complex.im this
  norm_num at hI

/-! ### Continuous homomorphisms `(ℝ, +) → (ℂˣ, ·)` -/

private lemma log_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z * w) = Complex.log z + Complex.log w := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hzw0 : z * w ≠ 0 := mul_ne_zero hz0 hw0
  have hexp : Complex.exp (Complex.log (z * w)) = Complex.exp (Complex.log z + Complex.log w) := by
    rw [Complex.exp_add, Complex.exp_log hzw0, Complex.exp_log hz0, Complex.exp_log hw0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : (z * w).arg = z.arg + w.arg + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.log_im] using this
  have harg_z : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg_w : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hlo : -Real.pi < (z * w).arg := Complex.neg_pi_lt_arg _
  have hhi : (z * w).arg ≤ Real.pi := Complex.arg_le_pi _
  rw [abs_lt] at harg_z harg_w
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : -1 < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  simpa [hk0] using hk

private lemma log_pow_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ∀ {n : ℕ}, 0 < n → (∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < (z ^ k).re) →
      Complex.log (z ^ n) = (n : ℂ) * Complex.log z
  | 0, hn, _ => (lt_irrefl 0 hn).elim
  | 1, _, _ => by simp
  | n + 2, _, hall => by
    have hprev := log_pow_of_re_pos hz (Nat.succ_pos n) (fun k hk1 hk2 => hall k hk1 (by omega))
    have hpos1 : 0 < (z ^ (n + 1)).re := hall (n + 1) (by omega) (by omega)
    rw [pow_succ, log_mul_of_re_pos hpos1 hz, hprev]
    push_cast; ring

/-- Every continuous group homomorphism `g : ℝ → ℂˣ` is of the form `u ↦ exp(c u)` for a
unique `c : ℂ` (standard classification of continuous characters `(ℝ, +) → ℂˣ`). -/
theorem existsUnique_exp_of_continuous_addToUnits (g : ℝ → ℂ)
    (h0 : g 0 = 1) (hadd : ∀ u v : ℝ, g (u + v) = g u * g v) (hcont : Continuous g) :
    ∃! c : ℂ, ∀ u : ℝ, g u = Complex.exp (c * u) := by
  have hne : ∀ u : ℝ, g u ≠ 0 := fun u => by
    intro hu
    have : g 0 = 0 := by rw [show (0 : ℝ) = u + (-u) by ring, hadd, hu, zero_mul]
    exact one_ne_zero (h0.symm.trans this)
  have hmul_nat : ∀ (n : ℕ) (u : ℝ), g (n * u) = g u ^ n := by
    intro n u
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * u = (n : ℝ) * u + u by push_cast; ring, hadd, ih, pow_succ]
  have hopen : IsOpen {u : ℝ | 0 < (g u).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hcont)
  have hmem0 : (0 : ℝ) ∈ {u : ℝ | 0 < (g u).re} := by simp [h0]
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  have hre_pos : ∀ u : ℝ, |u| < δ → 0 < (g u).re := fun u hu =>
    hball (by simpa [Real.dist_eq] using hu)
  have hscale : ∀ (u : ℝ) (N M : ℕ), 0 < N → 0 < M → |u| / N < δ → |u| / M < δ →
      (N : ℂ) * Complex.log (g (u / N)) = (M : ℂ) * Complex.log (g (u / M)) := by
    intro u N M hN hM hNu hMu
    have hstep : ∀ (A B : ℕ), 0 < A → 0 < B → |u| / A < δ →
        (A : ℂ) * Complex.log (g (u / A)) = (A * B : ℂ) * Complex.log (g (u / (A * B))) := by
      intro A B hA hB hAu
      have hpow : g (u / A) = g (u / (A * B)) ^ B := by
        rw [← hmul_nat]
        congr 1
        have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
        field_simp
      rw [hpow, log_pow_of_re_pos]
      · ring
      · apply hre_pos
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ) * B)]
        have : |u| / ((A : ℝ) * B) ≤ |u| / A := by
          apply div_le_div_of_nonneg_left (abs_nonneg u) (Nat.cast_pos.mpr hA)
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          nlinarith
        linarith
      · exact hB
      · intro k hk1 hk2
        rw [← hmul_nat]
        apply hre_pos
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ) * B)]
        have hle : (k : ℝ) * (|u| / ((A : ℝ) * B)) ≤ |u| / A := by
          have hkB : (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk2
          have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
          have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
          calc (k : ℝ) * (|u| / ((A : ℝ) * B))
              ≤ (B : ℝ) * (|u| / ((A : ℝ) * B)) := by gcongr
            _ = |u| / A := by field_simp
        linarith
    have h1 := hstep N M hN hM hNu
    have h2 := hstep M N hM hN hMu
    rw [show (N * M : ℂ) = (M * N : ℂ) by ring,
      show (N : ℝ) * M = (M : ℝ) * N by ring] at h1
    exact h1.trans h2.symm
  let chooseN (u : ℝ) : ℕ := ⌈|u| / δ⌉₊ + 1
  have hchooseN_pos : ∀ u : ℝ, 0 < chooseN u := fun _ => Nat.succ_pos _
  have hchooseN_lt : ∀ u : ℝ, |u| / chooseN u < δ := by
    intro u
    have hN : |u| / δ < (chooseN u : ℝ) := by
      have : |u| / δ ≤ (⌈|u| / δ⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [chooseN]; linarith
    have hpos : (0 : ℝ) < chooseN u := Nat.cast_pos.mpr (hchooseN_pos u)
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hδpos] at hN
    linarith
  let h : ℝ → ℂ := fun u => (chooseN u : ℂ) * Complex.log (g (u / chooseN u))
  have hh_eq : ∀ (u : ℝ) (N : ℕ), 0 < N → |u| / N < δ →
      h u = (N : ℂ) * Complex.log (g (u / N)) := fun u N hN hNu =>
    hscale u (chooseN u) N (hchooseN_pos u) hN (hchooseN_lt u) hNu
  have hh_add : ∀ u v : ℝ, h (u + v) = h u + h v := by
    intro u v
    let N : ℕ := chooseN u + chooseN v + chooseN (u + v)
    have hN : 0 < N := by
      have := hchooseN_pos u
      exact Nat.lt_of_lt_of_le this (by simp only [N]; omega)
    have hlt_of_le : ∀ w : ℝ, chooseN w ≤ N → |w| / N < δ := fun w hw => by
      have h1 : |w| / N ≤ |w| / chooseN w :=
        div_le_div_of_nonneg_left (abs_nonneg w) (Nat.cast_pos.mpr (hchooseN_pos w))
          (by exact_mod_cast hw)
      exact h1.trans_lt (hchooseN_lt w)
    have huN : |u| / N < δ := hlt_of_le u (by simp only [N]; omega)
    have hvN : |v| / N < δ := hlt_of_le v (by simp only [N]; omega)
    have huvN : |u + v| / N < δ := hlt_of_le (u + v) (by simp only [N]; omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [hh_eq (u + v) N hN huvN, hh_eq u N hN huN, hh_eq v N hN hvN,
      show (u + v) / (N : ℝ) = u / (N : ℝ) + v / (N : ℝ) by ring, hadd,
      log_mul_of_re_pos (hre_pos _ (by rwa [abs_div, abs_of_pos hNpos]))
                        (hre_pos _ (by rwa [abs_div, abs_of_pos hNpos]))]
    ring
  have hh_cont0 : ContinuousAt h 0 := by
    have hlocal : h =ᶠ[𝓝 0] fun u => Complex.log (g u) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with u hu
      have hu' : |u| < δ := by simpa [Real.dist_eq] using hu
      simpa using hh_eq u 1 Nat.one_pos (by simpa using hu')
    rw [continuousAt_congr hlocal]
    have hlog_cont : ContinuousAt Complex.log 1 :=
      (Complex.hasDerivAt_log (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))).continuousAt
    exact (by simpa [h0] using hlog_cont : ContinuousAt Complex.log (g 0)).comp hcont.continuousAt
  let hHom : ℝ →+ ℂ :=
    { toFun := h
      map_zero' := by simp [h, h0]
      map_add' := hh_add }
  have hh_cont : Continuous hHom := continuous_of_continuousAt_zero hHom hh_cont0
  let hLin : ℝ →ₗ[ℝ] ℂ := hHom.toRealLinearMap hh_cont
  let c : ℂ := h 1
  have hh_formula : ∀ u : ℝ, h u = c * u := by
    intro u
    have := hLin.map_smul u (1 : ℝ)
    simp only [smul_eq_mul, mul_one, Complex.real_smul] at this
    change h u = (u : ℂ) * c at this
    rw [this, mul_comm]
  have hrep : ∀ u : ℝ, g u = Complex.exp (c * u) := by
    intro u
    rw [← hh_formula u]
    change g u = Complex.exp ((chooseN u : ℂ) * Complex.log (g (u / chooseN u)))
    rw [Complex.exp_nat_mul, Complex.exp_log (hne _), ← hmul_nat]
    congr 1
    have hN : (chooseN u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hchooseN_pos u).ne'
    field_simp
  refine ⟨c, hrep, ?_⟩
  intro c' hc'
  have heq : (fun u : ℝ => Complex.exp (c' * u)) = (fun u : ℝ => Complex.exp (c * u)) :=
    funext fun u => (hc' u).symm.trans (hrep u)
  have hd1 : HasDerivAt (fun u : ℝ => Complex.exp (c' * u)) c' 0 := by
    have h1 : HasDerivAt (fun u : ℝ => c' * (u : ℂ)) c' 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c'
    simpa using h1.cexp
  have hd2 : HasDerivAt (fun u : ℝ => Complex.exp (c * u)) c 0 := by
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
    simpa using h1.cexp
  rw [heq] at hd1
  exact hd1.unique hd2

/-! ### Quasicharacters of `ℝˣ` -/

/-- Sign of a real number valued in `ℂ`: `-1` for `x < 0` and `1` for `0 ≤ x`. -/
noncomputable def signC (x : ℝ) : ℂ := if x < 0 then -1 else 1

@[simp] lemma signC_one : signC 1 = 1 := by simp [signC]

@[simp] lemma signC_neg_one : signC (-1) = -1 := by simp [signC]

lemma signC_sq (x : ℝ) : signC x ^ 2 = 1 := by
  unfold signC; split_ifs <;> norm_num

lemma signC_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signC (x * y) = signC x * signC y := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [signC, hx, hy, not_lt.mpr (mul_pos_of_neg_of_neg hx hy).le]
  · simp [signC, hx, mul_neg_of_neg_of_pos hx hy, not_lt.mpr hy.le]
  · simp [signC, hy, mul_neg_of_pos_of_neg hx hy, not_lt.mpr hx.le]
  · simp [signC, not_lt.mpr hx.le, not_lt.mpr hy.le, not_lt.mpr (mul_pos hx hy).le]

lemma signC_inv {x : ℝ} (hx : x ≠ 0) : signC x⁻¹ = signC x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [signC, hx, inv_lt_zero.mpr hx]
  · simp [signC, not_lt.mpr hx.le, not_lt.mpr (inv_pos.mpr hx).le]

lemma signC_ne_zero (x : ℝ) : signC x ≠ 0 := by
  unfold signC; split_ifs <;> norm_num

lemma signC_pow_zmod2_add (x : ℝ) (δ₁ δ₂ : ZMod 2) :
    signC x ^ δ₁.val * signC x ^ δ₂.val = signC x ^ (δ₁ + δ₂).val := by
  have hz : ∀ δ : ZMod 2, δ = 0 ∨ δ = 1 := fun δ => by
    have h := ZMod.val_lt δ
    rcases (by omega : δ.val = 0 ∨ δ.val = 1) with h0 | h1
    · left; exact (ZMod.val_eq_zero δ).mp h0
    · right; have := ZMod.natCast_zmod_val δ; rw [h1] at this; exact this.symm
  rcases hz δ₁ with rfl | rfl <;> rcases hz δ₂ with rfl | rfl
  · simp
  · simp
  · simp
  · simp only [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    simpa [sq] using signC_sq x

lemma norm_signC (x : ℝ) : ‖signC x‖ = 1 := by
  unfold signC; split_ifs <;> simp

lemma signC_eq_div_abs {x : ℝ} (hx : x ≠ 0) : signC x = (x : ℂ) / ((|x| : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [signC, hx, abs_of_neg hx, div_neg, div_self hx']
  · simp [signC, not_lt.mpr hx.le, abs_of_pos hx, div_self hx']

lemma continuous_signC_units : Continuous (fun x : ℝˣ => signC (x : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmem : {y : ℝˣ | (y : ℝ) < 0 ↔ (x : ℝ) < 0} ∈ 𝓝 x := by
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx
    · have ho : IsOpen {y : ℝˣ | (y : ℝ) < 0} := isOpen_lt Units.continuous_val continuous_const
      filter_upwards [ho.mem_nhds hx] with y hy
      simp [hx, hy]
    · have ho : IsOpen {y : ℝˣ | 0 < (y : ℝ)} := isOpen_lt continuous_const Units.continuous_val
      filter_upwards [ho.mem_nhds hx] with y hy
      simp [not_lt.mpr hx.le, not_lt.mpr hy.le]
  refine (continuousAt_const (y := signC (x : ℝ))).congr ?_
  filter_upwards [hmem] with y hy
  simp [signC, hy]

/-- The real quasicharacter `η_{δ, t}(x) = (sgn x)^δ |x|^t` as a homomorphism `ℝˣ →* ℂˣ`. -/
noncomputable def realChar (δ : ZMod 2) (t : ℂ) : ℝˣ →* ℂˣ where
  toFun x := Units.mk0 (signC (x : ℝ) ^ δ.val * Complex.exp (t * Real.log |(x : ℝ)|))
    (mul_ne_zero (pow_ne_zero _ (signC_ne_zero _)) (Complex.exp_ne_zero _))
  map_one' := by simp
  map_mul' x y := by
    ext
    simp only [Units.val_mul, Units.val_mk0, signC_mul x.ne_zero y.ne_zero, mul_pow,
      abs_mul, Real.log_mul (abs_ne_zero.mpr x.ne_zero) (abs_ne_zero.mpr y.ne_zero)]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring

@[simp] lemma realChar_coe (δ : ZMod 2) (t : ℂ) (x : ℝˣ) :
    (realChar δ t x : ℂ) = signC (x : ℝ) ^ δ.val * Complex.exp (t * Real.log |(x : ℝ)|) := rfl

lemma realChar_coe_eq_cpow (δ : ZMod 2) (t : ℂ) (x : ℝˣ) :
    (realChar δ t x : ℂ) = signC (x : ℝ) ^ δ.val * ((|(x : ℝ)| : ℝ) : ℂ) ^ t := by
  have hx : |(x : ℝ)| ≠ 0 := abs_ne_zero.mpr x.ne_zero
  rw [realChar_coe, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx)]
  congr 2
  rw [← Complex.ofReal_log (abs_nonneg _), mul_comm]

lemma continuous_realChar (δ : ZMod 2) (t : ℂ) : Continuous (realChar δ t) := by
  have hval : Continuous fun x : ℝˣ => (realChar δ t x : ℂ) := by
    change Continuous fun x : ℝˣ => signC (x : ℝ) ^ δ.val * Complex.exp (t * Real.log |(x : ℝ)|)
    refine (continuous_signC_units.pow _).mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    exact Complex.continuous_ofReal.comp
      ((continuous_abs.comp Units.continuous_val).log fun x => abs_ne_zero.mpr x.ne_zero)
  rw [Units.continuous_iff]
  refine ⟨hval, ?_⟩
  have hinv : (fun x : ℝˣ => (((realChar δ t x)⁻¹ : ℂˣ) : ℂ)) =
      fun x : ℝˣ => (realChar δ t x : ℂ)⁻¹ := rfl
  rw [hinv]
  exact hval.inv₀ fun x => (realChar δ t x).ne_zero

lemma norm_realChar (δ : ZMod 2) (t : ℂ) (x : ℝˣ) :
    ‖(realChar δ t x : ℂ)‖ = Real.exp (t.re * Real.log |(x : ℝ)|) := by
  rw [realChar_coe, norm_mul, norm_pow, norm_signC, one_pow, one_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

lemma realChar_unitary_iff (δ : ZMod 2) (t : ℂ) :
    IsUnitaryChar (realChar δ t) ↔ t.re = 0 := by
  constructor
  · intro h
    have := h (Units.mk0 (Real.exp 1) (Real.exp_ne_zero 1))
    rw [norm_realChar] at this
    simp [abs_of_pos (Real.exp_pos 1), Real.log_exp] at this
    exact this
  · intro ht x
    rw [norm_realChar, ht, zero_mul, Real.exp_zero]

private lemma zmod2_cases (δ : ZMod 2) : δ = 0 ∨ δ = 1 := by
  have h := ZMod.val_lt δ
  have hval : δ.val = 0 ∨ δ.val = 1 := by omega
  rcases hval with h0 | h1
  · left; exact (ZMod.val_eq_zero δ).mp h0
  · right
    have := ZMod.natCast_zmod_val δ
    rw [h1] at this; exact this.symm

/-- Complete classification of continuous quasicharacters of `ℝˣ` (Knapp 1994, §2; Tate 1979, §3.1). -/
theorem existsUnique_realChar_of_continuous (η : ℝˣ →* ℂˣ) (hη : Continuous η) :
    ∃! p : ZMod 2 × ℂ, η = realChar p.1 p.2 := by
  let g : ℝ → ℂ := fun u => (η (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)) : ℂ)
  have hg0 : g 0 = 1 := by simp [g]
  have hgadd : ∀ u v : ℝ, g (u + v) = g u * g v := by
    intro u v
    have hmul : Units.mk0 (Real.exp (u + v)) (Real.exp_ne_zero _) =
        Units.mk0 (Real.exp u) (Real.exp_ne_zero _) *
        Units.mk0 (Real.exp v) (Real.exp_ne_zero _) := by
      ext; simp [Real.exp_add]
    simp only [g, hmul, map_mul, Units.val_mul]
  have hgcont : Continuous g := by
    refine Units.continuous_val.comp (hη.comp ?_)
    rw [Units.continuous_iff]
    refine ⟨Real.continuous_exp, ?_⟩
    change Continuous fun u : ℝ => (Real.exp u)⁻¹
    exact Real.continuous_exp.inv₀ fun u => Real.exp_ne_zero u
  obtain ⟨t, ht, ht_uniq⟩ := existsUnique_exp_of_continuous_addToUnits g hg0 hgadd hgcont
  have hneg_sq : (η (-1) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  have hneg_cases : (η (-1) : ℂ) = 1 ∨ (η (-1) : ℂ) = -1 := sq_eq_one_iff.mp hneg_sq
  let δ : ZMod 2 := if (η (-1) : ℂ) = -1 then 1 else 0
  have hδ : (η (-1) : ℂ) = (-1 : ℂ) ^ δ.val := by
    rcases hneg_cases with h | h
    · have : (if (1 : ℂ) = -1 then (1 : ZMod 2) else 0) = 0 := by norm_num
      simp [δ, h, this]
    · simp [δ, h, ZMod.val_one]
  have heq : η = realChar δ t := by
    ext x
    rw [realChar_coe]
    have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
    let sgnU : ℝˣ := if (x : ℝ) < 0 then -1 else 1
    let posU : ℝˣ := Units.mk0 (Real.exp (Real.log |(x : ℝ)|)) (Real.exp_ne_zero _)
    have hsplit : x = sgnU * posU := by
      ext
      simp only [sgnU, posU, Units.val_mul, Units.val_mk0, Real.exp_log hx_pos]
      split_ifs with hlt
      · simp [abs_of_neg hlt]
      · simp [abs_of_pos (lt_of_le_of_ne (not_lt.mp hlt) x.ne_zero.symm)]
    have hleft : (η sgnU : ℂ) = signC (x : ℝ) ^ δ.val := by
      simp only [sgnU, signC]
      split_ifs with hlt
      · simpa using hδ
      · simp
    have hright : (η posU : ℂ) = Complex.exp (t * Real.log |(x : ℝ)|) := ht (Real.log |(x : ℝ)|)
    calc (η x : ℂ) = (η (sgnU * posU) : ℂ) := by rw [← hsplit]
      _ = (η sgnU : ℂ) * (η posU : ℂ) := by rw [map_mul, Units.val_mul]
      _ = signC (x : ℝ) ^ δ.val * Complex.exp (t * Real.log |(x : ℝ)|) := by rw [hleft, hright]
  refine ⟨(δ, t), heq, ?_⟩
  rintro ⟨δ', t'⟩ h'
  have hcomb : realChar δ' t' = realChar δ t := h'.symm.trans heq
  have ht' : t' = t := by
    apply ht_uniq
    intro u
    have h1 := congrArg (fun φ : ℝˣ →* ℂˣ => (φ (Units.mk0 (Real.exp u) (Real.exp_ne_zero u)) : ℂ)) hcomb
    simp only [realChar_coe, Units.val_mk0, abs_of_pos (Real.exp_pos u), Real.log_exp] at h1
    have hs : signC (Real.exp u) = 1 := by simp [signC, not_lt.mpr (Real.exp_pos u).le]
    rw [hs, one_pow, one_mul] at h1
    rw [one_pow, one_mul] at h1
    exact (ht u).trans h1.symm
  have hδ' : δ' = δ := by
    have h1 := congrArg (fun φ : ℝˣ →* ℂˣ => (φ (-1) : ℂ)) hcomb
    simp only [realChar_coe, Units.val_neg, Units.val_one, signC_neg_one, abs_neg, abs_one,
      Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1
    rcases zmod2_cases δ' with rfl | rfl <;> rcases zmod2_cases δ with hδ0 | hδ1
    · exact hδ0.symm
    · rw [hδ1, ZMod.val_zero, ZMod.val_one] at h1; norm_num at h1
    · rw [hδ0, ZMod.val_zero, ZMod.val_one] at h1; norm_num at h1
    · exact hδ1.symm
  exact Prod.ext hδ' ht'

lemma realChar_injective : Function.Injective (Function.uncurry realChar) := by
  rintro ⟨δ₁, t₁⟩ ⟨δ₂, t₂⟩ h
  have hu := existsUnique_realChar_of_continuous (realChar δ₁ t₁) (continuous_realChar δ₁ t₁)
  exact hu.unique rfl h

/-! ### Quasicharacters of `ℂˣ` -/

/-- The complex quasicharacter `χ_{n, t}(z) = (z / ‖z‖)^n |z|^{2t}` as a homomorphism `ℂˣ →* ℂˣ`,
defined globally without branch cuts. -/
noncomputable def complexChar (n : ℤ) (t : ℂ) : ℂˣ →* ℂˣ where
  toFun z := Units.mk0
    (((z : ℂ) / ‖(z : ℂ)‖) ^ n * Complex.exp (2 * t * Real.log ‖(z : ℂ)‖))
    (mul_ne_zero (zpow_ne_zero _ (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)))
      (Complex.exp_ne_zero _))
  map_one' := by simp
  map_mul' z w := by
    ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul]
    rw [show (z : ℂ) * w / ((‖(z : ℂ)‖ * ‖(w : ℂ)‖ : ℝ) : ℂ) =
        ((z : ℂ) / ‖(z : ℂ)‖) * ((w : ℂ) / ‖(w : ℂ)‖) by push_cast; ring,
      mul_zpow, Real.log_mul (norm_ne_zero_iff.mpr z.ne_zero) (norm_ne_zero_iff.mpr w.ne_zero)]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring

@[simp] lemma complexChar_coe (n : ℤ) (t : ℂ) (z : ℂˣ) :
    (complexChar n t z : ℂ) =
      ((z : ℂ) / ‖(z : ℂ)‖) ^ n * Complex.exp (2 * t * Real.log ‖(z : ℂ)‖) := rfl

lemma complexChar_coe_eq_cpow (n : ℤ) (t : ℂ) (z : ℂˣ) :
    (complexChar n t z : ℂ) = ((z : ℂ) / ‖(z : ℂ)‖) ^ n * ((Complex.normSq (z : ℂ) : ℝ) : ℂ) ^ t := by
  have hz : Complex.normSq (z : ℂ) ≠ 0 := (Complex.normSq_pos.mpr z.ne_zero).ne'
  rw [complexChar_coe, Complex.cpow_def_of_ne_zero (by exact_mod_cast hz)]
  congr 2
  rw [← Complex.ofReal_log (Complex.normSq_pos.mpr z.ne_zero).le, Complex.normSq_eq_norm_sq,
    Real.log_pow]
  push_cast; ring

lemma complexChar_star (n : ℤ) (t : ℂ) (z : ℂˣ) :
    complexChar n t (star z) = complexChar (-n) t z := by
  ext
  simp only [complexChar_coe]
  change (conj (z : ℂ) / ‖conj (z : ℂ)‖) ^ n * Complex.exp (2 * t * Real.log ‖conj (z : ℂ)‖) = _
  simp only [Complex.norm_conj]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hunit : conj (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ))⁻¹ := by
    have hmul : (conj (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = 1 := by
      rw [div_mul_div_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hunit, inv_zpow, zpow_neg]

lemma continuous_complexChar (n : ℤ) (t : ℂ) : Continuous (complexChar n t) := by
  have hcont_val : Continuous fun z : ℂˣ => (complexChar n t z : ℂ) := by
    change Continuous fun z : ℂˣ =>
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ n * Complex.exp (2 * t * Real.log ‖(z : ℂ)‖)
    refine Continuous.mul ?_ ?_
    · refine Continuous.zpow₀ ?_ n ?_
      · exact Units.continuous_val.div (Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val))
          fun z => by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero
      · intro z; left
        exact div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)
    · refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact (continuous_norm.comp Units.continuous_val).log fun z => norm_ne_zero_iff.mpr z.ne_zero
  rw [Units.continuous_iff]
  refine ⟨hcont_val, ?_⟩
  change Continuous fun z : ℂˣ => (complexChar n t z : ℂ)⁻¹
  exact hcont_val.inv₀ fun z => (complexChar n t z).ne_zero

lemma norm_complexChar (n : ℤ) (t : ℂ) (z : ℂˣ) :
    ‖(complexChar n t z : ℂ)‖ = Real.exp (2 * t.re * Real.log ‖(z : ℂ)‖) := by
  rw [complexChar_coe, norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr z.ne_zero), one_zpow, one_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

lemma complexChar_unitary_iff (n : ℤ) (t : ℂ) :
    IsUnitaryChar (complexChar n t) ↔ t.re = 0 := by
  constructor
  · intro h
    have := h (Units.mk0 (Complex.exp (1 / 2 : ℝ)) (Complex.exp_ne_zero _))
    rw [norm_complexChar] at this
    simp [Complex.norm_exp, Real.log_exp] at this
    linarith
  · intro ht z
    rw [norm_complexChar, ht, mul_zero, zero_mul, Real.exp_zero]

/-- Equivalence between `(n, t) ∈ ℤ × ℂ` and Hodge-type parameters `{(p, q) ∈ ℂ² | ∃ n : ℤ, p - q = n}`
with `p = t + n/2`, `q = t - n/2`. -/
noncomputable def hodgeParamEquiv : ℤ × ℂ ≃ {pq : ℂ × ℂ // ∃ n : ℤ, pq.1 - pq.2 = n} where
  toFun p := ⟨(p.2 + (p.1 : ℂ) / 2, p.2 - (p.1 : ℂ) / 2), p.1, by ring⟩
  invFun pq := (pq.2.choose, (pq.1.1 + pq.1.2) / 2)
  left_inv := fun ⟨n, t⟩ => by
    apply Prod.ext
    · have hex : ∃ m : ℤ, (t + (n : ℂ) / 2) - (t - (n : ℂ) / 2) = (m : ℂ) := ⟨n, by ring⟩
      have h : (t + (n : ℂ) / 2) - (t - (n : ℂ) / 2) = (hex.choose : ℂ) := hex.choose_spec
      have hc : (hex.choose : ℂ) = (n : ℂ) := by
        rw [← h]; ring
      exact Int.cast_injective hc
    · ring
  right_inv := fun ⟨⟨p, q⟩, h⟩ => by
    apply Subtype.ext
    have h' : p - q = (h.choose : ℂ) := h.choose_spec
    ext
    · dsimp; rw [← h']; ring
    · dsimp; rw [← h']; ring

lemma complexChar_hodge_eq (n : ℤ) (t : ℂ) (z : ℂˣ) :
    let pq := (hodgeParamEquiv (n, t)).val
    (complexChar n t z : ℂ) =
      ((z : ℂ) / ‖(z : ℂ)‖) ^ n * Complex.exp ((pq.1 + pq.2) * Real.log ‖(z : ℂ)‖) := by
  dsimp [hodgeParamEquiv]
  congr 2; ring

/-- Complete classification of continuous quasicharacters of `ℂˣ` (Knapp 1994, §2; Tate 1979, §3.1). -/
theorem existsUnique_complexChar_of_continuous (χ : ℂˣ →* ℂˣ) (hχ : Continuous χ) :
    ∃! p : ℤ × ℂ, χ = complexChar p.1 p.2 := by
  let gRad : ℝ → ℂ := fun u => (χ (Units.mk0 (Complex.exp ((u / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _)) : ℂ)
  have hgRad0 : gRad 0 = 1 := by simp [gRad]
  have hgRad_add : ∀ u v : ℝ, gRad (u + v) = gRad u * gRad v := by
    intro u v
    have hmul : Units.mk0 (Complex.exp (((u + v) / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _) =
        Units.mk0 (Complex.exp ((u / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _) *
        Units.mk0 (Complex.exp ((v / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _) := by
      ext; simp [add_div, Complex.exp_add]
    simp only [gRad, hmul, map_mul, Units.val_mul]
  have hgRad_cont : Continuous gRad := by
    refine Units.continuous_val.comp (hχ.comp ?_)
    rw [Units.continuous_iff]
    refine ⟨by fun_prop, ?_⟩
    change Continuous fun u : ℝ => (Complex.exp ((u / 2 : ℝ) : ℂ))⁻¹
    exact (by fun_prop : Continuous fun u : ℝ => Complex.exp ((u / 2 : ℝ) : ℂ)).inv₀
      fun u => Complex.exp_ne_zero _
  obtain ⟨t, ht, ht_uniq⟩ := existsUnique_exp_of_continuous_addToUnits gRad hgRad0 hgRad_add hgRad_cont
  let gAng : ℝ → ℂ := fun θ => (χ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)) : ℂ)
  have hgAng0 : gAng 0 = 1 := by simp [gAng]
  have hgAng_add : ∀ θ₁ θ₂ : ℝ, gAng (θ₁ + θ₂) = gAng θ₁ * gAng θ₂ := by
    intro θ₁ θ₂
    have hmul : Units.mk0 (Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ))) (Complex.exp_ne_zero _) =
        Units.mk0 (Complex.exp (Complex.I * θ₁)) (Complex.exp_ne_zero _) *
        Units.mk0 (Complex.exp (Complex.I * θ₂)) (Complex.exp_ne_zero _) := by
      ext; simp only [Units.val_mul, Units.val_mk0, Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [gAng, hmul, map_mul, Units.val_mul]
  have hgAng_cont : Continuous gAng := by
    refine Units.continuous_val.comp (hχ.comp ?_)
    rw [Units.continuous_iff]
    refine ⟨by fun_prop, ?_⟩
    change Continuous fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)))⁻¹
    exact (by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))).inv₀
      fun θ => Complex.exp_ne_zero _
  obtain ⟨c, hc, hc_uniq⟩ := existsUnique_exp_of_continuous_addToUnits gAng hgAng0 hgAng_add hgAng_cont
  have hper : Complex.exp (c * (2 * Real.pi)) = 1 := by
    have h1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [mul_comm]; push_cast; exact Complex.exp_two_pi_mul_I
    have h2 : gAng (2 * Real.pi) = 1 := by
      change (χ (Units.mk0 (Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ))) _) : ℂ) = 1
      have hu : Units.mk0 (Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ))) (Complex.exp_ne_zero _) = 1 := by
        ext; exact h1
      rw [hu, map_one, Units.val_one]
    have h3 : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := (hc (2 * Real.pi)).symm.trans h2
    simpa [Complex.ofReal_mul] using h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hper
  have hc_eq : c = (n : ℂ) * Complex.I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have : c * (2 * Real.pi) = ((n : ℂ) * Complex.I) * (2 * Real.pi) := by
      calc c * (2 * Real.pi) = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = ((n : ℂ) * Complex.I) * (2 * Real.pi) := by ring
    exact mul_right_cancel₀ hpi this
  have heq : χ = complexChar n t := by
    ext z
    have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    let uAng : ℂˣ := Units.mk0 (Complex.exp (Complex.I * (Complex.arg (z : ℂ) : ℂ))) (Complex.exp_ne_zero _)
    let uRad : ℂˣ := Units.mk0 (Complex.exp (((2 * Real.log ‖(z : ℂ)‖) / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _)
    have hpolar : z = uAng * uRad := by
      ext
      simp only [uAng, uRad, Units.val_mul, Units.val_mk0,
        show (2 * Real.log ‖(z : ℂ)‖) / 2 = Real.log ‖(z : ℂ)‖ by ring]
      rw [← Complex.ofReal_exp, Real.exp_log hnorm_pos, mul_comm, mul_comm Complex.I]
      exact (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
    have hleft : (χ uAng : ℂ) = ((z : ℂ) / ‖(z : ℂ)‖) ^ n := by
      change gAng (Complex.arg (z : ℂ)) = _
      rw [hc (Complex.arg (z : ℂ)), hc_eq,
        show (n : ℂ) * Complex.I * (Complex.arg (z : ℂ) : ℂ) =
          (n : ℂ) * (Complex.I * (Complex.arg (z : ℂ) : ℂ)) by ring,
        Complex.exp_int_mul]
      congr 1
      have hn0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
      rw [eq_div_iff hn0, mul_comm, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    have hright : (χ uRad : ℂ) = Complex.exp (2 * t * Real.log ‖(z : ℂ)‖) := by
      change gRad (2 * Real.log ‖(z : ℂ)‖) = _
      rw [ht]; congr 1; push_cast; ring
    calc (χ z : ℂ) = (χ (uAng * uRad) : ℂ) := by rw [← hpolar]
      _ = (χ uAng : ℂ) * (χ uRad : ℂ) := by rw [map_mul, Units.val_mul]
      _ = ((z : ℂ) / ‖(z : ℂ)‖) ^ n * Complex.exp (2 * t * Real.log ‖(z : ℂ)‖) := by
          rw [hleft, hright]
      _ = (complexChar n t z : ℂ) := rfl
  refine ⟨(n, t), heq, ?_⟩
  rintro ⟨n', t'⟩ h'
  have hcomb : complexChar n' t' = complexChar n t := h'.symm.trans heq
  have ht' : t' = t := by
    apply ht_uniq
    intro u
    have h1 := congrArg (fun φ : ℂˣ →* ℂˣ =>
      (φ (Units.mk0 (Complex.exp ((u / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _)) : ℂ)) hcomb
    simp only [complexChar_coe, Units.val_mk0, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp] at h1
    have hdiv : ((Real.exp (u / 2) : ℝ) : ℂ) / ((Real.exp (u / 2) : ℝ) : ℂ) = 1 :=
      div_self (by exact_mod_cast (Real.exp_pos _).ne')
    simp only [hdiv, one_zpow, one_mul] at h1
    have h2 : Complex.exp (t' * u) = Complex.exp (t * u) := by
      convert h1 using 2 <;> push_cast <;> ring
    exact (ht u).trans h2.symm
  have hn' : n' = n := by
    have hc' : (n' : ℂ) * Complex.I = c := by
      apply hc_uniq
      intro θ
      have h1 := congrArg (fun φ : ℂˣ →* ℂˣ =>
        (φ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)) : ℂ)) hcomb
      have hn1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp only [complexChar_coe, Units.val_mk0, hn1, Complex.ofReal_one, div_one, Real.log_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.exp_int_mul] at h1
      have h2 : Complex.exp ((n' : ℂ) * Complex.I * θ) = Complex.exp ((n : ℂ) * Complex.I * θ) := by
        convert h1 using 2 <;> ring
      rw [← hc_eq] at h2
      exact (hc θ).trans h2.symm
    rw [hc_eq] at hc'
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc'
  exact Prod.ext hn' ht'

lemma complexChar_injective : Function.Injective (Function.uncurry complexChar) := by
  rintro ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ h
  have hu := existsUnique_complexChar_of_continuous (complexChar n₁ t₁) (continuous_complexChar n₁ t₁)
  exact hu.unique rfl h

/-! ### Classification of nontrivial continuous unitary additive characters -/

/-- Every nontrivial continuous unitary additive character of `ℝ` is uniquely `ψ_{ℝ, a}`
for some `a ∈ ℝˣ` (Tate 1979, §3.2, real case). -/
theorem existsUnique_psiRScale_of_continuous (ψ : AddChar ℝ ℂ)
    (hcont : Continuous ψ) (hunit : IsUnitaryAddChar ψ) (hne : ψ ≠ 1) :
    ∃! a : ℝˣ, ψ = psiRScale a := by
  obtain ⟨c, hc, hc_uniq⟩ := existsUnique_exp_of_continuous_addToUnits ψ ψ.map_zero_eq_one
    (fun u v => ψ.map_add_eq_mul u v) hcont
  have hcre : c.re = 0 := by
    have := hunit 1
    rw [hc 1, Complex.norm_exp] at this
    simpa using this
  have hne0 : c ≠ 0 := by
    intro h0; apply hne; ext u; rw [hc u, h0, zero_mul, Complex.exp_zero, AddChar.one_apply]
  let aReal : ℝ := c.im / (2 * Real.pi)
  have ha0 : aReal ≠ 0 := by
    intro h0
    apply hne0
    have him0 : c.im = 0 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      exact (div_eq_zero_iff.mp h0).resolve_right hpi
    exact Complex.ext hcre him0
  let a : ℝˣ := Units.mk0 aReal ha0
  have hc_eq : c = 2 * Real.pi * Complex.I * aReal := by
    apply Complex.ext
    · simp [hcre]
    · have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have : (2 * (Real.pi : ℂ) * Complex.I * (aReal : ℂ)).im = 2 * Real.pi * aReal := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (aReal : ℂ) =
            ((2 * Real.pi * aReal : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [this]; dsimp [aReal]; field_simp
  refine ⟨a, ?_, ?_⟩
  · ext x
    rw [hc x, psiRScale_apply, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, hc_eq]
    congr 1; simp [a]; ring
  · intro a' ha'
    have hc' : 2 * Real.pi * Complex.I * (a' : ℝ) = c := by
      apply hc_uniq
      intro x
      have hx : ψ x = psiRScale a' x := congrArg (fun φ : AddChar ℝ ℂ => φ x) ha'
      rw [hx, psiRScale_apply, TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
      congr 1; push_cast; ring
    rw [hc_eq] at hc'
    apply Units.ext
    have hcoeff : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
    have : ((a' : ℝ) : ℂ) = (aReal : ℂ) := mul_left_cancel₀ hcoeff hc'
    exact Complex.ofReal_injective this

/-- Every nontrivial continuous unitary additive character of `ℂ` is uniquely `ψ_{ℂ, a}`
for some `a ∈ ℂˣ` (Tate 1979, §3.2, complex case). -/
theorem existsUnique_psiCScale_of_continuous (ψ : AddChar ℂ ℂ)
    (hcont : Continuous ψ) (hunit : IsUnitaryAddChar ψ) (hne : ψ ≠ 1) :
    ∃! a : ℂˣ, ψ = psiCScale a := by
  let ψ1 : AddChar ℝ ℂ :=
    { toFun := fun x => ψ (x : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by push_cast; exact ψ.map_add_eq_mul _ _ }
  let ψ2 : AddChar ℝ ℂ :=
    { toFun := fun y => ψ (Complex.I * y)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by push_cast; rw [mul_add]; exact ψ.map_add_eq_mul _ _ }
  obtain ⟨c1, hc1, hc1_uniq⟩ := existsUnique_exp_of_continuous_addToUnits ψ1 ψ1.map_zero_eq_one
    (fun x y => ψ1.map_add_eq_mul x y) (hcont.comp Complex.continuous_ofReal)
  obtain ⟨c2, hc2, hc2_uniq⟩ := existsUnique_exp_of_continuous_addToUnits ψ2 ψ2.map_zero_eq_one
    (fun x y => ψ2.map_add_eq_mul x y) (hcont.comp (continuous_const.mul Complex.continuous_ofReal))
  have hc1_re : c1.re = 0 := by
    have := hunit 1; rw [show ψ 1 = ψ1 1 by simp [ψ1], hc1 1, Complex.norm_exp] at this; simpa using this
  have hc2_re : c2.re = 0 := by
    have := hunit Complex.I; rw [show ψ Complex.I = ψ2 1 by simp [ψ2], hc2 1, Complex.norm_exp] at this; simpa using this
  let u : ℝ := c1.im / (4 * Real.pi)
  let v : ℝ := -c2.im / (4 * Real.pi)
  let aC : ℂ := ⟨u, v⟩
  have hc1_eq : c1 = 4 * Real.pi * Complex.I * u := by
    apply Complex.ext
    · simp [hc1_re]
    · have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have : (4 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).im = 4 * Real.pi * u := by
        rw [show 4 * (Real.pi : ℂ) * Complex.I * (u : ℂ) =
            ((4 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [this]; dsimp [u]; field_simp
  have hc2_eq : c2 = -4 * Real.pi * Complex.I * v := by
    apply Complex.ext
    · simp [hc2_re]
    · have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have : (-4 * (Real.pi : ℂ) * Complex.I * (v : ℂ)).im = -4 * Real.pi * v := by
        rw [show -4 * (Real.pi : ℂ) * Complex.I * (v : ℂ) =
            ((-4 * Real.pi * v : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [this]; dsimp [v]; field_simp
  have hformula : ∀ z : ℂ, ψ z = psiC (aC * z) := by
    intro z
    have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
    conv_lhs => rw [hz, ψ.map_add_eq_mul]
    change ψ1 z.re * ψ2 z.im = psiC (aC * z)
    rw [hc1 z.re, hc2 z.im, ← Complex.exp_add, psiC_apply,
      TruthMines.Core.NumberTheory.Arith.Thesis.phase_def, hc1_eq, hc2_eq]
    congr 1
    simp only [aC, Complex.mul_re]
    push_cast; ring
  have ha0 : aC ≠ 0 := by
    intro h0; apply hne; ext z; rw [hformula z, h0, zero_mul, AddChar.map_zero_eq_one, AddChar.one_apply]
  let a : ℂˣ := Units.mk0 aC ha0
  refine ⟨a, by ext z; exact hformula z, ?_⟩
  intro a' ha'
  have hc1' : (4 * Real.pi * Complex.I * (a' : ℂ).re : ℂ) = c1 := by
    apply hc1_uniq
    intro x
    have hx : ψ (x : ℂ) = psiCScale a' (x : ℂ) := congrArg (fun φ : AddChar ℂ ℂ => φ (x : ℂ)) ha'
    rw [show ψ1 x = ψ (x : ℂ) from rfl, hx, psiCScale_apply, psiC_apply,
      TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    push_cast; ring
  have hc2' : (-4 * Real.pi * Complex.I * (a' : ℂ).im : ℂ) = c2 := by
    apply hc2_uniq
    intro y
    have hy : ψ (Complex.I * y) = psiCScale a' (Complex.I * y) :=
      congrArg (fun φ : AddChar ℂ ℂ => φ (Complex.I * y)) ha'
    rw [show ψ2 y = ψ (Complex.I * y) from rfl, hy, psiCScale_apply, psiC_apply,
      TruthMines.Core.NumberTheory.Arith.Thesis.phase_def]
    congr 1
    have hre : ((a' : ℂ) * (Complex.I * (y : ℂ))).re = -(a' : ℂ).im * y := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; push_cast; ring
  rw [hc1_eq] at hc1'
  rw [hc2_eq] at hc2'
  have hpiI : (4 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show (4 * Real.pi : ℝ) ≠ 0 by positivity)) Complex.I_ne_zero
  have hre : (a' : ℂ).re = u := by
    have : ((a' : ℂ).re : ℂ) = (u : ℂ) := mul_left_cancel₀ hpiI hc1'
    exact_mod_cast this
  have him : (a' : ℂ).im = v := by
    have : ((a' : ℂ).im : ℂ) = (v : ℂ) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hpiI)
      convert hc2' using 1 <;> ring
    exact_mod_cast this
  apply Units.ext
  exact Complex.ext hre him

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
