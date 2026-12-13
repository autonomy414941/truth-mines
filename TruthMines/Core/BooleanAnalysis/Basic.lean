-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete Hypercube Harmonic Analysis and the Bonami–Beckner Noise Operator

Reusable pure-Mathlib foundations for Boolean function analysis on the discrete cube `ι → Bool`
over any finite index type `ι`:
* uniform expectation `E`, variance `Var`, signed coordinate `sgn` (`true ↦ 1`, `false ↦ -1`),
  and function classes `IsBoolean`, `IsBounded`, `IsConst`, `IsDictator`;
* coordinate sections (`secPlus`, `secMinus`, `secS`, `secD`), coordinate polarization `compress`,
  coordinate-mask reflections `reflectMask`, and monotone duals `dualFun`;
* the Bonami–Beckner noise kernel `kfac` and operator `T`, expectation invariance, antipodal and
  reflection equivariance, and strict interior contraction `|T ρ f x| < 1` on non-constant
  Boolean functions for `|ρ| < 1`;
* Walsh characters `chi`, Fourier coefficients `fc`, level-1 Fourier weight `W1`, character
  orthonormality, Walsh–Fourier inversion, Plancherel/Parseval identity, spectral multiplier
  `T ρ (chi S) = ρ ^ S.card * chi S`, injectivity of `T ρ` for `ρ ≠ 0`, and Parseval characterization
  of signed dictators (`isDictator_of_E_T_sq_eq`).
-/

@[expose] public section

namespace TruthMines.Core.BooleanAnalysis

open Finset

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the discrete cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- One coordinate factor of the Bonami–Beckner noise kernel: `(1 + ρ)/2` if `a = b`, `(1 - ρ)/2` otherwise. -/
noncomputable def kfac (ρ : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The Bonami–Beckner noise operator `T_ρ f (x) = Σ_y (∏_i kfac ρ (x i) (y i)) f(y)`. -/
noncomputable def T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, (∏ i, kfac ρ (x i) (y i)) * f y

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} sgn(x_i)`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Walsh–Fourier coefficient `f̂(S) = E[f · χ_S]`. -/
noncomputable def fc (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  E (fun x => f x * chi S x)

/-- The degree-1 Fourier weight `W₁(f) = Σ_i f̂({i})²`. -/
noncomputable def W1 (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i, fc f {i} ^ 2

/-- `f` is signed Boolean (`{1, -1}`-valued). -/
def IsBoolean (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` takes values in `[-1, 1]`. -/
def IsBounded (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is constant on the cube. -/
def IsConst (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y, f x = f y

/-- `f` is a signed dictator `±x_i`. -/
def IsDictator (f : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, (∀ x, f x = sgn (x i)) ∨ (∀ x, f x = -sgn (x i))

/-- Variance `Var(f) = E[f²] - (E[f])²`. -/
noncomputable def Var (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => f x ^ 2) - E f ^ 2

/-- Upper coordinate section `f₊ = f|_{x_i = true}` (viewed on the full cube, independent of `x_i`). -/
def secPlus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x => f (Function.update x i true)

/-- Lower coordinate section `f₋ = f|_{x_i = false}` (viewed on the full cube, independent of `x_i`). -/
def secMinus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x => f (Function.update x i false)

/-- Coordinate fiber average `s_i f = (f|_{x_i = true} + f|_{x_i = false}) / 2`. -/
noncomputable def secS (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) + f (Function.update x i false)) / 2

/-- Coordinate fiber half-difference `d_i f = (f|_{x_i = true} - f|_{x_i = false}) / 2`. -/
noncomputable def secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- Coordinate polarization (monotone compression) `S_i f = s_i f + x_i |d_i f|`. -/
noncomputable def compress (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  secS i f x + sgn (x i) * |secD i f x|

/-- Coordinatewise reflection along a Boolean mask `m`: `x ↦ x xor m`. -/
def reflectMask (m : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => xor (x i) (m i)

/-- Monotone dual `f*(x) = -f(-x)`. -/
def dualFun (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun i => !x i)

/-! ## Basic properties of `E` and `T` -/

omit [Fintype ι] [DecidableEq ι] in
theorem isBounded_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : IsBounded f := by
  intro x
  rcases hf x with h | h <;> simp [h]

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp only [E, Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  simp only [E, Finset.sum_neg_distrib, neg_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem E_nonneg {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  simpa [E_const] using E_mono (f := fun _ => (0 : ℝ)) (g := f) h

theorem E_lt_of_le_of_lt {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) (x₀ : ι → Bool) (h₀ : f x₀ < g x₀) :
    E f < E g :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ => h x) ⟨x₀, Finset.mem_univ _, h₀⟩)
    (by positivity)

theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem T_add (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y + g y) x = T ρ f x + T ρ g x := by
  simp only [T, mul_add, Finset.sum_add_distrib]

theorem T_sub (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y - g y) x = T ρ f x - T ρ g x := by
  simp only [T, mul_sub, Finset.sum_sub_distrib]

theorem T_smul (ρ c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => c * f y) x = c * T ρ f x := by
  simp only [T, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem kfac_comm (ρ : ℝ) (a b : Bool) : kfac ρ a b = kfac ρ b a := by
  cases a <;> cases b <;> rfl

theorem kernel_sum_one (ρ : ℝ) (x : ι → Bool) : ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => kfac ρ (x i) b)
  simp only [sum_kfac, Finset.prod_const_one] at h
  exact h.symm

theorem T_const (ρ c : ℝ) (x : ι → Bool) : T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.sum_mul, kernel_sum_one, one_mul]

theorem T_zero (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 0 f x = E f := by
  have h : ∀ y : ι → Bool, (∏ i, kfac 0 (x i) (y i)) = (1 / 2) ^ Fintype.card ι := by
    intro y
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [kfac]
  simp only [T, h, E, ← Finset.mul_sum]
  rw [one_div, inv_pow, inv_mul_eq_div]

theorem E_T (ρ : ℝ) (f : (ι → Bool) → ℝ) : E (T ρ f) = E f := by
  unfold E T
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
    rw [← kernel_sum_one ρ y]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => kfac_comm ρ _ _
  rw [this, one_mul]

theorem abs_T_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBounded f) (x : ι → Bool) :
    |T ρ f x| ≤ 1 := by
  have hk : ∀ a b, 0 ≤ kfac ρ a b := by
    intro a b
    have := abs_le.mp hρ
    unfold kfac
    split_ifs <;> linarith
  have hK : ∀ y : ι → Bool, 0 ≤ ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_nonneg fun i _ => hk _ _
  calc |T ρ f x| = |∑ y, (∏ i, kfac ρ (x i) (y i)) * f y| := rfl
    _ ≤ ∑ y, |(∏ i, kfac ρ (x i) (y i)) * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hK y)]
        exact mul_le_of_le_one_right (hK y) (hf y)
    _ = 1 := kernel_sum_one ρ x

/-- For `|ρ| < 1` and any non-constant Boolean function `f`, `|T_ρ f(x)| < 1` at every vertex `x`. -/
theorem abs_T_lt_one_of_not_isConst {ρ : ℝ} (hρ : |ρ| < 1) {f : (ι → Bool) → ℝ}
    (hB : IsBoolean f) (hnc : ¬ IsConst f) (x : ι → Bool) :
    |T ρ f x| < 1 := by
  obtain ⟨hρ1, hρ2⟩ := abs_lt.mp hρ
  have hK : ∀ y : ι → Bool, 0 < ∏ i, kfac ρ (x i) (y i) := by
    intro y
    refine Finset.prod_pos fun i _ => ?_
    unfold kfac; split_ifs <;> linarith
  have hex_pos : ∃ y₁, f y₁ = 1 := by
    by_contra hall
    apply hnc
    intro u v
    have hu : f u = -1 := (hB u).resolve_left fun h => hall ⟨u, h⟩
    have hv : f v = -1 := (hB v).resolve_left fun h => hall ⟨v, h⟩
    rw [hu, hv]
  have hex_neg : ∃ y₂, f y₂ = -1 := by
    by_contra hall
    apply hnc
    intro u v
    have hu : f u = 1 := (hB u).resolve_right fun h => hall ⟨u, h⟩
    have hv : f v = 1 := (hB v).resolve_right fun h => hall ⟨v, h⟩
    rw [hu, hv]
  obtain ⟨y₁, hy₁⟩ := hex_pos
  obtain ⟨y₂, hy₂⟩ := hex_neg
  have hbd : IsBounded f := isBounded_of_isBoolean hB
  rw [abs_lt]
  constructor
  · have hpos : 0 < 1 + T ρ f x := by
      rw [← kernel_sum_one ρ x, T, ← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).1
        nlinarith [hK y]
      · rw [hy₁]; linarith [hK y₁]
    linarith
  · have hpos : 0 < 1 - T ρ f x := by
      rw [← kernel_sum_one ρ x, T, ← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).2
        nlinarith [hK y]
      · rw [hy₂]; linarith [hK y₂]
    linarith

theorem kfac_neg (ρ : ℝ) (a b : Bool) : kfac (-ρ) a b = kfac ρ (!a) b := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem T_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T (-ρ) f x = T ρ f (fun i => !x i) := by
  simp only [T, kfac_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem reflectMask_reflectMask (m x : ι → Bool) : reflectMask m (reflectMask m x) = x := by
  funext i
  unfold reflectMask
  cases x i <;> cases m i <;> rfl

theorem sum_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    ∑ x, g (reflectMask m x) = ∑ x, g x :=
  Fintype.sum_bijective (reflectMask m) (Function.Involutive.bijective (reflectMask_reflectMask m))
    _ _ (fun _ => rfl)

theorem E_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    E (fun x => g (reflectMask m x)) = E g := by
  unfold E
  rw [sum_comp_reflectMask]

theorem E_comp_not (g : (ι → Bool) → ℝ) : E (fun x => g (fun i => !x i)) = E g := by
  rw [← E_comp_reflectMask (fun _ => true) g]
  rfl

theorem kfac_xor (ρ : ℝ) (a b c : Bool) : kfac ρ (xor a c) (xor b c) = kfac ρ a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem T_comp_reflectMask (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f (reflectMask m y)) x = T ρ f (reflectMask m x) := by
  unfold T
  refine Eq.trans ?_ (sum_comp_reflectMask m _)
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun i _ => (kfac_xor ρ (x i) (y i) (m i)).symm

omit [Fintype ι] [DecidableEq ι] in
theorem isDictator_of_reflectMask {f g : (ι → Bool) → ℝ} (m : ι → Bool)
    (hg : IsDictator g) (hfg : ∀ x, g x = f (reflectMask m x)) : IsDictator f := by
  have hf : ∀ x, f x = g (reflectMask m x) := by
    intro x
    have h := hfg (reflectMask m x)
    rw [reflectMask_reflectMask] at h
    exact h.symm
  rcases hg with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · left
      intro x
      rw [hf x, hi (reflectMask m x)]
      dsimp only [reflectMask]
      rw [hmi]
      cases x i <;> simp [sgn]
    · right
      intro x
      rw [hf x, hi (reflectMask m x)]
      dsimp only [reflectMask]
      rw [hmi]
      cases x i <;> simp [sgn]
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · right
      intro x
      rw [hf x, hi (reflectMask m x)]
      dsimp only [reflectMask]
      rw [hmi]
      cases x i <;> simp [sgn]
    · left
      intro x
      rw [hf x, hi (reflectMask m x)]
      dsimp only [reflectMask]
      rw [hmi]
      cases x i <;> simp [sgn]

/-! ## Walsh–Fourier Expansion and Parseval Identity -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_empty (x : ι → Bool) : chi ∅ x = 1 := by
  simp [chi]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

theorem chi_eq_prod_univ (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, chi]

theorem sum_chi_mul_chi (S U : Finset ι) :
    ∑ x : ι → Bool, chi S x * chi U x = if S = U then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ x : ι → Bool, chi S x * chi U x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ U then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, Finset.prod_mul_distrib]
  have h2 := Fintype.prod_sum
    (fun (i : ι) (b : Bool) => (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1))
  simp only [h]
  rw [← h2]
  have hcoord : ∀ i, ∑ b : Bool, (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1) =
      if (i ∈ S ↔ i ∈ U) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> norm_num [hS, hU, Fintype.sum_bool, sgn]
  simp only [hcoord]
  split_ifs with hSU
  · subst hSU
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ U) :=
      not_forall.mp fun h => hSU (Finset.ext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

theorem E_chi_mul_chi (S U : Finset ι) :
    E (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  unfold E
  rw [sum_chi_mul_chi]
  split_ifs
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

theorem fc_chi (S U : Finset ι) : fc (chi S) U = if S = U then 1 else 0 :=
  E_chi_mul_chi S U

theorem kfac_eq (ρ : ℝ) (a b : Bool) : kfac ρ a b = (1 + ρ * (sgn a * sgn b)) / 2 := by
  cases a <;> cases b <;> norm_num [kfac, sgn] <;> ring

omit [DecidableEq ι] in
theorem kernel_expand (ρ : ℝ) (x y : ι → Bool) :
    ∏ i, kfac ρ (x i) (y i) =
      (∑ S : Finset ι, ρ ^ S.card * chi S x * chi S y) / 2 ^ Fintype.card ι := by
  simp only [kfac_eq]
  rw [Finset.prod_div_distrib, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [chi, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · rw [Finset.prod_const, Finset.card_univ]

theorem T_eq_sum_fc (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ f x = ∑ S : Finset ι, ρ ^ S.card * fc f S * chi S x := by
  simp only [T, kernel_expand, fc, E, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq ι] in
theorem kernel_one (x y : ι → Bool) : ∏ i, kfac 1 (x i) (y i) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    norm_num [kfac]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kfac, hi])

theorem T_one (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 1 f x = f x := by
  simp [T, kernel_one]

theorem fourier_expansion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, fc f S * chi S x := by
  calc f x = T 1 f x := (T_one f x).symm
    _ = ∑ S : Finset ι, 1 ^ S.card * fc f S * chi S x := T_eq_sum_fc 1 f x
    _ = ∑ S : Finset ι, fc f S * chi S x := by simp

theorem plancherel (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * g x) = ∑ S : Finset ι, fc f S * fc g S := by
  have h : (fun x => f x * g x) = fun x => ∑ S : Finset ι, fc f S * (g x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  rfl

theorem T_chi (ρ : ℝ) (S : Finset ι) (x : ι → Bool) : T ρ (chi S) x = ρ ^ S.card * chi S x := by
  rw [T_eq_sum_fc]
  simp [fc_chi]

theorem fc_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : fc (T ρ f) S = ρ ^ S.card * fc f S := by
  have h : (fun x => T ρ f x * chi S x) =
      fun x => ∑ U : Finset ι, ρ ^ U.card * fc f U * (chi U x * chi S x) := by
    funext x
    rw [T_eq_sum_fc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  show E (fun x => T ρ f x * chi S x) = _
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  simp

theorem fc_empty (f : (ι → Bool) → ℝ) : fc f ∅ = E f := by
  simp [fc, chi]

theorem sum_fc_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset ι, fc f S ^ 2 = 1 := by
  have h1 : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have := plancherel f f
  rw [h1, E_const] at this
  simp only [sq]
  exact this.symm

theorem sum_fc_sq_le_one_of_isBounded {f : (ι → Bool) → ℝ} (hf : IsBounded f) :
    ∑ S : Finset ι, fc f S ^ 2 ≤ 1 := by
  have h1 : ∀ x, f x * f x ≤ 1 := by
    intro x
    have h := hf x
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (f x)]
  have h2 := plancherel f f
  simp only [sq, ← h2]
  calc E (fun x => f x * f x) ≤ E (fun _ => (1 : ℝ)) := E_mono h1
    _ = 1 := E_const 1

theorem T_injective {ρ : ℝ} (hρ : ρ ≠ 0) {f g : (ι → Bool) → ℝ} (h : ∀ x, T ρ f x = T ρ g x) :
    f = g := by
  have hfg : ∀ S, fc f S = fc g S := by
    intro S
    have h1 : fc (T ρ f) S = fc (T ρ g) S := by
      have : T ρ f = T ρ g := funext h
      rw [this]
    rw [fc_T, fc_T] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ hρ) h1
  funext x
  rw [fourier_expansion f x, fourier_expansion g x]
  exact Finset.sum_congr rfl fun S _ => by rw [hfg S]

theorem T_sgn (ρ : ℝ) (i : ι) (x : ι → Bool) : T ρ (fun y => sgn (y i)) x = ρ * sgn (x i) := by
  have h : (fun y : ι → Bool => sgn (y i)) = chi {i} := by
    funext y
    rw [chi_singleton]
  rw [h, T_chi, chi_singleton, Finset.card_singleton, pow_one]

theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have h := E_chi_mul_chi ({i} : Finset ι) ∅
  simp only [chi_singleton, chi_empty, mul_one] at h
  simp [Finset.singleton_ne_empty i] at h
  exact h

theorem IsDictator.isBoolean_and_balanced {f : (ι → Bool) → ℝ} (hf : IsDictator f) :
    IsBoolean f ∧ E f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfe : f = fun x => sgn (x i) := funext hi
    subst hfe
    exact ⟨fun x => sgn_eq_or (x i), E_sgn i⟩
  · have hfe : f = fun x => -sgn (x i) := funext hi
    subst hfe
    refine ⟨fun x => ?_, ?_⟩
    · rcases sgn_eq_or (x i) with h | h <;> simp [h]
    · have h1 : E (fun x : ι → Bool => -sgn (x i)) = E (fun x => (-1) * sgn (x i)) := by
        congr 1; funext x; ring
      rw [h1, E_smul, E_sgn, mul_zero]

theorem eq_sgn_of_fc_singleton_eq_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {i : ι}
    (h : fc f {i} = 1) : ∀ x, f x = sgn (x i) := by
  have hle : ∀ x, f x * chi {i} x ≤ 1 := by
    intro x
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  intro x
  by_contra hne
  have hlt : f x * chi {i} x < 1 := by
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h1.trans h2.symm) hne
  have h3 := E_lt_of_le_of_lt (g := fun _ => (1 : ℝ)) hle x hlt
  rw [E_const] at h3
  unfold fc at h
  linarith

/-- Characterization of signed dictators by Parseval and second moment of `T_ρ f`:
if `f` is bounded (`|f| ≤ 1`), `E[f] = 0`, `0 < |ρ| < 1`, and `E[(T_ρ f)²] = ρ²`,
then `f` is a signed dictator `±x_i`. -/
theorem isDictator_of_E_T_sq_eq {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {f : (ι → Bool) → ℝ} (hbd : IsBounded f) (hbal : E f = 0)
    (hsq : E (fun x => T ρ f x ^ 2) = ρ ^ 2) :
    IsDictator f := by
  have hρ2_pos : 0 < ρ ^ 2 := by rw [← sq_abs]; positivity
  have hρ2_lt : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have hET2 : E (fun x => T ρ f x ^ 2) = ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 := by
    have h1 := plancherel (T ρ f) (T ρ f)
    simp only [← sq, fc_T] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
  have hfc0 : fc f ∅ = 0 := by rw [fc_empty, hbal]
  have hterm_le : ∀ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 ≤ ρ ^ 2 * fc f S ^ 2 := by
    intro S
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · have hp : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 1 :=
        pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le hcpos
      rw [pow_one] at hp
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hsum_eq1 : ∑ S : Finset ι, fc f S ^ 2 = 1 := by
    have hsum_le : ∑ S : Finset ι, fc f S ^ 2 ≤ 1 := sum_fc_sq_le_one_of_isBounded hbd
    have hle1 : ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 ≤
        ρ ^ 2 * ∑ S : Finset ι, fc f S ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun S _ => hterm_le S
    rw [← hET2, hsq] at hle1
    nlinarith
  have hB : IsBoolean f := by
    intro x
    have hfx2 : f x ^ 2 ≤ 1 := by
      have := hbd x; rw [← sq_abs]; nlinarith [abs_nonneg (f x)]
    have hEf2 : E (fun y => f y ^ 2) = 1 := by
      have hp := plancherel f f
      simp only [← sq] at hp
      rw [hp, hsum_eq1]
    by_contra hnot
    have hstrict : f x ^ 2 < 1 := by
      refine lt_of_le_of_ne hfx2 fun heq => hnot ?_
      exact sq_eq_one_iff.mp heq
    have hlt := E_lt_of_le_of_lt (f := fun y => f y ^ 2) (g := fun _ => (1 : ℝ))
      (fun y => by have := hbd y; rw [← sq_abs]; nlinarith [abs_nonneg (f y)]) x hstrict
    rw [E_const, hEf2] at hlt
    exact lt_irrefl 1 hlt
  have hall_eq : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      (ρ ^ 2) ^ S.card * fc f S ^ 2 = ρ ^ 2 * fc f S ^ 2 := by
    have hsum_eq : ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 =
        ∑ S : Finset ι, ρ ^ 2 * fc f S ^ 2 := by
      rw [← hET2, hsq, ← Finset.mul_sum, hsum_eq1, mul_one]
    exact (Finset.sum_eq_sum_iff_of_le fun S _ => hterm_le S).mp hsum_eq
  have hdeg_ge2 : ∀ S : Finset ι, 2 ≤ S.card → fc f S = 0 := by
    intro S hS2
    have heq := hall_eq S (Finset.mem_univ S)
    have hp_lt : (ρ ^ 2) ^ S.card < ρ ^ 2 := by
      calc (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 :=
            pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le hS2
        _ < ρ ^ 2 := by nlinarith
    have hsq0 : fc f S ^ 2 = 0 := by nlinarith [sq_nonneg (fc f S)]
    exact sq_eq_zero_iff.mp hsq0
  have hW1_eq1 : ∑ i : ι, fc f {i} ^ 2 = 1 := by
    rw [← hsum_eq1]
    have hsplit : ∑ S : Finset ι, fc f S ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc f S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
      · rw [Finset.card_eq_zero.mp hc0, hfc0]; norm_num
      · have h2 : 2 ≤ S.card := by omega
        rw [hdeg_ge2 S h2]; norm_num
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => ({i} : Finset ι))
      (fun i _ => by simp)
      (fun i₁ _ i₂ _ h => Finset.singleton_injective h)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
        rcases hS with ⟨a, rfl⟩
        exact ⟨a, Finset.mem_univ a, rfl⟩)
      (fun _ _ => rfl)
  have hne : Nonempty ι := by
    by_contra hemp
    have : IsEmpty ι := not_nonempty_iff.mp hemp
    simp at hW1_eq1
  inhabit ι
  obtain ⟨i0, -, hi0_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι => |fc f {i}|) Finset.univ_nonempty
  let xStar : ι → Bool := fun i => decide (0 ≤ fc f {i})
  have hfxStar : f xStar = ∑ i : ι, |fc f {i}| := by
    rw [fourier_expansion f xStar]
    have hsub : ∑ S : Finset ι, fc f S * chi S xStar =
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc f S * chi S xStar := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
      · rw [Finset.card_eq_zero.mp hc0, hfc0, zero_mul]
      · rw [hdeg_ge2 S (by omega), zero_mul]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun i _ => ({i} : Finset ι))
      (fun i _ => by simp)
      (fun i₁ _ i₂ _ h => Finset.singleton_injective h)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
        rcases hS with ⟨a, rfl⟩
        exact ⟨a, Finset.mem_univ a, rfl⟩)
      (fun i _ => ?_)
    rw [chi_singleton]
    unfold xStar sgn
    by_cases hnonneg : 0 ≤ fc f {i}
    · simp [hnonneg, abs_of_nonneg hnonneg]
    · have hneg : fc f {i} < 0 := not_le.mp hnonneg
      simp [hnonneg, abs_of_neg hneg]
  have hsum_abs_le1 : ∑ i : ι, |fc f {i}| ≤ 1 := by
    rw [← hfxStar]
    exact (abs_le.mp (hbd xStar)).2
  have habs_i0_ge1 : 1 ≤ |fc f {i0}| := by
    have h1 : 1 = ∑ i : ι, |fc f {i}| ^ 2 := by simpa [sq_abs] using hW1_eq1.symm
    have h2 : ∑ i : ι, |fc f {i}| ^ 2 ≤ |fc f {i0}| * ∑ i : ι, |fc f {i}| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hi0_max i (Finset.mem_univ i)) (abs_nonneg _)
    calc (1 : ℝ) ≤ |fc f {i0}| * ∑ i : ι, |fc f {i}| := h1.trans_le h2
      _ ≤ |fc f {i0}| * 1 := mul_le_mul_of_nonneg_left hsum_abs_le1 (abs_nonneg _)
      _ = |fc f {i0}| := mul_one _
  have habs_i0_eq1 : |fc f {i0}| = 1 := by
    have hle : |fc f {i0}| ≤ ∑ i : ι, |fc f {i}| :=
      Finset.single_le_sum (f := fun i : ι => |fc f {i}|) (fun i _ => abs_nonneg _) (Finset.mem_univ i0)
    linarith
  rcases eq_or_eq_neg_of_abs_eq habs_i0_eq1 with hpos1 | hneg1
  · exact ⟨i0, Or.inl (eq_sgn_of_fc_singleton_eq_one hB hpos1)⟩
  · have hnegB : IsBoolean (fun x => -f x) := fun x => by
      dsimp only
      rcases hB x with h | h <;> rw [h] <;> norm_num
    have hfc_neg : fc (fun x => -f x) {i0} = 1 := by
      have : fc (fun x => -f x) {i0} = -fc f {i0} := by
        unfold fc
        have heq : (fun x => -f x * chi {i0} x) = fun x => (-1 : ℝ) * (f x * chi {i0} x) := by
          funext x; ring
        rw [heq, E_smul]; ring
      linarith
    have hfn := eq_sgn_of_fc_singleton_eq_one hnegB hfc_neg
    exact ⟨i0, Or.inr fun x => by linarith [hfn x]⟩

end Cube

end TruthMines.Core.BooleanAnalysis
end
