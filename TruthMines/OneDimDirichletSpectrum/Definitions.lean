/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.LiminfLimsup

/-!
# The One-Dimensional Dirichlet Spectrum

Formalizes the classical one-dimensional Dirichlet spectrum `𝒟 ⊂ ℝ` and the ray-origin
constant `μ := inf { R : [R, +∞) ⊆ 𝒟 }`:

- For an irrational real number `α = [a₀; a₁, a₂, ...]`, `gaussIter α n` is the `n`-th
  Gauss-map iterate (`gaussIter α 0 = α`, `gaussIter α (n + 1) = (Int.fract (gaussIter α n))⁻¹`),
  and `cfDigit α (n + 1) := Int.toNat ⌊gaussIter α (n + 1)⌋` matches Mathlib's
  `(GenContFract.of α).partDens.get? n`.
- `cfBack α n = [a_n; a_{n-1}, ..., a_1]` (`n ≥ 1`) and `cfTail α (n + 1) = [a_{n+1}; a_{n+2}, ...]`.
- `dirichletTerm α n = [a_n; a_{n-1}, ..., a_1] * [a_{n+1}; a_{n+2}, ...]` (`d_n(α)`),
  `dirichletValue α = limsup_{n → ∞} d_n(α)` (`d(α)`),
  `dirichletSpectrum = { d(α) | α ∈ ℝ \ ℚ }` (`𝒟`), and
  `dirichletRayOrigin = sInf { R : Set.Ici R ⊆ dirichletSpectrum }` (`μ`).
-/

set_option autoImplicit false

namespace TruthMines.OneDimDirichletSpectrum

/-- Repeated Gauss-map iterate `T^n(α)` (`x ↦ (Int.fract x)⁻¹`). For irrational `α`,
`gaussIter α (n + 1) = [a_{n+1}; a_{n+2}, ...]`. -/
noncomputable def gaussIter (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (Int.fract (gaussIter α n))⁻¹

/-- If `x : ℝ` is irrational, then `Int.fract x ≠ 0`. -/
lemma fract_ne_zero_of_irrational {x : ℝ} (hx : Irrational x) : Int.fract x ≠ 0 := by
  intro h
  have h1 : x = (⌊x⌋ : ℝ) := by
    have := Int.fract_add_floor x
    rw [h, zero_add] at this
    exact this.symm
  exact hx ⟨(⌊x⌋ : ℚ), by simpa using h1.symm⟩

/-- If `x : ℝ` is irrational, then `(Int.fract x)⁻¹` is also irrational. -/
lemma irrational_inv_fract {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x)⁻¹ := by
  intro ⟨q, hq⟩
  have hne : Int.fract x ≠ 0 := fract_ne_zero_of_irrational hx
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hq
    exact inv_ne_zero hne hq.symm
  have hfr : Int.fract x = ((q⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv, hq, inv_inv]
  have hx' : x = (((q⁻¹ + (⌊x⌋ : ℚ)) : ℚ) : ℝ) := by
    have hsum := Int.fract_add_floor x
    rw [hfr] at hsum
    push_cast at hsum ⊢
    exact hsum.symm
  exact hx ⟨q⁻¹ + ⌊x⌋, hx'.symm⟩

/-- Every Gauss-map iterate of an irrational number is irrational. -/
lemma irrational_gaussIter {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Irrational (gaussIter α n) := by
  induction n with
  | zero => exact hα
  | succ n ih => exact irrational_inv_fract ih

/-- For `α` irrational and any `n`, `1 < gaussIter α (n + 1)`. -/
lemma one_lt_gaussIter_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 < gaussIter α (n + 1) := by
  have hirr := irrational_gaussIter hα n
  have hpos : 0 < Int.fract (gaussIter α n) :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (fract_ne_zero_of_irrational hirr))
  have hlt : Int.fract (gaussIter α n) < 1 := Int.fract_lt_one _
  change 1 < (Int.fract (gaussIter α n))⁻¹
  exact (one_lt_inv₀ hpos).mpr hlt

/-- The `n`-th regular continued fraction partial quotient `a_n(α)` for `α : ℝ`
(`a_0 = ⌊α⌋` via `Int.toNat` is not used; we use `n ≥ 1` where `a_n ≥ 1`). -/
noncomputable def cfDigit (α : ℝ) (n : ℕ) : ℕ :=
  Int.toNat ⌊gaussIter α n⌋

lemma one_le_cfDigit_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 ≤ cfDigit α (n + 1) := by
  have h1 : (1 : ℝ) < gaussIter α (n + 1) := one_lt_gaussIter_succ hα n
  have hfl : (1 : ℤ) ≤ ⌊gaussIter α (n + 1)⌋ := Int.le_floor.mpr (by exact_mod_cast le_of_lt h1)
  have h2 : (1 : ℤ) ≤ (cfDigit α (n + 1) : ℤ) := by
    simp only [cfDigit]
    omega
  exact_mod_cast h2

/-- The `n`-th `IntFractPair.stream` entry of an irrational `α` equals `IntFractPair.of (gaussIter α n)`. -/
lemma intFractPair_stream_eq_gaussIter {α : ℝ} (hα : Irrational α) (n : ℕ) :
    GenContFract.IntFractPair.stream α n =
      some (GenContFract.IntFractPair.of (gaussIter α n)) := by
  induction n generalizing α with
  | zero =>
    exact GenContFract.IntFractPair.stream_zero α
  | succ n ih =>
    have hne : Int.fract α ≠ 0 := fract_ne_zero_of_irrational hα
    rw [GenContFract.IntFractPair.stream_succ hne n]
    have hα1 : Irrational (Int.fract α)⁻¹ := irrational_inv_fract hα
    have hgauss : ∀ k, gaussIter (Int.fract α)⁻¹ k = gaussIter α (k + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k hk => simp [gaussIter, hk]
    rw [ih hα1, hgauss n]

/-- Bridge to Mathlib's `GenContFract.of α`: for irrational `α`, the `n`-th partial denominator
in `(GenContFract.of α).partDens.get? n` is `(cfDigit α (n + 1) : ℝ)`. -/
lemma gcf_partDens_get?_eq_cfDigit {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (GenContFract.of α).partDens.get? n = some (cfDigit α (n + 1) : ℝ) := by
  have hs := intFractPair_stream_eq_gaussIter hα (n + 1)
  have hget := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hs
  simp only [GenContFract.partDens, Stream'.Seq.map_get?, hget, Option.map_some]
  congr 1
  have h1 : (1 : ℝ) < gaussIter α (n + 1) := one_lt_gaussIter_succ hα n
  have h0 : (0 : ℤ) ≤ ⌊gaussIter α (n + 1)⌋ := Int.floor_nonneg.mpr (by linarith)
  simp only [GenContFract.IntFractPair.of, cfDigit]
  exact_mod_cast (Int.toNat_of_nonneg h0).symm

/-- Exact Gauss-map recurrence: `gaussIter α n = cfDigit α n + (gaussIter α (n + 1))⁻¹`
for `n ≥ 1` and `α` irrational. -/
lemma gaussIter_succ_eq {α : ℝ} (hα : Irrational α) (n : ℕ) :
    gaussIter α (n + 1) = (cfDigit α (n + 1) : ℝ) + (gaussIter α (n + 2))⁻¹ := by
  have h1 : (1 : ℝ) < gaussIter α (n + 1) := one_lt_gaussIter_succ hα n
  have h0 : (0 : ℤ) ≤ ⌊gaussIter α (n + 1)⌋ := Int.floor_nonneg.mpr (by linarith)
  have hcf : (cfDigit α (n + 1) : ℝ) = (⌊gaussIter α (n + 1)⌋ : ℝ) := by
    simp only [cfDigit]
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcf]
  change gaussIter α (n + 1) = (⌊gaussIter α (n + 1)⌋ : ℝ) + ((Int.fract (gaussIter α (n + 1)))⁻¹)⁻¹
  rw [inv_inv]
  simp [add_comm]

/-- Finite regular continued fraction evaluation `[a₀; a₁, ..., aₖ]` on `List ℕ`. -/
def evalFinCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: t => (a : ℚ) + (evalFinCF (b :: t))⁻¹

lemma evalFinCF_cons_ne_nil (a : ℕ) {u : List ℕ} (hu : u ≠ []) :
    evalFinCF (a :: u) = (a : ℚ) + (evalFinCF u)⁻¹ := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b t => rfl

/-- Backward finite continued fraction `[a_n; a_{n-1}, ..., a_1]` (`0` when `n = 0`). -/
noncomputable def cfBack (α : ℝ) (n : ℕ) : ℚ :=
  evalFinCF ((List.range n).reverse.map (fun k => cfDigit α (k + 1)))

/-- The `n`-th Dirichlet term `d_n(α) := [a_n; a_{n-1}, ..., a_1] * [a_{n+1}; a_{n+2}, ...]`. -/
noncomputable def dirichletTerm (α : ℝ) (n : ℕ) : ℝ :=
  (cfBack α n : ℝ) * gaussIter α (n + 1)

/-- The Dirichlet value `d(α) := limsup_{n → ∞} d_n(α)` in `EReal` (so unbounded partial
quotients yield `⊤`, never `0`). -/
noncomputable def dirichletValue (α : ℝ) : EReal :=
  Filter.limsup (fun n => (dirichletTerm α n : EReal)) Filter.atTop

/-- The finite part of the one-dimensional Dirichlet spectrum `𝒟 ∩ ℝ := { d(α) ∈ ℝ | α ∈ ℝ \ ℚ }`. -/
def dirichletSpectrum : Set ℝ :=
  { d : ℝ | ∃ α : ℝ, Irrational α ∧ dirichletValue α = (d : EReal) }

/-- The origin of the ray contained in `𝒟`: `μ := inf { R : [R, +∞) ⊆ 𝒟 }`. -/
noncomputable def dirichletRayOrigin : ℝ :=
  sInf { R : ℝ | Set.Ici R ⊆ dirichletSpectrum }

end TruthMines.OneDimDirichletSpectrum
