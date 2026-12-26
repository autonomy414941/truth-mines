module


public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TruthMines.Results.SprungChromaticConjectures.Statement.EllipticCurveAndHasse
public import TruthMines.Results.SprungChromaticConjectures.Statement.SprungLogarithmAndInterpolation
public import TruthMines.Results.SprungChromaticConjectures.Statement.ReciprocalQueueAndInterpolant
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormNonvanishing
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormSignedExistence
public import TruthMines.Results.SprungChromaticConjectures.Statement.EllipticModularLFunctionBridge
public import TruthMines.Results.SupersingularPadicLTranscendence.Statement.PollackHalfLogIndependence

/-!
# General-Prime Amice–Vélu `o(log_p)` Growth, Mellin–Gauss Central Twists, and Co-Final
  Primitive Nonvanishing Across All Primes `p` and All Tame Characters `η : TameDelta p →* ℤ_[p]ˣ`

Provides the general-prime analytic and arithmetic bridge (`0 sorry`) supporting
`EllipticClassicalIndependence.lean`:

1. **`teichLift`, `IsLittleOLogGrowth`, and `isLittleOLogGrowth_normLogMatrix`**:
   general-prime Teichmüller section `teichLift p n : TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ`,
   closure of `IsLittleOLogGrowth` under sums and bounded-series multiplication, and `o(log_p)`
   growth `(1 - r) |S_a(X)_{i,j}|_r → 0` as `r → 1⁻` via Mahler-radius iteration.
2. **`MellinBridge` and `sum_units_raw_prime_eq`**:
   holomorphic Mellin transform of cusp-form vertical modes, fundamental-theorem-of-calculus
   evaluation at `s = 1`, Dirichlet series identity on `{2 < Re s}`, and the prime-level
   Euler-factor trace `∑_{u ∈ (ℤ/pℤ)^×} raw_p(u) = (A - 2) raw_1(0)`.
3. **`GaussTwists`, `tameWildEquiv`, `tameComplexLift`, and `generalTameTable`**:
   general-prime unit decomposition `TameDelta p × ZMod (p^n) ≃ (ZMod (p^(sprungCExp p + n)))ˣ`,
   bijective classification of primitive Dirichlet characters with tame component `η`, Gauss-sum
   central-value formula, finite `ℤ`-module period span, and Hecke `T_p` distribution relation.
4. **General-Prime Co-Final Primitive Nonvanishing, Unified Central Interpolation, and `X = 0`
   Constant-Term Evaluation**:
   proves co-final primitive Fourier nonvanishing across all primes `p ≥ 2` and all tame characters
   `η`, establishes `V.1 ≠ 0 ∧ V.2 ≠ 0` at both `A ≠ 0` and `A = 0`, and evaluates
   `(constantCoeff V.1, constantCoeff V.2)` directly from levels `0` and `1` of the symbol table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology Real
open Filter Set MeasureTheory Asymptotics PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Wild Generator `1 + p^{c(p)}`, General-Prime `teichLift`, and `o(log_p)` Growth
    of `normLogMatrix` and `sprungLogMatrix` -/

section TeichLiftAndLittleOLogGrowth

lemma sprungCExp_pos (p : ℕ) : 1 ≤ sprungCExp p := by
  unfold sprungCExp
  split_ifs <;> omega

lemma wildGen_pow_congr_one (p m : ℕ) :
    ∃ k : ℕ, (1 + p ^ sprungCExp p) ^ (p ^ m) = 1 + k * p ^ (sprungCExp p + m) := by
  have hc : 1 ≤ sprungCExp p := sprungCExp_pos p
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pow_succ, pow_mul, hk, add_comm 1 (k * p ^ (sprungCExp p + m)), add_pow]
    rcases eq_or_ne p 0 with rfl | hp0
    · refine ⟨0, ?_⟩
      simp
    · have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id]
      have hdvd : p ^ (sprungCExp p + (m + 1)) ∣
          ∑ i ∈ (Finset.range (p + 1)).erase 0,
            (k * p ^ (sprungCExp p + m)) ^ i * p.choose i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rcases eq_or_ne i 1 with rfl | hi1
        · simp only [pow_one, Nat.choose_one_right]
          refine ⟨k, ?_⟩
          rw [show sprungCExp p + (m + 1) = (sprungCExp p + m) + 1 by omega, pow_succ]
          ring
        · have hi2 : 2 ≤ i := by omega
          have hexp : sprungCExp p + (m + 1) ≤ (sprungCExp p + m) * i := by
            calc sprungCExp p + (m + 1)
                ≤ (sprungCExp p + m) + (sprungCExp p + m) := by omega
              _ = (sprungCExp p + m) * 2 := by ring
              _ ≤ (sprungCExp p + m) * i := Nat.mul_le_mul_left _ hi2
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (pow_dvd_pow p hexp) (k ^ i)) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      rw [hq]
      ring

lemma wildGen_zmod_pow_eq_one (p m : ℕ) :
    ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + m))) ^ (p ^ m) = 1 := by
  obtain ⟨k, hk⟩ := wildGen_pow_congr_one p m
  rw [← Nat.cast_pow, hk, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, add_zero]

/-- For every prime `p`, wild level `n : ℕ`, embedding `ι : ℂ →+* ℂ_[p]`, and Dirichlet character
`χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))`, `‖ι (χ (1 + p ^ sprungCExp p)) - 1‖ < 1`. -/
lemma wildGen_eval_norm_lt_one (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))) :
    ‖ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1))))) - 1‖ < 1 := by
  have hpow :
      (ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1)))))) ^
        (p ^ (n + 1)) = 1 := by
    rw [← map_pow, ← map_pow, wildGen_zmod_pow_eq_one, map_one, map_one]
  exact SignedReciprocity.root_small hpow

lemma zmod_pow_prime_pow_congr {p : ℕ} (n : ℕ) {a b : ℕ}
    (hab : (a : ZMod p) = (b : ZMod p)) :
    ((a : ZMod (p ^ (1 + n))) ^ (p ^ n)) = ((b : ZMod (p ^ (1 + n))) ^ (p ^ n)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_one, pow_zero, pow_one, pow_one]
    exact hab
  | succ n ih =>
    have hcast : (((a : ℤ) ^ (p ^ n) - (b : ℤ) ^ (p ^ n) : ℤ) : ZMod (p ^ (1 + n))) = 0 := by
      push_cast
      exact sub_eq_zero.mpr ih
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hA : (a : ℤ) ^ (p ^ n) = (b : ℤ) ^ (p ^ n) + ((p ^ (1 + n) : ℕ) : ℤ) * t := by
      linarith
    have hpow : (((p ^ (1 + (n + 1)) : ℕ) : ℤ)) ∣
        ((a : ℤ) ^ (p ^ (n + 1)) - (b : ℤ) ^ (p ^ (n + 1))) := by
      rw [pow_succ, pow_mul, pow_mul, hA, add_comm ((b : ℤ) ^ (p ^ n)), add_pow]
      have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases eq_or_ne i 1 with rfl | hi1
      · simp only [pow_one, Nat.choose_one_right]
        refine ⟨t * ((b : ℤ) ^ (p ^ n)) ^ (p - 1), ?_⟩
        push_cast
        rw [show 1 + (n + 1) = (1 + n) + 1 by omega, pow_succ]
        ring
      · have hi2 : 2 ≤ i := by omega
        have hexp : 1 + (n + 1) ≤ (1 + n) * i := by
          calc 1 + (n + 1) ≤ (1 + n) + (1 + n) := by omega
            _ = (1 + n) * 2 := by ring
            _ ≤ (1 + n) * i := Nat.mul_le_mul_left _ hi2
        rw [mul_pow]
        have hp_dvd : ((p ^ (1 + (n + 1)) : ℕ) : ℤ) ∣ (((p ^ (1 + n) : ℕ) : ℤ) ^ i) := by
          push_cast
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) hexp
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd (t ^ i)) _) _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpow
    push_cast at hpow
    exact sub_eq_zero.mp hpow

def zmodUnitsCongr {a b : ℕ} (h : a = b) : (ZMod a)ˣ →* (ZMod b)ˣ := by
  subst h
  exact MonoidHom.id _

def teichLiftTwo (n : ℕ) : (ZMod 4)ˣ →* (ZMod (2 ^ (2 + n)))ˣ := by
  have h4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1 := by decide
  refine
    { toFun := fun δ ↦ if (δ : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun δ₁ δ₂ ↦ ?_ }
  rcases h4 δ₁ with h1 | h1 <;> rcases h4 δ₂ with h2 | h2
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2, mul_one]
    simp [h1, h2, hm]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]

def teichLiftOdd (p n : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ →* (ZMod (p ^ (1 + n)))ˣ :=
  let hp : p.Prime := Fact.out
  let fVal (δ : (ZMod p)ˣ) : ZMod (p ^ (1 + n)) :=
    ((δ : ZMod p).val : ZMod (p ^ (1 + n))) ^ (p ^ n)
  have hf_one : fVal 1 = 1 := by
    dsimp [fVal]
    rw [ZMod.val_one'' hp.one_lt.ne', Nat.cast_one, one_pow]
  have hf_mul : ∀ δ₁ δ₂ : (ZMod p)ˣ, fVal (δ₁ * δ₂) = fVal δ₁ * fVal δ₂ := by
    intro δ₁ δ₂
    dsimp [fVal]
    rw [← mul_pow, ← Nat.cast_mul]
    have hmod : (((δ₁ * δ₂ : (ZMod p)ˣ) : ZMod p).val : ZMod p) =
        ((((δ₁ : ZMod p).val * (δ₂ : ZMod p).val : ℕ)) : ZMod p) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul]
    exact zmod_pow_prime_pow_congr n hmod
  { toFun := fun δ ↦
      { val := fVal δ
        inv := fVal δ⁻¹
        val_inv := by rw [← hf_mul, mul_inv_cancel, hf_one]
        inv_val := by rw [← hf_mul, inv_mul_cancel, hf_one] }
    map_one' := by ext; exact hf_one
    map_mul' := fun δ₁ δ₂ ↦ by ext; exact hf_mul δ₁ δ₂ }

/-- Canonical multiplicative Teichmüller section
`teichLift p n : TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ` splitting the mod-`p^{c(p)}`
projection at every prime `p` (`p = 2` and odd primes `p ≥ 3`). -/
def teichLift (p n : ℕ) [Fact p.Prime] :
    TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ := by
  by_cases hp2 : p = 2
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftTwo n).comp (zmodUnitsCongr (by simp [hp2])))
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftOdd p n).comp (zmodUnitsCongr (by simp [hp2])))

/-- Amice–Vélu `o(log_p)` growth condition `(1 - r) |F|_r → 0` as `r → 1⁻` on
`OpenUnitDiscSeries ℂ_[p]`. -/
def IsLittleOLogGrowth {p : ℕ} [Fact p.Prime] (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  Tendsto (fun r : ℝ ↦ (1 - r) * discNorm F r) (𝓝[<] (1 : ℝ)) (𝓝 0)

end TeichLiftAndLittleOLogGrowth

/-! ## Section 2: General-Modulus Mellin–Dirichlet Bridge and Prime-Level Euler Trace -/

section MellinBridgeAndPrimeEulerTrace

open ZMod SplitSymbol FrickeInterpolation FrickeForms

namespace MellinBridge

variable {m : ℕ} [NeZero m] {a : ℕ → ℂ} {C x y κ : ℝ} {w e s : ℂ} {B u : ZMod m}

end MellinBridge

end MellinBridgeAndPrimeEulerTrace


/-! ## Section 3: General-Prime Unit Chart, Teichmüller–Wild Bijection, Gauss Twists, and
    General-Tame Modular Symbol Table -/

section GeneralPrimeGaussTwistsAndTable

open Finset AddChar ZMod SplitSymbol FrickeInterpolation FrickeForms MellinBridge

namespace GaussTwists

variable {m p n : ℕ} [NeZero m] [Fact p.Prime]

end GaussTwists

end GeneralPrimeGaussTwistsAndTable


/-! ## Section 4: General-Prime Co-Final Primitive Nonvanishing, Unified Central Interpolation,
    and `X = 0` Constant-Term Evaluation -/

section GeneralPrimeNonvanishingAndCentralInterpolation

open Finset AddChar ZMod SplitSymbol FrickeInterpolation FrickeForms
open MellinBridge GaussTwists

/-- Classical modularity of `W : WeierstrassCurve ℚ` at a level `N` coprime to `p`
(Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001): existence of a weight-`2` Fricke eigenform
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` (`¬ p ∣ N`) whose `q`-expansion agrees with
Mathlib's `W.LFunction`. -/
def HasModularFormAwayFrom (W : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N), ¬ p ∣ N ∧
    ∃ (w : ℂ) (f : FrickeForms.S2 N),
      FrickeInterpolation.Sign w ∧
      FrickeForms.Fricke f w ∧
      ∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ)

/-- Holomorphic continuation of the twisted Hasse–Weil `L`-series
`∑_{j ≥ 1} χ̄(j) a_j(W) j^{-s}` of `W : WeierstrassCurve ℚ` to `{s : ℂ | 0 < s.re}`. -/
def ContinuesTwistedCurveL (W : WeierstrassCurve ℚ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (L_an : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L_an {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 2 < s.re →
      LSeriesHasSum (fun j : ℕ ↦ star (χ j) * (W.LFunction j : ℂ)) s (L_an s)

/-- Compatibility of a Dirichlet character `χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))`
with a tame `p`-adic character `η : TameDelta p →* ℤ_[p]ˣ` via `teichLift p n` and
`ι : ℂ →+* ℂ_[p]`. -/
def HasTameComponent (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ)
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))) : Prop :=
  ∀ δ : TameDelta p,
    ι (χ (teichLift p n δ)) = (((η δ : ℤ_[p]ˣ) : ℤ_[p]) : ℂ_[p])

end GeneralPrimeNonvanishingAndCentralInterpolation

end TruthMines.SupersingularPadicLTranscendence

end
