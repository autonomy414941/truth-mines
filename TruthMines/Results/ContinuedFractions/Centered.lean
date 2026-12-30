module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Expansion
public import TruthMines.Results.ContinuedFractions.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact equations for the scaled errors

After centering at the convergents of length p, the transition equation
is bilinear. The scale L is the same at both ends.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix

def Sends (M : Mat ℚ) (x y : ℝ) : Prop :=
  x * ((M 0 0 : ℝ) + M 0 1 * y) = M 1 0 + M 1 1 * y

theorem Sends.smul {M : Mat ℚ} {x y : ℝ} (h : Sends M x y) (a : ℚ) :
    Sends (a • M) x y := by
  unfold Sends at *
  simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul]
  linear_combination (a : ℝ)*h

variable {d : ℕ → ℤ} {b p H i j : ℕ} {x : ℕ → ℝ} {J : Jump d p H}

def centered (d : ℕ → ℤ) (x : ℕ → ℝ) (p : ℕ) (L : ℚ) (i : ℕ) : ℝ :=
  L * (x i - center d i p)

theorem Expansion.centered_bound (hx : Expansion d x) (hd : Alphabet d b)
    {L : ℚ} (hl : 1 ≤ L) (hq : L^2 ≤ q d i p) :
    |centered d x p L i| ≤ 1 := by
  have hp : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans_le hl
  have hq' : (L : ℝ) ≤ q d i p := by
    exact_mod_cast (le_self_pow₀ hl (by decide : 2 ≠ 0)).trans hq
  have hi := inv_anti₀ hp hq'
  have hu : (q d i p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hd.q_one i p)
  rw [centered, abs_mul, abs_of_pos hp, ← le_div_iff₀' hp, one_div]
  refine (hx.close hd i p).trans ?_
  rw [sq]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (hp.trans_le hq').le) hu).trans hi

namespace Jump

private theorem centered_identity {L D c c' a b e f u v : ℝ} (hL : L ≠ 0) (hD : D ≠ 0)
    (h : u * (a + b*v) = e + f*v) :
    L*(u-c) = L*(e-c*a+(f-c*b)*c')/D + L*(v-c')*((f-c*b)/D) +
      L*(u-c)*((1*D-(a+b*c'))/D) + L*(u-c)*(L*(v-c'))*((-b/L)/D) := by
  field_simp
  linear_combination h

theorem equation (hd : Alphabet d b) (hx : Expansion d x) (hc : J.Covers i j)
    {L : ℚ} (hL : 1 ≤ L) :
    ∃ h, 2*h ≤ J.run.period.m ∧
      centered d x p L i = J.mixed L h .constant +
        centered d x p L j * J.mixed L h .next +
        centered d x p L i * J.mixed L h .self +
        centered d x p L i * centered d x p L j * J.mixed L h .both := by
  obtain ⟨hij, hi, hj, h, hh, he⟩ := hc
  have hS : Sends (product d i (j-i)) (x i) (x j) := by
    have hg := hx.transfer i (j-i)
    rw [Nat.add_sub_of_le hij] at hg
    simpa only [Sends, product, liftMat_apply, Rat.cast_intCast] using hg
  rw [product, he, map_mul] at hS
  have hmix : Sends (J.run.period.mix J.N h) (x i) (x j) := by
    rw [TracePeriod.mix_eq _ _ hh, N, normalized, product, mul_smul_comm]
    exact (hS.smul _).smul _
  have h₁ : (L : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hL).ne'
  have h₂ : (J.divisor : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (J.divisor_ge hd)).ne'
  refine ⟨h, hh, ?_⟩
  simp only [centered, center_eq hi, center_eq hj, mixed, coeff, Rat.cast_div, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_neg]
  exact centered_identity h₁ h₂ hmix

end Jump
end TruthMines.ContinuedFractions
