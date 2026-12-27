module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftConditionalTilt
public import TruthMines.Core.MeasureTheory.GaugeTheory.TwoCutResponse
import Mathlib.Tactic

/-!
# Integrated prices of conditional cycles

Disjoint cycles are priced conditionally.  A common pointwise bound
on their log price survives arbitrary averaging over the other fields
and over random choices of successors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory Finset WilsonSlabExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem average {Z : Ω → ℝ} {u : ℝ} (hi : Integrable Z μ)
    (hp : ∀ x, 0 < Z x) (hu : ∀ x, |Real.log (Z x)| ≤ u) :
    0 < ∫ x, Z x ∂μ ∧ |Real.log (∫ x, Z x ∂μ)| ≤ u := by
  have h₁ : (fun _ => Real.exp (-u)) ≤ Z := by
    intro x
    exact (Real.le_log_iff_exp_le (hp x)).mp (abs_le.mp (hu x)).1
  have h₂ : Z ≤ fun _ => Real.exp u := by
    intro x
    exact (Real.log_le_iff_le_exp (hp x)).mp (abs_le.mp (hu x)).2
  have l : Real.exp (-u) ≤ ∫ x, Z x ∂μ := by
    simpa using integral_mono (integrable_const _) hi h₁
  have r : (∫ x, Z x ∂μ) ≤ Real.exp u := by
    simpa using integral_mono hi (integrable_const _) h₂
  have hz := (Real.exp_pos _).trans_le l
  exact ⟨hz,abs_le.mpr ⟨(Real.le_log_iff_exp_le hz).mpr l, (Real.log_le_iff_le_exp hz).mpr r⟩⟩

/-- A conditional product can involve fewer cycles on some exterior fields. -/
def Priced (z : ℝ) (b : ℕ) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ), n ≤ b ∧ (∀ i, |a i-1| ≤ z) ∧ v = ∏ i, a i

theorem Priced.bound {z v : ℝ} {b : ℕ} (p : Priced z b v) (hz : 0 ≤ z) (hu : z < 1) :
    0 < v ∧ |Real.log v| ≤ b * loss z := by
  obtain ⟨n,a,hb,ha,rfl⟩ := p
  obtain ⟨hp,h⟩ := family a hu ha
  rw [Fintype.card_fin] at h
  exact ⟨hp, h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (div_nonneg hz (sub_pos.mpr hu).le))⟩

theorem integrated {z : ℝ} {b : ℕ} {Z : Ω → ℝ} (hz : 0 ≤ z) (hu : z < 1)
    (h : Integrable Z μ) (p : ∀ x, Priced z b (Z x)) :
    0 < ∫ x, Z x ∂μ ∧ |Real.log (∫ x, Z x ∂μ)| ≤ b * loss z :=
  average h (fun x => ((p x).bound hz hu).1) (fun x => ((p x).bound hz hu).2)

theorem tilt65 : Real.exp (0.282*0.65^2) - 1 ≤ 0.36^2 := by
  have h := Real.exp_bound' (x := 0.282*0.65^2) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem scalePrice {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) (n : ℕ) :
    32*((n:ℝ)+1)^3 * loss (z^(n+1)) ≤ 32*loss z*(8*z)^n := by
  have h : (n:ℝ)+1 ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      linarith
  have hp := pow_le_pow_left₀ (by positivity) h 3
  have h₀ : 1-z ≤ 1-z^(n+1) :=
    sub_le_sub_left (pow_le_of_le_one hz hu.le (by omega)) _
  calc
    _ ≤ 32*(2^n : ℝ)^3 * (z^(n+1)/(1-z)) := by
      unfold loss
      have hn := sub_pos.mpr hu
      have hq := lt_of_lt_of_le hn h₀
      gcongr
    _ = _ := by
      unfold loss
      rw [← pow_mul, mul_comm n, pow_mul, mul_pow, pow_succ]
      ring

theorem longPrice (n : ℕ) :
    32*((n:ℝ)+1)^3 * loss (0.45^(12*(n+1))) ≤ 0.00221 * 0.000552^n := by
  rw [pow_mul]
  apply (scalePrice (z := 0.45^12) (by norm_num) (by norm_num) n).trans
  have hz : 32 * loss (0.45^12) ≤ 0.00221 := by norm_num [loss]
  exact mul_le_mul hz (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)

def Shift (P Q : Pair) (s : ℕ) (z : ℝ) : Prop :=
  |Real.log (P.small/Q.small)| ≤ 8*(s:ℝ)^3 * loss z ∧
  |Real.log (P.big/Q.big)| ≤ 16*(s:ℝ)^3 * loss z

theorem Shift.log {P Q : Pair} {s : ℕ} {z : ℝ} (h : Shift P Q s z) :
    |P.excess| ≤ |Q.excess| + 32*(s:ℝ)^3 * loss z := by
  have h₁ := h.1
  have h₂ := h.2
  rw [Real.log_div P.s.ne' Q.s.ne', abs_le] at h₁
  rw [Real.log_div P.b.ne' Q.b.ne', abs_le] at h₂
  unfold Pair.excess
  rw [Real.log_div (pow_pos P.s 2).ne' P.b.ne', Real.log_pow,
    Real.log_div (pow_pos Q.s 2).ne' Q.b.ne', Real.log_pow]
  norm_num
  rw [abs_le]
  have t : |2 * Real.log Q.small - Real.log Q.big| ≤ |2 * Real.log Q.small - Real.log Q.big| :=
    le_rfl
  rw [abs_le] at t
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,t.1,t.2]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
