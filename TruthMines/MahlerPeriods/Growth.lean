module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Exponential approximation spaces

We measure size along an arbitrary free ultrafilter. This lets a finite union of
exceptional rational subspaces yield an actual linear relation among germs.
We also use coarser quotients of complex sequences, killing an exponentially
small error. They are vector spaces: multiplication with a growing sequence
requires an explicit change of precision.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter

/-- A single free ultrafilter is used at every degree and precision.
It can be chosen to concentrate on any prescribed infinite set of scales. -/
class Sampling where
  filter : Ultrafilter ℕ
  free : filter.toFilter ≤ atTop

abbrev standardSampling : Sampling := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩

abbrev along [Sampling] := Sampling.filter.toFilter

theorem along_le [Sampling] : along ≤ atTop := Sampling.free

/-- Exponential scale with real exponent. -/
def scale (a : ℝ) (n : ℕ) := Real.exp (a * n)

theorem scale_pos (a : ℝ) (n : ℕ) : 0 < scale a n := Real.exp_pos _

@[simp] theorem scale_zero (n : ℕ) : scale 0 n = 1 := by simp [scale]

theorem scale_mono {a b : ℝ} (h : a ≤ b) (n : ℕ) : scale a n ≤ scale b n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem scale_add (a b : ℝ) (n : ℕ) : scale (a + b) n = scale a n * scale b n := by
  rw [scale, add_mul, Real.exp_add, scale, scale]

theorem scale_pow (a : ℝ) (n k : ℕ) : scale a n ^ k = scale (k * a) n := by
  rw [scale, scale, mul_assoc, Real.exp_nat_mul]

theorem eventually_le_scale {a : ℝ} (h : 0 < a) (c : ℝ) :
    ∀ᶠ n in atTop, c ≤ scale a n := by
  have ht : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  exact (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop c)

theorem absorb {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ n in atTop, c * scale a n ≤ scale b n := by
  filter_upwards [eventually_le_scale (sub_pos.mpr h) c] with n hn
  exact (mul_le_mul_of_nonneg_right hn (scale_pos _ n).le).trans_eq
    (by rw [← scale_add, sub_add_cancel])

variable [Sampling]

/-- Complex sequences of size at most a constant times `exp (a * n)`. -/
def growth (a : ℝ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {u | ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in along, ‖u n‖ ≤ c * scale a n}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro u v ⟨c, hc, hu⟩ ⟨d, hd, hv⟩
    refine ⟨c + d, add_nonneg hc hd, ?_⟩
    filter_upwards [hu, hv] with n hn hm
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le ..).trans (add_le_add hn hm)
  smul_mem' := by
    rintro z u ⟨c, hc, hu⟩
    refine ⟨‖z‖ * c, mul_nonneg (norm_nonneg _) hc, ?_⟩
    filter_upwards [hu] with n hn
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

variable {a b : ℝ} {u v : ℕ → ℂ}

theorem mem_growth (h : ∀ᶠ n in along, ‖u n‖ ≤ scale a n) : u ∈ growth a :=
  ⟨1, zero_le_one, by simpa using h⟩

theorem growth.bound (h : u ∈ growth a) (hab : a < b) :
    ∀ᶠ n in along, ‖u n‖ ≤ scale b n := by
  obtain ⟨c, _, hc⟩ := h
  filter_upwards [hc, (absorb hab c).filter_mono along_le] with n hn hm
  exact hn.trans hm

theorem growth.mono (h : a ≤ b) : growth a ≤ growth b := by
  rintro u ⟨c, hc, hu⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hu] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left (scale_mono h n) hc)

theorem growth.const (z : ℂ) : (fun _ : ℕ => z) ∈ growth 0 :=
  ⟨‖z‖, norm_nonneg _, by simp⟩

theorem growth.one : (1 : ℕ → ℂ) ∈ growth 0 := growth.const _

theorem growth.mul (hu : u ∈ growth a) (hv : v ∈ growth b) : u * v ∈ growth (a + b) := by
  obtain ⟨c, hc, hu⟩ := hu
  obtain ⟨d, hd, hv⟩ := hv
  refine ⟨c * d, mul_nonneg hc hd, ?_⟩
  filter_upwards [hu, hv] with n hn hm
  rw [Pi.mul_apply, norm_mul, scale_add, mul_mul_mul_comm]
  exact mul_le_mul hn hm (norm_nonneg _) (mul_nonneg hc (scale_pos _ _).le)

theorem growth.pow (hu : u ∈ growth a) (k : ℕ) : u ^ k ∈ growth (k * a) := by
  induction k with
  | zero => simpa using growth.one
  | succ k ih => simpa [pow_succ, add_mul] using growth.mul ih hu

/-- Observations modulo exponentially small error of order `w`. -/
abbrev Sample (w : ℝ) := (ℕ → ℂ) ⧸ growth (-w)

def sample (w : ℝ) : (ℕ → ℂ) →ₗ[ℂ] Sample w := (growth (-w)).mkQ

theorem sample_eq_zero {w : ℝ} : sample w u = 0 ↔ u ∈ growth (-w) :=
  Submodule.Quotient.mk_eq_zero _

theorem sample_eq {w : ℝ} : sample w u = sample w v ↔ u - v ∈ growth (-w) := by
  rw [← sub_eq_zero, ← map_sub, sample_eq_zero]

/-- Passing rational sequences to germs preserves all ring operations. -/
abbrev GermQ := Germ along ℚ

def germ : (ℕ → ℚ) →+* GermQ := Germ.coeRingHom along

@[simp] theorem germ_smul (q : ℚ) (x : ℕ → ℚ) : germ (q • x) = q • germ x := rfl

theorem germ_eq_zero {x : ℕ → ℚ} : germ x = 0 ↔ ∀ᶠ n in along, x n = 0 :=
  Germ.coe_eq (g := (0 : ℕ → ℚ))

/-- Pointwise embedding into the complex numbers. -/
def complexify : (ℕ → ℚ) →ₐ[ℚ] (ℕ → ℂ) :=
  (RingHom.pi (fun i => (algebraMap ℚ ℂ).comp (Pi.evalRingHom _ i))).toRatAlgHom

omit [Sampling] in
@[simp] theorem complexify_apply (x : ℕ → ℚ) (n : ℕ) : complexify x n = (x n : ℂ) := rfl

theorem sample_of_germ_eq_zero {x : ℕ → ℚ} (w : ℝ) (h : germ x = 0) :
    sample w (complexify x) = 0 := by
  apply sample_eq_zero.mpr
  apply mem_growth
  filter_upwards [germ_eq_zero.mp h] with n hn
  simpa [hn] using (scale_pos (-w) n).le

end TruthMines.MahlerPeriods
