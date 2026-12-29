module

public import TruthMines.Results.SandglassCoupling.Average
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# A centered score attached to a conditional bit

The second moment bound controls what the local perturbation does
to arbitrary functions, including bits that have yet to be exposed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

structure Signal (p : Law Ω) where
  u : Ω → ℝ
  bound : ∀ a, |u a| ≤ 1
  zero : p.mean u = 0
  energy : p.mean (fun a ↦ u a ^ 2) ≤ 0.36

namespace Signal

variable {p : Law Ω} (s : Signal p)

def cross (f : Ω → ℝ) := p.mean (fun a ↦ s.u a * f a)

theorem cauchy (f : Ω → ℝ) : (s.cross f)^2 ≤ 0.36 * spread p f := by
  let c := s.cross f
  have he : p.mean (fun a ↦ s.u a * (f a-p.mean f)) = c := by
    simp only [mul_sub,Law.sub,Law.rmul,s.zero,zero_mul,sub_zero]
    rfl
  have hp := p.mean_nonneg
    (fun a ↦ sq_nonneg (0.36 * (f a - p.mean f) - c * s.u a))
  have hi (a : Ω) : (0.36 * (f a - p.mean f) - c * s.u a)^2 =
      0.36^2 * (f a - p.mean f)^2 - (0.72*c)*(s.u a*(f a-p.mean f)) + c^2 * s.u a^2 := by ring
  simp only [hi] at hp
  rw [Law.add,Law.sub,Law.mul,Law.mul,Law.mul,he] at hp
  change c^2 ≤ 0.36 * p.mean (fun a ↦ (f a - p.mean f)^2)
  linarith only [hp,mul_le_mul_of_nonneg_left s.energy (sq_nonneg c)]

end Signal

def factor (x : ℝ) := gain x / variance x

theorem factor_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ factor x :=
  div_nonneg (gain_nonneg _) (mul_nonneg hx (sub_nonneg.mpr hx'))

theorem factor_eq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    factor x * variance x = gain x := by
  by_cases hv : variance x = 0
  · have hh := gain_moment hx hx'
    rw [hv,mul_zero] at hh
    rw [hv,mul_zero]
    nlinarith
  exact div_mul_cancel₀ _ hv

theorem factor_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (factor x)^2 * variance x ≤ 0.36 := by
  rcases (mul_nonneg hx (sub_nonneg.mpr hx')).eq_or_lt with he|hv
  · rw [show variance x = 0 from he.symm,mul_zero]
    norm_num
  apply le_of_mul_le_mul_right _ (show 0 < variance x from hv)
  rw [mul_assoc,← sq,← mul_pow,factor_eq hx hx']
  exact gain_moment hx hx'

theorem factor_unit {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |factor x * (y-x)| ≤ 1 := by
  have hf := factor_nonneg hx hx'
  have he := factor_eq hx hx'
  have hlo : factor x * x ≤ 1 := by
    rcases hx'.eq_or_lt with he'|hl
    · simp [he',factor,variance]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
    rw [mul_assoc,one_mul,← variance,he]
    exact gain_right hx'
  have hhi : factor x * (1-x) ≤ 1 := by
    rcases hx.eq_or_lt with he'|hl
    · simp [← he',factor,variance]
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc,one_mul,mul_comm (1-x),← variance,he]
    exact gain_left hx
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,mul_nonneg hf hy,mul_le_mul_of_nonneg_left hy' hf]

def miss (X : Ω → Finset I) (i : I) := fun a ↦ off i (X a)

variable (p : Law Ω) (X : Ω → Finset I) (i : I)

omit [Fintype Ω] in
theorem bit_sq (a : Ω) : miss X i a ^ 2 = miss X i a := by
  unfold miss off
  split <;> norm_num

theorem bit_spread : spread p (miss X i) = variance (p.absent X i) := by
  rw [spread_eq]
  simp only [bit_sq]
  change p.absent X i - (p.absent X i)^2 = _
  unfold variance
  ring

def bitSignal : Signal p where
  u a := factor (p.absent X i) * (miss X i a - p.absent X i)
  bound a := factor_unit (p.absent_nonneg ..) (p.absent_le ..) (off_nonneg ..) (off_le ..)
  zero := by
    rw [Law.mul,Law.sub,Law.const]
    change factor (p.absent X i) * (p.absent X i - p.absent X i) = 0
    ring
  energy := by
    simp only [mul_pow,Law.mul]
    change factor (p.absent X i)^2 * spread p (miss X i) ≤ 0.36
    rw [bit_spread]
    exact factor_bound (p.absent_nonneg ..) (p.absent_le ..)

theorem bit_cross : (bitSignal p X i).cross (miss X i) = gain (p.absent X i) := by
  simp only [Signal.cross,bitSignal,mul_assoc,sub_mul,← sq,bit_sq,Law.mul,Law.sub]
  change factor (p.absent X i) * (p.absent X i - p.absent X i * p.absent X i) = _
  rw [← mul_one_sub]
  exact factor_eq (p.absent_nonneg ..) (p.absent_le ..)


end TruthMines.Sandglass.Antithetic
