module

public import TruthMines.MontgomeryPairs.Parameters
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The critical zeros, the mollifier and the prime sum

The line is parameterized by height. The order of vanishing determines
the number of indices for a given ordinate.
-/

@[expose] public section

noncomputable section

open Real Finset Filter

namespace TruthMines.MontgomeryPairs.Xu

def ρ (t : ℝ) : ℂ := 1/2 + t * Complex.I

def labels (z : Spectrum) (t : ℝ) : Finset ℕ :=
  (range (z.n t)).filter fun i => z.γ i = t

/-- All positive critical-line ordinates with their analytic multiplicities.
Under RH these give all the nontrivial zeros in the upper half-plane. -/
def CriticalZeros (z : Spectrum) : Prop :=
  (∀ i, 0 < z.γ i) ∧ ∀ t > 0, analyticOrderAt riemannZeta (ρ t) = (labels z t).card

def terms (X a : ℝ) : Finset ℕ := Finset.Icc 1 ⌊exp (a * scale X)⌋₊

def B (X : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ terms X θ, (ArithmeticFunction.moebius n : ℂ) * (taper (log n / scale X) : ℂ) *
    Complex.exp (-s * (log n : ℝ))

def J (X : ℝ) (s : ℂ) : ℂ :=
  (∑ n ∈ terms X ψ, (ArithmeticFunction.vonMangoldt n : ℂ) * (k (log n / scale X) : ℂ) *
    Complex.exp (-s * (log n : ℝ))) / (scale X : ℂ)

def product (X : ℝ) (s : ℂ) : ℂ := riemannZeta s * B X s

def D (X t : ℝ) : ℂ := deriv riemannZeta (ρ t) * B X (ρ t) / (scale X : ℂ)

def Q (X t : ℝ) : ℂ := J X (ρ t) + offset

/-- On the line, multiplying by −i before taking the real part selects
the imaginary part of the mollified zeta function. -/
def data (z : Spectrum) (W : ℝ → ℝ) (X : ℝ) : Data where
  w i := W (z.γ i / X)
  f t := (-Complex.I * product X (ρ t)).re
  f' t := (deriv (product X) (ρ t)).re
  f'' t := -(deriv (deriv (product X)) (ρ t)).im
  D i := D X (z.γ i)
  Q i := Q X (z.γ i)

variable {z : Spectrum} {W : ℝ → ℝ} {X : ℝ}

private theorem analytic_zeta (t : ℝ) : AnalyticAt ℂ riemannZeta (ρ t) := by
  apply analyticOn_riemannZeta
  change ρ t ≠ 1
  intro h
  have he := congrArg Complex.re h
  norm_num [ρ] at he

private theorem analytic_B (t : ℝ) : AnalyticAt ℂ (B X) (ρ t) := by
  apply Differentiable.analyticAt
  unfold B
  fun_prop

private theorem analytic_product (t : ℝ) : AnalyticAt ℂ (product X) (ρ t) :=
  (analytic_zeta t).mul (analytic_B t)

private theorem label (z : Spectrum) (i : ℕ) : i ∈ labels z (z.γ i) :=
  mem_filter.mpr ⟨mem_range.mpr ((z.count i _).mpr le_rfl),rfl⟩

private theorem CriticalZeros.zero (h : CriticalZeros z) (i : ℕ) :
    riemannZeta (ρ (z.γ i)) = 0 := by
  apply apply_eq_zero_of_analyticOrderAt_ne_zero
  rw [h.2 _ (h.1 i)]
  exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i,label z i⟩).ne'

private theorem CriticalZeros.multiple (h : CriticalZeros z) (i : ℕ)
    (hi : z.γ i = z.γ (i+1)) : deriv riemannZeta (ρ (z.γ i)) = 0 := by
  by_contra he
  have ha := (analytic_zeta _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (h.zero i) he
  rw [h.2 _ (h.1 i)] at ha
  have hb : (labels z (z.γ i)).card = 1 := by exact_mod_cast ha
  have hc : i+1 ∈ labels z (z.γ i) := by rw [hi]; exact label z (i+1)
  have := one_lt_card.mpr ⟨i,label z i,i+1,hc,by omega⟩
  omega

private theorem CriticalZeros.deriv (h : CriticalZeros z) (i : ℕ) :
    deriv (product X) (ρ (z.γ i)) = deriv riemannZeta (ρ (z.γ i)) * B X (ρ (z.γ i)) := by
  have hd := ((analytic_zeta (z.γ i)).differentiableAt.hasDerivAt.mul
    (analytic_B (X := X) (z.γ i)).differentiableAt.hasDerivAt)
  rw [h.zero, zero_mul, add_zero] at hd
  exact hd.deriv

theorem data_zero (h : CriticalZeros z) (i : ℕ) :
    (data z W X).f (z.γ i) = 0 := by
  simp [data,product,h.zero]

theorem data_multiple (h : CriticalZeros z) (i : ℕ) (hi : z.γ i = z.γ (i+1)) :
    (data z W X).f' (z.γ i) = 0 := by
  simp [data,h.deriv,h.multiple i hi]

theorem data_detector (h : CriticalZeros z) (hs : 0 < scale X) (i : ℕ) :
    (data z W X).f' (z.γ i) = scale X * ((data z W X).D i).re := by
  simp only [data,h.deriv,D, Complex.div_ofReal_re]
  field_simp

private theorem line (t : ℝ) :
    HasDerivAt (fun s : ℂ => 1/2+s*Complex.I) Complex.I (t : ℂ) := by
  simpa only [one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const Complex.I).const_add (1/2))

theorem data_deriv (t : ℝ) : HasDerivAt (data z W X).f ((data z W X).f' t) t := by
  have h := ((((analytic_product (X := X) t).differentiableAt.hasDerivAt.comp (t:ℂ)
    (line t)).const_mul (-Complex.I))).real_of_complex
  rw [show -Complex.I * (deriv (product X) (ρ t) * Complex.I) = deriv (product X) (ρ t) by
    rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]] at h
  exact h

theorem data_deriv' (t : ℝ) : HasDerivAt (data z W X).f' ((data z W X).f'' t) t := by
  have h := ((analytic_product (X := X) t).deriv.differentiableAt.hasDerivAt.comp (t:ℂ)
    (line t)).real_of_complex
  rw [Complex.mul_I_re] at h
  exact h

theorem product_second_continuous : Continuous (fun t => deriv (deriv (product X)) (ρ t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (analytic_product t).deriv.deriv.continuousAt.comp
    (show ContinuousAt ρ t by unfold ρ; fun_prop)

theorem data_continuous : Continuous (data z W X).f'' :=
  (Complex.continuous_im.comp product_second_continuous).neg

end TruthMines.MontgomeryPairs.Xu
