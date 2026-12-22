module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Rational

/-!
# Certified character coefficients of the actual SU(2) Wilson plaquette kernel

Use the Weyl character formula (second-kind Chebyshev polynomial in half the
fundamental trace), in the convention where a spin `m/2` character has
dimension `m + 1`. The raw character coefficient is its Haar pairing with the
single-plaquette kernel, and normalization divides by the trivial coefficient
and the dimension. This is the relative character-expansion convention of
[Billò–Caselle–D’Adda–Panzeri, Eqs. (12) and (19)](https://arxiv.org/abs/hep-lat/9601020).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open _root_.MeasureTheory Set

/-- The actual one-plaquette Boltzmann factor in the existing Wilson action. -/
def wilsonPlaquetteKernel (β : ℝ) (U : SUN 2) : ℝ :=
  Real.exp (-β * (1 - halfTrace U))

/-- Weyl character of spin `m/2` in the fundamental half-trace variable. -/
def spinCharacter (m : ℕ) (U : SUN 2) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (halfTrace U)

/-- The whole Wilson Boltzmann weight is the product of the local kernels.
This is a pointwise identity, not independence of the plaquette holonomies. -/
theorem boltzmannWeight_eq_prod_wilsonPlaquetteKernel {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U : GaugeConfig 2 L) :
    boltzmannWeight β U = ∏ p : Plaquette4D L, wilsonPlaquetteKernel β (plaquetteHolonomy U p) := by
  rw [boltzmannWeight, wilsonAction, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp [wilsonPlaquetteKernel, halfTrace, neg_mul]

/-- The Haar coefficient multiplying the unnormalized Weyl character. -/
def wilsonCharacterCoeff (m : ℕ) (β : ℝ) : ℝ :=
  ∫ U : SUN 2, wilsonPlaquetteKernel β U * spinCharacter m U ∂(sunHaar 2)

/-- The relative coefficient when characters are multiplied by their dimensions
in the Wilson expansion. This definition also works at zero coupling. -/
def wilsonNormalizedCoeff (m : ℕ) (β : ℝ) : ℝ :=
  wilsonCharacterCoeff m β / (((m+1 : ℕ) : ℝ) * wilsonCharacterCoeff 0 β)

theorem spinCharacter_angle (m : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((m+1 : ℕ) : ℝ)*θ) := by
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] using
    Polynomial.Chebyshev.U_real_cos θ (m : ℤ)


@[simp] theorem spinCharacter_zero (U : SUN 2) : spinCharacter 0 U = 1 := by
  simp [spinCharacter]

@[simp] theorem spinCharacter_one (U : SUN 2) : spinCharacter 1 U = U.1.trace.re := by
  simp [spinCharacter, halfTrace]
  ring

/-- The character as a function of the conjugacy angle, including the
endpoints in this denominator-free form. -/
theorem spinCharacter_mul_sin_of_halfTrace_eq_cos (m : ℕ) (U : SUN 2) {θ : ℝ}
    (hθ : halfTrace U = Real.cos θ) :
    spinCharacter m U * Real.sin θ = Real.sin (((m+1 : ℕ) : ℝ)*θ) := by
  rw [spinCharacter, hθ]
  exact spinCharacter_angle m θ

theorem wilsonCharacterCoeff_eq_besselDifference (m : ℕ) (β : ℝ) :
    wilsonCharacterCoeff m β =
      Real.exp (-β) * (modifiedBesselI m β - modifiedBesselI (m+2) β) := by
  let P := Polynomial.Chebyshev.U ℝ (m : ℤ)
  let f (x : ℝ) := Real.exp (-β*(1-x)) * P.eval x
  have hp : Continuous (fun x : ℝ => P.eval x) := P.continuous
  have hf : Continuous f := by dsimp [f]; fun_prop
  let c (n : ℕ) (θ : ℝ) := Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ)*θ)
  have hc (n) : Continuous (c n) := by dsimp [c]; fun_prop
  unfold wilsonCharacterCoeff
  change (∫ U : SUN 2, f (halfTrace U) ∂(sunHaar 2)) = _
  rw [integral_halfTrace_sunHaar f hf]
  have hAngle :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.exp (-β)/2) * (c m θ - c (m+2) θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let a : ℝ := ((m+1 : ℕ) : ℝ)*θ
    have hm : (m : ℝ)*θ = a-θ := by dsimp [a]; push_cast; ring
    have hmp : ((m+2 : ℕ) : ℝ)*θ = a+θ := by dsimp [a]; push_cast; ring
    have htrig : P.eval (Real.cos θ) * Real.sin θ = Real.sin a :=
      spinCharacter_angle m θ
    dsimp only [f, c]
    rw [show -β * (1-Real.cos θ) = -β + β*Real.cos θ by ring, Real.exp_add, hm, hmp,
      Real.cos_sub, Real.cos_add]
    calc
      _ = (Real.exp (-β) * Real.exp (β*Real.cos θ)) *
          (Real.sin θ * (P.eval (Real.cos θ) * Real.sin θ)) := by ring
      _ = _ := by rw [htrig]; ring
  rw [hAngle, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  change _ = Real.exp (-β) * ((∫ θ in (0 : ℝ)..Real.pi, c m θ) / Real.pi -
    (∫ θ in (0 : ℝ)..Real.pi, c (m+2) θ) / Real.pi)
  ring

theorem wilsonCharacterCoeff_eq_bessel (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    wilsonCharacterCoeff m β =
      Real.exp (-β) * (2 * ((m+1 : ℕ) : ℝ) * modifiedBesselI (m+1) β / β) := by
  rw [wilsonCharacterCoeff_eq_besselDifference, ← modifiedBesselI_three_term]
  congr 1
  field_simp

theorem wilsonCharacterCoeff_pos (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < wilsonCharacterCoeff m β := by
  rw [wilsonCharacterCoeff_eq_bessel m hβ]
  exact mul_pos (Real.exp_pos _) (div_pos
    (mul_pos (by positivity) (modifiedBesselI_pos (m+1) hβ)) hβ)

private theorem modifiedBesselI_zero_coupling (n : ℕ) :
    modifiedBesselI n 0 = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [modifiedBesselI, Real.pi_ne_zero]
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h (θ : ℝ) :
        HasDerivAt (fun x : ℝ => Real.sin ((n : ℝ)*x) / (n : ℝ))
          (Real.cos ((n : ℝ)*θ)) θ := by
      have hsin := ((Real.hasDerivAt_sin ((n : ℝ)*θ)).comp θ
        ((hasDerivAt_id' θ).const_mul (n : ℝ))).div_const (n : ℝ)
      simpa only [Function.comp_def, mul_one, mul_div_cancel_right₀ _ hnR] using hsin
    have hcont : Continuous (fun θ : ℝ => Real.cos ((n : ℝ)*θ)) := by fun_prop
    rw [modifiedBesselI, ite_eq_right hn]
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
      (hcont.intervalIntegrable _ _), Real.sin_nat_mul_pi]
    simp

theorem wilsonNormalizedCoeff_eq_normalizedRatio (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    wilsonNormalizedCoeff m β = normalizedRatio m β := by
  rcases eq_or_lt_of_le hβ with rfl | hb
  · have h0 : wilsonCharacterCoeff 0 0 = 1 := by
      norm_num [wilsonCharacterCoeff_eq_besselDifference, modifiedBesselI_zero_coupling]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [wilsonNormalizedCoeff, h0]
    · rw [normalizedRatio_beta_zero hm]
      simp [wilsonNormalizedCoeff, wilsonCharacterCoeff_eq_besselDifference m,
        modifiedBesselI_zero_coupling, hm]
  · rw [normalizedRatio_eq_I m hb, wilsonNormalizedCoeff,
      wilsonCharacterCoeff_eq_bessel m hb, wilsonCharacterCoeff_eq_bessel 0 hb]
    have hm : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hI := (modifiedBesselI_pos 1 hb).ne'
    have he := (Real.exp_pos (-β)).ne'
    norm_num
    field_simp [hm, hI, he, hb.ne']


/-- All positive-spin coefficients vanish at zero coupling. -/
theorem wilsonNormalizedCoeff_beta_zero {m : ℕ} (hm : m ≠ 0) :
    wilsonNormalizedCoeff m 0 = 0 :=
  (wilsonNormalizedCoeff_eq_normalizedRatio m le_rfl).trans (normalizedRatio_beta_zero hm)

theorem wilsonNormalizedCoeff_eq_besselRatio (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    wilsonNormalizedCoeff m β = modifiedBesselI (m+1) β / modifiedBesselI 1 β :=
  (wilsonNormalizedCoeff_eq_normalizedRatio m hβ.le).trans (normalizedRatio_eq_I m hβ)

/-- The spin-zero coefficient is exactly one throughout the nonnegative domain. -/
theorem wilsonNormalizedCoeff_spin_zero {β : ℝ} (hβ : 0 ≤ β) :
    wilsonNormalizedCoeff 0 β = 1 := by
  rw [wilsonNormalizedCoeff_eq_normalizedRatio 0 hβ, normalizedRatio_spin_zero]

theorem wilsonNormalizedCoeff_pos (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < wilsonNormalizedCoeff m β := by
  unfold wilsonNormalizedCoeff
  exact div_pos (wilsonCharacterCoeff_pos m hβ)
    (mul_pos (by positivity) (wilsonCharacterCoeff_pos 0 hβ))

/-- Strictly increasing with positive coupling for every positive spin. -/
theorem wilsonNormalizedCoeff_strictMono (m : ℕ) (hm : 0 < m) :
    StrictMonoOn (wilsonNormalizedCoeff m) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hxp : 0 < x := hx
  have hyp : 0 < y := hy
  rw [wilsonNormalizedCoeff_eq_normalizedRatio m hxp.le,
    wilsonNormalizedCoeff_eq_normalizedRatio m hyp.le]
  exact normalizedRatio_strictMono m hm hx hy hxy

theorem wilsonNormalizedCoeff_succ_lt (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    wilsonNormalizedCoeff (m+1) β < wilsonNormalizedCoeff m β := by
  rw [wilsonNormalizedCoeff_eq_normalizedRatio _ hβ.le,
    wilsonNormalizedCoeff_eq_normalizedRatio _ hβ.le]
  exact normalizedRatio_succ_lt m hβ

/-- Main downstream API: a rational enclosure for the actual Haar Wilson
coefficient at an arbitrary real coupling in a nonnegative rational interval. -/
theorem wilsonNormalizedCoeff_mem_rationalInterval {x y : ℚ} (hx : 0 ≤ x) (d m : ℕ)
    {β : ℝ} (hβ : β ∈ Icc (x : ℝ) (y : ℝ)) :
    wilsonNormalizedCoeff m β ∈ Icc
      ((normalizedRationalBounds x d m).1 : ℝ) ((normalizedRationalBounds y d m).2 : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  rw [wilsonNormalizedCoeff_eq_normalizedRatio m (hxR.trans hβ.1)]
  exact normalizedRatio_mem_rationalInterval hx d m hβ


/-- Use an exact rational calculation to widen the recursive bracket to
caller-chosen output endpoints, without manually reasoning about real casts. -/
theorem wilsonNormalizedCoeff_mem_checkedInterval {x y l u : ℚ} (hx : 0 ≤ x) (d m : ℕ)
    {β : ℝ} (hβ : β ∈ Icc (x : ℝ) (y : ℝ))
    (hl : l ≤ (normalizedRationalBounds x d m).1)
    (hu : (normalizedRationalBounds y d m).2 ≤ u) :
    wilsonNormalizedCoeff m β ∈ Icc (l : ℝ) (u : ℝ) := by
  have hlR : (l : ℝ) ≤ (normalizedRationalBounds x d m).1 := by exact_mod_cast hl
  have huR : ((normalizedRationalBounds y d m).2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have h := wilsonNormalizedCoeff_mem_rationalInterval hx d m hβ
  exact ⟨hlR.trans h.1, h.2.trans huR⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
