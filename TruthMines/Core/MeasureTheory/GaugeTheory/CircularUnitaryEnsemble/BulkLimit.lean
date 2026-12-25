/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.Law
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.GeomSum

/-! # Dyson bulk sine-kernel limit

For angular spacing 2π/N, the normalized Fourier kernel converges to
the sine kernel up to a harmless unitary phase. That phase cancels in
every fixed-order determinant. All real microscopic coordinates,
including collisions, are covered. No limit point-process construction
is assumed or claimed.

Forrester–Shen, *Finite size corrections in the bulk for circular beta
ensembles*, Forum of Mathematics, Sigma (2026) 14:e105, §1.1, eq. (1.5).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Topology
open Matrix Finset MeasureTheory Filter
open TruthMines.Core
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

variable {N k : ℕ}

/-- Rank-one unitary point at the real angle t. -/
def circlePhase (t : ℝ) : UN 1 :=
  un1Scalar (z:=Complex.exp ((t:ℂ)*Complex.I)) (by simp [Complex.norm_exp,Complex.mul_re])

@[simp] private theorem circlePhase_entry (t : ℝ) :
    un1Entry (circlePhase t) = Complex.exp ((t:ℂ)*Complex.I) := un1Entry_scalar _

private theorem circlePhase_conj (t : ℝ) :
    star (un1Entry (circlePhase t)) = Complex.exp (-((t:ℂ)*Complex.I)) := by
  have h := un1Entry_norm (circlePhase t)
  have he : star (un1Entry (circlePhase t)) = (un1Entry (circlePhase t))⁻¹ := by
    symm
    apply (mul_eq_one_iff_inv_eq₀ (un1Entry_ne_zero _)).1
    rw [complex_mul_star_eq_norm_sq,h]
    norm_num
  rw [he,circlePhase_entry,Complex.exp_neg]

/-- Angular microscopic coordinate with mean eigenvalue spacing one. -/
def microscopic (N : ℕ) (x : ℝ) : UN 1 := circlePhase (2 * Real.pi * x / N)

theorem microscopic_kernel_geom (N : ℕ) (x y : ℝ) :
    kernel N (microscopic N x) (microscopic N y) =
      ∑ m : Fin N, Complex.exp (((2*Real.pi*(x-y):ℝ):ℂ)*Complex.I/(N:ℂ)) ^ (m:ℕ) := by
  unfold kernel microscopic
  apply Finset.sum_congr rfl
  intro m hm
  rw [star_pow,circlePhase_conj,circlePhase_entry,← mul_pow,← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Exact nonzero-argument geometric-average limit. -/
private theorem geom_average_limit (a : ℂ) (ha : a≠0) :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹ * ∑ m : Fin n, Complex.exp (a/n) ^ (m:ℕ)) atTop
      (𝓝 ((Complex.exp a-1)/a)) := by
  have hz0 : Tendsto (fun n : ℕ => a/(n:ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have hn : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
  have hzne : ∀ᶠ n : ℕ in atTop, a/(n:ℂ) ≠ 0 := hn.mono (fun n hn => div_ne_zero ha (by exact_mod_cast hn.ne'))
  have hz : Tendsto (fun n : ℕ => a/(n:ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz0,by simpa using hzne⟩
  have hd : Tendsto (fun z : ℂ => z⁻¹*(Complex.exp z-1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Complex.hasDerivAt_exp 0).tendsto_slope_zero
  have hden : Tendsto (fun n : ℕ => (Complex.exp (a/n)-1)*(n:ℂ)) atTop (𝓝 a) := by
    have h := (hd.comp hz).const_mul a
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hn] with n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change a * ((a/(n:ℂ))⁻¹*(Complex.exp (a/n)-1)) = _
    field_simp
  have hne := hden.eventually_ne ha
  have hd' := (tendsto_const_nhds (x:=Complex.exp a-1)).div hden ha
  apply hd'.congr'
  filter_upwards [hn,hne] with n hn hne
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha' : Complex.exp (a/(n:ℂ)) ≠ 1 := by
    intro he
    exact hne (by rw [he,sub_self,zero_mul])
  change (Complex.exp a-1)/((Complex.exp (a/(n:ℂ))-1)*(n:ℂ)) = _
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq ha',← Complex.exp_nat_mul]
  have he : (n:ℂ)*(a/(n:ℂ)) = a := by field_simp
  rw [he]
  field_simp

private theorem exp_ratio_sinc (t : ℝ) (ht : t≠0) :
    (Complex.exp (2*(t:ℂ)*Complex.I)-1)/(2*(t:ℂ)*Complex.I) =
      Complex.exp ((t:ℂ)*Complex.I) * (Real.sinc t:ℂ) := by
  have hdiff : Complex.exp ((t:ℂ)*Complex.I)-Complex.exp (-((t:ℂ)*Complex.I)) =
      2*Complex.I*(Real.sin t:ℂ) := by
    rw [show -((t:ℂ)*Complex.I) = (-(t:ℂ))*Complex.I by ring,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  have hfac : Complex.exp (2*(t:ℂ)*Complex.I)-1 =
      Complex.exp ((t:ℂ)*Complex.I) *
        (Complex.exp ((t:ℂ)*Complex.I)-Complex.exp (-((t:ℂ)*Complex.I))) := by
    rw [mul_sub,← Complex.exp_add,← Complex.exp_add]
    rw [add_neg_cancel,Complex.exp_zero]
    congr 2
    ring
  rw [hfac,hdiff,Real.sinc_of_ne_zero ht,Complex.ofReal_div]
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
  field_simp [Complex.I_ne_zero]

theorem microscopic_kernel_limit (x y : ℝ) :
    Tendsto (fun N : ℕ => (N:ℂ)⁻¹ * kernel N (microscopic N x) (microscopic N y)) atTop
      (𝓝 (Complex.exp (((Real.pi*(x-y):ℝ):ℂ)*Complex.I) * (Real.sinc (Real.pi*(x-y)):ℂ))) := by
  let t := Real.pi*(x-y)
  by_cases ht : t=0
  · have hxy : x=y := by dsimp [t] at ht; exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left Real.pi_ne_zero)
    subst y
    have he : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    simp only [sub_self,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Real.sinc_zero,
      Complex.ofReal_one,mul_one]
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [kernel_self]
    exact (inv_mul_cancel₀ (by exact_mod_cast hn.ne')).symm
  · have ha : (2:ℂ)*(t:ℂ)*Complex.I≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ht)) Complex.I_ne_zero
    have h := geom_average_limit _ ha
    rw [exp_ratio_sinc t ht] at h
    apply h.congr'
    filter_upwards [] with n
    rw [microscopic_kernel_geom]
    congr 2
    dsimp [t]
    push_cast
    ring_nf

/-- Full all-k Dyson bulk sine-kernel limit in the microscopic
coordinates, with the harmless Fourier phase exactly canceled. -/
theorem microscopic_correlation_limit (x : Fin k → ℝ) :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹)^k * correlationDeterminant N (fun i => microscopic N (x i))) atTop
      (𝓝 (Matrix.of fun i j => (Real.sinc (Real.pi*(x i-x j)):ℂ)).det) := by
  let A (N : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j => (N:ℂ)⁻¹ * kernel N (microscopic N (x i)) (microscopic N (x j))
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
    Complex.exp (((Real.pi*(x i-x j):ℝ):ℂ)*Complex.I) * (Real.sinc (Real.pi*(x i-x j)):ℂ)
  have hA : Tendsto A atTop (𝓝 B) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact microscopic_kernel_limit (x i) (x j)
  have hd : Tendsto (fun N => (A N).det) atTop (𝓝 B.det) := continuous_id.matrix_det.continuousAt.tendsto.comp hA
  let C : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (Real.sinc (Real.pi*(x i-x j)):ℂ)
  let p (i : Fin k) := Complex.exp (((Real.pi*x i:ℝ):ℂ)*Complex.I)
  have hB : B = Matrix.of (fun i j => p i * (p j)⁻¹ * C i j) := by
    ext i j
    dsimp [B,C,p]
    rw [← Complex.exp_neg,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdet : B.det = C.det := by
    rw [hB]
    have he : (Matrix.of fun i j => p i * (p j)⁻¹ * C i j) =
      Matrix.of fun i j => p i * (Matrix.of fun i j => (p j)⁻¹ * C i j) i j := by
      ext i j
      simp [mul_assoc]
    rw [he,Matrix.det_mul_column,Matrix.det_mul_row,← mul_assoc,← Finset.prod_mul_distrib]
    simp [p]
  rw [hdet] at hd
  apply hd.congr'
  filter_upwards [] with n
  have he : A n = (n:ℂ)⁻¹ • (Matrix.of fun i j => kernel n (microscopic n (x i)) (microscopic n (x j))) := by
    ext i j
    rfl
  rw [he,Matrix.det_smul,Fintype.card_fin,correlationDeterminant]

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
