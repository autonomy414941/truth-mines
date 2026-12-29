module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TruthMines.Results.VectorGroupMPoints.VectorGroupAdeles

/-!
# Archimedean Fubini–Study Fourier Transform, Euler–Beta Volume, and Vertical-Strip Rapid Decay

This module evaluates and bounds the archimedean local and global Fubini–Study Fourier transforms
appearing in the additive Poisson summation expansion of `vector_group_poisson_zeta`:
1. Sharp `L¹(ℝ^ι)` integrability on `2 · Re(α) > #ι` via weighted AM-GM domination by a product of
   one-dimensional Cauchy-power kernels, together with closed Schwinger / Gaussian-Mellin evaluation
   at zero frequency matching `archTamagawaFactor V m` at the adjoint-rigid abscissa `s = a`.
2. Holomorphicity (`DifferentiableOn ℂ`) on `{s : ℂ | ∀ θ, dim_θ / λ_θ < s.re}` and arbitrary-order
   `O_K((1 + ‖s‖)^K / (1 + archVectorNorm V ξ)^K)` rapid decay across vertical strips via iterated
   one-dimensional integration by parts along the maximal dual coordinate.
3. Discrete dual-lattice power summability `Summable (fun ξ : DualVectorLattice V => 1 / (1 + archVectorNorm V ξ.1)^K)`
   for sufficiently large `K : ℕ`.
-/

open Filter Finset MeasureTheory Set Topology
open scoped Classical BigOperators ENNReal NNReal NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.VectorGroupMPoints

/-! ## 1. Euclidean Fubini–Study Integrability and Schwinger Closed Evaluation -/

/-- Euclidean Fubini–Study Fourier transform on `ι → ℝ`:
`F_ι(α, ω) = ∫_{x : ι → ℝ} (1 + ∑_i x_i²)^{-α} · phase(-∑_i ω_i x_i) dx`. -/
private def euclidFSFourier {ι : Type*} [Fintype ι] (α : ℂ) (ω : ι → ℝ) : ℂ :=
  ∫ x : ι → ℝ,
    ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) *
      Thesis.phase (-∑ i : ι, ω i * x i)

private lemma one_le_one_add_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (1 : ℝ) ≤ 1 + ∑ i : ι, (x i) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma zero_lt_one_add_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (0 : ℝ) < 1 + ∑ i : ι, (x i) ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_sum_sq x)

private lemma cpow_ofReal_pos_eq_cexp {A : ℝ} (hA : 0 < A) (z : ℂ) :
    (A : ℂ) ^ z = Complex.exp (z * (Real.log A : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
    ← Complex.ofReal_log hA.le, mul_comm]

private lemma norm_cpow_ofReal_pos {A : ℝ} (hA : 0 < A) (z : ℂ) :
    ‖(A : ℂ) ^ z‖ = A ^ z.re := by
  rw [cpow_ofReal_pos_eq_cexp hA z, Complex.norm_exp]
  have hre : (z * (Real.log A : ℂ)).re = z.re * Real.log A := by
    simp [Complex.mul_re]
  rw [hre, Real.rpow_def_of_pos hA, mul_comm]

/-- Weighted AM-GM domination: for any nonempty finite index set `ι`, any `β > 0`, and any
`x : ι → ℝ`, `(1 + ∑_i x_i²)^{-β} ≤ ∏_i (1 + x_i²)^{-β / #ι}`. -/
private lemma rpow_one_add_sum_sq_le_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℝ) :
    (1 + ∑ i : ι, (x i) ^ 2) ^ (-β) ≤
      ∏ i : ι, (1 + (x i) ^ 2) ^ (-β / (Fintype.card ι : ℝ)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hw_nn : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hd_pos.le
  have hw_sum : ∑ _i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  have hz_nn : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ 1 + (x i) ^ 2 :=
    fun i _ => by positivity
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun i => 1 + (x i) ^ 2) hw_nn hw_sum hz_nn
  have harith :
      (∑ i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ * (1 + (x i) ^ 2)) ≤
        1 + ∑ i : ι, (x i) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hd_pos.ne']
    have hsum_nn : (0 : ℝ) ≤ ∑ i : ι, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinv_le : (Fintype.card ι : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_one
    linarith [mul_le_of_le_one_left hsum_nn hinv_le]
  have hprod_pos : (0 : ℝ) < ∏ i : ι, (1 + (x i) ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by positivity) _
  have hle : ∏ i : ι, (1 + (x i) ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹) ≤
      1 + ∑ i : ι, (x i) ^ 2 := hamgm.trans harith
  have hrpow := Real.rpow_le_rpow_of_nonpos hprod_pos hle (neg_nonpos.mpr hβ)
  have hprod_rpow :
      (∏ i : ι, (1 + (x i) ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹)) ^ (-β) =
        ∏ i : ι, (1 + (x i) ^ 2) ^ (-β / (Fintype.card ι : ℝ)) := by
    rw [← Real.finsetProd_rpow univ
      (fun i : ι => (1 + (x i) ^ 2) ^ ((Fintype.card ι : ℝ)⁻¹))
      (fun i _ => Real.rpow_nonneg (by positivity) _) (-β)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (by positivity), inv_mul_eq_div]
  rwa [hprod_rpow] at hrpow

/-- One-dimensional integrability of `(1 + t²)^{-γ}` on `ℝ` for every `γ > 1 / 2`. -/
private lemma integrable_rpow_one_add_sq {γ : ℝ} (hγ : (1 : ℝ) / 2 < γ) :
    Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) := by
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) := by
    refine Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) ?_
    intro t; left; positivity
  have h_ic : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) (Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have h_ioi : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) (Ioi (1 : ℝ)) := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-2 * γ)) (Ioi (1 : ℝ)) := by
      rw [integrableOn_Ioi_rpow_iff zero_lt_one]
      linarith
    refine hpow.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : t ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left zero_le_one
    calc
      (1 + t ^ 2) ^ (-γ) ≤ (t ^ 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht_pos) h1 (by linarith)
      _ = (t ^ (2 : ℝ)) ^ (-γ) := by rw [Real.rpow_two]
      _ = t ^ (-2 * γ) := by rw [← Real.rpow_mul ht_pos.le]; ring_nf
  have h_iio : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) (Iio (-1 : ℝ)) := by
    have hcomp : IntegrableOn (fun t : ℝ => (1 + (-t) ^ 2) ^ (-γ)) ((Neg.neg) ⁻¹' Ioi (1 : ℝ)) := by
      have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun u : ℝ => (1 + u ^ 2) ^ (-γ)) (s := Ioi 1)
      exact hm.mpr h_ioi
    have hpre : (Neg.neg) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre] at hcomp
    simpa [neg_sq] using hcomp
  have hunion : (univ : Set ℝ) = Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, hunion]
  exact (h_iio.union h_ic).union h_ioi

/-- Sharp multivariable integrability of `(1 + ∑_i x_i²)^{-β}` on `ι → ℝ` for `β > #ι / 2`. -/
private lemma integrable_rpow_one_add_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : (Fintype.card ι : ℝ) / 2 < β) :
    Integrable (fun x : ι → ℝ => (1 + ∑ i : ι, (x i) ^ 2) ^ (-β)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  have hγ : (1 : ℝ) / 2 < β / (Fintype.card ι : ℝ) := by
    rw [lt_div_iff₀ hd_pos]
    linarith
  have h1d : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-β / (Fintype.card ι : ℝ))) := by
    simpa [neg_div] using integrable_rpow_one_add_sq hγ
  have hprod : Integrable (fun x : ι → ℝ =>
      ∏ i : ι, (1 + (x i) ^ 2) ^ (-β / (Fintype.card ι : ℝ))) :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) => (1 + t ^ 2) ^ (-β / (Fintype.card ι : ℝ)))
      (fun _ => h1d)
  have hcont : Continuous (fun x : ι → ℝ => (1 + ∑ i : ι, (x i) ^ 2) ^ (-β)) := by
    refine Continuous.rpow_const
      (continuous_const.add (continuous_finsetSum univ fun i _ =>
        (continuous_apply i).pow 2)) ?_
    intro x; left; exact (zero_lt_one_add_sum_sq x).ne'
  refine hprod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one_add_sum_sq x).le _)]
  exact rpow_one_add_sum_sq_le_prod hβ_pos.le x

private lemma integrable_euclidFSIntegrand {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℂ} (hα : (Fintype.card ι : ℝ) / 2 < α.re) (ω : ι → ℝ) :
    Integrable (fun x : ι → ℝ =>
      ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) *
        Thesis.phase (-∑ i : ι, ω i * x i)) := by
  have hmaj := integrable_rpow_one_add_sum_sq (ι := ι) hα
  have hcont : Continuous (fun x : ι → ℝ =>
      ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) *
        Thesis.phase (-∑ i : ι, ω i * x i)) := by
    have hsum_cont : Continuous (fun x : ι → ℝ => 1 + ∑ i : ι, (x i) ^ 2) :=
      continuous_const.add (continuous_finsetSum univ fun i _ => (continuous_apply i).pow 2)
    have h1 : Continuous (fun x : ι → ℝ => ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α)) := by
      have heq : (fun x : ι → ℝ => ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α)) =
          fun x : ι → ℝ => Complex.exp (-α * (Real.log (1 + ∑ i : ι, (x i) ^ 2) : ℂ)) := by
        funext x
        exact cpow_ofReal_pos_eq_cexp (zero_lt_one_add_sum_sq x) (-α)
      rw [heq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hsum_cont.log fun x => (zero_lt_one_add_sum_sq x).ne')))
    have h2 : Continuous (fun x : ι → ℝ => Thesis.phase (-∑ i : ι, ω i * x i)) :=
      Thesis.continuous_phase.comp
        ((continuous_finsetSum univ fun i _ => continuous_const.mul (continuous_apply i)).neg)
    exact h1.mul h2
  refine hmaj.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Thesis.norm_phase, mul_one,
    norm_cpow_ofReal_pos (zero_lt_one_add_sum_sq x), Complex.neg_re]

/-- Scaling Euler's Gamma integral: for `α > 0` and `A > 0`,
`∫_{t > 0} t^{α - 1} e^{-A t} dt = Γ(α) · A^{-α}`. -/
private lemma integral_Ioi_rpow_exp_mul {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    (∫ t : ℝ in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-(A * t))) =
      Real.Gamma α * A ^ (-α) := by
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (α - 1) * Real.exp (-u)) (0 : ℝ) hA
  rw [mul_zero, smul_eq_mul] at hchg
  have hγ : ∫ u : ℝ in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-u) = Real.Gamma α := by
    rw [Real.Gamma_eq_integral hα]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_comm]
  have hint_eq :
      (∫ x : ℝ in Ioi (0 : ℝ), (A * x) ^ (α - 1) * Real.exp (-(A * x))) =
        A ^ (α - 1) * ∫ x : ℝ in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-(A * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [Real.mul_rpow hA.le hx.le, mul_assoc]
  rw [hγ, hint_eq] at hchg
  have hpow_ne : A ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have h1 : (∫ x : ℝ in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-(A * x))) =
      (A ^ (α - 1))⁻¹ * (A⁻¹ * Real.Gamma α) := by
    rw [← hchg, inv_mul_cancel_left₀ hpow_ne]
  rw [h1]
  have hpow : (A ^ (α - 1))⁻¹ * A⁻¹ = A ^ (-α) := by
    rw [← Real.rpow_neg hA.le, ← Real.rpow_neg_one A, ← Real.rpow_add hA]
    congr 1
    ring
  calc
    (A ^ (α - 1))⁻¹ * (A⁻¹ * Real.Gamma α)
        = Real.Gamma α * ((A ^ (α - 1))⁻¹ * A⁻¹) := by ring
    _ = Real.Gamma α * A ^ (-α) := by rw [hpow]

/-- Closed Schwinger / Gaussian-Mellin evaluation of the Euclidean Fubini–Study volume integral:
for `#ι / 2 < α`, `∫_{x : ι → ℝ} (1 + ∑_i x_i²)^{-α} dx = π^{#ι / 2} Γ(α - #ι / 2) / Γ(α)`. -/
private lemma integral_rpow_one_add_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα : (Fintype.card ι : ℝ) / 2 < α) :
    (∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-α)) =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
        Real.Gamma (α - (Fintype.card ι : ℝ) / 2) / Real.Gamma α := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have hα_sub : 0 < α - (Fintype.card ι : ℝ) / 2 := sub_pos.mpr hα
  let μ_t : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × (ι → ℝ) → ℝ := fun p =>
    p.1 ^ (α - 1) * Real.exp (-(p.1 * (1 + ∑ i : ι, (p.2 i) ^ 2)))
  have hK_meas : Measurable K := by
    refine (measurable_fst.pow_const (α - 1)).mul (Real.measurable_exp.comp ?_)
    refine (measurable_fst.mul ?_).neg
    exact measurable_const.add (Finset.measurable_sum univ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).pow_const 2)
  have hgauss_int : ∀ t : ℝ, 0 < t →
      (∫ x : ι → ℝ, Real.exp (-(t * (1 + ∑ i : ι, (x i) ^ 2)))) =
        Real.exp (-t) * (Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
          t ^ (-(Fintype.card ι : ℝ) / 2)) := by
    intro t ht
    have hsplit : (fun x : ι → ℝ => Real.exp (-(t * (1 + ∑ i : ι, (x i) ^ 2)))) =
        fun x : ι → ℝ => Real.exp (-t) * ∏ i : ι, Real.exp (-t * (x i) ^ 2) := by
      funext x
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_const_mul,
      integral_fintype_prod_volume_eq_pow (fun u : ℝ => Real.exp (-t * u ^ 2)),
      integral_gaussian t]
    congr 1
    have hpi_t : 0 < Real.pi / t := div_pos Real.pi_pos ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (Fintype.card ι),
      ← Real.rpow_mul hpi_t.le, div_eq_mul_inv Real.pi t,
      Real.mul_rpow Real.pi_pos.le (inv_pos.mpr ht).le,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    ring_nf
  have hK_int : Integrable K (μ_t.prod (volume : Measure (ι → ℝ))) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h1d : Integrable (fun u : ℝ => Real.exp (-t * u ^ 2)) :=
        integrable_exp_neg_mul_sq ht
      have hprod : Integrable (fun x : ι → ℝ => ∏ i : ι, Real.exp (-t * (x i) ^ 2)) :=
        Integrable.fintype_prod (f := fun _ (u : ℝ) => Real.exp (-t * u ^ 2)) (fun _ => h1d)
      have heq : (fun x : ι → ℝ => K (t, x)) =
          fun x : ι → ℝ =>
            (t ^ (α - 1) * Real.exp (-t)) * ∏ i : ι, Real.exp (-t * (x i) ^ 2) := by
        funext x
        dsimp only [K]
        rw [← Real.exp_sum, ← Finset.mul_sum, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heq]
      exact hprod.const_mul _
    · have hgamma_sub : IntegrableOn
          (fun t : ℝ => Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
            (Real.exp (-t) * t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1))) (Ioi (0 : ℝ)) :=
        (Real.GammaIntegral_convergent hα_sub).const_mul _
      refine hgamma_sub.congr_fun ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have hnn : ∀ x : ι → ℝ, 0 ≤ K (t, x) := fun x =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      have hnorm : (∫ x : ι → ℝ, ‖K (t, x)‖) = ∫ x : ι → ℝ, K (t, x) :=
        integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (hnn x))
      symm
      change (∫ x : ι → ℝ, ‖K (t, x)‖) = _
      rw [hnorm]
      change (∫ x : ι → ℝ, t ^ (α - 1) * Real.exp (-(t * (1 + ∑ i : ι, (x i) ^ 2)))) = _
      rw [integral_const_mul, hgauss_int t ht]
      have ht_pow : t ^ (α - 1) * t ^ (-(Fintype.card ι : ℝ) / 2) =
          t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1) := by
        rw [← Real.rpow_add ht]
        congr 1; ring
      calc
        t ^ (α - 1) * (Real.exp (-t) *
            (Real.pi ^ ((Fintype.card ι : ℝ) / 2) * t ^ (-(Fintype.card ι : ℝ) / 2)))
            = Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
                (Real.exp (-t) * (t ^ (α - 1) * t ^ (-(Fintype.card ι : ℝ) / 2))) := by ring
        _ = Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
              (Real.exp (-t) * t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1)) := by rw [ht_pow]
  have hfub_left :
      (∫ p, K p ∂(μ_t.prod volume)) =
        Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
          Real.Gamma (α - (Fintype.card ι : ℝ) / 2) := by
    rw [MeasureTheory.integral_prod K hK_int]
    have hcongr :
        (∫ t : ℝ in Ioi (0 : ℝ), ∫ x : ι → ℝ, K (t, x)) =
          ∫ t : ℝ in Ioi (0 : ℝ),
            Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
              (Real.exp (-t) * t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      change (∫ x : ι → ℝ, t ^ (α - 1) * Real.exp (-(t * (1 + ∑ i : ι, (x i) ^ 2)))) = _
      rw [integral_const_mul, hgauss_int t ht]
      have ht_pow : t ^ (α - 1) * t ^ (-(Fintype.card ι : ℝ) / 2) =
          t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1) := by
        rw [← Real.rpow_add ht]
        congr 1; ring
      calc
        t ^ (α - 1) * (Real.exp (-t) *
            (Real.pi ^ ((Fintype.card ι : ℝ) / 2) * t ^ (-(Fintype.card ι : ℝ) / 2)))
            = Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
                (Real.exp (-t) * (t ^ (α - 1) * t ^ (-(Fintype.card ι : ℝ) / 2))) := by ring
        _ = Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
              (Real.exp (-t) * t ^ ((α - (Fintype.card ι : ℝ) / 2) - 1)) := by rw [ht_pow]
    change (∫ t : ℝ in Ioi (0 : ℝ), ∫ x : ι → ℝ, K (t, x)) = _
    rw [hcongr, integral_const_mul, ← Real.Gamma_eq_integral hα_sub]
  have hfub_right :
      (∫ p, K p ∂(μ_t.prod volume)) =
        Real.Gamma α * ∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-α) := by
    rw [MeasureTheory.integral_prod_symm K hK_int]
    have hcongr :
        (fun x : ι → ℝ => ∫ t : ℝ in Ioi (0 : ℝ), K (t, x)) =
          fun x : ι → ℝ => Real.Gamma α * (1 + ∑ i : ι, (x i) ^ 2) ^ (-α) := by
      funext x
      have heq : (fun t : ℝ => K (t, x)) =
          fun t : ℝ => t ^ (α - 1) * Real.exp (-((1 + ∑ i : ι, (x i) ^ 2) * t)) := by
        funext t; dsimp only [K]; rw [mul_comm t]
      rw [heq]
      exact integral_Ioi_rpow_exp_mul hα_pos (zero_lt_one_add_sum_sq x)
    change (∫ x : ι → ℝ, ∫ t : ℝ in Ioi (0 : ℝ), K (t, x)) = _
    rw [hcongr, integral_const_mul]
  have hGamma_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  rw [eq_div_iff hGamma_ne, mul_comm]
  exact hfub_right.symm.trans hfub_left

private lemma euclidFSFourier_zero_ofReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα : (Fintype.card ι : ℝ) / 2 < α) :
    euclidFSFourier (ι := ι) (α : ℂ) 0 =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
        Real.Gamma (α - (Fintype.card ι : ℝ) / 2) / Real.Gamma α : ℝ) : ℂ) := by
  unfold euclidFSFourier
  have hcongr :
      (fun x : ι → ℝ =>
        ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Thesis.phase (-∑ i : ι, (0 : ι → ℝ) i * x i)) =
      fun x : ι → ℝ => (((1 + ∑ i : ι, (x i) ^ 2) ^ (-α) : ℝ) : ℂ) := by
    funext x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
      mul_one]
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (zero_lt_one_add_sum_sq x).le]
  rw [hcongr]
  have hofReal :
      (∫ x : ι → ℝ, (((1 + ∑ i : ι, (x i) ^ 2) ^ (-α) : ℝ) : ℂ)) =
        ((∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-α) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal, integral_rpow_one_add_sum_sq hα]

/-! ## 2. Holomorphicity and Arbitrary-Order 1D Integration-by-Parts Decay on `ℝ^ι` -/

/-- Elementary logarithmic domination `log A ≤ (1 / ε) · A^ε` for `A ≥ 1` and `ε > 0`. -/
private lemma log_le_inv_mul_rpow {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    Real.log A ≤ ε⁻¹ * A ^ ε := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have h1 : ε * Real.log A ≤ A ^ ε := by
    rw [Real.rpow_def_of_pos hA_pos, mul_comm ε]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rwa [← le_div_iff₀' hε, div_eq_inv_mul] at h1

/-- Holomorphicity of `α ↦ euclidFSFourier α ω` on `{α : ℂ | #ι / 2 < α.re}` for every `ω`. -/
private lemma differentiableOn_euclidFSFourier {ι : Type*} [Fintype ι] [Nonempty ι]
    (ω : ι → ℝ) :
    DifferentiableOn ℂ (fun α : ℂ => euclidFSFourier α ω)
      {α : ℂ | (Fintype.card ι : ℝ) / 2 < α.re} := by
  intro α₀ (hα₀ : (Fintype.card ι : ℝ) / 2 < α₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  let ε : ℝ := (α₀.re - (Fintype.card ι : ℝ) / 2) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let bound : (ι → ℝ) → ℝ := fun x =>
    ε⁻¹ * (1 + ∑ i : ι, (x i) ^ 2) ^ (-((Fintype.card ι : ℝ) / 2 + ε))
  have hbound_int : Integrable bound := by
    refine (integrable_rpow_one_add_sum_sq (ι := ι) ?_).const_mul _
    linarith
  let F : ℂ → (ι → ℝ) → ℂ := fun α x =>
    ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) * Thesis.phase (-∑ i : ι, ω i * x i)
  let F' : ℂ → (ι → ℝ) → ℂ := fun α x =>
    (-(Real.log (1 + ∑ i : ι, (x i) ^ 2) : ℂ)) * F α x
  have hball : Metric.ball α₀ ε ∈ 𝓝 α₀ := Metric.ball_mem_nhds α₀ hε_pos
  have hF_meas : ∀ᶠ α in 𝓝 α₀, AEStronglyMeasurable (F α) volume := by
    filter_upwards [hball] with α hα
    rw [Metric.mem_ball, dist_eq_norm] at hα
    have hre : (Fintype.card ι : ℝ) / 2 < α.re := by
      have hdist : |α.re - α₀.re| < ε :=
        (Complex.abs_re_le_norm (α - α₀)).trans_lt hα
      rw [abs_lt] at hdist
      dsimp [ε] at hdist; linarith
    exact (integrable_euclidFSIntegrand hre ω).aestronglyMeasurable
  have hF_int : Integrable (F α₀) volume := integrable_euclidFSIntegrand hα₀ ω
  have hF'_meas : AEStronglyMeasurable (F' α₀) volume := by
    have hlog_cont : Continuous (fun x : ι → ℝ =>
        (-(Real.log (1 + ∑ i : ι, (x i) ^ 2) : ℂ))) :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_finsetSum univ fun i _ =>
          (continuous_apply i).pow 2)).log
          fun x => (zero_lt_one_add_sum_sq x).ne')).neg
    exact hlog_cont.aestronglyMeasurable.mul hF_int.aestronglyMeasurable
  have h_lip : ∀ᵐ x : ι → ℝ ∂volume, ∀ α ∈ Metric.ball α₀ ε, ‖F' α x‖ ≤ bound x := by
    refine Eventually.of_forall fun x α hα => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hα
    have hre : (Fintype.card ι : ℝ) / 2 + 2 * ε ≤ α.re := by
      have hdist : |α.re - α₀.re| < ε :=
        (Complex.abs_re_le_norm (α - α₀)).trans_lt hα
      rw [abs_lt] at hdist
      dsimp [ε] at hdist ⊢; linarith
    let A : ℝ := 1 + ∑ i : ι, (x i) ^ 2
    have hA1 : 1 ≤ A := one_le_one_add_sum_sq x
    have hA_pos : 0 < A := zero_lt_one_add_sum_sq x
    dsimp only [F', F, bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hA1), Thesis.norm_phase, mul_one,
      norm_cpow_ofReal_pos hA_pos, Complex.neg_re]
    calc
      Real.log A * A ^ (-α.re)
          ≤ (ε⁻¹ * A ^ ε) * A ^ (-((Fintype.card ι : ℝ) / 2 + 2 * ε)) := by
            refine mul_le_mul (log_le_inv_mul_rpow hA1 hε_pos)
              (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))
              (Real.rpow_nonneg hA_pos.le _) (by positivity)
      _ = ε⁻¹ * (A ^ ε * A ^ (-((Fintype.card ι : ℝ) / 2 + 2 * ε))) := by ring
      _ = ε⁻¹ * A ^ (-((Fintype.card ι : ℝ) / 2 + ε)) := by
            rw [← Real.rpow_add hA_pos]
            congr 2; ring
  have h_diff : ∀ᵐ x : ι → ℝ ∂volume, ∀ α ∈ Metric.ball α₀ ε,
      HasDerivAt (fun z => F z x) (F' α x) α := by
    refine Eventually.of_forall fun x α _ => ?_
    let A : ℝ := 1 + ∑ i : ι, (x i) ^ 2
    have hA_pos : 0 < A := zero_lt_one_add_sum_sq x
    have heq : (fun z : ℂ => F z x) =
        fun z : ℂ => Complex.exp (-z * (Real.log A : ℂ)) *
          Thesis.phase (-∑ i : ι, ω i * x i) := by
      funext z
      dsimp only [F, A]
      rw [cpow_ofReal_pos_eq_cexp hA_pos (-z)]
    rw [heq]
    have hd1 : HasDerivAt (fun z : ℂ => -z * (Real.log A : ℂ)) (-(Real.log A : ℂ)) α := by
      simpa using ((hasDerivAt_id α).neg.mul_const (Real.log A : ℂ))
    have hd2 := (hd1.cexp).mul_const (Thesis.phase (-∑ i : ι, ω i * x i))
    convert hd2 using 1
    dsimp only [F', F, A]
    rw [cpow_ofReal_pos_eq_cexp hA_pos (-α)]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    h_lip hbound_int h_diff).2.differentiableAt

/-- One-dimensional weighted Fubini–Study monomial `(t : ℂ)^m · (B + t²)^{-β}` is integrable on
`ℝ` whenever `B ≥ 1` and `1 < 2 · β.re - m`, with `L¹`-norm dominated by
`∫ t : ℝ, (B + t²)^{-β.re + m / 2}`. -/
private lemma integrable_oneDim_fs_monomial (m : ℕ) {B : ℝ} (hB : 1 ≤ B)
    {β : ℂ} (hβ : 1 < 2 * β.re - (m : ℝ)) :
    Integrable (fun t : ℝ => (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2)) ∧
    Integrable (fun t : ℝ => (t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) := by
  let γ : ℝ := β.re - (m : ℝ) / 2
  have hγ : (1 : ℝ) / 2 < γ := by dsimp [γ]; linarith
  have hmaj_one : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-γ)) :=
    integrable_rpow_one_add_sq hγ
  have hcont_r : Continuous (fun t : ℝ => (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2)) := by
    refine Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) ?_
    intro t; left; linarith [sq_nonneg t]
  have hint_r : Integrable (fun t : ℝ => (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2)) := by
    refine hmaj_one.mono' hcont_r.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hBt_pos : 0 < B + t ^ 2 := by linarith [sq_nonneg t]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hBt_pos.le _)]
    have hexp : -β.re + (m : ℝ) / 2 = -γ := by dsimp [γ]; ring
    rw [hexp]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine ⟨hint_r, ?_⟩
  have hcont_c : Continuous (fun t : ℝ => (t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) := by
    have heq : (fun t : ℝ => ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) =
        fun t : ℝ => Complex.exp (-β * (Real.log (B + t ^ 2) : ℂ)) := by
      funext t
      exact cpow_ofReal_pos_eq_cexp (by linarith [sq_nonneg t]) (-β)
    refine (Complex.continuous_ofReal.pow m).mul ?_
    rw [heq]
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_id.pow 2)).log
          fun t => (by linarith [sq_nonneg t] : (0 : ℝ) < B + t ^ 2).ne')))
  refine hint_r.mono' hcont_c.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hBt_pos : 0 < B + t ^ 2 := by linarith [sq_nonneg t]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_cpow_ofReal_pos hBt_pos, Complex.neg_re]
  have habs_le : |t| ^ m ≤ (B + t ^ 2) ^ ((m : ℝ) / 2) := by
    have h1 : |t| ≤ (B + t ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      |t| ^ m = |t| ^ (m : ℝ) := (Real.rpow_natCast |t| m).symm
      _ ≤ ((B + t ^ 2) ^ ((1 : ℝ) / 2)) ^ (m : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg t) h1 (Nat.cast_nonneg m)
      _ = (B + t ^ 2) ^ ((m : ℝ) / 2) := by
          rw [← Real.rpow_mul hBt_pos.le]; ring_nf
  calc
    |t| ^ m * (B + t ^ 2) ^ (-β.re)
        ≤ (B + t ^ 2) ^ ((m : ℝ) / 2) * (B + t ^ 2) ^ (-β.re) :=
          mul_le_mul_of_nonneg_right habs_le (Real.rpow_nonneg hBt_pos.le _)
    _ = (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2) := by
          rw [← Real.rpow_add hBt_pos]; ring_nf

/-- Derivative of `(t : ℂ)^m · (B + t²)^{-β}` on `ℝ` (`B ≥ 1`). -/
private lemma hasDerivAt_oneDim_fs_monomial (m : ℕ) {B : ℝ} (hB : 1 ≤ B) (β : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ m * ((B + x ^ 2 : ℝ) : ℂ) ^ (-β))
      ((if m = 0 then (0 : ℂ)
        else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) -
        2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) t := by
  have hBt_pos : ∀ x : ℝ, 0 < B + x ^ 2 := fun x => by linarith [sq_nonneg x]
  have hbase_eq :
      (fun x : ℝ => ((B + x ^ 2 : ℝ) : ℂ) ^ (-β)) =
        fun x : ℝ => Complex.exp (-β * (Real.log (B + x ^ 2) : ℂ)) := by
    funext x
    exact cpow_ofReal_pos_eq_cexp (hBt_pos x) (-β)
  have hd_sq : HasDerivAt (fun x : ℝ => B + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add B
  have hd_log : HasDerivAt (fun x : ℝ => Real.log (B + x ^ 2)) ((2 * t) / (B + t ^ 2)) t :=
    hd_sq.log (hBt_pos t).ne'
  have hd_clog : HasDerivAt (fun x : ℝ => (Real.log (B + x ^ 2) : ℂ))
      (((2 * t) / (B + t ^ 2) : ℝ) : ℂ) t :=
    hd_log.ofReal_comp
  have hd_exp : HasDerivAt (fun x : ℝ => ((B + x ^ 2 : ℝ) : ℂ) ^ (-β))
      (-2 * β * (t : ℂ) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) t := by
    rw [hbase_eq]
    have h1 := ((hd_clog.const_mul (-β)).cexp)
    convert h1 using 1
    rw [cpow_ofReal_pos_eq_cexp (hBt_pos t) (-(β + 1))]
    have hinv : ((B + t ^ 2 : ℝ) : ℂ)⁻¹ = Complex.exp (-(Real.log (B + t ^ 2) : ℂ)) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (hBt_pos t)]
    have hexp_split :
        Complex.exp (-(β + 1) * (Real.log (B + t ^ 2) : ℂ)) =
          Complex.exp (-β * (Real.log (B + t ^ 2) : ℂ)) *
            Complex.exp (-(Real.log (B + t ^ 2) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    rw [Complex.ofReal_div, div_eq_mul_inv, hinv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      hexp_split]
    ring
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, ↓reduceIte, zero_add, pow_one, zero_sub]
    convert hd_exp using 1
    ring
  | succ k =>
    have hd_pow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
      have h1 := (hasDerivAt_pow (k + 1) t).ofReal_comp
      simpa using h1
    have hmul := hd_pow.mul hd_exp
    convert hmul using 1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Derivative of the 1D Fourier phase primitive
`t ↦ phase(-(η · t)) / (-(2 π η) i)` on `ℝ` (`η ≠ 0`). -/
private lemma hasDerivAt_phase_primitive {η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => Thesis.phase (-(η * x)) / ((-(2 * Real.pi * η : ℝ) : ℂ) * Complex.I))
      (Thesis.phase (-(η * t))) t := by
  let c_η : ℂ := (-(2 * Real.pi * η : ℝ) : ℂ) * Complex.I
  have hconst_ne : c_η ≠ 0 := by
    dsimp [c_η]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    rw [neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hη)
  have heq : (fun x : ℝ => Thesis.phase (-(η * x))) =
      fun x : ℝ => Complex.exp (c_η * (x : ℂ)) := by
    funext x
    rw [Thesis.phase_def]
    dsimp [c_η]
    congr 1
    push_cast
    ring
  have hd_lin : HasDerivAt (fun x : ℝ => c_η * (x : ℂ)) c_η t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c_η
  have hd_phase : HasDerivAt (fun x : ℝ => Thesis.phase (-(η * x)))
      (c_η * Thesis.phase (-(η * t))) t := by
    rw [heq]
    convert hd_lin.cexp using 1
    rw [congrFun heq t]
    ring
  have hdiv := hd_phase.div_const c_η
  have hcancel : c_η * Thesis.phase (-(η * t)) / c_η = Thesis.phase (-(η * t)) := by
    rw [mul_comm, mul_div_cancel_right₀ _ hconst_ne]
  rwa [hcancel] at hdiv

/-- **Arbitrary-Order 1D Integration-by-Parts Estimate (`exists_oneDim_fs_ibp_bound`)**:
For every integration-by-parts order `K : ℕ` and monomial degree `m : ℕ`, there exists `C > 0`
such that for all `B ≥ 1`, all `β : ℂ` with `1 < 2 · β.re - m`, and all `η ≠ 0`,
`‖∫ t : ℝ, t^m (B + t²)^{-β} phase(-η t) dt‖ ≤ C · (1 + ‖β‖)^K / |η|^K · ∫ t : ℝ, (B + t²)^{-β.re + m/2} dt`. -/
private lemma exists_oneDim_fs_ibp_bound (K : ℕ) :
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {B : ℝ}, 1 ≤ B →
      ∀ {β : ℂ}, 1 < 2 * β.re - (m : ℝ) →
      ∀ {η : ℝ}, η ≠ 0 →
        ‖∫ t : ℝ, (t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β) *
          Thesis.phase (-(η * t))‖ ≤
          C * ((1 + ‖β‖) ^ K / |η| ^ K) *
            ∫ t : ℝ, (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2) := by
  induction K with
  | zero =>
    intro m
    refine ⟨1, zero_lt_one, fun {B} hB {β} hβ {η} _ => ?_⟩
    simp only [pow_zero, div_one, one_mul]
    calc
      ‖∫ t : ℝ, (t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β) *
          Thesis.phase (-(η * t))‖
          ≤ ∫ t : ℝ, ‖(t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β) *
              Thesis.phase (-(η * t))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_oneDim_fs_monomial m hB hβ).1
            (Eventually.of_forall fun t => ?_)
          dsimp only
          have hBt_pos : 0 < B + t ^ 2 := by linarith [sq_nonneg t]
          rw [norm_mul, Thesis.norm_phase, mul_one, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, norm_cpow_ofReal_pos hBt_pos, Complex.neg_re]
          have h1 : |t| ≤ (B + t ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          calc
            |t| ^ m * (B + t ^ 2) ^ (-β.re)
                = |t| ^ (m : ℝ) * (B + t ^ 2) ^ (-β.re) := by rw [Real.rpow_natCast]
            _ ≤ ((B + t ^ 2) ^ ((1 : ℝ) / 2)) ^ (m : ℝ) * (B + t ^ 2) ^ (-β.re) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg t) h1 (Nat.cast_nonneg m))
                  (Real.rpow_nonneg hBt_pos.le _)
            _ = (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2) := by
                rw [← Real.rpow_mul hBt_pos.le, ← Real.rpow_add hBt_pos]
                ring_nf
  | succ k ih =>
    intro m
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih (m - 1)
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := ih (m + 1)
    let C : ℝ := (m : ℝ) * C₁ + (2 : ℝ) ^ (k + 1) * C₂ + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {B} hB {β} hβ {η} hη => ?_⟩
    let c_η : ℂ := (-(2 * Real.pi * η : ℝ) : ℂ) * Complex.I
    have hc_norm : ‖c_η‖ = 2 * Real.pi * |η| := by
      dsimp [c_η]
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hc_ge : |η| ≤ ‖c_η‖ := by
      rw [hc_norm]
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      exact le_mul_of_one_le_left (abs_nonneg η) hpi
    have hc_pos : 0 < ‖c_η‖ := lt_of_lt_of_le (abs_pos.mpr hη) hc_ge
    let u : ℝ → ℂ := fun t => (t : ℂ) ^ m * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)
    let u' : ℝ → ℂ := fun t =>
      (if m = 0 then (0 : ℂ)
        else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) -
        2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))
    let v : ℝ → ℂ := fun t => Thesis.phase (-(η * t)) / c_η
    let v' : ℝ → ℂ := fun t => Thesis.phase (-(η * t))
    have hu_int : Integrable u := (integrable_oneDim_fs_monomial m hB hβ).2
    have hβ_plus : 1 < 2 * (β + 1).re - ((m + 1 : ℕ) : ℝ) := by
      simp only [Complex.add_re, Complex.one_re, Nat.cast_add, Nat.cast_one]
      linarith
    have hu2_int : Integrable
        (fun t : ℝ => 2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) := by
      simpa [mul_assoc] using
        ((integrable_oneDim_fs_monomial (m + 1) hB hβ_plus).2.const_mul (2 * β))
    have hu1_int : Integrable
        (fun t : ℝ => if m = 0 then (0 : ℂ)
          else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) := by
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hβ_minus : 1 < 2 * β.re - ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hm_ge, Nat.cast_one]; linarith
        simpa [hm0, mul_assoc] using
          ((integrable_oneDim_fs_monomial (m - 1) hB hβ_minus).2.const_mul (m : ℂ))
    have hu'_int : Integrable u' := hu1_int.sub hu2_int
    have hv'_cont : Continuous v' :=
      Thesis.continuous_phase.comp ((continuous_const.mul continuous_id).neg)
    have huv'_int : Integrable (u * v') := by
      refine Integrable.mono' (f := u * v') (g := fun t => ‖u t‖) hu_int.norm
        (hu_int.aestronglyMeasurable.mul hv'_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Pi.mul_apply, norm_mul, Thesis.norm_phase, mul_one]
    have huv_int : Integrable (u * v) := by
      have heq : u * v = fun t => (u t * v' t) / c_η := by
        funext t; dsimp [u, v, v']; rw [mul_div_assoc]
      rw [heq]
      exact huv'_int.div_const c_η
    have hu'v_int : Integrable (u' * v) := by
      have hv_cont : Continuous v := hv'_cont.div_const c_η
      refine Integrable.mono' (f := u' * v) (g := fun t => ‖u' t / c_η‖)
        (hu'_int.div_const c_η).norm
        (hu'_int.aestronglyMeasurable.mul hv_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Pi.mul_apply]
      dsimp only [v]
      rw [norm_mul, norm_div, Thesis.norm_phase, norm_div, mul_one_div]
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hasDerivAt_oneDim_fs_monomial m hB β t)
      (fun t _ => hasDerivAt_phase_primitive hη t)
      huv'_int hu'v_int huv_int
    have hint_eq :
        (∫ t : ℝ, u t * v' t) = -((∫ t : ℝ, u' t * v' t) / c_η) := by
      rw [hibp]
      congr 1
      have heq : (fun t : ℝ => u' t * v t) = fun t => (u' t * v' t) / c_η := by
        funext t; dsimp [v, v']; rw [mul_div_assoc]
      rw [heq, integral_div]
    have hu'v'_int1 : Integrable (fun t : ℝ =>
        (if m = 0 then (0 : ℂ)
          else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t) := by
      refine Integrable.mono'
        (g := fun t => ‖if m = 0 then (0 : ℂ)
          else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)‖)
        hu1_int.norm (hu1_int.aestronglyMeasurable.mul hv'_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      dsimp only [v']
      rw [norm_mul, Thesis.norm_phase, mul_one]
    have hu'v'_int2 : Integrable (fun t : ℝ =>
        (2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t) := by
      refine Integrable.mono'
        (g := fun t => ‖2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))‖)
        hu2_int.norm (hu2_int.aestronglyMeasurable.mul hv'_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      dsimp only [v']
      rw [norm_mul, Thesis.norm_phase, mul_one]
    let I_maj : ℝ := ∫ t : ℝ, (B + t ^ 2) ^ (-β.re + (m : ℝ) / 2)
    have hI_maj_nn : 0 ≤ I_maj :=
      integral_nonneg fun t => Real.rpow_nonneg (by linarith [sq_nonneg t]) _
    have hterm1 :
        ‖∫ t : ℝ, (if m = 0 then (0 : ℂ)
            else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t‖ ≤
          (m : ℝ) * C₁ * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hβ_minus : 1 < 2 * β.re - ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hm_ge, Nat.cast_one]; linarith
        have heq : (fun t : ℝ =>
            (if m = 0 then (0 : ℂ)
              else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t) =
            fun t : ℝ => (m : ℂ) *
              ((t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β) * Thesis.phase (-(η * t))) := by
          funext t; simp [hm0, v', mul_assoc]
        rw [heq, integral_const_mul, norm_mul, Complex.norm_natCast]
        have hih1 := hC₁ hB hβ_minus hη
        have hmaj_le :
            (∫ t : ℝ, (B + t ^ 2) ^ (-β.re + ((m - 1 : ℕ) : ℝ) / 2)) ≤ I_maj := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun t => Real.rpow_nonneg (by linarith [sq_nonneg t]) _)
            (integrable_oneDim_fs_monomial m hB hβ).1
            (Eventually.of_forall fun t => ?_)
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) ?_
          rw [Nat.cast_sub hm_ge, Nat.cast_one]; linarith
        have hpow_le : (1 + ‖β‖) ^ k ≤ (1 + ‖β‖) ^ (k + 1) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg β]) (Nat.le_succ k)
        calc
          (m : ℝ) * ‖∫ t : ℝ, (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β) *
              Thesis.phase (-(η * t))‖
              ≤ (m : ℝ) * (C₁ * ((1 + ‖β‖) ^ k / |η| ^ k) *
                  ∫ t : ℝ, (B + t ^ 2) ^ (-β.re + ((m - 1 : ℕ) : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hih1 (Nat.cast_nonneg m)
          _ ≤ (m : ℝ) * (C₁ * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
                refine mul_le_mul ?_ hmaj_le
                  (integral_nonneg fun t => Real.rpow_nonneg (by linarith [sq_nonneg t]) _)
                  (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hpow_le (pow_nonneg (abs_nonneg η) k)) hC₁_pos.le
          _ = (m : ℝ) * C₁ * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by ring
    have hterm2 :
        ‖∫ t : ℝ, (2 * β * (t : ℂ) ^ (m + 1) *
            ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t‖ ≤
          (2 : ℝ) ^ (k + 1) * C₂ * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
      have heq : (fun t : ℝ =>
          (2 * β * (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t) =
          fun t : ℝ => (2 * β) *
            ((t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1)) *
              Thesis.phase (-(η * t))) := by
        funext t; dsimp [v']; ring
      rw [heq, integral_const_mul, norm_mul]
      have hih2 := hC₂ hB hβ_plus hη
      have hmaj_le :
          (∫ t : ℝ, (B + t ^ 2) ^ (-(β + 1).re + ((m + 1 : ℕ) : ℝ) / 2)) ≤ I_maj := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun t => Real.rpow_nonneg (by linarith [sq_nonneg t]) _)
          (integrable_oneDim_fs_monomial m hB hβ).1
          (Eventually.of_forall fun t => ?_)
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) ?_
        simp only [Complex.add_re, Complex.one_re, Nat.cast_add, Nat.cast_one]
        linarith
      have hβ1_le : 1 + ‖β + 1‖ ≤ 2 * (1 + ‖β‖) := by
        have h1 : ‖β + 1‖ ≤ ‖β‖ + 1 := by simpa using norm_add_le β 1
        linarith [norm_nonneg β]
      have h2β_le : ‖2 * β‖ ≤ 2 * (1 + ‖β‖) := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith [norm_nonneg β]
      calc
        ‖2 * β‖ * ‖∫ t : ℝ, (t : ℂ) ^ (m + 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1)) *
            Thesis.phase (-(η * t))‖
            ≤ (2 * (1 + ‖β‖)) * (C₂ * ((1 + ‖β + 1‖) ^ k / |η| ^ k) *
                ∫ t : ℝ, (B + t ^ 2) ^ (-(β + 1).re + ((m + 1 : ℕ) : ℝ) / 2)) :=
              mul_le_mul h2β_le hih2 (norm_nonneg _) (by positivity)
        _ ≤ (2 * (1 + ‖β‖)) * (C₂ * ((2 * (1 + ‖β‖)) ^ k / |η| ^ k) * I_maj) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul ?_ hmaj_le
                (integral_nonneg fun t => Real.rpow_nonneg (by linarith [sq_nonneg t]) _)
                (by positivity)
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hβ1_le k)
                  (pow_nonneg (abs_nonneg η) k))
                hC₂_pos.le
        _ = (2 : ℝ) ^ (k + 1) * C₂ * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
              rw [mul_pow]; ring
    have hu'v'_eq :
        (∫ t : ℝ, u' t * v' t) =
          (∫ t : ℝ, (if m = 0 then (0 : ℂ)
              else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t) -
          (∫ t : ℝ, (2 * β * (t : ℂ) ^ (m + 1) *
              ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t) := by
      rw [← integral_sub hu'v'_int1 hu'v'_int2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp [u']
      rw [sub_mul]
    change ‖∫ t : ℝ, u t * v' t‖ ≤ C * ((1 + ‖β‖) ^ (k + 1) / |η| ^ (k + 1)) * I_maj
    rw [hint_eq, norm_neg, norm_div]
    have hnum :
        ‖∫ t : ℝ, u' t * v' t‖ ≤ C * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
      rw [hu'v'_eq]
      calc
        ‖(∫ t : ℝ, (if m = 0 then (0 : ℂ)
              else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t) -
            (∫ t : ℝ, (2 * β * (t : ℂ) ^ (m + 1) *
              ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t)‖
            ≤ ((m : ℝ) * C₁ + (2 : ℝ) ^ (k + 1) * C₂) *
                ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
              have hsub := norm_sub_le
                (∫ t : ℝ, (if m = 0 then (0 : ℂ)
                  else (m : ℂ) * (t : ℂ) ^ (m - 1) * ((B + t ^ 2 : ℝ) : ℂ) ^ (-β)) * v' t)
                (∫ t : ℝ, (2 * β * (t : ℂ) ^ (m + 1) *
                  ((B + t ^ 2 : ℝ) : ℂ) ^ (-(β + 1))) * v' t)
              linarith
        _ ≤ C * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj := by
              have h1 : (m : ℝ) * C₁ + (2 : ℝ) ^ (k + 1) * C₂ ≤ C := by dsimp [C]; linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (by positivity)) hI_maj_nn
    calc
      ‖∫ t : ℝ, u' t * v' t‖ / ‖c_η‖
          ≤ (C * ((1 + ‖β‖) ^ (k + 1) / |η| ^ k) * I_maj) / |η| := by
            exact div_le_div₀
              (mul_nonneg (mul_nonneg hC_pos.le (by positivity)) hI_maj_nn)
              hnum (abs_pos.mpr hη) hc_ge
      _ = C * ((1 + ‖β‖) ^ (k + 1) / |η| ^ (k + 1)) * I_maj := by
            rw [pow_succ]; ring

/-- Multivariable rapid decay of `euclidFSFourier α ω` on any half-plane
`#ι / 2 + δ₀ ≤ α.re` (`δ₀ > 0`) for arbitrary order `K : ℕ`. -/
private lemma exists_euclidFSFourier_decay (ι : Type*) [Fintype ι] [Nonempty ι]
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {α : ℂ}, (Fintype.card ι : ℝ) / 2 + δ₀ ≤ α.re →
      ∀ ω : ι → ℝ,
        ‖euclidFSFourier α ω‖ ≤ C_K * (1 + ‖α‖) ^ K / (1 + ‖ω‖) ^ K := by
  let V₀ : ℝ := ∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-((Fintype.card ι : ℝ) / 2 + δ₀))
  have hV₀_nn : 0 ≤ V₀ :=
    integral_nonneg fun x => Real.rpow_nonneg (zero_lt_one_add_sum_sq x).le _
  obtain ⟨C_ibp, hC_ibp_pos, h_ibp⟩ := exists_oneDim_fs_ibp_bound K 0
  let C_K : ℝ := (2 : ℝ) ^ K * (V₀ + C_ibp * V₀ + 1)
  have hC_K_pos : 0 < C_K := by dsimp [C_K]; positivity
  refine ⟨C_K, hC_K_pos, fun {α} hα ω => ?_⟩
  have hα_gt : (Fintype.card ι : ℝ) / 2 < α.re := by linarith
  have hvol_le : (∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-α.re)) ≤ V₀ := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun x => Real.rpow_nonneg (zero_lt_one_add_sum_sq x).le _)
      (integrable_rpow_one_add_sum_sq (ι := ι) (by linarith))
      (Eventually.of_forall fun x =>
        Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sum_sq x) (by linarith))
  have htrivial : ‖euclidFSFourier α ω‖ ≤ V₀ := by
    unfold euclidFSFourier
    calc
      ‖∫ x : ι → ℝ, ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) *
          Thesis.phase (-∑ i : ι, ω i * x i)‖
          ≤ ∫ x : ι → ℝ, ‖((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) *
              Thesis.phase (-∑ i : ι, ω i * x i)‖ := norm_integral_le_integral_norm _
      _ = ∫ x : ι → ℝ, (1 + ∑ i : ι, (x i) ^ 2) ^ (-α.re) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Thesis.norm_phase, mul_one,
            norm_cpow_ofReal_pos (zero_lt_one_add_sum_sq x), Complex.neg_re]
      _ ≤ V₀ := hvol_le
  have h1α : (1 : ℝ) ≤ (1 + ‖α‖) ^ K := one_le_pow₀ (by linarith [norm_nonneg α])
  by_cases hω_le : ‖ω‖ ≤ 1
  · have h1ω : (1 + ‖ω‖) ^ K ≤ (2 : ℝ) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith) K
    rw [le_div_iff₀ (pow_pos (by linarith [norm_nonneg ω]) K)]
    calc
      ‖euclidFSFourier α ω‖ * (1 + ‖ω‖) ^ K
          ≤ V₀ * (2 : ℝ) ^ K :=
            mul_le_mul htrivial h1ω (by positivity) hV₀_nn
      _ ≤ ((2 : ℝ) ^ K * (V₀ + C_ibp * V₀ + 1)) * 1 := by
            have : 0 ≤ C_ibp * V₀ := mul_nonneg hC_ibp_pos.le hV₀_nn
            nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) K]
      _ ≤ C_K * (1 + ‖α‖) ^ K :=
            mul_le_mul_of_nonneg_left h1α hC_K_pos.le
  · have hω_gt : 1 < ‖ω‖ := not_le.mp hω_le
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun i : ι => ‖ω i‖)
    have hi₀_norm : |ω i₀| = ‖ω‖ := by
      rw [← Real.norm_eq_abs]
      apply le_antisymm (norm_le_pi_norm ω i₀)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (ω i₀))).mpr fun i => ?_
      rw [← hi₀]
      exact Finset.le_sup' (fun j : ι => ‖ω j‖) (Finset.mem_univ i)
    have hη_ne : ω i₀ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hi₀_norm
      linarith
    -- Transfer `ι → ℝ` to `Fin (n + 1) → ℝ` and split off coordinate `e i₀`
    let n : ℕ := Fintype.card ι - 1
    have hcard : Fintype.card ι = Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)).symm
    let e : Fin (n + 1) ≃ ι := (Fintype.equivOfCardEq hcard).symm
    let j₀ : Fin (n + 1) := e.symm i₀
    have he_j₀ : e j₀ = i₀ := e.apply_symm_apply i₀
    let mp₁ := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
    let mp₂ := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm
    let Ψ : ℝ × (Fin n → ℝ) ≃ᵐ (ι → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)
    have hΨ_mp : MeasurePreserving Ψ := mp₁.comp mp₂
    let g_c : (ι → ℝ) → ℂ := fun x =>
      ((1 + ∑ i : ι, (x i) ^ 2 : ℝ) : ℂ) ^ (-α) * Thesis.phase (-∑ i : ι, ω i * x i)
    let g_r : (ι → ℝ) → ℝ := fun x => (1 + ∑ i : ι, (x i) ^ 2) ^ (-α.re)
    have hinsert_same : ∀ (t : ℝ) (y : Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm (t, y) j₀ = t := by
      intro t y
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) j₀ t y j₀ = t
      exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) j₀ t y
    have hinsert_succ : ∀ (t : ℝ) (y : Fin n → ℝ) (k : Fin n),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm (t, y)
          (j₀.succAbove k) = y k := by
      intro t y k
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) j₀ t y (j₀.succAbove k) = y k
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) j₀ t y k
    have hΨ_sum_sq : ∀ (t : ℝ) (y : Fin n → ℝ),
        1 + ∑ i : ι, (Ψ (t, y) i) ^ 2 =
          (1 + ∑ j : Fin n, (y j) ^ 2) + t ^ 2 := by
      intro t y
      rw [← Equiv.sum_comp e (fun i => (Ψ (t, y) i) ^ 2)]
      have happly : ∀ k : Fin (n + 1),
          Ψ (t, y) (e k) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm (t, y) k := by
        intro k
        change MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e _ (e k) = _
        exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e _ k
      simp_rw [happly, Fin.sum_univ_succAbove _ j₀, hinsert_same, hinsert_succ]
      ring
    have hΨ_phase : ∀ (t : ℝ) (y : Fin n → ℝ),
        Thesis.phase (-∑ i : ι, ω i * Ψ (t, y) i) =
          Thesis.phase (-(ω i₀ * t)) *
            Thesis.phase (-∑ j : Fin n, ω (e (j₀.succAbove j)) * y j) := by
      intro t y
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [← Equiv.sum_comp e (fun i => ω i * Ψ (t, y) i)]
      have happly : ∀ k : Fin (n + 1),
          Ψ (t, y) (e k) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j₀).symm (t, y) k := by
        intro k
        exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e _ k
      simp_rw [happly, Fin.sum_univ_succAbove _ j₀, he_j₀, hinsert_same, hinsert_succ]
      ring
    have hg_c_int : Integrable (g_c ∘ Ψ) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hΨ_mp.integrable_comp_of_integrable (integrable_euclidFSIntegrand hα_gt ω)
    have hg_r_int : Integrable (g_r ∘ Ψ) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hΨ_mp.integrable_comp_of_integrable (integrable_rpow_one_add_sum_sq hα_gt)
    have heq_fub_c : euclidFSFourier α ω =
        ∫ y : Fin n → ℝ, ∫ t : ℝ, g_c (Ψ (t, y)) := by
      unfold euclidFSFourier
      rw [← hΨ_mp.integral_comp' g_c, Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => g_c (Ψ p)) hg_c_int
    have heq_fub_r : (∫ x : ι → ℝ, g_r x) =
        ∫ y : Fin n → ℝ, ∫ t : ℝ, g_r (Ψ (t, y)) := by
      rw [← hΨ_mp.integral_comp' g_r, Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => g_r (Ψ p)) hg_r_int
    have h2α : 1 < 2 * α.re - ((0 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      simp only [Nat.cast_zero, sub_zero]
      linarith
    have hslice : ∀ y : Fin n → ℝ,
        ‖∫ t : ℝ, g_c (Ψ (t, y))‖ ≤
          C_ibp * ((1 + ‖α‖) ^ K / |ω i₀| ^ K) * ∫ t : ℝ, g_r (Ψ (t, y)) := by
      intro y
      let B : ℝ := 1 + ∑ j : Fin n, (y j) ^ 2
      have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hrew_c : (fun t : ℝ => g_c (Ψ (t, y))) =
          fun t : ℝ =>
            Thesis.phase (-∑ j : Fin n, ω (e (j₀.succAbove j)) * y j) *
              ((t : ℂ) ^ 0 * ((B + t ^ 2 : ℝ) : ℂ) ^ (-α) * Thesis.phase (-(ω i₀ * t))) := by
        funext t
        dsimp only [g_c, B]
        rw [hΨ_sum_sq, hΨ_phase, pow_zero, one_mul]
        ring
      have hrew_r : (fun t : ℝ => g_r (Ψ (t, y))) =
          fun t : ℝ => (B + t ^ 2) ^ (-α.re + ((0 : ℕ) : ℝ) / 2) := by
        funext t
        dsimp only [g_r, B]
        rw [hΨ_sum_sq, Nat.cast_zero, zero_div, add_zero]
      rw [hrew_c, integral_const_mul, norm_mul, Thesis.norm_phase, one_mul, hrew_r]
      exact h_ibp hB h2α hη_ne
    have hnorm_fub :
        ‖euclidFSFourier α ω‖ ≤
          C_ibp * ((1 + ‖α‖) ^ K / ‖ω‖ ^ K) * V₀ := by
      rw [heq_fub_c]
      have hslice_int : Integrable (fun y : Fin n → ℝ => ∫ t : ℝ, g_r (Ψ (t, y))) :=
        hg_r_int.integral_prod_right
      calc
        ‖∫ y : Fin n → ℝ, ∫ t : ℝ, g_c (Ψ (t, y))‖
            ≤ ∫ y : Fin n → ℝ, ‖∫ t : ℝ, g_c (Ψ (t, y))‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y : Fin n → ℝ,
              C_ibp * ((1 + ‖α‖) ^ K / |ω i₀| ^ K) * ∫ t : ℝ, g_r (Ψ (t, y)) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hslice_int.const_mul _) (Eventually.of_forall hslice)
        _ = C_ibp * ((1 + ‖α‖) ^ K / ‖ω‖ ^ K) * (∫ x : ι → ℝ, g_r x) := by
              rw [integral_const_mul, hi₀_norm, ← heq_fub_r]
        _ ≤ C_ibp * ((1 + ‖α‖) ^ K / ‖ω‖ ^ K) * V₀ :=
              mul_le_mul_of_nonneg_left hvol_le (by positivity)
    have h1ω_le : (1 + ‖ω‖) ^ K ≤ (2 * ‖ω‖) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith) K
    have hdiv_ω : 1 / ‖ω‖ ^ K ≤ (2 : ℝ) ^ K / (1 + ‖ω‖) ^ K := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) K) (pow_pos (by positivity) K), one_mul,
        ← mul_pow]
      exact h1ω_le
    calc
      ‖euclidFSFourier α ω‖
          ≤ (C_ibp * V₀ * (1 + ‖α‖) ^ K) * (1 / ‖ω‖ ^ K) := by
            linarith [show C_ibp * ((1 + ‖α‖) ^ K / ‖ω‖ ^ K) * V₀ =
              (C_ibp * V₀ * (1 + ‖α‖) ^ K) * (1 / ‖ω‖ ^ K) by ring]
      _ ≤ (C_ibp * V₀ * (1 + ‖α‖) ^ K) * ((2 : ℝ) ^ K / (1 + ‖ω‖) ^ K) :=
            mul_le_mul_of_nonneg_left hdiv_ω (by positivity)
      _ = ((2 : ℝ) ^ K * (C_ibp * V₀)) * (1 + ‖α‖) ^ K / (1 + ‖ω‖) ^ K := by ring
      _ ≤ C_K * (1 + ‖α‖) ^ K / (1 + ‖ω‖) ^ K := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp [V₀]; linarith

/-! ## 3. Local and Global Archimedean Fubini–Study Fourier Factors and Dual-Lattice Summability -/

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s')
    have hs0 : 0 ≤ ∏ i ∈ s', f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hag)

/-- Local archimedean Fubini–Study height factor
`exp(-λ_θ · localProjLogHeight (.inf w) y · s) = (1 + ∑_j ‖y_j‖²)^{-w.mult · λ_θ · s / 2}`
at an infinite place `w : InfinitePlace L`. -/
def localArchFSKernel {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n : ℕ} (lam_θ : ℝ) (s : ℂ)
    (y : Fin n → (Place.inf w).Completion) : ℂ :=
  Complex.exp (-((lam_θ * localProjLogHeight (.inf w) y : ℝ) : ℂ) * s)

lemma localArchFSKernel_eq_cpow {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n : ℕ} (lam_θ : ℝ) (s : ℂ)
    (y : Fin n → (Place.inf w).Completion) :
    localArchFSKernel w lam_θ s y =
      ((1 + ∑ j : Fin n, ‖y j‖ ^ 2 : ℝ) : ℂ) ^
        (-(((w.mult : ℝ) * lam_θ / 2 : ℝ) : ℂ) * s) := by
  unfold localArchFSKernel
  have hpos : (0 : ℝ) < 1 + ∑ j : Fin n, ‖y j‖ ^ 2 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [localProjLogHeight_inf, cpow_ofReal_pos_eq_cexp hpos]
  congr 1
  push_cast
  ring

/-- Local archimedean Fourier transform at `(θ, w)`:
`∫_{(E_{θ, w})^{dim_θ}} localArchFSKernel w λ_θ s y · ∏_j ψ_w(-ξ_{θ, j} y_j) d y`. -/
def localArchFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (s : ℂ)
    (θ : BoundaryRayOrbit V) (w : NumberField.InfinitePlace (rayOrbitField V θ.out))
    (ξ : VectorGroupPoint V) : ℂ :=
  ∫ y : Fin (V.dim θ.out) → (Place.inf w).Completion,
    localArchFSKernel w (lam θ.out) s y *
      (∏ j : Fin (V.dim θ.out),
        (Place.inf w).psi
          (-algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
            (vectorGroupOrbitEquiv V ξ θ j) * y j))
    ∂(Measure.pi fun _ : Fin (V.dim θ.out) => (Place.inf w).dx)

/-- Global archimedean Fourier transform
`f̂_{∞, s}(ξ) = ∏_{θ ∈ R / Γ} ∏_{w ∈ Ω_{E_θ}^∞} localArchFourierFactor V lam s θ w ξ`. -/
def archFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (s : ℂ)
    (ξ : VectorGroupPoint V) : ℂ :=
  ∏ θ : BoundaryRayOrbit V,
    ∏ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
      localArchFourierFactor V lam s θ w ξ

/-- Global archimedean `ℓ¹` norm of a rational vector-group element `ξ ∈ G(F)` across all orbit
fields `E_θ`, infinite places `w ∈ Ω_{E_θ}^∞`, and coordinates `j ∈ Fin (dim_θ)`. -/
def archVectorNorm {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V) : ℝ :=
  ∑ θ : BoundaryRayOrbit V,
    ∑ w : NumberField.InfinitePlace (rayOrbitField V θ.out),
      ∑ j : Fin (V.dim θ.out),
        ‖algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
          (vectorGroupOrbitEquiv V ξ θ j)‖

lemma archVectorNorm_nonneg {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V) :
    0 ≤ archVectorNorm V ξ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_coord_le_archVectorNorm {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (ξ : VectorGroupPoint V)
    (θ : BoundaryRayOrbit V) (w : NumberField.InfinitePlace (rayOrbitField V θ.out))
    (j : Fin (V.dim θ.out)) :
    ‖algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
      (vectorGroupOrbitEquiv V ξ θ j)‖ ≤ archVectorNorm V ξ := by
  let S_j : NumberField.InfinitePlace (rayOrbitField V θ.out) → Fin (V.dim θ.out) → ℝ :=
    fun w' j' =>
      ‖algebraMap (rayOrbitField V θ.out) (Place.inf w').Completion
        (vectorGroupOrbitEquiv V ξ θ j')‖
  let S_w : NumberField.InfinitePlace (rayOrbitField V θ.out) → ℝ :=
    fun w' => ∑ j' : Fin (V.dim θ.out), S_j w' j'
  let S_θ : BoundaryRayOrbit V → ℝ := fun θ' =>
    ∑ w' : NumberField.InfinitePlace (rayOrbitField V θ'.out),
      ∑ j' : Fin (V.dim θ'.out),
        ‖algebraMap (rayOrbitField V θ'.out) (Place.inf w').Completion
          (vectorGroupOrbitEquiv V ξ θ' j')‖
  have h1 : S_j w j ≤ S_w w :=
    Finset.single_le_sum (f := S_j w) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : S_w w ≤ S_θ θ :=
    Finset.single_le_sum (f := S_w)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ w)
  have h3 : S_θ θ ≤ ∑ θ' : BoundaryRayOrbit V, S_θ θ' :=
    Finset.single_le_sum (f := S_θ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ θ)
  exact (h1.trans h2).trans h3

/-- Measure-preserving equivalence `(Fin n → ℝ) ≃ᵐ (Fin n → (Place.inf w).Completion)` at a real
infinite place `w`. -/
private def realArchTupleEquiv {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsReal) (n : ℕ) :
    (Fin n → ℝ) ≃ᵐ (Fin n → (Place.inf w).Completion) :=
  MeasurableEquiv.piCongrRight fun _ : Fin n =>
    (Place.Infinity.equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_realArchTupleEquiv {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsReal) (n : ℕ) :
    MeasurePreserving (realArchTupleEquiv hw n) volume
      (Measure.pi fun _ : Fin n => (Place.inf w).dx) := by
  refine ⟨(realArchTupleEquiv hw n).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [(realArchTupleEquiv hw n).map_apply]
  have hpre :
      (realArchTupleEquiv hw n) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin n => (Place.Infinity.equivReal hw).symm ⁻¹' s j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact Iff.rfl
  rw [hpre, volume_pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hm : Measurable (Place.Infinity.equivReal hw).symm :=
    (Place.Infinity.equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.continuous.measurable
  rw [Place.dx_real hw, Measure.map_apply hm (hs j)]

/-- Equivalence `(Fin n ⊕ Fin n → ℝ) ≃ᵐ (Fin n → (Place.inf w).Completion)` mapping
`((2 : ℝ≥0∞) ^ n) • volume` to `Measure.pi (fun _ : Fin n => (Place.inf w).dx)` at a complex
infinite place `w`. -/
private def complexArchTupleEquiv {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsComplex) (n : ℕ) :
    (Fin n ⊕ Fin n → ℝ) ≃ᵐ (Fin n → (Place.inf w).Completion) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin n =>
      Complex.measurableEquivRealProd.symm.trans
        (Place.Infinity.equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)

private lemma map_complexArchTupleEquiv {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsComplex) (n : ℕ) :
    Measure.map (complexArchTupleEquiv hw n)
      (((2 : ℝ≥0∞) ^ n) • (volume : Measure (Fin n ⊕ Fin n → ℝ))) =
      Measure.pi fun _ : Fin n => (Place.inf w).dx := by
  let Ψ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  have hΨ : MeasurePreserving Ψ volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ))
  let ec : ℝ × ℝ ≃ᵐ (Place.inf w).Completion :=
    Complex.measurableEquivRealProd.symm.trans
      (Place.Infinity.equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [(complexArchTupleEquiv hw n).map_apply, Measure.smul_apply, smul_eq_mul]
  have hpre :
      (complexArchTupleEquiv hw n) ⁻¹' Set.univ.pi s =
        Ψ ⁻¹' Set.univ.pi (fun j : Fin n => ec ⁻¹' s j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact Iff.rfl
  have hmeas_pi : MeasurableSet (Set.univ.pi fun j : Fin n => ec ⁻¹' s j) :=
    MeasurableSet.univ_pi fun j => (hs j).preimage ec.measurable
  rw [hpre, hΨ.measure_preimage hmeas_pi.nullMeasurableSet, volume_pi_pi]
  have hpow : (2 : ℝ≥0∞) ^ n = ∏ _j : Fin n, (2 : ℝ≥0∞) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hm_c : Measurable (Place.Infinity.equivComplex hw).symm :=
    (Place.Infinity.equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.continuous.measurable
  have hms_j : MeasurableSet ((Place.Infinity.equivComplex hw).symm ⁻¹' s j) :=
    (hs j).preimage hm_c
  rw [Place.dx_complex hw, Measure.map_apply hm_c (hs j), Measure.smul_apply, smul_eq_mul]
  congr 1
  have hpre_j : ec ⁻¹' s j =
      Complex.measurableEquivRealProd.symm ⁻¹' ((Place.Infinity.equivComplex hw).symm ⁻¹' s j) :=
    rfl
  rw [hpre_j,
    Complex.volume_preserving_equiv_real_prod.symm.measure_preimage hms_j.nullMeasurableSet]

private lemma equivComplex_complexArchTupleEquiv_apply {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsComplex) {n : ℕ}
    (x : Fin n ⊕ Fin n → ℝ) (j : Fin n) :
    Place.Infinity.equivComplex hw (complexArchTupleEquiv hw n x j) =
      ({ re := x (.inl j), im := x (.inr j) } : ℂ) := by
  change Place.Infinity.equivComplex hw
    ((Place.Infinity.equivComplex hw).symm
      (Complex.measurableEquivRealProd.symm (x (.inl j), x (.inr j)))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- Sharp local archimedean Fubini–Study kernel integrability on `(E_{θ, w})^{dim_θ}` whenever
`0 < n` and `(n : ℝ) < lam_θ * s.re`. -/
theorem integrable_localArchFSKernel {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n : ℕ} (hn : 0 < n) {lam_θ : ℝ} {s : ℂ}
    (hs : (n : ℝ) < lam_θ * s.re) :
    Integrable (localArchFSKernel w (n := n) lam_θ s)
      (Measure.pi fun _ : Fin n => (Place.inf w).dx) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases w.isReal_or_isComplex with hw | hw
  · have hmp := measurePreserving_realArchTupleEquiv hw n
    rw [← hmp.integrable_comp_emb (realArchTupleEquiv hw n).measurableEmbedding]
    have heq : (localArchFSKernel w lam_θ s ∘ realArchTupleEquiv hw n) =
        fun x : Fin n → ℝ =>
          ((1 + ∑ j : Fin n, (x j) ^ 2 : ℝ) : ℂ) ^ (-(((lam_θ / 2 : ℝ) : ℂ) * s)) *
            Thesis.phase (-∑ j : Fin n, (0 : Fin n → ℝ) j * x j) := by
      funext x
      simp only [Function.comp_apply, localArchFSKernel_eq_cpow,
        NumberField.InfinitePlace.mult_isReal ⟨w, hw⟩, Nat.cast_one, one_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
        mul_one, neg_mul]
      congr 3
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖(Place.Infinity.equivReal hw).symm (x j)‖ ^ 2 = (x j) ^ 2
      rw [← Place.Infinity.norm_equivReal hw, AlgEquiv.apply_symm_apply, Real.norm_eq_abs,
        sq_abs]
    rw [heq]
    refine integrable_euclidFSIntegrand ?_ 0
    rw [Fintype.card_fin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · have hmap := map_complexArchTupleEquiv hw n
    rw [← hmap, (complexArchTupleEquiv hw n).measurableEmbedding.integrable_map_iff,
      integrable_smul_measure (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    have heq : (localArchFSKernel w lam_θ s ∘ complexArchTupleEquiv hw n) =
        fun x : Fin n ⊕ Fin n → ℝ =>
          ((1 + ∑ i : Fin n ⊕ Fin n, (x i) ^ 2 : ℝ) : ℂ) ^ (-((lam_θ : ℂ) * s)) *
            Thesis.phase (-∑ i : Fin n ⊕ Fin n, (0 : Fin n ⊕ Fin n → ℝ) i * x i) := by
      funext x
      simp only [Function.comp_apply, localArchFSKernel_eq_cpow,
        NumberField.InfinitePlace.mult_isComplex ⟨w, hw⟩, Nat.cast_ofNat,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, AddChar.map_zero_eq_one,
        mul_one, neg_mul]
      have h2 : ((2 : ℝ) * lam_θ / 2 : ℝ) = lam_θ := by ring
      rw [h2]
      congr 3
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Place.Infinity.norm_equivComplex hw, equivComplex_complexArchTupleEquiv_apply hw x j,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      ring
    rw [heq]
    refine integrable_euclidFSIntegrand ?_ 0
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith

/-- Generic local archimedean Fubini–Study Fourier integral over `(L_w)^n` for any number field
`L`, avoiding any unfolding of `BoundaryRayOrbit V`. -/
private def fieldLocalArchFourier {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n : ℕ} (lam_θ : ℝ) (s : ℂ) (a : Fin n → L) : ℂ :=
  ∫ y : Fin n → (Place.inf w).Completion,
    localArchFSKernel w lam_θ s y *
      (∏ j : Fin n,
        (Place.inf w).psi (-algebraMap L (Place.inf w).Completion (a j) * y j))
    ∂(Measure.pi fun _ : Fin n => (Place.inf w).dx)

private lemma localArchFourierFactor_eq_field {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (lam : R → ℝ) (s : ℂ)
    (θ : BoundaryRayOrbit V) (w : NumberField.InfinitePlace (rayOrbitField V θ.out))
    (ξ : VectorGroupPoint V) :
    localArchFourierFactor V lam s θ w ξ =
      fieldLocalArchFourier w (lam θ.out) s (vectorGroupOrbitEquiv V ξ θ) := rfl

private lemma fieldLocalArchFourier_real_eq {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsReal) {n : ℕ}
    (lam_θ : ℝ) (s : ℂ) (a : Fin n → L) :
    fieldLocalArchFourier w lam_θ s a =
      euclidFSFourier (((lam_θ / 2 : ℝ) : ℂ) * s)
        (fun j : Fin n =>
          Place.Infinity.equivReal hw (algebraMap L (Place.inf w).Completion (a j))) := by
  let ωR : Fin n → ℝ := fun j =>
    Place.Infinity.equivReal hw (algebraMap L (Place.inf w).Completion (a j))
  unfold fieldLocalArchFourier euclidFSFourier
  have hmp := measurePreserving_realArchTupleEquiv hw n
  rw [← hmp.integral_comp' _]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [localArchFSKernel_eq_cpow, NumberField.InfinitePlace.mult_isReal ⟨w, hw⟩,
    Nat.cast_one, one_mul]
  congr 1
  · congr 2
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖(Place.Infinity.equivReal hw).symm (x j)‖ ^ 2 = (x j) ^ 2
      rw [← Place.Infinity.norm_equivReal hw, AlgEquiv.apply_symm_apply, Real.norm_eq_abs,
        sq_abs]
    · ring
  · have hpsi : ∀ j : Fin n,
        (Place.inf w).psi
          (-algebraMap L (Place.inf w).Completion (a j) * realArchTupleEquiv hw n x j) =
          Thesis.phase (-(ωR j * x j)) := by
      intro j
      rw [Place.psi_inf_real hw, map_mul, map_neg]
      change Thesis.phase (-(ωR j) *
        Place.Infinity.equivReal hw ((Place.Infinity.equivReal hw).symm (x j))) = _
      rw [AlgEquiv.apply_symm_apply, neg_mul]
    simp_rw [hpsi]
    clear hpsi
    have hprod_phase : ∀ (s_set : Finset (Fin n)),
        (∏ j ∈ s_set, Thesis.phase (-(ωR j * x j))) =
          Thesis.phase (-∑ j ∈ s_set, ωR j * x j) := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert j s' hj ih =>
        rw [Finset.prod_insert hj, ih, ← AddChar.map_add_eq_mul, Finset.sum_insert hj]
        congr 1; ring
    exact hprod_phase univ

private lemma fieldLocalArchFourier_complex_eq {L : Type*} [Field L] [NumberField L]
    {w : NumberField.InfinitePlace L} (hw : w.IsComplex) {n : ℕ}
    (lam_θ : ℝ) (s : ℂ) (a : Fin n → L) :
    fieldLocalArchFourier w lam_θ s a =
      ((2 : ℂ) ^ n) *
        euclidFSFourier (((lam_θ : ℝ) : ℂ) * s)
          (Sum.elim
            (fun j : Fin n =>
              2 * (Place.Infinity.equivComplex hw
                (algebraMap L (Place.inf w).Completion (a j))).re)
            (fun j : Fin n =>
              -2 * (Place.Infinity.equivComplex hw
                (algebraMap L (Place.inf w).Completion (a j))).im)) := by
  let c : Fin n → ℂ := fun j =>
    Place.Infinity.equivComplex hw (algebraMap L (Place.inf w).Completion (a j))
  let ωC : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun j => 2 * (c j).re) (fun j => -2 * (c j).im)
  unfold fieldLocalArchFourier euclidFSFourier
  rw [← map_complexArchTupleEquiv hw n,
    (complexArchTupleEquiv hw n).measurableEmbedding.integral_map,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [localArchFSKernel_eq_cpow, NumberField.InfinitePlace.mult_isComplex ⟨w, hw⟩,
    Nat.cast_ofNat]
  congr 1
  · congr 2
    · congr 1
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Place.Infinity.norm_equivComplex hw, equivComplex_complexArchTupleEquiv_apply hw x j,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      ring
    · push_cast; ring
  · have hpsi : ∀ j : Fin n,
        (Place.inf w).psi
          (-algebraMap L (Place.inf w).Completion (a j) * complexArchTupleEquiv hw n x j) =
          Thesis.phase (-(ωC (.inl j) * x (.inl j) + ωC (.inr j) * x (.inr j))) := by
      intro j
      rw [Place.Infinity.psi_inf_complex hw, map_mul (Place.Infinity.equivComplex hw),
        map_neg (Place.Infinity.equivComplex hw),
        equivComplex_complexArchTupleEquiv_apply hw x j]
      congr 1
      dsimp only [ωC, c, Sum.elim_inl, Sum.elim_inr]
      simp [Complex.mul_re]
      ring
    simp_rw [hpsi]
    clear hpsi
    have hprod_phase : ∀ (s_set : Finset (Fin n)),
        (∏ j ∈ s_set, Thesis.phase (-(ωC (.inl j) * x (.inl j) + ωC (.inr j) * x (.inr j)))) =
          Thesis.phase
            (-(∑ j ∈ s_set, ωC (.inl j) * x (.inl j) +
                ∑ j ∈ s_set, ωC (.inr j) * x (.inr j))) := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert j s' hj ih =>
        rw [Finset.prod_insert hj, ih, ← AddChar.map_add_eq_mul,
          Finset.sum_insert hj, Finset.sum_insert hj]
        congr 1; ring
    rw [hprod_phase univ, Fintype.sum_sum_type]

/-- Closed Euler–Beta evaluation of `fieldLocalArchFourier` at zero frequency when
`lam_θ * a₀ = n + (m_θ : ℝ)⁻¹`. -/
private lemma fieldLocalArchFourier_at_zero {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n m_θ : ℕ} (hn : 0 < n) (hm : 0 < m_θ)
    {lam_θ a₀ : ℝ} (hadj : lam_θ * a₀ = (n : ℝ) + (m_θ : ℝ)⁻¹) :
    fieldLocalArchFourier w (n := n) lam_θ (a₀ : ℂ) 0 =
      ((((2 : ℝ) ^ ((w.mult - 1) * n)) *
        (Real.pi ^ (((w.mult : ℝ) * (n : ℝ)) / 2)) *
        Real.Gamma ((w.mult : ℝ) / (2 * (m_θ : ℝ))) /
        Real.Gamma (((w.mult : ℝ) / 2) * ((n : ℝ) + (m_θ : ℝ)⁻¹)) : ℝ) : ℂ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm_pos : (0 : ℝ) < (m_θ : ℝ) := Nat.cast_pos.mpr hm
  rcases w.isReal_or_isComplex with hw | hw
  · rw [fieldLocalArchFourier_real_eq hw]
    have hω0 : (fun j : Fin n =>
        Place.Infinity.equivReal hw
          (algebraMap L (Place.inf w).Completion ((0 : Fin n → L) j))) = 0 := by
      funext j; simp
    let αR : ℝ := ((1 : ℝ) / 2) * ((n : ℝ) + (m_θ : ℝ)⁻¹)
    have hαR_eq : (((lam_θ / 2 : ℝ) : ℂ) * (a₀ : ℂ)) = (αR : ℂ) := by
      dsimp [αR]
      rw [← Complex.ofReal_mul]
      congr 1; linarith
    have hαR_gt : (Fintype.card (Fin n) : ℝ) / 2 < αR := by
      rw [Fintype.card_fin]
      dsimp [αR]
      have : 0 < (m_θ : ℝ)⁻¹ := inv_pos.mpr hm_pos
      linarith
    rw [hω0, hαR_eq, euclidFSFourier_zero_ofReal hαR_gt, Fintype.card_fin,
      NumberField.InfinitePlace.mult_isReal ⟨w, hw⟩]
    congr 1
    dsimp [αR]
    simp only [zero_mul, pow_zero, one_mul, Nat.cast_one]
    congr 2
    ring_nf
  · rw [fieldLocalArchFourier_complex_eq hw]
    have hω0 :
        Sum.elim
          (fun j : Fin n =>
            2 * (Place.Infinity.equivComplex hw
              (algebraMap L (Place.inf w).Completion ((0 : Fin n → L) j))).re)
          (fun j : Fin n =>
            -2 * (Place.Infinity.equivComplex hw
              (algebraMap L (Place.inf w).Completion ((0 : Fin n → L) j))).im) = 0 := by
      funext i
      cases i <;> simp
    let αC : ℝ := (n : ℝ) + (m_θ : ℝ)⁻¹
    have hαC_eq : (((lam_θ : ℝ) : ℂ) * (a₀ : ℂ)) = (αC : ℂ) := by
      dsimp [αC]
      rw [← Complex.ofReal_mul, hadj]
    have hαC_gt : (Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2 < αC := by
      rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      dsimp [αC]
      have : 0 < (m_θ : ℝ)⁻¹ := inv_pos.mpr hm_pos
      linarith
    rw [hω0, hαC_eq, euclidFSFourier_zero_ofReal hαC_gt,
      Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
      NumberField.InfinitePlace.mult_isComplex ⟨w, hw⟩]
    have h2pow : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [h2pow, ← Complex.ofReal_mul]
    congr 1
    dsimp [αC]
    have hsub1 : (2 - 1 : ℕ) * n = n := one_mul n
    rw [hsub1]
    have hhalf : ((2 : ℝ) / 2) = 1 := by norm_num
    have h2m : (2 : ℝ) / (2 * (m_θ : ℝ)) = (m_θ : ℝ)⁻¹ := by
      field_simp
    have h2dim : ((n : ℝ) + (n : ℝ)) / 2 = ((2 : ℝ) * (n : ℝ)) / 2 := by ring
    have hsub : (n : ℝ) + (m_θ : ℝ)⁻¹ - (2 : ℝ) * (n : ℝ) / 2 = (m_θ : ℝ)⁻¹ := by ring
    rw [hhalf, one_mul, h2m, h2dim, hsub]
    ring

/-- Uniform local decay bound for `fieldLocalArchFourier` along any coordinate `j₀ : Fin n`. -/
private lemma exists_fieldLocalArchFourier_coord_decay {L : Type*} [Field L] [NumberField L]
    (w : NumberField.InfinitePlace L) {n : ℕ} (hn : 0 < n) (lam_θ : ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (m : ℕ) :
    ∃ B_m : ℝ, 0 < B_m ∧
      ∀ {s : ℂ}, (n : ℝ) + δ₀ ≤ s.re * lam_θ →
      ∀ (a : Fin n → L),
        ‖fieldLocalArchFourier w lam_θ s a‖ ≤ B_m * (1 + ‖s‖) ^ m ∧
        ∀ j₀ : Fin n,
          ‖fieldLocalArchFourier w lam_θ s a‖ ≤
            B_m * (1 + ‖s‖) ^ m /
              (1 + ‖algebraMap L (Place.inf w).Completion (a j₀)‖) ^ m := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases w.isReal_or_isComplex with hw | hw
  · obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
      exists_euclidFSFourier_decay (Fin n) (δ₀ := δ₀ / 2) (by positivity) m
    let S_scale : ℝ := max 1 (|lam_θ| / 2)
    have hS_pos : 0 < S_scale := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C_m * S_scale ^ m, by positivity, fun {s} hs a => ?_⟩
    rw [fieldLocalArchFourier_real_eq hw lam_θ s a]
    let ωR : Fin n → ℝ := fun j =>
      Place.Infinity.equivReal hw (algebraMap L (Place.inf w).Completion (a j))
    let αR : ℂ := ((lam_θ / 2 : ℝ) : ℂ) * s
    have hαR_re : (Fintype.card (Fin n) : ℝ) / 2 + δ₀ / 2 ≤ αR.re := by
      rw [Fintype.card_fin]
      dsimp [αR]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have h1 : ‖euclidFSFourier αR ωR‖ ≤ C_m * (1 + ‖αR‖) ^ m / (1 + ‖ωR‖) ^ m :=
      hC_m hαR_re ωR
    have hα_le : 1 + ‖αR‖ ≤ S_scale * (1 + ‖s‖) := by
      have hnorm_α : ‖αR‖ = (|lam_θ| / 2) * ‖s‖ := by
        dsimp [αR]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          show |(2 : ℝ)| = 2 by norm_num]
      have hs1 : (1 : ℝ) ≤ S_scale := le_max_left _ _
      have hs2 : |lam_θ| / 2 ≤ S_scale := le_max_right _ _
      rw [hnorm_α, mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_right hs2 (norm_nonneg s)]
    have hnum_le : C_m * (1 + ‖αR‖) ^ m ≤ (C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by
      calc
        C_m * (1 + ‖αR‖) ^ m
            ≤ C_m * (S_scale * (1 + ‖s‖)) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα_le m) hC_m_pos.le
        _ = (C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by rw [mul_pow]; ring
    refine ⟨?_, fun j₀ => ?_⟩
    · calc
        ‖euclidFSFourier αR ωR‖
            ≤ C_m * (1 + ‖αR‖) ^ m / (1 + ‖ωR‖) ^ m := h1
        _ ≤ C_m * (1 + ‖αR‖) ^ m / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one
                (one_le_pow₀ (by linarith [norm_nonneg ωR]))
        _ ≤ (C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by rwa [div_one]
    · have hj₀ : ‖algebraMap L (Place.inf w).Completion (a j₀)‖ ≤ ‖ωR‖ := by
        have h := norm_le_pi_norm ωR j₀
        change ‖Place.Infinity.equivReal hw (algebraMap L (Place.inf w).Completion (a j₀))‖ ≤ ‖ωR‖ at h
        rwa [Place.Infinity.norm_equivReal hw] at h
      exact h1.trans (div_le_div₀ (by positivity) hnum_le
        (pow_pos (by linarith [norm_nonneg (algebraMap L (Place.inf w).Completion (a j₀))]) m)
        (pow_le_pow_left₀ (by positivity) (by linarith) m))
  · obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
      exists_euclidFSFourier_decay (Fin n ⊕ Fin n) (δ₀ := δ₀) hδ₀ m
    let S_scale : ℝ := max 1 |lam_θ|
    have hS_pos : 0 < S_scale := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨(2 : ℝ) ^ n * C_m * S_scale ^ m, by positivity, fun {s} hs a => ?_⟩
    rw [fieldLocalArchFourier_complex_eq hw lam_θ s a, norm_mul, norm_pow, Complex.norm_ofNat]
    let c : Fin n → ℂ := fun j =>
      Place.Infinity.equivComplex hw (algebraMap L (Place.inf w).Completion (a j))
    let ωC : Fin n ⊕ Fin n → ℝ :=
      Sum.elim (fun j => 2 * (c j).re) (fun j => -2 * (c j).im)
    let αC : ℂ := ((lam_θ : ℝ) : ℂ) * s
    have hαC_re : (Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2 + δ₀ ≤ αC.re := by
      rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      dsimp [αC]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have h1 : ‖euclidFSFourier αC ωC‖ ≤ C_m * (1 + ‖αC‖) ^ m / (1 + ‖ωC‖) ^ m :=
      hC_m hαC_re ωC
    have hα_le : 1 + ‖αC‖ ≤ S_scale * (1 + ‖s‖) := by
      have hnorm_α : ‖αC‖ = |lam_θ| * ‖s‖ := by
        dsimp [αC]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : (1 : ℝ) ≤ S_scale := le_max_left _ _
      have hs2 : |lam_θ| ≤ S_scale := le_max_right _ _
      rw [hnorm_α, mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_right hs2 (norm_nonneg s)]
    have hnum_le :
        (2 : ℝ) ^ n * (C_m * (1 + ‖αC‖) ^ m) ≤
          ((2 : ℝ) ^ n * C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by
      calc
        (2 : ℝ) ^ n * (C_m * (1 + ‖αC‖) ^ m)
            ≤ (2 : ℝ) ^ n * (C_m * (S_scale * (1 + ‖s‖)) ^ m) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα_le m) hC_m_pos.le)
                (by positivity)
        _ = ((2 : ℝ) ^ n * C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by rw [mul_pow]; ring
    refine ⟨?_, fun j₀ => ?_⟩
    · calc
        (2 : ℝ) ^ n * ‖euclidFSFourier αC ωC‖
            ≤ (2 : ℝ) ^ n * (C_m * (1 + ‖αC‖) ^ m / (1 + ‖ωC‖) ^ m) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 : ℝ) ^ n * (C_m * (1 + ‖αC‖) ^ m / 1) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) zero_lt_one
                  (one_le_pow₀ (by linarith [norm_nonneg ωC])))
                (by positivity)
        _ ≤ ((2 : ℝ) ^ n * C_m * S_scale ^ m) * (1 + ‖s‖) ^ m := by rwa [div_one]
    · have hj₀ : ‖algebraMap L (Place.inf w).Completion (a j₀)‖ ≤ ‖ωC‖ := by
        have hre : |2 * (c j₀).re| ≤ ‖ωC‖ := by
          simpa [ωC, Real.norm_eq_abs] using norm_le_pi_norm ωC (.inl j₀)
        have him : |-2 * (c j₀).im| ≤ ‖ωC‖ := by
          simpa [ωC, Real.norm_eq_abs] using norm_le_pi_norm ωC (.inr j₀)
        have hre2 : (c j₀).re ^ 2 ≤ (‖ωC‖ / 2) ^ 2 := by
          have habs : |(c j₀).re| ≤ ‖ωC‖ / 2 := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hre
            linarith
          nlinarith [abs_nonneg (c j₀).re, norm_nonneg ωC, sq_abs (c j₀).re]
        have him2 : (c j₀).im ^ 2 ≤ (‖ωC‖ / 2) ^ 2 := by
          have habs : |(c j₀).im| ≤ ‖ωC‖ / 2 := by
            rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at him
            linarith
          nlinarith [abs_nonneg (c j₀).im, norm_nonneg ωC, sq_abs (c j₀).im]
        have hcj_sq : ‖c j₀‖ ^ 2 ≤ ‖ωC‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          nlinarith
        have hcj : ‖c j₀‖ ≤ ‖ωC‖ := by
          nlinarith [norm_nonneg (c j₀), norm_nonneg ωC]
        dsimp [c] at hcj
        rwa [Place.Infinity.norm_equivComplex hw] at hcj
      calc
        (2 : ℝ) ^ n * ‖euclidFSFourier αC ωC‖
            ≤ ((2 : ℝ) ^ n * (C_m * (1 + ‖αC‖) ^ m)) / (1 + ‖ωC‖) ^ m := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((2 : ℝ) ^ n * C_m * S_scale ^ m) * (1 + ‖s‖) ^ m /
              (1 + ‖algebraMap L (Place.inf w).Completion (a j₀)‖) ^ m :=
              div_le_div₀ (by positivity) hnum_le
                (pow_pos (by linarith [norm_nonneg (algebraMap L (Place.inf w).Completion (a j₀))]) m)
                (pow_le_pow_left₀ (by positivity) (by linarith) m)

/-- Strict positivity of Moerman's archimedean Tamagawa factor `archTamagawaFactor V m > 0`. -/
theorem archTamagawaFactor_pos {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    (hm : ∀ i : R, 0 < m i) :
    0 < archTamagawaFactor V m := by
  unfold archTamagawaFactor
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_pos fun θ _ => Finset.prod_pos fun u _ => ?_
  have hmult : (0 : ℝ) < (u.mult : ℝ) :=
    Nat.cast_pos.mpr NumberField.InfinitePlace.mult_pos
  have hm_pos : (0 : ℝ) < (m θ.out : ℝ) := Nat.cast_pos.mpr (hm θ.out)
  have hdim_pos : (0 : ℝ) < (V.dim θ.out : ℝ) := Nat.cast_pos.mpr (V.dim_pos θ.out)
  have hg1 : 0 < Real.Gamma ((u.mult : ℝ) / (2 * (m θ.out : ℝ))) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (((u.mult : ℝ) / 2) * ((V.dim θ.out : ℝ) + (m θ.out : ℝ)⁻¹)) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **Exact Closed Evaluation at `(s, ξ) = (a, 0)` (`archFourierFactor_at_a_zero`)**:
Under an adjoint-rigid polarization `IsAdjointRigidPolarization V m lam a` with `m_i ≥ 1`, the
global archimedean Fubini–Study Fourier factor at `(a, 0)` equals Moerman's Euler–Beta archimedean
Tamagawa factor `archTamagawaFactor V m` verbatim. -/
theorem archFourierFactor_at_a_zero {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {m : R → ℕ}
    (hm : ∀ i : R, 0 < m i) {lam : R → ℝ} {a : ℝ}
    (hadj : IsAdjointRigidPolarization V m lam a) :
    archFourierFactor V lam (a : ℂ) 0 = (archTamagawaFactor V m : ℂ) := by
  unfold archFourierFactor archTamagawaFactor
  rw [finprod_eq_prod_of_fintype, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun θ _ => ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hadj_θ : lam θ.out * a = (V.dim θ.out : ℝ) + (m θ.out : ℝ)⁻¹ := by
    have h := hadj.2.2.2 θ.out
    unfold logAnticanonicalWeights at h
    linarith
  rw [localArchFourierFactor_eq_field]
  have ha0 : vectorGroupOrbitEquiv V (0 : VectorGroupPoint V) θ = 0 := by
    funext j
    exact vectorGroupOrbitEquiv_zero V θ j
  rw [ha0]
  exact fieldLocalArchFourier_at_zero w (V.dim_pos θ.out) (hm θ.out) hadj_θ

private lemma differentiableOn_complex_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z : ℂ => ∏ i ∈ s, f i z) U := by
  induction s using Finset.induction_on with
  | empty => exact differentiableOn_const (1 : ℂ)
  | @insert i s' hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Holomorphicity of `s ↦ archFourierFactor V lam s ξ` on `{s : ℂ | ∀ θ, dim_θ / λ_θ < s.re}`. -/
theorem differentiableOn_archFourierFactor {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (hlam_pos : ∀ i : R, 0 < lam i) (ξ : VectorGroupPoint V) :
    DifferentiableOn ℂ (fun s : ℂ => archFourierFactor V lam s ξ)
      {s : ℂ | ∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) / lam θ.out < s.re} := by
  unfold archFourierFactor
  refine differentiableOn_complex_finset_prod univ fun θ _ =>
    differentiableOn_complex_finset_prod univ fun w _ => ?_
  have : Nonempty (Fin (V.dim θ.out)) := Fin.pos_iff_nonempty.mp (V.dim_pos θ.out)
  have hlam_θ : 0 < lam θ.out := hlam_pos θ.out
  simp_rw [localArchFourierFactor_eq_field]
  rcases w.isReal_or_isComplex with hw | hw
  · have heq : (fun s : ℂ =>
        fieldLocalArchFourier w (lam θ.out) s (vectorGroupOrbitEquiv V ξ θ)) =
        (fun α : ℂ => euclidFSFourier α
          (fun j : Fin (V.dim θ.out) =>
            Place.Infinity.equivReal hw
              (algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
                (vectorGroupOrbitEquiv V ξ θ j)))) ∘
          (fun s : ℂ => ((lam θ.out / 2 : ℝ) : ℂ) * s) := by
      funext s
      exact fieldLocalArchFourier_real_eq hw (lam θ.out) s (vectorGroupOrbitEquiv V ξ θ)
    rw [heq]
    refine (differentiableOn_euclidFSFourier _).comp
      (differentiableOn_id.const_mul _) fun s hs => ?_
    have hs_θ := hs θ
    rw [div_lt_iff₀ hlam_θ] at hs_θ
    change (Fintype.card (Fin (V.dim θ.out)) : ℝ) / 2 <
      (((lam θ.out / 2 : ℝ) : ℂ) * s).re
    rw [Fintype.card_fin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · have heq : (fun s : ℂ =>
        fieldLocalArchFourier w (lam θ.out) s (vectorGroupOrbitEquiv V ξ θ)) =
        fun s : ℂ => ((2 : ℂ) ^ (V.dim θ.out)) *
          ((fun α : ℂ => euclidFSFourier α
            (Sum.elim
              (fun j : Fin (V.dim θ.out) =>
                2 * (Place.Infinity.equivComplex hw
                  (algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
                    (vectorGroupOrbitEquiv V ξ θ j))).re)
              (fun j : Fin (V.dim θ.out) =>
                -2 * (Place.Infinity.equivComplex hw
                  (algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
                    (vectorGroupOrbitEquiv V ξ θ j))).im))) ∘
            (fun s : ℂ => ((lam θ.out : ℝ) : ℂ) * s)) s := by
      funext s
      exact fieldLocalArchFourier_complex_eq hw (lam θ.out) s (vectorGroupOrbitEquiv V ξ θ)
    rw [heq]
    refine DifferentiableOn.const_mul ?_ _
    refine (differentiableOn_euclidFSFourier _).comp
      (differentiableOn_id.const_mul _) fun s hs => ?_
    have hs_θ := hs θ
    rw [div_lt_iff₀ hlam_θ] at hs_θ
    change (Fintype.card (Fin (V.dim θ.out) ⊕ Fin (V.dim θ.out)) : ℝ) / 2 <
      (((lam θ.out : ℝ) : ℂ) * s).re
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith

/-- **Arbitrary-Order Global Archimedean Vertical-Strip Rapid Decay
(`exists_archFourierFactor_vertical_decay`)**:
For any positive polarization `∀ i, 0 < lam i`, any margin `δ₀ > 0`, and any order `K : ℕ`, there
exists `C_K > 0` such that on the half-plane `∀ θ, dim_θ + δ₀ ≤ s.re · λ_θ` and across all
frequencies `ξ : VectorGroupPoint V`,
`‖archFourierFactor V lam s ξ‖ ≤ C_K · (1 + ‖s‖)^K / (1 + archVectorNorm V ξ)^K`. -/
theorem exists_archFourierFactor_vertical_decay {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) {lam : R → ℝ}
    (_hlam_pos : ∀ i : R, 0 < lam i) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {s : ℂ}, (∀ θ : BoundaryRayOrbit V, (V.dim θ.out : ℝ) + δ₀ ≤ s.re * lam θ.out) →
      ∀ ξ : VectorGroupPoint V,
        ‖archFourierFactor V lam s ξ‖ ≤
          C_K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K := by
  by_cases hR : Nonempty R
  · let P_type := Σ θ : BoundaryRayOrbit V, NumberField.InfinitePlace (rayOrbitField V θ.out)
    have hBO_ne : Nonempty (BoundaryRayOrbit V) := by
      let _ : MulAction Gal(E/F) R := vectorRayMulAction V
      exact ⟨Quotient.mk _ hR.some⟩
    have hP_ne : Nonempty P_type :=
      ⟨⟨hBO_ne.some, Classical.arbitrary _⟩⟩
    let Coord_type := Σ (θ : BoundaryRayOrbit V),
      NumberField.InfinitePlace (rayOrbitField V θ.out) × Fin (V.dim θ.out)
    have hCoord_ne : Nonempty Coord_type :=
      ⟨⟨hP_ne.some.1, (hP_ne.some.2, ⟨0, V.dim_pos hP_ne.some.1.out⟩)⟩⟩
    choose B0 hB0_pos hB0 using fun p : P_type =>
      exists_fieldLocalArchFourier_coord_decay p.2 (V.dim_pos p.1.out) (lam p.1.out) hδ₀ 0
    choose BK hBK_pos hBK using fun p : P_type =>
      exists_fieldLocalArchFourier_coord_decay p.2 (V.dim_pos p.1.out) (lam p.1.out) hδ₀ K
    let M_coords : ℝ := (Fintype.card Coord_type : ℝ)
    have hM_pos : 0 < M_coords := Nat.cast_pos.mpr (@Fintype.card_pos _ _ hCoord_ne)
    have hM_one : 1 ≤ M_coords := Nat.one_le_cast.mpr (@Fintype.card_pos _ _ hCoord_ne)
    let C_prod0 : ℝ := ∏ p : P_type, max (1 : ℝ) (B0 p)
    have hC_prod0_pos : 0 < C_prod0 :=
      Finset.prod_pos fun p _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let C_maxK : ℝ := ∑ p : P_type, BK p
    have hC_maxK_pos : 0 < C_maxK :=
      Finset.sum_pos (fun p _ => hBK_pos p) (@Finset.univ_nonempty _ _ hP_ne)
    let C_K : ℝ := C_prod0 * C_maxK * M_coords ^ K
    refine ⟨C_K, by positivity, fun {s} hs ξ => ?_⟩
    let f_coord : Coord_type → ℝ := fun c =>
      ‖algebraMap (rayOrbitField V c.1.out) (Place.inf c.2.1).Completion
        (vectorGroupOrbitEquiv V ξ c.1 c.2.2)‖
    obtain ⟨c₀, _, hc₀_sup⟩ :=
      Finset.exists_mem_eq_sup' (@Finset.univ_nonempty _ _ hCoord_ne) f_coord
    have hsum_coord : archVectorNorm V ξ = ∑ c : Coord_type, f_coord c := by
      unfold archVectorNorm
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Fintype.sum_prod_type]
    have harch_le_M : archVectorNorm V ξ ≤ M_coords * f_coord c₀ := by
      rw [hsum_coord]
      calc
        ∑ c : Coord_type, f_coord c
            ≤ ∑ _c : Coord_type, f_coord c₀ := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [← hc₀_sup]
              exact Finset.le_sup' f_coord (Finset.mem_univ c)
        _ = M_coords * f_coord c₀ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    let p₀ : P_type := ⟨c₀.1, c₀.2.1⟩
    have hnorm_prod :
        ‖archFourierFactor V lam s ξ‖ =
          ∏ p : P_type,
            ‖fieldLocalArchFourier p.2 (lam p.1.out) s (vectorGroupOrbitEquiv V ξ p.1)‖ := by
      unfold archFourierFactor
      rw [norm_prod, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun θ _ => ?_
      rw [norm_prod]
      rfl
    rw [hnorm_prod, ← Finset.mul_prod_erase univ _ (Finset.mem_univ p₀)]
    have hp₀_bound :
        ‖fieldLocalArchFourier p₀.2 (lam p₀.1.out) s (vectorGroupOrbitEquiv V ξ p₀.1)‖ ≤
          C_maxK * M_coords ^ K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K := by
      have h1 := (hBK p₀ (hs p₀.1) (vectorGroupOrbitEquiv V ξ p₀.1)).2 c₀.2.2
      have hBK_le : BK p₀ ≤ C_maxK :=
        Finset.single_le_sum (fun p _ => (hBK_pos p).le) (Finset.mem_univ p₀)
      have hfc₀_nn : 0 ≤ f_coord c₀ := norm_nonneg _
      have hdenom : 1 + archVectorNorm V ξ ≤ M_coords * (1 + f_coord c₀) := by
        calc
          1 + archVectorNorm V ξ ≤ M_coords + M_coords * f_coord c₀ :=
            add_le_add hM_one harch_le_M
          _ = M_coords * (1 + f_coord c₀) := by ring
      have hdiv :
          1 / (1 + f_coord c₀) ^ K ≤ M_coords ^ K / (1 + archVectorNorm V ξ) ^ K := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) K)
          (pow_pos (by linarith [archVectorNorm_nonneg V ξ]) K), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by linarith [archVectorNorm_nonneg V ξ]) hdenom K
      have h1' :
          ‖fieldLocalArchFourier p₀.2 (lam p₀.1.out) s (vectorGroupOrbitEquiv V ξ p₀.1)‖ ≤
            (BK p₀ * (1 + ‖s‖) ^ K) * (1 / (1 + f_coord c₀) ^ K) := by
        change _ ≤ BK p₀ * (1 + ‖s‖) ^ K / (1 + f_coord c₀) ^ K at h1
        rwa [div_eq_mul_one_div] at h1
      calc
        ‖fieldLocalArchFourier p₀.2 (lam p₀.1.out) s (vectorGroupOrbitEquiv V ξ p₀.1)‖
            ≤ (BK p₀ * (1 + ‖s‖) ^ K) * (1 / (1 + f_coord c₀) ^ K) := h1'
        _ ≤ (C_maxK * (1 + ‖s‖) ^ K) * (M_coords ^ K / (1 + archVectorNorm V ξ) ^ K) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hBK_le (by positivity)) hdiv
                (by positivity) (by positivity)
        _ = C_maxK * M_coords ^ K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K := by ring
    have hrest_bound :
        (∏ p ∈ univ.erase p₀,
          ‖fieldLocalArchFourier p.2 (lam p.1.out) s (vectorGroupOrbitEquiv V ξ p.1)‖) ≤
          C_prod0 := by
      calc
        (∏ p ∈ univ.erase p₀,
            ‖fieldLocalArchFourier p.2 (lam p.1.out) s (vectorGroupOrbitEquiv V ξ p.1)‖)
            ≤ ∏ p ∈ univ.erase p₀, max (1 : ℝ) (B0 p) := by
              refine finset_prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun p _ => ?_
              have h0 := (hB0 p (hs p.1) (vectorGroupOrbitEquiv V ξ p.1)).1
              simp only [pow_zero, mul_one] at h0
              exact h0.trans (le_max_right 1 (B0 p))
        _ ≤ (max (1 : ℝ) (B0 p₀)) * ∏ p ∈ univ.erase p₀, max (1 : ℝ) (B0 p) :=
              le_mul_of_one_le_left
                (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _))
                (le_max_left 1 (B0 p₀))
        _ = C_prod0 := Finset.mul_prod_erase univ (fun p => max (1 : ℝ) (B0 p)) (Finset.mem_univ p₀)
    have hnum_nn : 0 ≤ C_maxK * M_coords ^ K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K := by
      have : 0 < 1 + archVectorNorm V ξ := by linarith [archVectorNorm_nonneg V ξ]
      positivity
    calc
      ‖fieldLocalArchFourier p₀.2 (lam p₀.1.out) s (vectorGroupOrbitEquiv V ξ p₀.1)‖ *
          (∏ p ∈ univ.erase p₀,
            ‖fieldLocalArchFourier p.2 (lam p.1.out) s (vectorGroupOrbitEquiv V ξ p.1)‖)
          ≤ (C_maxK * M_coords ^ K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K) * C_prod0 :=
            mul_le_mul hp₀_bound hrest_bound
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hnum_nn
      _ = C_K * (1 + ‖s‖) ^ K / (1 + archVectorNorm V ξ) ^ K := by
            dsimp [C_K]; ring
  · have hE : IsEmpty R := not_nonempty_iff.mp hR
    have : IsEmpty (BoundaryRayOrbit V) := by
      let _ : MulAction Gal(E/F) R := vectorRayMulAction V
      exact ⟨fun q => @IsEmpty.false R hE q.out⟩
    refine ⟨1, zero_lt_one, fun {s} _ ξ => ?_⟩
    have h1 : archFourierFactor V lam s ξ = 1 := by
      unfold archFourierFactor; simp
    have h0 : archVectorNorm V ξ = 0 := by
      unfold archVectorNorm; simp
    rw [h1, h0, norm_one, add_zero, one_pow, div_one, one_mul]
    exact one_le_pow₀ (by linarith [norm_nonneg s])

/-- One-dimensional series `∑_{n ∈ ℤ} 1 / (1 + |n|)²` is summable. -/
private lemma summable_int_inv_one_add_abs_sq :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + |(n : ℝ)|) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + |(n : ℝ)|) ^ 2) := by
    have hp : Summable (fun n : ℕ => (((n : ℝ) ^ 2)⁻¹)) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hp1 : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
      (summable_nat_add_iff 1).mpr hp
    refine hp1.congr fun n => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg n), Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ),
      one_div]
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun n => ?_
  rw [Int.cast_neg, Int.cast_natCast, abs_neg]

/-- Product series `∑_{c : Fin n → ℤ} ∏_{i ∈ Fin n} 1 / (1 + |c_i|)²` is summable for all `n : ℕ`. -/
private lemma summable_fin_int_prod_inv_sq (n : ℕ) :
    Summable (fun c : Fin n → ℤ => ∏ i : Fin n, ((1 : ℝ) / (1 + |(c i : ℝ)|) ^ 2)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let E_fin : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℤ) 0).symm
    rw [← E_fin.symm.summable_iff]
    let f₁ : ℤ → ℝ := fun z => (1 : ℝ) / (1 + |(z : ℝ)|) ^ 2
    let f₂ : (Fin n → ℤ) → ℝ := fun c => ∏ j : Fin n, ((1 : ℝ) / (1 + |(c j : ℝ)|) ^ 2)
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) => f₁ p.1 * f₂ p.2) :=
      Summable.mul_of_nonneg summable_int_inv_one_add_abs_sq ih
        (fun _ => by dsimp [f₁]; positivity)
        (fun _ => by dsimp [f₂]; exact Finset.prod_nonneg fun _ _ => by positivity)
    refine hprod.congr fun ⟨z, c⟩ => ?_
    dsimp only [Function.comp_apply, f₁, f₂]
    symm
    have h0 : E_fin.symm (z, c) 0 = z :=
      Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℤ) 0 z c
    have hs : ∀ j : Fin n, E_fin.symm (z, c) ((0 : Fin (n + 1)).succAbove j) = c j :=
      fun j => Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℤ) 0 z c j
    rw [Fin.prod_univ_succAbove _ 0, h0]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    rw [hs j]

/-- Product series `∑_{c : Ι → ℤ} ∏_{i ∈ Ι} 1 / (1 + |c_i|)²` is summable for any finite `Ι`. -/
private lemma summable_pi_int_prod_inv_sq (Ι : Type*) [Fintype Ι] :
    Summable (fun c : Ι → ℤ => ∏ i : Ι, ((1 : ℝ) / (1 + |(c i : ℝ)|) ^ 2)) := by
  let e : Fin (Fintype.card Ι) ≃ Ι := (Fintype.equivFin Ι).symm
  let E_pi : (Fin (Fintype.card Ι) → ℤ) ≃ (Ι → ℤ) := Equiv.piCongrLeft (fun _ => ℤ) e
  rw [← E_pi.summable_iff]
  refine (summable_fin_int_prod_inv_sq (Fintype.card Ι)).congr fun c => ?_
  dsimp only [Function.comp_apply]
  symm
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp [E_pi]
  rw [Equiv.piCongrLeft_apply_apply]

/-- Linear bound on `ℤ`-basis coordinates of an algebraic integer `z ∈ 𝓞 L` in terms of its
archimedean completion norms, isolated on a general number field `L`. -/
private lemma ringOfIntegers_repr_le_mixed (L : Type*) [Field L] [NumberField L]
    (z : 𝓞 L) (b : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :
    |((NumberField.RingOfIntegers.basis L).repr z b : ℝ)| ≤
      ‖(NumberField.mixedEmbedding.latticeBasis L).equivFunL.toContinuousLinearMap‖ *
        ‖NumberField.mixedEmbedding L (z : L)‖ := by
  let b_L := NumberField.mixedEmbedding.latticeBasis L
  have hmixed_eq :
      NumberField.mixedEmbedding L (z : L) =
        ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 L),
          ((NumberField.RingOfIntegers.basis L).repr z i : ℝ) • b_L i := by
    have hz_sum := (NumberField.RingOfIntegers.basis L).sum_repr z
    have hz_L : (z : L) =
        ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 L),
          ((NumberField.RingOfIntegers.basis L).repr z i : ℤ) •
            (NumberField.integralBasis L i) := by
      conv_lhs => rw [← hz_sum]
      change (algebraMap (𝓞 L) L)
        (∑ i, (NumberField.RingOfIntegers.basis L).repr z i •
          NumberField.RingOfIntegers.basis L i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, NumberField.integralBasis_apply]
    rw [hz_L, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, NumberField.mixedEmbedding.latticeBasis_apply, ← Int.cast_smul_eq_zsmul ℝ]
  have hequiv_apply :
      b_L.equivFunL (NumberField.mixedEmbedding L (z : L)) b =
        ((NumberField.RingOfIntegers.basis L).repr z b : ℝ) := by
    change b_L.repr (NumberField.mixedEmbedding L (z : L)) b = _
    rw [hmixed_eq, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single b]
    · simp [Module.Basis.repr_self, smul_eq_mul]
    · intro i _ hne
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h => False.elim (hne h), smul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b))
  rw [← Real.norm_eq_abs, ← hequiv_apply]
  exact (norm_le_pi_norm _ b).trans (b_L.equivFunL.toContinuousLinearMap.le_opNorm _)

private lemma norm_mixedEmbedding_le_sup_inf (L : Type*) [Field L] [NumberField L]
    (x : L) {M : ℝ} (hM_nn : 0 ≤ M)
    (hle : ∀ w : NumberField.InfinitePlace L,
      ‖algebraMap L (Place.inf w).Completion x‖ ≤ M) :
    ‖NumberField.mixedEmbedding L x‖ ≤ M := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun w => ?_
    have hw_eq : ‖(NumberField.mixedEmbedding L x).1 w‖ =
        ‖algebraMap L (Place.inf w.1).Completion x‖ := by
      rw [← Place.Infinity.norm_equivReal w.2, Place.Infinity.equivReal_algebraMap]
      rfl
    rw [hw_eq]
    exact hle w.1
  · refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun w => ?_
    have hw_eq : ‖(NumberField.mixedEmbedding L x).2 w‖ =
        ‖algebraMap L (Place.inf w.1).Completion x‖ := by
      rw [← Place.Infinity.norm_equivComplex w.2, Place.Infinity.equivComplex_algebraMap]
      rfl
    rw [hw_eq]
    exact hle w.1

/-- **Dual-Lattice Power Summability (`exists_summable_dualVectorLattice_archVectorNorm_pow`)**:
There exists an exponent threshold `K₀ : ℕ` (namely `2 · ∑_θ [E_θ : ℚ] · dim_θ`) such that for
every `K ≥ K₀`, `∑_{ξ ∈ DualVectorLattice V} 1 / (1 + archVectorNorm V ξ.1)^K < ∞`. -/
theorem exists_summable_dualVectorLattice_archVectorNorm_pow
    {F E R : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      Summable (fun ξ : DualVectorLattice V => (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K) := by
  obtain ⟨D₀, hD₀_pos, hD₀_int⟩ := exists_dualVectorLattice_denom V
  let Ι := Σ θ : BoundaryRayOrbit V,
    Fin (V.dim θ.out) × Module.Free.ChooseBasisIndex ℤ (𝓞 (rayOrbitField V θ.out))
  let K₀ : ℕ := 2 * Fintype.card Ι
  refine ⟨K₀, fun K hK => ?_⟩
  let z_int : DualVectorLattice V → ∀ θ : BoundaryRayOrbit V,
      Fin (V.dim θ.out) → 𝓞 (rayOrbitField V θ.out) :=
    fun ξ θ j =>
      ⟨(D₀ : rayOrbitField V θ.out) * vectorGroupOrbitEquiv V ξ.1 θ j,
        hD₀_int ξ.1 ξ.2 θ j⟩
  let ι_Z : DualVectorLattice V → (Ι → ℤ) := fun ξ idx =>
    (NumberField.RingOfIntegers.basis (rayOrbitField V idx.1.out)).repr
      (z_int ξ idx.1 idx.2.1) idx.2.2
  have hι_inj : Function.Injective ι_Z := by
    intro ξ₁ ξ₂ h
    apply Subtype.ext
    apply (vectorGroupOrbitEquiv V).injective
    funext θ j
    have hrepr :
        (NumberField.RingOfIntegers.basis (rayOrbitField V θ.out)).repr (z_int ξ₁ θ j) =
          (NumberField.RingOfIntegers.basis (rayOrbitField V θ.out)).repr (z_int ξ₂ θ j) := by
      ext b
      exact congrFun h ⟨θ, ⟨j, b⟩⟩
    have hz : z_int ξ₁ θ j = z_int ξ₂ θ j :=
      (NumberField.RingOfIntegers.basis (rayOrbitField V θ.out)).repr.injective hrepr
    have hval : (z_int ξ₁ θ j : rayOrbitField V θ.out) = (z_int ξ₂ θ j : rayOrbitField V θ.out) :=
      congrArg Subtype.val hz
    dsimp [z_int] at hval
    have hD₀_ne : (D₀ : rayOrbitField V θ.out) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
    exact mul_left_cancel₀ hD₀_ne hval
  let opNorm_θ : BoundaryRayOrbit V → ℝ := fun θ =>
    ‖(NumberField.mixedEmbedding.latticeBasis
      (rayOrbitField V θ.out)).equivFunL.toContinuousLinearMap‖
  let C_basis : ℝ := 1 + (D₀ : ℝ) * ∑ θ : BoundaryRayOrbit V, opNorm_θ θ
  have hC_basis_one : 1 ≤ C_basis := by
    dsimp [C_basis]
    have : 0 ≤ (D₀ : ℝ) * ∑ θ : BoundaryRayOrbit V, opNorm_θ θ :=
      mul_nonneg (Nat.cast_nonneg D₀) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have hcoord_le : ∀ (ξ : DualVectorLattice V) (idx : Ι),
      |(ι_Z ξ idx : ℝ)| ≤ C_basis * archVectorNorm V ξ.1 := by
    rintro ξ ⟨θ, ⟨j, b⟩⟩
    have h1 := ringOfIntegers_repr_le_mixed (rayOrbitField V θ.out) (z_int ξ θ j) b
    have h2 :
        ‖NumberField.mixedEmbedding (rayOrbitField V θ.out)
          ((z_int ξ θ j : 𝓞 (rayOrbitField V θ.out)) : rayOrbitField V θ.out)‖ ≤
          (D₀ : ℝ) * archVectorNorm V ξ.1 := by
      refine norm_mixedEmbedding_le_sup_inf (rayOrbitField V θ.out) _
        (mul_nonneg (Nat.cast_nonneg D₀) (archVectorNorm_nonneg V ξ.1)) fun w => ?_
      change ‖algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
        ((D₀ : rayOrbitField V θ.out) * vectorGroupOrbitEquiv V ξ.1 θ j)‖ ≤ _
      rw [map_mul, norm_mul]
      have hD₀_norm :
          ‖algebraMap (rayOrbitField V θ.out) (Place.inf w).Completion
            (D₀ : rayOrbitField V θ.out)‖ = (D₀ : ℝ) := by
        rw [← Place.Infinity.norm_embedding, Place.Infinity.embedding_algebraMap,
          map_natCast, Complex.norm_natCast]
      rw [hD₀_norm]
      exact mul_le_mul_of_nonneg_left
        (norm_coord_le_archVectorNorm V ξ.1 θ w j) (Nat.cast_nonneg D₀)
    have hθ_le : opNorm_θ θ ≤ ∑ θ' : BoundaryRayOrbit V, opNorm_θ θ' :=
      Finset.single_le_sum (f := opNorm_θ)
        (fun θ' _ => by dsimp [opNorm_θ]; exact norm_nonneg _)
        (Finset.mem_univ θ)
    calc
      |(ι_Z ξ ⟨θ, ⟨j, b⟩⟩ : ℝ)|
          ≤ opNorm_θ θ * ((D₀ : ℝ) * archVectorNorm V ξ.1) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ (∑ θ' : BoundaryRayOrbit V, opNorm_θ θ') * ((D₀ : ℝ) * archVectorNorm V ξ.1) :=
            mul_le_mul_of_nonneg_right hθ_le
              (mul_nonneg (Nat.cast_nonneg D₀) (archVectorNorm_nonneg V ξ.1))
      _ ≤ C_basis * archVectorNorm V ξ.1 := by
            dsimp [C_basis]
            nlinarith [archVectorNorm_nonneg V ξ.1]
  have hmaj_sum :
      Summable (fun ξ : DualVectorLattice V =>
        C_basis ^ K₀ * ∏ idx : Ι, ((1 : ℝ) / (1 + |(ι_Z ξ idx : ℝ)|) ^ 2)) :=
    ((summable_pi_int_prod_inv_sq Ι).comp_injective hι_inj).mul_left (C_basis ^ K₀)
  refine Summable.of_nonneg_of_le (fun ξ => ?_) (fun ξ => ?_) hmaj_sum
  · have : 0 < 1 + archVectorNorm V ξ.1 := by linarith [archVectorNorm_nonneg V ξ.1]
    positivity
  · have h1_le_arch : 1 ≤ 1 + archVectorNorm V ξ.1 :=
      le_add_of_nonneg_right (archVectorNorm_nonneg V ξ.1)
    have hK_le :
        (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K ≤
          (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀ :=
      one_div_le_one_div_of_le (pow_pos (by linarith) K₀)
        (pow_le_pow_right₀ h1_le_arch hK)
    have hprod_le :
        (∏ idx : Ι, (1 + |(ι_Z ξ idx : ℝ)|) ^ 2) ≤
          (C_basis * (1 + archVectorNorm V ξ.1)) ^ K₀ := by
      calc
        (∏ idx : Ι, (1 + |(ι_Z ξ idx : ℝ)|) ^ 2)
            ≤ ∏ _idx : Ι, (C_basis * (1 + archVectorNorm V ξ.1)) ^ 2 := by
              refine finset_prod_le_prod_real _ (fun _ _ => by positivity) fun idx _ => ?_
              refine pow_le_pow_left₀ (by positivity) ?_ 2
              have h1 := hcoord_le ξ idx
              nlinarith
        _ = (C_basis * (1 + archVectorNorm V ξ.1)) ^ K₀ := by
              rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have hinv_prod :
        (1 : ℝ) / (1 + archVectorNorm V ξ.1) ^ K₀ ≤
          C_basis ^ K₀ * ∏ idx : Ι, ((1 : ℝ) / (1 + |(ι_Z ξ idx : ℝ)|) ^ 2) := by
      have hprod_eq :
          (∏ idx : Ι, ((1 : ℝ) / (1 + |(ι_Z ξ idx : ℝ)|) ^ 2)) =
            1 / ∏ idx : Ι, (1 + |(ι_Z ξ idx : ℝ)|) ^ 2 := by
        simp_rw [one_div, Finset.prod_inv_distrib]
      rw [hprod_eq, mul_one_div,
        div_le_div_iff₀ (pow_pos (by linarith) K₀)
          (Finset.prod_pos fun _ _ => by positivity),
        one_mul, ← mul_pow]
      exact hprod_le
    exact hK_le.trans hinv_prod

end TruthMines.Results.VectorGroupMPoints
