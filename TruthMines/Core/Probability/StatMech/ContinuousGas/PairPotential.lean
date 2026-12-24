module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.Probability.StatMech.ContinuousGas.KirkwoodSalsburg
public import TruthMines.Core.Probability.StatMech.ContinuousGas.Pressure

/-!
# Classical gases with a stable and regular pair potential

Let `Φ` be an even measurable function on a finite-dimensional normed space `E`, with values in
`(-∞, ∞]`, and let `β > 0`. The energy of particles at `v 0, …, v (n - 1)` is the sum of
`Φ (v i - v j)` over the pairs `i < j`. The potential is *stable* if the energy of `n` particles is
always at least `-n B` for a constant `B`. It is *regular* if the integral `C(β)` of
`|exp (-β Φ) - 1|` is finite. The grand canonical partition function `grandPartition μ β Λ z` in the
volume `Λ` and the correlation functions `correlation μ β Λ z v` are defined by the usual series.

The **theorem of Penrose and Ruelle** describes the gas for complex activities `z` with
`|z| ≤ exp (-2 β B - 1) / C(β)`.

* `grandPartition_ne_zero`, `exp_mayerSeries`: in a finite volume the partition function has no
  zeros, and it is the exponential of the Mayer series.
* `tendstoUniformlyOn_mayerSeries_div`, `tendsto_log_norm_grandPartition_div`: the pressure is the
  limit of the logarithm of the partition function divided by the volume, along van Hove families.
* `differentiableOn_pressure`, `hasDerivAt_pressure`: the pressure is analytic, and `z p'(z)` is the
  density.
* `abs_mayerCoeff_le`: Penrose's bound for the coefficients of the pressure.
* `tendstoUniformlyOn_correlation`, `norm_infiniteCorrelation_le`,
  `differentiableOn_infiniteCorrelation`: the correlation functions converge in the thermodynamic
  limit. The limits are bounded by powers of a constant and analytic in `z`.
* `hasSum_infiniteCorrelation_cons`: the Kirkwood–Salsburg equations in infinite volume.
* `tendsto_infiniteCorrelation_append`: if `Φ` tends to zero at infinity, the correlation functions
  factorize when two groups of particles are moved apart.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset Filter Metric MeasureTheory Topology
open scoped Nat

/-- An even measurable function with values in `(-∞, ∞]`. -/
structure PairPotential (E : Type*) [AddGroup E] [MeasurableSpace E] where
  /-- The potential energy of two particles with the difference `x` of their positions. -/
  toFun : E → EReal
  measurable' : Measurable toFun
  neg' : ∀ x, toFun (-x) = toFun x
  ne_bot' : ∀ x, toFun x ≠ ⊥

/-- The Boltzmann factor `exp (-β t)` of the energy `t`, which is `0` for `t = ∞`. -/
noncomputable def boltzmann (β : ℝ) (t : EReal) : ℝ := (EReal.exp (-(β * t))).toReal

theorem boltzmann_coe (β t : ℝ) : boltzmann β t = Real.exp (-(β * t)) := by
  rw [boltzmann, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem boltzmann_zero (β : ℝ) : boltzmann β 0 = 1 := by
  simpa using boltzmann_coe β 0

theorem boltzmann_top {β : ℝ} (hβ : 0 < β) : boltzmann β ⊤ = 0 := by
  rw [boltzmann, EReal.coe_mul_top_of_pos hβ, EReal.neg_top, EReal.exp_bot, ENNReal.toReal_zero]

theorem boltzmann_nonneg (β : ℝ) (t : EReal) : 0 ≤ boltzmann β t := ENNReal.toReal_nonneg

theorem boltzmann_add {β : ℝ} (hβ : 0 < β) {s t : EReal} (hs : s ≠ ⊥) (ht : t ≠ ⊥) :
    boltzmann β (s + t) = boltzmann β s * boltzmann β t := by
  induction s with
  | bot => exact absurd rfl hs
  | top => rw [EReal.top_add_of_ne_bot ht, boltzmann_top hβ, zero_mul]
  | coe s =>
    induction t with
    | bot => exact absurd rfl ht
    | top => rw [EReal.add_top_of_ne_bot hs, boltzmann_top hβ, mul_zero]
    | coe t =>
      rw [← EReal.coe_add, boltzmann_coe, boltzmann_coe, boltzmann_coe, ← Real.exp_add]
      congr 1
      ring

theorem boltzmann_sum {β : ℝ} (hβ : 0 < β) {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ ∧ boltzmann β (∑ i ∈ s, f i) = ∏ i ∈ s, boltzmann β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boltzmann_zero]
  | insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj ↦ hf j (mem_insert_of_mem hj)
    have h₃ := hf i (mem_insert_self i s)
    rw [sum_insert hi, prod_insert hi, boltzmann_add hβ h₃ h₁, h₂]
    exact ⟨EReal.add_ne_bot_iff.2 ⟨h₃, h₁⟩, rfl⟩

theorem boltzmann_le {β c : ℝ} (hβ : 0 < β) {t : EReal} (h : (c : EReal) ≤ t) :
    boltzmann β t ≤ Real.exp (-(β * c)) := by
  induction t with
  | bot => simp at h
  | top => rw [boltzmann_top hβ]; positivity
  | coe t =>
    rw [boltzmann_coe, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 h) hβ.le
    linarith

theorem measurable_boltzmann (β : ℝ) : Measurable (boltzmann β) :=
  (EReal.exp_monotone.measurable.comp (measurable_const.mul measurable_id).neg).ennreal_toReal

theorem tendsto_boltzmann_one (β : ℝ) {ι : Type*} {l : Filter ι} {f : ι → EReal}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun i ↦ boltzmann β (f i)) l (𝓝 1) := by
  have h₁ : Tendsto (fun i ↦ (f i).toReal) l (𝓝 0) :=
    (EReal.tendsto_toReal EReal.zero_ne_top EReal.zero_ne_bot).comp hf
  have h₂ : Tendsto (fun i ↦ Real.exp (-(β * (f i).toReal))) l (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp ((h₁.const_mul β).neg)
  refine h₂.congr' ?_
  filter_upwards [hf.eventually_ne EReal.zero_ne_top, hf.eventually_ne EReal.zero_ne_bot]
    with i h h'
  rw [← boltzmann_coe, EReal.coe_toReal h h']

namespace PairPotential

section Defs

variable {E : Type*} [AddGroup E] [MeasurableSpace E]

instance : CoeFun (PairPotential E) fun _ ↦ E → EReal := ⟨toFun⟩

variable (Φ : PairPotential E)

/-- The energy `∑ i < j, Φ (v i - v j)` of particles at `v 0, …, v (n - 1)`. -/
noncomputable def energy {n : ℕ} (v : Fin n → E) : EReal :=
  ∑ i, ∑ j ∈ Ioi i, Φ (v i - v j)

/-- **Stability**: the energy of `n` particles is at least `-n B`. -/
def IsStable (B : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → E), ((-(n * B) : ℝ) : EReal) ≤ Φ.energy v

/-- **Regularity**: the Mayer function `exp (-β Φ) - 1` is integrable. -/
def IsRegular (μ : Measure E) (β : ℝ) : Prop :=
  Integrable (fun x ↦ boltzmann β (Φ x) - 1) μ

/-- The integral `C(β)` of `|exp (-β Φ) - 1|`. -/
noncomputable def mayerIntegral (μ : Measure E) (β : ℝ) : ℝ :=
  ∫ x, |boltzmann β (Φ x) - 1| ∂μ

/-- The grand canonical partition function in the volume `Λ`, at the inverse temperature `β` and the
activity `z`: the sum of `z ^ n / n!` times the integral of `exp (-β U)` over `Λ ^ n`. -/
noncomputable def grandPartition (μ : Measure E) (β : ℝ) (Λ : Set E) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / n ! *
    ((∫ v in Set.univ.pi fun _ : Fin n ↦ Λ, boltzmann β (Φ.energy v) ∂Measure.pi fun _ ↦ μ : ℝ) : ℂ)

/-- The correlation function of the gas in the volume `Λ`, for particles at `v 0, …, v (n - 1)`
in `Λ`. -/
noncomputable def correlation (μ : Measure E) (β : ℝ) (Λ : Set E) (z : ℂ) {n : ℕ} (v : Fin n → E) :
    ℂ :=
  z ^ n * (∑' m : ℕ, z ^ m / m ! * ((∫ w in Set.univ.pi fun _ : Fin m ↦ Λ,
    boltzmann β (Φ.energy (Fin.append v w)) ∂Measure.pi fun _ ↦ μ : ℝ) : ℂ)) /
      Φ.grandPartition μ β Λ z

/-- The Boltzmann factor of two particles. -/
noncomputable def factor (β : ℝ) (x y : E) : ℝ := boltzmann β (Φ (x - y))

/-- The correlation functions in infinite volume. -/
noncomputable def infiniteCorrelation (μ : Measure E) (β : ℝ) (z : ℂ) {n : ℕ} (v : Fin n → E) : ℂ :=
  z ^ n * reducedCorrelation (Φ.factor β) μ z (List.ofFn v)

variable {Φ} {β B : ℝ}

theorem boltzmann_energy (hβ : 0 < β) {n : ℕ} (v : Fin n → E) :
    boltzmann β (Φ.energy v) = pairWeight (Φ.factor β) (List.ofFn v) := by
  rw [pairWeight_ofFn, energy, (boltzmann_sum hβ _ fun i _ ↦
    (boltzmann_sum hβ (Ioi i) fun j _ ↦ Φ.ne_bot' _).1).2]
  exact prod_congr rfl fun i _ ↦ (boltzmann_sum hβ (Ioi i) fun j _ ↦ Φ.ne_bot' _).2

theorem grandPartition_eq (hβ : 0 < β) (μ : Measure E) [SigmaFinite μ] (Λ : Set E) (z : ℂ) :
    Φ.grandPartition μ β Λ z = fixedPartition (Φ.factor β) (μ.restrict Λ) z [] := by
  refine tsum_congr fun k ↦ ?_
  simp only [volumeCoeff, List.nil_append, ← boltzmann_energy hβ, Measure.restrict_pi_pi]
  push_cast
  ring

theorem correlation_eq (hβ : 0 < β) (μ : Measure E) [SigmaFinite μ] (Λ : Set E) (z : ℂ) {n : ℕ}
    (v : Fin n → E) : Φ.correlation μ β Λ z v =
      z ^ n * (fixedPartition (Φ.factor β) (μ.restrict Λ) z (List.ofFn v) /
        fixedPartition (Φ.factor β) (μ.restrict Λ) z []) := by
  rw [correlation, grandPartition_eq hβ, mul_div_assoc]
  congr 2
  refine tsum_congr fun k ↦ ?_
  simp only [volumeCoeff, ← List.ofFn_fin_append, ← boltzmann_energy hβ, Measure.restrict_pi_pi]
  push_cast
  ring

/-- For real activities `z ≥ 0` the partition function is a nonnegative real number. -/
theorem grandPartition_ofReal (Φ : PairPotential E) (μ : Measure E) (β : ℝ) (Λ : Set E) {z : ℝ}
    (hz : 0 ≤ z) : Φ.grandPartition μ β Λ z = (‖Φ.grandPartition μ β Λ z‖ : ℂ) := by
  have h₁ : Φ.grandPartition μ β Λ z = ((∑' n : ℕ, z ^ n / n ! *
      ∫ v in Set.univ.pi fun _ : Fin n ↦ Λ, boltzmann β (Φ.energy v) ∂Measure.pi fun _ ↦ μ : ℝ) :
        ℂ) := by
    rw [grandPartition, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; ring
  rw [h₁, Complex.norm_real, Real.norm_of_nonneg]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ boltzmann_nonneg _ _)

end Defs

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The coefficients of the pressure as a power series in the activity. -/
noncomputable def mayerCoeff (Φ : PairPotential E) (μ : Measure E) (β : ℝ) (k : ℕ) : ℝ :=
  pressureCoeff (Φ.factor β) μ k

/-- **The pressure** of the gas, multiplied by `β`, as a function of the activity. -/
noncomputable def pressure (Φ : PairPotential E) (μ : Measure E) (β : ℝ) (z : ℂ) : ℂ :=
  ∑' k, (Φ.mayerCoeff μ β k : ℂ) * z ^ k

variable {Φ : PairPotential E} {μ : Measure E} {β : ℝ}

theorem mayerCoeff_zero : Φ.mayerCoeff μ β 0 = 0 := rfl

theorem mayerCoeff_one : Φ.mayerCoeff μ β 1 = 1 := by
  simp [mayerCoeff, pressureCoeff, clusterCoeff_cons, clusterCoeff_nil, measureReal_def]

/-- The second Mayer coefficient is half the integral of `exp (-β Φ) - 1`. -/
theorem mayerCoeff_two [SigmaFinite μ] :
    Φ.mayerCoeff μ β 2 = (∫ x, (boltzmann β (Φ x) - 1) ∂μ) / 2 := by
  have h₁ (x : E) : clusterCoeff (Φ.factor β) μ 0 [x] = 1 := by
    simp [clusterCoeff_cons, clusterCoeff_nil, measureReal_def]
  have h₂ := integral_fintype_prod_eq_pow (ι := Fin 1) (fun y ↦ Φ.factor β 0 y - 1) (μ := μ)
  rw [Fintype.card_fin, pow_one] at h₂
  rw [mayerCoeff, pressureCoeff, clusterCoeff_cons, Fin.sum_univ_two]
  simp only [List.map_nil, List.prod_nil, one_mul, Fin.val_zero, Fin.val_one, List.nil_append,
    List.ofFn_zero, clusterCoeff_nil, Nat.sub_self]
  have h₃ (u : Fin 1 → E) : List.ofFn u = [u 0] := by simp
  simp only [factor, zero_sub, Φ.neg'] at h₂
  simp only [h₃, h₁, mul_one, factor, zero_sub, Φ.neg']
  norm_num
  simpa using h₂

end Coefficients

theorem factor_add_right {E : Type*} [AddCommGroup E] [MeasurableSpace E] {Φ : PairPotential E}
    {β : ℝ} (a x y : E) : Φ.factor β (x + a) (y + a) = Φ.factor β x y := by
  rw [factor, factor, add_sub_add_right_eq_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Φ : PairPotential E} {μ : Measure E} [μ.IsAddHaarMeasure]
  {β B r : ℝ} {z : ℂ}

theorem isStableFactor (hΦ : Φ.IsStable B) (hβ : 0 < β) :
    IsStableFactor (Φ.factor β) (Real.exp (β * B)) where
  nonneg x y := boltzmann_nonneg _ _
  symm x y := by rw [factor, factor, ← neg_sub, Φ.neg']
  measurable := (measurable_boltzmann β).comp
    (Φ.measurable'.comp (measurable_fst.sub measurable_snd))
  weight_le L := by
    obtain ⟨n, v, rfl⟩ : ∃ n, ∃ v : Fin n → E, L = List.ofFn v := ⟨_, L.get, (List.ofFn_get L).symm⟩
    rw [← boltzmann_energy hβ, List.length_ofFn, ← Real.exp_nat_mul]
    refine (boltzmann_le hβ (hΦ n v)).trans_eq ?_
    congr 1
    ring

theorem isRegularFactor (hμ : Φ.IsRegular μ β) :
    IsRegularFactor (Φ.factor β) μ (Φ.mayerIntegral μ β) := fun x ↦
  ⟨Integrable.comp_sub_left hμ x,
    (integral_sub_left_eq_self (fun y ↦ |boltzmann β (Φ y) - 1|) μ x).le⟩

theorem radius_iff {C s : ℝ} :
    Real.exp 1 * (C * Real.exp (β * B) ^ 2 * s) = Real.exp (2 * β * B + 1) * C * s := by
  rw [← Real.exp_nat_mul, Real.exp_add]
  push_cast
  ring_nf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The results of this file hold in a disc of positive radius. -/
theorem exists_radius (Φ : PairPotential E) (μ : Measure E) (β B : ℝ) :
    ∃ r > 0, Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1 := by
  have hC : 0 ≤ Φ.mayerIntegral μ β := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨(Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β + 1)⁻¹, by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

/-- **The grand canonical partition function has no zeros** in the disc
`|z| ≤ exp (-2 β B - 1) / C(β)`, in any volume. -/
theorem grandPartition_ne_zero (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β) {Λ : Set E}
    (hΛ : μ Λ ≠ ⊤) (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) :
    Φ.grandPartition μ β Λ z ≠ 0 := by
  have : IsFiniteMeasure (μ.restrict Λ) := isFiniteMeasure_restrict.2 hΛ
  rw [grandPartition_eq hβ]
  exact fixedPartition_nil_ne_zero (isStableFactor hΦ hβ) ((isRegularFactor hμ).restrict Λ)
    (radius_iff.trans_le hz)

theorem correlation_eq_mul (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β) {Λ : Set E}
    (hΛ : μ Λ ≠ ⊤) (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) {n : ℕ}
    (v : Fin n → E) : Φ.correlation μ β Λ z v =
      z ^ n * reducedCorrelation (Φ.factor β) (μ.restrict Λ) z (List.ofFn v) := by
  have : IsFiniteMeasure (μ.restrict Λ) := isFiniteMeasure_restrict.2 hΛ
  rw [correlation_eq hβ, fixedPartition_div (isStableFactor hΦ hβ)
    ((isRegularFactor hμ).restrict Λ) (radius_iff.trans_le hz)]

theorem norm_pow_mul_reducedCorrelation_le {ν : Measure E} [SigmaFinite ν] {C : ℝ}
    (hΦ : Φ.IsStable B) (hβ : 0 < β) (hν : IsRegularFactor (Φ.factor β) ν C)
    (hz : Real.exp (2 * β * B + 1) * C * ‖z‖ ≤ 1) {n : ℕ} (v : Fin n → E) :
    ‖z ^ n * reducedCorrelation (Φ.factor β) ν z (List.ofFn v)‖ ≤
      (Real.exp (2 * β * B + 1) * ‖z‖) ^ n := by
  have hs := isStableFactor hΦ hβ
  have h₁ := norm_reducedCorrelation_le hs hν (radius_iff.trans_le hz) (List.ofFn v)
  rw [List.length_ofFn] at h₁
  have h₂ : (Real.exp (β * B) ^ 2) ^ (n - 1) ≤ (Real.exp (β * B) ^ 2) ^ n :=
    pow_le_pow_right₀ (one_le_pow₀ hs.one_le) (Nat.sub_le n 1)
  have h₃ : Real.exp (2 * β * B + 1) = Real.exp (β * B) ^ 2 * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
  rw [norm_mul, norm_pow, h₃, mul_pow, mul_pow, mul_comm]
  gcongr
  exact h₁.trans (by gcongr)

/-- The correlation functions in any volume satisfy `|ρ (v)| ≤ (exp (2 β B + 1) |z|) ^ n`. -/
theorem norm_correlation_le (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β) {Λ : Set E}
    (hΛ : μ Λ ≠ ⊤) (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) {n : ℕ}
    (v : Fin n → E) :
    ‖Φ.correlation μ β Λ z v‖ ≤ (Real.exp (2 * β * B + 1) * ‖z‖) ^ n := by
  rw [correlation_eq_mul hΦ hμ hβ hΛ hz]
  exact norm_pow_mul_reducedCorrelation_le hΦ hβ ((isRegularFactor hμ).restrict Λ) hz v

theorem norm_infiniteCorrelation_le (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) {n : ℕ} (v : Fin n → E) :
    ‖Φ.infiniteCorrelation μ β z v‖ ≤ (Real.exp (2 * β * B + 1) * ‖z‖) ^ n :=
  norm_pow_mul_reducedCorrelation_le hΦ hβ (isRegularFactor hμ) hz v

/-- **Thermodynamic limit of the correlation functions** (Ruelle). -/
theorem tendstoUniformlyOn_correlation (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hr₀ : 0 ≤ r) (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {Λ : ι → Set E} (hΛm : ∀ᶠ i in l, MeasurableSet (Λ i))
    (hΛf : ∀ᶠ i in l, μ (Λ i) ≠ ⊤) (hΛ : ∀ x, ∀ᶠ i in l, x ∈ Λ i) {n : ℕ} (v : Fin n → E) :
    TendstoUniformlyOn (fun i z ↦ Φ.correlation μ β (Λ i) z v)
      (fun z ↦ Φ.infiniteCorrelation μ β z v) l (closedBall 0 r) := by
  have h₁ := tendstoUniformlyOn_reducedCorrelation (isStableFactor hΦ hβ) (isRegularFactor hμ) hr₀
    (radius_iff.trans_le hr) hΛm hΛ (List.ofFn v)
  rw [Metric.tendstoUniformlyOn_iff] at h₁ ⊢
  intro ε hε
  filter_upwards [hΛf, h₁ (ε / (r ^ n + 1)) (by positivity)] with i hi h z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  have hC : 0 ≤ Φ.mayerIntegral μ β := integral_nonneg fun _ ↦ abs_nonneg _
  rw [correlation_eq_mul hΦ hμ hβ hi (le_trans (by gcongr) hr), infiniteCorrelation, dist_eq_norm,
    ← mul_sub, norm_mul, norm_pow, ← dist_eq_norm]
  have h₂ := h z hz
  rw [lt_div_iff₀ (by positivity)] at h₂
  have h₃ : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) hz' n
  nlinarith [dist_nonneg (x := reducedCorrelation (Φ.factor β) μ z (List.ofFn v))
    (y := reducedCorrelation (Φ.factor β) (μ.restrict (Λ i)) z (List.ofFn v))]

/-- The infinite-volume correlation functions are analytic in the activity. -/
theorem differentiableOn_infiniteCorrelation (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β)
    (hβ : 0 < β) (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1) {n : ℕ}
    (v : Fin n → E) :
    DifferentiableOn ℂ (fun z ↦ Φ.infiniteCorrelation μ β z v) (ball 0 r) :=
  ((differentiable_pow n).differentiableOn).fun_mul (differentiableOn_reducedCorrelation
    (isStableFactor hΦ hβ) (isRegularFactor hμ) (radius_iff.trans_le hr) _)

/-- **The Kirkwood–Salsburg equations** for the correlation functions in infinite volume. -/
theorem hasSum_infiniteCorrelation_cons (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) (x : E) {n : ℕ}
    (v : Fin n → E) :
    HasSum (fun m : ℕ ↦ z * ((∏ i, boltzmann β (Φ (x - v i)) : ℝ) : ℂ) * ((m ! : ℂ)⁻¹ *
        ∫ u : Fin m → E, ((∏ i, (boltzmann β (Φ (x - u i)) - 1) : ℝ) : ℂ) *
          Φ.infiniteCorrelation μ β z (Fin.append v u) ∂Measure.pi fun _ ↦ μ))
      (Φ.infiniteCorrelation μ β z (Fin.cons x v : Fin (n + 1) → E)) := by
  have h₁ := (hasSum_reducedCorrelation_cons (isStableFactor hΦ hβ) (isRegularFactor hμ)
    (radius_iff.trans_le hz) x (List.ofFn v)).mul_left (z ^ (n + 1))
  convert h₁ using 1
  · ext m
    simp only [infiniteCorrelation, factor, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
      List.ofFn_fin_append]
    simp only [mul_left_comm _ (z ^ (n + m)), integral_const_mul]
    ring
  · rw [infiniteCorrelation, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- The infinite-volume correlation functions are invariant under translations. -/
theorem infiniteCorrelation_add_right (z : ℂ) {n : ℕ} (v : Fin n → E) (a : E) :
    Φ.infiniteCorrelation μ β z (fun i ↦ v i + a) = Φ.infiniteCorrelation μ β z v := by
  have h : (List.ofFn fun i ↦ v i + a) = (List.ofFn v).map (· + a) := by rw [List.map_ofFn]; rfl
  simp only [infiniteCorrelation, reducedCorrelation, h, clusterCoeff_map_add factor_add_right]

/-- **Decay of correlations.** If the potential tends to zero at infinity, the correlation functions
factorize when two groups of particles are moved apart. -/
theorem tendsto_infiniteCorrelation_append (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1)
    (h₀ : Tendsto Φ (Bornology.cobounded E) (𝓝 0)) {m n : ℕ} (v : Fin m → E) (w : Fin n → E) :
    Tendsto (fun a ↦ Φ.infiniteCorrelation μ β z (Fin.append v fun j ↦ w j + a))
      (Bornology.cobounded E)
      (𝓝 (Φ.infiniteCorrelation μ β z v * Φ.infiniteCorrelation μ β z w)) := by
  have : (Bornology.cobounded E).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  have hw (a : E) : (List.ofFn fun j ↦ w j + a) = (List.ofFn w).map (· + a) := by
    rw [List.map_ofFn]; rfl
  have h₁ := tendsto_reducedCorrelation_append (isStableFactor hΦ hβ) (isRegularFactor hμ)
    (radius_iff.trans_le hz) (l := Bornology.cobounded E) (L' := List.ofFn w)
    (M := fun a ↦ List.ofFn fun j ↦ w j + a) (fun a ↦ by simp) (fun x ↦ ?_)
    (fun a k ↦ by rw [hw, clusterCoeff_map_add factor_add_right]) (List.ofFn v)
  · convert h₁.const_mul (z ^ (m + n)) using 1
    · ext a
      rw [infiniteCorrelation, List.ofFn_fin_append]
    · rw [infiniteCorrelation, infiniteCorrelation, pow_add]
      ring_nf
  · simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    have h₂ : ∀ j, Tendsto (fun a ↦ Φ.factor β x (w j + a)) (Bornology.cobounded E) (𝓝 1) := by
      intro j
      refine tendsto_boltzmann_one β (h₀.comp ?_)
      have h₃ : (fun a ↦ x - (w j + a)) = fun a ↦ (x - w j) - a := by ext a; abel
      rw [h₃, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun a ↦ ?_)
        (tendsto_atTop_add_const_right _ (-‖x - w j‖) tendsto_norm_cobounded_atTop)
      have := norm_sub_norm_le a (x - w j)
      have h₄ := norm_sub_rev a (x - w j)
      linarith
    simpa using tendsto_finsetProd univ fun j _ ↦ h₂ j

/-! ## The pressure -/

/-- The logarithm of the partition function as a power series in the activity: the Mayer series in
the volume `Λ`. -/
noncomputable def mayerSeries (Φ : PairPotential E) (μ : Measure E) (β : ℝ) (Λ : Set E) (z : ℂ) :
    ℂ :=
  logPartition (Φ.factor β) (μ.restrict Λ) z

/-- **Mayer's expansion** in a finite volume. -/
theorem exp_mayerSeries (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β) {Λ : Set E}
    (hΛ : μ Λ ≠ ⊤) (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1) :
    Complex.exp (Φ.mayerSeries μ β Λ z) = Φ.grandPartition μ β Λ z := by
  have : IsFiniteMeasure (μ.restrict Λ) := isFiniteMeasure_restrict.2 hΛ
  rw [grandPartition_eq hβ]
  exact (fixedPartition_nil_eq_exp (isStableFactor hΦ hβ) ((isRegularFactor hμ).restrict Λ)
    (radius_iff.trans_le hz)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mayerSeries_zero (Φ : PairPotential E) (μ : Measure E) (β : ℝ) (Λ : Set E) :
    Φ.mayerSeries μ β Λ 0 = 0 := by
  rw [mayerSeries, logPartition, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp [logCoeff]

/-- In a finite volume the Mayer series is analytic. Together with `mayerSeries_zero` and
`exp_mayerSeries` this says that it is the branch of `log Ξ` which vanishes at `z = 0`. -/
theorem differentiableOn_mayerSeries (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    {Λ : Set E} (hΛ : μ Λ ≠ ⊤) (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1) :
    DifferentiableOn ℂ (Φ.mayerSeries μ β Λ) (ball 0 r) := fun z hz ↦ by
  have : IsFiniteMeasure (μ.restrict Λ) := isFiniteMeasure_restrict.2 hΛ
  have h₁ := hasDerivAt_tsum_pow (logCoeff_succ (Φ.factor β) (μ.restrict Λ))
    (summable_abs_integral_clusterCoeff (isStableFactor hΦ hβ) ((isRegularFactor hμ).restrict Λ)
      (pos_of_mem_ball hz).le (radius_iff.trans_le hr)) hz
  exact h₁.differentiableAt.differentiableWithinAt

/-- **Penrose's bound** for the Mayer coefficients. -/
theorem abs_mayerCoeff_le (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β) (k : ℕ) :
    |Φ.mayerCoeff μ β (k + 1)| ≤ ((k : ℝ) + 1) ^ (k - 1) / (k + 1)! *
      Φ.mayerIntegral μ β ^ k * Real.exp (2 * β * B * (k - 1 : ℕ)) := by
  refine (abs_pressureCoeff_le (isStableFactor hΦ hβ) (isRegularFactor hμ) k).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- **The theorem of Penrose and Ruelle.** Along every van Hove family of volumes, the logarithm of
the partition function divided by the volume converges to the pressure, uniformly for complex
activities `z` with `|z| ≤ r`. -/
theorem tendstoUniformlyOn_mayerSeries_div (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β)
    (hβ : 0 < β) (hr₀ : 0 ≤ r) (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1)
    {ι : Type*} {l : Filter ι} {Λ : ι → Set E} (hΛ : IsVanHove μ l Λ) :
    TendstoUniformlyOn (fun i z ↦ Φ.mayerSeries μ β (Λ i) z / μ.real (Λ i)) (Φ.pressure μ β) l
      (closedBall 0 r) :=
  tendstoUniformlyOn_logPartition_div (isStableFactor hΦ hβ) (isRegularFactor hμ)
    factor_add_right hr₀ (radius_iff.trans_le hr) hΛ

/-- **The pressure is the limit of `log Ξ / |Λ|`** along van Hove families. For complex `z` the
limit is the real part of the pressure. For `z ≥ 0` the partition function is positive, by
`grandPartition_ofReal`. -/
theorem tendsto_log_norm_grandPartition_div (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β)
    (hβ : 0 < β) (hz : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1)
    {ι : Type*} {l : Filter ι} {Λ : ι → Set E} (hΛ : IsVanHove μ l Λ) :
    Tendsto (fun i ↦ Real.log ‖Φ.grandPartition μ β (Λ i) z‖ / μ.real (Λ i)) l
      (𝓝 (Φ.pressure μ β z).re) := by
  have h₁ := (tendstoUniformlyOn_mayerSeries_div hΦ hμ hβ (norm_nonneg z) hz hΛ).tendsto_at
    (mem_closedBall_zero_iff.2 le_rfl)
  refine ((Complex.continuous_re.tendsto _).comp h₁).congr' ?_
  filter_upwards [hΛ.measure_ne_top] with i hi
  rw [← exp_mayerSeries hΦ hμ hβ hi hz, Complex.norm_exp, Real.log_exp, Function.comp_apply,
    Complex.div_ofReal_re]

/-- **The pressure is analytic** in the disc `|z| < r`, and `z p'(z)` is the density of the
particles. -/
theorem hasDerivAt_pressure (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1) (hz : z ∈ ball (0 : ℂ) r) :
    ∃ p', HasDerivAt (Φ.pressure μ β) p' z ∧
      ∀ x : E, z * p' = Φ.infiniteCorrelation μ β z fun _ : Fin 1 ↦ x := by
  refine ⟨_, ContinuousGas.hasDerivAt_pressure (isStableFactor hΦ hβ) (isRegularFactor hμ)
    (radius_iff.trans_le hr) hz, fun x ↦ ?_⟩
  have h₁ := infiniteCorrelation_add_right (Φ := Φ) (μ := μ) (β := β) z (fun _ : Fin 1 ↦ (0 : E)) x
  simp only [zero_add] at h₁
  rw [h₁, infiniteCorrelation]
  simp

theorem differentiableOn_pressure (hΦ : Φ.IsStable B) (hμ : Φ.IsRegular μ β) (hβ : 0 < β)
    (hr : Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * r ≤ 1) :
    DifferentiableOn ℂ (Φ.pressure μ β) (ball 0 r) := fun z hz ↦ by
  obtain ⟨p', hp, -⟩ := hasDerivAt_pressure hΦ hμ hβ hr (z := z) hz
  exact hp.differentiableAt.differentiableWithinAt

end PairPotential

end TruthMines.Core.Probability.StatMech.ContinuousGas
