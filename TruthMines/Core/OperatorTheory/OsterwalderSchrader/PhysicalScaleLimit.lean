module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.VacuumSpectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Physical-scale limits of Osterwalder–Schrader data

Pass reflected Gram matrices and a uniform exponential bound to the
physical Hilbert space of an actual semigroup. These lemmas do not
construct a limiting quantum field theory or prove a model-dependent
decay estimate.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology NNReal

open Filter
open scoped Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

/-- Physical time reached by rounding a nonnegative delay down to lattice
steps at positive mesh a. -/
noncomputable def latticeElapsed (a t : ℝ) : ℝ := a * (⌊t / a⌋₊ : ℝ)

theorem latticeElapsed_interval {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    latticeElapsed a t ≤ t ∧ t - latticeElapsed a t < a := by
  have h₁ := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have h₂ := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t / a))
  exact ⟨by simpa [latticeElapsed, mul_comm] using h₁, by
    unfold latticeElapsed
    nlinarith⟩

theorem latticeElapsed_tendsto {I : Type*} {l : Filter I} {a : I → ℝ} {t : ℝ}
    (ha : ∀ i, 0 < a i) (ht : 0 ≤ t)
    (ha0 : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => latticeElapsed (a i) t) l (𝓝 t) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha0 ε hε] with i hi
  have h := latticeElapsed_interval (ha i) ht
  rw [Real.dist_eq, sub_zero, abs_of_pos (ha i)] at hi
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.1), neg_sub]
  exact h.2.trans hi

theorem uniform_decay_passes {I H : Type*} [NormedAddCommGroup H]
    {l : Filter I} [l.NeBot] {a : I → ℝ} {t m C : ℝ}
    {vals : I → H} {limit : H} (ha : ∀ i, 0 < a i) (ht : 0 ≤ t)
    (ha0 : Tendsto a l (𝓝 0)) (h : Tendsto vals l (𝓝 limit))
    (hdecay : ∀ᶠ i in l, ‖vals i‖ ≤ C * Real.exp (-m * latticeElapsed (a i) t)) :
    ‖limit‖ ≤ C * Real.exp (-m * t) := by
  have htime := latticeElapsed_tendsto ha ht ha0
  have hR : Tendsto (fun i => C * Real.exp (-m * latticeElapsed (a i) t)) l
      (𝓝 (C * Real.exp (-m * t))) :=
    (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul htime)))
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp h) hR hdecay

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem time_semigroup_nsmul (T : ℝ≥0 → H →L[ℂ] H) (h₀ : T 0 = 1)
    (hAdd : ∀ s t, T (s + t) = T s * T t) (t : ℝ≥0) (n : ℕ) :
    T (n • t) = (T t) ^ n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [succ_nsmul', hAdd, ih, pow_succ']

/-- The centered time coefficient of the actual physical states. -/
noncomputable def connected (T : ℝ≥0 → H →L[ℂ] H)
    (Ω x : H) (t : ℝ≥0) : ℂ :=
  inner ℂ x (T t x) - star (inner ℂ Ω x) * inner ℂ Ω x

variable [CompleteSpace H]

/-- No degradation of the energy rate: at each continuum Euclidean time,
the spectrum on the vacuum complement lies below `exp(-m*t)`. The dense
family and the correlation/transport limits are hypotheses, not a
postulated spectral interval for the continuum. -/
theorem physical_gap_of_uniform_samples
    (T : ℝ≥0 → H →L[ℂ] H) (h₀ : T 0 = 1)
    (hAdd : ∀ s t, T (s + t) = T s * T t)
    (hPos : ∀ t, (T t).IsPositive) (Ω : H)
    (hΩunit : ‖Ω‖ = 1) (hΩ : ∀ t, T t Ω = Ω)
    {I J : Type*} {l : Filter I} [l.NeBot] (q : J → H)
    (hq : DenseRange q) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (ha0 : Tendsto a l (𝓝 0))
    (measured : I → J → ℕ → ℂ) (m : ℝ)
    (hconv : ∀ j (t : ℝ≥0), Tendsto (fun i => measured i j ⌊(t : ℝ) / a i⌋₊)
      l (𝓝 (connected T Ω (q j) t)))
    (hdecay : ∀ j, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖measured i j n‖ ≤ C * Real.exp (-m * (a i * n)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (T u) Ω) ⊆ Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  apply (vacuum_spectrum_iff_connected_decay (T u)
    (hPos u) Ω (hΩ u) hΩunit q hq (Real.exp_pos _)).mpr
  intro j
  obtain ⟨C, hC⟩ := hdecay j
  refine ⟨C, fun n => ?_⟩
  let s : ℝ≥0 := n • u
  have h := uniform_decay_passes ha s.property ha0 (hconv j s)
    (hC.mono (fun _ hi => hi _))
  rw [connected, time_semigroup_nsmul T h₀ hAdd u n] at h
  have h_exponent : -m * (s : ℝ) = (n : ℝ) * (-m * (u : ℝ)) := by
    dsimp [s]
    simp [nsmul_eq_mul, mul_left_comm]
  calc
    _ ≤ C * Real.exp (-m * (s : ℝ)) := h
    _ = _ := by rw [h_exponent, Real.exp_nat_mul]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

private theorem sqrt_inner_re {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) :
    Real.sqrt (inner ℂ x x).re = ‖x‖ := by
  have he := inner_self_eq_norm_sq (𝕜 := ℂ) x
  change (inner ℂ x x).re = ‖x‖ ^ 2 at he
  rw [he, Real.sqrt_sq (norm_nonneg _)]

variable {I J : Type*} {l : Filter I}
variable {G : I → Type*} [∀ i, NormedAddCommGroup (G i)]
variable [∀ i, InnerProductSpace ℂ (G i)]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Actual shifted coefficients follow from unshifted Gram convergence
and a vanishing transport defect measured in the physical norm. -/
theorem shifted_gram_limit (p : ∀ i, J → G i) (q : J → H)
    (hGram : ∀ v w : J, Tendsto (fun i => inner ℂ (p i v) (p i w)) l
      (𝓝 (inner ℂ (q v) (q w))))
    {z : ∀ i, G i} {v w : J}
    (hshift : Tendsto (fun i => ‖z i - p i w‖) l (𝓝 0)) :
    Tendsto (fun i => inner ℂ (p i v) (z i)) l (𝓝 (inner ℂ (q v) (q w))) := by
  have hvNorm : Tendsto (fun i => ‖p i v‖) l (𝓝 ‖q v‖) := by
    have h := (Real.continuous_sqrt.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp (hGram v v))
    have hv : (fun i : I => ‖p i v‖) =
        (fun i : I => Real.sqrt (inner ℂ (p i v) (p i v)).re) := funext fun i =>
      (sqrt_inner_re (p i v)).symm
    have hw : ‖q v‖ = Real.sqrt (inner ℂ (q v) (q v)).re := (sqrt_inner_re (q v)).symm
    rw [hv, hw]
    exact h
  have hProd : Tendsto (fun i => ‖p i v‖ * ‖z i - p i w‖) l (𝓝 0) := by
    simpa using hvNorm.mul hshift
  have hErr : Tendsto (fun i => inner ℂ (p i v) (z i - p i w)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hProd ε he] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hi
    rw [dist_eq_norm, sub_zero]
    exact (norm_inner_le_norm (p i v) (z i - p i w)).trans_lt hi
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hErr.add (hGram v w)

/-- Taking the genuine vacuum subtraction requires convergence of the
vacuum/test Gram entries as well as the shifted pairs. -/
theorem centered_shifted_gram_limit (p : ∀ i, J → G i) (q : J → H)
    (hGram : ∀ v w : J, Tendsto (fun i => inner ℂ (p i v) (p i w)) l
      (𝓝 (inner ℂ (q v) (q w))))
    {z : ∀ i, G i} {Ω v w y : J}
    (hshift : Tendsto (fun i => ‖z i - p i y‖) l (𝓝 0)) :
    Tendsto (fun i => inner ℂ (p i v) (z i) -
      star (inner ℂ (p i Ω) (p i v)) * inner ℂ (p i Ω) (p i w)) l
      (𝓝 (inner ℂ (q v) (q y) -
        star (inner ℂ (q Ω) (q v)) * inner ℂ (q Ω) (q w))) := by
  exact (shifted_gram_limit p q hGram hshift).sub
    (((continuous_star.tendsto _).comp (hGram Ω v)).mul (hGram Ω w))

private theorem centered_inner_expansion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (u v : V) :
    inner ℂ (v - inner ℂ u v • u) (v - inner ℂ u v • u) =
      (inner ℂ v v - inner ℂ u v * inner ℂ v u) -
        star (inner ℂ u v) * (inner ℂ u v - inner ℂ u v * inner ℂ u u) := by
  simp only [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right]
  change inner ℂ v v - star (inner ℂ u v) * inner ℂ u v -
      inner ℂ u v * (inner ℂ v u - star (inner ℂ u v) * inner ℂ u u) = _
  ring

/-- The vacuum-centered physical norm converges under the very same Gram
limit. No subtraction of Euclidean vectors living on different measure
spaces or of vectors after separately constructed quotients is used. -/
theorem centered_gram_norm_limit (p : ∀ i, J → G i) (q : J → H)
    (hGram : ∀ v w : J, Tendsto (fun i => inner ℂ (p i v) (p i w)) l
      (𝓝 (inner ℂ (q v) (q w))))
    (Ω x : J) :
    Tendsto (fun i => ‖p i x - (inner ℂ (p i Ω) (p i x)) • p i Ω‖) l
      (𝓝 ‖q x - (inner ℂ (q Ω) (q x)) • q Ω‖) := by
  let v (i : I) := p i x - (inner ℂ (p i Ω) (p i x)) • p i Ω
  let w := q x - (inner ℂ (q Ω) (q x)) • q Ω
  have hconj := (continuous_star.tendsto _).comp (hGram Ω x)
  have hC := ((hGram x x).sub ((hGram Ω x).mul (hGram x Ω))).sub
    (hconj.mul ((hGram Ω x).sub ((hGram Ω x).mul (hGram Ω Ω))))
  have hinner : Tendsto (fun i => inner ℂ (v i) (v i)) l (𝓝 (inner ℂ w w)) := by
    have hF : (fun i => inner ℂ (v i) (v i)) = _ :=
      funext fun i => centered_inner_expansion (p i Ω) (p i x)
    rw [hF, show inner ℂ w w = _ from centered_inner_expansion (q Ω) (q x)]
    exact hC
  have h := (Real.continuous_sqrt.tendsto (inner ℂ w w).re).comp
    ((Complex.continuous_re.tendsto (inner ℂ w w)).comp hinner)
  change Tendsto (fun i => Real.sqrt (inner ℂ (v i) (v i)).re) l
    (𝓝 (Real.sqrt (inner ℂ w w).re)) at h
  have hF : (fun i => Real.sqrt (inner ℂ (v i) (v i)).re) = fun i => ‖v i‖ :=
    funext fun i => sqrt_inner_re (v i)
  rw [hF, sqrt_inner_re w] at h
  exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

open Filter
open scoped Topology NNReal


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem half_zero
    (T : ℝ≥0 → H →L[ℂ] H) (hAdd : ∀ s t, T (s+t) = T s * T t)
    (hPos : ∀ t, (T t).IsPositive) (s : ℝ≥0) (x : H)
    (h : T (s + s) x = 0) : T s x = 0 := by
  have hs : inner ℂ (T s x) (T s x) = inner ℂ x (T s (T s x)) :=
    (hPos s).isSelfAdjoint.isSymmetric x (T s x)
  have hy : T s (T s x) = 0 :=
    ((congrArg (fun A => A x) (hAdd s s)).symm.trans h)
  rw [hy, inner_zero_right] at hs
  exact inner_self_eq_zero.mp hs

/-- A strongly continuous positive semigroup has trivial kernel at each
positive time. This excludes a zero spectral **atom**, not zero from the
spectrum. -/
theorem positive_time_semigroup_injective
    (T : ℝ≥0 → H →L[ℂ] H) (h₀ : T 0 = 1)
    (hAdd : ∀ s t, T (s+t) = T s * T t) (hPos : ∀ t, (T t).IsPositive)
    (hCont : ∀ x, Continuous (fun t => T t x)) (t : ℝ≥0) :
    Function.Injective (T t) := by
  intro x y hEq
  let w := x-y
  have hw : T t w = 0 := by rw [show w = x-y from rfl, map_sub, hEq, sub_self]
  let z : ℕ → ℝ≥0 := fun n => ((1 / 2 : ℝ≥0) ^ n) * t
  have hz_add (n : ℕ) : z (n + 1) + z (n + 1) = z n := by
    apply NNReal.eq
    simp only [z, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [pow_succ]
    ring
  have hz_zero : ∀ n, T (z n) w = 0 := by
    intro n
    induction n with
    | zero => simpa [z] using hw
    | succ n ih => exact half_zero T hAdd hPos _ _ (by rwa [hz_add n])
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have hseq := tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hh := hseq.mul_const (t : ℝ)
    apply NNReal.tendsto_coe.mp
    simpa only [z, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      NNReal.coe_zero, zero_mul, Function.comp_apply] using hh
  have ht := ((hCont w).tendsto 0).comp hz_lim
  have hzero : Tendsto (fun n => T (z n) w) atTop (𝓝 0) := by
    simp only [hz_zero]
    exact tendsto_const_nhds
  have hW : T 0 w = 0 := tendsto_nhds_unique ht hzero
  apply sub_eq_zero.mp
  simpa only [h₀, one_apply_eq_self, w] using hW

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

private theorem tendsto_exponential_secant (m : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-m * t)) / t) (𝓝[>] 0) (𝓝 m) := by
  have ht : HasDerivAt (fun t : ℝ => -m * t) (-m) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-m)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-m * t)) (-m) 0 := by
    simpa using ht.exp
  have h : HasDerivAt (fun t : ℝ => 1 - Real.exp (-m * t)) m 0 := by
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun t : ℝ => Real.exp (-m * t)) m 0
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub he
  simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right

/-- Infinitesimal form of the same physical lower bound. The domain test
is the strong right derivative of the true transfer flow; neither an
eigenbasis nor a bounded Hamiltonian is assumed. -/
theorem energy_form_bound_of_all_time_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ≥0 → H →L[ℂ] H) (positive : ∀ t, (T t).IsPositive)
    (Ω : H) (hΩ : ∀ t, T t Ω = Ω) (m : ℝ)
    (hspec : ∀ t : ℝ≥0,
      spectrum ℝ (vacuumRestriction (T t) Ω) ⊆ Set.Icc 0 (Real.exp (-m * (t : ℝ))))
    (x : vacuumOrthogonal Ω) (y : H)
    (hd : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • ((x : H) - T t.toNNReal (x : H)))
      (𝓝[>] 0) (𝓝 y)) :
    m * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) y).re := by
  let x₀ := (x : H)
  let F : Filter ℝ := 𝓝[>] 0
  have hL : Tendsto (fun t : ℝ => (1 - Real.exp (-m * t)) / t * ‖x₀‖ ^ 2) F
      (𝓝 (m * ‖x₀‖ ^ 2)) :=
    (tendsto_exponential_secant m).mul_const _
  have hc : Continuous (fun z : H => (inner ℂ x₀ z).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have hR := (hc.tendsto y).comp hd
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
  have ht : 0 < t := ht
  let s := t.toNNReal
  have hs : (s : ℝ) = t := Real.coe_toNNReal _ ht.le
  let U := vacuumRestriction (T s) Ω
  have hU : ‖U‖ ≤ Real.exp (-m * t) := by
    have hpos := (positive s).orthogonalProjectionOnto_comp (vacuumOrthogonal Ω)
    have h := (real_spectrum_subset_iff_norm_le U hpos (Real.exp_pos (-m * (s : ℝ))).le).mp (hspec s)
    simpa only [hs] using h
  have hTV : ‖T s x₀‖ ≤ Real.exp (-m * t) * ‖x₀‖ := by
    have he : (U x : H) = T s x₀ :=
      vacuumRestriction_apply_coe (T s) (positive s).isSelfAdjoint Ω (hΩ s) x
    rw [← he]
    exact (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg x))
  have hCorr : (inner ℂ x₀ (T s x₀)).re ≤ Real.exp (-m * t) * ‖x₀‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ x₀ (T s x₀)‖ := Complex.re_le_norm _
      _ ≤ ‖x₀‖ * ‖T s x₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖x₀‖ * (Real.exp (-m * t) * ‖x₀‖) := mul_le_mul_of_nonneg_left hTV (norm_nonneg _)
      _ = _ := by ring
  change (1 - Real.exp (-m * t)) / t * ‖x₀‖ ^ 2 ≤
    (inner ℂ x₀ (((t⁻¹ : ℝ) : ℂ) • (x₀ - T s x₀))).re
  have hx := inner_self_eq_norm_sq (𝕜 := ℂ) x₀
  change (inner ℂ x₀ x₀).re = ‖x₀‖ ^ 2 at hx
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inner_sub_right, Complex.sub_re, hx]
  rw [div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  nlinarith only [hCorr]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

open Filter
open scoped Topology NNReal
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

theorem norm_defect_of_three_gram_limits {I : Type*} {l : Filter I}
    {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    (z w : ∀ i, G i) (c : ℝ)
    (hz : Tendsto (fun i => inner ℂ (z i) (z i)) l (𝓝 (c : ℂ)))
    (hw : Tendsto (fun i => inner ℂ (w i) (w i)) l (𝓝 (c : ℂ)))
    (hm : Tendsto (fun i => inner ℂ (w i) (z i)) l (𝓝 (c : ℂ))) :
    Tendsto (fun i => ‖z i - w i‖) l (𝓝 0) := by
  have hc : Tendsto (fun i => inner ℂ (z i) (w i)) l (𝓝 (c : ℂ)) := by
    have ht := (continuous_star.tendsto (c : ℂ)).comp hm
    change Tendsto (fun i => star (inner ℂ (w i) (z i))) l (𝓝 (star (c : ℂ))) at ht
    simpa only [inner_conj_symm, Complex.star_def, Complex.conj_ofReal] using ht
  have hh : Tendsto (fun i => inner ℂ (z i - w i) (z i - w i)) l (𝓝 0) := by
    simpa only [inner_sub_left, inner_sub_right, sub_self] using (hz.sub hm).sub (hc.sub hw)
  have h := (Real.continuous_sqrt.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp hh)
  change Tendsto (fun i => Real.sqrt (inner ℂ (z i - w i) (z i - w i)).re) l
    (𝓝 (Real.sqrt (0 : ℂ).re)) at h
  have hf : (fun i => Real.sqrt (inner ℂ (z i - w i) (z i - w i)).re) =
      fun i => ‖z i - w i‖ := by
    funext i
    have hsq := inner_self_eq_norm_sq (𝕜 := ℂ) (z i - w i)
    change (inner ℂ (z i - w i) (z i - w i)).re = ‖z i - w i‖ ^ 2 at hsq
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hf, Complex.zero_re, Real.sqrt_zero] using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
