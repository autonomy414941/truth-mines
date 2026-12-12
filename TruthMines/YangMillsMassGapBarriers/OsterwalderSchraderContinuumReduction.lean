import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Osterwalder–Schrader Spectral Gap Reduction and UV-Clause Equivalence for `ClayStatement.lean`

This module establishes the constructive reflection-positive transfer-matrix reduction and
selected-correlator exponential decay bound across varying lattice Hilbert spaces `H_k`, a 1D two-time
Ornstein–Uhlenbeck witness for `UVUncoupledContinuumPredicate`, and the exact `SU(N)` rank-
independence equivalence for the 4D Wightman UV predicate `HasYangMillsUVScaling N Q` from the
deposited `ClayStatement.lean` (`10.5281/zenodo.24907764`):

1. **Non-Weakening Reflection-Positivity Spectral Gap Equivalence**: On any real inner product space
   `H` equipped with a unit vacuum vector `Ω` and a symmetric vacuum-preserving transfer operator
   `T : H →ₗ[ℝ] H`, uniform contraction `‖T ψ‖ ≤ r ‖ψ‖` on `Ω⊥` (`r ≥ 0`) is *equivalent* (without
   weakening) to the multi-step connected clustering bound
   `|⟨x, Tⁿ y⟩ - ⟨x, Ω⟩⟨Ω, y⟩| ≤ rⁿ ‖x_⊥‖ ‖y_⊥‖` for all `x, y ∈ H` and `n ∈ ℕ`, and implies
   quadratic Dirichlet-form coercivity `(1 - r) ‖ψ‖² ≤ ⟨ψ, (I - T) ψ⟩` on `Ω⊥`.
2. **Nonvanishing and Exponential Decay of a Selected Limiting Continuum Correlator**: Given
   lattice transfer systems `S_k` on scale-dependent Hilbert spaces `H_k` with lattice spacings
   `a_k → 0⁺`, dimensionless gaps `Δ_k → 0⁺` obeying `Δ_k / a_k ≥ m₀ > 0`, and a selected observable
   sequence `A_k ∈ H_k` with bounded fluctuation variances `‖(A_k)_⊥‖² ≤ v_max`, pointwise
   convergence `⟨A_k, T_k^{⌊t / a_k⌋} A_k⟩_c → S₂ᶜ(t)` (`t > 0`), and a separated short-distance
   lower bound `v_min ≤ |⟨A_k, T_k^{⌊t₀ / a_k⌋} A_k⟩_c|` (`v_min > 0`), the selected limiting
   two-point correlator satisfies `0 < v_min ≤ |S₂ᶜ(t₀)|` (`S₂ᶜ(t₀) ≠ 0`) and
   `|S₂ᶜ(t)| ≤ v_max e^{-m₀ t}` for all `t > 0` (controlling that chosen correlator channel; bounding
   the full continuum Hamiltonian spectrum against unseen orthogonal states requires transfer control
   over a dense observable family).
3. **1D Ornstein–Uhlenbeck Kernel Witness for `UVUncoupledContinuumPredicate`**: The two-time scalar
   Ornstein–Uhlenbeck kernel `K_m(t, s) = (1 / (2 m)) exp(-m |t - s|)` (`m > 0`) satisfies
   1D translation invariance, strict positivity, exponential decay, and Osterwalder–Schrader
   reflection positivity on finite non-negative time configurations, so the two-time predicate
   `UVUncoupledContinuumPredicate TargetGroup` holds for every `TargetGroup : Type`.
4. **Exact Equivalence `HasYangMillsUVScaling N Q ↔ IsNonTrivialSeparatedQFT Q` for Cited 4D
   `ClayStatement.lean`**: On the exact `WightmanQFT4D` structure of `10.5281/zenodo.24907764`,
   for every fixed `Q : WightmanQFT4D` and every `N ≥ 2`, `HasYangMillsUVScaling N Q` is equivalent
   to `IsNonTrivialSeparatedQFT Q`. Consequently, `HasYangMillsUVScaling M Q ↔ HasYangMillsUVScaling N Q`
   for all `M, N ≥ 2`, and `CitedClayYangMillsConjecture N` reduces to a gauge-group-free 4D
   Wightman existence statement independent of `N`.
-/

namespace TruthMines.YangMillsMassGapBarriers

set_option autoImplicit false
set_option relaxedAutoImplicit false

section EuclideanTransferAndTwoTimeKernel

open scoped RealInnerProductSpace

/-- A reflection-positive Euclidean transfer-matrix system on a real inner product space `H`. -/
structure ReflectionPositiveTransferSystem (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  vacuum : H
  T : H →ₗ[ℝ] H
  norm_vacuum : ‖vacuum‖ = 1
  symm_T : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫
  pos_T : ∀ x : H, 0 ≤ ⟪T x, x⟫
  vacuum_fixed : T vacuum = vacuum

section TransferSpectralEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vacuum-subtracted fluctuation projection `x_⊥ = x - ⟨x, Ω⟩ Ω`. -/
def ReflectionPositiveTransferSystem.fluctuate
    (S : ReflectionPositiveTransferSystem H) (x : H) : H :=
  x - ⟪x, S.vacuum⟫ • S.vacuum

/-- Connected `n`-step Euclidean two-point correlator `⟨x, Tⁿ y⟩ - ⟨x, Ω⟩⟨Ω, y⟩`. -/
def ReflectionPositiveTransferSystem.connectedCorrelator
    (S : ReflectionPositiveTransferSystem H) (x y : H) (n : ℕ) : ℝ :=
  ⟪x, (S.T ^ n) y⟫ - ⟪x, S.vacuum⟫ * ⟪S.vacuum, y⟫

/-- Inner product of the unit vacuum with itself equals `1`. -/
theorem ReflectionPositiveTransferSystem.inner_vacuum_self
    (S : ReflectionPositiveTransferSystem H) :
    ⟪S.vacuum, S.vacuum⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_vacuum, one_pow]

/-- Orthogonality of `S.fluctuate x` to the vacuum vector `S.vacuum`. -/
theorem ReflectionPositiveTransferSystem.inner_fluctuate_vacuum
    (S : ReflectionPositiveTransferSystem H) (x : H) :
    ⟪S.fluctuate x, S.vacuum⟫ = 0 := by
  unfold ReflectionPositiveTransferSystem.fluctuate
  rw [inner_sub_left, inner_smul_left, S.inner_vacuum_self]
  simp

/-- If `ψ ⊥ Ω`, then `S.fluctuate ψ = ψ`. -/
theorem ReflectionPositiveTransferSystem.fluctuate_eq_self_of_orthog
    (S : ReflectionPositiveTransferSystem H) {ψ : H} (hψ : ⟪ψ, S.vacuum⟫ = 0) :
    S.fluctuate ψ = ψ := by
  unfold ReflectionPositiveTransferSystem.fluctuate
  rw [hψ, zero_smul, sub_zero]

/-- All powers `S.T ^ n` fix the vacuum vector. -/
theorem ReflectionPositiveTransferSystem.pow_T_vacuum
    (S : ReflectionPositiveTransferSystem H) (n : ℕ) :
    (S.T ^ n) S.vacuum = S.vacuum := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, S.vacuum_fixed]

/-- Symmetry of all powers `S.T ^ n`. -/
theorem ReflectionPositiveTransferSystem.symm_pow_T
    (S : ReflectionPositiveTransferSystem H) (n : ℕ) (x y : H) :
    ⟪(S.T ^ n) x, y⟫ = ⟪x, (S.T ^ n) y⟫ := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    calc
      ⟪(S.T ^ (k + 1)) x, y⟫ = ⟪S.T ((S.T ^ k) x), y⟫ := by
        rw [pow_succ', Module.End.mul_apply]
      _ = ⟪(S.T ^ k) x, S.T y⟫ := S.symm_T _ _
      _ = ⟪x, (S.T ^ k) (S.T y)⟫ := ih _ _
      _ = ⟪x, (S.T ^ (k + 1)) y⟫ := by
        rw [pow_succ, Module.End.mul_apply]

/-- Invariance of the vacuum-orthogonal subspace `Ω⊥` under `S.T`. -/
theorem ReflectionPositiveTransferSystem.T_maps_orthog
    (S : ReflectionPositiveTransferSystem H) {ψ : H} (hψ : ⟪ψ, S.vacuum⟫ = 0) :
    ⟪S.T ψ, S.vacuum⟫ = 0 := by
  rw [S.symm_T, S.vacuum_fixed, hψ]

/-- Exact representation of the connected `n`-step correlator as `⟨x_⊥, Tⁿ y_⊥⟩`. -/
theorem ReflectionPositiveTransferSystem.connectedCorrelator_eq_inner_fluctuate
    (S : ReflectionPositiveTransferSystem H) (x y : H) (n : ℕ) :
    S.connectedCorrelator x y n = ⟪S.fluctuate x, (S.T ^ n) (S.fluctuate y)⟫ := by
  unfold ReflectionPositiveTransferSystem.connectedCorrelator
    ReflectionPositiveTransferSystem.fluctuate
  rw [map_sub, map_smul, S.pow_T_vacuum]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
  rw [← S.symm_pow_T n S.vacuum y, S.pow_T_vacuum, S.inner_vacuum_self,
    real_inner_comm y S.vacuum]
  simp only [RCLike.conj_to_real]
  ring

/-- Iterated contraction `‖(S.T ^ n) ψ‖ ≤ r ^ n * ‖ψ‖` on `Ω⊥`. -/
theorem ReflectionPositiveTransferSystem.norm_pow_T_le_of_orthog
    (S : ReflectionPositiveTransferSystem H) {r : ℝ} (hr : 0 ≤ r)
    (hgap : ∀ ψ : H, ⟪ψ, S.vacuum⟫ = 0 → ‖S.T ψ‖ ≤ r * ‖ψ‖) :
    ∀ (n : ℕ) {ψ : H}, ⟪ψ, S.vacuum⟫ = 0 → ‖(S.T ^ n) ψ‖ ≤ r ^ n * ‖ψ‖ := by
  intro n
  induction n with
  | zero =>
    intro ψ _
    simp
  | succ k ih =>
    intro ψ hψ
    rw [pow_succ', Module.End.mul_apply, pow_succ']
    have horth_k : ⟪(S.T ^ k) ψ, S.vacuum⟫ = 0 := by
      rw [S.symm_pow_T, S.pow_T_vacuum, hψ]
    calc
      ‖S.T ((S.T ^ k) ψ)‖ ≤ r * ‖(S.T ^ k) ψ‖ := hgap _ horth_k
      _ ≤ r * (r ^ k * ‖ψ‖) := mul_le_mul_of_nonneg_left (ih hψ) hr
      _ = r * r ^ k * ‖ψ‖ := by ring

/-- **Non-Weakening Spectral-Gap Equivalence**: for `r ≥ 0`, uniform contraction `‖T ψ‖ ≤ r ‖ψ‖`
on `Ω⊥` holds *if and only if* the connected two-point correlator satisfies
`|⟨x, Tⁿ y⟩_c| ≤ rⁿ ‖x_⊥‖ ‖y_⊥‖` for all `x, y ∈ H` and `n ∈ ℕ`. -/
theorem ReflectionPositiveTransferSystem.vacuumOrthogContraction_iff_connected_clustering
    (S : ReflectionPositiveTransferSystem H) {r : ℝ} (hr : 0 ≤ r) :
    (∀ ψ : H, ⟪ψ, S.vacuum⟫ = 0 → ‖S.T ψ‖ ≤ r * ‖ψ‖) ↔
      (∀ (x y : H) (n : ℕ),
        |S.connectedCorrelator x y n| ≤ r ^ n * ‖S.fluctuate x‖ * ‖S.fluctuate y‖) := by
  constructor
  · intro hgap x y n
    rw [S.connectedCorrelator_eq_inner_fluctuate]
    have hcs : |⟪S.fluctuate x, (S.T ^ n) (S.fluctuate y)⟫| ≤
        ‖S.fluctuate x‖ * ‖(S.T ^ n) (S.fluctuate y)‖ :=
      abs_real_inner_le_norm _ _
    have hpow : ‖(S.T ^ n) (S.fluctuate y)‖ ≤ r ^ n * ‖S.fluctuate y‖ :=
      S.norm_pow_T_le_of_orthog hr hgap n (S.inner_fluctuate_vacuum y)
    calc
      |⟪S.fluctuate x, (S.T ^ n) (S.fluctuate y)⟫|
          ≤ ‖S.fluctuate x‖ * ‖(S.T ^ n) (S.fluctuate y)‖ := hcs
      _ ≤ ‖S.fluctuate x‖ * (r ^ n * ‖S.fluctuate y‖) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = r ^ n * ‖S.fluctuate x‖ * ‖S.fluctuate y‖ := by ring
  · intro hclus ψ hψ
    have hfl : S.fluctuate ψ = ψ := S.fluctuate_eq_self_of_orthog hψ
    have hstep2 := hclus ψ ψ 2
    rw [S.connectedCorrelator_eq_inner_fluctuate, hfl] at hstep2
    have hsq_eq : ⟪ψ, (S.T ^ 2) ψ⟫ = ‖S.T ψ‖ ^ 2 := by
      have h2 : (S.T ^ 2) ψ = S.T (S.T ψ) := by
        rw [sq, Module.End.mul_apply]
      rw [h2, ← S.symm_T, real_inner_self_eq_norm_sq]
    rw [hsq_eq, abs_of_nonneg (sq_nonneg _)] at hstep2
    have hrhs : r ^ 2 * ‖ψ‖ * ‖ψ‖ = (r * ‖ψ‖) ^ 2 := by ring
    rw [hrhs] at hstep2
    have hrψ_nn : 0 ≤ r * ‖ψ‖ := mul_nonneg hr (norm_nonneg _)
    nlinarith [norm_nonneg (S.T ψ)]

/-- Quadratic Dirichlet-form coercivity `(1 - r) ‖ψ‖² ≤ ⟨ψ, ψ - T ψ⟩` on `Ω⊥` derived from
vacuum-orthogonal contraction. -/
theorem ReflectionPositiveTransferSystem.dirichlet_coercivity_of_contraction
    (S : ReflectionPositiveTransferSystem H) {r : ℝ}
    (hgap : ∀ ψ : H, ⟪ψ, S.vacuum⟫ = 0 → ‖S.T ψ‖ ≤ r * ‖ψ‖)
    {ψ : H} (hψ : ⟪ψ, S.vacuum⟫ = 0) :
    (1 - r) * ‖ψ‖ ^ 2 ≤ ⟪ψ, ψ - S.T ψ⟫ := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h1 : ⟪ψ, S.T ψ⟫ ≤ |⟪ψ, S.T ψ⟫| := le_abs_self _
  have h2 : |⟪ψ, S.T ψ⟫| ≤ ‖ψ‖ * ‖S.T ψ‖ := abs_real_inner_le_norm _ _
  have h3 : ‖ψ‖ * ‖S.T ψ‖ ≤ ‖ψ‖ * (r * ‖ψ‖) :=
    mul_le_mul_of_nonneg_left (hgap ψ hψ) (norm_nonneg _)
  nlinarith

end TransferSpectralEquivalence

/-- **Nonvanishing and Exponential Decay of a Selected Limiting Continuum Correlator**: if a
sequence of reflection-positive lattice transfer systems `S k` across Hilbert spaces `H k` has
spacings `a k → 0⁺`, dimensionless gaps `Delta k → 0⁺` obeying `m₀ ≤ Delta k / a k` (`m₀ > 0`), and
a selected observable sequence `A k` with fluctuation variance bounded by `vMax`, pointwise
connected correlator convergence to `S2c t` at every physical separation `t > 0`, and a separated
short-distance lower bound `vMin > 0` at `t₀ > 0`, then the selected limiting two-point correlator
`S2c` is nonvanishing (`0 < vMin ≤ |S2c t₀|`, `S2c t₀ ≠ 0`) and satisfies the exponential decay
bound `|S2c t| ≤ vMax * exp(-m₀ * t)` for all `t > 0` (this bounds the selected correlator channel
rather than unseen states of a full continuum Hamiltonian spectrum). -/
theorem continuum_mass_gap_of_lattice_transfer_convergence
    (H : ℕ → Type*) [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    (S : ∀ k, ReflectionPositiveTransferSystem (H k))
    (A : ∀ k, H k) (a Delta : ℕ → ℝ) (S2c : ℝ → ℝ)
    {m0 vMin vMax t0 : ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (hDelta_nn : ∀ k, 0 ≤ Delta k)
    (hDelta_zero : Filter.Tendsto Delta Filter.atTop (nhds 0))
    (hm0_pos : 0 < m0)
    (hphys_gap : ∀ k, m0 ≤ Delta k / a k)
    (hcontract : ∀ k (ψ : H k), ⟪ψ, (S k).vacuum⟫ = 0 →
      ‖(S k).T ψ‖ ≤ Real.exp (-Delta k) * ‖ψ‖)
    (hvar_hi : ∀ k, ‖(S k).fluctuate (A k)‖ ^ 2 ≤ vMax)
    (hvMin_pos : 0 < vMin)
    (ht0_pos : 0 < t0)
    (hsep_lo : ∀ᶠ k in Filter.atTop,
      vMin ≤ |(S k).connectedCorrelator (A k) (A k) ⌊t0 / a k⌋₊|)
    (hconv : ∀ t : ℝ, 0 < t →
      Filter.Tendsto (fun k => (S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊)
        Filter.atTop (nhds (S2c t))) :
    0 < m0 ∧
      vMin ≤ |S2c t0| ∧
      S2c t0 ≠ 0 ∧
      ∀ t : ℝ, 0 < t → |S2c t| ≤ vMax * Real.exp (-m0 * t) := by
  have hvMax_nn : 0 ≤ vMax := le_trans (sq_nonneg _) (hvar_hi 0)
  have habs_t0 : Filter.Tendsto
      (fun k => |(S k).connectedCorrelator (A k) (A k) ⌊t0 / a k⌋₊|)
      Filter.atTop (nhds |S2c t0|) :=
    (continuous_abs.tendsto _).comp (hconv t0 ht0_pos)
  have ht0_lo : vMin ≤ |S2c t0| :=
    ge_of_tendsto habs_t0 hsep_lo
  have ht0_ne : S2c t0 ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at ht0_lo
    linarith
  refine ⟨hm0_pos, ht0_lo, ht0_ne, ?_⟩
  intro t ht
  have habs_t : Filter.Tendsto
      (fun k => |(S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊|)
      Filter.atTop (nhds |S2c t|) :=
    (continuous_abs.tendsto _).comp (hconv t ht)
  have hupper_tendsto : Filter.Tendsto
      (fun k => vMax * Real.exp (Delta k - m0 * t))
      Filter.atTop (nhds (vMax * Real.exp (-m0 * t))) := by
    have hsub : Filter.Tendsto (fun k => Delta k - m0 * t) Filter.atTop (nhds (0 - m0 * t)) :=
      hDelta_zero.sub tendsto_const_nhds
    have hexp : Filter.Tendsto (fun k => Real.exp (Delta k - m0 * t))
        Filter.atTop (nhds (Real.exp (-m0 * t))) := by
      have hc := (Real.continuous_exp.tendsto (0 - m0 * t)).comp hsub
      simpa only [Function.comp_def, zero_sub, neg_mul] using hc
    exact Filter.Tendsto.const_mul vMax hexp
  refine le_of_tendsto_of_tendsto habs_t hupper_tendsto ?_
  refine Filter.Eventually.of_forall fun k => ?_
  have hclus :=
    ((S k).vacuumOrthogContraction_iff_connected_clustering
      (le_of_lt (Real.exp_pos (-Delta k)))).mp (hcontract k)
      (A k) (A k) ⌊t / a k⌋₊
  have hpow_exp :
      Real.exp (-Delta k) ^ ⌊t / a k⌋₊ = Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfl_sq :
      ‖(S k).fluctuate (A k)‖ * ‖(S k).fluctuate (A k)‖ ≤ vMax := by
    simpa [sq] using hvar_hi k
  have hstep1 :
      |(S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊| ≤
        Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) * vMax := by
    calc
      |(S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊|
          ≤ Real.exp (-Delta k) ^ ⌊t / a k⌋₊ *
              ‖(S k).fluctuate (A k)‖ * ‖(S k).fluctuate (A k)‖ := hclus
      _ = Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) *
            (‖(S k).fluctuate (A k)‖ * ‖(S k).fluctuate (A k)‖) := by
          rw [hpow_exp, mul_assoc]
      _ ≤ Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) * vMax :=
          mul_le_mul_of_nonneg_left hfl_sq (le_of_lt (Real.exp_pos _))
  have hak : 0 < a k := ha_pos k
  have hfloor_gt : t / a k - 1 < (⌊t / a k⌋₊ : ℝ) :=
    Nat.sub_one_lt_floor (t / a k)
  have hm0_ak : m0 * a k ≤ Delta k := (le_div_iff₀ hak).mp (hphys_gap k)
  have hexponent_le : -((⌊t / a k⌋₊ : ℝ) * Delta k) ≤ Delta k - m0 * t := by
    have h1 : (t / a k - 1) * Delta k ≤ (⌊t / a k⌋₊ : ℝ) * Delta k :=
      mul_le_mul_of_nonneg_right (le_of_lt hfloor_gt) (hDelta_nn k)
    have h2 : m0 * t ≤ (t / a k) * Delta k := by
      have hak_ne : a k ≠ 0 := ne_of_gt hak
      have hmt : m0 * t = (m0 * a k) * (t / a k) := by
        field_simp [hak_ne]
      rw [hmt, mul_comm (t / a k)]
      exact mul_le_mul_of_nonneg_right hm0_ak (le_of_lt (div_pos ht hak))
    linarith
  have hexp_le : Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) ≤ Real.exp (Delta k - m0 * t) :=
    Real.exp_le_exp.mpr hexponent_le
  calc
    |(S k).connectedCorrelator (A k) (A k) ⌊t / a k⌋₊|
        ≤ Real.exp (-((⌊t / a k⌋₊ : ℝ) * Delta k)) * vMax := hstep1
    _ ≤ Real.exp (Delta k - m0 * t) * vMax :=
        mul_le_mul_of_nonneg_right hexp_le hvMax_nn
    _ = vMax * Real.exp (Delta k - m0 * t) := mul_comm _ _

/-- Scalar Ornstein–Uhlenbeck / 1D massive Euclidean two-time kernel
`K_m(t, s) = (1 / (2 m)) * exp(-m |t - s|)`. -/
noncomputable def ornsteinUhlenbeckKernel (m t s : ℝ) : ℝ :=
  (1 / (2 * m)) * Real.exp (-m * |t - s|)

/-- Predicate capturing a 1D translation-invariant, strictly positive two-time Euclidean kernel with
exact exponential mass decay `m > 0` and Osterwalder–Schrader reflection positivity on all finite
non-negative time configurations. -/
def IsReflectionPositiveSeparatedMassiveKernel (K : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  0 < m ∧
    (∀ t s a : ℝ, K (t + a) (s + a) = K t s) ∧
    (∀ t s : ℝ, 0 < K t s) ∧
    (∀ t : ℝ, 0 ≤ t → K t 0 = (1 / (2 * m)) * Real.exp (-m * t)) ∧
    (∀ (n : ℕ) (t c : Fin n → ℝ), (∀ i, 0 ≤ t i) →
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (t i) (-t j))

/-- Complete verification that `ornsteinUhlenbeckKernel m` (`m > 0`) satisfies 1D translation
invariance, strict positivity, exact exponential decay at rate `m`, and exact Osterwalder–Schrader
reflection positivity `∑_{i,j} c_i c_j K_m(t_i, -t_j) = (1/(2m)) (∑_i c_i e^{-m t_i})² ≥ 0`. -/
theorem ornsteinUhlenbeckKernel_is_reflection_positive_massive {m : ℝ} (hm : 0 < m) :
    IsReflectionPositiveSeparatedMassiveKernel (ornsteinUhlenbeckKernel m) m := by
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro t s a
    unfold ornsteinUhlenbeckKernel
    have hsub : (t + a) - (s + a) = t - s := by ring
    rw [hsub]
  · intro t s
    unfold ornsteinUhlenbeckKernel
    have h1 : 0 < 1 / (2 * m) := by positivity
    have h2 : 0 < Real.exp (-m * |t - s|) := Real.exp_pos _
    positivity
  · intro t ht
    unfold ornsteinUhlenbeckKernel
    rw [sub_zero, abs_of_nonneg ht]
  · intro n t c ht
    have hfact :
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * ornsteinUhlenbeckKernel m (t i) (-t j)) =
          (1 / (2 * m)) * (∑ i : Fin n, c i * Real.exp (-m * t i)) ^ 2 := by
      have hterm : ∀ i j : Fin n,
          c i * c j * ornsteinUhlenbeckKernel m (t i) (-t j) =
            (1 / (2 * m)) * ((c i * Real.exp (-m * t i)) * (c j * Real.exp (-m * t j))) := by
        intro i j
        unfold ornsteinUhlenbeckKernel
        have hij_nn : 0 ≤ t i - (-t j) := by
          have hi := ht i
          have hj := ht j
          linarith
        rw [abs_of_nonneg hij_nn]
        have hexp : Real.exp (-m * (t i - -t j)) =
            Real.exp (-m * t i) * Real.exp (-m * t j) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [sq, Finset.sum_mul]
    rw [hfact]
    have h1 : 0 ≤ 1 / (2 * m) := by positivity
    have h2 : 0 ≤ (∑ i : Fin n, c i * Real.exp (-m * t i)) ^ 2 := sq_nonneg _
    positivity

/-- Two-time 1D UV-uncoupled kernel predicate in which `(G ≃ TargetGroup)` and UV sequences
`(a_k → 0, β_k → +∞)` are conjoined with `IsReflectionPositiveSeparatedMassiveKernel K Delta`
without coupling `K` to `G`. -/
def UVUncoupledContinuumPredicate (TargetGroup : Type) : Prop :=
  ∃ (G : Type) (K : ℝ → ℝ → ℝ) (Delta : ℝ) (a beta : ℕ → ℝ),
    Nonempty (G ≃ TargetGroup) ∧
      (∀ k, 0 < a k) ∧
      (∀ k, 0 < beta k) ∧
      Filter.Tendsto a Filter.atTop (nhds 0) ∧
      Filter.Tendsto beta Filter.atTop Filter.atTop ∧
      IsReflectionPositiveSeparatedMassiveKernel K Delta

/-- Witness showing that the two-time 1D predicate `UVUncoupledContinuumPredicate TargetGroup`
holds unconditionally for every `TargetGroup : Type` via `ornsteinUhlenbeckKernel 1`. (For the
4D Wightman `HasYangMillsUVScaling` predicate of `10.5281/zenodo.24907764`, see
`hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT` below.) -/
theorem uvUncoupledContinuumPredicate_holds_for_every_group (TargetGroup : Type) :
    UVUncoupledContinuumPredicate TargetGroup := by
  refine ⟨TargetGroup, ornsteinUhlenbeckKernel 1, 1,
    (fun k => 1 / ((k : ℝ) + 1)), (fun k => (k : ℝ) + 1),
    ⟨Equiv.refl TargetGroup⟩, ?_, ?_, ?_, ?_,
    ornsteinUhlenbeckKernel_is_reflection_positive_massive zero_lt_one⟩
  · intro k
    positivity
  · intro k
    positivity
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop

end EuclideanTransferAndTwoTimeKernel

/-!
## Exact Equivalence of `HasYangMillsUVScaling N Q` in the Deposited `ClayStatement.lean`

We reproduce verbatim the four-dimensional Wightman carrier `WightmanQFT4D` and top-level predicates
`IsNonTrivialSeparatedQFT`, `HasYangMillsUVScaling`, `HasStrictMassGap`, and
`CitedClayYangMillsConjecture` from `Imscribing/YangMills/ClayStatement.lean`
(`10.5281/zenodo.24907764`) and prove that for every fixed `Q : WightmanQFT4D` and every `N ≥ 2`,
`HasYangMillsUVScaling N Q` is logically equivalent to `IsNonTrivialSeparatedQFT Q`.
-/

section CitedClayStatementEquivalence

open scoped InnerProductSpace

/-- 4D spacetime coordinates (`0` is time, `1..3` are space), matching `ClayStatement.lean`. -/
abbrev Spacetime4 := EuclideanSpace ℝ (Fin 4)

/-- Minkowski bilinear form `η(x, y) = x₀ y₀ - (x₁ y₁ + x₂ y₂ + x₃ y₃)`. -/
def minkowskiInner (x y : Spacetime4) : ℝ :=
  x 0 * y 0 - (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)

/-- Orthochronous proper Lorentz transformations preserving `minkowskiInner`. -/
structure Lorentz4 where
  mat : Matrix (Fin 4) (Fin 4) ℝ
  preserves_metric : ∀ x y : Spacetime4,
    minkowskiInner (WithLp.equiv 2 (Fin 4 → ℝ) |>.symm (mat.mulVec x))
                   (WithLp.equiv 2 (Fin 4 → ℝ) |>.symm (mat.mulVec y)) =
      minkowskiInner x y
  det_one : mat.det = 1
  orthochronous : 0 < mat 0 0

/-- 4D Poincaré group `ℝ⁴ ⋊ L₊↑`. -/
structure Poincare4 where
  trans : Spacetime4
  lorentz : Lorentz4

/-- Pure time translation in `Poincare4`. -/
def poincareTimeTrans (t : ℝ) : Poincare4 where
  trans := WithLp.equiv 2 (Fin 4 → ℝ) |>.symm ![t, 0, 0, 0]
  lorentz :=
    { mat := 1
      preserves_metric := fun x y => by simp [Matrix.one_mulVec]
      det_one := Matrix.det_one
      orthochronous := by norm_num }

/-- Schwartz test functions on 4D spacetime. -/
abbrev TestFn4 := SchwartzMap Spacetime4 ℂ

/-- Spacelike separation of supports in Minkowski space. -/
def SpacelikeDisjoint (f g : TestFn4) : Prop :=
  ∀ x y : Spacetime4, f x ≠ 0 → g y ≠ 0 → minkowskiInner (x - y) (x - y) < 0

/-- Four-dimensional Wightman QFT structure from `ClayStatement.lean` (`10.5281/zenodo.24907764`). -/
structure WightmanQFT4D where
  H : Type 1
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  U : Poincare4 → H →ₗᵢ[ℂ] H
  U_vac : ∀ g : Poincare4, U g Ω = Ω
  U_time_zero : U (poincareTimeTrans 0) = LinearIsometry.id
  U_time_add : ∀ s t : ℝ,
    (U (poincareTimeTrans (s + t)) : H → H) =
      fun ψ => U (poincareTimeTrans s) (U (poincareTimeTrans t) ψ)
  hamDomain : Submodule ℂ H
  H_op : hamDomain →ₗ[ℂ] H
  H_symm : ∀ ψ φ : hamDomain, ⟪(ψ : H), H_op φ⟫_ℂ = ⟪H_op ψ, (φ : H)⟫_ℂ
  H_nonneg : ∀ ψ : hamDomain, 0 ≤ (⟪(ψ : H), H_op ψ⟫_ℂ).re
  Ω_in_dom : Ω ∈ hamDomain
  H_Ω : H_op ⟨Ω, Ω_in_dom⟩ = 0
  fieldDomain : Submodule ℂ H
  fieldDomain_dense : Dense (fieldDomain : Set H)
  Ω_in_fieldDom : Ω ∈ fieldDomain
  field : TestFn4 → fieldDomain →ₗ[ℂ] H
  field_maps_into : ∀ f (ψ : fieldDomain), field f ψ ∈ fieldDomain
  locality : ∀ f g : TestFn4, SpacelikeDisjoint f g →
    ∀ ψ : fieldDomain,
      field f ⟨field g ψ, field_maps_into g ψ⟩ =
      field g ⟨field f ψ, field_maps_into f ψ⟩
  wightman2 : TestFn4 → TestFn4 → ℂ
  wightman2_def : ∀ f g : TestFn4,
    wightman2 f g = ⟪Ω, field f ⟨field g ⟨Ω, Ω_in_fieldDom⟩, field_maps_into g _⟩⟫_ℂ

attribute [instance] WightmanQFT4D.instNormedAddCommGroup
attribute [instance] WightmanQFT4D.instInnerProductSpace
attribute [instance] WightmanQFT4D.instCompleteSpace

/-- Separated 2-point non-triviality clause from `ClayStatement.lean`. -/
def IsNonTrivialSeparatedQFT (Q : WightmanQFT4D) : Prop :=
  (∃ ψ : Q.H, ⟪Q.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0) ∧
  (∃ f g : TestFn4, Disjoint (Function.support f) (Function.support g) ∧
    Q.wightman2 f g ≠ 0)

/-- UV scaling clause `HasYangMillsUVScaling N Q` verbatim from `ClayStatement.lean`
(`10.5281/zenodo.24907764`). -/
def HasYangMillsUVScaling (N : ℕ) (Q : WightmanQFT4D) : Prop :=
  2 ≤ N ∧
  ∃ (a β : ℕ → ℝ),
    Filter.Tendsto a Filter.atTop (nhds 0) ∧
    Filter.Tendsto β Filter.atTop Filter.atTop ∧
    (∀ m, 0 < a m ∧ 0 < β m) ∧
    (∃ (G : Type), Nonempty (G ≃ Matrix.specialUnitaryGroup (Fin N) ℂ)) ∧
    IsNonTrivialSeparatedQFT Q

/-- Strict Hamiltonian mass-gap clause `HasStrictMassGap Q Δ` from `ClayStatement.lean`. -/
def HasStrictMassGap (Q : WightmanQFT4D) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  (∀ ψ : Q.hamDomain, Q.H_op ψ = 0 → ∃ c : ℂ, (ψ : Q.H) = c • Q.Ω) ∧
  (∀ ψ : Q.hamDomain, ⟪Q.Ω, (ψ : Q.H)⟫_ℂ = 0 →
    Δ * ‖(ψ : Q.H)‖ ^ 2 ≤ (⟪(ψ : Q.H), Q.H_op ψ⟫_ℂ).re)

/-- Top-level `ClayYangMillsConjecture N` from `ClayStatement.lean` (`10.5281/zenodo.24907764`). -/
def CitedClayYangMillsConjecture (N : ℕ) : Prop :=
  2 ≤ N →
  ∃ (Q : WightmanQFT4D) (Δ : ℝ),
    HasYangMillsUVScaling N Q ∧
    HasStrictMassGap Q Δ

/-- **Exact Group-Independence Equivalence for `ClayStatement.lean`**: for every fixed
`Q : WightmanQFT4D` and every `N ≥ 2`, `HasYangMillsUVScaling N Q` is equivalent to
`IsNonTrivialSeparatedQFT Q`, because the scale/coupling sequences `(a, β)` and the type witness
`G ≃ SU(N)` do not reference `Q`. -/
theorem hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT
    {N : ℕ} (hN : 2 ≤ N) (Q : WightmanQFT4D) :
    HasYangMillsUVScaling N Q ↔ IsNonTrivialSeparatedQFT Q := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hnt⟩
    exact hnt
  · intro hnt
    refine ⟨hN,
      (fun m : ℕ => 1 / ((m : ℝ) + 1)),
      (fun m : ℕ => (m : ℝ) + 1),
      tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop,
      fun m => ⟨by positivity, by positivity⟩,
      ⟨↥(Matrix.specialUnitaryGroup (Fin N) ℂ), ⟨Equiv.refl _⟩⟩,
      hnt⟩

/-- **Rank Invariance of `HasYangMillsUVScaling`**: for any fixed `Q : WightmanQFT4D` and any two
ranks `M, N ≥ 2`, `HasYangMillsUVScaling M Q` holds if and only if `HasYangMillsUVScaling N Q`
holds. -/
theorem hasYangMillsUVScaling_rank_independent
    {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (Q : WightmanQFT4D) :
    HasYangMillsUVScaling M Q ↔ HasYangMillsUVScaling N Q :=
  (hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT hM Q).trans
    (hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT hN Q).symm

/-- For every `N ≥ 2`, `CitedClayYangMillsConjecture N` from `ClayStatement.lean` is logically
equivalent to the existence of *any* non-trivial separated 4D Wightman QFT with a strict mass gap,
independent of `SU(N)`. -/
theorem citedClayYangMillsConjecture_iff_gaugeFreeWightmanGap
    {N : ℕ} (hN : 2 ≤ N) :
    CitedClayYangMillsConjecture N ↔
      ∃ (Q : WightmanQFT4D) (Δ : ℝ),
        IsNonTrivialSeparatedQFT Q ∧ HasStrictMassGap Q Δ := by
  unfold CitedClayYangMillsConjecture
  constructor
  · intro h
    obtain ⟨Q, Δ, huv, hgap⟩ := h hN
    exact ⟨Q, Δ, (hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT hN Q).mp huv, hgap⟩
  · rintro ⟨Q, Δ, hnt, hgap⟩ _
    exact ⟨Q, Δ, (hasYangMillsUVScaling_iff_isNonTrivialSeparatedQFT hN Q).mpr hnt, hgap⟩

end CitedClayStatementEquivalence

end TruthMines.YangMillsMassGapBarriers
