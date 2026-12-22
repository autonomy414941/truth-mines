module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.SupersingularPadicLTranscendence.GeneralPrimeCentralInterpolation
public import TruthMines.SupersingularPadicLTranscendence.MahlerPluckerAndDerivations

/-!
# Classical Supersingular Elliptic `p`-Adic `L`-Pairs: Intrinsic Amice–Vélu Uniqueness,
  Algebraic Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`, and Exact Multi-Curve Transcendence
  Degrees `5` (`p ∈ {2, 3}`) and `2` (`p ≥ 5`)

Establishes §§3–4 of the functional transcendence program for classical Amice–Vélu / Vishik
supersingular `p`-adic `L`-functions of modular rational elliptic curves (`0 sorry`):

* `amice_velu_little_o_log_unique`: proves directly on `OpenUnitDiscSeries ℂ_[p]` (without
  Weierstrass preparation) that any open-disc analytic series satisfying `(1 - r) |F|_r → 0` as
  `r → 1⁻` and vanishing on `primRootSet p m ι` for all `m ≥ 0` is identically zero.
* `IsClassicalSupersingularLFunction`, `IsClassicalSupersingularLPair`, and
  `isClassicalSupersingularLFunction_unique`: intrinsic specification and uniqueness of classical
  supersingular `p`-adic `L`-functions purely via Amice–Vélu `o(log_p)` growth and twisted
  Hasse–Weil central values at primitive Dirichlet characters of conductor `p^{c(p) + n + 1}` with
  tame component `η`.
* `single_curve_classical_supersingular_transcendence`: existence, uniqueness, and algebraic
  independence of `(toMero L.1, toMero L.2)` over `BoundedMeromorphicField ℂ_[p]` for every prime
  `p`, every modular rational elliptic curve `W / ℚ` with good supersingular reduction at `p`,
  every tame character `η`, every `ι : ℂ →+* ℂ_[p]`, and every nonzero period `Ω ∈ ℂ`, remaining
  algebraically independent over `ℬ_p(log_p(1 + X))` when `apTrace W p ≠ 0` and dropping to exact
  relative transcendence degree `1` when `apTrace W p = 0`.
* `ClassicalSupersingularField`, `TwoCurveSupersingularField`,
  `relDegree_classicalSupersingularField_le` (under explicit modularity of good supersingular
  curves at `p`), and exact two-curve and multi-curve realizations (`= 5` at `p = 2` via
  `11a1` + `27a1`, `= 5` at `p = 3` via `26b1` + `32a2`, and `= 2` at `p ≥ 5`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology Cardinal
open Filter PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Intrinsic `o(log_p)` Open-Disc Uniqueness (`0 sorry`) -/

section IntrinsicAmiceVeluUniqueness

lemma discOmega_eq_discX_mul_prod_phiStepDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p k : ℕ) :
    discOmega (K := K) p k =
      discX K * ∏ m ∈ Finset.range k, phiStepDisc (K := K) p m := by
  induction k with
  | zero =>
    unfold discOmega
    simp
  | succ k ih =>
    rw [← discOmega_mul_phiStepDisc, ih, Finset.prod_range_succ, mul_assoc]

/-- **Intrinsic `o(log_p)` Uniqueness on `OpenUnitDiscSeries ℂ_[p]`** (`0 sorry`, zero Weierstrass
preparation): any `F ∈ OpenUnitDiscSeries ℂ_[p]` satisfying `IsLittleOLogGrowth F` and vanishing on
`primRootSet p m ι` for all `m ≥ 0` is identically zero. -/
theorem amice_velu_little_o_log_unique {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {F : OpenUnitDiscSeries ℂ_[p]} (hgrowth : IsLittleOLogGrowth F)
    (hvanish : ∀ (m : ℕ) (z : ℂ_[p]) (hz : z ∈ primRootSet p m ι),
      evalDiscHom (mem_primRootSet_norm_lt_one ι hz) F = 0) :
    F = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := padicComplex_norm_p p
  obtain ⟨hinv0, hinv_lt_θ, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinv_lt_θ
  have h0_not_mem : ∀ m : ℕ, (0 : ℂ_[p]) ∉ primRootSet p m ι := by
    intro m hmem
    have hprim := mem_primRootSet_isPrimitiveRoot ι hmem
    rw [add_zero] at hprim
    have h1 : p ^ (m + 1) = 1 := IsPrimitiveRoot.unique hprim IsPrimitiveRoot.one
    have hgt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
    omega
  have hdvd_omega : ∀ k : ℕ,
      ∃ Q : OpenUnitDiscSeries ℂ_[p],
        discX ℂ_[p] * F = discOmega (K := ℂ_[p]) p k * Q := by
    intro k
    let U : Finset ℂ_[p] := (Finset.range k).biUnion fun m ↦ primRootSet p m ι
    let S : Finset ℂ_[p] := insert 0 U
    have h0U : (0 : ℂ_[p]) ∉ U := by
      rw [Finset.mem_biUnion]
      rintro ⟨m, _, hm⟩
      exact h0_not_mem m hm
    have hS_norm : ∀ z ∈ S, ‖z‖ < 1 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · simp
      · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hzU
        exact mem_primRootSet_norm_lt_one ι hm
    have hS_prod :
        (∏ z ∈ S, (discX ℂ_[p] - discC z)) = discOmega (K := ℂ_[p]) p k := by
      dsimp [S]
      rw [Finset.prod_insert h0U, discC_zero, sub_zero]
      have hU_prod :
          (∏ z ∈ U, (discX ℂ_[p] - discC z)) =
            ∏ m ∈ Finset.range k, phiStepDisc (K := ℂ_[p]) p m := by
        dsimp [U]
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun m _ ↦ ?_
          exact (phiStepDisc_eq_prod_primRootSet p m ι).symm
        · intro m₁ _ m₂ _ hne
          exact primRootSet_disjoint ι hne
      rw [hU_prod, ← discOmega_eq_discX_mul_prod_phiStepDisc]
    have hS_vanish : ∀ (z : ℂ_[p]) (hz : z ∈ S),
        evalDiscHom (hS_norm z hz) (discX ℂ_[p] * F) = 0 := by
      intro z hz
      rw [map_mul, evalDiscHom_X]
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · rw [zero_mul]
      · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hzU
        have hev : evalDiscHom (hS_norm z hz) F =
            evalDiscHom (mem_primRootSet_norm_lt_one ι hm) F := rfl
        rw [hev, hvanish m z hm, mul_zero]
    have hdvd := prod_sub_discC_dvd_of_forall_eval_zero S hS_norm (discX ℂ_[p] * F) hS_vanish
    rwa [hS_prod] at hdvd
  let q : ℝ := max ((p : ℝ)⁻¹) (mahlerBaseTheta p ^ (p - 1))
  have hq0 : 0 ≤ q := le_trans hinv0.le (le_max_left _ _)
  have hq1 : q < 1 := by
    refine max_lt (hinv_lt_θ.trans hθ1) ?_
    exact pow_lt_one₀ hθ0.le hθ1 (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hq_tend : Tendsto (fun N : ℕ ↦ q ^ N * mahlerBaseTheta p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (mahlerBaseTheta p)
  have hp2_pos : 0 < ((p : ℝ)⁻¹) ^ 2 := pow_pos hinv0 2
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hq_tend.eventually (ge_mem_nhds hp2_pos))
  have hN₀_omega : discNorm (discOmega (K := ℂ_[p]) p N₀) (mahlerBaseTheta p) ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (discNorm_discOmega_geometric_le hp hp_norm N₀ hθ0 hθ1).trans (hN₀ N₀ le_rfl)
  have hpow_le_one_sub : ∀ m : ℕ,
      ((p : ℝ)⁻¹) ^ m ≤ (1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p m) := by
    intro m
    obtain ⟨hrm0, _, hrm1⟩ := mahlerRadius_bounds hp m
    have h1θ_pos : 0 < 1 - mahlerBaseTheta p := sub_pos.mpr hθ1
    have hgeom : 1 - mahlerBaseTheta p ≤ ((p ^ m : ℕ) : ℝ) * (1 - mahlerRadius p m) := by
      have hself := mahlerRadius_pow_self hp m
      have h1 : 1 - mahlerBaseTheta p =
          (1 - mahlerRadius p m) * ∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i := by
        calc 1 - mahlerBaseTheta p
            = 1 - mahlerRadius p m ^ p ^ m := by rw [← hself]
          _ = (1 - mahlerRadius p m) * ∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i := by
              linear_combination geom_sum_mul (mahlerRadius p m) (p ^ m)
      rw [h1, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hrm1.le)
      calc (∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i)
          ≤ ∑ _i ∈ Finset.range (p ^ m), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hrm0.le hrm1.le
        _ = ((p ^ m : ℕ) : ℝ) := by simp
    have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m
    rw [inv_pow, ← Nat.cast_pow, inv_le_iff_one_le_mul₀' hpm_pos]
    calc (1 : ℝ) = (1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerBaseTheta p) :=
          (inv_mul_cancel₀ h1θ_pos.ne').symm
      _ ≤ (1 - mahlerBaseTheta p)⁻¹ * (((p ^ m : ℕ) : ℝ) * (1 - mahlerRadius p m)) :=
          mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr h1θ_pos.le)
      _ = ((p ^ m : ℕ) : ℝ) * ((1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p m)) := by ring
  have hrad_tend_one : Tendsto (fun m : ℕ ↦ mahlerRadius p m) atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hexp0 : Tendsto (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        have hcongr : (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) = fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m := by
          ext m
          rw [Nat.cast_pow, inv_pow]
        rw [hcongr]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le (hinv_lt_θ.trans hθ1)
      have hrpow : Tendsto (fun m : ℕ ↦ (mahlerBaseTheta p) ^ (((p ^ m : ℕ) : ℝ)⁻¹))
          atTop (𝓝 ((mahlerBaseTheta p) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hθ0.ne').tendsto.comp hexp0
      rw [Real.rpow_zero] at hrpow
      exact hrpow
    · exact Filter.Eventually.of_forall fun m ↦ (mahlerRadius_bounds hp m).2.2
  have hseq_zero :
      Tendsto (fun t : ℕ ↦
        (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
          ((1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))))
        atTop (𝓝 0) := by
    have hshift : (fun t : ℕ ↦ N₀ + t) = fun t : ℕ ↦ t + N₀ := by
      ext t; exact add_comm N₀ t
    have hcomp : Tendsto (fun t : ℕ ↦
        (1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hshift] using
        (hgrowth.comp hrad_tend_one).comp (tendsto_add_atTop_nat N₀)
    simpa using hcomp.const_mul (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹)
  have hbound_each : ∀ t : ℕ,
      (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) ≤
        (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
          ((1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))) := by
    intro t
    let k := N₀ + t
    obtain ⟨Q, hQ⟩ := hdvd_omega k
    obtain ⟨hrk0, hθ_le_rk, hrk1⟩ := mahlerRadius_bounds hp k
    have hnorm_rk := congrArg (fun g ↦ discNorm g (mahlerRadius p k)) hQ
    rw [discNorm_mul _ _ hrk0 hrk1, discNorm_X hrk0 hrk1,
      discNorm_mul _ _ hrk0 hrk1,
      discNorm_discOmega_mahlerRadius hp hp_norm (le_rfl : k ≤ k),
      Nat.sub_self, mahlerRadius_zero] at hnorm_rk
    have hQ_θ_le :
        mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p) ≤ discNorm F (mahlerRadius p k) := by
      calc mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p)
          ≤ mahlerBaseTheta p * discNorm Q (mahlerRadius p k) :=
            mul_le_mul_of_nonneg_left (discNorm_mono Q hθ0 hθ_le_rk hrk1) hθ0.le
        _ = mahlerRadius p k * discNorm F (mahlerRadius p k) := hnorm_rk.symm
        _ ≤ 1 * discNorm F (mahlerRadius p k) :=
            mul_le_mul_of_nonneg_right hrk1.le (discNorm_nonneg F hrk0 hrk1)
        _ = discNorm F (mahlerRadius p k) := one_mul _
    have hnorm_θ := congrArg (fun g ↦ discNorm g (mahlerBaseTheta p)) hQ
    rw [discNorm_mul _ _ hθ0 hθ1, discNorm_X hθ0 hθ1, discNorm_mul _ _ hθ0 hθ1] at hnorm_θ
    have homega_le :
        discNorm (discOmega (K := ℂ_[p]) p k) (mahlerBaseTheta p) ≤
          ((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ k := by
      have hp2 := discNorm_discOmega_phase2_le hp hp_norm hθ0 hθ1 hN₀_omega t
      have hinv_le : ((p : ℝ)⁻¹) ^ (t + 2) ≤ ((p : ℝ)⁻¹) ^ t :=
        pow_le_pow_of_le_one hinv0.le (hinv_lt_θ.trans hθ1).le (by omega)
      have heq : ((p : ℝ)⁻¹) ^ t = ((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ (N₀ + t) := by
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [pow_add, inv_pow, inv_pow]
        field_simp [hp_ne]
      dsimp [k]
      exact (hp2.trans hinv_le).trans_eq heq
    calc (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p)
        = mahlerBaseTheta p * (mahlerBaseTheta p * discNorm F (mahlerBaseTheta p)) := by ring
      _ = discNorm (discOmega (K := ℂ_[p]) p k) (mahlerBaseTheta p) *
            (mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p)) := by
          rw [hnorm_θ]; ring
      _ ≤ (((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ k) * discNorm F (mahlerRadius p k) :=
          mul_le_mul homega_le hQ_θ_le
            (mul_nonneg hθ0.le (discNorm_nonneg Q hθ0 hθ1))
            (mul_nonneg (pow_nonneg (by positivity) N₀) (pow_nonneg hinv0.le k))
      _ ≤ (((p : ℝ) ^ N₀) * ((1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p k))) *
            discNorm F (mahlerRadius p k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow_le_one_sub k) (pow_nonneg (by positivity) N₀))
            (discNorm_nonneg F hrk0 hrk1)
      _ = (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
            ((1 - mahlerRadius p k) * discNorm F (mahlerRadius p k)) := by ring
  have hle_zero : (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hseq_zero (Filter.Eventually.of_forall hbound_each)
  have hge_zero : 0 ≤ (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) :=
    mul_nonneg (pow_nonneg hθ0.le 2) (discNorm_nonneg F hθ0 hθ1)
  have hzero : discNorm F (mahlerBaseTheta p) = 0 :=
    (mul_eq_zero.mp (le_antisymm hle_zero hge_zero)).resolve_left (pow_ne_zero 2 hθ0.ne')
  exact (discNorm_eq_zero_iff F hθ0 hθ1).mp hzero

end IntrinsicAmiceVeluUniqueness

/-! ## Section 2: Classical Supersingular Elliptic `p`-Adic `L`-Pairs, Single-Curve Algebraic
    Independence, and Universal Multi-Curve Upper Bounds -/

section ClassicalEllipticSupersingularStatements

/-- Intrinsic classical Amice–Vélu / Vishik specification of the supersingular `p`-adic `L`-function
`L_p(W, α, η; X) ∈ OpenUnitDiscSeries ℂ_[p]` attached to a rational elliptic curve `W / ℚ`,
tame character `η : TameDelta p →* ℤ_[p]ˣ`, complex-to-`p`-adic embedding `ι : ℂ →+* ℂ_[p]`,
period `Ω : ℂ`, and Frobenius root `α ∈ ℂ_[p]`:
1. `o(log_p)` growth `(1 - r) |F|_r → 0` as `r → 1⁻`;
2. exact interpolation of `(α⁻¹)^{n + 1 + c(p)} ι((p^{c(p) + n + 1} / τ(χ⁻¹)) (L(W, χ̄, 1) / Ω))`
   at `X = ι(χ(1 + p^{c(p)})) - 1` for every `n ≥ 0` and every primitive Dirichlet character `χ`
   modulo `p^{c(p) + n + 1}` with tame component `η`. -/
def IsClassicalSupersingularLFunction (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α : ℂ_[p])
    (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsLittleOLogGrowth F ∧
    ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
      χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
        (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
        ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
          evalDiscHom (wildGen_eval_norm_lt_one p n ι χ) F =
            (α⁻¹) ^ (n + 1 + sprungCExp p) *
              ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω))

/-- Intrinsic classical specification of the pair `(L_α, L_β)` of supersingular `p`-adic
`L`-functions attached to the two Frobenius roots `(α, β)`. -/
def IsClassicalSupersingularLPair (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α β : ℂ_[p])
    (L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsClassicalSupersingularLFunction W p η ι Ω α L.1 ∧
    IsClassicalSupersingularLFunction W p η ι Ω β L.2

/-- Intrinsic uniqueness (`0 sorry`) of any single classical supersingular `p`-adic `L`-function
`F` attached to `(W, p, η, ι, Ω, α)`. -/
theorem isClassicalSupersingularLFunction_unique
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    {η : TameDelta p →* ℤ_[p]ˣ} {ι : ℂ →+* ℂ_[p]} {Ω : ℂ} {α : ℂ_[p]}
    {F₁ F₂ : OpenUnitDiscSeries ℂ_[p]}
    (h₁ : IsClassicalSupersingularLFunction W p η ι Ω α F₁)
    (h₂ : IsClassicalSupersingularLFunction W p η ι Ω α F₂) :
    F₁ = F₂ := by
  have hp : p.Prime := Fact.out
  have hsub_zero : F₁ - F₂ = 0 := by
    refine amice_velu_little_o_log_unique ι (h₁.1.sub h₂.1) fun m z hz ↦ ?_
    let q := p ^ (m + 1)
    have hq_pos : 0 < q := pow_pos hp.pos (m + 1)
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    have hprim_z : IsPrimitiveRoot (1 + z) q := mem_primRootSet_isPrimitiveRoot ι hz
    have hprim_std : IsPrimitiveRoot (ι (ZMod.stdAddChar (1 : ZMod q))) q :=
      (FrickeInterpolation.root_char (1 : ZMod q) isUnit_one).map_of_injective ι.injective
    obtain ⟨k, _, hk_eq⟩ := hprim_std.eq_pow_of_pow_eq_one hprim_z.pow_eq_one
    have hcop : k.Coprime q :=
      (hprim_std.pow_iff_coprime hq_pos k).mp (hk_eq.symm ▸ hprim_z)
    let v : ZMod q := (k : ZMod q)
    have hv_unit : IsUnit v := (ZMod.isUnit_iff_coprime k q).mpr hcop
    have hv_char : ι (ZMod.stdAddChar v) - 1 = z := by
      have hnsmul : v = k • (1 : ZMod q) := by simp [v]
      rw [hnsmul, AddChar.map_nsmul_eq_pow, map_pow, hk_eq]
      ring
    obtain ⟨χ, hmatch⟩ := GaussTwists.exists_match_tame p (m + 1) (tameComplexLift ι η) v
    have hχ_prim : χ.IsPrimitive := hmatch.primitive hv_unit
    have hχ_tame : HasTameComponent p (m + 1) ι η χ :=
      (hasTameComponent_iff_eq_tameComplexLift ι η χ).mpr hmatch.1
    obtain ⟨⟨L_an, hL_an⟩, hev₁⟩ := h₁.2 m χ hχ_prim hχ_tame
    have hev₂ := (h₂.2 m χ hχ_prim hχ_tame).2 L_an hL_an
    have hpt_eq :
        ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (m + 1))))) - 1 = z := by
      rw [hmatch.2, hv_char]
    have heval_congr : ∀ G : OpenUnitDiscSeries ℂ_[p],
        evalDiscHom (mem_primRootSet_norm_lt_one ι hz) G =
          evalDiscHom (wildGen_eval_norm_lt_one p m ι χ) G := by
      intro G
      change (∑' j : ℕ, coeff j G.1 * z ^ j) =
        ∑' j : ℕ, coeff j G.1 * (ι (χ _) - 1) ^ j
      rw [hpt_eq]
    rw [map_sub, heval_congr F₁, heval_congr F₂, hev₁ L_an hL_an, hev₂, sub_self]
  exact sub_eq_zero.mp hsub_zero

/-- Existence and distinctness (`0 sorry`) of the two Frobenius roots `α ≠ β` in `ℂ_[p]` for any
rational elliptic curve `W` with good reduction at `p` (since `a_p(W)^2 < 4 p`). -/
theorem exists_supersingular_frobenius_roots (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hgood : HasGoodReductionAt W p) :
    (∃ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) ∧ α * β = (p : ℂ_[p]) ∧ α ≠ β) ∧
    ∀ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β := by
  have hlt : (apTrace W p) ^ 2 < 4 * (p : ℤ) := apTrace_sq_lt_four_mul_prime W p hgood
  have hdisc_ne : ((apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p])) ≠ 0 := by
    intro h0
    have hcast : (((apTrace W p) ^ 2 - 4 * (p : ℤ) : ℤ) : ℂ_[p]) = 0 := by
      push_cast; exact h0
    have hz : (apTrace W p) ^ 2 - 4 * (p : ℤ) = 0 := Int.cast_eq_zero.mp hcast
    omega
  have hall_ne : ∀ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β := by
    intro α β hsum hprod hEq
    apply hdisc_ne
    rw [← hsum, ← hprod, hEq]
    ring
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare ((apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p]))
  have h2_ne : (2 : ℂ_[p]) ≠ 0 := two_ne_zero
  let α : ℂ_[p] := ((apTrace W p : ℂ_[p]) + δ) / 2
  let β : ℂ_[p] := ((apTrace W p : ℂ_[p]) - δ) / 2
  have hsum : α + β = (apTrace W p : ℂ_[p]) := by
    dsimp [α, β]; field_simp [h2_ne]; ring
  have hprod : α * β = (p : ℂ_[p]) := by
    dsimp [α, β]
    have hsq : δ * δ = (apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p]) := hδ.symm
    field_simp [h2_ne]
    linear_combination -hsq
  exact ⟨⟨α, β, hsum, hprod, hall_ne α β hsum hprod⟩, hall_ne⟩

private lemma toMero_boundedPair_mem {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) :
    toMero (boundedPairFirstDisc hB) ∈ BoundedMeromorphicField ℂ_[p] ∧
    toMero (boundedPairSecondDisc hB) ∈ BoundedMeromorphicField ℂ_[p] := by
  constructor
  · rw [mem_boundedMeromorphicField_iff]
    exact ⟨⟨V.1, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).1⟩⟩, 1, one_ne_zero, by simp [boundedPairFirstDisc, boundedToMeroAlgHom]⟩
  · rw [mem_boundedMeromorphicField_iff]
    exact ⟨⟨V.2, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).2⟩⟩, 1, one_ne_zero, by simp [boundedPairSecondDisc, boundedToMeroAlgHom]⟩

private lemma toMero_boundedPair_ne_zero {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) (hV1 : V.1 ≠ 0) (hV2 : V.2 ≠ 0) :
    toMero (boundedPairFirstDisc hB) ≠ 0 ∧ toMero (boundedPairSecondDisc hB) ≠ 0 := by
  constructor
  · refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    exact hV1 (congrArg Subtype.val h0)
  · refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    exact hV2 (congrArg Subtype.val h0)

private lemma sprungRightMatrix_isUnit_det {p : ℕ} [Fact p.Prime] (a : ℤ)
    {α β : ℂ_[p]} (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    IsUnit (((sprungYtilde ℂ_[p] a) *
      (sprungConstMatrixInv ℂ_[p] p a) ^ sprungCExp p *
      !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow]
  have hdetY : (sprungYtilde ℂ_[p] a).det = 1 := by
    simp [sprungYtilde, Matrix.det_fin_two]
  have hdetC : (sprungConstMatrixInv ℂ_[p] p a).det = (p : ℂ_[p])⁻¹ := by
    simp [sprungConstMatrixInv, Matrix.det_fin_two]
  have hdetE : (!![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det ≠ 0 := by
    have hd : (!![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det = -β⁻¹ + α⁻¹ := by
      simp [Matrix.det_fin_two]
    rw [hd]
    intro h0
    have hinv_eq : α⁻¹ = β⁻¹ := by linear_combination h0
    exact hdiff (inv_injective hinv_eq)
  rw [hdetY, one_mul, hdetC]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne)) hdetE

private lemma adjoinSet_vecMul_invertible_const {p : ℕ} [Fact p.Prime]
    (u : Fin 2 → MeromorphicDiscField ℂ_[p])
    (M : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM : IsUnit M.det)
    (T : Set (MeromorphicDiscField ℂ_[p])) :
    (BoundedMeromorphicField ℂ_[p]).adjoinSet
        ({(u ᵥ* M.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0,
          (u ᵥ* M.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1} ∪ T) =
      (BoundedMeromorphicField ℂ_[p]).adjoinSet ({u 0, u 1} ∪ T) := by
  let B := BoundedMeromorphicField ℂ_[p]
  let ιK := algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p])
  let l := u ᵥ* M.map ιK
  have hscalar_mem : ∀ c : ℂ_[p], ιK c ∈ B := fun c ↦ B.algebraMap_mem c
  have hu_recover : u = l ᵥ* (M⁻¹).map ιK := by
    dsimp [l]
    rw [Matrix.vecMul_vecMul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, Matrix.mul_nonsing_inv M hM, map_one, Matrix.vecMul_one]
  have hlin_mem : ∀ (w : Fin 2 → MeromorphicDiscField ℂ_[p])
      (N : Matrix (Fin 2) (Fin 2) ℂ_[p])
      (E : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p])),
      B ≤ E → w 0 ∈ E → w 1 ∈ E →
      (w ᵥ* N.map ιK) 0 ∈ E ∧ (w ᵥ* N.map ιK) 1 ∈ E := by
    intro w N E hBE hw0 hw1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    exact ⟨add_mem (mul_mem hw0 (hBE (hscalar_mem _))) (mul_mem hw1 (hBE (hscalar_mem _))),
      add_mem (mul_mem hw0 (hBE (hscalar_mem _))) (mul_mem hw1 (hBE (hscalar_mem _)))⟩
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    have hu0 : u 0 ∈ B.adjoinSet ({u 0, u 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    have hu1 : u 1 ∈ B.adjoinSet ({u 0, u 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    obtain ⟨hl0, hl1⟩ := hlin_mem u M _ (IntermediateField.le_adjoinSet B _) hu0 hu1
    intro x hx
    rcases hx with (rfl | rfl) | hxT
    · exact hl0
    · exact hl1
    · exact IntermediateField.subset_adjoinSet B _ (Or.inr hxT)
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    have hl0 : l 0 ∈ B.adjoinSet ({l 0, l 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    have hl1 : l 1 ∈ B.adjoinSet ({l 0, l 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    obtain ⟨hu0, hu1⟩ := hlin_mem l M⁻¹ _ (IntermediateField.le_adjoinSet B _) hl0 hl1
    rw [← hu_recover] at hu0 hu1
    intro x hx
    rcases hx with (rfl | rfl) | hxT
    · exact hu0
    · exact hu1
    · exact IntermediateField.subset_adjoinSet B _ (Or.inr hxT)

private lemma range_pair_eq {α : Type*} (a b : α) :
    Set.range ![a, b] = {a, b} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm),
    fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm)⟩

private lemma range_quad_eq_union {α : Type*} (a b c d : α) :
    Set.range ![a, b, c, d] = ({a, b} : Set α) ∪ {c, d} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (h0 | h1 | h2 | h3)
    · exact Or.inl (Or.inl h0.symm)
    · exact Or.inl (Or.inr h1.symm)
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr h3.symm)
  · rintro ((h0 | h1) | (h2 | h3))
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inl h2.symm))
    · exact Or.inr (Or.inr (Or.inr h3.symm))

private lemma singleCurve_nonzeroTrace_algebraicIndependent
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹)
    (hp23 : p = 2 ∨ p = 3)
    {a : ℤ} (ha_pm : a = (p : ℤ) ∨ a = -(p : ℤ)) (ha : (p : ℤ) ∣ a)
    {v₀ v₁ l₀ l₁ : MeromorphicDiscField ℂ_[p]}
    (hv₀_mem : v₀ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₁_mem : v₁ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₀_ne : v₀ ≠ 0)
    (M_const : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM_unit : IsUnit M_const.det)
    (hl_eq : ![l₀, l₁] =
      (![v₀, v₁] ᵥ* (normLogMatrix ℂ_[p] p a hp hp_norm ha).map toMero) ᵥ*
        M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) :
    AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
      ![l₀, l₁, toMero (padicLogDisc ℂ_[p] hp hp_norm)] := by
  let B := BoundedMeromorphicField ℂ_[p]
  let S_norm := normLogMatrix ℂ_[p] p a hp hp_norm ha
  let u : Fin 2 → MeromorphicDiscField ℂ_[p] := ![v₀, v₁] ᵥ* S_norm.map toMero
  let logM := toMero (padicLogDisc ℂ_[p] hp hp_norm)
  have hai4 := normLogMatrix_entries_algebraicIndependent hp23 ha_pm ha
  have hdeg4 : B.relDegree (B.adjoinSet (Set.range (normLogEntries p a ha))) = 4 := by
    rw [IntermediateField.relDegree_adjoinSet_of_ai hai4]; simp
  let S₀₀ := toMero (S_norm 0 0)
  let S₀₁ := toMero (S_norm 0 1)
  let S₁₀ := toMero (S_norm 1 0)
  let S₁₁ := toMero (S_norm 1 1)
  have hne0 : normLogEntries p a ha 0 = S₀₀ := by simp [normLogEntries, S₀₀, S_norm]
  have hne1 : normLogEntries p a ha 1 = S₀₁ := by simp [normLogEntries, S₀₁, S_norm]
  have hne2 : normLogEntries p a ha 2 = S₁₀ := by simp [normLogEntries, S₁₀, S_norm]
  have hne3 : normLogEntries p a ha 3 = S₁₁ := by simp [normLogEntries, S₁₁, S_norm]
  have hu0_def : u 0 = v₀ * S₀₀ + v₁ * S₁₀ := by
    simp [u, S₀₀, S₁₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu1_def : u 1 = v₀ * S₀₁ + v₁ * S₁₁ := by
    simp [u, S₀₁, S₁₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu0_ne : u 0 ≠ 0 := by
    intro hu0_zero
    let P_lin : MvPolynomial (Fin 4) B :=
      MvPolynomial.C (⟨v₀, hv₀_mem⟩ : B) * MvPolynomial.X 0 +
        MvPolynomial.C (⟨v₁, hv₁_mem⟩ : B) * MvPolynomial.X 2
    have hP_eval : MvPolynomial.aeval (normLogEntries p a ha) P_lin = 0 := by
      dsimp [P_lin]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hne0, hne2]
      change v₀ * S₀₀ + v₁ * S₁₀ = 0
      rw [← hu0_def, hu0_zero]
    have hP0 : P_lin = 0 := (algebraicIndependent_iff.mp hai4) P_lin hP_eval
    have hcoeff := congrArg (MvPolynomial.eval ![(1 : B), 0, 0, 0]) hP0
    dsimp [P_lin] at hcoeff
    have hX0 : (![(1 : B), 0, 0, 0] : Fin 4 → B) 0 = 1 := rfl
    have hX2 : (![(1 : B), 0, 0, 0] : Fin 4 → B) 2 = 0 := rfl
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hX0, hX2, mul_one, mul_zero, add_zero, map_zero] at hcoeff
    exact hv₀_ne (congrArg Subtype.val hcoeff)
  have hX_ne : toMero (discX ℂ_[p]) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    have hc := congrArg (fun q : OpenUnitDiscSeries ℂ_[p] ↦ coeff 1 (q : ℂ_[p]⟦X⟧)) h0
    change coeff 1 (X : ℂ_[p]⟦X⟧) = 0 at hc
    simp at hc
  have hX_mem : toMero (discX ℂ_[p]) ∈ B := toMero_discX_mem_bounded ℂ_[p]
  have hdet_log : toMero (discX ℂ_[p]) * (S₀₀ * S₁₁ - S₀₁ * S₁₀) = logM := by
    have hd := congrArg (toMero (K := ℂ_[p]))
      (discX_mul_det_normLogMatrix_eq_padicLogDisc (K := ℂ_[p]) hp hp_norm ha)
    simpa [S_norm, S₀₀, S₀₁, S₁₀, S₁₁, logM, Matrix.det_fin_two, map_mul, map_sub] using hd
  have hS11_eq : S₁₁ = (u 0)⁻¹ * (u 1 * S₁₀ + v₀ * (toMero (discX ℂ_[p]))⁻¹ * logM) := by
    apply mul_left_cancel₀ hu0_ne
    have hX_inv : (toMero (discX ℂ_[p]))⁻¹ * toMero (discX ℂ_[p]) = 1 := inv_mul_cancel₀ hX_ne
    rw [← mul_assoc, mul_inv_cancel₀ hu0_ne, one_mul, ← hdet_log]
    calc u 0 * S₁₁
        = u 1 * S₁₀ + v₀ * (1 * (S₀₀ * S₁₁ - S₀₁ * S₁₀)) := by rw [hu0_def, hu1_def]; ring
      _ = u 1 * S₁₀ + v₀ * (toMero (discX ℂ_[p]))⁻¹ *
            (toMero (discX ℂ_[p]) * (S₀₀ * S₁₁ - S₀₁ * S₁₀)) := by
          rw [← hX_inv]; ring
  let f4 : Fin 4 → MeromorphicDiscField ℂ_[p] := ![l₀, l₁, logM, S₁₀]
  have hl0_eq : l₀ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0 := by
    simpa [u, S_norm] using congrFun hl_eq 0
  have hl1_eq : l₁ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1 := by
    simpa [u, S_norm] using congrFun hl_eq 1
  have hrange_eq :
      B.adjoinSet (Set.range f4) = B.adjoinSet ({u 0, u 1} ∪ {logM, S₁₀}) := by
    rw [range_quad_eq_union l₀ l₁ logM S₁₀, hl0_eq, hl1_eq]
    exact adjoinSet_vecMul_invertible_const u M_const hM_unit {logM, S₁₀}
  have hle4 : B.adjoinSet (Set.range (normLogEntries p a ha)) ≤ B.adjoinSet (Set.range f4) := by
    rw [hrange_eq, IntermediateField.adjoinSet_le_iff]
    let E4 := B.adjoinSet ({u 0, u 1} ∪ {logM, S₁₀})
    have hBE4 : B ≤ E4 := IntermediateField.le_adjoinSet B _
    have hu0_E : u 0 ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inl (Or.inl rfl))
    have hu1_E : u 1 ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inl (Or.inr rfl))
    have hlog_E : logM ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inr (Or.inl rfl))
    have hS10_E : S₁₀ ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inr (Or.inr rfl))
    have hS11_E : S₁₁ ∈ E4 := by
      rw [hS11_eq]
      exact mul_mem (inv_mem hu0_E) (add_mem (mul_mem hu1_E hS10_E)
        (mul_mem (mul_mem (hBE4 hv₀_mem) (inv_mem (hBE4 hX_mem))) hlog_E))
    have hS00_E : S₀₀ ∈ E4 := by
      have h1 : S₀₀ = v₀⁻¹ * (u 0 - v₁ * S₁₀) := by
        rw [hu0_def]
        have hsub : v₀ * S₀₀ + v₁ * S₁₀ - v₁ * S₁₀ = v₀ * S₀₀ := by ring
        rw [hsub, inv_mul_cancel_left₀ hv₀_ne]
      rw [h1]
      exact mul_mem (inv_mem (hBE4 hv₀_mem)) (sub_mem hu0_E (mul_mem (hBE4 hv₁_mem) hS10_E))
    have hS01_E : S₀₁ ∈ E4 := by
      have h1 : S₀₁ = v₀⁻¹ * (u 1 - v₁ * S₁₁) := by
        rw [hu1_def]
        have hsub : v₀ * S₀₁ + v₁ * S₁₁ - v₁ * S₁₁ = v₀ * S₀₁ := by ring
        rw [hsub, inv_mul_cancel_left₀ hv₀_ne]
      rw [h1]
      exact mul_mem (inv_mem (hBE4 hv₀_mem)) (sub_mem hu1_E (mul_mem (hBE4 hv₁_mem) hS11_E))
    refine ⟨hBE4, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change normLogEntries p a ha 0 ∈ E4; rw [hne0]; exact hS00_E
    · change normLogEntries p a ha 1 ∈ E4; rw [hne1]; exact hS01_E
    · change normLogEntries p a ha 2 ∈ E4; rw [hne2]; exact hS10_E
    · change normLogEntries p a ha 3 ∈ E4; rw [hne3]; exact hS11_E
  have hai_f4 : AlgebraicIndependent B f4 := by
    refine IntermediateField.ai_of_le_relDegree ?_
    calc #(Fin 4) = 4 := by simp
      _ = B.relDegree (B.adjoinSet (Set.range (normLogEntries p a ha))) := hdeg4.symm
      _ ≤ B.relDegree (B.adjoinSet (Set.range f4)) := IntermediateField.relDegree_mono hle4
  have hcomp3 : f4 ∘ Fin.castSucc = ![l₀, l₁, logM] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp3]
  exact hai_f4.comp Fin.castSucc (Fin.castSucc_injective 3)

private lemma singleCurve_zeroTrace_adjoinSet_eq
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹)
    {a : ℤ} (hA0 : a = 0) (ha : (p : ℤ) ∣ a)
    {v₀ v₁ l₀ l₁ : MeromorphicDiscField ℂ_[p]}
    (hv₀_mem : v₀ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₁_mem : v₁ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₀_ne : v₀ ≠ 0) (hv₁_ne : v₁ ≠ 0)
    (M_const : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM_unit : IsUnit M_const.det)
    (hl_eq : ![l₀, l₁] =
      (![v₀, v₁] ᵥ* (normLogMatrix ℂ_[p] p a hp hp_norm ha).map toMero) ᵥ*
        M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) :
    (BoundedMeromorphicField ℂ_[p]).adjoinSet {l₀, l₁} =
      (BoundedMeromorphicField ℂ_[p]).adjoinSet
        {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)} := by
  let B := BoundedMeromorphicField ℂ_[p]
  let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
  let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
  let S_norm := normLogMatrix ℂ_[p] p a hp hp_norm ha
  let u : Fin 2 → MeromorphicDiscField ℂ_[p] := ![v₀, v₁] ᵥ* S_norm.map toMero
  have hS0 : S_norm = !![pollackPlusHalfLog ℂ_[p] p hp hp_norm, 0;
      0, pollackMinusHalfLog ℂ_[p] p hp hp_norm] := by
    dsimp [S_norm]
    subst hA0
    exact normLogMatrix_zero_trace hp hp_norm
  have hu0_eq : u 0 = v₀ * s₁ := by
    simp [u, hS0, s₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu1_eq : u 1 = v₁ * s₂ := by
    simp [u, hS0, s₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hl0_eq : l₀ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0 := by
    simpa [u, S_norm] using congrFun hl_eq 0
  have hl1_eq : l₁ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1 := by
    simpa [u, S_norm] using congrFun hl_eq 1
  have hstep1 : B.adjoinSet {l₀, l₁} = B.adjoinSet {u 0, u 1} := by
    have h1 := adjoinSet_vecMul_invertible_const u M_const hM_unit ∅
    rw [← hl0_eq, ← hl1_eq] at h1
    simpa using h1
  rw [hstep1]
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    intro x hx
    rcases hx with rfl | hx1
    · rw [hu0_eq]
      exact mul_mem (IntermediateField.le_adjoinSet B _ hv₀_mem)
        (IntermediateField.subset_adjoinSet B _ (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp hx1, hu1_eq]
      exact mul_mem (IntermediateField.le_adjoinSet B _ hv₁_mem)
        (IntermediateField.subset_adjoinSet B _ (Or.inr rfl))
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    intro x hx
    rcases hx with rfl | hx1
    · have hs1 : s₁ = v₀⁻¹ * u 0 := by rw [hu0_eq, inv_mul_cancel_left₀ hv₀_ne]
      change s₁ ∈ B.adjoinSet {u 0, u 1}
      rw [hs1]
      exact mul_mem (inv_mem (IntermediateField.le_adjoinSet B _ hv₀_mem))
        (IntermediateField.subset_adjoinSet B _ (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp hx1]
      have hs2 : s₂ = v₁⁻¹ * u 1 := by rw [hu1_eq, inv_mul_cancel_left₀ hv₁_ne]
      change s₂ ∈ B.adjoinSet {u 0, u 1}
      rw [hs2]
      exact mul_mem (inv_mem (IntermediateField.le_adjoinSet B _ hv₁_mem))
        (IntermediateField.subset_adjoinSet B _ (Or.inr rfl))

/-- **Single-Curve Classical Supersingular `p`-Adic `L`-Pair Existence, Uniqueness, and Algebraic
Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`**:
for every prime `p`, every modular rational elliptic curve `W / ℚ` with good supersingular
reduction at `p`, every tame character `η : TameDelta p →* ℤ_[p]ˣ`, every embedding
`ι : ℂ →+* ℂ_[p]`, every nonzero period `Ω ∈ ℂ` (`Ω ≠ 0`), and the two Frobenius roots `α, β ∈ ℂ_[p]`
(`α + β = apTrace W p`, `α * β = p`), there exists a unique open-disc analytic pair `L = (L_α, L_β)`
satisfying `IsClassicalSupersingularLPair W p η ι Ω α β L`; moreover:
1. `(toMero L.1, toMero L.2)` are algebraically independent over `BoundedMeromorphicField ℂ_[p]`;
2. when `apTrace W p ≠ 0`, `(toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] ...))` are
   algebraically independent over `BoundedMeromorphicField ℂ_[p]` (so `(L_α, L_β)` remain
   algebraically independent over `ℬ_p(log_p(1 + X))`);
3. when `apTrace W p = 0`, `ℬ_p(log_p(1 + X))(L_α, L_β)` has exact transcendence degree `1` over
   `ℬ_p(log_p(1 + X))`. -/
theorem single_curve_classical_supersingular_transcendence
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    (hmod : HasModularFormAwayFrom W p)
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {Ω : ℂ} (hΩ : Ω ≠ 0)
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p])) (hprod : α * β = (p : ℂ_[p])) :
    ∃ L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p],
      IsClassicalSupersingularLPair W p η ι Ω α β L ∧
      (∀ L', IsClassicalSupersingularLPair W p η ι Ω α β L' → L' = L) ∧
      AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) ![toMero L.1, toMero L.2] ∧
      (apTrace W p ≠ 0 →
        AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
          ![toMero L.1, toMero L.2,
            toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))]) ∧
      (apTrace W p = 0 →
        let Blog := (BoundedMeromorphicField ℂ_[p]).adjoinSet
          {toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))}
        Blog.relDegree (Blog.adjoinSet {toMero L.1, toMero L.2}) = 1) := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  have hdiff : α ≠ β := (exists_supersingular_frobenius_roots W p hss.1).2 α β hsum hprod
  obtain ⟨V, hB, hV1, hV2, hinterp⟩ :=
    general_central_interpolation hss hmod η ι hΩ hsum hprod hdiff
  let S_log := sprungLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 α β
  let L_vec : Fin 2 → OpenUnitDiscSeries ℂ_[p] :=
    ![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ* S_log
  let L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p] := (L_vec 0, L_vec 1)
  have hLPair : IsClassicalSupersingularLPair W p η ι Ω α β L := by
    have hvec_eval : ∀ (n : ℕ)
        (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
        let hs := wildGen_eval_norm_lt_one p n ι χ
        ![evalDiscHom hs L.1, evalDiscHom hs L.2] =
          ![evalDiscHom hs (boundedPairFirstDisc hB),
              evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
            S_log.map (evalDiscHom hs) := by
      intro n χ hs
      ext j
      fin_cases j <;>
        simp [L, L_vec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    constructor
    · refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 0,
        fun n χ hχ htame ↦ ?_⟩
      obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
      refine ⟨hex, fun L_an hL_an ↦ ?_⟩
      simpa using congrFun ((hvec_eval n χ).trans (hall L_an hL_an)) 0
    · refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 1,
        fun n χ hχ htame ↦ ?_⟩
      obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
      refine ⟨hex, fun L_an hL_an ↦ ?_⟩
      simpa using congrFun ((hvec_eval n χ).trans (hall L_an hL_an)) 1
  have hL_uniq : ∀ L', IsClassicalSupersingularLPair W p η ι Ω α β L' → L' = L := by
    intro L' hL'
    exact Prod.ext (isClassicalSupersingularLFunction_unique hL'.1 hLPair.1)
      (isClassicalSupersingularLFunction_unique hL'.2 hLPair.2)
  obtain ⟨hv₀_mem, hv₁_mem⟩ := toMero_boundedPair_mem hB
  obtain ⟨hv₀_ne, hv₁_ne⟩ := toMero_boundedPair_ne_zero hB hV1 hV2
  let M_const : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
    (sprungYtilde ℂ_[p] (apTrace W p)) *
      (sprungConstMatrixInv ℂ_[p] p (apTrace W p)) ^ sprungCExp p *
      !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]
  have hM_unit : IsUnit M_const.det :=
    sprungRightMatrix_isUnit_det (apTrace W p) hprod hdiff
  have hl_eq :
      ![toMero L.1, toMero L.2] =
        (![toMero (boundedPairFirstDisc hB), toMero (boundedPairSecondDisc hB)] ᵥ*
          (normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2).map toMero) ᵥ*
          M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p])) := by
    have htoMero_C : ∀ c : ℂ_[p],
        toMero (discC c) = algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]) c := fun c ↦
      (IsScalarTower.algebraMap_apply ℂ_[p] (OpenUnitDiscSeries ℂ_[p])
        (MeromorphicDiscField ℂ_[p]) c).symm
    ext j
    fin_cases j <;>
      simp [L, L_vec, S_log, sprungLogMatrix, M_const,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, htoMero_C] <;>
      ring
  have hcase_nz : apTrace W p ≠ 0 →
      AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
        ![toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] hp hp_norm)] := by
    intro hA_ne
    have hclass := nonzero_supersingular_trace_classification W p hss hA_ne
    have hp23 : p = 2 ∨ p = 3 := by
      rcases hclass with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have ha_pm : apTrace W p = (p : ℤ) ∨ apTrace W p = -(p : ℤ) := by
      rcases hclass with ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact h2
      · exact h3
    exact singleCurve_nonzeroTrace_algebraicIndependent hp hp_norm hp23 ha_pm hss.2
      hv₀_mem hv₁_mem hv₀_ne M_const hM_unit hl_eq
  have hcase_zero_adjoin : apTrace W p = 0 →
      (BoundedMeromorphicField ℂ_[p]).adjoinSet {toMero L.1, toMero L.2} =
        (BoundedMeromorphicField ℂ_[p]).adjoinSet
          {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
            toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)} :=
    fun hA0 ↦ singleCurve_zeroTrace_adjoinSet_eq hp hp_norm hA0 hss.2
      hv₀_mem hv₁_mem hv₀_ne hv₁_ne M_const hM_unit hl_eq
  have hai_pair : AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) ![toMero L.1, toMero L.2] := by
    by_cases hA : apTrace W p = 0
    · refine IntermediateField.ai_of_le_relDegree ?_
      rw [range_pair_eq (toMero L.1) (toMero L.2), hcase_zero_adjoin hA,
        relDegree_pollackHalfLogs_eq_two p]
      simp
    · have hcomp2 :
          ![toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] hp hp_norm)] ∘ Fin.castSucc =
            ![toMero L.1, toMero L.2] := by
        ext i; fin_cases i <;> rfl
      rw [← hcomp2]
      exact (hcase_nz hA).comp Fin.castSucc (Fin.castSucc_injective 2)
  have hcase_zero_deg : apTrace W p = 0 →
      let Blog := (BoundedMeromorphicField ℂ_[p]).adjoinSet
        {toMero (padicLogDisc ℂ_[p] hp hp_norm)}
      Blog.relDegree (Blog.adjoinSet {toMero L.1, toMero L.2}) = 1 := by
    intro hA0 Blog
    let B := BoundedMeromorphicField ℂ_[p]
    let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
    let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
    have hB_eq := hcase_zero_adjoin hA0
    have hBlog_adjoin_eq : Blog.adjoinSet {toMero L.1, toMero L.2} = Blog.adjoinSet {s₁, s₂} := by
      have hB_le_Blog : B ≤ Blog := IntermediateField.le_adjoinSet B _
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoinSet_le_iff]
        refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
        have hsub : {toMero L.1, toMero L.2} ⊆ (B.adjoinSet {s₁, s₂} : Set _) :=
          hB_eq ▸ IntermediateField.subset_adjoinSet B _
        have hfield_le : B.adjoinSet {s₁, s₂} ≤ Blog.adjoinSet {s₁, s₂} := by
          rw [IntermediateField.adjoinSet_le_iff]
          exact ⟨hB_le_Blog.trans (IntermediateField.le_adjoinSet Blog _),
            IntermediateField.subset_adjoinSet Blog _⟩
        exact hsub.trans hfield_le
      · rw [IntermediateField.adjoinSet_le_iff]
        refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
        have hsub : {s₁, s₂} ⊆ (B.adjoinSet {toMero L.1, toMero L.2} : Set _) :=
          hB_eq.symm ▸ IntermediateField.subset_adjoinSet B _
        have hfield_le : B.adjoinSet {toMero L.1, toMero L.2} ≤
            Blog.adjoinSet {toMero L.1, toMero L.2} := by
          rw [IntermediateField.adjoinSet_le_iff]
          exact ⟨hB_le_Blog.trans (IntermediateField.le_adjoinSet Blog _),
            IntermediateField.subset_adjoinSet Blog _⟩
        exact hsub.trans hfield_le
    rw [hBlog_adjoin_eq]
    exact relDegree_pollackHalfLogs_over_padicLog_eq_one p
  exact ⟨L, hLPair, hL_uniq, hai_pair, hcase_nz, hcase_zero_deg⟩

/-- The set of all classical supersingular elliptic `p`-adic `L`-functions (in
`MeromorphicDiscField ℂ_[p]`) across all rational elliptic curves `W / ℚ` with good supersingular
reduction at `p`, all tame characters `η`, all nonzero periods `Ω`, and all Frobenius roots `α`
(with no modularity hypothesis baked into the set). -/
def classicalSupersingularSet (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    Set (MeromorphicDiscField ℂ_[p]) :=
  { x | ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic)
      (_ : HasGoodSupersingularReductionAt W p)
      (η : TameDelta p →* ℤ_[p]ˣ) (Ω : ℂ) (_ : Ω ≠ 0)
      (α β : ℂ_[p]) (_ : α + β = (apTrace W p : ℂ_[p])) (_ : α * β = (p : ℂ_[p]))
      (F : OpenUnitDiscSeries ℂ_[p]),
      IsClassicalSupersingularLFunction W p η ι Ω α F ∧ x = toMero F }

/-- The multi-curve classical supersingular elliptic `p`-adic `L`-field `ℱ_p(ι)` obtained by
adjoining `classicalSupersingularSet p ι` to `BoundedMeromorphicField ℂ_[p]`. -/
def ClassicalSupersingularField (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]) :=
  (BoundedMeromorphicField ℂ_[p]).adjoinSet (classicalSupersingularSet p ι)

/-- The restricted classical supersingular elliptic `p`-adic `L`-set generated over `(W₁, W₂)`
alone (with no modularity hypothesis baked into the set). -/
def twoCurveSupersingularSet (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) : Set (MeromorphicDiscField ℂ_[p]) :=
  { x | ∃ (W : WeierstrassCurve ℚ) (_ : W = W₁ ∨ W = W₂) (_ : W.IsElliptic)
      (_ : HasGoodSupersingularReductionAt W p)
      (η : TameDelta p →* ℤ_[p]ˣ) (Ω : ℂ) (_ : Ω ≠ 0)
      (α β : ℂ_[p]) (_ : α + β = (apTrace W p : ℂ_[p])) (_ : α * β = (p : ℂ_[p]))
      (F : OpenUnitDiscSeries ℂ_[p]),
      IsClassicalSupersingularLFunction W p η ι Ω α F ∧ x = toMero F }

/-- The restricted classical supersingular elliptic `p`-adic `L`-field generated over
`BoundedMeromorphicField ℂ_[p]` strictly by the two named curves `W₁` and `W₂`. -/
def TwoCurveSupersingularField (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]) :=
  (BoundedMeromorphicField ℂ_[p]).adjoinSet (twoCurveSupersingularSet W₁ W₂ p ι)

private lemma classicalSupersingularLFunction_mem_span
    {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hss : HasGoodSupersingularReductionAt W p)
    (hmod : HasModularFormAwayFrom W p)
    {η : TameDelta p →* ℤ_[p]ˣ} {Ω : ℂ} (hΩ : Ω ≠ 0)
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p])) (hprod : α * β = (p : ℂ_[p]))
    {F : OpenUnitDiscSeries ℂ_[p]} (hF : IsClassicalSupersingularLFunction W p η ι Ω α F)
    (E : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]))
    (hBE : BoundedMeromorphicField ℂ_[p] ≤ E)
    (hS_mem : ∀ i j : Fin 2,
      toMero (normLogMatrix ℂ_[p] p (apTrace W p)
        (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 i j) ∈ E) :
    toMero F ∈ E := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  have hdiff : α ≠ β := (exists_supersingular_frobenius_roots W p hss.1).2 α β hsum hprod
  obtain ⟨V, hB, _, _, hinterp⟩ :=
    general_central_interpolation hss hmod η ι hΩ hsum hprod hdiff
  let S_log := sprungLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 α β
  let F₀ : OpenUnitDiscSeries ℂ_[p] :=
    (![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ* S_log) 0
  have hF₀ : IsClassicalSupersingularLFunction W p η ι Ω α F₀ := by
    refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 0,
      fun n χ hχ htame ↦ ?_⟩
    obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
    refine ⟨hex, fun L_an hL_an ↦ ?_⟩
    have h0 := congrFun (hall L_an hL_an) 0
    simpa [F₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0
  rw [isClassicalSupersingularLFunction_unique hF hF₀]
  obtain ⟨hv₀_mem, hv₁_mem⟩ := toMero_boundedPair_mem hB
  have hC_mem : ∀ c : ℂ_[p], toMero (discC c) ∈ E := fun c ↦ hBE ((BoundedMeromorphicField ℂ_[p]).algebraMap_mem c)
  dsimp [F₀, S_log, sprungLogMatrix]
  simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    map_add, map_mul]
  exact add_mem
    (mul_mem (hBE hv₀_mem)
      (add_mem (mul_mem (hS_mem 0 0) (hC_mem _)) (mul_mem (hS_mem 0 1) (hC_mem _))))
    (mul_mem (hBE hv₁_mem)
      (add_mem (mul_mem (hS_mem 1 0) (hC_mem _)) (mul_mem (hS_mem 1 1) (hC_mem _))))

private lemma normLogMatrix_entry_mem_sixLogSpan
    {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hss : HasGoodSupersingularReductionAt W p) (i j : Fin 2) :
    toMero (normLogMatrix ℂ_[p] p (apTrace W p)
      (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 i j) ∈
      (BoundedMeromorphicField ℂ_[p]).adjoinSet
        (Set.range (sixLogEntries p (p : ℤ) (dvd_refl (p : ℤ)))) := by
  let B := BoundedMeromorphicField ℂ_[p]
  let F₅ := B.adjoinSet (Set.range (sixLogEntries p (p : ℤ) (dvd_refl (p : ℤ))))
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  by_cases hA0 : apTrace W p = 0
  · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
        normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) := by congr 1
    rw [hcongr, normLogMatrix_zero_trace]
    fin_cases i <;> fin_cases j
    · exact IntermediateField.subset_adjoinSet B _ ⟨4, rfl⟩
    · simp
    · simp
    · exact IntermediateField.subset_adjoinSet B _ ⟨5, rfl⟩
  · have ha_pm : apTrace W p = (p : ℤ) ∨ apTrace W p = -(p : ℤ) := by
      rcases nonzero_supersingular_trace_classification W p hss hA0 with ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact h2
      · exact h3
    rcases ha_pm with hpos | hneg
    · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
          normLogMatrix ℂ_[p] p (p : ℤ) hp hp_norm (dvd_refl _) := by congr 1
      rw [hcongr]
      fin_cases i <;> fin_cases j
      · exact IntermediateField.subset_adjoinSet B _ ⟨0, rfl⟩
      · exact IntermediateField.subset_adjoinSet B _ ⟨1, rfl⟩
      · exact IntermediateField.subset_adjoinSet B _ ⟨2, rfl⟩
      · exact IntermediateField.subset_adjoinSet B _ ⟨3, rfl⟩
    · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
          normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm (dvd_neg.mpr (dvd_refl (p : ℤ))) := by
        congr 1
      rw [hcongr]
      have hneg_mat := normLogMatrix_neg_trace (K := ℂ_[p]) hp hp_norm (dvd_refl (p : ℤ))
      let Sp := normLogMatrix ℂ_[p] p (p : ℤ) hp hp_norm (dvd_refl (p : ℤ))
      have he00 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
          (dvd_neg.mpr (dvd_refl (p : ℤ))) 0 0 = Sp 0 0 := by
        rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]
      have he01 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
          (dvd_neg.mpr (dvd_refl (p : ℤ))) 0 1 = -Sp 0 1 := by
        rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
      have he10 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
          (dvd_neg.mpr (dvd_refl (p : ℤ))) 1 0 = -Sp 1 0 := by
        rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
      have he11 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
          (dvd_neg.mpr (dvd_refl (p : ℤ))) 1 1 = Sp 1 1 := by
        rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
      fin_cases i <;> fin_cases j
      · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 0 0) ∈ F₅
        rw [he00]; exact IntermediateField.subset_adjoinSet B _ ⟨0, rfl⟩
      · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 0 1) ∈ F₅
        rw [he01, map_neg]; exact neg_mem (IntermediateField.subset_adjoinSet B _ ⟨1, rfl⟩)
      · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 1 0) ∈ F₅
        rw [he10, map_neg]; exact neg_mem (IntermediateField.subset_adjoinSet B _ ⟨2, rfl⟩)
      · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 1 1) ∈ F₅
        rw [he11]; exact IntermediateField.subset_adjoinSet B _ ⟨3, rfl⟩

private lemma relDegree_twoCurveSupersingularField_le_five
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) (ι : ℂ →+* ℂ_[p])
    (hmod₁ : HasModularFormAwayFrom W₁ p) (hmod₂ : HasModularFormAwayFrom W₂ p) :
    (BoundedMeromorphicField ℂ_[p]).relDegree (TwoCurveSupersingularField W₁ W₂ p ι) ≤ 5 := by
  let B := BoundedMeromorphicField ℂ_[p]
  let F₅ := B.adjoinSet (Set.range (sixLogEntries p (p : ℤ) (dvd_refl (p : ℤ))))
  have hle : TwoCurveSupersingularField W₁ W₂ p ι ≤ F₅ := by
    rw [TwoCurveSupersingularField, IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    rintro x ⟨W, hW_eq, hEll, hss, η, Ω, hΩ, α, β, hsum, hprod, F, hF, rfl⟩
    let _ : W.IsElliptic := hEll
    have hmod : HasModularFormAwayFrom W p := by
      rcases hW_eq with rfl | rfl
      · exact hmod₁
      · exact hmod₂
    exact classicalSupersingularLFunction_mem_span hss hmod hΩ hsum hprod hF F₅
      (IntermediateField.le_adjoinSet B _) (normLogMatrix_entry_mem_sixLogSpan W hss)
  calc B.relDegree (TwoCurveSupersingularField W₁ W₂ p ι)
      ≤ B.relDegree F₅ := IntermediateField.relDegree_mono hle
    _ = 5 := relDegree_sixLogEntries_eq_five hp23 (Or.inl rfl) (dvd_refl _)

/-- **Multi-Curve Transcendence Upper Bound (under explicit modularity of good supersingular
curves at `p`)**:
for every prime `p` and embedding `ι : ℂ →+* ℂ_[p]`, assuming every rational elliptic curve `W / ℚ`
with good supersingular reduction at `p` satisfies `HasModularFormAwayFrom W p`, the multi-curve
field `ClassicalSupersingularField p ι` has transcendence degree at most `5` over
`BoundedMeromorphicField ℂ_[p]` when `p ∈ {2, 3}`, and at most `2` when `p ≥ 5`. -/
theorem relDegree_classicalSupersingularField_le
    (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (hmod_all : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      HasGoodSupersingularReductionAt W p → HasModularFormAwayFrom W p) :
    let B := BoundedMeromorphicField ℂ_[p]
    ((p = 2 ∨ p = 3) → B.relDegree (ClassicalSupersingularField p ι) ≤ 5) ∧
    (5 ≤ p → B.relDegree (ClassicalSupersingularField p ι) ≤ 2) := by
  intro B
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  constructor
  · intro hp23
    let F₅ := B.adjoinSet (Set.range (sixLogEntries p (p : ℤ) (dvd_refl (p : ℤ))))
    have hle : ClassicalSupersingularField p ι ≤ F₅ := by
      rw [ClassicalSupersingularField, IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
      rintro x ⟨W, hEll, hss, η, Ω, hΩ, α, β, hsum, hprod, F, hF, rfl⟩
      let _ : W.IsElliptic := hEll
      exact classicalSupersingularLFunction_mem_span hss (hmod_all W hss) hΩ hsum hprod hF F₅
        (IntermediateField.le_adjoinSet B _) (normLogMatrix_entry_mem_sixLogSpan W hss)
    calc B.relDegree (ClassicalSupersingularField p ι)
        ≤ B.relDegree F₅ := IntermediateField.relDegree_mono hle
      _ = 5 := relDegree_sixLogEntries_eq_five hp23 (Or.inl rfl) (dvd_refl _)
  · intro hp5
    let F₂ := B.adjoinSet {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
      toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}
    have hle : ClassicalSupersingularField p ι ≤ F₂ := by
      rw [ClassicalSupersingularField, IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
      rintro x ⟨W, hEll, hss, η, Ω, hΩ, α, β, hsum, hprod, F, hF, rfl⟩
      let _ : W.IsElliptic := hEll
      refine classicalSupersingularLFunction_mem_span hss (hmod_all W hss) hΩ hsum hprod hF F₂
        (IntermediateField.le_adjoinSet B _) fun i j ↦ ?_
      have hA0 : apTrace W p = 0 := by
        by_contra hne
        rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩ <;>
          omega
      have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
          normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) := by congr 1
      rw [hcongr, normLogMatrix_zero_trace]
      fin_cases i <;> fin_cases j
      · exact IntermediateField.subset_adjoinSet B _ (by simp)
      · simp
      · simp
      · exact IntermediateField.subset_adjoinSet B _ (by simp)
    calc B.relDegree (ClassicalSupersingularField p ι)
        ≤ B.relDegree F₂ := IntermediateField.relDegree_mono hle
      _ = 2 := relDegree_pollackHalfLogs_eq_two p

/-! ## Section 3: Explicit Integral Curve Reduction, `p ≥ 5` Exact Degree `2`, and Concrete
    Multi-Curve Realizations at `p = 2` (`11a1 + 27a1`) and `p = 3` (`26b1 + 32a2`) -/

/-- Cremona curve `11a1` (`y² + y = x³ - x² - 10 x - 20`, conductor `11`, `a₂ = -2`). -/
def curve11a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

/-- Cremona curve `27a1` (`y² + y = x³ - 7`, conductor `27`, CM by `ℤ[(1 + √-3)/2]`, `a₂ = 0`). -/
def curve27a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := -7 }

/-- Cremona curve `26b1` (`y² + x y + y = x³ - x² - 3 x + 3`, conductor `26`, `a₃ = -3`). -/
def curve26b1 : WeierstrassCurve ℚ :=
  { a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -3, a₆ := 3 }

/-- Cremona curve `32a2` (LMFDB `32.a3`, `y² = x³ - x`, conductor `32`, discriminant `64`,
CM by `ℤ[i]`, `a₃ = 0`). -/
def curve32a2 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

lemma isElliptic_curve11a1 : curve11a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve27a1 : curve27a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve27a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve32a2 : curve32a2.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve32a2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve26b1 : curve26b1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve26b1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

attribute [instance] isElliptic_curve11a1 isElliptic_curve27a1
  isElliptic_curve26b1 isElliptic_curve32a2

private lemma padicValuation_intCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ m) :
    ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (m : ℚ_[p]) = 1 := by
  have hu_mod : ((m : ZMod p) : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hres_ne : IsLocalRing.residue ℤ_[p] (m : ℤ_[p]) ≠ 0 := by
    intro h0
    apply hu_mod
    have hm := congrArg PadicInt.residueField h0
    simpa using hm
  have hunit : IsUnit (m : ℤ_[p]) := by
    by_contra hnu
    exact hres_ne ((IsLocalRing.residue_eq_zero_iff _).mpr hnu)
  have hmem : algebraMap ℤ_[p] ℚ_[p] (m : ℤ_[p]) ∈
      (IsUnit.submonoid ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) :=
    ⟨(m : ℤ_[p]), hunit, rfl⟩
  rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
  simpa using hmem

/-- Constructively decidable affine Weierstrass equation over `ZMod p` for an integral model
`W_Z : WeierstrassCurve ℤ`. -/
def zmodWeierstrassEq (W_Z : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : Prop :=
  xy.2 ^ 2 + (W_Z.a₁ : ZMod p) * xy.1 * xy.2 + (W_Z.a₃ : ZMod p) * xy.2 =
    xy.1 ^ 3 + (W_Z.a₂ : ZMod p) * xy.1 ^ 2 + (W_Z.a₄ : ZMod p) * xy.1 + (W_Z.a₆ : ZMod p)

instance instDecidablePredZmodWeierstrassEq (W_Z : WeierstrassCurve ℤ) (p : ℕ) :
    DecidablePred (zmodWeierstrassEq W_Z p) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

lemma integralCurve_goodReduction_and_apTrace (W_Z : WeierstrassCurve ℤ)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hW : W = W_Z.map (Int.castRingHom ℚ))
    (p : ℕ) [Fact p.Prime] (hndvd : ¬ (p : ℤ) ∣ W_Z.Δ) :
    HasGoodReductionAt W p ∧
    apTrace W p =
      (p : ℤ) -
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter (zmodWeierstrassEq W_Z p)).card : ℤ) := by
  let W_Zp : WeierstrassCurve ℤ_[p] := W_Z.map (Int.castRingHom ℤ_[p])
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  have hbc : W_Zp.baseChange ℚ_[p] = W_p := by
    dsimp [W_Zp, W_p]
    rw [hW]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hInt_Wp : W_p.IsIntegral ℤ_[p] := ⟨W_Zp, hbc.symm⟩
  let _ : W_p.IsIntegral ℤ_[p] := hInt_Wp
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have hΔ_eq : W_p.Δ = (W_Z.Δ : ℚ_[p]) := by
    dsimp [W_p]; rw [hW]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hvΔ : v W_p.Δ = 1 := by
    rw [hΔ_eq]
    exact padicValuation_intCast_eq_one_of_not_dvd hndvd
  have hΔ_ne : W_p.Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hvΔ
    exact zero_ne_one hvΔ
  have hMin_Wp : W_p.IsMinimal ℤ_[p] := by
    rw [WeierstrassCurve.isMinimal_iff]
    refine ⟨by dsimp only; rw [one_smul]; exact hInt_Wp, fun C hIntC _ ↦ ?_⟩
    dsimp only at hIntC ⊢
    rw [one_smul, ← Subtype.coe_le_coe,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • W_p),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_p, hvΔ]
    obtain ⟨I_C, hI_C⟩ := hIntC
    have hIM_C : algebraMap ℤ_[p] ℚ_[p] I_C.Δ = (C • W_p).Δ := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
        (congrArg WeierstrassCurve.Δ hI_C).symm
    rw [← hIM_C, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  let _ : W_p.IsMinimal ℤ_[p] := hMin_Wp
  have hgood_Wp : W_p.HasGoodReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    exact ⟨hMin_Wp, hvΔ⟩
  let C₀ := (W_p.exists_isMinimal ℤ_[p]).choose
  have hmin_def : C₀ • W_p = W_p.minimal ℤ_[p] := rfl
  obtain ⟨CR, hCR⟩ :=
    RationalEuler.dvr_exists_integral_variableChange_of_isMinimal ℤ_[p] hΔ_ne hmin_def
  have hCR_smul : CR.baseChange ℚ_[p] • W_p = W_p.minimal ℤ_[p] := by
    rw [hCR]; exact hmin_def
  obtain ⟨hcard_min, hgood_min, _, _⟩ :=
    RationalEuler.dvr_reduction_and_classes_of_integral_variableChange ℤ_[p] CR hCR_smul
  have hgoodAt : HasGoodReductionAt W p := hgood_min.mpr hgood_Wp
  refine ⟨hgoodAt, ?_⟩
  unfold apTrace
  change (p : ℤ) + 1 - (Nat.card ((W_p.minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ) = _
  rw [hcard_min]
  have hIM_eq : W_p.integralModel ℤ_[p] = W_Zp := by
    ext
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₁ = (W_Zp.baseChange ℚ_[p]).a₁
      rw [WeierstrassCurve.integralModel_a₁_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₂ = (W_Zp.baseChange ℚ_[p]).a₂
      rw [WeierstrassCurve.integralModel_a₂_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₃ = (W_Zp.baseChange ℚ_[p]).a₃
      rw [WeierstrassCurve.integralModel_a₃_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₄ = (W_Zp.baseChange ℚ_[p]).a₄
      rw [WeierstrassCurve.integralModel_a₄_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₆ = (W_Zp.baseChange ℚ_[p]).a₆
      rw [WeierstrassCurve.integralModel_a₆_eq, hbc]
  let W_res := W_p.reduction ℤ_[p]
  let W_Fp := W_Z.map (Int.castRingHom (ZMod p))
  have hred_map : W_res.map PadicInt.residueField.toRingHom = W_Fp := by
    dsimp [W_res, W_Fp]
    unfold WeierstrassCurve.reduction
    rw [hIM_eq]
    dsimp [W_Zp]
    ext <;> simp [WeierstrassCurve.map]
  have hEll_res : W_res.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ_ne_mod : W_Fp.Δ ≠ 0 := by
      dsimp [W_Fp]
      rw [WeierstrassCurve.map_Δ, Int.coe_castRingHom]
      intro h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W_Z.Δ p).mp h0)
    have hmap_Δ : PadicInt.residueField W_res.Δ = W_Fp.Δ := by
      rw [← hred_map, WeierstrassCurve.map_Δ]; rfl
    have hne_res : W_res.Δ ≠ 0 := fun h0 ↦ hΔ_ne_mod (by rw [← hmap_Δ, h0, map_zero])
    exact isUnit_iff_ne_zero.mpr hne_res
  let _ : W_res.IsElliptic := hEll_res
  rw [Nat.card_congr W_res.toAffine.pointEquiv]
  change (p : ℤ) + 1 -
      (Nat.card (Option {xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p] //
        W_res.toAffine.Equation xy.1 xy.2}) : ℤ) = _
  let eF : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  have heq_iff : ∀ xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p],
      W_res.toAffine.Equation xy.1 xy.2 ↔ zmodWeierstrassEq W_Z p (eF xy.1, eF xy.2) := by
    intro xy
    have hfp : W_Fp.toAffine.Equation (eF xy.1) (eF xy.2) ↔
        zmodWeierstrassEq W_Z p (eF xy.1, eF xy.2) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [W_Fp, zmodWeierstrassEq, WeierstrassCurve.map]
      rfl
    rw [← hfp, ← hred_map, WeierstrassCurve.Affine.equation_iff,
      WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact ⟨fun h ↦ by simpa only [map_add, map_mul, map_pow] using congrArg eF h,
      fun h ↦ eF.injective (by simpa only [map_add, map_mul, map_pow] using h)⟩
  let eSub : {xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p] //
        W_res.toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod p × ZMod p // zmodWeierstrassEq W_Z p xy} :=
    Equiv.subtypeEquiv (eF.toEquiv.prodCongr eF.toEquiv) heq_iff
  rw [Nat.card_congr (Equiv.optionCongr eSub), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype]
  push_cast
  ring

/-- **Exact Multi-Curve Transcendence Degree `2` for Primes `p ≥ 5` (under explicit modularity)**:
for every prime `p ≥ 5` and embedding `ι : ℂ →+* ℂ_[p]`, assuming every rational elliptic curve
with good supersingular reduction at `p` satisfies `HasModularFormAwayFrom W p` and at least one
rational elliptic curve has good supersingular reduction at `p`, the field
`ClassicalSupersingularField p ι` has exact transcendence degree `2` over
`BoundedMeromorphicField ℂ_[p]`. -/
theorem multi_curve_classical_supersingular_degree_two_ge_five
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (ι : ℂ →+* ℂ_[p])
    (hmod_all : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      HasGoodSupersingularReductionAt W p → HasModularFormAwayFrom W p)
    (hex : ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic),
      HasGoodSupersingularReductionAt W p) :
    (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) = 2 := by
  rcases hex with ⟨W, hEll, hss⟩
  let _ : W.IsElliptic := hEll
  let B := BoundedMeromorphicField ℂ_[p]
  have hle2 : B.relDegree (ClassicalSupersingularField p ι) ≤ 2 :=
    (relDegree_classicalSupersingularField_le p ι hmod_all).2 hp5
  obtain ⟨⟨α, β, hsum, hprod, _⟩, _⟩ := exists_supersingular_frobenius_roots W p hss.1
  obtain ⟨L, hLPair, _, hai_pair, _, _⟩ :=
    single_curve_classical_supersingular_transcendence hss (hmod_all W hss) 1 ι one_ne_zero
      hsum hprod
  have hL1_mem : toMero L.1 ∈ ClassicalSupersingularField p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hEll, hss, 1, 1, one_ne_zero, α, β, hsum, hprod, L.1, hLPair.1, rfl⟩
  have hL2_mem : toMero L.2 ∈ ClassicalSupersingularField p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hEll, hss, 1, 1, one_ne_zero, β, α,
        by rw [add_comm]; exact hsum, by rw [mul_comm]; exact hprod, L.2, hLPair.2, rfl⟩
  have hsub_field : B.adjoinSet (Set.range ![toMero L.1, toMero L.2]) ≤
      ClassicalSupersingularField p ι := by
    rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hL1_mem
    · exact hL2_mem
  have hge2 : (2 : Cardinal) ≤ B.relDegree (ClassicalSupersingularField p ι) := by
    calc (2 : Cardinal) = #(Fin 2) := by simp
      _ = B.relDegree (B.adjoinSet (Set.range ![toMero L.1, toMero L.2])) :=
          (IntermediateField.relDegree_adjoinSet_of_ai hai_pair).symm
      _ ≤ B.relDegree (ClassicalSupersingularField p ι) :=
          IntermediateField.relDegree_mono hsub_field
  exact le_antisymm hle2 hge2

/-! ### Helper Lemmas for Concrete `p = 2` (`11a1 + 27a1`) and `p = 3` (`26b1 + 32a2`)
    Degree-`5` Realizations -/

private lemma padicResidue_intCast_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hdvd : (p : ℤ) ∣ m) :
    IsLocalRing.residue ℤ_[p] (m : ℤ_[p]) = 0 := by
  apply PadicInt.residueField.injective
  have hm : PadicInt.residueField (IsLocalRing.residue ℤ_[p] (m : ℤ_[p])) = (m : ZMod p) := by
    simp
  rw [hm, map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd

private lemma integralCurve_splitMultiplicative_part_eq_one (W_Z : WeierstrassCurve ℤ)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hW : W = W_Z.map (Int.castRingHom ℚ))
    (p : ℕ) [Fact p.Prime]
    (hΔ_ne0 : W_Z.Δ ≠ 0) (hdvd_Δ : (p : ℤ) ∣ W_Z.Δ) (hndvd_c4 : ¬ (p : ℤ) ∣ W_Z.c₄)
    (hdvd_node : (p : ℤ) ∣ (54 * W_Z.b₆ - 3 * W_Z.b₂ * W_Z.b₄ + W_Z.a₂ * W_Z.c₄)) :
    ∀ k : ℕ, EulerBounds.part W p k = 1 := by
  let W_Zp : WeierstrassCurve ℤ_[p] := W_Z.map (Int.castRingHom ℤ_[p])
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  have hbc : W_Zp.baseChange ℚ_[p] = W_p := by
    dsimp [W_Zp, W_p]; rw [hW]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hInt_Wp : W_p.IsIntegral ℤ_[p] := ⟨W_Zp, hbc.symm⟩
  let _ : W_p.IsIntegral ℤ_[p] := hInt_Wp
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have hΔ_eq : W_p.Δ = algebraMap ℤ_[p] ℚ_[p] (W_Z.Δ : ℤ_[p]) := by
    dsimp [W_p]; rw [hW]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc4_eq : W_p.c₄ = (W_Z.c₄ : ℚ_[p]) := by
    dsimp [W_p]; rw [hW]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hvc4 : v W_p.c₄ = 1 := hc4_eq ▸ padicValuation_intCast_eq_one_of_not_dvd hndvd_c4
  have hΔ_ne : W_p.Δ ≠ 0 := by
    rw [hΔ_eq, map_intCast]; exact Int.cast_ne_zero.mpr hΔ_ne0
  have hMin_Wp : W_p.IsMinimal ℤ_[p] := by
    rw [WeierstrassCurve.isMinimal_iff]
    refine ⟨by dsimp only; rw [one_smul]; exact hInt_Wp, fun C hIntC _ ↦ ?_⟩
    dsimp only at hIntC ⊢
    rw [one_smul, ← Subtype.coe_le_coe,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • W_p),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_p,
      WeierstrassCurve.variableChange_Δ]
    obtain ⟨I_C, hI_C⟩ := hIntC
    have hIM_c4 : algebraMap ℤ_[p] ℚ_[p] I_C.c₄ = (C • W_p).c₄ := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using
        (congrArg WeierstrassCurve.c₄ hI_C).symm
    have hvc4_le : v (C • W_p).c₄ ≤ 1 := by
      rw [← hIM_c4, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
    rw [WeierstrassCurve.variableChange_c₄, Valuation.map_mul, Valuation.map_pow, hvc4,
      mul_one] at hvc4_le
    have hu12_le : v ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 12 ≤ 1 := by
      rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul]
      exact pow_le_one' hvc4_le 3
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_of_le_one_left' hu12_le
  let _ : W_p.IsMinimal ℤ_[p] := hMin_Wp
  have hvΔ_lt : v W_p.Δ < 1 := by
    rw [hΔ_eq]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mpr
      ((IsLocalRing.residue_eq_zero_iff _).mp (padicResidue_intCast_eq_zero_of_dvd hdvd_Δ))
  have hMult : W_p.HasMultiplicativeReduction ℤ_[p] := ⟨hvΔ_lt, hvc4⟩
  have hIM_eq : W_p.integralModel ℤ_[p] = W_Zp := by
    ext
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₁ = (W_Zp.baseChange ℚ_[p]).a₁
      rw [WeierstrassCurve.integralModel_a₁_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₂ = (W_Zp.baseChange ℚ_[p]).a₂
      rw [WeierstrassCurve.integralModel_a₂_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₃ = (W_Zp.baseChange ℚ_[p]).a₃
      rw [WeierstrassCurve.integralModel_a₃_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₄ = (W_Zp.baseChange ℚ_[p]).a₄
      rw [WeierstrassCurve.integralModel_a₄_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₆ = (W_Zp.baseChange ℚ_[p]).a₆
      rw [WeierstrassCurve.integralModel_a₆_eq, hbc]
  have hSplit : W_p.HasSplitMultiplicativeReduction ℤ_[p] := by
    refine { toHasMultiplicativeReduction := hMult, splitMultiplicativeReduction := ?_ }
    rw [hIM_eq]
    have hconst_eq : 54 * W_Zp.b₆ - 3 * W_Zp.b₂ * W_Zp.b₄ + W_Zp.a₂ * W_Zp.c₄ =
        ((54 * W_Z.b₆ - 3 * W_Z.b₂ * W_Z.b₄ + W_Z.a₂ * W_Z.c₄ : ℤ) : ℤ_[p]) := by
      dsimp [W_Zp]
      simp [WeierstrassCurve.map, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.c₄]
    have hres0 : algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])
        (54 * W_Zp.b₆ - 3 * W_Zp.b₂ * W_Zp.b₄ + W_Zp.a₂ * W_Zp.c₄) = 0 := by
      rw [hconst_eq]
      exact padicResidue_intCast_eq_zero_of_dvd hdvd_node
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hres0, Polynomial.C_0, sub_zero]
    let c4_bar := (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) W_Zp.c₄
    let a1_bar := (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])) W_Zp.a₁
    have hfac : Polynomial.C c4_bar * Polynomial.X ^ 2 +
        Polynomial.C (a1_bar * c4_bar) * Polynomial.X =
        Polynomial.C c4_bar * Polynomial.X * (Polynomial.X + Polynomial.C a1_bar) := by
      rw [Polynomial.C_mul]; ring
    change Polynomial.Splits (Polynomial.C c4_bar * Polynomial.X ^ 2 +
      Polynomial.C (a1_bar * c4_bar) * Polynomial.X)
    rw [hfac]
    exact ((Polynomial.Splits.C c4_bar).mul Polynomial.Splits.X).mul
      (Polynomial.Splits.X_add_C a1_bar)
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 - Polynomial.X := by
    rw [RationalEuler.dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_right hMult.not_hasGoodReduction, ite_eq_left hSplit]
  have hrec : EulerBounds.Rec (EulerBounds.part W p) 1 0 := by
    rw [EulerBounds.part_eq, WeierstrassCurve.localPowerSeries]
    refine EulerBounds.rec_inv ?_
    rw [hpoly]; simp
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact hrec.1
  | one => exact hrec.2.1
  | more k ih0 ih1 => rw [hrec.2.2 k, ih0, ih1]; ring

private lemma abs_lFunction_le_sq (W : WeierstrassCurve ℚ) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rw [WeierstrassSigned.local_product W hn, EulerBounds.globalCoeff, Int.cast_prod,
    Finset.abs_prod]
  have hprod_eq : (∏ q ∈ n.primeFactors, (q : ℝ) ^ (n.factorization q)) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [← hprod_eq, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ ?_
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let k := n.factorization q
  have hk_bound : ((k : ℝ) + 1) ≤ (q : ℝ) ^ k := by
    have hk_nat : k + 1 ≤ q ^ k :=
      (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hq_prime.two_le k)
    exact_mod_cast hk_nat
  have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc |(EulerBounds.part W q k : ℝ)|
      ≤ ((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k := EulerBounds.part_bound W q k
    _ ≤ (q : ℝ) ^ k * (q : ℝ) ^ k :=
        mul_le_mul hk_bound (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le k)
          (by positivity) (by positivity)
    _ = ((q : ℝ) ^ k) ^ 2 := (sq ((q : ℝ) ^ k)).symm

private lemma eleven_add_le_geom (k : ℕ) :
    (11 + (k : ℝ)) ≤ 11 * ((12 : ℝ) / 11) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    calc (11 : ℝ) + ((k : ℝ) + 1)
        ≤ (12 / 11) * (11 + (k : ℝ)) := by linarith
      _ ≤ (12 / 11) * (11 * ((12 : ℝ) / 11) ^ k) := by linarith
      _ = 11 * ((12 : ℝ) / 11) ^ (k + 1) := by rw [pow_succ]; ring

private lemma eleven_add_sq_le_geom (k : ℕ) :
    (11 + (k : ℝ)) ^ 2 ≤ 121 * ((144 : ℝ) / 121) ^ k := by
  calc (11 + (k : ℝ)) ^ 2
      ≤ (11 * ((12 : ℝ) / 11) ^ k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (eleven_add_le_geom k) 2
    _ = 11 ^ 2 * (((12 : ℝ) / 11) ^ 2) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    _ = 121 * ((144 : ℝ) / 121) ^ k := by norm_num

private lemma exp_neg_two_pi_div_sqrt_mem {R s_lo s_hi q_lo q_hi : ℝ}
    (hs_lo_pos : 0 < s_lo) (hs_hi_pos : 0 < s_hi)
    (hR_gt : s_lo ^ 2 < R) (hR_lt : R < s_hi ^ 2)
    (hx_hi_le : 2 * 3.1416 / s_lo ≤ 128)
    (hq_lo : q_lo ≤ (1 - (2 * 3.1416 / s_lo) / 128) ^ 128)
    (hq_hi : ((1 + (2 * 3.1415 / s_hi) / 128) ^ 128)⁻¹ ≤ q_hi) :
    q_lo ≤ Real.exp (-(2 * Real.pi / Real.sqrt R)) ∧
      Real.exp (-(2 * Real.pi / Real.sqrt R)) ≤ q_hi := by
  have hR_pos : 0 < R := (sq_pos_of_pos hs_lo_pos).trans hR_gt
  have hsqrt_gt : s_lo < Real.sqrt R := by
    rw [← Real.sqrt_sq hs_lo_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_gt
  have hsqrt_lt : Real.sqrt R < s_hi := by
    rw [← Real.sqrt_sq hs_hi_pos.le]
    exact Real.sqrt_lt_sqrt hR_pos.le hR_lt
  let x := 2 * Real.pi / Real.sqrt R
  let x_lo := 2 * 3.1415 / s_hi
  let x_hi := 2 * 3.1416 / s_lo
  have hx_ge : x_lo ≤ x :=
    div_le_div₀ (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_gt_d4])
      (Real.sqrt_pos.mpr hR_pos) hsqrt_lt.le
  have hx_le : x ≤ x_hi :=
    div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d4]) hs_lo_pos hsqrt_gt.le
  constructor
  · refine hq_lo.trans ?_
    have hbase0 : 0 ≤ 1 - x_hi / 128 := by dsimp [x_hi]; linarith
    have hstep : 1 - x_hi / 128 ≤ Real.exp (-x / 128) := by
      have h1 : 1 - x_hi / 128 ≤ -x / 128 + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp (-x / 128))
    calc (1 - x_hi / 128) ^ 128
        ≤ (Real.exp (-x / 128)) ^ 128 := pow_le_pow_left₀ hbase0 hstep 128
      _ = Real.exp (-x) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  · refine le_trans ?_ hq_hi
    rw [Real.exp_neg]
    have hx_lo_pos : 0 < x_lo := by dsimp [x_lo]; positivity
    have hbase_pos : 0 < (1 + x_lo / 128) ^ 128 := by positivity
    have hstep : 1 + x_lo / 128 ≤ Real.exp (x / 128) := by
      have h1 : 1 + x_lo / 128 ≤ x / 128 + 1 := by linarith
      exact h1.trans (Real.add_one_le_exp (x / 128))
    have hexp_ge : (1 + x_lo / 128) ^ 128 ≤ Real.exp x := by
      calc (1 + x_lo / 128) ^ 128
          ≤ (Real.exp (x / 128)) ^ 128 := pow_le_pow_left₀ (by positivity) hstep 128
        _ = Real.exp x := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
    exact inv_anti₀ hbase_pos hexp_ge

private lemma tsum_pos_of_head10_and_geom_tail (c : ℕ → ℝ) {q q_lo q_hi M α : ℝ}
    (hq_lo0 : 0 ≤ q_lo) (hq_lo : q_lo ≤ q) (hq_hi : q ≤ q_hi)
    (hM0 : 0 ≤ M) (hα0 : 0 ≤ α) (hαq : α * q_hi < 1)
    (htail : ∀ k : ℕ, |c (k + 10)| ≤ M * α ^ k)
    (hpos : M * q_hi ^ 11 / (1 - α * q_hi) <
      ∑ j ∈ Finset.range 10, c j * (if 0 ≤ c j then q_lo ^ (j + 1) else q_hi ^ (j + 1))) :
    Summable (fun n : ℕ ↦ c n * q ^ (n + 1)) ∧ 0 < ∑' n : ℕ, c n * q ^ (n + 1) := by
  have hq0 : 0 ≤ q := hq_lo0.trans hq_lo
  have hq_hi0 : 0 ≤ q_hi := hq0.trans hq_hi
  have hmaj : ∀ k : ℕ, ‖c (k + 10) * q ^ (k + 10 + 1)‖ ≤ (M * q_hi ^ 11) * (α * q_hi) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _),
      show k + 10 + 1 = 11 + k by omega]
    calc |c (k + 10)| * q ^ (11 + k)
        ≤ (M * α ^ k) * q_hi ^ (11 + k) :=
          mul_le_mul (htail k) (pow_le_pow_left₀ hq0 hq_hi _)
            (pow_nonneg hq0 _) (mul_nonneg hM0 (pow_nonneg hα0 k))
      _ = (M * q_hi ^ 11) * (α * q_hi) ^ k := by rw [pow_add, mul_pow]; ring
  have hgeom : HasSum (fun k : ℕ ↦ (M * q_hi ^ 11) * (α * q_hi) ^ k)
      (M * q_hi ^ 11 / (1 - α * q_hi)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (mul_nonneg hα0 hq_hi0) hαq).mul_left (M * q_hi ^ 11)
  have hs_shift : Summable (fun k : ℕ ↦ c (k + 10) * q ^ (k + 10 + 1)) :=
    Summable.of_norm_bounded hgeom.summable hmaj
  have hs : Summable (fun n : ℕ ↦ c n * q ^ (n + 1)) :=
    (summable_nat_add_iff 10).mp hs_shift
  refine ⟨hs, ?_⟩
  have htail_norm : ‖∑' k : ℕ, c (k + 10) * q ^ (k + 10 + 1)‖ ≤
      M * q_hi ^ 11 / (1 - α * q_hi) := by
    calc ‖∑' k : ℕ, c (k + 10) * q ^ (k + 10 + 1)‖
        ≤ ∑' k : ℕ, ‖c (k + 10) * q ^ (k + 10 + 1)‖ := norm_tsum_le_tsum_norm hs_shift.norm
      _ ≤ ∑' k : ℕ, (M * q_hi ^ 11) * (α * q_hi) ^ k :=
          hs_shift.norm.tsum_le_tsum hmaj hgeom.summable
      _ = M * q_hi ^ 11 / (1 - α * q_hi) := hgeom.tsum_eq
  rw [Real.norm_eq_abs] at htail_norm
  have htail_ge : -(M * q_hi ^ 11 / (1 - α * q_hi)) ≤
      ∑' k : ℕ, c (k + 10) * q ^ (k + 10 + 1) := neg_le_of_abs_le htail_norm
  have hhead_ge :
      (∑ j ∈ Finset.range 10, c j * (if 0 ≤ c j then q_lo ^ (j + 1) else q_hi ^ (j + 1))) ≤
        ∑ j ∈ Finset.range 10, c j * q ^ (j + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hcj : 0 ≤ c j
    · rw [ite_eq_left hcj]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_lo0 hq_lo _) hcj
    · rw [ite_eq_right hcj]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hq0 hq_hi _) (le_of_not_ge hcj)
  rw [← hs.sum_add_tsum_nat_add 10]
  linarith

private def chi4Int (j : ℕ) : ℤ :=
  if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

private def chi3Int (j : ℕ) : ℤ :=
  if j % 3 = 1 then 1 else if j % 3 = 2 then -1 else 0

private lemma abs_chi4Int_le_one (j : ℕ) : |(chi4Int j : ℝ)| ≤ 1 := by
  unfold chi4Int
  split_ifs <;> norm_num

private lemma abs_chi3Int_le_one (j : ℕ) : |(chi3Int j : ℝ)| ≤ 1 := by
  unfold chi3Int
  split_ifs <;> norm_num

private lemma zmod4_stdAddChar_sub_neg (j : ℕ) :
    ZMod.stdAddChar (j : ZMod 4) - ZMod.stdAddChar (-(j : ZMod 4)) =
      (chi4Int j : ℂ) * (ZMod.stdAddChar (1 : ZMod 4) - ZMod.stdAddChar (-1 : ZMod 4)) := by
  rw [← ZMod.natCast_mod j 4]
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · simp [chi4Int, h]
  · simp [chi4Int, h]
  · have h2 : (-2 : ZMod 4) = (2 : ZMod 4) := by decide
    simp [chi4Int, h, h2]
  · have h3 : ((3 : ℕ) : ZMod 4) = (-1 : ZMod 4) := by decide
    simp only [chi4Int, h, show ¬3 = 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, h3,
      neg_neg]
    ring

private lemma zmod3_stdAddChar_sub_neg (j : ℕ) :
    ZMod.stdAddChar (j : ZMod 3) - ZMod.stdAddChar (-(j : ZMod 3)) =
      (chi3Int j : ℂ) * (ZMod.stdAddChar (1 : ZMod 3) - ZMod.stdAddChar (-1 : ZMod 3)) := by
  rw [← ZMod.natCast_mod j 3]
  have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hr with h | h | h
  · simp [chi3Int, h]
  · simp [chi3Int, h]
  · have h2 : ((2 : ℕ) : ZMod 3) = (-1 : ZMod 3) := by decide
    simp only [chi3Int, h, show ¬2 = 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, h2,
      neg_neg]
    ring

private def c11Nat : ℕ → ℤ
  | 0 => 1 | 1 => -2 | 2 => -1 | 3 => 2 | 4 => 1
  | 5 => 2 | 6 => -2 | 7 => 0 | 8 => -2 | _ => -2

private def c26Nat : ℕ → ℤ
  | 0 => 1 | 1 => 1 | 2 => -3 | 3 => 1 | 4 => -1
  | 5 => -3 | 6 => 1 | 7 => 1 | 8 => 6 | _ => -1

private lemma curve11a1_good_and_lFunction10 :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    HasGoodSupersingularReductionAt curve11a1 2 ∧
    apTrace curve11a1 2 = -2 ∧
    (∀ j < 10, curve11a1.LFunction (j + 1) = c11Nat j) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W11_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }
  have hW11 : curve11a1 = W11_Z.map (Int.castRingHom ℚ) := by
    ext <;> simp [curve11a1, W11_Z, WeierstrassCurve.map]
  have hΔ11 : W11_Z.Δ = -161051 := by
    norm_num [W11_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨hg2, ha2_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W11_Z hW11 2 (by rw [hΔ11]; decide)
  obtain ⟨hg3, ha3_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W11_Z hW11 3 (by rw [hΔ11]; decide)
  obtain ⟨hg5, ha5_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W11_Z hW11 5 (by rw [hΔ11]; decide)
  obtain ⟨hg7, ha7_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W11_Z hW11 7 (by rw [hΔ11]; decide)
  have ha2 : apTrace curve11a1 2 = -2 := ha2_eq.trans (by decide)
  have ha3 : apTrace curve11a1 3 = -1 := ha3_eq.trans (by decide)
  have ha5 : apTrace curve11a1 5 = 1 := ha5_eq.trans (by decide)
  have ha7 : apTrace curve11a1 7 = -2 := ha7_eq.trans (by decide)
  have hss2 : HasGoodSupersingularReductionAt curve11a1 2 :=
    ⟨hg2, by rw [ha2]; exact ⟨-1, by norm_num⟩⟩
  have hg1 : EulerBounds.globalCoeff curve11a1 1 = 1 := by simp [EulerBounds.globalCoeff]
  have hg_2 : EulerBounds.globalCoeff curve11a1 2 = -2 := by
    simpa [hg1, ha2] using EulerBounds.relation hg2 (n := 1) (by decide)
  have hg_3 : EulerBounds.globalCoeff curve11a1 3 = -1 := by
    simpa [hg1, ha3] using EulerBounds.relation hg3 (n := 1) (by decide)
  have hg_4 : EulerBounds.globalCoeff curve11a1 4 = 2 := by
    simpa [hg_2, hg1, ha2] using EulerBounds.relation hg2 (n := 2) (by decide)
  have hg_5 : EulerBounds.globalCoeff curve11a1 5 = 1 := by
    simpa [hg1, ha5] using EulerBounds.relation hg5 (n := 1) (by decide)
  have hg_6 : EulerBounds.globalCoeff curve11a1 6 = 2 := by
    simpa [hg_3, ha2] using EulerBounds.relation hg2 (n := 3) (by decide)
  have hg_7 : EulerBounds.globalCoeff curve11a1 7 = -2 := by
    simpa [hg1, ha7] using EulerBounds.relation hg7 (n := 1) (by decide)
  have hg_8 : EulerBounds.globalCoeff curve11a1 8 = 0 := by
    simpa [hg_4, hg_2, ha2] using EulerBounds.relation hg2 (n := 4) (by decide)
  have hg_9 : EulerBounds.globalCoeff curve11a1 9 = -2 := by
    simpa [hg_3, hg1, ha3] using EulerBounds.relation hg3 (n := 3) (by decide)
  have hg_10 : EulerBounds.globalCoeff curve11a1 10 = -2 := by
    simpa [hg_5, ha2] using EulerBounds.relation hg2 (n := 5) (by decide)
  refine ⟨hss2, ha2, fun j hj ↦ ?_⟩
  rw [WeierstrassSigned.local_product curve11a1 (Nat.succ_ne_zero j)]
  interval_cases j <;> simp [c11Nat, hg1, hg_2, hg_3, hg_4, hg_5, hg_6, hg_7, hg_8, hg_9, hg_10]

private lemma curve26b1_good_and_lFunction10 :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    HasGoodSupersingularReductionAt curve26b1 3 ∧
    apTrace curve26b1 3 = -3 ∧
    (∀ j < 10, curve26b1.LFunction (j + 1) = c26Nat j) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let W26_Z : WeierstrassCurve ℤ := { a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -3, a₆ := 3 }
  have hW26 : curve26b1 = W26_Z.map (Int.castRingHom ℚ) := by
    ext <;> simp [curve26b1, W26_Z, WeierstrassCurve.map]
  have hΔ26 : W26_Z.Δ = -1664 := by
    norm_num [W26_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hc4_26 : W26_Z.c₄ = 129 := by
    norm_num [W26_Z, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hnode_26 : 54 * W26_Z.b₆ - 3 * W26_Z.b₂ * W26_Z.b₄ + W26_Z.a₂ * W26_Z.c₄ = 528 := by
    norm_num [W26_Z, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄]
  obtain ⟨hg3, ha3_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W26_Z hW26 3 (by rw [hΔ26]; decide)
  obtain ⟨hg5, ha5_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W26_Z hW26 5 (by rw [hΔ26]; decide)
  obtain ⟨hg7, ha7_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W26_Z hW26 7 (by rw [hΔ26]; decide)
  have ha3 : apTrace curve26b1 3 = -3 := ha3_eq.trans (by decide)
  have ha5 : apTrace curve26b1 5 = -1 := ha5_eq.trans (by decide)
  have ha7 : apTrace curve26b1 7 = 1 := ha7_eq.trans (by decide)
  have hss3 : HasGoodSupersingularReductionAt curve26b1 3 :=
    ⟨hg3, by rw [ha3]; exact ⟨-1, by norm_num⟩⟩
  have hpart2 : ∀ k : ℕ, EulerBounds.part curve26b1 2 k = 1 :=
    integralCurve_splitMultiplicative_part_eq_one W26_Z hW26 2
      (by rw [hΔ26]; decide) (by rw [hΔ26]; decide)
      (by rw [hc4_26]; decide) (by rw [hnode_26]; decide)
  have hmul2 : ∀ {m : ℕ}, m ≠ 0 →
      EulerBounds.globalCoeff curve26b1 (2 * m) = EulerBounds.globalCoeff curve26b1 m := by
    intro m hm
    rw [EulerBounds.decompose curve26b1 2 (2 * m) (mul_ne_zero (by decide) hm),
      EulerBounds.decompose curve26b1 2 m hm, hpart2, hpart2, one_mul, one_mul,
      EulerBounds.away_mul curve26b1 2 hm]
  have hg1 : EulerBounds.globalCoeff curve26b1 1 = 1 := by simp [EulerBounds.globalCoeff]
  have hg_2 : EulerBounds.globalCoeff curve26b1 2 = 1 := (hmul2 (m := 1) (by decide)).trans hg1
  have hg_3 : EulerBounds.globalCoeff curve26b1 3 = -3 := by
    simpa [hg1, ha3] using EulerBounds.relation hg3 (n := 1) (by decide)
  have hg_4 : EulerBounds.globalCoeff curve26b1 4 = 1 := (hmul2 (m := 2) (by decide)).trans hg_2
  have hg_5 : EulerBounds.globalCoeff curve26b1 5 = -1 := by
    simpa [hg1, ha5] using EulerBounds.relation hg5 (n := 1) (by decide)
  have hg_6 : EulerBounds.globalCoeff curve26b1 6 = -3 := (hmul2 (m := 3) (by decide)).trans hg_3
  have hg_7 : EulerBounds.globalCoeff curve26b1 7 = 1 := by
    simpa [hg1, ha7] using EulerBounds.relation hg7 (n := 1) (by decide)
  have hg_8 : EulerBounds.globalCoeff curve26b1 8 = 1 := (hmul2 (m := 4) (by decide)).trans hg_4
  have hg_9 : EulerBounds.globalCoeff curve26b1 9 = 6 := by
    simpa [hg_3, hg1, ha3] using EulerBounds.relation hg3 (n := 3) (by decide)
  have hg_10 : EulerBounds.globalCoeff curve26b1 10 = -1 := (hmul2 (m := 5) (by decide)).trans hg_5
  refine ⟨hss3, ha3, fun j hj ↦ ?_⟩
  rw [WeierstrassSigned.local_product curve26b1 (Nat.succ_ne_zero j)]
  interval_cases j <;> simp [c26Nat, hg1, hg_2, hg_3, hg_4, hg_5, hg_6, hg_7, hg_8, hg_9, hg_10]

private lemma kappa_div_eq_two_pi_div_sqrt (N m : ℕ) :
    FrickeForms.kappa N / (m : ℝ) = 2 * Real.pi / Real.sqrt ((N : ℝ) * (m : ℝ) ^ 2) := by
  unfold FrickeForms.kappa
  rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (Nat.cast_nonneg m), div_div]

private lemma fricke_sign_and_central_raw_ne_zero
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {N m : ℕ} [NeZero N] [NeZero m]
    {w : ℂ} {f : FrickeForms.S2 N}
    (_hw : FrickeInterpolation.Sign w) (hf : FrickeForms.Fricke f w)
    (hm : ∀ j : ℕ, j ≠ 0 →
      PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ))
    (hB1 : FrickeInterpolation.fricke N m = (1 : ZMod m))
    (χ_int : ℕ → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hchar : ∀ j : ℕ,
      ZMod.stdAddChar (j : ZMod m) - ZMod.stdAddChar (-(j : ZMod m)) = (χ_int j : ℂ) * ζ)
    (hpos_vert : 0 < ∑' n : ℕ, (W.LFunction (n + 1) : ℝ) *
      (Real.exp (-FrickeForms.kappa N)) ^ (n + 1))
    (hpos_raw : 0 < ∑' n : ℕ, ((W.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-FrickeForms.kappa N)) ^ (n + 1))
    (hpos_tw : 0 < ∑' n : ℕ,
      (((W.LFunction (n + 1) * χ_int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-(FrickeForms.kappa N / (m : ℝ)))) ^ (n + 1)) :
    w = 1 ∧
    FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) 1
      (FrickeInterpolation.fricke N 1) (0 : ZMod 1) ≠ 0 ∧
    FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) 1
      (FrickeInterpolation.fricke N m) (1 : ZMod m) -
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) 1
        (FrickeInterpolation.fricke N m) (-1 : ZMod m) ≠ 0 := by
  have hmatch : EulerBounds.Matches W f := fun j hj ↦ by
    rw [hm j hj, WeierstrassSigned.local_product W hj]
  have ha := hmatch.growth
  have hc_eq : ∀ n : ℕ, FrickeForms.coeffs f n = (W.LFunction (n + 1) : ℂ) / ((n : ℂ) + 1) := by
    intro n; rw [FrickeForms.coeffs, hm _ (Nat.succ_ne_zero n)]
  have hN1 : IsUnit (-(N : ZMod 1)) := by
    have : (-(N : ZMod 1)) = 1 := Subsingleton.elim _ _; rw [this]; exact isUnit_one
  have hu0 : IsUnit (0 : ZMod 1) := by
    have : (0 : ZMod 1) = 1 := Subsingleton.elim _ _; rw [this]; exact isUnit_one
  have hV0_eq : FrickeForms.vertical (FrickeForms.coeffs f) (0 : ZMod 1) (FrickeForms.kappa N) =
      ((∑' n : ℕ, (W.LFunction (n + 1) : ℝ) *
        (Real.exp (-FrickeForms.kappa N)) ^ (n + 1) : ℝ) : ℂ) := by
    unfold FrickeForms.vertical
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hz0 : (((n : ZMod 1) + 1) * (0 : ZMod 1)) = 0 := Subsingleton.elim _ _
    unfold FrickeForms.mode FrickeForms.term
    rw [hc_eq n, hz0, AddChar.map_zero_eq_one, mul_one, ← mul_assoc, mul_div_cancel₀ _ hn_ne]
    push_cast
    rfl
  have hV0_ne :
      FrickeForms.vertical (FrickeForms.coeffs f) (0 : ZMod 1) (FrickeForms.kappa N) ≠ 0 := by
    rw [hV0_eq]; exact Complex.ofReal_ne_zero.mpr hpos_vert.ne'
  have hveq := FrickeForms.derived f hf hN1 (0 : ZMod 1) hu0
    (FrickeForms.kappa N) (FrickeForms.kappa_pos N)
  have hk_ne : FrickeForms.kappa N ≠ 0 := (FrickeForms.kappa_pos N).ne'
  have hrat1 : (FrickeForms.kappa N / (1 : ℕ)) ^ 2 / (FrickeForms.kappa N) ^ 2 = 1 := by
    simp [div_self (pow_ne_zero 2 hk_ne)]
  have hrat2 : (FrickeForms.kappa N / (1 : ℕ)) ^ 2 / FrickeForms.kappa N = FrickeForms.kappa N := by
    simp [sq, mul_div_cancel_right₀ _ hk_ne]
  have hz1 : FrickeInterpolation.fricke N 1 * (0 : ZMod 1)⁻¹ = (0 : ZMod 1) :=
    Subsingleton.elim _ _
  rw [hrat1, hrat2, hz1, Complex.ofReal_one, mul_one] at hveq
  have hw1 : w = 1 := mul_right_cancel₀ hV0_ne (by rw [one_mul]; exact hveq.symm)
  refine ⟨hw1, ?_, ?_⟩
  · have hexp0 :
        SplitSymbol.expansion (FrickeForms.coeffs f)
          (FrickeInterpolation.middle (FrickeForms.kappa N) 1) (0 : ZMod 1) =
          ((∑' n : ℕ, ((W.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1)) *
            (Real.exp (-FrickeForms.kappa N)) ^ (n + 1) : ℝ) : ℂ) := by
      unfold SplitSymbol.expansion FrickeInterpolation.middle
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hz0 : (((n : ZMod 1) + 1) * (0 : ZMod 1)) = 0 := Subsingleton.elim _ _
      simp [hc_eq n, hz0]
    unfold FrickeInterpolation.raw SplitSymbol.symbol
    rw [hz1, one_mul, hexp0, ← two_mul]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos_raw.ne')
  · have hkm_pos : 0 < FrickeForms.kappa N / (m : ℝ) :=
      div_pos (FrickeForms.kappa_pos N) (Nat.cast_pos.mpr (NeZero.pos m))
    have hs1 := FrickeForms.summable_terms ha hkm_pos (1 : ZMod m)
    have hsm1 := FrickeForms.summable_terms ha hkm_pos (-1 : ZMod m)
    have hsub_exp :
        SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (1 : ZMod m) -
          SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (-1 : ZMod m) =
        ζ * ((∑' n : ℕ, (((W.LFunction (n + 1) * χ_int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1)) *
          (Real.exp (-(FrickeForms.kappa N / (m : ℝ)))) ^ (n + 1) : ℝ) : ℂ) := by
      have h1_eq : SplitSymbol.expansion (FrickeForms.coeffs f)
          (FrickeInterpolation.middle (FrickeForms.kappa N) m) (1 : ZMod m) =
          ∑' n : ℕ, FrickeForms.term (FrickeForms.coeffs f) (1 : ZMod m) n
            (FrickeForms.kappa N / (m : ℝ)) := rfl
      have hm1_eq : SplitSymbol.expansion (FrickeForms.coeffs f)
          (FrickeInterpolation.middle (FrickeForms.kappa N) m) (-1 : ZMod m) =
          ∑' n : ℕ, FrickeForms.term (FrickeForms.coeffs f) (-1 : ZMod m) n
            (FrickeForms.kappa N / (m : ℝ)) := rfl
      rw [h1_eq, hm1_eq, ← (hs1.hasSum.sub hsm1.hasSum).tsum_eq,
        Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      unfold FrickeForms.term
      rw [← mul_sub, show ((n : ZMod m) + 1) * 1 = ((n + 1 : ℕ) : ZMod m) by push_cast; ring,
        show ((n : ZMod m) + 1) * (-1 : ZMod m) = -((n + 1 : ℕ) : ZMod m) by push_cast; ring,
        hchar (n + 1), hc_eq n]
      push_cast
      ring
    have hinv1 : (1 : ZMod m)⁻¹ = 1 :=
      ZMod.inv_eq_of_mul_eq_one m 1 1 (one_mul 1)
    have hneg_inv : (-1 : ZMod m)⁻¹ = (-1 : ZMod m) :=
      ZMod.inv_eq_of_mul_eq_one m (-1) (-1) (by ring)
    unfold FrickeInterpolation.raw SplitSymbol.symbol
    rw [hB1, one_mul, one_mul, one_mul, one_mul, hinv1, hneg_inv]
    have htwo :
        (SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (1 : ZMod m) +
          SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (1 : ZMod m)) -
        (SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (-1 : ZMod m) +
          SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (-1 : ZMod m)) =
        2 * (SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (1 : ZMod m) -
          SplitSymbol.expansion (FrickeForms.coeffs f)
            (FrickeInterpolation.middle (FrickeForms.kappa N) m) (-1 : ZMod m)) := by ring
    rw [htwo, hsub_exp]
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr hpos_tw.ne'))

private def signTameHom {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) :
    TameDelta p →* ℤ_[p]ˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    have hunits : ∀ x : TameDelta p, x = 1 ∨ x = -1 := by
      rcases hp23 with rfl | rfl
      · exact (by decide : ∀ x : TameDelta 2, x = 1 ∨ x = -1)
      · exact (by decide : ∀ x : TameDelta 3, x = 1 ∨ x = -1)
    have hneg_ne : (-1 : TameDelta p) ≠ 1 := by
      rcases hp23 with rfl | rfl
      · exact (by decide : (-1 : TameDelta 2) ≠ 1)
      · exact (by decide : (-1 : TameDelta 3) ≠ 1)
    rcases hunits u with rfl | rfl <;> rcases hunits v with rfl | rfl
    · simp
    · simp [hneg_ne]
    · simp [hneg_ne]
    · have hsq : (-1 : TameDelta p) * (-1 : TameDelta p) = 1 := by
        rw [neg_one_mul, neg_neg]
      simp [hneg_ne, hsq]

private lemma signTameHom_tame_and_lift {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    (ι : ℂ →+* ℂ_[p]) :
    WeierstrassSigned.tame (1 : TameDelta p →* ℤ_[p]ˣ) = 1 ∧
    ((tameComplexLift ι (1 : TameDelta p →* ℤ_[p]ˣ) (-1) : ℂˣ) : ℂ) = 1 ∧
    WeierstrassSigned.tame (signTameHom hp23) = -1 ∧
    ((tameComplexLift ι (signTameHom hp23) (-1) : ℂˣ) : ℂ) = -1 := by
  have hneg_ne : (-1 : TameDelta p) ≠ 1 := by
    rcases hp23 with rfl | rfl
    · exact (by decide : (-1 : TameDelta 2) ≠ 1)
    · exact (by decide : (-1 : TameDelta 3) ≠ 1)
  have hsign_neg : signTameHom hp23 (-1) = -1 := by
    unfold signTameHom
    exact ite_eq_right hneg_ne
  have hpadic_neg_ne : (-1 : ℤ_[p]ˣ) ≠ 1 := by
    intro hEq
    have hval : (-1 : ℤ_[p]) = 1 := by simpa using congrArg Units.val hEq
    have h20 : (2 : ℤ_[p]) = 0 := by linear_combination -hval
    exact (two_ne_zero : (2 : ℤ_[p]) ≠ 0) h20
  have ht_neg : WeierstrassSigned.tame (signTameHom hp23) = -1 := by
    unfold WeierstrassSigned.tame
    exact ite_eq_right (hsign_neg ▸ hpadic_neg_ne)
  refine ⟨by simp [WeierstrassSigned.tame], ?_, ht_neg, ?_⟩
  · apply ι.injective
    rw [iota_tameComplexLift]; simp
  · apply ι.injective
    rw [iota_tameComplexLift, hsign_neg]
    change SignedReciprocity.includeZ p ((-1 : ℤ_[p]ˣ) : ℤ_[p]) = ι (-1)
    rw [Units.val_neg, Units.val_one, map_neg, map_one, map_neg, map_one]

private lemma twoCurveField_vecMul_normLog_mem
    {W W₁ W₂ : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hW_mem : W = W₁ ∨ W = W₂)
    (hss : HasGoodSupersingularReductionAt W p)
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p]))
    (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β)
    {V : CuspSigned.SeriesPair p} (hB : CuspSigned.Bounded V)
    (hinterp : ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
      χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
        (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
        ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
          let hs := wildGen_eval_norm_lt_one p n ι χ
          ![evalDiscHom hs (boundedPairFirstDisc hB),
              evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
            (sprungLogMatrix ℂ_[p] p (apTrace W p)
              (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2 α β).map
              (evalDiscHom hs) =
          ![(α⁻¹) ^ (n + 1 + sprungCExp p) *
              ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / 1)),
            (β⁻¹) ^ (n + 1 + sprungCExp p) *
              ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / 1))]) :
    let u := ![toMero (boundedPairFirstDisc hB), toMero (boundedPairSecondDisc hB)] ᵥ*
      (normLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime) (padicComplex_norm_p p) hss.2).map
        toMero
    u 0 ∈ TwoCurveSupersingularField W₁ W₂ p ι ∧
      u 1 ∈ TwoCurveSupersingularField W₁ W₂ p ι := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  let B := BoundedMeromorphicField ℂ_[p]
  let S_norm := normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2
  let S_log := sprungLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 α β
  let M_const : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
    (sprungYtilde ℂ_[p] (apTrace W p)) *
      (sprungConstMatrixInv ℂ_[p] p (apTrace W p)) ^ sprungCExp p *
      !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]
  have hM_unit : IsUnit M_const.det :=
    sprungRightMatrix_isUnit_det (apTrace W p) hprod hdiff
  let L_vec := ![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ* S_log
  let L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p] := (L_vec 0, L_vec 1)
  have hvec_eval : ∀ (n : ℕ)
      (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
      let hs := wildGen_eval_norm_lt_one p n ι χ
      ![evalDiscHom hs L.1, evalDiscHom hs L.2] =
        ![evalDiscHom hs (boundedPairFirstDisc hB),
            evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
          S_log.map (evalDiscHom hs) := by
    intro n χ hs; ext j; fin_cases j <;>
      simp [L, L_vec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hLPair : IsClassicalSupersingularLPair W p η ι 1 α β L :=
    ⟨⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 0,
        fun n χ hχ ht ↦ ⟨(hinterp n χ hχ ht).1, fun L_an hL ↦
          by simpa using congrFun ((hvec_eval n χ).trans ((hinterp n χ hχ ht).2 L_an hL)) 0⟩⟩,
      ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 1,
        fun n χ hχ ht ↦ ⟨(hinterp n χ hχ ht).1, fun L_an hL ↦
          by simpa using congrFun ((hvec_eval n χ).trans ((hinterp n χ hχ ht).2 L_an hL)) 1⟩⟩⟩
  have hL1_mem : toMero L.1 ∈ TwoCurveSupersingularField W₁ W₂ p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hW_mem, inferInstance, hss, η, 1, one_ne_zero, α, β, hsum, hprod, L.1, hLPair.1, rfl⟩
  have hL2_mem : toMero L.2 ∈ TwoCurveSupersingularField W₁ W₂ p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hW_mem, inferInstance, hss, η, 1, one_ne_zero, β, α,
        by rw [add_comm]; exact hsum, by rw [mul_comm]; exact hprod, L.2, hLPair.2, rfl⟩
  let u := ![toMero (boundedPairFirstDisc hB), toMero (boundedPairSecondDisc hB)] ᵥ*
    S_norm.map toMero
  have hl_eq : ![toMero L.1, toMero L.2] =
      u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p])) := by
    have htoMero_C : ∀ c : ℂ_[p],
        toMero (discC c) = algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]) c := fun c ↦
      (IsScalarTower.algebraMap_apply ℂ_[p] (OpenUnitDiscSeries ℂ_[p])
        (MeromorphicDiscField ℂ_[p]) c).symm
    ext j; fin_cases j <;>
      simp [L, L_vec, S_log, sprungLogMatrix, S_norm, u, M_const,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, htoMero_C] <;>
      ring
  have hadj_eq : B.adjoinSet {toMero L.1, toMero L.2} = B.adjoinSet {u 0, u 1} := by
    have h1 := adjoinSet_vecMul_invertible_const u M_const hM_unit ∅
    rw [← congrFun hl_eq 0, ← congrFun hl_eq 1] at h1
    simpa using h1
  have hle_F : B.adjoinSet {u 0, u 1} ≤ TwoCurveSupersingularField W₁ W₂ p ι := by
    rw [← hadj_eq, IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    rintro x (rfl | hx1)
    · exact hL1_mem
    · rw [Set.mem_singleton_iff.mp hx1]; exact hL2_mem
  exact ⟨hle_F (IntermediateField.subset_adjoinSet B _ (Or.inl rfl)),
    hle_F (IntermediateField.subset_adjoinSet B _ (Or.inr rfl))⟩

private lemma twoCurveField_pollackHalfLogs_mem
    {W₁ W₀ : WeierstrassCurve ℚ} [W₀.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hss₀ : HasGoodSupersingularReductionAt W₀ p)
    (hA₀ : apTrace W₀ p = 0)
    (hmod₀ : HasModularFormAwayFrom W₀ p)
    (ι : ℂ →+* ℂ_[p]) :
    toMero (pollackPlusHalfLog ℂ_[p] p (Fact.out : p.Prime) (padicComplex_norm_p p)) ∈
      TwoCurveSupersingularField W₁ W₀ p ι ∧
    toMero (pollackMinusHalfLog ℂ_[p] p (Fact.out : p.Prime) (padicComplex_norm_p p)) ∈
      TwoCurveSupersingularField W₁ W₀ p ι := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  let B := BoundedMeromorphicField ℂ_[p]
  obtain ⟨⟨α₀, β₀, hsum₀, hprod₀, hdiff₀⟩, _⟩ := exists_supersingular_frobenius_roots W₀ p hss₀.1
  obtain ⟨V₀, hB₀, hV₀1, hV₀2, hinterp₀⟩ :=
    general_central_interpolation hss₀ hmod₀ 1 ι one_ne_zero hsum₀ hprod₀ hdiff₀
  obtain ⟨hu0_F, hu1_F⟩ :=
    twoCurveField_vecMul_normLog_mem (W₁ := W₁) (W₂ := W₀) (Or.inr rfl)
      hss₀ 1 ι hsum₀ hprod₀ hdiff₀ hB₀ hinterp₀
  obtain ⟨hv₀0_B, hv₀1_B⟩ := toMero_boundedPair_mem hB₀
  obtain ⟨hv₀0_ne, hv₀1_ne⟩ := toMero_boundedPair_ne_zero hB₀ hV₀1 hV₀2
  let S_norm₀ := normLogMatrix ℂ_[p] p (apTrace W₀ p) hp hp_norm hss₀.2
  let u₀ := ![toMero (boundedPairFirstDisc hB₀), toMero (boundedPairSecondDisc hB₀)] ᵥ*
    S_norm₀.map toMero
  have hS0 : S_norm₀ = !![pollackPlusHalfLog ℂ_[p] p hp hp_norm, 0;
      0, pollackMinusHalfLog ℂ_[p] p hp hp_norm] := by
    have hcongr : S_norm₀ = normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) := by
      dsimp [S_norm₀]; congr 1
    rw [hcongr, normLogMatrix_zero_trace hp hp_norm]
  have hu0_eq : u₀ 0 = toMero (boundedPairFirstDisc hB₀) *
      toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm) := by
    simp [u₀, hS0, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu1_eq : u₀ 1 = toMero (boundedPairSecondDisc hB₀) *
      toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm) := by
    simp [u₀, hS0, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hBF : B ≤ TwoCurveSupersingularField W₁ W₀ p ι := IntermediateField.le_adjoinSet B _
  have hs1 : toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm) =
      (toMero (boundedPairFirstDisc hB₀))⁻¹ * u₀ 0 := by
    rw [hu0_eq, inv_mul_cancel_left₀ hv₀0_ne]
  have hs2 : toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm) =
      (toMero (boundedPairSecondDisc hB₀))⁻¹ * u₀ 1 := by
    rw [hu1_eq, inv_mul_cancel_left₀ hv₀1_ne]
  exact ⟨hs1 ▸ mul_mem (inv_mem (hBF hv₀0_B)) hu0_F,
    hs2 ▸ mul_mem (inv_mem (hBF hv₀1_B)) hu1_F⟩

private lemma twoCurve_and_classicalField_relDegree_eq_five_of_det_table
    {W W₀ : WeierstrassCurve ℚ} [W.IsElliptic] [W₀.IsElliptic]
    {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hp23 : p = 2 ∨ p = 3)
    (hss : HasGoodSupersingularReductionAt W p)
    (_hA_eq : apTrace W p = -(p : ℤ))
    (hN : ¬ p ∣ N) {f : FrickeForms.S2 N}
    (hf : FrickeForms.Fricke f 1)
    (hm : ∀ j : ℕ, j ≠ 0 →
      PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ))
    (hss₀ : HasGoodSupersingularReductionAt W₀ p)
    (hA₀ : apTrace W₀ p = 0)
    (hmod₀ : HasModularFormAwayFrom W₀ p)
    (ι : ℂ →+* ℂ_[p])
    (hdet_table :
      let F_pos := PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 1 N
        (1 + p ^ sprungCExp p) (sprungCExp p)
      let F_neg := PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 (-1) N
        (1 + p ^ sprungCExp p) (sprungCExp p)
      (∑ x : ZMod (p ^ 1), F_pos 1 x) * F_neg 0 0 -
        F_pos 0 0 * (∑ x : ZMod (p ^ 1), F_neg 1 x) ≠ 0) :
    (BoundedMeromorphicField ℂ_[p]).relDegree (TwoCurveSupersingularField W W₀ p ι) = 5 ∧
    ((∀ (W' : WeierstrassCurve ℚ) [W'.IsElliptic],
        HasGoodSupersingularReductionAt W' p → HasModularFormAwayFrom W' p) →
      (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) = 5) := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  let B := BoundedMeromorphicField ℂ_[p]
  let F₂ := TwoCurveSupersingularField W W₀ p ι
  obtain ⟨⟨α, β, hsum, hprod, hdiff⟩, _⟩ := exists_supersingular_frobenius_roots W p hss.1
  have hmodW : HasModularFormAwayFrom W p := ⟨N, inferInstance, hN, 1, f, Or.inl rfl, hf, hm⟩
  have hle5_two : B.relDegree F₂ ≤ 5 :=
    relDegree_twoCurveSupersingularField_le_five hp23 ι hmodW hmod₀
  let eta_pos : TameDelta p →* ℤ_[p]ˣ := 1
  let eta_neg : TameDelta p →* ℤ_[p]ˣ := signTameHom hp23
  obtain ⟨ht_pos, hlift_pos, ht_neg, hlift_neg⟩ := signTameHom_tame_and_lift hp23 ι
  obtain ⟨V_pos, hB_pos, _, _, hcc1_pos, hcc2_pos, hinterp_pos⟩ :=
    general_central_interpolation_of_form hss hN (Or.inl rfl) hf hm eta_pos ι one_ne_zero
      hsum hprod hdiff
  obtain ⟨V_neg, hB_neg, _, _, hcc1_neg, hcc2_neg, hinterp_neg⟩ :=
    general_central_interpolation_of_form hss hN (Or.inl rfl) hf hm eta_neg ι one_ne_zero
      hsum hprod hdiff
  obtain ⟨hu_pos0, hu_pos1⟩ :=
    twoCurveField_vecMul_normLog_mem (W₁ := W) (W₂ := W₀) (Or.inl rfl)
      hss eta_pos ι hsum hprod hdiff hB_pos hinterp_pos
  obtain ⟨hu_neg0, hu_neg1⟩ :=
    twoCurveField_vecMul_normLog_mem (W₁ := W) (W₂ := W₀) (Or.inl rfl)
      hss eta_neg ι hsum hprod hdiff hB_neg hinterp_neg
  obtain ⟨hv_pos0_B, hv_pos1_B⟩ := toMero_boundedPair_mem hB_pos
  obtain ⟨hv_neg0_B, hv_neg1_B⟩ := toMero_boundedPair_mem hB_neg
  let S_norm := normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2
  let v₀₀ := toMero (boundedPairFirstDisc hB_pos)
  let v₀₁ := toMero (boundedPairSecondDisc hB_pos)
  let v₁₀ := toMero (boundedPairFirstDisc hB_neg)
  let v₁₁ := toMero (boundedPairSecondDisc hB_neg)
  let d := v₀₀ * v₁₁ - v₀₁ * v₁₀
  have hBF : B ≤ F₂ := IntermediateField.le_adjoinSet B _
  have hd_F : d ∈ F₂ :=
    hBF (sub_mem (mul_mem hv_pos0_B hv_neg1_B) (mul_mem hv_pos1_B hv_neg0_B))
  have hd_ne : d ≠ 0 := by
    let D_disc : OpenUnitDiscSeries ℂ_[p] :=
      boundedPairFirstDisc hB_pos * boundedPairSecondDisc hB_neg -
        boundedPairSecondDisc hB_pos * boundedPairFirstDisc hB_neg
    have hd_map : d = toMero D_disc := by
      dsimp [d, v₀₀, v₀₁, v₁₀, v₁₁, D_disc]; simp [map_sub, map_mul]
    rw [hd_map]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun hD0 ↦ ?_
    have hccD : PowerSeries.constantCoeff D_disc.1 =
        PowerSeries.constantCoeff V_pos.1 * PowerSeries.constantCoeff V_neg.2 -
          PowerSeries.constantCoeff V_pos.2 * PowerSeries.constantCoeff V_neg.1 := by
      change PowerSeries.constantCoeff (V_pos.1 * V_neg.2 - V_pos.2 * V_neg.1) = _
      simp [map_sub, map_mul]
    have h0_cc : PowerSeries.constantCoeff D_disc.1 = 0 := by
      rw [hD0]; exact map_zero PowerSeries.constantCoeff
    rw [h0_cc] at hccD
    have htab_pos := generalTameTable_eq_cuspTable_of_two_or_three (N := N) hp23
      (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 ι eta_pos
    have htab_neg := generalTameTable_eq_cuspTable_of_two_or_three (N := N) hp23
      (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 ι eta_neg
    rw [ht_pos] at htab_pos; rw [ht_neg] at htab_neg
    rw [hcc1_pos, hcc2_pos, hcc1_neg, hcc2_neg, hlift_pos, hlift_neg,
      htab_pos, htab_neg] at hccD
    simp only [mul_one, map_one, map_neg, inv_one, inv_neg, neg_neg] at hccD
    have hmap_det :
        ι ((∑ x : ZMod (p ^ 1),
              PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 1 N
                (1 + p ^ sprungCExp p) (sprungCExp p) 1 x) *
            PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 (-1) N
              (1 + p ^ sprungCExp p) (sprungCExp p) 0 0 -
          PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 1 N
              (1 + p ^ sprungCExp p) (sprungCExp p) 0 0 *
            (∑ x : ZMod (p ^ 1),
              PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) 1 (-1) N
                (1 + p ^ sprungCExp p) (sprungCExp p) 1 x)) = 0 := by
      rw [map_sub, map_mul, map_mul]; linear_combination hccD
    exact hdet_table ((map_eq_zero_iff ι ι.injective).mp hmap_det)
  have hS_mem : ∀ i j : Fin 2, toMero (S_norm i j) ∈ F₂ := by
    intro i j
    let u_pos := ![v₀₀, v₀₁] ᵥ* S_norm.map toMero
    let u_neg := ![v₁₀, v₁₁] ᵥ* S_norm.map toMero
    have hu_pos_j : u_pos j ∈ F₂ := by
      fin_cases j
      · exact hu_pos0
      · exact hu_pos1
    have hu_neg_j : u_neg j ∈ F₂ := by
      fin_cases j
      · exact hu_neg0
      · exact hu_neg1
    have hu_pos_def : u_pos j = v₀₀ * toMero (S_norm 0 j) + v₀₁ * toMero (S_norm 1 j) := by
      simp [u_pos, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hu_neg_def : u_neg j = v₁₀ * toMero (S_norm 0 j) + v₁₁ * toMero (S_norm 1 j) := by
      simp [u_neg, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · have h0 : toMero (S_norm 0 j) = d⁻¹ * (v₁₁ * u_pos j - v₀₁ * u_neg j) := by
        rw [show v₁₁ * u_pos j - v₀₁ * u_neg j = d * toMero (S_norm 0 j) by
          rw [hu_pos_def, hu_neg_def]; dsimp [d]; ring, inv_mul_cancel_left₀ hd_ne]
      change toMero (S_norm 0 j) ∈ F₂
      rw [h0]; exact mul_mem (inv_mem hd_F)
        (sub_mem (mul_mem (hBF hv_neg1_B) hu_pos_j) (mul_mem (hBF hv_pos1_B) hu_neg_j))
    · have h1 : toMero (S_norm 1 j) = d⁻¹ * (v₀₀ * u_neg j - v₁₀ * u_pos j) := by
        rw [show v₀₀ * u_neg j - v₁₀ * u_pos j = d * toMero (S_norm 1 j) by
          rw [hu_pos_def, hu_neg_def]; dsimp [d]; ring, inv_mul_cancel_left₀ hd_ne]
      change toMero (S_norm 1 j) ∈ F₂
      rw [h1]; exact mul_mem (inv_mem hd_F)
        (sub_mem (mul_mem (hBF hv_pos0_B) hu_neg_j) (mul_mem (hBF hv_neg0_B) hu_pos_j))
  obtain ⟨hs₁_F, hs₂_F⟩ := twoCurveField_pollackHalfLogs_mem (W₁ := W) hss₀ hA₀ hmod₀ ι
  have ha_dvd : (p : ℤ) ∣ -(p : ℤ) := dvd_neg.mpr (dvd_refl _)
  have hS_congr : S_norm = normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm ha_dvd := by
    dsimp [S_norm]; congr 1
  have hsix_le : B.adjoinSet (Set.range (sixLogEntries p (-(p : ℤ)) ha_dvd)) ≤ F₂ := by
    rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨hBF, ?_⟩
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm ha_dvd 0 0) ∈ _
      rw [← hS_congr]; exact hS_mem 0 0
    · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm ha_dvd 0 1) ∈ _
      rw [← hS_congr]; exact hS_mem 0 1
    · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm ha_dvd 1 0) ∈ _
      rw [← hS_congr]; exact hS_mem 1 0
    · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm ha_dvd 1 1) ∈ _
      rw [← hS_congr]; exact hS_mem 1 1
    · exact hs₁_F
    · exact hs₂_F
  have hge5_two : (5 : Cardinal) ≤ B.relDegree F₂ := by
    rw [← relDegree_sixLogEntries_eq_five hp23 (Or.inr rfl) ha_dvd]
    exact IntermediateField.relDegree_mono hsix_le
  have htwo_le_all : F₂ ≤ ClassicalSupersingularField p ι := by
    dsimp only [F₂]
    rw [TwoCurveSupersingularField, IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet _ _, ?_⟩
    rintro x ⟨W', _, hEll', hss', η', Ω', hΩ', α', β', hsum', hprod', F', hF', hx'⟩
    exact IntermediateField.subset_adjoinSet _ _
      ⟨W', hEll', hss', η', Ω', hΩ', α', β', hsum', hprod', F', hF', hx'⟩
  refine ⟨le_antisymm hle5_two hge5_two, fun hmod_all ↦
    le_antisymm ((relDegree_classicalSupersingularField_le p ι hmod_all).1 hp23)
      (hge5_two.trans (IntermediateField.relDegree_mono htwo_le_all))⟩

theorem multi_curve_classical_supersingular_degree_five_at_two :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    HasGoodSupersingularReductionAt curve11a1 2 ∧
    apTrace curve11a1 2 = -2 ∧
    HasGoodSupersingularReductionAt curve27a1 2 ∧
    apTrace curve27a1 2 = 0 ∧
    (∀ (w : ℂ) (f : FrickeForms.S2 11),
      FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
      (∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
      w = 1 ∧
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
        (FrickeInterpolation.fricke 11 1) (0 : ZMod 1) ≠ 0 ∧
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
        (FrickeInterpolation.fricke 11 4) (1 : ZMod 4) -
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
          (FrickeInterpolation.fricke 11 4) (-1 : ZMod 4) ≠ 0) ∧
    (∀ (ι : ℂ →+* ℂ_[2]),
      (∃ (w : ℂ) (f : FrickeForms.S2 11),
        FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
        ∀ j : ℕ, j ≠ 0 →
          PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
      HasModularFormAwayFrom curve27a1 2 →
      (BoundedMeromorphicField ℂ_[2]).relDegree
        (TwoCurveSupersingularField curve11a1 curve27a1 2 ι) = 5 ∧
      ((∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          HasGoodSupersingularReductionAt W 2 → HasModularFormAwayFrom W 2) →
        (BoundedMeromorphicField ℂ_[2]).relDegree (ClassicalSupersingularField 2 ι) = 5)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hss11, ha11, hL11⟩ := curve11a1_good_and_lFunction10
  let W27_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := -7 }
  have hW27 : curve27a1 = W27_Z.map (Int.castRingHom ℚ) := by
    ext <;> simp [curve27a1, W27_Z, WeierstrassCurve.map]
  have hΔ27 : W27_Z.Δ = -19683 := by
    norm_num [W27_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨hg27, ha27_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W27_Z hW27 2 (by rw [hΔ27]; decide)
  have ha27 : apTrace curve27a1 2 = 0 := ha27_eq.trans (by decide)
  have hss27 : HasGoodSupersingularReductionAt curve27a1 2 := ⟨hg27, by rw [ha27]; exact dvd_zero _⟩
  have hq11 : (147 : ℝ) / 1000 ≤ Real.exp (-FrickeForms.kappa 11) ∧
      Real.exp (-FrickeForms.kappa 11) ≤ (77 : ℝ) / 500 := by
    unfold FrickeForms.kappa
    exact exp_neg_two_pi_div_sqrt_mem
      (R := (11 : ℕ)) (s_lo := 3316 / 1000) (s_hi := 3317 / 1000)
      (q_lo := 147 / 1000) (q_hi := 77 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hq176 : (31 : ℝ) / 50 ≤ Real.exp (-(FrickeForms.kappa 11 / ((4 : ℕ) : ℝ))) ∧
      Real.exp (-(FrickeForms.kappa 11 / ((4 : ℕ) : ℝ))) ≤ (5 : ℝ) / 8 := by
    rw [kappa_div_eq_two_pi_div_sqrt 11 4, show ((11 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) ^ 2 = 176 by norm_num]
    exact exp_neg_two_pi_div_sqrt_mem
      (R := 176) (s_lo := 13266 / 1000) (s_hi := 13267 / 1000)
      (q_lo := 31 / 50) (q_hi := 5 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hpos_vert : 0 < ∑' n : ℕ, (curve11a1.LFunction (n + 1) : ℝ) *
      (Real.exp (-FrickeForms.kappa 11)) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ (curve11a1.LFunction (n + 1) : ℝ))
      (by norm_num) hq11.1 hq11.2 (M := 121) (α := 144 / 121)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · calc |(curve11a1.LFunction (k + 10 + 1) : ℝ)|
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := abs_lFunction_le_sq curve11a1 (by omega)
        _ = (11 + (k : ℝ)) ^ 2 := by push_cast; ring
        _ ≤ 121 * ((144 : ℝ) / 121) ^ k := eleven_add_sq_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10, (curve11a1.LFunction (j + 1) : ℝ) *
            (if (0 : ℝ) ≤ (curve11a1.LFunction (j + 1) : ℝ) then ((147 : ℝ) / 1000) ^ (j + 1)
             else ((77 : ℝ) / 500) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10, (c11Nat j : ℝ) *
            (if (0 : ℝ) ≤ (c11Nat j : ℝ) then ((147 : ℝ) / 1000) ^ (j + 1)
             else ((77 : ℝ) / 500) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL11 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c11Nat]
  have hpos_raw : 0 < ∑' n : ℕ, ((curve11a1.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-FrickeForms.kappa 11)) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ (curve11a1.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1))
      (by norm_num) hq11.1 hq11.2 (M := 11) (α := 12 / 11)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · have hden_pos : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden_pos]
      calc |(curve11a1.LFunction (k + 10 + 1) : ℝ)| / (((k + 10 : ℕ) : ℝ) + 1)
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 / (((k + 10 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right (abs_lFunction_le_sq curve11a1 (by omega)) hden_pos.le
        _ = 11 + (k : ℝ) := by
            have h1 : ((k + 10 + 1 : ℕ) : ℝ) = 11 + (k : ℝ) := by push_cast; ring
            have h2 : ((k + 10 : ℕ) : ℝ) + 1 = 11 + (k : ℝ) := by push_cast; ring
            rw [h1, h2, sq, mul_div_cancel_right₀ _ (by positivity)]
        _ ≤ 11 * ((12 : ℝ) / 11) ^ k := eleven_add_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10, ((curve11a1.LFunction (j + 1) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ (curve11a1.LFunction (j + 1) : ℝ) / ((j : ℝ) + 1)
             then ((147 : ℝ) / 1000) ^ (j + 1) else ((77 : ℝ) / 500) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10, ((c11Nat j : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ (c11Nat j : ℝ) / ((j : ℝ) + 1)
             then ((147 : ℝ) / 1000) ^ (j + 1) else ((77 : ℝ) / 500) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL11 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c11Nat]
  have hpos_tw : 0 < ∑' n : ℕ,
      (((curve11a1.LFunction (n + 1) * chi4Int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-(FrickeForms.kappa 11 / ((4 : ℕ) : ℝ)))) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ ((curve11a1.LFunction (n + 1) * chi4Int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1))
      (by norm_num) hq176.1 hq176.2 (M := 11) (α := 12 / 11)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · have hden_pos : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) + 1 := by positivity
      rw [Int.cast_mul, abs_div, abs_mul, abs_of_pos hden_pos]
      have hnum : |(curve11a1.LFunction (k + 10 + 1) : ℝ)| * |(chi4Int (k + 10 + 1) : ℝ)| ≤
          ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := by
        calc |(curve11a1.LFunction (k + 10 + 1) : ℝ)| * |(chi4Int (k + 10 + 1) : ℝ)|
            ≤ |(curve11a1.LFunction (k + 10 + 1) : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left (abs_chi4Int_le_one _) (abs_nonneg _)
          _ = |(curve11a1.LFunction (k + 10 + 1) : ℝ)| := mul_one _
          _ ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := abs_lFunction_le_sq curve11a1 (by omega)
      calc (|(curve11a1.LFunction (k + 10 + 1) : ℝ)| * |(chi4Int (k + 10 + 1) : ℝ)|) /
              (((k + 10 : ℕ) : ℝ) + 1)
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 / (((k + 10 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = 11 + (k : ℝ) := by
            have h1 : ((k + 10 + 1 : ℕ) : ℝ) = 11 + (k : ℝ) := by push_cast; ring
            have h2 : ((k + 10 : ℕ) : ℝ) + 1 = 11 + (k : ℝ) := by push_cast; ring
            rw [h1, h2, sq, mul_div_cancel_right₀ _ (by positivity)]
        _ ≤ 11 * ((12 : ℝ) / 11) ^ k := eleven_add_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10,
            (((curve11a1.LFunction (j + 1) * chi4Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ ((curve11a1.LFunction (j + 1) * chi4Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)
             then ((31 : ℝ) / 50) ^ (j + 1) else ((5 : ℝ) / 8) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10,
            (((c11Nat j * chi4Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ ((c11Nat j * chi4Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)
             then ((31 : ℝ) / 50) ^ (j + 1) else ((5 : ℝ) / 8) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL11 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c11Nat, chi4Int]
  have hζ4 : ZMod.stdAddChar (1 : ZMod 4) - ZMod.stdAddChar (-1 : ZMod 4) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (by decide : (1 : ZMod 4) ≠ -1) (ZMod.injective_stdAddChar h)
  have hB1_4 : FrickeInterpolation.fricke 11 4 = (1 : ZMod 4) :=
    ZMod.inv_eq_of_mul_eq_one 4 (-(11 : ZMod 4)) 1 (by decide)
  refine ⟨hss11, ha11, hss27, ha27, fun w f hw hf hm ↦
    fricke_sign_and_central_raw_ne_zero hw hf hm hB1_4 chi4Int hζ4
      zmod4_stdAddChar_sub_neg hpos_vert hpos_raw hpos_tw, ?_⟩
  rintro ι ⟨w, f, hw, hf, hm⟩ hmod27
  obtain ⟨hw1, hr1_ne, hr4_diff_ne⟩ :=
    fricke_sign_and_central_raw_ne_zero hw hf hm hB1_4 chi4Int hζ4
      zmod4_stdAddChar_sub_neg hpos_vert hpos_raw hpos_tw
  subst hw1
  refine twoCurve_and_classicalField_relDegree_eq_five_of_det_table (Or.inl rfl) hss11 ha11
    (by decide : ¬ 2 ∣ 11) hf hm hss27 ha27 hmod27 ι ?_
  have hmatch : EulerBounds.Matches curve11a1 f := fun j hj ↦ by
    rw [hm j hj, WeierstrassSigned.local_product curve11a1 hj]
  have ha_gr := hmatch.growth
  have hh := hmatch.at_good hss11.1
  rw [ha11] at hh
  let r₁ := FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1
    (FrickeInterpolation.fricke 11 1) (0 : ZMod 1)
  let r₂ : ZMod (2 ^ 1) → ℂ := FrickeInterpolation.raw (FrickeForms.coeffs f)
    (FrickeForms.kappa 11) 1 (FrickeInterpolation.fricke 11 (2 ^ 1))
  let r₄ : ZMod (2 ^ (1 + 1)) → ℂ := FrickeInterpolation.raw (FrickeForms.coeffs f)
    (FrickeForms.kappa 11) 1 (FrickeInterpolation.fricke 11 (2 ^ (1 + 1)))
  let r₈ : ZMod (2 ^ (1 + 1 + 1)) → ℂ := FrickeInterpolation.raw (FrickeForms.coeffs f)
    (FrickeForms.kappa 11) 1 (FrickeInterpolation.fricke 11 (2 ^ (1 + 1 + 1)))
  have hr2_eq : r₂ 1 = (-4 : ℂ) * r₁ := by
    have hsum_u := sum_units_raw_prime_eq (p := 2) (N := 11) (A := -2)
      hf ha_gr (by decide) hh
    have huniv_u : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
    rw [huniv_u, Finset.sum_singleton, Units.val_one] at hsum_u
    change r₂ 1 = ((-2 : ℤ) - 2 : ℂ) * r₁ at hsum_u
    linear_combination hsum_u
  have htr1 : r₈ 1 + r₈ 5 = (-2 : ℂ) * r₄ 1 - r₂ 1 := by
    have ht := HeckeTrace.raw_trace (p := 2) (n := 1) (N := 11) (w := 1) (A := -2)
      ha_gr (FrickeForms.kappa_pos 11) hh (by decide) (1 : ZMod (2 ^ (1 + 1))) isUnit_one
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv2, Finset.sum_pair (by decide)] at ht
    have hup0 : HeckeTrace.up (p := 2) (n := 2) (1 : ZMod (2 ^ 2)) 0 = (1 : ZMod (2 ^ 3)) := by decide
    have hup1 : HeckeTrace.up (p := 2) (n := 2) (1 : ZMod (2 ^ 2)) 1 = (5 : ZMod (2 ^ 3)) := by decide
    have hdn : HeckeTrace.down 2 1 (1 : ZMod (2 ^ 2)) = (1 : ZMod (2 ^ 1)) := by decide
    change r₈ (HeckeTrace.up (p := 2) (n := 2) 1 0) + r₈ (HeckeTrace.up (p := 2) (n := 2) 1 1) =
      ((-2 : ℤ) : ℂ) * r₄ 1 - r₂ (HeckeTrace.down 2 1 1) at ht
    rw [hup0, hup1, hdn] at ht
    simpa using ht
  have htr_neg1 : r₈ 3 + r₈ 7 = (-2 : ℂ) * r₄ (-1) - r₂ 1 := by
    have ht := HeckeTrace.raw_trace (p := 2) (n := 1) (N := 11) (w := 1) (A := -2)
      ha_gr (FrickeForms.kappa_pos 11) hh (by decide) (-1 : ZMod (2 ^ (1 + 1))) isUnit_one.neg
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv2, Finset.sum_pair (by decide)] at ht
    have hup0 : HeckeTrace.up (p := 2) (n := 2) (-1 : ZMod (2 ^ 2)) 0 = (3 : ZMod (2 ^ 3)) := by decide
    have hup1 : HeckeTrace.up (p := 2) (n := 2) (-1 : ZMod (2 ^ 2)) 1 = (7 : ZMod (2 ^ 3)) := by decide
    have hdn : HeckeTrace.down 2 1 (-1 : ZMod (2 ^ 2)) = (1 : ZMod (2 ^ 1)) := by decide
    change r₈ (HeckeTrace.up (p := 2) (n := 2) (-1) 0) +
        r₈ (HeckeTrace.up (p := 2) (n := 2) (-1) 1) =
      ((-2 : ℤ) : ℂ) * r₄ (-1) - r₂ (HeckeTrace.down 2 1 (-1)) at ht
    rw [hup0, hup1, hdn] at ht
    simpa using ht
  dsimp only [sprungCExp, ↓reduceIte]
  change (∑ x : ZMod (2 ^ 1),
      PeriodLift.cuspTable 2 (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1 1 11 5 2 1 x) *
    PeriodLift.cuspTable 2 (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1 (-1) 11 5 2 0 0 -
    PeriodLift.cuspTable 2 (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1 1 11 5 2 0 0 *
    (∑ x : ZMod (2 ^ 1),
      PeriodLift.cuspTable 2 (FrickeForms.coeffs f) (FrickeForms.kappa 11) 1 (-1) 11 5 2 1 x) ≠ 0
  have huniv2 : (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} := by decide
  rw [huniv2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  unfold PeriodLift.cuspTable FrickeInterpolation.baseValues FrickeInterpolation.values
    FrickeInterpolation.parity
  have hc00 : FrickeInterpolation.coord (p := 2) (n := 0) 5 2 0 = (1 : ZMod (2 ^ (2 + 0))) := by
    decide
  have hc10 : FrickeInterpolation.coord (p := 2) (n := 1) 5 2 0 = (1 : ZMod (2 ^ (2 + 1))) := by
    decide
  have hc11 : FrickeInterpolation.coord (p := 2) (n := 1) 5 2 1 = (5 : ZMod (2 ^ (2 + 1))) := by
    decide
  rw [hc00, hc10, hc11]
  have hn1 : -(1 : ZMod (2 ^ 3)) = (7 : ZMod (2 ^ 3)) := by decide
  have hn5 : -(5 : ZMod (2 ^ 3)) = (3 : ZMod (2 ^ 3)) := by decide
  change (((r₈ 1 + 1 * r₈ (-(1 : ZMod (2 ^ 3)))) + (r₈ 5 + 1 * r₈ (-(5 : ZMod (2 ^ 3))))) *
      (r₄ 1 + (-1) * r₄ (-1)) -
    (r₄ 1 + 1 * r₄ (-1)) *
      ((r₈ 1 + (-1) * r₈ (-(1 : ZMod (2 ^ 3)))) + (r₈ 5 + (-1) * r₈ (-(5 : ZMod (2 ^ 3)))))) ≠ 0
  rw [hn1, hn5]
  have hdet_alg :
      (((r₈ 1 + 1 * r₈ 7) + (r₈ 5 + 1 * r₈ 3)) * (r₄ 1 + (-1) * r₄ (-1)) -
        (r₄ 1 + 1 * r₄ (-1)) * ((r₈ 1 + (-1) * r₈ 7) + (r₈ 5 + (-1) * r₈ 3))) =
      (8 : ℂ) * r₁ * (r₄ 1 - r₄ (-1)) := by
    rw [show (r₈ 1 + 1 * r₈ 7) + (r₈ 5 + 1 * r₈ 3) = (r₈ 1 + r₈ 5) + (r₈ 3 + r₈ 7) by ring,
      show (r₈ 1 + (-1) * r₈ 7) + (r₈ 5 + (-1) * r₈ 3) = (r₈ 1 + r₈ 5) - (r₈ 3 + r₈ 7) by ring,
      htr1, htr_neg1, hr2_eq]
    ring
  rw [hdet_alg]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr1_ne) hr4_diff_ne

theorem multi_curve_classical_supersingular_degree_five_at_three :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    HasGoodSupersingularReductionAt curve26b1 3 ∧
    apTrace curve26b1 3 = -3 ∧
    HasGoodSupersingularReductionAt curve32a2 3 ∧
    apTrace curve32a2 3 = 0 ∧
    (∀ (w : ℂ) (f : FrickeForms.S2 26),
      FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
      (∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
      w = 1 ∧
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
        (FrickeInterpolation.fricke 26 1) (0 : ZMod 1) ≠ 0 ∧
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
        (FrickeInterpolation.fricke 26 3) (1 : ZMod 3) -
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
          (FrickeInterpolation.fricke 26 3) (-1 : ZMod 3) ≠ 0) ∧
    (∀ (ι : ℂ →+* ℂ_[3]),
      (∃ (w : ℂ) (f : FrickeForms.S2 26),
        FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
        ∀ j : ℕ, j ≠ 0 →
          PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
      HasModularFormAwayFrom curve32a2 3 →
      (BoundedMeromorphicField ℂ_[3]).relDegree
        (TwoCurveSupersingularField curve26b1 curve32a2 3 ι) = 5 ∧
      ((∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
          HasGoodSupersingularReductionAt W 3 → HasModularFormAwayFrom W 3) →
        (BoundedMeromorphicField ℂ_[3]).relDegree (ClassicalSupersingularField 3 ι) = 5)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hss26, ha26, hL26⟩ := curve26b1_good_and_lFunction10
  let W32_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }
  have hW32 : curve32a2 = W32_Z.map (Int.castRingHom ℚ) := by
    ext <;> simp [curve32a2, W32_Z, WeierstrassCurve.map]
  have hΔ32 : W32_Z.Δ = 64 := by
    norm_num [W32_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨hg32, ha32_eq⟩ :=
    integralCurve_goodReduction_and_apTrace W32_Z hW32 3 (by rw [hΔ32]; decide)
  have ha32 : apTrace curve32a2 3 = 0 := ha32_eq.trans (by decide)
  have hss32 : HasGoodSupersingularReductionAt curve32a2 3 := ⟨hg32, by rw [ha32]; exact dvd_zero _⟩
  have hq26 : (287 : ℝ) / 1000 ≤ Real.exp (-FrickeForms.kappa 26) ∧
      Real.exp (-FrickeForms.kappa 26) ≤ (59 : ℝ) / 200 := by
    unfold FrickeForms.kappa
    exact exp_neg_two_pi_div_sqrt_mem
      (R := (26 : ℕ)) (s_lo := 5099 / 1000) (s_hi := 5100 / 1000)
      (q_lo := 287 / 1000) (q_hi := 59 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hq234 : (33 : ℝ) / 50 ≤ Real.exp (-(FrickeForms.kappa 26 / ((3 : ℕ) : ℝ))) ∧
      Real.exp (-(FrickeForms.kappa 26 / ((3 : ℕ) : ℝ))) ≤ (133 : ℝ) / 200 := by
    rw [kappa_div_eq_two_pi_div_sqrt 26 3, show ((26 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = 234 by norm_num]
    exact exp_neg_two_pi_div_sqrt_mem
      (R := 234) (s_lo := 15297 / 1000) (s_hi := 15298 / 1000)
      (q_lo := 33 / 50) (q_hi := 133 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hpos_vert : 0 < ∑' n : ℕ, (curve26b1.LFunction (n + 1) : ℝ) *
      (Real.exp (-FrickeForms.kappa 26)) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ (curve26b1.LFunction (n + 1) : ℝ))
      (by norm_num) hq26.1 hq26.2 (M := 121) (α := 144 / 121)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · calc |(curve26b1.LFunction (k + 10 + 1) : ℝ)|
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := abs_lFunction_le_sq curve26b1 (by omega)
        _ = (11 + (k : ℝ)) ^ 2 := by push_cast; ring
        _ ≤ 121 * ((144 : ℝ) / 121) ^ k := eleven_add_sq_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10, (curve26b1.LFunction (j + 1) : ℝ) *
            (if (0 : ℝ) ≤ (curve26b1.LFunction (j + 1) : ℝ) then ((287 : ℝ) / 1000) ^ (j + 1)
             else ((59 : ℝ) / 200) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10, (c26Nat j : ℝ) *
            (if (0 : ℝ) ≤ (c26Nat j : ℝ) then ((287 : ℝ) / 1000) ^ (j + 1)
             else ((59 : ℝ) / 200) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL26 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c26Nat]
  have hpos_raw : 0 < ∑' n : ℕ, ((curve26b1.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-FrickeForms.kappa 26)) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ (curve26b1.LFunction (n + 1) : ℝ) / ((n : ℝ) + 1))
      (by norm_num) hq26.1 hq26.2 (M := 11) (α := 12 / 11)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · have hden_pos : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden_pos]
      calc |(curve26b1.LFunction (k + 10 + 1) : ℝ)| / (((k + 10 : ℕ) : ℝ) + 1)
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 / (((k + 10 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right (abs_lFunction_le_sq curve26b1 (by omega)) hden_pos.le
        _ = 11 + (k : ℝ) := by
            have h1 : ((k + 10 + 1 : ℕ) : ℝ) = 11 + (k : ℝ) := by push_cast; ring
            have h2 : ((k + 10 : ℕ) : ℝ) + 1 = 11 + (k : ℝ) := by push_cast; ring
            rw [h1, h2, sq, mul_div_cancel_right₀ _ (by positivity)]
        _ ≤ 11 * ((12 : ℝ) / 11) ^ k := eleven_add_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10, ((curve26b1.LFunction (j + 1) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ (curve26b1.LFunction (j + 1) : ℝ) / ((j : ℝ) + 1)
             then ((287 : ℝ) / 1000) ^ (j + 1) else ((59 : ℝ) / 200) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10, ((c26Nat j : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ (c26Nat j : ℝ) / ((j : ℝ) + 1)
             then ((287 : ℝ) / 1000) ^ (j + 1) else ((59 : ℝ) / 200) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL26 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c26Nat]
  have hpos_tw : 0 < ∑' n : ℕ,
      (((curve26b1.LFunction (n + 1) * chi3Int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1)) *
      (Real.exp (-(FrickeForms.kappa 26 / ((3 : ℕ) : ℝ)))) ^ (n + 1) := by
    refine (tsum_pos_of_head10_and_geom_tail
      (fun n ↦ ((curve26b1.LFunction (n + 1) * chi3Int (n + 1) : ℤ) : ℝ) / ((n : ℝ) + 1))
      (by norm_num) hq234.1 hq234.2 (M := 11) (α := 12 / 11)
      (by norm_num) (by norm_num) (by norm_num) (fun k ↦ ?_) ?_).2
    · have hden_pos : (0 : ℝ) < ((k + 10 : ℕ) : ℝ) + 1 := by positivity
      rw [Int.cast_mul, abs_div, abs_mul, abs_of_pos hden_pos]
      have hnum : |(curve26b1.LFunction (k + 10 + 1) : ℝ)| * |(chi3Int (k + 10 + 1) : ℝ)| ≤
          ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := by
        calc |(curve26b1.LFunction (k + 10 + 1) : ℝ)| * |(chi3Int (k + 10 + 1) : ℝ)|
            ≤ |(curve26b1.LFunction (k + 10 + 1) : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left (abs_chi3Int_le_one _) (abs_nonneg _)
          _ = |(curve26b1.LFunction (k + 10 + 1) : ℝ)| := mul_one _
          _ ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 := abs_lFunction_le_sq curve26b1 (by omega)
      calc (|(curve26b1.LFunction (k + 10 + 1) : ℝ)| * |(chi3Int (k + 10 + 1) : ℝ)|) /
              (((k + 10 : ℕ) : ℝ) + 1)
          ≤ ((k + 10 + 1 : ℕ) : ℝ) ^ 2 / (((k + 10 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = 11 + (k : ℝ) := by
            have h1 : ((k + 10 + 1 : ℕ) : ℝ) = 11 + (k : ℝ) := by push_cast; ring
            have h2 : ((k + 10 : ℕ) : ℝ) + 1 = 11 + (k : ℝ) := by push_cast; ring
            rw [h1, h2, sq, mul_div_cancel_right₀ _ (by positivity)]
        _ ≤ 11 * ((12 : ℝ) / 11) ^ k := eleven_add_le_geom k
    · have hsum_eq :
          (∑ j ∈ Finset.range 10,
            (((curve26b1.LFunction (j + 1) * chi3Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ ((curve26b1.LFunction (j + 1) * chi3Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)
             then ((33 : ℝ) / 50) ^ (j + 1) else ((133 : ℝ) / 200) ^ (j + 1))) =
          ∑ j ∈ Finset.range 10,
            (((c26Nat j * chi3Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)) *
            (if (0 : ℝ) ≤ ((c26Nat j * chi3Int (j + 1) : ℤ) : ℝ) / ((j : ℝ) + 1)
             then ((33 : ℝ) / 50) ^ (j + 1) else ((133 : ℝ) / 200) ^ (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hL26 j (Finset.mem_range.mp hj)]
      rw [hsum_eq]
      norm_num [Finset.sum_range_succ, c26Nat, chi3Int]
  have hζ3 : ZMod.stdAddChar (1 : ZMod 3) - ZMod.stdAddChar (-1 : ZMod 3) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (by decide : (1 : ZMod 3) ≠ -1) (ZMod.injective_stdAddChar h)
  have hB1_3 : FrickeInterpolation.fricke 26 3 = (1 : ZMod 3) :=
    ZMod.inv_eq_of_mul_eq_one 3 (-(26 : ZMod 3)) 1 (by decide)
  refine ⟨hss26, ha26, hss32, ha32, fun w f hw hf hm ↦
    fricke_sign_and_central_raw_ne_zero hw hf hm hB1_3 chi3Int hζ3
      zmod3_stdAddChar_sub_neg hpos_vert hpos_raw hpos_tw, ?_⟩
  rintro ι ⟨w, f, hw, hf, hm⟩ hmod32
  obtain ⟨hw1, hr1_ne, hr3_diff_ne⟩ :=
    fricke_sign_and_central_raw_ne_zero hw hf hm hB1_3 chi3Int hζ3
      zmod3_stdAddChar_sub_neg hpos_vert hpos_raw hpos_tw
  subst hw1
  refine twoCurve_and_classicalField_relDegree_eq_five_of_det_table (Or.inr rfl) hss26 ha26
    (by decide : ¬ 3 ∣ 26) hf hm hss32 ha32 hmod32 ι ?_
  have hmatch : EulerBounds.Matches curve26b1 f := fun j hj ↦ by
    rw [hm j hj, WeierstrassSigned.local_product curve26b1 hj]
  have ha_gr := hmatch.growth
  have hh := hmatch.at_good hss26.1
  rw [ha26] at hh
  let r₁ := FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
    (FrickeInterpolation.fricke 26 (3 ^ 0)) (0 : ZMod (3 ^ 0))
  let r₃ : ZMod (3 ^ (0 + 1)) → ℂ := FrickeInterpolation.raw (FrickeForms.coeffs f)
    (FrickeForms.kappa 26) 1 (FrickeInterpolation.fricke 26 (3 ^ (0 + 1)))
  let r₉ : ZMod (3 ^ (0 + 1 + 1)) → ℂ := FrickeInterpolation.raw (FrickeForms.coeffs f)
    (FrickeForms.kappa 26) 1 (FrickeInterpolation.fricke 26 (3 ^ (0 + 1 + 1)))
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum3 : ∀ g : ZMod 3 → ℂ, ∑ y : ZMod 3, g y = g 0 + g 1 + g 2 := by
    intro g
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  have htr1 : r₉ 1 + r₉ 4 + r₉ 7 = (-3 : ℂ) * r₃ 1 - r₁ := by
    have ht := HeckeTrace.raw_trace (p := 3) (n := 0) (N := 26) (w := 1) (A := -3)
      ha_gr (FrickeForms.kappa_pos 26) hh (by decide) (1 : ZMod (3 ^ (0 + 1))) isUnit_one
    rw [hsum3] at ht
    have hup0 : HeckeTrace.up (p := 3) (n := 1) (1 : ZMod (3 ^ 1)) 0 = (1 : ZMod (3 ^ 2)) := by decide
    have hup1 : HeckeTrace.up (p := 3) (n := 1) (1 : ZMod (3 ^ 1)) 1 = (4 : ZMod (3 ^ 2)) := by decide
    have hup2 : HeckeTrace.up (p := 3) (n := 1) (1 : ZMod (3 ^ 1)) 2 = (7 : ZMod (3 ^ 2)) := by decide
    have hdn : HeckeTrace.down 3 0 (1 : ZMod (3 ^ 1)) = (0 : ZMod (3 ^ 0)) := by decide
    change (r₉ (HeckeTrace.up (p := 3) (n := 1) 1 0) + r₉ (HeckeTrace.up (p := 3) (n := 1) 1 1) +
        r₉ (HeckeTrace.up (p := 3) (n := 1) 1 2)) =
      ((-3 : ℤ) : ℂ) * r₃ 1 -
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
          (FrickeInterpolation.fricke 26 (3 ^ 0)) (HeckeTrace.down 3 0 1) at ht
    rw [hup0, hup1, hup2, hdn] at ht
    simpa [r₁] using ht
  have htr_neg1 : r₉ 2 + r₉ 5 + r₉ 8 = (-3 : ℂ) * r₃ (-1) - r₁ := by
    have ht := HeckeTrace.raw_trace (p := 3) (n := 0) (N := 26) (w := 1) (A := -3)
      ha_gr (FrickeForms.kappa_pos 26) hh (by decide) (-1 : ZMod (3 ^ (0 + 1))) isUnit_one.neg
    rw [hsum3] at ht
    have hup0 : HeckeTrace.up (p := 3) (n := 1) (-1 : ZMod (3 ^ 1)) 0 = (2 : ZMod (3 ^ 2)) := by decide
    have hup1 : HeckeTrace.up (p := 3) (n := 1) (-1 : ZMod (3 ^ 1)) 1 = (5 : ZMod (3 ^ 2)) := by decide
    have hup2 : HeckeTrace.up (p := 3) (n := 1) (-1 : ZMod (3 ^ 1)) 2 = (8 : ZMod (3 ^ 2)) := by decide
    have hdn : HeckeTrace.down 3 0 (-1 : ZMod (3 ^ 1)) = (0 : ZMod (3 ^ 0)) := by decide
    change (r₉ (HeckeTrace.up (p := 3) (n := 1) (-1) 0) +
        r₉ (HeckeTrace.up (p := 3) (n := 1) (-1) 1) +
        r₉ (HeckeTrace.up (p := 3) (n := 1) (-1) 2)) =
      ((-3 : ℤ) : ℂ) * r₃ (-1) -
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1
          (FrickeInterpolation.fricke 26 (3 ^ 0)) (HeckeTrace.down 3 0 (-1)) at ht
    rw [hup0, hup1, hup2, hdn] at ht
    simpa [r₁] using ht
  have hnot32 : ¬ (3 : ℕ) = 2 := by decide
  dsimp only [sprungCExp]
  rw [ite_eq_right hnot32]
  change (∑ x : ZMod (3 ^ 1),
      PeriodLift.cuspTable 3 (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1 1 26 4 1 1 x) *
    PeriodLift.cuspTable 3 (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1 (-1) 26 4 1 0 0 -
    PeriodLift.cuspTable 3 (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1 1 26 4 1 0 0 *
    (∑ x : ZMod (3 ^ 1),
      PeriodLift.cuspTable 3 (FrickeForms.coeffs f) (FrickeForms.kappa 26) 1 (-1) 26 4 1 1 x) ≠ 0
  have hsum3_pow : ∀ g : ZMod (3 ^ 1) → ℂ, ∑ y : ZMod (3 ^ 1), g y = g 0 + g 1 + g 2 := hsum3
  rw [hsum3_pow, hsum3_pow]
  unfold PeriodLift.cuspTable FrickeInterpolation.baseValues FrickeInterpolation.values
    FrickeInterpolation.parity
  have hc00 : FrickeInterpolation.coord (p := 3) (n := 0) 4 1 0 = (1 : ZMod (3 ^ (1 + 0))) := by
    decide
  have hc10 : FrickeInterpolation.coord (p := 3) (n := 1) 4 1 0 = (1 : ZMod (3 ^ (1 + 1))) := by
    decide
  have hc11 : FrickeInterpolation.coord (p := 3) (n := 1) 4 1 1 = (4 : ZMod (3 ^ (1 + 1))) := by
    decide
  have hc12 : FrickeInterpolation.coord (p := 3) (n := 1) 4 1 2 = (7 : ZMod (3 ^ (1 + 1))) := by
    decide
  rw [hc00, hc10, hc11, hc12]
  have hn1 : -(1 : ZMod (3 ^ 2)) = (8 : ZMod (3 ^ 2)) := by decide
  have hn4 : -(4 : ZMod (3 ^ 2)) = (5 : ZMod (3 ^ 2)) := by decide
  have hn7 : -(7 : ZMod (3 ^ 2)) = (2 : ZMod (3 ^ 2)) := by decide
  change (((r₉ 1 + 1 * r₉ (-(1 : ZMod (3 ^ 2)))) + (r₉ 4 + 1 * r₉ (-(4 : ZMod (3 ^ 2)))) +
          (r₉ 7 + 1 * r₉ (-(7 : ZMod (3 ^ 2))))) *
        (r₃ 1 + (-1) * r₃ (-1)) -
      (r₃ 1 + 1 * r₃ (-1)) *
        ((r₉ 1 + (-1) * r₉ (-(1 : ZMod (3 ^ 2)))) + (r₉ 4 + (-1) * r₉ (-(4 : ZMod (3 ^ 2)))) +
          (r₉ 7 + (-1) * r₉ (-(7 : ZMod (3 ^ 2)))))) ≠ 0
  rw [hn1, hn4, hn7]
  have hdet_alg :
      (((r₉ 1 + 1 * r₉ 8) + (r₉ 4 + 1 * r₉ 5) + (r₉ 7 + 1 * r₉ 2)) * (r₃ 1 + (-1) * r₃ (-1)) -
        (r₃ 1 + 1 * r₃ (-1)) * ((r₉ 1 + (-1) * r₉ 8) + (r₉ 4 + (-1) * r₉ 5) + (r₉ 7 + (-1) * r₉ 2))) =
      (-2 : ℂ) * r₁ * (r₃ 1 - r₃ (-1)) := by
    rw [show (r₉ 1 + 1 * r₉ 8) + (r₉ 4 + 1 * r₉ 5) + (r₉ 7 + 1 * r₉ 2) =
          (r₉ 1 + r₉ 4 + r₉ 7) + (r₉ 2 + r₉ 5 + r₉ 8) by ring,
      show (r₉ 1 + (-1) * r₉ 8) + (r₉ 4 + (-1) * r₉ 5) + (r₉ 7 + (-1) * r₉ 2) =
          (r₉ 1 + r₉ 4 + r₉ 7) - (r₉ 2 + r₉ 5 + r₉ 8) by ring,
      htr1, htr_neg1]
    ring
  rw [hdet_alg]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr1_ne) hr3_diff_ne

end ClassicalEllipticSupersingularStatements

end TruthMines.SupersingularPadicLTranscendence

end
