import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import TruthMines.NavierStokesRegularityAndBlowupBarriers.Defs

/-!
# Lacunary Obukhov Shell-Model Blow-Up and Zero-Gap Super-Lacunary Phase Classification

Pure-kernel Lean 4 formalization of the finite-time blow-up mechanism and a complete, zero-gap
super-lacunary regularity phase classification for the general lacunary Obukhov dyadic shell model
of the 3D incompressible Navier–Stokes and Euler equations (extending Stan Palasek, *Finite-time
blow-up in an elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026):

1. **Exact Differentiated Galerkin Energy Identity & Forced Dissipation Budget**
   (`galerkinObukhov_physical_nonlinear_flux_eq_zero`, `galerkinObukhov_shellEnergy_hasDerivAt`,
   `unforced_galerkinObukhov_shellEnergy_antitoneOn`,
   `inviscid_unforced_galerkinObukhov_shellEnergy_eq`,
   `forced_galerkinObukhov_energy_dissipation_deriv_le`).
2. **New Zero-Gap Super-Lacunary Forced Global Regularity Phase Transition (`b > α / 2` and
   Critical Resonance `b = α / 2`)**
   (`superLacunaryGrowthCeiling_bound`,
   `forced_viscous_doubleExp_global_regularity_of_b_gt_half_alpha`,
   `forced_viscous_doubleExp_critical_small_energy_regularity`):
   complements Palasek's Theorem 1.3 (`1 < b < α / 2` viscous blow-up on `N_k = N₀^(b^k)`) by
   proving that whenever `b > α / 2`, viscous dissipation `-ν N_k² = -ν N_{k-1}^(2b)` uniformly
   dominates shell amplification `N_{k-1}^α X_{k-1}(t)` across all modes `k ≥ 1` and all Galerkin
   cutoffs `K ∈ ℕ` under arbitrary smooth forcing `f`, and establishes the exact critical
   small-energy persistence threshold `2 E_max ≤ ν²` at `b = α / 2`.
3. **Sharp `α ≤ 2` Subcritical/Critical Persistence & Looi–Palasek `α < 3` Unforced Regularity**
   (`unforced_viscous_obukhov_lyapunov_bound`, `viscous_obukhov_alpha_le_two_besov_persistence`,
   `unforced_viscous_obukhov_fixed_horizon_bound`,
   `unforced_viscous_obukhov_alpha_lt_three_besov_bound_at_pos_time`).
4. **Backward Nagumo–Grönwall Trapping-Rectangle Invariance & Double-Exponential `𝒞^∞ → 𝒞^s`
   Blow-Up Analysis** (`hasDerivAt_sq_max_zero`, `backward_trapping_rectangle_invariance`,
   `doubleExp_terminal_profile_not_inShellBesov`,
   `doubleExp_terminal_profile_uniform_energy_bound`,
   `doubleExp_trapped_trajectory_inShellSmooth_before_blowup`,
   `doubleExp_viscous_deactivation_force_vanishes_near_blowup`).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesRegularityAndBlowupBarriers

open scoped BigOperators

/-! ## Section 1: Exact differentiated Galerkin energy law -/

/-- Exact cancellation of the physical `L²`-scaled nonlinear Obukhov energy flux
`∑_{k=0}^K X_k (N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² 1_{k < K}) = 0`
for all `K ∈ ℕ` and all scale sequences `S`. -/
theorem galerkinObukhov_physical_nonlinear_flux_eq_zero (S : ScaleSequence) (α : ℝ)
    (X : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) = 0 := by
  let x : ℕ → ℝ := fun j => (S.N j) ^ α * X j
  have hX : ∀ j : ℕ, X j = (S.N j) ^ (-α) * x j := by
    intro j
    dsimp [x]
    rw [← mul_assoc, ← Real.rpow_add (S.pos j), neg_add_cancel, Real.rpow_zero, one_mul]
  have hzero := obukhov_rescaled_nonlinear_flux_eq_zero S α x K
  refine Eq.trans ?_ hzero
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrel := obukhovPhysicalRHS_eq_rescaled S 0 α K x (fun _ => 0) k
  simp only [obukhovPhysicalRHS, obukhovRescaledRHS, neg_zero, zero_mul, zero_add, add_zero] at hrel
  have hlhs :
      (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
        (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0) =
      (S.N k) ^ (-α) *
        ((if k = 0 then 0 else x (k - 1) * x k) -
         (if k < K then obukhovDelta S α k * (x (k + 1)) ^ 2 else 0)) := by
    simpa [← hX] using hrel
  rw [hlhs, hX k]
  have hpow : (S.N k) ^ (-α) * (S.N k) ^ (-α) = (S.N k) ^ (-(2 * α)) := by
    rw [← Real.rpow_add (S.pos k)]
    congr 1; ring
  by_cases hkK : k < K <;> by_cases hk0 : k = 0
  · simp only [hkK, ↓reduceIte]
    simp only [hk0, ↓reduceIte]
    have hpow0 : (S.N 0) ^ (-α) * (S.N 0) ^ (-α) = (S.N 0) ^ (-(2 * α)) := by
      rw [← Real.rpow_add (S.pos 0)]; congr 1; ring
    calc ((S.N 0) ^ (-α) * x 0) * ((S.N 0) ^ (-α) * (0 - obukhovDelta S α 0 * (x 1) ^ 2))
        = ((S.N 0) ^ (-α) * (S.N 0) ^ (-α)) * (0 - obukhovDelta S α 0 * x 0 * (x 1) ^ 2) := by ring
      _ = (S.N 0) ^ (-(2 * α)) * (0 - obukhovDelta S α 0 * x 0 * (x 1) ^ 2) := by rw [hpow0]
  · simp only [hkK, hk0, ↓reduceIte]
    calc ((S.N k) ^ (-α) * x k) *
          ((S.N k) ^ (-α) * (x (k - 1) * x k - obukhovDelta S α k * (x (k + 1)) ^ 2))
        = ((S.N k) ^ (-α) * (S.N k) ^ (-α)) *
            (x (k - 1) * (x k) ^ 2 - obukhovDelta S α k * x k * (x (k + 1)) ^ 2) := by ring
      _ = (S.N k) ^ (-(2 * α)) *
            (x (k - 1) * (x k) ^ 2 - obukhovDelta S α k * x k * (x (k + 1)) ^ 2) := by rw [hpow]
  · simp only [hkK, ↓reduceIte]
    simp only [hk0, ↓reduceIte]; ring
  · simp only [hkK, hk0, ↓reduceIte]
    calc ((S.N k) ^ (-α) * x k) * ((S.N k) ^ (-α) * (x (k - 1) * x k - 0))
        = ((S.N k) ^ (-α) * (S.N k) ^ (-α)) * (x (k - 1) * (x k) ^ 2 - 0) := by ring
      _ = (S.N k) ^ (-(2 * α)) * (x (k - 1) * (x k) ^ 2 - 0) := by rw [hpow]

/-- **Exact Differentiated Energy Balance** for any `C¹` Galerkin solution of the physical
Obukhov shell ODE system (`arXiv:2605.13827v1` §2):
`(d / dt) e_K(X(t)) = -ν ∑_{k=0}^K N_k² X_k(t)² + ∑_{k=0}^K X_k(t) f_k(t)`. -/
theorem galerkinObukhov_shellEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun s => shellEnergy K (X s))
      (-ν * shellEnstrophy S K (X t) +
        ∑ k ∈ Finset.range (K + 1), X t k * f t k) t := by
  unfold shellEnergy
  have hsum :
      HasDerivAt (fun s => ∑ k ∈ Finset.range (K + 1), (X s k) ^ 2)
        (∑ k ∈ Finset.range (K + 1), 2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k) t := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun s => (X s k) ^ 2)
          (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k) t := by
      intro k hk
      have hd := (hODE k hk).pow 2
      convert hd using 1
      ring
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
  have hmul := hsum.const_mul ((1 : ℝ) / 2)
  convert hmul using 1
  have hflux := galerkinObukhov_physical_nonlinear_flux_eq_zero S α (X t) K
  unfold shellEnstrophy obukhovPhysicalRHS
  have hexpand :
      ((1 : ℝ) / 2) *
        (∑ k ∈ Finset.range (K + 1),
          2 * X t k *
            (-ν * (S.N k) ^ 2 * X t k +
              (if k = 0 then 0 else (S.N (k - 1)) ^ α * X t (k - 1) * X t k) -
              (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) + f t k)) =
      -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
        (∑ k ∈ Finset.range (K + 1),
          X t k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X t (k - 1) * X t k) -
                   (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0))) +
        (∑ k ∈ Finset.range (K + 1), X t k * f t k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, hflux, add_zero]

/-- Unforced (`f ≡ 0`) viscous (`ν ≥ 0`) Galerkin Obukhov trajectories have non-increasing kinetic
energy on every closed time interval `[a, b]`. -/
theorem unforced_galerkinObukhov_shellEnergy_antitoneOn (S : ScaleSequence) {ν α : ℝ}
    (hν : 0 ≤ ν) (K : ℕ) (X : ℝ → ℕ → ℝ) {a b : ℝ}
    (hODE : ∀ t ∈ Set.Icc a b, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s k) (obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) k) t) :
    AntitoneOn (fun s => shellEnergy K (X s)) (Set.Icc a b) := by
  have hE_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => shellEnergy K (X s)) (-ν * shellEnstrophy S K (X t)) t := by
    intro t ht
    have hd := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X (fun _ _ => 0) t (hODE t ht)
    simpa using hd
  have hcont : ContinuousOn (fun s => shellEnergy K (X s)) (Set.Icc a b) := by
    intro t ht
    exact (hE_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => shellEnergy K (X s)) (interior (Set.Icc a b)) := by
    intro t ht
    exact (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff ?_
  intro t ht
  rw [(hE_deriv t (interior_subset ht)).deriv]
  have henst : 0 ≤ shellEnstrophy S K (X t) := by
    unfold shellEnstrophy
    exact Finset.sum_nonneg fun k _ => by positivity
  nlinarith

/-- Exact kinetic-energy conservation for the inviscid (`ν = 0`), unforced (`f ≡ 0`) Galerkin
Obukhov shell model on `[a, b]`. -/
theorem inviscid_unforced_galerkinObukhov_shellEnergy_eq (S : ScaleSequence) (α : ℝ) (K : ℕ)
    (X : ℝ → ℕ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hODE : ∀ t ∈ Set.Icc a b, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s k) (obukhovPhysicalRHS S 0 α K (X t) (fun _ => 0) k) t) :
    shellEnergy K (X b) = shellEnergy K (X a) := by
  have hE_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => shellEnergy K (X s)) 0 t := by
    intro t ht
    have hd := galerkinObukhov_shellEnergy_hasDerivAt S 0 α K X (fun _ _ => 0) t (hODE t ht)
    simpa using hd
  have hanti : AntitoneOn (fun s => shellEnergy K (X s)) (Set.Icc a b) :=
    unforced_galerkinObukhov_shellEnergy_antitoneOn S le_rfl K X hODE
  have hmono : MonotoneOn (fun s => shellEnergy K (X s)) (Set.Icc a b) := by
    have hcont : ContinuousOn (fun s => shellEnergy K (X s)) (Set.Icc a b) :=
      fun t ht => (hE_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun s => shellEnergy K (X s)) (interior (Set.Icc a b)) :=
      fun t ht => (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff ?_
    intro t ht
    rw [(hE_deriv t (interior_subset ht)).deriv]
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  exact le_antisymm (hanti ha hb hab) (hmono ha hb hab)


/-- Forced viscous Galerkin energy-enstrophy inequality: for `ν > 0`, absorbing `∑ X_k f_k` into
half of the enstrophy dissipation `(ν / 2) ∑ N_k² X_k²` yields
`d/dt e_K(X(t)) + (ν / 2) ∑_{k=0}^K N_k² X_k(t)² ≤ (1 / (2 ν N₀²)) ∑_{k=0}^K f_k(t)²`. -/
theorem forced_galerkinObukhov_energy_dissipation_deriv_le (S : ScaleSequence) {ν : ℝ}
    (hν : 0 < ν) (K : ℕ) (X f : ℕ → ℝ) :
    -ν * shellEnstrophy S K X + (∑ k ∈ Finset.range (K + 1), X k * f k) +
      (ν / 2) * shellEnstrophy S K X ≤
      (1 / (2 * ν * (S.N 0) ^ 2)) * ∑ k ∈ Finset.range (K + 1), (f k) ^ 2 := by
  unfold shellEnstrophy
  have hN0 : 0 < S.N 0 := S.pos 0
  have hterm : ∀ k ∈ Finset.range (K + 1),
      -(ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2) + X k * f k ≤
        (1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2 := by
    intro k _
    have hNk : S.N 0 ≤ S.N k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_rfl
      · exact le_of_lt (S.strictMono hk)
    have hNk_pos : 0 < S.N k := S.pos k
    have hsq : 0 ≤ (ν * S.N k * X k - f k / S.N k) ^ 2 := sq_nonneg _
    have h1 : X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2) ≤
        (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) := by
      have hne : S.N k ≠ 0 := hNk_pos.ne'
      have hνne : ν ≠ 0 := hν.ne'
      have hexp :
          (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) -
            (X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2)) =
          (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) := by
        field_simp [hne, hνne]
        ring
      have hnonneg : 0 ≤ (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) :=
        div_nonneg hsq (by positivity)
      linarith
    have h2 : (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) ≤
        (1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2 := by
      have hden_le : 2 * ν * (S.N 0) ^ 2 ≤ 2 * ν * (S.N k) ^ 2 := by
        have hsq_le : (S.N 0) ^ 2 ≤ (S.N k) ^ 2 :=
          pow_le_pow_left₀ hN0.le hNk 2
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg (f k)) (by positivity) hden_le
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

/-- Pointwise single-shell bound from the truncated kinetic energy: for every `j ≤ K`,
`(X j)² ≤ 2 e_K(X)` and `|X j| ≤ √(2 e_K(X))`. -/
theorem abs_mode_le_sqrt_two_mul_shellEnergy {K j : ℕ} (hj : j ≤ K) (X : ℕ → ℝ) :
    |X j| ≤ Real.sqrt (2 * shellEnergy K X) := by
  have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle : (X j) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (X k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (X k)) hj_mem
  have h2 : (X j) ^ 2 ≤ 2 * shellEnergy K X := by
    unfold shellEnergy
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

/-! ## Section 2: Zero-gap super-lacunary forced regularity phase transition (`b > α / 2` & `b = α / 2`) -/

/-- Exact power-scaling identity on double-exponential shells `N_k = N₀^(b^k)`: for every `k ≥ 1`,
`(N_{k-1})^α = (N_k)^(α / b)`. -/
theorem doubleExpScale_prev_rpow_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (α : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ α =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (α / b) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hb0 : b ≠ 0 := (lt_trans zero_lt_one hb).ne'
  change (N₀ ^ (b ^ (k - 1))) ^ α = (N₀ ^ (b ^ k)) ^ (α / b)
  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
  congr 1
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_rhs => rw [hk_eq, pow_succ]
  field_simp [hb0]

/-- Explicit uniform shell-amplification ceiling `Λ_*(ν, α, b, A)` for `0 < α < 2 b` and `ν > 0`,
obtained by weighted Young completion of `-ν u² + (|A| + 1) u^(α / b)` across all `u > 0`. -/
noncomputable def superLacunaryGrowthCeiling (ν α b A : ℝ) : ℝ :=
  let p := α / b
  let w₂ := (2 - p) / 2
  w₂ * ((|A| + 1) * (2 * ν / p) ^ (-p / 2)) ^ (1 / w₂)

theorem superLacunaryGrowthCeiling_nonneg {ν α b : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hb : α / 2 < b) (A : ℝ) :
    0 ≤ superLacunaryGrowthCeiling ν α b A := by
  unfold superLacunaryGrowthCeiling
  have hb_pos : 0 < b := lt_trans (half_pos hα) hb
  have hp_lt_two : α / b < 2 := by
    rw [div_lt_iff₀ hb_pos]; linarith
  have hp_pos : 0 < α / b := div_pos hα hb_pos
  have hw₂ : 0 < (2 - α / b) / 2 := by linarith
  have hbase : 0 ≤ (|A| + 1) * (2 * ν / (α / b)) ^ (-(α / b) / 2) := by
    refine mul_nonneg (by positivity) ?_
    exact Real.rpow_nonneg (div_nonneg (by positivity) hp_pos.le) _
  exact mul_nonneg hw₂.le (Real.rpow_nonneg hbase _)

/-- **Uniform Super-Lacunary Dissipation Dominance Lemma**:
Whenever `b > α / 2` (`α > 0`, `ν > 0`), for every `u > 0` and every `X_prev` with
`|X_prev| ≤ |A|`, `-ν u² + u^(α / b) X_prev ≤ superLacunaryGrowthCeiling ν α b A`. -/
theorem superLacunaryGrowthCeiling_bound {ν α b A u X_prev : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hb : α / 2 < b) (hu : 0 < u) (hX : |X_prev| ≤ |A|) :
    -ν * u ^ 2 + u ^ (α / b) * X_prev ≤ superLacunaryGrowthCeiling ν α b A := by
  have hb_pos : 0 < b := lt_trans (half_pos hα) hb
  set p : ℝ := α / b
  have hp_pos : 0 < p := div_pos hα hb_pos
  have hp_lt_two : p < 2 := by
    dsimp [p]; rw [div_lt_iff₀ hb_pos]; linarith
  set w₁ : ℝ := p / 2
  set w₂ : ℝ := (2 - p) / 2
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₂_pos : 0 < w₂ := by dsimp [w₂]; linarith
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
  set B : ℝ := |A| + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set c : ℝ := 2 * ν / p
  have hc_pos : 0 < c := div_pos (by positivity) hp_pos
  set z₁ : ℝ := c * u ^ 2
  set z₂ : ℝ := (B * c ^ (-w₁)) ^ (1 / w₂)
  have hz₁ : 0 ≤ z₁ := by dsimp [z₁]; positivity
  have hz₂ : 0 ≤ z₂ := by
    dsimp [z₂]
    exact Real.rpow_nonneg (mul_nonneg hB_pos.le (Real.rpow_nonneg hc_pos.le _)) _
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂_pos.le hz₁ hz₂ hw_sum
  have hz₁_pow : z₁ ^ w₁ = c ^ w₁ * u ^ p := by
    dsimp [z₁]
    rw [Real.mul_rpow hc_pos.le (sq_nonneg u), ← Real.rpow_natCast u 2,
      ← Real.rpow_mul hu.le]
    congr 2
    dsimp [w₁]; ring
  have hz₂_pow : z₂ ^ w₂ = B * c ^ (-w₁) := by
    dsimp [z₂]
    have hbase_pos : 0 < B * c ^ (-w₁) := mul_pos hB_pos (Real.rpow_pos_of_pos hc_pos _)
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hw₂_pos.ne', Real.rpow_one]
  have hprod : z₁ ^ w₁ * z₂ ^ w₂ = B * u ^ p := by
    rw [hz₁_pow, hz₂_pow]
    have hcancel : c ^ w₁ * c ^ (-w₁) = 1 := by
      rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
    calc (c ^ w₁ * u ^ p) * (B * c ^ (-w₁))
        = B * u ^ p * (c ^ w₁ * c ^ (-w₁)) := by ring
      _ = B * u ^ p := by rw [hcancel, mul_one]
  have hw₁z₁ : w₁ * z₁ = ν * u ^ 2 := by
    dsimp [w₁, z₁, c]
    field_simp [hp_pos.ne']
  have hX_le_B : X_prev ≤ B := by
    have h1 : X_prev ≤ |X_prev| := le_abs_self X_prev
    dsimp [B]; linarith
  have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have hstep1 : u ^ p * X_prev ≤ B * u ^ p := by nlinarith
  have hceil_eq : w₂ * z₂ = superLacunaryGrowthCeiling ν α b A := by
    unfold superLacunaryGrowthCeiling
    dsimp [p, w₁, w₂, z₂, B, c]
    rw [neg_div]
  linarith

/-- **Zero-Gap Super-Lacunary Forced Global Regularity Theorem (`b > α / 2`)**:
Complementing Palasek's Theorem 1.3 (`1 < b < α / 2` finite-time viscous blow-up on
`N_k = N₀^(b^k)`), whenever `b > α / 2` (`α > 0`, `ν > 0`), **every** non-negative `C¹` Galerkin
solution `X` of the forced viscous double-exponential Obukhov system on `[0, T]` with kinetic
energy budget `e_K(X(t)) ≤ E_max` and cumulative `𝒞^s` forcing integral `G_s` (`G_s(0) = 0`,
`G_s'(t) ≥ N_k^s |f_k(t)|`) satisfies the uniform-in-`(K, k)` Besov bound
`N_k^s X_k(T) ≤ exp(Λ_* T) (N_k^s X_k(0) + G_s(T))`. -/
theorem forced_viscous_doubleExp_global_regularity_of_b_gt_half_alpha
    {N₀ b ν α s E_max T : ℝ} (hN₀ : 1 < N₀) (hb_one : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hb : α / 2 < b) (_hE : 0 ≤ E_max) (hT : 0 ≤ T)
    (K : ℕ) (X f : ℝ → ℕ → ℝ) (G_s : ℝ → ℝ) (F_s : ℝ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb_one) ν α K (X t) (f t) k) t)
    (hnonneg : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K, 0 ≤ X t k)
    (henergy : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max)
    (hG0 : G_s 0 = 0)
    (hG_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt G_s (F_s t) t)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K,
      ((doubleExpScale N₀ b hN₀ hb_one).N k) ^ s * |f t k| ≤ F_s t) :
    ∀ k ≤ K,
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X T) k ≤
        Real.exp (superLacunaryGrowthCeiling ν α b (Real.sqrt (2 * E_max)) * T) *
          (shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X 0) k + G_s T) := by
  intro k hk
  let S := doubleExpScale N₀ b hN₀ hb_one
  let Λ := superLacunaryGrowthCeiling ν α b (Real.sqrt (2 * E_max))
  have hΛ_nonneg : 0 ≤ Λ := superLacunaryGrowthCeiling_nonneg hν hα hb _
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hNs_pos : 0 < (S.N k) ^ s := Real.rpow_pos_of_pos (S.pos k) s
  let Φ : ℝ → ℝ := fun t => Real.exp (-Λ * t) * ((S.N k) ^ s * X t k) - G_s t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T,
      ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hexp_d : HasDerivAt (fun τ => Real.exp (-Λ * τ)) (Real.exp (-Λ * t) * (-Λ)) t := by
      have hlin : HasDerivAt (fun τ => -Λ * τ) (-Λ) t := by
        simpa using (hasDerivAt_id t).const_mul (-Λ)
      exact hlin.exp
    have hXk_d : HasDerivAt (fun τ => (S.N k) ^ s * X τ k)
        ((S.N k) ^ s * obukhovPhysicalRHS S ν α K (X t) (f t) k) t :=
      (hODE t ht k hk_mem).const_mul ((S.N k) ^ s)
    have hprod_d := hexp_d.mul hXk_d
    have hfull_d := hprod_d.sub (hG_deriv t ht)
    refine ⟨_, hfull_d, ?_⟩
    have hrate_le : obukhovPhysicalRHS S ν α K (X t) (f t) k ≤ Λ * X t k + |f t k| := by
      unfold obukhovPhysicalRHS
      have hdrop_next : 0 ≤ (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
        · exact le_rfl
      have hfk_le : f t k ≤ |f t k| := le_abs_self (f t k)
      have hXk_nonneg : 0 ≤ X t k := hnonneg t ht k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [↓reduceIte]
        have hneg : -ν * (S.N 0) ^ 2 * X t 0 ≤ 0 := by
          have : 0 ≤ ν * (S.N 0) ^ 2 * X t 0 := by positivity
          linarith
        have hΛX : 0 ≤ Λ * X t 0 := mul_nonneg hΛ_nonneg hXk_nonneg
        linarith
      · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
        simp only [hk0, ↓reduceIte]
        have hprev_eq : (S.N (k - 1)) ^ α = (S.N k) ^ (α / b) :=
          doubleExpScale_prev_rpow_eq hN₀ hb_one α hk_pos
        have hXprev_abs : |X t (k - 1)| ≤ |Real.sqrt (2 * E_max)| := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy (Nat.le_trans (Nat.sub_le k 1) hk) (X t))
            (Real.sqrt_le_sqrt (by linarith [henergy t ht]))
        have hceil := superLacunaryGrowthCeiling_bound hν hα hb (S.pos k) hXprev_abs
        rw [← hprev_eq] at hceil
        have hmul_Xk : (-ν * (S.N k) ^ 2 + (S.N (k - 1)) ^ α * X t (k - 1)) * X t k ≤ Λ * X t k :=
          mul_le_mul_of_nonneg_right hceil hXk_nonneg
        linarith
    have hexp_le_one : Real.exp (-Λ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have ht0 : 0 ≤ t := ht.1
      nlinarith
    have hexp_pos : 0 < Real.exp (-Λ * t) := Real.exp_pos _
    have hf_k := hf_bound t ht k hk
    have hstep1 :
        Real.exp (-Λ * t) * (-Λ) * ((S.N k) ^ s * X t k) +
          Real.exp (-Λ * t) * ((S.N k) ^ s * obukhovPhysicalRHS S ν α K (X t) (f t) k) ≤
        Real.exp (-Λ * t) * ((S.N k) ^ s * |f t k|) := by
      have h1 :
          (S.N k) ^ s * obukhovPhysicalRHS S ν α K (X t) (f t) k ≤
            (S.N k) ^ s * (Λ * X t k + |f t k|) :=
        mul_le_mul_of_nonneg_left hrate_le hNs_pos.le
      have h2 :
          Real.exp (-Λ * t) * ((S.N k) ^ s * obukhovPhysicalRHS S ν α K (X t) (f t) k) ≤
            Real.exp (-Λ * t) * ((S.N k) ^ s * (Λ * X t k + |f t k|)) :=
        mul_le_mul_of_nonneg_left h1 hexp_pos.le
      linarith
    have hstep2 : Real.exp (-Λ * t) * ((S.N k) ^ s * |f t k|) ≤ F_s t := by
      calc Real.exp (-Λ * t) * ((S.N k) ^ s * |f t k|)
          ≤ 1 * ((S.N k) ^ s * |f t k|) :=
            mul_le_mul_of_nonneg_right hexp_le_one (by positivity)
        _ ≤ F_s t := by rw [one_mul]; exact hf_k
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht
      rcases hΦ_deriv t ht with ⟨d, hd, _⟩
      exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht
      rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht
    rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_nonpos⟩
    rw [hd.deriv]
    exact hd_nonpos
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hΦ_le : Φ T ≤ Φ 0 := hanti h0_mem hT_mem hT
  dsimp [Φ] at hΦ_le
  rw [mul_zero, Real.exp_zero, one_mul, hG0, sub_zero] at hΦ_le
  have h1 : Real.exp (-Λ * T) * ((S.N k) ^ s * X T k) ≤ (S.N k) ^ s * X 0 k + G_s T := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Λ * T)).le
  have hexp_cancel : Real.exp (Λ * T) * (Real.exp (-Λ * T) * ((S.N k) ^ s * X T k)) =
      (S.N k) ^ s * X T k := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : Λ * T + -Λ * T = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  unfold shellBesovTerm
  rw [abs_of_nonneg (hnonneg T hT_mem k hk), abs_of_nonneg (hnonneg 0 h0_mem k hk)]
  exact hmul

/-- **Critical Scale-Dissipation Resonance Threshold (`b = α / 2`)**:
At the exact super-lacunary boundary `b = α / 2` (where `N_{k-1}^α = N_k²` for every `k ≥ 1`),
every non-negative forced Galerkin trajectory obeying the critical small-energy condition
`2 E_max ≤ ν²` satisfies `N_k^s X_k(T) ≤ N_k^s X_k(0) + G_s(T)` uniformly across all `k ≤ K`. -/
theorem forced_viscous_doubleExp_critical_small_energy_regularity
    {N₀ b ν α s E_max T : ℝ} (hN₀ : 1 < N₀) (hb_one : 1 < b) (hν : 0 < ν)
    (hb_eq : b = α / 2) (hE_small : 2 * E_max ≤ ν ^ 2) (hT : 0 ≤ T)
    (K : ℕ) (X f : ℝ → ℕ → ℝ) (G_s F_s : ℝ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb_one) ν α K (X t) (f t) k) t)
    (hnonneg : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K, 0 ≤ X t k)
    (henergy : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max)
    (hG0 : G_s 0 = 0)
    (hG_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt G_s (F_s t) t)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K,
      ((doubleExpScale N₀ b hN₀ hb_one).N k) ^ s * |f t k| ≤ F_s t) :
    ∀ k ≤ K,
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X T) k ≤
        shellBesovTerm (doubleExpScale N₀ b hN₀ hb_one) s (X 0) k + G_s T := by
  intro k hk
  let S := doubleExpScale N₀ b hN₀ hb_one
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hNs_pos : 0 < (S.N k) ^ s := Real.rpow_pos_of_pos (S.pos k) s
  let Φ : ℝ → ℝ := fun t => (S.N k) ^ s * X t k - G_s t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hd := ((hODE t ht k hk_mem).const_mul ((S.N k) ^ s)).sub (hG_deriv t ht)
    refine ⟨_, hd, ?_⟩
    have hrate_le : obukhovPhysicalRHS S ν α K (X t) (f t) k ≤ |f t k| := by
      unfold obukhovPhysicalRHS
      have hdrop_next : 0 ≤ (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
        · exact le_rfl
      have hfk_le : f t k ≤ |f t k| := le_abs_self (f t k)
      have hXk_nonneg : 0 ≤ X t k := hnonneg t ht k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [↓reduceIte]
        have hneg : -ν * (S.N 0) ^ 2 * X t 0 ≤ 0 := by
          have : 0 ≤ ν * (S.N 0) ^ 2 * X t 0 := by positivity
          linarith
        linarith
      · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
        simp only [hk0, ↓reduceIte]
        have hprev_eq : (S.N (k - 1)) ^ α = (S.N k) ^ 2 := by
          rw [doubleExpScale_prev_rpow_eq hN₀ hb_one α hk_pos]
          have hdiv : α / b = 2 := by
            have hα_pos : 0 < α := by linarith
            rw [hb_eq]; field_simp [hα_pos.ne']
          rw [hdiv, Real.rpow_two]
        have hXprev_le : X t (k - 1) ≤ ν := by
          have h1 := abs_mode_le_sqrt_two_mul_shellEnergy
            (Nat.le_trans (Nat.sub_le k 1) hk) (X t)
          have h2 : Real.sqrt (2 * shellEnergy K (X t)) ≤ ν := by
            rw [← Real.sqrt_sq hν.le]
            exact Real.sqrt_le_sqrt (le_trans (by linarith [henergy t ht]) hE_small)
          exact le_trans (le_abs_self _) (le_trans h1 h2)
        rw [hprev_eq]
        have hcoeff_nonpos : (-ν + X t (k - 1)) * ((S.N k) ^ 2 * X t k) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
    have h1 : (S.N k) ^ s * obukhovPhysicalRHS S ν α K (X t) (f t) k ≤ (S.N k) ^ s * |f t k| :=
      mul_le_mul_of_nonneg_left hrate_le hNs_pos.le
    linarith [hf_bound t ht k hk]
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hΦ_le : Φ T ≤ Φ 0 := hanti h0_mem hT_mem hT
  dsimp [Φ] at hΦ_le
  rw [hG0, sub_zero] at hΦ_le
  unfold shellBesovTerm
  rw [abs_of_nonneg (hnonneg T hT_mem k hk), abs_of_nonneg (hnonneg 0 h0_mem k hk)]
  linarith

/-! ## Section 3: Sharp `α ≤ 2` global persistence & Looi–Palasek `α < 3` unforced persistence -/

/-- Exact instantaneous Lyapunov bound for positive unforced viscous Galerkin trajectories:
`X_k(t) ≤ X_k(0) exp((N_{k-1}^(2(α - 1)) / (4 ν² N_k²)) (e_K(X(0)) - e_K(X(t))))` for `1 ≤ k ≤ K`. -/
theorem unforced_viscous_obukhov_lyapunov_bound (S : ScaleSequence) {ν α T : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (K : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (X : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s j) (obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) j) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < X t k) :
    X T k ≤ X 0 k * Real.exp
      (((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2)) *
        (shellEnergy K (X 0) - shellEnergy K (X T))) := by
  let c_k : ℝ := (S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2)
  let Φ : ℝ → ℝ := fun t => Real.log (X t k) + c_k * shellEnergy K (X t)
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkK)
  have hkm_mem : k - 1 ∈ Finset.range (K + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le k 1) hkK))
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hlog := (hODE t ht k hk_mem).log (hpos t ht).ne'
    have hE := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X (fun _ _ => 0) t (hODE t ht)
    have hE0 : HasDerivAt (fun s => shellEnergy K (X s)) (-ν * shellEnstrophy S K (X t)) t := by
      simpa using hE
    have hfull := hlog.add (hE0.const_mul c_k)
    refine ⟨_, hfull, ?_⟩
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk1
    have hdiv_le :
        obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) k / X t k ≤
          -ν * (S.N k) ^ 2 + (S.N (k - 1)) ^ α * X t (k - 1) := by
      unfold obukhovPhysicalRHS
      simp only [hk0, ↓reduceIte, add_zero]
      have hdrop : 0 ≤ (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
        · exact le_rfl
      have hnum :
          -ν * (S.N k) ^ 2 * X t k + (S.N (k - 1)) ^ α * X t (k - 1) * X t k -
            (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) ≤
          (-ν * (S.N k) ^ 2 + (S.N (k - 1)) ^ α * X t (k - 1)) * X t k := by
        linarith
      exact (div_le_iff₀ (hpos t ht)).mpr hnum
    have henst_ge : (S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2 ≤ shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      exact Finset.single_le_sum (f := fun j => (S.N j) ^ 2 * (X t j) ^ 2)
        (fun j _ => by positivity) hkm_mem
    have hc_nonneg : 0 ≤ c_k := by
      dsimp [c_k]
      exact div_nonneg (Real.rpow_pos_of_pos (S.pos (k - 1)) _).le (by positivity)
    have hE_term :
        c_k * (-ν * shellEnstrophy S K (X t)) ≤
          -(c_k * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)) := by
      have : c_k * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2) ≤
          c_k * ν * shellEnstrophy S K (X t) :=
        mul_le_mul_of_nonneg_left henst_ge (mul_nonneg hc_nonneg hν.le)
      linarith
    have hkm_pos : 0 < S.N (k - 1) := S.pos (k - 1)
    have hk_pos : 0 < S.N k := S.pos k
    have hpow_id : (S.N (k - 1)) ^ (2 * (α - 1)) * (S.N (k - 1)) ^ 2 = (S.N (k - 1)) ^ (2 * α) := by
      rw [← Real.rpow_natCast (S.N (k - 1)) 2, ← Real.rpow_add hkm_pos]
      congr 1; push_cast; ring
    have hsq_complete :
        -ν * (S.N k) ^ 2 + (S.N (k - 1)) ^ α * X t (k - 1) -
          (c_k * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)) =
        -((2 * ν * (S.N k) ^ 2 - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 /
          (4 * ν * (S.N k) ^ 2)) := by
      dsimp [c_k]
      have hpow2 : ((S.N (k - 1)) ^ α) ^ 2 = (S.N (k - 1)) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((S.N (k - 1)) ^ α) 2, ← Real.rpow_mul hkm_pos.le]
        congr 1; push_cast; ring
      have h1 :
          ((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2)) * ν *
            ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2) =
          ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 / (4 * ν * (S.N k) ^ 2) := by
        have hνne : ν ≠ 0 := hν.ne'
        have hNne : S.N k ≠ 0 := hk_pos.ne'
        calc ((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2)) * ν *
              ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)
            = ((S.N (k - 1)) ^ (2 * (α - 1)) * (S.N (k - 1)) ^ 2) * (X t (k - 1)) ^ 2 * ν /
                (4 * ν ^ 2 * (S.N k) ^ 2) := by ring
          _ = ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 * ν /
                (4 * ν ^ 2 * (S.N k) ^ 2) := by rw [hpow_id, hpow2]
          _ = ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 / (4 * ν * (S.N k) ^ 2) := by
                field_simp [hνne, hNne]
      rw [h1]
      field_simp [hν.ne', hk_pos.ne']
      ring
    have hsq_nonpos :
        -((2 * ν * (S.N k) ^ 2 - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 /
          (4 * ν * (S.N k) ^ 2)) ≤ 0 := by
      have : 0 ≤ (2 * ν * (S.N k) ^ 2 - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 /
          (4 * ν * (S.N k) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hΦ_le : Φ T ≤ Φ 0 := hanti h0_mem hT_mem hT
  dsimp [Φ] at hΦ_le
  have hlog_le : Real.log (X T k) ≤
      Real.log (X 0 k) + c_k * (shellEnergy K (X 0) - shellEnergy K (X T)) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hpos T hT_mem), Real.exp_add, Real.exp_log (hpos 0 h0_mem)] at hexp
  exact hexp

/-- **Sharp `α ≤ 2` Subcritical/Critical Global Viscous Regularity Theorem**
(`arXiv:2605.13827v1` Remark 1.5, uniform across all scale sequences `S`, all Galerkin cutoffs
`K ∈ ℕ`, and all horizons `T ≥ 0`):
for `α ≤ 2`, `N_k^s X_k(T) ≤ exp(e_K(X(0)) / (4 ν²)) · N_k^s X_k(0)` for every `k ≤ K`. -/
theorem viscous_obukhov_alpha_le_two_besov_persistence (S : ScaleSequence) {ν α s T : ℝ}
    (hν : 0 < ν) (hα : α ≤ 2) (hT : 0 ≤ T) (K : ℕ) (X : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ j) (obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) j) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K, 0 < X t k) :
    ∀ k ≤ K,
      shellBesovTerm S s (X T) k ≤
        Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2)) * shellBesovTerm S s (X 0) k := by
  intro k hkK
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hET_nonneg : 0 ≤ shellEnergy K (X T) := by
    unfold shellEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hE0_nonneg : 0 ≤ shellEnergy K (X 0) := by
    unfold shellEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  unfold shellBesovTerm
  rw [abs_of_pos (hpos T hT_mem k hkK), abs_of_pos (hpos 0 h0_mem k hkK)]
  have hNs_pos : 0 < (S.N k) ^ s := Real.rpow_pos_of_pos (S.pos k) s
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- Mode k = 0 is monotonically decreasing since X_0' = -ν N_0^2 X_0 - N_0^α X_1^2 ≤ 0
    have h0_anti : AntitoneOn (fun t => X t 0) (Set.Icc 0 T) := by
      have h0_mem_range : (0 : ℕ) ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
      have hcont : ContinuousOn (fun t => X t 0) (Set.Icc 0 T) :=
        fun t ht => (hODE t ht 0 h0_mem_range).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun t => X t 0) (interior (Set.Icc 0 T)) :=
        fun t ht => (hODE t (interior_subset ht) 0 h0_mem_range).differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
      intro t ht
      rw [(hODE t (interior_subset ht) 0 h0_mem_range).deriv]
      unfold obukhovPhysicalRHS
      simp only [↓reduceIte, add_zero]
      have h1 : -ν * (S.N 0) ^ 2 * X t 0 ≤ 0 := by
        have : 0 ≤ ν * (S.N 0) ^ 2 * X t 0 :=
          mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) (hpos t (interior_subset ht) 0 (Nat.zero_le K)).le
        linarith
      have h2 : 0 ≤ (if 0 < K then (S.N 0) ^ α * (X t 1) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) α).le (sq_nonneg _)
        · exact le_rfl
      linarith
    have hXT_le : X T 0 ≤ X 0 0 := h0_anti h0_mem hT_mem hT
    have hexp_ge_one : 1 ≤ Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2)) :=
      Real.one_le_exp (div_nonneg hE0_nonneg (by positivity))
    calc (S.N 0) ^ s * X T 0
        ≤ 1 * ((S.N 0) ^ s * X 0 0) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hXT_le hNs_pos.le
      _ ≤ Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2)) * ((S.N 0) ^ s * X 0 0) :=
          mul_le_mul_of_nonneg_right hexp_ge_one
            (mul_nonneg hNs_pos.le (hpos 0 h0_mem 0 hkK).le)
  · have hlyap := unforced_viscous_obukhov_lyapunov_bound S hν hT K hk1 hkK X hODE
      (fun t ht => hpos t ht k hkK)
    have hratio_le_one : (S.N (k - 1)) ^ (2 * (α - 1)) / (S.N k) ^ 2 ≤ 1 := by
      have hkm_one : 1 ≤ S.N (k - 1) := (S.one_lt (k - 1)).le
      have hkm_lt_k : S.N (k - 1) ≤ S.N k :=
        (S.strictMono (Nat.sub_lt hk1 Nat.zero_lt_one)).le
      have hexp_le : 2 * (α - 1) ≤ (2 : ℝ) := by linarith
      have hpow1 : (S.N (k - 1)) ^ (2 * (α - 1)) ≤ (S.N (k - 1)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hkm_one hexp_le
      rw [Real.rpow_two] at hpow1
      have hpow2 : (S.N (k - 1)) ^ 2 ≤ (S.N k) ^ 2 :=
        pow_le_pow_left₀ (S.pos (k - 1)).le hkm_lt_k 2
      exact (div_le_one (sq_pos_of_pos (S.pos k))).mpr (le_trans hpow1 hpow2)
    have hE_anti := unforced_galerkinObukhov_shellEnergy_antitoneOn S hν.le K X hODE
    have hE_diff_nonneg : 0 ≤ shellEnergy K (X 0) - shellEnergy K (X T) := by
      linarith [hE_anti h0_mem hT_mem hT]
    have hE_diff_le : shellEnergy K (X 0) - shellEnergy K (X T) ≤ shellEnergy K (X 0) := by
      linarith
    have hexp_arg_le :
        ((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2)) *
          (shellEnergy K (X 0) - shellEnergy K (X T)) ≤
        shellEnergy K (X 0) / (4 * ν ^ 2) := by
      have hrewrite :
          (S.N (k - 1)) ^ (2 * (α - 1)) / (4 * ν ^ 2 * (S.N k) ^ 2) =
          ((S.N (k - 1)) ^ (2 * (α - 1)) / (S.N k) ^ 2) / (4 * ν ^ 2) := by
        ring
      rw [hrewrite]
      calc (((S.N (k - 1)) ^ (2 * (α - 1)) / (S.N k) ^ 2) / (4 * ν ^ 2)) *
            (shellEnergy K (X 0) - shellEnergy K (X T))
          ≤ (1 / (4 * ν ^ 2)) * (shellEnergy K (X 0) - shellEnergy K (X T)) := by
            refine mul_le_mul_of_nonneg_right ?_ hE_diff_nonneg
            exact div_le_div_of_nonneg_right hratio_le_one (by positivity)
        _ ≤ (1 / (4 * ν ^ 2)) * shellEnergy K (X 0) :=
            mul_le_mul_of_nonneg_left hE_diff_le (by positivity)
        _ = shellEnergy K (X 0) / (4 * ν ^ 2) := by ring
    have hXT_bound : X T k ≤ X 0 k * Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2)) :=
      le_trans hlyap (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg_le)
        (hpos 0 h0_mem k hkK).le)
    calc (S.N k) ^ s * X T k
        ≤ (S.N k) ^ s * (X 0 k * Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2))) :=
          mul_le_mul_of_nonneg_left hXT_bound hNs_pos.le
      _ = Real.exp (shellEnergy K (X 0) / (4 * ν ^ 2)) * ((S.N k) ^ s * X 0 k) := by ring

/-- **Quantitative Looi–Palasek Fixed-Horizon Unforced Viscous Bound**
(`arXiv:2605.13827v1` §1.3.2):
for every `ν > 0`, `T > 0`, and positive unforced Galerkin trajectory `X`, every shell `1 ≤ k ≤ K`
satisfies `X_k(T) ≤ X_k(0) exp(-ν N_k² T + N_{k-1}^(α - 1) √(e_K(X(0)) T / ν))`. -/
theorem unforced_viscous_obukhov_fixed_horizon_bound (S : ScaleSequence) {ν α T : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (K : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (X : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s j) (obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) j) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < X t k) :
    X T k ≤ X 0 k * Real.exp
      (-ν * (S.N k) ^ 2 * T +
        (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν)) := by
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkK)
  have hkm_mem : k - 1 ∈ Finset.range (K + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le k 1) hkK))
  have hE0_pos : 0 < shellEnergy K (X 0) := by
    unfold shellEnergy
    have hpos_k : 0 < (X 0 k) ^ 2 := sq_pos_of_pos (hpos 0 ⟨le_rfl, hT.le⟩)
    have hle : (X 0 k) ^ 2 ≤ ∑ j ∈ Finset.range (K + 1), (X 0 j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) hk_mem
    linarith
  let c : ℝ := (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) / (4 * ν * T))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact mul_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) _)
      (Real.sqrt_pos.mpr (div_pos hE0_pos (by positivity)))
  let μ : ℝ := (S.N (k - 1)) ^ (2 * (α - 1)) / (4 * c * ν)
  let Ψ : ℝ → ℝ := fun t => Real.log (X t k) + (ν * (S.N k) ^ 2 - c) * t + μ * shellEnergy K (X t)
  have hΨ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hlog := (hODE t ht k hk_mem).log (hpos t ht).ne'
    have hlin : HasDerivAt (fun s => (ν * (S.N k) ^ 2 - c) * s) (ν * (S.N k) ^ 2 - c) t := by
      simpa using (hasDerivAt_id t).const_mul (ν * (S.N k) ^ 2 - c)
    have hE := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X (fun _ _ => 0) t (hODE t ht)
    have hE0 : HasDerivAt (fun s => shellEnergy K (X s)) (-ν * shellEnstrophy S K (X t)) t := by
      simpa using hE
    have hfull := (hlog.add hlin).add (hE0.const_mul μ)
    refine ⟨_, hfull, ?_⟩
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk1
    have hdiv_le :
        obukhovPhysicalRHS S ν α K (X t) (fun _ => 0) k / X t k ≤
          -ν * (S.N k) ^ 2 + (S.N (k - 1)) ^ α * X t (k - 1) := by
      unfold obukhovPhysicalRHS
      simp only [hk0, ↓reduceIte, add_zero]
      have hdrop : 0 ≤ (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
        · exact le_rfl
      exact (div_le_iff₀ (hpos t ht)).mpr (by linarith)
    have henst_ge : (S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2 ≤ shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      exact Finset.single_le_sum (f := fun j => (S.N j) ^ 2 * (X t j) ^ 2)
        (fun j _ => by positivity) hkm_mem
    have hμ_pos : 0 < μ := by
      dsimp [μ]
      exact div_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) _) (by positivity)
    have hE_term :
        μ * (-ν * shellEnstrophy S K (X t)) ≤
          -(μ * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)) := by
      have : μ * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2) ≤
          μ * ν * shellEnstrophy S K (X t) :=
        mul_le_mul_of_nonneg_left henst_ge (by positivity)
      linarith
    have hkm_pos : 0 < S.N (k - 1) := S.pos (k - 1)
    have hpow_id :
        (S.N (k - 1)) ^ (2 * (α - 1)) * (S.N (k - 1)) ^ 2 = ((S.N (k - 1)) ^ α) ^ 2 := by
      rw [← Real.rpow_natCast (S.N (k - 1)) 2, ← Real.rpow_add hkm_pos,
        ← Real.rpow_natCast ((S.N (k - 1)) ^ α) 2, ← Real.rpow_mul hkm_pos.le]
      congr 1; push_cast; ring
    have hsq_eq :
        (S.N (k - 1)) ^ α * X t (k - 1) - c -
          (μ * ν * ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)) =
        -((2 * c - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 / (4 * c)) := by
      dsimp [μ]
      have h1 :
          ((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * c * ν)) * ν *
            ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2) =
          ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 / (4 * c) := by
        calc ((S.N (k - 1)) ^ (2 * (α - 1)) / (4 * c * ν)) * ν *
              ((S.N (k - 1)) ^ 2 * (X t (k - 1)) ^ 2)
            = ((S.N (k - 1)) ^ (2 * (α - 1)) * (S.N (k - 1)) ^ 2) * (X t (k - 1)) ^ 2 * ν /
                (4 * c * ν) := by ring
          _ = ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 * ν / (4 * c * ν) := by rw [hpow_id]
          _ = ((S.N (k - 1)) ^ α) ^ 2 * (X t (k - 1)) ^ 2 / (4 * c) := by
                field_simp [hc_pos.ne', hν.ne']
      rw [h1]
      field_simp [hc_pos.ne']
      ring
    have hsq_nonpos : -((2 * c - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 / (4 * c)) ≤ 0 := by
      have : 0 ≤ (2 * c - (S.N (k - 1)) ^ α * X t (k - 1)) ^ 2 / (4 * c) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    linarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Ψ (Set.Icc 0 T) := by
      intro t ht; rcases hΨ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Ψ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hΨ_le : Ψ T ≤ Ψ 0 := hanti h0_mem hT_mem hT.le
  dsimp [Ψ] at hΨ_le
  have hET_nonneg : 0 ≤ shellEnergy K (X T) := by
    unfold shellEnergy
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    exact div_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) _) (by positivity)
  have hlog_le : Real.log (X T k) ≤
      Real.log (X 0 k) - ν * (S.N k) ^ 2 * T + (c * T + μ * shellEnergy K (X 0)) := by
    have : 0 ≤ μ * shellEnergy K (X T) := mul_nonneg hμ_pos.le hET_nonneg
    linarith
  have hsum_eq :
      c * T + μ * shellEnergy K (X 0) =
        (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν) := by
    dsimp [c, μ]
    have hkm_pos : 0 < S.N (k - 1) := S.pos (k - 1)
    have hpow2 : (S.N (k - 1)) ^ (2 * (α - 1)) = ((S.N (k - 1)) ^ (α - 1)) ^ 2 := by
      rw [← Real.rpow_natCast ((S.N (k - 1)) ^ (α - 1)) 2, ← Real.rpow_mul hkm_pos.le]
      congr 1; push_cast; ring
    rw [hpow2]
    set A_p : ℝ := (S.N (k - 1)) ^ (α - 1)
    have hAp_pos : 0 < A_p := Real.rpow_pos_of_pos hkm_pos _
    set R_s : ℝ := Real.sqrt (shellEnergy K (X 0) / (4 * ν * T))
    have hRs_pos : 0 < R_s := Real.sqrt_pos.mpr (div_pos hE0_pos (by positivity))
    have hRs_sq : R_s ^ 2 = shellEnergy K (X 0) / (4 * ν * T) :=
      Real.sq_sqrt (div_nonneg hE0_pos.le (by positivity))
    have hmu_simp :
        A_p ^ 2 / (4 * (A_p * R_s) * ν) * shellEnergy K (X 0) = A_p * R_s * T := by
      have h1 : shellEnergy K (X 0) = 4 * ν * T * R_s ^ 2 := by
        rw [hRs_sq]; field_simp [hν.ne', hT.ne']
      rw [h1]
      field_simp [hAp_pos.ne', hRs_pos.ne', hν.ne']
    rw [hmu_simp]
    have h2RT : 2 * R_s * T = Real.sqrt (shellEnergy K (X 0) * T / ν) := by
      have hnonneg_lhs : 0 ≤ 2 * R_s * T := by positivity
      rw [← Real.sqrt_sq hnonneg_lhs]
      congr 1
      calc (2 * R_s * T) ^ 2 = 4 * T ^ 2 * R_s ^ 2 := by ring
        _ = 4 * T ^ 2 * (shellEnergy K (X 0) / (4 * ν * T)) := by rw [hRs_sq]
        _ = shellEnergy K (X 0) * T / ν := by field_simp [hν.ne', hT.ne']
    calc A_p * R_s * T + A_p * R_s * T
        = A_p * (2 * R_s * T) := by ring
      _ = A_p * Real.sqrt (shellEnergy K (X 0) * T / ν) := by rw [h2RT]
  rw [hsum_eq] at hlog_le
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hpos T hT_mem)] at hexp
  have hrhs :
      Real.exp (Real.log (X 0 k) - ν * (S.N k) ^ 2 * T +
        (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν)) =
      X 0 k * Real.exp (-ν * (S.N k) ^ 2 * T +
        (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν)) := by
    have hsplit :
        Real.log (X 0 k) - ν * (S.N k) ^ 2 * T +
          (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν) =
        Real.log (X 0 k) + (-ν * (S.N k) ^ 2 * T +
          (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν)) := by ring
    rw [hsplit, Real.exp_add, Real.exp_log (hpos 0 h0_mem)]
  rw [hrhs] at hexp
  exact hexp

/-- **Looi–Palasek Unforced (`f ≡ 0`) Viscous Regularity Across All `α < 3`**:
whenever `b > (α - 1) / 2` (which holds automatically for **every** `b ≥ 1` whenever `α < 3`,
including the entire physical 3D Navier–Stokes intermittency range `α ∈ [1, 5 / 2]`), every
positive unforced viscous Galerkin trajectory on `N_k = N₀^(b^k)` obeys a uniform-in-`K`
`𝒞^s` bound at every positive horizon `T > 0`. -/
theorem unforced_viscous_obukhov_alpha_lt_three_besov_bound_at_pos_time
    {N₀ b ν α s E₀ T : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα_pos : 1 ≤ α) (hα3 : α < 3) (_hE₀ : 0 ≤ E₀) (hT : 0 < T)
    (K : ℕ) (X : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ j)
        (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α K (X t) (fun _ => 0) j) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ K, 0 < X t k)
    (hE_init : shellEnergy K (X 0) ≤ E₀) :
    ∀ k ≤ K, 1 ≤ k →
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb) s (X T) k ≤
        Real.exp (superLacunaryGrowthCeiling (ν * T) (α - 1) b (Real.sqrt (E₀ * T / ν))) *
          shellBesovTerm (doubleExpScale N₀ b hN₀ hb) s (X 0) k := by
  intro k hkK hk1
  let S := doubleExpScale N₀ b hN₀ hb
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  unfold shellBesovTerm
  rw [abs_of_pos (hpos T hT_mem k hkK), abs_of_pos (hpos 0 h0_mem k hkK)]
  have hfix := unforced_viscous_obukhov_fixed_horizon_bound S hν hT K hk1 hkK X hODE
    (fun t ht => hpos t ht k hkK)
  have hsqrt_le :
      Real.sqrt (shellEnergy K (X 0) * T / ν) ≤ Real.sqrt (E₀ * T / ν) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hE_init hT.le) hν.le)
  rcases eq_or_lt_of_le hα_pos with rfl | hα_gt_one
  · -- When α = 1, N_{k-1}^0 = 1 and -ν N_k^2 T ≤ 0!
    simp only [sub_self, Real.rpow_zero, one_mul] at hfix ⊢
    have h1 : -ν * (S.N k) ^ 2 * T + Real.sqrt (shellEnergy K (X 0) * T / ν) ≤
        Real.sqrt (E₀ * T / ν) := by
      have : 0 ≤ ν * (S.N k) ^ 2 * T := by positivity
      linarith
    have hceil_ge :
        Real.sqrt (E₀ * T / ν) ≤
          superLacunaryGrowthCeiling (ν * T) 0 b (Real.sqrt (E₀ * T / ν)) := by
      unfold superLacunaryGrowthCeiling
      simp only [zero_div, sub_zero, neg_zero, div_self (two_ne_zero' ℝ), Real.rpow_zero,
        mul_one, one_div_one, Real.rpow_one, one_mul]
      linarith [le_abs_self (Real.sqrt (E₀ * T / ν))]
    have hexp_le := Real.exp_le_exp.mpr (le_trans h1 hceil_ge)
    have hXT := le_trans hfix (mul_le_mul_of_nonneg_left hexp_le (hpos 0 h0_mem k hkK).le)
    calc (S.N k) ^ s * X T k
        ≤ (S.N k) ^ s *
            (X 0 k * Real.exp (superLacunaryGrowthCeiling (ν * T) 0 b (Real.sqrt (E₀ * T / ν)))) :=
          mul_le_mul_of_nonneg_left hXT (Real.rpow_pos_of_pos (S.pos k) s).le
      _ = Real.exp (superLacunaryGrowthCeiling (ν * T) 0 b (Real.sqrt (E₀ * T / ν))) *
            ((S.N k) ^ s * X 0 k) := by ring
  · have hα1_pos : 0 < α - 1 := by linarith
    have hb_half : (α - 1) / 2 < b := by linarith
    have hprev_eq : (S.N (k - 1)) ^ (α - 1) = (S.N k) ^ ((α - 1) / b) :=
      doubleExpScale_prev_rpow_eq hN₀ hb (α - 1) hk1
    have hceil := superLacunaryGrowthCeiling_bound (mul_pos hν hT) hα1_pos hb_half (S.pos k)
      (A := Real.sqrt (E₀ * T / ν)) (X_prev := Real.sqrt (shellEnergy K (X 0) * T / ν)) (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hsqrt_le)
    rw [← hprev_eq] at hceil
    have harg_le :
        -ν * (S.N k) ^ 2 * T +
          (S.N (k - 1)) ^ (α - 1) * Real.sqrt (shellEnergy K (X 0) * T / ν) ≤
        superLacunaryGrowthCeiling (ν * T) (α - 1) b (Real.sqrt (E₀ * T / ν)) := by
      linarith
    have hXT := le_trans hfix
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) (hpos 0 h0_mem k hkK).le)
    calc (S.N k) ^ s * X T k
        ≤ (S.N k) ^ s * (X 0 k * Real.exp
            (superLacunaryGrowthCeiling (ν * T) (α - 1) b (Real.sqrt (E₀ * T / ν)))) :=
          mul_le_mul_of_nonneg_left hXT (Real.rpow_pos_of_pos (S.pos k) s).le
      _ = Real.exp (superLacunaryGrowthCeiling (ν * T) (α - 1) b (Real.sqrt (E₀ * T / ν))) *
            ((S.N k) ^ s * X 0 k) := by ring

/-! ## Section 4: Backward Nagumo–Grönwall trapping-rectangle invariance & `𝒞^∞ → 𝒞^s` blow-up -/

/-- Exact everywhere differentiability of the one-sided quadratic penalty `u ↦ (max 0 u)²` on `ℝ`,
with derivative `2 max 0 u` (including at the hinge `u = 0`). -/
theorem hasDerivAt_sq_max_zero (u : ℝ) :
    HasDerivAt (fun y : ℝ => (max (0 : ℝ) y) ^ 2) (2 * max (0 : ℝ) u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : 2 * max (0 : ℝ) u = 0 := by rw [max_eq_left hu.le, mul_zero]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with y hy
    show (max (0 : ℝ) y) ^ 2 = 0
    rw [max_eq_left hy.le, zero_pow (by decide)]
  · have hzero : 2 * max (0 : ℝ) 0 = 0 := by simp
    rw [hzero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun y : ℝ => |y|)
      (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      (fun y => ?_) ?_
    · simp only [sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero, Real.norm_eq_abs]
      by_cases hy : y = 0
      · simp [hy]
      · have habs_pos : 0 < |y| := abs_pos.mpr hy
        have hle_sq : |(max (0 : ℝ) y) ^ 2| ≤ |y| ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), sq_abs]
          rcases le_total y 0 with hyn | hyp
          · rw [max_eq_left hyn, zero_pow (by decide)]; exact sq_nonneg y
          · rw [max_eq_right hyp]
        calc |y|⁻¹ * |(max (0 : ℝ) y) ^ 2|
            ≤ |y|⁻¹ * |y| ^ 2 := mul_le_mul_of_nonneg_left hle_sq (inv_nonneg.mpr habs_pos.le)
          _ = |y| := by field_simp [habs_pos.ne']
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · have hpos : 2 * max (0 : ℝ) u = 2 * u := by rw [max_eq_right hu.le]
    rw [hpos]
    have hid : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    refine hid.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with y hy
    show (max (0 : ℝ) y) ^ 2 = y ^ 2
    rw [max_eq_right hy.le]

/-- Coordinatewise clamping projection `π(η, ζ, x)_k = min ζ_k (max η_k x_k)` onto `[η_k, ζ_k]`. -/
def clampToBox (η ζ x : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (ζ k) (max (η k) (x k))

theorem clampToBox_mem {η ζ x : ℕ → ℝ} {k : ℕ} (hηζ : η k ≤ ζ k) :
    η k ≤ clampToBox η ζ x k ∧ clampToBox η ζ x k ≤ ζ k := by
  unfold clampToBox
  exact ⟨le_min hηζ (le_max_left _ _), min_le_left _ _⟩

theorem sq_sub_clampToBox_eq {η ζ x : ℕ → ℝ} {k : ℕ} (hηζ : η k ≤ ζ k) :
    (x k - clampToBox η ζ x k) ^ 2 =
      (max (0 : ℝ) (x k - ζ k)) ^ 2 + (max (0 : ℝ) (η k - x k)) ^ 2 := by
  unfold clampToBox
  rcases lt_trichotomy (x k) (η k) with hlt | heq | hgt
  · have h1 : max (η k) (x k) = η k := max_eq_left hlt.le
    have h2 : min (ζ k) (η k) = η k := min_eq_right hηζ
    have h3 : max (0 : ℝ) (x k - ζ k) = 0 := max_eq_left (by linarith)
    have h4 : max (0 : ℝ) (η k - x k) = η k - x k := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]; ring
  · rw [heq]
    have h1 : max (η k) (η k) = η k := max_self _
    have h2 : min (ζ k) (η k) = η k := min_eq_right hηζ
    have h3 : max (0 : ℝ) (η k - ζ k) = 0 := max_eq_left (by linarith)
    rw [h1, h2, h3]; simp
  · rcases le_or_gt (x k) (ζ k) with hle | hgt2
    · have h1 : max (η k) (x k) = x k := max_eq_right hgt.le
      have h2 : min (ζ k) (x k) = x k := min_eq_right hle
      have h3 : max (0 : ℝ) (x k - ζ k) = 0 := max_eq_left (by linarith)
      have h4 : max (0 : ℝ) (η k - x k) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; ring
    · have h1 : max (η k) (x k) = x k := max_eq_right hgt.le
      have h2 : min (ζ k) (x k) = ζ k := min_eq_left hgt2.le
      have h3 : max (0 : ℝ) (x k - ζ k) = x k - ζ k := max_eq_right (by linarith)
      have h4 : max (0 : ℝ) (η k - x k) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; ring

/-- **Backward Nagumo–Grönwall Trapping-Rectangle Invariance Theorem**
(formalizing the backward-in-time trapping argument of `arXiv:2605.13827v1` Propositions 3.3 & 3.4
under **weak** boundary inequalities):
let `x(t)` solve `x_k'(t) = F_k(t, x(t))` on `[-T, 0]` with terminal inclusion
`η_k(0) ≤ x_k(0) ≤ ζ_k(0)` (`0 ≤ k ≤ K`), where `F` is locally Lipschitz against the box
projection `π(t) = clampToBox (η t) (ζ t) (x t)` and satisfies the weak backward boundary
conditions `F_k(t, y) ≥ ζ_k'(t)` when `y ∈ ℛ_K(t), y_k = ζ_k(t)` and `F_k(t, y) ≤ η_k'(t)` when
`y ∈ ℛ_K(t), y_k = η_k(t)`. Then `η_k(t) ≤ x_k(t) ≤ ζ_k(t)` for all `t ∈ [-T, 0]` and `k ≤ K`. -/
theorem backward_trapping_rectangle_invariance {T L : ℝ} (hT : 0 ≤ T) (_hL : 0 ≤ L)
    (K : ℕ) (F : ℝ → (ℕ → ℝ) → ℕ → ℝ) (η ζ η' ζ' x : ℝ → ℕ → ℝ)
    (hbox : ∀ t ∈ Set.Icc (-T) 0, ∀ k ≤ K, η t k ≤ ζ t k)
    (hterm : ∀ k ≤ K, η 0 k ≤ x 0 k ∧ x 0 k ≤ ζ 0 k)
    (hx_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => x s k) (F t (x t) k) t)
    (hη_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => η s k) (η' t k) t)
    (hζ_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => ζ s k) (ζ' t k) t)
    (hupper_bdy : ∀ t ∈ Set.Icc (-T) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = ζ t k → ζ' t k ≤ F t y k)
    (hlower_bdy : ∀ t ∈ Set.Icc (-T) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = η t k → F t y k ≤ η' t k)
    (hlip : ∀ t ∈ Set.Icc (-T) 0,
      (∑ k ∈ Finset.range (K + 1),
        (F t (x t) k - F t (clampToBox (η t) (ζ t) (x t)) k) ^ 2) ≤
      L ^ 2 * ∑ k ∈ Finset.range (K + 1),
        (x t k - clampToBox (η t) (ζ t) (x t) k) ^ 2) :
    ∀ t ∈ Set.Icc (-T) 0, ∀ k ≤ K, η t k ≤ x t k ∧ x t k ≤ ζ t k := by
  let V : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (K + 1),
      ((max (0 : ℝ) (x t k - ζ t k)) ^ 2 + (max (0 : ℝ) (η t k - x t k)) ^ 2)
  let M : ℝ := L ^ 2 + 1
  let W : ℝ → ℝ := fun t => Real.exp (M * t) * V t
  have hW_deriv : ∀ t ∈ Set.Icc (-T) 0, ∃ d : ℝ, HasDerivAt W d t ∧ 0 ≤ d := by
    intro t ht
    have hV_term : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt
          (fun s => (max (0 : ℝ) (x s k - ζ s k)) ^ 2 + (max (0 : ℝ) (η s k - x s k)) ^ 2)
          (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k)) t := by
      intro k hk
      have hdiff1 := (hx_deriv t ht k hk).sub (hζ_deriv t ht k hk)
      have hdiff2 := (hη_deriv t ht k hk).sub (hx_deriv t ht k hk)
      have hc1 := (hasDerivAt_sq_max_zero (x t k - ζ t k)).comp t hdiff1
      have hc2 := (hasDerivAt_sq_max_zero (η t k - x t k)).comp t hdiff2
      exact hc1.add hc2
    have hV_d : HasDerivAt V
        (∑ k ∈ Finset.range (K + 1),
          (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k))) t := by
      dsimp [V]
      exact (HasDerivAt.sum hV_term).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp)
    have hexp_d : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t := by
      have hlin : HasDerivAt (fun s => M * s) M t := by
        simpa using (hasDerivAt_id t).const_mul M
      exact hlin.exp
    have hW_d := hexp_d.mul hV_d
    refine ⟨_, hW_d, ?_⟩
    let π := clampToBox (η t) (ζ t) (x t)
    have hπ_mem : ∀ j ≤ K, η t j ≤ π j ∧ π j ≤ ζ t j :=
      fun j hj => clampToBox_mem (hbox t ht j hj)
    have hV_eq_dist : V t = ∑ k ∈ Finset.range (K + 1), (x t k - π k) ^ 2 := by
      dsimp [V, π]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact (sq_sub_clampToBox_eq (hbox t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).symm
    have hcoord_ge : ∀ k ∈ Finset.range (K + 1),
        -(F t (x t) k - F t π k) ^ 2 - (x t k - π k) ^ 2 ≤
          2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k) := by
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hηζ := hbox t ht k hkK
      rcases lt_trichotomy (x t k) (η t k) with hlt | heq | hgt
      · have hπk : π k = η t k := by
          dsimp [π, clampToBox]
          rw [max_eq_left hlt.le, min_eq_right hηζ]
        have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
        have hm2 : max (0 : ℝ) (η t k - x t k) = η t k - x t k := max_eq_right (by linarith)
        have hbdy := hlower_bdy t ht π hπ_mem k hkK hπk
        rw [hm1, hm2, hπk]
        have hpos_diff : 0 ≤ η t k - x t k := by linarith
        have h1 : 2 * (η t k - x t k) * (F t π k - F t (x t) k) ≤
            2 * (η t k - x t k) * (η' t k - F t (x t) k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hsq : 0 ≤ ((F t (x t) k - F t π k) - (η t k - x t k)) ^ 2 := sq_nonneg _
        nlinarith
      · have hπk : π k = η t k := by
          dsimp [π, clampToBox]
          rw [heq, max_self, min_eq_right hηζ]
        have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
        have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := by simp [heq]
        rw [hm1, hm2]
        have h1 : 0 ≤ (F t (x t) k - F t π k) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (x t k - π k) ^ 2 := sq_nonneg _
        linarith
      · rcases le_or_gt (x t k) (ζ t k) with hle | hgt2
        · have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
          have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := max_eq_left (by linarith)
          rw [hm1, hm2]
          have h1 : 0 ≤ (F t (x t) k - F t π k) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (x t k - π k) ^ 2 := sq_nonneg _
          linarith
        · have hπk : π k = ζ t k := by
            dsimp [π, clampToBox]
            rw [max_eq_right hgt.le, min_eq_left hgt2.le]
          have hm1 : max (0 : ℝ) (x t k - ζ t k) = x t k - ζ t k := max_eq_right (by linarith)
          have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := max_eq_left (by linarith)
          have hbdy := hupper_bdy t ht π hπ_mem k hkK hπk
          rw [hm1, hm2, hπk]
          have h1 : 2 * (x t k - ζ t k) * (F t (x t) k - F t π k) ≤
              2 * (x t k - ζ t k) * (F t (x t) k - ζ' t k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have hsq : 0 ≤ ((F t (x t) k - F t π k) + (x t k - ζ t k)) ^ 2 := sq_nonneg _
          nlinarith
    have hsum_ge := Finset.sum_le_sum hcoord_ge
    have hlip_t := hlip t ht
    change (∑ k ∈ Finset.range (K + 1), (F t (x t) k - F t π k) ^ 2) ≤
      L ^ 2 * ∑ k ∈ Finset.range (K + 1), (x t k - π k) ^ 2 at hlip_t
    rw [← hV_eq_dist] at hlip_t
    have hV'_ge :
        -M * V t ≤
          ∑ k ∈ Finset.range (K + 1),
            (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
              2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k)) := by
      have hsplit_lhs :
          (∑ k ∈ Finset.range (K + 1), (-(F t (x t) k - F t π k) ^ 2 - (x t k - π k) ^ 2)) =
          -(∑ k ∈ Finset.range (K + 1), (F t (x t) k - F t π k) ^ 2) - V t := by
        rw [hV_eq_dist, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      rw [hsplit_lhs] at hsum_ge
      dsimp [M]
      linarith
    have hexp_pos : 0 < Real.exp (M * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hV'_ge hexp_pos.le
    linarith
  have hmono : MonotoneOn W (Set.Icc (-T) 0) := by
    have hcont : ContinuousOn W (Set.Icc (-T) 0) := by
      intro t ht; rcases hW_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ W (interior (Set.Icc (-T) 0)) := by
      intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-T) 0) hcont hdiff ?_
    intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, hd_ge⟩; rw [hd.deriv]; exact hd_ge
  intro t ht k hk
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hW_le : W t ≤ W 0 := hmono ht h0_mem ht.2
  have hV0 : V 0 = 0 := by
    dsimp [V]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hterm j hjK with ⟨h1, h2⟩
    have hm1 : max (0 : ℝ) (x 0 j - ζ 0 j) = 0 := max_eq_left (by linarith)
    have hm2 : max (0 : ℝ) (η 0 j - x 0 j) = 0 := max_eq_left (by linarith)
    rw [hm1, hm2]; ring
  have hW0 : W 0 = 0 := by dsimp [W]; rw [hV0, mul_zero]
  rw [hW0] at hW_le
  have hVt_nonneg : 0 ≤ V t :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWt_nonneg : 0 ≤ W t := mul_nonneg (Real.exp_pos _).le hVt_nonneg
  have hWt_zero : W t = 0 := le_antisymm hW_le hWt_nonneg
  have hVt_zero : V t = 0 := by
    dsimp [W] at hWt_zero
    exact (mul_eq_zero.mp hWt_zero).resolve_left (Real.exp_pos _).ne'
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hterm_le :
      (max (0 : ℝ) (x t k - ζ t k)) ^ 2 + (max (0 : ℝ) (η t k - x t k)) ^ 2 ≤ V t :=
    Finset.single_le_sum
      (f := fun j => (max (0 : ℝ) (x t j - ζ t j)) ^ 2 + (max (0 : ℝ) (η t j - x t j)) ^ 2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hk_mem
  rw [hVt_zero] at hterm_le
  have hsq1 : 0 ≤ (max (0 : ℝ) (x t k - ζ t k)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (max (0 : ℝ) (η t k - x t k)) ^ 2 := sq_nonneg _
  have hm1_zero : max (0 : ℝ) (x t k - ζ t k) = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hm2_zero : max (0 : ℝ) (η t k - x t k) = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have h1 : x t k - ζ t k ≤ 0 := by
    have : x t k - ζ t k ≤ max (0 : ℝ) (x t k - ζ t k) := le_max_right _ _
    linarith
  have h2 : η t k - x t k ≤ 0 := by
    have : η t k - x t k ≤ max (0 : ℝ) (η t k - x t k) := le_max_right _ _
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Terminal blow-up profile `X_k(0) = N_k^(β - α)` of `arXiv:2605.13827v1` Theorems 1.3 & 1.8. -/
noncomputable def palasekTerminalProfile (S : ScaleSequence) (α β : ℝ) (k : ℕ) : ℝ :=
  (S.N k) ^ (β - α)

/-- **Double-Exponential `𝒞^s` Blow-Up of the Terminal Profile**
(`arXiv:2605.13827v1` Theorems 1.3 & 1.8):
whenever `β > α - s` on `N_k = N₀^(b^k)` (`N₀ > 1`, `b > 1`), the terminal profile
`X_k(0) = N_k^(β - α)` exits the Besov space `𝒞^s` (`¬ InShellBesov S s X(0)`). -/
theorem doubleExp_terminal_profile_not_inShellBesov {N₀ b α β s : ℝ}
    (hN₀ : 1 < N₀) (hb : 1 < b) (hβs : α - s < β) :
    ¬ InShellBesov (doubleExpScale N₀ b hN₀ hb) s
      (palasekTerminalProfile (doubleExpScale N₀ b hN₀ hb) α β) := by
  let S := doubleExpScale N₀ b hN₀ hb
  rintro ⟨M, hM_nonneg, hbound⟩
  set δ : ℝ := s + β - α
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hterm_eq : ∀ k : ℕ,
      shellBesovTerm S s (palasekTerminalProfile S α β) k = N₀ ^ (δ * b ^ k) := by
    intro k
    unfold shellBesovTerm palasekTerminalProfile
    have hpos : 0 < (S.N k) ^ (β - α) := Real.rpow_pos_of_pos (S.pos k) _
    rw [abs_of_pos hpos, ← Real.rpow_add (S.pos k)]
    change (N₀ ^ (b ^ k)) ^ (s + (β - α)) = N₀ ^ (δ * b ^ k)
    rw [← Real.rpow_mul (lt_trans zero_lt_one hN₀).le]
    congr 1; dsimp [δ]; ring
  -- Since b > 1 and log N₀ > 0, b^k ≥ 1 + k (b - 1) grows arbitrarily large
  have hlogN_pos : 0 < Real.log N₀ := Real.log_pos hN₀
  have hb_sub_pos : 0 < b - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (M + 1) / (δ * Real.log N₀)) / (b - 1))
  have hbk_ge : 1 + (k : ℝ) * (b - 1) ≤ b ^ k :=
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) k
  have hbk_gt : Real.log (M + 1) / (δ * Real.log N₀) < b ^ k := by
    have hmul : Real.log (M + 1) / (δ * Real.log N₀) < (k : ℝ) * (b - 1) :=
      (div_lt_iff₀ hb_sub_pos).mp hk
    linarith
  have hexp_gt : Real.log (M + 1) < δ * b ^ k * Real.log N₀ := by
    have hden_pos : 0 < δ * Real.log N₀ := mul_pos hδ_pos hlogN_pos
    have h1 := (div_lt_iff₀ hden_pos).mp hbk_gt
    linarith
  have hM1_pos : 0 < M + 1 := by linarith
  have hrpow_gt : M + 1 < N₀ ^ (δ * b ^ k) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hN₀)]
    have hexp := Real.exp_lt_exp.mpr hexp_gt
    rw [Real.exp_log hM1_pos] at hexp
    convert hexp using 2
    ring
  have hle := hbound k
  rw [hterm_eq k] at hle
  linarith

/-- **Uniform Finite Kinetic Energy of the Singular Blow-Up Profile**
(`arXiv:2605.13827v1` Remark 1.7 & Proposition 3.3):
whenever `β < α` on `N_k = N₀^(b^k)` (`N₀ > 1`, `b > 1`), the singular terminal profile
`X_k(0) = N_k^(β - α)` has uniformly bounded kinetic energy across all Galerkin cutoffs `K ∈ ℕ`:
`e_K(X(0)) ≤ (1 / 2) / (1 - N₀^(-2 (α - β) (b - 1)))`. -/
theorem doubleExp_terminal_profile_uniform_energy_bound {N₀ b α β : ℝ}
    (hN₀ : 1 < N₀) (hb : 1 < b) (hβα : β < α) (K : ℕ) :
    shellEnergy K (palasekTerminalProfile (doubleExpScale N₀ b hN₀ hb) α β) ≤
      ((1 : ℝ) / 2) / (1 - N₀ ^ (-2 * (α - β) * (b - 1))) := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  set r : ℝ := N₀ ^ (-2 * (α - β) * (b - 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hr_lt_one : r < 1 := by
    dsimp [r]
    refine Real.rpow_lt_one_of_one_lt_of_neg hN₀ ?_
    have h1 : 0 < α - β := by linarith
    have h2 : 0 < b - 1 := by linarith
    nlinarith
  have hbk_ge : ∀ k : ℕ, 1 + (k : ℝ) * (b - 1) ≤ b ^ k := fun k =>
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) k
  have hterm_le : ∀ k ∈ Finset.range (K + 1),
      (palasekTerminalProfile S α β k) ^ 2 ≤ r ^ k := by
    intro k _
    unfold palasekTerminalProfile
    rw [← Real.rpow_natCast ((S.N k) ^ (β - α)) 2, ← Real.rpow_mul (S.pos k).le]
    change (N₀ ^ (b ^ k)) ^ ((β - α) * (2 : ℕ)) ≤ (N₀ ^ (-2 * (α - β) * (b - 1))) ^ k
    have hlhs_pow : (N₀ ^ (b ^ k)) ^ ((β - α) * (2 : ℕ)) = N₀ ^ (b ^ k * ((β - α) * (2 : ℕ))) := by
      rw [← Real.rpow_mul hNpos.le]
    have hrhs_pow : (N₀ ^ (-2 * (α - β) * (b - 1))) ^ k =
        N₀ ^ ((-2 * (α - β) * (b - 1)) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    rw [hlhs_pow, hrhs_pow]
    refine Real.rpow_le_rpow_of_exponent_le hN₀.le ?_
    have hk_pow := hbk_ge k
    have hαβ : 0 < α - β := by linarith
    have h2 : (β - α) * ((2 : ℕ) : ℝ) = -2 * (α - β) := by push_cast; ring
    rw [h2, mul_comm (b ^ k)]
    have hmul : -2 * (α - β) * b ^ k ≤ -2 * (α - β) * (1 + (k : ℝ) * (b - 1)) := by
      nlinarith
    have hdrop : -2 * (α - β) * (1 + (k : ℝ) * (b - 1)) ≤
        -2 * (α - β) * (b - 1) * (k : ℝ) := by
      have : 0 ≤ 2 * (α - β) := by positivity
      linarith
    exact le_trans hmul hdrop
  have hsum_le :
      (∑ k ∈ Finset.range (K + 1), (palasekTerminalProfile S α β k) ^ 2) ≤
        1 / (1 - r) := by
    have h1 := Finset.sum_le_sum hterm_le
    have hgeom : (∑ k ∈ Finset.range (K + 1), r ^ k) * (1 - r) = 1 - r ^ (K + 1) := by
      have h := geom_sum_mul r (K + 1)
      linarith
    have hgeom_le : ∑ k ∈ Finset.range (K + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - r), hgeom]
      have : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le _
      linarith
    exact le_trans h1 hgeom_le
  unfold shellEnergy
  exact (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr (by
    have h := (le_div_iff₀ (by linarith : 0 < 1 - r)).mp hsum_le
    linarith)

/-- **Pre-Blowup `𝒞^∞` Smoothness of Trapped Double-Exponential Trajectories**
(`arXiv:2605.13827v1` Eq. (22) & Proof of Theorem 1.8):
at every strictly negative pre-blowup time `t ∈ [-T, 0)`, any trajectory satisfying the trapping
bound `0 ≤ X_k(t) ≤ 2 N_k^(β - α) exp((1 / 2) N_{k-1}^β max{t, t_k})` (`t_k = -c N_{k-2}^(-β)`
for `k ≥ 3`, `β > 0`, `c > 0`) belongs to the smooth Fréchet space `𝒞^∞ = ⋂_{σ > 0} 𝒞^σ`. -/
theorem doubleExp_trapped_trajectory_inShellSmooth_before_blowup
    {N₀ b α β c t : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hβ : 0 < β) (hc : 0 < c)
    (ht_neg : t < 0) (X : ℕ → ℝ)
    (h0_nonneg : ∀ k : ℕ, 0 ≤ X k)
    (htrap : ∀ k : ℕ, 3 ≤ k →
      X k ≤ 2 * ((doubleExpScale N₀ b hN₀ hb).N k) ^ (β - α) *
        Real.exp (((1 : ℝ) / 2) * ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ β *
          max t (-c * ((doubleExpScale N₀ b hN₀ hb).N (k - 2)) ^ (-β)))) :
    InShellSmooth (doubleExpScale N₀ b hN₀ hb) X := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hlogN : 0 < Real.log N₀ := Real.log_pos hN₀
  intro σ hσ
  -- For k ≥ 3, compare linear polynomial growth in log N_k = b^k log N₀ against exponential decay
  -- exp(-(1/2) N_{k-1}^β min(|t|, c N_{k-2}^(-β))).
  -- First pick k₁ ≥ 3 such that c N_{k-2}^(-β) ≤ |t|, i.e., max t (-c N_{k-2}^(-β)) = -c N_{k-2}^(-β).
  have h_abs_t : 0 < -t := by linarith
  -- Use elementary inequality exp(-y) ≤ 1 / (1 + y) for y ≥ 0, or exp(y) ≥ y^m / m!!
  -- Wait: in log-exponent, (S.N (k-1))^β * (S.N (k-2))^(-β) = N₀^(β (b - 1) b^(k-2))!
  -- Even simpler: exp(u) ≥ 1 + u for all u ∈ ℝ (Real.add_one_le_exp), so for u > 0,
  -- N₀^(b^k p) * exp(-u) = exp(b^k p log N₀ - u) ≤ 1 as soon as u ≥ b^k p log N₀ !!
  -- And here u = (c / 2) * N₀^(β (b - 1) b^(k-2)) grows DOUBLY EXPONENTIALLY in k, whereas
  -- b^k p log N₀ grows only SINGLY EXPONENTIALLY in k!
  set p : ℝ := max (σ + β - α) 1
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set γ : ℝ := β * (b - 1) * Real.log N₀
  have hγ_pos : 0 < γ := by
    dsimp [γ]; exact mul_pos (mul_pos hβ (by linarith)) hlogN
  -- Using exp(x) ≥ 1 + x + x^2 / 2: for x = γ b^(k-2), N₀^(β (b-1) b^(k-2)) = exp(γ b^(k-2)) ≥ (γ b^(k-2))^2 / 2!
  -- Wait: Real.quadratic_le_exp_of_nonneg (0 ≤ x → 1 + x + x^2 / 2 ≤ exp x) or iterate add_one_le_exp:
  -- exp(x / 2) ≥ 1 + x / 2 ≥ x / 2 (for x ≥ 0), so exp(x) = (exp(x / 2))^2 ≥ x^2 / 4 !!
  have hexp_quad : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 4 ≤ Real.exp x := by
    intro x hx
    have h1 : x / 2 ≤ Real.exp (x / 2) := by
      linarith [Real.add_one_le_exp (x / 2)]
    have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h3] at h2
    linarith
  -- Choose threshold K₀ ≥ 3 large enough that for all k ≥ K₀:
  -- (1) -c * (S.N (k - 2))^(-β) ≥ t  (i.e. (S.N (k - 2))^β ≥ c / (-t))
  -- (2) (c / 2) * (γ * b^(k - 2))^2 / 4 ≥ p * b^2 * log N₀ * b^(k - 2)
  set C₁ : ℝ := c / (-t)
  set C₂ : ℝ := (8 * p * b ^ 2 * Real.log N₀) / (c * γ ^ 2)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (Real.log (max C₁ 1) / (β * Real.log N₀)) C₂ / (b - 1))
  let K₀ : ℕ := m₀ + 3
  let M_low : ℝ := ∑ j ∈ Finset.range K₀, shellBesovTerm S σ X j
  refine ⟨max M_low 2, by positivity, fun k => ?_⟩
  by_cases hk_lt : k < K₀
  · have hmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk_lt
    have hterm_nonneg : ∀ j ∈ Finset.range K₀, 0 ≤ shellBesovTerm S σ X j := by
      intro j _
      unfold shellBesovTerm
      exact mul_nonneg (Real.rpow_pos_of_pos (S.pos j) σ).le (abs_nonneg _)
    exact le_trans (Finset.single_le_sum hterm_nonneg hmem) (le_max_left _ _)
  · have hk_ge : K₀ ≤ k := Nat.le_of_not_lt hk_lt
    have hk3 : 3 ≤ k := le_trans (by omega : 3 ≤ K₀) hk_ge
    have hkm2_ge : m₀ ≤ k - 2 := by omega
    have hbm_gt :
        max (Real.log (max C₁ 1) / (β * Real.log N₀)) C₂ < b ^ (k - 2) := by
      have h1 : (m₀ : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hkm2_ge
      have h2 := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) (k - 2)
      have h3 : max (Real.log (max C₁ 1) / (β * Real.log N₀)) C₂ < (m₀ : ℝ) * (b - 1) :=
        (div_lt_iff₀ (by linarith : 0 < b - 1)).mp hm₀
      have h4 : (m₀ : ℝ) * (b - 1) ≤ ((k - 2 : ℕ) : ℝ) * (b - 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
    have hcond1 : t ≤ -c * (S.N (k - 2)) ^ (-β) := by
      have hb1 : Real.log (max C₁ 1) / (β * Real.log N₀) < b ^ (k - 2) :=
        lt_of_le_of_lt (le_max_left _ _) hbm_gt
      have hlog_lt : Real.log (max C₁ 1) < b ^ (k - 2) * (β * Real.log N₀) :=
        (div_lt_iff₀ (mul_pos hβ hlogN)).mp hb1
      have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1))] at hexp_lt
      have hNpow : (S.N (k - 2)) ^ β = Real.exp (b ^ (k - 2) * (β * Real.log N₀)) := by
        change (N₀ ^ (b ^ (k - 2))) ^ β = _
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
        congr 1; ring
      have hC1_le : c / (-t) ≤ (S.N (k - 2)) ^ β := by
        rw [hNpow]
        exact le_trans (le_max_left C₁ 1) hexp_lt.le
      have hmul : c ≤ (-t) * (S.N (k - 2)) ^ β := by
        have := (div_le_iff₀ h_abs_t).mp hC1_le
        linarith
      rw [Real.rpow_neg (S.pos (k - 2)).le]
      have hpos_pow : 0 < (S.N (k - 2)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 2)) β
      have hdiv : c * ((S.N (k - 2)) ^ β)⁻¹ ≤ -t := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos_pow]
        linarith
      linarith
    have hmax_eq :
        max t (-c * (S.N (k - 2)) ^ (-β)) = -c * (S.N (k - 2)) ^ (-β) :=
      max_eq_right hcond1
    have hratio_eq :
        (S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β) = Real.exp (γ * b ^ (k - 2)) := by
      change (N₀ ^ (b ^ (k - 1))) ^ β * (N₀ ^ (b ^ (k - 2))) ^ (-β) = _
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
        Real.rpow_def_of_pos hNpos]
      congr 1
      have hk1_eq : k - 1 = (k - 2) + 1 := by omega
      rw [hk1_eq, pow_succ]
      dsimp [γ]; ring
    have hcond2 : p * b ^ k * Real.log N₀ ≤ (c / 2) * Real.exp (γ * b ^ (k - 2)) := by
      have hb2 : C₂ < b ^ (k - 2) := lt_of_le_of_lt (le_max_right _ _) hbm_gt
      have hquad := hexp_quad (γ * b ^ (k - 2)) (by positivity)
      have hbk_eq : b ^ k = b ^ 2 * b ^ (k - 2) := by
        have hk_eq : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk_eq, pow_add]
        ring
      rw [hbk_eq]
      have hbm_pos : 0 < b ^ (k - 2) := pow_pos (lt_trans zero_lt_one hb) _
      have hC2_ineq : 8 * p * b ^ 2 * Real.log N₀ ≤ c * γ ^ 2 * b ^ (k - 2) := by
        have hcγ : 0 < c * γ ^ 2 := by positivity
        have := (div_lt_iff₀ hcγ).mp hb2
        linarith
      have hpoly_le :
          p * (b ^ 2 * b ^ (k - 2)) * Real.log N₀ ≤
            (c / 2) * ((γ * b ^ (k - 2)) ^ 2 / 4) := by
        have hmul := mul_le_mul_of_nonneg_right hC2_ineq hbm_pos.le
        linarith
      exact le_trans hpoly_le (mul_le_mul_of_nonneg_left hquad (by positivity))
    have hXk := htrap k hk3
    rw [hmax_eq] at hXk
    unfold shellBesovTerm
    rw [abs_of_nonneg (h0_nonneg k)]
    have hmul_Ns := mul_le_mul_of_nonneg_left hXk (Real.rpow_pos_of_pos (S.pos k) σ).le
    have hrhs_le_two :
        (S.N k) ^ σ * (2 * (S.N k) ^ (β - α) *
          Real.exp (((1 : ℝ) / 2) * (S.N (k - 1)) ^ β * (-c * (S.N (k - 2)) ^ (-β)))) ≤ 2 := by
      have hcombine :
          (S.N k) ^ σ * (2 * (S.N k) ^ (β - α) *
            Real.exp (((1 : ℝ) / 2) * (S.N (k - 1)) ^ β * (-c * (S.N (k - 2)) ^ (-β)))) =
          2 * ((S.N k) ^ (σ + (β - α)) *
            Real.exp (-(c / 2) * ((S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β)))) := by
        rw [Real.rpow_add (S.pos k)]
        ring_nf
      rw [hcombine, hratio_eq]
      have hpow_le : (S.N k) ^ (σ + (β - α)) ≤ (S.N k) ^ p := by
        refine Real.rpow_le_rpow_of_exponent_le (S.one_lt k).le ?_
        dsimp [p]
        have : σ + (β - α) = σ + β - α := by ring
        rw [this]; exact le_max_left _ _
      have hNp_eq : (S.N k) ^ p = Real.exp (p * b ^ k * Real.log N₀) := by
        change (N₀ ^ (b ^ k)) ^ p = _
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
        congr 1; ring
      have hprod_le_one :
          (S.N k) ^ (σ + (β - α)) * Real.exp (-(c / 2) * Real.exp (γ * b ^ (k - 2))) ≤ 1 := by
        calc (S.N k) ^ (σ + (β - α)) * Real.exp (-(c / 2) * Real.exp (γ * b ^ (k - 2)))
            ≤ (S.N k) ^ p * Real.exp (-(c / 2) * Real.exp (γ * b ^ (k - 2))) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
          _ = Real.exp (p * b ^ k * Real.log N₀ - (c / 2) * Real.exp (γ * b ^ (k - 2))) := by
              rw [hNp_eq, ← Real.exp_add]; ring_nf
          _ ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    exact le_trans (le_trans hmul_Ns hrhs_le_two) (le_max_right _ _)

/-- **Exact Vanishing of the Viscous Deactivation Force Near the Blow-Up Time**
(`arXiv:2605.13827v1` Remark 1.4 & §3.3):
for the viscous deactivation force `f_k(t) = (1 - ρ_k(t)) ν N_k² X_k(t)` (`f₀ ≡ 0`) where
`ρ_k(t) = 1` on `[t_k / 2, 0]`, every finite mode vanishes on `[t_k / 2, 0]` and
`‖f(t)‖_{𝒞^s} → 0` as `t → 0⁻` across every `s > 0` (witnessed explicitly on `(t_3 / 2, 0]` for
the first shells and super-exponentially damped on all higher shells). -/
theorem doubleExp_viscous_deactivation_force_vanishes_near_blowup
    {N₀ b ν α β c s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν) (hβ : 0 < β) (hc : 0 < c)
    (ρ : ℝ → ℕ → ℝ) (X : ℝ → ℕ → ℝ)
    (hρ_low : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ t ∈ Set.Icc (-c / (2 * N₀ ^ β)) 0, ρ t k = 1)
    (hρ_high : ∀ k : ℕ, 3 ≤ k →
      ∀ t ∈ Set.Icc (-(c / 2) * ((doubleExpScale N₀ b hN₀ hb).N (k - 2)) ^ (-β)) 0, ρ t k = 1)
    (hρ_bounds : ∀ t : ℝ, ∀ k : ℕ, 0 ≤ ρ t k ∧ ρ t k ≤ 1)
    (hX_nonneg : ∀ t ≤ 0, ∀ k : ℕ, 0 ≤ X t k)
    (htrap : ∀ t ≤ 0, ∀ k : ℕ, 3 ≤ k →
      X t k ≤ 2 * ((doubleExpScale N₀ b hN₀ hb).N k) ^ (β - α) *
        Real.exp (((1 : ℝ) / 2) * ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ β *
          max t (-c * ((doubleExpScale N₀ b hN₀ hb).N (k - 2)) ^ (-β)))) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Icc (-δ) 0, ∀ k : ℕ,
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb) s
        (fun j => if j = 0 then 0 else (1 - ρ t j) * ν *
          ((doubleExpScale N₀ b hN₀ hb).N j) ^ 2 * X t j) k ≤ ε := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hlogN : 0 < Real.log N₀ := Real.log_pos hN₀
  intro ε hε
  -- For any k ≥ 3, if f_k(t) ≠ 0, then ρ t k ≠ 1, so t < -(c / 2) N_{k-2}^(-β) = t_k / 2!
  -- On t < t_k / 2, max t t_k ≤ t_k / 2 = -(c / 2) N_{k-2}^(-β), so the exponential factor is at most
  -- exp(-(c / 4) (N_{k-1} / N_{k-2})^β) = exp(-(c / 4) exp(γ b^(k-2)))!
  set p : ℝ := max (s + 2 + β - α) 1
  set γ : ℝ := β * (b - 1) * Real.log N₀
  have hγ_pos : 0 < γ := mul_pos (mul_pos hβ (by linarith)) hlogN
  have hexp_quad : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 4 ≤ Real.exp x := by
    intro x hx
    have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
    rw [h3] at h2; linarith
  -- Choose K₁ ≥ 3 such that for all k ≥ K₁, 2 ν N_k^(s + 2 + β - α) exp(-(c/4) exp(γ b^(k-2))) ≤ ε.
  set L_eps : ℝ := max (Real.log (2 * ν / ε)) 0
  set C_high : ℝ := (16 * (p * b ^ 2 * Real.log N₀ + L_eps)) / (c * γ ^ 2)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (C_high / (b - 1))
  let K₁ : ℕ := m₁ + 3
  -- Now choose δ > 0 small enough that [-δ, 0] lies inside [t_k / 2, 0] for ALL 1 ≤ k < K₁!
  let δ : ℝ := min (c / (2 * N₀ ^ β)) ((c / 2) * (S.N K₁) ^ (-β))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (div_pos hc (mul_pos two_pos (Real.rpow_pos_of_pos hNpos β)))
      (mul_pos (half_pos hc) (Real.rpow_pos_of_pos (S.pos K₁) (-β)))
  refine ⟨δ, hδ_pos, fun t ht k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · unfold shellBesovTerm
    simp [hε.le]
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
    by_cases hk_le2 : k ≤ 2
    · have ht_low : t ∈ Set.Icc (-c / (2 * N₀ ^ β)) 0 := by
        refine ⟨?_, ht.2⟩
        have hδ1 : δ ≤ c / (2 * N₀ ^ β) := min_le_left _ _
        have hneg_eq : -c / (2 * N₀ ^ β) = -(c / (2 * N₀ ^ β)) := neg_div _ _
        linarith [ht.1]
      have hρ1 := hρ_low k hk_pos hk_le2 t ht_low
      unfold shellBesovTerm
      simp [hk0, hρ1, hε.le]
    · have hk3 : 3 ≤ k := by omega
      by_cases hk_lt : k < K₁
      · -- Since k - 2 < K₁, S.N (k - 2) < S.N K₁, so (S.N K₁)^(-β) ≤ (S.N (k - 2))^(-β)
        have hN_le : S.N (k - 2) ≤ S.N K₁ := (S.strictMono (by omega)).le
        have hpow_ge : (S.N K₁) ^ (-β) ≤ (S.N (k - 2)) ^ (-β) := by
          rw [Real.rpow_neg (S.pos K₁).le, Real.rpow_neg (S.pos (k - 2)).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (S.pos (k - 2)) β)
            (Real.rpow_le_rpow (S.pos (k - 2)).le hN_le hβ.le)
        have ht_high : t ∈ Set.Icc (-(c / 2) * (S.N (k - 2)) ^ (-β)) 0 := by
          refine ⟨?_, ht.2⟩
          have hδ2 : δ ≤ (c / 2) * (S.N K₁) ^ (-β) := min_le_right _ _
          have hmul : (c / 2) * (S.N K₁) ^ (-β) ≤ (c / 2) * (S.N (k - 2)) ^ (-β) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          linarith [ht.1]
        have hρ1 := hρ_high k hk3 t ht_high
        unfold shellBesovTerm
        simp [hk0, hρ1, hε.le]
      · -- High mode k ≥ K₁: either t ≥ -(c/2) N_{k-2}^(-β) (so ρ_k = 1 and f_k = 0),
        -- or t < -(c/2) N_{k-2}^(-β) (so super-exponential decay gives ≤ ε)!
        by_cases ht_supp : -(c / 2) * (S.N (k - 2)) ^ (-β) ≤ t
        · have hρ1 := hρ_high k hk3 t ⟨ht_supp, ht.2⟩
          unfold shellBesovTerm
          simp [hk0, hρ1, hε.le]
        · have ht_supp' : t < -(c / 2) * (S.N (k - 2)) ^ (-β) := lt_of_not_ge ht_supp
          have hk_ge : K₁ ≤ k := Nat.le_of_not_lt hk_lt
          have hkm2_ge : m₁ ≤ k - 2 := by omega
          have hbm_gt : C_high < b ^ (k - 2) := by
            have h1 : (m₁ : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hkm2_ge
            have h2 := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) (k - 2)
            have h3 : C_high < (m₁ : ℝ) * (b - 1) :=
              (div_lt_iff₀ (by linarith : 0 < b - 1)).mp hm₁
            have h4 : (m₁ : ℝ) * (b - 1) ≤ ((k - 2 : ℕ) : ℝ) * (b - 1) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
            linarith
          have hmax_le :
              max t (-c * (S.N (k - 2)) ^ (-β)) ≤ -(c / 2) * (S.N (k - 2)) ^ (-β) := by
            refine max_le ht_supp'.le ?_
            have hpos_pow : 0 < (S.N (k - 2)) ^ (-β) := Real.rpow_pos_of_pos (S.pos (k - 2)) _
            nlinarith
          have h1_sub_le : |1 - ρ t k| ≤ 1 := by
            rcases hρ_bounds t k with ⟨h0, h1⟩
            rw [abs_of_nonneg (by linarith)]
            linarith
          unfold shellBesovTerm
          simp only [hk0, ↓reduceIte]
          have habs_eq :
              |(1 - ρ t k) * ν * (S.N k) ^ 2 * X t k| ≤ ν * (S.N k) ^ 2 * X t k := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν, abs_of_pos (sq_pos_of_pos (S.pos k)),
              abs_of_nonneg (hX_nonneg t ht.2 k)]
            calc |1 - ρ t k| * ν * (S.N k) ^ 2 * X t k
                ≤ 1 * ν * (S.N k) ^ 2 * X t k := by
                  have : 0 ≤ ν * (S.N k) ^ 2 * X t k :=
                    mul_nonneg (by positivity) (hX_nonneg t ht.2 k)
                  nlinarith
              _ = ν * (S.N k) ^ 2 * X t k := by ring
          have hXk := htrap t ht.2 k hk3
          have hexp_mono :
              Real.exp (((1 : ℝ) / 2) * (S.N (k - 1)) ^ β *
                max t (-c * (S.N (k - 2)) ^ (-β))) ≤
              Real.exp (-(c / 4) * ((S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β))) := by
            refine Real.exp_le_exp.mpr ?_
            have hpos_km1 : 0 < (S.N (k - 1)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 1)) β
            have hmul := mul_le_mul_of_nonneg_left hmax_le (by positivity : (0 : ℝ) ≤ (1 / 2) * (S.N (k - 1)) ^ β)
            linarith
          have hratio_eq :
              (S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β) = Real.exp (γ * b ^ (k - 2)) := by
            change (N₀ ^ (b ^ (k - 1))) ^ β * (N₀ ^ (b ^ (k - 2))) ^ (-β) = _
            rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
              Real.rpow_def_of_pos hNpos]
            congr 1
            have hk1_eq : k - 1 = (k - 2) + 1 := by omega
            rw [hk1_eq, pow_succ]; dsimp [γ]; ring
          have hstep1 :
              (S.N k) ^ s * |(1 - ρ t k) * ν * (S.N k) ^ 2 * X t k| ≤
                2 * ν * ((S.N k) ^ (s + 2 + (β - α)) *
                  Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) := by
            have hNs_nonneg : 0 ≤ (S.N k) ^ s := (Real.rpow_pos_of_pos (S.pos k) s).le
            have hNba_nonneg : 0 ≤ 2 * (S.N k) ^ (β - α) :=
              mul_nonneg two_pos.le (Real.rpow_pos_of_pos (S.pos k) (β - α)).le
            have h1 := mul_le_mul_of_nonneg_left habs_eq hNs_nonneg
            have h2 := mul_le_mul_of_nonneg_left
              (le_trans hXk (mul_le_mul_of_nonneg_left hexp_mono hNba_nonneg))
              (mul_nonneg hNs_nonneg (mul_nonneg hν.le (sq_nonneg (S.N k))))
            rw [hratio_eq] at h2
            have hpow_comb :
                (S.N k) ^ s * (S.N k) ^ 2 * (S.N k) ^ (β - α) =
                  (S.N k) ^ (s + 2 + (β - α)) := by
              rw [← Real.rpow_natCast (S.N k) 2, ← Real.rpow_add (S.pos k),
                ← Real.rpow_add (S.pos k)]
              congr 1
            have hrew :
                (S.N k) ^ s * (ν * (S.N k) ^ 2) *
                  (2 * (S.N k) ^ (β - α) * Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) =
                2 * ν * (((S.N k) ^ s * (S.N k) ^ 2 * (S.N k) ^ (β - α)) *
                  Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) := by ring
            rw [hrew, hpow_comb] at h2
            have h1' :
                (S.N k) ^ s * (ν * (S.N k) ^ 2 * X t k) =
                  (S.N k) ^ s * (ν * (S.N k) ^ 2) * X t k := by ring
            linarith
          have hpow_le : (S.N k) ^ (s + 2 + (β - α)) ≤ (S.N k) ^ p := by
            refine Real.rpow_le_rpow_of_exponent_le (S.one_lt k).le ?_
            dsimp [p]
            have : s + 2 + (β - α) = s + 2 + β - α := by ring
            rw [this]; exact le_max_left _ _
          have hNp_eq : (S.N k) ^ p = Real.exp (p * b ^ k * Real.log N₀) := by
            change (N₀ ^ (b ^ k)) ^ p = _
            rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
            congr 1; ring
          have hexp_bound :
              p * b ^ k * Real.log N₀ + Real.log (2 * ν / ε) ≤
                (c / 4) * Real.exp (γ * b ^ (k - 2)) := by
            have hquad := hexp_quad (γ * b ^ (k - 2)) (by positivity)
            have hbk_eq : b ^ k = b ^ 2 * b ^ (k - 2) := by
              have hk_eq : k = (k - 2) + 2 := by omega
              conv_lhs => rw [hk_eq, pow_add]
              ring
            rw [hbk_eq]
            have hbm_one : 1 ≤ b ^ (k - 2) := one_le_pow₀ hb.le
            have hbm_pos : 0 < b ^ (k - 2) := pow_pos (lt_trans zero_lt_one hb) _
            have hC_ineq :
                16 * (p * b ^ 2 * Real.log N₀ + L_eps) ≤ c * γ ^ 2 * b ^ (k - 2) := by
              have hcγ : 0 < c * γ ^ 2 := by positivity
              have := (div_lt_iff₀ hcγ).mp hbm_gt
              linarith
            have hL_le : Real.log (2 * ν / ε) ≤ L_eps * b ^ (k - 2) := by
              have h1 : Real.log (2 * ν / ε) ≤ L_eps := le_max_left _ _
              have h2 : L_eps ≤ L_eps * b ^ (k - 2) :=
                le_mul_of_one_le_right (le_max_right _ _) hbm_one
              exact le_trans h1 h2
            have hmul := mul_le_mul_of_nonneg_right hC_ineq hbm_pos.le
            have hpoly :
                p * (b ^ 2 * b ^ (k - 2)) * Real.log N₀ + L_eps * b ^ (k - 2) ≤
                  (c / 4) * ((γ * b ^ (k - 2)) ^ 2 / 4) := by linarith
            linarith [mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ c / 4)]
          have hprod_le :
              2 * ν * ((S.N k) ^ p * Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) ≤ ε := by
            rw [hNp_eq, ← Real.exp_add]
            have hexp_le :
                Real.exp (p * b ^ k * Real.log N₀ + -(c / 4) * Real.exp (γ * b ^ (k - 2))) ≤
                  ε / (2 * ν) := by
              rw [← Real.exp_log (div_pos hε (by positivity))]
              refine Real.exp_le_exp.mpr ?_
              have hlog_inv : Real.log (ε / (2 * ν)) = -Real.log (2 * ν / ε) := by
                rw [← Real.log_inv, inv_div]
              rw [hlog_inv]
              linarith
            calc 2 * ν * Real.exp (p * b ^ k * Real.log N₀ + -(c / 4) * Real.exp (γ * b ^ (k - 2)))
                ≤ 2 * ν * (ε / (2 * ν)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = ε := by field_simp [hν.ne']
          have hstep2 :
              2 * ν * ((S.N k) ^ (s + 2 + (β - α)) *
                Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) ≤
              2 * ν * ((S.N k) ^ p * Real.exp (-(c / 4) * Real.exp (γ * b ^ (k - 2)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)
          exact le_trans hstep1 (le_trans hstep2 hprod_le)

end TruthMines.NavierStokesRegularityAndBlowupBarriers
