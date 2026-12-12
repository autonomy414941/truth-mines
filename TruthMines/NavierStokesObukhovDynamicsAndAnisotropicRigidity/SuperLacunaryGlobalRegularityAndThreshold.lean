import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.Defs

/-!
# Unconditional Signed Super-Lacunary Global Regularity (`b > α / 2`) and High-Shell Dominance

Pure-kernel Lean 4 theorems establishing the complete super-lacunary regularity side (`b > α / 2`)
of the double-exponential Obukhov shell phase transition (`arXiv:2605.13827v1`), without any sign
restriction on the shell modes `X_k(t)` and without assuming any trajectory energy bound a priori:

1. **Exact Differentiated Galerkin Energy Law & Unconditional A Priori `L²` Energy Bound**
   (`galerkinObukhov_physical_nonlinear_flux_eq_zero`, `galerkinObukhov_shellEnergy_hasDerivAt`,
   `forced_galerkinObukhov_a_priori_energy_bound`): derives the trajectory kinetic-energy bound
   `e_K(X(t)) ≤ e_K(X(0)) + (T / (ν N₀²)) F_en` directly from the Galerkin ODE.
2. **Exact Weighted Sobolev `H^s` Nonlinear Combining Identity**
   (`weighted_sobolev_obukhov_nonlinear_flux_eq`, `galerkinObukhov_shellSobolevEnergy_hasDerivAt`):
   collapses the forward-cascade and high-high-low backflow sums into the single difference sum
   `∑_{m=0}^{K-1} (N_{m+1}^(2 s) - N_m^(2 s)) N_m^α X_m X_{m+1}²`, valid for arbitrary signs of `X`.
3. **High-Shell Asymptotic Viscous Dominance vs. Low-Shell Stationary Counterexample**
   (`high_shell_asymptotic_viscous_dominance_of_b_gt_half_alpha`,
   `low_shell_stretching_exceeds_damping_witness`): proves that viscous dissipation strictly
   absorbs convective stretching on all shells `j ≥ k_*(N₀, b, α, ν, A)` when `b > α / 2`, while
   exhibiting the exact `K = 1` stationary positive solution `X = (4, 1)` (`N₀ = 2, b = 2, α = 3,
   ν = 1, f = (24, -16)`, `e_1(X) = 17 / 2`) where stretching (`32`) is twice viscous damping
   (`16`), proving that all-shell dominance without the high-shell threshold `k_*` is false.
4. **Unconditional Arbitrary-Sign Uniform-in-`K` Global `H^s` and `𝒞^s` Regularity (`b > α / 2`)**
   (`unconditional_doubleExp_sobolev_global_regularity_of_b_gt_half_alpha`).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open scoped BigOperators

/-! ## Section 1: Exact differentiated Galerkin energy law & a priori `L²` energy bound -/

/-- Exact cancellation of the physical `L²`-scaled nonlinear Obukhov energy flux
`∑_{k=0}^K X_k (N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² 1_{k < K}) = 0`
for all `K ∈ ℕ` and all scale sequences `S`. -/
theorem galerkinObukhov_physical_nonlinear_flux_eq_zero (S : ScaleSequence) (α : ℝ)
    (X : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) = 0 := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                 (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
        (∑ k ∈ Finset.range (m + 1),
          X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                 (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) -
          X m * ((S.N m) ^ α * (X (m + 1)) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsame :
          (∑ k ∈ Finset.range m,
            X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                   (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
          (∑ k ∈ Finset.range m,
            X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                   (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1]
      rw [hsame]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      have hnlt : ¬ m < m := Nat.lt_irrefl m
      simp only [hlt, hnlt, ↓reduceIte]
      ring
    rw [hsplit, ih]
    have hnlt1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hnlt1, hne0, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **Exact Differentiated Energy Balance** for any `C¹` Galerkin solution of the physical
Obukhov shell ODE system (`arXiv:2605.13827v1` §2). -/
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
      convert (hODE k hk).pow 2 using 1
      ring
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
  convert hsum.const_mul ((1 : ℝ) / 2) using 1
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
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, hflux, add_zero]

/-- Weighted Young absorption of forcing against half of the weighted enstrophy dissipation:
`∑_{k=0}^K N_k^(2 s) X_k f_k - (ν / 2) ∑_{k=0}^K N_k^(2 s + 2) X_k² ≤ (1 / (ν N₀²)) ℰ_{s,K}(f)`. -/
theorem weighted_forcing_dissipation_absorption (S : ScaleSequence) {ν : ℝ} (hν : 0 < ν)
    (s : ℝ) (K : ℕ) (X f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X k * f k)) -
      (ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X k) ^ 2)) ≤
      (1 / (ν * (S.N 0) ^ 2)) * shellSobolevEnergy S s K f := by
  have hN0 : 0 < S.N 0 := S.pos 0
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * (X k * f k) -
        (ν / 2) * ((S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X k) ^ 2)) ≤
      (S.N k) ^ (2 * s) * ((1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2) := by
    intro k _
    have hNs_nonneg : 0 ≤ (S.N k) ^ (2 * s) := (Real.rpow_pos_of_pos (S.pos k) (2 * s)).le
    have hNk : S.N 0 ≤ S.N k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_rfl
      · exact le_of_lt (S.strictMono hk)
    have hNk_pos : 0 < S.N k := S.pos k
    have hsq : 0 ≤ (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have h1 : X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2) ≤
        (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) := by
      have hexp :
          (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) -
            (X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2)) =
          (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) := by
        field_simp [hNk_pos.ne', hν.ne']
        ring
      linarith
    have h2 : (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) ≤ (1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2 := by
      have hden_le : 2 * ν * (S.N 0) ^ 2 ≤ 2 * ν * (S.N k) ^ 2 := by
        have := pow_le_pow_left₀ hN0.le hNk 2
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg (f k)) (by positivity) hden_le
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) hNs_nonneg
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hrhs :
      (∑ k ∈ Finset.range (K + 1),
        (S.N k) ^ (2 * s) * ((1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2)) =
      (1 / (ν * (S.N 0) ^ 2)) * shellSobolevEnergy S s K f := by
    unfold shellSobolevEnergy
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

/-- **Unconditional A Priori Galerkin `L²` Energy Bound Derived Directly From the ODE**:
every `C¹` Galerkin solution `X` on `[0, T]` under forcing `e_K(f(t)) ≤ F_en` satisfies
`e_K(X(t)) ≤ e_K(X(0)) + (T / (ν N₀²)) F_en` for all `t ∈ [0, T]`, with no sign or trajectory
boundedness assumptions. -/
theorem forced_galerkinObukhov_a_priori_energy_bound (S : ScaleSequence) {ν α T F_en : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hF : 0 ≤ F_en) (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    ∀ t ∈ Set.Icc 0 T,
      shellEnergy K (X t) ≤ shellEnergy K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_en := by
  let R : ℝ := (1 / (ν * (S.N 0) ^ 2)) * F_en
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]; exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _))) hF
  let Ψ : ℝ → ℝ := fun t => shellEnergy K (X t) - R * t
  have hΨ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hEd := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t (hODE t ht)
    have hlin : HasDerivAt (fun τ => R * τ) R t := by
      simpa using (hasDerivAt_id t).const_mul R
    refine ⟨_, hEd.sub hlin, ?_⟩
    have habs := weighted_forcing_dissipation_absorption S hν 0 K (X t) (f t)
    have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
      unfold shellSobolevEnergy shellEnergy
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hsum_xf :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (X t k * f t k)) =
          ∑ k ∈ Finset.range (K + 1), X t k * f t k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hsum_enst :
        (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (X t k) ^ 2)) =
          shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hE0_f, hsum_xf, hsum_enst] at habs
    have henst_nn : 0 ≤ shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      exact Finset.sum_nonneg fun k _ => by positivity
    have hf_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ R :=
      mul_le_mul_of_nonneg_left (hf_en t ht)
        (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
    nlinarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Ψ (Set.Icc 0 T) := by
      intro t ht; rcases hΨ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Ψ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  intro t ht
  have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp [Ψ, R] at hle
  have htT : R * t ≤ R * T := mul_le_mul_of_nonneg_left ht.2 hR_nonneg
  dsimp [R] at htT
  have hrew : (1 / (ν * (S.N 0) ^ 2)) * F_en * T = (T / (ν * (S.N 0) ^ 2)) * F_en := by ring
  linarith

/-- Pointwise single-shell bound from the truncated kinetic energy: `|X j| ≤ √(2 e_K(X))`. -/
theorem abs_mode_le_sqrt_two_mul_shellEnergy {K j : ℕ} (hj : j ≤ K) (X : ℕ → ℝ) :
    |X j| ≤ Real.sqrt (2 * shellEnergy K X) := by
  have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle : (X j) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (X k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (X k)) hj_mem
  have h2 : (X j) ^ 2 ≤ 2 * shellEnergy K X := by unfold shellEnergy; linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

/-! ## Section 2: Weighted Sobolev `H^s` nonlinear combining identity for signed trajectories -/

/-- **Exact Weighted Sobolev `H^s` Nonlinear Combining Identity**:
across all cutoffs `K ∈ ℕ`, all `s ∈ ℝ`, and all signed vectors `X : ℕ → ℝ`, the forward-cascade
and high-high-low backflow terms combine into a single monomial sum:
`∑_{k=0}^K N_k^(2 s) X_k (N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² 1_{k < K})`
`= ∑_{m=0}^{K-1} ((N_{m+1})^(2 s) - (N_m)^(2 s)) (N_m)^α X_m (X_{m+1})²`. -/
theorem weighted_sobolev_obukhov_nonlinear_flux_eq (S : ScaleSequence) (α s : ℝ)
    (X : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * X k *
        ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
         (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
    ∑ m ∈ Finset.range K,
      ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
        (S.N m) ^ α * X m * (X (m + 1)) ^ 2 := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (2 * s) * X k *
            ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (2 * s) * X k *
            ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) -
          (S.N m) ^ (2 * s) * X m * ((S.N m) ^ α * (X (m + 1)) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsame :
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (2 * s) * X k *
              ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
               (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (2 * s) * X k *
              ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
               (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1]
      rw [hsame]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      have hnlt : ¬ m < m := Nat.lt_irrefl m
      simp only [hlt, hnlt, ↓reduceIte]
      ring
    rw [Finset.sum_range_succ (n := m + 1), hsplit, ih, Finset.sum_range_succ]
    have hnlt1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hnlt1, hne0, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **Exact Differentiated Sobolev `H^s` Shell Energy Identity** for arbitrary signed Galerkin
solutions of the physical Obukhov ODE system. -/
theorem galerkinObukhov_shellSobolevEnergy_hasDerivAt (S : ScaleSequence) (ν α s : ℝ) (K : ℕ)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellSobolevEnergy S s K (X τ))
      (-ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
        (∑ m ∈ Finset.range K,
          ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
            (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k))) t := by
  unfold shellSobolevEnergy
  have hsum :
      HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X τ k) ^ 2)
        (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * s) * (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k)) t := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => (S.N k) ^ (2 * s) * (X τ k) ^ 2)
          ((S.N k) ^ (2 * s) * (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k)) t := by
      intro k hk
      convert ((hODE k hk).pow 2).const_mul ((S.N k) ^ (2 * s)) using 1
      ring
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by simp)
  convert hsum.const_mul ((1 : ℝ) / 2) using 1
  rw [← weighted_sobolev_obukhov_nonlinear_flux_eq S α s (X t) K]
  unfold obukhovPhysicalRHS
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## Section 3: High-shell asymptotic viscous dominance vs. low-shell stationary counterexample -/

/-- **Low-Shell Counterexample to All-Shell Viscous Dominance (`b > α / 2`)**:
for `N₀ = 2, b = 2, α = 3, ν = 1` (`b = 2 > 3 / 2 = α / 2`, so `N₀ = 2, N₁ = 4`) and cutoff
`K = 1`, the stationary positive trajectory `X(t) = (4, 1, 0, …)` under constant forcing
`f(t) = (24, -16, 0, …)` solves `obukhovPhysicalRHS = 0` identically on `[0, ∞)` with kinetic
energy `17 / 2`, yet at shell `k = 1` convective stretching `N₀^α X₀ X₁ = 32` is strictly twice
viscous damping `ν N₁² X₁ = 16`. Thus viscous dominance holds only asymptotically on high shells
`k ≥ k_*`, and low shells genuinely contribute positive finite amplification ceiling `Λ_* > 0`. -/
theorem low_shell_stretching_exceeds_damping_witness :
    let S := doubleExpScale 2 2 (by norm_num) (by norm_num)
    let X : ℕ → ℝ := fun k => if k = 0 then 4 else if k = 1 then 1 else 0
    let f : ℕ → ℝ := fun k => if k = 0 then 24 else if k = 1 then -16 else 0
    (2 : ℝ) > (3 : ℝ) / 2 ∧
    obukhovPhysicalRHS S 1 3 1 X f 0 = 0 ∧
    obukhovPhysicalRHS S 1 3 1 X f 1 = 0 ∧
    shellEnergy 1 X = (17 : ℝ) / 2 ∧
    (S.N 0) ^ (3 : ℝ) * X 0 * X 1 = 32 ∧
    (1 : ℝ) * (S.N 1) ^ 2 * X 1 = 16 ∧
    (1 : ℝ) * (S.N 1) ^ 2 * X 1 < (S.N 0) ^ (3 : ℝ) * X 0 * X 1 := by
  dsimp only
  have hN0 : (doubleExpScale 2 2 (by norm_num) (by norm_num)).N 0 = 2 := by
    change (2 : ℝ) ^ ((2 : ℝ) ^ (0 : ℕ)) = 2
    rw [pow_zero, Real.rpow_one]
  have hN1 : (doubleExpScale 2 2 (by norm_num) (by norm_num)).N 1 = 4 := by
    change (2 : ℝ) ^ ((2 : ℝ) ^ (1 : ℕ)) = 4
    rw [pow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hN0_cube : ((2 : ℝ) : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold obukhovPhysicalRHS
    simp [hN0, hN0_cube]
    norm_num
  · unfold obukhovPhysicalRHS
    simp [hN0, hN1, hN0_cube]
    norm_num
  · unfold shellEnergy
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  · simp [hN0, hN0_cube]; norm_num
  · simp [hN1]; norm_num
  · simp [hN0, hN1, hN0_cube]; norm_num

/-- **High-Shell Asymptotic Viscous Dominance (`b > α / 2`)**:
for any `N₀ > 1, b > 1, ν > 0, α > 0` with `b > α / 2`, any `s ≥ 0`, and any mode amplitude bound
`A ≥ 0`, there exists an explicit shell threshold `k_* ≥ 1` such that for **every** shell
`j ≥ k_*`, every `|X_{j-1}| ≤ A`, and every `X_j ∈ ℝ`, half of the `j`-th Sobolev viscous
dissipation `(ν / 2) N_j^(2 s + 2) X_j²` strictly absorbs the `j`-th Sobolev nonlinear stretching
`|(N_j^(2 s) - N_{j-1}^(2 s)) N_{j-1}^α X_{j-1} X_j²|`. -/
theorem high_shell_asymptotic_viscous_dominance_of_b_gt_half_alpha
    {N₀ b ν α s A : ℝ} (hN₀ : 1 < N₀) (hb_one : 1 < b) (hν : 0 < ν)
    (_hα : 0 < α) (hb : α / 2 < b) (hs : 0 ≤ s) (_hA : 0 ≤ A) :
    ∃ k_star : ℕ, 1 ≤ k_star ∧ ∀ j : ℕ, k_star ≤ j →
      ∀ X_prev X_cur : ℝ, |X_prev| ≤ A →
        |(((doubleExpScale N₀ b hN₀ hb_one).N j) ^ (2 * s) -
            ((doubleExpScale N₀ b hN₀ hb_one).N (j - 1)) ^ (2 * s)) *
          ((doubleExpScale N₀ b hN₀ hb_one).N (j - 1)) ^ α * X_prev * X_cur ^ 2| ≤
        (ν / 2) * ((doubleExpScale N₀ b hN₀ hb_one).N j) ^ (2 * s) *
          (((doubleExpScale N₀ b hN₀ hb_one).N j) ^ 2 * X_cur ^ 2) := by
  let S := doubleExpScale N₀ b hN₀ hb_one
  have hb_pos : 0 < b := lt_trans zero_lt_one hb_one
  have hgap : 0 < 2 - α / b := by
    have : α / b < 2 := (div_lt_iff₀ hb_pos).mpr (by linarith)
    linarith
  have hlogN : 0 < Real.log N₀ := Real.log_pos hN₀
  set target : ℝ := max (2 * A / ν) 1
  have htarget_pos : 0 < target := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨m₀, hm₀⟩ :=
    exists_nat_gt ((Real.log target / ((2 - α / b) * Real.log N₀)) / (b - 1))
  refine ⟨m₀ + 1, by omega, fun j hj X_prev X_cur hXp => ?_⟩
  have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ m₀ + 1) hj
  have hprev_lt : S.N (j - 1) ≤ S.N j := (S.strictMono (by omega : j - 1 < j)).le
  have hNs_diff_nonneg :
      0 ≤ (S.N j) ^ (2 * s) - (S.N (j - 1)) ^ (2 * s) := by
    have hle := Real.rpow_le_rpow (S.pos (j - 1)).le hprev_lt (by linarith : 0 ≤ 2 * s)
    linarith
  have hNs_diff_le :
      (S.N j) ^ (2 * s) - (S.N (j - 1)) ^ (2 * s) ≤ (S.N j) ^ (2 * s) := by
    have hpos := Real.rpow_pos_of_pos (S.pos (j - 1)) (2 * s)
    linarith
  have hbj_gt : Real.log target / ((2 - α / b) * Real.log N₀) < b ^ j := by
    have h1 : (m₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) j
    have h3 : Real.log target / ((2 - α / b) * Real.log N₀) < (m₀ : ℝ) * (b - 1) :=
      (div_lt_iff₀ (by linarith : 0 < b - 1)).mp hm₀
    have h4 : (m₀ : ℝ) * (b - 1) ≤ (j : ℝ) * (b - 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hNj_dom : 2 * A / ν ≤ (S.N j) ^ (2 - α / b) := by
    have hden_pos : 0 < (2 - α / b) * Real.log N₀ := mul_pos hgap hlogN
    have hlog_lt : Real.log target < b ^ j * ((2 - α / b) * Real.log N₀) :=
      (div_lt_iff₀ hden_pos).mp hbj_gt
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log htarget_pos] at hexp_lt
    have hNj_eq : (S.N j) ^ (2 - α / b) = Real.exp (b ^ j * ((2 - α / b) * Real.log N₀)) := by
      change (N₀ ^ (b ^ j)) ^ (2 - α / b) = _
      rw [← Real.rpow_mul (lt_trans zero_lt_one hN₀).le,
        Real.rpow_def_of_pos (lt_trans zero_lt_one hN₀)]
      congr 1; ring
    rw [hNj_eq]
    exact le_trans (le_max_left _ _) hexp_lt.le
  have hprev_pow : (S.N (j - 1)) ^ α = (S.N j) ^ (α / b) :=
    doubleExpScale_prev_rpow_eq hN₀ hb_one α hj1
  have hcoeff_le : (S.N (j - 1)) ^ α * |X_prev| ≤ (ν / 2) * (S.N j) ^ 2 := by
    rw [hprev_pow]
    have hA_le : A ≤ (ν / 2) * (S.N j) ^ (2 - α / b) := by
      have := (div_le_iff₀ hν).mp hNj_dom
      linarith
    have hpos_ab : 0 < (S.N j) ^ (α / b) := Real.rpow_pos_of_pos (S.pos j) _
    calc (S.N j) ^ (α / b) * |X_prev|
        ≤ (S.N j) ^ (α / b) * A := mul_le_mul_of_nonneg_left hXp hpos_ab.le
      _ ≤ (S.N j) ^ (α / b) * ((ν / 2) * (S.N j) ^ (2 - α / b)) :=
          mul_le_mul_of_nonneg_left hA_le hpos_ab.le
      _ = (ν / 2) * ((S.N j) ^ (α / b) * (S.N j) ^ (2 - α / b)) := by ring
      _ = (ν / 2) * (S.N j) ^ 2 := by
          rw [← Real.rpow_add (S.pos j)]
          have : α / b + (2 - α / b) = ((2 : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hNs_diff_nonneg,
    abs_of_pos (Real.rpow_pos_of_pos (S.pos (j - 1)) α), abs_of_nonneg (sq_nonneg X_cur)]
  have hNs_pos : 0 ≤ (S.N j) ^ (2 * s) := (Real.rpow_pos_of_pos (S.pos j) (2 * s)).le
  calc ((S.N j) ^ (2 * s) - (S.N (j - 1)) ^ (2 * s)) * (S.N (j - 1)) ^ α * |X_prev| * X_cur ^ 2
      ≤ (S.N j) ^ (2 * s) * ((S.N (j - 1)) ^ α * |X_prev|) * X_cur ^ 2 := by
        have h1 : 0 ≤ ((S.N (j - 1)) ^ α * |X_prev|) * X_cur ^ 2 :=
          mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (S.pos (j - 1)) α).le (abs_nonneg _))
            (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right hNs_diff_le h1]
    _ ≤ (S.N j) ^ (2 * s) * ((ν / 2) * (S.N j) ^ 2) * X_cur ^ 2 := by
        have h2 : 0 ≤ X_cur ^ 2 := sq_nonneg X_cur
        have hm := mul_le_mul_of_nonneg_left hcoeff_le hNs_pos
        exact mul_le_mul_of_nonneg_right hm h2
    _ = (ν / 2) * (S.N j) ^ (2 * s) * ((S.N j) ^ 2 * X_cur ^ 2) := by ring

/-! ## Section 4: Unconditional arbitrary-sign global Sobolev & Besov regularity (`b > α / 2`) -/

/-- Explicit finite low-shell amplification ceiling `Λ_*(ν, α, b, A)` for `0 < α < 2 b` and `ν > 0`
via weighted Young completion of `-ν u² + (|A| + 1) u^(α / b)`. -/
noncomputable def superLacunaryGrowthCeiling (ν α b A : ℝ) : ℝ :=
  let p := α / b
  let w₂ := (2 - p) / 2
  w₂ * ((|A| + 1) * (2 * ν / p) ^ (-p / 2)) ^ (1 / w₂)

theorem superLacunaryGrowthCeiling_nonneg {ν α b : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hb : α / 2 < b) (A : ℝ) :
    0 ≤ superLacunaryGrowthCeiling ν α b A := by
  unfold superLacunaryGrowthCeiling
  have hb_pos : 0 < b := lt_trans (half_pos hα) hb
  have hp_lt_two : α / b < 2 := (div_lt_iff₀ hb_pos).mpr (by linarith)
  have hp_pos : 0 < α / b := div_pos hα hb_pos
  have hw₂ : 0 < (2 - α / b) / 2 := by linarith
  have hbase : 0 ≤ (|A| + 1) * (2 * ν / (α / b)) ^ (-(α / b) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg (by positivity) hp_pos.le) _)
  exact mul_nonneg hw₂.le (Real.rpow_nonneg hbase _)

theorem superLacunaryGrowthCeiling_bound {ν α b A u X_prev : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hb : α / 2 < b) (hu : 0 < u) (hX : |X_prev| ≤ |A|) :
    -ν * u ^ 2 + u ^ (α / b) * X_prev ≤ superLacunaryGrowthCeiling ν α b A := by
  have hb_pos : 0 < b := lt_trans (half_pos hα) hb
  set p : ℝ := α / b
  have hp_pos : 0 < p := div_pos hα hb_pos
  have hp_lt_two : p < 2 := by dsimp [p]; rw [div_lt_iff₀ hb_pos]; linarith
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
    rw [Real.mul_rpow hc_pos.le (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le]
    congr 2; dsimp [w₁]; ring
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
  have hw₁z₁ : w₁ * z₁ = ν * u ^ 2 := by dsimp [w₁, z₁, c]; field_simp [hp_pos.ne']
  have hX_le_B : X_prev ≤ B := by dsimp [B]; linarith [le_abs_self X_prev]
  have hup_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have hstep1 : u ^ p * X_prev ≤ B * u ^ p := by nlinarith
  have hceil_eq : w₂ * z₂ = superLacunaryGrowthCeiling ν α b A := by
    unfold superLacunaryGrowthCeiling; dsimp [p, w₁, w₂, z₂, B, c]; rw [neg_div]
  linarith

/-- **Cutoff-Uniform Arbitrary-Sign Finite-Galerkin A Priori `H^s` and `𝒞^s` Bound (`b > α / 2`)**:
for every `N₀ > 1, b > 1, ν > 0, α > 0` with `b > α / 2`, every `s ≥ 0`, every `T ≥ 0`, every
Galerkin cutoff `K ∈ ℕ`, and **every signed `C¹` Galerkin solution `X`** of
`X_k'(t) = obukhovPhysicalRHS_k(X(t), f(t))` on `[0, T]` with initial energy `e_K(X(0)) ≤ E₀`,
`L²` forcing bound `e_K(f(t)) ≤ F_en`, and `H^s` forcing bound `ℰ_{s,K}(f(t)) ≤ F_s` (requiring
**neither** `X_k(t) ≥ 0` **nor** an assumed trajectory energy bound):
`ℰ_{s,K}(X(T)) ≤ exp(2 Λ_* T) (ℰ_{s,K}(X(0)) + (T / (ν N₀²)) F_s)`,
where `Λ_* = superLacunaryGrowthCeiling (ν / 2) α b √(2 (E₀ + (T / (ν N₀²)) F_en))` is independent
of `K` and `s`, and every Besov mode `k ≤ K` obeys `N_k^s |X_k(T)| ≤ √(2 ℰ_{s,K}(X(T)))`.
Full `K = ∞` global existence, uniqueness, and `𝒞^∞` regularity across all `b ≥ α / 2` (including
the critical boundary `b = α / 2`) is established in
`CriticalAndUnforcedInfiniteShellRegularity.lean`. -/
theorem unconditional_doubleExp_sobolev_global_regularity_of_b_gt_half_alpha
    {N₀ b ν α s E₀ F_en F_s T : ℝ} (hN₀ : 1 < N₀) (hb_one : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hb : α / 2 < b) (hs : 0 ≤ s) (hE₀ : 0 ≤ E₀) (hFen : 0 ≤ F_en)
    (hFs : 0 ≤ F_s) (hT : 0 ≤ T) (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k)
        (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb_one) ν α K (X t) (f t) k) t)
    (hE_init : shellEnergy K (X 0) ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en)
    (hf_sob : ∀ t ∈ Set.Icc 0 T,
      shellSobolevEnergy (doubleExpScale N₀ b hN₀ hb_one) s K (f t) ≤ F_s) :
    let S := doubleExpScale N₀ b hN₀ hb_one
    let E_max := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
    let Λ := superLacunaryGrowthCeiling (ν / 2) α b (Real.sqrt (2 * E_max))
    shellSobolevEnergy S s K (X T) ≤
      Real.exp (2 * Λ * T) *
        (shellSobolevEnergy S s K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_s) ∧
    (∀ k ≤ K,
      shellBesovTerm S s (X T) k ≤
        Real.sqrt (2 * (Real.exp (2 * Λ * T) *
          (shellSobolevEnergy S s K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_s)))) := by
  dsimp only
  let S := doubleExpScale N₀ b hN₀ hb_one
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_nn : 0 ≤ E_max :=
    add_nonneg hE₀ (mul_nonneg (div_nonneg hT (mul_nonneg hν.le (sq_nonneg _))) hFen)
  have hapriori : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max := by
    intro t ht
    have h1 := forced_galerkinObukhov_a_priori_energy_bound S hν hT hFen K X f hODE hf_en t ht
    dsimp [E_max]; linarith
  let A : ℝ := Real.sqrt (2 * E_max)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  let Λ : ℝ := superLacunaryGrowthCeiling (ν / 2) α b A
  have hΛ_nn : 0 ≤ Λ := superLacunaryGrowthCeiling_nonneg (half_pos hν) hα hb A
  let R_s : ℝ := (1 / (ν * (S.N 0) ^ 2)) * F_s
  have hRs_nn : 0 ≤ R_s :=
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _))) hFs
  let Φ : ℝ → ℝ := fun t => Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t) - R_s * t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hexp_d :
        HasDerivAt (fun τ => Real.exp (-(2 * Λ) * τ)) (Real.exp (-(2 * Λ) * t) * (-(2 * Λ))) t :=
      ((hasDerivAt_id t).const_mul (-(2 * Λ))).exp |> fun h => by simpa using h
    have hsob_d := galerkinObukhov_shellSobolevEnergy_hasDerivAt S ν α s K X f t (hODE t ht)
    have hlin_d : HasDerivAt (fun τ => R_s * τ) R_s t := by
      simpa using (hasDerivAt_id t).const_mul R_s
    refine ⟨_, (hexp_d.mul hsob_d).sub hlin_d, ?_⟩
    -- 1. Stretching vs first half of dissipation
    have hstretch_le :
        -(ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) := by
      -- Re-index dissipation sum: k = 0 gives ≤ 0, k = m + 1 pairs with m ∈ range K
      have hdiss_split :
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) =
          (S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K,
              (S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2) :=
        (Finset.sum_range_succ' (fun k => (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) K).trans
          (add_comm _ _)
      have hd0_nn : 0 ≤ (ν / 2) * ((S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (by positivity))
      have hsob_split :
          2 * Λ * shellSobolevEnergy S s K (X t) =
          Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K, Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        unfold shellSobolevEnergy
        have h1 :
            2 * Λ * (((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2) =
            Λ * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2 := by ring
        rw [h1, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
      have h0_le : 0 ≤ Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) :=
        mul_nonneg hΛ_nn (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (sq_nonneg _))
      have hpair : ∀ m ∈ Finset.range K,
          -(ν / 2) * ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) +
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
          Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        intro m hm
        have hmK : m ≤ K := le_of_lt (Finset.mem_range.mp hm)
        have hXm : |X t m| ≤ |A| := by
          rw [abs_of_nonneg hA_nn]
          exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hmK (X t))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hapriori t ht) two_pos.le))
        have hdiff_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) := by
          have := Real.rpow_le_rpow (S.pos m).le (S.le_succ m) (by linarith : 0 ≤ 2 * s)
          linarith
        have hdiff_le : (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) ≤ (S.N (m + 1)) ^ (2 * s) := by
          linarith [Real.rpow_pos_of_pos (S.pos m) (2 * s)]
        have hprev_eq : (S.N m) ^ α = (S.N (m + 1)) ^ (α / b) := by
          simpa using doubleExpScale_prev_rpow_eq hN₀ hb_one α (Nat.succ_le_succ (Nat.zero_le m))
        have hstr_upper :
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
            (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 *
              ((S.N (m + 1)) ^ (α / b) * |X t m|) := by
          have h1 : X t m ≤ |X t m| := le_abs_self _
          have h2 : 0 ≤ (S.N m) ^ α := (Real.rpow_pos_of_pos (S.pos m) α).le
          have h3 : 0 ≤ (X t (m + 1)) ^ 2 := sq_nonneg _
          have hm1 :
              ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * X t m ≤
              ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * |X t m| :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hdiff_nn h2)
          have hm2 :
              ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * |X t m| ≤
              (S.N (m + 1)) ^ (2 * s) * (S.N m) ^ α * |X t m| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_le h2) (abs_nonneg _)
          calc ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
                (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2
              ≤ (S.N (m + 1)) ^ (2 * s) * (S.N m) ^ α * |X t m| * (X t (m + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_trans hm1 hm2) h3
            _ = (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 *
                  ((S.N (m + 1)) ^ (α / b) * |X t m|) := by
                rw [hprev_eq]; ring
        have hceil := superLacunaryGrowthCeiling_bound (half_pos hν) hα hb (S.pos (m + 1))
          (show |(|X t m|)| ≤ |A| by rwa [abs_abs])
        have hw_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 :=
          mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) (2 * s)).le (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hceil hw_nn
        dsimp [Λ]
        linarith
      have hsum_pair := Finset.sum_le_sum hpair
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pair
      rw [hdiss_split, hsob_split]
      linarith
    -- 2. Forcing vs second half of dissipation
    have hforce_le :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) -
          (ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) ≤
        R_s := by
      refine le_trans (weighted_forcing_dissipation_absorption S hν s K (X t) (f t)) ?_
      exact mul_le_mul_of_nonneg_left (hf_sob t ht)
        (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
    have hsob_rate :
        -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) + R_s := by
      linarith
    have hexp_le_one : Real.exp (-(2 * Λ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [ht.1]
    have hexp_pos : 0 < Real.exp (-(2 * Λ) * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hsob_rate hexp_pos.le
    have hRs_exp : Real.exp (-(2 * Λ) * t) * R_s ≤ R_s := by nlinarith
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  have hΦ_le : Φ T ≤ Φ 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hΦ0 : Φ 0 = shellSobolevEnergy S s K (X 0) := by dsimp [Φ]; simp
  rw [hΦ0] at hΦ_le
  have hmain :
      shellSobolevEnergy S s K (X T) ≤
        Real.exp (2 * Λ * T) *
          (shellSobolevEnergy S s K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_s) := by
    have h1 : Real.exp (-(2 * Λ) * T) * shellSobolevEnergy S s K (X T) ≤
        shellSobolevEnergy S s K (X 0) + R_s * T := by
      dsimp [Φ] at hΦ_le; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * Λ * T)).le
    have hexp_cancel :
        Real.exp (2 * Λ * T) * (Real.exp (-(2 * Λ) * T) * shellSobolevEnergy S s K (X T)) =
          shellSobolevEnergy S s K (X T) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * Λ * T + -(2 * Λ) * T = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    have hrew : R_s * T = (T / (ν * (S.N 0) ^ 2)) * F_s := by dsimp [R_s]; ring
    rwa [hrew] at hmul
  refine ⟨hmain, fun k hk => ?_⟩
  exact le_trans (shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy S s hk (X T))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmain two_pos.le))

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
