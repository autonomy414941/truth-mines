import TruthMines.Frontier
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.InfiniteShellDynamicalObukhovBlowup
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.CriticalAndUnforcedInfiniteShellRegularity

/-!
# Named Questions and Frontier for Infinite-Shell (`K = ∞`) Viscous Obukhov Dynamics

This module registers for `#frontier` two new settled pure-kernel theorems and two strictly open
reduced frontier questions on the infinite-shell (`K = ∞`) viscous Obukhov cascade on
double-exponential frequency scales `N_k = N₀^(b^k)` (cf. Stan Palasek, *Finite-time blow-up in an
elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026):

1. **Settled — Full `K = ∞` Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞` Regularity Across All
   `0 < α ≤ 2 b` (`b ≥ α / 2`), Including the Critical Boundary `b = α / 2` (`α = 2 b > 2`)**
   (`Critical2bAndSupercriticalInfiniteShellGlobalRegularity`): establishes unique global `[0, ∞)`
   `𝒞^∞` solutions for arbitrary-sign, arbitrarily large `𝒞^∞` initial data and any continuous
   locally uniformly smooth forcing `f`, closing the scale-critical phase boundary `b = α / 2` and
   settling Palasek Figure 1 Footnote 2's smooth-forcing conjecture throughout `b ≥ α / 2`
   (complementing the formalized `1 < b < α / 2` forced `K = ∞` blow-up counterpart
   `doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha` in
   `InfiniteShellDynamicalObukhovBlowup.lean`, which is not tagged separately as `@[open_question]`
   since `1 < b < α / 2` forced blow-up is Palasek's Theorem 1.3).
2. **Settled — Instantaneous Gaussian-in-Frequency Smoothing, Uniform Pre-Blowup Window Obstruction,
   and Unforced Nonnegative Blow-Up Reduction Across All `α < 2 b + 1` (`b > (α - 1) / 2`)**
   (`UnforcedWindowGevreySmoothingAndBlowupObstructionBelow2bAdd1`): proves instantaneous
   Gaussian-in-frequency `𝒞^∞` smoothing from rough `ℓ²` nonnegative data on any window `[t₁, T_*]`
   with `f_k(t) ≤ 0`, proves that `inf_k δ_k = 0` is unavoidable for nonnegative blow-up trajectories
   across `max(1, (α - 1) / 2) < b < α / 2`, and refutes unforced (`f ≡ 0`) nonnegative finite-time
   `𝒞^s` blow-up throughout `α < 2 b + 1` (covering all `b > 1` for `α ≤ 3` and `b > (α - 1) / 2`
   for `α > 3`).
3. **Open Frontier Questions**:
   - `HyperSupercritical2bAdd1UnforcedNonnegViscousObukhovBlowupQuestion`: unforced (`f ≡ 0`)
     nonnegative `K = ∞` blow-up in the strictly smaller remaining regime `α ≥ 2 b + 1`
     (`α > 3` and `1 < b ≤ (α - 1) / 2`);
   - `SignedUnforcedSub2bViscousObukhovRegularityQuestion`: global `[0, ∞)` `𝒞^∞` regularity for
     arbitrary-sign unforced (`f ≡ 0`) `K = ∞` trajectories below the phase boundary
     `2 b < α < 2 b + 1`.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

/-! ## Settled advances on the `K = ∞` viscous Obukhov phase diagram -/

/-- **Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞` Regularity of the Forced Infinite-Shell
(`K = ∞`) Viscous Obukhov System Across All `0 < α ≤ 2 b` (`b ≥ α / 2`, Including `b = α / 2`)**:
for every `N₀ > 1`, `b > 1`, `ν > 0`, `0 < α ≤ 2 b`, arbitrary-sign finite-energy `𝒞^∞` initial data
`X₀`, and continuous locally uniformly smooth forcing `f` (`f ∈ C⁰_t ∩ L^∞_{loc}([0, ∞); 𝒞^∞)`),
there exists a global `C¹` infinite-shell trajectory `X : ℝ → ℕ → ℝ` solving the exact `K = ∞`
viscous Obukhov ODE on `[0, ∞)` with `X(t) ∈ 𝒞^∞`, locally uniformly bounded kinetic energy
(monotone `≤ E₀` when `f ≡ 0`), and uniqueness in `L^∞_{loc}([0, ∞); 𝒞^{α + 1})`. Together with
`doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha` (`1 < b < α / 2`), this completes the
sharp forced viscous `K = ∞` phase transition at `b = α / 2` and settles Palasek (`arXiv:2605.13827v1`,
Fig. 1 Footnote 2) across all `b ≥ α / 2`. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "Stan Palasek" "critical threshold b = alpha/2" "infinite-shell global regularity"]
def Critical2bAndSupercriticalInfiniteShellGlobalRegularity : Prop :=
  ∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α ≤ 2 * b → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
        (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
        ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
          ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k)

theorem critical2bAndSupercriticalInfiniteShellGlobalRegularity_proved :
    Critical2bAndSupercriticalInfiniteShellGlobalRegularity :=
  fun hN₀ hb hν hα hαb hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_loc =>
    doubleExp_infinite_shell_global_unique_smooth_solution_of_alpha_le_2b
      hN₀ hb hν hα hαb hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_loc

/-- **Instantaneous Unforced-Window Gaussian Smoothing, Uniform Pre-Blowup Window Obstruction, and
Non-Weakening Reduction of Unforced Nonnegative Viscous Blow-Up (`α < 2 b + 1`)**:
whenever `0 < α < 2 b + 1` (covering all `b > 1` for `α ≤ 3`, including the full 3D Navier–Stokes
range `α ∈ [1, 5 / 2]`, and `b > (α - 1) / 2` for `α > 3`):
1. Every nonnegative `C¹` `K = ∞` trajectory on `[t₁, T_*]` (`t₁ < T_*`) with finite initial `ℓ²`
   energy at `t₁` and `f_k(t) ≤ 0` undergoes instantaneous Gaussian-in-frequency smoothing
   `X_k(T_*) ≤ √(2 E₀) exp(-(ν (T_* - t₁) / 2) N_k²)` for `k ≥ k_*`, hence `X(T_*) ∈ 𝒞^∞`;
2. No nonnegative finite-energy `C¹` `K = ∞` blow-up solution can have `f_k(t) ≤ 0` across all
   shells on any uniform pre-blowup window `[T_* - δ, T_*]` (`δ > 0`), certifying `inf_k δ_k = 0`
   in Palasek's Theorem 1.3 across `max(1, (α - 1) / 2) < b < α / 2`;
3. No unforced (`f ≡ 0`) nonnegative finite-energy `C¹` `K = ∞` solution can blow up out of `𝒞^s`
   in finite time (giving a self-contained pure-kernel proof across double-exponential scales beyond
   the unpublished dyadic `α < 3` announcement cited in Palasek Remark 1.4; cf. `arXiv:2609.20803v1`
   §1.6). -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "unforced Gevrey smoothing" "pre-blowup forcing window obstruction"]
def UnforcedWindowGevreySmoothingAndBlowupObstructionBelow2bAdd1 : Prop :=
  (∀ {N₀ b ν α E₀ t₁ T_star : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α < 2 * b + 1 → 0 ≤ E₀ → t₁ < T_star →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X f : ℝ → ℕ → ℝ),
      (∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) →
      (∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ, 0 ≤ X t k) →
      (∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ, f t k ≤ 0) →
      HasInfiniteShellEnergyBound E₀ (X t₁) →
      (∀ t ∈ Set.Icc t₁ T_star, HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∃ k_star : ℕ, ∀ k ≥ k_star,
        X T_star k ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * (T_star - t₁) / 2) * (S.N k) ^ 2)) ∧
      InShellSmooth S (X T_star)) ∧
  (∀ {N₀ b ν α s E₀ T_star δ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α < 2 * b + 1 → 0 < s → 0 ≤ E₀ → 0 < δ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X f : ℝ → ℕ → ℝ),
      (∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) →
      (∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ, 0 ≤ X t k) →
      HasInfiniteShellEnergyBound E₀ (X (T_star - δ)) →
      ¬ InShellBesov S s (X T_star) →
      ¬ (∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ, f t k ≤ 0)) ∧
  (∀ {N₀ b ν α s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α < 2 * b + 1 → 0 < s →
    let S := doubleExpScale N₀ b hN₀ hb
    ¬ (∃ T₀ > (0 : ℝ), ∃ E₀ ≥ (0 : ℝ), ∃ X : ℝ → ℕ → ℝ,
        (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ X t k) ∧
        (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k)
            (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
        HasInfiniteShellEnergyBound E₀ (X (-T₀)) ∧
        ¬ InShellBesov S s (X 0)))

theorem unforcedWindowGevreySmoothingAndBlowupObstructionBelow2bAdd1_proved :
    UnforcedWindowGevreySmoothingAndBlowupObstructionBelow2bAdd1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro N₀ b ν α E₀ t₁ T_star hN₀ hb hν hα hα2b1 hE₀ ht _S X f hODE hX_nn hf_np hE_init
    rcases doubleExp_infinite_shell_unforced_window_gevrey_smoothing_of_alpha_lt_2b_add_1
      hN₀ hb hν hα hα2b1 hE₀ ht X f hODE hX_nn hf_np hE_init with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · intro N₀ b ν α s E₀ T_star δ hN₀ hb hν hα hα2b1 hs hE₀ hδ _S X f hODE hX_nn hE_init hblow
    exact no_uniform_unforced_window_for_nonneg_viscous_blowup_of_alpha_lt_2b_add_1
      hN₀ hb hν hα hα2b1 hs hE₀ hδ X f hODE hX_nn hE_init hblow
  · intro N₀ b ν α s hN₀ hb hν hα hα2b1 hs _S
    exact not_unforced_nonneg_viscous_doubleExp_blowup_of_alpha_lt_2b_add_1
      hN₀ hb hν hα hα2b1 hs

/-! ## Open frontier questions -/

/-- **Open Frontier Question: Unforced (`f ≡ 0`) Nonnegative Viscous Double-Exponential Obukhov
Blow-Up in the Hyper-Supercritical Remainder `α ≥ 2 b + 1` (`α > 3`, `1 < b ≤ (α - 1) / 2`)**:
since `not_unforced_nonneg_viscous_doubleExp_blowup_of_alpha_lt_2b_add_1` refutes unforced
nonnegative finite-energy `K = ∞` viscous `𝒞^s` blow-up whenever `α < 2 b + 1`, does there exist an
unforced (`f ≡ 0`) nonnegative finite-energy `C¹` `K = ∞` trajectory from `𝒞^∞` initial data that
blows up out of `𝒞^s` in finite time when `α ≥ 2 b + 1` (cf. `arXiv:2605.13827v1`, `arXiv:2609.26790`,
`arXiv:2610.29012`)? -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "2610.29012" "hyper-supercritical unforced blow-up"]
def HyperSupercritical2bAdd1UnforcedNonnegViscousObukhovBlowupQuestion : Prop :=
  ∀ {N₀ b ν α s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b), 2 * b + 1 ≤ α → 0 < ν → 0 < s →
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ T₀ > (0 : ℝ), ∃ E₀ > (0 : ℝ), ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ X t k) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k)
          (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
      (∀ t ∈ Set.Ico (-T₀) 0, InShellSmooth S (X t)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, HasInfiniteShellEnergyBound E₀ (X t)) ∧
      ¬ InShellBesov S s (X 0)

/-- **Open Frontier Question: Arbitrary-Sign Unforced (`f ≡ 0`) Global `[0, ∞)` Regularity Below
the Double-Exponential Threshold (`2 b < α < 2 b + 1`)**:
when the nonnegativity hypothesis `X_k(t) ≥ 0` is dropped (so `-N_k^α X_{k+1}²` can pump energy or
amplitude when `X_k < 0`), does every arbitrary-sign finite-energy `𝒞^∞` initial datum `X₀` of the
unforced (`f ≡ 0`) infinite-shell viscous Obukhov system admit a global-in-time `[0, ∞)` `𝒞^∞`
solution in the sub-`2 b + 1` strip `2 b < α < 2 b + 1`? -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "signed unforced global regularity"]
def SignedUnforcedSub2bViscousObukhovRegularityQuestion : Prop :=
  ∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 2 * b < α → α < 2 * b + 1 → 0 < E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ X₀ : ℕ → ℝ, InShellSmooth S X₀ → HasInfiniteShellEnergyBound E₀ X₀ →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k)
            (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t))

#frontier

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
