module

public import TruthMines.DegenerateHarrisonObstruction.Defs

/-!
# Structural Obstructions to the Harrison–Area-Charge–Mars–Simon Uniqueness Programme at Degenerate Vacuum Horizons

Main entry point for `TruthMines.DegenerateHarrisonObstruction`, analyzing why the smooth (`C^∞`,
non-analytic, orthogonal-nontrapping-free) 4D stationary vacuum black hole uniqueness proofs of
Y. Huang, J. Li, J. Li, and X.-P. Zhu (`arXiv:2611.16853v1`, Nov 2026) and A. F. Radu
(`arXiv:2610.09729v1`, Oct 2026) — which combine the Mars–Harrison Einstein–Maxwell family
`(g_λ, F_λ)` (`λ ∈ [0, 1]`), maximal-hypersurface continuation, Schoen–Yau minimal-surface /
area-charge inequalities, and outward horizon-to-exterior Ionescu–Klainerman (*Invent. Math.* **175**
(2009), 35–102, `arXiv:0711.0040v2`) propagation from a bifurcation 2-sphere `𝒮₀` (`κ > 0`) —
break down when `𝒮₀` is replaced by a smooth rotating degenerate (`κ = 0`) horizon `H⁺`.

## Single Headline Result (`degenerate_harrison_uniqueness_obstruction`)

For every extremal Kerr scale `a₀ > 0`, transverse jet order `k : ℕ`, and multipole truncation
`N ≥ k + 3`:

1. **Two-sided two-chart `S²` horizon-penetrating Harrison Einstein–Maxwell family & `λ = 0`
   `AdS₂ × S²` collapse**:
   Across the uniform two-sided horizon collar `Ω_{a₀} = {z ∈ ℝ⁴ | |z 1| < a₀ / 2}` on both North
   (`isNorth = true`) and South (`isNorth = false`) stereographic charts covering `S²` (including
   both poles `(v, r, 0, 0)`), `(harrisonExtremalKerrPolarMetric4 isNorth a₀ λ,
   harrisonExtremalKerrPolarMaxwell4 isNorth a₀ λ)` (`λ ∈ [0, 1]`) satisfies the full `C^∞` 4D
   Lorentzian Einstein–Maxwell system (`SatisfiesEinsteinMaxwell4`), agrees away from the poles with
   the Mars–Harrison spacetime transform `marsHarrisonMetric4` of `extremalKerrMetric4 a₀`, glues
   across `{X² + Y² ≠ 0}` via `stereoTransition4`, reduces at `λ = 1` to intrinsic pure-vacuum
   extremal Kerr (`LorentzianMetric.IsVacuum`), preserves `{z 1 = 0}` as a smooth degenerate
   (`κ_λ = 0`) Killing horizon of area `4π a₀² (1 + λ²)`, conserved electric charge
   `a₀ √(1 - λ²)`, and zero magnetic charge, and collapses at `λ = 0` to global `AdS₂ × S²`
   (`bertottiRobinsonCylMetric4 a₀`) of constant `r`-independent sphere area `4π a₀²` (whereas
   `sectionMeanCurvature4` vanishes identically at `λ = 0`).
2. **Obstruction I — Universal horizon-crossing mean-convexity reversal & loss of spacelikeness
   under `λ`-continuation**:
   - Non-vacuously (`exists_horizonCrossing_slice_and_normal`), for *every* `λ ∈ (0, 1]`, chart
     `isNorth : Bool`, horizon section point `z` (`z 0 = 0, z 1 = 0`), open neighborhood `U` of `z`,
     `C²` spacelike hypersurface `Σ = {w ∈ U | w 0 = φ w}` containing `S₀ ∩ U`
     (`IsHorizonCrossingSpacelikeSlice4`), and `C¹` normal field `ν` evaluating at `z` to the
     exterior-outward unit normal (`IsOutwardSliceUnitNormal4`), the 4D Levi-Civita outward mean
     curvature satisfies `sectionMeanCurvature4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ λ) ν z < 0`
     (and likewise at `λ = 1` for every distorted pure-vacuum member
     `distortedExtremalKerrPolarMetric4 isNorth a₀ N q`), reversing the Meeks–Simon–Yau obstacle
     barrier sign `H ≥ 0` and the outward lapse-maximum barrier (Radu eq. `(5.8)`).
   - Moreover, every linear horizon-crossing slice `φ_c(w) = c * w 1` with
     `1 / (4 * a₀ ^ 2) < c < 11 / (25 * a₀ ^ 2)` is strictly spacelike across `S₀` in `g₁` across all
     of `S²`, yet loses spacelikeness at `S₀` in `g_{1/2}` along the equator `X² + Y² = 1`.
3. **Obstruction II — Corotating cylindrical-end speed-of-light belt & loss of maximal-graph
   concavity**:
   For every `λ ∈ (3/4, 1]` and every `(r, y)` in the nonempty exterior equatorial belt
   `{0 < r < a₀ / 4, y = 0}`, the corotating horizon Killing generator `K = ∂_v` is strictly
   spacelike (`0 < killingNorm4 horizonGeneratorVec4 (harrisonExtremalKerrMetric4 a₀ λ) x`), so any
   corotating Riemannian collar decomposition `(h₃, a_λ > 0, β_λ)` with
   `a_λ² - ⟨β_λ, β_λ⟩_{h₃} = -g_λ(K, K) < 0` makes `corotatingGraphDensity h₃ a_λ β_λ` strictly
   convex (`0 < D²L(0)[β_λ, β_λ]`) along `β_λ`, reversing Radu's concavity/ellipticity inequality
   `(5.18)` while `κ = 0` annihilates the `± 2 κ² ρ` barrier `(5.19)`.
4. **Obstruction III — Infinite-dimensional intrinsic pure-vacuum failure of outward
   Ionescu–Klainerman / Mars–Simon propagation at `κ = 0` & refutation of all-order transverse-jet
   uniqueness**:
   For every multipole profile `q : ℕ → ℝ` vanishing on `[2, k + 2]` and nonzero at some
   `n ∈ [k + 3, N]` (non-vacuous via `witnessMultipoleProfile k`), on a uniform two-sided polar
   collar `Ω_* = {|z 1| < r_*}`:
   - Both polar metrics `distortedExtremalKerrPolarMetric4 isNorth a₀ N q` realize genuine
     `TruthMines.Core` smooth pure-vacuum Lorentzian metrics (`LorentzianMetric.IsVacuum`) with
     degenerate (`κ = 0`) Killing horizon `{z 1 = 0}`, certified Ernst potential
     `IsErnstPotentialOf4` (`dσ = 2 i_T ℱ`, `Re σ = -g(T, T)`), and exact `q = 0` extremal Kerr
     agreement `-4 a₀² ℱ² = (1 - σ)⁴` everywhere when `q ≡ 0`.
   - Across `{z 1 = 0}`, *all* transverse derivatives `iteratedFDeriv ℝ m` (`∀ m : ℕ`) of
     `lieDerivMetric4 axialPolarVec4 g` vanish identically, while all `C^k` 4D spacetime jets match
     extremal Kerr yet higher transverse radial derivatives differ strictly (refuting the informal
     all-order extremal-Kerr transverse-derivative uniqueness remark in Y. Huang, J. Li, and
     X.-P. Zhu, `arXiv:2611.03766v1`, §3, p. 6).
   - Across `{z 1 = 0}` in both polar charts (including both poles), Ionescu–Klainerman `(1.6)` /
     HLLZ `(5.1)` `-4 a₀² selfDualKillingSq4 ... z = (1 - ernstSigmaPolar4 ... z)⁴` holds
     identically while `2 Re((1 - ernstSigmaPolar4 ... z)⁻¹) - 1 = 0` (violating IK `(1.7)` `> 0`);
     yet on *every* arbitrarily thin exterior collar `0 < ε ≤ r_*`, there exist `b : Bool` and
     `z_ext` (`0 < z_ext 1 < ε`) where `-4 a₀² selfDualKillingSq4 ... z_ext ≠
     (1 - ernstSigmaPolar4 ... z_ext)⁴`, and no neighborhood of any horizon point admits an
     unmarked local `C²` isometry into extremal Kerr.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Manifold Topology
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.DegenerateHarrisonObstruction

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Explicit multipole profile `q_m = δ_{m, k+3}` certifying non-vacuity of the order-`k` pure-vacuum
multipole obstruction family for every `k : ℕ` and `N ≥ k + 3`. -/
def witnessMultipoleProfile (k : ℕ) (m : ℕ) : ℝ :=
  if m = k + 3 then 1 else 0

/-- Verified non-vacuity witness for the order-`k` multipole hypotheses on `[2, k + 2]` and
`[k + 3, N]`. -/
theorem witnessMultipoleProfile_spec (k : ℕ) {N : ℕ} (hN : k + 3 ≤ N) :
    (∀ m ∈ Finset.Icc 2 (k + 2), witnessMultipoleProfile k m = 0) ∧
    (∃ n ∈ Finset.Icc (k + 3) N, witnessMultipoleProfile k n ≠ 0) := by
  refine ⟨fun m hm => ?_, ⟨k + 3, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_⟩⟩
  · have hlt : m ≤ k + 2 := (Finset.mem_Icc.mp hm).2
    simp [witnessMultipoleProfile, show m ≠ k + 3 by omega]
  · simp [witnessMultipoleProfile]

/-- Single headline theorem establishing:
(1) the smooth two-sided two-chart `S²` horizon-penetrating Harrison Einstein–Maxwell family
    `(g_λ, F_λ)` (`λ ∈ [0, 1]`) across the extremal Kerr degenerate (`κ = 0`) horizon and its global
    `λ = 0` `AdS₂ × S²` (`Bertotti–Robinson`) collapse;
(2) universal horizon-crossing outward mean-curvature negativity (`H_{\nu_{\mathrm{out}}} < 0` for
    all `λ ∈ (0, 1]`, vs. `H = 0` at `λ = 0`) and loss of spacelikeness under `λ`-continuation;
(3) exterior equatorial speed-of-light-belt spacelikeness `g_λ(K, K) > 0` of the corotating horizon
    generator `K` (`λ ∈ (3/4, 1]`) and loss of concavity of the corotating maximal-graph density;
(4) infinite-dimensional intrinsic pure-vacuum (`LorentzianMetric.IsVacuum`) failure of outward
    horizon-to-exterior Ionescu–Klainerman / Mars–Simon recovery at `κ = 0` across every exterior
    collar `{0 < r < ε}`, together with all-order axial Killing jet vanishing without transverse
    metric uniqueness. -/
theorem degenerate_harrison_uniqueness_obstruction
    {a₀ : ℝ} (ha₀ : 0 < a₀) (k : ℕ) {N : ℕ} (hN : k + 3 ≤ N) :
    let Ω_harr : Set Vec4 := {z : Vec4 | |z 1| < a₀ / 2}
    -- Part 1: Two-sided two-chart S² horizon-penetrating Harrison Einstein-Maxwell family (λ ∈ [0,1])
    ((∀ lam ∈ Icc (0 : ℝ) 1,
        (∀ isNorth : Bool,
          SatisfiesEinsteinMaxwell4 (poleSign isNorth)
            (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam)
            (harrisonExtremalKerrPolarMaxwell4 isNorth a₀ lam) Ω_harr ∧
          IsDegenerateKillingHorizon4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam)
            horizonGeneratorVec4 Ω_harr {z : Vec4 | z 1 = 0} ∧
          IsKillingField4 axialPolarVec4
            (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam) Ω_harr ∧
          IsKillingField4 (stationaryPolarVec4 a₀)
            (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam) Ω_harr) ∧
        (∀ isNorth : Bool, ∀ z ∈ Ω_harr, z 2 ≠ 0 →
          pullbackSym2_4 (stereoToCylX4 isNorth) (harrisonExtremalKerrMetric4 a₀ lam) z =
            harrisonExtremalKerrPolarMetric4 isNorth a₀ lam z ∧
          pullbackTwoForm4 (stereoToCylX4 isNorth) (harrisonExtremalKerrMaxwell4 a₀ lam) z =
            harrisonExtremalKerrPolarMaxwell4 isNorth a₀ lam z) ∧
        (∀ z ∈ Ω_harr, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
          pullbackSym2_4 stereoTransition4 (harrisonExtremalKerrPolarMetric4 false a₀ lam) z =
            harrisonExtremalKerrPolarMetric4 true a₀ lam z ∧
          pullbackTwoForm4 stereoTransition4 (harrisonExtremalKerrPolarMaxwell4 false a₀ lam) z =
            harrisonExtremalKerrPolarMaxwell4 true a₀ lam z) ∧
        (∀ x : Vec4, |x 1| < a₀ / 2 → |x 2| < 1 →
          harrisonExtremalKerrMetric4 a₀ lam x =
            marsHarrisonMetric4 (extremalKerrMetric4 a₀) (stationaryCylVec4 a₀)
              (harrisonDenomCyl4 a₀ lam) (harrisonOneFormCyl4 a₀ lam) x) ∧
        axisymSphereArea4 (harrisonExtremalKerrPolarData4 a₀ lam) 0 =
          4 * Real.pi * a₀ ^ 2 * (1 + lam ^ 2) ∧
        (∀ r : ℝ, |r| < a₀ / 2 →
          electricChargeSphere4 a₀ lam r = a₀ * Real.sqrt (1 - lam ^ 2) ∧
          magneticChargeSphere4 a₀ lam r = 0)) ∧
      ((∀ isNorth : Bool,
          harrisonExtremalKerrPolarMetric4 isNorth a₀ 1 = extremalKerrPolarMetric4 isNorth a₀ ∧
          harrisonExtremalKerrPolarMaxwell4 isNorth a₀ 1 = fun _ => 0) ∧
        (∀ x : Vec4, |x 2| < 1 →
          harrisonExtremalKerrMetric4 a₀ 0 x = bertottiRobinsonCylMetric4 a₀ x) ∧
        (∀ r : ℝ, axisymSphereArea4 (harrisonExtremalKerrPolarData4 a₀ 0) r =
          4 * Real.pi * a₀ ^ 2))) ∧
    -- Part 2: Universal horizon-crossing mean-convexity failure (λ ∈ (0,1]) & null-tilt failure
    (((∃ U : Set Vec4, IsOpen U ∧ {z : Vec4 | z 0 = 0 ∧ z 1 = 0} ⊆ U ∧ U ⊆ Ω_harr ∧
        ∀ isNorth : Bool, ∃ φ : Vec4 → ℝ, ∃ ν : VecField4,
          IsHorizonCrossingSpacelikeSlice4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 1) U φ ∧
          ContDiffOn ℝ 1 ν U ∧
          ∀ z ∈ U, z 0 = 0 → z 1 = 0 →
            IsOutwardSliceUnitNormal4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 1) φ z (ν z)) ∧
      (∀ lam ∈ Ioc (0 : ℝ) 1, ∀ isNorth : Bool, ∀ z : Vec4, z 0 = 0 → z 1 = 0 →
        ∀ U : Set Vec4, z ∈ U → U ⊆ Ω_harr →
        ∀ φ : Vec4 → ℝ,
          IsHorizonCrossingSpacelikeSlice4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam) U φ →
        ∀ ν : VecField4, ContDiffOn ℝ 1 ν U →
          (∀ w ∈ U, w 0 = 0 → w 1 = 0 →
            bilinForm4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam w) (ν w) (basisVec4 2) = 0 ∧
            bilinForm4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam w) (ν w) (basisVec4 3) = 0) →
          IsOutwardSliceUnitNormal4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam) φ z (ν z) →
          sectionMeanCurvature4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ lam) ν z < 0) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, z 0 = 0 → z 1 = 0 →
        ∀ ν : VecField4, ContDiffOn ℝ 1 ν Ω_harr →
          (∀ w ∈ Ω_harr, w 0 = 0 → w 1 = 0 →
            bilinForm4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 0 w) (ν w) (basisVec4 2) = 0 ∧
            bilinForm4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 0 w) (ν w) (basisVec4 3) = 0) →
          sectionMeanCurvature4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 0) ν z = 0)) ∧
      (∀ c : ℝ, 1 / (4 * a₀ ^ 2) < c → c < 11 / (25 * a₀ ^ 2) →
        (∃ r_c : ℝ, 0 < r_c ∧ r_c ≤ a₀ / 2 ∧
          ∀ isNorth : Bool,
            IsHorizonCrossingSpacelikeSlice4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ 1)
              {z : Vec4 | |z 1| < r_c ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} (fun w => c * w 1)) ∧
        (∀ isNorth : Bool,
          ¬ IsHorizonCrossingSpacelikeSlice4 (harrisonExtremalKerrPolarMetric4 isNorth a₀ (1 / 2))
              Ω_harr (fun w => c * w 1)))) ∧
    -- Part 3: Corotating NHEK speed-of-light belt & loss of maximal-graph concavity
    ((∀ lam ∈ Ioc (3 / 4 : ℝ) 1, ∀ r : ℝ, 0 < r → r < a₀ / 4 →
        0 < killingNorm4 horizonGeneratorVec4 (harrisonExtremalKerrMetric4 a₀ lam)
          (mkVec4 0 r 0 0)) ∧
      (∀ (h3 : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (β : Fin 3 → ℝ),
        0 < a →
        0 < a ^ 2 - (∑ i : Fin 3, ∑ j : Fin 3, h3 i j * β i * β j) →
        (∀ u : Fin 3 → ℝ, (∃ i, u i ≠ 0) → 0 < ∑ i : Fin 3, ∑ j : Fin 3, h3 i j * u i * u j) →
        ∀ u : Fin 3 → ℝ, (∃ i, u i ≠ 0) →
          deriv (fun t => deriv (fun s => corotatingGraphDensity h3 a β (fun i => s * u i)) t) 0 < 0) ∧
      (∀ (h3 : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (β : Fin 3 → ℝ),
        0 < a →
        a ^ 2 - (∑ i : Fin 3, ∑ j : Fin 3, h3 i j * β i * β j) < 0 →
        0 < deriv (fun t => deriv (fun s => corotatingGraphDensity h3 a β (fun i => s * β i)) t) 0)) ∧
    -- Part 4: Infinite-dimensional pure-vacuum failure of outward IK / Mars-Simon recovery at κ = 0
    ((∀ isNorth : Bool, ∀ z ∈ Ω_harr,
        -4 * (a₀ : ℂ) ^ 2 *
          selfDualKillingSq4 (poleSign isNorth) (extremalKerrPolarMetric4 isNorth a₀)
            (stationaryPolarVec4 a₀) z =
          (1 - ernstSigmaPolar4 isNorth a₀ N (fun _ => 0) z) ^ 4) ∧
      (∀ q : ℕ → ℝ,
        (∀ m ∈ Finset.Icc 2 (k + 2), q m = 0) →
        (∃ n ∈ Finset.Icc (k + 3) N, q n ≠ 0) →
        ∃ r_star : ℝ, 0 < r_star ∧
          ∃ U_open : TopologicalSpace.Opens Vec4,
            (U_open : Set Vec4) = {z : Vec4 | |z 1| < r_star} ∧
            (∀ isNorth : Bool,
              (∃ g_int : LorentzianMetric I₄ U_open,
                (∀ x : U_open, ∀ z ∈ U_open,
                  metricInChart4 g_int.toPseudoRiemannianMetric (chartAt Vec4 x) z =
                    distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
                g_int.IsVacuum) ∧
              IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
                horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0} ∧
              IsErnstPotentialOf4 (poleSign isNorth)
                (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
                (stationaryPolarVec4 a₀) (ernstSigmaPolar4 isNorth a₀ N q)
                {z : Vec4 | |z 1| < r_star}) ∧
            (∀ (isNorth : Bool) (m : ℕ) (z : Vec4), z 1 = 0 → ∀ μ ν : Fin 4,
              iteratedFDeriv ℝ m
                (fun w => lieDerivMetric4 axialPolarVec4
                  (distortedExtremalKerrPolarMetric4 isNorth a₀ N q) w μ ν) z = 0) ∧
            (∃ (isNorth : Bool) (n_diff : ℕ), k + 3 ≤ n_diff ∧ n_diff ≤ N ∧
              iteratedFDeriv ℝ n_diff
                (fun w => distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 1)
                (mkVec4 0 0 0 0) ≠
              iteratedFDeriv ℝ n_diff
                (fun w => extremalKerrPolarMetric4 isNorth a₀ w 1 1)
                (mkVec4 0 0 0 0)) ∧
            (∀ (isNorth : Bool) (z : Vec4), z 1 = 0 →
              -4 * (a₀ : ℂ) ^ 2 *
                selfDualKillingSq4 (poleSign isNorth)
                  (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
                  (stationaryPolarVec4 a₀) z =
                (1 - ernstSigmaPolar4 isNorth a₀ N q z) ^ 4 ∧
              2 * ((1 - ernstSigmaPolar4 isNorth a₀ N q z)⁻¹).re - 1 = 0) ∧
            (∀ ε : ℝ, 0 < ε → ε ≤ r_star →
              ∃ (isNorth : Bool) (z_ext : Vec4),
                0 < z_ext 1 ∧ z_ext 1 < ε ∧
                -4 * (a₀ : ℂ) ^ 2 *
                  selfDualKillingSq4 (poleSign isNorth)
                    (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
                    (stationaryPolarVec4 a₀) z_ext ≠
                  (1 - ernstSigmaPolar4 isNorth a₀ N q z_ext) ^ 4) ∧
            (∀ (b₁ b₂ : Bool) {z₀ : Vec4}, z₀ 1 = 0 →
              ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
                U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q →
                U₂ ⊆ extremalKerrPolarDomain4 b₂ a₀ →
              ∀ ψ : Vec4 → Vec4,
                ¬ IsLocalIsometry4 (2 : ℕ∞)
                    (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
                    (extremalKerrPolarMetric4 b₂ a₀) U₁ U₂ ψ))) := by
  sorry

end TruthMines.DegenerateHarrisonObstruction
