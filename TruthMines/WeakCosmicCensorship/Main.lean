module

public import TruthMines.WeakCosmicCensorship.TrapFreeRationalBarrier
public import TruthMines.WeakCosmicCensorship.KerrSchildNullInfinity
public import TruthMines.VacuumTrappedSurfaces.GlobalAsymptoticallyFlat

/-!
# Scale-Critical `s = 3/2` Dynamical Vacuum Trapped-Surface Formation and 4D Weak Cosmic Censorship Coexistence

Main entry point for `TruthMines.WeakCosmicCensorship`, establishing two pure Lean 4 theorem suites
in 4D Lorentzian Einstein vacuum gravity (`Ric^{(4)}(g^{(4)}) = 0`):

1. **`dynamical_vacuum_trapped_surface_formation_critical_s32`** — **Resolution of Jonathan Luk's
   ICM Problem 4.6 at scale-critical regularity `s = 3/2`** (*Singularities in general relativity*,
   corrected ICM survey © 2025, Section 4, Problem 4.6, p. 16; see also Jonathan Luk and Georgios
   Moschidis, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`,
   Section 2, Problems 2.1(2) and 2.2) in the local `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` and
   global asymptotically flat `(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` regime:
   For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
   `C^∞` smooth, asymptotically flat 3D Einstein vacuum initial data `(g₀, k₀)` on `ℝ³` with
   strictly positive ADM mass `0 < m_ADM < ε` and arbitrarily small critical `s = 3/2` norms that
   contain **no** compact embedded `C²` trapped `2`-surface of *any* topology, genus, or geometry
   at `t = 0`, yet whose exact 4D Lorentzian Einstein vacuum evolution `kasnerMetric4 c (r₀ / 3)`
   (`Ric^{(4)} = 0`) over the causal future domain of dependence `𝒟⁺(B(0, (126 / 125) r₀))`
   dynamically forms smooth compact embedded trapped `2`-ellipsoids inside `B(0, δ)` for every
   `δ ∈ (0, (1 / 125) r₀]` prior to finite-proper-time 4D Kretschmann curvature blowup
   `K^{(4)} = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞` along future-incomplete unit timelike geodesics.

2. **`weak_cosmic_censorship_coexistence_and_critical_collapse4`** — **4D Lorentzian Einstein vacuum
   coexistence of Christodoulou future null infinity (`ℐ⁺`) completeness, horizon causal censorship,
   and scale-critical `s = 3/2` dynamical trapped-surface / curvature-singularity collapse at
   matching positive ADM mass `0 < m_ADM < ε`**:
   Combines Theorem 1 at ADM mass `m_ADM ∈ (0, ε)` with the horizon-penetrating 4D Cartesian
   Kerr–Schild Einstein vacuum spacetime `kerrSchildMetric4 m_ADM` of identical positive mass
   parameter `M = m_ADM`, certifying Christodoulou future null infinity completeness
   (`HasCompleteFutureNullInfinityAlongGenerator4`) of the exterior `{‖x‖ > 2 m_ADM}`, sharp slice
   trapping dichotomy, interior finite-affine-time `K^{(4)} = 48 m_ADM² / (r₀ - τ)⁶ → +∞` null
   geodesic incompleteness, and event-horizon causal censorship.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Set
open TruthMines.VacuumTrappedSurfaces
open scoped ContDiff

namespace TruthMines.WeakCosmicCensorship

/-- **Scale-critical `s = 3/2` dynamical vacuum trapped-surface and curvature-singularity formation
from globally non-trapped asymptotically flat 3D Einstein vacuum initial data** (Jonathan Luk,
corrected ICM survey © 2025, Section 4, Problem 4.6, p. 16; Luk–Moschidis `arXiv:2204.09855v3`,
Section 2, Problems 2.1(2) and 2.2 in the local `H^{3/2}(B(0, 1))` and global Bartnik-weighted
asymptotically flat regime):

For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
`C^∞` smooth 3D Einstein vacuum initial data `(g₀, k₀)` on `ℝ³`, positive ADM mass `0 < m_ADM < ε`,
global polynomial decay constant `0 < C_decay`, and core parameters `0 < c < ε`, `0 < r₀ < ε` with
`(126 / 125) r₀ < min 1 ε` such that simultaneously:
1. **Exact 3D vacuum constraints & global absence of trapped surfaces at `t = 0`**:
   `(g₀, k₀)` satisfies `SatisfiesVacuumConstraints3 g₀ k₀ Set.univ` on all of `ℝ³`, and for
   *every* domain `Ω ⊆ ℝ³` and *every* compact embedded `C²` closed `2`-surface
   `S : ClosedSurface3` of arbitrary topology or geometry, `¬ IsTrappedSurface3 g₀ k₀ S Ω`;
2. **Scale-critical `s = 3/2` norm smallness & Schwarzschild exterior asymptotics**:
   - local open-ball norm `‖g₀ - I₃‖_{H^{3/2}(B(0, 1))} + ‖k₀‖_{H^{1/2}(B(0, 1))} < ε`
     (with `B(0, (126 / 125) r₀) ⊂ B(0, 1)`),
   - global `k₀ ∈ H^{1/2}(ℝ³)` with `∑_{i,j} ‖(k₀)_{ij}‖_{H^{1/2}(ℝ³)} < ε`,
   - global `∂_d(g₀ - I₃) ∈ H^{1/2}(ℝ³)` (`g₀ - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`) with
     `∑_{d,i,j} ‖∂_d(g₀ - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`,
   - global Bartnik-weighted `g₀ - I₃ ∈ W^{1,2}_{-τ}(ℝ³)` with `0`-th and `1`-st order weighted
     `L²` norms `< ε`, and
   - `O(‖x‖^{-26/25})` / `O(‖x‖^{-51/25})` convergence to the Schwarzschild monopole of mass
     `0 < m_ADM < ε` on `{‖x‖ ≥ 1}` together with global polynomial decay;
3. **Exact 4D Lorentzian Einstein vacuum evolution & causal domain-of-dependence confinement**:
   `kasnerMetric4 c (r₀ / 3)` satisfies `SatisfiesEinsteinVacuum4` (`Ric^{(4)} = 0`) on
   `kasnerSlab4 (r₀ / 3) = {p | p 0 < r₀ / 3}`, induces `(g₀, k₀)` synchronously at `t = 0` on
   `B(0, (126 / 125) r₀)`, induces `(kasnerSliceMetric3 c (r₀ / 3) t, kasnerSliceSecondFund3 c (r₀ / 3) t)`
   synchronously on every constant-`t` slice (`t < r₀ / 3`), and confines every future-directed
   differentiable causal curve ending in `[0, r₀ / 3) × B(0, (1 / 125) r₀)` strictly inside
   `B(0, (126 / 125) r₀)` at its past endpoint (`𝒟⁺(B(0, (126 / 125) r₀))` containment);
4. **Dynamical compact trapped `2`-ellipsoid emergence prior to singularity**:
   for every `δ ∈ (0, (1 / 125) r₀]`, there exists `t_δ ∈ (0, r₀ / 3)` such that for every
   `t ∈ [t_δ, r₀ / 3)` and every `h₀ : 0 < r₀`, `kasnerTrappedEllipsoid3 r₀ t h₀ ht_lt` is a smooth
   compact embedded trapped `2`-surface inside `{t} × B(0, δ) ⊂ 𝒟⁺(B(0, (126 / 125) r₀))`, while
   `|k_t|_{g_t}² = 1 / (c² (r₀ / 3 - t)²)` and `K^{(4)}(t, x) = 64 / (27 c⁴ (r₀ / 3 - t)⁴)`;
5. **Future timelike geodesic incompleteness & finite-proper-time Kretschmann curvature blowup**:
   for every `x₀ ∈ B(0, (1 / 125) r₀)`, `kasnerComovingObserver4 c x₀` is a future-directed
   unit-proper-time timelike geodesic on `[0, c (r₀ / 3))` staying inside `B(0, (1 / 125) r₀)` with
   `K^{(4)}(γ(s)) = 64 / (27 (c (r₀ / 3) - s)⁴) → +∞` in finite proper time `c (r₀ / 3) < ε² / 3`. -/
theorem dynamical_vacuum_trapped_surface_formation_critical_s32
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g₀ k₀ : Sym2Field3) (m_ADM C_decay c r₀ : ℝ) (hr₀ : 0 < r₀),
      0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      0 < c ∧ c < ε ∧ r₀ < ε ∧ (126 / 125 : ℝ) * r₀ < min 1 ε ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g₀ x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k₀ x i j)) ∧
      SatisfiesVacuumConstraints3 g₀ k₀ Set.univ ∧
      (∀ (Ω : Set Vec3) (S : ClosedSurface3), ¬ IsTrappedSurface3 g₀ k₀ S Ω) ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k₀ x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k₀ x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g₀ - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g₀ - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g₀ - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g₀ - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ d i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g₀ - euclidMetric3) y i j) x) ^ 2)) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g₀ - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g₀ - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k₀ x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g₀ - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k₀ < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g₀ - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (d i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |pderiv3 d (fun z : Vec3 =>
            (g₀ - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
            ε * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g₀ - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g₀ - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g₀ - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k₀ x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k₀ y i j) x| ≤ C_decay)) ∧
      SatisfiesEinsteinVacuum4 (kasnerMetric4 c (r₀ / 3)) (kasnerSlab4 (r₀ / 3)) ∧
      InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c g₀ k₀
        (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {t : ℝ}, t < r₀ / 3 →
        InducesSynchronousData3
          (fun p => kasnerMetric4 c (r₀ / 3) (mkSpacetimePt4 (t + p 0) (spatialPart4 p))) c
          (kasnerSliceMetric3 c (r₀ / 3) t) (kasnerSliceSecondFund3 c (r₀ / 3) t) Set.univ) ∧
      (∀ {a b : ℝ} {γ : ℝ → SpacetimePt4},
        a ≤ b →
        (∀ μ : Fin 4, ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun τ => γ τ μ) s) →
        0 ≤ γ a 0 → γ b 0 < r₀ / 3 →
        (∀ s ∈ Icc a b, 0 ≤ deriv (fun τ => γ τ 0) s) →
        (∀ s ∈ Icc a b,
          ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c (r₀ / 3) (γ s) α β *
              deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0) →
        spatialPart4 (γ b) ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀) →
        spatialPart4 (γ a) ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ (1 / 125 : ℝ) * r₀ →
        ∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
          ∀ (t : ℝ), t_δ ≤ t → ∀ (ht_lt : t < r₀ / 3),
            IsTrappedSurface3
              (kasnerSliceMetric3 c (r₀ / 3) t)
              (kasnerSliceSecondFund3 c (r₀ / 3) t)
              (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
              (Metric.ball (0 : Vec3) δ) ∧
            ∀ x ∈ Metric.ball (0 : Vec3) δ,
              covNormSq3 (kasnerSliceMetric3 c (r₀ / 3) t)
                (kasnerSliceSecondFund3 c (r₀ / 3) t) x =
                1 / (c ^ 2 * (r₀ / 3 - t) ^ 2) ∧
              kretschmann4 (kasnerMetric4 c (r₀ / 3)) (mkSpacetimePt4 t x) =
                64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) ∧
      (∀ x₀ ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀),
        IsFutureTimelikeUnitGeodesicOn4 (kasnerMetric4 c (r₀ / 3)) (kasnerSlab4 (r₀ / 3))
          (kasnerComovingObserver4 c x₀) (c * (r₀ / 3)) ∧
        ∀ s ∈ Ico (0 : ℝ) (c * (r₀ / 3)),
          spatialPart4 (kasnerComovingObserver4 c x₀ s) ∈
            Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀) ∧
          kretschmann4 (kasnerMetric4 c (r₀ / 3)) (kasnerComovingObserver4 c x₀ s) =
            64 / (27 * (c * (r₀ / 3) - s) ^ 4)) := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  have hε₀_le_1 : ε₀ ≤ 1 := min_le_right ε 1
  obtain ⟨n, m_ADM, C_decay, hn, hlam_lt, hm_pos, hm_lt0, hC_pos,
    hg_sm, hk_sm, hvac, hk_m, hk_lt0, hdg_m, hdg_lt0,
    hbw_m, hbw_lt0, hbw1_m, hbw1_lt0,
    hmG_r, hmK_r, hrest_lt0, hschw0, hdschw0, hglob⟩ :=
    exists_af_compressed_global_norms trapFreeAfSeed
      (exists_seedDecayOfAfProfile_asymptotics tfProfile tfAsymptotics)
      hε₀_pos hτ_lo hτ_hi
  set g₀ : Sym2Field3 := gNeck n trapFreeAfSeed.gSeed
  set k₀ : Sym2Field3 := kNeck n trapFreeAfSeed.kSeed
  set c : ℝ := lambdaCore n
  set r₀ : ℝ := trapFreeCoreRadius n
  have hc_pos : 0 < c := lambdaCore_pos n
  have hr₀_pos : 0 < r₀ := trapFreeCoreRadius_pos n
  have hc_lt_ε : c < ε := lt_of_lt_of_le hlam_lt hε₀_le_ε
  have houter_lt_c : (126 / 125 : ℝ) * r₀ < c := trapFreeCoreRadius_outer_lt_lambdaCore hn
  have hr₀_lt_ε : r₀ < ε := lt_trans (trapFreeCoreRadius_lt_lambdaCore hn) hc_lt_ε
  have houter_lt_min : (126 / 125 : ℝ) * r₀ < min 1 ε := by
    have hlt_ε₀ : (126 / 125 : ℝ) * r₀ < ε₀ := lt_trans houter_lt_c hlam_lt
    rwa [min_comm]
  have hT_pos : 0 < r₀ / 3 := by linarith
  refine ⟨g₀, k₀, m_ADM, C_decay, c, r₀, hr₀_pos,
    hm_pos, lt_of_lt_of_le hm_lt0 hε₀_le_ε, hC_pos,
    hc_pos, hc_lt_ε, hr₀_lt_ε, houter_lt_min,
    hg_sm, hk_sm, hvac,
    no_trapped_surface_trapFreeNeck3 n,
    hk_m, lt_of_lt_of_le hk_lt0 hε₀_le_ε,
    hdg_m, lt_of_lt_of_le hdg_lt0 hε₀_le_ε,
    hbw_m, lt_of_lt_of_le hbw_lt0 hε₀_le_ε,
    hbw1_m, lt_of_lt_of_le hbw1_lt0 hε₀_le_ε,
    hmG_r, hmK_r, lt_of_lt_of_le hrest_lt0 hε₀_le_ε,
    fun x i j hx => (hschw0 x i j hx).trans
      (mul_le_mul_of_nonneg_right hε₀_le_ε (Real.rpow_nonneg (norm_nonneg x) _)),
    fun x d i j hx => (hdschw0 x d i j hx).trans
      (mul_le_mul_of_nonneg_right hε₀_le_ε (Real.rpow_nonneg (norm_nonneg x) _)),
    hglob,
    satisfiesEinsteinVacuum4_kasnerMetric4 hc_pos hT_pos,
    inducesSynchronousData3_trapFreeNeck_core hn,
    fun ht => inducesSliceData3_kasnerMetric4 hc_pos hT_pos ht,
    ?_, ?_, ?_⟩
  · -- Backward causal cone confinement into `B(0, (126 / 125) r₀)`:
    intro a b γ hab hdiff ha0 hbT hfut hcausal hgb
    have hdisp := (causal_domainOfDependence_kasner_sharp hc_pos hr₀_pos hab hdiff ha0 hbT hfut hcausal).2
    rw [Metric.mem_ball, dist_zero_right] at hgb ⊢
    calc ‖spatialPart4 (γ a)‖
        = ‖spatialPart4 (γ b) - (spatialPart4 (γ b) - spatialPart4 (γ a))‖ := by abel_nf
      _ ≤ ‖spatialPart4 (γ b)‖ + ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ := norm_sub_le _ _
      _ < (1 / 125 : ℝ) * r₀ + r₀ := add_lt_add hgb hdisp
      _ = (126 / 125 : ℝ) * r₀ := by ring
  · -- Dynamical trapped `2`-ellipsoid emergence inside `B(0, δ)` for `δ ≤ (1 / 125) r₀ ≤ r₀`:
    intro δ hδ_pos hδ_le
    have hδ_le_r₀ : δ ≤ r₀ := hδ_le.trans (by linarith)
    obtain ⟨_, t_δ, htδ_pos, htδ_lt, hemerge⟩ :=
      dynamical_trapped_surface_emergence_kasner4 hc_pos hr₀_pos hδ_pos hδ_le_r₀
    exact ⟨t_δ, htδ_pos, htδ_lt, fun t ht_ge ht_lt => hemerge t ht_ge ht_lt⟩
  · -- Comoving unit timelike geodesics & finite-proper-time Kretschmann blowup:
    intro x₀ hx₀
    obtain ⟨hgeo, hK⟩ := isFutureTimelikeUnitGeodesicOn4_kasnerComovingObserver4 hc_pos hT_pos x₀
    refine ⟨hgeo, fun s hs => ⟨?_, hK s hs⟩⟩
    have hsp : spatialPart4 (kasnerComovingObserver4 c x₀ s) = x₀ := by
      ext i
      fin_cases i <;> simp [spatialPart4, kasnerComovingObserver4, mkSpacetimePt4]
    rwa [hsp]

/-- **4D Lorentzian Einstein vacuum coexistence of Christodoulou future null infinity (`ℐ⁺`)
completeness, event-horizon causal censorship, and scale-critical `s = 3/2` dynamical
trapped-surface / curvature-singularity collapse at matching positive ADM mass `0 < m_ADM < ε`**:

For every `ε > 0` and every Bartnik weight `τ ∈ (1/2, 1)`, there exist globally `C^∞` smooth,
asymptotically flat, globally non-trapped 3D Einstein vacuum initial data `(g₀, k₀)` on `ℝ³` of
strictly positive ADM mass `0 < m_ADM < ε` and critical `s = 3/2` norms `< ε` whose interior 4D
vacuum causal domain of dependence dynamically forms compact trapped `2`-surfaces and a
finite-proper-time `K^{(4)} → +∞` curvature singularity, while at the identical positive mass
parameter `M = m_ADM` the horizon-penetrating 4D Cartesian Kerr–Schild Einstein vacuum spacetime
`kerrSchildMetric4 m_ADM` simultaneously satisfies exact 4D vacuum Ricci flatness (`Ric^{(4)} = 0`),
Christodoulou future null infinity (`ℐ⁺`) completeness of `{‖x‖ > 2 m_ADM}`, sharp constant-`t`
slice trapping dichotomy (`0 < r < 2 m_ADM` trapped round spheres vs. no compact trapped surface of
any topology in `{r ≥ 2 m_ADM}`), interior finite-affine-time `K^{(4)} = 48 m_ADM² / (r₀ - τ)⁶`
null geodesic incompleteness, and event-horizon causal censorship. -/
theorem weak_cosmic_censorship_coexistence_and_critical_collapse4
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g₀ k₀ : Sym2Field3) (m_ADM C_decay c r₀ : ℝ) (hr₀ : 0 < r₀),
      0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      0 < c ∧ c < ε ∧ r₀ < ε ∧ (126 / 125 : ℝ) * r₀ < min 1 ε ∧
      SatisfiesVacuumConstraints3 g₀ k₀ Set.univ ∧
      (∀ (Ω : Set Vec3) (S : ClosedSurface3), ¬ IsTrappedSurface3 g₀ k₀ S Ω) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g₀ - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k₀ < ε ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k₀ x i j)) < ε ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g₀ - euclidMetric3) x i j))) < ε ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g₀ - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g₀ - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g₀ - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      SatisfiesEinsteinVacuum4 (kasnerMetric4 c (r₀ / 3)) (kasnerSlab4 (r₀ / 3)) ∧
      InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c g₀ k₀
        (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
        ∀ (t : ℝ), t_δ ≤ t → ∀ (ht_lt : t < r₀ / 3),
          IsTrappedSurface3
            (kasnerSliceMetric3 c (r₀ / 3) t)
            (kasnerSliceSecondFund3 c (r₀ / 3) t)
            (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
            (Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀)) ∧
          kretschmann4 (kasnerMetric4 c (r₀ / 3)) (mkSpacetimePt4 t 0) =
            64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) ∧
      SatisfiesEinsteinVacuum4 (kerrSchildMetric4 m_ADM) kerrSchildDomain4 ∧
      HasCompleteFutureNullInfinityAlongGenerator4 (kerrSchildMetric4 m_ADM)
        (kerrSchildExterior4 m_ADM)
        (kerrSchildOutgoingGenerator4 m_ADM) (kerrSchildIngoingTransversal4 m_ADM) ∧
      (∀ (r : ℝ) (hr : 0 < r), r < 2 * m_ADM →
        IsTrappedSurface3 (kerrSchildSliceMetric3 m_ADM) (kerrSchildSliceSecondFund3 m_ADM)
          (roundSphere3 r hr) {x : Vec3 | x ≠ 0}) ∧
      (∀ S : ClosedSurface3,
        ¬ IsTrappedSurface3 (kerrSchildSliceMetric3 m_ADM) (kerrSchildSliceSecondFund3 m_ADM)
            S {x : Vec3 | 2 * m_ADM ≤ ‖x‖}) ∧
      (∀ (t₀ r₁ : ℝ), 0 < r₁ → r₁ ≤ 2 * m_ADM →
        IsFutureNullGeodesicOn4 (kerrSchildMetric4 m_ADM) kerrSchildDomain4
          (kerrSchildIngoingRay4 t₀ r₁ 1) r₁ ∧
        ∀ s ∈ Ico 0 r₁,
          ‖spatialPart4 (kerrSchildIngoingRay4 t₀ r₁ 1 s)‖ ≤ 2 * m_ADM ∧
          kretschmann4 (kerrSchildMetric4 m_ADM) (kerrSchildIngoingRay4 t₀ r₁ 1 s) =
            48 * m_ADM ^ 2 / (r₁ - s) ^ 6) ∧
      (∀ {L : ℝ} {γ : ℝ → SpacetimePt4},
        IsFutureCausalGeodesic4 (kerrSchildMetric4 m_ADM) kerrSchildDomain4 γ (Ico 0 L) →
        ‖spatialPart4 (γ 0)‖ ≤ 2 * m_ADM →
        ∀ s ∈ Ico 0 L, γ s ∉ kerrSchildExterior4 m_ADM) := by
  obtain ⟨g₀, k₀, m_ADM, C_decay, c, r₀, hr₀,
    hm_pos, hm_lt, hC_pos, hc_pos, hc_lt, hr₀_lt, houter_lt,
    _, _, hvac, hnotrap, _, hk_lt, _, hdg_lt, _, hbw_lt, _, hbw1_lt,
    _, _, hrest_lt, hschw, _, _,
    hkas_vac, hkas_ind, _, _, hkas_emerge, _⟩ :=
    dynamical_vacuum_trapped_surface_formation_critical_s32 hε hτ_lo hτ_hi
  obtain ⟨t_δ, htδ_pos, htδ_lt, hemerge⟩ :=
    hkas_emerge (by positivity : 0 < (1 / 125 : ℝ) * r₀) le_rfl
  obtain ⟨hks_vac, _, hks_null, _, hks_trap, hks_notrap, hks_blow, hks_cens⟩ :=
    coexistence_interior_trapping_censorship_and_complete_null_infinity4 hm_pos
  exact ⟨g₀, k₀, m_ADM, C_decay, c, r₀, hr₀,
    hm_pos, hm_lt, hC_pos, hc_pos, hc_lt, hr₀_lt, houter_lt,
    hvac, hnotrap, hrest_lt, hk_lt, hdg_lt, hbw_lt, hbw1_lt, hschw,
    hkas_vac, hkas_ind,
    ⟨t_δ, htδ_pos, htδ_lt, fun t ht_ge ht_lt =>
      ⟨(hemerge t ht_ge ht_lt).1,
       ((hemerge t ht_ge ht_lt).2 0 (Metric.mem_ball_self (by positivity))).2⟩⟩,
    hks_vac, hks_null, hks_trap, hks_notrap, hks_blow, hks_cens⟩

end TruthMines.WeakCosmicCensorship
