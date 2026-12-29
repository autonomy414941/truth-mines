module

public import TruthMines.Results.VacuumTrappedSurfaces.GlobalAsymptoticallyFlat

/-!
# Trapped 2-spheres in 3D Einstein vacuum initial data at scale-critical `s = 3/2` regularity

Main entry point for `TruthMines.VacuumTrappedSurfaces`, establishing two unconditional 3D
initial-data theorems at scale-critical Sobolev regularity `s = 3/2` motivated by the low-regularity
trapped-surface question of Jonathan Luk and Georgios Moschidis (*On the non-existence of trapped
surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504,
`arXiv:2204.09855v3`, Section 1, p. 2):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of `(g, k) ∈ H^{3/2} × H^{1/2}`
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Main Results

1. **`exists_smooth_vacuum_trapped_surface_small_H32_H12`** (negative answer to the Section 1
   open-domain restriction question on `B(0, 1) ⊂ ℝ³`):
   For every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on
   all of `ℝ³` (`SatisfiesVacuumConstraints3 g k Set.univ`) and a radius `0 < r < 1` such that the
   smooth connected round `2`-sphere `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped
   in `(B(0, 1), g, k)` while
   `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`.

2. **`exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12`** (affirmative global `ℝ³`
   asymptotically flat initial-data construction in the hybrid homogeneous-plus-Bartnik-weighted
   norm `(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)`):
   For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
   `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on all of `ℝ³`, a trapped round `2`-sphere
   `roundSphere3 r hr` (`0 < r < 1`) inside `B(0, 1)`, a strictly positive Schwarzschild monopole /
   ADM mass coefficient `0 < m_ADM < ε`, and a global decay constant `C_decay > 0` such that
   simultaneously:
   - **Global unweighted extrinsic curvature in `H^{1/2}(ℝ³)`**:
     `k ∈ H^{1/2}(ℝ³)` with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
   - **Global homogeneous metric perturbation in `Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`**:
     `∂_d(g - I₃) ∈ H^{1/2}(ℝ³)` for every `d, i, j ∈ {0, 1, 2}` with
     `∑_{d,i,j} ‖∂_d(g - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
   - **Global first-order Bartnik-weighted metric perturbation in `W^{1,2}_{-τ}(ℝ³)`**:
     both `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 3/2} ((g - I₃)(x)_{ij})² dx)^{1/2} < ε` and
     `∑_{d,i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 1/2} (∂_d(g - I₃)(x)_{ij})² dx)^{1/2} < ε`
     (fractional dyadic-annulus Bartnik norms `H^{3/2}_{-τ}(ℝ³)` are not formalized here);
   - **Local open-ball restriction smallness**:
     `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`;
   - **Schwarzschild monopole / ADM mass exterior asymptotics (values and first derivatives) and
     global polynomial decay**:
     `|(g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)| ≤ ε ‖x‖^{-26/25}` and
     `|∂_d((g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²))| ≤ ε ‖x‖^{-51/25}` on `{‖x‖ ≥ 1}`,
     together with `(1 + ‖x‖)^{1 + m} |∂^m(g - I₃)(x)| ≤ C_decay` (`m ≤ 2`) and
     `(1 + ‖x‖)^{38/25 + m} |∂^m k(x)| ≤ C_decay` (`m ≤ 1`) across all of `ℝ³`.

## Scope and Relationship to Luk–Moschidis Section 2 (Problems 2.1(2) and 2.2)

- **Initial-data theorems vs. 4D evolution**: Both theorems in this module are 3D initial-data
  results on `(ℝ³, g, k)`. Section 2, Problems 2.1(2) and 2.2 of `arXiv:2204.09855v3` (pp. 3–4) are
  formulated for the 4D maximal globally hyperbolic future development of `(ℝ³, g, k)` (asking
  respectively about future causal geodesic incompleteness and about trapped surfaces in the future
  development), which is not formalized in Lean here.
- **Unweighted inhomogeneous `H^{3/2}(ℝ³)` vs. hybrid homogeneous / Bartnik-weighted norms**:
  In asymptotically Schwarzschild coordinates where `(g - I₃)_{ij}` has a non-zero `O(‖x‖^{-1})`
  monopole tail `(2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)` (`m_ADM > 0`), `∫_{\|x\| ≥ 1} ‖x‖^{-2} dx = +∞`
  on `ℝ³`, so `g - I₃ ∉ L²(ℝ³)` and therefore `g - I₃` does not belong to literal unweighted
  inhomogeneous `H^{3/2}(ℝ³)` (as written in Problem 2.2). Instead, `(g - I₃, k)` is made
  arbitrarily small in `(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` for every
  `τ ∈ (1/2, 1)`. Problem 2.1 explicitly allows replacing `H^s × H^{s-1}` by a weighted version;
  deducing future causal geodesic incompleteness in such a weighted `s = 3/2` variant from our
  initial-slice trapped `2`-sphere passes externally through Choquet-Bruhat–Geroch existence of the
  maximal globally hyperbolic development and Penrose's 1965 incompleteness theorem.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-- **Unconditional negative resolution of the Luk–Moschidis 3D Einstein vacuum
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` trapped-surface question** (`arXiv:2204.09855v3`, Section 1,
p. 2): for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data
`(g, k)` satisfying the exact vacuum constraint equations on all of `ℝ³` and a radius `0 < r < 1`
such that the explicit `C^∞` smooth connected round `2`-sphere `roundSphere3 r hr`
(`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped in `(B(0, 1), g, k)` while
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
theorem exists_smooth_vacuum_trapped_surface_small_H32_H12 {ε : ℝ} (hε : 0 < ε) :
    ∃ (g k : Sym2Field3) (r : ℝ) (hr : 0 < r),
      r < 1 ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε :=
  exists_compressed_vacuum_trapped_surface lukMoschidisVacuumSeed hε

/-- **Unconditional existence of globally asymptotically flat 3D Einstein vacuum initial data on
`ℝ³` containing a trapped `2`-sphere with arbitrarily small
`(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` norms**:

For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
`C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on all of `ℝ³`, a radius `0 < r < 1`, a
strictly positive Schwarzschild monopole / ADM mass coefficient `0 < m_ADM < ε`, and a global decay
constant `C_decay > 0` such that:
1. `(g, k)` satisfies the exact nonlinear 3D Einstein vacuum constraint equations on `ℝ³`;
2. `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is a smooth, connected, compact embedded
   trapped `2`-sphere inside `B(0, 1)`;
3. `k ∈ H^{1/2}(ℝ³)` globally with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
4. `∂_d(g - I₃) ∈ H^{1/2}(ℝ³)` globally (so `g - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`) with
   `∑_{d,i,j} ‖∂_d(g - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
5. `g - I₃ ∈ W^{1,2}_{-τ}(ℝ³)` globally in the first-order Bartnik-weighted Sobolev norm, with both
   `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 3/2} ((g - I₃)(x)_{ij})² dx)^{1/2} < ε` and
   `∑_{d,i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 1/2} (∂_d(g - I₃)(x)_{ij})² dx)^{1/2} < ε`;
6. `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε` in the Luk–Moschidis open-ball
   restriction norms; and
7. `|(g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)| ≤ ε ‖x‖^{-26/25}` and
   `|∂_d((g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²))| ≤ ε ‖x‖^{-51/25}` on `{‖x‖ ≥ 1}`
   with `0 < m_ADM < ε`, together with global `O((1 + ‖x‖)^{-1 - m})` (`m ≤ 2`) metric decay and
   `O((1 + ‖x‖)^{-38/25 - m})` (`m ≤ 1`) extrinsic-curvature decay on all of `ℝ³`. -/
theorem exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g k : Sym2Field3) (r m_ADM C_decay : ℝ) (hr : 0 < r),
      r < 1 ∧ 0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ d i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (d i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |pderiv3 d (fun z : Vec3 =>
            (g - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
            ε * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay)) :=
  exists_af_compressed_vacuum_trapped_surface afVacuumSeed exists_afVacuumSeed_asymptotics
    hε hτ_lo hτ_hi

end TruthMines.VacuumTrappedSurfaces
