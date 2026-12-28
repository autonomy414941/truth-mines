module

public import TruthMines.Results.VacuumTrappedSurfaces.Statement.Defs

/-!
# Statements for Trapped 2-Spheres in Smooth 3D Einstein Vacuum Initial Data

Declares the 2 headline claims extracted verbatim from `Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory Set
open scoped ContDiff

namespace TruthMines.Results.VacuumTrappedSurfaces

open TruthMines.VacuumTrappedSurfaces

/-- **Unconditional negative resolution of the Luk–Moschidis 3D Einstein vacuum
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` trapped-surface question** (`arXiv:2204.09855v3`, Section 1,
p. 2): for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data
`(g, k)` satisfying the exact vacuum constraint equations on all of `ℝ³` and a radius `0 < r < 1`
such that the explicit `C^∞` smooth connected round `2`-sphere `roundSphere3 r hr`
(`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped in `(B(0, 1), g, k)` while
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
def Claim.exists_smooth_vacuum_trapped_surface_small_H32_H12 : Prop :=
  ∀ {ε : ℝ} (_hε : 0 < ε),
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
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε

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
def Claim.exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12 : Prop :=
  ∀ {ε τ : ℝ} (_hε : 0 < ε) (_hτ_lo : (1 / 2 : ℝ) < τ) (_hτ_hi : τ < 1),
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
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay))

end TruthMines.Results.VacuumTrappedSurfaces
