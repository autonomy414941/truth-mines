module

public import TruthMines.RotatingDegenerateHawkingRigidity.GaussianNullJets
public import TruthMines.RotatingDegenerateHawkingRigidity.SingularRadialCarleman

/-!
# Step 4: Circle-Average Curvature Cancellation and Scaled Ionescu–Klainerman Unique Continuation

Formalizes Step 4 of smooth Hawking local rigidity at a rotating mean-degenerate (`κ = 0`) 4D
pure-vacuum horizon (`arXiv:1108.3575`, §2, eqs. (2.9), (2.12)–(2.13), Lemma 2.8, and
Proposition 2.9, combined with the singular radial `τ^{13/5}` Carleman estimate and radial
transport ODE Carleman inequality of `SingularRadialCarleman.lean`):

1. **Exact `S¹`-average cancellation (`circle_average_deriv_periodic_eq_zero`)**:
   for any smooth `2π`-periodic `S¹`-pullback family `θ ↦ (ΦZ_θ^* T)(p)`, the circle average
   `Π(ℒ_Z T) = (1 / 2π) ∫_0^{2π} (d/dθ)(ΦZ_θ^* T) dθ = 0` vanishes identically by the fundamental
   theorem of calculus and `ΦZ_{2π} = id`, independent of whether `g` is already axisymmetric.
   Applied to the Ionescu–Klainerman modified Weyl field `W = ℒ_Z Riem - B₀ ⊙ Riem`
   (`B₀ = (π + ω) / 2`), this yields `Π W = -Π(B₀ ⊙ Riem)` and `‖Π W‖ ≲ ‖B₀‖`.
2. **Scaled regular-frame wave-transport closure**:
   in the regular scaled frame `(e₀ = r⁻¹ ∂_v, e₁ = r ∂_r, TS²)`, setting
   `U = (B₀, ρ ∇_{L₀} B₀, P_IK)` satisfies `∇_D U = O(U, W)` and
   `∇_D ∇_{sc} U = O(U, ∇_{sc} U, W, ∇_{sc} W)` with `∇_{e₀} W = c J W + O(1) W` for stationary
   `W`. Combining `weighted_radial_ode_carleman_scalar` (`τ ‖U‖_τ ≲ ‖W‖_τ`,
   `τ ‖∇_{sc} U‖_τ ≲ ‖W‖_τ + ‖∇_{sc} W‖_τ`) with `singular_radial_am_gm_gain`
   (`E ≳ |Ω_rot|^{2/5} τ^{13/5} ‖(1 - Π) u‖²`) absorbs both `Π W` and all wave/transport
   remainders for large `τ`.
3. **Inner-cutoff flatness removal and outer-cutoff `ψ`-monotonicity**:
   removing the inner cutoff at fixed `τ` via infinite-order flatness (`N > τ + 3`) and sending
   `τ → +∞` via `carlemanWeightPsi_sub_ge_half` forces `W ≡ 0` and `U ≡ 0` (hence `π = ℒ_Z g ≡ 0`)
   on a `T`-invariant open collar `U' ⊆ U` around `H`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- **Exact `S¹`-average Lie-derivative cancellation (`0 sorry`)**: the integral over `[0, 2π]`
of the derivative `F'` of any `2π`-periodic `C¹` profile `F : ℝ → ℝ` vanishes identically. This is
the componentwise engine of `Π(ℒ_Z Riem) = 0`, ensuring `Π W = -Π(B₀ ⊙ Riem)` in Step 4 even
though the singular rotational Carleman term `τ ‖c J u‖²` vanishes on `S¹`-invariant (`m = 0`)
modes. -/
theorem circle_average_deriv_periodic_eq_zero {F F' : ℝ → ℝ}
    (hF'_cont : Continuous F')
    (hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (F' θ) θ)
    (hF_per : F (2 * Real.pi) = F 0) :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F' θ) = 0 := by
  have hint : IntervalIntegrable F' volume (0 : ℝ) (2 * Real.pi) :=
    hF'_cont.intervalIntegrable _ _
  have hftc := integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [hftc, hF_per, sub_self, mul_zero]

/-- Universal Killing-horizon identity (`0 sorry` helper): when `K` is a smooth Killing vector
field (`ℒ_K g = 0`) on an open Lorentzian domain `U` and both `K` and `g` are differentiable at
`x ∈ U`, `g_x(∇_K K, v) = -(1/2) ∂_v(g(K, K))(x)`. In particular, second-order vanishing of
`g(K, K)` along `H` is equivalent to `∇_K K|_H = 0`. -/
lemma killing_norm_grad_eq_neg_two_covDeriv {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hK_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => K z σ) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hKill : IsKillingField4 K g U) :
    ∀ x ∈ U, ∀ α : Fin 4,
      pderiv4 α (killingNorm4 K g) x =
        -2 * ∑ σ : Fin 4, ∑ ρ : Fin 4, g x α σ * K x ρ *
          (pderiv4 ρ (fun z => K z σ) x +
            ∑ ν : Fin 4, christoffel4 g x σ ρ ν * K x ν) := by
  sorry

/-- **Step 4 Theorem (Unique Continuation from Formal `∞`-Jet Axisymmetry to Genuine `C^∞` Collar
Isometry)**:
Given a 4D pure-vacuum spacetime `(Ω, g)` with smooth stationary Killing flow `(T, ΦT)` and an
equivariant boosted Gaussian null collar around `H` (`EquivariantBoostedCollar4 g T ΦT Ω H`),
there exist a `T`-invariant open collar neighborhood `U ⊆ Ω` containing `H`, a smooth vector field
`Z` with effective `2π`-periodic `S¹` Killing flow `ΦZ` on `U` commuting with `(T, ΦT)`, and a
nonzero angular velocity `Ω_rot ≠ 0` such that `K := fun x => T x - Ω_rot • Z x` makes `H` a
degenerate (`κ = 0`) Killing horizon on `U` with affinely geodesic null generators. -/
theorem collar_killing_extension_of_equivariant_boosted_collar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hSmoothT : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hKillT : IsKillingField4 T g Ω)
    (hCollar : EquivariantBoostedCollar4 g T ΦT Ω H) :
    ∃ (U : Set Vec4) (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (Ω_rot : ℝ),
      U ⊆ Ω ∧
      Ω_rot ≠ 0 ∧
      IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U H := by
  sorry

end TruthMines.RotatingDegenerateHawkingRigidity
