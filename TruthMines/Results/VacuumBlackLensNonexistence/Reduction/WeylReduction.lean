module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Spacetime
public import TruthMines.Results.WeylBlackLens.Statement

/-!
# Manifold-to-Weyl Reduction Interface (`WeylReductionData` / `WeylReduction`)

Internal reduction interface connecting a smooth five-dimensional asymptotically flat
stationary bi-axisymmetric pure-vacuum black hole exterior (`SmoothVacuumBlackHoleExterior`)
to the merged chart-level Weyl exterior (`TruthMines.Results.WeylBlackLens.VacuumExterior`).

Kept internal under `Reduction/` so that `Statement.lean` states only the pure manifold-level
claim `Claim.vacuumBlackLensNonexistence` without importing `WeylBlackLens`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence

open scoped ContDiff Manifold Matrix

noncomputable section

/-- Block-diagonal change-of-basis matrix `diag(c_t, B)` transforming the Killing triple
`(T, Φ₁, Φ₂)` by a positive time rescaling `c_t > 0` and a unimodular angular lattice
basis change `B ∈ GL(2, ℤ)`. -/
def killingBasisMatrix (c_t : ℝ) (B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c_t, 0, 0;
     0, (B 0 0 : ℝ), (B 0 1 : ℝ);
     0, (B 1 0 : ℝ), (B 1 1 : ℝ)]

/-- Geometrically faithful manifold-to-Weyl reduction data linking a smooth 5D pure-vacuum
black hole exterior `S` to a canonical Weyl exterior `WeylBlackLens.VacuumExterior w e`:
* `e.h = 0 ↔ S.κ = 0` (nondegenerate segment vs. degenerate puncture);
* an `ℝ_t × U(1)²`-invariant orbit map `orbitMap : S.M → Plane` on `S.exterior` (continuous on
  `S.exterior`, smooth on regular interior orbits `{y > 0}`, and surjective onto `{y > 0}`)
  pulling back `w.g` to `S`'s `3 × 3` Killing Gram matrix up to a positive time rescaling
  `timeScale > 0` and a unimodular angular lattice basis change `basis ∈ GL(2, ℤ)`;
* exact matching of the Weyl horizon generator `e.generator` to `S`'s horizon Killing generator
  `T + Ω₁ Φ₁ + Ω₂ Φ₂`;
* an explicit `U(1)²`-equivariant homeomorphism `horizonHomeo` identifying `S.H` (equipped with
  the `basis`-transformed `S.axialFlow`) with `TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h)`. -/
structure WeylReductionData (S : SmoothVacuumBlackHoleExterior)
    (w : WeylBlackLens.Weyl) (e : WeylBlackLens.Pattern) where
  exterior : WeylBlackLens.VacuumExterior w e
  degenerate_iff : e.h = 0 ↔ S.κ = 0
  timeScale : ℝ
  timeScale_pos : 0 < timeScale
  basis : Matrix (Fin 2) (Fin 2) ℤ
  basis_unimodular : basis.det = 1 ∨ basis.det = -1
  orbitMap : S.M → WeylBlackLens.Plane
  orbitMap_continuous : ContinuousOn orbitMap S.exterior
  orbitMap_smooth_regular :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, WeylBlackLens.Plane) ∞ orbitMap
      {p ∈ S.exterior | 0 < (orbitMap p).1}
  orbitMap_station : ∀ s, ∀ p ∈ S.exterior, orbitMap (S.stationFlow s p) = orbitMap p
  orbitMap_axial : ∀ θ₁ θ₂, ∀ p ∈ S.exterior, orbitMap (S.axialFlow θ₁ θ₂ p) = orbitMap p
  orbitMap_nonneg : ∀ p ∈ S.exterior, 0 ≤ (orbitMap p).1
  orbitMap_pos_iff : ∀ p ∈ S.exterior,
    0 < (orbitMap p).1 ↔ (∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0)
  orbitMap_surj_open : ∀ q : WeylBlackLens.Plane, 0 < q.1 → ∃ p ∈ S.exterior, orbitMap p = q
  gram_pullback : ∀ p ∈ S.exterior,
    w.g (orbitMap p) =
      (killingBasisMatrix timeScale basis)ᵀ * S.killingGram p *
        killingBasisMatrix timeScale basis
  generator_eq :
    killingBasisMatrix timeScale basis *ᵥ e.generator = timeScale • ![1, S.Ω₁, S.Ω₂]
  horizonHomeo : S.H ≃ₜ TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h)
  horizon_equivariant : ∀ (ψ₁ ψ₂ : ℝ) (q : S.H),
    S.horizonEmb (horizonHomeo.symm
      (torusGluedAct (e.left.rod e.h) (e.right.rod e.h) ψ₁ ψ₂ (horizonHomeo q))) =
    S.axialFlow ((basis 0 0 : ℝ) * ψ₁ + (basis 0 1 : ℝ) * ψ₂)
      ((basis 1 0 : ℝ) * ψ₁ + (basis 1 1 : ℝ) * ψ₂) (S.horizonEmb q)

/-- Existence of a geometrically faithful manifold-to-Weyl reduction from `S` into `(w, e)`. -/
def WeylReduction (S : SmoothVacuumBlackHoleExterior)
    (w : WeylBlackLens.Weyl) (e : WeylBlackLens.Pattern) : Prop :=
  Nonempty (WeylReductionData S w e)

end

end TruthMines.Results.VacuumBlackLensNonexistence
