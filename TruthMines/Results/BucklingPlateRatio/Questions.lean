module

public import TruthMines.Results.BucklingPlateRatio.Statement

/-!
# Open Questions for Planar Buckling and Clamped Plate Eigenvalue Ratios

The settled universal bounds for dimensions `2 ≤ n ≤ 10` live in `Statement.lean` and
`Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio


/-- **Attainment of the Planar Buckling Ratio Supremum (Dai–Sun–Zhang 2026, `arXiv:2611.13018v2` Remark 6.1(i))**:
After perforated disks disprove Ashbaugh's disk-maximizer conjecture (`C₂ ≈ 1.79639 < S₂ ≤ 1.982`),
is the universal supremum of `Λ₂(Ω) / Λ₁(Ω)` over nonempty bounded open planar sets `Ω ⊂ ℝ²`
attained by some nonempty bounded open domain `ΩStar ⊂ ℝ²`? -/
def PlanarBucklingSupremumAttainedQuestion : Prop :=
  ∃ (ΩStar : Set (ℝ × ℝ)),
    IsOpen ΩStar ∧ ΩStar.Nonempty ∧ Bornology.IsBounded ΩStar ∧
    ∃ (sysStar : PlanarWeakEigenSystem .buckling ΩStar),
      ∀ (Ω : Set (ℝ × ℝ)),
        IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
        ∀ (sys : PlanarWeakEigenSystem .buckling Ω),
          sys.secondEigenvalue / sys.firstEigenvalue ≤
            sysStar.secondEigenvalue / sysStar.firstEigenvalue

/-- **Attainment of the Planar Clamped Plate Ratio Supremum (Dai–Sun–Zhang 2026, `arXiv:2611.17606v2` Section 1)**:
After perforated disks disprove Ashbaugh's disk-maximizer conjecture (`ρ₂ ≈ 4.33108 < P₂ ≤ 5.002`),
is the universal supremum of `Γ₂(Ω) / Γ₁(Ω)` over nonempty bounded open planar sets `Ω ⊂ ℝ²`
attained by some nonempty bounded open domain `ΩStar ⊂ ℝ²`? -/
def PlanarClampedPlateSupremumAttainedQuestion : Prop :=
  ∃ (ΩStar : Set (ℝ × ℝ)),
    IsOpen ΩStar ∧ ΩStar.Nonempty ∧ Bornology.IsBounded ΩStar ∧
    ∃ (sysStar : PlanarWeakEigenSystem .plate ΩStar),
      ∀ (Ω : Set (ℝ × ℝ)),
        IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
        ∀ (sys : PlanarWeakEigenSystem .plate Ω),
          sys.secondEigenvalue / sys.firstEigenvalue ≤
            sysStar.secondEigenvalue / sysStar.firstEigenvalue


end TruthMines.Results.BucklingPlateRatio
