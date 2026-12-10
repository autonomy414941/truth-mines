import TruthMines.Frontier
import TruthMines.BucklingPlateRatio.AllDimensions
import TruthMines.BucklingPlateRatio.PlanarRatioBounds

/-!
# Named Questions and Frontier for Planar Buckling and Clamped Plate Eigenvalue Ratios

For a nonempty bounded open planar domain `Ω ⊂ ℝ²`, the buckling problem (`Δ² u = -Λ Δ u` in
`H²₀(Ω)`) and the clamped plate problem (`Δ² u = Γ u` in `H²₀(Ω)`) have fundamental eigenvalue
ratios `Λ₂(Ω) / Λ₁(Ω)` and `Γ₂(Ω) / Γ₁(Ω)`.

Payne, Pólya, and Weinberger (1956) proved `Λ₂ / Λ₁ < 3` and `Γ₂ / Γ₁ ≤ 9` in the plane, and Hile
and Yeh (1984) improved these constants to `Λ₂ / Λ₁ ≤ 2.5` and `Γ₂ / Γ₁ < 7.103`. In `AllDimensions.lean`
(`hexagon:2612.00376v1`), closed-form trial-function bounds valid across all dimensions `n ≥ 2`
yield `17 / 8 = 2.125` and `≈ 5.640119` in dimension two.

Ashbaugh (1999) conjectured that the Euclidean disk (`Λ₂ / Λ₁ = j_{2,1}² / j_{1,1}² ≈ 1.79639` and
`Γ₂ / Γ₁ ≈ 4.33108`) maximizes both ratios. In November 2026, Dai, Sun, and Zhang disproved both
ball-maximizer conjectures in every dimension `d ≥ 2` via perforated balls (`arXiv:2611.13018v2`
and `arXiv:2611.17606v2`), posing the open problems of determining the sharp suprema over planar
domains and whether those suprema are attained (`arXiv:2611.13018v2` Remark 6.1(i);
`arXiv:2611.17606v2` Section 1).

This module registers our end-to-end formally verified planar upper bounds over `H2Zero Ω`:

* `Λ₂(Ω) / Λ₁(Ω) < 991 / 500` (`= 1.982`)
* `Γ₂(Ω) / Γ₁(Ω) < 2501 / 500` (`= 5.002`)

together with the open supremum-attainment questions of Dai, Sun, and Zhang for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

/-! ## Settled questions -/

/-- **Universal Planar Buckling Eigenvalue Ratio Upper Bound (`< 991 / 500`)**:
Every bounded planar domain `Ω ⊆ ℝ × ℝ` equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .buckling Ω` over `H2Zero Ω` satisfies `0 < sys.firstEigenvalue` and
`sys.secondEigenvalue / sys.firstEigenvalue < 991 / 500` (`= 1.982`), improving `2.5` of Hile and
Yeh (1984) and `17 / 8 = 2.125` of `AllDimensions.lean`. -/
@[open_question, search_keys "planar buckling eigenvalue ratio" "Lambda_2/Lambda_1" "991/500" "Hile Yeh 1984" "Dai Sun Zhang 2611.13018"]
def PlanarBucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (ℝ × ℝ)},
    Bornology.IsBounded Ω →
    ∀ (sys : PlanarWeakEigenSystem .buckling Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (991 : ℝ) / 500

/-- Proof of `PlanarBucklingEigenvalueRatioBound` from `planar_buckling_eigenvalue_ratio_lt`. -/
theorem planarBucklingEigenvalueRatioBound_proved :
    PlanarBucklingEigenvalueRatioBound :=
  fun hΩ sys => planar_buckling_eigenvalue_ratio_lt hΩ sys

/-- **Universal Planar Clamped Plate Eigenvalue Ratio Upper Bound (`< 2501 / 500`)**:
Every bounded planar domain `Ω ⊆ ℝ × ℝ` equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .plate Ω` over `H2Zero Ω` satisfies `0 < sys.firstEigenvalue` and
`sys.secondEigenvalue / sys.firstEigenvalue < 2501 / 500` (`= 5.002`), improving `7.103` of Hile
and Yeh (1984). -/
@[open_question, search_keys "planar clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "2501/500" "Hile Yeh 7.103" "Dai Sun Zhang 2611.17606"]
def PlanarClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (ℝ × ℝ)},
    Bornology.IsBounded Ω →
    ∀ (sys : PlanarWeakEigenSystem .plate Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (2501 : ℝ) / 500

/-- Proof of `PlanarClampedPlateEigenvalueRatioBound` from
`planar_clamped_plate_eigenvalue_ratio_lt`. -/
theorem planarClampedPlateEigenvalueRatioBound_proved :
    PlanarClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => planar_clamped_plate_eigenvalue_ratio_lt hΩ sys

/-! ## Open next questions in the vein -/

/-- **Attainment of the Planar Buckling Ratio Supremum (Dai–Sun–Zhang 2026, `arXiv:2611.13018v2` Remark 6.1(i))**:
After perforated disks disprove Ashbaugh's disk-maximizer conjecture (`C₂ ≈ 1.79639 < S₂ ≤ 1.982`),
is the universal supremum of `Λ₂(Ω) / Λ₁(Ω)` over nonempty bounded open planar sets `Ω ⊂ ℝ²`
attained by some nonempty bounded open domain `ΩStar ⊂ ℝ²`? -/
@[open_question, search_keys "buckling eigenvalue ratio supremum" "Lambda_2/Lambda_1 maximizer" "Dai Sun Zhang 2026" "arXiv:2611.13018"]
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
@[open_question, search_keys "clamped plate eigenvalue ratio supremum" "Gamma_2/Gamma_1 maximizer" "Dai Sun Zhang 2026" "arXiv:2611.17606"]
def PlanarClampedPlateSupremumAttainedQuestion : Prop :=
  ∃ (ΩStar : Set (ℝ × ℝ)),
    IsOpen ΩStar ∧ ΩStar.Nonempty ∧ Bornology.IsBounded ΩStar ∧
    ∃ (sysStar : PlanarWeakEigenSystem .plate ΩStar),
      ∀ (Ω : Set (ℝ × ℝ)),
        IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
        ∀ (sys : PlanarWeakEigenSystem .plate Ω),
          sys.secondEigenvalue / sys.firstEigenvalue ≤
            sysStar.secondEigenvalue / sysStar.firstEigenvalue

end TruthMines.BucklingPlateRatio
