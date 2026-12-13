import TruthMines.Frontier
import TruthMines.BucklingPlateRatio.AllDimensions
import TruthMines.BucklingPlateRatio.PlanarRatioBounds
import TruthMines.BucklingPlateRatio.HigherDimRatioBounds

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

/-- **Universal 3D Buckling Eigenvalue Ratio Upper Bound (`< 16 / 9`)**:
Every bounded domain `Ω ⊆ Eucl 3` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 3 Ω` over `H2ZeroNd 3 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 16 / 9`. -/
@[open_question, search_keys "3d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "16/9"]
def Dim3BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 3)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 3 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (16 : ℝ) / 9

/-- Proof of `Dim3BucklingEigenvalueRatioBound` from `buckling_dim3_eigenvalue_ratio_lt`. -/
theorem dim3BucklingEigenvalueRatioBound_proved :
    Dim3BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim3_eigenvalue_ratio_lt hΩ sys

/-- **Universal 4D Buckling Eigenvalue Ratio Upper Bound (`< 823 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 4` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 4 Ω` over `H2ZeroNd 4 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 823 / 500`. -/
@[open_question, search_keys "4d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "823/500"]
def Dim4BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 4)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 4 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (823 : ℝ) / 500

/-- Proof of `Dim4BucklingEigenvalueRatioBound` from `buckling_dim4_eigenvalue_ratio_lt`. -/
theorem dim4BucklingEigenvalueRatioBound_proved :
    Dim4BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim4_eigenvalue_ratio_lt hΩ sys

/-- **Universal 5D Buckling Eigenvalue Ratio Upper Bound (`< 777 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 5` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 5 Ω` over `H2ZeroNd 5 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 777 / 500`. -/
@[open_question, search_keys "5d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "777/500"]
def Dim5BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 5)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 5 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (777 : ℝ) / 500

/-- Proof of `Dim5BucklingEigenvalueRatioBound` from `buckling_dim5_eigenvalue_ratio_lt`. -/
theorem dim5BucklingEigenvalueRatioBound_proved :
    Dim5BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim5_eigenvalue_ratio_lt hΩ sys

/-- **Universal 6D Buckling Eigenvalue Ratio Upper Bound (`< 743 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 6` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 6 Ω` over `H2ZeroNd 6 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 743 / 500`. -/
@[open_question, search_keys "6d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "743/500"]
def Dim6BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 6)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 6 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (743 : ℝ) / 500

/-- Proof of `Dim6BucklingEigenvalueRatioBound` from `buckling_dim6_eigenvalue_ratio_lt`. -/
theorem dim6BucklingEigenvalueRatioBound_proved :
    Dim6BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim6_eigenvalue_ratio_lt hΩ sys

/-- **Universal 7D Buckling Eigenvalue Ratio Upper Bound (`< 179 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 7` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 7 Ω` over `H2ZeroNd 7 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 179 / 125`. -/
@[open_question, search_keys "7d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "179/125"]
def Dim7BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 7)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 7 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (179 : ℝ) / 125

/-- Proof of `Dim7BucklingEigenvalueRatioBound` from `buckling_dim7_eigenvalue_ratio_lt`. -/
theorem dim7BucklingEigenvalueRatioBound_proved :
    Dim7BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim7_eigenvalue_ratio_lt hΩ sys

/-- **Universal 8D Buckling Eigenvalue Ratio Upper Bound (`< 174 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 8` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 8 Ω` over `H2ZeroNd 8 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 174 / 125`. -/
@[open_question, search_keys "8d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "174/125"]
def Dim8BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 8)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 8 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (174 : ℝ) / 125

/-- Proof of `Dim8BucklingEigenvalueRatioBound` from `buckling_dim8_eigenvalue_ratio_lt`. -/
theorem dim8BucklingEigenvalueRatioBound_proved :
    Dim8BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim8_eigenvalue_ratio_lt hΩ sys

/-- **Universal 9D Buckling Eigenvalue Ratio Upper Bound (`< 1357 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 9` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 9 Ω` over `H2ZeroNd 9 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 1357 / 1000`. -/
@[open_question, search_keys "9d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "1357/1000"]
def Dim9BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 9)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 9 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (1357 : ℝ) / 1000

/-- Proof of `Dim9BucklingEigenvalueRatioBound` from `buckling_dim9_eigenvalue_ratio_lt`. -/
theorem dim9BucklingEigenvalueRatioBound_proved :
    Dim9BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim9_eigenvalue_ratio_lt hΩ sys

/-- **Universal 10D Buckling Eigenvalue Ratio Upper Bound (`< 166 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 10` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 10 Ω` over `H2ZeroNd 10 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 166 / 125`. -/
@[open_question, search_keys "10d buckling eigenvalue ratio" "Lambda_2/Lambda_1" "166/125"]
def Dim10BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 10)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 10 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (166 : ℝ) / 125

/-- Proof of `Dim10BucklingEigenvalueRatioBound` from `buckling_dim10_eigenvalue_ratio_lt`. -/
theorem dim10BucklingEigenvalueRatioBound_proved :
    Dim10BucklingEigenvalueRatioBound :=
  fun hΩ sys => buckling_dim10_eigenvalue_ratio_lt hΩ sys

/-- **Universal 3D Clamped Plate Eigenvalue Ratio Upper Bound (`< 3631 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 3` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 3 Ω` over `H2ZeroNd 3 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 3631 / 1000`. -/
@[open_question, search_keys "3d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "3631/1000"]
def Dim3ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 3)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 3 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (3631 : ℝ) / 1000

/-- Proof of `Dim3ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim3_eigenvalue_ratio_lt`. -/
theorem dim3ClampedPlateEigenvalueRatioBound_proved :
    Dim3ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim3_eigenvalue_ratio_lt hΩ sys

/-- **Universal 4D Clamped Plate Eigenvalue Ratio Upper Bound (`< 74 / 25`)**:
Every bounded domain `Ω ⊆ Eucl 4` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 4 Ω` over `H2ZeroNd 4 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 74 / 25`. -/
@[open_question, search_keys "4d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "74/25"]
def Dim4ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 4)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 4 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (74 : ℝ) / 25

/-- Proof of `Dim4ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim4_eigenvalue_ratio_lt`. -/
theorem dim4ClampedPlateEigenvalueRatioBound_proved :
    Dim4ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim4_eigenvalue_ratio_lt hΩ sys

/-- **Universal 5D Clamped Plate Eigenvalue Ratio Upper Bound (`< 641 / 250`)**:
Every bounded domain `Ω ⊆ Eucl 5` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 5 Ω` over `H2ZeroNd 5 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 641 / 250`. -/
@[open_question, search_keys "5d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "641/250"]
def Dim5ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 5)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 5 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (641 : ℝ) / 250

/-- Proof of `Dim5ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim5_eigenvalue_ratio_lt`. -/
theorem dim5ClampedPlateEigenvalueRatioBound_proved :
    Dim5ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim5_eigenvalue_ratio_lt hΩ sys

/-- **Universal 6D Clamped Plate Eigenvalue Ratio Upper Bound (`< 23 / 10`)**:
Every bounded domain `Ω ⊆ Eucl 6` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 6 Ω` over `H2ZeroNd 6 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 23 / 10`. -/
@[open_question, search_keys "6d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "23/10"]
def Dim6ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 6)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 6 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (23 : ℝ) / 10

/-- Proof of `Dim6ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim6_eigenvalue_ratio_lt`. -/
theorem dim6ClampedPlateEigenvalueRatioBound_proved :
    Dim6ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim6_eigenvalue_ratio_lt hΩ sys

/-- **Universal 7D Clamped Plate Eigenvalue Ratio Upper Bound (`< 53 / 25`)**:
Every bounded domain `Ω ⊆ Eucl 7` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 7 Ω` over `H2ZeroNd 7 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 53 / 25`. -/
@[open_question, search_keys "7d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "53/25"]
def Dim7ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 7)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 7 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (53 : ℝ) / 25

/-- Proof of `Dim7ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim7_eigenvalue_ratio_lt`. -/
theorem dim7ClampedPlateEigenvalueRatioBound_proved :
    Dim7ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim7_eigenvalue_ratio_lt hΩ sys

/-- **Universal 8D Clamped Plate Eigenvalue Ratio Upper Bound (`< 989 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 8` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 8 Ω` over `H2ZeroNd 8 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 989 / 500`. -/
@[open_question, search_keys "8d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "989/500"]
def Dim8ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 8)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 8 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (989 : ℝ) / 500

/-- Proof of `Dim8ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim8_eigenvalue_ratio_lt`. -/
theorem dim8ClampedPlateEigenvalueRatioBound_proved :
    Dim8ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim8_eigenvalue_ratio_lt hΩ sys

/-- **Universal 9D Clamped Plate Eigenvalue Ratio Upper Bound (`< 1869 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 9` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 9 Ω` over `H2ZeroNd 9 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 1869 / 1000`. -/
@[open_question, search_keys "9d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "1869/1000"]
def Dim9ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 9)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 9 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (1869 : ℝ) / 1000

/-- Proof of `Dim9ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim9_eigenvalue_ratio_lt`. -/
theorem dim9ClampedPlateEigenvalueRatioBound_proved :
    Dim9ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim9_eigenvalue_ratio_lt hΩ sys

/-- **Universal 10D Clamped Plate Eigenvalue Ratio Upper Bound (`< 897 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 10` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 10 Ω` over `H2ZeroNd 10 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 897 / 500`. -/
@[open_question, search_keys "10d clamped plate eigenvalue ratio" "Gamma_2/Gamma_1" "897/500"]
def Dim10ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 10)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 10 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (897 : ℝ) / 500

/-- Proof of `Dim10ClampedPlateEigenvalueRatioBound` from
`clamped_plate_dim10_eigenvalue_ratio_lt`. -/
theorem dim10ClampedPlateEigenvalueRatioBound_proved :
    Dim10ClampedPlateEigenvalueRatioBound :=
  fun hΩ sys => clamped_plate_dim10_eigenvalue_ratio_lt hΩ sys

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
