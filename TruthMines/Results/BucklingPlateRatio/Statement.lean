module

public import Mathlib.Topology.Bornology.Basic
public import TruthMines.Results.BucklingPlateRatio.Statement.PlanarSobolev
public import TruthMines.Results.BucklingPlateRatio.Statement.HigherDimSobolev

/-!
# Statements for Buckling and Clamped Plate Eigenvalue Ratios (`2 ≤ n ≤ 10`)

Declares `PlanarWeakEigenSystem`, `WeakEigenSystemNd`, and the 18 settled universal buckling
and clamped plate eigenvalue ratio upper bounds in dimensions `2 ≤ n ≤ 10`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

/-- Minimal variational spectral datum for the fourth-order problem `kind` on a planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ over the concrete Sobolev space `H2Zero Ω`
(`PlanarSobolev.lean`, matching Section 2 of `main.tex`). Strict positivity of `firstEigenvalue`
and the entire similarity-rescaled normal-form moment system `PlanarNormalFormMoments` (Sections
3–5 of `main.tex`) are proved as theorems below rather than assumed. -/
structure PlanarWeakEigenSystem (kind : ProblemKind) (Ω : Set (ℝ × ℝ)) where
  firstEigenfunction : H2Zero Ω
  firstEigenfunction_ne_zero : firstEigenfunction ≠ 0
  firstEigenvalue : ℝ
  secondEigenvalue : ℝ
  weak_first_equation : ∀ v : H2Zero Ω,
    aFormH2 Ω firstEigenfunction v = firstEigenvalue * bFormH2 Ω kind firstEigenfunction v
  rayleigh_orthog : ∀ w : H2Zero Ω,
    bFormH2 Ω kind w firstEigenfunction = 0 →
      secondEigenvalue * bFormH2 Ω kind w w ≤ aFormH2 Ω w w


/-- Minimal weak spectral datum on `H2ZeroNd n Ω` for either the buckling problem
(`kind = .buckling`: $\Delta^2 u = -\Lambda \Delta u$) or the clamped plate problem
(`kind = .plate`: $\Delta^2 u = \Gamma u$). -/
structure WeakEigenSystemNd (kind : ProblemKind) (n : ℕ) (Ω : Set (Eucl n)) where
  hn : 2 ≤ n
  firstEigenvalue : ℝ
  firstEigenfunction : H2ZeroNd n Ω
  firstEigenfunction_ne_zero : firstEigenfunction ≠ 0
  weak_first_equation :
    ∀ v : H2ZeroNd n Ω,
      aFormH2Nd Ω firstEigenfunction v = firstEigenvalue * bFormH2Nd Ω kind firstEigenfunction v
  secondEigenvalue : ℝ
  rayleigh_orthog :
    ∀ v : H2ZeroNd n Ω,
      bFormH2Nd Ω kind v firstEigenfunction = 0 →
      secondEigenvalue * bFormH2Nd Ω kind v v ≤ aFormH2Nd Ω v v


/-- **Universal Planar Buckling Eigenvalue Ratio Upper Bound (`< 991 / 500`)**:
Every bounded planar domain `Ω ⊆ ℝ × ℝ` equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .buckling Ω` over `H2Zero Ω` satisfies `0 < sys.firstEigenvalue` and
`sys.secondEigenvalue / sys.firstEigenvalue < 991 / 500` (`= 1.982`), improving `2.5` of Hile and
Yeh (1984) and `17 / 8 = 2.125` of `AllDimensions.lean`. -/
def PlanarBucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (ℝ × ℝ)},
    Bornology.IsBounded Ω →
    ∀ (sys : PlanarWeakEigenSystem .buckling Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (991 : ℝ) / 500

/-- Claim asserting `PlanarBucklingEigenvalueRatioBound`. -/
def Claim.planarBucklingEigenvalueRatioBound_proved : Prop :=
  PlanarBucklingEigenvalueRatioBound

/-- **Universal Planar Clamped Plate Eigenvalue Ratio Upper Bound (`< 2501 / 500`)**:
Every bounded planar domain `Ω ⊆ ℝ × ℝ` equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .plate Ω` over `H2Zero Ω` satisfies `0 < sys.firstEigenvalue` and
`sys.secondEigenvalue / sys.firstEigenvalue < 2501 / 500` (`= 5.002`), improving `7.103` of Hile
and Yeh (1984). -/
def PlanarClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (ℝ × ℝ)},
    Bornology.IsBounded Ω →
    ∀ (sys : PlanarWeakEigenSystem .plate Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (2501 : ℝ) / 500

/-- Claim asserting `PlanarClampedPlateEigenvalueRatioBound`. -/
def Claim.planarClampedPlateEigenvalueRatioBound_proved : Prop :=
  PlanarClampedPlateEigenvalueRatioBound

/-- **Universal 3D Buckling Eigenvalue Ratio Upper Bound (`< 16 / 9`)**:
Every bounded domain `Ω ⊆ Eucl 3` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 3 Ω` over `H2ZeroNd 3 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 16 / 9`. -/
def Dim3BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 3)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 3 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (16 : ℝ) / 9

/-- Claim asserting `Dim3BucklingEigenvalueRatioBound`. -/
def Claim.dim3BucklingEigenvalueRatioBound_proved : Prop :=
  Dim3BucklingEigenvalueRatioBound

/-- **Universal 4D Buckling Eigenvalue Ratio Upper Bound (`< 823 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 4` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 4 Ω` over `H2ZeroNd 4 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 823 / 500`. -/
def Dim4BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 4)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 4 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (823 : ℝ) / 500

/-- Claim asserting `Dim4BucklingEigenvalueRatioBound`. -/
def Claim.dim4BucklingEigenvalueRatioBound_proved : Prop :=
  Dim4BucklingEigenvalueRatioBound

/-- **Universal 5D Buckling Eigenvalue Ratio Upper Bound (`< 777 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 5` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 5 Ω` over `H2ZeroNd 5 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 777 / 500`. -/
def Dim5BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 5)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 5 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (777 : ℝ) / 500

/-- Claim asserting `Dim5BucklingEigenvalueRatioBound`. -/
def Claim.dim5BucklingEigenvalueRatioBound_proved : Prop :=
  Dim5BucklingEigenvalueRatioBound

/-- **Universal 6D Buckling Eigenvalue Ratio Upper Bound (`< 743 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 6` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 6 Ω` over `H2ZeroNd 6 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 743 / 500`. -/
def Dim6BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 6)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 6 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (743 : ℝ) / 500

/-- Claim asserting `Dim6BucklingEigenvalueRatioBound`. -/
def Claim.dim6BucklingEigenvalueRatioBound_proved : Prop :=
  Dim6BucklingEigenvalueRatioBound

/-- **Universal 7D Buckling Eigenvalue Ratio Upper Bound (`< 179 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 7` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 7 Ω` over `H2ZeroNd 7 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 179 / 125`. -/
def Dim7BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 7)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 7 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (179 : ℝ) / 125

/-- Claim asserting `Dim7BucklingEigenvalueRatioBound`. -/
def Claim.dim7BucklingEigenvalueRatioBound_proved : Prop :=
  Dim7BucklingEigenvalueRatioBound

/-- **Universal 8D Buckling Eigenvalue Ratio Upper Bound (`< 174 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 8` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 8 Ω` over `H2ZeroNd 8 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 174 / 125`. -/
def Dim8BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 8)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 8 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (174 : ℝ) / 125

/-- Claim asserting `Dim8BucklingEigenvalueRatioBound`. -/
def Claim.dim8BucklingEigenvalueRatioBound_proved : Prop :=
  Dim8BucklingEigenvalueRatioBound

/-- **Universal 9D Buckling Eigenvalue Ratio Upper Bound (`< 1357 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 9` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 9 Ω` over `H2ZeroNd 9 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 1357 / 1000`. -/
def Dim9BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 9)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 9 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (1357 : ℝ) / 1000

/-- Claim asserting `Dim9BucklingEigenvalueRatioBound`. -/
def Claim.dim9BucklingEigenvalueRatioBound_proved : Prop :=
  Dim9BucklingEigenvalueRatioBound

/-- **Universal 10D Buckling Eigenvalue Ratio Upper Bound (`< 166 / 125`)**:
Every bounded domain `Ω ⊆ Eucl 10` equipped with a weak spectral system
`sys : WeakEigenSystemNd .buckling 10 Ω` over `H2ZeroNd 10 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 166 / 125`. -/
def Dim10BucklingEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 10)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .buckling 10 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (166 : ℝ) / 125

/-- Claim asserting `Dim10BucklingEigenvalueRatioBound`. -/
def Claim.dim10BucklingEigenvalueRatioBound_proved : Prop :=
  Dim10BucklingEigenvalueRatioBound

/-- **Universal 3D Clamped Plate Eigenvalue Ratio Upper Bound (`< 3631 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 3` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 3 Ω` over `H2ZeroNd 3 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 3631 / 1000`. -/
def Dim3ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 3)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 3 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (3631 : ℝ) / 1000

/-- Claim asserting `Dim3ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim3ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim3ClampedPlateEigenvalueRatioBound

/-- **Universal 4D Clamped Plate Eigenvalue Ratio Upper Bound (`< 74 / 25`)**:
Every bounded domain `Ω ⊆ Eucl 4` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 4 Ω` over `H2ZeroNd 4 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 74 / 25`. -/
def Dim4ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 4)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 4 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (74 : ℝ) / 25

/-- Claim asserting `Dim4ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim4ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim4ClampedPlateEigenvalueRatioBound

/-- **Universal 5D Clamped Plate Eigenvalue Ratio Upper Bound (`< 641 / 250`)**:
Every bounded domain `Ω ⊆ Eucl 5` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 5 Ω` over `H2ZeroNd 5 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 641 / 250`. -/
def Dim5ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 5)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 5 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (641 : ℝ) / 250

/-- Claim asserting `Dim5ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim5ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim5ClampedPlateEigenvalueRatioBound

/-- **Universal 6D Clamped Plate Eigenvalue Ratio Upper Bound (`< 23 / 10`)**:
Every bounded domain `Ω ⊆ Eucl 6` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 6 Ω` over `H2ZeroNd 6 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 23 / 10`. -/
def Dim6ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 6)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 6 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (23 : ℝ) / 10

/-- Claim asserting `Dim6ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim6ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim6ClampedPlateEigenvalueRatioBound

/-- **Universal 7D Clamped Plate Eigenvalue Ratio Upper Bound (`< 53 / 25`)**:
Every bounded domain `Ω ⊆ Eucl 7` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 7 Ω` over `H2ZeroNd 7 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 53 / 25`. -/
def Dim7ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 7)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 7 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (53 : ℝ) / 25

/-- Claim asserting `Dim7ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim7ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim7ClampedPlateEigenvalueRatioBound

/-- **Universal 8D Clamped Plate Eigenvalue Ratio Upper Bound (`< 989 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 8` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 8 Ω` over `H2ZeroNd 8 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 989 / 500`. -/
def Dim8ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 8)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 8 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (989 : ℝ) / 500

/-- Claim asserting `Dim8ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim8ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim8ClampedPlateEigenvalueRatioBound

/-- **Universal 9D Clamped Plate Eigenvalue Ratio Upper Bound (`< 1869 / 1000`)**:
Every bounded domain `Ω ⊆ Eucl 9` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 9 Ω` over `H2ZeroNd 9 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 1869 / 1000`. -/
def Dim9ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 9)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 9 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (1869 : ℝ) / 1000

/-- Claim asserting `Dim9ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim9ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim9ClampedPlateEigenvalueRatioBound

/-- **Universal 10D Clamped Plate Eigenvalue Ratio Upper Bound (`< 897 / 500`)**:
Every bounded domain `Ω ⊆ Eucl 10` equipped with a weak spectral system
`sys : WeakEigenSystemNd .plate 10 Ω` over `H2ZeroNd 10 Ω` satisfies `0 < sys.firstEigenvalue`
and `sys.secondEigenvalue / sys.firstEigenvalue < 897 / 500`. -/
def Dim10ClampedPlateEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set (Eucl 10)},
    Bornology.IsBounded Ω →
    ∀ (sys : WeakEigenSystemNd .plate 10 Ω),
      0 < sys.firstEigenvalue ∧
        sys.secondEigenvalue / sys.firstEigenvalue < (897 : ℝ) / 500

/-- Claim asserting `Dim10ClampedPlateEigenvalueRatioBound`. -/
def Claim.dim10ClampedPlateEigenvalueRatioBound_proved : Prop :=
  Dim10ClampedPlateEigenvalueRatioBound

end TruthMines.Results.BucklingPlateRatio
