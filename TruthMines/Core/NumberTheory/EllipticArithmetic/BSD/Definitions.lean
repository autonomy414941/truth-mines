module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

/-! # Number-field BSD vocabulary

These definitions use the actual Hasse–Weil Euler product, all-place
Tate–Shafarevich group, canonical regulator and intrinsic adelic volume.
They allow arithmetic and analytic comparison without asserting the open conjecture.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- `L : ℂ → ℂ` is a meromorphic continuation to `ℂ` of Mathlib's Hasse–Weil `L`-series
`W.LSeries` from the Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}` that is
holomorphic (`AnalyticAt ℂ L 1`) at `s = 1`. -/
def HasMeromorphicHasseWeilL {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ AnalyticAt ℂ L 1 ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

/-- **Model-independent arithmetic BSD leading coefficient for `W / F`**:
`(#Ш(W/F) · vol_Tam(W(𝔸_F)) · Reg(W/F)) / (#W(F)_tors)²`,
where `vol_Tam(W(𝔸_F)) = (adelicTamagawaMeasure W Set.univ).toReal` combines the discriminant
factor `|discr F|^{-1/2}`, all real and complex archimedean periods, all nonarchimedean local
Tamagawa numbers `c_v(W/F)`, and all local differential scaling factors relative to `v`-minimal
Weierstrass equations. Here the complex gauge is `|ω ∧ ω̄|` (twice the
period lattice covolume), not an extra factor of two per complex place.
The regulator pairing has diagonal twice the relative canonical height.
`Nat.card` is zero for an infinite group; the finiteness condition is
separate in `StrongBSD`. -/
def bsdLeadingTerm (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : ℝ :=
  ((Nat.card (pointSha F W) : ℝ) *
    (adelicTamagawaMeasure W Set.univ).toReal *
    mordellWeilRegulator W) /
    ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)

/-- **Strong Birch–Swinnerton-Dyer predicate for `W / F`**:
`Ш(W/F)` is finite, and `W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` holomorphic at
`s = 1` that vanishes at `s = 1` to order `r = Module.finrank ℤ W(F)` with leading Taylor
coefficient `meromorphicTrailingCoeffAt L 1 = bsdLeadingTerm F W`. -/
def StrongBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  Finite (pointSha F W) ∧
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) ∧
    meromorphicTrailingCoeffAt L 1 = ((bsdLeadingTerm F W : ℝ) : ℂ)

/-- The leading term is independent of the chosen decidable equality used to form
the Mordell–Weil torsion subgroup. This is its formula with the caller's instance. -/
theorem bsdLeadingTerm_eq_of_decEq (F : IntermediateField ℚ ℂ) [NumberField F]
    [inst : DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    bsdLeadingTerm F W =
      ((Nat.card (pointSha F W) : ℝ) *
        (adelicTamagawaMeasure W Set.univ).toReal *
        mordellWeilRegulator W) /
        ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2) := by
  unfold bsdLeadingTerm
  congr 3
  exact congrArg (fun d : DecidableEq F ↦
    Nat.card (@AddCommGroup.torsion W.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _ W.toAffine d))) (Subsingleton.elim _ inst)

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
