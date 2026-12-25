module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.SplittingField.Construction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.SplitModel

/-!
# The Mordell–Weil theorem over number fields

For every elliptic curve `E` given by a Weierstrass equation over a number field `K`, the group
`E(K)` of `K`-rational points (Mathlib's affine nonsingular points together with the point at
infinity) is finitely generated.

After completing the square, the two-division cubic splits over its splitting field `L`, which is
again a number field; over `L` the curve is a split model, for which the complete `2`-descent and
the naive-height descent give finite generation (`IsSplitModel.fg`). Finally `E(K)` embeds into
`E(L)` and subgroups of finitely generated abelian groups are finitely generated.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, Theorem VIII.6.7.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- A group that injects into a finitely generated abelian group is finitely generated. -/
lemma addGroup_fg_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] [AddGroup.FG B]
    (f : A →+ B) (hf : Function.Injective f) : AddGroup.FG A := by
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Finite ℤ A := Module.Finite.of_injective f.toIntLinearMap hf
  exact Module.Finite.iff_addGroup_fg.mp this

section TwoDivision

variable {F : Type*} [Field F]

/-- The two-division cubic `x³ + a₂x² + a₄x + a₆` of a curve with `a₁ = a₃ = 0`. -/
def twoDivisionCubic (W : WeierstrassCurve F) : Cubic F := ⟨1, W.a₂, W.a₄, W.a₆⟩

lemma Δ_eq_discr_twoDivisionCubic (W : WeierstrassCurve F) [W.IsCharNeTwoNF] :
    W.Δ = 16 * (twoDivisionCubic W).discr := by
  have h₁ : W.a₁ = 0 := IsCharNeTwoNF.a₁
  have h₃ : W.a₃ = 0 := IsCharNeTwoNF.a₃
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, h₁, h₃, Cubic.discr, twoDivisionCubic]
  ring

end TwoDivision

variable {K : Type*} [Field K] [NumberField K]

/-- Over the splitting field of its two-division cubic, an elliptic curve with `a₁ = a₃ = 0`
is a split model. -/
theorem exists_isSplitModel_baseChange (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsCharNeTwoNF] :
    ∃ e₁ e₂ e₃ : (twoDivisionCubic W).toPoly.SplittingField,
      IsSplitModel (W.baseChange (twoDivisionCubic W).toPoly.SplittingField) e₁ e₂ e₃ := by
  set P := twoDivisionCubic W with hPdef
  set L := P.toPoly.SplittingField
  have ha : P.a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, h3⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := algebraMap K L) ha).mp (SplittingField.splits P.toPoly)
  have hdisc : P.discr ≠ 0 := by
    intro h0
    apply (W.isUnit_Δ).ne_zero
    rw [Δ_eq_discr_twoDivisionCubic, ← hPdef, h0, mul_zero]
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hdisc
  have hb := Cubic.b_eq_three_roots ha h3
  have hc := Cubic.c_eq_three_roots ha h3
  have hd := Cubic.d_eq_three_roots ha h3
  have hPa : P.a = 1 := rfl
  rw [hPa, map_one, one_mul] at hb hc hd
  have h₁ : W.a₁ = 0 := IsCharNeTwoNF.a₁
  have h₃ : W.a₃ = 0 := IsCharNeTwoNF.a₃
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_, hxy, hxz, hyz⟩
  · change algebraMap K L W.a₁ = 0
    rw [h₁, map_zero]
  · change algebraMap K L W.a₃ = 0
    rw [h₃, map_zero]
  · exact hb
  · exact hc
  · exact hd

/-- **The Mordell–Weil theorem.** For an elliptic curve `W` over a number field `K`, the group of
`K`-rational points is finitely generated. -/
theorem mordellWeil [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    AddGroup.FG W.toAffine.Point := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  set C := W.toCharNeTwoNF
  suffices h : AddGroup.FG (C • W).toAffine.Point from
    AddGroup.fg_of_surjective (f := (variableChangePointEquiv C W).toAddMonoidHom)
      (variableChangePointEquiv C W).surjective
  set W₀ := C • W
  set L := (twoDivisionCubic W₀).toPoly.SplittingField
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨e₁, e₂, e₃, hsplit⟩ := exists_isSplitModel_baseChange W₀
  have : AddGroup.FG (W₀.baseChange L).toAffine.Point := hsplit.fg
  exact addGroup_fg_of_injective (baseChangePointHom L W₀) (baseChangePointHom_injective L W₀)

end TruthMines.Core.NumberTheory.EllipticArithmetic
