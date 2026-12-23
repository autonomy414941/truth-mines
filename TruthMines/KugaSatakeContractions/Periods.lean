module

public import TruthMines.KugaSatakeContractions.Realization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Module.Rat

/-!
# Periods of K3 type and weight-one Hodge maps

A positive ordered orthonormal frame with negative definite orthogonal
complement describes a polarized Hodge structure of K3 type. The complex
structure on the real extension of the even algebra is left multiplication by
the oriented Clifford volume. Rational maps of weight one are required to
intertwine these actual complex structures after extension of scalars.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

/-- Ordered orthonormal basis of an oriented positive plane. -/
structure Frame (q : QuadraticForm ℝ U) where
  x : U
  y : U
  first : q x = 1
  second : q y = 1
  perp : QuadraticMap.polar q x y = 0

namespace Frame

/-- Transport both basis vectors by a real isometry. -/
def push (P : Frame q) (g : q.IsometryEquiv r) : Frame r where
  x := g P.x
  y := g P.y
  first := (g.map_app _).trans P.first
  second := (g.map_app _).trans P.second
  perp := by
    rw [QuadraticMap.polar, ← map_add, g.map_app, g.map_app, g.map_app]
    exact P.perp

/-- The even element giving the weight-one complex structure. -/
def volume (P : Frame q) : even q := (even.ι q).bilin P.x P.y

theorem anticommuting (P : Frame q) : (even.ι q).bilin P.y P.x = -P.volume := by
  apply Subtype.ext
  change ι q P.y * ι q P.x = -(ι q P.x * ι q P.y)
  have h := ι_mul_ι_add_swap (Q := q) P.x P.y
  rw [P.perp, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem volume_square (P : Frame q) : P.volume * P.volume = -1 := by
  have h := (even.ι q).contract_mid P.x P.y P.x
  rw [P.anticommuting, mul_neg, P.second, one_smul, EvenHom.contract, P.first, map_one] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The Kuga–Satake complex structure. -/
def J (P : Frame q) : Module.End ℝ (even q) := LinearMap.mulLeft ℝ P.volume

@[simp] theorem J_apply (P : Frame q) (c : even q) : P.J c = P.volume * c := rfl

theorem J_square (P : Frame q) (c : even q) : P.J (P.J c) = -c := by
  rw [J_apply, J_apply, ← mul_assoc, volume_square, neg_one_mul]

theorem volume_push (P : Frame q) (g : q.IsometryEquiv r) :
    Spin.evenEquiv g P.volume = (P.push g).volume :=
  Spin.evenEquiv_ι g P.x P.y

end Frame

end KS

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Frame

/-- Polarization condition for the real K3 period plane. -/
def NegativeComplement (P : Frame q) : Prop :=
  ∀ z : U, z ≠ 0 → QuadraticMap.polar q P.x z = 0 →
    QuadraticMap.polar q P.y z = 0 → q z < 0

/-- The isometric parametrization of the oriented positive plane. -/
def plane (P : Frame q) : (ℝ × ℝ) →ₗ[ℝ] U where
  toFun w := w.1 • P.x + w.2 • P.y
  map_add' v w := by simp [add_smul]; module
  map_smul' c v := by simp [mul_smul, smul_add]

theorem plane_value (P : Frame q) (w : ℝ × ℝ) :
    q (P.plane w) = w.1 ^ 2 + w.2 ^ 2 := by
  change q (w.1 • P.x + w.2 • P.y) = _
  rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, P.first, P.second, P.perp]
  simp [sq]

end Frame

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Rational morphism checked against the Kuga–Satake complex structures. -/
structure HodgeHom (P : Frame (realForm q)) (T : Frame (realForm r)) where
  rational : even q →ₗ[ℚ] even r
  realMap : even (realForm q) →ₗ[ℝ] even (realForm r)
  agrees : ∀ c : even q, realMap (realize q c) = realize r (rational c)
  intertwines : ∀ c, realMap (P.J c) = T.J (realMap c)

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Complex structure directly on the scalar extension of the rational space. -/
def complexStructure (P : Frame (realForm q)) : Module.End ℝ (ℝ ⊗[ℚ] even q) :=
  (scalarEquiv q).symm.toLinearMap.comp (P.J.comp (scalarEquiv q).toLinearMap)

@[simp] theorem scalarEquiv_complex (P : Frame (realForm q)) (v : ℝ ⊗[ℚ] even q) :
    scalarEquiv q (complexStructure P v) = P.J (scalarEquiv q v) :=
  (scalarEquiv q).apply_symm_apply _

theorem complexStructure_square (P : Frame (realForm q)) (v : ℝ ⊗[ℚ] even q) :
    complexStructure P (complexStructure P v) = -v := by
  apply (scalarEquiv q).injective
  rw [scalarEquiv_complex, scalarEquiv_complex, P.J_square, map_neg]

theorem HodgeHom.compatible (f : HodgeHom P T) (v : ℝ ⊗[ℚ] even q) :
    scalarEquiv r (f.rational.baseChange ℝ v) = f.realMap (scalarEquiv q v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    change scalarMap r (a ⊗ₜ[ℚ] f.rational x) = f.realMap (scalarMap q (a ⊗ₜ[ℚ] x))
    rw [scalarMap_tmul, scalarMap_tmul, map_smul, f.agrees]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- The rational linear map itself satisfies the Hodge morphism condition. -/
theorem HodgeHom.commutes_complex (f : HodgeHom P T) (v : ℝ ⊗[ℚ] even q) :
    f.rational.baseChange ℝ (complexStructure P v) =
      complexStructure T (f.rational.baseChange ℝ v) := by
  apply (scalarEquiv r).injective
  rw [f.compatible, scalarEquiv_complex, f.intertwines, scalarEquiv_complex, f.compatible]

end KS

end TruthMines.KugaSatakeContractions
