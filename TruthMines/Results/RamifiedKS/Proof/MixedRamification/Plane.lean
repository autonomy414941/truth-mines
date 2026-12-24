module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.RealPolar
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.RealSpin

/-!
# Complex structures over all real multiplication periods

For a chosen ordered orthonormal pair the product squares to minus one
in the realification of the weight-one space. We compare the two actual
complex structures after the positive change of normalization.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

/-- Ordered orthonormal pair spanning a positive oriented plane. -/
structure UnitPlane (q : QuadraticForm ℚ V) (x y : ℝ ⊗[ℚ] V) : Prop where
  first : q.baseChange ℝ x = 1
  second : q.baseChange ℝ y = 1
  perpendicular : (q.baseChange ℝ).polarBilin x y = 0

variable {x y : ℝ ⊗[ℚ] V}

theorem UnitPlane.square (h : UnitPlane q x y) :
    realPair q x y * realPair q x y = -1 := by
  apply realize_injective q
  rw [map_mul, realize_pair, map_neg, map_one]
  have hx : ι (q.baseChange ℝ) x * ι (q.baseChange ℝ) x = 1 := by
    rw [ι_sq_scalar, h.first, map_one]
  have hy : ι (q.baseChange ℝ) y * ι (q.baseChange ℝ) y = 1 := by
    rw [ι_sq_scalar, h.second, map_one]
  have ha : ι (q.baseChange ℝ) y * ι (q.baseChange ℝ) x =
      -(ι (q.baseChange ℝ) x * ι (q.baseChange ℝ) y) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, ι_mul_ι_add_swap,
      show QuadraticMap.polar (q.baseChange ℝ) x y = 0 from h.perpendicular, map_zero]
  rw [mul_assoc, ← mul_assoc (ι _ y) (ι _ x), ha, neg_mul, mul_neg,
    mul_assoc, hy, mul_one, hx]

/-- The Kuga–Satake complex structure is left multiplication by the
ordered product of the oriented orthonormal pair. -/
def rotation (q : QuadraticForm ℚ V) (x y : ℝ ⊗[ℚ] V) :
    Module.End ℝ (ℝ ⊗[ℚ] H q) := LinearMap.mulLeft ℝ (realPair q x y)

theorem UnitPlane.complex_structure (h : UnitPlane q x y) (u : ℝ ⊗[ℚ] H q) :
    rotation q x y (rotation q x y u) = -u := by
  rw [rotation, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, h.square]
  exact neg_one_mul u

theorem UnitPlane.change (h : UnitPlane q x y) (e : Change q r D C d) {c : ℝ}
    (hc : 0 < c) (hx : C.baseChange ℝ x = c • x) (hy : C.baseChange ℝ y = c • y) :
    UnitPlane r (Real.sqrt c • x) (Real.sqrt c • y) := by
  have hp := e.real_polar x y
  rw [hx, map_smul, LinearMap.smul_apply, h.perpendicular] at hp
  constructor
  · rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, Real.sq_sqrt hc.le, e.real_scale hx, h.first]
  · rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, Real.sq_sqrt hc.le, e.real_scale hy, h.second]
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← sq, Real.sq_sqrt hc.le, hp]

/-- The Hodge homomorphism condition on a rational map of weight one. -/
def PreservesComplex (q r : QuadraticForm ℚ V) (x y z t : ℝ ⊗[ℚ] V)
    (f : H q →ₗ[ℚ] H r) : Prop :=
  ∀ u, f.baseChange ℝ (rotation q x y u) = rotation r z t (f.baseChange ℝ u)

theorem Intertwines.complex {f : H q →ₗ[ℚ] H r} (h : Intertwines q r D C d f)
    {t c : ℝ} (hd : d ≠ 0) (ht : t ^ 2 = (d : ℝ))
    (hx : D.baseChange ℝ x = t • x) (hy : D.baseChange ℝ y = t • y)
    (hc : C.baseChange ℝ x = c • x) (hpos : 0 < c) :
    PreservesComplex q r x y (Real.sqrt c • x) (Real.sqrt c • y) f := by
  intro u
  rw [rotation, rotation, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, h.eigen hd ht hx hy hc,
    map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← sq, Real.sq_sqrt hpos.le, smul_mul_assoc]

end KS

end

end TruthMines.MixedRamification
