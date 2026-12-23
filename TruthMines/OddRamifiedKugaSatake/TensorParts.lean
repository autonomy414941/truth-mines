module

public import TruthMines.OddRamifiedKugaSatake.Coefficients
public import TruthMines.OddRamifiedKugaSatake.Parts

/-!
# The two rational parts of the prescribed Kuga–Satake tensor

The variable vector and the auxiliary vector are both transformed.
The resulting coefficients are explicit rational combinations of
the standard tensors of the changed form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open CliffordAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The two vector variables in the standard tensor, at fixed input c. -/
def sandwich (q : QuadraticForm K W) (c : even q) : W →ₗ[K] W →ₗ[K] even q :=
  LinearMap.mk₂ K (fun e x => kappa q e x c)
    (fun a b x => by
      apply Subtype.ext
      simp [mul_add])
    (fun t a x => by
      apply Subtype.ext
      simp)
    (fun a x y => by simp)
    (fun t a x => by simp)

@[simp] theorem sandwich_apply (q : QuadraticForm K W) (c : even q) (e x : W) :
    sandwich q c e x = kappa q e x c := rfl

end Spin

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

/-- The constant part in the two vector variables. -/
def tensorZero (r : QuadraticForm ℚ V) (e x : V) : Module.End ℚ (even r) :=
  (1 / 2 : ℚ) • Spin.kappa r e x + (1 / 4 : ℚ) • Spin.kappa r (act V e) x +
  (1 / 4 : ℚ) • Spin.kappa r e (act V x) + (1 / 4 : ℚ) • Spin.kappa r (act V e) (act V x)

/-- The coefficient of √2 in the two vector variables. -/
def tensorOne (r : QuadraticForm ℚ V) (e x : V) : Module.End ℚ (even r) :=
  (1 / 4 : ℚ) • Spin.kappa r e x - (1 / 8 : ℚ) • Spin.kappa r (act V e) (act V x)

theorem tensorZero_apply (r : QuadraticForm ℚ V) (e x : V) (c : even r) :
    tensorZero r e x c = evenPart (1 / 2) (1 / 4) (Spin.sandwich r c) e x := by
  simp only [tensorZero, evenPart, LinearMap.add_apply, LinearMap.smul_apply, Spin.sandwich_apply]
  norm_num

theorem tensorOne_apply (r : QuadraticForm ℚ V) (e x : V) (c : even r) :
    tensorOne r e x c = oddPart (1 / 4) (Spin.sandwich r c) e x := by
  simp only [tensorOne, oddPart, LinearMap.sub_apply, LinearMap.smul_apply, Spin.sandwich_apply]
  norm_num

/-- The standard tensor in the two conjugate real coordinates. -/
def realTensor (r : QuadraticForm ℚ V) {N : ℚ} (w : Weights.Forward N) (e x : V) :
    Module.End ℝ (even (realForm r)) :=
  Spin.kappa (realForm r) (scale V w (inc e)) (scale V w (inc x))

theorem tensor_parts (r : QuadraticForm ℚ V) (e x : V) :
    Parts (realTensor r Weights.principal e x)
      (realTensor r Weights.principal.conjugate e x) (tensorZero r e x) (tensorOne r e x) := by
  intro c
  let B := Spin.sandwich r c
  let D := Spin.sandwich (realForm r) (realize r c)
  have h (u v : V) : D (inc u) (inc v) = realize r (B u v) :=
    (realize_kappa r u v c).symm
  rw [tensorZero_apply, tensorOne_apply]
  refine ⟨expand_bilinear Weights.principal B D h e x, ?_⟩
  have he := expand_bilinear Weights.principal.conjugate B D h e x
  rw [oddPart_neg, map_neg, smul_neg, ← sub_eq_add_neg] at he
  exact he

end KS

end TruthMines.OddRamifiedKugaSatake
