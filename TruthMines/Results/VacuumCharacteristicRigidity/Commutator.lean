module
public import TruthMines.Results.VacuumCharacteristicRigidity.FrameCurvature
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # A scalar commutator on the two characteristic families -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

namespace Frame
open VectorField
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : M → ℝ} {p : M} (B : Frame g D r p)

/-- Scalar commutator, by Jacobi on U, V, fV. The two first
derivatives are identified on a neighborhood of the point. -/
theorem commute {f a e : M → ℝ}
    (hfs : ∀ᶠ x in 𝓝 p, ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ f x)
    (ha : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) a p)
    (he : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) e p)
    (ea : ∀ᶠ y in 𝓝 p, mvfderiv I₄ f y (B.E 0 y) = a y)
    (ee : ∀ᶠ y in 𝓝 p, mvfderiv I₄ f y (B.E 1 y) = e y) :
    B.rate 0 e - B.rate 1 a =
      mvfderiv I₄ f p (mlieBracket I₄ (B.E 0) (B.E 1) p) := by
  have h (i : Fin 4) := (B.smooth i).contMDiffAt (B.op.mem_nhds B.mem)
  have hf : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ f p := hfs.self_of_nhds
  have hd := hf.mdifferentiableAt (by simp)
  have near : ∀ᶠ x in 𝓝 p, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f x := by
    filter_upwards [hfs] with x hx
    exact hx.mdifferentiableAt (by simp)
  have v : mlieBracket I₄ (B.E 1) (f • B.E 1) =ᶠ[𝓝 p] e • B.E 1 := by
    filter_upwards [B.op.mem_nhds B.mem,near,ee] with y hy dy ey
    have h1 := ((B.smooth 1).contMDiffAt (B.op.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [mlieBracket_smul_right dy h1,mlieBracket_self,ey]
    simp
  have u : mlieBracket I₄ (B.E 0) (f • B.E 1) =ᶠ[𝓝 p]
      a • B.E 1 + f • mlieBracket I₄ (B.E 0) (B.E 1) := by
    filter_upwards [B.op.mem_nhds B.mem,near,ea] with y hy dy ay
    have h1 := ((B.smooth 1).contMDiffAt (B.op.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [mlieBracket_smul_right dy h1,ay]
    rfl
  have : IsManifold I₄ (minSmoothness ℝ 2) M := by simp; infer_instance
  have : IsManifold I₄ (minSmoothness ℝ 3) M := by simp; infer_instance
  have : IsManifold I₄ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)+1) M := by simp; infer_instance
  have hbr := ((h 0).mlieBracket_vectorField (h 1) (m := 1) (by simp)).mdifferentiableAt
    (by simp)
  have hj := leibniz_identity_mlieBracket_apply (I := I₄)
    ((h 0).of_le (by simp)) ((h 1).of_le (by simp))
    ((ContMDiffAt.smul_section (s := B.E 1) hf (h 1)).of_le (by simp))
  have hv := Filter.EventuallyEq.mlieBracket_vectorField_eq
    (Filter.EventuallyEq.rfl (f := B.E 0)) v
  have hu := Filter.EventuallyEq.mlieBracket_vectorField_eq
    (Filter.EventuallyEq.rfl (f := B.E 1)) u
  rw [hv,hu,mlieBracket_smul_right he (B.md 1),mlieBracket_smul_right hd (B.md 1),
    mlieBracket_add_right (ha.smul_section (B.md 1)) (hd.smul_section hbr),
    mlieBracket_smul_right ha (B.md 1),mlieBracket_self,mlieBracket_smul_right hd hbr,
    mlieBracket_swap_apply (V := mlieBracket I₄ (B.E 0) (B.E 1)), ee.self_of_nhds] at hj
  have hh := congrArg (B.basis.coord 1) hj
  simp only [map_add,map_smul,map_neg,Pi.zero_apply,smul_zero,add_zero,
    B.coord_E,ite_true,smul_eq_mul,mul_one] at hh
  unfold rate
  linear_combination hh

theorem commutator (ht : D.torsion = 0) (f : M → ℝ) :
    mvfderiv I₄ f p (mlieBracket I₄ (B.E 0) (B.E 1) p) =
      (1+B.val.κ)*B.rate 0 f + 4*(B.val.p*B.rate 2 f + B.val.q*B.rate 3 f) := by
  rw [B.bracket ht]
  simp [Fin.sum_univ_four,Spin.Γ,rate]
  ring

end Frame

end TruthMines.Results.VacuumCharacteristicRigidity
