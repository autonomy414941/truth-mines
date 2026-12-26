module
public import TruthMines.Results.VacuumCharacteristicRigidity.VacuumEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Measuring the observer in the scaled null frame -/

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
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}

namespace Frame

variable {r : M → ℝ} (B : Frame g D r p)

theorem quad (x : TangentSpace I₄ p) :
    g.form p x x = r p^2 * (-4*B.basis.coord 0 x * B.basis.coord 1 x +
      B.basis.coord 2 x ^ 2 + B.basis.coord 3 x ^ 2) := by
  have h := B.basis.sum_repr x
  conv_lhs => rw [← h]
  simp [Fin.sum_univ_four,B.basis_eq,B.inner,nullGram,Module.Basis.coord_apply]
  ring

theorem norm_scaled (hp : 0 < r p) (x : TangentSpace I₄ p) :
    g.form p x x = -4 * B.basis.coord 0 (r p • x) * B.basis.coord 1 (r p • x) +
      B.basis.coord 2 (r p • x) ^ 2 + B.basis.coord 3 (r p • x) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [← B.quad]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

end Frame

/-- Coordinates of r D_{Eᵢ}T, with E₀ and E₁ scaled by r. -/
def Spin.observerRow (s : Spin ℝ) (i t : Fin 4) :=
  (s.Γ 1 i 0 t + s.Γ 1 i 1 t)/2 -
    nullGram 0 i / 4 * ((if (0:Fin 4) = t then (1:ℝ) else 0) + if (1:Fin 4) = t then 1 else 0)

namespace Calibrated

variable {B : Frame g D A.r p} (C : Calibrated g D T A ε p B)
  (P : NullPair g T A S) (hp : p ∈ S) (pr : 0 < A.r p)
  (hT : MDifferentiableAt I₄ (I₄).tangent (T% T) p)

include C P hp pr in
theorem r_derivative (i : Fin 4) :
    mvfderiv I₄ A.r p (B.E i p) = A.r p * (nullGram 0 i/2) := by
  rw [(P.r_rate hp _).2]
  have h := B.inner 0 i
  rw [C.out.self_of_nhds,Marking.out,map_smul,smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ pr.ne'
  linarith only [h]

include C P hp pr hT in
theorem scaled_derivative (i : Fin 4) :
    A.r p • D T p (B.E i p) =
      (1/2:ℝ) • (D (B.E 0) p (B.E i p) + D (B.E 1) p (B.E i p)) -
      (nullGram 0 i/4) • (B.E 0 p + B.E 1 p) := by
  let U : Fld := B.E 0 + B.E 1
  have md : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.r p := (P.r_rate hp (B.E i p)).1
  have mc : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (fun _ : M => (1/2:ℝ)) p :=
    mdifferentiableAt_const
  have mU : MDifferentiableAt I₄ (I₄).tangent (T% U) p := mdifferentiableAt_add_section (B.md 0) (B.md 1)
  have hc := D.isCovariantDerivativeOnUniv
  have h := hc.congr_of_eventuallyEq (md.smul_section hT) (mc.smul_section mU)
    univ_mem C.observer
  rw [hc.leibniz hT md,hc.leibniz mU mc,mvfderiv_const,show
      D U p = D (B.E 0) p + D (B.E 1) p from hc.add (B.md 0) (B.md 1)] at h
  have hu := DFunLike.congr_fun h (B.E i p)
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,zero_apply,zero_smul,
    add_zero] at hu
  rw [C.r_derivative P hp pr i,mul_comm (A.r p),mul_smul,
    C.observer.self_of_nhds] at hu
  rw [eq_sub_iff_add_eq.mpr hu]
  module

include C P hp pr hT in
theorem observer_coord (i t : Fin 4) :
    B.basis.coord t (A.r p • D T p (B.E i p)) = B.val.observerRow i t := by
  rw [C.scaled_derivative P hp pr hT i]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,B.coord_D,B.coord_E,Spin.observerRow]
  ring

end Calibrated

end TruthMines.Results.VacuumCharacteristicRigidity
