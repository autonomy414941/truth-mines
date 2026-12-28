module
public import TruthMines.Results.VacuumCharacteristicRigidity.FrameAlgebra
public import TruthMines.Results.VacuumCharacteristicRigidity.FrameRate
public import TruthMines.Core.Geometry.Lorentzian.ConnectionCoefficients
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Curvature coefficients and the vacuum contractions in a moving frame -/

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
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : M → ℝ} {p : M} (B : Frame g D r p)
variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ricciTensor D hs ht p = 0)

theorem md (i : Fin 4) : MDifferentiableAt I₄ (I₄).tangent (T% (B.E i)) p :=
  ((B.smooth i).contMDiffAt (B.op.mem_nhds B.mem)).mdifferentiableAt (by simp)

theorem expand (i j : Fin 4) :
    D (B.E j) p (B.E i p) = ∑ t, (B.val.Γ 1 i j t) • B.E t p :=
  (B.connection i j).self_of_nhds

theorem coord_E (t i : Fin 4) :
    B.basis.coord t (B.E i p) = if i = t then 1 else 0 := by
  simp [← B.basis_eq, Module.Basis.coord_apply, Finsupp.single_apply]

theorem coord_D (i j t : Fin 4) :
    B.basis.coord t (D (B.E j) p (B.E i p)) = B.val.Γ 1 i j t := by
  rw [B.expand]
  simp [map_sum, map_smul, B.coord_E]

include hs in
private theorem iterated (i j k t : Fin 4) :
    B.basis.coord t (D (along D (B.E j) (B.E k)) p (B.E i p)) =
    (B.jet i).Γ 0 j k t + ∑ b, B.val.Γ 1 j k b * B.val.Γ 1 i b t := by
  have hZ := covAction_mdifferentiable D B.op (hs _ B.op) B.mem (B.E k) (B.smooth k)
  have h := ConnectionCoefficients.differentiate_coefficients D (B.E i p)
    (along D (B.E j) (B.E k)) B.E (fun t y => (B.c.map (fun f => f y)).Γ 1 j k t)
    (hZ.clm_bundle_apply (B.md j)) B.md (fun t => (B.dir i j k t).1)
    (B.connection j k)
  rw [h,map_sum]
  have he (b : Fin 4) := (B.dir i j k b).2
  simp only [map_add,map_smul,he,B.coord_E,B.coord_D,smul_eq_mul,Finset.sum_add_distrib]
  simp [val,add_comm]

include ht in
theorem bracket (i j : Fin 4) :
    VectorField.mlieBracket I₄ (B.E i) (B.E j) p =
      ∑ b, (B.val.Γ 1 i j b - B.val.Γ 1 j i b) • B.E b p := by
  rw [← D.torsion_eq_zero_iff.mp ht (B.md i) (B.md j), B.expand, B.expand]
  simp only [sub_smul, Finset.sum_sub_distrib]

theorem coeff (i j k t : Fin 4) :
    B.basis.coord t (curvatureTensor D hs ht p (B.E i p) (B.E j p) (B.E k p)) =
      B.val.component B.jet i j k t := by
  rw [curvatureTensor_apply D hs ht B.op B.mem _ _ _ (B.smooth i) (B.smooth j) (B.smooth k)]
  change B.basis.coord t (D (along D (B.E j) (B.E k)) p (B.E i p) -
    D (along D (B.E i) (B.E k)) p (B.E j p) -
    D (B.E k) p (VectorField.mlieBracket I₄ (B.E i) (B.E j) p)) = _
  rw [map_sub,map_sub,B.iterated hs,B.iterated hs,B.bracket ht]
  simp only [map_sum,map_smul,B.coord_D,smul_eq_mul,Spin.component,Finset.sum_sub_distrib]
  ring

include hr in
theorem contraction_zero (i j : Fin 4) : B.val.contraction B.jet i j = 0 := by
  have h : ricciTensor D hs ht p (B.E j p) (B.E i p) = 0 := by rw [hr]; rfl
  change LinearMap.trace ℝ (TangentSpace I₄ p)
    (((curvatureTensor D hs ht p).flip (B.E i p)).flip (B.E j p)).toLinearMap = 0 at h
  rw [LinearMap.trace_eq_matrix_trace ℝ B.basis] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [← B.coeff hs ht]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,B.basis_eq]
  rfl

theorem inner (i j : Fin 4) : g.form p (B.E i p) (B.E j p) = r p ^ 2 * nullGram i j :=
  (B.gram i j).self_of_nhds

theorem null_coord₀ (x : TangentSpace I₄ p) :
    g.form p x (B.E 1 p) = (-2 * r p ^ 2) * B.basis.coord 0 x := by
  conv_lhs => arg 1; rw [← B.basis.sum_repr x]
  simp [Fin.sum_univ_four,B.basis_eq,B.inner,nullGram,Module.Basis.coord_apply]
  ring

theorem null_coord₁ (x : TangentSpace I₄ p) :
    g.form p x (B.E 0 p) = (-2 * r p ^ 2) * B.basis.coord 1 x := by
  conv_lhs => arg 1; rw [← B.basis.sum_repr x]
  simp [Fin.sum_univ_four,B.basis_eq,B.inner,nullGram,Module.Basis.coord_apply]
  ring

include hr hc in
theorem exchange (rp : 0 < r p) (i j : Fin 4) :
    B.val.component B.jet 0 i j 0 = B.val.component B.jet 1 j i 1 := by
  have w := loweredRiemann_isWeylAt g D hs ht hc p hr
  have he := w.exchange_pairs (B.E 0 p) (B.E i p) (B.E j p) (B.E 1 p)
  rw [w.alternating_first (B.E j p),loweredRiemann_eval,loweredRiemann_eval,
    curvatureTensor_metric_skew _ D hc hs ht p (B.E 1 p),neg_neg,
    B.null_coord₀,B.null_coord₁,B.coeff hs ht,B.coeff hs ht] at he
  exact mul_left_cancel₀ (by positivity : (-2 * r p ^ 2) ≠ 0) he

include hr hc in
theorem screen_out (rp : 0 < r p) (i j : Fin 4) :
    B.val.screenRic B.jet 0 i j = 0 := by
  have h := B.contraction_zero hs ht hr i j
  rw [Spin.contraction, Fin.sum_univ_four, ← B.exchange hs ht hc hr rp j i] at h
  exact h

include hr hc in
theorem screen_inn (rp : 0 < r p) (i j : Fin 4) :
    B.val.screenRic B.jet 1 i j = 0 := by
  have h := B.contraction_zero hs ht hr i j
  rw [Spin.contraction, Fin.sum_univ_four, B.exchange hs ht hc hr rp i j] at h
  rw [Spin.screenRic,add_comm (B.val.component B.jet 1 i j 1)]
  exact h

end Frame

end TruthMines.Results.VacuumCharacteristicRigidity
