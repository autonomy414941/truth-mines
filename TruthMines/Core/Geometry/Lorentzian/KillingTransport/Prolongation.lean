module

public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.MetricCurvatureSymmetry
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Intrinsic Killing transport

Killing's first-order equation and the curvature commutator imply that
the second covariant derivative of a Killing vector is given by curvature.
The proof differentiates the metric pairing, then uses torsion freeness
and the algebraic curvature symmetries. All derivatives are on Mathlib's
actual tangent bundle of a smooth manifold.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The covariant derivative of `∇ K` on two test fields. -/
def secondCovariant (D : Conn) (K X Y : Field) (p : M) : TangentSpace I₀ p :=
  D (along D Y K) p (X p) - D K p (D Y p (X p))

private theorem secondCovariant_comm (D : Conn) (ht : D.torsion = 0)
    (K X Y : Field) {p : M} (hx : MDiffAt (T% X) p) (hy : MDiffAt (T% Y) p) :
    secondCovariant D K X Y p - secondCovariant D K Y X p =
      curvature D X Y K p := by
  have h := D.torsion_eq_zero_iff.mp ht hx hy
  unfold secondCovariant curvature along
  simp only [Pi.sub_apply]
  rw [← h, map_sub]
  abel

private theorem killing_skew (g : PseudoRiemannianMetric I₀ M)
    (D : Conn) (hc : g.Compatible D) (ht : D.torsion = 0)
    (K : Field) {U : Set M} (hK : CMDiff[U] ∞ (T% K)) (hU : IsOpen U)
    (hk : g.IsIntrinsicKillingOn K U) :
    ∀ p ∈ U, ∀ u v : TangentSpace I₀ p,
      g.form p (D K p u) v + g.form p (D K p v) u = 0 := by
  have md : ∀ p ∈ U, MDiffAt (T% K) p :=
    fun p hp => (hK.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have h := (g.isIntrinsicKillingOn_iff_deformation D hc ht K U md).mp hk
  intro p hp u v
  have eq := DFunLike.congr_fun (DFunLike.congr_fun (h p hp) u) v
  simpa [PseudoRiemannianMetric.deformation] using eq

/-- Differentiating the first-order Killing equation shows that for each
fixed differentiating direction the lowered second covariant derivative is
skew in the remaining two arguments. -/
private theorem second_metric_skew (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (K X Y Z : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K U)
    (_hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    g.form p (secondCovariant D K X Y p) (Z p) =
      -g.form p (secondCovariant D K X Z p) (Y p) := by
  have skew := killing_skew g D hc ht K hK hU hk
  let A := along D Y K
  let B := along D Z K
  have hd := covAction_mdifferentiable D hU (hreg U hU) hp K hK
  have dY := (hY.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dZ := (hZ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dA : MDiffAt (T% A) p := hd.clm_bundle_apply dY
  have dB : MDiffAt (T% B) p := hd.clm_bundle_apply dZ
  have germ : (g.pairField A Z + g.pairField B Y) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact skew q hq (Y q) (Z q)
  have jet := ScalarFirstJet.Same.of_eventually (I := I₀) germ mdifferentiableAt_const
  have z : mvfderiv I₀ (g.pairField A Z + g.pairField B Y) p (X p) = 0 := by
    rw [jet.derivative (X p), mvfderiv_const]
    rfl
  rw [mvfderiv_add (g.pairField_mdifferentiableAt A Z p dA dZ)
    (g.pairField_mdifferentiableAt B Y p dB dY), add_apply] at z
  have z' : mvfderiv I₀ (g.pairField A Z) p (X p) +
      mvfderiv I₀ (g.pairField B Y) p (X p) = 0 := z
  have hAZ := hc p A Z dA dZ (X p)
  have hBY := hc p B Y dB dY (X p)
  change mvfderiv I₀ (g.pairField A Z) p (X p) = _ at hAZ
  change mvfderiv I₀ (g.pairField B Y) p (X p) = _ at hBY
  rw [hAZ, hBY] at z'
  have z₁ := skew p hp (D Z p (X p)) (Y p)
  have z₂ := skew p hp (D Y p (X p)) (Z p)
  change g.form p (D K p (D Z p (X p))) (Y p) + g.form p (A p) (D Z p (X p)) = 0 at z₁
  change g.form p (D K p (D Y p (X p))) (Z p) + g.form p (B p) (D Y p (X p)) = 0 at z₂
  rw [g.symmetric p (D Z p (X p)) (A p), g.symmetric p (D Y p (X p)) (B p)] at z'
  unfold secondCovariant
  change g.form p (D A p (X p) - D K p (D Y p (X p))) (Z p) =
    -g.form p (D B p (X p) - D K p (D Z p (X p))) (Y p)
  simp only [map_sub, sub_apply]
  linarith [z']

private theorem second_pairing (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (K X Y Z : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K U)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    g.form p (secondCovariant D K X Y p -
      curvatureTensor D hreg ht p (X p) (K p) (Y p)) (Z p) = 0 := by
  let R := curvatureTensor D hreg ht p
  let A (X Y : Field) := secondCovariant D K X Y p - R (X p) (K p) (Y p)
  have comm (X Y : Field) (hx : CMDiff[U] ∞ (T% X)) (hy : CMDiff[U] ∞ (T% Y)) :
      A X Y = A Y X := by
    have com := secondCovariant_comm D ht K X Y
      ((hx.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hy.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    rw [← curvatureTensor_apply D hreg ht hU hp X Y K hx hy hK] at com
    have skew : R (Y p) (X p) (K p) = -R (X p) (Y p) (K p) := by
      unfold R
      rw [curvatureTensor_apply D hreg ht hU hp Y X K hy hx hK,
        curvatureTensor_apply D hreg ht hU hp X Y K hx hy hK]
      exact curvature_skew D Y X K p
    have sk₂ : R (K p) (Y p) (X p) = -R (Y p) (K p) (X p) := by
      unfold R
      rw [curvatureTensor_apply D hreg ht hU hp K Y X hK hy hx,
        curvatureTensor_apply D hreg ht hU hp Y K X hy hK hx]
      exact curvature_skew D K Y X p
    have hb := curvatureTensor_bianchi D hreg ht p (X p) (K p) (Y p)
    change R (X p) (K p) (Y p) + R (K p) (Y p) (X p) + R (Y p) (X p) (K p) = 0 at hb
    rw [skew, sk₂] at hb
    change secondCovariant D K X Y p - secondCovariant D K Y X p = R (X p) (Y p) (K p) at com
    change secondCovariant D K X Y p - R (X p) (K p) (Y p) =
      secondCovariant D K Y X p - R (Y p) (K p) (X p)
    have h : secondCovariant D K X Y p - secondCovariant D K Y X p =
        R (X p) (K p) (Y p) - R (Y p) (K p) (X p) := by
      rw [com]
      apply Eq.symm
      apply eq_of_sub_eq_zero
      simpa only [sub_eq_add_neg] using hb
    exact sub_eq_sub_iff_sub_eq_sub.mpr h
  have anti (X Y Z : Field) (hx : CMDiff[U] ∞ (T% X)) (hy : CMDiff[U] ∞ (T% Y))
      (hz : CMDiff[U] ∞ (T% Z)) :
      g.form p (A X Y) (Z p) = -g.form p (A X Z) (Y p) := by
    have h₁ := second_metric_skew g D hreg hc ht K X Y Z hU hp hK hk hx hy hz
    have h₂ := curvatureTensor_metric_skew g D hc hreg ht p (X p) (K p) (Y p) (Z p)
    change g.form p (R (X p) (K p) (Y p)) (Z p) =
      -g.form p (R (X p) (K p) (Z p)) (Y p) at h₂
    simp only [A,map_sub,sub_apply]
    linarith
  change g.form p (A X Y) (Z p) = 0
  have e₁ := anti X Y Z hX hY hZ
  have e₂ := anti Y X Z hY hX hZ
  have e₃ := anti Z Y X hZ hY hX
  rw [comm X Y hX hY] at e₁
  rw [comm Y Z hY hZ] at e₂
  rw [comm Z X hZ hX] at e₃
  linarith [congrArg (fun v => g.form p v (Z p)) (comm X Y hX hY)]

/-- The classical Killing transport equation:
`∇_X∇_Y K - ∇_(∇_X Y) K = R(X,K)Y`. It is valid for the actual
intrinsic Killing predicate of the existing metric, with no coordinate
Killing or second derivative identity hidden in the hypotheses. -/
theorem killing_second_covariant_derivative (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (K X Y : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K U)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    secondCovariant D K X Y p =
      curvatureTensor D hreg ht p (X p) (K p) (Y p) := by
  apply g.eq_of_form_eq
  intro v
  let Z := extend E v
  obtain ⟨s,hs,hsm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E v
  let W := U ∩ interior s
  have hW : IsOpen W := hU.inter isOpen_interior
  have hpW : p ∈ W := ⟨hp,mem_interior_iff_mem_nhds.mpr hs⟩
  have sub : W ⊆ U := inter_subset_left
  have ks : g.IsIntrinsicKillingOn K W :=
    ⟨fun q hq => hk.1 q (sub hq), fun q hq => hk.2 q (sub hq)⟩
  have zs : CMDiff[W] ∞ (T% Z) := hsm.mono (inter_subset_right.trans interior_subset)
  have h := second_pairing g D hreg hc ht K X Y Z hW hpW (hK.mono sub) ks
    (hX.mono sub) (hY.mono sub) zs
  simp only [map_sub,sub_apply,Z,extend_apply_self] at h
  exact sub_eq_zero.mp h

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
