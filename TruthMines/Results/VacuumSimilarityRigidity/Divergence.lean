module

public import TruthMines.Results.VacuumSimilarityRigidity.Current
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
import Mathlib.Tactic.Ring

/-! # From vacuum conservation to the actual divergence of the current -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open FiberBundle
open TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (T : PseudoRiemannianMetric.TangentField I₄ M)
  (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T))
local notation "J" => current g D hs ht T

theorem signed_trace (Y : Fld) (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0) :
    NullOptics.expansion D Y p =
      ∑ i, BelRobinson.weight i * g.form p (D Y p (b i)) (b i) := by
  unfold NullOptics.expansion
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := D Y p (b i)
  have h := (g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i)
  rw [BelRobinson.metric_raise_coord g b hb] at h
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.coord i x = BelRobinson.weight i * g.form p x (b i)
  rw [← h]
  change g.form p (BelRobinson.weight i • b i) x = _
  rw [map_smul, smul_apply, smul_eq_mul, g.symmetric p (b i) x]

include hc hT in
private theorem current_rate (p : M) (A : Fld)
    (dA : MDifferentiableAt I₄ (I₄).tangent (T% A) p) (x : TangentSpace I₄ p) :
    g.form p (D J p x) (A p) =
      BelRobinson.physicalCovariantRate g D hs ht A T T T p x +
        rows (BelRobinson.asFour g (W p)) (T p) (A p) (D T p x) := by
  have dj := (current_smooth g D hs ht T hT p).mdifferentiableAt (by simp)
  have prod := hc p J A dj dA x
  have he : g.toPseudoRiemannianMetric.pairField J A = belField g D hs ht A T T T :=
    funext fun q => current_pair g D hs ht T q (A q)
  rw [he, g.symmetric p (D A p x) (J p), current_pair] at prod
  change mvfderiv I₄ (belField g D hs ht A T T T) p x = _ at prod
  unfold belField at prod
  simp only [BelRobinson.physicalCovariantRate, rows_apply, BelRobinson.asFour_eval, prod]
  ring

include hc hr hT in
theorem divergence_formula (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0) :
    NullOptics.expansion D J p =
      ∑ i, BelRobinson.weight i *
        rows (BelRobinson.asFour g (W p)) (T p) (b i) (D T p (b i)) := by
  let F (i : Fin 4) : Fld := extend V (b i)
  have hv (i : Fin 4) : F i p = b i := extend_apply_self V _
  have df (i : Fin 4) : MDifferentiableAt I₄ (I₄).tangent (T% (F i)) p :=
    mdifferentiableAt_extend I₄ V _
  have dt := (hT p).mdifferentiableAt (by simp)
  have div := vacuum_belRobinson_conservation g D hc ht hs hr univ isOpen_univ p (mem_univ _)
    T T T hT.contMDiffOn hT.contMDiffOn hT.contMDiffOn
  rw [BelRobinson.physicalDivergence_in_basis g D hs ht b F hv df BelRobinson.weight
    (BelRobinson.metric_raise_coord g b hb) T T T dt dt dt
    (physicalScalar_differentiable g D hc ht)] at div
  rw [signed_trace g D J p b hb]
  conv => rhs; rw [← zero_add (∑ _, _), ← div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := current_rate g D hs ht hc T hT p (F i) (df i) (b i)
  rw [hv] at h
  rw [h, mul_add]

include hc hr hT in
theorem divergence_bound {p : M} {v : TangentSpace I₄ p}
    (unit : g.form p (T p) (T p) = -1) (future : g.FutureCausalAt (T p) (v - T p))
    {h c : ℝ} (slow : SlowVariation g D T h c v) :
    -(12*c * g.form p v (J p)) ≤ h * NullOptics.expansion D J p := by
  obtain ⟨f⟩ := boost_exists unit future
  rw [divergence_formula g D hs ht hc hr T hT p f.b f.signed,
    g.symmetric p v (J p), current_pair]
  exact total_bound D T f slow (W p) (loweredRiemann_isWeylAt g D hs ht hc p (hr p))

end TruthMines.Results.VacuumSimilarityRigidity
