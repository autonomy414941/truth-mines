module

public import TruthMines.Results.BlackHoleUniqueness.PhysicalSuperenergyConservationFrame
public import TruthMines.Results.BlackHoleUniqueness.VacuumSuperenergyConservation
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonDivergenceTrace
/-!
# Local conservation of the four-dimensional vacuum Bel–Robinson tensor

Senovilla, *Super-energy tensors*, Theorem 6.1 and Proposition 6.1. The
signed normal-frame equation is transported to arbitrary smooth test-field
germs and identified with the original inverse-metric contraction.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M

private theorem weighted_tensorial {p : M} (Φ : Fin 4 → Fld → ℝ) (w : Fin 4 → ℝ)
    (hs : ∀ i, TensorialAt I₄ Vec4 (Φ i) p) :
    TensorialAt I₄ Vec4 (fun X => ∑ i, w i * Φ i X) p := by
  constructor
  · intro f X df dX
    change (∑ i, w i * Φ i (f • X)) = f p * (∑ i, w i * Φ i X)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hs i).smul df dX,smul_eq_mul]; ring
  · intro X Y dX dY
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hs i).add dX dY,mul_add]

private theorem vanishes_in_frame {p : M} (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (N : SignedPointFrame g D p) (Φ : Fld → ℝ) (hΦ : TensorialAt I₄ Vec4 Φ p)
    (onF : ∀ j, Φ (N.field j) = 0) (X : Fld)
    (dX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) : Φ X = 0 := by
  let L := TensorialAt.mkHom Φ p hΦ
  have z : L.toLinearMap = 0 := N.basis.ext fun i => by
    change L (N.basis i) = 0
    rw [← N.value i]
    exact (TensorialAt.mkHom_apply hΦ (N.diff i)).trans (onF i)
  exact (TensorialAt.mkHom_apply hΦ dX).symm.trans (LinearMap.congr_fun z (X p))

/-- Senovilla's local vacuum conservation law for the actual quadratic
four-dimensional Bel–Robinson superenergy, with its original inverse-metric
trace and the supplied connection. -/
theorem vacuum_belRobinson_conservation.{u} : VacuumBelRobinsonConservation4.{u} := by
  intro M _ _ _ g D hg ht hs hr U hU p hp X Y Z hX hY hZ
  let I := 𝓘(ℝ,Vec4)
  let Sec := PseudoRiemannianMetric.TangentField I M
  let ds (S : Sec) := MDifferentiableAt I (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (S q)) p
  have dx : ds X := ((hX p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dy : ds Y := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have dz : ds Z := ((hZ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨N⟩ := signedPointFrame_nonempty g D hg ht p
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht
  have hreg (A B C K : Sec) (dA : ds A) (dB : ds B) (dC : ds C) (dK : ds K) :
      MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => belRobinson g (W q) (A q) (B q) (C q) (K q)) p :=
    physicalScalar_differentiable g D hg ht A B C K dA dB dC dK
  let R (i : Fin 4) (A B C : Sec) := BelRobinson.physicalCovariantRate g D hs ht (N.field i) A B C p (N.basis i)
  let Φ (A B C : Sec) := ∑ i, BelRobinson.weight i * R i A B C
  have xslot (B C : Sec) (dB : ds B) (dC : ds C) : TensorialAt I Vec4 (fun A => Φ A B C) p :=
    weighted_tensorial (fun i A => R i A B C) BelRobinson.weight fun i =>
      BelRobinson.physicalRate_tensorial_second g D hs ht (N.basis i) hreg (N.field i) B C (N.diff i) dB dC
  have yslot (A C : Sec) (dA : ds A) (dC : ds C) : TensorialAt I Vec4 (fun B => Φ A B C) p :=
    weighted_tensorial (fun i B => R i A B C) BelRobinson.weight fun i =>
      BelRobinson.physicalRate_tensorial_third g D hs ht (N.basis i) hreg (N.field i) A C (N.diff i) dA dC
  have zslot (A B : Sec) (dA : ds A) (dB : ds B) : TensorialAt I Vec4 (fun C => Φ A B C) p :=
    weighted_tensorial (fun i C => R i A B C) BelRobinson.weight fun i =>
      BelRobinson.physicalRate_tensorial_fourth g D hs ht (N.basis i) hreg (N.field i) A B (N.diff i) dA dB
  have w0 (u v w : TangentSpace I p) : belRobinson g (W p) 0 u v w = 0 := by
    simpa only [CovariantFour.eval_slot0,BelRobinson.asFour_eval] using
      map_zero ((BelRobinson.asFour g (W p)).toLinearMap ![0,u,v,w] (0 : Fin 4))
  have w1 (u v w : TangentSpace I p) : belRobinson g (W p) u 0 v w = 0 := by
    simpa only [CovariantFour.eval_slot1,BelRobinson.asFour_eval] using
      map_zero ((BelRobinson.asFour g (W p)).toLinearMap ![u,0,v,w] (1 : Fin 4))
  have w2 (u v w : TangentSpace I p) : belRobinson g (W p) u v 0 w = 0 := by
    simpa only [CovariantFour.eval_slot2,BelRobinson.asFour_eval] using
      map_zero ((BelRobinson.asFour g (W p)).toLinearMap ![u,v,0,w] (2 : Fin 4))
  have w3 (u v w : TangentSpace I p) : belRobinson g (W p) u v w 0 = 0 := by
    simpa only [CovariantFour.eval_slot3,BelRobinson.asFour_eval] using
      map_zero ((BelRobinson.asFour g (W p)).toLinearMap ![u,v,w,0] (3 : Fin 4))
  have normal (b c d : Fin 4) : Φ (N.field b) (N.field c) (N.field d) = 0 := by
    have e (a : Fin 4) : R a (N.field b) (N.field c) (N.field d) =
        mvfderiv I (physicalScalar g D hg ht (N.field a) (N.field b) (N.field c) (N.field d)) p (N.basis a) := by
      simp only [R,BelRobinson.physicalCovariantRate,N.normal,zero_apply,(show loweredRiemann g.toPseudoRiemannianMetric D hs ht = W from rfl),
        w0,w1,w2,w3,sub_zero]
      rfl
    change (∑ a, BelRobinson.weight a * R a (N.field b) (N.field c) (N.field d)) = 0
    simp_rw [e]
    exact normal_scalar_conservation g D hg ht N hr b c d
  rw [BelRobinson.physicalDivergence_in_basis g D hs ht N.basis N.field N.value N.diff BelRobinson.weight
    (fun i => BelRobinson.metric_raise_coord g N.basis N.signed i) X Y Z dx dy dz hreg]
  change Φ X Y Z = 0
  refine vanishes_in_frame g D N (fun A => Φ A Y Z) (xslot Y Z dy dz) ?_ X dx
  intro i
  refine vanishes_in_frame g D N (fun B => Φ (N.field i) B Z) (yslot (N.field i) Z (N.diff i) dz) ?_ Y dy
  intro j
  exact vanishes_in_frame g D N (fun C => Φ (N.field i) (N.field j) C)
    (zslot (N.field i) (N.field j) (N.diff i) (N.diff j)) (normal i j) Z dz
end TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
