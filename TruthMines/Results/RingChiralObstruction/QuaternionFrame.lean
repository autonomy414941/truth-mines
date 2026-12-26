module

public import TruthMines.Results.RingChiralObstruction.Trace
public import TruthMines.Results.RingChiralObstruction.Frames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Boundary frame from the quaternionic action

Contract with the unit normal and use skew symmetry to obtain the frame,
its reciprocal and the bracket ingredients.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

namespace QuaternionAt

variable {g : Form} {I : Fin 3 → EndA} (h : QuaternionAt g I)
include h

lemma inj (i : Fin 3) : Function.Injective (I i) := by
  intro v w e
  have eq := congrArg (I i) e
  rwa [h.2.1,h.2.1,neg_inj] at eq

lemma j02 (v : A) : I 0 (I 2 v) = -I 1 v := by rw [← h.2.2 v,h.2.1]
lemma j21 (v : A) : I 2 (I 1 v) = -I 0 v := by rw [← h.2.2 (I 1 v),h.2.1,map_neg]
lemma j12 (v : A) : I 1 (I 2 v) = I 0 v := by
  apply h.inj 0
  rw [h.2.2,h.2.1,h.2.1]
lemma j20 (v : A) : I 2 (I 0 v) = I 1 v := by
  apply h.inj 2
  rw [h.2.1,h.j21]
lemma j10 (v : A) : I 1 (I 0 v) = -I 2 v := by
  apply h.inj 0
  rw [h.2.2,h.j20,map_neg,h.j02,neg_neg]

end QuaternionAt

/-- Contract the quaternionic triple with the chosen normal. -/
def tangent (Q : Fin 3 → A → EndA) (i : Fin 3) (x : E) : E := (J Q x i N).2

def covector (H : Collar) (Q : Fin 3 → A → EndA) (i : Fin 3) (x : E) : E →L[ℝ] ℝ :=
  (H.g (0,x) (J Q x i N)).comp tanMap

variable {H : Collar} {Q : Fin 3 → A → EndA} {x : E}

namespace ParallelTriple
variable (q : ParallelTriple H Q)
include q

theorem tangential (hx : x ∈ U) (i : Fin 3) : (J Q x i N).1 = 0 := by
  have h := (q.quat hx).1 i N N
  rw [H.symm _ (on_face hx),H.normal _ hx] at h
  linarith

theorem value (hx : x ∈ U) (i : Fin 3) : tanMap (tangent Q i x) = J Q x i N :=
  Prod.ext (q.tangential hx i).symm rfl

theorem dual (hx : x ∈ U) (i j : Fin 3) :
    covector H Q i x (tangent Q j x) = if i = j then 1 else 0 := by
  have h := q.quat hx
  unfold covector
  rw [ContinuousLinearMap.comp_apply,q.value hx,h.1,H.normal _ hx]
  fin_cases i <;> fin_cases j <;>
    simp [h.2.1,h.2.2,h.j02,h.j10,h.j12,h.j20,h.j21,q.tangential hx,show N.1 = 1 from rfl]

lemma expand (hx : x ∈ U) (v : E) :
    v = ∑ i, covector H Q i x v • tangent Q i x := by
  let T : E →ₗ[ℝ] E := LinearMap.pi (fun i => (covector H Q i x).toLinearMap)
  have left (w : E) : T (∑ i, w i • tangent Q i x) = w := by
    funext j
    change covector H Q j x _ = w j
    simp [map_sum,q.dual hx]
  have surj : Function.Surjective T := fun w => ⟨_,left w⟩
  exact (LinearMap.injective_iff_surjective.mpr surj) (left (T v)).symm

lemma metric (hx : x ∈ U) (v w : E) :
    ∑ i, covector H Q i x v * covector H Q i x w = H.g (0,x) (tanMap v) (tanMap w) := by
  conv_rhs => rw [q.expand hx v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,q.value hx]
  rfl

def frame : Frame where
  X := tangent Q
  θ := covector H Q
  smooth i x hx := by
    have t := (q.data hx i).smooth.clm_apply (contDiffAt_const (c := N))
    exact t.snd.contDiffWithinAt
  cosmooth i x hx := by
    have t := (q.data hx i).smooth.clm_apply (contDiffAt_const (c := N))
    have g : ContDiffAt ℝ ∞ (fun y => H.g (0,y)) x :=
      (H.smooth.contDiffAt (tube_open.mem_nhds (on_face hx))).comp x tanMap.contDiff.contDiffAt
    exact ((g.clm_apply t).clm_comp (contDiffAt_const (c := tanMap))).contDiffWithinAt
  dual _ hx := q.dual hx
  expand _ hx := q.expand hx
  isometry n x hx v w := by
    rw [q.metric (dilate_mem hx n),q.metric hx]
    have e := H.invariant n (0,x) (on_face hx) (tanMap v) (tanMap w)
    simpa [deck,tanMap] using e

end ParallelTriple

/-- Linear action of imaginary quaternions in an orthogonal triple. -/
def act (I : Fin 3 → EndA) (a : V) : EndA := ∑ i, a i • I i

namespace QuaternionAt
variable {g : Form} {I : Fin 3 → EndA} (h : QuaternionAt g I)
include h

lemma product (a b : V) (w : A) :
    act I a (act I b w) = -⟪a,b⟫ • w + act I (cross a b) w := by
  simp [vdot,act,cross,cross_apply,Fin.sum_univ_succ,dotProduct,
    map_smul,h.2.1,h.2.2,h.j02,h.j10,h.j12,h.j20,h.j21]
  module

lemma skew (a : V) (v w : A) : g (act I a v) w = - g v (act I a w) := by
  simp [act,sum_apply,map_sum,h.1, Finset.sum_neg_distrib]

lemma preserves (a : V) (w : A) : g (act I a w) (act I a w) = ‖a‖^2 * g w w := by
  rw [h.skew,h.product,cross_same,real_inner_self_eq_norm_sq]
  simp [act]

end QuaternionAt

namespace ParallelTriple
variable (q : ParallelTriple H Q)
include q

theorem normal_action (hx : x ∈ U) (a : V) :
    tanMap (q.frame.dir a x) = act (J Q x) a N := by
  rw [Frame.dir,Frame.move_apply,map_sum]
  simp only [act,sum_apply,smul_apply,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (a i • ·) (q.value hx i)

lemma unit_dir (hx : x ∈ U) {a : V} (ha : ‖a‖ = 1) :
    H.unit x (q.frame.dir a x) := by
  rw [Collar.unit,q.normal_action hx,(q.quat hx).preserves,H.normal _ hx,ha]
  simp [N]

lemma dir_size (hx : x ∈ U) (a : V) : H.size x (tanMap (q.frame.dir a x)) = ‖a‖ := by
  rw [Collar.size,q.normal_action hx,(q.quat hx).preserves,H.normal _ hx]
  simp [N,Real.sqrt_sq]

lemma action_size (hx : x ∈ U) {a : V} (ha : ‖a‖ = 1) (w : A) :
    H.size x (act (J Q x) a w) = H.size x w := by
  unfold Collar.size
  rw [(q.quat hx).preserves,ha,one_pow,one_mul]

/-- The covariant derivative identity on the face, with no assumption that
the extra connection tensor is skew or preserves the normal line. -/
lemma tangent_derivative (hx : x ∈ U) (a : V) (u : E) :
    tanMap (fderiv ℝ (q.frame.dir a) x u) =
      act (J Q x) a (H.normalRate x u) -
      H.Γ (0,x) (tanMap u) (tanMap (q.frame.dir a x)) := by
  let f (i : Fin 3) := fun y => traceQ (Q i) y N
  have d (i : Fin 3) : DifferentiableAt ℝ (f i) x :=
    ((q.data hx i).smooth.differentiableAt (by simp)).clm_apply
      (differentiableAt_const N)
  have e (i : Fin 3) : fderiv ℝ (f i) x u =
      J Q x i (H.normalRate x u) - H.Γ (0,x) (tanMap u) (J Q x i N) := by
    have m := ((q.data hx i).smooth.differentiableAt (by simp)).hasFDerivAt
    unfold f
    rw [(m.clm_apply (hasFDerivAt_const N x)).fderiv]
    simp [J,Collar.normalRate,(q.data hx i).parallel]
  have h : tanMap ∘ q.frame.dir a =ᶠ[𝓝 x] fun y => ∑ i, (a i • f i) y := by
    filter_upwards [Uopen.mem_nhds hx] with y hy
    rw [Function.comp_apply,q.normal_action hy]
    simp [act,sum_apply,J,f]
  have c := tanMap.hasFDerivAt.comp x (q.frame.dir_diff hx a).hasFDerivAt
  have t := DFunLike.congr_fun (c.fderiv.symm.trans h.fderiv_eq) u
  rw [ContinuousLinearMap.comp_apply] at t
  rw [t,q.normal_action hx,fderiv_fun_sum (fun i _ => (d i).const_smul (a i))]
  simp only [sum_apply,fderiv_const_smul (d _),smul_apply,e,act,map_sum,map_smul,
    smul_sub,Finset.sum_sub_distrib]

end ParallelTriple

end TruthMines.Results.RingChiralObstruction
