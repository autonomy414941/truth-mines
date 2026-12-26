module

public import TruthMines.Results.RingChiralObstruction.Statement
import TruthMines.Results.RingChiralObstruction.Alternating
import TruthMines.Results.RingChiralObstruction.QuaternionFrame
import Mathlib.Tactic.Module

/-!
# Uniform first order gap for a parallel triple on a ring cover

Normal transport and the algebra of the triple induce an orthonormal frame.
The two-ball argument and the Euclidean developing-map obstruction locate
a point where the bracket is nonscalar and far from the proposed constant
bracket. Here we pass from this statement to shape and torsion without
differentiating either tensor. The time-one variation estimate uses only
the size of the Lie brackets and the skew symmetry of the model rotation.
-/

noncomputable section
open Set VectorField
open scoped RealInnerProductSpace ContDiff

namespace TruthMines.Results.RingChiralObstruction

variable {H : Collar} {x : E} {Q : Fin 3 → A → EndA}

private lemma torsion_pair (hx : x ∈ U) (u v : E) :
    H.Γ (0,x) (tanMap u) (tanMap v) - H.Γ (0,x) (tanMap v) (tanMap u) =
    H.torsion x u v := by
  have e := H.torsion_free (on_face hx) (tanMap u) (tanMap v)
  simp only [Pi.sub_apply,sub_apply] at e
  unfold Collar.torsion
  rw [sub_eq_iff_eq_add.mp e]
  abel

private lemma cross_swap (a b : V) : cross b a = -cross a b := by
  unfold cross
  rw [← cross_anticomm a.ofLp b.ofLp,WithLp.toLp_neg]

private lemma neg_act (I : Fin 3 → EndA) (a : V) : act I (-a) = -act I a := by
  unfold act
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (-(a i)) • I i = -(a i • I i)
  module

namespace ParallelTriple

variable (q : ParallelTriple H Q)
include q

private lemma commutator (hx : x ∈ U) (a b : V) :
    act (J Q x) b (tanMap (q.frame.dir a x)) - act (J Q x) a (tanMap (q.frame.dir b x)) =
      (-2:ℝ) • tanMap (q.frame.dir (cross a b) x) := by
  rw [q.normal_action hx,q.normal_action hx,q.normal_action hx,
    (q.quat hx).product,(q.quat hx).product,real_inner_comm a b,cross_swap a b,
    neg_act,neg_apply]
  module

private lemma defect_identity (hx : x ∈ U) (a b : V) (c : ℝ) :
    let u := q.frame.dir a x
    let v := q.frame.dir b x
    tanMap (q.frame.dir (q.frame.G a b x + (2*c) • cross a b) x) =
      act (J Q x) b (H.normalRate x u - c • tanMap u) -
      act (J Q x) a (H.normalRate x v - c • tanMap v) - H.torsion x u v := by
  intro u v
  rw [Frame.dir,map_add,map_smul,q.frame.bracket hx,map_add,map_smul,
    lieBracket,map_sub,q.tangent_derivative hx,q.tangent_derivative hx,
    map_sub,map_sub,map_smul,map_smul,← torsion_pair hx]
  have e := congrArg (c • ·) (q.commutator hx a b)
  dsimp only [u,v,Frame.dir] at *
  rw [smul_sub] at e
  linear_combination (norm := module) e

private lemma component (hx : x ∈ U) (a : V) (i : Fin 3) :
    covector H Q i x (q.frame.dir a x) = a i :=
  (q.frame.read_apply x (q.frame.dir a x) i).symm.trans
    (congrArg (fun v : V => v i) (q.frame.read_move hx a))

private lemma inner_dir (hx : x ∈ U) (a b : V) :
    H.g (0,x) (tanMap (q.frame.dir a x)) (tanMap (q.frame.dir b x)) = ⟪a,b⟫ := by
  rw [← q.metric hx,vdot]
  simp only [q.component hx]
  rfl

private lemma cross_dir (hx : x ∈ U) (a b : V) :
    H.product Q x (q.frame.dir a x) (q.frame.dir b x) =
      tanMap (q.frame.dir (cross a b) x) := by
  have co (i : Fin 3) : H.g (0,x) (J Q x i N) (tanMap (q.frame.dir a x)) = a i :=
    q.component hx a i
  unfold Collar.product
  simp only [co,q.inner_dir hx]
  simp_rw [← smul_apply, ← sum_apply]
  change act (J Q x) a (tanMap (q.frame.dir b x)) + ⟪a,b⟫ • N = _
  rw [q.normal_action hx,q.normal_action hx,(q.quat hx).product]
  module

private lemma scalar_at (hx : x ∈ U) (h : H.pureAt x) : q.frame.ScalarAt x := by
  obtain ⟨⟨k,m⟩,t⟩ := h
  apply q.frame.scalar_of_skew hx
  intro a b
  have e := q.defect_identity hx a b k
  simp only [m,sub_self,map_zero,zero_sub] at e
  have z := q.inner_dir hx (q.frame.G a b x + (2*k) • cross a b) b
  rw [e,map_neg,neg_apply,t,neg_zero,real_inner_comm,inner_add_right,
    real_inner_smul_right,cross_orth_right,mul_zero,add_zero] at z
  exact z.symm

private lemma split_error (hx : x ∈ U) (a b : V) (c k : ℝ) :
    let u := q.frame.dir a x
    let v := q.frame.dir b x
    tanMap (q.frame.dir (q.frame.G a b x + (2*c) • cross a b) x) =
      act (J Q x) b (H.normalRate x u - k • tanMap u) -
      act (J Q x) a (H.normalRate x v - k • tanMap v) -
      (H.torsion x u v - (2*(c-k)) • H.product Q x u v) := by
  have e := q.defect_identity hx a b k
  dsimp only
  rw [q.cross_dir hx]
  simp only [Frame.dir,map_add,map_smul] at e ⊢
  linear_combination (norm := module) e

private lemma comparison (hx : x ∈ U) {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (c k : ℝ) : ‖q.frame.G a b x + (2*c) • cross a b‖ ≤
      H.defect Q c k x (q.frame.dir a x) (q.frame.dir b x) := by
  rw [← q.dir_size hx,q.split_error hx a b c k]
  refine (H.triangle_sub hx _ _).trans (add_le_add_left ?_ _)
  have t := H.triangle_sub hx
    (act (J Q x) b (H.normalRate x (q.frame.dir a x) - k • tanMap (q.frame.dir a x)))
    (act (J Q x) a (H.normalRate x (q.frame.dir b x) - k • tanMap (q.frame.dir b x)))
  rw [q.action_size hx hb,q.action_size hx ha] at t
  exact t

end ParallelTriple

public theorem chiralRingGap : Claim.chiralRingGap := by
  intro H Q q c
  obtain ⟨x,hx,ns,a,b,ha,hb,hi⟩ := q.frame.witness c
  obtain ⟨v,hv,o,h⟩ := q.frame.orthogonal hx c ha hb hi
  exact ⟨x,hx,fun t => ns (q.scalar_at hx t),_,_,q.unit_dir hx ha,q.unit_dir hx hv,
    (q.inner_dir hx a v).trans o,fun k => h.trans_le (q.comparison hx ha hv c k)⟩

end TruthMines.Results.RingChiralObstruction
