module

public import TruthMines.Results.RingChiralObstruction.TwoBalls
public import TruthMines.Results.RingChiralObstruction.Development
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Scaling and localization of the bracket gap

Apply the two-ball argument in the nonzero scale, exclude the commuting
case by development, and use Jacobi to move the witness off the scalar
locus.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

namespace Frame

variable (F : Frame) {x : E} {c : ℝ}

/-- Measure velocities in units in which the proposed shape coefficient is 1. -/
def rescale (hc : c ≠ 0) : Frame where
  X i := c⁻¹ • F.X i
  θ i := c • F.θ i
  smooth i := contDiffOn_const.smul (F.smooth i)
  cosmooth i := contDiffOn_const.smul (F.cosmooth i)
  dual x hx i j := by
    simp only [Pi.smul_apply,smul_apply,map_smul,inv_smul_smul₀ hc,F.dual x hx]
  expand x hx v := by
    refine (F.expand x hx v).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change F.θ i x v • F.X i x = (c • F.θ i x v) • c⁻¹ • F.X i x
    rw [smul_comm (c • F.θ i x v) c⁻¹, smul_assoc,inv_smul_smul₀ hc]
  isometry n x hx v w := by
    have h := congrArg (fun z => c*c*z) (F.isometry n x hx v w)
    simp only [Pi.smul_apply,smul_apply,smul_eq_mul]
    simp only [Finset.mul_sum] at h
    convert h using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma scaled_dir (hc : c ≠ 0) (a : V) :
    (F.rescale hc).dir a = c⁻¹ • F.dir a := by
  funext x
  rw [dir,move_apply,Pi.smul_apply,dir,move_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm (a i) c⁻¹ (F.X i x)

lemma scaled_read (hc : c ≠ 0) (x v : E) : (F.rescale hc).read x v = c • F.read x v := by
  ext i
  rw [read_apply,PiLp.smul_apply,read_apply]
  rfl

lemma scaled_G (hc : c ≠ 0) (hx : x ∈ U) (a b : V) :
    (F.rescale hc).G a b x = c⁻¹ • F.G a b x := by
  unfold G
  rw [F.scaled_dir hc,F.scaled_dir hc,
    lieBracket_const_smul_left (F.dir_diff hx a),
    lieBracket_const_smul_right (F.dir_diff hx b),F.scaled_read hc,map_smul,map_smul,
    smul_inv_smul₀ hc]

lemma normalize_any (v : V) : ∃ a : V, ‖a‖ = 1 ∧ v = ‖v‖ • a := by
  by_cases e : v = 0
  · exact ⟨basisV 0,basisV_unit _,by simp [e]⟩
  exact normalized_v (norm_pos_iff.mpr e)

/-- A uniform gap on unit pairs, in any signed normalization. -/
theorem gap (hc : c ≠ 0) :
    ∃ x ∈ U, ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      |c| / 48 < ‖F.G a b x + (2*c) • cross a b‖ := by
  by_contra! bound
  apply two_balls (F := F.rescale hc)
  intro x hx v w
  obtain ⟨a,ua,va⟩ := normalize_any v
  obtain ⟨b,ub,wb⟩ := normalize_any w
  have t : ‖(F.rescale hc).G a b x + (2:ℝ) • cross a b‖ ≤ 1/48 := by
    rw [F.scaled_G hc hx,show c⁻¹ • F.G a b x + (2:ℝ) • cross a b =
        c⁻¹ • (F.G a b x + (2*c) • cross a b) by
      rw [smul_add,smul_smul,show c⁻¹ * (2*c) = 2 by field_simp],
      norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_le_iff₀ (abs_pos.mpr hc)]
    linarith [bound x hx a b ua ub]
  have e : (F.rescale hc).G v w x + (2:ℝ) • cross v w =
      ‖v‖ • ‖w‖ • ((F.rescale hc).G a b x + (2:ℝ) • cross a b) := by
    conv_lhs => rw [va,wb,G_scale _ hx,scale_cross,cross_scale]
    module
  rw [e,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (norm_nonneg _))
    (norm_nonneg _)).trans (le_of_eq (by ring))

end Frame

open Metric

namespace Frame

variable (F : Frame) {x : E}

/-- A frame has scalar brackets at a point if its alternating product is
proportional to the Euclidean vector product at that point. -/
def ScalarAt (x : E) : Prop := ∃ c : ℝ, ∀ a b, F.G a b x = c • cross a b

def coefficient (x : E) : ℝ := F.G (basisV 0) (basisV 1) x 2

private lemma cycle :
    cross (basisV 0) (basisV 1) = basisV 2 ∧ cross (basisV 1) (basisV 2) = basisV 0 ∧
    cross (basisV 2) (basisV 0) = basisV 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> norm_num [cross,basisV,cross_apply]

lemma coeff_cd (hx : x ∈ U) : ContDiffAt ℝ ∞ F.coefficient x :=
  (EuclideanSpace.proj (2 : Fin 3) : V →L[ℝ] ℝ).contDiff.contDiffAt.comp x (F.G_cd hx _ _)

lemma scalar (h : F.ScalarAt x) (a b : V) : F.G a b x = F.coefficient x • cross a b := by
  obtain ⟨c,hc⟩ := h
  have e : F.coefficient x = c := by
    rw [coefficient,hc,cycle.1]
    simp [basisV]
  rw [e,hc]

lemma cyclic (hx : x ∈ U) (h : F.ScalarAt x) : CyclicAt F F.coefficient x := by
  have a (i j l : Fin 3) (e : cross (basisV i) (basisV j) = basisV l) :
      lieBracket ℝ (F.X i) (F.X j) x = F.coefficient x • F.X l x := by
    have r := F.bracket hx (basisV i) (basisV j)
    rw [F.scalar h,e,map_smul,F.dir_basis,F.dir_basis] at r
    exact r.symm.trans (congrArg (F.coefficient x • ·) (congrFun (F.dir_basis l) x))
  exact ⟨a 0 1 2 cycle.1,a 1 2 0 cycle.2.1,a 2 0 1 cycle.2.2⟩

lemma scalar_const {s : Set E} (os : IsOpen s) (cs : IsPreconnected s)
    (sub : s ⊆ U) (sc : ∀ y ∈ s, F.ScalarAt y) :
    ∃ k, ∀ y ∈ s, F.coefficient y = k :=
  cyclic_constant F os cs sub
    (fun _ hy => (F.coeff_cd (sub hy)).contDiffWithinAt)
    (fun y hy => F.cyclic (sub hy) (sc y hy))

/-- If all points had scalar brackets, the coefficient would be constant.
The zero and nonzero alternatives fail by distinct topological arguments. -/
theorem exists_nonscalar : ∃ x ∈ U, ¬ F.ScalarAt x := by
  by_contra! h
  obtain ⟨k,e⟩ := F.scalar_const Uopen Uconn Subset.rfl h
  by_cases z : k = 0
  · subst k
    apply no_flat F
    intro x hx
    have a := F.cyclic hx (h x hx)
    simpa only [CyclicAt,e x hx] using a
  obtain ⟨x,hx,a,b,_,_,bad⟩ := F.gap (show -k/2 ≠ 0 by
    exact div_ne_zero (neg_ne_zero.mpr z) two_ne_zero)
  rw [F.scalar (h x hx),e x hx,show 2*(-k/2) = -k by ring,
    neg_smul,add_neg_cancel,norm_zero] at bad
  exact (by positivity : (0:ℝ) ≤ |-k/2|/48).not_gt bad

/-- A nonzero bracket is already witnessed on unit vectors. -/
lemma zero_gap (hx : x ∈ U) (h : ¬ F.ScalarAt x) :
    ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ 0 < ‖F.G a b x‖ := by
  by_contra! fail
  refine h ⟨0,fun v w => ?_⟩
  obtain ⟨a,p,va⟩ := normalize_any v
  obtain ⟨b,q,wb⟩ := normalize_any w
  have zero := norm_eq_zero.mp (le_antisymm (fail a b p q) (norm_nonneg _))
  rw [zero_smul,va,wb,F.G_scale hx,zero,smul_zero,smul_zero]

/-- A bad level cannot be confined to the scalar locus. There Jacobi makes
the measured function locally constant, forcing the entire connected cover
into that locus if it contains the whole superlevel set. -/
lemma locate (c : ℝ) (a b : V) (hx : x ∈ U)
    (hi : |c| / 48 < ‖F.G a b x + (2*c) • cross a b‖) :
    ∃ y ∈ U, ¬ F.ScalarAt y ∧ |c| / 48 < ‖F.G a b y + (2*c) • cross a b‖ := by
  let f := fun z => ‖F.G a b z + (2*c) • cross a b‖
  change |c| / 48 < f x at hi
  have cf (z : E) (hz : z ∈ U) : ContinuousAt f z :=
    ((F.G_cd hz a b).continuousAt.add continuousAt_const).norm
  by_contra! h
  have scalar_on (z : E) (hz : z ∈ U) (k : |c| / 48 < f z) : F.ScalarAt z :=
    by_contra fun e => k.not_ge (h z hz e)
  let s := {z | z ∈ U ∧ f z = f x}
  let t := {z | z ∈ U ∧ f z ≠ f x}
  have os : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,ey⟩
    obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp (inter_mem (Uopen.mem_nhds hy)
      ((cf y hy).tendsto (lt_mem_nhds (show |c| / 48 < f y by rwa [ey]))))
    have sc (z : E) (hz : z ∈ ball y r) := scalar_on z (e hz).1 (e hz).2
    obtain ⟨k,hk⟩ := F.scalar_const isOpen_ball isPreconnected_ball (fun _ l => (e l).1) sc
    have my := mem_ball_self (x := y) hr
    filter_upwards [ball_mem_nhds y hr] with z hz
    refine ⟨(e hz).1,Eq.trans ?_ ey⟩
    unfold f
    rw [F.scalar (sc z hz),F.scalar (sc y my),hk z hz,hk y my]
  have ot : IsOpen t := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,ey⟩
    exact inter_mem (Uopen.mem_nhds hy) ((cf y hy).tendsto (isOpen_ne_fun
      continuous_id continuous_const |>.mem_nhds ey))
  have cover : U ⊆ s ∪ t := fun y hy =>
    (eq_or_ne (f y) (f x)).imp (fun m => ⟨hy,m⟩) (fun m => ⟨hy,m⟩)
  obtain ⟨z,hz,ns⟩ := F.exists_nonscalar
  have ne : f z ≠ f x := fun e => ns (scalar_on z hz (by rwa [e]))
  obtain ⟨_,_,⟨_,e⟩,_,n⟩ := Uconn s t os ot cover ⟨x,hx,hx,rfl⟩ ⟨z,hz,hz,ne⟩
  exact n e

theorem witness (c : ℝ) :
    ∃ x ∈ U, ¬ F.ScalarAt x ∧ ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      |c| / 48 < ‖F.G a b x + (2*c) • cross a b‖ := by
  by_cases hc : c = 0
  · subst c
    obtain ⟨x,hx,e⟩ := F.exists_nonscalar
    obtain ⟨a,b,p,q,r⟩ := F.zero_gap hx e
    exact ⟨x,hx,e,a,b,p,q,by simpa using r⟩
  obtain ⟨x,hx,a,b,p,q,r⟩ := F.gap hc
  obtain ⟨y,hy,e,d⟩ := F.locate c a b hx r
  exact ⟨y,hy,e,a,b,p,q,d⟩

end Frame

end TruthMines.Results.RingChiralObstruction
