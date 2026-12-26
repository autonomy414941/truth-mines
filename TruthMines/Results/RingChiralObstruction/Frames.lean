module

public import TruthMines.Results.RingChiralObstruction.Statement
public import TruthMines.Results.RingChiralObstruction.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Positivity

/-!
# Complete-frame data on the punctured cover

Only the quadratic form of the coframe descends. The growth bound follows
by dilating into a compact shell. The Jacobi calculation also applies on
small connected open subsets, which will locate the witness.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

/-- Frame and reciprocal forms on the dilation cover. -/
structure Frame where
  X : Fin 3 → E → E
  θ : Fin 3 → E → E →L[ℝ] ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (X i) U
  cosmooth : ∀ i, ContDiffOn ℝ ∞ (θ i) U
  dual : ∀ x ∈ U, ∀ i j, θ i x (X j x) = if i = j then 1 else 0
  expand : ∀ x ∈ U, ∀ v : E, v = ∑ i, θ i x v • X i x
  isometry : ∀ (n : ℤ) (x : E), x ∈ U → ∀ v w : E,
    ∑ i, θ i ((2 : ℝ)^n • x) ((2 : ℝ)^n • v) * θ i ((2 : ℝ)^n • x) ((2 : ℝ)^n • w) =
    ∑ i, θ i x v * θ i x w

lemma Uopen : IsOpen U := isClosed_singleton.isOpen_compl

lemma Uconn : IsPreconnected U := by
  apply (isConnected_compl_singleton_of_one_lt_rank _ (0 : E)).isPreconnected
  norm_num [E, rank_fin_fun]

variable (F : Frame) {x : E}

lemma Frame.cd (hx : x ∈ U) (i : Fin 3) : ContDiffAt ℝ ∞ (F.X i) x :=
  (F.smooth i).contDiffAt (Uopen.mem_nhds hx)

lemma Frame.dx (hx : x ∈ U) (i : Fin 3) : DifferentiableAt ℝ (F.X i) x :=
  (F.cd hx i).differentiableAt (by simp)

def CyclicAt (f : E → ℝ) (x : E) : Prop :=
    lieBracket ℝ (F.X 0) (F.X 1) x = f x • F.X 2 x ∧
    lieBracket ℝ (F.X 1) (F.X 2) x = f x • F.X 0 x ∧
    lieBracket ℝ (F.X 2) (F.X 0) x = f x • F.X 1 x

def Cyclic (f : E → ℝ) : Prop := ∀ x ∈ U, CyclicAt F f x

/-- The Jacobi identity makes a scalar bracket coefficient constant even
on a small patch on which no statement is made outside that patch. -/
lemma cyclic_constant {f : E → ℝ} {s : Set E} (os : IsOpen s) (cs : IsPreconnected s)
    (sub : s ⊆ U) (hf : ContDiffOn ℝ ∞ f s) (h : ∀ x ∈ s, CyclicAt F f x) :
    ∃ a, ∀ x ∈ s, f x = a := by
  refine os.exists_is_const_of_fderiv_eq_zero cs (hf.differentiableOn (by simp)) ?_
  intro x hs
  have hx := sub hs
  have diff := (hf.contDiffAt (os.mem_nhds hs)).differentiableAt (by simp)
  have jac := leibniz_identity_lieBracket (𝕜 := ℝ) (by simp)
    (F.cd hx 0) (F.cd hx 1) (F.cd hx 2)
  have aux (i j l : Fin 3)
      (e : ∀ y ∈ s, lieBracket ℝ (F.X j) (F.X l) y = f y • F.X i y) :
      lieBracket ℝ (F.X i) (lieBracket ℝ (F.X j) (F.X l)) x =
        fderiv ℝ f x (F.X i x) • F.X i x := by
    have eq : lieBracket ℝ (F.X j) (F.X l) =ᶠ[𝓝 x] fun y => f y • F.X i y :=
      by filter_upwards [os.mem_nhds hs] with y hy using e y hy
    rw [EventuallyEq.lieBracket_vectorField_eq (EventuallyEq.rfl) eq,
      lieBracket_smul_right diff (F.dx hx i)]
    simp
  have eq : lieBracket ℝ (F.X 0) (F.X 2) =ᶠ[𝓝 x] fun y => (-f) y • F.X 1 y := by
    filter_upwards [os.mem_nhds hs] with y hy
    rw [lieBracket_swap, (h y hy).2.2, Pi.neg_apply, neg_smul]
  rw [aux 0 1 2 (fun y hy => (h y hy).2.1), lieBracket_swap (V := lieBracket ℝ _ _),
    aux 2 0 1 (fun y hy => (h y hy).1),
    EventuallyEq.lieBracket_vectorField_eq (EventuallyEq.rfl) eq,
    lieBracket_smul_right diff.neg (F.dx hx 1)] at jac
  have zero (i : Fin 3) : fderiv ℝ f x (F.X i x) = 0 := by
    have t := congrArg (F.θ i x) jac
    fin_cases i <;> simpa [F.dual x hx, fderiv_neg, eq_comm] using t
  apply ContinuousLinearMap.ext
  intro v
  rw [F.expand x hx v, map_sum]
  simp [zero]

open Metric

def shell : Set E := closedBall (0 : E) 2 \ ball 0 1

lemma mem_shell {x : E} : x ∈ shell ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  simp [shell, mem_closedBall, mem_ball, and_comm]

lemma shell_compact : IsCompact shell := (isCompact_closedBall _ _).diff isOpen_ball

lemma shell_sub : shell ⊆ U := by
  intro x hx he
  change x = 0 at he
  subst x
  norm_num [mem_shell] at hx

lemma dilate_mem {x : E} (hx : x ∈ U) (n : ℤ) : (2 : ℝ)^n • x ∈ U :=
  smul_ne_zero (by positivity : (2 : ℝ)^n ≠ 0) (show x ≠ 0 from hx)

lemma normalized {x : E} (hx : x ∈ U) : ∃ n : ℤ, (2 : ℝ)^n • x ∈ shell := by
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr (show x ≠ 0 from hx))
    (by norm_num : (1 : ℝ) < 2)
  have hp : (0 : ℝ) < 2^n := by positivity
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hi
  refine ⟨-n, mem_shell.mpr ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
    le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp, mul_one]
  exact ⟨lo,hi.le⟩

/-- A unit vector for a dilation invariant metric has Euclidean speed
bounded by a constant times radius. This needs no equivariance of the frame. -/
theorem Frame.growth (F : Frame) (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ‖F.X i x‖ ≤ C * ‖x‖ := by
  let b := fun x => ∑ j, ‖F.X j x‖
  have cb : ContinuousOn b shell := continuousOn_finsetSum _ fun j _ =>
    ((F.smooth j).continuousOn.mono shell_sub).norm
  obtain ⟨_,hk⟩ := normalized (x := (1 : E)) one_ne_zero
  obtain ⟨p,_,m⟩ := shell_compact.exists_isMaxOn ⟨_,hk⟩ cb
  have bp : 0 ≤ b p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨b p + 1, by positivity, fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := normalized hx
  let y := (2 : ℝ)^n • x
  let v := (2 : ℝ)^n • F.X i x
  have hy := shell_sub hn
  have unit : ∑ j, F.θ j y v * F.θ j y v = 1 := by
    unfold y v
    rw [F.isometry n x hx]
    simp [F.dual x hx]
  have coeff (j : Fin 3) : ‖F.θ j y v‖ ≤ 1 := by
    have h := Finset.single_le_sum (f := fun l => F.θ l y v * F.θ l y v)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [unit] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have bound : ‖v‖ ≤ b y := by
    conv_lhs => rw [F.expand y hy v]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (coeff j)
  have est : ‖v‖ ≤ (b p + 1) * ‖y‖ := by
    have h : b y ≤ b p := m hn
    nlinarith [(mem_shell.mp hn).1]
  unfold v y at est
  rw [norm_smul,norm_smul,mul_left_comm] at est
  exact le_of_mul_le_mul_left est (norm_pos_iff.mpr (by positivity))

namespace Frame

variable (F : Frame) {x : E}

def move (x : E) : V →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i : V →L[ℝ] ℝ).smulRight (F.X i x)

def read (x : E) : E →L[ℝ] V := ∑ i, (F.θ i x).smulRight (basisV i)

def dir (a : V) (x : E) : E := F.move x a

lemma move_apply (x : E) (a : V) :
    F.move x a = ∑ i, a i • F.X i x := by
  simp only [move,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

lemma read_apply (x u : E) (i : Fin 3) : F.read x u i = F.θ i x u := by
  change (EuclideanSpace.proj i : V →L[ℝ] ℝ) (F.read x u) = _
  simp [read,sum_apply,map_sum,map_smul,basisV]

lemma move_read (hx : x ∈ U) (v : E) : F.move x (F.read x v) = v := by
  rw [F.move_apply]
  simp only [F.read_apply]
  exact (F.expand x hx v).symm

lemma read_move (hx : x ∈ U) (a : V) : F.read x (F.move x a) = a := by
  ext i
  rw [F.read_apply,F.move_apply,map_sum]
  simp [F.dual x hx]

lemma dir_basis (i : Fin 3) : F.dir (basisV i) = F.X i := by
  funext z
  simp [dir,F.move_apply,basisV,ite_smul]

lemma move_cd (hx : x ∈ U) : ContDiffAt ℝ ∞ F.move x :=
  ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (F.cd hx i)

lemma read_cd (hx : x ∈ U) : ContDiffAt ℝ ∞ F.read x :=
  ContDiffAt.sum fun i _ =>
    ((F.cosmooth i).contDiffAt (Uopen.mem_nhds hx)).smulRight contDiffAt_const

lemma dir_cd (hx : x ∈ U) (a : V) : ContDiffAt ℝ ∞ (F.dir a) x :=
  (F.move_cd hx).clm_apply contDiffAt_const

lemma dir_diff (hx : x ∈ U) (a : V) : DifferentiableAt ℝ (F.dir a) x :=
  (F.dir_cd hx a).differentiableAt (by simp)

lemma dir_rate (hx : x ∈ U) (a : V) (u : E) :
    fderiv ℝ (F.dir a) x u = fderiv ℝ F.move x u a := by
  have d := ((F.move_cd hx).differentiableAt (by simp)).hasFDerivAt
  unfold dir
  rw [(d.clm_apply (hasFDerivAt_const a x)).fderiv]
  simp

def G (a b : V) (x : E) : V := F.read x (lieBracket ℝ (F.dir a) (F.dir b) x)

lemma G_cd (hx : x ∈ U) (a b : V) : ContDiffAt ℝ ∞ (F.G a b) x :=
  (F.read_cd hx).clm_apply ((F.dir_cd hx a).lieBracket_vectorField
    (F.dir_cd hx b) (by simp))

lemma bracket (hx : x ∈ U) (a b : V) :
    F.move x (F.G a b x) = lieBracket ℝ (F.dir a) (F.dir b) x :=
  F.move_read hx _

lemma dir_scale (t : ℝ) (a : V) : F.dir (t • a) = t • F.dir a := by
  funext y
  exact map_smul (F.move y) t a

lemma G_scale (hx : x ∈ U) (a b : V) (s t : ℝ) :
    F.G (s • a) (t • b) x = s • t • F.G a b x := by
  unfold G
  rw [F.dir_scale,F.dir_scale,
    lieBracket_const_smul_left (F.dir_diff hx a),
    lieBracket_const_smul_right (F.dir_diff hx b),map_smul,map_smul]

/-- Pointwise bracket control without any derivatives of the coefficients. -/
def Close : Prop :=
  ∀ x ∈ U, ∀ a b : V, ‖F.G a b x + (2:ℝ) • cross a b‖ ≤ ‖a‖ / 48 * ‖b‖

end Frame

end TruthMines.Results.RingChiralObstruction
