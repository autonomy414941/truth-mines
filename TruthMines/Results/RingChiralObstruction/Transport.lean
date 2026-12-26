module

public import TruthMines.Results.RingChiralObstruction.Flows
public import TruthMines.Results.RingChiralObstruction.Frames
public import TruthMines.Results.RingChiralObstruction.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# The endpoint map in frame coordinates

Varying both initial data gives a first order ODE controlled by the
bracket alone. The mixed derivative comes from the smooth flow theorem.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

open TruthMines.Core.Analysis.ODE

namespace Frame

variable (F : Frame) {x : E}

/-- Complete field for each constant triple of coefficients. -/
def generator (v : V) : Generator where
  V := F.dir v
  cd y hy := (F.dir_cd hy v).contDiffWithinAt
  growth := by
    choose C pos bound using F.growth
    let B := ∑ i, ‖v i‖ * C i
    have p : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pos i).le
    refine ⟨B + 1, by positivity, fun y hy => ?_⟩
    rw [dir,F.move_apply]
    refine (norm_sum_le _ _).trans <| le_trans ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    unfold B
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i y hy) (norm_nonneg _)

def run (t : ℝ) (p : E × V) := (F.generator p.2).flow t p.1

lemma run_mem (hx : x ∈ U) (t : ℝ) (v : V) : F.run t (x,v) ∈ U :=
  (F.generator v).mem t hx

lemma run_deriv (hx : x ∈ U) (t : ℝ) (v : V) :
    HasDerivAt (fun s => F.run s (x,v)) (F.dir v (F.run t (x,v))) t :=
  ((F.generator v).solves hx t).1

def shoot := F.run 1

lemma radial (hx : x ∈ U) (r : ℝ) (v : V) :
    F.shoot (x,r • v) = (F.generator v).flow r x := by
  let f := fun t : ℝ => (F.generator v).flow (r*t) x
  have e : f 0 = x := by simp [f]
  have d (t : ℝ) : HasDerivAt f (F.dir (r • v) (f t)) t ∧ f t ∈ U := by
    have d₀ := (F.generator v).solves hx (r*t)
    have h := d₀.1.scomp t ((hasDerivAt_id' t).const_mul r)
    rw [F.dir_scale,Pi.smul_apply]
    exact ⟨by rw [mul_one] at h; exact h,d₀.2⟩
  simpa [f,shoot,run] using (F.generator (r • v)).unique hx e d 1

lemma slide (hx : x ∈ U) (r s : ℝ) (v : V) :
    F.shoot (F.shoot (x,s • v),r • v) = F.shoot (x,(r+s) • v) := by
  rw [F.radial (show F.shoot (x,s • v) ∈ U from F.run_mem hx 1 _) r, F.radial hx, F.radial hx, (F.generator v).add _ _ hx]

def rhs (z : ℝ × E × V) := F.move z.2.1 z.2.2
def rangeBox := (univ : Set ℝ) ×ˢ U ×ˢ (univ : Set V)

lemma range_open : IsOpen rangeBox := isOpen_univ.prod (Uopen.prod isOpen_univ)

lemma rhs_smooth : ContDiffOn ℝ ∞ F.rhs rangeBox := by
  intro z hz
  exact (((F.move_cd hz.2.1).comp z (contDiffAt_fst.comp z contDiffAt_snd)).clm_apply
    (contDiffAt_snd.comp z contDiffAt_snd)).contDiffWithinAt

def evolution (t s : ℝ) (x : E) (v : V) := F.run (t-s) (x,v)

theorem shoot_smooth (hx : x ∈ U) (v : V) : ContDiffAt ℝ ∞ F.shoot (x,v) := by
  have h := contDiffOn_flow_of_hasDerivAt (by simp) le_rfl range_open F.rhs_smooth
    (Φ := F.evolution) (a := -2) (b := 2) Uopen isOpen_univ
    (fun _ _ hm _ => ⟨mem_univ _,F.run_mem hm _ _,mem_univ _⟩)
    (by intros; simp [evolution,run])
    (fun _ _ hm _ => (F.run_deriv hm _ _).comp_sub_const _ _)
  have m := h.contDiffAt (x := (1,0,x,v))
    ((isOpen_Ioo.prod (isOpen_Ioo.prod (Uopen.prod isOpen_univ))).mem_nhds
      ⟨by constructor <;> norm_num,by constructor <;> norm_num,hx,mem_univ _⟩)
  have c : ContDiffAt ℝ ∞ (fun p : E × V => ((1:ℝ),(0:ℝ),p)) (x,v) := by fun_prop
  simpa [Function.comp_def,evolution,shoot] using m.comp (x,v) c

lemma rhs_rate (hx : x ∈ U) (v b : V) (w : E) (t : ℝ) :
    fderiv ℝ F.rhs (t,x,v) (0,w,b) = fderiv ℝ (F.dir v) x w + F.move x b := by
  let π₁ : ℝ × E × V →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E V).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let π₂ : ℝ × E × V →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ E V).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have a := ((F.move_cd hx).differentiableAt (by simp)).hasFDerivAt
  have e := ((a.comp (t,x,v) π₁.hasFDerivAt).clm_apply π₂.hasFDerivAt).fderiv
  rw [show F.rhs = fun p => (F.move ∘ π₁) p (π₂ p) from rfl,e,F.dir_rate hx]
  exact add_comm ..

def variation (x : E) (v : V) (w : E) (b : V) (t : ℝ) :=
  fderiv ℝ (F.run t) (x,v) (w,b)

/-- Vary direction and base point simultaneously. -/
lemma variation_rate (hx : x ∈ U) (v b : V) (w : E) (t : ℝ) :
    HasDerivAt (F.variation x v w b)
      (fderiv ℝ (F.dir v) (F.run t (x,v)) (F.variation x v w b t) +
        F.move (F.run t (x,v)) b) t := by
  let d := |t| + 1
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := abs_lt.mp (by rw [abs_zero]; unfold d; positivity)
  have ht : t ∈ Ioo (-d) d := abs_lt.mp (lt_add_one _)
  have h := hasDerivAt_fderiv_flow_param (x_init := Prod.fst) (p_init := Prod.snd)
    (Φ := F.evolution) (q₀ := (x,v)) range_open (F.rhs_smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    Uopen isOpen_univ (Uopen.prod isOpen_univ) h0 ⟨hx,mem_univ _⟩
    contDiff_fst.contDiffOn contDiff_snd.contDiffOn (fun _ p => p.1) (fun _ p => p.2)
    (fun _ _ hm _ => ⟨mem_univ _,F.run_mem hm _ _,mem_univ _⟩)
    (by intros; simp [evolution,run])
    (fun _ _ hm _ => (F.run_deriv hm _ _).comp_sub_const _ _) ht
  have a := h.2.clm_apply (hasDerivAt_const t (w,b))
  simp only [evolution,sub_zero,map_zero,add_zero,add_apply,ContinuousLinearMap.comp_apply,
    fderiv_snd,ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply] at a
  unfold variation
  rw [← F.rhs_rate (F.run_mem hx t v) _ _ _ t]
  convert a using 2
  rw [← map_add]
  simp

lemma read_rate (hx : x ∈ U) (u z : E) :
    fderiv ℝ F.read x u z = - F.read x (fderiv ℝ (F.dir (F.read x z)) x u) := by
  let a := F.read x z
  have d := ((F.read_cd hx).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (F.dir_diff hx a).hasFDerivAt
  have ev : (fun y => F.read y (F.dir a y)) =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [Uopen.mem_nhds hx] with y hy using F.read_move hy a
  have e := DFunLike.congr_fun (d.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq ev)) u
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,dir,
    a,F.move_read hx,zero_apply] at e
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans e)

def speed (x : E) (v : V) (w : E) (b : V) (t : ℝ) :=
  F.read (F.run t (x,v)) (F.variation x v w b t)

theorem speed_rate (hx : x ∈ U) (v b : V) (w : E) (t : ℝ) :
    HasDerivAt (F.speed x v w b)
      (b - F.G v (F.speed x v w b t) (F.run t (x,v))) t := by
  have hy := F.run_mem hx t v
  have a := ((F.read_cd hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (F.run_deriv hx t v)
  have r := a.clm_apply (F.variation_rate hx v b w t)
  simp only [Function.comp_apply] at r
  rw [F.read_rate hy, map_add, F.read_move hy] at r
  convert r using 1
  · rfl
  unfold G speed lieBracket
  rw [map_sub]
  simp only [dir,F.move_read hy]
  abel

theorem speed_zero (x : E) (v : V) (w : E) (b : V) :
    F.speed x v w b 0 = F.read x w := by
  have z : F.run 0 = Prod.fst := by funext p; simp [run]
  simp [speed,variation,z,fderiv_fst]

theorem motion (h : F.Close) (hx : x ∈ U) (v b : V) (w : E) :
    Motion v b (F.speed x v w b) := by
  constructor
  intro t
  let a := F.speed x v w b t
  let p := F.run t (x,v)
  refine ⟨-(F.G v a p + (2:ℝ) • cross v a),?_,?_⟩
  · rw [show b + (2:ℝ) • cross v a + -(F.G v a p + (2:ℝ) • cross v a) =
        b - F.G v a p by abel]
    exact F.speed_rate hx v b w t
  · rw [norm_neg]
    exact h p (F.run_mem hx t v) v a

end Frame

end TruthMines.Results.RingChiralObstruction
