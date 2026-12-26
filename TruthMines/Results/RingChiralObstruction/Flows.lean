module

public import TruthMines.Results.RingChiralObstruction.Frames
public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete flows from linear growth at both ends

On the ball of radius half the distance to the puncture the speed estimate
gives a common lifetime. Extend by uniqueness and use smooth dependence
from Core for the trajectory map.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open TruthMines.Core.Analysis.ODE Metric

/-- A trajectory with values in the punctured cover. -/
def Solves (X : E → E) (γ : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ U

structure Generator where
  V : E → E
  cd : ContDiffOn ℝ ∞ V U
  growth : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ‖V x‖ ≤ C * ‖x‖

namespace Generator

variable (X : Generator)

theorem uniq {a b : ℝ} {f g : ℝ → E} (ha : a < 0) (hb : 0 < b)
    (hf : Solves X.V f (Ioo a b)) (hg : Solves X.V g (Ioo a b)) (e : f 0 = g 0) :
    EqOn f g (Ioo a b) :=
  eqOn_of_hasDerivAt_Ioo (v := fun p => X.V p.2) (isOpen_univ.prod Uopen)
    ((X.cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd.contDiffOn (fun _ h => h.2))
    ⟨ha,hb⟩ (fun t ht => ⟨(hf t ht).1,mem_univ _,(hf t ht).2⟩)
    (fun t ht => ⟨(hg t ht).1,mem_univ _,(hg t ht).2⟩) e

def Reaches (r : ℝ) (x : E) : Prop :=
  ∃ f, f 0 = x ∧ Solves X.V f (Ioo (-r) r)

open scoped NNReal

/-- Use a ball of radius half the current radius. Only the speed bound
enters the common time, so the Lipschitz constants may depend on the ball. -/
theorem uniform_time : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, X.Reaches r x := by
  obtain ⟨C,hC,h⟩ := X.growth
  let r := 1 / (4*C)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,fun x hx => ?_⟩
  have px := norm_pos_iff.mpr (show x ≠ 0 from hx)
  let a : ℝ≥0 := ⟨‖x‖/2,by positivity⟩
  let L : ℝ≥0 := ⟨2*C*‖x‖,by positivity⟩
  have sub : closedBall x (a : ℝ) ⊆ U := by
    intro y hy he
    change y = 0 at he
    subst y
    rw [mem_closedBall,dist_zero_left] at hy
    change ‖x‖ ≤ ‖x‖/2 at hy
    linarith
  obtain ⟨K,klip⟩ := (X.cd.mono sub).exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have zero : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hf : IsPicardLindelof (fun _ => X.V) ⟨0,zero⟩ x a 0 L K := by
    refine ⟨fun _ _ => klip,fun _ _ => continuousOn_const,fun _ _ y hy => ?_,?_⟩
    · have e := mem_closedBall.mp hy
      change dist y x ≤ ‖x‖/2 at e
      have b : ‖y‖ ≤ 2*‖x‖ := by
        have m := dist_triangle y x 0
        rw [dist_zero_right, dist_zero_right] at m
        linarith
      exact (h y (sub hy)).trans (by
        change C * ‖y‖ ≤ 2*C*‖x‖
        nlinarith)
    · change 2*C*‖x‖ * max (r - 0) (0 - -r) ≤ ‖x‖ / 2 - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self, r]
      apply le_of_eq
      field_simp
      norm_num
  obtain ⟨β,hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hf (mem_closedBall_self le_rfl)
  refine ⟨β.compProj,?_,fun t ht => ⟨?_,sub (β.compProj_mem_closedBall hf.mul_max_le)⟩⟩
  · rw [ODE.FunSpace.compProj_val (t := ⟨0,zero⟩), ← hβ, ODE.FunSpace.next_apply₀]
  · have htc := Ioo_subset_Icc_self ht
    apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds ht.1 ht.2)
    apply (ODE.hasDerivWithinAt_picard_Icc zero hf.continuousOn_uncurry
      β.continuous_compProj.continuousOn
      (fun _ _ => β.compProj_mem_closedBall hf.mul_max_le) x htc).congr_of_mem _ htc
    intro t' ht'
    nth_rw 1 [← hβ]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Enlarge a common existence interval using two translates. -/
theorem extend {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ U, X.Reaches r x)
    (x : E) (hx : x ∈ U) : X.Reaches (r+r/2) x := by
  obtain ⟨f,h0,df⟩ := h x hx
  have shift (a : ℝ) (ha : a ∈ Ioo (-r) r) :
      ∃ g, g 0 = x ∧ Solves X.V g (Ioo (a-r) (a+r)) := by
    obtain ⟨v,v0,dv⟩ := h _ (df a ha).2
    let g := fun t => v (t-a)
    have dg : Solves X.V g (Ioo (a-r) (a+r)) := by
      intro t ht
      obtain ⟨d,m⟩ := dv (t-a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨d.comp_sub_const t a,m⟩
    have cmp := eqOn_of_hasDerivAt_Ioo (a := max (-r) (a-r)) (b := min r (a+r))
      (t₀ := a) (v := fun p : ℝ × E => X.V p.2) (f := g) (g := f)
      (isOpen_univ.prod Uopen) ((X.cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
        contDiff_snd.contDiffOn (fun _ h => h.2))
      ⟨max_lt ha.1 (by linarith),lt_min ha.2 (by linarith)⟩
      (fun t ht => by
        have m := dg t ⟨(max_lt_iff.mp ht.1).2,(lt_min_iff.mp ht.2).2⟩
        exact ⟨m.1,mem_univ _,m.2⟩)
      (fun t ht => by
        have m := df t ⟨(max_lt_iff.mp ht.1).1,(lt_min_iff.mp ht.2).1⟩
        exact ⟨m.1,mem_univ _,m.2⟩) (by simp [g,v0])
    exact ⟨g,(cmp (show (0 : ℝ) ∈ Ioo _ _ from
      ⟨max_lt (by linarith) (by linarith [ha.2]),lt_min hr (by linarith [ha.1])⟩)).trans h0,dg⟩
  obtain ⟨g,g0,dg⟩ := shift (-r/2) ⟨by linarith,by linarith⟩
  obtain ⟨v,v0,dv⟩ := shift (r/2) ⟨by linarith,by linarith⟩
  have eq : EqOn g v (Ioo (-r/2) (r/2)) :=
    X.uniq (by linarith) (by linarith)
      (fun t ht => dg t ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun t ht => dv t ⟨by linarith [ht.1],by linarith [ht.2]⟩) (g0.trans v0.symm)
  let u := fun t => if t < 0 then g t else v t
  refine ⟨u, by simp [u,v0], fun t ht => ?_⟩
  by_cases lt : t < 0
  · have ev : u =ᶠ[𝓝 t] g := by filter_upwards [gt_mem_nhds lt] with s hs using ite_eq_left hs
    rw [ev.eq_of_nhds]
    have d := dg t ⟨by linarith [ht.1],by linarith⟩
    exact ⟨d.1.congr_of_eventuallyEq ev,d.2⟩
  · have ev : u =ᶠ[𝓝 t] v := by
      filter_upwards [lt_mem_nhds (show -r/2 < t by linarith)] with s hs
      unfold u
      split_ifs with hn
      · exact eq ⟨hs,by linarith⟩
      · rfl
    rw [ev.eq_of_nhds]
    have d := dv t ⟨by linarith,by linarith [ht.2]⟩
    exact ⟨d.1.congr_of_eventuallyEq ev,d.2⟩

variable {x : E}

lemma through (hx : x ∈ U) (t : ℝ) :
    ∃ f : ℝ → E, ∃ r : ℝ, |t| < r ∧ f 0 = x ∧ Solves X.V f (Ioo (-r) r) := by
  obtain ⟨r,hr,h⟩ := X.uniform_time
  have all (n : ℕ) : ∀ y ∈ U, X.Reaches ((3/2 : ℝ)^n*r) y := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show (3/2 : ℝ)^(n+1)*r = (3/2 : ℝ)^n*r + (3/2 : ℝ)^n*r/2 by rw [pow_succ]; ring]
      exact X.extend (by positivity) ih
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|t|/r) (by norm_num : (1 : ℝ) < 3/2)
  obtain ⟨f,h0,d⟩ := all n x hx
  exact ⟨f,_,(div_lt_iff₀ hr).mp hn,h0,d⟩

def flow (t : ℝ) (x : E) : E := by
  classical
  exact if hx : x ∈ U then (X.through hx t).choose t else x

lemma agree (hx : x ∈ U) {r : ℝ} {f : ℝ → E} (h0 : f 0 = x)
    (df : Solves X.V f (Ioo (-r) r)) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    X.flow t x = f t := by
  unfold flow
  rw [dite_eq_left hx]
  obtain ⟨s,hs,hg,dg⟩ := (X.through hx t).choose_spec
  have hst := abs_lt.mp hs
  have u : 0 < min s r := lt_min (lt_of_le_of_lt (abs_nonneg _) hs) (by linarith [ht.1,ht.2])
  exact X.uniq (neg_lt_zero.mpr u) u
    (fun z hz => dg z (Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..) hz))
    (fun z hz => df z (Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..) hz))
    (hg.trans h0.symm) (show t ∈ Ioo _ _ from
      ⟨(abs_lt.mp (lt_min hs (abs_lt.mpr ht))).1,lt_min hst.2 ht.2⟩)

@[simp] lemma zero (x : E) : X.flow 0 x = x := by
  by_cases hx : x ∈ U
  · obtain ⟨f,r,hr,h0,df⟩ := X.through hx 0
    exact (X.agree hx h0 df (abs_lt.mp hr)).trans h0
  simp [flow,hx]

lemma solves (hx : x ∈ U) (t : ℝ) :
    HasDerivAt (fun s => X.flow s x) (X.V (X.flow t x)) t ∧ X.flow t x ∈ U := by
  obtain ⟨f,r,hr,h0,df⟩ := X.through hx t
  have ht : t ∈ Ioo (-r) r := abs_lt.mp hr
  rw [X.agree hx h0 df ht]
  refine ⟨(df t ht).1.congr_of_eventuallyEq ?_,(df t ht).2⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using X.agree hx h0 df hs

lemma mem (t : ℝ) (hx : x ∈ U) : X.flow t x ∈ U := (X.solves hx t).2

theorem unique (hx : x ∈ U) {f : ℝ → E} (e : f 0 = x)
    (hf : ∀ t, HasDerivAt f (X.V (f t)) t ∧ f t ∈ U) (t : ℝ) : X.flow t x = f t :=
  X.agree hx e (r := |t|+1) (fun t _ => hf t) (abs_lt.mp (lt_add_one _))

theorem add (t s : ℝ) (hx : x ∈ U) :
    X.flow (t+s) x = X.flow t (X.flow s x) := by
  symm
  exact X.unique (X.mem s hx) (f := fun r => X.flow (r+s) x) (by simp)
    (fun r => ⟨(X.solves hx (r+s)).1.comp_add_const r s,X.mem _ hx⟩) t

def lift (p : ℝ × E × ℝ) := X.V p.2.1

def box : Set (ℝ × E × ℝ) := univ ×ˢ U ×ˢ univ

lemma boxOpen : IsOpen box := isOpen_univ.prod (Uopen.prod isOpen_univ)

lemma lift_smooth : ContDiffOn ℝ ∞ X.lift box :=
  X.cd.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ h => h.2.1)

def Φ (t a : ℝ) (x : E) (_ : ℝ) := X.flow (t-a) x

theorem smooth (t : ℝ) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => X.flow p.1 p.2) (t,x) := by
  let d := |t| + 1
  have h := contDiffOn_flow_of_hasDerivAt (by simp) le_rfl boxOpen X.lift_smooth
    (Φ := X.Φ) (a := -d) (b := d) Uopen (isOpen_univ : IsOpen (univ : Set ℝ))
    (fun _ _ hm _ => ⟨mem_univ _,X.mem _ hm,mem_univ _⟩)
    (by intros; simp [Φ])
    (fun _ _ hm _ => (X.solves hm _).1.comp_sub_const _ _)
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := abs_lt.mp (by unfold d; rw [abs_zero]; positivity)
  have ht : t ∈ Ioo (-d) d := abs_lt.mp (lt_add_one _)
  have hg := h.contDiffAt (x := (t,0,x,0))
    ((isOpen_Ioo.prod (isOpen_Ioo.prod (Uopen.prod isOpen_univ))).mem_nhds
      ⟨ht,h0,hx,mem_univ _⟩)
  have k : ContDiffAt ℝ ∞ (fun p : ℝ × E => (p.1,(0 : ℝ),p.2,(0 : ℝ))) (t,x) := by fun_prop
  simpa [Function.comp_def,Φ] using hg.comp (t,x) k

end Generator

end TruthMines.Results.RingChiralObstruction
