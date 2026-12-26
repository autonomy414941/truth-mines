module

public import TruthMines.Results.RingChiralObstruction.Frames
public import TruthMines.Results.RingChiralObstruction.Primitive
public import TruthMines.Results.RingChiralObstruction.Flows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The obstruction to a commuting frame

Integrate the three closed coframe components and undo the coordinates
one flow at a time. This would identify a two-ended space with Euclidean
three-space.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Metric

/-! The two ends of the punctured cover obstruct complete Euclidean coordinates.
Push the unit sphere into a ball and pull a larger sphere back. The pullback
meets both components of the complement of the unit sphere, but is connected. -/

private lemma two_sides {P C : E → E} (hp : ContinuousOn P U)
    (hc : Continuous C) (hm : ∀ y, C y ∈ U) (inv : ∀ x ∈ U, C (P x) = x)
    {r : ℝ} (hr : ‖P 1‖ < r) :
    ∃ a ∈ sphere (0 : E) r, ∃ b ∈ sphere (0 : E) r, ‖C a‖ ≤ 1 ∧ 1 ≤ ‖C b‖ := by
  have pos := (norm_nonneg _).trans hr.le
  let B := closedBall (0 : E) r
  have ne : B.Nonempty := ⟨0,mem_closedBall_self pos⟩
  obtain ⟨u,_,mi⟩ := (isCompact_closedBall (0 : E) r).exists_isMinOn ne
    hc.norm.continuousOn
  obtain ⟨v,_,ma⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn ne
    hc.norm.continuousOn
  let ray := fun t : ℝ => t • (1 : E)
  have mem (t : ℝ) (ht : 0 < t) : ray t ∈ U := smul_ne_zero ht.ne' one_ne_zero
  have len (t : ℝ) (ht : 0 < t) : ‖ray t‖ = t := by
    simp [ray, norm_smul, Real.norm_of_nonneg ht.le]
  let f := fun t => ‖P (ray t)‖
  have cf {s t : ℝ} (hs : 0 < s) : ContinuousOn f (Icc s t) :=
    (hp.comp (show ContinuousOn ray _ from
      (continuous_id.smul continuous_const).continuousOn) (fun t ht => mem t (hs.trans_le ht.1))).norm
  have f1 : f 1 < r := by simpa [f,ray] using hr
  have bounds {t : ℝ} (ht : 0 < t) (h : f t ≤ r) : ‖C u‖ ≤ t ∧ t ≤ ‖C v‖ := by
    have hn : P (ray t) ∈ B := by simpa [B,mem_closedBall,f] using h
    have h' : ‖C (P (ray t))‖ = t := (congrArg norm (inv _ (mem t ht))).trans (len t ht)
    exact ⟨(mi hn).trans h'.le,h'.ge.trans (ma hn)⟩
  obtain ⟨lo,hi⟩ := bounds one_pos f1.le
  have pu := norm_pos_iff.mpr (show C u ≠ 0 from hm u)
  have small : r ≤ f (‖C u‖/2) := by
    by_contra! h
    linarith [(bounds (half_pos pu) h.le).1]
  have large : r ≤ f (‖C v‖+1) := by
    by_contra! h
    linarith [(bounds (by positivity) h.le).2]
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc' (show ‖C u‖/2 ≤ 1 by linarith)
    (cf (half_pos pu)) (show r ∈ Icc _ _ from ⟨f1.le,small⟩)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc (show 1 ≤ ‖C v‖+1 by linarith)
    (cf one_pos) (show r ∈ Icc _ _ from ⟨f1.le,large⟩)
  have ps := (half_pos pu).trans_le hs.1
  have pt := one_pos.trans_le ht.1
  refine ⟨P (ray s),by simpa [mem_sphere,f] using es,
    P (ray t),by simpa [mem_sphere,f] using et,?_⟩
  rw [inv _ (mem s ps),inv _ (mem t pt),len s ps,len t pt]
  exact ⟨hs.2,ht.1⟩

theorem no_coordinate_pair {P C : E → E} (hp : ContinuousOn P U)
    (hc : Continuous C) (hm : ∀ y, C y ∈ U) (inv : ∀ x ∈ U, C (P x) = x)
    (rev : ∀ y, P (C y) = y) : False := by
  have sub : sphere (0 : E) 1 ⊆ U := by
    intro x hx he
    change x = 0 at he
    simp [he] at hx
  have h1 : (1 : E) ∈ sphere (0 : E) 1 := by simp
  obtain ⟨p,_,m⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨1,h1⟩ (hp.norm.mono sub)
  obtain ⟨a,ha,b,hb,lo,hi⟩ := two_sides hp hc hm inv ((m h1).trans_lt (lt_add_one _))
  have rank : 1 < Module.rank ℝ E := by norm_num [E,rank_fin_fun]
  obtain ⟨y,hy,e⟩ := (isPreconnected_sphere rank 0 _).intermediate_value ha hb
    hc.norm.continuousOn (show (1 : ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
  have h : ‖P (C y)‖ ≤ ‖P p‖ := m (by simpa [mem_sphere] using e : C y ∈ sphere (0 : E) 1)
  rw [rev] at h
  rw [mem_sphere, dist_zero_right] at hy
  linarith

variable (F : Frame)

private lemma flat_bracket (h : Cyclic F (fun _ => 0)) {x : E} (hx : x ∈ U)
    (i j : Fin 3) : lieBracket ℝ (F.X i) (F.X j) x = 0 := by
  obtain ⟨a,b,c⟩ := h x hx
  simp only [zero_smul] at a b c
  fin_cases i <;> fin_cases j <;> first
    | simp [a,b,c]; done
    | rw [lieBracket_swap]; simp [a,b,c]

private lemma symmetric_form (h : Cyclic F (fun _ => 0)) (i : Fin 3)
    (x : E) (hx : x ∈ U) (u v : E) :
    fderiv ℝ (F.θ i) x u v = fderiv ℝ (F.θ i) x v u := by
  have aux (j : Fin 3) (z : E) : fderiv ℝ (F.θ i) x z (F.X j x) =
      - F.θ i x (fderiv ℝ (F.X j) x z) := by
    have d := ((F.cosmooth i).contDiffAt (Uopen.mem_nhds hx)).differentiableAt (by simp)
    have eq : (fun y => F.θ i y (F.X j y)) =ᶠ[𝓝 x] fun _ => if i = j then 1 else 0 := by
      filter_upwards [Uopen.mem_nhds hx] with y hy using F.dual y hy i j
    have D := d.hasFDerivAt.clm_apply (F.dx hx j).hasFDerivAt
    have t := D.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq eq)
    have e := DFunLike.congr_fun t z
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply] at e
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans e)
  have basis (j l : Fin 3) : fderiv ℝ (F.θ i) x (F.X j x) (F.X l x) =
      fderiv ℝ (F.θ i) x (F.X l x) (F.X j x) := by
    rw [aux,aux, sub_eq_zero.mp (show fderiv ℝ (F.X l) x (F.X j x) -
      fderiv ℝ (F.X j) x (F.X l x) = 0 from flat_bracket F h hx j l)]
  rw [F.expand x hx u, F.expand x hx v]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [basis]
  ring

/-- All three complete flows translate single-valued Euclidean coordinates. -/
structure Coordinates where
  p : Fin 3 → E → ℝ
  dp : ∀ i x, x ∈ U → HasFDerivAt (p i) (F.θ i x) x

theorem coordinates (h : Cyclic F (fun _ => 0)) : Nonempty (Coordinates F) := by
  choose p dp using fun i => punctured_primitive _
    ((F.cosmooth i).differentiableOn (by simp)) (symmetric_form F h i)
  exact ⟨p,dp⟩

def Frame.field (j : Fin 3) : Generator where
  V := F.X j
  cd := F.smooth j
  growth := F.growth j

namespace Coordinates

variable {F} (D : Coordinates F) {x : E}

def point (x : E) : E := fun i => D.p i x

lemma diff (hx : x ∈ U) : DifferentiableAt ℝ D.point x :=
  differentiableAt_pi.mpr fun i => (D.dp i x hx).differentiableAt

theorem translate (hx : x ∈ U) (i j : Fin 3) (t : ℝ) :
    D.p i ((F.field j).flow t x) = D.p i x + (if i = j then t else 0) := by
  let a : ℝ := if i = j then 1 else 0
  let f := fun s => D.p i ((F.field j).flow s x) - a * s
  have df (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨d,m⟩ := (F.field j).solves hx s
    have e := (D.dp i _ m).comp_hasDerivAt s d
    have g : HasDerivAt (fun r => D.p i ((F.field j).flow r x)) a s := by
      rw [show a = F.θ i _ ((F.field j).V ((F.field j).flow s x)) from (F.dual _ m i j).symm]
      exact e
    have r := g.sub ((hasDerivAt_id' s).const_mul a)
    rw [mul_one,sub_self] at r
    exact r
  have e := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
    (fun s => (df s).deriv) t 0
  simpa [f,a,ite_mul,sub_eq_iff_eq_add] using e

/-- A smooth map into a fiber of the coordinates is constant. -/
theorem fiber {f : E → E} (df : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (mem : ∀ x ∈ U, f x ∈ U) (eq : ∀ x ∈ U, D.point (f x) = 0) :
    ∃ a, ∀ x ∈ U, f x = a := by
  refine Uopen.exists_is_const_of_fderiv_eq_zero Uconn
    (fun x hx => (df x hx).differentiableWithinAt) ?_
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  have zero (i : Fin 3) : F.θ i (f x) (fderiv ℝ f x v) = 0 := by
    have e : D.p i ∘ f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Uopen.mem_nhds hx] with z hz using congrFun (eq z hz) i
    have h := (D.dp i _ (mem x hx)).comp x (df x hx).hasFDerivAt
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq e)) v
  rw [F.expand _ (mem x hx) (fderiv ℝ f x v)]
  simp [zero]

end Coordinates

namespace Frame

variable (F : Frame) {x : E}

/-- Transport towards the origin of the developing coordinates.
No commutativity of finite-time transports is needed. -/
def remove (a x : E) : E :=
  (F.field 2).flow (-a 2) ((F.field 1).flow (-a 1) ((F.field 0).flow (-a 0) x))

def restore (x a : E) : E :=
  (F.field 0).flow (a 0) ((F.field 1).flow (a 1) ((F.field 2).flow (a 2) x))

lemma remove_mem (hx : x ∈ U) (a : E) : F.remove a x ∈ U :=
  (F.field 2).mem _ ((F.field 1).mem _ ((F.field 0).mem _ hx))

lemma restore_mem (hx : x ∈ U) (a : E) : F.restore x a ∈ U :=
  (F.field 0).mem _ ((F.field 1).mem _ ((F.field 2).mem _ hx))

private lemma step {t : E → ℝ} {f : E → E} (i : Fin 3) (ht : DifferentiableAt ℝ t x)
    (hf : DifferentiableAt ℝ f x) (hm : f x ∈ U) :
    DifferentiableAt ℝ (fun y => (F.field i).flow (t y) (f y)) x :=
  by
    have h := ((F.field i).smooth (t x) hm).differentiableAt (by simp)
    exact h.comp x (ht.prodMk hf)

lemma remove_diff (D : Coordinates F) (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => F.remove (D.point y) y) x := by
  have d (i : Fin 3) : DifferentiableAt ℝ (fun z => -D.point z i) x :=
    (D.dp i x hx).differentiableAt.neg
  have d₀ := F.step 0 (d 0) differentiableAt_id hx
  have h₀ := (F.field 0).mem (-D.point x 0) hx
  have d₁ := F.step 1 (d 1) d₀ h₀
  exact F.step 2 (d 2) d₁ ((F.field 1).mem _ h₀)

lemma restore_cont (hx : x ∈ U) : Continuous (F.restore x) := by
  refine continuous_iff_continuousAt.mpr fun a => DifferentiableAt.continuousAt (𝕜 := ℝ) ?_
  have d (i : Fin 3) : DifferentiableAt ℝ (fun z : E => z i) a :=
    (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).differentiableAt
  have d₂ := F.step 2 (d 2) (differentiableAt_const x) hx
  have h₂ := (F.field 2).mem (a 2) hx
  have d₁ := F.step 1 (d 1) d₂ h₂
  exact F.step 0 (d 0) d₁ ((F.field 1).mem _ h₂)

lemma restore_remove (hx : x ∈ U) (a : E) : F.restore (F.remove a x) a = x := by
  have cancel (j : Fin 3) {y : E} (hy : y ∈ U) :
      (F.field j).flow (a j) ((F.field j).flow (-a j) y) = y := by
    rw [← (F.field j).add _ _ hy,add_neg_cancel,Generator.zero]
  unfold restore remove
  rw [cancel 2 ((F.field 1).mem _ ((F.field 0).mem _ hx)),
    cancel 1 ((F.field 0).mem _ hx),cancel 0 hx]

lemma zero_point (D : Coordinates F) (hx : x ∈ U) : D.point (F.remove (D.point x) x) = 0 := by
  funext i
  unfold Coordinates.point remove
  rw [D.translate ((F.field 1).mem _ ((F.field 0).mem _ hx)),
    D.translate ((F.field 0).mem _ hx),D.translate hx]
  fin_cases i <;> simp

lemma restored_point (D : Coordinates F) (hx : x ∈ U) (e : D.point x = 0) (a : E) :
    D.point (F.restore x a) = a := by
  funext i
  have h : D.p i x = 0 := congrFun e i
  unfold Coordinates.point restore
  rw [D.translate ((F.field 1).mem _ ((F.field 2).mem _ hx)),
    D.translate ((F.field 2).mem _ hx),D.translate hx,h]
  fin_cases i <;> simp

end Frame

/-- A Euclidean developing map would be a homeomorphism. To see injectivity,
remove all coordinates by the three flows and differentiate the resulting map
into the zero fiber. Its differential vanishes everywhere on the connected cover. -/
theorem no_flat (F : Frame) (h : Cyclic F (fun _ => 0)) : False := by
  obtain ⟨D⟩ := coordinates F h
  obtain ⟨z,hz⟩ := D.fiber (fun _ hx => F.remove_diff D hx)
    (fun _ hx => F.remove_mem hx _) (fun _ hx => F.zero_point D hx)
  have e : (1 : E) ∈ U := one_ne_zero
  have m : z ∈ U := hz _ e ▸ F.remove_mem e (D.point 1)
  have n : D.point z = 0 := hz _ e ▸ F.zero_point D e
  exact no_coordinate_pair (P := D.point)
    (fun _ hx => (D.diff hx).continuousAt.continuousWithinAt)
    (F.restore_cont m) (F.restore_mem m)
    (fun x hx => by rw [← hz x hx,F.restore_remove hx]) (F.restored_point D m n)

end TruthMines.Results.RingChiralObstruction
