module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Crossing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sign-changing restriction and a transverse factor give arbitrarily
small closed rectangles with positive margins on the four faces. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

private theorem small {U : Set ℝ} {r : ℝ} (h : U ∈ 𝓝 r) :
    ∃ w : ℝ, 0 < w ∧ Icc (r-w) (r+w) ⊆ U := by
  obtain ⟨e,p,s⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨e/2,half_pos p,?_⟩
  intro t ht
  apply s
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

private theorem ends {f : ℝ × ℝ → ℝ} {l u w q : ℝ} (p : 0 < w) (n : q ≠ 0)
    (ne : ∀ x ∈ Icc l u, ∀ y ∈ Icc (-w) w, |f (x,y)-q| < |q|/2) :
    ∃ c ∈ Icc (-w) w, ∃ d ∈ Icc (-w) w,
      (∀ x ∈ Icc l u, w*(|q|/2) < c*f (x,c)) ∧
      (∀ x ∈ Icc l u, d*f (x,d) < -(w*(|q|/2))) := by
  have a := left_mem_Icc.mpr (neg_le_self p.le)
  have b := right_mem_Icc.mpr (neg_le_self p.le)
  rcases n.lt_or_gt with neg | pos
  · rw [abs_of_neg neg] at ne ⊢
    have low (x) (hx : x ∈ Icc l u) (y) (hy : y ∈ Icc (-w) w) :
        f (x,y) < -(-q/2) := by linarith [(abs_lt.mp (ne x hx y hy)).2]
    refine ⟨-w,a,w,b,?_,?_⟩
    · intro x hx
      linarith only [mul_lt_mul_of_pos_left (low x hx _ a) p]
    · intro x hx
      linarith only [mul_lt_mul_of_pos_left (low x hx _ b) p]
  rw [abs_of_pos pos] at ne ⊢
  have high (x) (hx : x ∈ Icc l u) (y) (hy : y ∈ Icc (-w) w) :
      q/2 < f (x,y) := by linarith [(abs_lt.mp (ne x hx y hy)).1]
  refine ⟨w,b,-w,a,?_,?_⟩
  · intro x hx
    exact mul_lt_mul_of_pos_left (high x hx _ b) p
  · intro x hx
    linarith only [mul_lt_mul_of_pos_left (high x hx _ a) p]

theorem margins {F G Q : ℝ × ℝ → ℝ} {r : ℝ} {U : Set (ℝ × ℝ)}
    (m : U ∈ 𝓝 (r,(0:ℝ))) (nz : Q (r,0) ≠ 0) (cq : ContinuousAt Q (r,0))
    (cm : ∀ᶠ t in 𝓝 r, ContinuousAt (fun y => F (t,y)) 0)
    (cross : Changes (fun t => F (t,0)) r)
    (fact : ∀ᶠ z in 𝓝 (r,(0:ℝ)), G z = z.2 * Q z) :
    ∃ l u w : ℝ, Icc l u ×ˢ Icc (-w) w ⊆ U ∧
      ∃ a ∈ Icc l u, ∃ b ∈ Icc l u, ∃ c ∈ Icc (-w) w, ∃ d ∈ Icc (-w) w,
      ∃ ε : ℝ, 0 < ε ∧
        (∀ y ∈ Icc (-w) w, ε < F (a,y)) ∧ (∀ y ∈ Icc (-w) w, F (b,y) < -ε) ∧
        (∀ x ∈ Icc l u, ε < G (x,c)) ∧ (∀ x ∈ Icc l u, G (x,d) < -ε) := by
  let q := Q (r,0)
  have side : ∀ᶠ z in 𝓝 (r,(0:ℝ)), |Q z-q| < |q|/2 := by
    have p := cq.eventually (Metric.ball_mem_nhds q (half_pos (abs_pos.mpr nz)))
    simpa only [Metric.mem_ball,Real.dist_eq] using p
  obtain ⟨L,hl,W,hw,sub⟩ := mem_nhds_prod_iff.mp
    ((eventually_mem_set.mpr m).and (fact.and side))
  obtain ⟨k,hk,inc⟩ := small hl
  have nh : ∀ᶠ x in 𝓝 r, x ∈ Icc (r-k) (r+k) :=
    Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨a,pa,ha,ca⟩ := (cross.2.and_eventually (nh.and cm)).exists
  obtain ⟨b,pb,hb,cb⟩ := (cross.1.and_eventually (nh.and cm)).exists
  have v : ∀ᶠ y in 𝓝 (0:ℝ), y ∈ W ∧ F (a,0)/2 < F (a,y) ∧ F (b,y) < F (b,0)/2 :=
    (eventually_mem_set.mpr hw).and ((ca.eventually (lt_mem_nhds (half_lt_self pa))).and
      (cb.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨w,p,j⟩ := small v
  simp only [zero_sub,zero_add] at j
  have inside (x) (hx : x ∈ Icc (r-k) (r+k)) (y) (hy : y ∈ Icc (-w) w) :=
    sub (show (x,y) ∈ L ×ˢ W from ⟨inc hx,(j hy).1⟩)
  obtain ⟨c,hc,d,hd,pc,pd⟩ := ends (f := Q) (l := r-k) (u := r+k) p nz
    (fun x hx y hy => (inside x hx y hy).2.2)
  let e := min (min (F (a,0)/2) (-F (b,0)/2)) (w*(|q|/2))
  have ep : 0 < e := lt_min (lt_min (half_pos pa) (half_pos (neg_pos.mpr pb)))
    (mul_pos p (half_pos (abs_pos.mpr nz)))
  refine ⟨r-k,r+k,w,fun z h => (inside z.1 h.1 z.2 h.2).1,a,ha,b,hb,c,hc,d,hd,e,ep,?_,?_,?_,?_⟩
  · intro y hy
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (j hy).2.1
  · intro y hy
    have eh : e ≤ -F (b,0)/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [eh,(j hy).2.2]
  · intro x hx
    rw [(inside x hx c hc).2.1]
    exact lt_of_le_of_lt (min_le_right _ _) (pc x hx)
  · intro x hx
    rw [(inside x hx d hd).2.1]
    exact lt_of_lt_of_le (pd x hx) (neg_le_neg (min_le_right _ _))

end TruthMines.Results.KerrDeSitterKillingObstruction
