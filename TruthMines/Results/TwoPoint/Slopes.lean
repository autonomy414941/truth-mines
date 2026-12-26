module

public import TruthMines.Results.TwoPoint.Planar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Good directions and their joint measurability -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

def direction (p q : Plane) := (q.2-p.2)/(q.1-p.1)

theorem chord (p q : Plane) (m : ℝ) :
    level m q - level m p = q.2 - p.2 - m * (q.1-p.1) := by
  unfold level; ring

theorem chord_eq (h : q.1 ≠ p.1) (m : ℝ) :
    level m q - level m p = (direction p q - m) * (q.1 - p.1) := by
  rw [chord, sub_mul, direction, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem level_eq (h : q.1 ≠ p.1) : level m q = level m p ↔ direction p q = m := by
  rw [← sub_eq_zero, chord_eq h, mul_eq_zero, or_iff_left (sub_ne_zero.mpr h), sub_eq_zero]

theorem same_first (he : level m q = level m p) (h : q.1 = p.1) : q = p := by
  unfold level at he
  rw [h] at he
  exact Prod.ext h (sub_left_inj.mp he)

theorem two_levels (hs : Sparse E) (m : ℝ) : AtMostTwo E (level m) := by
  rw [show level m = proj (-m) 1 from by ext p; simp [level, proj, sub_eq_neg_add]]
  exact hs (-m) 1 (.inr one_ne_zero)

def isolated (E : Set Plane) (p : Plane) (m : ℝ) :=
  ∀ q ∈ E, level m q = level m p → q = p

def pairs (E : Set Plane) := {z : Plane × Plane | (z.1 ∈ E ∧ z.2 ∈ E) ∧ z.2.1 ≠ z.1.1}

def ray (z : Plane × Plane) : Plane × ℝ := (z.1, direction z.1 z.2)

theorem measurable_isolated (he : MeasurableSet E) (hs : Sparse E) :
    MeasurableSet {z : Plane × ℝ | z.1 ∈ E ∧ isolated E z.1 z.2} := by
  have hp : MeasurableSet (pairs E) := (he.prod he).inter
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).compl
  have hi : InjOn ray (pairs E) := by
    rintro ⟨p,q⟩ ⟨⟨hp,hq⟩,hne⟩ ⟨u,v⟩ ⟨⟨_,hv⟩,hne'⟩ hh
    change q.1 ≠ p.1 at hne
    obtain ⟨rfl,heq⟩ := Prod.mk.inj hh
    change v.1 ≠ p.1 at hne'
    have h := two_levels hs (direction p q) p hp q hq v hv
      ((level_eq hne).mpr rfl).symm ((level_eq hne').mpr heq.symm).symm
    exact Prod.ext rfl ((h.resolve_left (fun h => hne (congr_arg Prod.fst h.symm))).resolve_left
      (fun h => hne' (congr_arg Prod.fst h.symm)))
  have hr := hp.image_of_measurable_injOn (show Measurable ray by
    unfold ray direction; fun_prop) hi
  convert (measurable_fst he).diff hr using 1
  ext ⟨p,m⟩
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    rintro ⟨⟨u,v⟩,⟨⟨_,hv⟩,hne⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hne (congr_arg Prod.fst (h _ hv ((level_eq hne).mpr rfl)))
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro q hq he
    by_cases hn : q.1 = p.1
    · exact same_first he hn
    · exact (h ⟨(p,q),⟨⟨hp,hq⟩,hn⟩,Prod.ext rfl ((level_eq hn).mp he)⟩).elim

def regular (μ : Measure Plane) (m b K : ℝ) :=
  ∀ r : ℚ, 0 < r → μ (level m ⁻¹' closedBall b r) ≤ ENNReal.ofReal (K*r)

def good (μ : Measure Plane) (E : Set Plane) (K : ℝ) (p : Plane) :=
  {m | (p ∈ E ∧ isolated E p m) ∧ regular μ m (level m p) K}

theorem measurable_good [SFinite μ] (he : MeasurableSet E) (hs : Sparse E) (K : ℝ) :
    MeasurableSet {z : Plane × ℝ | z.2 ∈ good μ E K z.1} := by
  apply (measurable_isolated he hs).inter
  change MeasurableSet {z : Plane × ℝ | ∀ r : ℚ, 0 < r →
    μ (level z.2 ⁻¹' closedBall (level z.2 z.1) r) ≤ ENNReal.ofReal (K*r)}
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  by_cases hr : 0 < r
  · simp only [hr, true_implies]
    apply measurableSet_le _ measurable_const
    have hh : MeasurableSet {w : (Plane × ℝ) × Plane |
        dist (level w.1.2 w.2) (level w.1.2 w.1.1) ≤ r} := by
      apply measurableSet_le _ measurable_const
      unfold level; fun_prop
    exact measurable_measure_prodMk_left hh
  · simp [hr]

theorem regular.bound (h : regular μ m (level m p) K) (hk : 0 ≤ K) (hr : 0 < r) :
    μ (level m ⁻¹' closedBall (level m p) r) ≤ ENNReal.ofReal (2*K*r) := by
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (show r < 2*r by linarith)
  have hp : 0 < s := by exact_mod_cast hr.trans hs
  refine (measure_mono (preimage_mono (closedBall_subset_closedBall hs.le))).trans
    ((h s hp).trans (ENNReal.ofReal_le_ofReal ?_))
  nlinarith

end Projection

end TruthMines.Results.TwoPoint
