module

public import TruthMines.Results.TwoPoint.Density
public import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # All linear projections of the omitted set are null -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

theorem proj_dist (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) {p q : Plane}
    {r : ℝ} (h : q ∈ ball p r) : |proj a b q - proj a b p| ≤ 2*r := by
  obtain ⟨hx,hy⟩ := mem_box.mp h
  rw [proj, proj, show a*q.1 + b*q.2 - (a*p.1 + b*p.2) =
    a*(q.1-p.1) + b*(q.2-p.2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg (q.1-p.1))
  have h₂ := mul_le_mul_of_nonneg_right hb (abs_nonneg (q.2-p.2))
  linarith

theorem proj_ball (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (p : Plane) (r : ℝ) :
    volume (proj a b '' ball p (4*r)) ≤ 320 * ENNReal.ofReal (r/20) := by
  let c := proj a b p
  have hh : proj a b '' ball p (4*r) ⊆ Icc (c - 8*r) (c + 8*r) := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hl,hu⟩ := abs_le.mp (proj_dist a b ha hb hq)
    unfold c
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hh).trans ?_
  rw [Real.volume_Icc, show c+8*r-(c-8*r) = 320*(r/20) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 320), ENNReal.ofReal_ofNat]

theorem Embedded.proj_open_cover (h : C.Embedded S) (hs : Sparse S) (hf : C.Full)
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) {A U : Set Plane}
    (hA : A ⊆ S) (hu : IsOpen U) (hau : A ⊆ U) :
    volume (proj a b '' A) ≤ 320 * C.length U := by
  have hr : ∀ p ∈ A, ∃ r : ℝ, (0 < r ∧ r ≤ 1) ∧ ball p r ⊆ U := by
    intro p hp
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu p (hau hp)
    exact ⟨min r 1, ⟨lt_min hr zero_lt_one, min_le_right _ _⟩,
      (ball_subset_ball (min_le_left _ _)).trans hsub⟩
  choose! R hR hsub using hr
  obtain ⟨D,hD,hdis,hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball A id R 1
      (fun p hp => (hR p hp).2) 4 (by norm_num)
  have hc := hdis.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun p hp => ⟨p, mem_ball_self (hR p (hD hp)).1⟩)
  have him : proj a b '' A ⊆ ⋃ q ∈ D, proj a b '' ball q (4*R q) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hs⟩ := hcover p hp
    exact mem_biUnion hq ⟨p,hs (mem_ball_self (hR p hp).1),rfl⟩
  have hd (q : D) : ENNReal.ofReal (R q / 20) ≤ C.length (ball q (R q)) := by
    have h₀ := (hR q (hD q.property)).1
    have hh := h.density hs hf (hA (hD q.property)) (show 0 < R q / 10 by positivity)
    rwa [show 10 * (R q / 10) = R q by ring, show R q / 10 / 2 = R q / 20 by ring] at hh
  calc
    _ ≤ _ := measure_mono him
    _ ≤ _ := measure_biUnion_le volume hc (fun q => proj a b '' ball q (4*R q))
    _ ≤ ∑' q : D, 320 * C.length (ball q (R q)) := by
      exact ENNReal.tsum_le_tsum (fun q => (proj_ball a b ha hb q (R q)).trans
        (mul_le_mul_right (hd q) _))
    _ ≤ _ := by
      simp only [id_eq] at hdis
      rw [ENNReal.tsum_mul_left, ← measure_biUnion hc hdis (fun _ _ => isOpen_ball.measurableSet)]
      exact mul_le_mul_right (measure_mono (iUnion₂_subset fun q hq => hsub q (hD hq))) _

theorem Embedded.proj_null (h : C.Embedded S) (hs : Sparse S) (hf : C.Full)
    (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : volume (proj a b '' (S \ C.trace)) = 0 := by
  let := h.locallyFinite hs
  by_contra hn
  have h₀ := ENNReal.div_pos hn (by norm_num : (320 : ℝ≥0∞) ≠ ∞)
  obtain ⟨U,hU,hu,hlt⟩ := C.traceᶜ.exists_isOpen_lt_of_lt _ (h.compl_null.trans_lt h₀)
  have hh := (h.proj_open_cover hs hf a b ha hb sdiff_subset hu
    (show S \ C.trace ⊆ U from fun _ ht => hU ht.2)).trans_lt
    (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hlt)
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)] at hh
  exact lt_irrefl _ hh

end Curve

end TruthMines.Results.TwoPoint
