module

public import TruthMines.Results.NullFaceAttachment.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integrating the straight-line estimate in the mixed coordinates -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form}
  {a b p : Event} {q : ℝ → Event} {r : ℝ}

/-- A bound on the change of u and the simultaneous change of *all*
target coordinates, measured along an affine mixed segment. -/
structure Straight (K : ℝ) (Y : Chart) (a b p q : Event) : Prop where
  grow : (b.1 - a.1) * (q.2.2-p.2.2) ≤ K * action a b
  dist : ‖Y q - Y p‖^2 ≤ K * (K * action a b - (b.1 - a.1) * (q.2.2-p.2.2))

namespace Crossing

variable (d : Crossing g Y m)
include d

lemma lift_velocity {O : Set Event} (hs : O ⊆ Y.source)
    (hq : Lift (mixed Y) O p (path a b) r q) :
    ∀ t ∈ Icc 0 r, ∃ Z, HasDerivWithinAt q Z (Icc 0 r) t ∧
      (Z.1,Z.2.1,dt Y (q t) Z) = b-a := by
  intro t ht
  exact d.mixed_velocity (hs (hq.loc ht)) (hq.cont t ht)
    ((path_speed a b t).hasDerivWithinAt.congr hq.eqn (hq.eqn t ht))

lemma straight {O : Set Event} (hs : O ⊆ Y.source)
    (hq : Lift (mixed Y) O p (path a b) r q) (hr : r ∈ Icc (0:ℝ) 1) :
    Straight d.K Y a b p (q r) := by
  have hk := d.K_pos
  have he := action_nn a b
  rcases hr.1.eq_or_lt with hz|hz
  · subst r; rw [hq.start]
    exact ⟨by simp; positivity,by simp; positivity⟩
  choose! Z hZ eqZ using d.lift_velocity hs hq
  let B := fun t => d.K * (d.K * action a b * t - (b.1-a.1) * (q t).2.2)
  let B' := fun t => d.K * (d.K * action a b - (b.1-a.1) * (Z t).2.2)
  have hB (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivWithinAt B (B' t) (Icc 0 r) t := by
    have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := Icc (0:ℝ) r)
    have h1 := hi.const_mul (d.K * action a b)
    rw [mul_one] at h1
    exact (h1.sub ((second (second (hZ _ ht))).const_mul (b.1-a.1))).const_mul d.K
  have hY (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivWithinAt (Y ∘ q) (J Y (q t) (Z t)) (Icc 0 r) t :=
    ((d.smooth (hs (hq.loc ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt
      t (hZ t ht)
  have h := chord hz.le (show id (0:ℝ) < id r from hz)
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt) hB hY (by
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      refine ⟨zero_lt_one,?_⟩
      have hb := d.mixed_rate (hs (hq.loc ht')) (Z t)
      have hv : (Z t).1 = b.1-a.1 := congrArg Prod.fst (eqZ t ht')
      have hx : (Z t).2.1 = b.2.1-a.2.1 := congrArg (fun y : Event => y.2.1) (eqZ t ht')
      have hd : dt Y (q t) (Z t) = b.2.2-a.2.2 :=
        congrArg (fun y : Event => y.2.2) (eqZ t ht')
      rw [hv,hx,hd] at hb
      rw [one_mul]; exact hb)
  simp only [comp_apply,id_eq,sub_zero,hq.start] at h
  have h0 : 0 ≤ B r - B 0 :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) hz
  have hh : B r - B 0 ≤ d.K * (d.K * action a b - (b.1 - a.1) *
      ((q r).2.2-p.2.2)) := by
    unfold B
    rw [hq.start]
    linarith only [mul_le_mul_of_nonneg_left hr.2
      (show 0 ≤ d.K^2 * action a b by positivity)]
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (h0.trans hh) hk),
    h.trans ((mul_le_of_le_one_left h0 hr.2).trans hh)⟩

end Crossing

lemma path_coordinates (a b : Event) (t : ℝ) :
    (path a b t).1 = a.1 + t * (b.1 - a.1) ∧
    (path a b t).2.1 = a.2.1 + t • (b.2.1 - a.2.1) ∧
    (path a b t).2.2 = a.2.2 + t * (b.2.2 - a.2.2) := ⟨rfl,rfl,rfl⟩

lemma path_mem_ball {R : ℝ} (ha : ‖a‖ < R) (hb : ‖b‖ < R) (ht : r ∈ Icc (0:ℝ) 1) :
    ‖path a b r‖ < R := by
  have h := convex_ball (0:Event) R (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hb)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc,← smul_sub] at h
  exact mem_ball_zero_iff.mp h

end TruthMines.Results.NullFaceAttachment
