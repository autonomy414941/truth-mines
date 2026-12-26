module

public import TruthMines.Results.NullFaceAttachment.Action
public import TruthMines.Results.NullFaceAttachment.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Lifting verticals from the exit chart -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

def ray (Y : Chart) (z : Space) (t : ℝ) : Event := Y.symm (t,z)

def line (Y : Chart) (z : Space) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, (t,z) ∈ Y.target

/-- Intrinsic bounds on the endpoints of a lifted chart vertical. -/
structure Rates (K : ℝ) (p q : Event) (dt : ℝ) : Prop where
  v : p.1 ≤ q.1
  u : p.2.2 ≤ q.2.2
  time : dt ^ 2 ≤ K * (q.1 - p.1) * (q.2.2 - p.2.2)
  angle : ‖q.2.1 - p.2.1‖ ^ 2 ≤
    K * (q.1 - p.1) * ((q.1 - p.1) + (q.2.2 - p.2.2))

namespace Rates

variable {k t : ℝ} {p q : Event}

lemma short (h : Rates k p q t) (hp : p ∈ interiorBox) (hq : q ∈ interiorBox) (hk : 0 < k) :
    t ^ 2 ≤ 3*k*(q.1-p.1) ∧ ‖q.2.1 - p.2.1‖ ^ 2 ≤ 3*k*(q.1-p.1) := by
  have hv := mul_nonneg hk.le (sub_nonneg.mpr h.v)
  have hu : q.2.2 - p.2.2 < 2 := by linarith [(abs_lt.mp (coord_u hp)).1,
    (abs_lt.mp (coord_u hq)).2]
  exact ⟨h.time.trans (by linarith only [mul_le_mul_of_nonneg_left (show
    q.2.2 - p.2.2 ≤ 3 by linarith) hv]), h.angle.trans (by
      linarith only [mul_le_mul_of_nonneg_left (show
        q.1 - p.1 + (q.2.2 - p.2.2) ≤ 3 by linarith [hp.1,hq.2.1]) hv])⟩

end Rates

variable {g : Optical} {Y : Chart} {m : Event → Form} {a b t : ℝ} {z : Space}

lemma line.mono {a' b' : ℝ} (h : line Y z a b) (ha : a ≤ a') (hb : b' ≤ b) :
    line Y z a' b' := fun s hs => h s (Icc_subset_Icc ha hb hs)

lemma ray_src (h : (t,z) ∈ Y.target) : ray Y z t ∈ Y.source := Y.map_target h

lemma ray_image (h : (t,z) ∈ Y.target) : Y (ray Y z t) = (t,z) := Y.right_inv h

lemma line.src (h : line Y z a b) (ht : t ∈ Icc a b) : ray Y z t ∈ Y.source :=
  ray_src (h t ht)

namespace Overlap

variable (d : Overlap g Y m)
include d

lemma ray_deriv (h : (t,z) ∈ Y.target) :
    HasDerivAt (ray Y z) (vertical Y (ray Y z t)) t := by
  rw [vertical,ray_image h]
  exact ((d.inverse _ h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t,z)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

end Overlap

namespace Crossing

variable (d : Crossing g Y m)
include d

lemma v_increasing (h : line Y z a b) :
    StrictMonoOn (fun t => (ray Y z t).1) (Icc a b) :=
  strict_on (fun t ht => fstD (d.hit.ray_deriv (h t ht))) fun _ ht => d.vpos (h.src ht)

lemma u_increasing (h : line Y z a b) :
    StrictMonoOn (fun t => (ray Y z t).2.2) (Icc a b) :=
  strict_on (fun t ht => sndD (sndD (d.hit.ray_deriv (h t ht)))) fun _ ht => d.upos (h.src ht)

lemma rates (h : line Y z a b) (hab : a ≤ b) :
    Rates d.K (ray Y z a) (ray Y z b) (b-a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨le_rfl,le_rfl,by simp, by simp⟩
  have hs := left_mem_Icc.mpr hab.le
  have he := right_mem_Icc.mpr hab.le
  have hv := d.v_increasing h hs he hab
  have hu := d.u_increasing h hs he hab
  have hD (s : ℝ) (hs : s ∈ Icc a b) := d.hit.ray_deriv (h s hs)
  have hv' (s : ℝ) (hs : s ∈ Icc a b) := (fstD (hD s hs)).hasDerivWithinAt (s := Icc a b)
  have hu' (s : ℝ) (hs : s ∈ Icc a b) :=
    (sndD (sndD (hD s hs))).hasDerivWithinAt (s := Icc a b)
  refine ⟨hv.le,hu.le,?_,?_⟩
  · have hi := chord hab.le hv hv' (fun s hs => (hu' s hs).const_mul d.K)
      (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt) (by
        intro s hs
        have hp := h.src (Ico_subset_Icc_self hs)
        refine ⟨d.vpos hp, ?_⟩
        rw [norm_one,one_pow]
        linarith only [(d.vertical_rates hp).1])
    rw [Real.norm_eq_abs, sq_abs] at hi
    linarith only [hi]
  · have hi := chord hab.le hv hv' (fun s hs => ((hv' s hs).add (hu' s hs)).const_mul d.K)
      (fun s hs => (fstD (sndD (hD s hs))).hasDerivWithinAt) (by
        intro s hs
        have hp := h.src (Ico_subset_Icc_self hs)
        refine ⟨d.vpos hp, ?_⟩
        linarith only [(d.vertical_rates hp).2])
    simp only [Pi.add_apply] at hi
    linarith only [hi]

lemma rates_short (h : line Y z a b) (hab : a ≤ b) :
    (b-a)^2 ≤ 3*d.K*((ray Y z b).1-(ray Y z a).1) ∧
    ‖(ray Y z b).2.1 - (ray Y z a).2.1‖^2 ≤ 3*d.K*((ray Y z b).1-(ray Y z a).1) :=
  (d.rates h hab).short (d.hit.source (h.src (left_mem_Icc.mpr hab)))
    (d.hit.source (h.src (right_mem_Icc.mpr hab))) d.K_pos

end Crossing

end TruthMines.Results.NullFaceAttachment
