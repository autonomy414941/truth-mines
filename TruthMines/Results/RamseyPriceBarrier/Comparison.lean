module

public import TruthMines.Results.RamseyPriceBarrier.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing all continuous profiles with one concave polygon

At a negative minimum of the difference from a homogeneous concave
comparison function, its two supporting inequalities pass to the
unknown profile. Concavity is needed only for the comparison function.
-/

@[expose] public section

open Real Set

namespace TruthMines.Results.RamseyPriceBarrier

abbrev Plane := ℝ → ℝ → ℝ

structure Shape (P : Plane) : Prop where
  cont : Continuous (fun x => P x (1-x))
  symm : ∀ a b, P a b = P b a
  scale : ∀ t a b, 0 ≤ t → P (t*a) (t*b) = t * P a b
  blend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b c d,
    t*P a b + (1-t)*P c d ≤ P (t*a+(1-t)*c) (t*b+(1-t)*d)

def Witness (P : Plane) (x : ℝ) : Prop :=
  ∃ q ∈ Ioo (0 : ℝ) 1, ∃ p ∈ Ioo (0 : ℝ) 1,
  ∃ r ∈ Ioo (0 : ℝ) x, ∃ s ∈ Ioo (0 : ℝ) (1-x),
    (r+s)*q = r ∧ P x (1-x) ≤ (r+s)*entropy q ∧
    P x (1-x) ≤ P (x-r) (1-x) - r*log p ∧
    P x (1-x) ≤ P x (1-x-s) - s*log (1-p)

variable {P : Plane} {F : ℝ → ℝ} {x : ℝ}

theorem Witness.flip (hp : Shape P) (h : Witness P x) : Witness P (1-x) := by
  obtain ⟨q,hq,p,hp',r,hr,s,hs,e,h₀,h₁,h₂⟩ := h
  have hh {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : 1-a ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  refine ⟨1-q, hh hq, 1-p, hh hp', s, hs, r, by rwa [sub_sub_cancel], ?_⟩
  rw [sub_sub_cancel, entropy_flip, sub_sub_cancel, hp.symm (1-x) x, hp.symm (1-x-s) x,
    hp.symm (1-x) (x-r), add_comm s r]
  exact ⟨by linarith,h₀,h₂,h₁⟩

private theorem to_profile (hp : Shape P)
    (hmin : ∀ y ∈ Icc (0 : ℝ) 1, F x - P x (1-x) ≤ F y - P y (1-y))
    (hneg : F x < P x (1-x)) {u v t a : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) (ht' : t ≤ 1) (hs : u+v = t)
    (h : P x (1-x) ≤ P u v - a) : F x ≤ t * F (u/t) - a := by
  have he : u/t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu ht.le, (div_le_one ht).mpr (by linarith)⟩
  have hc := hp.scale t (u/t) (1-u/t) ht.le
  rw [mul_div_cancel₀ _ ht.ne', mul_sub, mul_one, mul_div_cancel₀ _ ht.ne',
    show t-u = v by linarith] at hc
  have hh := mul_le_mul_of_nonneg_left (hmin _ he) ht.le
  linarith only [h, hc, hh, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (sub_nonpos.mpr hneg.le)]

private theorem shorter (hp : Shape P) {a b c d r t L : ℝ}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r)
    (h : P a b ≤ P (a-r*c) (b-r*d) - r*L) :
    P a b ≤ P (a-t*c) (b-t*d) - t*L := by
  have he : t/r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.le hr.le, (div_le_one hr).mpr htr.le⟩
  have hb := hp.blend _ he (a-r*c) (b-r*d) a b
  have eq (z w : ℝ) : t/r*(z-r*w)+(1-t/r)*z = z-t*w := by field_simp; ring
  rw [eq,eq] at hb
  have hh := mul_le_mul_of_nonneg_left h he.1
  rw [mul_sub, ← mul_assoc (t/r) r, div_mul_cancel₀ _ hr.ne'] at hh
  linarith

private theorem impossible_min (hf : Cover F) (hp : Shape P)
    (hmin : ∀ y ∈ Icc (0 : ℝ) 1, F x - P x (1-x) ≤ F y - P y (1-y))
    (hneg : F x < P x (1-x)) (hx : x ∈ Ioo (1/100 : ℝ) (99/100))
    (h : Witness P x) : False := by
  obtain ⟨q,hq,p,hp',r,hr,s,hs,e,h₀,h₁,h₂⟩ := h
  have hl : 0 < x := by linarith [hx.1]
  have hu : x < 1 := by linarith [hx.2]
  have left (t : ℝ) (ht : 0 < t) (ht' : t < x)
      (h : P x (1-x) ≤ P (x-t) (1-x) - t*log p) :
      F x ≤ (1-t)*F ((x-t)/(1-t)) - t*log p :=
    to_profile hp hmin hneg (by linarith) (sub_nonneg.mpr hu.le)
      (by linarith) (by linarith) (by ring) h
  have right (t : ℝ) (ht : 0 < t) (ht' : t < 1-x)
      (h : P x (1-x) ≤ P x (1-x-t) - t*log (1-p)) :
      F x ≤ (1-t)*F (x/(1-t)) - t*log (1-p) :=
    to_profile hp hmin hneg hl.le (by linarith) (by linarith) (by linarith) (by ring) h
  have eligible : Eligible F x p := by
    refine ⟨min r s, lt_min hr.1 hs.1, ?_⟩
    intro t ht ht'
    obtain ⟨htr,hts⟩ := lt_min_iff.mp ht'
    constructor
    · apply left t ht (htr.trans hr.2)
      simpa only [mul_zero, mul_one, sub_zero] using
        shorter (c := 1) (d := 0) (a := x) (b := 1-x) (L := log p) hp hr.1 ht htr
          (by simpa only [mul_zero, mul_one, sub_zero] using h₁)
    · apply right t ht (hts.trans hs.2)
      simpa only [mul_zero, mul_one, sub_zero] using
        shorter (c := 0) (d := 1) (a := x) (b := 1-x) (L := log (1-p)) hp hs.1 ht hts
          (by simpa only [mul_zero, mul_one, sub_zero] using h₂)
  exact no_offer ⟨hl,hu⟩ hq hr hs e (hneg.le.trans h₀)
    (left _ hr.1 hr.2 h₁) (right _ hs.1 hs.2 h₂) (hf.2.2 x hx p hp' eligible)

/-- The comparison controls the entire profile even when it is not concave. -/
theorem compare_profile (hf : Cover F) (hp : Shape P)
    (hedge : ∀ t ∈ Icc (0 : ℝ) (1/100), P t (1-t) ≤ (9/2)*t)
    (hw : ∀ t ∈ Icc (1/100 : ℝ) (1/2), Witness P t) :
    ∀ y ∈ Icc (0 : ℝ) 1, P y (1-y) ≤ F y := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) (hf.1.sub hp.cont.continuousOn)
  change ∀ t ∈ Icc (0 : ℝ) 1, F x - P x (1-x) ≤ F t - P t (1-t) at hmin
  intro y hy
  by_contra! h
  have hneg : F x < P x (1-x) := by linarith [hmin y hy]
  have h₁ : 1/100 < x := by
    by_contra! he
    have hh := hedge x ⟨hx.1,he⟩
    exact hneg.not_ge (hh.trans (hf.2.1 x ⟨hx.1,he⟩).1)
  have h₂ : x < 99/100 := by
    by_contra! he
    have ht : 1-x ∈ Icc (0 : ℝ) (1/100) := ⟨by linarith [hx.2], by linarith⟩
    have hh := (hedge _ ht).trans (hf.2.1 _ ht).2
    rw [sub_sub_cancel,hp.symm] at hh
    exact hneg.not_ge hh
  apply impossible_min hf hp hmin hneg ⟨h₁,h₂⟩
  rcases le_total x (1/2) with hc | hc
  · exact hw _ ⟨h₁.le,hc⟩
  · simpa only [sub_sub_cancel] using
      (hw (1-x) ⟨by linarith, by linarith⟩).flip hp

end TruthMines.Results.RamseyPriceBarrier
