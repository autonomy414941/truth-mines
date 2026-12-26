module

public import TruthMines.Results.WeakNullPatchEnergy.PulseBounds
public import TruthMines.Results.WeakNullPatchEnergy.BoxEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pointwise finiteness versus divergence on every open patch -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open Optical

variable {r t : ℝ} {p : Event}

/-- Every fixed-angle ray has finite energy, even without restricting v. -/
lemma finite_rays (u : ℝ) (hu : u ∈ seg 1) (x : Plane) (hx : x ∈ disc 1) :
    IntegrableOn (fun v => pulse.size (v,x,u) ^ 2) (Ico (-1) 0) := by
  let D := κ * |x.1|^5 / (x.1^4)^2
  have hc : ContinuousOn (fun v => pulse.size (v,x,u) ^ 2) (Ico (-1) 0) := by
    intro v hv
    exact (((regular (v,x,u) ⟨hv,hx,hu⟩).size_cont.comp
      (f := fun v => (v,x,u)) (along_v x u v).continuousAt).pow 2).continuousWithinAt
  have h : IntegrableOn (fun _ : ℝ => (3*D)^2) (Ico (-1) 0) :=
    integrableOn_const (by simp)
  refine Integrable.mono' h (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have hp : (v,x,u) ∈ slab := ⟨hv,hx,hu⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (size_nonneg _ _)
  have h₁ := q_major hp ex ex
  have h₂ := q_major hp ex ey
  have h₃ := q_major hp ey ey
  have h₄ : |wv (v,x,u)| ≤ D := ray_bound hp
  simp only [norm_ex,norm_ey,mul_one] at h₁ h₂ h₃
  unfold size
  linarith

def rectangle (r t : ℝ) : Set (ℝ × Plane) :=
  Icc (-(2*t^4)) (-(t^4)) ×ˢ Icc t (2*t) ×ˢ seg r

lemma rect_compact (r t : ℝ) : IsCompact (rectangle r t) :=
  isCompact_Icc.prod (isCompact_Icc.prod (seg_compact r))

lemma rect_volume (hr : 0 < r) (ht : 0 < t) :
    volume.real (rectangle r t) = t^5 * (2*r) := by
  unfold rectangle seg
  rw [Measure.volume_eq_prod ℝ Plane,measureReal_prod_prod,
    Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by linarith [show 0 < t^4 by positivity]),
    Real.volume_real_Icc_of_le (by linarith),Real.volume_real_Icc_of_le (by linarith)]
  ring

lemma rect_cut (hr : r ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) (ht' : 2*t ≤ r) :
    rectangle r t ⊆ cut r := by
  have h1 : t^4 ≤ t := pow_le_of_le_one ht.le (by linarith [hr.2]) (by decide)
  rw [cut,disc_prod]
  intro z hz
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := hz
  exact ⟨⟨by linarith,b.trans_lt (neg_lt_zero.mpr (by positivity))⟩,
    ⟨by linarith [hr.1],d.trans ht'⟩,e⟩

lemma size_lower (hp : p ∈ slab) (ht : 0 < t)
    (hv : -(2*t^4) ≤ p.1) (hx : p.2.1.1 ∈ Icc t (2*t)) :
    (κ/1296) / t^3 ≤ pulse.size p := by
  have hd : denom p ≤ 18*t^4 := by
    have h := pow_le_pow_left₀ (ht.le.trans hx.1) hx.2 4
    unfold denom
    linarith
  have hκ := κpos
  have hw : κ * t^5 / (18*t^4)^2 ≤ |wv p| := by
    rw [wv_abs hp,abs_of_pos (ht.trans_le hx.1)]
    exact div_le_div₀ (by have := ht.trans_le hx.1; positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx.1 5) hκ.le) (sq_pos_of_pos (dpos hp))
      (pow_le_pow_left₀ (dpos hp).le hd 2)
  have he : pulse.Q p ex ey = wv p / 4 := by simp [q_eq,B,ex,ey]
  have he' : |pulse.Q p ex ey| = |wv p| / 4 := by rw [he,abs_div]; norm_num
  calc
    _ = (κ * t^5 / (18*t^4)^2) / 4 := by field_simp; ring
    _ ≤ |wv p| / 4 := by gcongr
    _ ≤ pulse.size p := by
      rw [← he']
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)

def energy (z : ℝ × Plane) := pulse.size (z.1,z.2,0) ^ 2

lemma lower_integral (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t) (ht' : 2*t ≤ r)
    (hi : IntegrableOn energy (cut r)) :
    2*r*(κ/1296)^2 ≤ (∫ z in cut r, energy z) * t := by
  have hsub := rect_cut hr ht ht'
  have hc := rect_compact r t
  have h : IntegrableOn (fun _ => ((κ/1296) / t^3)^2) (rectangle r t) :=
    integrableOn_const hc.measure_lt_top.ne
  have hκ := κpos
  have h1 := setIntegral_mono_on h (hi.mono_set hsub) hc.measurableSet
    (fun z hz => pow_le_pow_left₀ (by positivity) (size_lower (central hr (hsub hz))
      ht hz.1.1 hz.2.1) 2)
  have h2 := h1.trans (restrict_nonnegative (cut_meas r) hsub hi (fun _ _ => sq_nonneg _))
  rw [setIntegral_const,smul_eq_mul,rect_volume hr.1 ht] at h2
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 ht.le)
  exact le_of_eq (by field_simp)

lemma infinite_patch : ¬ pulse.finitePatch := by
  rintro ⟨r,hr,hi⟩
  let A := ∫ z in cut r, energy z
  let B := 2*r*(κ/1296)^2
  have ha : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hb : 0 < B := by have := hr.1; have := κpos; unfold B; positivity
  let t := min (r/2) (B / (A+1))
  have ht : 0 < t := lt_min (half_pos hr.1) (by positivity)
  have ht' : t ≤ r/2 := min_le_left _ _
  have ht'' : t * (A+1) ≤ B := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h : B ≤ A*t := lower_integral hr ht (by linarith) hi
  linarith

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

