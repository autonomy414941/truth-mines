module

public import TruthMines.Results.WeakNullPatchEnergy.TraceFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Absorption on late strips by the small tail of the incoming envelope -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {d : Data g Y} {B a b l q v r : ℝ}

namespace Data

variable (d : Data g Y)

lemma h_nonneg {v : ℝ} (hv : v ∈ Ico (-1) 0) : 0 ≤ d.h v :=
  zero_le_one.trans (d.hh v hv)

lemma tail_small (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 < a) :
    ∃ l ∈ Ioo (-r) 0, (∫ v in Ico l 0, d.h v) < a := by
  have hc := prim_cont d.ih 0 (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)
  have hlim : Tendsto (prim d.h) (𝓝[<] 0) (𝓝 (prim d.h 0)) :=
    hc.mono_of_mem_nhdsWithin (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
      exact Ioo_subset_Icc_self ht)
  obtain ⟨l, hl, hp⟩ := (Eventually.and
    (show ∀ᶠ l : ℝ in 𝓝[<] 0, l ∈ Ioo (-r) 0 from Ioo_mem_nhdsLT (neg_lt_zero.mpr hr))
    (hlim.eventually (lt_mem_nhds (by linarith : prim d.h 0 - a < prim d.h 0)))).exists
  have h1 := (neg_le_neg hr').trans hl.1.le
  have h2 := hl.2.le
  have hi : IntegrableOn d.h (Icc (-1) 0) :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).mpr d.ih
  have hu : IntervalIntegrable d.h volume (-1) l := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le h1]
    exact hi.mono_set (Icc_subset_Icc le_rfl h2)
  have hv : IntervalIntegrable d.h volume l 0 := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact hi.mono_set (Icc_subset_Icc h1 le_rfl)
  refine ⟨l,hl,?_⟩
  rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h2]
  unfold prim at hp
  linarith only [hp,intervalIntegral.integral_add_adjacent_intervals hu hv]

end Data

namespace Window
variable (W : Window d)

def startBound (W : Window d) (B l : ℝ) :=
  (∫ x in disc W.r, W.traceMass (l,x,0)) +
    (volume.real (disc W.r) * (5*d.C+8*d.C*B)) * ∫ s in Ico (-1) 0, d.h s

lemma start_nonneg (hb : 0 ≤ B) : 0 ≤ W.startBound B l := by
  have hf : 0 ≤ ∫ x in disc W.r, W.traceMass (l,x,0) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (mul_nonneg W.η.nonneg W.η.nonneg) (soft_positive _).le
  have ht := setIntegral_nonneg (μ := volume) (s := Ico (-1) 0) measurableSet_Ico
    (fun v hv => d.h_nonneg hv)
  have hc := d.cpos
  have hm : 0 ≤ volume.real (disc W.r) := ENNReal.toReal_nonneg
  unfold startBound
  positivity

lemma mass_growth (hB : 0 ≤ B)
    (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hl : -W.r ≤ l) (hq : q < 0) (hlq : l ≤ q) :
    (∫ x in disc W.r, W.traceMass (q,x,0)) ≤ W.startBound B l +
      d.C * ∫ z in band W.r l q, W.energy z := by
  have hs : Icc l q ⊆ Ico (-W.r) 0 := fun _ h => ⟨hl.trans h.1, h.2.trans_lt hq⟩
  have hs' : Icc l q ⊆ Ico (-1) 0 := hs.trans (Ico_subset_Ico (neg_le_neg W.le_one) le_rfl)
  have hS := band_cut hl hq
  let f v x := W.traceMass (v,x,0)
  let j v x := dv W.traceMass (v,x,0)
  let e v x := W.energy (v,x)
  let A := volume.real (disc W.r) * (5*d.C+8*d.C*B)
  have hc := d.cpos
  have hm : 0 ≤ volume.real (disc W.r) := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hcj : ContinuousOn (uncurry j) (band W.r l q) := W.traceDv_cont.mono hS
  have hce : ContinuousOn (uncurry e) (band W.r l q) := W.energy_cont.mono hS
  have hj := (compact_mean isCompact_Icc (disc_compact _) hcj).integrableOn_compact
    (μ := volume) isCompact_Icc
  have he := (compact_mean isCompact_Icc (disc_compact _) hce).integrableOn_compact
    (μ := volume) isCompact_Icc
  have hh := d.ih.mono_set hs'
  have h := setIntegral_mono_on hj ((he.const_mul d.C).add (hh.const_mul A))
    measurableSet_Icc (fun _ hv => W.traceDv_le hB hη (hs hv))
  have hdt : ∀ v ∈ Icc l q, ∀ x ∈ disc W.r, HasDerivAt (fun s => f s x) (j v x) v := by
    intro t ht x hx
    have hp := central W.hr (z := (t,x)) ⟨hs ht,hx⟩
    exact ((W.traceMass_smooth hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s,x,(0 : ℝ))) t (along_v _ _ _)
  simp only [Pi.add_apply] at h
  rw [time_FTC (f := f) hlq (disc_compact W.r) (W.traceMass_cont.mono hS) hcj hdt,
    integral_add (he.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul,
    ← compact_fubini isCompact_Icc (disc_compact _) hce] at h
  have hhh := restrict_nonnegative measurableSet_Ico hs' d.ih (fun _ hv => d.h_nonneg hv)
  change (∫ x in disc W.r, f q x) ≤ (∫ x in disc W.r, f l x) +
    A * (∫ s in Ico (-1) 0, d.h s) + d.C * ∫ z in Icc l q ×ˢ disc W.r, e z.1 z.2
  linarith only [h, mul_le_mul_of_nonneg_left hhh hA]

end Window


namespace Window

variable (W : Window d)

lemma trace_absorb (hB : 0 ≤ B)
    (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hl : -W.r ≤ l) (hq : q < 0) :
    (∫ z in band W.r l q, W.traceSq z) ≤
       (∫ s in Ico l 0, d.h s) *
        (W.startBound B l + d.C * ∫ z in band W.r l q, W.energy z) := by
  let T := W.startBound B l + d.C * ∫ z in band W.r l q, W.energy z
  have he : 0 ≤ ∫ z in band W.r l q, W.energy z :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hT : 0 ≤ T := add_nonneg (W.start_nonneg hB) (mul_nonneg d.cpos.le he)
  have hs : Icc l q ⊆ Ico (-W.r) 0 := fun _ h => ⟨hl.trans h.1, h.2.trans_lt hq⟩
  have hsub : Ico l 0 ⊆ Ico (-1) 0 := Ico_subset_Ico ((neg_le_neg W.le_one).trans hl) le_rfl
  have hs' : Icc l q ⊆ Ico l 0 := fun _ h => ⟨h.1,h.2.trans_lt hq⟩
  have hS := band_cut hl hq
  have hci := W.trace_cont.mono hS
  have hti := (compact_mean (f := fun v x => W.traceSq (v,x)) isCompact_Icc
    (disc_compact _) hci).integrableOn_compact (μ := volume) isCompact_Icc
  have hi := d.ih.mono_set hsub
  rw [band, compact_fubini (f := fun v x => W.traceSq (v,x)) isCompact_Icc (disc_compact _) hci]
  calc
    _ ≤ ∫ v in Icc l q, d.h v * T := by
      apply setIntegral_mono_on hti ((hi.mono_set hs').mul_const _) measurableSet_Icc
      intro v hv
      have hn := d.h_nonneg (hsub (hs' hv))
      have h1 := fixed_left (f := fun v x => W.traceSq (v,x)) W.trace_cont (hs hv)
      have h2 := fixed_left (f := fun v x => W.traceMass (v,x,0)) W.traceMass_cont (hs hv)
      have h3 := setIntegral_mono_on (h1.integrableOn_compact (disc_compact _) (μ := volume))
        ((h2.integrableOn_compact (disc_compact _)).const_mul (d.h v))
        (disc_compact _).measurableSet (fun x hx => W.traceSq_le (z := (v,x)) ⟨hs hv,hx⟩)
      rw [integral_const_mul] at h3
      have hmono : (∫ z in band W.r l v, W.energy z) ≤ ∫ z in band W.r l q, W.energy z :=
        restrict_nonnegative (band_compact _ _ _).measurableSet
          (Set.prod_mono (Icc_subset_Icc le_rfl hv.2) Subset.rfl)
          ((W.energy_cont.mono hS).integrableOn_compact (band_compact _ _ _)) (fun _ _ => sq_nonneg _)
      exact h3.trans (mul_le_mul_of_nonneg_left
        ((W.mass_growth hB hη hl (hs hv).2 hv.1).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono d.cpos.le))) hn)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right
        (restrict_nonnegative measurableSet_Ico hs' hi (fun _ hx => d.h_nonneg (hsub hx))) hT

lemma energy_finite :
    ∃ l ∈ Ioo (-W.r) 0, IntegrableOn W.energy (Ico l 0 ×ˢ disc W.r) := by
  obtain ⟨A,B,F,ha,hb,hbnd⟩ := W.band_estimate
  obtain ⟨D,hD,_,hη⟩ := W.derivative_bounds
  have hc := d.cpos
  obtain ⟨l,hl,htail⟩ := d.tail_small W.pos W.le_one
    (show 0 < A / (B*d.C) by positivity)
  let J := ∫ v in Ico l 0, d.h v
  have hp : 0 < A - B*d.C*J := sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp htail)
  have hS : Ico l 0 ×ˢ disc W.r ⊆ cut W.r :=
    Set.prod_mono (Ico_subset_Ico hl.1.le le_rfl) Subset.rfl
  refine ⟨l, hl, finite_strip hl.2 (disc_compact _) (W.energy_cont.mono hS)
    (fun _ => sq_nonneg _) (C := (F+B*J*W.startBound D l)/(A - B*d.C*J)) ?_⟩
  intro q hq
  rw [le_div_iff₀ hp]
  have h1 := hbnd l q hl.1.le hq.2
  have h2 := mul_le_mul_of_nonneg_left (W.trace_absorb hD hη hl.1.le hq.2) hb.le
  change (∫ z in band W.r l q, W.energy z) * (A - B*d.C*J) ≤ _
  unfold J
  linarith only [h1,h2]

include W in
lemma finite_patch : g.finitePatch := by
  obtain ⟨l,hl,hi⟩ := W.energy_finite
  let s := min (-l) (W.r/2)
  have hs : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (neg_pos.mpr hl.2) W.half_pos,
      (min_le_right _ _).trans (W.half_lt.le.trans W.le_one)⟩
  have h1 : -s ≥ l := by linarith [show s ≤ -l from min_le_left _ _]
  have h2 : s ≤ W.r/2 := min_le_right _ _
  have hS : cut s ⊆ Ico l 0 ×ˢ disc W.r :=
    Set.prod_mono (Ico_subset_Ico h1 le_rfl) (disc_mono (h2.trans W.half_lt.le))
  refine ⟨s,hs,(hi.mono_set hS).congr_fun ?_ (cut_meas s)⟩
  intro z hz
  simp [energy, W.η_full (disc_mono h2 hz.2)]

end Window

/-- A finite-connection attachment rules out infinite total shear energy
in every neighborhood, even without angular control of the shear derivative. -/
lemma attachment_forces_patch (hg : g.admissible) (hy : Chart.finiteConnection g Y) :
    g.finitePatch := by
  obtain ⟨data⟩ := data_of hg hy
  obtain ⟨W⟩ := window_exists data
  exact W.finite_patch
end TruthMines.Results.WeakNullPatchEnergy

