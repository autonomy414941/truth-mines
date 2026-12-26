module

public import TruthMines.Results.WeakNullPatchEnergy.Multiplier
public import TruthMines.Results.WeakNullPatchEnergy.Exhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Local square integrability of the vertical observer -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart Optical

/-- Naming the constants and majorants in the hypotheses. -/
structure Data (g : Optical) (Y : Chart) where
  C : ℝ
  K : ℝ
  h : ℝ → ℝ
  G : Event → ℝ
  hc : 1 ≤ C
  hk : 1 ≤ K
  hh : ∀ v ∈ Ico (-1) 0, 1 ≤ h v
  ch : ContinuousOn h (Ico (-1) 0)
  ih : IntegrableOn h (Ico (-1) 0)
  reg : g.regular
  null : g.nullIdentities
  bd : g.bounded C h
  focus : g.focusing C h
  cross : g.crossControl
  attach : Attached Y
  unif : ∀ p ∈ slab, UniformAt g Y K p
  cg : ContinuousOn G slab
  conn : ∀ p ∈ slab, 0 ≤ G p ∧ ConnectionAt g Y (G p) p
  ig : IntegrableOn (fun p => G p ^ 2) slab

variable {g : Optical} {Y : Chart} {p : Event} {a b δ : ℝ}

lemma data_of (hg : g.admissible) (hy : finiteConnection g Y) : Nonempty (Data g Y) := by
  obtain ⟨hr, hn, hx, C, h, hc, hh, ch, ih, hb, hf⟩ := hg
  obtain ⟨ha, K, G, hk, hu, cg, hG, ig⟩ := hy
  exact ⟨⟨C,K,h,G,hc,hk,hh,ch,ih,hr,hn,hb,hf,hx,ha,hu,cg,hG,ig⟩⟩

namespace Data

variable (d : Data g Y)
include d

lemma cpos : 0 < d.C := zero_lt_one.trans_le d.hc
lemma kpos : 0 < d.K := zero_lt_one.trans_le d.hk
lemma apos (hp : p ∈ slab) : 0 < g.a p := (d.bd p hp).apos d.hc

def majorant (M : Marker Y) (b : ℝ) (p : Event) : ℝ :=
  d.K * b * (M.B ^ 2 + d.K ^ 4 * d.G p ^ 2)

lemma majorant_int (M : Marker Y) (b : ℝ) : IntegrableOn (d.majorant M b) slab := by
  have hc : IntegrableOn (fun _ : Event => M.B ^ 2) slab := integrableOn_const slab_finite.ne
  exact ((hc.add (d.ig.const_mul (d.K ^ 4))).const_mul (d.K * b))

lemma multiplier_le (M : Marker Y) (hd : 0 < δ) (hp : p ∈ slab)
    (hb : damping d.C d.h p ≤ b) :
    |(J Y p).det| * (mask δ p.1 * damping d.C d.h p) *
        (M.φ p * speed g Y p) ^ 2 ≤
    d.majorant M b p - flux Y (testField g M d.C d.h δ) p := by
  have hk := d.kpos
  have he := testField_upper M d.attach hp hd (d.bd _ hp) (d.reg _ hp) (d.null _ hp)
    (d.unif _ hp) d.hc d.hk d.ch (d.hh _ hp.1) (d.conn _ hp).2
  have ha : 0 < damping d.C d.h p := Real.exp_pos _
  have hm := mask_nonneg δ p.1
  have hb' : |(J Y p).det| * (mask δ p.1 * damping d.C d.h p) ≤ d.K * b :=
    mul_le_mul (d.unif _ hp).upper
      ((mul_le_of_le_one_left ha.le (mask_le_one _ _)).trans hb) (by positivity) hk.le
  have hmul := mul_le_mul_of_nonneg_right hb'
    (by positivity : 0 ≤ M.B ^ 2 + d.K ^ 4 * d.G p ^ 2)
  unfold majorant flux
  linarith only [hmul, mul_le_mul_of_nonneg_left he (abs_nonneg (J Y p).det)]

/-- Local L² control of the two null momenta of the pulled-back vertical.
The uniform integral bound is proved first on compact truncations, never
using integrability of the momenta up to the face. -/
lemma speed_integrable :
    ∃ r ∈ Ioc (0 : ℝ) 1, IntegrableOn (fun p => speed g Y p ^ 2) (box r) := by
  obtain ⟨M⟩ := marker_exists d.attach
  obtain ⟨a,b,ha,hb,hd⟩ := damping_bounds d.C d.ih
  have hk := d.kpos
  let R := d.majorant M b
  have hR : IntegrableOn R slab := d.majorant_int M b
  have hs : ContinuousOn (fun p => speed g Y p ^ 2) (box M.r) :=
    fun z hz => ((speed_smooth d.attach (box_slab M.hr.2 hz)
      (d.reg _ (box_slab M.hr.2 hz))).continuousAt.pow 2).continuousWithinAt
  refine ⟨M.r, M.hr, finite_strip (neg_lt_zero.mpr M.hr.1)
    ((disc_compact _).prod (seg_compact _)) hs (fun _ => sq_nonneg _)
    (C := (∫ p in slab, R p) / (1 / d.K * a)) ?_⟩
  intro q hq
  let S := Icc (-M.r) q ×ˢ disc M.r ×ˢ seg M.r
  have hsB : S ⊆ box M.r := fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_lt hq.2⟩, hz.2⟩
  have hsS := hsB.trans (box_slab M.hr.2)
  have hsC : IsCompact S := isCompact_Icc.prod ((disc_compact _).prod (seg_compact _))
  have hi := (hs.mono hsB).integrableOn_compact (μ := volume) hsC
  let δ := -q/2
  have hδ : 0 < δ := half_pos (neg_pos.mpr hq.2)
  let F := flux Y (testField g M d.C d.h δ)
  have hFF : IntegrableOn F slab ∧ (∫ p in slab, F p) = 0 :=
    testField_flux M d.attach hδ d.reg d.ch
  let P := fun p => R p - F p
  have hP : IntegrableOn P slab := hR.sub hFF.1
  have hpp : ∀ z ∈ slab, 0 ≤ P z := by
    intro z hz
    apply le_trans _ (d.multiplier_le M hδ hz (hd _ hz).2)
    have hm := mask_nonneg δ z.1
    have : 0 < damping d.C d.h z := Real.exp_pos _
    positivity
  rw [le_div_iff₀' (by positivity : 0 < 1 / d.K * a), ← integral_const_mul]
  calc
    _ ≤ ∫ p in S, P p := by
      apply setIntegral_mono_on (hi.const_mul _) (hP.mono_set hsS) hsC.measurableSet
      intro z hz
      have hz' := hsS hz
      apply le_trans _ (d.multiplier_le M hδ hz' (hd _ hz').2)
      rw [M.one z (hsB hz), mask_one hδ (show z.1 ≤ -(2*δ) by
        unfold δ; linarith [hz.1.2]), one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (d.unif _ hz').lower
        (hd _ hz').1 ha.le (abs_nonneg _)) (sq_nonneg _)
    _ ≤ ∫ p in slab, P p := restrict_nonnegative measurableSet_slab hsS hP hpp
    _ = _ := by rw [show P = fun p => R p - F p from rfl, integral_sub hR hFF.1, hFF.2, sub_zero]

end Data

end TruthMines.Results.WeakNullPatchEnergy
