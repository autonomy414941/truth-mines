module

public import TruthMines.Results.VacuumPastContinuation.RunSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An inner ball using the optical metric only at already reached points -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

variable {O : Optics} (S : Stage O) {a b t : ℝ} {x y w : Space}

theorem Stage.crawl (ht : t ∈ Ioc 0 S.T) (hx : S.D t x) (hw : 2*S.K*‖w‖ ≤ 1) :
    O.F t x w < 1 := by
  have h := S.slow t ht x hx ((2 : ℝ) • w) (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  rw [O.scale t ht.1] at h
  linarith

theorem Hits.mem (h : Hits O a t x) (ha : 0 < a) (ht : t ≤ S.T) : S.D t x :=
  by
    obtain ⟨v,hv,rfl⟩ := h
    exact S.past a t v ha ht hv

theorem Hits.extend (h : Hits O a b x) (ha : 0 < a) (ht : t ∈ Icc b S.T)
    (hw : 2*S.K*‖w‖ ≤ 1) : Hits O a t (x + (t-b) • w) := by
  have hb := ha.trans_le h.le
  let f (s : ℝ) := O.F s (x + (s-b) • w) w
  have fc : ContinuousOn f (Icc b t) := by
    intro s hs
    exact ((O.smooth s (hb.trans_le hs.1) _ w).continuousAt.comp
      (f := fun u : ℝ => (u,x + (u-b) • w,w)) (by fun_prop)).continuousWithinAt
  have fb : f b < 1 := by
    simpa only [f,sub_self,zero_smul,add_zero] using S.crawl
      ⟨hb,ht.1.trans ht.2⟩ (h.mem S ha (ht.1.trans ht.2)) hw
  apply h.forward ht.1 w
  intro s hs
  by_contra! bad
  have fs : 1 < f s := bad
  have hx : (Icc b t ∩ f ⁻¹' {1}).Nonempty := by
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hs.1
      (fc.mono (Icc_subset_Icc le_rfl hs.2)) (show (1 : ℝ) ∈ Icc (f b) (f s) from ⟨fb.le,fs.le⟩)
    exact ⟨u,⟨hu.1,hu.2.trans hs.2⟩,eu⟩
  have hc : IsCompact (Icc b t ∩ f ⁻¹' {1}) := isCompact_Icc.of_isClosed_subset
    (fc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,⟨hu,eu⟩,least⟩ := hc.exists_isLeast hx
  change f u = 1 at eu
  have huT := hu.2.trans ht.2
  have hu' : Hits O a u (x + (u-b) • w) := by
    apply h.forward hu.1 w
    intro r hr
    change f r ≤ 1
    by_contra! er
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc hr.1
      (fc.mono (Icc_subset_Icc le_rfl (hr.2.trans hu.2)))
      (show (1 : ℝ) ∈ Icc (f b) (f r) from ⟨fb.le,er.le⟩)
    have cur : u ≤ z := least ⟨⟨hz.1,hz.2.trans (hr.2.trans hu.2)⟩,ez⟩
    exact er.ne (by rw [le_antisymm hr.2 (cur.trans hz.2),eu])
  exact eu.not_lt (S.crawl ⟨hb.trans_le hu.1,huT⟩ (hu'.mem S ha huT) hw)

theorem FromTip.inner (h : FromTip O b x) (ht : t ∈ Icc b S.T)
    (hy : 2*S.K*‖y-x‖ ≤ t-b) : FromTip O t y := by
  filter_upwards [show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin,h] with a ha h
  rcases ht.1.eq_or_lt with eq|lt
  · have hn : ‖y-x‖ = 0 := le_antisymm (le_of_mul_le_mul_left (by
      rw [eq,sub_self] at hy
      simpa only [mul_zero] using hy : 2*S.K*‖y-x‖ ≤ 2*S.K*0) (by have := S.kpos; positivity))
      (norm_nonneg _)
    rw [sub_eq_zero.mp (norm_eq_zero.mp hn), ← eq]
    exact h
  let v := (t-b)⁻¹ • (y-x)
  have hp := sub_pos.mpr lt
  have h' : 2*S.K*‖v‖ ≤ 1 := by
    rw [show v = (t-b)⁻¹ • (y-x) from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      ← mul_assoc,mul_right_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hp).mpr (by simpa)
  have h'' := h.extend S ha ht h'
  rw [show v = (t-b)⁻¹ • (y-x) from rfl,smul_inv_smul₀ hp.ne',add_sub_cancel] at h''
  exact h''

end Travel

end TruthMines.Results.VacuumPastContinuation
