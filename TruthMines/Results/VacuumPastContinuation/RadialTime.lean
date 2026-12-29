module

public import TruthMines.Results.VacuumPastContinuation.Star
public import TruthMines.Results.VacuumPastContinuation.PastBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # An earlier arrival time after spatial contraction -/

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

variable {O : Optics} (S : Stage O) {a b t s : ℝ} {v : ℝ → Space} {x y e : Space}

def Stage.gain := (16*S.K^2)⁻¹

theorem Stage.gain_pos : 0 < S.gain := by
  have := S.kpos
  unfold gain
  positivity

theorem Stage.gain_le : S.gain ≤ 1/16 := by
  have h := S.large
  have hb : 16 ≤ 16*S.K^2 := by nlinarith
  exact (inv_le_inv₀ (by linarith : 0 < 16*S.K^2) (by norm_num : (0 : ℝ) < 16)).mpr hb
    |>.trans (by norm_num)

theorem Stage.time_move (ht : 0 < t) {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    let b := (1-S.gain*d)*t
    b ∈ Ioc (t/2) t ∧ 4*S.K^2*(t-b) ≤ d*(t/2) := by
  have hp := S.gain_pos
  have hk := S.kpos
  have h := mul_le_mul_of_nonneg_left hd.2.le hp.le
  have h1 : 0 < S.gain*d := mul_pos hp hd.1
  have h2 := S.gain_le
  dsimp
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith [mul_lt_mul_of_pos_right (by linarith : (1:ℝ)/2 < 1-S.gain*d) ht]
  · exact mul_le_of_le_one_left ht.le (by linarith)
  calc
    _ = d*(t/4) := by unfold gain; field_simp; ring
    _ ≤ d*(t/2) := mul_le_mul_of_nonneg_left (by linarith) hd.1.le

theorem FromTip.inward (h : FromTip O t x) (ht : t ≤ S.T)
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    FromTip O ((1-S.gain*d)*t) ((1-d) • x) := by
  obtain ⟨a₀,ha₀,h₀⟩ := h.start
  have ht₀ := ha₀.trans_le h₀.le
  let b := (1-S.gain*d)*t
  have hb : b ∈ Ioc (t/2) t := (S.time_move ht₀ hd).1
  have he : 4*S.K^2*(t-b) ≤ d*(t/2) := (S.time_move ht₀ hd).2
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < b - t/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hb.1))
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hp,hsmall,h] with a ha ha' hx
  obtain ⟨v,hv,hx⟩ := hx
  have hab : a < b := by linarith
  have hbt : b ∈ Icc a t := ⟨hab.le,hb.2⟩
  let z := walk a v b
  have hz : Hits O a b z := ⟨v,hv.short hbt,rfl⟩
  have hxz : ‖x-z‖ ≤ S.K*(t-b) := by
    rw [← hx]
    exact hv.1.distance (hv.slow S ha ht) hbt (right_mem_Icc.mpr hb.2)
  let y := d⁻¹ • ((1-d) • (x-z))
  have hk := S.kpos
  have hd' := hd.1
  have hy : 4*S.K*‖y‖ ≤ b-a := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hd.2.le),← mul_assoc,mul_right_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hd.1).mpr
    calc
      _ ≤ 4*S.K*(S.K*(t-b)) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hxz)
          (by positivity)
        exact sub_le_self _ hd.1.le
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (show t/2 ≤ b-a by linarith) hd.1.le]
  have hh := hz.star S ha hab (hb.2.trans ht) hy ⟨hd.1.le,hd.2⟩
  unfold y at hh
  rw [smul_inv_smul₀ hd.1.ne',← smul_add,add_sub_cancel] at hh
  exact hh

end Travel

end TruthMines.Results.VacuumPastContinuation
