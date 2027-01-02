/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingFactoredComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive transverse norm on the entire compact toroidal ergoband,
and uniform timelikeness beyond the specified outer cutoff. -/

@[expose] public noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.Toroidal
open TruthMines.Results.MyersPerryRigidity.Comparison (Data Full state full)

def innerCut (ν : ℝ) := 2/(1+ν)
def outerCut (ν : ℝ) := 4/(1+ν)^2

theorem cut_bounds {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    1 < innerCut ν ∧ innerCut ν ≤ outerCut ν ∧ ν * outerCut ν < 1 := by
  have hp : 0<1+ν := by positivity
  have h₁ : 1<2/(1+ν) := (lt_div_iff₀ hp).mpr (by linarith)
  have h₂ : 2/(1+ν)≤4/(1+ν)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    rw [show 2/(1+ν)*(1+ν)^2=2*(1+ν) by field_simp [hp.ne']]
    linarith
  have h₃ : ν*(4/(1+ν)^2)<1 := by
    rw [mul_div_assoc']
    apply (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith [sq_pos_of_pos (sub_pos.mpr hν1)]
  exact ⟨h₁,h₂,h₃⟩

theorem normalSlope_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : 0 < rho ν x) (hb : ν * rho ν x < 1) : 0 < normalSlope ν x := by
  have hr := (rho_pos_iff hν x).mp hx
  have he := rho_eta_product hν hr
  have hη : ringEta x < -1 := by
    have hmul : ν * rho ν x * ringEta x = -1 := by linear_combination he
    have hpos : 0 < ν * rho ν x := mul_pos hν hx
    nlinarith
  have hξ := ringXi_bounds hr
  have hd : 0<ringXi x-ringEta x := by linarith [hξ.1]
  have hηn : ringEta x≠0 := by linarith
  have hηs : 0<(ringEta x)^2-1 :=
    by nlinarith [mul_pos (by linarith : 0< -1-ringEta x) (by linarith : 0<1-ringEta x)]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  unfold normalSlope
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (one_div_ne_zero
    (mul_ne_zero hν.ne' (pow_ne_zero _ hηn)))) (sq_pos_of_pos hd)) hηs)
    (mul_pos (mul_pos hx hScale) (F_ref_pos hν hν1 hr))

theorem slope_margin {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, x 0=0 → 1 ≤ rho ν x → rho ν x ≤ outerCut ν → δ < normalSlope ν x := by
  obtain ⟨h₁,h₂,h₃⟩ := cut_bounds hν hν1
  let K : Set E := {x | x 0=0 ∧ 1≤rho ν x ∧ rho ν x≤outerCut ν}
  have hk := timeZero_shell_compact hν (zero_lt_one.trans (h₁.trans_le h₂)).le h₃ (a:=1)
  change IsCompact K at hk
  have hpos (x : E) (hx : x∈K) : 0 < normalSlope ν x :=
    normalSlope_pos hν hν1 (zero_lt_one.trans_le hx.2.1)
      ((mul_le_mul_of_nonneg_left hx.2.2 hν.le).trans_lt h₃)
  by_cases hn : K.Nonempty
  · obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hn ((normalSlope_cont hν hν1).mono
      (fun _ hx=>(rho_pos_iff hν _).mp (zero_lt_one.trans_le hx.2.1)))
    exact ⟨normalSlope ν y/2,half_pos (hpos y hy),fun x hx ht hb=>
      (half_lt_self (hpos y hy)).trans_le (hm ⟨hx,ht,hb⟩)⟩
  · exact ⟨1,zero_lt_one,fun x hx ht hb=>False.elim (hn ⟨x,hx,ht,hb⟩)⟩

theorem exists_regularNorm {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum ν g U → Close ν g (reference ν) ε →
      ∀ x, 1 < rho ν x → rho ν x ≤ outerCut ν → 0 < jetNorm ν (state g x 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := cut_bounds hν hν1
  obtain ⟨δ,hδ,hM⟩ := slope_margin hν hν1
  have h₀ := reference_stationaryVacuum hν hν1
  obtain ⟨ε,hε,hA⟩ := factored_error hν h₁ h₂ h₃ (by rfl : outerCut ν≤4/(1+ν)^2)
    (by rfl : innerCut ν≤2/(1+ν)) h₀ (cd_jetNorm hν) hδ
  refine ⟨ε,hε,fun g U hg hc x hx hb=>?_⟩
  let y := shift (-(x 0)) x
  have hy₀ : y 0=0 := by simp [y,shift,e]
  have hy : rho ν y=rho ν x := rho_shift ν _ _
  have hy1 : 1<rho ν y := by rw [hy]; exact hx
  have hyb : rho ν y≤outerCut ν := by rw [hy]; exact hb
  have hL : (y,(0:E))∈shell ν (outerCut ν) := ⟨⟨hy₀,hy1.le,hyb⟩,by simp⟩
  have hv := (levelDomain_iff hν y).mp (shell_levelDomain hν h₃ (z := (y, (0:E))) hL)
  have hh := bandTransport_level hν (b:=1) ⟨zero_lt_one,by simpa using hν1⟩ y hv
  have he : jetNorm ν (state g (bandTransport ν 1 y) 0)=
      jetNorm ν (state (reference ν) (bandTransport ν 1 y) 0) := by
    rw [jetNorm_state,jetNorm_state]
    unfold rhoCov
    rw [hg.null _ hh,h₀.null _ hh]
  have hsmall := hA g U hg hc y 0 hL hy1 he
  have hR := (rho_pos_iff hν y).mp (zero_lt_one.trans hy1)
  rw [jetNorm_state (g:=reference ν),reference_normalNorm hν hν1 hR] at hsmall
  have hp := mul_lt_mul_of_pos_left (hM y hy₀ hy1.le hyb) (sub_pos.mpr hy1)
  have hpos : 0<jetNorm ν (state g y 0) := by linarith [(abs_lt.mp hsmall).1,hp]
  have hz : shift (x 0) y=x := by
    ext i
    simp [y,shift,e,add_assoc]
  rwa [← shift_jetNorm hν hg (hg.covers y hy1.le) hR (x 0),hz] at hpos

def outerTimeMargin (ν : ℝ) := (1-ν)^2/(2*(1+ν)^2)

theorem outerTimeMargin_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    0 < outerTimeMargin ν := by unfold outerTimeMargin; positivity

theorem reference_outer_time {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : outerCut ν≤rho ν x) :
    reference ν x 0 0≤ -outerTimeMargin ν := by
  have hp : 0<1+ν := by positivity
  have hρ : 0 < rho ν x := (by unfold outerCut; positivity : 0 < outerCut ν).trans_le hx
  have hr := (rho_pos_iff hν x).mp hρ
  have hη := rho_eta_product hν hr
  have hη' : 1+2*ν*ringEta x+ν^2=1+ν^2-2/rho ν x := by
    field_simp [hρ.ne']
    linear_combination 2*hη
  have hn : (1-ν)^2/2≤1+ν^2-2/rho ν x := by
    have hx' : 4≤rho ν x*(1+ν)^2 := (div_le_iff₀ (sq_pos_of_pos hp)).mp hx
    have he : 2/rho ν x≤(1+ν)^2/2 :=
      (div_le_iff₀ hρ).mpr (by nlinarith)
    nlinarith
  have hf := ring_fx_bounds hν hr
  have hd : 0<1+2*ν*ringXi x+ν^2 := (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le hf.1
  rw [reference_time_component,hη']
  unfold outerTimeMargin
  rw [neg_div]
  apply neg_le_neg
  apply (div_le_div_iff₀ (by positivity : 0<2*(1+ν)^2) hd).mpr
  nlinarith [mul_le_mul_of_nonneg_left hf.2 (sq_nonneg (1-ν)),
    mul_le_mul_of_nonneg_right hn (sq_nonneg (1+ν))]

theorem actual_outer_time {ν ε : ℝ} (hν : 0<ν) (hν1 : ν<1) {g : MetricField}
    (hc : Close ν g (reference ν) ε) (hε : ε≤outerTimeMargin ν/2)
    {x : E} (hx : outerCut ν≤rho ν x) : g x 0 0<0 := by
  obtain ⟨h₁,h₂,_⟩ := cut_bounds hν hν1
  have hh := (hc x ((h₁.trans_le h₂).le.trans hx) 0 0).1
  have hR := reference_outer_time hν hν1 hx
  linarith [(abs_lt.mp hh).2,outerTimeMargin_pos hν hν1]

end TruthMines.Results.BlackRingRigidity.RingComparison
