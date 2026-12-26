module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundRays
public import TruthMines.Results.VacuumSimilarityRigidity.CollarControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth vacuum collapse model with an active layer -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V

def band : Set V := {x | x ∈ side ∧ r x < 1/32}

def incoming : Incoming flat ∂₀ observer height level (1/16) U where
  A := A
  side := band
  S := tube
  d := width
  ε := small
  side_open := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem ((show IsOpen side from collar.side_open).mem_nhds hx.1)
      ((r_rate hx.1 0).1.continuousAt.eventually (gt_mem_nhds hx.2))
  inside := fun _ h => h.1.1
  pair := nullPair (union_subset (fun _ h => h.1) (fun _ h => h.1))
  height := fun _ h => height_null h.1.1
  level := fun x _ => product x
  small := by norm_num [small]
  layer := layer
  covers := fun _ h e => ⟨h.1,h.2.le,e⟩
  outside := by
    intro x hx _
    simp only [Rates,A,Pi.zero_apply,abs_zero,zero_speed,mul_zero]
    refine ⟨mul_nonneg (by norm_num) (qpos hx.1).le,by norm_num,by norm_num,?_⟩
    intros
    positivity

def model : Collapse flat ∂₀ where
  domain := region.domain
  chart := region.chart
  observer := region.observer
  h := region.h
  s := region.s
  φ := region.φ
  c := 1/16
  chart_ok := region.chart_ok
  domain_open := region.domain_open
  in_chart := region.in_chart
  smooth_T := region.smooth_T
  unit := region.unit
  smooth_h := region.smooth_h
  smooth_s := region.smooth_s
  smooth_φ := region.smooth_φ
  h_range := region.h_range
  s_pos := region.s_pos
  φ_range := region.φ_range
  base_compact := region.base_compact
  base_in_chart := region.base_in_chart
  truncate := region.truncate
  rate := by norm_num
  collar := incoming
  core := by
    intro x hx _
    obtain ⟨v,w,hv,hw,dv,dw,h⟩ := region.control compatible x hx
    refine ⟨v,w,hv,hw,dv,dw,?_⟩
    intro X hX
    have hT := region.unit x hx
    have f : flat.FutureCausalAt (region.observer x) (region.observer x) :=
      ⟨by linarith,by linarith⟩
    have vf : flat.FutureCausalAt (region.observer x) v := by
      simpa using Collar.causal_add hT dv f
    have e := flat.future_pair_nonpos (show flat.form x (region.observer x)
      (region.observer x) < 0 by linarith) vf hX
    exact Collar.Budget.mono (h X hX) hT
      (mul_le_mul_of_nonneg_right (by change (0:ℝ) ≤ 1/16;norm_num) (neg_nonneg.mpr e))

def samples : Samples model :=
  ⟨zooms.e,zooms.C,zooms.pos,zooms.atlas,zooms.covers,zooms.location,zooms.separated,zooms.regular⟩

/-- The tube is active on the physical side at every small scale, and
contains the whole range of depths, including the interior cut. -/
theorem realized (b c : ℝ) (hb : 0 < b) (hs : b < 1/32) (hc : 0 < c)
    (hd : c ≤ model.collar.d^4) :
    ∃ x ∈ model.collar.side ∩ model.collar.S, model.collar.A.r x = b ∧
      -model.collar.A.w x / model.collar.A.r x = c := by
  have t : time (axes 1) = 0 := by change axes 1 0 = 0;norm_num [axis]
  have h := polar t ((ConeExample.frame 0).2 1 1) hb hs.le (mul_pos hc hb)
    (mul_le_mul_of_nonneg_right hd hb.le)
  exact ⟨_,⟨⟨h.mem.1,h.rn.trans_lt hs⟩,h.mem⟩,h.rn,
    h.qval.trans (mul_div_cancel_right₀ _ hb.ne')⟩

theorem on_side (n : ℕ) :
    ∃ y ∈ patch, (samples.e n).symm y ∈ model.collar.side := by
  obtain ⟨y,hy,h⟩ := intersects_side n
  refine ⟨y,hy,h,?_⟩
  change -u ((ConeExample.chart n).symm y) < 1/32
  have e := plus ((ConeExample.chart n).symm y)
  have d := (coord_bounds (location n y hy).1).2.1
  linarith [(time_interval n hy).1,scale_bound n]

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
