module
public import TruthMines.Results.MyersPerryRigidity.JetFactor
public import TruthMines.Results.MyersPerryRigidity.StationaryGauge
import Mathlib.Tactic.FunProp
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stationarity and the exceptional mixed coefficient of order one. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC Surface
namespace Tube.Affine
namespace Factor
variable {m H : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}
  {k : ℕ}

theorem stationary (a : T.Factor Z k H) (d : T.Adapted Z) (ht : TimeInvariant T.region m) :
    TimeInvariant T.region H := by
  intro p hp t
  ext i j
  have hc : ContinuousAt (translate t) p := by unfold translate; fun_prop
  have hf := regular T.open_region (T.stable t hp) (a.smooth i j)
  have hg := regular T.open_region hp (a.smooth i j)
  apply T.by_density (f := fun y => H (translate t y) i j) (g := fun y => H y i j)
    hp (hf.continuousAt.comp hc) hg.continuousAt
  intro y hy hne
  have hh := ht.deformation (Z := Z) d.seed.stat T.open_region y hy t
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  have e := a.repr _ (T.stable t hy) i j
  rw [hh,T.time_param hy t] at e
  exact e.symm.trans (a.repr _ hy i j)

theorem mixed_one (a : T.Factor Z 1 H) (d : T.Adapted Z) (hx : x ∈ horizon)
    {v : Vec5} (hv : fderiv ℝ radius x v = 0) :
    bilinForm5 (H x) (Z x) v = 0 := by
  let X := T.extend (screen v)
  have hX : T.Transported X := T.transported (projected v)
  have h₀ := d.first_mixed hX hx
  have he : LC.inner (lie m Z) Z X =ᶠ[𝓝 x] fun y => T.param y * LC.inner H Z X y := by
    filter_upwards [T.open_region.mem_nhds (T.contains hx)] with y hy
    simpa only [pow_one,LC.inner] using a.on_pair hy (Z y) (X y)
  have hp := regular T.open_region (T.contains hx)
    (smooth_inner a.smooth d.seed.smooth hX.smooth)
  rw [he.fderiv_eq,fderiv_fun_mul (regular T.open_region (T.contains hx) T.param_smooth) hp] at h₀
  simpa only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,T.ds (T.contains hx),
    T.param_zero hx,mul_one,one_mul,zero_mul,add_zero,zero_add,LC.inner,X,
    T.extend_tangent hx hv] using h₀

theorem all_mixed (a : T.Factor Z k H) (d : T.Adapted Z) (hx : x ∈ horizon)
    (he : ∀ v, fderiv ℝ radius x v = 0 → bilinForm5 (H x) (Z x) v = 0) (w : Vec5) :
    bilinForm5 (H x) (Z x) w = 0 := by
  have hy := T.contains hx
  obtain ⟨c,Y,hY,hw⟩ := T.split hy w
  rw [hw,bilinForm5_add_right,bilinForm5_smul_right,he _ (hY.tangent _ hx),
    bilinForm5_symm (a.symmetric d.seed.patch hy),a.cross d hy,mul_zero,add_zero]

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
