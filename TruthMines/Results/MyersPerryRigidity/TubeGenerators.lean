module
public import TruthMines.Results.MyersPerryRigidity.RecurrentFlows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time translations and the horizon flow act centrally on the signed tube. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {g : MetricField} {U : Set E} {δ : ℝ} {V : VecField5}
  (T : HorizonTube (g ∘ coords) V δ) (h : StationaryVacuum g U)
  (hi : band (1-δ) (1+δ) ⊆ coords ⁻¹' U)

def tubeOf : Tube :=
  ⟨T.toSignedTube,g ∘ coords,T.productMetric,T.product_patch h,
    patch h T.open_region (T.inside.trans hi),fun _ hx => T.positive_product h hx,T.flow⟩

theorem time_central : generates (tubeOf T h hi) timeField translate := by
  have ha (s t : ℝ) (x : Vec5) :
      translate s (translate t x) = translate t (translate s x) := add_right_comm _ _ _
  refine ⟨⟨T.open_region,contDiffOn_const,T.stable,?_,?_⟩,fun s => ⟨⟨T.product_time h s,
    fun _ hx => T.time_param hx _,?_,fun t x _ => ha s t x,?_⟩,?_⟩⟩
  · intro x _
    simp [translate]
  · intro x _ t
    have hd := (hasDerivAt_id' t).smul_const (basisVec5 0)
    rw [one_smul] at hd
    exact hd.const_add x
  · intro x hx _ u v
    change bilinForm5 (g (coords (translate s x))) _ _ = bilinForm5 (g (coords x)) u v
    rw [HorizonTube.translate_rate,coords_translate,h.stationary _ _ (hi (T.inside hx))]
    rfl
  · exact fun t x hx => (T.commutes t s x hx).symm
  · exact fun G hG x hx => (hG.time s _ hx).symm

theorem orbit_central (hs : ContDiffOn ℝ ∞ V (band (1-δ) (1+δ))) :
    generates (tubeOf T h hi) V T.flow := by
  refine ⟨⟨T.open_region,hs.mono T.inside,T.stays,T.flow_zero,T.generates⟩,fun s =>
    ⟨⟨T.product_flow s,fun _ hx => T.param_flow s hx,?_,T.commutes s,?_⟩,?_⟩⟩
  · exact fun x hx hp => T.isometry s x hx ((T.side hx).mpr hp).le
  · intro t x hx
    change T.flow s (T.flow t x) = T.flow t (T.flow s x)
    rw [← T.flow_add s t x hx,← T.flow_add t s x hx,add_comm]
  · exact fun G hG x hx => (hG.along s _ hx).symm

include T in
theorem spatial_velocity {p : Vec5} (hp : p ∈ horizon) (hs : 0 < (g ∘ coords) p 0 0) :
    ∃ i : I, i ≠ 0 ∧ V p i ≠ 0 := by
  by_contra! he
  have hv : V p = (V p 0) • basisVec5 0 := by
    ext i
    by_cases hi : i = 0
    · simp [hi,basisVec5]
    · simp [basisVec5,he i hi,hi]
  have hz := T.normal p hp (V p) (T.tangent p hp)
  have hb : bilinForm5 ((g ∘ coords) p) (basisVec5 0) (V p 0 • basisVec5 0) =
      V p 0 * (g ∘ coords) p 0 0 := by simp [bilinForm5,basisVec5,mul_comm]
  rw [hv,bilinForm5_smul_left,hb] at hz
  exact (mul_pos (T.time_pos _ hp) (mul_pos (T.time_pos _ hp) hs)).ne' hz

end Returns

end TruthMines.Results.MyersPerryRigidity
