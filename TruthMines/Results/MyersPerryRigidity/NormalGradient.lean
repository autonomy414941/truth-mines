module
public import TruthMines.Results.MyersPerryRigidity.NullProduct
public import TruthMines.Results.MyersPerryRigidity.FlowIsometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the gradient and its acceleration from the normalized
horizon generator. No isometry has yet been used. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace NormalFlow

variable {g : MetricField} {G : Set E} {Z L : VecField5}
  (T : NormalFlow (g ∘ coords) Z)

theorem gradient (h : StationaryVacuum g G) (hu : T.region ⊆ Optics.region G)
    (hL : T.travels L) {x : Vec5} (hx : x ∈ horizon)
    (hz : ∃ b : ℝ, 0 < b ∧ Z x = b • vector (g ∘ coords) radius x) :
    vector (g ∘ coords) T.param x = Z x := by
  have M := patch h T.open_region (hu.trans inter_subset_left)
  have hm := T.contains hx
  obtain ⟨b,_,hb⟩ := hz
  have hn := T.pairing _ hx
  rw [hb,bilinForm5_smul_left,recover M hm] at hn
  have hs := hL x hx 0 ⟨neg_lt_zero.mpr T.pos,T.pos⟩
  have he := (T.initial x hx).unique hs
  rw [T.zero _ hx] at he
  have hd : fderiv ℝ T.param x (T.N x) = 1 := by
    rw [he,evaluate]
    exact T.unit_speed hL hm
  rw [Horizon.normal_direction M hm T.param_smooth (fun _ hy => T.param_zero hy) hx] at hd
  have hnz : fderiv ℝ radius x (T.N x) ≠ 0 := fun hz' => by
    rw [hz',mul_zero] at hn
    exact zero_ne_one hn
  rw [T.factor h hu hx,hb,mul_right_cancel₀ hnz (hd.trans hn.symm)]

private theorem tangent_acceleration {m : Sym2Field5} {U : Set Vec5} {Y : VecField5}
    (M : Patch m U) (hc : horizon ⊆ U)
    (hz : ContDiffOn ℝ ∞ Z U) (hy : ∀ i, ContDiffOn ℝ ∞ (fun y => Y y i) U)
    (he : EqOn Y Z horizon) {x : Vec5} (hx : x ∈ horizon)
    (ht : fderiv ℝ radius x (Z x) = 0) :
    covDerivVec5 m Y Y x = covDerivVec5 m Z Z x := by
  have hi (i : I) : fderiv ℝ (fun y => Y y i) x (Z x) =
      fderiv ℝ (fun y => Z y i) x (Z x) := by
    have h₁ := diff M (hc hx) (hy i)
    have h₂ := diff M (hc hx) (smoothComponent5 hz i)
    have hd := min_tangent hx (h₁.sub h₂) (fun y h => by
      simp only [Pi.sub_apply,he hx,he (show y ∈ horizon from h),sub_self,le_refl]) _ ht
    rw [fderiv_sub h₁ h₂,_root_.sub_apply] at hd
    exact sub_eq_zero.mp hd
  ext i
  have hd := hi i
  rw [evaluate,evaluate] at hd
  change (∑ j, Y x j * covDerivVec10_5 m Y x j i) =
    (∑ j, Z x j * covDerivVec10_5 m Z x j i)
  simp only [covDerivVec10_5,Coordinate.covariant,he hx,mul_add,Finset.sum_add_distrib,hd]

theorem normalized (h : StationaryVacuum g G) (hu : T.region ⊆ Optics.region G)
    (hZ : ContDiffOn ℝ ∞ Z T.region) (hL : T.travels L)
    (hz : ∀ x ∈ horizon, (∃ b : ℝ, 0 < b ∧ Z x = b • vector (g ∘ coords) radius x) ∧
      covDerivVec5 (g ∘ coords) Z Z x = Z x) :
    ∀ y ∈ horizon, let m := g ∘ coords
      vector m T.param y 0 ≠ 0 ∧
      covDerivVec5 m (vector m T.param) (vector m T.param) y = vector m T.param y := by
  intro y hy
  let m := g ∘ coords
  have M := patch h T.open_region (hu.trans inter_subset_left)
  have he : EqOn (vector m T.param) Z horizon :=
    fun _ hx => T.gradient h hu hL hx (hz _ hx).1
  exact ⟨by rw [he hy]; exact (T.time_pos y hy).ne',
    (tangent_acceleration M T.contains hZ (cd_grad M T.param_smooth) he hy (T.tangent y hy)).trans
      ((hz y hy).2.trans (he hy).symm)⟩

end NormalFlow

end TruthMines.Results.MyersPerryRigidity
