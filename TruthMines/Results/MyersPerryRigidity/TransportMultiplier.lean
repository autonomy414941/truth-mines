module
public import TruthMines.Results.MyersPerryRigidity.WaveMultiplier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Transport on the same collar, with the same weight and density. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier

open TruthMines.Core.Geometry.Lorentzian


variable {m : Sym2Field5} {U : Set Vec5} {R σ v w u : Scalar} {x : Vec5} {L : VecField5}

def drift (L : VecField5) (R σ : Scalar) : Scalar :=
  fun x => σ x * along L R x

def driftFlux (m : Sym2Field5) (L : VecField5) (R σ : Scalar) : Current :=
  fun x i => nativeMetricDensity5 m x * drift L R σ x * L x i

def transportPotential (m : Sym2Field5) (L : VecField5) (R σ : Scalar) : Scalar :=
  fun x => drift L R σ x ^ 2 - div (driftFlux m L R σ) x / nativeMetricDensity5 m x

def transportCurrent (m : Sym2Field5) (L : VecField5) (R σ v : Scalar) : Current :=
  fun x i => (v x * v x) * driftFlux m L R σ x i

def transportDefect (m : Sym2Field5) (L : VecField5) (R σ w u : Scalar) (x : Vec5) :=
  let v := fun y => w y * u y
  (w x * along L u x)^2 -
    ((along L v x)^2 + transportPotential m L R σ x * (v x)^2)

theorem cd_driftFlux (h : Patch m U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (hs : ContDiffOn ℝ ∞ σ U) (i : I) :
    ContDiffOn ℝ ∞ (fun z => driftFlux m L R σ z i) U := by
  have hd : ContDiffOn ℝ ∞ (along L R) U := by
    exact ContDiffOn.sum fun j _ => (smoothComponent5 hl j).mul (cd_deriv h hr j)
  exact ((nativeMetricDensity_smooth5 h.hg h.hd).mul (hs.mul hd)).mul (smoothComponent5 hl i)

theorem transport_conjugate (h : Patch m U) (hx : x ∈ U) (hw : ContDiffOn ℝ ∞ w U)
    (hu : ContDiffOn ℝ ∞ u U) (he : weightLaw U w σ R) (L : VecField5) :
    w x * along L u x =
      along L (fun y => w y * u y) x + drift L R σ x * (w x * u x) := by
  unfold drift along
  simp only [pd_prod (diff h hx hw) (diff h hx hu), he x hx,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem transport_div (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (hs : ContDiffOn ℝ ∞ σ U) (hv : ContDiffOn ℝ ∞ v U) :
    div (transportCurrent m L R σ v) x =
      nativeMetricDensity5 m x * (2 * v x * drift L R σ x * along L v x) +
      v x ^ 2 * div (driftFlux m L R σ) x := by
  unfold div along transportCurrent
  simp only [pd_prod (diff h hx (hv.mul hv)) (diff h hx (cd_driftFlux h hl hr hs _)),
    pd_prod (diff h hx hv) (diff h hx hv), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold driftFlux; ring

theorem transport_identity (h : Patch m U) (hx : x ∈ U) (hl : ContDiffOn ℝ ∞ L U)
    (hr : ContDiffOn ℝ ∞ R U) (hs : ContDiffOn ℝ ∞ σ U) (hw : ContDiffOn ℝ ∞ w U)
    (hu : ContDiffOn ℝ ∞ u U) (he : weightLaw U w σ R) :
    nativeMetricDensity5 m x * transportDefect m L R σ w u x =
      div (transportCurrent m L R σ (fun y => w y*u y)) x := by
  rw [transport_div h hx hl hr hs (hw.mul hu)]
  unfold transportDefect transportPotential
  dsimp only
  rw [transport_conjugate h hx hw hu he]
  have hd := nativeMetricDensity_pos5 (h.hd x hx)
  field_simp
  ring

end Multiplier

end TruthMines.Results.MyersPerryRigidity
