module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CompleteCertificate
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CoverTheorem
import Mathlib.Tactic

/-! # All-spin positivity on the open Kerr–de Sitter exterior

Both roots of the auxiliary radial quadratic are included. In particular the
mass/angular-momentum ratio is not limited by a small-spin threshold. The result
is pointwise on the open exterior and does not put either horizon inside a finite
conformal rectangle in the extremal case.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

open Radial

/-- Two independently checked radial-branch covers give a common lower energy
scale and a positive Hermitian margin, uniformly throughout the physical chart. -/
theorem subextremal_chart_margin {p a h x t R z : ℝ} (hc : Chart p a h x t R)
    (hz : 0≤z) (h₁ : z<1) :
    1/16 < en R h (a*p) z ∧
    FourCurrent.Margin (1/128) (en R h (a*p) z) (axialLog R h (a*p) z)
      (primitive x h (a*p) z-axialLog R h (a*p) z) (connection x h (a*p) z) :=
  Enclosure.chartGoal_of_verified hc hz h₁ Enclosure.cP Enclosure.cM

/-- Horizon data, not assumptions on the two minors, are the input. The
dimensionless spin is `a/r`; the sign of the Boyer–Lindquist angular
coordinate is chosen so that the spin parameter is nonnegative. -/
theorem subextremal_vieta_margin {l M a rm rp rc r z : ℝ} (hl : 0<l) (hm : 0≤rm)
    (hmr : rm≤rp) (hb : 0<rp) (hr : rp<r) (hc : r<rc) (ha : 0≤a)
    (hs : a^2 = l*(rm*rp*rc*(rm+rp+rc)))
    (hM : 2*M = l*((rp+rc)*(rm+rp)*(rm+rc)))
    (hV : 1 = l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2)
    (hz : 0≤z) (h₁ : z<1) :
    let k := Real.sqrt (delta l M a r)
    let R := Radial.slope l M a r/(4*k)
    Enclosure.chartGoal (k/r) (l*r^2) (a/r) z R := by
  dsimp only
  have c := chart_of_vieta hl hm hmr hb hr hc ha hs hM hV
  have eq : (a/rp)*(rp/r)=a/r := by field_simp [hb.ne',(hb.trans hr).ne']
  simpa only [Enclosure.chartGoal,eq] using subextremal_chart_margin c hz h₁

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
