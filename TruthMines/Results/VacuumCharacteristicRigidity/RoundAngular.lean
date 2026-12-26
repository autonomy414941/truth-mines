module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundMarking
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular tests on the chosen generator -/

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

namespace Pole
variable (a : Pole) {x : V}

theorem centre (hx : x ∈ side) (he : outward x = a.n) : x ∈ a.W :=
  ⟨hx,by rw [he,den,a.nn];norm_num⟩

theorem vanishes (he : outward x = a.n) (b : V) (hb : η a.n b = 0) :
    a.coeff b x = 0 := by
  rw [coeff,h,he,ConeExample.symm,hb,zero_div]

theorem curvature (hx : x ∈ a.W) (he : outward x = a.n) :
    (a.basis hx).val.gauss (a.basis hx).jet = ratio x ^ 2 := by
  have d := a.tangent_coeff _ _ a.ti a.ni a.ni hx
  have e := a.tangent_coeff _ _ a.tj a.nj a.nj hx
  have di := (First.const x (a.E 2 x) (-1:ℝ)).mul (ratio_rate hx.1 (a.E 2 x))
  have hi := (di.mul d).mvf
  have hj := ((ratio_rate hx.1 (a.E 3 x)).mul e).mvf
  have hd : a.den (outward x) = 2 := by rw [he,den,a.nn];norm_num
  have si : ((a.basis hx).jet 2).w₃ = -(ratio x ^ 2)/2 := by
    change mvfderiv I₄ (fun y => -ratio y * a.coeff a.i y) x (a.E 2 x) = _
    simp only [neg_one_mul,a.vanishes he _ a.ni,zero_mul,add_zero,a.ii,mul_one,hd] at hi
    exact hi.trans (by ring)
  have sj : ((a.basis hx).jet 3).w₂ = ratio x ^ 2/2 := by
    change mvfderiv I₄ (fun y => ratio y * a.coeff a.j y) x (a.E 3 x) = _
    rw [a.vanishes he _ a.nj,zero_mul,add_zero,a.jj,mul_one,hd] at hj
    exact hj.trans (by ring)
  rw [Spin.gauss,si,sj]
  change ratio x ^ 2/2 - -(ratio x ^ 2)/2 - (ratio x*a.coeff a.j x)^2 -
    (-ratio x*a.coeff a.i x)^2 = _
  rw [a.vanishes he _ a.nj,a.vanishes he _ a.ni]
  ring

theorem angular {ε : ℝ} (hx : x ∈ a.W) (he : outward x = a.n) (pos : 0 < ε)
    (h : z x*ratio x^2 ≤ ε) (b c : ℝ) :
    Angular (a.basis hx).val (a.basis hx).jet (z x) ε b c := by
  unfold Angular
  rw [a.curvature hx he,abs_of_nonneg (sq_nonneg _)]
  simp [basis,Frame.val,Frame.jet,Frame.rate,Spin.map,spin,Spin.torsionSq,
    Spin.t₁₁,Spin.t₁₂,Spin.t₂₁,Spin.t₂₂,pos.le,h]

theorem calibrated {ε : ℝ} (hx : x ∈ a.W) (he : outward x = a.n) (pos : 0 < ε)
    (h : z x*ratio x^2 ≤ ε) :
    Calibrated flat ∂₀ observer A ε x (a.basis hx) where
  out := EventuallyEq.rfl
  inc := EventuallyEq.rfl
  observer := by
    filter_upwards with y
    change r y • T = (1/2:ℝ) • (r y • (T + outward y) + r y • (T - outward y))
    module
  f_smooth := (a.opened.eventually_mem hx).mono fun _ h' => (area_rate h'.1 0).1.contMDiffAt
  e_diff := ((differentiableAt_const (2:ℝ)).sub
    ((differentiableAt_const (2:ℝ)).mul (ratio_rate hx.1 0).diff)).mdifferentiableAt
  area := (a.opened.eventually_mem hx).mono fun _ h' => (area h'.1).1
  area_inc := (a.opened.eventually_mem hx).mono fun _ h' => (area h'.1).2
  tr_out := EventuallyEq.rfl
  tr_inc := EventuallyEq.rfl
  optic := by
    filter_upwards with y
    simp [A,basis,Spin.square,Spin.map,spin]
  shear := by
    filter_upwards with y
    simp [A,basis,Spin.shear,Spin.map,spin]
  inaffinity := EventuallyEq.rfl
  F_diff := mdifferentiableAt_const
  F_rate := by simp [Frame.rate,A]
  F₁ := by simp [Frame.rate,A,basis,Frame.val,Spin.map,spin]
  F₂ := by simp [Frame.rate,A,basis,Frame.val,Spin.map,spin]
  screen := a.angular hx he pos h _ _

end Pole

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
