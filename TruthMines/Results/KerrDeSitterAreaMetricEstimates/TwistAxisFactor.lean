module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.SmoothSineDivision
import Mathlib.Tactic

/-! # The genuine smooth axis factor of the twist derivative
The inverse shift equation and signed-sine division give the cubic axial factor, including the corners. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem native_twist_derivative_factor {μ:ℝ}(hm:μ≠0){F:Fields}{shift u v:Plane→ℝ}
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)
    (up:∀q:Plane,0<u q)(vp:∀q:Plane,0<v q)
    (sx0:∀x y,shift (-x,y)=shift (x,y))(sxπ:∀x y,shift (2*Real.pi-x,y)=shift (x,y))
    (twist:F.IsShift μ shift Ωπ):
    ∃K:Plane→ℝ,ContDiff ℝ ∞ K∧∀q∈Dπ,orbitD 1 F.twist q=(Real.sin q.2)^3*K q := by
  let f:=orbitD 0 shift
  have fs:ContDiff ℝ ∞ f:=by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact directional_contDiffAt (n:=∞) (planarBasis 0) (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ss.contDiffAt)
  have vanish(p:Plane)(hp:Real.sin p.1=0):f p=0:=reflected_sine_derivative_vanish ss sx0 sxπ hp
  let Q:=smoothSinQuotientX f
  have Qs:ContDiff ℝ ∞ Q:=smooth_sin_quotient_x fs vanish
  let K:=fun p:Plane=>v p^3/(μ*u p)*Q p
  have Ks:ContDiff ℝ ∞ K:=((vs.pow 3).div (contDiff_const.mul us) (fun p=>mul_ne_zero hm (up p).ne')).mul Qs
  have H:EqOn (orbitD 1 F.twist) (fun q=>(Real.sin q.2)^3*K q) Ωπ:=by
    intro p hp
    have sx:0<Real.sin p.1:=Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    have sy:0<Real.sin p.2:=Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have d:=congrArg (fun A:Plane→L[ℝ]ℝ=>A (planarBasis 0)) (twist p hp).fderiv
    change f p=F.dragForm μ p (planarBasis 0) at d
    have d':f p=μ*(F.lapse p/F.axial p^3*orbitD 1 F.twist p):=by
      rw [d]
      norm_num [Routhian.VacuumFields.dragForm,planarBasis,dyConformal]
      exact Or.inl (Or.inl rfl)
    have e:Q p=f p/Real.sin p.1:=ite_eq_right sx.ne'
    change orbitD 1 F.twist p=Real.sin p.2^3*K p
    unfold K
    rw [U,V] at d'
    rw [e,d']
    field_simp [hm,sx.ne',sy.ne',(vp p).ne',(up p).ne']
  have Yd:ContDiff ℝ ∞ (orbitD 1 F.twist):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact directional_contDiffAt (n:=∞) (planarBasis 1) (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)
  have Gs:ContDiff ℝ ∞ (fun q=>(Real.sin q.2)^3*K q):=((Real.contDiff_sin.comp contDiff_snd).pow 3).mul Ks
  have cl:closure Ωπ=Dπ:=by
    change closure (Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi)=Icc 0 Real.pi×ˢIcc 0 Real.pi
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact ⟨K,Ks,H.of_subset_closure Yd.continuous.continuousOn Gs.continuous.continuousOn
    (by rw [←cl];exact subset_closure) (by rw [cl])⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
