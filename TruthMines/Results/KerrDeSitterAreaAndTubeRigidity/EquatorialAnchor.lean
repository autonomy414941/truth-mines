module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalFrame
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.TubeStability
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! # A mass-free nonvanishing anchor inside every subextremal exterior

Rolle's theorem applied to Δ/r⁴ yields an interior equatorial orbit where
the two actual chiral coefficients are opposite real numbers. The positive
perturbed energy cannot equal their perturbed product in the specified tube.
-/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
open Set Complex Radial BoyerLindquist

theorem equatorial_radius {l M a rp rc : ℝ} (hp : 0<rp) (hc : rp<rc)
    (h₁ : delta l M a rp=0) (h₂ : delta l M a rc=0) :
    ∃r∈Ioo rp rc, r*slope l M a r=4*delta l M a r := by
  let f := fun r : ℝ => delta l M a r/r^4
  have dz (r:ℝ) (rn:r≠0) : HasDerivAt f
      ((slope l M a r*r^4-delta l M a r*(4*r^3))/(r^4)^2) r := by
    exact (dRad.div ((hasDerivAt_id r).pow 4) (pow_ne_zero 4 rn)).congr_deriv
      (by dsimp; ring)
  obtain ⟨r,hr,z⟩:=exists_hasDerivAt_eq_zero hc
    (fun r h=>(dz r (hp.trans_le h.1).ne').continuousAt.continuousWithinAt)
    (by simp [f,h₁,h₂]) (fun r h=>dz r (hp.trans h.1).ne')
  have rn := (hp.trans hr.1).ne'
  have van := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ (pow_ne_zero 4 rn))
  have fact : (r*slope l M a r-4*delta l M a r)*r^3=0 := by linear_combination van
  exact ⟨r,hr,sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (pow_ne_zero 3 rn))⟩

theorem equatorial_pair {l M a r : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hd : 0<delta l M a r) (crit : r*slope l M a r=4*delta l M a r) :
    chiralPair l M a r 0 = ((↑(a/r):ℂ),-(↑(a/r):ℂ)) := by
  have hu : (0:ℝ)^2<1 := by norm_num
  have k : 0<dr l M a r := Real.sqrt_pos.mpr hd
  have kk : (dr l M a r)^2=delta l M a r := Real.sq_sqrt hd.le
  have x : slope l M a r/(4*dr l M a r)=dr l M a r/r := by
    field_simp [hr.ne',k.ne']
    nlinarith only [crit,kk]
  have s : sig a r 0=r^2 := by simp [sig,kdsSigma]
  have H : physicalH l M a r 0=0 := by
    apply Complex.ext
    · simp [physicalH,physicalL,s,x]; field_simp [hr.ne']; ring
    · simp [physicalH,physicalL]
  have B : coulombConnection l M a r 0 = (↑(a/r):ℂ) := by
    rw [coulombConnection_eq hl hM hr hu hd]
    apply Complex.ext
    · simp [s,v,w]; field_simp [hr.ne']
    · simp
  rw [chiralPair_eq hl hM hr hu hd,H,B]
  simp

/-- Gauss then identifies the left side ν−Re(AC) with the normalized
real curvature. This lower bound uses neither nonvanishing nor a choice
of phase of E. -/
theorem equatorial_gauss_lower_bound {A C : ℂ} {n ν t : ℝ} (pn : 0<n)
    (ht : ‖(t:ℂ)‖≤10*n) (dν : |ν-n^2|≤4*(1/16384:ℝ)*n^2)
    (dA : ‖A-(t:ℂ)‖≤(1/16384:ℝ)*n) (dC : ‖C-(-(t:ℂ))‖≤(1/16384:ℝ)*n) :
    (1-25/16384:ℝ)*n^2+t^2≤ν-(A*C).re := by
  have est := FourCurrent.product_perturb (a:=10) (b:=10) (c:=1) (d:=1)
    (e:=1/16384) (by norm_num) (by norm_num) pn.le (by norm_num) (by norm_num)
    (by norm_num) ht (by simpa using ht : ‖-(t:ℂ)‖ ≤ 10*n)
    (by simpa using dA) (by simpa using dC)
  have re := (Complex.abs_re_le_norm _).trans est
  rw [Complex.sub_re] at re
  have bg : ((t:ℂ)*(-(t:ℂ))).re= -t^2 := by simp [Complex.mul_re]; ring
  rw [bg] at re
  nlinarith only [(abs_le.mp re).2,(abs_le.mp dν).1]

theorem equatorial_gauss_obstruction {A C : ℂ} {n ν t : ℝ} (pn : 0<n)
    (ht : ‖(t:ℂ)‖≤10*n) (dν : |ν-n^2|≤4*(1/16384:ℝ)*n^2)
    (dA : ‖A-(t:ℂ)‖≤(1/16384:ℝ)*n) (dC : ‖C-(-(t:ℂ))‖≤(1/16384:ℝ)*n) :
    A*C≠(ν:ℂ) := by
  intro prod
  have h:=equatorial_gauss_lower_bound pn ht dν dA dC
  rw [prod,Complex.ofReal_re,sub_self] at h
  nlinarith only [h,sq_nonneg t,sq_pos_of_pos pn]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
