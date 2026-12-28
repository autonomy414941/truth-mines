module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalCoordinateRanges
import Mathlib.Tactic

/-! # Eliminate the negative Carter radial branch -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

/-- Positive cosmological and mass coefficients with a positive
constant permit at most one negative root. -/
theorem no_two_negative_radial_roots {K C ε B r s:ℝ}(hk:0<K)(hc:0<C)(hb:0<B)
    (hr:r<s)(hs:s<0)
    (e:-K*r^4+ε*r^2-2*C*r+B=0)(f:-K*s^4+ε*s^2-2*C*s+B=0):False:=by
  have rn:r<0:=hr.trans hs
  have d:0<r^2-s^2:=by nlinarith [mul_pos (sub_pos.mpr hr) (show 0< -r-s by linarith)]
  have q:0< K*r^2*s^2*(r^2-s^2)+2*C*r*s*(s-r)+B*(r^2-s^2):=by
    have p1:0<K*r^2*s^2*(r^2-s^2):=
      mul_pos (mul_pos (mul_pos hk (sq_pos_of_ne_zero rn.ne)) (sq_pos_of_ne_zero hs.ne)) d
    have p2:0<2*C*r*s*(s-r):=by
      have p:0<r*s:=mul_pos_of_neg_of_neg rn hs
      have a:0<2*C:=by positivity
      have b:0<(2*C)*(r*s)*(s-r):=mul_pos (mul_pos a p) (sub_pos.mpr hr)
      convert b using 1 <;> ring
    exact add_pos (add_pos p1 p2) (mul_pos hb d)
  have z:K*r^2*s^2*(r^2-s^2)+2*C*r*s*(s-r)+B*(r^2-s^2)=0:=by
    linear_combination r^2*f-s^2*e
  linarith

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem positive_radial_range (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    {K C ε B:ℝ}(hk:0<K)(hc:0<C)(hb:0<B)
    (rb:∀x∈Icc 0 Real.pi,(Q.Rx S P x)^2=
        -K*(Q.radialCoordinate S P x)^4+ε*(Q.radialCoordinate S P x)^2-
          2*C*Q.radialCoordinate S P x+B):
    ∀x∈Icc 0 Real.pi,0<Q.radialCoordinate S P x:=by
  let r:=Q.radialCoordinate S P
  let lo:=min (r 0) (r Real.pi)
  let hi:=max (r 0) (r Real.pi)
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  have neq:r 0≠r Real.pi:=by
    rcases Q.radial_strict_order S P hT with h|h
    · exact (h z0 zπ Real.pi_pos).ne
    · exact (h z0 zπ Real.pi_pos).ne'
  have lh:lo<hi:=min_lt_max.mpr neq
  have l0:lo≠0:=by
    unfold lo
    rcases min_choice (r 0) (r Real.pi) with h|h <;> rw [h]
    · exact Q.radial_ne_on_closed S P hD ht hp hJ 0 z0
    · exact Q.radial_ne_on_closed S P hD ht hp hJ Real.pi zπ
  have h0:hi≠0:=by
    unfold hi
    rcases max_choice (r 0) (r Real.pi) with h|h <;> rw [h]
    · exact Q.radial_ne_on_closed S P hD ht hp hJ 0 z0
    · exact Q.radial_ne_on_closed S P hD ht hp hJ Real.pi zπ
  have e0:=rb 0 z0
  have eπ:=rb Real.pi zπ
  rw [(Q.radial_endpoint_zero_rates S P).1] at e0
  rw [(Q.radial_endpoint_zero_rates S P).2] at eπ
  norm_num at e0 eπ
  have roots(t:ℝ)(h:t=r 0∨t=r Real.pi):-K*t^4+ε*t^2-2*C*t+B=0:=by
    rcases h with h|h
    · rw [h]
      change -K*(Q.radialCoordinate S P 0)^4+ε*(Q.radialCoordinate S P 0)^2-2*C*Q.radialCoordinate S P 0+B=0
      linear_combination -e0
    · rw [h]
      change -K*(Q.radialCoordinate S P Real.pi)^4+ε*(Q.radialCoordinate S P Real.pi)^2-2*C*Q.radialCoordinate S P Real.pi+B=0
      linear_combination -eπ
  have pos:0<lo:=by
    by_contra! hn
    have ln:lo<0:=lt_of_le_of_ne hn l0
    have hn':hi<0:=by
      by_contra! h
      have hh:0<hi:=lt_of_le_of_ne h (Ne.symm h0)
      have nz:0∈Ioo lo hi:=⟨ln,hh⟩
      have img:=Q.radial_image S P hT
      change r '' Ioo 0 Real.pi=Ioo lo hi at img
      rw [←img] at nz
      obtain ⟨x,hx,ex⟩:=nz
      exact Q.radial_ne_on_closed S P hD ht hp hJ x (Ioo_subset_Icc_self hx) ex
    exact no_two_negative_radial_roots hk hc hb lh hn' (roots lo (min_choice _ _)) (roots hi (max_choice _ _))
  intro x hx
  rcases Q.radial_strict_order S P hT with h|h
  · exact pos.trans_le ((min_le_left _ _).trans (h.monotoneOn z0 hx hx.1))
  · exact pos.trans_le ((min_le_right _ _).trans (h.antitoneOn hx zπ hx.2))

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
