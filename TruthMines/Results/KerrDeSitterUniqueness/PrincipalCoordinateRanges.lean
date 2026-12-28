module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPolarEndpoints
import Mathlib.Tactic

/-! # Genuine coordinate ranges and positive polar quartic constant -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem polar_image (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    Q.polarCoordinate S P '' Ioo 0 Real.pi=
      Ioo (-|Q.polarCoordinate S P 0|) |Q.polarCoordinate S P 0|:=by
  obtain ⟨e,_⟩:=Q.polar_endpoint_orientation S P hD ht hp hJ
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  rcases Q.polar_strict_order S P hD ht hp hJ with h|h
  · have hlt:=h z0 zπ Real.pi_pos
    rw [e] at hlt
    have neg:Q.polarCoordinate S P 0<0:=by linarith
    rw [(Q.polar_smooth S P).continuous.continuousOn.image_Ioo_of_strictMonoOn Real.pi_pos.le h,e,abs_of_neg neg,neg_neg]
  · have hlt:=h z0 zπ Real.pi_pos
    rw [e] at hlt
    have pos:0<Q.polarCoordinate S P 0:=by linarith
    rw [(Q.polar_smooth S P).continuous.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le h,e,abs_of_pos pos]

theorem radial_image (hT:Q.cT.re≠0):
    Q.radialCoordinate S P '' Ioo 0 Real.pi=
      Ioo (min (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi))
        (max (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)):=by
  have z0:(0:ℝ)∈Icc 0 Real.pi:=⟨le_rfl,Real.pi_pos.le⟩
  have zπ:Real.pi∈Icc 0 Real.pi:=⟨Real.pi_pos.le,le_rfl⟩
  rcases Q.radial_strict_order S P hT with h|h
  · have hlt:=h z0 zπ Real.pi_pos
    rw [(Q.radial_smooth S P).continuous.continuousOn.image_Ioo_of_strictMonoOn Real.pi_pos.le h,min_eq_left hlt.le,max_eq_right hlt.le]
  · have hlt:=h z0 zπ Real.pi_pos
    rw [(Q.radial_smooth S P).continuous.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le h,min_eq_right hlt.le,max_eq_left hlt.le]

theorem polar_zero_interior (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    ∃y∈Ioo 0 Real.pi,Q.polarCoordinate S P y=0:=by
  have h:Q.polarCoordinate S P 0≠0:=by
    intro z
    have s:=(Q.polar_endpoint_orientation S P hD ht hp hJ).2
    rw [z,mul_zero] at s
    exact (lt_irrefl _) s
  have img:=Q.polar_image S P hD ht hp hJ
  have a:0∈Ioo (-|Q.polarCoordinate S P 0|) |Q.polarCoordinate S P 0|:=by
    have z:=abs_pos.mpr h
    exact ⟨by linarith,z⟩
  rw [←img] at a
  exact a

theorem radial_ne_on_closed (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(x:ℝ)(hx:x∈Icc 0 Real.pi):
    Q.radialCoordinate S P x≠0:=by
  obtain ⟨y,hy,hz⟩:=Q.polar_zero_interior S P hD ht hp hJ
  have p:(x,y)∈closedOrbitRect2:=⟨hx,Ioo_subset_Icc_self hy⟩
  intro z
  have e:=Q.boundaryPhi_ne S P hD p
  rw [Q.real_separated_on_boundary S P ht hp (x,y) p,z,hz] at e
  simp at e

theorem radial_endpoint_zero_rates:
    Q.Rx S P 0=0 ∧ Q.Rx S P Real.pi=0:=by
  rw [Q.Rx_formula S P,Q.Rx_formula S P]
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  simp

theorem polar_endpoint_zero_rates:
    Q.Py S P 0=0 ∧ Q.Py S P Real.pi=0:=by
  rw [Q.Py_formula S P,Q.Py_formula S P]
  unfold horizonDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  simp

theorem polar_constant_positive (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)
    {K ε B:ℝ}(pb:∀y∈Icc 0 Real.pi,(Q.Py S P y)^2=
        -K*(Q.polarCoordinate S P y)^4-ε*(Q.polarCoordinate S P y)^2+B):
    0<B ∧ B=(Q.polarCoordinate S P 0)^2*(ε+K*(Q.polarCoordinate S P 0)^2):=by
  obtain ⟨y,hy,hz⟩:=Q.polar_zero_interior S P hD ht hp hJ
  have p:=pb y (Ioo_subset_Icc_self hy)
  rw [hz] at p
  simp at p
  have b:0<B:=p ▸ sq_pos_of_ne_zero (Q.Py_ne S P hD hJ ht hp hy)
  have e:=pb 0 ⟨le_rfl,Real.pi_pos.le⟩
  rw [(Q.polar_endpoint_zero_rates S P).1] at e
  norm_num at e
  exact ⟨b,by linear_combination -e⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
