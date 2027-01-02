/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ToroidalBandTransport
public import TruthMines.Results.BlackRingRigidity.ReferenceNormal
import Mathlib.Tactic.FunProp

/-! The actual transverse velocity of the normalized toroidal transport.
Differentiating its composition law gives a common direction for the
whole compact band and the factored comparison along its paths. -/

@[expose] public noncomputable section
open Set Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.Toroidal

def levelDomain (_ν : ℝ) : Set E := ringRegular \ ringAxis

theorem levelDomain_open (ν : ℝ) : IsOpen (levelDomain ν) :=
  ringRegular_open.sdiff ringAxis_closed

theorem levelDomain_iff {ν : ℝ} (hν : 0<ν) (x : E) :
    x∈levelDomain ν ↔ validLevel ν (rho ν x) := by
  rw [validLevel_iff hν]
  exact and_congr (rho_pos_iff hν x).symm (rho_below_axis_iff hν x).symm

def radial (ν : ℝ) (x : E) : E :=
  fderiv ℝ (fun z : ℝ×E=>bandTransport ν z.1 z.2) (rho ν x,x) ((1:ℝ),0)

theorem transport_domain_open {ν : ℝ} (hν : 0<ν) :
    IsOpen {z : ℝ×E | validLevel ν z.1 ∧ validLevel ν (rho ν z.2)} := by
  have he : {z : ℝ×E | validLevel ν z.1 ∧ validLevel ν (rho ν z.2)} =
      Ioo (0:ℝ) (ν⁻¹) ×ˢ levelDomain ν := by
    ext z
    simp [validLevel_iff hν,levelDomain_iff hν z.2,mem_Ioo,mem_prod,← and_assoc]
  rw [he]
  exact isOpen_Ioo.prod (levelDomain_open ν)

theorem radial_cd {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (radial ν) (levelDomain ν) := by
  have hd : ContDiffOn ℝ ∞ (fun x : E=>(rho ν x,x)) (levelDomain ν) :=
    ((contDiffOn_rho hν).mono diff_subset).prodMk contDiffOn_id
  have hm : MapsTo (fun x : E=>(rho ν x,x)) (levelDomain ν)
      {z | validLevel ν z.1 ∧ validLevel ν (rho ν z.2)} := by
    intro x hx
    exact ⟨(levelDomain_iff hν x).mp hx,(levelDomain_iff hν x).mp hx⟩
  unfold radial
  exact (((bandTransport_contDiffOn hν).fderiv_of_isOpen (transport_domain_open hν)
    (by simp)).comp hd hm).clm_apply contDiffOn_const

theorem transport_hasDerivAt {ν b : ℝ} (hν : 0<ν) (hb : validLevel ν b)
    {x : E} (hx : x∈levelDomain ν) :
    HasDerivAt (fun t=>bandTransport ν t x) (radial ν (bandTransport ν b x)) b := by
  let y := bandTransport ν b x
  have hy : validLevel ν (rho ν y) := by
    change validLevel ν (rho ν (bandTransport ν b x))
    rw [bandTransport_level hν hb x ((levelDomain_iff hν x).mp hx)]
    exact hb
  have hρ : rho ν y=b := bandTransport_level hν hb x ((levelDomain_iff hν x).mp hx)
  have harg : HasDerivAt (fun t : ℝ => (t,y)) ((1:ℝ),(0:E)) b :=
    (hasDerivAt_id' b).prodMk (hasDerivAt_const b y)
  have hF := ((bandTransport_contDiffAt hν hb y hy).differentiableAt (by simp)).hasFDerivAt
  have h := hF.comp_hasDerivAt b harg
  change HasDerivAt (fun t=>bandTransport ν t y)
    (fderiv ℝ (fun z : ℝ×E=>bandTransport ν z.1 z.2) (b,y) ((1:ℝ),0)) b at h
  have he : (fun t=>bandTransport ν t y)=fun t=>bandTransport ν t x := by
    funext t
    exact bandTransport_compose hν hb x ((levelDomain_iff hν x).mp hx)
  rw [he] at h
  unfold radial
  rw [hρ]
  exact h

theorem radial_level {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈levelDomain ν) :
    ∑ i,rhoCov ν x i*radial ν x i=1 := by
  have hv := (levelDomain_iff hν x).mp hx
  have hb := bandTransport_identity hν x hv
  have ht := transport_hasDerivAt hν hv hx
  rw [hb] at ht
  have hρ := ((contDiffOn_rho hν).contDiffAt (ringRegular_open.mem_nhds hx.1)).differentiableAt (by simp)
  have hρ' : HasFDerivAt (rho ν) (fderiv ℝ (rho ν) x) (bandTransport ν (rho ν x) x) := by
    rw [hb]
    exact hρ.hasFDerivAt
  have hd := hρ'.comp_hasDerivAt (rho ν x) ht
  have he : (fun t=>rho ν (bandTransport ν t x))=ᶠ[𝓝 (rho ν x)] fun t=>t := by
    have hn := isOpen_Ioo.mem_nhds ((validLevel_iff hν).mp hv)
    filter_upwards [hn] with t ht
    exact bandTransport_level hν ((validLevel_iff hν).mpr ht) x hv
  have hD := hd.deriv
  change deriv (fun t=>rho ν (bandTransport ν t x)) (rho ν x)=_ at hD
  rw [he.deriv_eq] at hD
  change deriv id (rho ν x)=_ at hD
  rw [deriv_id'] at hD
  have he' : radial ν x=∑ i,radial ν x i • e i := by
    ext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  have hsum : fderiv ℝ (rho ν) x (radial ν x)=∑ i,radial ν x i*rhoCov ν x i := by
    conv_lhs=>rw [he']
    simp [map_sum,map_smul,rhoCov,D,Coordinate.partialAlong,smul_eq_mul]
  rw [hsum] at hD
  simpa only [mul_comm] using hD.symm

theorem radial_shift {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈levelDomain ν) (s : ℝ) :
    radial ν (shift s x)=radial ν x := by
  have hv := (levelDomain_iff hν x).mp hx
  have hxs : shift s x∈levelDomain ν :=
    (levelDomain_iff hν _).mpr (by rwa [rho_shift])
  have hs := transport_hasDerivAt hν hv hx
  rw [bandTransport_identity hν x hv] at hs
  have hs' := transport_hasDerivAt hν ((levelDomain_iff hν _).mp hxs) hxs
  rw [bandTransport_identity hν _ ((levelDomain_iff hν _).mp hxs),rho_shift] at hs'
  have he : (fun t=>bandTransport ν t (shift s x))=
      fun t=>bandTransport ν t x+s • e 0 := by
    funext t
    exact bandTransport_shift ν t s x
  rw [he] at hs'
  exact hs'.unique (hs.add_const (s • e 0))

end TruthMines.Results.BlackRingRigidity.RingComparison
