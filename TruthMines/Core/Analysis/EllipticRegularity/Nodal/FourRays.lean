/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.SectorSigns
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four cyclic alternating rays at a conductivity critical point

For the axially invariant case, two consecutive simple roots on the
open meridian suffice. The middle sign is unchanged under rotation by
pi about the axis; reflecting it gives a fourth, correctly cyclically
ordered ray. The signs of the actual centered solution hold on all
four rays for a common positive interval of radii.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Real Set Finset
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

/-- Plane coordinates (cos t, 0, sin t) in the actual three-dimensional
Euclidean space. -/
def meridianPlaneRay (t : ℝ) : E 3 :=
  Real.cos t • stdBasis 0 + Real.sin t • stdBasis 2

theorem meridianPlaneRay_eq (t : ℝ) :
    meridianPlaneRay t = axialMeridian (Real.pi/2-t) := by
  simp [meridianPlaneRay,axialMeridian,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]

theorem meridianPlaneRay_norm (t : ℝ) : ‖meridianPlaneRay t‖=1 := by
  rw [meridianPlaneRay_eq,axialMeridian_norm]

private def meridianPlaneUnit (t : ℝ) : UnitSphere 3 :=
  ⟨meridianPlaneRay t,by simpa [Metric.mem_sphere,dist_zero_right] using meridianPlaneRay_norm t⟩

private theorem axialMeridian_reflect (t : ℝ) :
    axialMeridian (2*Real.pi-t) = axialRotation Real.pi (axialMeridian t) := by
  ext i
  fin_cases i <;> simp [axialMeridian,axialRotation,stdBasis,PiLp.smul_apply,PiLp.add_apply,
    Real.sin_sub,Real.cos_sub,Real.sin_two_pi,Real.cos_two_pi,Real.sin_pi,Real.cos_pi]

private theorem same_sign_on_interval {f : ℝ→ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a≤b) (h : ∀ t∈Icc a b, f t≠0) : 0<f a*f b := by
  by_contra! hh
  have hn := mul_ne_zero (h a ⟨le_rfl,hab⟩) (h b ⟨hab,le_rfl⟩)
  have hneg : f a*f b<0 := lt_of_le_of_ne hh hn
  rcases mul_neg_iff.mp hneg with hsg|hsg
  · obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hab hf.continuousOn
      (show (0:ℝ)∈Icc (f b) (f a) from ⟨hsg.2.le,hsg.1.le⟩)
    exact h t ht hz
  · obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hab hf.continuousOn
      (show (0:ℝ)∈Icc (f a) (f b) from ⟨hsg.1.le,hsg.2.le⟩)
    exact h t ht hz

/-- Four cyclically ordered meridian-plane rays with strictly alternating
signs for every nonzero axially invariant harmonic of degree at least two. -/
theorem axial_harmonic_four_cyclic_rays {P : E 3→ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hk : 2≤k) (hh : ∀ r x, P (r • x)=r^k*P x)
    (hLap : Laplacian.laplacian P=0) (hrot : ∀ φ x, P (axialRotation φ x)=P x)
    (hne : P≠0) :
    ∃ t₀ t₁ t₂ t₃ s : ℝ, t₀<t₁ ∧ t₁<t₂ ∧ t₂<t₃ ∧ t₃<t₀+2*Real.pi ∧
      (s=1 ∨ s=-1) ∧ 0<s*P (meridianPlaneRay t₀) ∧
      0<(-s)*P (meridianPlaneRay t₁) ∧ 0<s*P (meridianPlaneRay t₂) ∧
      0<(-s)*P (meridianPlaneRay t₃) := by
  obtain ⟨T,hcard,hT,hzero⟩ := axial_harmonic_nodal_rays hP k hh hLap hrot hne
  have hTne : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' hTne
  have hx : x∈T := min'_mem _ _
  have hE : (T.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx,hcard]; omega)
  let y := (T.erase x).min' hE
  have hy' : y∈T.erase x := min'_mem _ _
  have hy : y∈T := (mem_erase.mp hy').2
  have hxy : x<y := lt_of_le_of_ne (min'_le _ _ hy) (Ne.symm (mem_erase.mp hy').1)
  have hgap : ∀ t∈Ioo x y, t∉T := by
    intro t ht h
    have hm : t∈T.erase x := mem_erase.mpr ⟨ht.1.ne',h⟩
    exact (not_le_of_gt ht.2) (min'_le _ _ hm)
  obtain ⟨hxi,_,_,δx,hδx,hxsign⟩ := hT x hx
  obtain ⟨hyi,_,_,δy,hδy,hysign⟩ := hT y hy
  let δ := min (min δx δy) (min x (min (Real.pi-y) (y-x)))/4
  have hδ : 0<δ := by
    apply div_pos _ (by norm_num)
    exact lt_min (lt_min hδx hδy) (lt_min hxi.1 (lt_min (sub_pos.mpr hyi.2) (sub_pos.mpr hxy)))
  have hdδx : 4*δ≤δx := by
    dsimp [δ]; linarith [min_le_left (min δx δy) (min x (min (Real.pi-y) (y-x))),min_le_left δx δy]
  have hdδy : 4*δ≤δy := by
    dsimp [δ]; linarith [min_le_left (min δx δy) (min x (min (Real.pi-y) (y-x))),min_le_right δx δy]
  have hdx : 4*δ≤x := by
    dsimp [δ]; linarith [min_le_right (min δx δy) (min x (min (Real.pi-y) (y-x))),min_le_left x (min (Real.pi-y) (y-x))]
  have hdy : 4*δ≤Real.pi-y := by
    dsimp [δ]; linarith [min_le_right (min δx δy) (min x (min (Real.pi-y) (y-x))),min_le_right x (min (Real.pi-y) (y-x)),min_le_left (Real.pi-y) (y-x)]
  have hdgap : 4*δ≤y-x := by
    dsimp [δ]; linarith [min_le_right (min δx δy) (min x (min (Real.pi-y) (y-x))),min_le_right x (min (Real.pi-y) (y-x)),min_le_right (Real.pi-y) (y-x)]
  let a := x-δ
  let b := x+δ
  let c := y+δ
  let d := 2*Real.pi-b
  let f := P ∘ axialMeridian
  have hf : Continuous f := hP.continuous.comp
    ((Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const))
  have hab : a<b := by dsimp [a,b]; linarith
  have ha0 : 0<a := by dsimp [a]; linarith
  have hbc : b<c := by dsimp [b,c]; linarith
  have hcπ : c<Real.pi := by dsimp [c]; linarith
  have hdπ : Real.pi<d := by dsimp [d]; linarith
  have hd2π : d<2*Real.pi := by dsimp [d]; linarith
  have hAB : f a*f b<0 := hxsign δ ⟨hδ,by linarith⟩
  have hYC : f (y-δ)*f c<0 := hysign δ ⟨hδ,by linarith⟩
  have hBY : 0<f b*f (y-δ) := by
    apply same_sign_on_interval hf (by dsimp [b]; linarith)
    intro t ht hz
    have htgap : t∈Ioo x y := by
      constructor
      · dsimp [b] at ht; linarith [ht.1]
      · linarith [ht.2]
    have hti : t∈Ioo (0:ℝ) Real.pi := ⟨hxi.1.trans htgap.1,htgap.2.trans hyi.2⟩
    exact hgap t htgap ((hzero t hti).mp hz)
  have hDB : f d=f b := by
    change P (axialMeridian (2*Real.pi-b))=P (axialMeridian b)
    rw [axialMeridian_reflect,hrot]
  let T0 := Real.pi/2-d
  let T1 := Real.pi/2-c
  let T2 := Real.pi/2-b
  let T3 := Real.pi/2-a
  have h0 : P (meridianPlaneRay T0)=f b := by
    rw [meridianPlaneRay_eq,show Real.pi/2-T0=d by dsimp [T0];ring]
    exact hDB
  have h1 : P (meridianPlaneRay T1)=f c := by
    rw [meridianPlaneRay_eq,show Real.pi/2-T1=c by dsimp [T1];ring]
    rfl
  have h2 : P (meridianPlaneRay T2)=f b := by
    rw [meridianPlaneRay_eq,show Real.pi/2-T2=b by dsimp [T2];ring]
    rfl
  have h3 : P (meridianPlaneRay T3)=f a := by
    rw [meridianPlaneRay_eq,show Real.pi/2-T3=a by dsimp [T3];ring]
    rfl
  have h01 : T0<T1 := by dsimp [T0,T1]; linarith
  have h12 : T1<T2 := by dsimp [T1,T2]; linarith
  have h23 : T2<T3 := by dsimp [T2,T3]; linarith
  have h30 : T3<T0+2*Real.pi := by dsimp [T3,T0]; linarith
  rcases mul_neg_iff.mp hAB with h|h
  · have hYneg : f (y-δ)<0 := by
      rcases mul_pos_iff.mp hBY with hh'|hh'
      · linarith [hh'.1,h.2]
      · exact hh'.2
    have hCpos : 0<f c := by
      rcases mul_neg_iff.mp hYC with hh'|hh'
      · linarith [hh'.1]
      · exact hh'.2
    refine ⟨T0,T1,T2,T3,-1,h01,h12,h23,h30,Or.inr rfl,?_,?_,?_,?_⟩ <;>
      simp [h0,h1,h2,h3,h.1,h.2,hCpos]
  · have hYpos : 0<f (y-δ) := by
      rcases mul_pos_iff.mp hBY with hh'|hh'
      · exact hh'.2
      · linarith [hh'.1,h.2]
    have hCneg : f c<0 := by
      rcases mul_neg_iff.mp hYC with hh'|hh'
      · exact hh'.2
      · linarith [hh'.1]
    refine ⟨T0,T1,T2,T3,1,h01,h12,h23,h30,Or.inl rfl,?_,?_,?_,?_⟩ <;>
      simp [h0,h1,h2,h3,h.1,h.2,hCneg]

/-- The actual planar solution has four strictly cyclically ordered,
alternating rays at a nonconstant critical germ. -/
theorem conductivity_critical_planar_four_rays {U : Set (E 2)}
    (hU : IsOpen U) (hconn : IsPreconnected U) {a u : E 2→ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0<a x) (hpde : ∀ x∈U, conductivityDiv a u x=0)
    {p : E 2} (hp : p∈U) (hcrit : fderiv ℝ u p=0)
    (hnc : ∃ q∈U, u q≠u p) :
    ∃ t₀ t₁ t₂ t₃ R : ℝ, t₀<t₁ ∧ t₁<t₂ ∧ t₂<t₃ ∧
      t₃<t₀+2*Real.pi ∧ 0<R ∧ ∀ r∈Ioc (0:ℝ) R,
      0<u (p+r • planarRay t₀)-u p ∧ u (p+r • planarRay t₁)-u p<0 ∧
      0<u (p+r • planarRay t₂)-u p ∧ u (p+r • planarRay t₃)-u p<0 := by
  obtain ⟨k,hk,_,_,θ,C,_,_,R,hR,h⟩ := conductivity_critical_planar_sector_signs
    hU hconn ha hu hpos hpde hp hcrit hnc
  have hk' : 0<(k:ℝ) := by positivity
  have hd : 0<Real.pi/(k:ℝ) := div_pos Real.pi_pos hk'
  have hbound : 3*Real.pi/(k:ℝ)<2*Real.pi := (div_lt_iff₀ hk').mpr (by nlinarith [Real.pi_pos,show (2:ℝ)≤k by exact_mod_cast hk])
  refine ⟨θ,θ+1*Real.pi/k,θ+2*Real.pi/k,θ+3*Real.pi/k,R/2,?_,?_,?_,?_,by positivity,?_⟩
  · simpa only [one_mul] using lt_add_of_pos_right θ hd
  · rw [one_mul,show (2:ℝ)*Real.pi/k=2*(Real.pi/k) by ring]; linarith
  · rw [show (2:ℝ)*Real.pi/k=2*(Real.pi/k) by ring,show (3:ℝ)*Real.pi/k=3*(Real.pi/k) by ring]; linarith
  · linarith
  · intro r hr
    have hr' : r∈Ioo (0:ℝ) R := ⟨hr.1,by linarith [hr.2]⟩
    exact ⟨by simpa using h r hr' 0,by simpa using h r hr' 1,
      by simpa using h r hr' 2,by have hh := h r hr' 3; norm_num at hh; exact sub_neg.mpr hh⟩

/-- Four genuine cyclic alternating rays of the original axially invariant
conductivity solution, with a single positive radius valid on all rays. -/
theorem conductivity_critical_axial_four_rays {U : Set (E 3)}
    (hU : IsOpen U) (hconn : IsPreconnected U) {a u : E 3→ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x∈U, 0<a x) (hpde : ∀ x∈U, conductivityDiv a u x=0)
    {p : E 3} (hp : p∈U) (hcrit : fderiv ℝ u p=0)
    (hnc : ∃ q∈U, u q≠u p)
    (hrot : ∀ t, (fun v => u (p+axialRotation t v)) =ᶠ[𝓝 0] fun v => u (p+v)) :
    ∃ t₀ t₁ t₂ t₃ R s : ℝ, t₀<t₁ ∧ t₁<t₂ ∧ t₂<t₃ ∧
      t₃<t₀+2*Real.pi ∧ 0<R ∧ (s=1 ∨ s=-1) ∧ ∀ r∈Ioc (0:ℝ) R,
      0<s*(u (p+r • meridianPlaneRay t₀)-u p) ∧
      0<(-s)*(u (p+r • meridianPlaneRay t₁)-u p) ∧
      0<s*(u (p+r • meridianPlaneRay t₂)-u p) ∧
      0<(-s)*(u (p+r • meridianPlaneRay t₃)-u p) := by
  obtain ⟨k,hk,hvan,hjet,hne,hLap,_,_⟩ := conductivity_critical_leading_harmonic
    (n:=3) (by omega) hU hconn ha hu hpos hpde hp hcrit hnc
  let v : E 3→ℝ := fun x => u x-u p
  let P := homogeneousTaylorTerm k v p
  have hv : ContDiffOn ℝ ∞ v U := hu.sub contDiffOn_const
  have hr : ∀ t, (fun x => v (p+axialRotation t x)) =ᶠ[𝓝 0] fun x => v (p+x) := by
    intro t
    filter_upwards [hrot t] with x hx
    simp [v,hx]
  have hpRot := homogeneousTaylorTerm_axial_invariant hU hv hp k hr
  obtain ⟨t₀,t₁,t₂,t₃,s,h01,h12,h23,h30,hs,h0,h1,h2,h3⟩ :=
    axial_harmonic_four_cyclic_rays (homogeneousTaylorTerm_smooth k v p) k hk
      (fun r x => homogeneousTaylorTerm_smul k v p x r) hLap hpRot hne
  let w₀ := meridianPlaneUnit t₀
  let w₁ := meridianPlaneUnit t₁
  let w₂ := meridianPlaneUnit t₂
  let w₃ := meridianPlaneUnit t₃
  let c := min (s*P w₀) (min ((-s)*P w₁) (min (s*P w₂) ((-s)*P w₃)))
  have hc : 0<c := lt_min h0 (lt_min h1 (lt_min h2 h3))
  have hS : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  have hS' : |-s|=1 := by rw [abs_neg,hS]
  obtain ⟨R,hR,hsign⟩ := homogeneousTaylorTerm_strict_sign hU hv hp k hvan hc
  have hm0 : c≤s*P w₀ := min_le_left _ _
  have hm1 : c≤(-s)*P w₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : c≤s*P w₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : c≤(-s)*P w₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t₀,t₁,t₂,t₃,R/2,s,h01,h12,h23,h30,by positivity,hs,fun r hrad => ?_⟩
  have hr' : r∈Ioo (0:ℝ) R := ⟨hrad.1,by linarith [hrad.2]⟩
  exact ⟨hsign r hr' w₀ s hS hm0,hsign r hr' w₁ (-s) hS' hm1,
    hsign r hr' w₂ s hS hm2,hsign r hr' w₃ (-s) hS' hm3⟩

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
