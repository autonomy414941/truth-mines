/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearScalars5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma radialDeriv5_eq_native (S : CompactT2HorizonShell3) {f : Vec5→ℝ} (x : Vec5) :
    radialDeriv5 S f x=S.radialDeriv5 f x := rfl

lemma boostTangentVec5_radial_derivative_zero (S : CompactT2HorizonShell3) (i : Fin 4)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    fderiv ℝ (boostTangentVec5 S i) x (S.radialDir5 x)=0 := by
  let R := fun t : ℝ=>x+t • S.radialDir5 x
  have hR : HasDerivAt R (S.radialDir5 x) 0 := by
    unfold R
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (S.radialDir5 x)).const_add x)
  have hd : DifferentiableAt ℝ (boostTangentVec5 S i) (R 0) := by
    have he : R 0=x := by simp [R]
    rw [he]
    exact ((boostTangentVec5_smooth S i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
  have he : ∀ t∈Ioo (-S.r₀) S.r₀,boostTangentVec5 S i (R t)=boostTangentVec5 S i x := by
    intro t ht
    have hp : proj4 (R t)=proj4 x+t • S.gradR4 (proj4 x) := by
      unfold R
      rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
      simp [CompactT2HorizonShell3.radialDir5]
    unfold boostTangentVec5 CompactT2HorizonShell3.tangentProj4
    rw [hp,S.gradR4_ray_eq hx.1 hx.2 ht]
  have hev : (boostTangentVec5 S i ∘ R)=ᶠ[nhds (0:ℝ)] fun _=>boostTangentVec5 S i x := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-S.r₀) S.r₀ from ⟨neg_lt_zero.mpr S.hr₀,S.hr₀⟩)] with t ht
    exact he t ht
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hR
  have h := (hh.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0:ℝ) (boostTangentVec5 S i x))
  simpa [R] using h

/-- A genuine radially constant tangent has mixed-metric first
derivative equal to minus the native horizon twist. -/
lemma radialDeriv_boost_mixed_horizon5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i : Fin 4)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    radialDeriv5 S (fun z=>bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)) x=
      -S.horizonTwistForm5 g x (boostTangentVec5 S i x) := by
  let T := boostTangentVec5 S i
  let L := S.radialDir5 x
  have ht := boostTangentVec5_radial_derivative_zero S i hx
  change fderiv ℝ T x L=0 at ht
  have hdT := ((boostTangentVec5_smooth S i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
  have hpT (j : Fin 5) : fderiv ℝ (fun z=>T z j) x L=0 := by
    have h := DFunLike.congr_fun ((proj5CLM j).hasFDerivAt.comp x hdT.hasFDerivAt).fderiv L
    change fderiv ℝ (fun z=>T z j) x L=(fderiv ℝ T x L) j at h
    rw [ht] at h
    exact h
  have he : (fun z=>bilinForm5 (g z) (horizonNullGen5 z) (T z))=
      fun z=>∑ j : Fin 5,g z 0 j*T z j := by
    funext z
    simp [T,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [radialDeriv5_eq_native,MeridianShear5.radialDeriv5_eq_fderiv,he,fderiv_fun_sum]
  · rw [_root_.sum_apply]
    have hprod (j : Fin 5) :
        fderiv ℝ (fun z=>g z 0 j*T z j) x L=
          fderiv ℝ (fun z=>g z 0 j) x L*T x j := by
      have hdg := ((D.vacuum.smooth 0 j).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
      have hdt : DifferentiableAt ℝ (fun z=>T z j) x :=
        (proj5CLM j).differentiableAt.comp x hdT
      change fderiv ℝ ((fun z=>g z 0 j)*(fun z=>T z j)) x L=_
      rw [fderiv_mul hdg hdt,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,hpT,smul_zero,zero_add]
      exact mul_comm _ _
    change (∑ j : Fin 5,fderiv ℝ (fun z=>g z 0 j*T z j) x L)=_
    rw [Finset.sum_congr rfl (fun j _=>hprod j)]
    have hfd (j : Fin 5) : fderiv ℝ (fun z=>g z 0 j) x L=∑ k : Fin 5,L k*pderiv5 k (fun z=>g z 0 j) x := by
      conv_lhs=>rw [vec5_eq_sum_proj_basis L]
      simp only [map_sum,map_smul,smul_eq_mul,pderiv5,Coordinate.partialAlong]
      rfl
    rw [horizonTwistForm_coeff D.vacuum hx.1]
    simp_rw [hfd,Finset.sum_mul,Finset.mul_sum]
    rw [neg_neg,Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>by ring
  · intro j _
    exact (((D.vacuum.smooth 0 j).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)).mul
        ((proj5CLM j).differentiableAt.comp x hdT)

lemma radial_division_first_horizon5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f Q : Vec5→ℝ} (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q S.collarDomain5)
    (h : ∀ x∈S.collarDomain5,f x=calR5 S g x*Q x)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    radialDeriv5 S f x=Q x/collingFactor5 S g x := by
  let G := fun z=>Q z/collingFactor5 S g z
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G S.collarDomain5 :=
    hQ.div (contDiffOn_collingFactor5 D) (fun _ _=>(collingFactor5_pos S g _).ne')
  have hev : f=ᶠ[nhds x] fun z=>S.r_fn (proj4 z)*G z := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx.1] with z hz
    rw [h z hz]
    unfold calR5 calR4 G collingFactor5
    ring
  rw [radialDeriv5_congr_nhds S hev]
  have he := iterate_radialDeriv5_r_mul S hG 0 hx.1
  simpa [G,hx.2] using he

lemma radial_division_second_horizon5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {f Q : Vec5→ℝ} (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q S.collarDomain5)
    (h : ∀ x∈S.collarDomain5,f x=(calR5 S g x)^2*Q x)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    radialDeriv5 S (radialDeriv5 S f) x=2*(Q x/(collingFactor5 S g x)^2) := by
  let G := fun z=>Q z/(collingFactor5 S g z)^2
  let r := fun z : Vec5=>S.r_fn (proj4 z)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G S.collarDomain5 :=
    hQ.div ((contDiffOn_collingFactor5 D).pow 2) (fun _ _=>pow_ne_zero 2 (collingFactor5_pos S g _).ne')
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r S.collarDomain5 :=
    S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h=>h)
  have hev : radialDeriv5 S f=ᶠ[nhds x] radialDeriv5 S (fun z=>r z*(r z*G z)) := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx.1] with z hz
    apply radialDeriv5_congr_nhds S
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hz] with w hw
    rw [h w hw]
    unfold calR5 calR4 r G collingFactor5
    ring
  rw [radialDeriv5_congr_nhds S hev]
  have he := iterate_radialDeriv5_r_mul S (hr.mul hG) 1 hx.1
  change radialDeriv5 S (radialDeriv5 S (fun z=>r z*(r z*G z))) x=
    (2:ℝ)*radialDeriv5 S (fun z=>r z*G z) x+
      r x*radialDeriv5 S (radialDeriv5 S (fun z=>r z*G z)) x at he
  rw [show r x=0 from hx.2,zero_mul,add_zero] at he
  have hfirst := iterate_radialDeriv5_r_mul S hG 0 hx.1
  simp only [Nat.zero_add,Function.iterate_one,Function.iterate_zero,id_eq,Nat.cast_one] at hfirst
  change radialDeriv5 S (fun z=>r z*G z) x=(1:ℝ)*G x+r x*radialDeriv5 S G x at hfirst
  rw [show r x=0 from hx.2,one_mul,zero_mul,add_zero] at hfirst
  rw [he,hfirst]

/-- Actual leading coefficients of the smooth boosted metric agree
with the native horizon lapse and twist, including all axes. -/
theorem boost_horizon_coefficients5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hBs : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5)
    (hA : ∀ x∈S.collarDomain5,g x 0 0=(calR5 S g x)^2*A x)
    (hB : ∀ i x,x∈S.collarDomain5→
      bilinForm5 (g x) (horizonNullGen5 x) (boostTangentVec5 S i x)=calR5 S g x*B i x)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    A x=(collingFactor5 S g x)^2*S.horizonLapseQuad5 g x ∧
      ∀ i,B i x= -collingFactor5 S g x*S.horizonTwistForm5 g x (boostTangentVec5 S i x) := by
  have hΓ := (collingFactor5_pos S g x).ne'
  constructor
  · have he := radial_division_second_horizon5 D hAs hA hx
    -- use the exact native definition of the half second derivative
    unfold CompactT2HorizonShell3.horizonLapseQuad5
    change A x=(collingFactor5 S g x)^2*((1/2:ℝ)*radialDeriv5 S (radialDeriv5 S (fun z=>g z 0 0)) x)
    rw [he]
    field_simp [hΓ]
  · intro i
    have he := radial_division_first_horizon5 D (hBs i) (hB i) hx
    rw [radialDeriv_boost_mixed_horizon5 D i hx] at he
    have h := (eq_div_iff hΓ).mp he
    linarith [show -S.horizonTwistForm5 g x (boostTangentVec5 S i x)*collingFactor5 S g x=
      -collingFactor5 S g x*S.horizonTwistForm5 g x (boostTangentVec5 S i x) by ring]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
