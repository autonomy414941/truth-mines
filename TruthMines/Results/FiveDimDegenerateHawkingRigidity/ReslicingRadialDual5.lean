/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingInitialGauge5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCovectorTransport5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def radialDual5 (g : Sym2Field5) (L : VecField5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5→ℝ)).symm (fun i => ∑ j : Fin 5,g x i j*L x j)

def covectorTransport5 (L : VecField5) (x p : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5→ℝ)).symm (fun i => -(∑ a : Fin 5,pderiv5 i (fun z => L z a) x*p a))

lemma radialDual5_pair {g : Sym2Field5} {L : VecField5} {x : Vec5}
    (hs : (g x).IsSymm) (v : Vec5) :
    bilinForm5 (g x) (L x) v=∑ i : Fin 5,radialDual5 g L x i*v i := by
  rw [bilinForm5_symm hs]
  unfold bilinForm5 radialDual5
  simp only [WithLp.equiv_symm_apply,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

lemma radialDual_ode (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    HasDerivAt (fun t => radialDual5 B.adaptedMetric S.radialDir5 (radialPath S q t))
      (covectorTransport5 S.radialDir5 (radialPath S q r)
        (radialDual5 B.adaptedMetric S.radialDir5 (radialPath S q r))) r := by
  let x := radialPath S q r
  let L := S.radialDir5
  let u := radialVelocity S q
  let g' := B.adaptedMetric
  let hg := B.adaptedVacuum D
  have hx : x∈B.source := B.radialPath_source hq hr
  have hu : L x=u := B.radialPath_direction hq hr
  have hgeo : connectionVector5 g' x (L x) (L x)=0 := by rw [hu]; exact B.radialPath_geodesic D hq hr
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) L B.source := (radialDir5_smooth S).mono (fun _ h => h.1)
  have hC := null_covector_transport_coefficients hg hL (fun x hx => B.adaptedNullRadial D hx) hx hgeo
  apply hasDerivAt_vec5_of_coords
  intro i
  have hd (j : Fin 5) : HasDerivAt (fun t => g' (radialPath S q t) i j)
      (∑ k : Fin 5,u k*pderiv5 k (fun z => g' z i j) x) r :=
    hasDerivAt_comp_vec5 (((hg.smooth i j).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp))
      (radialPath_deriv q r)
  have hsum := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun j _ => (hd j).mul_const (u j)
  have he : (fun t => radialDual5 g' L (radialPath S q t) i)=ᶠ[𝓝 r]
      fun t => ∑ j : Fin 5,g' (radialPath S q t) i j*u j := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    unfold radialDual5
    simp only [WithLp.equiv_symm_apply]
    have h := B.radialPath_direction hq ht
    change L (radialPath S q t)=u at h
    rw [h]
  have hv := hsum.congr_of_eventuallyEq he
  rw [←hu,hC i] at hv
  exact hv

lemma radialPath_smooth (q : Vec4) : ContDiff ℝ (⊤ : ℕ∞) (radialPath S q) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => radialRay S r q) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact contDiff_embed4_5.comp (contDiff_const.prodMk h)

lemma radialCovectorTransport_smooth {q : Vec4} (hq : q∈S.crossSectionSet3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => covectorTransport5 S.radialDir5 (radialPath S q p.1) p.2)
      (Ioo (-B.ε) B.ε×ˢ (univ : Set Vec5)) := by
  let U := Ioo (-B.ε) B.ε×ˢ (univ : Set Vec5)
  have hD (i a : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pderiv5 i (fun z => S.radialDir5 z a) x)
      S.collarDomain5 :=
    (((proj5CLM a).contDiff.comp_contDiffOn (radialDir5_smooth S)).fderiv_of_isOpen
      S.isOpen_collarDomain5 (by simp)).clm_apply contDiffOn_const
  have hpath : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => radialPath S q p.1) :=
    (radialPath_smooth q).comp contDiff_fst
  have hm : MapsTo (fun p : ℝ×Vec5 => radialPath S q p.1) U S.collarDomain5 :=
    fun _ hp => (B.radialPath_source hq hp.1).1
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hπ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ×Vec5 => fun i : Fin 5 => -(∑ a : Fin 5,pderiv5 i (fun z => S.radialDir5 z a)
        (radialPath S q p.1)*p.2 a)) U := by
    apply contDiffOn_pi.mpr
    intro i
    apply ContDiffOn.neg
    exact ContDiffOn.sum fun a _ => ((hD i a).comp hpath.contDiffOn hm).mul
      ((proj5CLM a).contDiff.comp_contDiffOn contDiffOn_snd)
  exact e.symm.contDiff.comp_contDiffOn hπ

lemma covectorTransport_time (x : Vec5) :
    covectorTransport5 S.radialDir5 x (basisVec5 0)=0 := by
  ext i
  unfold covectorTransport5
  simp only [WithLp.equiv_symm_apply,Fin.sum_univ_five,basisVec5,EuclideanSpace.single]
  simp [CompactT2HorizonShell3.radialDir5,pderiv5,Coordinate.partialAlong]

lemma radialDual_initial (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    radialDual5 B.adaptedMetric S.radialDir5 (radialPath S q 0)=basisVec5 0 := by
  have h0 : (0:ℝ)∈Ioo (-B.ε) B.ε := ⟨by linarith [B.ε_pos],B.ε_pos⟩
  have hx := B.radialPath_source hq h0
  ext i
  have hs := radialDual5_pair ((B.adaptedVacuum D).lorentzian _ hx).isSymm (L:=S.radialDir5) (basisVec5 i)
  rw [B.radialPath_direction hq h0,radialPath_zero] at hs
  rw [B.initialGauge D hq] at hs
  simp [basisVec5,EuclideanSpace.single] at hs ⊢
  simpa only [radialPath_zero,eq_comm] using hs.symm

theorem radialDual_constant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    radialDual5 B.adaptedMetric S.radialDir5 (radialPath S q r)=basisVec5 0 := by
  let J := Ioo (-B.ε) B.ε
  let F := fun p : ℝ×Vec5 => covectorTransport5 S.radialDir5 (radialPath S q p.1) p.2
  let f := fun t => radialDual5 B.adaptedMetric S.radialDir5 (radialPath S q t)
  let h := fun _ : ℝ => basisVec5 0
  have h0 : (0:ℝ)∈J := ⟨by linarith [B.ε_pos],B.ε_pos⟩
  have hF : ContDiffOn ℝ 1 F (J×ˢ univ) := (B.radialCovectorTransport_smooth hq).of_le (by simp)
  have he := eqOn_of_hasDerivAt_Ioo (v:=F) (U:=J×ˢ univ) (f:=f) (g:=h)
    (isOpen_Ioo.prod isOpen_univ) hF h0
    (fun t ht => ⟨B.radialDual_ode D hq ht,ht,mem_univ _⟩)
    (fun t ht => ⟨by change HasDerivAt h (covectorTransport5 S.radialDir5 (radialPath S q t) (basisVec5 0)) t
                     rw [covectorTransport_time]; exact hasDerivAt_const _ _,ht,mem_univ _⟩)
    (B.radialDual_initial D hq)
  exact he hr

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
