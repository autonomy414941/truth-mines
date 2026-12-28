/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFrontPoint5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingGeodesicPhase5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def initialNullPhase (C : AffineClockChart S g Ω₁ Ω₂) (q : Vec4) : Vec5×Vec5 :=
  (C.frontPoint q,nullTransverse5 S g C.w Ω₁ Ω₂ (C.frontPoint q))

lemma initialNullPhase_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (C : AffineClockChart S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (initialNullPhase C) (smallerNativeShell S) :=
  C.frontPoint_smooth.prodMk ((nullTransverse5_smooth D C.w_smooth C.w_radial C.w_drift).comp
    C.frontPoint_smooth (by
      intro q hq
      change proj4 (C.frontPoint q)∈smallerNativeShell S
      rw [C.frontPoint_proj]
      exact hq))

/-- Compactness of the affine front gives a uniform entire transverse
geodesic tube, not just local geodesics with a point-dependent radius. -/
structure ReslicingGeodesicTube (C : AffineClockChart S g Ω₁ Ω₂) where
  φ : ℝ→(Vec5×Vec5)→(Vec5×Vec5)
  δ : ℝ
  δ_pos : 0<δ
  W : Set (Vec5×Vec5)
  W_open : IsOpen W
  front_in : MapsTo (initialNullPhase C) S.crossSectionSet3 W
  zero : ∀ p∈W, φ 0 p=p
  ode : ∀ t∈Ioo (-δ) δ, ∀ p∈W, (φ t p).1∈S.collarDomain5 ∧
    HasDerivAt (fun s => φ s p) (geodesicPhase5 g (φ t p)) t
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×(Vec5×Vec5) => φ p.1 p.2) (Ioo (-δ) δ×ˢ W)

theorem exists_reslicingGeodesicTube (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (C : AffineClockChart S g Ω₁ Ω₂) : Nonempty (ReslicingGeodesicTube C) := by
  let K := initialNullPhase C '' S.crossSectionSet3
  have hK : IsCompact K := (compact_crossSection S).image_of_continuousOn
    ((initialNullPhase_smooth D C).continuousOn.mono (section_subset_smallerNativeShell S))
  have hsne : S.crossSectionSet3.Nonempty := ⟨S.chart 0 0 0,S.chart_mem_section 0 (by norm_num) 0 0⟩
  have hKn : K.Nonempty := hsne.image (initialNullPhase C)
  have hKU : K⊆S.collarDomain5×ˢ (univ : Set Vec5) := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨(C.frontPoint_horizon hq).1,mem_univ _⟩
  obtain ⟨φ,δ,W,hδ,hW,hKW,_,h0,hd,hs⟩ :=
    compact_autonomous_smooth_flow (S.isOpen_collarDomain5.prod isOpen_univ)
      (geodesicPhase5_smooth D.vacuum) hK hKn hKU
  exact ⟨⟨φ,δ,hδ,W,hW,fun q hq => hKW ⟨q,hq,rfl⟩,h0,
    fun t ht p hp => ⟨(hd t ht p hp).1.1,(hd t ht p hp).2⟩,hs⟩⟩

namespace ReslicingGeodesicTube

variable {C : AffineClockChart S g Ω₁ Ω₂} (T : ReslicingGeodesicTube C)

def frontDomain : Set Vec4 := smallerNativeShell S ∩ initialNullPhase C ⁻¹' T.W

lemma frontDomain_open (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    IsOpen T.frontDomain :=
  (initialNullPhase_smooth D C).continuousOn.isOpen_inter_preimage (smallerNativeShell_open S) T.W_open

lemma section_subset_frontDomain : S.crossSectionSet3⊆T.frontDomain :=
  fun _ hq => ⟨section_subset_smallerNativeShell S hq,T.front_in hq⟩

def base (p : ℝ×Vec4) : Vec5 := (T.φ p.1 (initialNullPhase C p.2)).1

lemma base_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) T.base (Ioo (-T.δ) T.δ×ˢ T.frontDomain) := by
  apply contDiff_fst.comp_contDiffOn
  exact T.smooth.comp (contDiffOn_fst.prodMk ((initialNullPhase_smooth D C).comp contDiffOn_snd
    (fun _ hp => hp.2.1))) (fun _ hp => ⟨hp.1,hp.2.2⟩)

lemma base_zero {q : Vec4} (hq : q∈T.frontDomain) : T.base (0,q)=C.frontPoint q := by
  unfold base
  rw [T.zero _ hq.2]
  rfl

lemma base_mem {q : Vec4} (hq : q∈T.frontDomain) {t : ℝ} (ht : t∈Ioo (-T.δ) T.δ) :
    T.base (t,q)∈S.collarDomain5 := (T.ode _ ht _ hq.2).1

lemma base_velocity {q : Vec4} (hq : q∈T.frontDomain) {t : ℝ} (ht : t∈Ioo (-T.δ) T.δ) :
    HasDerivAt (fun s => T.base (s,q)) (T.φ t (initialNullPhase C q)).2 t := by
  simpa [base,geodesicPhase5,Function.comp_def] using
    (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt t (T.ode t ht _ hq.2).2

lemma base_acceleration {q : Vec4} (hq : q∈T.frontDomain) {t : ℝ} (ht : t∈Ioo (-T.δ) T.δ) :
    HasDerivAt (fun s => (T.φ s (initialNullPhase C q)).2)
      (-connectionVector5 g (T.base (t,q)) (T.φ t (initialNullPhase C q)).2
        (T.φ t (initialNullPhase C q)).2) t := by
  simpa [base,geodesicPhase5,Function.comp_def] using
    (ContinuousLinearMap.snd ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt t (T.ode t ht _ hq.2).2

lemma base_initialJet (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈T.frontDomain) (a : ℝ×Vec4) :
    fderiv ℝ T.base (0,q) a=fderiv ℝ C.frontPoint q a.2+
      a.1 • nullTransverse5 S g C.w Ω₁ Ω₂ (C.frontPoint q) := by
  let L := fderiv ℝ T.base (0,q)
  have h0 : (0:ℝ)∈Ioo (-T.δ) T.δ := ⟨by linarith [T.δ_pos],T.δ_pos⟩
  have hO : IsOpen (Ioo (-T.δ) T.δ×ˢ T.frontDomain) := isOpen_Ioo.prod (T.frontDomain_open D)
  have hd : HasFDerivAt T.base L (0,q) :=
    ((T.base_smooth D).contDiffAt (hO.mem_nhds ⟨h0,hq⟩)).differentiableAt (by simp) |>.hasFDerivAt
  have htime : HasDerivAt (fun t : ℝ => (t,q)) ((1:ℝ),0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) q)
  have ht := T.base_velocity hq h0
  rw [T.zero _ hq.2] at ht
  have htime' := hd.comp_hasDerivAt (0:ℝ) htime
  change HasDerivAt (fun t : ℝ => T.base (t,q)) (L (1,0)) 0 at htime'
  have hv : L (1,0)=nullTransverse5 S g C.w Ω₁ Ω₂ (C.frontPoint q) := htime'.unique ht
  have hh := hd.comp q ((ContinuousLinearMap.inr ℝ ℝ Vec4).hasFDerivAt (x:=q))
  have he : C.frontPoint=ᶠ[𝓝 q] T.base ∘ (ContinuousLinearMap.inr ℝ ℝ Vec4) := by
    filter_upwards [(T.frontDomain_open D).mem_nhds hq] with x hx
    exact (T.base_zero hx).symm
  have hD := (hh.congr_of_eventuallyEq he).unique
    (((C.frontPoint_smooth.contDiffAt ((smallerNativeShell_open S).mem_nhds hq.1)).differentiableAt
      (by simp)).hasFDerivAt)
  have hx (v : Vec4) : L (0,v)=fderiv ℝ C.frontPoint q v := DFunLike.congr_fun hD v
  change L a=_
  have ha : a=a.1 • ((1:ℝ),(0:Vec4))+(0,a.2) := by ext <;> simp
  conv_lhs => rw [ha,map_add,map_smul,hv,hx]
  exact add_comm _ _

end ReslicingGeodesicTube
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
