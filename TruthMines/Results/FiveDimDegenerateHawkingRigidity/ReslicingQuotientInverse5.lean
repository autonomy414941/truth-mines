/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingQuotientJet5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCompactInverse5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingGeodesicTube

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} (T : ReslicingGeodesicTube C)

def shellRadiusSet (S : CompactT2HorizonShell3) (ε : ℝ) : Set Vec4 :=
  S.U_shell ∩ {q | |S.r_fn q| < ε}

lemma shellRadiusSet_open (S : CompactT2HorizonShell3) (ε : ℝ) : IsOpen (shellRadiusSet S ε) :=
  S.smooth_r.continuousOn.abs.isOpen_inter_preimage S.isOpen_shell isOpen_Iio

lemma quotientTube_local_inverse (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) :
    (fderiv ℝ T.quotientTube q).IsInvertible := by
  let L := fderiv ℝ T.quotientTube q
  let P : Vec4≃L[ℝ]Vec4 :=
    (L.toLinearMap.linearEquivOfInjective (T.quotientTube_deriv_injective D hq) rfl).toContinuousLinearEquiv
  exact ⟨P,by ext v; rfl⟩

def compactTubeDomain : Set Vec4 := compactNativeShell S∩ S.r_fn ⁻¹' Icc (-T.δ/2) (T.δ/2)

lemma compactTubeDomain_compact : IsCompact T.compactTubeDomain := by
  let K := compactNativeShell S
  have hK := compactNativeShell_compact S
  exact hK.of_isClosed_subset ((S.smooth_r.continuousOn.mono (compactNativeShell_subset S)).preimage_isClosed_of_isClosed
    hK.isClosed isClosed_Icc) inter_subset_left

lemma compactTubeDomain_subset : T.compactTubeDomain⊆T.tubeDomain := by
  intro q hq
  exact ⟨compactNativeShell_subset S hq.1,⟨by linarith [hq.2.1,T.δ_pos],by linarith [hq.2.2,T.δ_pos]⟩⟩

lemma compactTubeDomain_zero : {q∈T.compactTubeDomain | S.r_fn q=0}=S.crossSectionSet3 := by
  ext q
  constructor
  · exact fun h => ⟨(T.compactTubeDomain_subset h.1).1,h.2⟩
  · intro h
    refine ⟨⟨smallerNativeShell_subset_compact S (section_subset_smallerNativeShell S h),?_⟩,h.2⟩
    change S.r_fn q∈Icc (-T.δ/2) (T.δ/2)
    rw [h.2]
    constructor <;> linarith [T.δ_pos]

lemma quotientTube_invertible_set_open (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    IsOpen (T.tubeDomain ∩ {q | (fderiv ℝ T.quotientTube q).IsInvertible}) := by
  change IsOpen (T.tubeDomain ∩ (fderiv ℝ T.quotientTube) ⁻¹' {L : Vec4→L[ℝ]Vec4 | L.IsInvertible})
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ T.quotientTube) T.tubeDomain :=
    (T.quotientTube_smooth D).fderiv_of_isOpen T.tubeDomain_open (by simp)
  exact hs.continuousOn.isOpen_inter_preimage T.tubeDomain_open ContinuousLinearMap.isOpen_setOfPred_isInvertible

/-- Compactness and the actual inverse function theorem produce one uniform
shell on which the geodesic quotient is an invertible smooth chart. -/
theorem quotientTube_uniform_inverse (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ∃ ε : ℝ, 0<ε ∧ ε≤S.r₀/2 ∧ ε≤T.δ/2 ∧
      (let U := shellRadiusSet S ε
       let V := T.quotientTube '' U
       U⊆T.tubeDomain ∧ IsOpen V ∧ InjOn T.quotientTube U ∧
        ∃ inv : Vec4→Vec4, ContDiffOn ℝ (⊤ : ℕ∞) inv V ∧ MapsTo inv V U ∧
          LeftInvOn inv T.quotientTube U ∧ RightInvOn inv T.quotientTube V) := by
  let K := T.compactTubeDomain
  have hK := T.compactTubeDomain_compact
  have hKU := T.compactTubeDomain_subset
  have hr : ContinuousOn S.r_fn K := S.smooth_r.continuousOn.mono (fun _ h => (hKU h).1)
  have hF := T.quotientTube_smooth D
  have hloc (q : Vec4) (hq : q∈K) (hz : S.r_fn q=0) :
      ∃ U : Set Vec4, IsOpen U ∧ q∈U ∧ InjOn T.quotientTube U := by
    have hq' : q∈S.crossSectionSet3 := ⟨(hKU hq).1,hz⟩
    obtain ⟨L,hL⟩ := T.quotientTube_local_inverse D hq'
    have hd := ((hF.contDiffAt (T.tubeDomain_open.mem_nhds (hKU hq))).differentiableAt (by simp)).hasFDerivAt
    rw [←hL] at hd
    obtain ⟨e,he,hqe,_,_,_⟩ := SpacelikeCollar.smoothInverseOn T.tubeDomain_open hF (hKU hq) L hd
    exact ⟨e.source,e.open_source,hqe,he ▸ e.injOn⟩
  have hKinj : InjOn T.quotientTube {q∈K | S.r_fn q=0} := by
    rw [T.compactTubeDomain_zero]
    exact T.quotientTube_section_inj
  obtain ⟨a,ha,hi⟩ := compact_level_injOn hK hr (hF.continuousOn.mono hKU) hKinj hloc
  let G := T.tubeDomain ∩ {q | (fderiv ℝ T.quotientTube q).IsInvertible}
  have hG : IsOpen G := T.quotientTube_invertible_set_open D
  have hKG : {q∈K | S.r_fn q=0}⊆G := fun q hq =>
    ⟨hKU hq.1,T.quotientTube_local_inverse D ⟨(hKU hq.1).1,hq.2⟩⟩
  obtain ⟨b,hb,hbG⟩ := compact_level_subset_open hK hG hr hKG
  let ε := min (min a b) (min (S.r₀/2) (T.δ/2))
  have hε : 0<ε := lt_min (lt_min ha hb) (lt_min (by linarith [S.hr₀]) (by linarith [T.δ_pos]))
  have hεa : ε≤a := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε≤b := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε≤S.r₀/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε≤T.δ/2 := (min_le_right _ _).trans (min_le_right _ _)
  let U := shellRadiusSet S ε
  have hUK : U⊆K := by
    intro q hq
    have hr : |S.r_fn q| < ε := hq.2
    have hh := abs_lt.mp (hr.trans_le hεr)
    refine ⟨smallerNativeShell_subset_compact S ⟨hq.1,?_⟩,?_⟩
    · change S.r_fn q∈Ioo (-S.r₀/2) (S.r₀/2)
      exact ⟨by linarith [hh.1],hh.2⟩
    · change S.r_fn q∈Icc (-T.δ/2) (T.δ/2)
      have hh' := abs_le.mp ((hr.trans_le hεδ).le)
      exact ⟨by linarith [hh'.1],hh'.2⟩
  have hUT : U⊆T.tubeDomain := hUK.trans hKU
  have hUa : U⊆{q∈K | |S.r_fn q| < a} :=
    fun q hq => ⟨hUK hq,(show |S.r_fn q| < ε from hq.2).trans_le hεa⟩
  have hinj : InjOn T.quotientTube U := hi.mono hUa
  have hD' : ∀ q∈U, (fderiv ℝ T.quotientTube q).IsInvertible :=
    fun q hq => (hbG ⟨hUK hq,(show |S.r_fn q| < ε from hq.2).trans_le hεb⟩).2
  obtain ⟨hV,inv,hs,hm,hl,hr⟩ := smooth_global_inverse_onImage (shellRadiusSet_open S ε) (hF.mono hUT) hinj hD'
  exact ⟨ε,hε,hεr,hεδ,hUT,hV,hinj,inv,hs,hm,hl,hr⟩

end ReslicingGeodesicTube
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
