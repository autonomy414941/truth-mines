/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalWeldBank
public import TruthMines.Results.YangMills4DMassGap.TwoSeamRegularization
import Mathlib.Tactic

/-! # The actual signed response of every simultaneous density limit

A bounded nonnegative representative of a density is used for the
replica interpolation. Representatives are a.e. equal to the actual
L1 limits, not replacements with the same scalar partition. The
integrated regularized response is independent of the representative
because the actual partition integrals agree. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable (L:ℕ)(K:Fin 3→ℕ)[NeZero L][NeZero (2*L)]
  [∀ i,NeZero (shortLengths L K i)][∀ i,NeZero (shortLengths (2*L) K i)]

abbrev ActualDensityPair:=DensityPair (configHaar 2 (shortLengths L K))
  (configHaar 2 (shortLengths (2*L) K))

structure BoundedDensityRepresentatives (P:ActualDensityPair L K) where
  short : GaugeConfig 2 (shortLengths L K)→ℝ
  double : GaugeConfig 2 (shortLengths (2*L) K)→ℝ
  short_ae : short=ᵐ[configHaar 2 (shortLengths L K)] P.short
  double_ae : double=ᵐ[configHaar 2 (shortLengths (2*L) K)] P.double
  short_measurable : Measurable short
  double_measurable : Measurable double
  short_nonneg : ∀ q,0≤short q
  double_nonneg : ∀ q,0≤double q
  B : ℝ
  B_nonneg : 0≤B
  short_bound : ∀ q,short q≤B
  double_bound : ∀ q,double q≤B

def IsBoundaryResponse (P:ActualDensityPair L K)(b:ℝ):Prop :=
  ∃ R:BoundedDensityRepresentatives L K P,
    Tendsto (regularizedResponseIntegral L K R.short R.double) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 b)

theorem boundaryResponse_of_representatives (P:ActualDensityPair L K)
    (R:BoundedDensityRepresentatives L K P):
    Tendsto (regularizedResponseIntegral L K R.short R.double) (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (2*P.defect)):=by
  have hs:=integral_congr_ae R.short_ae
  have hd:=integral_congr_ae R.double_ae
  have hs0:0<∫ q,R.short q ∂configHaar 2 (shortLengths L K):=by rw [hs];exact P.short_pos
  have hd0:0<∫ q,R.double q ∂configHaar 2 (shortLengths (2*L) K):=by rw [hd];exact P.double_pos
  simpa only [hs,hd,DensityPair.defect] using
    regularizedResponseIntegral_tendsto L K R.short R.double R.short_measurable R.double_measurable
      R.B_nonneg R.short_nonneg R.double_nonneg R.short_bound R.double_bound hs0 hd0

theorem boundaryResponse_eq (P:ActualDensityPair L K){b:ℝ}
    (h:IsBoundaryResponse L K P b):b=2*P.defect:=by
  obtain ⟨R,hR⟩:=h
  exact tendsto_nhds_unique hR (boundaryResponse_of_representatives L K P R)

theorem strict_weld_actual_response_iff (F:ℕ→ActualDensityPair L K)
    (hF:SimultaneousPrecompact F)
    (hRep:∀ P,SimultaneousLimit F P→Nonempty (BoundedDensityRepresentatives L K P)):
    (∃ N0:ℕ,sSup ((fun n=>(F n).defect) '' Ici N0)<(3/50:ℝ)) ↔
      (∃ η>0,∀ P,SimultaneousLimit F P→∃ b,IsBoundaryResponse L K P b ∧ b≤(3/25:ℝ)-η):=by
  rw [simultaneous_strict_tail_sup_iff F hF]
  constructor
  · rintro ⟨η,hη,h⟩
    refine ⟨η,hη,fun P hP=>?_⟩
    obtain ⟨R⟩:=hRep P hP
    refine ⟨2*P.defect,⟨R,boundaryResponse_of_representatives L K P R⟩,?_⟩
    linarith [h P hP]
  · rintro ⟨η,hη,h⟩
    refine ⟨η,hη,fun P hP=>?_⟩
    obtain ⟨b,hb,hb'⟩:=h P hP
    linarith [boundaryResponse_eq L K P hb]


/-- The limiting signed responses attain a maximum, not only a supremum. -/
theorem simultaneous_response_isGreatest (F:ℕ→ActualDensityPair L K)
    (hF:SimultaneousPrecompact F)
    (hRep:∀ P,SimultaneousLimit F P→Nonempty (BoundedDensityRepresentatives L K P)):
    IsGreatest {b:ℝ | ∃ P,SimultaneousLimit F P ∧ IsBoundaryResponse L K P b}
      (2*limsup (fun n=>(F n).defect) atTop) := by
  obtain ⟨P,hP,hL,hmax,_⟩:=simultaneous_limsup_attained F hF
  rw [hL]
  obtain ⟨R⟩:=hRep P hP
  refine ⟨⟨P,hP,⟨R,boundaryResponse_of_representatives L K P R⟩⟩,?_⟩
  rintro b ⟨Q,hQ,hb⟩
  rw [boundaryResponse_eq L K Q hb]
  linarith [hmax Q hQ]

/-- The exact 0.060/0.120 criterion with an attained maximum of the
actual responses of all simultaneous limit pairs. The starting index
of the terminal bound is existential, as in the original theorem. -/
theorem strict_weld_actual_maximum_iff (F:ℕ→ActualDensityPair L K)
    (hF:SimultaneousPrecompact F)
    (hRep:∀ P,SimultaneousLimit F P→Nonempty (BoundedDensityRepresentatives L K P)):
    (∃ N0:ℕ,sSup ((fun n=>(F n).defect) '' Ici N0)<(3/50:ℝ)) ↔
      (∃ b:ℝ,IsGreatest {a:ℝ | ∃ P,SimultaneousLimit F P ∧ IsBoundaryResponse L K P a} b ∧ b<(3/25:ℝ)) := by
  rw [strict_weld_actual_response_iff L K F hF hRep]
  have hGreat:=simultaneous_response_isGreatest L K F hF hRep
  constructor
  · rintro ⟨η,hη,h⟩
    let b:=2*limsup (fun n=>(F n).defect) atTop
    obtain ⟨P,hP,hPresponse⟩:=hGreat.1
    obtain ⟨a,ha,haBound⟩:=h P hP
    refine ⟨b,hGreat,?_⟩
    have he : a=b:=(boundaryResponse_eq L K P ha).trans (boundaryResponse_eq L K P hPresponse).symm
    linarith only [haBound,he,hη]
  · rintro ⟨b,hb,hlt⟩
    refine ⟨3/25-b,sub_pos.mpr hlt,fun P hP=>?_⟩
    obtain ⟨R⟩:=hRep P hP
    have hResp:IsBoundaryResponse L K P (2*P.defect):=
      ⟨R,boundaryResponse_of_representatives L K P R⟩
    refine ⟨2*P.defect,hResp,?_⟩
    have h:=hb.2 ⟨P,hP,hResp⟩
    linarith only [h]

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
