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

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
