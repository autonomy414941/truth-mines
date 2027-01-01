/- SPDX-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKSourceBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFlatBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativePreparedFieldEnergy4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) : ℝ :=
  ‖nativePreparedWFrame4 P X‖^2+nativePreparedYEnergy4 P X

lemma nativePreparedFieldEnergy_nonneg4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (X : Vec4) :
    0≤nativePreparedFieldEnergy4 P X:=add_nonneg (sq_nonneg _) (nativePreparedYEnergy_nonneg4 P X)

lemma nativePreparedReferenceJet_smooth4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativePreparedReferenceJet4 P i) (nativeSignedShell4 S) :=
  nativeBundleDirectional_smooth4 (nativeSignedShell_open4 S) (nativeReferenceBase_smooth4 D i)
    (nativeReferenceSpin_smooth4 D i) (nativePreparedWFrame_smooth4 D P)

lemma nativePreparedYEnergy_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) :
    ContinuousOn (nativePreparedYEnergy4 P) (nativeSignedShell4 S) := by
  unfold nativePreparedYEnergy4
  have hc {n : ℕ} (q : IKTransportEquation5 n) :
      ContinuousOn (fun X=>‖nativePreparedYFrame4 P q X‖^2) (nativeSignedShell4 S):=
    (nativePreparedYFrame_smooth4 D P q).continuousOn.norm.pow 2
  exact (((((hc .B).add (hc .Bd)).add (hc .P)).add (hc .dB)).add (hc .dBd)).add (hc .dP)

lemma nativePreparedEnergy_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) :
    ContinuousOn (nativePreparedEnergy4 P) (nativeSignedShell4 S) := by
  unfold nativePreparedEnergy4 nativePreparedJetEnergy4
  exact (((nativePreparedWFrame_smooth4 D P).continuousOn.norm.pow 2).add
    (continuousOn_finsetSum _ fun i _=>(nativePreparedReferenceJet_smooth4 D P i).continuousOn.norm.pow 2)).add
    (nativePreparedYEnergy_continuousOn4 D P)

lemma nativePreparedFieldEnergy_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) :
    ContinuousOn (nativePreparedFieldEnergy4 P) (nativeSignedShell4 S) :=
  ((nativePreparedWFrame_smooth4 D P).continuousOn.norm.pow 2).add (nativePreparedYEnergy_continuousOn4 D P)

/-- Every actual unweighted prepared field and reference-derivative
energy is flat, uniformly throughout both near-horizon ends. -/
theorem nativePreparedEnergy_flat_decay4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (m : ℕ) :
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<min 1 (S.r₀/2)→
      nativePreparedEnergy4 P X≤C*|S.r_fn X|^m := by
  obtain ⟨C,hC,hW⟩:=nativeFlat_frame_jet_decay4 D (fun k i=>nativePreparedW_flat5 P k i) m
  have hY {n : ℕ} (q : IKTransportEquation5 n) :
      ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<min 1 (S.r₀/2)→
        ‖nativePreparedYFrame4 P q X‖≤C*|S.r_fn X|^m := by
    obtain ⟨K,hK,hb⟩:=nativeFlat_frame_jet_decay4 D (fun k i=>nativePreparedYCoordinate_flat5 P q k i) m
    exact ⟨K,hK,fun X hx hr=>(hb X hx hr).1⟩
  obtain ⟨C₁,hC₁,h1⟩:=hY .B
  obtain ⟨C₂,hC₂,h2⟩:=hY .Bd
  obtain ⟨C₃,hC₃,h3⟩:=hY .P
  obtain ⟨C₄,hC₄,h4⟩:=hY .dB
  obtain ⟨C₅,hC₅,h5⟩:=hY .dBd
  obtain ⟨C₆,hC₆,h6⟩:=hY .dP
  let K:=6*C^2+C₁^2+C₂^2+C₃^2+C₄^2+C₅^2+C₆^2
  refine ⟨K,by unfold K; positivity,?_⟩
  intro X hx hr
  let r:=|S.r_fn X|
  have hr0:0≤r:=abs_nonneg _
  have hr1:r≤1:=(hr.trans_le (min_le_left _ _)).le
  have hrm: r^m≤1:=pow_le_one₀ hr0 hr1
  have hsq {a N : ℝ} (ha:0≤a) (hN:0≤N) (h:a≤N*r^m) : a^2≤N^2*r^m := by
    have hh:=pow_le_pow_left₀ ha h 2
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr hrm) (pow_nonneg hr0 m)]) (sq_nonneg N))
  have hw:=hW X hx hr
  have hw₀:=hsq (norm_nonneg _) hC hw.1
  change ‖nativePreparedWFrame4 P X‖^2≤C^2*r^m at hw₀
  have hz (i : Fin 5) : ‖nativePreparedReferenceJet4 P i X‖^2≤C^2*r^m:=
    hsq (norm_nonneg _) hC (hw.2 i)
  have hzs : (∑ i : Fin 5,‖nativePreparedReferenceJet4 P i X‖^2)≤5*C^2*r^m:=by
    calc
      _≤∑ _ : Fin 5,C^2*r^m:=Finset.sum_le_sum fun i _=>hz i
      _=_:=by simp; ring
  have hb₁:=hsq (norm_nonneg _) hC₁ (h1 X hx hr)
  have hb₂:=hsq (norm_nonneg _) hC₂ (h2 X hx hr)
  have hb₃:=hsq (norm_nonneg _) hC₃ (h3 X hx hr)
  have hb₄:=hsq (norm_nonneg _) hC₄ (h4 X hx hr)
  have hb₅:=hsq (norm_nonneg _) hC₅ (h5 X hx hr)
  have hb₆:=hsq (norm_nonneg _) hC₆ (h6 X hx hr)
  change nativePreparedEnergy4 P X≤K*r^m
  unfold nativePreparedEnergy4 nativePreparedJetEnergy4 nativePreparedYEnergy4 K
  nlinarith only [hw₀,hzs,hb₁,hb₂,hb₃,hb₄,hb₅,hb₆]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

