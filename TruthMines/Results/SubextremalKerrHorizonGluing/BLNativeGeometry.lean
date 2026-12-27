module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CutJetRepresentatives
public import TruthMines.Results.SubextremalKerrHorizonGluing.PartialBridgeController

/-!
# True Boyer–Lindquist incoming collar

The native cubic collar is evaluated with the two freely selectable
normal lapse derivatives equal to zero at the incoming cut. Its
induced optical fields and the prescribed transverse data are the
actual Kerr data. The initial angular determinant has a uniform
positive lower bound over both stereographic disks.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

def nativeZeroJet {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) : DoubleNullJetData4 :=
  doubleNullCubicCollarJet4 (r:=3) hS (w1_init:=fun _=>0) contDiffOn_const (fun _=>0)

lemma nativeZeroJet_cd {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) (r : ℕ) :
    JetDataContDiffOn4 r l u (nativeZeroJet hS) := by
  have h := (contDiffOn_doubleNullCubicCollar4 (r:=r) hS (w1_init:=fun _=>0) (w2_init:=fun _=>0)
    contDiffOn_const contDiffOn_const).2.1
  exact h.of_le (by omega)

lemma nativeZeroJet_proj {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) :
    JetDataProjInvOn4 (cylH4 l u) (nativeZeroJet hS) :=
  (contDiffOn_doubleNullCubicCollar4 (r:=3) hS (w1_init:=fun _=>0)
    (w2_init:=fun _=>0) contDiffOn_const contDiffOn_const).2.2

lemma nativeZeroJet_lapse_pos {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) (z : Vec4) :
    0<(nativeZeroJet hS).Ω₀ z := collarOmega0_pos a κ _

lemma nativeZeroJet_xx_pos {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) {z : Vec4} (hz : z∈cylH4 l u) :
    0<(nativeZeroJet hS).g22 z :=
  hS.g22_pos _ (projH4_mem_cylH4.mpr hz)

lemma nativeZeroJet_det_pos {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) {z : Vec4} (hz : z∈cylH4 l u) :
    0<(nativeZeroJet hS).g22 z*(nativeZeroJet hS).g33 z-((nativeZeroJet hS).g23 z)^2 :=
  hS.det0_pos _ (projH4_mem_cylH4.mpr hz)

lemma nativeZeroJet_ray {l u a κ : ℝ} {U : Set Vec4} {g : Sym2Field4} {Φ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 l u a κ U g Φ) {z : Vec4} (hz : z∈cylH4 l u) (h0 : z 0=0) :
    ricci4 (jetDoubleNullMetric4 (nativeZeroJet hS).toStage0) z 1 1=0 := by
  rw [ricci4_toStage0_one_one_eq (nativeZeroJet_cd hS 2) (fun z _=>nativeZeroJet_lapse_pos hS z)
    (fun _ hz=>nativeZeroJet_xx_pos hS hz) (fun _ hz=>nativeZeroJet_det_pos hS hz) hz h0]
  exact doubleNullCubicCollarJet4_ricci_zero_on_H hS (w1_init:=fun _=>0) (w2_init:=fun _=>0)
    contDiffOn_const contDiffOn_const hz h0 1 1

theorem blCut_det_lower {M₁ a₁ r₁ : ℝ} (hM : 0≤M₁) (ha : |a₁|≤M₁)
    (hr : kerrOuterHorizonRadius M₁ a₁<r₁) (v₁ vK₁ : ℝ) (c : Bool) {z : Vec4}
    (hz : (z 2)^2+(z 3)^2<4) (ht : z 1=v₁) :
    (4/25:ℝ)^2*r₁^4≤collarDelta0 (kerrIngoingPolarMetric4 c M₁ a₁)
      (blSlicePhi0 c M₁ a₁ v₁ vK₁ r₁) z := by
  have hrp := pos_of_gt_kerrOuterHorizonRadius hM hr
  obtain ⟨δ,hδ,hs⟩ := exists_blGeodDelta hM ha hr vK₁
  let g:=kerrIngoingPolarMetric4 c M₁ a₁
  let Φ:=blSlicePhi0 c M₁ a₁ v₁ vK₁ r₁
  let w:=projH4 z
  have hw : w∈cylH4 (v₁-δ/4) (v₁+δ/4) :=
    ⟨by simpa [w,ht] using hδ,by simpa [w] using hz⟩
  have hwt : w 1=v₁ := by simp [w,ht]
  have hv := blSlicePhi0_at_v1 c hM hrp a₁ v₁ vK₁
  obtain ⟨_,h₂,h₃⟩ := hv.2 (by linarith : 0<δ/4) (by linarith : 2*(δ/4)≤δ) (hs c) w hw hwt
  have hΦ := hv.1 w hwt
  have h₂' : sliceTangentVec4 Φ 2 (projH4 z)=basisVec4 2 := h₂
  have h₃' : sliceTangentVec4 Φ 3 (projH4 z)=basisVec4 3 := h₃
  have hΦ' : Φ (projH4 z)=mkVec4 vK₁ r₁ (z 2) (z 3) := by simpa [w,Φ] using hΦ
  have he : collarDelta0 g Φ z=(4/(1+((z 2)^2+(z 3)^2))^2)^2 *
      kerrBL_A M₁ a₁ r₁ (stereoY c (z 2) (z 3)) := by
    unfold collarDelta0 collarG22 collarG23 collarG33 slicePair4 bilinForm4
    simp only [h₂',h₃',hΦ',Fin.sum_univ_four,basisVec4_apply,Fin.isValue,Fin.reduceEq,↓reduceIte,
      mul_zero,mul_one,add_zero,zero_add]
    rw [projH4_idem,hΦ']
    simpa [w,g] using kerrIngoingPolarMetric4_angular_det c hM hrp a₁ vK₁ (z 2) (z 3)
  rw [he]
  have hA := kerrBL_A_ge_pow4 c hM hrp.le a₁ (z 2) (z 3)
  have hD : (4/25:ℝ)≤4/(1+((z 2)^2+(z 3)^2))^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg (z 2),sq_nonneg (z 3)])
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hD 2) hA (by positivity) (sq_nonneg _)

lemma nativeBLZeroJet_det_lower {M₁ a₁ r₁ δ v₁ vK₁ : ℝ}
    (hM : 0≤M₁) (ha : |a₁|≤M₁) (hr : kerrOuterHorizonRadius M₁ a₁<r₁)
    {c : Bool}
    (hS : OutgoingNullSliceData4 (v₁-δ) (v₁+δ) v₁ 0 kerrPositiveRadiusDomain4
      (kerrIngoingPolarMetric4 c M₁ a₁) (blSlicePhi0 c M₁ a₁ v₁ vK₁ r₁))
    {z : Vec4} (hz : (z 2)^2+(z 3)^2<4) (ht : z 1=v₁) :
    (4/25:ℝ)^2*r₁^4≤(nativeZeroJet hS).g22 z*(nativeZeroJet hS).g33 z-((nativeZeroJet hS).g23 z)^2 :=
  blCut_det_lower hM ha hr v₁ vK₁ c hz ht

end TruthMines.SubextremalKerrHorizonGluing

