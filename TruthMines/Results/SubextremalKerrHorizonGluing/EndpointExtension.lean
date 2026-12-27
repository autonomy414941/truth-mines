module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralShiftMatch

/-! Smooth extensions of the two genuine endpoint collars. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch} {s : ℕ}
    {Ω φ L M N f : Field X} {a ε : ℝ}

def extendCollarField (a ε : ℝ) (f : Field X) : Field X :=
  fun x z=>f x (generatorChange (collarClamp a ε) z)

lemma extendCollarField_eq (hε : 0<ε) (x : X) {z : Vec4} (hz : |z 1-a|≤ε) :
    extendCollarField a ε f x z=f x z := by
  have he : generatorChange (collarClamp a ε) z=z := by
    ext i; fin_cases i <;> simp [collarClamp_eq hε hz]
  exact congrArg (f x) he

lemma extendCollarField_fixed (hf : Fixed f) : Fixed (extendCollarField a ε f) :=
  Rep.extendedFixed hf

lemma extendCollarField_rep (h : Rep P s f) (hc : P.chart=Q.chart) (hε : 0<ε)
    (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    Rep Q s (extendCollarField a ε f) := h.extendCollar hc hε hL hH

lemma extendCollarField_lower (h : Lower P f) (hε : 0<ε) (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    Lower Q (extendCollarField a ε f) := h.timeCompose (collarClamp_maps hε hL hH)

lemma extendCollarField_det (h : ExpandingGeometry P s Ω φ L M N) (hε : 0<ε)
    (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    ∀ᶠ x in 𝓝 0,∀ z∈Q.face,area (extendCollarField a ε L) (extendCollarField a ε M)
      (extendCollarField a ε N) x z=(roundWeight4 z)^2 := by
  filter_upwards [h.detEq] with x hx z hz
  simpa [area,extendCollarField,roundWeight4] using hx (generatorChange (collarClamp a ε) z)
    (generatorChange_face (collarClamp_maps hε hL hH) hz)

lemma extendCollarField_det_lower (h : ExpandingGeometry P s Ω φ L M N) (hε : 0<ε)
    (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    Lower Q (area (extendCollarField a ε L) (extendCollarField a ε M) (extendCollarField a ε N)) :=
  h.detPos.timeCompose (collarClamp_maps hε hL hH)

lemma extendCollarField_continuous (h : Rep P s f) (hf : Fixed f) (hε : 0<ε)
    (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun t=>extendCollarField a ε f x (mkVec4 0 t p.1 p.2)) := by
  filter_upwards [h.extendedContinuous hf hε hL hH] with x hx p hp
  have he (t : ℝ) : generatorChange (collarClamp a ε) (mkVec4 0 t p.1 p.2)=
      mkVec4 0 (collarClamp a ε t) p.1 p.2 := by ext i; fin_cases i <;> simp
  simpa [extendCollarField,he] using hx p hp

lemma Lower.cut (h : Lower P f) (ha : a∈Ioo P.lo P.hi) : CutLower P.chart (onCut (fun _=>a) f) := by
  obtain ⟨d,hd,h'⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [near_iff.mp h'] with x hx p hp
  exact hx _ ⟨⟨by simpa using ha,by simpa [normSq2] using hp⟩,by simp⟩

def anchorLapse (a : ℝ) (Ω φ : Field X) : Data X :=
  fun x p=>onCut (fun _=>a) Ω x p/Real.sqrt (onCut (fun _=>a) (partialField 1 φ) x p)

lemma anchorLapse_rep (h : ExpandingGeometry P s Ω φ L M N) (ha : a∈Ioo P.lo P.hi) :
    CutRep P.chart s (anchorLapse a Ω φ) ∧ CutLower P.chart (anchorLapse a Ω φ) := by
  obtain ⟨d,hd,hv⟩ := h.speedPos
  have hp : Lower P (fun x z=>Real.sqrt (partialField 1 φ x z)) :=
    ⟨Real.sqrt d,Real.sqrt_pos.mpr hd,hv.mono fun q hq=>Real.sqrt_le_sqrt hq⟩
  have hs := h.speed.sqrt h.speedPos
  exact ⟨(h.lapse.div hs hp).cut contDiff_const ha,(lower_div_of_rep (ha.1.trans ha.2) h.lapsePos hs hp).cut ha⟩

lemma anchorLapse_at (a : ℝ) (C : Data X) (φ L M N : Field X) (x : X) (p : Pt2) :
    onCut (fun _=>a) (algebraicLapse (fun _=>a) C φ L M N) x p=
      C x p*Real.sqrt (onCut (fun _=>a) (partialField 1 φ) x p) := by
  unfold onCut algebraicLapse partialField
  rw [raychaudhuriAlgebraicOmega0_at_v0 (by simp) (by simp)]
  rfl

lemma radius_ray_deriv (h : ExpandingGeometry P s Ω φ L M N)
    (hε : 0<ε) (hL : P.lo<a-2*ε) (hH : a+2*ε<P.hi) :
    ∀ᶠ x in 𝓝 0,∀ p (t : ℝ),t∈Icc (a-ε) (a+ε) → normSq2 p<4  → 
      HasDerivAt (fun t=>φ x (mkVec4 0 t p.1 p.2))
        (extendCollarField a ε (ExpandingGeometry.speedField φ) x (mkVec4 0 t p.1 p.2)) t := by
  filter_upwards [h.radius.smoothFixed (k:=1) (by omega) h.radiusFixed] with x hcd p t ht hp
  let z:=mkVec4 0 t p.1 p.2
  have hz : z∈cylH4 P.lo P.hi :=
    ⟨by change t∈Ioo P.lo P.hi; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩,
      by simpa [z,normSq2] using hp⟩
  have hd := (hcd.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt one_ne_zero
  have hh := hd.hasFDerivAt.comp_hasDerivAt t (timePoint_deriv p t)
  change HasDerivAt (fun u=>φ x (mkVec4 0 u p.1 p.2)) (pderiv4 1 (φ x) z) t at hh
  have htz : |z 1-a|≤ε := by change |t-a|≤ε; exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [extendCollarField_eq hε x htz]
  simp only [ExpandingGeometry.speedField,projH4_eq_self (show z 0=0 by simp [z]),partialField]
  exact hh

end TruthMines.SubextremalKerrHorizonGluing.Collar

