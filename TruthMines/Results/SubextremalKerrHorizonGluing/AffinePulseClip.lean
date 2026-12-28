module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineStationary
public import TruthMines.Results.SubextremalKerrHorizonGluing.AreaJunction
public import TruthMines.Results.SubextremalKerrHorizonGluing.ControlExperiment

/-!
# Smooth affine extension of the actual compact Kerr controls

All controls vanish on a fixed interval before the pulse. A smooth
positive clipping of the logarithm therefore extends their affine
profiles over V = 0 with no fictitious late pulse or loss of angular
regularity.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P Q : Patch} {s : ℕ} {f : Field X}

lemma generatorChange_face {ψ : ℝ→ℝ} (hm : MapsTo ψ (Ioo Q.lo Q.hi) (Ioo P.lo P.hi))
    {z : Vec4} (hz : z∈Q.face) : generatorChange ψ z∈P.face :=
  ⟨⟨hm hz.1.1,by simpa using hz.1.2⟩,by simpa using hz.2⟩

lemma Rep.timeCompose (hf : Rep P s f) (hchart : P.chart=Q.chart) {ψ : ℝ→ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hm : MapsTo ψ (Ioo Q.lo Q.hi) (Ioo P.lo P.hi)) :
    Rep Q s (fun x z=>f x (generatorChange ψ z)) := by
  obtain ⟨U,hU,hEq⟩ := hf
  refine ⟨fun q=>U (q.1,ψ q.2),hU.comp (contDiff_fst.prodMk (hψ.comp contDiff_snd)),?_⟩
  apply near_iff.mpr
  filter_upwards [near_iff.mp hEq] with x hx z hz
  simpa [read,hchart,angle] using hx (generatorChange ψ z) (generatorChange_face hm hz)

lemma Lower.timeCompose (hf : Lower P f) {ψ : ℝ→ℝ}
    (hm : MapsTo ψ (Ioo Q.lo Q.hi) (Ioo P.lo P.hi)) :
    Lower Q (fun x z=>f x (generatorChange ψ z)) := by
  obtain ⟨d,hd,he⟩ := hf
  refine ⟨d,hd,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp he] with x hx z hz
  exact hx _ (generatorChange_face hm hz)

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing

open AreaJunction Pulse Collar TruthMines.BlackHoleUniqueness

def affineClipBase (κ : ℝ) := Real.exp (-(3/8:ℝ)*κ)
def affineClipWidth (κ : ℝ) := (Real.exp (-κ/4)-affineClipBase κ)/2

lemma affineClipWidth_pos {κ : ℝ} (hκ : 0<κ) : 0<affineClipWidth κ :=
  half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))

def safeAffineV (κ V : ℝ) :=
  let q := affineClipBase κ
  let δ := affineClipWidth κ
  let χ := leftCut (q-δ) δ V
  χ*q+(1-χ)*V

lemma safeAffineV_smooth (κ : ℝ) : ContDiff ℝ ∞ (safeAffineV κ) :=
  ((leftCut_smooth _ _).mul contDiff_const).add
    ((contDiff_const.sub (leftCut_smooth _ _)).mul contDiff_id)

lemma safeAffineV_eq_base {κ V : ℝ} (hκ : 0<κ) (hV : V≤affineClipBase κ) :
    safeAffineV κ V=affineClipBase κ := by
  dsimp only [safeAffineV]
  rw [leftCut_one (a:=affineClipBase κ-affineClipWidth κ) (v:=V) (affineClipWidth_pos hκ) (by linarith),one_mul,sub_self,zero_mul,add_zero]

lemma safeAffineV_eq_self {κ V : ℝ} (hκ : 0<κ)
    (hV : affineClipBase κ+affineClipWidth κ≤V) : safeAffineV κ V=V := by
  dsimp only [safeAffineV]
  rw [leftCut_zero (a:=affineClipBase κ-affineClipWidth κ) (v:=V) (affineClipWidth_pos hκ) (by linarith),zero_mul,sub_zero,one_mul,zero_add]

lemma safeAffineV_lower {κ : ℝ} (hκ : 0<κ) (V : ℝ) :
    affineClipBase κ≤safeAffineV κ V := by
  by_cases hV : V≤affineClipBase κ
  · rw [safeAffineV_eq_base hκ hV]
  · let χ := leftCut (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
    have hχ := leftCut_le_one (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
    have h := mul_nonneg (sub_nonneg.mpr hχ) (sub_nonneg.mpr (le_of_not_ge hV))
    change affineClipBase κ≤χ*affineClipBase κ+(1-χ)*V
    dsimp [χ] at *
    nlinarith only [h]

lemma safeAffineV_upper {κ V : ℝ} (hκ : 0<κ)
    (hV : V<killingTime κ (3/2)) : safeAffineV κ V<killingTime κ (3/2) := by
  let χ := leftCut (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
  have hq : affineClipBase κ<killingTime κ (3/2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hχ₀ := leftCut_nonneg (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
  have hχ₁ := leftCut_le_one (affineClipBase κ-affineClipWidth κ) (affineClipWidth κ) V
  have h1 := mul_nonneg hχ₀ (sub_nonneg.mpr hq.le)
  have h2 := mul_nonneg (sub_nonneg.mpr hχ₁) (sub_nonneg.mpr hV.le)
  change χ*affineClipBase κ+(1-χ)*V<killingTime κ (3/2)
  by_cases hh : χ=0
  · simp [hh,hV]
  · have hχ : 0<χ := lt_of_le_of_ne hχ₀ (Ne.symm hh)
    have h3 := mul_pos hχ (sub_pos.mpr hq)
    dsimp [χ] at *
    nlinarith only [h2,h3]

def clippedAffineTime (κ V : ℝ) := affineTime κ (safeAffineV κ V)

lemma clippedAffineTime_smooth {κ : ℝ} (hκ : 0<κ) :
    ContDiff ℝ ∞ (clippedAffineTime κ) := by
  rw [← contDiffOn_univ]
  have hlog : ContDiffOn ℝ ∞ (fun v=>1+Real.log v/κ) ({0}ᶜ:Set ℝ) :=
    contDiffOn_const.add (Real.contDiffOn_log.div_const κ)
  exact hlog.comp (safeAffineV_smooth κ).contDiffOn (fun V _=>
    (lt_of_lt_of_le (Real.exp_pos _) (safeAffineV_lower hκ V)).ne')

lemma clippedAffineTime_mem {κ V : ℝ} (hκ : 0<κ) (hV : V<killingTime κ (3/2)) :
    clippedAffineTime κ V∈Ioo (1/2:ℝ) (3/2) := by
  have hq : 0<affineClipBase κ := Real.exp_pos _
  have hS : 0<safeAffineV κ V := hq.trans_le (safeAffineV_lower hκ V)
  have hL := Real.log_le_log hq (safeAffineV_lower hκ V)
  rw [affineClipBase,Real.log_exp] at hL
  have hR := Real.log_lt_log hS (safeAffineV_upper hκ hV)
  rw [killingTime,Real.log_exp] at hR
  refine ⟨?_,?_⟩ <;> unfold clippedAffineTime affineTime
  · have he := (le_div_iff₀ hκ).mpr hL
    linarith
  · have he : Real.log (safeAffineV κ V)/κ < 3/2-1 := (div_lt_iff₀ hκ).mpr (by linarith [hR])
    linarith

def affinePulsePatch (κ : ℝ) (c : Bool) : Patch := ⟨c,-1,killingTime κ (3/2)⟩

lemma clippedAffineTime_maps {κ : ℝ} (hκ : 0<κ) (c : Bool) :
    MapsTo (clippedAffineTime κ) (Ioo (affinePulsePatch κ c).lo (affinePulsePatch κ c).hi)
      (Ioo (Collar.center c).lo (Collar.center c).hi) :=
  fun _ h=>clippedAffineTime_mem hκ h.2

lemma clippedAffineTime_eq {κ V : ℝ} (hκ : 0<κ)
    (hV : affineClipBase κ+affineClipWidth κ≤V) :
    clippedAffineTime κ V=affineTime κ V := by
  simp [clippedAffineTime,safeAffineV_eq_self hκ hV]

end TruthMines.SubextremalKerrHorizonGluing
