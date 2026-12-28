module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarCut
public import TruthMines.Results.SubextremalKerrHorizonGluing.PositiveFields

/-!
# Smooth parameter substitution and moving the origin of a family

A fixed positive sacrificial control can be selected inside a common
neighborhood of zero, after the actual Sobolev transport has been
constructed. The remaining Banach parameters then vary about that
new reference without losing regularity or uniform ellipticity.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Patch} {s : ℕ}
  {f : Field X} {g : Y→X}

theorem Rep.pullZero (h : Rep P s f) (hg : ContDiff ℝ ∞ g) (h₀ : g 0=0) :
    Rep P s (fun y z=>f (g y) z) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨fun q:Y×ℝ=>U (g q.1,q.2),hU.comp ((hg.comp contDiff_fst).prodMk contDiff_snd),?_⟩
  apply near_iff.mpr
  have H : Tendsto g (𝓝 0) (𝓝 0) := h₀ ▸ hg.continuous.continuousAt
  exact H.eventually (near_iff.mp he)

theorem Lower.pullZero (h : Lower P f) (hg : ContinuousAt g 0) (h₀ : g 0=0) :
    Lower P (fun y z=>f (g y) z) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,near_iff.mpr ?_⟩
  have H : Tendsto g (𝓝 0) (𝓝 0) := h₀ ▸ hg
  exact H.eventually (near_iff.mp he)

theorem eventual_parameter_translation {A : X→Prop}
    (h : ∀ᶠ x in 𝓝 0,A x) (hg : ContinuousAt g 0) (h₀ : g 0=0) :
    ∀ᶠ x in 𝓝 0,∀ᶠ y in 𝓝 0,A (x+g y) := by
  obtain ⟨V,hV,hopen,hzero⟩ := mem_nhds_iff.mp h
  filter_upwards [hopen.mem_nhds hzero] with x hx
  have ht : Tendsto (fun y=>x+g y) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun y=>x+g y) 0 := continuousAt_const.add hg
    simpa only [ContinuousAt,h₀,add_zero] using hc
  have hv : ∀ᶠ w in 𝓝 x,w∈V := hopen.mem_nhds hx
  exact ht.eventually (hv.mono hV)

theorem Rep.rebase (h : Rep P s f) (hg : ContDiff ℝ ∞ g) (h₀ : g 0=0) :
    ∀ᶠ x in 𝓝 0,Rep P s (fun y z=>f (x+g y) z) := by
  obtain ⟨U,hU,he⟩ := h
  filter_upwards [eventual_parameter_translation (near_iff.mp he) hg.continuous.continuousAt h₀] with x hx
  refine ⟨fun q:Y×ℝ=>U (x+g q.1,q.2),
    hU.comp ((contDiff_const.add (hg.comp contDiff_fst)).prodMk contDiff_snd),near_iff.mpr ?_⟩
  exact hx

theorem Lower.rebase (h : Lower P f) (hg : ContinuousAt g 0) (h₀ : g 0=0) :
    ∀ᶠ x in 𝓝 0,Lower P (fun y z=>f (x+g y) z) := by
  obtain ⟨d,hd,he⟩ := h
  filter_upwards [eventual_parameter_translation (near_iff.mp he) hg h₀] with x hx
  exact ⟨d,hd,near_iff.mpr hx⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
