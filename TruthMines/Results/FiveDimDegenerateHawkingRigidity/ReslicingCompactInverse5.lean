/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingCompactInjection5
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Any open neighborhood of a compact zero level in a compact set
contains a uniform smaller absolute-value neighborhood. -/
lemma compact_level_subset_open {E : Type*} [TopologicalSpace E] [T2Space E]
    {D U : Set E} (hD : IsCompact D) (hU : IsOpen U)
    {r : E→ℝ} (hr : ContinuousOn r D)
    (hK : {x∈D | r x=0}⊆U) :
    ∃ ε>0, {x∈D | |r x|<ε}⊆U := by
  let B := D∩Uᶜ
  have hB : IsCompact B := hD.inter_right hU.isClosed_compl
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hB.exists_isMinOn hn (hr.abs.mono inter_subset_left)
    have hp : 0 < |r x| := abs_pos.mpr fun h => hx.2 (hK ⟨hx.1,h⟩)
    refine ⟨|r x|,hp,?_⟩
    intro y hy
    by_contra hc
    have hh : |r x| ≤ |r y| := hmin (show y∈B from ⟨hy.1,hc⟩)
    exact (not_lt_of_ge hh) hy.2
  · exact ⟨1,zero_lt_one,fun y hy => by
      by_contra hc
      exact hn ⟨y,hy.1,hc⟩⟩

/-- Smooth injective local diffeomorphisms on open sets have open images
and smooth inverses on the entire image. The construction retains the
original map unchanged. -/
theorem smooth_global_inverse_onImage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E→F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hinj : InjOn f U) (hD : ∀ x∈U, (fderiv ℝ f x).IsInvertible) :
    IsOpen (f '' U) ∧ ∃ inv : F→E, ContDiffOn ℝ (⊤ : ℕ∞) inv (f '' U) ∧
      MapsTo inv (f '' U) U ∧ LeftInvOn inv f U ∧ RightInvOn inv f (f '' U) := by
  let V := f '' U
  have hloc (x : E) (hx : x∈U) :
      ∃ e : OpenPartialHomeomorph E F, (e : E→F)=f ∧ x∈e.source ∧ e.source⊆U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (e.symm : F→E) e.target := by
    obtain ⟨L,hL⟩ := hD x hx
    have h := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    rw [←hL] at h
    obtain ⟨e,he,hep,hes,_,hi⟩ := SpacelikeCollar.smoothInverseOn hU hf hx L h
    exact ⟨e,he,hep,hes,hi⟩
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he,hx',hs,_⟩ := hloc x hx
    have hfx : f x∈e.target := by rw [←he]; exact e.map_source hx'
    refine mem_of_superset (e.open_target.mem_nhds hfx) ?_
    intro y hy
    exact ⟨e.symm y,hs (e.map_target hy),(congrFun he _).symm.trans (e.right_inv hy)⟩
  let inv := Function.invFunOn f U
  have hsur : SurjOn f U V := fun _ h => h
  have hl := hinj.leftInvOn_invFunOn
  have hr : RightInvOn inv f V := hsur.rightInvOn_invFunOn
  have hm : MapsTo inv V U := hsur.mapsTo_invFunOn
  refine ⟨hV,inv,?_,hm,hl,hr⟩
  intro y hy
  obtain ⟨e,he,hx,hs,hi⟩ := hloc (inv y) (hm hy)
  have heq : e (inv y)=y := (congrFun he _).trans (hr hy)
  have hyt : y∈e.target := heq ▸ e.map_source hx
  have hev : inv=ᶠ[𝓝 y] e.symm := by
    filter_upwards [e.open_target.mem_nhds hyt,hV.mem_nhds hy] with z hz hzV
    apply hinj (hm hzV) (hs (e.map_target hz))
    rw [hr hzV,←congrFun he (e.symm z),e.right_inv hz]
  exact ((hi.contDiffAt (e.open_target.mem_nhds hyt)).congr_of_eventuallyEq hev).contDiffWithinAt

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
