/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ODE.SmoothFlow

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A compact family of genuine initial conditions has a single open
neighborhood and common signed smooth flow time. Local solutions are
identified by uniqueness, not by an assumed global ODE solution. -/
theorem compact_autonomous_smooth_flow {v : E→E} {U K : Set E}
    (hU : IsOpen U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (hK : IsCompact K) (hKn : K.Nonempty) (hKU : K⊆U) :
    ∃ (φ : ℝ→E→E) (δ : ℝ) (W : Set E), 0<δ ∧ IsOpen W ∧ K⊆W ∧ W⊆U ∧
      (∀ x∈W, φ 0 x=x) ∧
      (∀ t∈Ioo (-δ) δ, ∀ x∈W, φ t x∈U ∧
        HasDerivAt (fun s => φ s x) (v (φ t x)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×E => φ p.1 p.2) (Ioo (-δ) δ×ˢ W) := by
  classical
  have loc (z : K) := exists_autonomous_smooth_flow (n:=(⊤ : ℕ∞))
    (by simp) le_rfl hU hv (hKU z.2)
  choose φ δ r hδ hr hsub hdom hzero hder hadd hhalf hs using loc
  let B := fun z : K => ball z.1 (r z)
  have hcover : K⊆⋃ z : K, B z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨fin,hfin⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball) hcover
  have hfin_ne : fin.Nonempty := by
    obtain ⟨x,hx⟩ := hKn
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hfin hx)
    obtain ⟨hi',_⟩ := mem_iUnion.mp hi
    exact ⟨i,hi'⟩
  let δ₀ := fin.inf' hfin_ne δ
  have hδ₀ : 0<δ₀ := (Finset.lt_inf'_iff hfin_ne).mpr (fun i _ => hδ i)
  let W := ⋃ i∈fin, B i
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_ball
  have hWU : W⊆U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨_,hx'⟩ := mem_iUnion.mp hi
    exact hsub i hx'
  have htime {i : K} (hi : i∈fin) {t : ℝ} (ht : t∈Ioo (-δ₀) δ₀) :
      t∈Ioo (-(δ i)) (δ i) := by
    have hh := Finset.inf'_le δ hi
    exact ⟨by linarith [ht.1],lt_of_lt_of_le ht.2 hh⟩
  have hchoose (x : E) (hx : x∈W) : ∃ i∈fin, x∈B i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hi',hx'⟩ := mem_iUnion.mp hi
    exact ⟨i,hi',hx'⟩
  let F := fun t x => if hx : x∈W then φ (Classical.choose (hchoose x hx)) t x else x
  have hsame {i j : K} (hi : i∈fin) (hj : j∈fin) {x : E} (hxi : x∈B i) (hxj : x∈B j)
      {t : ℝ} (ht : t∈Ioo (-δ₀) δ₀) : φ i t x=φ j t x := by
    let V := fun p : ℝ×E => v p.2
    have hv' : ContDiffOn ℝ 1 V (univ×ˢ U) :=
      (hv.of_le (by simp)).comp contDiffOn_snd (fun _ h => h.2)
    have h0 : (0:ℝ)∈Ioo (-δ₀) δ₀ := ⟨by linarith,hδ₀⟩
    have he := eqOn_of_hasDerivAt_Ioo (v:=V) (U:=univ×ˢ U) (f:=fun t => φ i t x)
      (g:=fun t => φ j t x) (isOpen_univ.prod hU) hv' h0
      (fun s h => ⟨hder i (htime hi h) hxi,trivial,hdom i (htime hi h) hxi⟩)
      (fun s h => ⟨hder j (htime hj h) hxj,trivial,hdom j (htime hj h) hxj⟩)
      ((hzero i hxi).trans (hzero j hxj).symm)
    exact he ht
  have hF {i : K} (hi : i∈fin) {x : E} (hx : x∈B i) {t : ℝ} (ht : t∈Ioo (-δ₀) δ₀) :
      F t x=φ i t x := by
    have hxW : x∈W := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩
    unfold F
    rw [dite_eq_left hxW]
    obtain ⟨hj,hxj⟩ := Classical.choose_spec (hchoose x hxW)
    exact hsame hj hi hxj hx ht
  refine ⟨F,δ₀,W,hδ₀,hW,hfin,hWU,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := hchoose x hx
    rw [hF hi hxi ⟨by linarith,hδ₀⟩,hzero i hxi]
  · intro t ht x hx
    obtain ⟨i,hi,hxi⟩ := hchoose x hx
    have he : (fun s => F s x)=ᶠ[𝓝 t] fun s => φ i s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hF hi hxi hs
    rw [hF hi hxi ht]
    exact ⟨hdom i (htime hi ht) hxi,(hder i (htime hi ht) hxi).congr_of_eventuallyEq he⟩
  · intro p hp
    obtain ⟨i,hi,hxi⟩ := hchoose p.2 hp.2
    have hev : (fun p : ℝ×E => F p.1 p.2)=ᶠ[𝓝 p] fun p => φ i p.1 p.2 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hp.1,hxi⟩] with q hq
      exact hF hi hq.2 hq.1
    exact (((hs i).contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨htime hi hp.1,hxi⟩)).congr_of_eventuallyEq hev).contDiffWithinAt

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
