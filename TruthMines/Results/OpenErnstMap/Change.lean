module

public import TruthMines.Results.OpenErnstMap.Rectify
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # A uniform small slope after changing the norm coordinate -/

open scoped NNReal

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}

structure Target (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4)
    (L : ℝ) (H : Box → Vec4) (x : Box) : Prop where
  mem : H x ∈ U
  time : H x 0 = p 0
  bound : dist (H x) p ≤ L * ‖x‖
  value : X g (H x) = x.2
  continuous : ContinuousAt (ψ ∘ H) x

def SmallChange (F : Plane → ℂ) (ψ : Scalar) (p : Vec4) (H : Box → Vec4) (δ : ℝ)
    (x : Box) :=
  |ψ (H x) - ψ p - (F x.1).im| ≤ δ * |x.2 - (F x.1).re|

lemma Pole.derivative_zero (h : Pole g U ψ p Z) : fderiv ℝ ψ p = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [TruthMines.DegenerateErgoregionKillingExtension.fderiv_apply_eq_sum_pderiv4]
  change ∑ i : Fin 4, v i * pderiv4 i ψ p = 0
  simp [h.still]

lemma Pole.superpose {H : Box → Vec4} (h : Pole g U ψ p Z) (hr : Rechart g U p Z H) :
    ContDiffAt ℝ 1 (ψ ∘ H) 0 ∧ fderiv ℝ (ψ ∘ H) 0 = 0 := by
  have hs : ContDiffAt ℝ ∞ ψ (H 0) := by
    rw [hr.base]
    exact h.smooth.contDiffAt (h.vacuum.open_domain.mem_nhds h.base.mem)
  refine ⟨(hs.comp _ hr.smooth).of_le (by simp),?_⟩
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) (hr.smooth.differentiableAt (by simp)),
    hr.base,h.derivative_zero]
  rfl

lemma Pole.change_bound {H : Box → Vec4} (h : Pole g U ψ p Z) (hr : Rechart g U p Z H)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in 𝓝 (0:Box), SmallChange (restriction g ψ p Z) ψ p H δ x := by
  obtain ⟨hs,he⟩ := h.superpose hr
  let D : ℝ≥0 := ⟨δ,hd.le⟩
  have hz : ‖fderiv ℝ (ψ ∘ H) 0‖₊ < D := by
    rw [he,nnnorm_zero]
    exact hd
  obtain ⟨S,hS,hL⟩ := hs.exists_lipschitzOnWith_of_nnnorm_lt D hz
  have ht : Tendsto (fun x : Box => x.1) (𝓝 0) (𝓝 (0:Plane)) :=
    continuous_fst.tendsto _
  have hx := (h.smoothα h.base.mem 0).continuousAt.tendsto.comp
    ((disk_limit h.lift).comp ht)
  change Tendsto _ _ (𝓝 (X g p)) at hx
  rw [h.null] at hx
  filter_upwards [eventually_mem_set.mpr hS, ht.eventually hr.match_graph,
    (ht.prodMk_nhds hx).eventually (eventually_mem_set.mpr hS)] with x h1 h2 h3
  have hb := hL.dist_le_mul x h1 (x.1,X g (diskMap Z p x.1)) h3
  rw [Function.comp_apply,Function.comp_apply,h2,Real.dist_eq,
    Prod.dist_eq,dist_self,max_eq_right (dist_nonneg),Real.dist_eq] at hb
  unfold SmallChange
  change |ψ (H x) - ψ p - (ψ (diskMap Z p x.1) - ψ p)| ≤ δ * |x.2 - X g (diskMap Z p x.1)|
  rw [sub_sub_sub_cancel_right]
  exact hb

theorem Pole.fit {H : Box → Vec4} (h : Pole g U ψ p Z) (hr : Rechart g U p Z H) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in 𝓝 (0:Box), Target g U ψ p L H x := by
  obtain ⟨K,S,hS,hL⟩ := (hr.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨_,D,hD,hK⟩ := (h.superpose hr).1.exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hr.value,eventually_mem_set.mpr hS,
    (eventually_mem_set.mpr hD).eventually_nhds] with x hx hs hd
  refine ⟨hx.1,hx.2.1,?_,hx.2.2,hK.continuousOn.continuousAt hd⟩
  have he := hL.dist_le_mul x hs 0 (mem_of_mem_nhds hS)
  rw [hr.base,dist_zero_right] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))

end TruthMines.Results.OpenErnstMap
end
