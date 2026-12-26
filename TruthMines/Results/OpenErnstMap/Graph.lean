module

public import TruthMines.Results.OpenErnstMap.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # A disk in the spatial section whose image winds at every scale -/

def displaced (Z : Height) (p : Vec4) (a : ℂ) (u : ℂ → ℝ) (z : ℂ) :=
  diskMap Z p (inverse a z) + u z • basisVec4 3

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}

namespace Lifted

variable (h : Lifted g U ψ p Z)
include h

lemma choose_disk (hd : ∀ i, pderiv4 i (X g) p = 0 ∧ pderiv4 i ψ p = 0)
    (hp : ¬ PrehorizonAt g U p) :
    ∃ u, SmallGraph u ∧ Growth (potential g ψ p ∘ displaced Z p (symb g p) u) := by
  have hr : ∀ᶠ q in 𝓝 p, q ∈ U := h.vacuum.open_domain.mem_nhds h.base.mem
  obtain ⟨C,hC,hq⟩ := quadratic (hr.mono fun _ hx =>
    smooth_potential h.toChart hx p) (basisVec4 3)
  let G := fun (z : ℂ) (t : ℝ) => potential g ψ p
    (diskMap Z p (inverse (symb g p) z) + t • basisVec4 3)
  apply graph_of_alternatives (G := G) h.base.scale_pos (h.either_disk hd hp) hC
  · intro z
    simp [G, restriction]
  intro u hu
  have hv := (inverse (symb g p)).continuous.tendsto 0
  rw [map_zero] at hv
  have hl := (disk_limit h.lift).comp hv
  have ht := hu.1.tendsto 0
  rw [hu.2.1] at ht
  filter_upwards [(hl.prodMk_nhds ht).eventually hq,hl.eventually hr] with z hz hb
  change ‖G z (u z) - potential g ψ p _ - u z •
    fderiv ℝ (potential g ψ p) _ (basisVec4 (2:Jx).succ)‖ ≤ _ at hz
  rw [derivative_entry h.toChart hb p 2] at hz
  exact hz

lemma disk_bounds {a : ℂ} {u : ℂ → ℝ} (hu : SmallGraph u) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      displaced Z p a u z ∈ U ∧ displaced Z p a u z 0 = p 0 ∧
      dist (displaced Z p a u z) p ≤ L * ‖z‖ ∧
      ContinuousAt (potential g ψ p ∘ displaced Z p a u) z := by
  let Y := inverse a
  have hv := Y.continuous.tendsto 0
  rw [map_zero] at hv
  have ht := hu.1.tendsto 0
  rw [hu.2.1] at ht
  have hb : Tendsto (displaced Z p a u) (𝓝 0) (𝓝 p) := by
    have hm := ((disk_limit h.lift).comp hv).add
      (ht.smul (tendsto_const_nhds (x := basisVec4 3)))
    rw [zero_smul,add_zero] at hm
    exact hm
  obtain ⟨K,S,hS,hK⟩ := ((disk_smooth h.lift).self_of_nhds.of_le
    (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  let L := (K:ℝ) * ‖Y‖ + ‖basisVec4 3‖
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L+1, by linarith, ?_⟩
  filter_upwards [hb.eventually (h.vacuum.open_domain.mem_nhds h.base.mem),
    hv.eventually (eventually_mem_set.mpr hS),hu.2.2,hv.eventually (disk_smooth h.lift)]
      with z hz hSz he hs
  have hD := hK.dist_le_mul (Y z) hSz 0 (mem_of_mem_nhds hS)
  rw [disk_zero h.lift,dist_zero_right] at hD
  refine ⟨hz,?_,?_,?_⟩
  · simp [displaced,diskMap,liftPt,pt,mkVec4,basisVec4]
  · rw [dist_eq_norm, displaced, add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_smul, ← dist_eq_norm]
    have hd := mul_le_mul_of_nonneg_left (Y.le_opNorm z) K.coe_nonneg
    unfold L
    linarith only [hD.trans hd, mul_le_mul_of_nonneg_right he (norm_nonneg (basisVec4 3)),
      norm_nonneg z]
  · apply (smooth_potential h.toChart hz p).continuousAt.comp
    exact (hs.continuousAt.comp Y.continuous.continuousAt).add
      (hu.1.continuousAt.smul continuousAt_const)

end Lifted

end TruthMines.Results.OpenErnstMap
end
