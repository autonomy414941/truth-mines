module

public import TruthMines.Results.VacuumCurvatureContinuation.ConnectionBound
import TruthMines.Results.VacuumShrinkingEndContinuation.NormalFrameExtension

/-! # Smooth families of trajectories through a compact set -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Extend the vector field on a neighborhood of a compact set. The second
coordinate is a parameter, kept constant even outside that neighborhood. -/
theorem compact_flow {K U : Set (X × Y)} {F : X × Y → X}
    (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ F U) :
    ∃ (S : Set (X × Y)) (φ : ℝ × (X × Y) → X), IsOpen S ∧ K ⊆ S ∧ S ⊆ U ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, φ (0,z) = z.1) ∧
      ∀ s z, (φ (s,z),z.2) ∈ S →
        HasDerivAt (fun t => φ (t,z)) (F (φ (s,z),z.2)) s := by
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ (X × Y)))
  let e : (X × Y) ≃L[ℝ] Z := ContinuousLinearEquiv.ofFinrankEq (by
    unfold Z
    rw [finrank_euclideanSpace_fin])
  let f : Z → Z := fun x => e (F (e.symm x),0)
  have h : ContDiffOn ℝ ∞ f (e.symm ⁻¹' U) :=
    e.contDiff.comp_contDiffOn ((hf.comp e.symm.contDiff.contDiffOn
      (fun _ h => h)).prodMk contDiffOn_const)
  obtain ⟨W,G,C,hW,hK,hsub,hG,he,hC,hg⟩ :=
    exists_global_smooth_extension_on_compact (hk.image e.continuous)
      (ho.preimage e.symm.continuous)
      (by rintro _ ⟨x,hx,rfl⟩; simpa using hs hx) h
  let L : Z →L[ℝ] Z := e.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℝ X Y).comp ((ContinuousLinearMap.fst ℝ X Y).comp
      e.symm.toContinuousLinearMap))
  have hd : ∀ z, ‖fderiv ℝ (L ∘ G) z‖ ≤ ‖L‖ * C := by
    intro z
    rw [(L.hasFDerivAt.comp z (hG.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))
  obtain ⟨ψ,hψ,hi,hdψ,-⟩ := exists_global_smooth_ode_flow (L.contDiff.comp hG)
    (mul_nonneg (norm_nonneg _) hC) hd
  let a := fun r : ℝ × (X × Y) => e.symm (ψ r.1 (e r.2))
  have ha : ContDiff ℝ ∞ a :=
    e.symm.contDiff.comp (hψ.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  have ini (z : X × Y) : a (0,z) = z := by simp [a,hi]
  have rate (s : ℝ) (z : X × Y) : HasDerivAt (fun t => a (t,z))
      ((e.symm (G (ψ s (e z)))).1,(0:Y)) s := by
    have hy := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hdψ s (e z))
    simpa [Function.comp_def,L, a] using hy
  have param (s : ℝ) (z : X × Y) : (a (s,z)).2 = z.2 := by
    have hh (t : ℝ) : HasDerivAt (fun r => (a (r,z)).2) 0 t := (rate t z).snd
    exact (is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
      (fun t => (hh t).deriv) s 0).trans (congrArg Prod.snd (ini z))
  refine ⟨e ⁻¹' W,fun r => (a r).1,hW.preimage e.continuous,
    fun _ hx => hK ⟨_,hx,rfl⟩,?_,ha.fst,fun z => congrArg Prod.fst (ini z),?_⟩
  · intro z hz
    simpa using hsub (show e z ∈ W from hz)
  intro s z hz
  have hb : ψ s (e z) ∈ W := by
    rw [← param s z] at hz
    change e (a (s,z)) ∈ W at hz
    simpa [a] using hz
  have ee : (e.symm (G (ψ s (e z)))).1 = F ((a (s,z)).1,z.2) := by
    rw [he _ hb,← param s z]
    simp [f,a]
  rw [← ee]
  exact (rate s z).fst

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
