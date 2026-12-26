module

public import TruthMines.Results.NullFaceAttachment.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Differential of the transition to a normalized chart -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {M : Type} [TopologicalSpace M] {Φ : OpenPartialHomeomorph Event M}
  {e : OpenPartialHomeomorph M Vec4} {k : Event ≃L[ℝ] Vec4}

/-- Use the entire overlap of the two charts, with the second chart
restricted to a normalized ball. -/
def change (Φ : OpenPartialHomeomorph Event M) (e : OpenPartialHomeomorph M Vec4)
    (k : Event ≃L[ℝ] Vec4) : Chart :=
  (((Φ.trans e).trans k.symm.toHomeomorph.toOpenPartialHomeomorph).symm.restrOpen
    (ball 0 1) isOpen_ball).symm

lemma src {p : Event} : p ∈ (change Φ e k).source ↔
    p ∈ Φ.source ∧ Φ p ∈ e.source ∧ k.symm (e (Φ p)) ∈ ball 0 1 := by
  change ((p ∈ Φ.source ∧ Φ p ∈ e.source) ∧ e (Φ p) ∈ (univ : Set Vec4)) ∧
    k.symm (e (Φ p)) ∈ ball 0 1 ↔ _
  simp [and_assoc]

lemma dest {y : Event} : y ∈ (change Φ e k).target ↔
    y ∈ ball 0 1 ∧ k y ∈ e.target ∧ e.symm (k y) ∈ Φ.target := by
  change (y ∈ (univ : Set Event) ∧ k y ∈ e.target ∧ e.symm (k y) ∈ Φ.target) ∧
    y ∈ ball 0 1 ↔ _
  simp [and_comm]

lemma coord (p : Event) : k (change Φ e k p) = e (Φ p) := k.apply_symm_apply _

variable [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M] {G : LorentzianMetric I₄ M} {g : Optical}
  (h : OpticalPatch g G Φ) (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
include h he

lemma smooth {p : Event} (hp : p ∈ (change Φ e k).source) :
    ContDiffAt ℝ ∞ (change Φ e k) p := by
  obtain ⟨hs,hf,_⟩ := src.mp hp
  have h₁ := h.smooth.contMDiffAt (Φ.open_source.mem_nhds hs)
  have h₂ := contMDiffAt_of_mem_maximalAtlas he hf
  exact k.symm.contDiff.contDiffAt.comp p (h₂.comp p h₁).contDiffAt

lemma inverse {y : Event} (hy : y ∈ (change Φ e k).target) :
    ContDiffAt ℝ ∞ (change Φ e k).symm y := by
  obtain ⟨_,hf,hs⟩ := dest.mp hy
  have h₁ := h.inverse.contMDiffAt (Φ.open_target.mem_nhds hs)
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas he hf
  exact (h₁.comp (k y) h₂).contDiffAt.comp y k.contDiff.contDiffAt

lemma change_J {p : Event} (hp : p ∈ (change Φ e k).source) (V : Event) :
    k (J (change Φ e k) p V) = mvfderiv I₄ e (Φ p) (mfderiv Iₑ I₄ Φ p V) := by
  obtain ⟨hs,hf,_⟩ := src.mp hp
  have h₁ := (h.smooth.contMDiffAt (Φ.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h₂ := (contMDiffAt_of_mem_maximalAtlas he hf).mdifferentiableAt (by simp)
  have h₃ := mfderiv_comp p h₂ h₁
  rw [mfderiv_eq_fderiv] at h₃
  have h₄ := (k.hasFDerivAt.comp p
    ((smooth h he hp).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [show k ∘ change Φ e k = e ∘ Φ from funext coord] at h₄
  rw [h₄] at h₃
  exact DFunLike.congr_fun h₃ V

end Atlas

end TruthMines.Results.NullFaceAttachment
