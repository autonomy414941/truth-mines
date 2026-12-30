module
public import TruthMines.Results.DistributedReadoutBarrier.FilterLimit
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! For high relative weights a change of raw gate program is implemented,
up to small absolute energy error, by its ordinary raw unitary. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G H : Op α} {C : Dressed α} {ε μ ρ : ℝ}


public theorem Dressed.compare (hc : C.valid ρ μ) (hr : 0 < ρ) (hm : 0 ≤ μ)
    (ht : μ ≤ ε^2) (hb : μ ≤ ε^2 * ρ^2) (he : 0 < ε) (he' : 6*ε ≤ 1)
    (w : α → ℂ) (hw : vectorNormSq w = 1) :
    energy C.phys w ≤ energy C.raw w + 12*ε ∧
    energy C.raw w ≤ energy C.phys w + 12*ε := by
  have hg := hc.1
  have gp := hc.2.1
  have hh := hc.2.2.1
  have hp := hc.2.2.2.1
  have h : 0 < 6*ε := by positivity
  rw [show 12*ε = 2*(6*ε) * vectorNormSq w by rw [hw]; ring]
  constructor
  · apply projector_compare hg gp hh hp h he'
    intro u hu
    refine ⟨C.shift ρ u,(Dressed.shift_kernel hc hr _).mpr ⟨u,hu,rfl⟩,?_⟩
    apply (Dressed.near hc hr hm ht hb he he' hu).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) (vnorm_nonneg _)
  · apply projector_compare hh hp hg gp h he'
    intro u hu
    obtain ⟨v,hv,rfl⟩ := (Dressed.shift_kernel hc hr u).mp hu
    exact ⟨v,hv,reverse_distance he he' (Dressed.near hc hr hm ht hb he he' hv)⟩

variable [DecidableEq α]

private theorem preserve_overlap {U : Op α} (hu : Uᴴ * U = 1) (v w : α → ℂ) :
    overlap (U *ᵥ v) (U *ᵥ w) = overlap v w := by
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hu, Matrix.one_mulVec]

public theorem matched_component {m : ℕ} {N Y : Fin m → Dressed α}
    (hmatch : rawMatch N Y) (hN : ∀ i, (N i).valid ρ μ) (hY : ∀ i, (Y i).valid ρ μ)
    (hr : 0 < ρ) (hm : 0 ≤ μ) (ht : μ ≤ ε^2) (hb : μ ≤ ε^2 * ρ^2)
    (he : 0 < ε) (he' : 6*ε ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : α → ℂ) (hv : vectorNormSq v = 1) :
    ∃ u : α → ℂ, vectorNormSq u = 1 ∧
      energy (physical N w) u ≤ energy (physical Y w) v + 24*ε := by
  obtain ⟨U,hU,hu⟩ := hmatch
  have hn : vectorNormSq (U *ᵥ v) = 1 := by
    rw [← norm_self, preserve_overlap hU, norm_self, hv]
  have had (i : Fin m) : energy (N i).raw (U *ᵥ v) = energy (Y i).raw v := by
    unfold energy
    rw [Matrix.mulVec_mulVec, hu i, ← Matrix.mulVec_mulVec, preserve_overlap hU]
  refine ⟨U *ᵥ v,hn,?_⟩
  unfold physical
  rw [energy_weighted, energy_weighted]
  calc
    _ ≤ ∑ i, w i * (energy (Y i).phys v + 24*ε) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h := (Dressed.compare (hN i) hr hm ht hb he he' _ hn).1
      rw [had] at h
      linarith [(Dressed.compare (hY i) hr hm ht hb he he' v hv).2]
    _ = _ := by simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, hs, one_mul]

end
end TruthMines.Results.DistributedReadoutBarrier
