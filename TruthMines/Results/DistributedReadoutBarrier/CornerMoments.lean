module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.CornerProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Derive the layers from finite mixed moments. No erasure or tensor assumptions are needed. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Corner
variable {α : Type} [Fintype α] [DecidableEq α] {C X : Op α} {d : ℕ}

private def reach (C X : Op α) (i : ℕ) : ColSpace α :=
  Submodule.span ℂ {v | ∃ j ≤ i, ∃ w, v = (C^j * X) *ᵥ w}

private theorem increasing (C X : Op α) : Monotone (reach C X) := by
  intro i j hij
  apply Submodule.span_mono
  rintro v ⟨k,hk,w,rfl⟩
  exact ⟨k,hk.trans hij,w,rfl⟩

private theorem generates (C X : Op α) (d : ℕ) : advances (reach C X) d C := by
  intro i _ v hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j,hj,w,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨j+1,by omega,w,?_⟩
    rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← pow_succ']
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hv

private theorem endpoints (hd : 0 < d) (hm : ∀ j < d, X * C^j * X = 0) :
    bridge (reach C X) d X := by
  constructor
  · intro v
    apply Submodule.subset_span
    exact ⟨0,le_rfl,v,by rw [pow_zero,one_mul]⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,w,rfl⟩ := h
      rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,hm j (by omega),Matrix.zero_mulVec]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu hv => rw [Matrix.mulVec_add,hu,hv,zero_add]
    | smul c v _ hv => rw [Matrix.mulVec_smul,hv,smul_zero]

public theorem moment_corner_verified : Claim.moment_corner := by
  intro d A B x θ φ ψ ha α _ _ C X hw hm hb
  obtain ⟨U,hu⟩ := corner_verified d A B x θ φ ψ ha α (reach C X) (increasing C X)
  have hf : fixed (reach C X) d 0 :=
    ⟨by rw [Matrix.IsHermitian,Matrix.conjTranspose_zero],fun _ _ v _ => by
      rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _⟩
  refine ⟨U,?_⟩
  simpa only [add_zero] using hu C 0 X hw (generates C X d) hf
    (endpoints (by have := ha.1; omega) hm) hb

public theorem uniform_angles {w : ℝ} (hd : 2 ≤ d) (hw : 0 ≤ w) :
    angles d (w/2) 0 1 (Real.pi / d) (Real.pi / d) 0 := by
  refine ⟨hd,by positivity,le_rfl,zero_le_one,le_rfl,?_,by ring,?_⟩
  · have h : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    field_simp
    ring
  · simp

public theorem distant_sign_verified : Claim.distant_sign := by
  intro d hd α _ _ C X w hw hc hm
  have h := moment_corner_verified d (w/2) 0 1 _ _ _ (uniform_angles hd hw) α C X hc hm (Or.inl rfl)
  rw [show w*Band.gap d = w/2*(1-Real.cos (Real.pi / d)) by rw [Band.gap]; ring]
  exact h
end
end TruthMines.Results.DistributedReadoutBarrier
