module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FiniteOrbit

/-!
# Invariant perpendicular systems on the rational eight-space

The period evaluation may take values in any rational vector
space. Every nonzero evaluation, even one with a large kernel,
detects every nonzero invariant set.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


theorem Invariant.stable_span {S : Set RatEight} (h : Invariant S) :
    Stable (Submodule.span ℚ S) := by
  let W := Submodule.span ℚ S
  have m (a) (ha : Generator a) : W ≤ W.comap (move a) := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.subset_span (h a ha v hv)
  exact ⟨fun _ hv => m _ (Or.inl rfl) hv, fun _ hv => m _ (Or.inr (Or.inl rfl)) hv,
    fun _ hv => m _ (Or.inr (Or.inr (Or.inl rfl))) hv,
    fun _ hv => m _ (Or.inr (Or.inr (Or.inr rfl))) hv⟩

theorem no_perpendicular {V : Type*} [AddCommGroup V] [Module ℚ V]
    {p : RatEight →ₗ[ℚ] V} (hp : p ≠ 0) {S : Set RatEight} (hi : Invariant S)
    (hs : ∀ x ∈ S, p x = 0) {x : RatEight} (hx : x ∈ S) : x = 0 := by
  rcases hi.stable_span.irreducible with e | e
  · have hm : x ∈ Submodule.span ℚ S := Submodule.subset_span hx
    rwa [e,Submodule.mem_bot] at hm
  have h : Submodule.span ℚ S ≤ LinearMap.ker p := Submodule.span_le.mpr (fun v => hs v)
  rw [e, top_le_iff, LinearMap.ker_eq_top] at h
  exact (hp h).elim

end Bend

end

end TruthMines.ElevenTwist
