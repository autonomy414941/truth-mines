module

public import TruthMines.Results.WeightedBlockRigidity.Statement
import TruthMines.Results.WeightedBlockRigidity.Coordinates
import TruthMines.Results.WeightedBlockRigidity.Interpolation
import Mathlib.FieldTheory.Normal.Basic

/-! Embeddings, descent on active coordinates and the subfield index. -/

public section

namespace TruthMines.Results.WeightedBlockRigidity

variable {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra F E]

theorem conjugate_embeddings (i j : Emb E) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, g.toRingEquiv.toRingHom.comp i = j := by
  let e := i.toRatAlgHom.equivFieldRange
  let f := j.toRatAlgHom.equivFieldRange
  let h := e.symm.trans f
  refine ⟨h.liftNormal (AlgebraicClosure ℚ), RingHom.ext fun x => ?_⟩
  have a : h (e x) = f x := by simp [h]
  have q := h.liftNormal_commutes (AlgebraicClosure ℚ) (e x)
  rw [a] at q
  exact q

theorem extend_embeddings : Function.Surjective (restrictEmb F (E := E)) := by
  intro j
  let := j.toAlgebra
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top F (K := ℚ)
  exact ⟨(IsAlgClosed.lift (R := F) (S := E) (M := AlgebraicClosure ℚ)).toRingHom,
    RingHom.ext fun x => (IsAlgClosed.lift (R := F) (S := E)
      (M := AlgebraicClosure ℚ)).commutes x⟩

omit [NumberField F] in
theorem subfield_stable (η : AlgebraicClosure ℚ →+* ℂ)
    (L : Submodule ℂ (Emb E → ℂ))
    (h : ∀ a : F, Preserves L (fun i => η (i (algebraMap F E a)))) :
    Stable L (restrictEmb F) := by
  apply stable_of_separates
  intro i j e
  have sep : ∃ a : F, restrictEmb F i a ≠ restrictEmb F j a := by
    by_contra! q
    exact e (RingHom.ext q)
  obtain ⟨a, ha⟩ := sep
  refine ⟨fun t => η (restrictEmb F t a), ?_, h a, fun e' => ha (η.injective e')⟩
  intro k l hkl
  exact congrArg (fun t : Emb F => η (t a)) hkl

theorem field_index (η : AlgebraicClosure ℚ →+* ℂ) (c : Emb E → ℂ)
    (L : Submodule ℂ (Emb E → ℂ)) (hc : ∀ i, c i ≠ 0)
    (hg : ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (i : Emb E),
      (∃ x : L, x.val i ≠ 0) → ∃ y : L, y.val (g.toRingEquiv.toRingHom.comp i) ≠ 0)
    (hm : ∀ a : F, Preserves L (fun i => η (i (algebraMap F E a))))
    (he : Compatible c L (restrictEmb F)) (hL : L ≠ ⊥) :
    Module.finrank ℂ L = Module.finrank ℚ F ∧
      Module.finrank ℂ L * Module.finrank F E = Module.finrank ℚ E ∧
      (L = ⊤ ↔ Module.finrank F E = 1) := by
  obtain ⟨x, hx, h⟩ := L.ne_bot_iff.mp hL
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ha : Active L := by
    intro j
    obtain ⟨g, hg'⟩ := conjugate_embeddings i j
    rw [← hg']
    exact hg g i ⟨⟨x, hx⟩, hi⟩
  have hdim := rank_of_blocks hc ha he (subfield_stable η L hm) extend_embeddings
  have hF : Module.finrank ℂ L = Module.finrank ℚ F :=
    hdim.trans (NumberField.Embeddings.card F (AlgebraicClosure ℚ))
  have hm' : Module.finrank ℂ L * Module.finrank F E = Module.finrank ℚ E := by
    rw [hF]
    exact Module.finrank_mul_finrank ℚ F E
  have hemb : Module.finrank ℂ (Emb E → ℂ) = Module.finrank ℚ E :=
    (Module.finrank_pi ℂ).trans (NumberField.Embeddings.card E (AlgebraicClosure ℚ))
  refine ⟨hF, hm', ?_, ?_⟩
  · intro ht
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℂ L by
      rw [hF]
      exact Module.finrank_pos)
    rw [hm', Nat.mul_one, ht, finrank_top, hemb]
  · intro h1
    apply Submodule.eq_top_of_finrank_eq
    rw [hemb]
    rwa [h1, Nat.mul_one] at hm'

end TruthMines.Results.WeightedBlockRigidity
