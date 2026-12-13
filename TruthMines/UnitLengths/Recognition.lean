module

public import TruthMines.UnitLengths.Envelope
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Recognition from an equality of two quadratic logarithm sums

This is the common argument at the infinite and finite places.
The two Galois actions use the same finite normal envelope.
-/

@[expose] public noncomputable section

namespace TruthMines.UnitLengths
open NumberField IntermediateField MulAction

variable {F L K : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Field K] [CharZero K] [IsAlgClosed K]

/-- The element of the number field underlying a global unit. -/
def unitVal (u : (𝓞 F)ˣ) : F := (u.val : F)

omit [NumberField F] in
lemma unitVal_ne (u : (𝓞 F)ˣ) : unitVal u ≠ 0 := by
  unfold unitVal
  exact_mod_cast u.ne_zero

lemma prod_images (u : (𝓞 F)ˣ) :
    (∏ σ : F →+* K, σ (unitVal u)) = 1 ∨ (∏ σ : F →+* K, σ (unitVal u)) = -1 := by
  have he : (∏ σ : F →+* K, σ (unitVal u)) =
      algebraMap ℚ K (Algebra.norm ℚ (unitVal u)) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ K]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom F K) _ _ (fun _ => rfl)
  have hn : |Algebra.norm ℚ (unitVal u)| = 1 := NumberField.Units.norm F u
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hn with h | h <;> simp [he,h]

namespace Envelope

variable {E : IntermediateField ℚ K} [NumberField E] [Normal ℚ E]
    (hF : normalClosure ℚ F K ≤ E) (hL : normalClosure ℚ L K ≤ E)

theorem recognize {p : ℕ} [Fact p.Prime] (hp : Module.finrank ℚ F = p)
    (hl : (Module.finrank ℚ L).Prime) {I : Type} [Fintype I] [Nonempty I]
    (δ : I → (E ≃ₐ[ℚ] E)) (a : (F →+* K) → K) (b : (L →+* K) → K)
    (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (fa : ∀ i x, a (move hF (δ i) x) = a x)
    (fb : ∀ i y, b (move hL (δ i) y) = b y)
    (hs : let _ := action hF
          let _ := action hL
          Stable δ a b)
    {S : Set K} (h : FreeLogs S)
    (ma : ∀ i, a i ∈ Submodule.span ℚ S) (mb : ∀ j, b j ∈ Submodule.span ℚ S)
    (he : ∑ i, (a i)^2 = ∑ j, (b j)^2) (hne : ∑ i, (a i)^2 ≠ 0) :
    Nonempty (F ≃ₐ[ℚ] L) := by
  let _ := action hF
  let _ := action hL
  have := transitive hF
  have := transitive hL
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! hz
    simp [hz] at hne
  obtain ⟨σ,τ,hστ⟩ := projected_rigidity δ a b ((Embeddings.card F K).trans hp)
    (by rw [Embeddings.card];exact hl) ha hb fa fb hs (h.paired a b ma mb he) hn
  exact identify hF hL σ τ hστ

end Envelope
end TruthMines.UnitLengths
