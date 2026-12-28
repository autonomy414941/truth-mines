module

public import TruthMines.Results.PowerMoment.Projection

/-! # Uniform bounds for varying diagonal curves -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory ABC.Effective AbcCounting
  Vojta.Unbounded.LinearForms
open scoped Classical
noncomputable section
namespace PowerMoment

/-- Primitive points on a diagonal curve of degree at least three.
Both the coefficient product and the largest right hand side are
allowed to be as large as a fixed power of X. -/
theorem curve_bound (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d a b c X B : ℕ}, 3 ≤ d → 0 < a → 0 < b → 0 < c →
      0 < X → a*b*c ≤ X^M → c*B^d ≤ X^M → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x ∧ Primitive x ∧ Curve d a b c x) →
      (#s : ℝ) ≤ C * (X:ℝ)^ε := by
  let δ := ε / (M + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := support_count hδ
  refine ⟨C,hC,?_⟩
  intro d a b c X B hd ha hb hc hx hD hB s hs
  choose! t g ht using fun x h => project ha hb (hs x h).1 (hs x h).2.2
  have hi : Set.InjOn t s := by
    intro x h y h' he
    have hu := ht x h
    rw [he] at hu
    exact hu.injective (ht y h') (by omega) ha hb hc (hs x h).1
      (hs x h).2.1 (hs y h').2.1
  have hp := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hM : X^M ≤ X^(M+1) := Nat.pow_le_pow_right hx (by omega)
  rw [← card_image_iff.mpr hi]
  have hw : ((↑(X^(M+1)) : ℝ)) ^ δ = (X:ℝ) ^ ε := by
    rw [Nat.cast_pow,← rpow_natCast_mul (by positivity),Nat.cast_add,Nat.cast_one]
    congr 1
    unfold δ
    field_simp
  rw [← hw]
  apply h _ _ hp (hD.trans hM)
  intro z hz
  obtain ⟨x,h,rfl⟩ := mem_image.mp hz
  have hu := ht x h
  refine ⟨hu.valid,?_,hu.support (hs x h).2.1 hd hp⟩
  calc
    _ ≤ g x * (t x).2.2 := Nat.le_mul_of_pos_left _ hu.pos
    _ = c * x 2 ^ d := hu.last
    _ ≤ c * B ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((hs x h).1 2).2 _)
    _ ≤ _ := hB.trans hM

end PowerMoment
