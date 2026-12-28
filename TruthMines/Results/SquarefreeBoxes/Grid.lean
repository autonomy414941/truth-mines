module

public import TruthMines.Results.SquarefreeBoxes.Generic
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Sampling inside a fibre outside one fixed exceptional polynomial

Specialize the vertical variables at a single point where the exceptional
polynomial does not vanish. This detects a proper exceptional locus in
the base. On every other fibre we can avoid the exceptional set using
any sufficiently large finite grid.
-/

@[expose] public section

open Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {α β τ ι : Type}

lemma on_grid [Finite α] (p : MvPolynomial α ℚ) (hp : p ≠ 0)
    (s : Finset ℕ) (hs : p.totalDegree < #s) :
    ∃ x : α → ℕ, (∀ i, x i ∈ s) ∧ aeval (point x) p ≠ 0 := by
  classical
  by_contra! h
  apply hp
  let f : ℕ → ℚ := Nat.cast
  apply eq_zero_of_eval_zero_at_prod_finset p (fun _ => s.image f)
  · intro j
    rw [card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
    exact (degreeOf_le_totalDegree p j).trans_lt hs
  · intro z hz
    choose x hx he using fun i => mem_image.mp (hz i)
    have h' := h x hx
    rw [aeval_eq_eval, show point x = z from funext he] at h'
    exact h'

lemma nonzero_grid [Finite α] {p : MvPolynomial α ℚ} (hp : p ≠ 0) :
    ∃ x : α → ℕ, aeval (point x) p ≠ 0 := by
  obtain ⟨x, _, hx⟩ := on_grid p hp (range (p.totalDegree + 1)) (by simp)
  exact ⟨x, hx⟩

lemma degree_bound (p : MvPolynomial α ℚ) :
    ∃ d : ℕ, ∀ f : α → MvPolynomial β ℚ, (∀ i, (f i).totalDegree ≤ 1) →
    (aeval f p).totalDegree ≤ d := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun f _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e, fun f hf => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hd f hf) (he f hf))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d + 1, fun f hf => ?_⟩
    rw [map_mul, aeval_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd f hf) (hf i))

def arrange {R : Type} (t : τ → R) (y : Option ι → R) : Option τ ⊕ ι → R
  | .inl none => y none
  | .inl (some i) => t i
  | .inr j => y (some j)

lemma eval_arrange {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (p : MvPolynomial (Option τ ⊕ ι) ℚ) (t : τ → R) (y : Option ι → R)
    (φ : R →ₐ[ℚ] S) :
    φ (aeval (arrange t y) p) = aeval (arrange (φ ∘ t) (φ ∘ y)) p := by
  change (φ.comp (aeval (arrange t y))) p = _
  rw [comp_aeval]
  congr 2
  funext j
  rcases j with (_ | i) | j <;> rfl

variable [Fintype τ] [Fintype ι]

theorem grid_fibres {p : MvPolynomial (Option τ ⊕ ι) ℚ} (hp : p ≠ 0) :
    ∃ (q : MvPolynomial τ ℚ) (d : ℕ), q ≠ 0 ∧
    ∀ (t : τ → ℕ), aeval (point t) q ≠ 0 → ∀ s : Finset ℕ, d < #s →
      ∃ y : Option ι → ℕ, (∀ i, y i ∈ s) ∧ aeval (point (arrange t y)) p ≠ 0 := by
  obtain ⟨x,hx⟩ := nonzero_grid hp
  let y : Option ι → ℚ := fun i => point x (i.elim (.inl none) Sum.inr)
  let q : MvPolynomial τ ℚ := aeval (arrange X (C ∘ y)) p
  let u (t : τ → ℕ) : MvPolynomial (Option ι) ℚ := aeval (arrange (C ∘ point t) X) p
  have he (t : τ → ℕ) : aeval (point t) q = aeval (arrange (point t) y) p := by
    unfold q
    rw [eval_arrange]
    simp [Function.comp_def]
  obtain ⟨d,hd⟩ := degree_bound (β := Option ι) p
  refine ⟨q,d,?_,?_⟩
  · intro h
    let t (j : τ) := x (.inl (some j))
    apply hx
    have hh : arrange (point t) y = point x := by
      funext j
      rcases j with (_ | i) | j <;> rfl
    rw [← hh, ← he, h, map_zero]
  · intro t ht s hs
    have hu (w : Option ι → ℚ) :
        aeval w (u t) = aeval (arrange (point t) w) p := by
      unfold u
      rw [eval_arrange]
      simp [Function.comp_def]
    have hn : u t ≠ 0 := fun h => ht (by rw [he, ← hu, h, map_zero])
    have hdeg : (u t).totalDegree ≤ d := by
      apply hd
      rintro ((_ | i) | j) <;> simp [arrange]
    obtain ⟨w, hw, hw'⟩ := on_grid _ hn s (hdeg.trans_lt hs)
    refine ⟨w, hw, ?_⟩
    rw [hu] at hw'
    have h' : point (arrange t w) = arrange (point t) (point w) := by
      funext i
      rcases i with (_ | i) | j <;> rfl
    rwa [h']

end SquarefreeBoxes
