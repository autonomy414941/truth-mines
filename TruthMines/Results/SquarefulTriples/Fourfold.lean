module

public import TruthMines.Results.SquarefulTriples.Signs

/-!
# Comparing positive triples with all signed points

There are exactly four choices of signs off the axes, and at most
four points with a zero coordinate on any one conic.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {X : ℝ} {p : Coord}

def zeroes : Finset Coord := {⟨0,1,1⟩,⟨0,-1,1⟩,⟨1,0,1⟩,⟨-1,0,1⟩}

private lemma abs_one {a : ℕ} {x : ℤ} (h : a*x.natAbs^2 = 1) : x.natAbs = 1 := by
  apply Nat.eq_one_of_dvd_one
  exact (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) a).trans (dvd_of_eq h)

lemma mem_zeroes (hp : f.Valid p) (h : p.x = 0 ∨ p.y = 0) : p ∈ zeroes := by
  have hc := coprime_eval hp
  have he := eqn_eval.mpr hp.1
  have hz := hp.2.1
  simp only [zeroes,mem_insert,mem_singleton,Coord.ext_iff]
  rcases h with hx|hy
  · have h₁ : (f.eval p).1 = 0 := by simp [eval,hx]
    rw [h₁,Nat.coprime_zero_left] at hc
    rw [h₁,hc,zero_add] at he
    have := abs_one hc
    have := abs_one he.symm
    omega
  · have h₂ : (f.eval p).2.1 = 0 := by simp [eval,hy]
    rw [h₂,Nat.coprime_zero_right] at hc
    rw [h₂,hc,add_zero] at he
    have := abs_one hc
    have := abs_one he.symm
    omega

lemma four_le (f : Form) (X : ℝ) : #(f.fiber (X^4))*4 ≤ #(f.points X) := by
  have h : #(univ : Finset Signs) = 4 := by decide
  rw [show #(f.fiber (X^4))*4 = #(f.fiber (X^4) ×ˢ (univ : Finset Signs)) by rw [card_product,h]]
  apply card_le_card_of_injOn (fun w => lift w.1 w.2)
  · intro w hw
    exact lift_mem (mem_product.mp hw).1 _
  · rintro ⟨t,b⟩ hw ⟨t',b'⟩ hw' he
    obtain ⟨ht,_,h₁⟩ := mem_fiber.mp (mem_product.mp hw).1
    have h₂ := (mem_fiber.mp (mem_product.mp hw').1).2.2
    have hh := congrArg f.eval he
    change f.eval (lift t b) = f.eval (lift t' b') at hh
    rw [← h₁,eval_lift,h₁,← h₂,eval_lift] at hh
    change t = t' at hh
    subst t'
    obtain ⟨hx,hy,_⟩ := Coord.mk.inj he
    exact Prod.ext rfl (Prod.ext (signed_inj (root_pos ht.1.1) hx)
      (signed_inj (root_pos ht.1.2.1) hy))

lemma le_four (hf : f.Reduced) (X : ℝ) : #(f.points X) ≤ #(f.fiber (X^4))*4 + 4 := by
  let s := f.fiber (X^4) ×ˢ (univ : Finset Signs)
  have he : f.points X ⊆ s.image (fun w => lift w.1 w.2) ∪ zeroes := by
    intro p hp
    have hv := (f.mem_points.mp hp).1
    by_cases h : p.x = 0 ∨ p.y = 0
    · exact mem_union_right _ (mem_zeroes hv h)
    obtain ⟨hx,hy⟩ := not_or.mp h
    exact mem_union_left _ (mem_image.mpr ⟨(f.eval p,decide (p.x < 0),decide (p.y < 0)),
      mem_product.mpr ⟨eval_mem hf hp hx hy,mem_univ _⟩,lift_eval hf hv.2.1 hx hy⟩)
  have h := (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    card_image_le _))
  rwa [show #zeroes = 4 by decide,show #s = #(f.fiber (X^4))*4 by
    unfold s; rw [card_product,show #(univ : Finset Signs) = 4 by decide]] at h

end SquarefulTriples.Form
