module

public import TruthMines.Results.PowerMoment.Colors

/-! # Combining the residue conditions by the squarefree product -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def simple (n : ℕ) := n.primeFactors.filter fun p => ¬ p^2 ∣ n
def good (n : ℕ) := ∏ p ∈ simple n, p
abbrev Color (n : ℕ) := ↥(simple n) → Bool

lemma good_pos (n : ℕ) : 0 < good n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

lemma good_dvd {n : ℕ} {u : ℤ}
    (h : ∀ p ∈ simple n, (p:ℤ) ∣ u) : good n ∣ u.natAbs := by
  by_cases hu : u.natAbs = 0
  · rw [hu]
    exact dvd_zero _
  have sub : simple n ⊆ u.natAbs.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      Int.natCast_dvd.mp (h p hp),hu⟩
  exact (prod_dvd_prod_of_subset _ _ (fun n => n) sub).trans (Nat.prod_primeFactors_dvd _)

lemma color_count (n : ℕ) : Fintype.card (Color n) ≤ 2 ^ #n.primeFactors := by
  simp only [Color,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (card_filter_le _ _)

lemma colors (a b c : ℕ) :
    ∃ f : Triple → Color (a*b*c), ∀ x y z,
      Conic a b c x → Conic a b c y → Conic a b c z →
      f x = f y → f x = f z → good (a*b*c) ∣ (vol x y z).natAbs := by
  have aux (p : ↥(simple (a*b*c))) :
      ∃ f : Triple → Bool, ∀ x y z,
        Conic a b c x → Conic a b c y → Conic a b c z →
        f x = f y → f x = f z → (p.val:ℤ) ∣ vol x y z := by
    obtain ⟨hp,hh⟩ := mem_filter.mp p.property
    have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    exact at_prime (Nat.dvd_of_mem_primeFactors hp) hh
  choose f hf using aux
  exact ⟨fun x p => f p x,fun x y z hx hy hz h h' =>
    good_dvd fun p hp => hf ⟨p,hp⟩ x y z hx hy hz
      (congrFun h ⟨p,hp⟩) (congrFun h' ⟨p,hp⟩)⟩

end PowerMoment
