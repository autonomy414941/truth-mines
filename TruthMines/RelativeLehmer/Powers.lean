module

public import TruthMines.TotallyPadic.Basic

/-!
# Power layers of a relative orbit

Layers with different exponents are disjoint for nontorsion points.
A separate descent will ensure that there are no collisions within a layer.
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open TotallyPadic Core.NumberTheory.Arith Finset
open scoped Classical

variable {p : Nat.Primes} {x y z : A}

def Separated (p : Nat.Primes) (x : A) :=
  ∀ k : ℕ, Set.InjOn (fun y : A ↦ y^(p.val^k)) (conjugates p x)

lemma power_nt (hx : Nontorsion x) {a : ℕ} (ha : 0 < a) : Nontorsion (x^a) :=
  ⟨pow_ne_zero _ hx.1,fun j hj he ↦ hx.2 _ (Nat.mul_pos ha hj) (by rwa [pow_mul])⟩

lemma relative_aut (hy : y ∈ conjugates p x) :
    ∃ σ : A ≃ₐ[totallyPadic p] A, σ x = y := by
  have := IsGalois.tower_top_of_isGalois ℚ (totallyPadic p) A
  exact (mem_conjugates.mp hy).symm.exists_algEquiv

private lemma conjugate_nt (hx : Nontorsion x) (hy : y ∈ conjugates p x) : Nontorsion y := by
  obtain ⟨σ,rfl⟩ := relative_aut hy
  exact ⟨(map_ne_zero σ).mpr hx.1,fun j hj he ↦
    hx.2 j hj (σ.injective (by rw [map_pow,he,map_one]))⟩

private lemma separated_lt (hx : Nontorsion x) (hy : y ∈ conjugates p x)
    (hz : z ∈ conjugates p x) {i j : ℕ} (h : j < i) : y^(p.val^i) ≠ z^(p.val^j) := by
  have := IsGalois.tower_top_of_isGalois ℚ (totallyPadic p) A
  obtain ⟨σ,hσ⟩ := ((mem_conjugates.mp hz).symm.trans (mem_conjugates.mp hy)).exists_algEquiv
  intro he
  have hn := power_nt (conjugate_nt hx hy) (pow_pos p.property.pos j)
  apply power_notMem_of_one_lt p hn (one_lt_pow₀ p.property.one_lt (Nat.sub_pos_of_lt h).ne')
  rw [← pow_mul,← pow_add,Nat.add_sub_of_le h.le,he,← hσ,← map_pow]
  exact mem_conjugates.mpr (isConjRoot_of_algEquiv _ σ)

theorem layers_ne (hx : Nontorsion x) (hy : y ∈ conjugates p x)
    (hz : z ∈ conjugates p x) {i j : ℕ} (h : i ≠ j) : y^(p.val^i) ≠ z^(p.val^j) := by
  rcases h.lt_or_gt with h|h
  · exact (separated_lt hx hz hy h).symm
  · exact separated_lt hx hy hz h

end TruthMines.RelativeLehmer
