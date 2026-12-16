module

public import TruthMines.StanleyOscillation.Planes
public import TruthMines.StanleyPowers.Finite
import Mathlib.Basic.Finite.Prod

/-!
# Finite partitions of the quotient

The piece selected at a standard monomial is constant on its whole
space when the power is odd. At all powers finiteness also follows
directly by clamping all coordinates.
-/

@[expose] public section

namespace TruthMines.StanleyOscillation

open StanleyPowers StanleyDeficit AnalyticSpread V

private theorem finite_pieces (k : ℕ) (D : Set Exp) : (piece k '' D).Finite := by
  let L : Exp × Finset V → Space V := fun t => ⟨t.1,t.2⟩
  apply (((finite_box (W := V) (top k)).prod (Set.finite_univ (α := Finset V))).image L).subset
  rintro _ ⟨x, _, rfl⟩
  exact ⟨((piece k x).base, (piece k x).free), ⟨piece_bound k x, Set.mem_univ _⟩, rfl⟩

theorem odd_lower {k : ℕ} (hk : k%2 = 1) :
    ∃ P, Decomposes (ordinary ideal k)ᶜ P ∧ ∀ s ∈ P, 2 ≤ s.free.card := by
  classical
  let D := (ordinary ideal k)ᶜ
  let P := (finite_pieces k D).toFinset
  have mem (s) : s ∈ P ↔ ∃ x ∈ D, piece k x = s := Set.Finite.mem_toFinset _
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro s hs y hy
    obtain ⟨x,hx,rfl⟩ := (mem s).mp hs
    exact (piece_same hk hx hy).1
  · intro x hx
    refine ⟨_, ⟨(mem _).mpr ⟨x,hx,rfl⟩, piece_self k x⟩, ?_⟩
    rintro s ⟨hs,h⟩
    obtain ⟨y,hy,rfl⟩ := (mem s).mp hs
    exact (piece_same hk hy h).2.symm
  intro s hs
  obtain ⟨x,_,rfl⟩ := (mem s).mp hs
  exact piece_two _ _

theorem all_finite (k : ℕ) : ∃ P, Decomposes (ordinary ideal k)ᶜ P := by
  apply finite_spaces (M := top k)
  intro x
  have he : stem k (clamp (top k) x) = stem k x := by
    funext i
    cases i <;> simp [stem,clamp,vec]
  have hc : C (clamp (top k) x) = 0 ↔ C x = 0 := by
    simp only [C,clamp,top]
    omega
  rw [standard_iff, standard_iff, ← stem_quota k (clamp _ x), he, stem_quota]
  unfold extra
  rw [← stem_side k (clamp _ x), he, stem_side, hc]

end TruthMines.StanleyOscillation
