module

public import TruthMines.PairedTrees.ComponentsFlow
public import TruthMines.PairedTrees.Realization
public import TruthMines.PairedTrees.Repetition

/-! Counting exceptional configurations. A single weighting can be
chosen after both matchings are known. A union bound over the finite
profiles replaces a union bound over complex coefficients. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]

variable (d : Population a b X Y)

/-- Configurations admitting simultaneous-component cancellation.
The weights may have arbitrary zero entries and may depend on the draw. -/
def exceptional : Finset d.Config :=
  univ.filter fun ω => ∃ (α : A → ℂ) (β : B → ℂ), α ≠ 0 ∧ β ≠ 0 ∧
    ∀ x, ∑ z ∈ d.component ω x, α (d.left z.1) * β (d.right z.2) = 0

def misses (N : Profile A B) : Finset d.Config :=
  univ.filter fun ω => ∃ α β F, d.Flux ω α β F ∧ test α β N ≠ 0

theorem misses_bound {n m L : ℕ} (N : Profile A B) {ρ : ℝ} (hp : ρ ^ 2 ≤ 1)
    (ht : ∀ l : Log T X Y, l.length + n ≤ L →
      Trial d.query (ρ ^ 2) (fun k => d.Detects k N) l n)
    (hl : m * n ≤ L) :
    ((d.misses N).card : ℝ) ≤ (1 - (ρ ^ 2) ^ n) ^ m * Fintype.card d.Config := by
  refine failure_bound (d.misses N) (fun k => d.Detects k N) (sq_nonneg _) hp ?_ ht hl
  intro l hg ω hw hω
  obtain ⟨α, β, F, hf, he⟩ := (mem_filter.mp hω).2
  exact he (hg ω hw α β F hf)

theorem union_bound {I : Type} [Fintype I] (W : I → Profile A B)
    (hw : ∀ α : A → ℂ, ∀ β : B → ℂ, α ≠ 0 → β ≠ 0 → ∃ k, test α β (W k) ≠ 0)
    {C : ℝ} (hc : ∀ k, ((d.misses (W k)).card : ℝ) ≤ C) :
    (d.exceptional.card : ℝ) ≤ Fintype.card I * C := by
  have hs : d.exceptional ⊆ univ.biUnion (fun k => d.misses (W k)) := by
    intro ω hω
    obtain ⟨α, β, ha, hb, hh⟩ := (mem_filter.mp hω).2
    obtain ⟨k, hk⟩ := hw α β ha hb
    obtain ⟨F, hf⟩ := flux_of_balance (d := d) (ω := ω) α β hh
    exact mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨mem_univ _, α, β, F, hf, hk⟩⟩
  have hcard := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ k, ((d.misses (W k)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _k : I, C := sum_le_sum fun k _ => hc k
    _ = _ := by simp

end Population

end TruthMines.PairedTrees
