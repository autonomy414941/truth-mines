module

public import TruthMines.Results.UniformSquarefree.Collision

/-! # Controlling the prime factors of the density -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def Thin (f : ℤ[X]) (k D : ℕ) :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ D → rho f (p^k) ≤ (f.natDegree : ℝ) + 1

theorem thin {D : ℤ} {q f : ℤ[X]} {r : ℕ} (hr : 0 < r)
    (hD : Resultant q D) (hq : rat f ∣ rat q) : Thin f (r+1) (f.content * D).natAbs := by
  intro p hp hnp
  rw [rho_eq_card, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (cells_bound hp (r+1) f)
  intro n hn
  obtain ⟨a,j,ha,hna⟩ := covering hp (mem_filter.mp hn).2
  have he : j = r+1 := by
    have hu := ha.level
    by_contra h
    exact hnp (dense_cell hp hr hD hq (fun i hi => ha.all i
      (hi.of_dvd (pow_dvd_pow _ (show j ≤ r by omega)))))
  subst j
  have hn' := hna.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hn).1) ha.first
  rw [hn']
  exact (mem_cells hp).mpr ⟨_,ha⟩

end UniformSquarefree
