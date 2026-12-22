import CasselsLocalCyclicNormIndexScratch
import CasselsRelativeLocalCharacterScratch

open CategoryTheory groupCohomology
open CasselsLocalCyclicNormIndexScratch CasselsRelativeLocalCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPadicCyclicH2SizeScratch

variable (p : ℕ) [Fact p.Prime]

/-- The genuine H² of a cyclic finite p-adic extension has order the
degree, using the native even comparison with the norm quotient. -/
theorem cyclic_padic_H2_size (K L : Type) [NormedField K] [NormedField L]
    [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
    [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] :
    Finite (relativeH2 K L) ∧ Nat.card (relativeH2 K L) = Module.finrank K L := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let m := relativeClassMul K L g hg
  let e := QuotientGroup.quotientKerEquivOfSurjective m (relativeClassMul_surjective K L g hg)
  have hker : m.ker = (Units.map (Algebra.norm K (S := L))).range := relativeClassMul_ker K L g hg
  have hn : Nat.card (relativeH2 K L) = Module.finrank K L := by
    change Nat.card (Multiplicative (relativeH2 K L)) = _
    calc
      _ = Nat.card (Kˣ ⧸ m.ker) := (Nat.card_congr e.toEquiv).symm
      _ = m.ker.index := m.ker.index_eq_card.symm
      _ = _ := hker.symm ▸ cyclic_norm_index_padic p K L
  exact ⟨Nat.finite_of_card_ne_zero (hn ▸ Module.finrank_pos.ne'),hn⟩

#print axioms cyclic_padic_H2_size

end CasselsPadicCyclicH2SizeScratch
