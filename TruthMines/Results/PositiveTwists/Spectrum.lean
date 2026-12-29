module

public import TruthMines.Results.PositiveTwists.Reciprocal

/-! # The parameters, determinant and exact characteristic polynomial -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex Polynomial
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

def spectrum (hb : 7 ≤ b) (c : Box b) : Multiset ℂ :=
  (Finset.univ : Finset (Fin (2*b))).val.map (entry hb c)

@[simp] theorem spectrum_card (hb : 7 ≤ b) (c : Box b) :
    (spectrum hb c).card = 2*b := by simp [spectrum]

theorem spectrum_nodup (hb : 7 ≤ b) (c : Box b) : (spectrum hb c).Nodup :=
  Multiset.Nodup.map (entry_inj hb c) Finset.univ.nodup

theorem spectrum_unit (hb : 7 ≤ b) (c : Box b) (z : ℂ) (hz : z ∈ spectrum hb c) :
    ‖z‖ = 1 := by
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hz
  exact entry_unit hb c j

theorem spectrum_roots (hb : 7 ≤ b) (c : Box b) : spectrum hb c = (poly c).roots := by
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (spectrum_nodup hb c)]
    intro z hz
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots (monic hb c).ne_zero).mpr (eval_entry hb c j)
  · rw [spectrum_card, ← deg hb c]
    exact card_roots' _

theorem root_eval (hb : 7 ≤ b) (c : Box b) (z : ℂ) :
    z ∈ spectrum hb c ↔ (poly c).eval z = 0 := by
  rw [spectrum_roots, mem_roots (monic hb c).ne_zero]
  rfl

theorem charpoly (hb : 7 ≤ b) (c : Box b) :
    ((spectrum hb c).map fun z => X - C z).prod = poly c := by
  have hh : (poly c).roots.card = (poly c).natDegree := by
    rw [← spectrum_roots hb c, spectrum_card, deg hb]
  simpa only [spectrum_roots, (monic hb c).leadingCoeff, map_one, one_mul]
    using C_leadingCoeff_mul_prod_multiset_X_sub_C hh

theorem product_eval (hb : 7 ≤ b) (c : Box b) (z : ℂ) :
    (poly c).eval z = ∏ j, (z - entry hb c j) := by
  rw [← charpoly hb, spectrum, Multiset.map_map, ← Finset.prod_eq_multiset_prod, eval_prod]
  simp

theorem closed_conj (hb : 7 ≤ b) (c : Box b) :
    (spectrum hb c).map conj = spectrum hb c := by
  apply Multiset.eq_of_le_of_card_le _ (by rw [Multiset.card_map])
  rw [Multiset.le_iff_subset (Multiset.Nodup.map (starRingEnd ℂ).injective (spectrum_nodup hb c))]
  intro z hz
  obtain ⟨z,hzz,rfl⟩ := Multiset.mem_map.mp hz
  rw [root_eval, value_conj, (root_eval hb c z).mp hzz, map_zero]

theorem determinant (hb : 7 ≤ b) (c : Box b) : (spectrum hb c).prod = 1 := by
  have he : ((spectrum hb c).map Neg.neg).prod = 1 := by
    have hh := bottom_coeff hb c
    rw [coeff_zero_eq_eval_zero, ← charpoly hb, eval_multiset_prod, Multiset.map_map] at hh
    simpa [Function.comp_def] using hh
  rw [Multiset.prod_map_neg, spectrum_card, pow_mul, neg_sq, one_pow, one_pow, one_mul] at he
  exact he

end Local

end TruthMines.Results.PositiveTwists
