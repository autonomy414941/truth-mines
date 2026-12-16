import TruthMines.ExponentialRank.Geometry
import TruthMines.ExponentialRank.Counting

/-! A finite grid bound from geometric codimension, also after
extension of scalars. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset
noncomputable section

variable {F K Ω I J S O : Type} [Field F] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype I] [Fintype J] [Fintype S] [Fintype O] [Nonempty S]

theorem cone_bound {a : J → S → I} {T : O → J → F} {r : ℕ} (h : Codim a T r)
    (x : Ω → I → K) (hx : Function.Injective x)
    (hz : ∀ w o, value a (extend K T o) (x w) = 0) :
    Fintype.card Ω ≤ Fintype.card K ^ (Fintype.card I - r) *
      (Fintype.card S * r).choose r := by
  classical
  by_cases hr : r = 0
  · simpa [hr, Fintype.card_fun] using Fintype.card_le_of_injective x hx
  let L := Fin (Fintype.card I - r)
  let e : I ≃ Fin r ⊕ L := Fintype.equivOfCardEq (by
    simp [L, Nat.add_sub_of_le h.le_card])
  obtain ⟨E, _, _, _, b, hb⟩ := generic_section K h e (Fintype.card_fin r)
  have he : ∀ o, value a (extend E (extend K T) o) (coordinate E x) = 0 := by
    intro o
    funext w
    have hh := congrArg (algebraMap K E) (hz w o)
    simpa only [extend, value, coordinate, Finset.sum_apply, prod_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, map_sum, map_mul, map_prod, Pi.zero_apply] using hh
  have hs : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hp : 0 < Fintype.card (Fin r) := by simpa using Nat.pos_of_ne_zero hr
  simpa [L, ← hs] using section_count hs hp hb x hx he

end
end TruthMines.ExponentialRank
