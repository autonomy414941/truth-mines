import TruthMines.Core.NumberTheory.Automorphic.Iwasawa
import TruthMines.Core.NumberTheory.Automorphic.LocalTopology

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Arith
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable (n : ℕ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)
local notation "jlast" => Fin.last n

/-- The support of the standard finite-place Schwartz row test. -/
def integralRowSet : Set (Fin (n + 1) → Fv) :=
  Set.univ.pi (fun _ => (Ov : Set Fv))

theorem integralRowSet_isOpen : IsOpen (integralRowSet v n) := by
  have h : integralRowSet v n =
      ⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → Fv => x j) ⁻¹' (Ov : Set Fv) := by
    ext x
    simp [integralRowSet]
  rw [h]
  exact isOpen_iInter_of_finite fun j => (Place.fin v).isOpen_subring.preimage (continuous_apply j)

theorem integralRowSet_isCompact : IsCompact (integralRowSet v n) :=
  isCompact_univ_pi fun _ => (Place.fin v).isCompact_subring (by simp)

/-- The actual last-row cutoff on the group used in the equal-rank integral. -/
abbrev lastRowIntegral (g : FinitePlaceGL (n + 1) v) : Prop :=
  ∀ j : Fin (n + 1), g jlast j ∈ Ov

private theorem entry_mem_of_mem_integral {k : FinitePlaceGL (n + 1) v}
    (hk : k ∈ finitePlaceIntegralSubgroup (n + 1) v) (i j : Fin (n + 1)) :
    k i j ∈ Ov := by
  obtain ⟨k₀, rfl⟩ := hk
  exact (k₀ i j).property

private theorem lastRowIntegral_mul (g k : FinitePlaceGL (n + 1) v)
    (hg : lastRowIntegral v n g) (hk : k ∈ finitePlaceIntegralSubgroup (n + 1) v) :
    lastRowIntegral v n (g * k) := by
  intro j
  change (∑ i : Fin (n + 1), g jlast i * k i j) ∈ Ov
  exact (Ov).sum_mem fun i _ => (Ov).mul_mem (hg i) (entry_mem_of_mem_integral v n hk i j)

theorem lastRowIntegral_mul_compact_iff (g k : FinitePlaceGL (n + 1) v)
    (hk : k ∈ finitePlaceIntegralSubgroup (n + 1) v) :
    lastRowIntegral v n (g * k) ↔ lastRowIntegral v n g := by
  refine ⟨fun h => ?_, fun h => lastRowIntegral_mul v n g k h hk⟩
  have hback := lastRowIntegral_mul v n (g * k) k⁻¹ h
    ((finitePlaceIntegralSubgroup (n + 1) v).inv_mem hk)
  simpa [mul_assoc] using hback

private theorem last_row_offdiag_of_upper {b : FinitePlaceGL (n + 1) v}
    (hb : b ∈ upperBorel (F := Fv) (n + 1)) {j : Fin (n + 1)} (hj : j ≠ jlast) :
    b jlast j = 0 := by
  have htri : (b : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv).IsUpperTriangular := hb.1
  exact htri (lt_of_le_of_ne (Fin.le_last j) hj)

theorem lastRowIntegral_upper_iff (b : FinitePlaceGL (n + 1) v)
    (hb : b ∈ upperBorel (F := Fv) (n + 1)) :
    lastRowIntegral v n b ↔ b jlast jlast ∈ Ov := by
  constructor
  · exact fun h => h jlast
  · intro h j
    by_cases hj : j = jlast
    · simpa [hj] using h
    · rw [last_row_offdiag_of_upper v n hb hj]
      exact (Ov).zero_mem

theorem lastRow_mul_left_upper_normalized
    (b g : FinitePlaceGL (n + 1) v)
    (hb : b ∈ upperBorel (F := Fv) (n + 1)) (hdiag : b jlast jlast = 1)
    (j : Fin (n + 1)) :
    (b * g) jlast j = g jlast j := by
  classical
  change (∑ i : Fin (n + 1), b jlast i * g i j) = g jlast j
  rw [Finset.sum_eq_single jlast]
  · rw [hdiag, one_mul]
  · intro i _ hi
    rw [last_row_offdiag_of_upper v n hb hi, zero_mul]
  · exact fun hm => (hm (Finset.mem_univ jlast)).elim

/-- The geometric cutoff on every genuine Iwasawa cell. -/
theorem finitePlace_iwasawa_lastRow_cutoff (g : FinitePlaceGL (n + 1) v) :
    ∃ b ∈ upperBorel (F := Fv) (n + 1),
      ∃ k ∈ finitePlaceIntegralSubgroup (n + 1) v,
        g = b * k ∧ (lastRowIntegral v n g ↔ b jlast jlast ∈ Ov) := by
  obtain ⟨b, hb, k, hk, hg⟩ := finitePlace_iwasawa (n + 1) v g
  refine ⟨b, hb, k, hk, hg, ?_⟩
  rw [hg, lastRowIntegral_mul_compact_iff v n b k hk]
  exact lastRowIntegral_upper_iff v n b hb

#print axioms integralRowSet_isCompact
#print axioms lastRow_mul_left_upper_normalized
#print axioms finitePlace_iwasawa_lastRow_cutoff

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
