module

public import TruthMines.StanleyPowers.Slice
public import TruthMines.StanleyPowers.Depth
public import TruthMines.StanleyPowers.Finite

/-!
# Stanley's inequality can fail for every positive power

For any desired gap, a single nonzero proper monomial ideal over F₂
simultaneously violates the depth inequality for each positive ordinary
power and for the quotient by that power. The depth bounds use Koszul
strands in all variables. Both kinds of Stanley decompositions exist.
-/

@[expose] public section

namespace TruthMines.StanleyPowers

/-- An unbounded gap, uniform in the power, on both sides of the
ideal sequence. The variable set is the sum of W and two fresh sites. -/
theorem all_powers (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (I : Set (Vars W → ℕ)) (r : ℕ),
      I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧ r + 1 ≤ Fintype.card W ∧
      ∀ m : ℕ, 0 < m →
        IdealDepth (ordinary I m) (r + 1) ∧ QuotientDepth (ordinary I m) r ∧
        (∃ P, AnalyticSpread.Decomposes (ordinary I m) P) ∧
        (∃ Q, AnalyticSpread.Decomposes (ordinary I m)ᶜ Q) ∧
        (∀ P, AnalyticSpread.Decomposes (ordinary I m) P →
          ∃ p ∈ P, p.free.card + k < r + 1) ∧
        (∀ Q, AnalyticSpread.Decomposes (ordinary I m)ᶜ Q →
          ∃ q ∈ Q, q.free.card + k < r) := by
  obtain ⟨W, _, _, D, d, h₀, hu, hc, h, hI, hQ⟩ := simultaneous (k + 3)
  obtain ⟨P, hp⟩ := StanleyIdeal.decomposable hu
  obtain ⟨p, _, hs⟩ := hI P hp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : (0 : Vars W → ℕ) ∉ stairs D :=
    fun ht => stairs_zero h₀ (stairs_upper hu 0 ht _ (fun _ => Nat.zero_le _))
  refine ⟨W, inferInstance, inferInstance, stairs D, r, ⟨pack 0 2 0, .inl le_rfl⟩,
    hn, stairs_upper hu, hc, ?_⟩
  intro m hm
  have hi := powers_depth hu h hc m
  have he := clamp_power hu hm
  refine ⟨hi, quotient_depth hi hc, finite_spaces he,
    finite_spaces (L := (ordinary (stairs D) m)ᶜ) (M := 2 * m)
      (fun z => not_congr (he z)), ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  constructor
  · intro P hp
    obtain ⟨p, hmem, hl⟩ := slice_short (middle hu n) hI P hp
    exact ⟨_, hmem, hl.trans (Nat.lt_succ_self _)⟩
  exact slice_short (D := Dᶜ) (L := (ordinary (stairs D) (n+1))ᶜ) (a := 1) (b := 2*n+1)
    (fun x => not_congr (middle hu n x)) hQ

end TruthMines.StanleyPowers
