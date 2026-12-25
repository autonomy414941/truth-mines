module

public import TruthMines.Results.CyclicDifferenceSets.Certificate
public import TruthMines.Results.CyclicDifferenceSets.Statement

/-!
# Cyclic difference set exclusions (proofs)

Kernel-checked certificate validity and parameter summary theorems for the 2,225 arithmetic
witnesses defined in `Statement/Certificates.lean`.
-/

@[expose] public section

namespace TruthMines.Results.CyclicDifferenceSets

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem below100000_valid : below100000.all Certificate.valid = true := by decide +kernel
theorem from100000To199999_valid : from100000To199999.all Certificate.valid = true := by decide +kernel
theorem from200000To299999_valid : from200000To299999.all Certificate.valid = true := by decide +kernel
theorem from300000To399999_valid : from300000To399999.all Certificate.valid = true := by decide +kernel
theorem from400000To499999_valid : from400000To499999.all Certificate.valid = true := by decide +kernel
theorem from500000To599999_valid : from500000To599999.all Certificate.valid = true := by decide +kernel
theorem from600000To699999_valid : from600000To699999.all Certificate.valid = true := by decide +kernel
theorem from700000To749999_valid : from700000To749999.all Certificate.valid = true := by decide +kernel

theorem certificates_valid : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_append,
    below100000_valid,
    from100000To199999_valid,
    from200000To299999_valid,
    from300000To399999_valid,
    from400000To499999_valid,
    from500000To599999_valid,
    from600000To699999_valid,
    from700000To749999_valid, Bool.and_true]

theorem no_cyclic_difference_set_aux {v k l : ℕ} (hm : (v, k, l) ∈ parameters) :
    ¬ ∃ D : Finset (ZMod v), IsDifferenceSet D k l := by
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact c.sound (List.all_eq_true.mp certificates_valid c hc)

theorem no_cyclic_3991_aux : ¬ ∃ D : Finset (ZMod 3991), IsDifferenceSet D 1330 443 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_5317_aux : ¬ ∃ D : Finset (ZMod 5317), IsDifferenceSet D 1329 332 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_6231_aux : ¬ ∃ D : Finset (ZMod 6231), IsDifferenceSet D 1246 249 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_6245_aux : ¬ ∃ D : Finset (ZMod 6245), IsDifferenceSet D 1561 390 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_6559_aux : ¬ ∃ D : Finset (ZMod 6559), IsDifferenceSet D 1093 182 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_6799_aux : ¬ ∃ D : Finset (ZMod 6799), IsDifferenceSet D 2266 755 :=
  no_cyclic_difference_set_aux (by decide +kernel)

theorem no_cyclic_10587_aux : ¬ ∃ D : Finset (ZMod 10587), IsDifferenceSet D 5293 2646 :=
  no_cyclic_difference_set_aux (by decide +kernel)

private def increasing (prev : ℕ) : List ℕ → Bool
  | [] => true
  | a :: xs => decide (prev < a) && increasing a xs

private lemma increasing_nodup (xs : List ℕ) (prev : ℕ) (h : increasing prev xs = true) :
    (∀ x ∈ xs, prev < x) ∧ xs.Nodup := by
  induction xs generalizing prev with
  | nil => simp
  | cons a xs ih =>
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hall, hnd⟩ := ih a h.2
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => (lt_irrefl a) (hall _ hm), hnd⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans (hall _ hx)

theorem parameters_nodup_aux : parameters.Nodup := by
  let code := fun p : ℕ × ℕ × ℕ => (p.1 * 1000000 + p.2.1) * 1000000 + p.2.2
  apply List.Nodup.of_map code
  exact (increasing_nodup _ 0 (by decide +kernel)).2

theorem parameters_length_aux : parameters.length = 2225 := by decide +kernel
theorem hadamard_length_aux : hadamardParameters.length = 1015 := by decide +kernel
theorem hadamard_below_length_aux :
    (hadamardParameters.filter fun p => p.1 < 100000).length = 154 := by decide +kernel
theorem gap_count_aux : (certificates.filter Certificate.gap).length = 1999 := by decide +kernel
theorem higher_gap_count_aux :
    (certificates.filter fun c => c.gap && 0 < c.b).length = 543 := by decide +kernel
theorem parity_count_aux :
    (certificates.filter fun c => !c.gap && c.parityGap).length = 24 := by decide +kernel
theorem spacing_count_aux :
    (certificates.filter fun c => !c.gap && !c.parityGap && c.spacingGap).length = 202 := by
  decide +kernel
theorem orbit_count_comparison_aux : certificates.all admitsOrbitCounts = true := by decide +kernel
theorem admissible_parameters_aux :
    (parameters.all fun p => decide (2 < p.2.1 ∧ 2*p.2.1 < p.1 ∧ p.1 < 750000 ∧
      2 < p.2.1 - p.2.2 ∧ p.2.1 * (p.2.1-1) = p.2.2 * (p.1-1))) = true := by decide +kernel

end TruthMines.Results.CyclicDifferenceSets
