import TruthMines.MulticolorRamsey.FourVertexEngine

/-!
# Sub-Bound Reductions, Color-Collapse Automation, and Literature Hypothesis Bundles

This module provides:
* `ramseyUpperBound_of_colorCollapse`: a single decidable reduction theorem deducing
  `RamseyUpperBound t B` from any canonical lower-color bound `RamseyUpperBound s B` under
  arbitrary color permutations, elimination of threshold-`2` colors, and clique-size monotonicity;
* recurrence derivations from smaller Ramsey bounds of intermediate sub-bounds (`R(3, 4, 4) ≤ 77`,
  `R(3, 3, 3, 4) ≤ 154`, `R(3, 3, 3, 4) ≤ 149`, and `R(3, 3, 3, 5) ≤ 318`);
* structured hypothesis records `SurveyRamseyHypotheses` (bounds catalogued in Radziszowski DS1, revision 18) and `FrontierRamseyHypotheses` (additional computational bounds).
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

open scoped BigOperators

/-- Boolean check that `φ : Fin r → Option (Fin m)` witnesses a valid color-collapse reduction
from `RamseyUpperBound s B` to `RamseyUpperBound t B`. -/
def checkColorCollapse {r m : ℕ} (t : Fin r → ℕ) (s : Fin m → ℕ) (B : ℕ)
    (φ : Fin r → Option (Fin m)) : Bool :=
  Nat.ble 1 B &&
  (((List.finRange r).any fun i => Nat.ble (t i) 1) ||
   (Nat.ble 1 m &&
    ((List.finRange r).all fun i =>
      match φ i with
      | none => Nat.ble (t i) 2
      | some j => Nat.ble (t i) (s j)) &&
    ((List.finRange r).all fun i₁ =>
      (List.finRange r).all fun i₂ =>
        decide (i₁ = i₂) ||
        match φ i₁, φ i₂ with
        | some j₁, some j₂ => !decide (j₁ = j₂)
        | _, _ => true) &&
    ((List.finRange m).all fun j =>
      (List.finRange r).any fun i => decide (φ i = some j))))

/-- Decidable reduction from a canonical lower-color bound `RamseyUpperBound s B` to
`RamseyUpperBound t B` via `checkColorCollapse`. -/
theorem ramseyUpperBound_of_colorCollapse {r m B : ℕ} {t : Fin r → ℕ} {s : Fin m → ℕ}
    (φ : Fin r → Option (Fin m))
    (hcheck : checkColorCollapse t s B φ = true)
    (hCanon : RamseyUpperBound s B) :
    RamseyUpperBound t B := by
  unfold checkColorCollapse at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true,
    List.all_eq_true, List.mem_finRange, true_and] at hcheck
  rcases hcheck with ⟨hBpos, ⟨i₀, hi₀⟩ | ⟨⟨⟨hmPos, hBound⟩, hInj⟩, hSurj⟩⟩
  · exact ramseyUpperBound_of_le_one i₀ hi₀ hBpos
  · by_cases hexLeOne : ∃ i : Fin r, t i ≤ 1
    · obtain ⟨i, hi⟩ := hexLeOne
      exact ramseyUpperBound_of_le_one i hi hBpos
    · push Not at hexLeOne
      intro c hsym
      by_cases hexNone : ∃ u v : Fin B, u ≠ v ∧ φ (c u v) = none
      · obtain ⟨u, v, huv, hnone⟩ := hexNone
        have hle₂ : t (c u v) ≤ 2 := by
          have hb := hBound (c u v) trivial
          rw [hnone] at hb
          exact Nat.ble_eq.mp hb
        have hgt₁ : 1 < t (c u v) := hexLeOne (c u v)
        have heq₂ : t (c u v) = 2 := by omega
        refine ⟨c u v, {u, v}, ?_, ?_⟩
        · rw [Finset.card_pair huv, heq₂]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · rfl
          · exact hsym x y
          · exact (hxy rfl).elim
      · push Not at hexNone
        let dflt : Fin m := ⟨0, hmPos⟩
        let c' : Fin B → Fin B → Fin m := fun u v => (φ (c u v)).getD dflt
        have hsym' : IsSymmetricColoring c' := fun u v => by simp [c', hsym u v]
        obtain ⟨j, S, hScard, hSmono⟩ := hCanon c' hsym'
        obtain ⟨i, hi_eq⟩ := hSurj j trivial
        have hi_eq' : φ i = some j := of_decide_eq_true hi_eq
        have hti_le : t i ≤ S.card := by
          have hb := hBound i trivial
          rw [hi_eq'] at hb
          rw [hScard]
          exact Nat.ble_eq.mp hb
        obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hti_le
        refine ⟨i, T, hTcard, ?_⟩
        intro u hu v hv huv
        have hne_none : φ (c u v) ≠ none := hexNone u v huv
        cases hφ : φ (c u v) with
        | none => exact (hne_none hφ).elim
        | some j' =>
          have hj'_eq : j' = j := by
            have hm := hSmono u (hTS hu) v (hTS hv) huv
            simp only [c', hφ, Option.getD_some] at hm
            exact hm
          subst hj'_eq
          have hinj := hInj (c u v) trivial i trivial
          rcases hinj with hsame | hdiff
          · exact of_decide_eq_true hsame
          · simp only [hφ, hi_eq', decide_true, Bool.not_true] at hdiff
            exact Bool.noConfusion hdiff

/-- Trivial threshold-`1` reduction when `t i ≤ 1` for at least one color `i` and `1 ≤ B`. -/
theorem ramseyUpperBound_of_any_le_one {r B : ℕ} {t : Fin r → ℕ}
    (hcheck : (Nat.ble 1 B && (List.finRange r).any (fun i => Nat.ble (t i) 1)) = true) :
    RamseyUpperBound t B := by
  simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, List.mem_finRange, true_and] at hcheck
  rcases hcheck with ⟨hB, i, hi⟩
  exact ramseyUpperBound_of_le_one i hi hB

/-! ## Bounds derived by recurrence -/

/-- `R(3, 4, 4) ≤ 77` follows by neighborhood recurrence from `R(3, 3, 4) ≤ 30` and
the unconditional `R(4, 4) ≤ 18`. -/
theorem ramsey_three_four_four_from_thirty
    (hThirty : RamseyUpperBound ![3, 3, 4] 30) :
    RamseyUpperBound ![3, 4, 4] 77 := by
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 3, ![18, 30, 30] i) - 3 ≤ 77) ?_
  refine ramseyUpperBound_recurrence (r := 3) (by decide) (t := ![3, 4, 4]) (B := ![18, 30, 30])
    ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1] (by decide)
      ramsey_two_four_cliques
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 2, some 1] (by decide) hThirty

/-- `R(3, 3, 3, 4) ≤ 154` follows from `R(3, 3, 4) ≤ 30` alone (using the unconditional
elementary `R(3, 3, 3, 3) ≤ 66`). -/
theorem ramsey_triple_triangle_four_from_thirty
    (hThirty : RamseyUpperBound ![3, 3, 4] 30) :
    RamseyUpperBound ![3, 3, 3, 4] 154 := by
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![30, 30, 30, 66] i) - 4 ≤ 154) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![3, 3, 3, 4])
    (B := ![30, 30, 30, 66]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide)
      ramsey_four_triangles_elementary

/-- `R(3, 3, 3, 4) ≤ 149` follows by parity handshake (`149` is odd, `30` is even) from
`R(3, 3, 4) ≤ 30` and `R(3, 3, 3, 3) ≤ 62` (Fettes–Kramer–Radziszowski 2004). -/
theorem ramsey_triple_triangle_four_survey
    (hThirty : RamseyUpperBound ![3, 3, 4] 30)
    (hSixtyTwo : RamseyUpperBound ![3, 3, 3, 3] 62) :
    RamseyUpperBound ![3, 3, 3, 4] 149 := by
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 1 + (∑ i : Fin 4, ![30, 30, 30, 62] i) - 4 ≤ 149) ?_
  refine ramseyUpperBound_parity_recurrence (r := 4) (t := ![3, 3, 3, 4])
    (B := ![30, 30, 30, 62]) ?_ (fun i => by fin_cases i <;> decide) 0 (by decide) (by decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2] (by decide) hThirty
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hSixtyTwo

/-- `R(3, 3, 3, 5) ≤ 318` follows by recurrence from `R(3, 3, 5) ≤ 57` and `R(3, 3, 3, 4) ≤ 149`. -/
theorem ramsey_triple_triangle_five_survey
    (hFiftySeven : RamseyUpperBound ![3, 3, 5] 57)
    (hOneFourNine : RamseyUpperBound ![3, 3, 3, 4] 149) :
    RamseyUpperBound ![3, 3, 3, 5] 318 := by
  refine ramseyUpperBound_congr (fun _ => rfl)
    (by decide : 2 + (∑ i : Fin 4, ![57, 57, 57, 149] i) - 4 ≤ 318) ?_
  refine ramseyUpperBound_recurrence (r := 4) (by decide) (t := ![3, 3, 3, 5])
    (B := ![57, 57, 57, 149]) ?_ (fun i => by fin_cases i <;> decide)
  intro i; fin_cases i
  · exact ramseyUpperBound_of_colorCollapse ![none, some 0, some 1, some 2] (by decide) hFiftySeven
  · exact ramseyUpperBound_of_colorCollapse ![some 0, none, some 1, some 2] (by decide) hFiftySeven
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, none, some 2] (by decide) hFiftySeven
  · exact ramseyUpperBound_of_colorCollapse ![some 0, some 1, some 2, some 3] (by decide) hOneFourNine

/-! ## Literature Input Hypothesis Bundles -/

/-- Bounds listed in DS1 revision 18 or obtained by recurrence from its entries.
The hypotheses at `(5,6)` and `(6,6)` use Table Ib, which includes unpublished computations. -/
structure SurveyRamseyHypotheses : Prop where
  twoColorThreeSix : RamseyUpperBound ![3, 6] 18
  twoColorFourFive : RamseyUpperBound ![4, 5] 25
  twoColorFourSix : RamseyUpperBound ![4, 6] 41
  twoColorFiveFive : RamseyUpperBound ![5, 5] 46
  twoColorFiveSix : RamseyUpperBound ![5, 6] 85
  twoColorSixSix : RamseyUpperBound ![6, 6] 160
  threeColorThreeThreeFour : RamseyUpperBound ![3, 3, 4] 30
  threeColorThreeThreeFive : RamseyUpperBound ![3, 3, 5] 57
  threeColorThreeThreeSix : RamseyUpperBound ![3, 3, 6] 91
  threeColorThreeFourFive : RamseyUpperBound ![3, 4, 5] 157
  threeColorFourFourFour : RamseyUpperBound ![4, 4, 4] 229
  fourColorAllTriangles : RamseyUpperBound ![3, 3, 3, 3] 62
  fiveColorFourTrianglesFour : RamseyUpperBound ![3, 3, 3, 3, 4] 900

/-- Literature inputs for the stronger certificate bounds. These include DS1 Table Ib,
Tatarević's four-color triangle bound, Dauth's three-color bounds, and Mouhib's `R(4,4,5) ≤ 471`. -/
structure FrontierRamseyHypotheses : Prop where
  twoColorThreeSix : RamseyUpperBound ![3, 6] 18
  twoColorFourFive : RamseyUpperBound ![4, 5] 25
  twoColorFourSix : RamseyUpperBound ![4, 6] 40
  twoColorFiveFive : RamseyUpperBound ![5, 5] 46
  twoColorSixSix : RamseyUpperBound ![6, 6] 160
  threeColorThreeThreeFour : RamseyUpperBound ![3, 3, 4] 30
  threeColorThreeThreeFive : RamseyUpperBound ![3, 3, 5] 57
  threeColorThreeThreeSix : RamseyUpperBound ![3, 3, 6] 86
  threeColorThreeFourFour : RamseyUpperBound ![3, 4, 4] 73
  threeColorThreeFourFive : RamseyUpperBound ![3, 4, 5] 137
  threeColorThreeFourSix : RamseyUpperBound ![3, 4, 6] 245
  threeColorThreeFiveFive : RamseyUpperBound ![3, 5, 5] 316
  threeColorThreeFiveSix : RamseyUpperBound ![3, 5, 6] 619
  threeColorFourFourFour : RamseyUpperBound ![4, 4, 4] 198
  threeColorFourFourFive : RamseyUpperBound ![4, 4, 5] 471
  fourColorAllTriangles : RamseyUpperBound ![3, 3, 3, 3] 60

end TruthMines.MulticolorRamsey
