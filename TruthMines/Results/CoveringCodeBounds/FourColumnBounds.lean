module

public import TruthMines.Results.CoveringCodeBounds.RoundedEquality
public import TruthMines.Results.CoveringCodeBounds.OrderSixSearch

/-!
# Exact values at alphabet sizes 16 and 20

At length four, equality in the rounded partition bound for either
alphabet requires a pair of orthogonal Latin squares of order six.
Replacing that impossible array by a 37-row covering array costs just
one extra word, which suffices in both cases.
-/

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds

/-- Each decimal digit gives one column, starting with the units digit.
Initial zeros are implicit. -/
private def sixRows : List ℕ :=
  [12, 50, 135, 224, 300, 401, 543,
   1000, 1114, 1245, 1322, 1433, 1551,
   2023, 2152, 2230, 2341, 2415, 2504,
   3031, 3140, 3202, 3313, 3454, 3525,
   4044, 4103, 4211, 4355, 4420, 4532,
   5005, 5121, 5253, 5334, 5442, 5510]

private def sixColumns (i : Fin 4) (r : Fin 37) : Fin 6 :=
  ⟨(sixRows[r.val]'(by exact r.isLt) / 10^i.val % 10) % 6, Nat.mod_lt _ (by decide)⟩

private def linearColumns (q : ℕ) (hq : 0 < q) (i : Fin 4) (r : Fin (q*q)) : Fin q :=
  let x := r.val % q
  let y := r.val / q
  let z := match i.val with
    | 0 => x
    | 1 => y
    | 2 => x+y
    | _ => x+2*y
  ⟨z % q, Nat.mod_lt _ hq⟩

set_option maxHeartbeats 4000000 in
theorem pair_array_six : HasPairArray 4 6 37 := by
  refine ⟨sixColumns,?_⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem pair_array_five : HasPairArray 4 5 25 := by
  refine ⟨linearColumns 5 (by decide),?_⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem pair_array_seven : HasPairArray 4 7 49 := by
  refine ⟨linearColumns 7 (by decide),?_⟩
  decide +kernel

/-- K₁₆(4,2) = 87, using groups of sizes 5, 5 and 6. -/
theorem covering_number_16_4_2 :
    HasCoveringBound 16 4 2 87 ∧ ¬ HasCoveringBound 16 4 2 86 := by
  refine ⟨covering_bound_of_pair_arrays (b := 2) (p := 1) rfl rfl pair_array_five
    (fun _ => pair_array_six), fun h => ?_⟩
  exact no_order_six ((arrays_of_rounded_bound (a := 5) (b := 2) (p := 1)
    (n := 4) (q := 16) (by decide) (by decide) rfl (by decide) rfl h).2 (by decide))

/-- K₂₀(4,2) = 135, using groups of sizes 6, 7 and 7. -/
theorem covering_number_20_4_2 :
    HasCoveringBound 20 4 2 135 ∧ ¬ HasCoveringBound 20 4 2 134 := by
  refine ⟨covering_bound_of_pair_arrays (b := 1) (p := 2) rfl rfl pair_array_six
    (fun _ => pair_array_seven), fun h => ?_⟩
  exact no_order_six (arrays_of_rounded_bound (a := 6) (b := 1) (p := 2)
    (n := 4) (q := 20) (by decide) (by decide) rfl (by decide) rfl h).1

theorem lower_17_4_2 : ¬ HasCoveringBound 17 4 2 97 := by
  intro h
  exact no_order_six ((arrays_of_rounded_bound (a := 5) (b := 1) (p := 2)
    (n := 4) (q := 17) (by decide) (by decide) rfl (by decide) rfl h).2 (by decide))

theorem lower_19_4_2 : ¬ HasCoveringBound 19 4 2 121 := by
  intro h
  exact no_order_six (arrays_of_rounded_bound (a := 6) (b := 2) (p := 1)
    (n := 4) (q := 19) (by decide) (by decide) rfl (by decide) rfl h).1

theorem lower_21_5_3 : ¬ HasCoveringBound 21 5 3 111 := by
  intro h
  obtain ⟨F,hF⟩ := (arrays_of_rounded_bound (a := 5) (b := 3) (p := 1)
    (n := 5) (q := 21) (by decide) (by decide) rfl (by decide) rfl h).2 (by decide)
  exact no_order_six ⟨fun i => F i.castSucc, fun i j ne =>
    hF _ _ (fun e => ne (Fin.castSucc_injective _ e))⟩

end TruthMines.Results.CoveringCodeBounds
