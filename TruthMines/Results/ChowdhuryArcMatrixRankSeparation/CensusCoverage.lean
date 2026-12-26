module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.OrbitData9

/-! # Exhaustive coverage of the normalized nine-element frames

The first free column partitions the search. Branches with first coordinate at
least six are empty by strict monotonicity, and each remaining branch matches
the corresponding block of `orbits9Blocks`.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private def remaining (p : List K9Point) : List (List K9Point) :=
  (extend p).flatMap fun q => (extend q).flatMap extend

private def pairGoodFast (p x : K9Point) : Bool :=
  (p.1.val < x.1.val) && (p.2.val != x.2.val) &&
    (mulCode9Nat p.1.val x.2.val != mulCode9Nat x.1.val p.2.val)

private def tripleGoodFast (p q x : K9Point) : Bool :=
  if p.1.val < q.1.val then
    mulCode9Nat (subCode9Nat q.1.val p.1.val) (subCode9Nat x.2.val p.2.val) !=
      mulCode9Nat (subCode9Nat x.1.val p.1.val) (subCode9Nat q.2.val p.2.val)
  else true

private def acceptsFast (L : List K9Point) (x : K9Point) : Bool :=
  (x.2.val != 0) && L.all (fun p => pairGoodFast p x && L.all (fun q => tripleGoodFast p q x))

private theorem pairGoodFast_eq (p x : K9Point) : pairGoodFast p x = pairGood p x := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairGoodFast, pairGood, mulCode9, mulCode9Nat, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, Fin.lt_def, ne_eq, Fin.ext_iff, and_assoc]

private theorem tripleGoodFast_eq (p q x : K9Point) : tripleGoodFast p q x = tripleGood p q x := by
  apply Bool.eq_iff_iff.mpr
  simp only [tripleGoodFast, tripleGood, mulCode9, subCode9, mulCode9Nat, subCode9Nat,
    Fin.lt_def]
  split_ifs <;> simp [bne_iff_ne, Fin.ext_iff]

private theorem acceptsFast_eq (L : List K9Point) (x : K9Point) : acceptsFast L x = accepts L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsFast, accepts, pairGoodFast_eq, tripleGoodFast_eq, Bool.and_eq_true,
    bne_iff_ne, decide_eq_true_eq, ne_eq, Fin.ext_iff]
  rfl

private def rangeFin9 (lo hi : ℕ) : List (Fin 9) :=
  (List.finRange 9).filter (fun i => decide (lo < i.val ∧ i.val ≤ hi))

private def nzFin9 : List (Fin 9) := [1, 2, 3, 4, 5, 6, 7, 8]

private def extendFast (lo hi : ℕ) (L : List K9Point) : List (List K9Point) :=
  (rangeFin9 lo hi).flatMap fun i => nzFin9.filterMap fun j =>
    if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none

private theorem accepts_fst_gt {L : List K9Point} {p x : K9Point} (hp : p ∈ L)
    (hacc : accepts L x = true) : p.1.val < x.1.val := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true] at hacc
  have hpg := (hacc.2 p hp).1
  simp only [pairGood, decide_eq_true_eq] at hpg
  exact hpg.1

private theorem extend_eq_nil_of_ge {L : List K9Point} {p : K9Point} (hp : p ∈ L)
    (h8 : 8 ≤ p.1.val) : extend L = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro L' hL'
  simp only [extend, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hL'
  obtain ⟨i, j, hj⟩ := hL'
  split at hj
  next hacc =>
    have hlt := accepts_fst_gt hp hacc
    omega
  next => cases hj

private theorem mem_extend_exists_gt {L L' : List K9Point} {p : K9Point} (hp : p ∈ L)
    (hL' : L' ∈ extend L) : ∃ q ∈ L', p.1.val + 1 ≤ q.1.val := by
  simp only [extend, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hL'
  obtain ⟨i, j, hj⟩ := hL'
  split at hj
  next hacc =>
    cases hj
    exact ⟨(i, j), List.mem_append_right _ (List.mem_singleton_self _), accepts_fst_gt hp hacc⟩
  next => cases hj

private theorem remaining_eq_nil_of_ge {p : K9Point} (h6 : 6 ≤ p.1.val) :
    remaining [(1, 1), p] = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro L hL
  simp only [remaining, List.mem_flatMap] at hL
  obtain ⟨q, hq, r, hr, hs⟩ := hL
  have hp : p ∈ [(1, 1), p] := by simp
  obtain ⟨p₁, hp₁, h1⟩ := mem_extend_exists_gt hp hq
  obtain ⟨p₂, hp₂, h2⟩ := mem_extend_exists_gt hp₁ hr
  have h8 : 8 ≤ p₂.1.val := by omega
  rw [extend_eq_nil_of_ge hp₂ h8] at hs
  cases hs

private theorem filterMap_nzFin9 (L : List K9Point) (i : Fin 9) :
    (List.finRange 9).filterMap (fun j => if accepts L (i, j) then some (L ++ [(i, j)]) else none) =
    nzFin9.filterMap (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none) := by
  have hfr : List.finRange 9 = 0 :: nzFin9 := by decide
  rw [hfr, List.filterMap_cons]
  have h0 : accepts L (i, 0) = false := by simp [accepts]
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte, acceptsFast_eq]

private theorem extend_eq_extendFast {L : List K9Point} {p : K9Point} (hp : p ∈ L) :
    extend L = extendFast p.1.val 8 L := by
  unfold extend extendFast rangeFin9
  have hfilt : ∀ (l : List (Fin 9)),
      l.flatMap (fun i => (List.finRange 9).filterMap
        (fun j => if accepts L (i, j) then some (L ++ [(i, j)]) else none)) =
      (l.filter (fun i => decide (p.1.val < i.val ∧ i.val ≤ 8))).flatMap
        (fun i => nzFin9.filterMap
          (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.filter_cons, filterMap_nzFin9]
      by_cases hi : p.1.val < i.val
      · have hcond : decide (p.1.val < i.val ∧ i.val ≤ 8) = true := by
          simp [hi, Nat.le_of_lt_succ i.isLt]
        simp only [hcond, ↓reduceIte, List.flatMap_cons, ih]
      · have hcond : decide (p.1.val < i.val ∧ i.val ≤ 8) = false := by simp [hi]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih]
        have hnil : nzFin9.filterMap
            (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro y hy
          rw [List.mem_filterMap] at hy
          obtain ⟨j, _, hj⟩ := hy
          split at hj
          next hacc =>
            rw [acceptsFast_eq] at hacc
            exact hi (accepts_fst_gt hp hacc)
          next => cases hj
        rw [hnil, List.nil_append]
  exact hfilt (List.finRange 9)

private def lastFst (L : List K9Point) : ℕ :=
  match L.getLast? with
  | some p => p.1.val
  | none => 0

private def remainingFast (lo : ℕ) (L : List K9Point) : List (List K9Point) :=
  (extendFast lo 6 L).flatMap fun q =>
    (extendFast (lastFst q) 7 q).flatMap fun r =>
      extendFast (lastFst r) 8 r

private theorem extendFast_flatMap_prune {lo hi : ℕ} (_hhi : hi ≤ 8) (L : List K9Point)
    (f : List K9Point → List (List K9Point))
    (hvanish : ∀ (i : Fin 9) (j : Fin 9), hi < i.val → f (L ++ [(i, j)]) = []) :
    (extendFast lo 8 L).flatMap f = (extendFast lo hi L).flatMap f := by
  unfold extendFast rangeFin9
  have haux : ∀ (l : List (Fin 9)),
      ((l.filter (fun i => decide (lo < i.val ∧ i.val ≤ 8))).flatMap
        (fun i => nzFin9.filterMap
          (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none))).flatMap f =
      ((l.filter (fun i => decide (lo < i.val ∧ i.val ≤ hi))).flatMap
        (fun i => nzFin9.filterMap
          (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none))).flatMap f := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      rw [List.filter_cons, List.filter_cons]
      by_cases hlo : lo < i.val
      · have h8 : decide (lo < i.val ∧ i.val ≤ 8) = true := by
          simp [hlo, Nat.le_of_lt_succ i.isLt]
        simp only [h8, ↓reduceIte, List.flatMap_cons, List.flatMap_append]
        by_cases hle : i.val ≤ hi
        · have hhi' : decide (lo < i.val ∧ i.val ≤ hi) = true := by simp [hlo, hle]
          simp only [hhi', ↓reduceIte, List.flatMap_cons, List.flatMap_append, ih]
        · have hhi' : decide (lo < i.val ∧ i.val ≤ hi) = false := by simp [hle]
          simp only [hhi', Bool.false_eq_true, ↓reduceIte, ih]
          have hnil : (nzFin9.filterMap
              (fun j => if acceptsFast L (i, j) then some (L ++ [(i, j)]) else none)).flatMap f = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro y hy
            rw [List.mem_flatMap] at hy
            obtain ⟨L', hL', hy⟩ := hy
            rw [List.mem_filterMap] at hL'
            obtain ⟨j, _, hj⟩ := hL'
            split at hj
            next =>
              cases hj
              rw [hvanish i j (by omega)] at hy
              cases hy
            next => cases hj
          rw [hnil, List.nil_append]
      · have h8 : decide (lo < i.val ∧ i.val ≤ 8) = false := by simp [hlo]
        have hhi' : decide (lo < i.val ∧ i.val ≤ hi) = false := by simp [hlo]
        simp only [h8, hhi', Bool.false_eq_true, ↓reduceIte, ih]
  exact haux (List.finRange 9)

private theorem remaining_eq_remainingFast (p : K9Point) :
    remaining [(1, 1), p] = remainingFast p.1.val [(1, 1), p] := by
  unfold remaining remainingFast
  have hp : p ∈ [(1, 1), p] := by simp
  rw [extend_eq_extendFast hp]
  have hinner : ∀ q, q ≠ [] →
      (extend q).flatMap extend =
      (extendFast (lastFst q) 7 q).flatMap (fun r => extendFast (lastFst r) 8 r) := by
    intro q hq
    obtain ⟨a, ha⟩ : ∃ a, q.getLast? = some a := Option.ne_none_iff_exists'.mp
      (by simpa [List.getLast?_eq_none_iff] using hq)
    have hamem : a ∈ q := List.mem_of_getLast? ha
    have hlast : lastFst q = a.1.val := by simp [lastFst, ha]
    rw [extend_eq_extendFast hamem, ← hlast]
    have hstep7 : ∀ r ∈ extendFast (lastFst q) 7 q,
        extend r = extendFast (lastFst r) 8 r := by
      intro r hr
      simp only [extendFast, List.mem_flatMap, List.mem_filterMap] at hr
      obtain ⟨i, _, j, _, hj⟩ := hr
      split at hj
      next =>
        cases hj
        have hmem : (i, j) ∈ q ++ [(i, j)] := List.mem_append_right _ (List.mem_singleton_self _)
        have hl : lastFst (q ++ [(i, j)]) = i.val := by simp [lastFst]
        rw [hl]
        exact extend_eq_extendFast hmem
      next => cases hj
    calc (extendFast (lastFst q) 8 q).flatMap extend
        = (extendFast (lastFst q) 7 q).flatMap extend := by
          apply extendFast_flatMap_prune (by decide)
          intro i j hi
          have hi8 : 8 ≤ ((i, j) : K9Point).1.val := by dsimp only; omega
          exact extend_eq_nil_of_ge (List.mem_append_right _ (List.mem_singleton_self _)) hi8
      _ = (extendFast (lastFst q) 7 q).flatMap (fun r => extendFast (lastFst r) 8 r) :=
          List.flatMap_congr hstep7
  have h2 : ∀ q ∈ extendFast p.1.val 6 [(1, 1), p],
      (extend q).flatMap extend =
      (extendFast (lastFst q) 7 q).flatMap (fun r => extendFast (lastFst r) 8 r) := by
    intro q hq
    apply hinner
    simp only [extendFast, List.mem_flatMap, List.mem_filterMap] at hq
    obtain ⟨i, _, j, _, hj⟩ := hq
    split at hj
    next => cases hj; simp
    next => cases hj
  calc (extendFast p.1.val 8 [(1, 1), p]).flatMap (fun q => (extend q).flatMap extend)
      = (extendFast p.1.val 6 [(1, 1), p]).flatMap (fun q => (extend q).flatMap extend) := by
        apply extendFast_flatMap_prune (by decide)
        intro i j hi
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        rw [List.mem_flatMap] at hy
        obtain ⟨r, hr, hy⟩ := hy
        have hmem : (i, j) ∈ [(1, 1), p] ++ [(i, j)] :=
          List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨q', hq', hlt⟩ := mem_extend_exists_gt hmem hr
        have hq8 : 8 ≤ q'.1.val := by dsimp only at hlt; omega
        rw [extend_eq_nil_of_ge hq' hq8] at hy
        cases hy
    _ = (extendFast p.1.val 6 [(1, 1), p]).flatMap
          (fun q => (extendFast (lastFst q) 7 q).flatMap (fun r => extendFast (lastFst r) 8 r)) :=
        List.flatMap_congr h2

private def blockKeys (k : ℕ) : List (List K9Point) :=
  (orbits9Blocks[k]!).map K9Orbit.key

private theorem first_column : extend [(1,1)] = [
  [(1,1), (2,3)], [(1,1), (2,4)], [(1,1), (2,5)],
  [(1,1), (2,6)], [(1,1), (2,7)], [(1,1), (2,8)],
  [(1,1), (3,2)], [(1,1), (3,4)], [(1,1), (3,5)],
  [(1,1), (3,6)], [(1,1), (3,7)], [(1,1), (3,8)],
  [(1,1), (4,2)], [(1,1), (4,3)], [(1,1), (4,5)],
  [(1,1), (4,6)], [(1,1), (4,7)], [(1,1), (4,8)],
  [(1,1), (5,2)], [(1,1), (5,3)], [(1,1), (5,4)],
  [(1,1), (5,6)], [(1,1), (5,7)], [(1,1), (5,8)],
  [(1,1), (6,2)], [(1,1), (6,3)], [(1,1), (6,4)],
  [(1,1), (6,5)], [(1,1), (6,7)], [(1,1), (6,8)],
  [(1,1), (7,2)], [(1,1), (7,3)], [(1,1), (7,4)],
  [(1,1), (7,5)], [(1,1), (7,6)], [(1,1), (7,8)],
  [(1,1), (8,2)], [(1,1), (8,3)], [(1,1), (8,4)],
  [(1,1), (8,5)], [(1,1), (8,6)], [(1,1), (8,7)]] := by
  rw [extend_eq_extendFast (p := (1, 1)) (by simp)]
  decide

private theorem branch_2_3 : remaining [(1,1), (2,3)] = blockKeys 0 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_2_4 : remaining [(1,1), (2,4)] = blockKeys 1 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_2_5 : remaining [(1,1), (2,5)] = blockKeys 2 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_2_6 : remaining [(1,1), (2,6)] = blockKeys 3 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_2_7 : remaining [(1,1), (2,7)] = blockKeys 4 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_2_8 : remaining [(1,1), (2,8)] = blockKeys 5 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_2 : remaining [(1,1), (3,2)] = blockKeys 6 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_4 : remaining [(1,1), (3,4)] = blockKeys 7 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_5 : remaining [(1,1), (3,5)] = blockKeys 8 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_6 : remaining [(1,1), (3,6)] = blockKeys 9 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_7 : remaining [(1,1), (3,7)] = blockKeys 10 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_3_8 : remaining [(1,1), (3,8)] = blockKeys 11 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_2 : remaining [(1,1), (4,2)] = blockKeys 12 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_3 : remaining [(1,1), (4,3)] = blockKeys 13 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_5 : remaining [(1,1), (4,5)] = blockKeys 14 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_6 : remaining [(1,1), (4,6)] = blockKeys 15 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_7 : remaining [(1,1), (4,7)] = blockKeys 16 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_4_8 : remaining [(1,1), (4,8)] = blockKeys 17 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_2 : remaining [(1,1), (5,2)] = blockKeys 18 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_3 : remaining [(1,1), (5,3)] = blockKeys 19 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_4 : remaining [(1,1), (5,4)] = blockKeys 20 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_6 : remaining [(1,1), (5,6)] = blockKeys 21 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_7 : remaining [(1,1), (5,7)] = blockKeys 22 := by
  rw [remaining_eq_remainingFast]; decide
private theorem branch_5_8 : remaining [(1,1), (5,8)] = blockKeys 23 := by
  rw [remaining_eq_remainingFast]; decide

private theorem remaining_ge6_6 (b : Fin 9) : remaining [(1, 1), (6, b)] = [] :=
  remaining_eq_nil_of_ge (show 6 ≤ 6 from le_rfl)

private theorem remaining_ge6_7 (b : Fin 9) : remaining [(1, 1), (7, b)] = [] :=
  remaining_eq_nil_of_ge (show 6 ≤ 7 from by decide)

private theorem remaining_ge6_8 (b : Fin 9) : remaining [(1, 1), (8, b)] = [] :=
  remaining_eq_nil_of_ge (show 6 ≤ 8 from by decide)

/-- The normalized census coincides in order with the keys of the projective orbit certificates. -/
theorem census9_eq_orbitKeys : census9 = orbits9.map K9Orbit.key := by
  have h : census9 = (extend [(1,1)]).flatMap remaining := by
    simp [census9, prefixes, List.flatMap_assoc]
    rfl
  rw [h, first_column]
  simp only [List.flatMap_cons, List.flatMap_nil,
    branch_2_3, branch_2_4, branch_2_5, branch_2_6, branch_2_7, branch_2_8,
    branch_3_2, branch_3_4, branch_3_5, branch_3_6, branch_3_7, branch_3_8,
    branch_4_2, branch_4_3, branch_4_5, branch_4_6, branch_4_7, branch_4_8,
    branch_5_2, branch_5_3, branch_5_4, branch_5_6, branch_5_7, branch_5_8,
    remaining_ge6_6, remaining_ge6_7, remaining_ge6_8,
    List.append_nil]
  rw [orbits9, List.map_flatten]
  simp only [orbits9Blocks, blockKeys, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
