import TruthMines.ShannonCapacitySevenCycle.GrammarEvaluator

/-!
# Soundness of First-Order Data Structures and `2D` Horner-Kronecker Tile Evaluation

Establishes the mathematical soundness of the computable primitives in `GrammarEvaluator.lean`:

1. `BLoop` state-machine invariance (`iterateBLoop_invariant`), list reversal/length/indexing
   identities, and balanced `BST.ofSorted` lookup equivalence (`BST.getD_ofSorted`).
2. `16`-bit packed sequence decoding (`unpackU16Opt_eq_some`), GMP power-of-two separation
   equivalence (`sepBitFast_eq_sepBit`), band-mask symmetry soundness
   (`checkBandsMatchUpperRange_sound`), and range coverage (`checkRangeCovers_sound`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-! ## Kernel `Nat` Primitive Normalization and `BLoop` / List Lemmas -/

@[simp] theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

@[simp]
theorem nat_beq_eq_true (a b : ℕ) : (Nat.beq a b = true) ↔ a = b :=
  Iff.of_eq Nat.beq_eq

@[simp]
theorem nat_beq_eq_false (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro hab
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr hab
    rw [ht] at h
    contradiction
  · simp only [Bool.true_eq_false, false_iff, Classical.not_not]
    exact Nat.eq_of_beq_eq_true h

@[simp]
theorem nat_ble_eq_true (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

@[simp]
theorem nat_ble_eq_false (a b : ℕ) : (Nat.ble a b = false) ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    by_contra hnot
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.le_of_not_lt hnot)
    rw [ht] at h
    contradiction
  · simp only [Bool.true_eq_false, false_iff, not_lt]
    exact Nat.le_of_ble_eq_true h

@[simp]
theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  unfold forceNat
  cases h : Nat.beq n 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]
    rfl

@[simp]
theorem seqBST_eq {α β : Type} (t : BST α) (k : BST α → β) : seqBST t k = k t := by
  cases t <;> rfl

theorem iterateBLoop_invariant {S : Type} {step : S → S} (P : S → Prop)
    (hstep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (s : S), P s → P (iterateBLoop step t s)
  | .leaf, s, hs => hstep s hs
  | .node l r, s, hs =>
      iterateBLoop_invariant P hstep r _ (iterateBLoop_invariant P hstep l s hs)

theorem iterateBLoop_of_isOk {S : Type} {step : S → S} (isOk : S → Bool)
    (P : S → Prop) {Goal : Prop}
    (t : BLoop) (init : S)
    (hRun : isOk (iterateBLoop step t init) = true)
    (hInit : P init)
    (hStep : ∀ s, P s → P (step s))
    (hExtract : ∀ s, P s → isOk s = true → Goal) : Goal :=
  hExtract (iterateBLoop step t init) (iterateBLoop_invariant P hStep t init hInit) hRun

theorem iterateBLoop_of_toOption {S α : Type} {step : S → S} (toOpt : S → Option α)
    (P : S → Prop) {Goal : Prop} {out : α}
    (t : BLoop) (init : S)
    (hRun : toOpt (iterateBLoop step t init) = some out)
    (hInit : P init)
    (hStep : ∀ s, P s → P (step s))
    (hExtract : ∀ s, P s → toOpt s = some out → Goal) : Goal :=
  hExtract (iterateBLoop step t init) (iterateBLoop_invariant P hStep t init hInit) hRun

@[simp]
theorem revList_eq {α : Type} : ∀ (xs acc : List α), revList xs acc = xs.reverse ++ acc
  | [], acc => by simp [revList]
  | x :: xs, acc => by
      simp only [revList, revList_eq xs (x :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]

@[simp]
theorem lenList_eq {α : Type} : ∀ (xs : List α) (acc : ℕ), lenList xs acc = xs.length + acc
  | [], acc => by simp [lenList]
  | _ :: xs, acc => by
      simp only [lenList]
      have hne : Nat.beq (acc + 1) 0 = false := (nat_beq_eq_false _ _).mpr (by omega)
      change (if Nat.beq (acc + 1) 0 = true then lenList xs 0 else lenList xs (acc + 1)) = _
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, lenList_eq xs (acc + 1), List.length_cons]
      omega

@[simp]
theorem listGetD_eq_getD {α : Type} (d : α) :
    ∀ (xs : List α) (i : ℕ), listGetD d xs i = xs.getD i d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetD_eq_getD d xs i

@[simp]
theorem repVal_eq_replicate {α : Type} : ∀ (n : ℕ) (v : α), repVal n v = List.replicate n v
  | 0, _ => rfl
  | k + 1, v => by simp [repVal, repVal_eq_replicate k v, List.replicate_succ]

theorem memPair_sound {a b : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, memPair a b ps = true → (a, b) ∈ ps
  | [], h => by simp [memPair] at h
  | (a0, b0) :: rest, h => by
      unfold memPair at h
      cases hab : Bool.and (Nat.beq a a0) (Nat.beq b b0)
      · rw [hab] at h
        exact List.Mem.tail _ (memPair_sound h)
      · simp only [Bool.and_eq_true, nat_beq_eq_true] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact List.Mem.head _

theorem memSortedNat_sound {x : ℕ} :
    ∀ {ys : List ℕ}, memSortedNat x ys = true → x ∈ ys
  | [], h => by simp [memSortedNat] at h
  | y :: ys, h => by
      unfold memSortedNat at h
      cases hxy : Nat.beq x y
      · rw [hxy] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hle : Nat.ble (Nat.add x 1) y
        · rw [hle] at h
          exact List.Mem.tail _ (memSortedNat_sound h)
        · rw [hle] at h
          simp at h
      · have hEq : x = y := Nat.eq_of_beq_eq_true hxy
        subst hEq
        exact List.Mem.head _

theorem isStrictAsc_spec :
    ∀ {xs : List ℕ} {minX : ℕ},
      isStrictAsc xs minX = true →
      (∀ x ∈ xs, minX ≤ x) ∧ xs.Pairwise (· < ·)
  | [], _, _ => ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  | x :: xs, minX, h => by
      unfold isStrictAsc at h
      cases hmin : Nat.ble minX x
      · rw [hmin] at h; simp at h
      · rw [hmin] at h
        simp only [↓reduceIte] at h
        have hmin' : minX ≤ x := Nat.le_of_ble_eq_true hmin
        rcases isStrictAsc_spec h with ⟨hrest, hp⟩
        refine ⟨fun y hy => ?_, List.Pairwise.cons (fun y hy => hrest y hy) hp⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hmin'
        · exact le_trans hmin' (Nat.le_of_lt (hrest y hy'))

theorem allLtBound_spec {hi : ℕ} :
    ∀ {xs : List ℕ}, allLtBound hi xs = true → ∀ x ∈ xs, x < hi
  | [], _, _, hx => nomatch hx
  | x :: xs, h, y, hy => by
      unfold allLtBound at h
      cases hx : Nat.ble (Nat.add x 1) hi
      · rw [hx] at h; simp at h
      · rw [hx] at h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_of_ble_eq_true hx
        · exact allLtBound_spec h y hy'

/-- Strict lexicographic order on `(a, b)` pairs. -/
def PairLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem PairLt.trans {p q r : ℕ × ℕ} (h1 : PairLt p q) (h2 : PairLt q r) : PairLt p r := by
  unfold PairLt at *
  omega

theorem PairLt.ne {p q : ℕ × ℕ} (h : PairLt p q) : p ≠ q := by
  intro heq
  subst heq
  unfold PairLt at h
  omega

theorem isStrictPairs_spec :
    ∀ {ps : List (ℕ × ℕ)}, isStrictPairs ps = true → ps.Pairwise PairLt
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | (a1, b1) :: (a2, b2) :: rest, h => by
      unfold isStrictPairs at h
      have h12_and_rest : PairLt (a1, b1) (a2, b2) ∧ isStrictPairs ((a2, b2) :: rest) = true := by
        cases ha : Nat.beq a1 a2
        · rw [ha] at h
          cases ha_lt : Nat.ble (Nat.add a1 1) a2
          · rw [ha_lt] at h; simp at h
          · rw [ha_lt] at h
            exact ⟨Or.inl (Nat.le_of_ble_eq_true ha_lt), h⟩
        · rw [ha] at h
          have ha_eq : a1 = a2 := Nat.eq_of_beq_eq_true ha
          cases hb : Nat.ble (Nat.add b1 1) b2
          · rw [hb] at h; simp at h
          · rw [hb] at h
            exact ⟨Or.inr ⟨ha_eq, Nat.le_of_ble_eq_true hb⟩, h⟩
      have hp_rest := isStrictPairs_spec h12_and_rest.2
      refine List.Pairwise.cons ?_ hp_rest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h12_and_rest.1
      · exact PairLt.trans h12_and_rest.1 ((List.pairwise_cons.mp hp_rest).1 q hq')

theorem isStrictPairs_nodup {ps : List (ℕ × ℕ)} (h : isStrictPairs ps = true) : ps.Nodup :=
  (isStrictPairs_spec h).imp fun hpq => hpq.ne

theorem allPairsBound_spec {nL nR : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, allPairsBound nL nR ps = true → ∀ p ∈ ps, p.1 < nL ∧ p.2 < nR
  | [], _, _, hp => nomatch hp
  | (a, b) :: rest, h, p, hp => by
      unfold allPairsBound at h
      cases hab : Bool.and (Nat.ble (Nat.add a 1) nL) (Nat.ble (Nat.add b 1) nR)
      · rw [hab] at h; simp at h
      · rw [hab] at h
        simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hab
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp; omega
        · exact allPairsBound_spec h p hp'

/-! ## `BST.ofSorted` and `bstEntries` Soundness -/

/-- Association-list specification for `BST.getD`. -/
def assocGetD {α : Type} (d : α) : List (ℕ × α) → ℕ → α
  | [], _ => d
  | (k, v) :: rest, idx => if idx = k then v else assocGetD d rest idx

theorem assocGetD_eq_default_of_forall_ne {α : Type} (d : α) (idx : ℕ) :
    ∀ (ls : List (ℕ × α)), (∀ p ∈ ls, p.1 ≠ idx) → assocGetD d ls idx = d
  | [], _ => rfl
  | (k, v) :: tl, hls => by
      unfold assocGetD
      have hne : idx ≠ k := (hls (k, v) (List.Mem.head _)).symm
      simp only [hne, ↓reduceIte]
      exact assocGetD_eq_default_of_forall_ne d idx tl (fun p hp => hls p (List.Mem.tail _ hp))

theorem assocGetD_append {α : Type} (d : α) :
    ∀ (xs ys : List (ℕ × α)) (idx : ℕ),
      assocGetD d (xs ++ ys) idx =
        if idx ∈ xs.map Prod.fst then assocGetD d xs idx else assocGetD d ys idx
  | [], _, _ => by simp
  | (k, v) :: xs, ys, idx => by
      simp only [List.cons_append, assocGetD, List.map_cons, List.mem_cons]
      by_cases h : idx = k
      · simp [h]
      · simp only [h, ↓reduceIte, false_or, assocGetD_append d xs ys idx]

/-- Maximum element capacity of a `Depth` tree (`2^(d + 1) - 1`). -/
def Depth.cap : Depth → ℕ
  | .z => 1
  | .s d => 2 * d.cap + 1

theorem BST.ofSortedAux_spec {α : Type} :
    ∀ (dep : Depth) (n : ℕ) (xs : List (ℕ × α)),
      n ≤ xs.length →
      n ≤ dep.cap →
      xs.Pairwise (fun p q => p.1 < q.1) →
      (BST.ofSortedAux dep n xs).2 = xs.drop n ∧
        ∀ (d : α) (idx : ℕ),
          (BST.ofSortedAux dep n xs).1.getD d idx = assocGetD d (xs.take n) idx
  | .z, 0, xs, _, _, _ => by
      simp [BST.ofSortedAux, BST.getD, assocGetD]
  | .z, n + 1, xs, hlen, hcap, _ => by
      unfold Depth.cap at hcap
      have hn0 : n = 0 := by omega
      subst hn0
      cases xs with
      | nil => simp at hlen
      | cons hd tl =>
          rcases hd with ⟨k, v⟩
          refine ⟨rfl, fun d idx => ?_⟩
          simp only [BST.ofSortedAux, List.take_succ_cons, List.take_zero, assocGetD, BST.getD]
          by_cases h : idx = k
          · subst h; simp
          · have hbeq : Nat.beq idx k = false := (nat_beq_eq_false idx k).mpr h
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, h]
            cases Nat.ble idx k <;> rfl
  | .s dep, 0, xs, _, _, _ => by
      simp [BST.ofSortedAux, BST.getD, assocGetD]
  | .s dep, n + 1, xs, hlen, hcap, hsort => by
      unfold Depth.cap at hcap
      let leftN := (n + 1) / 2
      let rightN := n - leftN
      have hLeftCap : leftN ≤ dep.cap := by omega
      have hRightCap : rightN ≤ dep.cap := by omega
      have hSum : leftN + (rightN + 1) = n + 1 := by omega
      have hLeftLen : leftN ≤ xs.length := by omega
      rcases BST.ofSortedAux_spec dep leftN xs hLeftLen hLeftCap hsort with ⟨hRem1, hGetL⟩
      cases hDropEq : xs.drop leftN with
      | nil =>
          have := List.drop_eq_nil_iff.mp hDropEq
          omega
      | cons mid rem2 =>
          rcases mid with ⟨k, v⟩
          have hSplit : xs = xs.take leftN ++ (k, v) :: rem2 := by
            rw [← hDropEq]
            exact (List.take_append_drop leftN xs).symm
          have htkLen : (xs.take leftN).length = leftN := List.length_take_of_le hLeftLen
          have hRem2Len : rightN ≤ rem2.length := by
            have hxl := congrArg List.length hSplit
            simp only [List.length_append, htkLen, List.length_cons] at hxl
            omega
          have hSortSplit : (xs.take leftN ++ (k, v) :: rem2).Pairwise (fun p q => p.1 < q.1) := by
            rwa [← hSplit]
          have hSortRightCons : ((k, v) :: rem2).Pairwise (fun p q => p.1 < q.1) :=
            (List.pairwise_append.mp hSortSplit).2.1
          have hSortRem2 : rem2.Pairwise (fun p q => p.1 < q.1) :=
            (List.pairwise_cons.mp hSortRightCons).2
          have hLeftLtK : ∀ p ∈ xs.take leftN, p.1 < k := fun p hp =>
            (List.pairwise_append.mp hSortSplit).2.2 p hp (k, v) (List.Mem.head _)
          have hKLtRight : ∀ q ∈ rem2, k < q.1 :=
            (List.pairwise_cons.mp hSortRightCons).1
          rcases BST.ofSortedAux_spec dep rightN rem2 hRem2Len hRightCap hSortRem2 with
            ⟨hRem3, hGetR⟩
          have hEval : BST.ofSortedAux (.s dep) (n + 1) xs =
              (.node k v (BST.ofSortedAux dep leftN xs).1
                (BST.ofSortedAux dep rightN rem2).1,
               (BST.ofSortedAux dep rightN rem2).2) := by
            conv_lhs => unfold BST.ofSortedAux
            change (let pL := BST.ofSortedAux dep leftN xs
              match pL.2 with
              | [] => (pL.1, [])
              | (k0, v0) :: r2 =>
                  let pR := BST.ofSortedAux dep rightN r2
                  seqBST pL.1 fun lF => seqBST pR.1 fun rF => (.node k0 v0 lF rF, pR.2)) = _
            dsimp only
            rw [hRem1, hDropEq]
            dsimp only
            rw [seqBST_eq, seqBST_eq]
          rw [hEval]
          have hTakeDecomp : xs.take (n + 1) = xs.take leftN ++ ((k, v) :: rem2.take rightN) := by
            have h1 : xs.take (n + 1) = (xs.take leftN ++ (k, v) :: rem2).take (leftN + (rightN + 1)) := by
              rw [← hSplit, hSum]
            rw [h1, List.take_append, htkLen]
            have hle : (xs.take leftN).length ≤ leftN + (rightN + 1) := by omega
            rw [List.take_of_length_le hle, Nat.add_sub_cancel_left]
            rfl
          have hDropDecomp : xs.drop (n + 1) = rem2.drop rightN := by
            have h1 : xs.drop (n + 1) = (xs.take leftN ++ (k, v) :: rem2).drop (leftN + (rightN + 1)) := by
              rw [← hSplit, hSum]
            rw [h1, List.drop_append, htkLen]
            have hle : (xs.take leftN).length ≤ leftN + (rightN + 1) := by omega
            rw [List.drop_eq_nil_of_le hle, List.nil_append, Nat.add_sub_cancel_left]
            rfl
          refine ⟨by rw [hRem3, hDropDecomp], fun d idx => ?_⟩
          rw [hTakeDecomp, assocGetD_append]
          unfold BST.getD
          by_cases hEq : idx = k
          · subst hEq
            have hNotInL : idx ∉ (xs.take leftN).map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
              exact Nat.ne_of_lt (hLeftLtK p hp) hp1
            simp only [Nat.beq_refl, ↓reduceIte, hNotInL, assocGetD]
          · have hBeqF : Nat.beq idx k = false := (nat_beq_eq_false idx k).mpr hEq
            rw [hBeqF]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hLe : idx ≤ k
            · have hLt : idx < k := Nat.lt_of_le_of_ne hLe hEq
              have hBleT : Nat.ble idx k = true := Nat.ble_eq.mpr hLe
              rw [hBleT]
              simp only [↓reduceIte, hGetL]
              by_cases hInL : idx ∈ (xs.take leftN).map Prod.fst
              · simp only [hInL, ↓reduceIte]
              · simp only [hInL, ↓reduceIte, assocGetD, hEq]
                rw [assocGetD_eq_default_of_forall_ne d idx (xs.take leftN),
                    assocGetD_eq_default_of_forall_ne d idx (rem2.take rightN)]
                · intro q hq
                  exact Nat.ne_of_gt (lt_trans hLt (hKLtRight q (List.mem_of_mem_take hq)))
                · intro p hp heq
                  exact hInL (List.mem_map.mpr ⟨p, hp, heq⟩)
            · have hBleF : Nat.ble idx k = false :=
                (nat_ble_eq_false idx k).mpr (Nat.lt_of_not_ge hLe)
              rw [hBleF]
              simp only [Bool.false_eq_true, ↓reduceIte, hGetR]
              have hNotInL : idx ∉ (xs.take leftN).map Prod.fst := by
                intro hmem
                rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
                have := hLeftLtK p hp
                omega
              simp only [hNotInL, ↓reduceIte, assocGetD, hEq]

theorem BST.getD_ofSorted {α : Type} (xs : List (ℕ × α))
    (hSort : xs.Pairwise (fun p q => p.1 < q.1)) (hLen : xs.length ≤ 16383)
    (d : α) (idx : ℕ) :
    (BST.ofSorted xs).getD d idx = assocGetD d xs idx := by
  unfold BST.ofSorted
  rw [lenList_eq, Nat.add_zero]
  have hCapEq : depth13.cap = 16383 := rfl
  have hCap : xs.length ≤ depth13.cap := by omega
  rcases BST.ofSortedAux_spec depth13 xs.length xs (le_refl _) hCap hSort with ⟨_, hGet⟩
  rw [hGet, List.take_length]

theorem assocGetD_eq_of_mem {α : Type} {xs : List (ℕ × α)}
    (hSort : xs.Pairwise (fun p q => p.1 < q.1))
    {k : ℕ} {v : α} (d : α) (hmem : (k, v) ∈ xs) :
    assocGetD d xs k = v := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      rcases List.pairwise_cons.mp hSort with ⟨h_lt, htl⟩
      rcases List.mem_cons.mp hmem with hEq | hTail
      · cases hEq
        simp [assocGetD]
      · have hlt : k0 < k := h_lt (k, v) hTail
        have hne : k ≠ k0 := Nat.ne_of_gt hlt
        simp [assocGetD, hne, ih htl hTail]

theorem mem_of_assocGetD_ne {α : Type} (d : α) :
    ∀ {xs : List (ℕ × α)} {k : ℕ},
      assocGetD d xs k ≠ d → (k, assocGetD d xs k) ∈ xs
  | [], _, h => False.elim (h rfl)
  | (k0, _) :: _, k, h => by
      unfold assocGetD at h ⊢
      by_cases hEq : k = k0
      · subst hEq
        simp only [↓reduceIte]
        exact List.Mem.head _
      · simp only [hEq, ↓reduceIte] at h ⊢
        exact List.Mem.tail _ (mem_of_assocGetD_ne d h)

theorem bstEntries_complete :
    ∀ (d : Depth) (t : BST ℕ) (acc out : List (ℕ × ℕ)),
      bstEntries d t acc = some out →
      (∀ p ∈ acc, p ∈ out) ∧ (∀ band : ℕ, t.getD 0 band = 0 ∨ (band, t.getD 0 band) ∈ out)
  | _, .empty, acc, out, h => by
      simp only [bstEntries, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hp => hp, fun _ => Or.inl rfl⟩
  | .z, .node _ _ _ _, _, _, h => by
      simp [bstEntries] at h
  | .s d, .node k v l r, acc, out, h => by
      unfold bstEntries at h
      cases hr : bstEntries d r acc with
      | none => rw [hr] at h; simp at h
      | some accR =>
          rw [hr] at h
          rcases bstEntries_complete d r acc accR hr with ⟨hAccR, hGetR⟩
          rcases bstEntries_complete d l ((k, v) :: accR) out h with ⟨hAccL, hGetL⟩
          refine ⟨fun p hp => hAccL p (List.Mem.tail _ (hAccR p hp)), fun band => ?_⟩
          unfold BST.getD
          cases hEq : Nat.beq band k
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Nat.ble band k
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hGetR band with h0 | hInR
              · exact Or.inl h0
              · exact Or.inr (hAccL _ (List.Mem.tail _ hInR))
            · simp only [↓reduceIte]
              exact hGetL band
          · have hbk : band = k := Nat.eq_of_beq_eq_true hEq
            subst hbk
            simp only [↓reduceIte]
            exact Or.inr (hAccL (band, v) (List.Mem.head _))

/-! ## `buildSmallPowBST`, `decodeU16`, `sepBitFast`, and `checkBandsMatchUpperRange` -/

theorem buildSmallPowList_spec (Base : ℕ) :
    ∀ (rem i cur : ℕ) (acc : List (ℕ × ℕ)),
      cur = Base ^ i →
      buildSmallPowList rem i cur Base acc =
        acc.reverse ++ (List.range rem).map (fun t => (i + t, Base ^ (i + t)))
  | 0, _, _, acc, _ => by simp [buildSmallPowList]
  | k + 1, i, cur, acc, hcur => by
      simp only [buildSmallPowList, forceNat_eq, nat_mul_eq, nat_add_eq]
      have hnxt : cur * Base = Base ^ (i + 1) := by rw [hcur, pow_succ]
      rw [buildSmallPowList_spec Base k (i + 1) (cur * Base) ((i, cur) :: acc) hnxt]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, hcur]
      congr 1
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      have : i + 1 + t = i + (t + 1) := by omega
      simp [this]

theorem buildSmallPowBST_getD (N Base : ℕ) (hN : N ≤ 16383) (d idx : ℕ) :
    (buildSmallPowBST N Base).getD d idx = if idx < N then Base ^ idx else d := by
  unfold buildSmallPowBST
  have hList : buildSmallPowList N 0 1 Base [] =
      (List.range N).map (fun t => (t, Base ^ t)) := by
    simpa using buildSmallPowList_spec Base N 0 1 [] (by simp)
  rw [hList]
  have hSort : ((List.range N).map (fun t => (t, Base ^ t))).Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range
  have hLen : ((List.range N).map (fun t => (t, Base ^ t))).length ≤ 16383 := by
    simpa using hN
  rw [BST.getD_ofSorted _ hSort hLen]
  by_cases hlt : idx < N
  · simp only [hlt, ↓reduceIte]
    apply assocGetD_eq_of_mem hSort
    exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hlt, rfl⟩
  · simp only [hlt, ↓reduceIte]
    apply assocGetD_eq_default_of_forall_ne
    intro p hp
    rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
    have := List.mem_range.mp ht
    omega

/-- Pure recursive specification for base-`65536` packed sequences (`0` terminates). -/
def decodeU16 (n : ℕ) : List ℕ :=
  if n = 0 then []
  else
    let rem := n % 65536
    if rem = 0 then []
    else (rem - 1) :: decodeU16 (n / 65536)
termination_by n
decreasing_by
  have hn : 0 < n := Nat.pos_of_ne_zero ‹n ≠ 0›
  exact Nat.div_lt_self hn (by decide)

theorem decodeU16_zero : decodeU16 0 = [] := by
  rw [decodeU16]
  simp

theorem decodeU16_of_mod_zero (n : ℕ) (hr : n % 65536 = 0) : decodeU16 n = [] := by
  rw [decodeU16]
  by_cases hn : n = 0 <;> simp [hn, hr]

theorem decodeU16_step {n : ℕ} (hn : n ≠ 0) (hr : n % 65536 ≠ 0) :
    decodeU16 n = (n % 65536 - 1) :: decodeU16 (n / 65536) := by
  conv_lhs => rw [decodeU16]
  simp [hn, hr]

theorem decodeU16_lt_65536 : ∀ {n x : ℕ}, x ∈ decodeU16 n → x < 65536 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro x hx
      by_cases hn : n = 0
      · subst hn; rw [decodeU16_zero] at hx; nomatch hx
      · by_cases hr : n % 65536 = 0
        · rw [decodeU16_of_mod_zero n hr] at hx; nomatch hx
        · rw [decodeU16_step hn hr] at hx
          rcases List.mem_cons.mp hx with rfl | htail
          · have : n % 65536 < 65536 := Nat.mod_lt n (by decide)
            omega
          · exact ih (n / 65536) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) htail

private def UnpackUInv (n0 : ℕ) : UnpackUState → Prop
  | .done res => res = decodeU16 n0
  | .cont n acc => acc.reverse ++ decodeU16 n = decodeU16 n0

theorem unpackUStep_inv (n0 : ℕ) (st : UnpackUState) (h : UnpackUInv n0 st) :
    UnpackUInv n0 (unpackUStep st) := by
  cases st with
  | done _ => exact h
  | cont n acc =>
      change acc.reverse ++ decodeU16 n = decodeU16 n0 at h
      unfold unpackUStep
      dsimp only
      cases hn : Nat.beq n 0
      · have hne : n ≠ 0 := (nat_beq_eq_false n 0).mp hn
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hrem : Nat.beq (Nat.mod n 65536) 0
        · have hr_ne : n % 65536 ≠ 0 := (nat_beq_eq_false (n % 65536) 0).mp hrem
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hdec := decodeU16_step hne hr_ne
          cases hn' : Nat.beq (Nat.div n 65536) 0
          · simp only [Bool.false_eq_true, ↓reduceIte, UnpackUInv, List.reverse_cons,
              List.append_assoc, List.singleton_append, nat_mod_eq, nat_sub_eq, nat_div_eq]
            rwa [hdec] at h
          · have hdiv0 : n / 65536 = 0 := Nat.eq_of_beq_eq_true hn'
            simp only [↓reduceIte, UnpackUInv, revList_eq, List.reverse_cons, List.append_nil,
              nat_mod_eq, nat_sub_eq]
            rw [hdec, hdiv0, decodeU16_zero] at h
            exact h
        · have hr0 : n % 65536 = 0 := Nat.eq_of_beq_eq_true hrem
          simp only [↓reduceIte, UnpackUInv, revList_eq, List.append_nil]
          rwa [decodeU16_of_mod_zero n hr0, List.append_nil] at h
      · have hn0 : n = 0 := Nat.eq_of_beq_eq_true hn
        subst hn0
        simp only [↓reduceIte, UnpackUInv, revList_eq, List.append_nil]
        rwa [decodeU16_zero, List.append_nil] at h

theorem runUnpackU_inv (n0 : ℕ) :
    ∀ (t : BLoop) (st : UnpackUState), UnpackUInv n0 st → UnpackUInv n0 (runUnpackU t st)
  | .leaf, st, h => unpackUStep_inv n0 st h
  | .node l r, st, h => by
      unfold runUnpackU
      have hl := runUnpackU_inv n0 l st h
      cases hrl : runUnpackU l st with
      | done _ =>
          rw [hrl] at hl
          exact hl
      | cont n acc =>
          rw [hrl] at hl
          exact runUnpackU_inv n0 r (.cont n acc) hl

private theorem unpackU16_run_spec (t : BLoop) (n0 : ℕ) {res : List ℕ}
    (h : (match runUnpackU t (.cont n0 []) with | .done r => some r | .cont _ _ => none) = some res) :
    res = decodeU16 n0 := by
  have hinv := runUnpackU_inv n0 t (.cont n0 []) (by simp [UnpackUInv])
  cases hrun : runUnpackU t (.cont n0 []) with
  | done r =>
      rw [hrun] at h hinv
      injection h with hEq
      rw [← hEq]
      exact hinv
  | cont _ _ =>
      rw [hrun] at h
      simp at h

theorem unpackU16With_eq_some {t : BLoop} {n0 : ℕ} {res : List ℕ}
    (h : unpackU16With t n0 = some res) :
    res = decodeU16 n0 :=
  unpackU16_run_spec t n0 h

theorem unpackU16Opt_eq_some {n0 : ℕ} {res : List ℕ} (h : unpackU16Opt n0 = some res) :
    res = decodeU16 n0 :=
  unpackU16_run_spec bLoop13 n0 h

theorem testBit_eq_div_pow_mod :
    ∀ (i mask : ℕ), Nat.testBit mask i = Nat.beq ((mask / 2 ^ i) % 2) 1
  | 0, mask => by
      rw [Nat.testBit_zero, pow_zero, Nat.div_one]
      cases h : mask % 2 with
      | zero => simp
      | succ k =>
          have hlt : mask % 2 < 2 := Nat.mod_lt _ (by decide)
          have hk0 : k = 0 := by omega
          subst hk0
          rfl
  | i + 1, mask => by
      rw [Nat.testBit_succ, testBit_eq_div_pow_mod i (mask / 2), Nat.div_div_eq_div_mul,
          show 2 * 2 ^ i = 2 ^ (i + 1) by ring]

theorem sepBitFast_eq_sepBit_of_pow (sepByA : BST (BST ℕ)) (p2BST : BST ℕ)
    (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) (u v : ℕ) :
    sepBitFast sepByA p2BST u v = sepBit sepByA u v := by
  unfold sepBitFast sepBit
  congr 1
  have hlt : v % 256 < 256 := Nat.mod_lt v (by decide)
  change Nat.beq (((sepByA.getD .empty u).getD 0 (v / 256) / p2BST.getD 1 (v % 256)) % 2) 1 =
    Nat.testBit ((sepByA.getD .empty u).getD 0 (v / 256)) (v % 256)
  rw [hp2 (v % 256) hlt, testBit_eq_div_pow_mod]

theorem pow256BST_spec (off : ℕ) (hlt : off < 256) :
    pow256BST.getD 1 off = 2 ^ off := by
  unfold pow256BST
  rw [buildSmallPowBST_getD 256 2 (by decide) 1 off]
  simp [hlt]

theorem sepBitFast_eq_sepBit (sepByA : BST (BST ℕ)) (u v : ℕ) :
    sepBitFast sepByA pow256BST u v = sepBit sepByA u v :=
  sepBitFast_eq_sepBit_of_pow sepByA _ pow256BST_spec u v

theorem capRangeEnd_eq_min (hi lo cnt : ℕ) : capRangeEnd hi lo cnt = min hi (lo + cnt) := by
  unfold capRangeEnd
  dsimp only
  cases hle : Nat.ble hi (Nat.add lo cnt)
  · have hgt : lo + cnt < hi := (nat_ble_eq_false hi (lo + cnt)).mp hle
    simp [Nat.min_eq_right (Nat.le_of_lt hgt)]
  · have hle' : hi ≤ lo + cnt := Nat.le_of_ble_eq_true hle
    simp [Nat.min_eq_left hle']

theorem checkBandBits_sound {nG u band : ℕ} {upperVs : List ℕ} {sepByA : BST (BST ℕ)}
    {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) :
    ∀ (k curOff remMask j : ℕ),
      j < k →
      checkBandBits nG u band upperVs sepByA p2BST k curOff remMask = true →
      Nat.testBit remMask j = true →
      let v := band * 256 + (curOff + j)
      v < nG ∧ u ≠ v ∧ (u < v → v ∈ upperVs) ∧ (v < u → sepBit sepByA v u = true)
  | 0, _, _, _, hj, _, _ => nomatch hj
  | k + 1, curOff, remMask, j, hj, hchk, hbit => by
      unfold checkBandBits at hchk
      cases hrem0 : Nat.beq remMask 0
      · rw [hrem0] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        let v := Nat.add (Nat.mul band 256) curOff
        let okV :=
          if Bool.or (Bool.not (Nat.ble (Nat.add v 1) nG)) (Nat.beq u v) then false
          else if Nat.ble (Nat.add u 1) v then memSortedNat v upperVs
          else sepBitFast sepByA p2BST v u
        cases j with
        | zero =>
            rw [testBit_eq_div_pow_mod, pow_zero, Nat.div_one] at hbit
            have hbit1 : remMask % 2 = 1 := Nat.eq_of_beq_eq_true hbit
            have hmod0 : Nat.beq (Nat.mod remMask 2) 0 = false := by
              rw [nat_mod_eq, hbit1]; rfl
            rw [hmod0] at hchk
            simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            have hOkTrue : okV = true := by
              change (if okV = true then _ else false) = true at hchk
              cases hok : okV
              · rw [hok] at hchk; simp at hchk
              · rfl
            dsimp only [okV] at hOkTrue
            cases hbound : Bool.or (Bool.not (Nat.ble (Nat.add v 1) nG)) (Nat.beq u v)
            · rw [hbound] at hOkTrue
              simp only [Bool.false_eq_true, ↓reduceIte] at hOkTrue
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
                nat_beq_eq_false, nat_add_eq] at hbound
              have hvEq : v = band * 256 + curOff := rfl
              simp only [Nat.add_zero]
              rw [← hvEq]
              refine ⟨hbound.1, hbound.2, fun huv => ?_, fun hvu => ?_⟩
              · have hle_uv : Nat.ble (Nat.add u 1) v = true := Nat.ble_eq.mpr huv
                rw [hle_uv] at hOkTrue
                simp only [↓reduceIte] at hOkTrue
                exact memSortedNat_sound hOkTrue
              · have hle_uv : Nat.ble (Nat.add u 1) v = false :=
                  (nat_ble_eq_false (u + 1) v).mpr (by omega)
                rw [hle_uv] at hOkTrue
                simp only [Bool.false_eq_true, ↓reduceIte] at hOkTrue
                rwa [sepBitFast_eq_sepBit_of_pow sepByA p2BST hp2] at hOkTrue
            · rw [hbound] at hOkTrue; simp at hOkTrue
        | succ j' =>
            have hj' : j' < k := Nat.lt_of_succ_lt_succ hj
            have hbit' : Nat.testBit (remMask / 2) j' = true := by
              rwa [Nat.testBit_succ] at hbit
            have hrec : checkBandBits nG u band upperVs sepByA p2BST
                k (curOff + 1) (remMask / 2) = true := by
              cases hmod0 : Nat.beq (Nat.mod remMask 2) 0
              · rw [hmod0] at hchk
                simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                change (if okV = true then _ else false) = true at hchk
                cases hok : okV
                · rw [hok] at hchk; simp at hchk
                · rw [hok] at hchk; simpa using hchk
              · rw [hmod0] at hchk
                simpa using hchk
            have hres := checkBandBits_sound hp2 k (curOff + 1) (remMask / 2) j' hj' hrec hbit'
            simpa [show curOff + 1 + j' = curOff + (j' + 1) by omega] using hres
      · have hr0 : remMask = 0 := Nat.eq_of_beq_eq_true hrem0
        subst hr0
        simp at hbit

theorem checkBandsForU_sound {nG u : ℕ} {upperVs : List ℕ} {sepByA : BST (BST ℕ)}
    {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) :
    ∀ {bandList : List (ℕ × ℕ)} {band bMask off : ℕ},
      checkBandsForU nG u upperVs sepByA p2BST bandList = true →
      (band, bMask) ∈ bandList →
      off < 256 →
      Nat.testBit bMask off = true →
      let v := band * 256 + off
      v < nG ∧ u ≠ v ∧ (u < v → v ∈ upperVs) ∧ (v < u → sepBit sepByA v u = true)
  | [], _, _, _, _, hmem, _, _ => nomatch hmem
  | (b0, m0) :: _, band, bMask, off, hchk, hmem, hoff, hbit => by
      unfold checkBandsForU at hchk
      cases h0 : checkBandBits nG u b0 upperVs sepByA p2BST 256 0 m0
      · rw [h0] at hchk; simp at hchk
      · rw [h0] at hchk
        simp only [↓reduceIte] at hchk
        rcases List.mem_cons.mp hmem with hEq | hTail
        · cases hEq
          have := checkBandBits_sound hp2 256 0 m0 off hoff h0 hbit
          simpa using this
        · exact checkBandsForU_sound hp2 hchk hTail hoff hbit

/-- Single-row property certified by `symmRangeStep` at `u`. -/
def SymmRowOK (nG : ℕ) (sepUpperPacked : BST ℕ) (sepByA : BST (BST ℕ)) (u : ℕ) : Prop :=
  (∀ x ∈ decodeU16 (sepUpperPacked.getD 0 u), u < x ∧ x < nG) ∧
  (decodeU16 (sepUpperPacked.getD 0 u)).Pairwise (· < ·) ∧
  ∀ v : ℕ, sepBit sepByA u v = true →
    v < nG ∧ u ≠ v ∧
    (u < v → v ∈ decodeU16 (sepUpperPacked.getD 0 u)) ∧
    (v < u → sepBit sepByA v u = true)

private def SymmRangeInv (nG uLo uEnd : ℕ) (sepUpperPacked : BST ℕ) (sepByA : BST (BST ℕ)) :
    SymmRangeState → Prop
  | .ok => ∀ u, uLo ≤ u → u < uEnd → SymmRowOK nG sepUpperPacked sepByA u
  | .fail => True
  | .cont cur => uLo ≤ cur ∧ ∀ u, uLo ≤ u → u < min cur uEnd → SymmRowOK nG sepUpperPacked sepByA u

private theorem symmRangeStep_inv (nG uLo uEnd : ℕ) (sepUpperPacked : BST ℕ)
    (sepByA : BST (BST ℕ)) (p2BST : BST ℕ) (hp2Spec : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : SymmRangeState) (hst : SymmRangeInv nG uLo uEnd sepUpperPacked sepByA st) :
    SymmRangeInv nG uLo uEnd sepUpperPacked sepByA
      (symmRangeStep nG uEnd sepUpperPacked sepByA p2BST st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont cur =>
      rcases hst with ⟨hLo, hPrev⟩
      unfold symmRangeStep
      dsimp only
      cases hDone : Nat.ble uEnd cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltEnd : cur < uEnd := (nat_ble_eq_false uEnd cur).mp hDone
        cases hUnp : unpackU16Opt (sepUpperPacked.getD 0 cur) with
        | none => trivial
        | some upperVs =>
            simp only []
            cases hAsc : Bool.not (Bool.and (isStrictAsc upperVs (Nat.add cur 1)) (allLtBound nG upperVs))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
              cases hEnt : bstEntries (mkDepth 8) (sepByA.getD .empty cur) [] with
              | none => trivial
              | some bandList =>
                  simp only []
                  cases hBands : checkBandsForU nG cur upperVs sepByA p2BST bandList
                  · trivial
                  · simp only [↓reduceIte, SymmRangeInv, nat_add_eq]
                    have hDecEq : upperVs = decodeU16 (sepUpperPacked.getD 0 cur) :=
                      unpackU16Opt_eq_some hUnp
                    rcases isStrictAsc_spec hAsc.1 with ⟨hGtCur, hPairwise⟩
                    have hLtNG := allLtBound_spec hAsc.2
                    have hCurOK : SymmRowOK nG sepUpperPacked sepByA cur := by
                      unfold SymmRowOK
                      rw [← hDecEq]
                      refine ⟨fun x hx => ⟨hGtCur x hx, hLtNG x hx⟩, hPairwise, fun v hsep => ?_⟩
                      unfold sepBit at hsep
                      simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hsep
                      let band := v / 256
                      let off := v % 256
                      let bMask := (sepByA.getD .empty cur).getD 0 band
                      have hMaskNe0 : bMask ≠ 0 := by
                        intro hm0
                        have hfalse : Nat.testBit bMask off = false := by simp [hm0]
                        have hBit : Nat.testBit bMask off = true := hsep.2
                        rw [hfalse] at hBit; simp at hBit
                      rcases (bstEntries_complete _ _ _ _ hEnt).2 band with hm0 | hInList
                      · exact False.elim (hMaskNe0 hm0)
                      · have hoff : off < 256 := Nat.mod_lt v (by decide)
                        have hvEq : band * 256 + off = v := by dsimp [band, off]; omega
                        have hRes := checkBandsForU_sound hp2Spec hBands hInList hoff hsep.2
                        simpa [hvEq] using hRes
                    refine ⟨by omega, fun u hu1 hu2 => ?_⟩
                    have huLe : u ≤ cur := by omega
                    rcases Nat.eq_or_lt_of_le huLe with rfl | huLt
                    · exact hCurOK
                    · exact hPrev u hu1 (lt_min huLt (by omega))
            · trivial
      · simp only [↓reduceIte, SymmRangeInv]
        have hge : uEnd ≤ cur := Nat.le_of_ble_eq_true hDone
        intro u hu1 hu2
        exact hPrev u hu1 (lt_min (lt_of_lt_of_le hu2 hge) hu2)

private theorem symmRange_extract {nG uLo uEnd : ℕ} {sepUpperPacked : BST ℕ}
    {sepByA : BST (BST ℕ)} {st : SymmRangeState}
    (hInv : SymmRangeInv nG uLo uEnd sepUpperPacked sepByA st) (hOk : st.isOk = true) :
    ∀ u, uLo ≤ u → u < uEnd → SymmRowOK nG sepUpperPacked sepByA u := by
  cases st with
  | ok => exact hInv
  | fail => simp [SymmRangeState.isOk] at hOk
  | cont _ => simp [SymmRangeState.isOk] at hOk

theorem checkBandsMatchUpperRange_sound {nG uLo uCnt : ℕ}
    {sepUpperPacked : BST ℕ} {sepByA : BST (BST ℕ)}
    (h : checkBandsMatchUpperRange nG uLo uCnt sepUpperPacked sepByA = true) :
    ∀ u, uLo ≤ u → u < min nG (uLo + uCnt) → SymmRowOK nG sepUpperPacked sepByA u := by
  rw [← capRangeEnd_eq_min nG uLo uCnt]
  exact iterateBLoop_of_isOk SymmRangeState.isOk
    (SymmRangeInv nG uLo (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA)
    bLoop12 (.cont uLo) h
    ⟨le_refl _, fun u hu1 hu2 => by omega⟩
    (symmRangeStep_inv nG uLo (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA pow256BST pow256BST_spec)
    (fun _ hInv hOk => symmRange_extract hInv hOk)

theorem checkRangeCovers_sound {nG : ℕ} {Q : ℕ → Prop} :
    ∀ (cur : ℕ) (chunks : List (ℕ × ℕ)),
      checkRangeCovers nG cur chunks = true →
      (∀ u < min nG cur, Q u) →
      (∀ p ∈ chunks, ∀ u, p.1 ≤ u → u < min nG (p.1 + p.2) → Q u) →
      ∀ u < nG, Q u
  | cur, [], hcov, hcur, _ => by
      unfold checkRangeCovers at hcov
      have hge : nG ≤ cur := Nat.le_of_ble_eq_true hcov
      intro u hu
      exact hcur u (lt_min hu (lt_of_lt_of_le hu hge))
  | cur, (uLo, uCnt) :: rest, hcov, hcur, hchunks => by
      unfold checkRangeCovers at hcov
      cases hle : Nat.ble uLo cur
      · rw [hle] at hcov; simp at hcov
      · rw [hle] at hcov
        simp only [↓reduceIte] at hcov
        have huLo : uLo ≤ cur := Nat.le_of_ble_eq_true hle
        let cur' := if Nat.ble cur (Nat.add uLo uCnt) then Nat.add uLo uCnt else cur
        refine checkRangeCovers_sound cur' rest hcov (fun u hu => ?_)
          (fun p hp => hchunks p (List.Mem.tail _ hp))
        by_cases hltCur : u < cur
        · exact hcur u (lt_min (lt_of_lt_of_le hu (min_le_left _ _)) hltCur)
        · have hgeCur : cur ≤ u := Nat.le_of_not_lt hltCur
          by_cases hbleP : cur ≤ uLo + uCnt
          · have hbleT : Nat.ble cur (Nat.add uLo uCnt) = true := Nat.ble_eq.mpr hbleP
            have hcurEq : cur' = uLo + uCnt := by simp [cur', hbleP]
            rw [hcurEq] at hu
            exact hchunks (uLo, uCnt) (List.Mem.head _) u (le_trans huLo hgeCur) hu
          · have hcurEq : cur' = cur := by simp [cur', hbleP]
            rw [hcurEq] at hu
            have : u < cur := lt_of_lt_of_le hu (min_le_right _ _)
            omega

/-- Soundness predicate for `sepRPacked`: every `b < nR` unpacks to a duplicate-free list of
indices `b1 < nR` satisfying `sepBit sepRByA b b1 = true`. -/
def RPackedSoundProp (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) : Prop :=
  ∀ b < nR,
    (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
    ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true

private def CheckRPackedInv (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) :
    CheckRPackedState → Prop
  | .ok => RPackedSoundProp nR sepRPacked sepRByA
  | .fail => True
  | .cont cur => ∀ b < min cur nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true

private theorem checkRPackedStep_inv (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ))
    (p2BST : BST ℕ) (hp2Spec : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : CheckRPackedState) (hst : CheckRPackedInv nR sepRPacked sepRByA st) :
    CheckRPackedInv nR sepRPacked sepRByA (checkRPackedStep nR sepRPacked sepRByA p2BST st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont cur =>
      unfold checkRPackedStep
      dsimp only
      cases hDone : Nat.ble nR cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltNR : cur < nR := (nat_ble_eq_false nR cur).mp hDone
        cases hUnp : unpackU16Opt (sepRPacked.getD 0 cur) with
        | none => trivial
        | some bs =>
            simp only []
            cases hAsc : Bool.not (Bool.and (isStrictAsc bs 0) (allLtBound nR bs))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
              have hAllSep_lem : ∀ ls : List ℕ,
                  checkRPackedStep.allSep sepRByA p2BST cur ls = true →
                  ∀ b1 ∈ ls, sepBit sepRByA cur b1 = true := by
                intro ls hls b1 hb1
                induction ls with
                | nil => nomatch hb1
                | cons hd tl ih =>
                    unfold checkRPackedStep.allSep at hls
                    cases hhd : sepBitFast sepRByA p2BST cur hd
                    · rw [hhd] at hls; simp at hls
                    · rw [hhd] at hls
                      simp only [↓reduceIte] at hls
                      rcases List.mem_cons.mp hb1 with rfl | htl
                      · rwa [sepBitFast_eq_sepBit_of_pow sepRByA p2BST hp2Spec] at hhd
                      · exact ih hls htl
              cases hSep : checkRPackedStep.allSep sepRByA p2BST cur bs
              · trivial
              · simp only [↓reduceIte, CheckRPackedInv, nat_add_eq]
                have hDec : bs = decodeU16 (sepRPacked.getD 0 cur) := unpackU16Opt_eq_some hUnp
                have hNodup : bs.Nodup :=
                  ((isStrictAsc_spec hAsc.1).2).imp fun hxy => Nat.ne_of_lt hxy
                have hLt := allLtBound_spec hAsc.2
                have hSepOk := hAllSep_lem bs hSep
                intro b hb
                have hbLe : b ≤ cur := by omega
                rcases Nat.eq_or_lt_of_le hbLe with rfl | hbLt
                · rw [← hDec]
                  exact ⟨hNodup, fun b1 hb1 => ⟨hLt b1 hb1, hSepOk b1 hb1⟩⟩
                · exact hst b (lt_min hbLt (by omega))
            · trivial
      · simp only [↓reduceIte, CheckRPackedInv]
        have hge : nR ≤ cur := Nat.le_of_ble_eq_true hDone
        intro b hb
        exact hst b (lt_min (lt_of_lt_of_le hb hge) hb)

private theorem checkRPacked_extract {nR : ℕ} {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    {st : CheckRPackedState}
    (hInv : CheckRPackedInv nR sepRPacked sepRByA st) (hOk : st.isOk = true) :
    RPackedSoundProp nR sepRPacked sepRByA := by
  cases st with
  | ok => exact hInv
  | fail => simp [CheckRPackedState.isOk] at hOk
  | cont _ => simp [CheckRPackedState.isOk] at hOk

theorem checkRPackedSound_sound {nR : ℕ} {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    (h : checkRPackedSound nR sepRPacked sepRByA = true) :
    RPackedSoundProp nR sepRPacked sepRByA :=
  iterateBLoop_of_isOk CheckRPackedState.isOk
    (CheckRPackedInv nR sepRPacked sepRByA)
    bLoop13 (.cont 0) h
    (fun b hb => by omega)
    (checkRPackedStep_inv nR sepRPacked sepRByA pow256BST pow256BST_spec)
    (fun _ hInv hOk => checkRPacked_extract hInv hOk)

end TruthMines.ShannonCapacitySevenCycle
