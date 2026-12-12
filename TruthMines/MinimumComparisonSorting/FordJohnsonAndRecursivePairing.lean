import TruthMines.MinimumComparisonSorting.BinaryInsertionAndFordJohnson

/-!
# Ford–Johnson Merge-Insertion and Recursive Pairing Amplification

This module constructs the full Ford–Johnson merge-insertion schedule in pure Lean 4
with an arbitrary sorting tree plugged into the recursive $\lfloor n / 2 \rfloor$-winner stage,
proving simultaneously:
1. **Recursive Merge-Insertion Pairing Amplification**:
   $$S(n) \le S(\lfloor n / 2 \rfloor) + F(n) - F(\lfloor n / 2 \rfloor)$$
   for every $n \in \mathbb{N}$ (propagating every suboptimality gap $F(m) - S(m) \ge \Delta$
   across all dyadic children $2m$ and $2m + 1$).
2. **Ford–Johnson Theorem**: $S(n) \le F(n)$ for every $n \in \mathbb{N}$.
3. **Exact Optimality Criteria**: $S(n) = F(n)$ whenever $\lceil \log_2(n!) \rceil = F(n)$,
   certifying in particular $S(20) = 62$, $S(21) = 66$, and $S(n) = F(n)$ for all $n \le 11$.
-/

namespace TruthMines.MinimumComparisonSorting

/-! ## Hadian–Ford–Johnson Doubling Identity and Jacobsthal Partition -/

lemma fordJohnsonStep_double {j : ℕ} (hj : 1 ≤ j) :
    fordJohnsonStep (2 * j) = 1 + fordJohnsonStep j := by
  set t := fordJohnsonStep j
  have hUpperJ : 3 * j ≤ 4 * 2 ^ t :=
    (fordJohnsonStep_characterization hj).mp (le_refl t)
  have hPowSucc : 2 ^ (1 + t) = 2 * 2 ^ t := by
    rw [Nat.add_comm 1 t, Nat.pow_succ]
    omega
  have hUpperDouble : fordJohnsonStep (2 * j) ≤ 1 + t := by
    rw [fordJohnsonStep_characterization (by omega : 1 ≤ 2 * j), hPowSucc]
    omega
  have hLowerDouble : 1 + t ≤ fordJohnsonStep (2 * j) := by
    rcases Nat.eq_zero_or_pos t with htZero | htPos
    · rw [htZero]
      by_contra hNot
      have hLeZero : fordJohnsonStep (2 * j) ≤ 0 := by omega
      have hChar := (fordJohnsonStep_characterization (by omega : 1 ≤ 2 * j)).mp hLeZero
      omega
    · obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hNotLeS : ¬ fordJohnsonStep j ≤ s := by
        change ¬ t ≤ s
        omega
      have hGtS : 4 * 2 ^ s < 3 * j := by
        by_contra hLe
        exact hNotLeS ((fordJohnsonStep_characterization hj).mpr (by omega))
      by_contra hNot
      have hLeSucc : fordJohnsonStep (2 * j) ≤ s + 1 := by omega
      have hChar := (fordJohnsonStep_characterization (by omega : 1 ≤ 2 * j)).mp hLeSucc
      have hPowS : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
      omega
  omega

/-- Exact pairing-and-odd-step decomposition of the Ford–Johnson sum:
$F(n) = F(\lfloor n / 2 \rfloor) + \lfloor n / 2 \rfloor + \sum_{i=1}^{\lceil n/2 \rceil - 1} \mathrm{step}(2i + 1)$. -/
lemma fordJohnsonComparisons_pairing_split (n : ℕ) :
    fordJohnsonComparisons n =
      fordJohnsonComparisons (n / 2) + n / 2 +
        ∑ i ∈ Finset.Ico 1 ((n + 1) / 2), fordJohnsonStep (2 * i + 1) := by
  induction n with
  | zero => simp [fordJohnsonComparisons]
  | succ k ih =>
      by_cases hEven : k % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        rcases Nat.eq_zero_or_pos m with rfl | hmPos
        · simp [fordJohnsonComparisons_one, fordJohnsonComparisons_zero]
        · have hDivA : (2 * m + 1) / 2 = m := by omega
          have hDivB : (2 * m) / 2 = m := by omega
          have hDivC : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [fordJohnsonComparisons_succ, ih, hDivA, hDivB, hDivC, hIco,
            Finset.sum_insert (by simp)]
          omega
      · obtain ⟨m, hkEq⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        subst hkEq
        have hSuccEq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        have hDivB : (2 * m + 1) / 2 = m := by omega
        have hDivC : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
        have hDivD : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [fordJohnsonComparisons_succ, ih, hDivB, hDivD, hSuccEq, hDivC,
          fordJohnsonStep_double (by omega : 1 ≤ m + 1), fordJohnsonComparisons_succ m]
        omega

/-- Jacobsthal sequence $J_0 = 0, J_1 = 1, J_{k+2} = J_{k+1} + 2 J_k$
($0, 1, 1, 3, 5, 11, 21, 43, \dots$). -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => jacobsthal (k + 1) + 2 * jacobsthal k

lemma jacobsthal_add_succ (k : ℕ) : jacobsthal k + jacobsthal (k + 1) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [jacobsthal]
      have hPow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      omega

lemma three_mul_jacobsthal (k : ℕ) :
    3 * jacobsthal k = if k % 2 = 0 then 2 ^ k - 1 else 2 ^ k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      have hSum := jacobsthal_add_succ m
      have hPowPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hPowSucc : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      by_cases hPar : m % 2 = 0
      · have hNextPar : (m + 1) % 2 ≠ 0 := by omega
        simp only [hPar, ↓reduceIte] at ih
        simp only [hNextPar, ↓reduceIte]
        omega
      · have hNextPar : (m + 1) % 2 = 0 := by omega
        simp only [hPar, ↓reduceIte] at ih
        simp only [hNextPar, ↓reduceIte]
        omega

lemma jacobsthal_mono (k : ℕ) : jacobsthal k ≤ jacobsthal (k + 1) := by
  rcases k with _ | m
  · simp [jacobsthal]
  · simp [jacobsthal]

lemma jacobsthal_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ jacobsthal k := by
  induction k with
  | zero => omega
  | succ m ih =>
      rcases m with _ | m'
      · simp [jacobsthal]
      · have hPrev := ih (by omega)
        have hMono := jacobsthal_mono (m' + 1)
        omega

lemma lt_jacobsthal_shift (r : ℕ) : r < jacobsthal (r + 2) := by
  induction r with
  | zero => decide
  | succ m ih =>
      have hRec : jacobsthal (m + 1 + 2) = jacobsthal (m + 2) + 2 * jacobsthal (m + 1) := rfl
      have hPos : 1 ≤ jacobsthal (m + 1) := jacobsthal_pos_of_pos (by omega)
      omega

/-- Every index $i \in [J_k, J_{k+1})$ with $k \ge 2$ has exact odd Ford–Johnson cost $k$. -/
lemma fordJohnsonStep_odd_eq_of_jacobsthal {k i : ℕ}
    (hk : 2 ≤ k) (hLo : jacobsthal k ≤ i) (hHi : i < jacobsthal (k + 1)) :
    fordJohnsonStep (2 * i + 1) = k := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
  have hJk := three_mul_jacobsthal (s + 2)
  have hJkSucc := three_mul_jacobsthal (s + 2 + 1)
  have hPowA : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
  have hPowB : 2 ^ (s + 2 + 1) = 2 * 2 ^ (s + 2) := by rw [Nat.pow_succ]; omega
  have hPowPos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  have hThreeLo : 2 ^ (s + 2) - 1 ≤ 3 * jacobsthal (s + 2) := by
    split_ifs at hJk <;> omega
  have hThreeHi : 3 * jacobsthal (s + 2 + 1) ≤ 2 ^ (s + 2 + 1) + 1 := by
    split_ifs at hJkSucc <;> omega
  have hUpper : fordJohnsonStep (2 * i + 1) ≤ s + 2 := by
    rw [fordJohnsonStep_characterization (by omega : 1 ≤ 2 * i + 1)]
    omega
  have hNotLower : ¬ fordJohnsonStep (2 * i + 1) ≤ s + 1 := by
    rw [fordJohnsonStep_characterization (by omega : 1 ≤ 2 * i + 1)]
    omega
  omega

/-! ## Bounded-Prefix Insertion Helper -/

/-- Insert `y` into `chain` before an optional upper-bound element `optW` using fuel `k`. -/
def insertBoundedElem {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n)) : CompTree n :=
  match optW with
  | none => binarySearchPrefix k y chain
  | some w =>
      let pref := chain.takeWhile (· ≠ w)
      let suff := chain.dropWhile (· ≠ w)
      (binarySearchPrefix k y pref).andThen (fun insPref => .leaf (insPref ++ suff))

lemma dropWhile_ne_mem {α : Type*} [DecidableEq α] {w : α} :
    ∀ {xs : List α}, w ∈ xs → ∃ tail, xs.dropWhile (· ≠ w) = w :: tail
  | [], h => nomatch h
  | x :: xs, h => by
      by_cases hxw : x = w
      · subst hxw
        exact ⟨xs, by simp [List.dropWhile]⟩
      · have hIn : w ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hRest
          · exact absurd rfl hxw
          · exact hRest
        have hCond : decide (x ≠ w) = true := decide_eq_true hxw
        simpa [List.dropWhile, hCond] using dropWhile_ne_mem hIn

lemma depth_insertBoundedElem_le {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n))
    (hLen : match optW with
      | none => chain.length + 1 ≤ 2 ^ k
      | some w => (chain.takeWhile (· ≠ w)).length + 1 ≤ 2 ^ k) :
    (insertBoundedElem k y optW chain).depth ≤ k := by
  cases optW with
  | none => exact depth_binarySearchPrefix_le k y chain hLen
  | some w =>
      dsimp only [insertBoundedElem] at hLen ⊢
      have hSub := depth_binarySearchPrefix_le k y (chain.takeWhile (· ≠ w)) hLen
      have hAnd := CompTree.depth_andThen_le
        (binarySearchPrefix k y (chain.takeWhile (· ≠ w)))
        (fun insPref => .leaf (insPref ++ chain.dropWhile (· ≠ w)))
        0 (fun _ _ => by simp [CompTree.depth])
      omega

lemma eval_insertBoundedElem_sorted {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n)) (v : Fin n → ℤ)
    (hInj : Function.Injective v) (hyNotMem : y ∉ chain)
    (hPair : chain.Pairwise (fun a b => v a < v b))
    (hBound : match optW with
      | none => chain.length + 1 ≤ 2 ^ k
      | some w => w ∈ chain ∧ v y < v w ∧ (chain.takeWhile (· ≠ w)).length + 1 ≤ 2 ^ k) :
    ((insertBoundedElem k y optW chain).eval v).Perm (y :: chain) ∧
      ((insertBoundedElem k y optW chain).eval v).Pairwise (fun a b => v a < v b) := by
  cases optW with
  | none =>
      exact eval_binarySearchPrefix_sorted k y chain v hInj hyNotMem hPair hBound
  | some w =>
      rcases hBound with ⟨hwMem, hyLtW, hPrefLen⟩
      dsimp only [insertBoundedElem]
      rw [CompTree.eval_andThen]
      dsimp only [CompTree.eval]
      set pref := chain.takeWhile (· ≠ w)
      set suff := chain.dropWhile (· ≠ w)
      have hSplit : pref ++ suff = chain := List.takeWhile_append_dropWhile
      have hPairSplit : (pref ++ suff).Pairwise (fun a b => v a < v b) := by
        simpa [hSplit] using hPair
      rw [List.pairwise_append] at hPairSplit
      rcases hPairSplit with ⟨hPairPref, hPairSuff, hCross⟩
      have hyNotPref : y ∉ pref := fun hm =>
        hyNotMem (hSplit ▸ List.mem_append_left suff hm)
      obtain ⟨hPermPref, hSortPref⟩ :=
        eval_binarySearchPrefix_sorted k y pref v hInj hyNotPref hPairPref hPrefLen
      obtain ⟨suffTail, hSuffEq⟩ := dropWhile_ne_mem hwMem
      have hSuffCons : suff = w :: suffTail := hSuffEq
      refine ⟨?_, ?_⟩
      · have hApp :
            ((binarySearchPrefix k y pref).eval v ++ suff).Perm ((y :: pref) ++ suff) :=
          hPermPref.append_right suff
        simpa [hSplit] using hApp
      · rw [List.pairwise_append]
        refine ⟨hSortPref, hPairSuff, ?_⟩
        intro u hu z hz
        rcases List.mem_cons.mp (hPermPref.mem_iff.mp hu) with rfl | huPref
        · rw [hSuffCons] at hz hPairSuff
          rw [List.pairwise_cons] at hPairSuff
          rcases List.mem_cons.mp hz with rfl | hzTail
          · exact hyLtW
          · exact lt_trans hyLtW (hPairSuff.1 z hzTail)
        · exact hCross u huPref z hz

/-! ## Prefix Length Bound and Phase Decision Trees -/

lemma takeWhile_length_add_tailWinners_le {n m : ℕ}
    (chain : List (Fin n)) (w : Fin m → Fin n) (idx : ℕ) (hIdx : idx < m)
    (v : Fin n → ℤ)
    (hInjW : Function.Injective w)
    (hOrdW : ∀ i j : Fin m, i < j → v (w i) < v (w j))
    (hMemW : ∀ j : Fin m, w j ∈ chain)
    (hPair : chain.Pairwise (fun a b => v a < v b)) :
    (chain.takeWhile (· ≠ w ⟨idx, hIdx⟩)).length + (m - idx) ≤ chain.length := by
  classical
  set target := w ⟨idx, hIdx⟩
  set pref := chain.takeWhile (· ≠ target)
  set suff := chain.dropWhile (· ≠ target)
  have hSplit : pref ++ suff = chain := List.takeWhile_append_dropWhile
  have hLenEq : pref.length + suff.length = chain.length := by
    rw [← List.length_append, hSplit]
  obtain ⟨suffTail, hSuffEq⟩ := dropWhile_ne_mem (hMemW ⟨idx, hIdx⟩)
  have hPairSplit : (pref ++ suff).Pairwise (fun a b => v a < v b) := by
    simpa [hSplit] using hPair
  rw [List.pairwise_append] at hPairSplit
  rcases hPairSplit with ⟨_, _, hCross⟩
  let tailFn : Fin (m - idx) → Fin n := fun d => w ⟨idx + (d : ℕ), by omega⟩
  have hTailInj : Function.Injective tailFn := by
    intro a b hab
    have hFin := hInjW hab
    have hVal := congrArg Fin.val hFin
    dsimp only at hVal
    exact Fin.ext (by omega)
  let tailList : List (Fin n) := (List.finRange (m - idx)).map tailFn
  have hTailNodup : tailList.Nodup := (List.nodup_finRange (m - idx)).map hTailInj
  have hTailSub : tailList.toFinset ⊆ suff.toFinset := by
    intro z hz
    rw [List.mem_toFinset] at hz ⊢
    rcases List.mem_map.mp hz with ⟨d, _, rfl⟩
    have hzChain : tailFn d ∈ pref ++ suff := by
      rw [hSplit]; exact hMemW ⟨idx + (d : ℕ), by omega⟩
    rcases List.mem_append.mp hzChain with hzPref | hzSuff
    · have hTargetInSuff : target ∈ suff := by
        change target ∈ chain.dropWhile (· ≠ w ⟨idx, hIdx⟩)
        rw [hSuffEq]
        exact List.mem_cons_self
      have hLtTarget : v (tailFn d) < v target :=
        hCross (tailFn d) hzPref target hTargetInSuff
      rcases Nat.eq_zero_or_pos (d : ℕ) with hdZero | hdPos
      · have hSame : tailFn d = target := by
          dsimp only [tailFn, target]
          congr 1
          exact Fin.ext (by simp [hdZero])
        rw [hSame] at hLtTarget
        exact absurd hLtTarget (lt_irrefl _)
      · have hGtTarget : v target < v (tailFn d) :=
          hOrdW ⟨idx, hIdx⟩ ⟨idx + (d : ℕ), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        exact absurd (lt_trans hLtTarget hGtTarget) (lt_irrefl _)
    · exact hzSuff
  have hCardLe : m - idx ≤ suff.length := by
    calc
      m - idx = tailList.length := by simp [tailList]
      _ = tailList.toFinset.card := (List.toFinset_card_of_nodup hTailNodup).symm
      _ ≤ suff.toFinset.card := Finset.card_le_card hTailSub
      _ ≤ suff.length := List.toFinset_card_le suff
  omega

/-- Generic comparison phase tree returning an arbitrary payload `α` at leaves. -/
inductive PhaseTree (n : ℕ) (α : Type) where
  | done (val : α) : PhaseTree n α
  | step (leftIdx rightIdx : Fin n) (ltNext gtNext : PhaseTree n α) : PhaseTree n α

def PhaseTree.depth {n : ℕ} {α : Type} : PhaseTree n α → ℕ
  | .done _ => 0
  | .step _ _ l r => 1 + max l.depth r.depth

def PhaseTree.eval {n : ℕ} {α : Type} : PhaseTree n α → (Fin n → ℤ) → α
  | .done val, _ => val
  | .step i j l r, v => if v i < v j then l.eval v else r.eval v

def PhaseTree.bind {n : ℕ} {α β : Type} :
    PhaseTree n α → (α → PhaseTree n β) → PhaseTree n β
  | .done val, f => f val
  | .step i j l r, f => .step i j (l.bind f) (r.bind f)

lemma PhaseTree.eval_bind {n : ℕ} {α β : Type} (p : PhaseTree n α)
    (f : α → PhaseTree n β) (v : Fin n → ℤ) :
    (p.bind f).eval v = (f (p.eval v)).eval v := by
  induction p with
  | done _ => rfl
  | step i j l r ihL ihR =>
      simp only [PhaseTree.bind, PhaseTree.eval]
      split_ifs <;> simp [ihL, ihR]

lemma PhaseTree.depth_bind_le {n : ℕ} {α β : Type} (p : PhaseTree n α)
    (f : α → PhaseTree n β) (d : ℕ) (hd : ∀ x, (f x).depth ≤ d) :
    (p.bind f).depth ≤ p.depth + d := by
  induction p with
  | done val =>
      simp only [PhaseTree.bind, PhaseTree.depth, zero_add]
      exact hd val
  | step _ _ l r ihL ihR =>
      simp only [PhaseTree.bind, PhaseTree.depth]
      omega

def PhaseTree.toCompTree {n : ℕ} : PhaseTree n (CompTree n) → CompTree n
  | .done t => t
  | .step i j l r => .branch i j l.toCompTree r.toCompTree

lemma PhaseTree.eval_toCompTree {n : ℕ} (p : PhaseTree n (CompTree n)) (v : Fin n → ℤ) :
    p.toCompTree.eval v = (p.eval v).eval v := by
  induction p with
  | done _ => rfl
  | step i j l r ihL ihR =>
      simp only [PhaseTree.toCompTree, CompTree.eval, PhaseTree.eval]
      split_ifs <;> simp [ihL, ihR]

def PhaseTree.leaves {n : ℕ} {α : Type} : PhaseTree n α → List α
  | .done val => [val]
  | .step _ _ l r => l.leaves ++ r.leaves

lemma PhaseTree.depth_bind_le_of_leaves {n : ℕ} {α β : Type} (p : PhaseTree n α)
    (f : α → PhaseTree n β) (d : ℕ) (hd : ∀ x ∈ p.leaves, (f x).depth ≤ d) :
    (p.bind f).depth ≤ p.depth + d := by
  induction p with
  | done val =>
      simp only [PhaseTree.bind, PhaseTree.depth, zero_add]
      exact hd val (by simp [PhaseTree.leaves])
  | step _ _ l r ihL ihR =>
      simp only [PhaseTree.bind, PhaseTree.depth]
      have hL := ihL (fun x hx => hd x (List.mem_append_left _ hx))
      have hR := ihR (fun x hx => hd x (List.mem_append_right _ hx))
      omega

lemma PhaseTree.depth_toCompTree_le {n : ℕ} (p : PhaseTree n (CompTree n)) (d : ℕ)
    (hd : ∀ t ∈ p.leaves, t.depth ≤ d) :
    p.toCompTree.depth ≤ p.depth + d := by
  induction p with
  | done t =>
      simp only [PhaseTree.toCompTree, PhaseTree.depth, zero_add]
      exact hd t (by simp [PhaseTree.leaves])
  | step _ _ l r ihL ihR =>
      simp only [PhaseTree.toCompTree, CompTree.depth, PhaseTree.depth]
      have hL := ihL (fun t ht => hd t (List.mem_append_left _ ht))
      have hR := ihR (fun t ht => hd t (List.mem_append_right _ ht))
      omega

/-- Lift a `CompTree m` along `g : Fin m → Fin n` into a `PhaseTree n (List (Fin m))`
returning the winning leaf permutation `t.eval (v ∘ g)`. -/
def liftCompTree {m n : ℕ} (g : Fin m → Fin n) : CompTree m → PhaseTree n (List (Fin m))
  | .leaf perm => .done perm
  | .branch i j l r => .step (g i) (g j) (liftCompTree g l) (liftCompTree g r)

lemma depth_liftCompTree {m n : ℕ} (g : Fin m → Fin n) (t : CompTree m) :
    (liftCompTree g t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ l r ihL ihR =>
      simp [liftCompTree, PhaseTree.depth, CompTree.depth, ihL, ihR]

lemma eval_liftCompTree {m n : ℕ} (g : Fin m → Fin n) (t : CompTree m) (v : Fin n → ℤ) :
    (liftCompTree g t).eval v = t.eval (v ∘ g) := by
  induction t with
  | leaf _ => rfl
  | branch i j l r ihL ihR =>
      simp only [liftCompTree, PhaseTree.eval, CompTree.eval, Function.comp_apply]
      split_ifs <;> simp [ihL, ihR]

/-- Phase 1 of Ford–Johnson: compare `m` disjoint pairs `(2p, 2p + 1)` in `m` comparisons,
returning `pairFn : Fin m → Fin n × Fin n` with `(loser, winner)` for each pair. -/
def buildPairsTree {n : ℕ} : (m : ℕ) → (hm : 2 * m ≤ n) → PhaseTree n (Fin m → Fin n × Fin n)
  | 0, _ => .done (fun p => p.elim0)
  | k + 1, hk =>
      let prev := buildPairsTree k (by omega)
      let leftElem : Fin n := ⟨2 * k, by omega⟩
      let rightElem : Fin n := ⟨2 * k + 1, by omega⟩
      prev.bind (fun fnPrev =>
        .step leftElem rightElem
          (.done (fun p =>
            if hLt : (p : ℕ) < k then fnPrev ⟨p, hLt⟩ else (leftElem, rightElem)))
          (.done (fun p =>
            if hLt : (p : ℕ) < k then fnPrev ⟨p, hLt⟩ else (rightElem, leftElem))))

lemma depth_buildPairsTree_le {n : ℕ} :
    ∀ (m : ℕ) (hm : 2 * m ≤ n), (buildPairsTree m hm).depth ≤ m
  | 0, _ => by simp [buildPairsTree, PhaseTree.depth]
  | k + 1, hk => by
      dsimp only [buildPairsTree]
      have ih := depth_buildPairsTree_le (n := n) k (by omega)
      refine le_trans (PhaseTree.depth_bind_le _ _ 1 (fun _ => le_refl 1)) ?_
      omega

lemma eval_buildPairsTree_spec {n : ℕ} (v : Fin n → ℤ) (hInj : Function.Injective v) :
    ∀ (m : ℕ) (hm : 2 * m ≤ n) (p : Fin m),
      let pair := (buildPairsTree m hm).eval v p
      v pair.1 < v pair.2 ∧
        ((pair.1 = ⟨2 * (p : ℕ), by omega⟩ ∧ pair.2 = ⟨2 * (p : ℕ) + 1, by omega⟩) ∨
         (pair.1 = ⟨2 * (p : ℕ) + 1, by omega⟩ ∧ pair.2 = ⟨2 * (p : ℕ), by omega⟩))
  | 0, _, p => p.elim0
  | k + 1, hk, p => by
      simp only [buildPairsTree, PhaseTree.eval_bind]
      set fnPrev := (buildPairsTree k (by omega)).eval v
      let leftElem : Fin n := ⟨2 * k, by omega⟩
      let rightElem : Fin n := ⟨2 * k + 1, by omega⟩
      dsimp only [PhaseTree.eval]
      by_cases hLtP : (p : ℕ) < k
      · split_ifs with hCmp
        · simpa [hLtP] using eval_buildPairsTree_spec v hInj k (by omega) ⟨p, hLtP⟩
        · simpa [hLtP] using eval_buildPairsTree_spec v hInj k (by omega) ⟨p, hLtP⟩
      · have hpEq : (p : ℕ) = k := by omega
        split_ifs with hCmp
        · simp only [hLtP, ↓reduceDIte]
          refine ⟨hCmp, Or.inl ⟨Fin.ext (by dsimp [leftElem]; omega),
            Fin.ext (by dsimp [rightElem]; omega)⟩⟩
        · simp only [hLtP, ↓reduceDIte]
          have hNe : leftElem ≠ rightElem := by
            intro hEq
            have hVal := congrArg Fin.val hEq
            dsimp only [leftElem, rightElem] at hVal
            omega
          have hGt : v rightElem < v leftElem := by
            rcases lt_trichotomy (v leftElem) (v rightElem) with h | h | h
            · exact absurd h hCmp
            · exact absurd (hInj h) hNe
            · exact h
          refine ⟨hGt, Or.inr ⟨Fin.ext (by dsimp [rightElem]; omega),
            Fin.ext (by dsimp [leftElem]; omega)⟩⟩

/-! ## Jacobsthal Group Insertion Schedule and Recursive Pairing Theorem -/

/-- Guarded version of `insertBoundedElem` whose worst-case depth is unconditionally `≤ k`. -/
def insertBoundedCap {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n)) : CompTree n :=
  match optW with
  | none =>
      if chain.length + 1 ≤ 2 ^ k then
        binarySearchPrefix k y chain
      else
        .leaf (y :: chain)
  | some w =>
      let pref := chain.takeWhile (· ≠ w)
      let suff := chain.dropWhile (· ≠ w)
      if pref.length + 1 ≤ 2 ^ k then
        (binarySearchPrefix k y pref).andThen (fun insPref => .leaf (insPref ++ suff))
      else
        .leaf (y :: chain)

lemma depth_insertBoundedCap_le {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n)) :
    (insertBoundedCap k y optW chain).depth ≤ k := by
  cases optW with
  | none =>
      dsimp only [insertBoundedCap]
      split_ifs with hCap
      · exact depth_binarySearchPrefix_le k y chain hCap
      · simp [CompTree.depth]
  | some w =>
      dsimp only [insertBoundedCap]
      split_ifs with hCap
      · have hSub := depth_binarySearchPrefix_le k y (chain.takeWhile (· ≠ w)) hCap
        have hAnd := CompTree.depth_andThen_le
          (binarySearchPrefix k y (chain.takeWhile (· ≠ w)))
          (fun insPref => .leaf (insPref ++ chain.dropWhile (· ≠ w)))
          0 (fun _ _ => by simp [CompTree.depth])
        omega
      · simp [CompTree.depth]

lemma eval_insertBoundedCap_eq {n : ℕ} (k : ℕ) (y : Fin n) (optW : Option (Fin n))
    (chain : List (Fin n))
    (hLen : match optW with
      | none => chain.length + 1 ≤ 2 ^ k
      | some w => (chain.takeWhile (· ≠ w)).length + 1 ≤ 2 ^ k) :
    insertBoundedCap k y optW chain = insertBoundedElem k y optW chain := by
  cases optW with
  | none =>
      dsimp only [insertBoundedCap, insertBoundedElem] at hLen ⊢
      split_ifs
      rfl
  | some w =>
      dsimp only [insertBoundedCap, insertBoundedElem] at hLen ⊢
      split_ifs
      rfl

/-- Insert loser indices `a + cnt - 1, ..., a` in descending order with comparison cap `k`. -/
def insertGroupDesc {n m r : ℕ} (k : ℕ) (w : Fin m → Fin n) (y : Fin r → Fin n)
    (a : ℕ) : ℕ → List (Fin n) → CompTree n
  | 0, chain => .leaf chain
  | cnt + 1, chain =>
      if hIdx : a + cnt < r then
        let optW : Option (Fin n) := if hM : a + cnt < m then some (w ⟨a + cnt, hM⟩) else none
        (insertBoundedCap k (y ⟨a + cnt, hIdx⟩) optW chain).andThen
          (insertGroupDesc k w y a cnt)
      else
        .leaf chain

lemma depth_insertGroupDesc_le {n m r : ℕ} (k : ℕ) (w : Fin m → Fin n) (y : Fin r → Fin n)
    (a : ℕ) : ∀ (cnt : ℕ) (chain : List (Fin n)),
      (insertGroupDesc k w y a cnt chain).depth ≤ cnt * k
  | 0, _ => by simp [insertGroupDesc, CompTree.depth]
  | cnt + 1, chain => by
      dsimp only [insertGroupDesc]
      by_cases hIdx : a + cnt < r
      · simp only [hIdx, ↓reduceDIte]
        set optW : Option (Fin n) := if hM : a + cnt < m then some (w ⟨a + cnt, hM⟩) else none
        have hStep := depth_insertBoundedCap_le k (y ⟨a + cnt, hIdx⟩) optW chain
        have hCont := CompTree.depth_andThen_le
          (insertBoundedCap k (y ⟨a + cnt, hIdx⟩) optW chain)
          (insertGroupDesc k w y a cnt) (cnt * k)
          (fun out _ => depth_insertGroupDesc_le k w y a cnt out)
        have hMul : (cnt + 1) * k = cnt * k + k := Nat.succ_mul cnt k
        omega
      · simp [hIdx, CompTree.depth]

/-- Descending list of `Fin r` indices `[a + cnt - 1, ..., a]` when `a + cnt ≤ r`. -/
def descLoserList {n r : ℕ} (y : Fin r → Fin n) (a : ℕ) :
    (cnt : ℕ) → (hBound : a + cnt ≤ r) → List (Fin n)
  | 0, _ => []
  | cnt + 1, hBound =>
      y ⟨a + cnt, by omega⟩ :: descLoserList y a cnt (by omega)

lemma length_descLoserList {n r : ℕ} (y : Fin r → Fin n) (a : ℕ) :
    ∀ (cnt : ℕ) (hBound : a + cnt ≤ r), (descLoserList y a cnt hBound).length = cnt
  | 0, _ => rfl
  | cnt + 1, hBound => by simp [descLoserList, length_descLoserList y a cnt (by omega)]

lemma mem_descLoserList_iff {n r : ℕ} {y : Fin r → Fin n} (hyInj : Function.Injective y)
    (a : ℕ) : ∀ (cnt : ℕ) (hBound : a + cnt ≤ r) (j : Fin r),
      y j ∈ descLoserList y a cnt hBound ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < a + cnt
  | 0, _, j => by simp [descLoserList]
  | cnt + 1, hBound, j => by
      simp only [descLoserList, List.mem_cons, hyInj.eq_iff, Fin.ext_iff]
      rw [mem_descLoserList_iff hyInj a cnt (by omega) j]
      omega

lemma eval_insertGroupDesc_sorted {n m r : ℕ} (k : ℕ)
    (w : Fin m → Fin n) (y : Fin r → Fin n) (v : Fin n → ℤ)
    (hInjV : Function.Injective v)
    (hInjW : Function.Injective w) (hInjY : Function.Injective y)
    (hDisjWY : ∀ (i : Fin m) (j : Fin r), w i ≠ y j)
    (hOrdW : ∀ i j : Fin m, i < j → v (w i) < v (w j))
    (hPairWY : ∀ (i : Fin m) (hi : (i : ℕ) < r), v (y ⟨i, hi⟩) < v (w i))
    (hrBound : r ≤ m + 1)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ r) (hPow : a + b ≤ 2 ^ k) :
    ∀ (cnt : ℕ) (hCnt : a + cnt ≤ b) (chain : List (Fin n)),
      chain.Pairwise (fun u z => v u < v z) →
      chain.length = m + a + (b - (a + cnt)) →
      (∀ i : Fin m, w i ∈ chain) →
      (∀ j : Fin r, (a ≤ (j : ℕ) ∧ (j : ℕ) < a + cnt) → y j ∉ chain) →
      ((insertGroupDesc k w y a cnt chain).eval v).Perm
          (descLoserList y a cnt (by omega) ++ chain) ∧
        ((insertGroupDesc k w y a cnt chain).eval v).Pairwise (fun u z => v u < v z)
  | 0, _, chain, hPair, _, _, _ => by
      simp [insertGroupDesc, descLoserList, CompTree.eval, hPair]
  | cnt + 1, hCnt, chain, hPair, hChainLen, hMemW, hAvoidY => by
      have hIdxR : a + cnt < r := by omega
      dsimp only [insertGroupDesc]
      simp only [hIdxR, ↓reduceDIte, CompTree.eval_andThen]
      have hyNotChain : y ⟨a + cnt, hIdxR⟩ ∉ chain :=
        hAvoidY ⟨a + cnt, hIdxR⟩ ⟨by dsimp; omega, by dsimp; omega⟩
      have hOneStep :
          ∃ nextChain : List (Fin n),
            (insertBoundedCap k (y ⟨a + cnt, hIdxR⟩)
              (if hM : a + cnt < m then some (w ⟨a + cnt, hM⟩) else none) chain).eval v =
                nextChain ∧
            nextChain.Perm (y ⟨a + cnt, hIdxR⟩ :: chain) ∧
            nextChain.Pairwise (fun u z => v u < v z) := by
        by_cases hM : a + cnt < m
        · simp only [hM, ↓reduceDIte]
          have hPref := takeWhile_length_add_tailWinners_le chain w (a + cnt) hM v
            hInjW hOrdW hMemW hPair
          have hCap : (chain.takeWhile (· ≠ w ⟨a + cnt, hM⟩)).length + 1 ≤ 2 ^ k := by omega
          rw [eval_insertBoundedCap_eq k (y ⟨a + cnt, hIdxR⟩) (some (w ⟨a + cnt, hM⟩)) chain hCap]
          obtain ⟨hP, hS⟩ := eval_insertBoundedElem_sorted k (y ⟨a + cnt, hIdxR⟩)
            (some (w ⟨a + cnt, hM⟩)) chain v hInjV hyNotChain hPair
            ⟨hMemW ⟨a + cnt, hM⟩, hPairWY ⟨a + cnt, hM⟩ hIdxR, hCap⟩
          exact ⟨_, rfl, hP, hS⟩
        · simp only [hM, ↓reduceDIte]
          have hCap : chain.length + 1 ≤ 2 ^ k := by omega
          rw [eval_insertBoundedCap_eq k (y ⟨a + cnt, hIdxR⟩) none chain hCap]
          obtain ⟨hP, hS⟩ := eval_insertBoundedElem_sorted k (y ⟨a + cnt, hIdxR⟩)
            none chain v hInjV hyNotChain hPair hCap
          exact ⟨_, rfl, hP, hS⟩
      rcases hOneStep with ⟨nextChain, hNextEq, hPermOne, hPairOne⟩
      rw [hNextEq]
      have hNextLen : nextChain.length = m + a + (b - (a + cnt)) := by
        have hEq := hPermOne.length_eq
        simp only [List.length_cons] at hEq
        omega
      have hNextMemW : ∀ i : Fin m, w i ∈ nextChain := fun i =>
        hPermOne.mem_iff.mpr (List.mem_cons_of_mem _ (hMemW i))
      have hNextAvoidY :
          ∀ j : Fin r, (a ≤ (j : ℕ) ∧ (j : ℕ) < a + cnt) → y j ∉ nextChain := by
        intro j hj hIn
        rcases List.mem_cons.mp (hPermOne.mem_iff.mp hIn) with hEqY | hInChain
        · have hFinEq := hInjY hEqY
          have hValEq := congrArg Fin.val hFinEq
          dsimp only at hValEq
          omega
        · exact hAvoidY j ⟨hj.1, by omega⟩ hInChain
      obtain ⟨hPermRest, hPairRest⟩ :=
        eval_insertGroupDesc_sorted k w y v hInjV hInjW hInjY hDisjWY hOrdW hPairWY
          hrBound a b hab hbr hPow cnt (by omega) nextChain hPairOne hNextLen
          hNextMemW hNextAvoidY
      refine ⟨?_, hPairRest⟩
      refine hPermRest.trans ?_
      simp only [descLoserList]
      have hStepA :
          (descLoserList y a cnt (by omega) ++ nextChain).Perm
            (descLoserList y a cnt (by omega) ++ (y ⟨a + cnt, hIdxR⟩ :: chain)) :=
        List.Perm.append_left _ hPermOne
      exact hStepA.trans List.perm_middle

lemma sum_Ico_add_Ico (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ i ∈ Finset.Ico a b, f i + ∑ i ∈ Finset.Ico b c, f i = ∑ i ∈ Finset.Ico a c, f i := by
  have hDisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_Ico] at hxA hxB
    omega
  have hUnion : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.sum_union hDisj, hUnion]

/-- Execute Jacobsthal batches for `k = startK, ..., startK + numGroups - 1`. -/
def jacobsthalBatches {n m r : ℕ} (w : Fin m → Fin n) (y : Fin r → Fin n) :
    ℕ → ℕ → List (Fin n) → CompTree n
  | _, 0, chain => .leaf chain
  | startK, numGroups + 1, chain =>
      let a := min (jacobsthal startK) r
      let b := min (jacobsthal (startK + 1)) r
      (insertGroupDesc startK w y a (b - a) chain).andThen
        (jacobsthalBatches w y (startK + 1) numGroups)

lemma depth_jacobsthalBatches_le {n m r : ℕ} (w : Fin m → Fin n) (y : Fin r → Fin n) :
    ∀ (startK numGroups : ℕ) (_hk : 2 ≤ startK) (chain : List (Fin n)),
      (jacobsthalBatches w y startK numGroups chain).depth ≤
        ∑ i ∈ Finset.Ico (min (jacobsthal startK) r)
          (min (jacobsthal (startK + numGroups)) r), fordJohnsonStep (2 * i + 1)
  | _, 0, _, _ => by simp [jacobsthalBatches, CompTree.depth]
  | startK, numGroups + 1, hk, chain => by
      dsimp only [jacobsthalBatches]
      set a := min (jacobsthal startK) r
      set b := min (jacobsthal (startK + 1)) r
      set cEnd := min (jacobsthal (startK + (numGroups + 1))) r
      have hab : a ≤ b := min_le_min_right r (jacobsthal_mono startK)
      have hMonoRest : ∀ d : ℕ, jacobsthal (startK + 1) ≤ jacobsthal (startK + 1 + d) := by
        intro d
        induction d with
        | zero => exact le_refl _
        | succ _ ih => exact le_trans ih (jacobsthal_mono _)
      have hEqIdx : startK + (numGroups + 1) = startK + 1 + numGroups := by omega
      have hbc : b ≤ cEnd := by
        dsimp only [b, cEnd]
        rw [hEqIdx]
        exact min_le_min_right r (hMonoRest numGroups)
      have hGrp := depth_insertGroupDesc_le startK w y a (b - a) chain
      have hRestBound :
          ∀ out ∈ (insertGroupDesc startK w y a (b - a) chain).leafOutputs,
            (jacobsthalBatches w y (startK + 1) numGroups out).depth ≤
              ∑ i ∈ Finset.Ico b cEnd, fordJohnsonStep (2 * i + 1) := by
        intro out _
        simpa [b, cEnd, hEqIdx] using
          depth_jacobsthalBatches_le w y (startK + 1) numGroups (by omega) out
      have hAnd := CompTree.depth_andThen_le
        (insertGroupDesc startK w y a (b - a) chain)
        (jacobsthalBatches w y (startK + 1) numGroups)
        (∑ i ∈ Finset.Ico b cEnd, fordJohnsonStep (2 * i + 1)) hRestBound
      have hSumFirst :
          ∑ i ∈ Finset.Ico a b, fordJohnsonStep (2 * i + 1) = (b - a) * startK := by
        have hConst : ∀ i ∈ Finset.Ico a b, fordJohnsonStep (2 * i + 1) = startK := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          have hBr : b ≤ r := min_le_right _ _
          have hAr : a < r := lt_of_lt_of_le (lt_of_le_of_lt hi.1 hi.2) hBr
          have haVal : a = jacobsthal startK := min_eq_left (le_of_lt (by
            by_contra hGe
            have hEqR : a = r := min_eq_right (by omega)
            omega))
          have hbLe : b ≤ jacobsthal (startK + 1) := min_le_left _ _
          exact fordJohnsonStep_odd_eq_of_jacobsthal hk (by omega) (by omega)
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]
      have hSumSplit := sum_Ico_add_Ico (fun i => fordJohnsonStep (2 * i + 1)) hab hbc
      omega

lemma eval_jacobsthalBatches_sorted {n m r : ℕ}
    (w : Fin m → Fin n) (y : Fin r → Fin n) (v : Fin n → ℤ)
    (hInjV : Function.Injective v)
    (hInjW : Function.Injective w) (hInjY : Function.Injective y)
    (hDisjWY : ∀ (i : Fin m) (j : Fin r), w i ≠ y j)
    (hOrdW : ∀ i j : Fin m, i < j → v (w i) < v (w j))
    (hPairWY : ∀ (i : Fin m) (hi : (i : ℕ) < r), v (y ⟨i, hi⟩) < v (w i))
    (hrBound : r ≤ m + 1) :
    ∀ (startK numGroups : ℕ) (_hk : 2 ≤ startK) (chain : List (Fin n)),
      let a := min (jacobsthal startK) r
      let cEnd := min (jacobsthal (startK + numGroups)) r
      chain.Pairwise (fun u z => v u < v z) →
      chain.length = m + a →
      (∀ i : Fin m, w i ∈ chain) →
      (∀ j : Fin r, a ≤ (j : ℕ) → y j ∉ chain) →
      ((jacobsthalBatches w y startK numGroups chain).eval v).Perm
          (descLoserList y a (cEnd - a) (by
            have hMono : ∀ d, jacobsthal startK ≤ jacobsthal (startK + d) := by
              intro d; induction d with
              | zero => exact le_refl _
              | succ _ ih => exact le_trans ih (jacobsthal_mono _)
            have hLe : a ≤ cEnd := min_le_min_right r (hMono numGroups)
            omega) ++ chain) ∧
        ((jacobsthalBatches w y startK numGroups chain).eval v).Pairwise
          (fun u z => v u < v z)
  | startK, 0, _, chain, hPair, _, _, _ => by
      simp [jacobsthalBatches, descLoserList, CompTree.eval, hPair]
  | startK, numGroups + 1, hk, chain, hPair, hChainLen, hMemW, hAvoidY => by
      dsimp only [jacobsthalBatches]
      rw [CompTree.eval_andThen]
      set a := min (jacobsthal startK) r
      set b := min (jacobsthal (startK + 1)) r
      set cEnd := min (jacobsthal (startK + (numGroups + 1))) r
      have hab : a ≤ b := min_le_min_right r (jacobsthal_mono startK)
      have hbr : b ≤ r := min_le_right _ _
      have hPow : a + b ≤ 2 ^ startK := by
        have hLoA : a ≤ jacobsthal startK := min_le_left _ _
        have hLoB : b ≤ jacobsthal (startK + 1) := min_le_left _ _
        have hSum := jacobsthal_add_succ startK
        omega
      obtain ⟨hPermGrp, hPairGrp⟩ :=
        eval_insertGroupDesc_sorted startK w y v hInjV hInjW hInjY hDisjWY hOrdW hPairWY
          hrBound a b hab hbr hPow (b - a) (by omega) chain hPair (by omega) hMemW
          (fun j hj => hAvoidY j hj.1)
      set midChain := (insertGroupDesc startK w y a (b - a) chain).eval v
      have hMidLen : midChain.length = m + b := by
        have hEq := hPermGrp.length_eq
        rw [List.length_append, length_descLoserList] at hEq
        omega
      have hMidMemW : ∀ i : Fin m, w i ∈ midChain := fun i =>
        hPermGrp.mem_iff.mpr (List.mem_append_right _ (hMemW i))
      have hMidAvoidY : ∀ j : Fin r, b ≤ (j : ℕ) → y j ∉ midChain := by
        intro j hj hIn
        rcases List.mem_append.mp (hPermGrp.mem_iff.mp hIn) with hInDesc | hInChain
        · have hRange := (mem_descLoserList_iff hInjY a (b - a) (by omega) j).mp hInDesc
          omega
        · exact hAvoidY j (le_trans hab hj) hInChain
      have hIdxEq : startK + 1 + numGroups = startK + (numGroups + 1) := by omega
      obtain ⟨hPermRest, hPairRest⟩ :=
        eval_jacobsthalBatches_sorted w y v hInjV hInjW hInjY hDisjWY hOrdW hPairWY
          hrBound (startK + 1) numGroups (by omega) midChain hPairGrp hMidLen
          hMidMemW hMidAvoidY
      refine ⟨?_, hPairRest⟩
      have hMonoRest : ∀ d : ℕ, jacobsthal (startK + 1) ≤ jacobsthal (startK + 1 + d) := by
        intro d; induction d with
        | zero => exact le_refl _
        | succ _ ih => exact le_trans ih (jacobsthal_mono _)
      have hbc : b ≤ cEnd := by
        dsimp only [b, cEnd]
        rw [← hIdxEq]
        exact min_le_min_right r (hMonoRest numGroups)
      have hPermRest' :
          ((jacobsthalBatches w y (startK + 1) numGroups midChain).eval v).Perm
            (descLoserList y b (cEnd - b) (by omega) ++ midChain) := by
        simpa [b, cEnd, hIdxEq] using hPermRest
      refine hPermRest'.trans ?_
      have hStep :
          (descLoserList y b (cEnd - b) (by omega) ++ midChain).Perm
            (descLoserList y b (cEnd - b) (by omega) ++
              (descLoserList y a (b - a) (by omega) ++ chain)) :=
        List.Perm.append_left (descLoserList y b (cEnd - b) (by omega)) hPermGrp
      refine hStep.trans ?_
      rw [← List.append_assoc]
      refine List.Perm.append_right chain ?_
      have hDescSplit :
          ∀ (dLeft dRight : ℕ) (hAll : a + (dLeft + dRight) ≤ r),
            descLoserList y (a + dLeft) dRight (by omega) ++ descLoserList y a dLeft (by omega) =
              descLoserList y a (dLeft + dRight) hAll := by
        intro dLeft dRight
        induction dRight with
        | zero => intro _; simp [descLoserList]
        | succ cntRight ih =>
            intro hAll
            simp only [descLoserList, List.cons_append]
            congr 1
            · congr 1; exact Fin.ext (by dsimp; omega)
            · exact ih (by omega)
      have hEqSum : (b - a) + (cEnd - b) = cEnd - a := by omega
      have hEqAB : a + (b - a) = b := by omega
      have hConcat := hDescSplit (b - a) (cEnd - b) (by omega)
      simpa [hEqAB, hEqSum] using List.Perm.of_eq hConcat


/-! ## Assembly of Recursive Merge-Insertion Pairing and Ford–Johnson Optimality -/

lemma perm_finRange_of_length_and_pairwise {n : ℕ} {v : Fin n → ℤ} {out : List (Fin n)}
    (hLen : out.length = n) (hPair : out.Pairwise (fun u z => v u < v z)) :
    out.Perm (List.finRange n) := by
  have hNodup : out.Nodup := by
    rw [List.Nodup]
    exact hPair.imp (fun hLt hEq => by subst hEq; exact lt_irrefl _ hLt)
  have hCard : out.toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup hNodup, hLen, Fintype.card_fin]
  have hUniv : out.toFinset = Finset.univ := Finset.eq_univ_of_card out.toFinset hCard
  refine (List.perm_ext_iff_of_nodup hNodup (List.nodup_finRange n)).mpr ?_
  intro x
  have hx : x ∈ out := List.mem_toFinset.mp (by rw [hUniv]; exact Finset.mem_univ x)
  simp [hx]

/-- Full merge-insertion decision tree on `n ≥ 2` elements parameterized by an arbitrary
sorting tree `tWin` on the `n / 2` pair winners. -/
def recursivePairingTree (n : ℕ) (hn : 2 ≤ n) (tWin : CompTree (n / 2)) : CompTree n :=
  let m := n / 2
  let r := (n + 1) / 2
  let hm : 2 * m ≤ n := by omega
  let phase : PhaseTree n (CompTree n) :=
    (buildPairsTree m hm).bind (fun pairFn =>
      let winMap : Fin m → Fin n := fun p => (pairFn p).2
      (liftCompTree winMap tWin).bind (fun winOrder =>
        if hOrderLen : winOrder.length = m then
          let idxAt : Fin m → Fin m := fun i => winOrder[(i : ℕ)]'(by omega)
          let w : Fin m → Fin n := fun i => (pairFn (idxAt i)).2
          let y : Fin r → Fin n := fun j =>
            if hLt : (j : ℕ) < m then
              (pairFn (idxAt ⟨j, hLt⟩)).1
            else
              ⟨2 * m, by omega⟩
          let initChain : List (Fin n) := y ⟨0, by omega⟩ :: (List.finRange m).map w
          .done (jacobsthalBatches w y 2 r initChain)
        else
          .done (.leaf [])))
  phase.toCompTree

lemma depth_recursivePairingTree_le (n : ℕ) (hn : 2 ≤ n) (tWin : CompTree (n / 2)) :
    (recursivePairingTree n hn tWin).depth ≤
      tWin.depth + (fordJohnsonComparisons n - fordJohnsonComparisons (n / 2)) := by
  dsimp only [recursivePairingTree]
  let m := n / 2
  let r := (n + 1) / 2
  have hm : 2 * m ≤ n := by omega
  have hrPos : 1 ≤ r := by omega
  have hMinStart : min (jacobsthal 2) r = 1 := by
    change min 1 r = 1
    exact min_eq_left hrPos
  have hMinEnd : min (jacobsthal (2 + r)) r = r := by
    have hLt := lt_jacobsthal_shift r
    have hAdd : 2 + r = r + 2 := by omega
    rw [hAdd]
    exact min_eq_right (le_of_lt hLt)
  let tailSum := ∑ i ∈ Finset.Ico 1 r, fordJohnsonStep (2 * i + 1)
  let leafStep : (Fin m → Fin n × Fin n) → List (Fin m) → PhaseTree n (CompTree n) :=
    fun pairFn winOrder =>
      if hOrderLen : winOrder.length = m then
        let idxAt : Fin m → Fin m := fun i => winOrder[(i : ℕ)]'(by omega)
        let w : Fin m → Fin n := fun i => (pairFn (idxAt i)).2
        let y : Fin r → Fin n := fun j =>
          if hLt : (j : ℕ) < m then
            (pairFn (idxAt ⟨j, hLt⟩)).1
          else
            ⟨2 * m, by omega⟩
        let initChain : List (Fin n) := y ⟨0, by omega⟩ :: (List.finRange m).map w
        .done (jacobsthalBatches w y 2 r initChain)
      else
        .done (.leaf [])
  let innerFn : (Fin m → Fin n × Fin n) → PhaseTree n (CompTree n) := fun pairFn =>
    (liftCompTree (fun p => (pairFn p).2) tWin).bind (leafStep pairFn)
  have hPhaseDepth : ((buildPairsTree (n := n) m hm).bind innerFn).depth ≤ m + tWin.depth := by
    have hPairs := depth_buildPairsTree_le (n := n) m hm
    have hInner : ∀ pairFn, (innerFn pairFn).depth ≤ tWin.depth := by
      intro pairFn
      dsimp only [innerFn]
      have hLift := depth_liftCompTree (fun p => (pairFn p).2) tWin
      have hBind := PhaseTree.depth_bind_le (liftCompTree (fun p => (pairFn p).2) tWin)
        (leafStep pairFn) 0
        (fun winOrder => by
          dsimp only [leafStep]
          split_ifs <;> simp [PhaseTree.depth])
      omega
    have hAll := PhaseTree.depth_bind_le (buildPairsTree (n := n) m hm) innerFn tWin.depth hInner
    omega
  have hLeafBound :
      ∀ t ∈ ((buildPairsTree (n := n) m hm).bind innerFn).leaves, t.depth ≤ tailSum := by
    have hLeavesBind : ∀ {α β : Type} (p : PhaseTree n α) (f : α → PhaseTree n β) (z : β),
        z ∈ (p.bind f).leaves → ∃ x ∈ p.leaves, z ∈ (f x).leaves := by
      intro α β p f z hz
      induction p with
      | done val => exact ⟨val, by simp [PhaseTree.leaves], hz⟩
      | step _ _ l rt ihL ihR =>
          simp only [PhaseTree.bind, PhaseTree.leaves, List.mem_append] at hz ⊢
          rcases hz with hL | hR
          · rcases ihL hL with ⟨x, hx, hzx⟩
            exact ⟨x, Or.inl hx, hzx⟩
          · rcases ihR hR with ⟨x, hx, hzx⟩
            exact ⟨x, Or.inr hx, hzx⟩
    intro t ht
    rcases hLeavesBind (buildPairsTree (n := n) m hm) innerFn t ht with ⟨pairFn, _, htInner⟩
    rcases hLeavesBind (liftCompTree (fun p => (pairFn p).2) tWin) (leafStep pairFn) t htInner with
      ⟨winOrder, _, htLeaf⟩
    dsimp only [leafStep] at htLeaf
    by_cases hOrderLen : winOrder.length = m
    · simp only [hOrderLen, ↓reduceDIte, PhaseTree.leaves, List.mem_singleton] at htLeaf
      subst htLeaf
      refine le_trans (depth_jacobsthalBatches_le _ _ 2 r (by omega) _) ?_
      simp [hMinStart, hMinEnd, tailSum]
    · simp only [hOrderLen, ↓reduceDIte, PhaseTree.leaves, List.mem_singleton] at htLeaf
      subst htLeaf
      exact Nat.zero_le _
  have hToComp := PhaseTree.depth_toCompTree_le ((buildPairsTree (n := n) m hm).bind innerFn)
    tailSum hLeafBound
  have hSplit := fordJohnsonComparisons_pairing_split n
  change (((buildPairsTree (n := n) m hm).bind innerFn).toCompTree).depth ≤ _
  dsimp only [m, r, tailSum] at hPhaseDepth hToComp ⊢
  omega

lemma sorts_recursivePairingTree (n : ℕ) (hn : 2 ≤ n) (tWin : CompTree (n / 2))
    (hSortsWin : tWin.Sorts) :
    (recursivePairingTree n hn tWin).Sorts := by
  intro v hInj
  dsimp only [recursivePairingTree]
  rw [PhaseTree.eval_toCompTree, PhaseTree.eval_bind]
  let m := n / 2
  let r := (n + 1) / 2
  have hm : 2 * m ≤ n := by omega
  have hmPos : 1 ≤ m := by omega
  have hrPos : 1 ≤ r := by omega
  have hrBound : r ≤ m + 1 := by omega
  set pairFn := (buildPairsTree (n := n) m hm).eval v
  have hPairSpec : ∀ p : Fin m,
      v (pairFn p).1 < v (pairFn p).2 ∧
      ((pairFn p).1 : ℕ) / 2 = (p : ℕ) ∧
      ((pairFn p).2 : ℕ) / 2 = (p : ℕ) ∧
      (pairFn p).1 ≠ (pairFn p).2 := by
    intro p
    obtain ⟨hLt, hCases⟩ := eval_buildPairsTree_spec v hInj m hm p
    refine ⟨hLt, ?_, ?_, ?_⟩
    · rcases hCases with ⟨hA, _⟩ | ⟨hA, _⟩
      · rw [hA]; dsimp; omega
      · rw [hA]; dsimp; omega
    · rcases hCases with ⟨_, hB⟩ | ⟨_, hB⟩
      · rw [hB]; dsimp; omega
      · rw [hB]; dsimp; omega
    · intro hEq
      have hVal := congrArg Fin.val hEq
      rcases hCases with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB] at hVal; dsimp at hVal; omega
      · rw [hA, hB] at hVal; dsimp at hVal; omega
  let winMap : Fin m → Fin n := fun p => (pairFn p).2
  have hWinMapInj : Function.Injective winMap := by
    intro p q hpq
    have hDivP := (hPairSpec p).2.2.1
    have hDivQ := (hPairSpec q).2.2.1
    have hVal : ((pairFn p).2 : ℕ) = ((pairFn q).2 : ℕ) := congrArg Fin.val hpq
    exact Fin.ext (by omega)
  rw [PhaseTree.eval_bind, eval_liftCompTree]
  set winOrder := tWin.eval (v ∘ winMap)
  have hWinSort : IsSortedFor m (v ∘ winMap) winOrder :=
    hSortsWin (v ∘ winMap) (hInj.comp hWinMapInj)
  have hOrderLen : winOrder.length = m := by simpa using hWinSort.1.length_eq
  have hOrderNodup : winOrder.Nodup :=
    hWinSort.1.nodup_iff.mpr (List.nodup_finRange m)
  simp only [show winOrder.length = n / 2 from hOrderLen, ↓reduceDIte, PhaseTree.eval]
  let idxAt : Fin m → Fin m := fun i => winOrder[(i : ℕ)]'(by omega)
  have hIdxInj : Function.Injective idxAt := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hOrderNodup).mp hij)
  let w : Fin m → Fin n := fun i => (pairFn (idxAt i)).2
  let y : Fin r → Fin n := fun j =>
    if hLt : (j : ℕ) < m then
      (pairFn (idxAt ⟨j, hLt⟩)).1
    else
      ⟨2 * m, by omega⟩
  have hInjW : Function.Injective w := by
    intro i j hij
    exact hIdxInj (hWinMapInj hij)
  have hDivY : ∀ j : Fin r,
      if hLt : (j : ℕ) < m then ((y j : ℕ) / 2) = (idxAt ⟨j, hLt⟩ : ℕ)
      else ((y j : ℕ) / 2) = m := by
    intro j
    by_cases hLt : (j : ℕ) < m
    · simp only [y, hLt, ↓reduceDIte]
      exact (hPairSpec (idxAt ⟨j, hLt⟩)).2.1
    · simp [y, hLt]
  have hInjY : Function.Injective y := by
    intro i j hij
    have hVal : (y i : ℕ) = (y j : ℕ) := congrArg Fin.val hij
    have hDi := hDivY i
    have hDj := hDivY j
    by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
    · simp only [hi, hj, ↓reduceDIte] at hDi hDj
      have hEqIdx : idxAt ⟨i, hi⟩ = idxAt ⟨j, hj⟩ := Fin.ext (by omega)
      have hFinEq := hIdxInj hEqIdx
      have hNatEq : (i : ℕ) = (j : ℕ) := congrArg (fun u : Fin m => (u : ℕ)) hFinEq
      exact Fin.ext hNatEq
    · simp only [hi, hj, ↓reduceDIte] at hDi hDj
      have hLtIdx : (idxAt ⟨i, hi⟩ : ℕ) < m := (idxAt ⟨i, hi⟩).isLt
      omega
    · simp only [hi, hj, ↓reduceDIte] at hDi hDj
      have hLtIdx : (idxAt ⟨j, hj⟩ : ℕ) < m := (idxAt ⟨j, hj⟩).isLt
      omega
    · exact Fin.ext (by omega)
  have hDisjWY : ∀ (i : Fin m) (j : Fin r), w i ≠ y j := by
    intro i j hEq
    have hVal : (w i : ℕ) = (y j : ℕ) := congrArg Fin.val hEq
    have hDw : (w i : ℕ) / 2 = (idxAt i : ℕ) := (hPairSpec (idxAt i)).2.2.1
    have hDj := hDivY j
    by_cases hj : (j : ℕ) < m
    · simp only [hj, ↓reduceDIte] at hDj
      have hEqIdx : idxAt i = idxAt ⟨j, hj⟩ := Fin.ext (by omega)
      simp only [w, y, hj, ↓reduceDIte, ← hEqIdx] at hEq
      exact (hPairSpec (idxAt i)).2.2.2 hEq.symm
    · simp only [hj, ↓reduceDIte] at hDj
      have hLtIdx : (idxAt i : ℕ) < m := (idxAt i).isLt
      omega
  have hOrdW : ∀ i j : Fin m, i < j → v (w i) < v (w j) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hWinSort.2 (i : ℕ) (j : ℕ)
      (by rw [hOrderLen]; exact i.isLt) (by rw [hOrderLen]; exact j.isLt) hij
  have hPairWY : ∀ (i : Fin m) (hi : (i : ℕ) < r), v (y ⟨i, hi⟩) < v (w i) := by
    intro i hi
    simp only [y, i.isLt, ↓reduceDIte, w]
    exact (hPairSpec (idxAt i)).1
  let initChain : List (Fin n) := y ⟨0, by omega⟩ :: (List.finRange m).map w
  have hMinStart : min (jacobsthal 2) r = 1 := by
    change min 1 r = 1
    exact min_eq_left hrPos
  have hMinEnd : min (jacobsthal (2 + r)) r = r := by
    have hLt := lt_jacobsthal_shift r
    have hAdd : 2 + r = r + 2 := by omega
    rw [hAdd]
    exact min_eq_right (le_of_lt hLt)
  have hInitPair : initChain.Pairwise (fun u z => v u < v z) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      have hZeroW : v (y ⟨0, by omega⟩) < v (w ⟨0, hmPos⟩) := hPairWY ⟨0, hmPos⟩ (by omega)
      rcases Nat.eq_zero_or_pos (i : ℕ) with hiZero | hiPos
      · have hiEq : i = ⟨0, hmPos⟩ := Fin.ext hiZero
        simpa [hiEq] using hZeroW
      · exact lt_trans hZeroW (hOrdW ⟨0, hmPos⟩ i hiPos)
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange m).imp (fun {i j} hij => hOrdW i j hij)
  have hInitLen : initChain.length = m + min (jacobsthal 2) r := by
    rw [hMinStart]
    simp [initChain]
  have hInitMemW : ∀ i : Fin m, w i ∈ initChain := fun i =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))
  have hInitAvoidY : ∀ j : Fin r, min (jacobsthal 2) r ≤ (j : ℕ) → y j ∉ initChain := by
    rw [hMinStart]
    intro j hj hIn
    rcases List.mem_cons.mp hIn with hEqZero | hInW
    · have hFinEq := hInjY hEqZero
      have hVal := congrArg Fin.val hFinEq
      dsimp only at hVal
      omega
    · rcases List.mem_map.mp hInW with ⟨i, _, hiEq⟩
      exact hDisjWY i j hiEq
  obtain ⟨hPermOut, hPairOut⟩ :=
    eval_jacobsthalBatches_sorted w y v hInj hInjW hInjY hDisjWY hOrdW hPairWY
      hrBound 2 r (by omega) initChain hInitPair hInitLen hInitMemW hInitAvoidY
  set out := (jacobsthalBatches w y 2 r initChain).eval v
  have hOutLen : out.length = n := by
    have hEq := hPermOut.length_eq
    rw [List.length_append, length_descLoserList] at hEq
    simp only [hMinStart, hMinEnd, initChain, List.length_cons, List.length_map,
      List.length_finRange] at hEq
    omega
  exact ⟨perm_finRange_of_length_and_pairwise hOutLen hPairOut, hPairOut⟩

/-- **Recursive Merge-Insertion Pairing Amplification**:
if $\lfloor n / 2 \rfloor$ elements can be sorted in `c` comparisons, then `n` elements
can be sorted in $c + (F(n) - F(\lfloor n / 2 \rfloor))$ comparisons. -/
theorem sortableIn_recursive_pairing {n c : ℕ} (hHalf : SortableIn (n / 2) c) :
    SortableIn n (c + (fordJohnsonComparisons n - fordJohnsonComparisons (n / 2))) := by
  by_cases hn : 2 ≤ n
  · rcases hHalf with ⟨tWin, hSorts, hDepth⟩
    refine ⟨recursivePairingTree n hn tWin, sorts_recursivePairingTree n hn tWin hSorts, ?_⟩
    have hD := depth_recursivePairingTree_le n hn tWin
    omega
  · rcases n with _ | _ | _
    · exact sortableIn_zero.mono (by omega)
    · refine ⟨.leaf [⟨0, by omega⟩], ?_, by simp [CompTree.depth]⟩
      intro v _
      simp [IsSortedFor, CompTree.eval, List.finRange_succ, List.finRange_zero]
    · omega

/-- **Recursive Pairing Amplification Inequality**:
$S(n) \le S(\lfloor n / 2 \rfloor) + (F(n) - F(\lfloor n / 2 \rfloor))$ for every $n \in \mathbb{N}$.
Equivalently, since $F(\lfloor n / 2 \rfloor) \le F(n)$,
$S(n) + F(\lfloor n / 2 \rfloor) \le S(\lfloor n / 2 \rfloor) + F(n)$. -/
theorem minSortingComparisons_recursive_pairing (n : ℕ) :
    minSortingComparisons n ≤
      minSortingComparisons (n / 2) +
        (fordJohnsonComparisons n - fordJohnsonComparisons (n / 2)) :=
  minSortingComparisons_le_of_sortableIn
    (sortableIn_recursive_pairing
      (sortableIn_minSortingComparisons (sortableIn_exists (n / 2))))

lemma fordJohnsonComparisons_half_le (n : ℕ) :
    fordJohnsonComparisons (n / 2) ≤ fordJohnsonComparisons n := by
  have h := fordJohnsonComparisons_pairing_split n
  omega

theorem minSortingComparisons_add_fordJohnson_half_le (n : ℕ) :
    minSortingComparisons n + fordJohnsonComparisons (n / 2) ≤
      minSortingComparisons (n / 2) + fordJohnsonComparisons n := by
  have hRec := minSortingComparisons_recursive_pairing n
  have hHalf := fordJohnsonComparisons_half_le n
  omega

/-- Constructive Ford–Johnson theorem in `SortableIn` form:
every `n` is sortable in `fordJohnsonComparisons n` worst-case comparisons. -/
theorem sortableIn_fordJohnsonComparisons (n : ℕ) :
    SortableIn n (fordJohnsonComparisons n) := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : 2 ≤ k
      · have hHalfLt : k / 2 < k := Nat.div_lt_self (by omega) (by omega)
        have hSub := sortableIn_recursive_pairing (ih (k / 2) hHalfLt)
        have hLe := fordJohnsonComparisons_half_le k
        exact hSub.mono (by omega)
      · rcases k with _ | _ | _
        · simpa [fordJohnsonComparisons_zero] using sortableIn_zero
        · simpa [fordJohnsonComparisons_one] using
            (show SortableIn 1 0 from by
              refine ⟨.leaf [⟨0, by omega⟩], ?_, by simp [CompTree.depth]⟩
              intro v _
              simp [IsSortedFor, CompTree.eval, List.finRange_succ, List.finRange_zero])
        · omega

/-- **Ford–Johnson Upper Bound Theorem** (Ford & Johnson 1959):
$S(n) \le F(n)$ for every $n \in \mathbb{N}$. -/
theorem minSortingComparisons_le_fordJohnsonComparisons (n : ℕ) :
    minSortingComparisons n ≤ fordJohnsonComparisons n :=
  minSortingComparisons_le_of_sortableIn (sortableIn_fordJohnsonComparisons n)

/-- Whenever the information-theoretic lower bound $\lceil \log_2(n!) \rceil$ coincides
with the Ford–Johnson count $F(n)$, merge-insertion is worst-case optimal: $S(n) = F(n)$. -/
theorem minSortingComparisons_eq_fordJohnson_of_eq_infoLowerBound {n : ℕ}
    (hEq : infoLowerBound n = fordJohnsonComparisons n) :
    minSortingComparisons n = fordJohnsonComparisons n :=
  le_antisymm (minSortingComparisons_le_fordJohnsonComparisons n)
    (hEq ▸ infoLowerBound_le_minSortingComparisons n)

/-- Merge-insertion coincides with the information bound for all $n \le 11$. -/
theorem minSortingComparisons_eq_fordJohnson_of_le_11 {n : ℕ} (hn : n ≤ 11) :
    minSortingComparisons n = fordJohnsonComparisons n := by
  refine minSortingComparisons_eq_fordJohnson_of_eq_infoLowerBound ?_
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | decide | omega

/-- Exact worst-case comparison count for $n = 20$: $S(20) = F(20) = \lceil \log_2(20!) \rceil = 62$. -/
theorem minSortingComparisons_20 : minSortingComparisons 20 = 62 := by
  have hEq : minSortingComparisons 20 = fordJohnsonComparisons 20 :=
    minSortingComparisons_eq_fordJohnson_of_eq_infoLowerBound (by decide)
  have hVal : fordJohnsonComparisons 20 = 62 := by decide
  omega

/-- Exact worst-case comparison count for $n = 21$: $S(21) = F(21) = \lceil \log_2(21!) \rceil = 66$. -/
theorem minSortingComparisons_21 : minSortingComparisons 21 = 66 := by
  have hEq : minSortingComparisons 21 = fordJohnsonComparisons 21 :=
    minSortingComparisons_eq_fordJohnson_of_eq_infoLowerBound (by decide)
  have hVal : fordJohnsonComparisons 21 = 66 := by decide
  omega

end TruthMines.MinimumComparisonSorting
