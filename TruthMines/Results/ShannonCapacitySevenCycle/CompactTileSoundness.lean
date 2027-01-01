module

public import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.TileSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.ShardHelpers
public import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileEvaluator

/-!
# Soundness of `CompactTileEvaluator` for `C₇^{\boxtimes d}`

Proves pure-kernel soundness of the pure-bitwise `PTree` tile verifier (`checkCompactTileAux` and
`checkCompactTileBatch`), establishing `tileRectOK_of_compactBatch` via `Nat.testBit` monotonicity
and `TruthMines.Core.Verification.PureKernelStreamSoundness`:

1. Linear-AST `Depth`-driven `BST` lookup (`bstLookupD_eq`, `bstGet14_eq`), `bstOfSortedLen_getD`,
   `sepBitBw_eq`, and unconditional adaptive-fuel `unpackPairsBw_eq` (`= unpackPairsFO`).
2. `256`-bit band-grouped bitwise-OR (`groupByBandOr_spec`, `evalBandGroupsOr_hit`) for both
   left-column separation bitmasks and right-row `(nCols · vCnt)`-bit collision masks.
3. `4`-column-skipping sparse chunk extraction (`extractNzCols_spec`) and early-exit shifted
   inner product (`dotInter_hit`) across streaming `buGroups` (`evalAllBuOrBanded_sound`).
4. Direct diagonal intra-row verification (`checkRowIntraSep_sound`), zero-list streaming
   off-diagonal verification (`checkRawRowOffDiag_sound`), and `BLoop`-driven `u`-range soundness
   (`checkCompactTileAux_sound`, `checkCompactTileBatch_sound`, `tileRectOK_of_compactBatch`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open TruthMines.Core.Verification.PureKernelStream

noncomputable section

/-! ## 1. Bitwise Bridge Lemmas, `bstGet14`, `bstOfSortedLen`, and `sepBitBw` -/

@[simp] private theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
@[simp] private theorem nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
@[simp] private theorem nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
@[simp] private theorem nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

@[simp] private theorem seqBool_eq {α : Type} (b : Bool) (k : Bool → α) :
    seqBool b k = k b := by
  cases b <;> rfl

private theorem land_255 (n : ℕ) : n &&& 255 = n % 256 :=
  Nat.and_two_pow_sub_one_eq_mod n 8

private theorem shr_8 (n : ℕ) : n >>> 8 = n / 256 :=
  Nat.shiftRight_eq_div_pow n 8

private theorem land_32767 (n : ℕ) : n &&& 32767 = n % 32768 :=
  Nat.and_two_pow_sub_one_eq_mod n 15

private theorem shr_15 (n : ℕ) : n >>> 15 = n / 32768 :=
  Nat.shiftRight_eq_div_pow n 15

private theorem land_u32 (n : ℕ) : n &&& 4294967295 = n % 4294967296 :=
  Nat.and_two_pow_sub_one_eq_mod n 32

private theorem shr_32 (n : ℕ) : n >>> 32 = n / 4294967296 :=
  Nat.shiftRight_eq_div_pow n 32

private theorem shl1_or1_shr1 (x : ℕ) : (((x <<< 1) ||| 1) >>> 1) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : (1 : ℕ).testBit (1 + i) = false := by
    rw [show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    have : ¬ (1 + i < 1) := by omega
    simp [this]
  have hge : decide (1 + i ≥ 1) = true := decide_eq_true (by omega)
  have hsub : 1 + i - 1 = i := by omega
  rw [h1, hge, hsub, Bool.true_and, Bool.or_false]

private theorem one_shl_testBit_self (k : ℕ) : ((1 : ℕ) <<< k).testBit k = true := by
  rw [Nat.testBit_shiftLeft]
  have hge : decide (k ≥ k) = true := decide_eq_true (le_refl k)
  rw [hge, Nat.sub_self, Bool.true_and]
  rfl

private theorem ne_zero_of_testBit {n i : ℕ} (h : n.testBit i = true) : n ≠ 0 := by
  intro h0; subst h0; simp at h

theorem bstLookupD_eq {α : Type} (d : α) :
    ∀ (dep : Depth) (t : BST α) (idx : ℕ), bstLookupD d dep t idx = t.getD d idx
  | .z, _, _ => rfl
  | .s _, .empty, _ => rfl
  | .s dep, .node k v l r, idx => by
      change bcond (Nat.beq idx k) v
        (bstLookupD d dep (bcond (Nat.ble idx k) l r) idx) = _
      rw [BST.getD_node]
      cases Nat.beq idx k
      · cases Nat.ble idx k <;> exact bstLookupD_eq d dep _ idx
      · rfl

@[simp] theorem bstGet14_eq {α : Type} (d : α) (t : BST α) (idx : ℕ) :
    bstGet14 d t idx = t.getD d idx :=
  bstLookupD_eq d depth14 t idx

private theorem depthFour_cap : depthFour.cap = 31 := rfl
private theorem depthEight_cap : depthEight.cap = 511 := rfl
private theorem depth13_cap : depth13.cap = 16383 := rfl

theorem bstOfSortedLen_getD {α : Type} {n : ℕ} (xs : List (ℕ × α))
    (hn : n = xs.length)
    (hPair : xs.Pairwise (fun p q => p.1 < q.1))
    (hLen : xs.length ≤ 16383) (d : α) (idx : ℕ) :
    (bstOfSortedLen n xs).getD d idx = assocGetD d xs idx := by
  subst hn
  rcases xs with _ | ⟨⟨k0, v0⟩, _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨p3, tl⟩⟩⟩⟩
  · rfl
  · unfold bstOfSortedLen
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> rfl
  · have hk01 : k0 < k1 := (List.pairwise_cons.mp hPair).1 (k1, v1) List.mem_cons_self
    unfold bstOfSortedLen
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> first | rfl | omega
  · rcases List.pairwise_cons.mp hPair with ⟨h0All, h1Rest⟩
    have hk01 : k0 < k1 := h0All (k1, v1) List.mem_cons_self
    have hk12 : k1 < k2 := (List.pairwise_cons.mp h1Rest).1 (k2, v2) List.mem_cons_self
    unfold bstOfSortedLen
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> first | rfl | omega
  · set xsF := (k0, v0) :: (k1, v1) :: (k2, v2) :: p3 :: tl
    change (let dep := bcond (Nat.ble xsF.length 15) depthFour
              (bcond (Nat.ble xsF.length 255) depthEight depth13)
            (BST.ofSortedAux dep xsF.length xsF).1).getD d idx = assocGetD d xsF idx
    simp only [bcond_eq_ite, nat_ble_eq_true]
    set dep := if xsF.length ≤ 15 then depthFour else if xsF.length ≤ 255 then depthEight else depth13
    have hCap : xsF.length ≤ dep.cap := by
      dsimp only [dep]
      split_ifs with h15 h255
      · rw [depthFour_cap]; omega
      · rw [depthEight_cap]; omega
      · rw [depth13_cap]; exact hLen
    have hSpec := (BST.ofSortedAux_spec dep xsF.length xsF (le_refl _) hCap hPair).2 d idx
    rwa [List.take_length] at hSpec

@[simp] theorem sepBitBw_eq (sepByA : BST (BST ℕ)) (u v : ℕ) :
    sepBitBw sepByA u v = sepBit sepByA u v := by
  unfold sepBitBw sepBit
  simp only [forceNatK_eq, bstGet14_eq, nat_shr_eq, nat_land_eq, nat_div_eq, nat_mod_eq,
    bcond_eq_ite]
  rw [shr_8, land_255]
  cases h : Nat.beq u v
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (bitIsSet_iff_testBit _ _)
  · simp

/-! ## 2. Adaptive-Fuel `unpackPairsBw = unpackPairsFO` and `buildVRBwStep` -/

private def bLoopSteps : BLoop → ℕ
  | .leaf => 1
  | .node l r => bLoopSteps l + bLoopSteps r

private theorem unpackPStep_done (res : List (ℕ × ℕ)) :
    unpackPStep (.done res) = .done res := rfl

private theorem unpackPStep_cont (n : ℕ) (acc : List (ℕ × ℕ)) :
    unpackPStep (.cont n acc) =
      bcond (Nat.beq n 0) (.done (revList acc []))
        (let rem := Nat.mod n 4294967296
         bcond (Nat.beq rem 0) (.done (revList acc []))
           (forceNat (Nat.sub rem 1) fun v =>
            forceNat (Nat.div n 4294967296) fun n' =>
            forceNat (Nat.div v 32768) fun a =>
            forceNat (Nat.mod v 32768) fun b =>
            bcond (Nat.beq n' 0) (.done (revList ((a, b) :: acc) []))
              (.cont n' ((a, b) :: acc)))) := rfl

private theorem unpackPBwStep_eq (st : UnpackPState) :
    unpackPBwStep st = unpackPStep st := by
  cases st with
  | done r => rfl
  | cont n acc =>
      unfold unpackPBwStep unpackPStep
      simp only [forceNatK_eq, forceNat_eq, nat_land_eq, nat_shr_eq, nat_div_eq, nat_mod_eq,
        land_u32, shr_32, shr_15, land_32767]

private theorem unpackPStep_iter_done :
    ∀ (m : ℕ) (res : List (ℕ × ℕ)), (unpackPStep^[m]) (.done res) = .done res
  | 0, _ => rfl
  | m + 1, res => by
      rw [Function.iterate_succ_apply, unpackPStep_done, unpackPStep_iter_done m res]

private theorem runUnpackP_eq_iter :
    ∀ (t : BLoop) (st : UnpackPState),
      runUnpackP t st = (unpackPStep^[bLoopSteps t]) st
  | .leaf, _ => rfl
  | .node l r, st => by
      rw [runUnpackP_node, runUnpackP_eq_iter l st]
      dsimp only [bLoopSteps]
      rw [Nat.add_comm (bLoopSteps l) (bLoopSteps r), Function.iterate_add_apply]
      cases (unpackPStep^[bLoopSteps l]) st with
      | done res => exact (unpackPStep_iter_done (bLoopSteps r) res).symm
      | cont n acc => exact runUnpackP_eq_iter r (.cont n acc)

private theorem runUnpackPBw_eq_runUnpackP :
    ∀ (t : BLoop) (st : UnpackPState), runUnpackPBw t st = runUnpackP t st
  | .leaf, st => unpackPBwStep_eq st
  | .node l r, st => by
      change (match runUnpackPBw l st with
              | .done res => UnpackPState.done res
              | .cont n acc =>
                  forceNatK (UnpackPState.done []) n fun nF =>
                  seqList acc fun accF => runUnpackPBw r (.cont nF accF)) = _
      rw [runUnpackP_node, runUnpackPBw_eq_runUnpackP l st]
      cases runUnpackP l st with
      | done _ => rfl
      | cont n acc =>
          simp only [forceNatK_eq, seqList_eq]
          exact runUnpackPBw_eq_runUnpackP r (.cont n acc)

private theorem unpackPStep_iter_isDone :
    ∀ (m : ℕ), 1 ≤ m → ∀ (n : ℕ) (acc : List (ℕ × ℕ)),
      n < 4294967296 ^ m →
      ∃ res, (unpackPStep^[m]) (.cont n acc) = .done res
  | 0, hm, _, _, _ => by omega
  | 1, _, n, acc, hn => by
      simp only [pow_one] at hn
      rw [Function.iterate_one, unpackPStep_cont]
      simp only [forceNat_eq, nat_mod_eq, nat_div_eq, nat_sub_eq]
      rw [Nat.div_eq_of_lt hn]
      cases Nat.beq n 0 <;> cases Nat.beq (n % 4294967296) 0 <;> exact ⟨_, rfl⟩
  | m + 2, _, n, acc, hn => by
      rw [Function.iterate_succ_apply, unpackPStep_cont]
      simp only [forceNat_eq, nat_mod_eq, nat_div_eq, nat_sub_eq]
      cases Nat.beq n 0
      · dsimp only [bcond]
        cases Nat.beq (n % 4294967296) 0
        · dsimp only [bcond]
          cases Nat.beq (n / 4294967296) 0
          · dsimp only [bcond]
            have hdivLt : n / 4294967296 < 4294967296 ^ (m + 1) := by
              rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4294967296), ← pow_succ]
              exact hn
            exact unpackPStep_iter_isDone (m + 1) (by omega) (n / 4294967296) _ hdivLt
          · exact ⟨_, unpackPStep_iter_done (m + 1) _⟩
        · exact ⟨_, unpackPStep_iter_done (m + 1) _⟩
      · exact ⟨_, unpackPStep_iter_done (m + 1) _⟩

private theorem unpackPStep_iter_ge_eq {m M : ℕ} {st : UnpackPState} {res : List (ℕ × ℕ)}
    (hle : m ≤ M) (h : (unpackPStep^[m]) st = .done res) :
    (unpackPStep^[M]) st = .done res := by
  have hEq : M = (M - m) + m := by omega
  rw [hEq, Function.iterate_add_apply, h, unpackPStep_iter_done]

theorem unpackPairsBw_eq (n0 : ℕ) : unpackPairsBw n0 = unpackPairsFO n0 := by
  unfold unpackPairsBw unpackPairsFO
  simp only [bcond_eq_ite, forceNatK_eq, seqList_eq, nat_shr_eq, nat_land_eq, nat_sub_eq]
  have h11 : bLoopSteps bLoop11 = 2048 := rfl
  by_cases h0 : Nat.beq n0 0 = true
  · rw [h0]; simp only [↓reduceIte]
    have hn0 : n0 = 0 := (nat_beq_eq_true _ _).mp h0
    subst hn0
    rw [runUnpackP_eq_iter, h11]
    have h1 : (unpackPStep^[1]) (.cont 0 []) = UnpackPState.done [] := rfl
    rw [unpackPStep_iter_ge_eq (by omega) h1]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1w : Nat.ble n0 4294967295 = true
    · rw [h1w]; simp only [↓reduceIte]
      have hlt32 : n0 < 4294967296 := by
        have := (nat_ble_eq_true _ _).mp h1w; omega
      rw [shr_15, land_32767, runUnpackP_eq_iter, h11]
      have hStep1 : (unpackPStep^[1]) (.cont n0 []) =
          UnpackPState.done [((n0 - 1) / 32768, (n0 - 1) % 32768)] := by
        rw [Function.iterate_one, unpackPStep_cont]
        simp only [bcond_eq_ite, forceNat_eq, nat_mod_eq, nat_div_eq, nat_sub_eq]
        rw [Nat.mod_eq_of_lt hlt32, Nat.div_eq_of_lt hlt32]
        simp [h0, revList_eq]
      rw [unpackPStep_iter_ge_eq (by omega) hStep1]
    · simp only [h1w, Bool.false_eq_true, ↓reduceIte]
      rw [runUnpackPBw_eq_runUnpackP]
      by_cases h256 : Nat.beq (n0 >>> 256) 0 = true
      · simp only [h256, ↓reduceIte]
        have hlt256 : n0 < 4294967296 ^ 8 := by
          have hd0 : n0 / 2 ^ 256 = 0 := by
            rw [← Nat.shiftRight_eq_div_pow]; exact (nat_beq_eq_true _ _).mp h256
          have h2 : n0 < 2 ^ 256 := by
            by_contra hge
            have : 1 ≤ n0 / 2 ^ 256 := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
            omega
          have hPow : (4294967296 : ℕ) ^ 8 = 2 ^ 256 := by
            rw [show (4294967296 : ℕ) = 2 ^ 32 from by norm_num, ← pow_mul]
          rwa [hPow]
        have h3 : bLoopSteps bLoop3 = 8 := rfl
        rcases unpackPStep_iter_isDone 8 (by omega) n0 [] hlt256 with ⟨res, hDone8⟩
        rw [runUnpackP_eq_iter bLoop3, h3, hDone8,
            runUnpackP_eq_iter bLoop11, h11, unpackPStep_iter_ge_eq (by omega) hDone8]
      · simp only [h256, Bool.false_eq_true, ↓reduceIte]
        by_cases h1024 : Nat.beq (n0 >>> 1024) 0 = true
        · simp only [h1024, ↓reduceIte]
          have hlt1024 : n0 < 4294967296 ^ 32 := by
            have hd0 : n0 / 2 ^ 1024 = 0 := by
              rw [← Nat.shiftRight_eq_div_pow]; exact (nat_beq_eq_true _ _).mp h1024
            have h2 : n0 < 2 ^ 1024 := by
              by_contra hge
              have : 1 ≤ n0 / 2 ^ 1024 := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
              omega
            have hPow : (4294967296 : ℕ) ^ 32 = 2 ^ 1024 := by
              rw [show (4294967296 : ℕ) = 2 ^ 32 from by norm_num, ← pow_mul]
            rwa [hPow]
          have h5 : bLoopSteps bLoop5 = 32 := rfl
          rcases unpackPStep_iter_isDone 32 (by omega) n0 [] hlt1024 with ⟨res, hDone32⟩
          rw [runUnpackP_eq_iter bLoop5, h5, hDone32,
              runUnpackP_eq_iter bLoop11, h11, unpackPStep_iter_ge_eq (by omega) hDone32]
        · simp only [h1024, Bool.false_eq_true, ↓reduceIte]; rfl

theorem buildVRBwStep_eq_buildVRStep (vCnt vLo : ℕ) (rowsPacked : BST ℕ) :
    buildVRBwStep vCnt vLo rowsPacked = buildVRStep vCnt vLo rowsPacked := by
  funext st
  cases st with
  | fail => rfl
  | done _ _ _ => rfl
  | cont j tot maxLen acc =>
      unfold buildVRBwStep buildVRStep
      simp only [forceNatK_eq, forceNat_eq, seqList_eq, bstGet14_eq, unpackPairsBw_eq,
        listLen_eq, lenList_eq, Nat.add_zero]

theorem mapSndRows_eq :
    ∀ (xs : List (ℕ × List (ℕ × ℕ))), mapSndRows xs = xs.map Prod.snd
  | [] => rfl
  | _ :: tl => by
      change seqList _ (fun r => seqList (mapSndRows tl) fun rs => r :: rs) = _
      simp [seqList_eq, mapSndRows_eq tl]

/-! ## 3. `256`-Bit Band-Grouped Bitwise-OR Soundness (`groupByBandOr`, `evalBandGroupsOr`) -/

def OrBandItemValid (it : OrBandItem) : Prop :=
  it.off = it.idx % 256

def OrBandGroupValid (g : OrBandGroup) : Prop :=
  (∀ it ∈ g.items, ∀ bit, it.mask.testBit bit = true → g.bandOr.testBit bit = true) ∧
  ∀ it ∈ g.items, it.idx / 256 = g.band ∧ OrBandItemValid it

private theorem groupByBandOr_nil (curBand curOr : ℕ) (curItems : List OrBandItem)
    (acc : List OrBandGroup) :
    groupByBandOr [] curBand curOr curItems acc =
      bcond curItems.isEmpty (revList acc [])
        (seqList (revList curItems []) fun itemsF =>
         revList ({ band := curBand, bandOr := curOr, items := itemsF } :: acc) []) := rfl

private theorem groupByBandOr_cons (bc : ℕ × OrBandItem) (cs : List (ℕ × OrBandItem))
    (curBand curOr : ℕ) (curItems : List OrBandItem) (acc : List OrBandGroup) :
    groupByBandOr (bc :: cs) curBand curOr curItems acc =
      (let b := bc.1; let item := bc.2
       bcond curItems.isEmpty
         (groupByBandOr cs b item.mask [item] acc)
         (bcond (Nat.beq b curBand)
           (forceNatK [] (Nat.lor curOr item.mask) fun s' =>
            groupByBandOr cs curBand s' (item :: curItems) acc)
           (seqList (revList curItems []) fun itemsF =>
            groupByBandOr cs b item.mask [item]
              ({ band := curBand, bandOr := curOr, items := itemsF } :: acc)))) := rfl

private theorem groupByBandOr_aux :
    ∀ (cs : List (ℕ × OrBandItem)) (curBand curOr : ℕ)
      (curItems : List OrBandItem) (acc : List OrBandGroup),
      (∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ OrBandItemValid p.2) →
      (curItems = [] ∨
        ((∀ it ∈ curItems, ∀ bit, it.mask.testBit bit = true → curOr.testBit bit = true) ∧
         ∀ it ∈ curItems, it.idx / 256 = curBand ∧ OrBandItemValid it)) →
      (∀ g ∈ acc, OrBandGroupValid g) →
      (∀ g ∈ groupByBandOr cs curBand curOr curItems acc, OrBandGroupValid g) ∧
      (groupByBandOr cs curBand curOr curItems acc).flatMap OrBandGroup.items =
        acc.reverse.flatMap OrBandGroup.items ++ curItems.reverse ++ cs.map Prod.snd
  | [], curBand, curOr, curItems, acc, _, hCur, hAcc => by
      rw [groupByBandOr_nil]
      cases hEmp : curItems.isEmpty
      · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, seqList_eq, revList_eq,
          List.append_nil, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.map_nil]
        rcases hCur with rfl | ⟨hOr, hItV⟩
        · simp at hEmp
        · refine ⟨?_, by simp⟩
          intro g hg
          rcases List.mem_append.mp hg with hgAcc | hgNew
          · exact hAcc g (List.mem_reverse.mp hgAcc)
          · simp only [List.mem_singleton] at hgNew
            subst hgNew
            exact ⟨fun it hit => hOr it (List.mem_reverse.mp hit),
                   fun it hit => hItV it (List.mem_reverse.mp hit)⟩
      · have hNil : curItems = [] := List.isEmpty_iff.mp hEmp
        subst hNil
        refine ⟨?_, by simp [bcond_eq_ite, revList_eq]⟩
        simp only [bcond_eq_ite, ↓reduceIte, revList_eq, List.append_nil]
        exact fun g hg => hAcc g (List.mem_reverse.mp hg)
  | (b, item) :: cs, curBand, curOr, curItems, acc, hCs, hCur, hAcc => by
      rw [groupByBandOr_cons]
      dsimp only
      rcases hCs (b, item) List.mem_cons_self with ⟨hbEq, hItemV⟩
      have hCsTl : ∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ OrBandItemValid p.2 :=
        fun p hp => hCs p (List.mem_cons_of_mem _ hp)
      have hSingle : [item] = [] ∨
          ((∀ it ∈ [item], ∀ bit, it.mask.testBit bit = true → item.mask.testBit bit = true) ∧
           ∀ it ∈ [item], it.idx / 256 = b ∧ OrBandItemValid it) := by
        refine Or.inr ⟨fun it hit _ hb => ?_, fun it hit => ?_⟩
        · simp only [List.mem_singleton] at hit; subst hit; exact hb
        · simp only [List.mem_singleton] at hit; subst hit; exact ⟨hbEq.symm, hItemV⟩
      cases hEmp : curItems.isEmpty
      · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, forceNatK_eq, seqList_eq, nat_lor_eq]
        rcases hCur with rfl | ⟨hOr, hItV⟩
        · simp at hEmp
        · cases hSame : Nat.beq b curBand
          · simp only [Bool.false_eq_true, ↓reduceIte, revList_eq, List.append_nil]
            have hNewG : OrBandGroupValid { band := curBand, bandOr := curOr, items := curItems.reverse } :=
              ⟨fun it hit => hOr it (List.mem_reverse.mp hit),
               fun it hit => hItV it (List.mem_reverse.mp hit)⟩
            have hAcc' : ∀ g ∈ ({ band := curBand, bandOr := curOr, items := curItems.reverse } : OrBandGroup) :: acc,
                OrBandGroupValid g := by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | htl
              · exact hNewG
              · exact hAcc g htl
            rcases groupByBandOr_aux cs b item.mask [item] _ hCsTl hSingle hAcc' with ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [h2]; simp [List.flatMap_append, List.append_assoc]
          · simp only [↓reduceIte]
            have hbCur : b = curBand := (nat_beq_eq_true _ _).mp hSame
            subst hbCur
            have hCur' : item :: curItems = [] ∨
                ((∀ it ∈ item :: curItems, ∀ bit, it.mask.testBit bit = true →
                    (curOr ||| item.mask).testBit bit = true) ∧
                 ∀ it ∈ item :: curItems, it.idx / 256 = b ∧ OrBandItemValid it) := by
              refine Or.inr ⟨fun it hit bit hbt => ?_, fun it hit => ?_⟩
              · rw [Nat.testBit_or]
                rcases List.mem_cons.mp hit with rfl | htl
                · simp [hbt]
                · simp [hOr it htl bit hbt]
              · rcases List.mem_cons.mp hit with rfl | htl
                · exact ⟨hbEq.symm, hItemV⟩
                · exact hItV it htl
            rcases groupByBandOr_aux cs b (curOr ||| item.mask) (item :: curItems) acc
              hCsTl hCur' hAcc with ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [h2]; simp [List.append_assoc]
      · have hNil : curItems = [] := List.isEmpty_iff.mp hEmp
        subst hNil
        simp only [bcond_eq_ite, ↓reduceIte]
        rcases groupByBandOr_aux cs b item.mask [item] acc hCsTl hSingle hAcc with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]; simp [List.append_assoc]

theorem groupByBandOr_spec (cs : List (ℕ × OrBandItem))
    (hCs : ∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ OrBandItemValid p.2) :
    (∀ g ∈ groupByBandOr cs 0 0 [] [], OrBandGroupValid g) ∧
    (groupByBandOr cs 0 0 [] []).flatMap OrBandGroup.items = cs.map Prod.snd := by
  rcases groupByBandOr_aux cs 0 0 [] [] hCs (Or.inl rfl) (fun _ h => nomatch h) with ⟨h1, h2⟩
  exact ⟨h1, by simpa using h2⟩

private theorem orBandNonSep_cons (selfIdx bMask : ℕ) (it : OrBandItem) (items : List OrBandItem) (acc : ℕ) :
    orBandNonSep selfIdx bMask (it :: items) acc =
      (let isSep := bcond (Nat.beq selfIdx it.idx) false (bitIsSet bMask it.off)
       bcond isSep (orBandNonSep selfIdx bMask items acc)
         (forceNatK 0 (Nat.lor acc it.mask) fun acc' => orBandNonSep selfIdx bMask items acc')) := rfl

private theorem orBandNonSep_mono (selfIdx bMask bit : ℕ) :
    ∀ (items : List OrBandItem) (acc : ℕ),
      acc.testBit bit = true → (orBandNonSep selfIdx bMask items acc).testBit bit = true
  | [], _, h => h
  | it :: items, acc, h => by
      rw [orBandNonSep_cons]
      dsimp only
      cases bcond (Nat.beq selfIdx it.idx) false (bitIsSet bMask it.off)
      · dsimp only [bcond]
        rw [forceNatK_eq, nat_lor_eq]
        apply orBandNonSep_mono selfIdx bMask bit items
        rw [Nat.testBit_or, h]; rfl
      · exact orBandNonSep_mono selfIdx bMask bit items acc h

private theorem orBandNonSep_hit (sepByA : BST (BST ℕ)) (selfIdx band bMask bit : ℕ)
    (hbMask : bMask = (sepByA.getD .empty selfIdx).getD 0 band) :
    ∀ (items : List OrBandItem) (acc : ℕ) {it : OrBandItem},
      (∀ x ∈ items, x.idx / 256 = band ∧ OrBandItemValid x) →
      it ∈ items →
      sepBit sepByA selfIdx it.idx = false →
      it.mask.testBit bit = true →
      (orBandNonSep selfIdx bMask items acc).testBit bit = true
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | hd :: tl, acc, it, hV, hMem, hNoSep, hBit => by
      rw [orBandNonSep_cons]
      dsimp only
      have hTlV : ∀ x ∈ tl, x.idx / 256 = band ∧ OrBandItemValid x :=
        fun x hx => hV x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hMem with rfl | hMemTl
      · rcases hV it List.mem_cons_self with ⟨hBand, hOff⟩
        unfold OrBandItemValid at hOff
        have hIsSep : bcond (Nat.beq selfIdx it.idx) false (bitIsSet bMask it.off) = false := by
          unfold sepBit at hNoSep
          simp only [bcond_eq_ite, hbMask, hOff, ← hBand]
          cases hEq : Nat.beq selfIdx it.idx
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [hEq, Bool.not_false, Bool.true_and, nat_div_eq, nat_mod_eq] at hNoSep
            exact Bool.eq_false_iff.mpr fun hb =>
              by rw [(bitIsSet_iff_testBit _ _).mp hb] at hNoSep; cases hNoSep
          · simp
        rw [hIsSep]
        dsimp only [bcond]
        rw [forceNatK_eq, nat_lor_eq]
        apply orBandNonSep_mono
        rw [Nat.testBit_or, hBit, Bool.or_true]
      · cases bcond (Nat.beq selfIdx hd.idx) false (bitIsSet bMask hd.off)
        · dsimp only [bcond]
          rw [forceNatK_eq, nat_lor_eq]
          exact orBandNonSep_hit sepByA selfIdx band bMask bit hbMask tl (acc ||| hd.mask) hTlV hMemTl hNoSep hBit
        · exact orBandNonSep_hit sepByA selfIdx band bMask bit hbMask tl acc hTlV hMemTl hNoSep hBit

private theorem evalBandGroupsOr_cons (selfIdx : ℕ) (rowBands : BST ℕ)
    (g : OrBandGroup) (gs : List OrBandGroup) (acc : ℕ) :
    evalBandGroupsOr selfIdx rowBands (g :: gs) acc =
      (forceNatK 0 (bstGet14 0 rowBands g.band) fun bMask =>
       bcond (Nat.beq bMask 0)
         (forceNatK 0 (Nat.lor acc g.bandOr) fun acc' => evalBandGroupsOr selfIdx rowBands gs acc')
         (forceNatK 0 (orBandNonSep selfIdx bMask g.items acc) fun acc' =>
           evalBandGroupsOr selfIdx rowBands gs acc')) := rfl

private theorem evalBandGroupsOr_mono (selfIdx : ℕ) (rowBands : BST ℕ) (bit : ℕ) :
    ∀ (gs : List OrBandGroup) (acc : ℕ),
      acc.testBit bit = true → (evalBandGroupsOr selfIdx rowBands gs acc).testBit bit = true
  | [], _, h => h
  | g :: gs, acc, h => by
      rw [evalBandGroupsOr_cons]
      simp only [forceNatK_eq, bstGet14_eq, bcond_eq_ite, nat_lor_eq]
      split_ifs
      · apply evalBandGroupsOr_mono selfIdx rowBands bit gs
        rw [Nat.testBit_or, h]; rfl
      · apply evalBandGroupsOr_mono selfIdx rowBands bit gs
        exact orBandNonSep_mono selfIdx _ bit g.items acc h

theorem evalBandGroupsOr_hit (sepByA : BST (BST ℕ)) (selfIdx bit : ℕ) :
    ∀ (gs : List OrBandGroup) (acc : ℕ) {it : OrBandItem},
      (∀ g ∈ gs, OrBandGroupValid g) →
      it ∈ gs.flatMap OrBandGroup.items →
      sepBit sepByA selfIdx it.idx = false →
      it.mask.testBit bit = true →
      (evalBandGroupsOr selfIdx (sepByA.getD .empty selfIdx) gs acc).testBit bit = true
  | [], _, _, _, hMem, _, _ => by simp at hMem
  | g :: gs, acc, it, hGs, hMem, hNoSep, hBit => by
      rw [evalBandGroupsOr_cons]
      simp only [forceNatK_eq, bstGet14_eq, bcond_eq_ite, nat_lor_eq]
      have hRest : ∀ x ∈ gs, OrBandGroupValid x := fun x hx => hGs x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.mp hMem with hInG | hInGs
      · rcases hGs g List.mem_cons_self with ⟨hBandOr, hItemsV⟩
        split_ifs
        · apply evalBandGroupsOr_mono
          rw [Nat.testBit_or, hBandOr it hInG bit hBit, Bool.or_true]
        · apply evalBandGroupsOr_mono
          exact orBandNonSep_hit sepByA selfIdx g.band _ bit rfl g.items acc hItemsV hInG hNoSep hBit
      · split_ifs
        · exact evalBandGroupsOr_hit sepByA selfIdx bit gs (acc ||| g.bandOr) hRest hInGs hNoSep hBit
        · exact evalBandGroupsOr_hit sepByA selfIdx bit gs _ hRest hInGs hNoSep hBit

/-! ## 4. `buildColOrBands` and `buildMaskLFromAuList` Soundness -/

private def mkColOrPair (a1 i : ℕ) : ℕ × OrBandItem :=
  (a1 / 256, { idx := a1, off := a1 % 256, mask := (1 : ℕ) <<< i })

private def colOrPairsOf : List ℕ → ℕ → List (ℕ × OrBandItem)
  | [], _ => []
  | a1 :: rxs, i => mkColOrPair a1 i :: colOrPairsOf rxs (i + 1)

private theorem buildColOrBandsRec_spec :
    ∀ (xs : List ℕ) (i curBit : ℕ) (acc : List (ℕ × OrBandItem)),
      curBit = (1 : ℕ) <<< i →
      buildColOrBandsRec xs curBit acc =
        groupByBandOr (acc.reverse ++ colOrPairsOf xs i) 0 0 [] []
  | [], _, _, acc, _ => by
      change groupByBandOr (revList acc []) 0 0 [] [] = _
      simp [revList_eq, colOrPairsOf]
  | a1 :: rxs, i, curBit, acc, hBit => by
      change forceNatK [] a1 (fun a1F =>
        forceNatK [] (Nat.shiftRight a1F 8) fun band =>
        forceNatK [] (Nat.land a1F 255) fun off =>
        forceNatK [] (Nat.shiftLeft curBit 1) fun nxtBit =>
        buildColOrBandsRec rxs nxtBit ((band, { idx := a1F, off := off, mask := curBit }) :: acc)) = _
      simp only [forceNatK_eq, nat_shr_eq, nat_land_eq, nat_shl_eq, shr_8, land_255]
      have hNxt : (curBit <<< 1) = (1 : ℕ) <<< (i + 1) := by
        rw [hBit, Nat.shiftLeft_add]
      have hPair : (a1 / 256, ({ idx := a1, off := a1 % 256, mask := curBit } : OrBandItem)) =
          mkColOrPair a1 i := by rw [hBit]; rfl
      rw [hPair, buildColOrBandsRec_spec rxs (i + 1) (curBit <<< 1) (mkColOrPair a1 i :: acc) hNxt]
      simp [colOrPairsOf, List.append_assoc]

private theorem colOrPairsOf_valid :
    ∀ (xs : List ℕ) (i : ℕ), ∀ p ∈ colOrPairsOf xs i, p.1 = p.2.idx / 256 ∧ OrBandItemValid p.2
  | [], _, _, h => nomatch h
  | _ :: rxs, i, p, hp => by
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨rfl, rfl⟩
      · exact colOrPairsOf_valid rxs (i + 1) p htl

private theorem colOrPairsOf_mem :
    ∀ (xs : List ℕ) (i k : ℕ), k < xs.length →
      (mkColOrPair (xs.getD k 65537) (i + k)).2 ∈ (colOrPairsOf xs i).map Prod.snd
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => by
      simp [colOrPairsOf]
  | _ :: rxs, i, k + 1, hk => by
      simp only [List.length_cons] at hk
      have ih := colOrPairsOf_mem rxs (i + 1) k (by omega)
      have hAdd : i + 1 + k = i + (k + 1) := by omega
      rw [hAdd] at ih
      simpa [colOrPairsOf, List.getD_cons_succ] using List.mem_cons_of_mem _ ih

theorem buildColOrBands_hit (activeAv : List ℕ) (sepLByA : BST (BST ℕ)) (a k : ℕ)
    (hk : k < activeAv.length)
    (hNoSep : sepBit sepLByA a (activeAv.getD k 65537) = false) :
    (evalBandGroupsOr a (sepLByA.getD .empty a) (buildColOrBands activeAv) 0).testBit k = true := by
  unfold buildColOrBands
  rw [buildColOrBandsRec_spec activeAv 0 1 [] rfl, List.reverse_nil, List.nil_append]
  rcases groupByBandOr_spec (colOrPairsOf activeAv 0) (colOrPairsOf_valid activeAv 0) with
    ⟨hGsV, hGsItems⟩
  have hMem : (mkColOrPair (activeAv.getD k 65537) k).2 ∈
      (groupByBandOr (colOrPairsOf activeAv 0) 0 0 [] []).flatMap OrBandGroup.items := by
    rw [hGsItems]
    simpa using colOrPairsOf_mem activeAv 0 k hk
  exact evalBandGroupsOr_hit sepLByA a k _ 0 hGsV hMem hNoSep (one_shl_testBit_self k)

private theorem buildMaskLFromAuList_nil (groups : List OrBandGroup) (sepLByA : BST (BST ℕ))
    (cnt : ℕ) (acc : List (ℕ × ℕ)) :
    buildMaskLFromAuList groups sepLByA [] cnt acc = bstOfSortedLen cnt (revList acc []) := rfl

private theorem buildMaskLFromAuList_cons (groups : List OrBandGroup) (sepLByA : BST (BST ℕ))
    (a : ℕ) (aus : List ℕ) (cnt : ℕ) (acc : List (ℕ × ℕ)) :
    buildMaskLFromAuList groups sepLByA (a :: aus) cnt acc =
      (forceNatK .empty a fun aF =>
       seqBST (bstGet14 .empty sepLByA aF) fun aBands =>
       forceNatK .empty (Nat.lor (Nat.shiftLeft (evalBandGroupsOr aF aBands groups 0) 1) 1) fun mL1 =>
       forceNatK .empty (Nat.add cnt 1) fun cnt' =>
       buildMaskLFromAuList groups sepLByA aus cnt' ((aF, mL1) :: acc)) := rfl

private theorem buildMaskLFromAuList_aux (groups : List OrBandGroup) (sepLByA : BST (BST ℕ)) :
    ∀ (aus : List ℕ) (cnt : ℕ) (acc : List (ℕ × ℕ)),
      cnt = acc.length →
      buildMaskLFromAuList groups sepLByA aus cnt acc =
        bstOfSortedLen (acc.length + aus.length)
          (acc.reverse ++ aus.map (fun a =>
            (a, ((evalBandGroupsOr a (sepLByA.getD .empty a) groups 0) <<< 1) ||| 1)))
  | [], cnt, acc, hcnt => by
      subst hcnt; simp [buildMaskLFromAuList_nil, revList_eq]
  | a :: aus, cnt, acc, hcnt => by
      rw [buildMaskLFromAuList_cons]
      simp only [forceNatK_eq, seqBST_eq, bstGet14_eq, nat_lor_eq, nat_shl_eq, nat_add_eq]
      rw [buildMaskLFromAuList_aux groups sepLByA aus (cnt + 1) _ (by simp [hcnt])]
      simp only [List.length_cons, List.reverse_cons, List.map_cons, List.append_assoc,
        List.singleton_append]
      congr 1; omega

theorem buildMaskLFromAuList_hit {activeAv auList : List ℕ} {sepLByA : BST (BST ℕ)}
    (hStrict : isStrictAsc auList 0 = true)
    (hLen : auList.length ≤ 16383)
    {a k : ℕ}
    (hNe0 : (buildMaskLFromAuList (buildColOrBands activeAv) sepLByA auList 0 []).getD 0 a ≠ 0)
    (hk : k < activeAv.length)
    (hNoSep : sepBit sepLByA a (activeAv.getD k 65537) = false) :
    (((buildMaskLFromAuList (buildColOrBands activeAv) sepLByA auList 0 []).getD 0 a) >>> 1).testBit k = true := by
  set groups := buildColOrBands activeAv
  rw [buildMaskLFromAuList_aux groups sepLByA auList 0 [] rfl] at hNe0 ⊢
  simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] at hNe0 ⊢
  let f (x : ℕ) : ℕ × ℕ := (x, ((evalBandGroupsOr x (sepLByA.getD .empty x) groups 0) <<< 1) ||| 1)
  have hPair : (auList.map f).Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]; exact (isStrictAsc_spec hStrict).2
  have hMapLen : (auList.map f).length ≤ 16383 := by simpa using hLen
  rw [bstOfSortedLen_getD (auList.map f) (by simp) hPair hMapLen] at hNe0 ⊢
  have hMem := mem_of_assocGetD_ne 0 hNe0
  rcases List.mem_map.mp hMem with ⟨a', _, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, hValEq⟩
  rw [← hValEq, shl1_or1_shr1]
  exact buildColOrBands_hit activeAv sepLByA a' k hk hNoSep

/-! ## 5. `evalKJOrStep` and `buildWOrGroups` Soundness -/

instance : LawfulLoopState KJSingleState where
  branchLoop_preserves s k hs hk := by
    cases s <;> simp only [LoopState.branchLoop, forceNatK_eq] <;>
      first | exact hs | exact hk _ hs

private def KJOrInv (b1 nCols vCnt cnt0 : ℕ)
    (activeAv : List ℕ) (vRowsFn : ℕ → List (ℕ × ℕ)) : KJSingleState → Prop
  | .fail => True
  | .done w cnt =>
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
          memPair (activeAv.getD p.1 65537) b1 (vRowsFn p.2) = true ∧
          w.testBit (p.1 * vCnt + p.2) = true) ∧
        cnt = cnt0 + kjList.length
  | .cont _ minCode curW cntAcc =>
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧ 256 * p.1 + p.2 < minCode ∧
          memPair (activeAv.getD p.1 65537) b1 (vRowsFn p.2) = true ∧
          curW.testBit (p.1 * vCnt + p.2) = true) ∧
        cntAcc = cnt0 + kjList.length

private theorem evalKJOrStep_inv {b1 nCols vCnt cnt0 : ℕ}
    {avTree : PTree ℕ} {vRowsTree : PTree (List (ℕ × ℕ))}
    {activeAv : List ℕ} {vRowsFn : ℕ → List (ℕ × ℕ)}
    (havTree : ∀ k < nCols, ptreeLookupFast avTree k = some (activeAv.getD k 65537))
    (hvRowsTree : ∀ j < vCnt, ptreeLookupFast vRowsTree j = some (vRowsFn j))
    (st : KJSingleState)
    (h : KJOrInv b1 nCols vCnt cnt0 activeAv vRowsFn st) :
    KJOrInv b1 nCols vCnt cnt0 activeAv vRowsFn
      (evalKJOrStep b1 nCols vCnt avTree vRowsTree st) := by
  cases st with
  | fail => exact trivial
  | done _ _ => exact h
  | cont n minCode curW cntAcc =>
      rcases h with ⟨kjList, hPair, hMem, hCnt⟩
      unfold evalKJOrStep
      simp only [bcond_eq_ite, forceNatK_eq, nat_land_eq, nat_shr_eq, nat_shl_eq, nat_lor_eq,
        nat_sub_eq, nat_add_eq, nat_mul_eq]
      have finish_done : KJOrInv b1 nCols vCnt cnt0 activeAv vRowsFn (.done curW cntAcc) :=
        ⟨kjList, hPair,
          (fun p hp => ⟨(hMem p hp).1, (hMem p hp).2.1, (hMem p hp).2.2.2⟩), hCnt⟩
      cases hn0 : Nat.beq n 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hr0 : Nat.beq (n &&& 16777215) 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set code := (n &&& 16777215) - 1
          cases hMinBad : Bool.not (Nat.ble minCode code)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hMinLe : minCode ≤ code := by simpa using hMinBad
            set k := code >>> 8
            set j := code &&& 255
            have hkDiv : k = code / 256 := shr_8 code
            have hjMod : j = code % 256 := land_255 code
            have hCodeEq : 256 * k + j = code := by
              rw [hkDiv, hjMod]; exact Nat.div_add_mod code 256
            cases hBoundBad : Bool.not (Bool.and (natLt k nCols) (natLt j vCnt))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true, natLt_eq_true] at hBoundBad
              rcases hBoundBad with ⟨hkLt, hjLt⟩
              rw [havTree k hkLt, hvRowsTree j hjLt]
              dsimp only
              cases hMpBad : Bool.not (memPair (activeAv.getD k 65537) b1 (vRowsFn j))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hMp : memPair (activeAv.getD k 65537) b1 (vRowsFn j) = true := by
                  simpa using hMpBad
                have hPair' : (kjList ++ [(k, j)]).Pairwise
                    (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) := by
                  rw [List.pairwise_append]
                  refine ⟨hPair, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
                  simp only [List.mem_singleton] at hq; subst hq
                  have := (hMem p hp).2.2.1; omega
                have hWBit : ∀ p ∈ kjList ++ [(k, j)],
                    (curW ||| (1 <<< (k * vCnt + j))).testBit (p.1 * vCnt + p.2) = true := by
                  intro p hp
                  rw [Nat.testBit_or]
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · simp [(hMem p hpOld).2.2.2.2]
                  · simp only [List.mem_singleton] at hpNew; subst hpNew
                    rw [one_shl_testBit_self, Bool.or_true]
                have hCnt' : cntAcc + 1 = cnt0 + (kjList ++ [(k, j)]).length := by
                  simp [hCnt, Nat.add_assoc]
                cases Nat.beq (n >>> 24) 0
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨kjList ++ [(k, j)], hPair', fun p hp => ?_, hCnt'⟩
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · rcases hMem p hpOld with ⟨h1, h2, h3, h4, _⟩
                    exact ⟨h1, h2, by omega, h4, hWBit p hp⟩
                  · simp only [List.mem_singleton] at hpNew; subst hpNew
                    exact ⟨hkLt, hjLt, by omega, hMp, hWBit (k, j) hp⟩
                · simp only [↓reduceIte]
                  refine ⟨kjList ++ [(k, j)], hPair', fun p hp => ?_, hCnt'⟩
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · exact ⟨(hMem p hpOld).1, (hMem p hpOld).2.1,
                      (hMem p hpOld).2.2.2.1, hWBit p hp⟩
                  · simp only [List.mem_singleton] at hpNew; subst hpNew
                    exact ⟨hkLt, hjLt, hMp, hWBit (k, j) hp⟩
              · simp only [↓reduceIte]; exact trivial
            · simp only [↓reduceIte]; exact trivial
          · simp only [↓reduceIte]; exact trivial
        · simp only [↓reduceIte]; exact finish_done
      · simp only [↓reduceIte]; exact finish_done

private theorem buildWOrGroups_nil (nCols vCnt : ℕ)
    (avTree : PTree ℕ) (vRowsTree : PTree (List (ℕ × ℕ)))
    (minB cnt : ℕ) (acc : List (ℕ × OrBandItem)) :
    buildWOrGroups nCols vCnt avTree vRowsTree [] minB cnt acc =
      some (groupByBandOr (revList acc []) 0 0 [] [], cnt) := rfl

private theorem buildWOrGroups_cons (nCols vCnt : ℕ)
    (avTree : PTree ℕ) (vRowsTree : PTree (List (ℕ × ℕ)))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB cnt : ℕ) (acc : List (ℕ × OrBandItem)) :
    buildWOrGroups nCols vCnt avTree vRowsTree (p :: rest) minB cnt acc =
      (forceNatK none p.1 fun b1 =>
       forceNatK none p.2 fun kjPacked =>
       bcond (Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)) none
         (let tLoop :=
            bcond (Nat.beq (Nat.shiftRight kjPacked 384) 0) bLoop4
              (bcond (Nat.beq (Nat.shiftRight kjPacked 1536) 0) bLoop6 bLoop11)
          match KJSingleState.toOption
              (iterateBLoop (evalKJOrStep b1 nCols vCnt avTree vRowsTree)
                tLoop (.cont kjPacked 0 0 cnt)) with
          | some (w, cnt') =>
              forceNatK none w fun wF =>
              forceNatK none cnt' fun cntF =>
              forceNatK none (Nat.shiftRight b1 8) fun band =>
              forceNatK none (Nat.land b1 255) fun off =>
              forceNatK none (Nat.add b1 1) fun minB' =>
              buildWOrGroups nCols vCnt avTree vRowsTree rest minB' cntF
                ((band, { idx := b1, off := off, mask := wF }) :: acc)
          | none => none)) := rfl

private theorem buildWOrGroups_sound_aux {nCols vCnt : ℕ}
    {avTree : PTree ℕ} {vRowsTree : PTree (List (ℕ × ℕ))}
    {activeAv : List ℕ} {vRowsFn : ℕ → List (ℕ × ℕ)}
    (havTree : ∀ k < nCols, ptreeLookupFast avTree k = some (activeAv.getD k 65537))
    (hvRowsTree : ∀ j < vCnt, ptreeLookupFast vRowsTree j = some (vRowsFn j)) :
    ∀ (bvs : List (ℕ × ℕ)) (minB cnt : ℕ) (acc : List (ℕ × OrBandItem))
      (wGroups : List OrBandGroup) (cnt' : ℕ),
      (∀ pair ∈ acc, pair.1 = pair.2.idx / 256 ∧ OrBandItemValid pair.2) →
      (∃ prevTriples : List (ℕ × ℕ × ℕ),
        prevTriples.Pairwise
          (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
        (∀ t ∈ prevTriples, t.1 < minB ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
          memPair (activeAv.getD t.2.1 65537) t.1 (vRowsFn t.2.2) = true ∧
          ∃ pair ∈ acc, pair.2.idx = t.1 ∧ pair.2.mask.testBit (t.2.1 * vCnt + t.2.2) = true) ∧
        cnt = prevTriples.length) →
      buildWOrGroups nCols vCnt avTree vRowsTree bvs minB cnt acc = some (wGroups, cnt') →
      ∃ allTriples : List (ℕ × ℕ × ℕ),
        allTriples.Pairwise
          (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
        (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
          memPair (activeAv.getD t.2.1 65537) t.1 (vRowsFn t.2.2) = true) ∧
        cnt' = allTriples.length ∧
        (∀ (sepRByA : BST (BST ℕ)) (b : ℕ) {t : ℕ × ℕ × ℕ},
          t ∈ allTriples → sepBit sepRByA b t.1 = false →
          (evalBandGroupsOr b (sepRByA.getD .empty b) wGroups 0).testBit
            (t.2.1 * vCnt + t.2.2) = true)
  | [], _, cnt, acc, wGroups, cnt', hAccV, hPrev, hEq => by
      rw [buildWOrGroups_nil] at hEq
      simp only [Option.some.injEq, Prod.mk.injEq, revList_eq, List.append_nil] at hEq
      rcases hEq with ⟨hwEq, hcntEq⟩
      subst hwEq; subst hcntEq
      rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt⟩
      have hRevV : ∀ pair ∈ acc.reverse, pair.1 = pair.2.idx / 256 ∧ OrBandItemValid pair.2 :=
        fun pair hp => hAccV pair (List.mem_reverse.mp hp)
      rcases groupByBandOr_spec acc.reverse hRevV with ⟨hGsV, hGsItems⟩
      refine ⟨prevTriples, hpPair,
        (fun t ht => ⟨(hpMem t ht).2.1, (hpMem t ht).2.2.1, (hpMem t ht).2.2.2.1⟩),
        hcnt, ?_⟩
      intro sepRByA b t ht hNoSep
      rcases (hpMem t ht).2.2.2.2 with ⟨pair, hPairAcc, hIdxEq, hBit⟩
      have hItMem : pair.2 ∈ (groupByBandOr acc.reverse 0 0 [] []).flatMap OrBandGroup.items := by
        rw [hGsItems]
        exact List.mem_map_of_mem (List.mem_reverse.mpr hPairAcc)
      rw [← hIdxEq] at hNoSep
      exact evalBandGroupsOr_hit sepRByA b _ _ 0 hGsV hItMem hNoSep hBit
  | (b1, kjPacked) :: rest, minB, cnt, acc, wGroups, cnt', hAccV, hPrev, hEq => by
      rw [buildWOrGroups_cons] at hEq
      simp only [forceNatK_eq] at hEq
      cases hBad : Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)
      · rw [hBad] at hEq
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at hEq
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
          nat_beq_eq_false] at hBad
        rcases hBad with ⟨hbMin, _⟩
        set tLoop :=
          if Nat.beq (Nat.shiftRight kjPacked 384) 0 = true then bLoop4
          else if Nat.beq (Nat.shiftRight kjPacked 1536) 0 = true then bLoop6 else bLoop11
        cases hRun : KJSingleState.toOption
            (iterateBLoop (evalKJOrStep b1 nCols vCnt avTree vRowsTree)
              tLoop (.cont kjPacked 0 0 cnt)) with
        | none => rw [hRun] at hEq; simp at hEq
        | some wCnt =>
            rcases wCnt with ⟨w, cnt1⟩
            rw [hRun] at hEq
            dsimp only at hEq
            simp only [nat_shr_eq, nat_land_eq, nat_add_eq, shr_8, land_255] at hEq
            have hKJ : ∃ kjList : List (ℕ × ℕ),
                kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
                (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
                  memPair (activeAv.getD p.1 65537) b1 (vRowsFn p.2) = true ∧
                  w.testBit (p.1 * vCnt + p.2) = true) ∧
                cnt1 = cnt + kjList.length :=
              iterateBLoop_of_toOption KJSingleState.toOption
                (KJOrInv b1 nCols vCnt cnt activeAv vRowsFn)
                tLoop (.cont kjPacked 0 0 cnt) hRun
                ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), by simp⟩
                (evalKJOrStep_inv havTree hvRowsTree)
                (fun s hs hOpt => by
                  cases s with
                  | fail => cases hOpt
                  | cont _ _ _ _ => cases hOpt
                  | done _ _ =>
                      simp only [KJSingleState.toOption, Option.some.injEq, Prod.mk.injEq] at hOpt
                      rcases hOpt with ⟨rfl, rfl⟩
                      exact hs)
            rcases hKJ with ⟨kjList, hkjPair, hkjMem, hcnt1⟩
            rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt⟩
            let newItem : OrBandItem := { idx := b1, off := b1 % 256, mask := w }
            let newTriples : List (ℕ × ℕ × ℕ) := kjList.map (fun p => (b1, p.1, p.2))
            let combined := prevTriples ++ newTriples
            have hAccV' : ∀ pair ∈ (b1 / 256, newItem) :: acc,
                pair.1 = pair.2.idx / 256 ∧ OrBandItemValid pair.2 := by
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨rfl, rfl⟩
              · exact hAccV pair htl
            have hCombPair : combined.Pairwise
                (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) := by
              refine List.pairwise_append.mpr ⟨hpPair, ?_, ?_⟩
              · rw [List.pairwise_map]
                exact hkjPair.imp (fun {p q} hpq => Or.inr ⟨rfl, hpq⟩)
              · intro x hx y hy
                rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
                exact Or.inl (Nat.lt_of_lt_of_le (hpMem x hx).1 hbMin)
            have hCombMem : ∀ t ∈ combined, t.1 < b1 + 1 ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
                memPair (activeAv.getD t.2.1 65537) t.1 (vRowsFn t.2.2) = true ∧
                ∃ pair ∈ (b1 / 256, newItem) :: acc,
                  pair.2.idx = t.1 ∧ pair.2.mask.testBit (t.2.1 * vCnt + t.2.2) = true := by
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · rcases hpMem t ht with ⟨h1, h2, h3, h4, pair, hpAcc, hpIdx, hpBit⟩
                exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le h1 hbMin) (Nat.lt_succ_self b1),
                  h2, h3, h4, pair, List.mem_cons_of_mem _ hpAcc, hpIdx, hpBit⟩
              · rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
                rcases hkjMem p hp with ⟨h2, h3, h4, h5⟩
                exact ⟨Nat.lt_succ_self b1, h2, h3, h4, (b1 / 256, newItem),
                  List.mem_cons_self, rfl, h5⟩
            have hCntComb : cnt1 = combined.length := by
              rw [hcnt1, hcnt, List.length_append, List.length_map]
            exact buildWOrGroups_sound_aux havTree hvRowsTree rest (b1 + 1) cnt1
              ((b1 / 256, newItem) :: acc) wGroups cnt' hAccV'
              ⟨combined, hCombPair, hCombMem, hCntComb⟩ hEq
      · rw [hBad] at hEq; simp [bcond_eq_ite] at hEq

theorem buildWOrGroups_sound {nCols vCnt : ℕ}
    {avTree : PTree ℕ} {vRowsTree : PTree (List (ℕ × ℕ))}
    {activeAv : List ℕ} {vRowsFn : ℕ → List (ℕ × ℕ)}
    {bvGroups : List (ℕ × ℕ)} {wGroups : List OrBandGroup} {cnt : ℕ}
    (havTree : ∀ k < nCols, ptreeLookupFast avTree k = some (activeAv.getD k 65537))
    (hvRowsTree : ∀ j < vCnt, ptreeLookupFast vRowsTree j = some (vRowsFn j))
    (hEq : buildWOrGroups nCols vCnt avTree vRowsTree bvGroups 0 0 [] = some (wGroups, cnt)) :
    ∃ allTriples : List (ℕ × ℕ × ℕ),
      allTriples.Pairwise
        (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
      (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
        memPair (activeAv.getD t.2.1 65537) t.1 (vRowsFn t.2.2) = true) ∧
      cnt = allTriples.length ∧
      (∀ (sepRByA : BST (BST ℕ)) (b : ℕ) {t : ℕ × ℕ × ℕ},
        t ∈ allTriples → sepBit sepRByA b t.1 = false →
        (evalBandGroupsOr b (sepRByA.getD .empty b) wGroups 0).testBit
          (t.2.1 * vCnt + t.2.2) = true) :=
  buildWOrGroups_sound_aux havTree hvRowsTree bvGroups 0 0 [] wGroups cnt
    (fun _ h => nomatch h)
    ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), rfl⟩
    hEq

/-! ## 6. `extractNzCols`, `dotInter`, and `evalAllBuOrBanded` Soundness -/

private theorem extractNzCols_zero (vCnt vMaskOnes vCnt4 vMask4 k rem supp : ℕ)
    (acc : List (ℕ × ℕ)) :
    extractNzCols 0 vCnt vMaskOnes vCnt4 vMask4 k rem supp acc = (supp, revList acc []) := rfl

private theorem extractNzCols_succ (fuel vCnt vMaskOnes vCnt4 vMask4 k rem supp : ℕ)
    (acc : List (ℕ × ℕ)) :
    extractNzCols (fuel + 1) vCnt vMaskOnes vCnt4 vMask4 k rem supp acc =
      bcond (Nat.beq rem 0) (supp, revList acc [])
        (bcond (Nat.beq (Nat.land rem vMask4) 0)
          (forceNatK (0, []) (Nat.add k 4) fun k4 =>
           forceNatK (0, []) (Nat.shiftRight rem vCnt4) fun rem4 =>
           extractNzCols fuel vCnt vMaskOnes vCnt4 vMask4 k4 rem4 supp acc)
          (forceNatK (0, []) (Nat.land rem vMaskOnes) fun chunk =>
           forceNatK (0, []) (Nat.add k 1) fun k1 =>
           forceNatK (0, []) (Nat.shiftRight rem vCnt) fun rem1 =>
           bcond (Nat.beq chunk 0)
             (extractNzCols fuel vCnt vMaskOnes vCnt4 vMask4 k1 rem1 supp acc)
             (forceNatK (0, []) (Nat.lor supp (Nat.shiftLeft 1 k)) fun supp' =>
              extractNzCols fuel vCnt vMaskOnes vCnt4 vMask4 k1 rem1 supp'
                ((k, chunk) :: acc)))) := rfl

private theorem extractNzCols_sorted_and_mono (vCnt vMaskOnes vCnt4 vMask4 : ℕ) :
    ∀ (fuel k rem supp : ℕ) (acc : List (ℕ × ℕ)),
      acc.reverse.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ acc, p.1 < k) →
      let res := extractNzCols fuel vCnt vMaskOnes vCnt4 vMask4 k rem supp acc
      res.2.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ m, supp.testBit m = true → res.1.testBit m = true) ∧
      (∀ p ∈ acc, p ∈ res.2)
  | 0, _, _, _, acc, hSort, _ => by
      simp only [extractNzCols_zero, revList_eq, List.append_nil]
      exact ⟨hSort, (fun _ h => h), (fun _ h => List.mem_reverse.mpr h)⟩
  | fuel + 1, k, rem, supp, acc, hSort, hLt => by
      simp only [extractNzCols_succ, bcond_eq_ite, forceNatK_eq, nat_land_eq, nat_shr_eq,
        nat_lor_eq, nat_shl_eq, nat_add_eq]
      split_ifs
      · simp only [revList_eq, List.append_nil]
        exact ⟨hSort, (fun _ h => h), (fun _ h => List.mem_reverse.mpr h)⟩
      · exact extractNzCols_sorted_and_mono vCnt vMaskOnes vCnt4 vMask4 fuel (k + 4)
          (rem >>> vCnt4) supp acc hSort (fun p hp => by have := hLt p hp; omega)
      · exact extractNzCols_sorted_and_mono vCnt vMaskOnes vCnt4 vMask4 fuel (k + 1)
          (rem >>> vCnt) supp acc hSort (fun p hp => by have := hLt p hp; omega)
      · have hSort' : ((k, rem &&& vMaskOnes) :: acc).reverse.Pairwise (fun a b => a.1 < b.1) := by
          rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hSort, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          exact hLt a (List.mem_reverse.mp ha)
        have hLt' : ∀ p ∈ (k, rem &&& vMaskOnes) :: acc, p.1 < k + 1 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · omega
          · have := hLt p htl; omega
        rcases extractNzCols_sorted_and_mono vCnt vMaskOnes vCnt4 vMask4 fuel (k + 1)
          (rem >>> vCnt) (supp ||| (1 <<< k)) ((k, rem &&& vMaskOnes) :: acc) hSort' hLt' with
          ⟨hS, hM, hIn⟩
        refine ⟨hS, fun m hm => hM m (by rw [Nat.testBit_or, hm]; rfl),
          fun p hp => hIn p (List.mem_cons_of_mem _ hp)⟩

private theorem extractNzCols_hit {vCnt vMaskOnes vCnt4 vMask4 : ℕ}
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hc4 : vCnt4 = 4 * vCnt)
    (hm4 : vMask4 = 2 ^ vCnt4 - 1) :
    ∀ (fuel k rem supp : ℕ) (acc : List (ℕ × ℕ)) {kT j : ℕ},
      acc.reverse.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ acc, p.1 < k) →
      k ≤ kT → kT - k < fuel → j < vCnt →
      rem.testBit ((kT - k) * vCnt + j) = true →
      let res := extractNzCols fuel vCnt vMaskOnes vCnt4 vMask4 k rem supp acc
      res.1.testBit kT = true ∧ ∃ chunk, (kT, chunk) ∈ res.2 ∧ chunk.testBit j = true
  | 0, _, _, _, _, _, _, _, _, _, hFuel, _, _ => by omega
  | fuel + 1, k, rem, supp, acc, kT, j, hSort, hLt, hkLe, hFuel, hjLt, hBit => by
      simp only [extractNzCols_succ, bcond_eq_ite, forceNatK_eq, nat_land_eq, nat_shr_eq,
        nat_lor_eq, nat_shl_eq, nat_add_eq]
      have hRemNe : Nat.beq rem 0 = false :=
        (nat_beq_eq_false _ _).mpr (ne_zero_of_testBit hBit)
      rw [hRemNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hSkip4 : Nat.beq (rem &&& vMask4) 0 = true
      · rw [hSkip4]; simp only [↓reduceIte]
        have hm4Zero : rem &&& vMask4 = 0 := (nat_beq_eq_true _ _).mp hSkip4
        have hkGe4 : k + 4 ≤ kT := by
          by_contra hNotGe
          have hSubLt4 : (kT - k) * vCnt + j < vCnt4 := by
            rw [hc4]
            have : kT - k ≤ 3 := by omega
            have : (kT - k) * vCnt ≤ 3 * vCnt := Nat.mul_le_mul_right vCnt this
            omega
          have hTest4 : (rem &&& vMask4).testBit ((kT - k) * vCnt + j) = true := by
            rw [Nat.testBit_and, hm4, Nat.testBit_two_pow_sub_one, hBit]
            simp [hSubLt4]
          rw [hm4Zero] at hTest4; simp at hTest4
        have hBit4 : (rem >>> vCnt4).testBit ((kT - (k + 4)) * vCnt + j) = true := by
          rw [Nat.testBit_shiftRight, hc4]
          have hIdxEq : 4 * vCnt + ((kT - (k + 4)) * vCnt + j) = (kT - k) * vCnt + j := by
            have hd : 4 + (kT - (k + 4)) = kT - k := by omega
            calc 4 * vCnt + ((kT - (k + 4)) * vCnt + j)
                = (4 + (kT - (k + 4))) * vCnt + j := by ring
              _ = (kT - k) * vCnt + j := by rw [hd]
          rwa [hIdxEq]
        exact extractNzCols_hit hm1 hc4 hm4 fuel (k + 4) (rem >>> vCnt4) supp acc
          hSort (fun p hp => by have := hLt p hp; omega) hkGe4 (by omega) hjLt hBit4
      · simp only [hSkip4, Bool.false_eq_true, ↓reduceIte]
        rcases Nat.eq_or_lt_of_le hkLe with rfl | hkLtT
        · simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hBit
          have hChunkBit : (rem &&& vMaskOnes).testBit j = true := by
            rw [Nat.testBit_and, hm1, Nat.testBit_two_pow_sub_one, hBit]
            simp [hjLt]
          have hChunkNe : Nat.beq (rem &&& vMaskOnes) 0 = false :=
            (nat_beq_eq_false _ _).mpr (ne_zero_of_testBit hChunkBit)
          rw [hChunkNe]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hSort' : ((k, rem &&& vMaskOnes) :: acc).reverse.Pairwise (fun a b => a.1 < b.1) := by
            rw [List.reverse_cons, List.pairwise_append]
            refine ⟨hSort, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb
            exact hLt a (List.mem_reverse.mp ha)
          have hLt' : ∀ p ∈ (k, rem &&& vMaskOnes) :: acc, p.1 < k + 1 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · omega
            · have := hLt p htl; omega
          rcases extractNzCols_sorted_and_mono vCnt vMaskOnes vCnt4 vMask4 fuel (k + 1)
            (rem >>> vCnt) (supp ||| (1 <<< k)) ((k, rem &&& vMaskOnes) :: acc) hSort' hLt' with
            ⟨_, hM, hIn⟩
          refine ⟨hM k (by rw [Nat.testBit_or, one_shl_testBit_self, Bool.or_true]),
            rem &&& vMaskOnes, hIn _ List.mem_cons_self, hChunkBit⟩
        · have hBit1 : (rem >>> vCnt).testBit ((kT - (k + 1)) * vCnt + j) = true := by
            rw [Nat.testBit_shiftRight]
            have hIdxEq : vCnt + ((kT - (k + 1)) * vCnt + j) = (kT - k) * vCnt + j := by
              have hd : 1 + (kT - (k + 1)) = kT - k := by omega
              calc vCnt + ((kT - (k + 1)) * vCnt + j)
                  = (1 + (kT - (k + 1))) * vCnt + j := by ring
                _ = (kT - k) * vCnt + j := by rw [hd]
            rwa [hIdxEq]
          split_ifs
          · exact extractNzCols_hit hm1 hc4 hm4 fuel (k + 1) (rem >>> vCnt) supp acc
              hSort (fun p hp => by have := hLt p hp; omega) (by omega) (by omega) hjLt hBit1
          · have hSort' : ((k, rem &&& vMaskOnes) :: acc).reverse.Pairwise (fun a b => a.1 < b.1) := by
              rw [List.reverse_cons, List.pairwise_append]
              refine ⟨hSort, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb; subst hb
              exact hLt a (List.mem_reverse.mp ha)
            have hLt' : ∀ p ∈ (k, rem &&& vMaskOnes) :: acc, p.1 < k + 1 := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | htl
              · omega
              · have := hLt p htl; omega
            exact extractNzCols_hit hm1 hc4 hm4 fuel (k + 1) (rem >>> vCnt)
              (supp ||| (1 <<< k)) ((k, rem &&& vMaskOnes) :: acc)
              hSort' hLt' (by omega) (by omega) hjLt hBit1

private theorem dotInter_cons (kc : ℕ × ℕ) (rest : List (ℕ × ℕ)) (inter prevK acc : ℕ) :
    dotInter (kc :: rest) inter prevK acc =
      (forceNatK 0 (Nat.shiftRight inter (Nat.sub kc.1 prevK)) fun inter' =>
       bcond (Nat.beq inter' 0) acc
         (bcond (Nat.beq (Nat.land inter' 1) 1)
           (forceNatK 0 (Nat.lor acc kc.2) fun acc1 => dotInter rest inter' kc.1 acc1)
           (dotInter rest inter' kc.1 acc))) := rfl

private theorem dotInter_mono (j : ℕ) :
    ∀ (nz : List (ℕ × ℕ)) (inter prevK acc : ℕ),
      acc.testBit j = true → (dotInter nz inter prevK acc).testBit j = true
  | [], _, _, _, h => h
  | kc :: rest, inter, prevK, acc, h => by
      rw [dotInter_cons]
      simp only [forceNatK_eq, bcond_eq_ite, nat_lor_eq]
      split_ifs
      · exact h
      · apply dotInter_mono j rest
        rw [Nat.testBit_or, h]; rfl
      · exact dotInter_mono j rest _ _ acc h

private theorem shr_shr_sub (inter0 prevK k : ℕ) (hle : prevK ≤ k) :
    (inter0 >>> prevK) >>> (k - prevK) = inter0 >>> k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  have hEq : prevK + (k - prevK + i) = k + i := by omega
  rw [hEq]

private theorem dotInter_hit {inter0 kT chunkT j : ℕ}
    (hInterBit : inter0.testBit kT = true)
    (hChunkBit : chunkT.testBit j = true) :
    ∀ (nz : List (ℕ × ℕ)) (prevK acc : ℕ),
      nz.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ nz, prevK ≤ p.1) →
      (kT, chunkT) ∈ nz →
      (dotInter nz (inter0 >>> prevK) prevK acc).testBit j = true
  | [], _, _, _, _, hMem => nomatch hMem
  | (k, chunk) :: rest, prevK, acc, hPair, hGe, hMem => by
      rw [dotInter_cons]
      simp only [forceNatK_eq, bcond_eq_ite, nat_shr_eq, nat_sub_eq, nat_land_eq, nat_lor_eq]
      have hPrevLeK : prevK ≤ k := hGe (k, chunk) List.mem_cons_self
      rw [shr_shr_sub inter0 prevK k hPrevLeK]
      rcases List.pairwise_cons.mp hPair with ⟨hKAll, hRestPair⟩
      have hRestGe : ∀ p ∈ rest, k ≤ p.1 := fun p hp => Nat.le_of_lt (hKAll p hp)
      have hkLeKT : k ≤ kT := by
        rcases List.mem_cons.mp hMem with hEq | hTl
        · have := congrArg Prod.fst hEq; omega
        · exact Nat.le_of_lt (hKAll _ hTl)
      have hInterKBit : (inter0 >>> k).testBit (kT - k) = true := by
        rw [Nat.testBit_shiftRight]
        have : k + (kT - k) = kT := by omega
        rwa [this]
      have hInterNe0 : Nat.beq (inter0 >>> k) 0 = false :=
        (nat_beq_eq_false _ _).mpr (ne_zero_of_testBit hInterKBit)
      rw [hInterNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hMem with hEq | hTl
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hBit0 : Nat.beq ((inter0 >>> kT) &&& 1) 1 = true :=
          (bitIsSet_iff_testBit inter0 kT).mpr hInterBit
        rw [hBit0]; simp only [↓reduceIte]
        apply dotInter_mono j rest
        rw [Nat.testBit_or, hChunkBit, Bool.or_true]
      · split_ifs
        · exact dotInter_hit hInterBit hChunkBit rest k (acc ||| chunk) hRestPair hRestGe hTl
        · exact dotInter_hit hInterBit hChunkBit rest k acc hRestPair hRestGe hTl

instance : LawfulLoopState BuStreamState where
  branchLoop_preserves s k hs hk := by
    cases s <;> simp only [LoopState.branchLoop, forceNatK_eq, seqList_eq] <;>
      first | exact hs | exact hk _ hs

def ZEntryBwValid (sepLByA sepRByA : BST (BST ℕ)) (activeAv : List ℕ)
    (allTriples : List (ℕ × ℕ × ℕ)) (nCols vCnt a b z : ℕ) : Prop :=
  ∀ k < nCols, ∀ j < vCnt,
    sepBit sepLByA a (activeAv.getD k 65537) = false →
    (∃ b1, (b1, k, j) ∈ allTriples ∧ sepBit sepRByA b b1 = false) →
    (z >>> 1).testBit j = true

private theorem mkZ_bwValid {sepLByA sepRByA : BST (BST ℕ)} {activeAv : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)} {maskLBST : BST ℕ}
    {nCols vCnt vMaskOnes vCnt4 vMask4 preB suppMask mL1 a b : ℕ}
    {nzCols : List (ℕ × ℕ)}
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hc4 : vCnt4 = 4 * vCnt)
    (hm4 : vMask4 = 2 ^ vCnt4 - 1)
    (hML : ∀ a', maskLBST.getD 0 a' ≠ 0 → ∀ k < nCols,
      sepBit sepLByA a' (activeAv.getD k 65537) = false →
      ((maskLBST.getD 0 a') >>> 1).testBit k = true)
    (hPreB : ∀ {t : ℕ × ℕ × ℕ}, t ∈ allTriples → sepBit sepRByA b t.1 = false →
      preB.testBit (t.2.1 * vCnt + t.2.2) = true)
    (hExt : extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [] = (suppMask, nzCols))
    (hmL1Eq : mL1 = maskLBST.getD 0 a)
    (hmL1Ne : mL1 ≠ 0) :
    ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a b
      (((bcond (Nat.beq ((mL1 >>> 1) &&& suppMask) 0) 0
          (dotInter nzCols ((mL1 >>> 1) &&& suppMask) 0 0)) <<< 1) ||| 1) := by
  intro k hk j hj hNoSepL ⟨b1, hTrMem, hNoSepR⟩
  rw [shl1_or1_shr1, bcond_eq_ite]
  have hPreBit : preB.testBit ((k - 0) * vCnt + j) = true := by
    simpa using hPreB hTrMem hNoSepR
  have hSort := (extractNzCols_sorted_and_mono vCnt vMaskOnes vCnt4 vMask4 nCols 0 preB 0 []
    List.Pairwise.nil (fun _ h => nomatch h)).1
  have hHit := extractNzCols_hit hm1 hc4 hm4 nCols 0 preB 0 []
    List.Pairwise.nil (fun _ h => nomatch h) (Nat.zero_le k) (by omega) hj hPreBit
  dsimp only at hSort hHit
  rw [hExt] at hSort hHit
  rcases hHit with ⟨hSuppBit, chunk, hChunkMem, hChunkBit⟩
  have hmLBit : (mL1 >>> 1).testBit k = true := by
    rw [hmL1Eq] at hmL1Ne ⊢
    exact hML a hmL1Ne k hk hNoSepL
  have hInterBit : ((mL1 >>> 1) &&& suppMask).testBit k = true := by
    rw [Nat.testBit_and, hmLBit, hSuppBit]; rfl
  have hInterNe : Nat.beq ((mL1 >>> 1) &&& suppMask) 0 = false :=
    (nat_beq_eq_false _ _).mpr (ne_zero_of_testBit hInterBit)
  rw [hInterNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  simpa using dotInter_hit hInterBit hChunkBit nzCols 0 0 hSort
    (fun _ _ => Nat.zero_le _) hChunkMem

private def BuStreamInv (sepLByA sepRByA : BST (BST ℕ)) (activeAv : List ℕ)
    (allTriples : List (ℕ × ℕ × ℕ)) (nCols vCnt b : ℕ) : BuStreamState → Prop
  | .fail => True
  | .done cnt pairs =>
      cnt = pairs.length ∧
      pairs.Pairwise (fun p q => p.1 < q.1) ∧
      ∀ p ∈ pairs, ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt p.1 b p.2
  | .cont _ minA cnt revPairs =>
      cnt = revPairs.length ∧
      revPairs.reverse.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ revPairs, p.1 < minA ∧
        ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt p.1 b p.2)

private theorem buStreamStep_inv {sepLByA sepRByA : BST (BST ℕ)} {activeAv : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)} {maskLBST : BST ℕ}
    {nCols vCnt vMaskOnes vCnt4 vMask4 preB suppMask b : ℕ}
    {nzCols : List (ℕ × ℕ)}
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hc4 : vCnt4 = 4 * vCnt)
    (hm4 : vMask4 = 2 ^ vCnt4 - 1)
    (hML : ∀ a', maskLBST.getD 0 a' ≠ 0 → ∀ k < nCols,
      sepBit sepLByA a' (activeAv.getD k 65537) = false →
      ((maskLBST.getD 0 a') >>> 1).testBit k = true)
    (hPreB : ∀ {t : ℕ × ℕ × ℕ}, t ∈ allTriples → sepBit sepRByA b t.1 = false →
      preB.testBit (t.2.1 * vCnt + t.2.2) = true)
    (hExt : extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [] = (suppMask, nzCols))
    (st : BuStreamState)
    (h : BuStreamInv sepLByA sepRByA activeAv allTriples nCols vCnt b st) :
    BuStreamInv sepLByA sepRByA activeAv allTriples nCols vCnt b
      (buStreamStep suppMask nzCols maskLBST st) := by
  cases st with
  | fail => exact trivial
  | done _ _ => exact h
  | cont n minA cnt revPairs =>
      rcases h with ⟨hCnt, hPair, hMem⟩
      unfold buStreamStep
      simp only [forceNatK_eq, bstGet14_eq, nat_land_eq, nat_shr_eq, nat_shl_eq,
        nat_lor_eq, nat_sub_eq, nat_add_eq]
      have finish_done : BuStreamInv sepLByA sepRByA activeAv allTriples nCols vCnt b
          (.done cnt (revList revPairs [])) := by
        simp only [BuStreamInv, revList_eq, List.append_nil, List.length_reverse]
        exact ⟨hCnt, hPair, fun p hp => (hMem p (List.mem_reverse.mp hp)).2⟩
      cases hn0 : Nat.beq n 0
      · dsimp only [bcond]
        cases hr0 : Nat.beq (n &&& 65535) 0
        · dsimp only [bcond]
          set a := (n &&& 65535) - 1
          cases hMinBad : Bool.not (Nat.ble minA a)
          · dsimp only [bcond]
            have hMinLe : minA ≤ a := by simpa using hMinBad
            cases hmL0 : Nat.beq (maskLBST.getD 0 a) 0
            · dsimp only [bcond]
              have hmLNe : maskLBST.getD 0 a ≠ 0 := (nat_beq_eq_false _ _).mp hmL0
              have hZV := mkZ_bwValid hm1 hc4 hm4 hML hPreB hExt rfl hmLNe
              set z := ((bcond (Nat.beq (((maskLBST.getD 0 a) >>> 1) &&& suppMask) 0) 0
                          (dotInter nzCols (((maskLBST.getD 0 a) >>> 1) &&& suppMask) 0 0)) <<< 1) ||| 1
              have hPair' : ((a, z) :: revPairs).reverse.Pairwise (fun p q => p.1 < q.1) := by
                rw [List.reverse_cons, List.pairwise_append]
                refine ⟨hPair, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
                simp only [List.mem_singleton] at hq; subst hq
                exact Nat.lt_of_lt_of_le (hMem p (List.mem_reverse.mp hp)).1 hMinLe
              cases Nat.beq (n >>> 16) 0
              · dsimp only [bcond]
                refine ⟨by simp [hCnt], hPair', fun p hp => ?_⟩
                rcases List.mem_cons.mp hp with rfl | htl
                · exact ⟨Nat.lt_succ_self a, hZV⟩
                · exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le (hMem p htl).1 hMinLe)
                    (Nat.lt_succ_self a), (hMem p htl).2⟩
              · dsimp only [bcond]
                simp only [BuStreamInv, revList_eq, List.append_nil, List.length_reverse,
                  List.length_cons, hCnt]
                refine ⟨trivial, hPair', fun p hp => ?_⟩
                rcases List.mem_cons.mp (List.mem_reverse.mp hp) with rfl | htl
                · exact hZV
                · exact (hMem p htl).2
            · exact trivial
          · exact trivial
        · exact finish_done
      · exact finish_done

private theorem evalAllBuOrBanded_nil (nCols vCnt vMaskOnes vCnt4 vMask4 : ℕ)
    (wGroups : List OrBandGroup) (sepRByA : BST (BST ℕ)) (maskLBST : BST ℕ)
    (minB cntB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST [] minB cntB acc =
      some (bstOfSortedLen cntB (revList acc [])) := rfl

private theorem evalAllBuOrBanded_cons (nCols vCnt vMaskOnes vCnt4 vMask4 : ℕ)
    (wGroups : List OrBandGroup) (sepRByA : BST (BST ℕ)) (maskLBST : BST ℕ)
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB cntB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST (p :: rest) minB cntB acc =
      (forceNatK none p.1 fun b =>
       forceNatK none p.2 fun qAsPacked =>
       bcond (Bool.not (Nat.ble minB b)) none
         (bcond (Nat.beq qAsPacked 0) none
           (forceNatK none (Nat.add b 1) fun minB' =>
            forceNatK none (Nat.add cntB 1) fun cntB' =>
            bcond (Nat.ble qAsPacked 65535)
              (forceNatK none (Nat.sub qAsPacked 1) fun a0 =>
               forceNatK none (bstGet14 0 maskLBST a0) fun mL1 =>
               bcond (Nat.beq mL1 0) none
                 (seqBST (bstGet14 .empty sepRByA b) fun bBands =>
                  forceNatK none (evalBandGroupsOr b bBands wGroups 0) fun preB =>
                  seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [])
                    fun suppMask nzCols =>
                  forceNatK none (Nat.shiftRight mL1 1) fun mL =>
                  forceNatK none (Nat.land mL suppMask) fun inter =>
                  forceNatK none
                    (bcond (Nat.beq inter 0) 0 (dotInter nzCols inter 0 0))
                    fun hitV =>
                  forceNatK none (Nat.lor (Nat.shiftLeft hitV 1) 1) fun z =>
                  evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST
                    rest minB' cntB' ((b, .node a0 z .empty .empty) :: acc)))
              (seqBST (bstGet14 .empty sepRByA b) fun bBands =>
               forceNatK none (evalBandGroupsOr b bBands wGroups 0) fun preB =>
               seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [])
                 fun suppMask nzCols =>
               forceNatK none suppMask fun suppMaskF =>
               seqList nzCols fun nzColsF =>
               let tUnpack :=
                 bcond (Nat.beq (Nat.shiftRight qAsPacked 256) 0) bLoop4
                   (bcond (Nat.beq (Nat.shiftRight qAsPacked 1024) 0) bLoop6 bLoop13)
               match BuStreamState.toOption
                   (iterateBLoop (buStreamStep suppMaskF nzColsF maskLBST)
                     tUnpack (.cont qAsPacked 0 0 [])) with
               | some (cntA, azPairs) =>
                   forceNatK none cntA fun cntAF =>
                   bcond (Bool.or (Nat.beq cntAF 0) (Bool.not (Nat.ble cntAF 8191))) none
                     (seqList azPairs fun azPairsF =>
                      seqBST (bstOfSortedLen cntAF azPairsF) fun inF =>
                      evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST
                        rest minB' cntB' ((b, inF) :: acc))
               | none => none)))) := rfl

private theorem evalAllBuOrBanded_aux {sepLByA sepRByA : BST (BST ℕ)}
    {activeAv : List ℕ} {allTriples : List (ℕ × ℕ × ℕ)}
    {wGroups : List OrBandGroup} {maskLBST : BST ℕ}
    {nCols vCnt vMaskOnes vCnt4 vMask4 : ℕ}
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hc4 : vCnt4 = 4 * vCnt)
    (hm4 : vMask4 = 2 ^ vCnt4 - 1)
    (hML : ∀ a', maskLBST.getD 0 a' ≠ 0 → ∀ k < nCols,
      sepBit sepLByA a' (activeAv.getD k 65537) = false →
      ((maskLBST.getD 0 a') >>> 1).testBit k = true)
    (hWG : ∀ (b : ℕ) {t : ℕ × ℕ × ℕ}, t ∈ allTriples → sepBit sepRByA b t.1 = false →
      (evalBandGroupsOr b (sepRByA.getD .empty b) wGroups 0).testBit
        (t.2.1 * vCnt + t.2.2) = true) :
    ∀ (bus : List (ℕ × ℕ)) (minB cntB : ℕ) (acc : List (ℕ × BST ℕ)) (zByBBST : BST (BST ℕ)),
      cntB = acc.length →
      acc.length + bus.length ≤ 16383 →
      acc.reverse.Pairwise (fun p q => p.1 < q.1) →
      (∀ pair ∈ acc, pair.1 < minB ∧
        ∀ a, pair.2.getD 0 a ≠ 0 →
          ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a pair.1 (pair.2.getD 0 a)) →
      evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST
        bus minB cntB acc = some zByBBST →
      ∀ b a, (zByBBST.getD .empty b).getD 0 a ≠ 0 →
        ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a b
          ((zByBBST.getD .empty b).getD 0 a)
  | [], _, cntB, acc, zByBBST, hCntB, hLen, hPair, hAcc, hEq => by
      rw [evalAllBuOrBanded_nil] at hEq
      simp only [Option.some.injEq, revList_eq, List.append_nil] at hEq
      subst hEq
      intro b a hNe
      rw [bstOfSortedLen_getD acc.reverse (by simp [hCntB]) hPair
          (by simp only [List.length_reverse]; omega)] at hNe ⊢
      have hInNe : assocGetD BST.empty acc.reverse b ≠ BST.empty := by
        intro hEmp; rw [hEmp, BST.getD_empty] at hNe; exact hNe rfl
      have hMem := List.mem_reverse.mp (mem_of_assocGetD_ne BST.empty hInNe)
      exact (hAcc (b, assocGetD BST.empty acc.reverse b) hMem).2 a hNe
  | (b, qAsPacked) :: rest, minB, cntB, acc, zByBBST, hCntB, hLen, hPair, hAcc, hEq => by
      rw [evalAllBuOrBanded_cons] at hEq
      simp only [forceNatK_eq, bstGet14_eq, seqBST_eq, seqList_eq, nat_add_eq, nat_sub_eq,
        nat_shr_eq, nat_land_eq, nat_shl_eq, nat_lor_eq] at hEq
      cases hMinBad : Bool.not (Nat.ble minB b)
      · rw [hMinBad] at hEq
        dsimp only [bcond] at hEq
        have hbMin : minB ≤ b := by simpa using hMinBad
        cases hQ0 : Nat.beq qAsPacked 0
        · rw [hQ0] at hEq
          dsimp only [bcond] at hEq
          set preB := evalBandGroupsOr b (sepRByA.getD .empty b) wGroups 0
          rcases hExt : extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [] with
            ⟨suppMask, nzCols⟩
          have push_inner : ∀ (inF : BST ℕ),
              (∀ a, inF.getD 0 a ≠ 0 →
                ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a b (inF.getD 0 a)) →
              evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4 wGroups sepRByA maskLBST
                rest (b + 1) (cntB + 1) ((b, inF) :: acc) = some zByBBST →
              ∀ b' a, (zByBBST.getD .empty b').getD 0 a ≠ 0 →
                ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a b'
                  ((zByBBST.getD .empty b').getD 0 a) := by
            intro inF hInValid hRecEq
            have hPair' : ((b, inF) :: acc).reverse.Pairwise (fun p q => p.1 < q.1) := by
              rw [List.reverse_cons, List.pairwise_append]
              refine ⟨hPair, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
              simp only [List.mem_singleton] at hq; subst hq
              exact Nat.lt_of_lt_of_le (hAcc p (List.mem_reverse.mp hp)).1 hbMin
            have hAcc' : ∀ pair ∈ (b, inF) :: acc, pair.1 < b + 1 ∧
                ∀ a, pair.2.getD 0 a ≠ 0 →
                  ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a pair.1 (pair.2.getD 0 a) := by
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨Nat.lt_succ_self b, hInValid⟩
              · exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le (hAcc pair htl).1 hbMin)
                  (Nat.lt_succ_self b), (hAcc pair htl).2⟩
            exact evalAllBuOrBanded_aux hm1 hc4 hm4 hML hWG rest (b + 1) (cntB + 1)
              ((b, inF) :: acc) zByBBST (by simp [hCntB]) (by simp at hLen ⊢; omega)
              hPair' hAcc' hRecEq
          cases h1A : Nat.ble qAsPacked 65535
          · rw [h1A] at hEq
            dsimp only [bcond] at hEq
            change (seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 []) _) = _ at hEq
            rw [hExt] at hEq
            simp only [seqProd_eq] at hEq
            set tUnpack : BLoop :=
              Bool.rec (Bool.rec bLoop13 bLoop6 ((qAsPacked >>> 1024).beq 0))
                bLoop4 ((qAsPacked >>> 256).beq 0)
            cases hStream : BuStreamState.toOption
                (iterateBLoop (buStreamStep suppMask nzCols maskLBST)
                  tUnpack (.cont qAsPacked 0 0 [])) with
            | none => rw [hStream] at hEq; cases hEq
            | some caPair =>
                rcases caPair with ⟨cntA, azPairs⟩
                rw [hStream] at hEq
                dsimp only at hEq
                cases hCntBad : Bool.or (Nat.beq cntA 0) (Bool.not (Nat.ble cntA 8191))
                · rw [hCntBad] at hEq
                  dsimp only [bcond] at hEq
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_false,
                    nat_ble_eq_true] at hCntBad
                  have hBuSpec : cntA = azPairs.length ∧
                      azPairs.Pairwise (fun p q => p.1 < q.1) ∧
                      ∀ p ∈ azPairs, ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt p.1 b p.2 :=
                    iterateBLoop_of_toOption BuStreamState.toOption
                      (BuStreamInv sepLByA sepRByA activeAv allTriples nCols vCnt b)
                      tUnpack (.cont qAsPacked 0 0 []) hStream
                      ⟨rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
                      (buStreamStep_inv hm1 hc4 hm4 hML (hWG b) hExt)
                      (fun s hs hOpt => by
                        cases s with
                        | fail => cases hOpt
                        | cont _ _ _ _ => cases hOpt
                        | done _ _ =>
                            simp only [BuStreamState.toOption, Option.some.injEq, Prod.mk.injEq] at hOpt
                            rcases hOpt with ⟨rfl, rfl⟩
                            exact hs)
                  rcases hBuSpec with ⟨hCntAEq, hAzPair, hAzV⟩
                  refine push_inner (bstOfSortedLen cntA azPairs) ?_ hEq
                  intro a haNe
                  have hAzLen : azPairs.length ≤ 16383 := by omega
                  rw [bstOfSortedLen_getD azPairs hCntAEq hAzPair hAzLen] at haNe ⊢
                  exact hAzV (a, assocGetD 0 azPairs a) (mem_of_assocGetD_ne 0 haNe)
                · rw [hCntBad] at hEq; cases hEq
          · rw [h1A] at hEq
            dsimp only [bcond] at hEq
            set a0 := qAsPacked - 1
            cases hmL0 : Nat.beq (maskLBST.getD 0 a0) 0
            · rw [hmL0] at hEq
              dsimp only [bcond] at hEq
              change (seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 []) _) = _ at hEq
              rw [hExt] at hEq
              simp only [seqProd_eq] at hEq
              have hmLNe : maskLBST.getD 0 a0 ≠ 0 := (nat_beq_eq_false _ _).mp hmL0
              have hZV := mkZ_bwValid hm1 hc4 hm4 hML (hWG b) hExt rfl hmLNe
              refine push_inner _ ?_ hEq
              intro a haNe
              simp only [BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true] at haNe ⊢
              by_cases haEq : a = a0
              · subst haEq; simp only [↓reduceIte]; exact hZV
              · simp [haEq] at haNe
            · rw [hmL0] at hEq; cases hEq
        · rw [hQ0] at hEq; cases hEq
      · rw [hMinBad] at hEq; cases hEq

/-! ## 7. `checkRowIntraSep`, `checkRawRowOffDiag`, `verifyUBwStep`, and `tileRectOK_of_compactBatch` -/

private def SymPairSep (sepLByA sepRByA : BST (BST ℕ)) (p q : ℕ × ℕ) : Prop :=
  (sepBit sepLByA p.1 q.1 = true ∧ sepBit sepLByA q.1 p.1 = true) ∨
  (sepBit sepRByA p.2 q.2 = true ∧ sepBit sepRByA q.2 p.2 = true)

private theorem SymPairSep.symm {sepLByA sepRByA : BST (BST ℕ)} {p q : ℕ × ℕ}
    (h : SymPairSep sepLByA sepRByA p q) : SymPairSep sepLByA sepRByA q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

private theorem allSepFromPair_cons (sepLByA sepRByA : BST (BST ℕ)) (a b : ℕ)
    (q : ℕ × ℕ) (qs : List (ℕ × ℕ)) :
    allSepFromPair sepLByA sepRByA a b (q :: qs) =
      bcond (Bool.or (Bool.and (sepBitBw sepLByA a q.1) (sepBitBw sepLByA q.1 a))
                     (Bool.and (sepBitBw sepRByA b q.2) (sepBitBw sepRByA q.2 b)))
        (allSepFromPair sepLByA sepRByA a b qs) false := rfl

private theorem allSepFromPair_sound {sepLByA sepRByA : BST (BST ℕ)} {a b : ℕ} :
    ∀ {qs : List (ℕ × ℕ)},
      allSepFromPair sepLByA sepRByA a b qs = true →
      ∀ q ∈ qs, SymPairSep sepLByA sepRByA (a, b) q
  | [], _, _, hq => nomatch hq
  | q :: qs, h, r, hr => by
      rw [allSepFromPair_cons] at h
      simp only [sepBitBw_eq] at h
      cases hOk : Bool.or (Bool.and (sepBit sepLByA a q.1) (sepBit sepLByA q.1 a))
                          (Bool.and (sepBit sepRByA b q.2) (sepBit sepRByA q.2 b))
      · rw [hOk] at h; cases h
      · rw [hOk] at h
        dsimp only [bcond] at h
        rcases List.mem_cons.mp hr with rfl | htl
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at hOk
          exact hOk
        · exact allSepFromPair_sound h r htl

private theorem checkRowIntraSep_cons (sepLByA sepRByA : BST (BST ℕ))
    (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    checkRowIntraSep sepLByA sepRByA (p :: ps) =
      bcond (allSepFromPair sepLByA sepRByA p.1 p.2 ps)
        (checkRowIntraSep sepLByA sepRByA ps) false := rfl

theorem checkRowIntraSep_sound {sepLByA sepRByA : BST (BST ℕ)} {row : List (ℕ × ℕ)}
    (hStrict : isStrictPairs row = true)
    (hIntra : checkRowIntraSep sepLByA sepRByA row = true) :
    ∀ p ∈ row, ∀ q ∈ row, p ≠ q →
      sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true := by
  have hNodup : row.Nodup := isStrictPairs_nodup hStrict
  clear hStrict
  have hPair : row.Pairwise (SymPairSep sepLByA sepRByA) := by
    clear hNodup
    induction row with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
        rw [checkRowIntraSep_cons] at hIntra
        cases hHd : allSepFromPair sepLByA sepRByA hd.1 hd.2 tl
        · rw [hHd] at hIntra; cases hIntra
        · rw [hHd] at hIntra
          dsimp only [bcond] at hIntra
          exact List.Pairwise.cons (allSepFromPair_sound hHd) (ih hIntra)
  clear hIntra
  intro p hp q hq hNe
  have hSym : SymPairSep sepLByA sepRByA p q := by
    induction row with
    | nil => nomatch hp
    | cons hd tl ih =>
        rcases List.pairwise_cons.mp hPair with ⟨hHdAll, hTlPair⟩
        rcases List.nodup_cons.mp hNodup with ⟨_, hTlNodup⟩
        rcases List.mem_cons.mp hp with rfl | hpTl
        · rcases List.mem_cons.mp hq with rfl | hqTl
          · exact absurd rfl hNe
          · exact hHdAll q hqTl
        · rcases List.mem_cons.mp hq with rfl | hqTl
          · exact (hHdAll p hpTl).symm
          · exact ih hTlNodup hTlPair hpTl hqTl
  rcases hSym with ⟨hL, _⟩ | ⟨hR, _⟩
  · exact Or.inl hL
  · exact Or.inr hR

def PairZOk (upperMask : ℕ) (zByBBST : BST (BST ℕ)) (p : ℕ × ℕ) : Prop :=
  let z := (zByBBST.getD .empty p.2).getD 0 p.1
  z ≠ 0 ∧ ((z >>> 1) &&& upperMask) = 0

private theorem checkRawRowStep_ok (upperMask : ℕ) (zByBBST : BST (BST ℕ)) :
    checkRawRowStep upperMask zByBBST .ok = .ok := rfl

private theorem checkRawRowStep_fail (upperMask : ℕ) (zByBBST : BST (BST ℕ)) :
    checkRawRowStep upperMask zByBBST .fail = .fail := rfl

private theorem checkRawRowStep_cont (upperMask : ℕ) (zByBBST : BST (BST ℕ)) (n : ℕ) :
    checkRawRowStep upperMask zByBBST (.cont n) =
      bcond (Nat.beq n 0) .ok
        (forceNatK .fail (Nat.land n 4294967295) fun rem =>
         bcond (Nat.beq rem 0) .ok
           (forceNatK .fail (Nat.sub rem 1) fun v =>
            forceNatK .fail (Nat.shiftRight v 15) fun a =>
            forceNatK .fail (Nat.land v 32767) fun b =>
            forceNatK .fail (bstGet14 0 (bstGet14 .empty zByBBST b) a) fun z =>
            bcond (Bool.or (Nat.beq z 0)
                (Bool.not (Nat.beq (Nat.land (Nat.shiftRight z 1) upperMask) 0)))
              .fail
              (forceNatK .fail (Nat.shiftRight n 32) fun n' =>
               bcond (Nat.beq n' 0) .ok (.cont n')))) := rfl

private theorem checkRawRowStep_iter_fail (upperMask : ℕ) (zByBBST : BST (BST ℕ)) :
    ∀ m : ℕ, ((checkRawRowStep upperMask zByBBST)^[m]) .fail = .fail
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply, checkRawRowStep_fail,
          checkRawRowStep_iter_fail upperMask zByBBST m]

private theorem iterateBLoop_rawRow_eq_iter (upperMask : ℕ) (zByBBST : BST (BST ℕ)) :
    ∀ (t : BLoop) (s : RawRowCheckState),
      iterateBLoop (checkRawRowStep upperMask zByBBST) t s =
        ((checkRawRowStep upperMask zByBBST)^[bLoopSteps t]) s
  | .leaf, _ => rfl
  | .node l r, s => by
      rw [iterateBLoop_node, iterateBLoop_rawRow_eq_iter upperMask zByBBST l s]
      dsimp only [bLoopSteps]
      rw [Nat.add_comm (bLoopSteps l) (bLoopSteps r), Function.iterate_add_apply]
      cases ((checkRawRowStep upperMask zByBBST)^[bLoopSteps l]) s with
      | ok =>
          symm
          clear l s
          induction bLoopSteps r with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply, checkRawRowStep_ok, ih]
      | fail => exact (checkRawRowStep_iter_fail upperMask zByBBST (bLoopSteps r)).symm
      | cont n =>
          change forceNatK .fail n (fun nF =>
            iterateBLoop (checkRawRowStep upperMask zByBBST) r (.cont nF)) = _
          rw [forceNatK_eq]
          exact iterateBLoop_rawRow_eq_iter upperMask zByBBST r (.cont n)

private theorem checkRawRowStep_lockstep (upperMask : ℕ) (zByBBST : BST (BST ℕ)) :
    ∀ (m n : ℕ) (acc : List (ℕ × ℕ)),
      ((checkRawRowStep upperMask zByBBST)^[m]) (.cont n) = .ok →
      (∀ p ∈ acc, PairZOk upperMask zByBBST p) →
      ∃ res, (unpackPStep^[m]) (.cont n acc) = .done res ∧
        ∀ p ∈ res, PairZOk upperMask zByBBST p
  | 0, _, _, hOk, _ => by cases hOk
  | m + 1, n, acc, hOk, hAcc => by
      rw [Function.iterate_succ_apply, checkRawRowStep_cont] at hOk
      rw [Function.iterate_succ_apply, unpackPStep_cont]
      simp only [forceNatK_eq, forceNat_eq, bstGet14_eq, nat_land_eq, nat_shr_eq,
        nat_sub_eq, nat_div_eq, nat_mod_eq, land_u32, shr_32, shr_15, land_32767] at hOk ⊢
      cases hn0 : Nat.beq n 0
      · rw [hn0] at hOk
        dsimp only [bcond] at hOk ⊢
        cases hr0 : Nat.beq (n % 4294967296) 0
        · rw [hr0] at hOk
          dsimp only [bcond] at hOk ⊢
          set v := n % 4294967296 - 1
          set a := v / 32768
          set b := v % 32768
          set z := (zByBBST.getD .empty b).getD 0 a
          cases hBadZ : Bool.or (Nat.beq z 0) (Bool.not (Nat.beq ((z >>> 1) &&& upperMask) 0))
          · rw [hBadZ] at hOk
            dsimp only [bcond] at hOk
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_false,
              nat_beq_eq_true] at hBadZ
            have hPairOk : PairZOk upperMask zByBBST (a, b) := hBadZ
            have hAcc' : ∀ p ∈ (a, b) :: acc, PairZOk upperMask zByBBST p := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact hPairOk
              · exact hAcc p htl
            cases hn'0 : Nat.beq (n / 4294967296) 0
            · rw [hn'0] at hOk
              dsimp only [bcond] at hOk ⊢
              exact checkRawRowStep_lockstep upperMask zByBBST m (n / 4294967296)
                ((a, b) :: acc) hOk hAcc'
            · dsimp only [bcond]
              rw [unpackPStep_iter_done, revList_eq, List.append_nil]
              exact ⟨((a, b) :: acc).reverse, rfl,
                fun p hp => hAcc' p (List.mem_reverse.mp hp)⟩
          · rw [hBadZ] at hOk
            dsimp only [bcond] at hOk
            rw [checkRawRowStep_iter_fail] at hOk
            cases hOk
        · dsimp only [bcond]
          rw [unpackPStep_iter_done, revList_eq, List.append_nil]
          exact ⟨acc.reverse, rfl, fun p hp => hAcc p (List.mem_reverse.mp hp)⟩
      · dsimp only [bcond]
        rw [unpackPStep_iter_done, revList_eq, List.append_nil]
        exact ⟨acc.reverse, rfl, fun p hp => hAcc p (List.mem_reverse.mp hp)⟩

theorem checkRawRowOffDiag_sound {upperMask n0 : ℕ} {zByBBST : BST (BST ℕ)}
    (h : checkRawRowOffDiag upperMask zByBBST n0 = true) :
    ∀ p ∈ unpackPairsFO n0, PairZOk upperMask zByBBST p := by
  rw [← unpackPairsBw_eq]
  unfold checkRawRowOffDiag at h
  unfold unpackPairsBw
  simp only [bcond_eq_ite, forceNatK_eq, bstGet14_eq, seqList_eq, nat_shr_eq, nat_land_eq,
    nat_sub_eq] at h ⊢
  by_cases hn0 : Nat.beq n0 0 = true
  · simp [hn0]
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1w : Nat.ble n0 4294967295 = true
    · simp only [h1w, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        nat_beq_eq_false, nat_beq_eq_true] at h ⊢
      intro p hp
      simp only [List.mem_singleton] at hp; subst hp
      exact h
    · simp only [h1w, Bool.false_eq_true, ↓reduceIte] at h ⊢
      set t := if Nat.beq (n0 >>> 256) 0 = true then bLoop3
               else if Nat.beq (n0 >>> 1024) 0 = true then bLoop5 else bLoop11
      have hRunOk : iterateBLoop (checkRawRowStep upperMask zByBBST) t (.cont n0) = .ok := by
        cases hIt : iterateBLoop (checkRawRowStep upperMask zByBBST) t (.cont n0) with
        | ok => rfl
        | fail => rw [hIt] at h; cases h
        | cont _ => rw [hIt] at h; cases h
      rw [iterateBLoop_rawRow_eq_iter] at hRunOk
      rcases checkRawRowStep_lockstep upperMask zByBBST (bLoopSteps t) n0 [] hRunOk
        (fun _ hm => nomatch hm) with ⟨res, hDone, hAllOk⟩
      rw [runUnpackPBw_eq_runUnpackP, runUnpackP_eq_iter, hDone]
      exact hAllOk

instance : LawfulLoopState VerifyUBwState where
  branchLoop_preserves s k hs hk := by
    cases s <;> simp only [LoopState.branchLoop, forceNatK_eq] <;>
      first | exact hs | exact hk _ hs

private def VerifyUBwInv (sepLByA sepRByA : BST (BST ℕ)) (rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (uLo uEnd vLo vHi : ℕ) : VerifyUBwState → Prop
  | .fail => True
  | .ok => TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi
  | .cont uIdx =>
      uLo ≤ uIdx ∧
      TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo (min uEnd uIdx) vLo vHi

private theorem upperMask_testBit_of_sepG {sepGByA : BST (BST ℕ)}
    {uIdx vLo vHi vCnt vBand vOff vMaskOnes v : ℕ}
    (hvCnt : vCnt = vHi - vLo)
    (hvBand : vBand = vLo / 256)
    (hvOff : vOff = vLo % 256)
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (hvLo : vLo ≤ v) (hvHi : v < vHi) (huv : uIdx < v)
    (hSepG : sepBit sepGByA uIdx v = true) :
    let bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
    let sliceMask := (bandMask >>> vOff) &&& vMaskOnes
    let upperMask :=
      if natLt uIdx vLo = true then sliceMask
      else (sliceMask >>> ((uIdx - vLo) + 1)) <<< ((uIdx - vLo) + 1)
    upperMask.testBit (v - vLo) = true := by
  dsimp only
  unfold sepBit at hSepG
  simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hSepG
  have hvBandEq : v / 256 = vBand := by
    have h1 : vLo / 256 ≤ v / 256 := Nat.div_le_div_right hvLo
    have h2 : v / 256 ≤ (vHi - 1) / 256 := Nat.div_le_div_right (by omega)
    omega
  have hvModEq : vOff + (v - vLo) = v % 256 := by
    have h1 := Nat.div_add_mod vLo 256
    have h2 := Nat.div_add_mod v 256
    omega
  have hSliceBit : (((sepGByA.getD .empty uIdx).getD 0 vBand >>> vOff) &&& vMaskOnes).testBit
      (v - vLo) = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hm1, Nat.testBit_two_pow_sub_one,
        hvModEq, ← hvBandEq, hSepG.2]
    have hj : v - vLo < vCnt := by omega
    simp [hj]
  split_ifs with hLtVLo
  · exact hSliceBit
  · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have hGe : (uIdx - vLo) + 1 ≤ v - vLo := by
      have : vLo ≤ uIdx := natLt_eq_false.mp (Bool.eq_false_iff.mpr hLtVLo)
      omega
    have hDec : decide (v - vLo ≥ (uIdx - vLo) + 1) = true := decide_eq_true hGe
    have hSubAdd : (uIdx - vLo) + 1 + (v - vLo - ((uIdx - vLo) + 1)) = v - vLo := by omega
    rw [hDec, hSubAdd, Bool.true_and]
    exact hSliceBit

private theorem verifyUBwStep_inv {sepLByA sepRByA sepGByA zByBBST : BST (BST ℕ)}
    {rowsPacked : BST ℕ} {activeAv : List ℕ} {allTriples : List (ℕ × ℕ × ℕ)}
    {nCols uLo uEnd vLo vHi vCnt vBand vOff vMaskOnes : ℕ}
    (hvCnt : vCnt = vHi - vLo)
    (hvBand : vBand = vLo / 256)
    (hvOff : vOff = vLo % 256)
    (hm1 : vMaskOnes = 2 ^ vCnt - 1)
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (hSurj : ∀ j < vCnt, ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j)),
      ∃ t ∈ allTriples, t.2.2 = j ∧ activeAv.getD t.2.1 65537 = q.1 ∧ t.1 = q.2)
    (hTriplesK : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hZValid : ∀ b a, (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      ZEntryBwValid sepLByA sepRByA activeAv allTriples nCols vCnt a b
        ((zByBBST.getD .empty b).getD 0 a))
    (st : VerifyUBwState)
    (hst : VerifyUBwInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi st) :
    VerifyUBwInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi
      (verifyUBwStep uEnd vLo vHi vBand vOff vMaskOnes
        sepLByA sepRByA rowsPacked sepGByA zByBBST st) := by
  cases st with
  | ok => exact hst
  | fail => exact trivial
  | cont uIdx =>
      rcases hst with ⟨huLoLe, hPrev⟩
      unfold verifyUBwStep
      simp only [bcond_eq_ite, forceNatK_eq, seqBool_eq, seqList_eq, bstGet14_eq,
        nat_land_eq, nat_shr_eq, nat_shl_eq, nat_add_eq, nat_sub_eq, unpackPairsBw_eq]
      by_cases hDone : Nat.ble uEnd uIdx = true
      · rw [hDone]; simp only [↓reduceIte, VerifyUBwInv]
        have hGe : uEnd ≤ uIdx := (nat_ble_eq_true _ _).mp hDone
        rwa [Nat.min_eq_left hGe] at hPrev
      · simp only [hDone, Bool.false_eq_true, ↓reduceIte]
        have huLtEnd : uIdx < uEnd := by
          have := (nat_ble_eq_false _ _).mp (Bool.eq_false_iff.mpr hDone); omega
        set bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
        set sliceMask := (bandMask >>> vOff) &&& vMaskOnes
        set upperMask :=
          if natLt uIdx vLo = true then sliceMask
          else (sliceMask >>> ((uIdx - vLo) + 1)) <<< ((uIdx - vLo) + 1)
        set nextSt := if Nat.ble uEnd (uIdx + 1) = true then VerifyUBwState.ok else .cont (uIdx + 1)
        have step_ok :
            ((∀ v, vLo ≤ v → v < vHi → uIdx < v → sepBit sepGByA uIdx v = true →
              ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 uIdx),
              ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
                sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true) ∧
             (vLo ≤ uIdx → uIdx < vHi →
              ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 uIdx),
              ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 uIdx),
                p ≠ q → sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true)) →
            VerifyUBwInv sepLByA sepRByA rowsPacked sepGByA uLo uEnd vLo vHi nextSt := by
          intro hCurU
          have hExt : TilePairChecks sepLByA sepRByA rowsPacked sepGByA uLo (uIdx + 1) vLo vHi := by
            intro u hu1 hu2
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hu2) with rfl | huLt
            · exact hCurU
            · exact hPrev u hu1 (lt_min (Nat.lt_trans huLt huLtEnd) huLt)
          dsimp only [nextSt]
          split_ifs with hNxtEnd
          · have hEndEq : uEnd = uIdx + 1 := by
              have := (nat_ble_eq_true _ _).mp hNxtEnd; omega
            subst hEndEq; exact hExt
          · refine ⟨by omega, ?_⟩
            have hMinEq : min uEnd (uIdx + 1) = uIdx + 1 := Nat.min_eq_right (by omega)
            rwa [hMinEq]
        have offDiag_of_rawOk :
            (Nat.beq upperMask 0 = true ∨
              checkRawRowOffDiag upperMask zByBBST (rowsPacked.getD 0 uIdx) = true) →
            ∀ v, vLo ≤ v → v < vHi → uIdx < v → sepBit sepGByA uIdx v = true →
              ∀ p ∈ unpackPairsFO (rowsPacked.getD 0 uIdx),
              ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 v),
                sepBit sepLByA p.1 q.1 = true ∨ sepBit sepRByA p.2 q.2 = true := by
          intro hOff v hvLo hvHi huv hSepG p hp q hq
          have hUpBit : upperMask.testBit (v - vLo) = true :=
            upperMask_testBit_of_sepG hvCnt hvBand hvOff hm1 hSameBand hvLo hvHi huv hSepG
          rcases hOff with hUp0 | hRaw
          · rw [(nat_beq_eq_true _ _).mp hUp0] at hUpBit; simp at hUpBit
          · rcases checkRawRowOffDiag_sound hRaw p hp with ⟨hzNe, hzAnd0⟩
            have hj : v - vLo < vCnt := by omega
            have hvEq : vLo + (v - vLo) = v := by omega
            rcases hSurj (v - vLo) hj q (by rwa [hvEq]) with ⟨tr, htrMem, htrJ, htrA, htrB⟩
            rcases tr with ⟨b1, k, j0⟩
            dsimp only at htrJ htrA htrB
            subst htrJ; subst htrB
            cases hSL : sepBit sepLByA p.1 q.1
            · cases hSR : sepBit sepRByA p.2 q.2
              · exfalso
                rw [← htrA] at hSL
                have hzBit : (((zByBBST.getD .empty p.2).getD 0 p.1) >>> 1).testBit (v - vLo) = true :=
                  hZValid p.2 p.1 hzNe k (hTriplesK _ htrMem) (v - vLo) hj hSL ⟨q.2, htrMem, hSR⟩
                have hAndBit : ((((zByBBST.getD .empty p.2).getD 0 p.1) >>> 1) &&& upperMask).testBit
                    (v - vLo) = true := by
                  rw [Nat.testBit_and, hzBit, hUpBit]; rfl
                rw [hzAnd0] at hAndBit; simp at hAndBit
              · exact Or.inr rfl
            · exact Or.inl rfl
        by_cases hIsDiag : Bool.and (Nat.ble vLo uIdx) (natLt uIdx vHi) = true
        · rw [hIsDiag]; simp only [↓reduceIte]
          set row := unpackPairsFO (rowsPacked.getD 0 uIdx)
          cases hDiagBad : Bool.or (Bool.not (isStrictPairs row))
              (Bool.not (checkRowIntraSep sepLByA sepRByA row))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hDiagBad
            have hIntra := checkRowIntraSep_sound hDiagBad.1 hDiagBad.2
            by_cases hUp0 : Nat.beq upperMask 0 = true
            · rw [hUp0]; simp only [↓reduceIte]
              exact step_ok ⟨offDiag_of_rawOk (Or.inl hUp0), fun _ _ => hIntra⟩
            · simp only [hUp0, Bool.false_eq_true, ↓reduceIte]
              by_cases hRaw : checkRawRowOffDiag upperMask zByBBST (rowsPacked.getD 0 uIdx) = true
              · rw [hRaw]; simp only [↓reduceIte]
                exact step_ok ⟨offDiag_of_rawOk (Or.inr hRaw), fun _ _ => hIntra⟩
              · simp [hRaw, VerifyUBwInv]
          · simp [VerifyUBwInv]
        · simp only [hIsDiag, Bool.false_eq_true, ↓reduceIte]
          have hNotDiag : ¬ (vLo ≤ uIdx ∧ uIdx < vHi) := by
            intro ⟨h1, h2⟩
            have : Bool.and (Nat.ble vLo uIdx) (natLt uIdx vHi) = true := by
              simp [Bool.and_eq_true, natLt_eq_true, h1, h2]
            exact hIsDiag this
          by_cases hUp0 : Nat.beq upperMask 0 = true
          · rw [hUp0]; simp only [↓reduceIte]
            exact step_ok ⟨offDiag_of_rawOk (Or.inl hUp0),
              fun h1 h2 => absurd ⟨h1, h2⟩ hNotDiag⟩
          · simp only [hUp0, Bool.false_eq_true, ↓reduceIte]
            by_cases hRaw : checkRawRowOffDiag upperMask zByBBST (rowsPacked.getD 0 uIdx) = true
            · rw [hRaw]; simp only [↓reduceIte]
              exact step_ok ⟨offDiag_of_rawOk (Or.inr hRaw),
                fun h1 h2 => absurd ⟨h1, h2⟩ hNotDiag⟩
            · simp [hRaw, VerifyUBwInv]

set_option maxHeartbeats 400000 in
theorem checkCompactTileAux_sound
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {rowsPacked : BST ℕ}
    {nG : ℕ} {t : CompactTileSpec}
    (hOk : checkCompactTileAux sepLByA sepRByA rowsPacked sepGByA nG t = true) :
    TilePairChecks sepLByA sepRByA rowsPacked sepGByA
      t.uLo (min (min nG (t.vLo + t.V)) (t.uLo + t.uCnt)) t.vLo (min nG (t.vLo + t.V)) := by
  unfold checkCompactTileAux at hOk
  simp only [forceNatK_eq] at hOk
  set vHi := capRangeEnd nG t.vLo t.V
  set uEnd := capRangeEnd vHi t.uLo t.uCnt
  have hvHiEq : vHi = min nG (t.vLo + t.V) := capRangeEnd_eq_min nG t.vLo t.V
  have huEndEq : uEnd = min vHi (t.uLo + t.uCnt) := capRangeEnd_eq_min vHi t.uLo t.uCnt
  rw [← hvHiEq, ← huEndEq]
  cases hEmptyTile : Bool.or (Nat.ble vHi t.vLo) (Nat.ble uEnd t.uLo)
  · rw [hEmptyTile] at hOk
    dsimp only [bcond] at hOk
    simp only [Bool.or_eq_false_iff, nat_ble_eq_false] at hEmptyTile
    rcases hEmptyTile with ⟨hvLoLt, huLoLt⟩
    cases hBadParam : Bool.or (Bool.not (Nat.ble t.V 64))
        (Bool.not (Nat.beq (Nat.shiftRight t.vLo 8) (Nat.shiftRight (Nat.sub vHi 1) 8)))
    · rw [hBadParam] at hOk
      dsimp only [bcond] at hOk
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
        nat_beq_eq_true, nat_shr_eq, nat_sub_eq, shr_8] at hBadParam
      rcases hBadParam with ⟨hV64, hSameBand⟩
      rw [buildVRBwStep_eq_buildVRStep] at hOk
      set vCnt := Nat.sub vHi t.vLo
      have hvCntDef : vCnt = vHi - t.vLo := rfl
      have hvCntLe64 : vCnt ≤ 64 := by omega
      set vBand := Nat.shiftRight t.vLo 8
      have hvBandDef : vBand = t.vLo / 256 := shr_8 t.vLo
      set vOff := Nat.land t.vLo 255
      have hvOffDef : vOff = t.vLo % 256 := land_255 t.vLo
      set vMaskOnes := Nat.sub (Nat.shiftLeft 1 vCnt) 1
      have hm1Def : vMaskOnes = 2 ^ vCnt - 1 := by
        dsimp only [vMaskOnes]; rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
      set vCnt4 := Nat.mul 4 vCnt
      have hc4Def : vCnt4 = 4 * vCnt := rfl
      set vMask4 := Nat.sub (Nat.shiftLeft 1 vCnt4) 1
      have hm4Def : vMask4 = 2 ^ vCnt4 - 1 := by
        dsimp only [vMask4]; rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
      cases hVR : BuildVRState.toOption
          (iterateBLoop (buildVRStep vCnt t.vLo rowsPacked) bLoop6 (.cont 0 0 0 [])) with
      | none => rw [hVR] at hOk; cases hOk
      | some vrTriple =>
          rcases vrTriple with ⟨vRowsPairs, expectedVTerms, _⟩
          rw [hVR] at hOk
          dsimp only at hOk
          rcases buildVR_sound hVR with ⟨hvRowsLen, hvRowsEq, hvRowsStrict, hExpEq, _⟩
          cases hExp0 : Nat.beq expectedVTerms 0
          · rw [hExp0] at hOk
            dsimp only [bcond] at hOk
            cases hAv : unpackU16BwWith bLoop10 t.actAvPacked with
            | none => rw [hAv] at hOk; cases hOk
            | some activeAv =>
                rw [hAv] at hOk
                dsimp only at hOk
                set nCols := listLen activeAv 0
                have hnColsEq : nCols = activeAv.length := listLen_eq activeAv
                cases hAvBad : Bool.or (Nat.beq nCols 0)
                    (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0)))
                · rw [hAvBad] at hOk
                  dsimp only [bcond] at hOk
                  rw [seqList_eq] at hOk
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_false,
                    nat_ble_eq_true] at hAvBad
                  rcases hAvBad with ⟨_, hnCols8191, hAvStrict⟩
                  set avTree := PTree.ofList 13 activeAv
                  set vRowsTree := PTree.ofList 6 (mapSndRows vRowsPairs)
                  let vRowsFn (j : ℕ) : List (ℕ × ℕ) :=
                    unpackPairsFO (rowsPacked.getD 0 (t.vLo + j))
                  have hAvCap : activeAv.length ≤ 2 ^ 13 := by
                    have : (2 : ℕ) ^ 13 = 8192 := by norm_num
                    omega
                  have havTree : ∀ k < nCols,
                      ptreeLookupFast avTree k = some (activeAv.getD k 65537) := by
                    intro k hk
                    have hkL : k < activeAv.length := by omega
                    rw [ptreeLookupFast_eq,
                        PTree.lookup_ofList 13 activeAv k hAvCap hkL,
                        list_getD_eq_getElem activeAv 65537 hkL]
                    exact List.getElem?_eq_getElem hkL
                  have hvRowsTree : ∀ j < vCnt,
                      ptreeLookupFast vRowsTree j = some (vRowsFn j) := by
                    intro j hj
                    dsimp only [vRowsTree]
                    rw [mapSndRows_eq, hvRowsEq, List.map_map]
                    have hMapEq : (List.range vCnt).map
                        (Prod.snd ∘ fun j => (j, unpackPairsFO (rowsPacked.getD 0 (t.vLo + j)))) =
                        (List.range vCnt).map vRowsFn := rfl
                    have hVRCap : ((List.range vCnt).map vRowsFn).length ≤ 2 ^ 6 := by
                      rw [List.length_map, List.length_range]
                      have : (2 : ℕ) ^ 6 = 64 := by norm_num
                      omega
                    have hjLen : j < ((List.range vCnt).map vRowsFn).length := by
                      rw [List.length_map, List.length_range]; exact hj
                    rw [hMapEq, ptreeLookupFast_eq,
                        PTree.lookup_ofList 6 ((List.range vCnt).map vRowsFn) j hVRCap hjLen]
                    simp [hj]
                  cases hBvBad : Bool.not (Nat.ble (listLen t.bvGroups 0) 8191)
                  · rw [hBvBad] at hOk
                    dsimp only [bcond] at hOk
                    cases hWG : buildWOrGroups nCols vCnt avTree vRowsTree t.bvGroups 0 0 [] with
                    | none => rw [hWG] at hOk; cases hOk
                    | some wgPair =>
                        rcases wgPair with ⟨wGroups, verifiedVTerms⟩
                        rw [hWG] at hOk
                        dsimp only at hOk
                        rw [seqList_eq] at hOk
                        rcases buildWOrGroups_sound havTree hvRowsTree hWG with
                          ⟨allTriples, hTriplesPair, hTriplesMem, hVerEq, hWGOr⟩
                        cases hVerBad : Bool.not (Nat.beq verifiedVTerms expectedVTerms)
                        · rw [hVerBad] at hOk
                          dsimp only [bcond] at hOk
                          have hVerExpEq : verifiedVTerms = expectedVTerms := by
                            simpa using hVerBad
                          cases hAu : unpackU16BwWith bLoop13 t.auPacked with
                          | none => rw [hAu] at hOk; cases hOk
                          | some auList =>
                              rw [hAu] at hOk
                              dsimp only at hOk
                              cases hAuBad : Bool.or (Bool.not (isStrictAsc auList 0))
                                  (Bool.not (Nat.ble (listLen auList 0) 8191))
                              · rw [hAuBad] at hOk
                                dsimp only [bcond] at hOk
                                rw [seqBST_eq] at hOk
                                simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                                  nat_ble_eq_true, listLen_eq] at hAuBad
                                rcases hAuBad with ⟨hAuStrict, hAuLen⟩
                                set maskLBST := buildMaskLFromAuList (buildColOrBands activeAv)
                                  sepLByA auList 0 []
                                have hML : ∀ a', maskLBST.getD 0 a' ≠ 0 → ∀ k < nCols,
                                    sepBit sepLByA a' (activeAv.getD k 65537) = false →
                                    ((maskLBST.getD 0 a') >>> 1).testBit k = true := by
                                  intro a' haNe k hk hNoSep
                                  exact buildMaskLFromAuList_hit hAuStrict (by omega) haNe
                                    (by omega) hNoSep
                                cases hBuBad : Bool.not (Nat.ble (listLen t.buGroups 0) 8191)
                                · rw [hBuBad] at hOk
                                  dsimp only [bcond] at hOk
                                  simp only [Bool.not_eq_false', nat_ble_eq_true,
                                    listLen_eq] at hBuBad
                                  cases hEvalBu : evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4
                                      vMask4 wGroups sepRByA maskLBST t.buGroups 0 0 [] with
                                  | none => rw [hEvalBu] at hOk; cases hOk
                                  | some zByBBST =>
                                      rw [hEvalBu] at hOk
                                      dsimp only at hOk
                                      rw [seqBST_eq] at hOk
                                      have hZValid := evalAllBuOrBanded_aux hm1Def hc4Def hm4Def
                                        hML (hWGOr sepRByA) t.buGroups 0 0 [] zByBBST rfl
                                        (by simp; omega) List.Pairwise.nil
                                        (fun _ h => nomatch h) hEvalBu
                                      let avBST := BST.ofSorted (numberList activeAv 0 [])
                                      let vRowsBST := BST.ofSorted vRowsPairs
                                      have havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537 :=
                                        fun k => numberList_bst_getD (by omega) k
                                      have havInj : ∀ k1 < nCols, ∀ k2 < nCols,
                                          avBST.getD 65537 k1 = avBST.getD 65537 k2 → k1 = k2 := by
                                        intro k1 hk1 k2 hk2 hEqA
                                        have hk1L : k1 < activeAv.length := by omega
                                        have hk2L : k2 < activeAv.length := by omega
                                        rw [havGet k1, havGet k2,
                                            list_getD_eq_getElem activeAv 65537 hk1L,
                                            list_getD_eq_getElem activeAv 65537 hk2L] at hEqA
                                        have hAvNodup : activeAv.Nodup :=
                                          ((isStrictAsc_spec hAvStrict).2).imp (fun h => Nat.ne_of_lt h)
                                        exact (List.Nodup.getElem_inj_iff hAvNodup).mp hEqA
                                      have hvRowsGet : ∀ j < vCnt, vRowsBST.getD [] j = vRowsFn j := by
                                        intro j hj
                                        dsimp only [vRowsBST, vRowsFn]
                                        have hvPairSort : vRowsPairs.Pairwise (fun p q => p.1 < q.1) := by
                                          rw [hvRowsEq, List.pairwise_map]; exact List.pairwise_lt_range
                                        have hvPairLen : vRowsPairs.length ≤ 16383 := by omega
                                        rw [BST.getD_ofSorted vRowsPairs hvPairSort hvPairLen [] j]
                                        apply assocGetD_eq_of_mem hvPairSort []
                                        rw [hvRowsEq]
                                        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
                                      have hTriplesMemBST : ∀ tr ∈ allTriples,
                                          tr.2.1 < nCols ∧ tr.2.2 < vCnt ∧
                                          memPair (avBST.getD 65537 tr.2.1) tr.1
                                            (vRowsBST.getD [] tr.2.2) = true := by
                                        intro tr htr
                                        rcases hTriplesMem tr htr with ⟨hk, hj, hmp⟩
                                        rw [havGet tr.2.1, hvRowsGet tr.2.2 hj]
                                        exact ⟨hk, hj, hmp⟩
                                      have hSurjCard := allTriples_surj_and_card hTriplesPair
                                        hTriplesMemBST havInj hvRowsGet hvRowsStrict
                                        (by rw [← hVerEq, hVerExpEq, hExpEq])
                                      have hSurj : ∀ j < vCnt,
                                          ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 (t.vLo + j)),
                                          ∃ tr ∈ allTriples, tr.2.2 = j ∧
                                            activeAv.getD tr.2.1 65537 = q.1 ∧ tr.1 = q.2 := by
                                        intro j hj q hq
                                        rcases (hSurjCard j hj).2 q hq with ⟨tr, htr, hjEq, haEq, hbEq⟩
                                        rw [havGet] at haEq
                                        exact ⟨tr, htr, hjEq, haEq, hbEq⟩
                                      cases hUSpanBad : Bool.not (Nat.ble (Nat.sub uEnd t.uLo) 16384)
                                      · rw [hUSpanBad] at hOk
                                        set tULoop :=
                                          bcond (Nat.ble (Nat.sub uEnd t.uLo) 256) bLoop8
                                            (bcond (Nat.ble (Nat.sub uEnd t.uLo) 1024) bLoop10 bLoop14)
                                        change (match iterateBLoop
                                            (verifyUBwStep uEnd t.vLo vHi vBand vOff vMaskOnes
                                              sepLByA sepRByA rowsPacked sepGByA zByBBST)
                                            tULoop (.cont t.uLo) with
                                          | .ok => true | _ => false) = true at hOk
                                        have hURunOk : iterateBLoop
                                            (verifyUBwStep uEnd t.vLo vHi vBand vOff vMaskOnes
                                              sepLByA sepRByA rowsPacked sepGByA zByBBST)
                                            tULoop (.cont t.uLo) = .ok := by
                                          cases hIt : iterateBLoop
                                              (verifyUBwStep uEnd t.vLo vHi vBand vOff vMaskOnes
                                                sepLByA sepRByA rowsPacked sepGByA zByBBST)
                                              tULoop (.cont t.uLo) with
                                          | ok => rfl
                                          | fail => rw [hIt] at hOk; cases hOk
                                          | cont _ => rw [hIt] at hOk; cases hOk
                                        have hInitInv : VerifyUBwInv sepLByA sepRByA rowsPacked
                                            sepGByA t.uLo uEnd t.vLo vHi (.cont t.uLo) := by
                                          refine ⟨le_refl t.uLo, fun u hu1 hu2 => ?_⟩
                                          have : min uEnd t.uLo = t.uLo :=
                                            Nat.min_eq_right (Nat.le_of_lt huLoLt)
                                          omega
                                        have hFinalInv := iterateBLoop_invariant
                                          (VerifyUBwInv sepLByA sepRByA rowsPacked sepGByA
                                            t.uLo uEnd t.vLo vHi)
                                          (verifyUBwStep_inv hvCntDef hvBandDef hvOffDef hm1Def
                                            hSameBand hSurj (fun tr htr => (hTriplesMem tr htr).1)
                                            hZValid)
                                          tULoop (.cont t.uLo) hInitInv
                                        rwa [hURunOk] at hFinalInv
                                      · rw [hUSpanBad] at hOk; cases hOk
                                · rw [hBuBad] at hOk; cases hOk
                              · rw [hAuBad] at hOk; cases hOk
                        · rw [hVerBad] at hOk; cases hOk
                  · rw [hBvBad] at hOk; cases hOk
                · rw [hAvBad] at hOk; cases hOk
          · have hExpZero : expectedVTerms = 0 := (nat_beq_eq_true _ _).mp hExp0
            rw [hExpZero] at hExpEq
            have hRowVNil : ∀ v, t.vLo ≤ v → v < vHi →
                unpackPairsFO (rowsPacked.getD 0 v) = [] := by
              intro v hvLo hvHi
              have hj : v - t.vLo < vCnt := by omega
              have hvEq : t.vLo + (v - t.vLo) = v := by omega
              have hMem := List.mem_map_of_mem (List.mem_range.mpr hj)
                (f := fun j => (unpackPairsFO (rowsPacked.getD 0 (t.vLo + j))).length)
              have hLe := list_mem_le_sum hMem
              have hLen0 : (unpackPairsFO (rowsPacked.getD 0 (t.vLo + (v - t.vLo)))).length = 0 := by
                omega
              rw [hvEq] at hLen0
              exact List.length_eq_zero_iff.mp hLen0
            intro u _ _
            refine ⟨fun v hvLo hvHi _ _ _ _ q hq => ?_, fun huVLo huVHi p hp => ?_⟩
            · rw [hRowVNil v hvLo hvHi] at hq; nomatch hq
            · rw [hRowVNil u huVLo huVHi] at hp; nomatch hp
    · rw [hBadParam] at hOk; cases hOk
  · simp only [Bool.or_eq_true, nat_ble_eq_true] at hEmptyTile
    intro u huLo huEnd
    rcases hEmptyTile with hvEmpty | huEmpty
    · refine ⟨fun v hvLo hvHi => by omega, fun huVLo huVHi => by omega⟩
    · omega

private theorem compactTileSpecRects_nil : compactTileSpecRects [] = [] := rfl

private theorem compactTileSpecRects_cons (t : CompactTileSpec) (ts : List CompactTileSpec) :
    compactTileSpecRects (t :: ts) = (t.uLo, t.uCnt, t.vLo, t.V) :: compactTileSpecRects ts := rfl

private theorem checkCompactTileBatch_nil (sepLByA sepRByA : BST (BST ℕ))
    (rowsPacked : BST ℕ) (sepGByA : BST (BST ℕ)) (nG : ℕ) :
    checkCompactTileBatch sepLByA sepRByA rowsPacked sepGByA nG [] = true := rfl

private theorem checkCompactTileBatch_cons (sepLByA sepRByA : BST (BST ℕ))
    (rowsPacked : BST ℕ) (sepGByA : BST (BST ℕ)) (nG : ℕ)
    (t : CompactTileSpec) (ts : List CompactTileSpec) :
    checkCompactTileBatch sepLByA sepRByA rowsPacked sepGByA nG (t :: ts) =
      bcond (checkCompactTileAux sepLByA sepRByA rowsPacked sepGByA nG t)
        (checkCompactTileBatch sepLByA sepRByA rowsPacked sepGByA nG ts) false := rfl

theorem checkCompactTileBatch_sound
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {rowsPacked : BST ℕ}
    {nG : ℕ} {specs : List CompactTileSpec}
    (hBatch : checkCompactTileBatch sepLByA sepRByA rowsPacked sepGByA nG specs = true) :
    ∀ rect ∈ compactTileSpecRects specs,
      TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect := by
  induction specs with
  | nil =>
      rw [compactTileSpecRects_nil]
      intro _ hm; nomatch hm
  | cons hd tl ih =>
      rw [checkCompactTileBatch_cons] at hBatch
      cases hHd : checkCompactTileAux sepLByA sepRByA rowsPacked sepGByA nG hd
      · rw [hHd] at hBatch; cases hBatch
      · rw [hHd] at hBatch
        dsimp only [bcond] at hBatch
        rw [compactTileSpecRects_cons]
        intro rect hMem
        rcases List.mem_cons.mp hMem with rfl | htl
        · exact checkCompactTileAux_sound hHd
        · exact ih hBatch rect htl

theorem tileRectOK_of_compactBatch
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {rowsPacked : BST ℕ}
    {nG : ℕ} {specs : List CompactTileSpec} {rects : List (ℕ × ℕ × ℕ × ℕ)}
    (hEq : compactTileSpecRects specs = rects)
    (hBatch : checkCompactTileBatch sepLByA sepRByA rowsPacked sepGByA nG specs = true) :
    ∀ rect ∈ rects, TileRectOK sepLByA sepRByA rowsPacked sepGByA nG rect := by
  rw [← hEq]
  exact checkCompactTileBatch_sound hBatch

end

end TruthMines.ShannonCapacitySevenCycle
