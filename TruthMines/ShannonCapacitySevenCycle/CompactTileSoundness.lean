import TruthMines.ShannonCapacitySevenCycle.TileSoundness
import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.CompactTileEvaluator

/-!
# Soundness of `CompactTileEvaluator` for `C₇^{\boxtimes d}`

Proves pure-kernel soundness of `checkCompactTileAux` and `checkCompactTileBatch`
(`tileRectOK_of_compactBatch`), establishing `TileRectOK` without `locSepR` trees or per-row
`auHints` column-index certificates:

1. Adaptive-depth `bstOfSortedFast` and `pow256LitBST` lookup specifications.
2. Unified `256`-bit band grouping (`groupByBand`) and zero-band skipping (`evalBandGroups`)
   soundness for both left-column indicator polynomials and right-row weight polynomials.
3. Arbitrary-width single-`Nat` Kronecker inner-product extraction (`kroneckerN_dot_spec`) and
   `8`-row `Z`-batched evaluation (`mulEightStep`, `evalAllBuBanded`).
4. `4`-lane `B^4`-shifted slice-mask verification (`checkSliceMaskShift_sound`) and direct `u`-row
   range verification (`verifyURangeDirect_sound`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-! ## 1. `pow256LitBST`, `bstOfSortedFast`, and `buildPowBSTFast` Specifications -/

private def checkPow256Lit : Bool :=
  (List.range 256).all (fun i => Nat.beq (pow256LitBST.getD 1 i) (2 ^ i))

private theorem checkPow256Lit_ok : checkPow256Lit = true := by
  decide +kernel

theorem pow256LitBST_spec (off : ℕ) (hlt : off < 256) :
    pow256LitBST.getD 1 off = 2 ^ off := by
  have hAll := List.all_eq_true.mp checkPow256Lit_ok off (List.mem_range.mpr hlt)
  exact (nat_beq_eq_true _ _).mp hAll

private theorem depthFour_cap : depthFour.cap = 31 := rfl
private theorem depthEight_cap : depthEight.cap = 511 := rfl
private theorem depth13_cap : depth13.cap = 16383 := rfl

theorem bstOfSortedFast_getD {α : Type} (xs : List (ℕ × α))
    (hPair : xs.Pairwise (fun p q => p.1 < q.1))
    (hLen : xs.length ≤ 16383) (d : α) (idx : ℕ) :
    (bstOfSortedFast xs).getD d idx = assocGetD d xs idx := by
  rcases xs with _ | ⟨⟨k0, v0⟩, _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨p3, tl⟩⟩⟩⟩
  · rfl
  · unfold bstOfSortedFast
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> rfl
  · have hk01 : k0 < k1 := (List.pairwise_cons.mp hPair).1 (k1, v1) List.mem_cons_self
    unfold bstOfSortedFast
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> first | rfl | omega
  · rcases List.pairwise_cons.mp hPair with ⟨h0All, h1Rest⟩
    have hk01 : k0 < k1 := h0All (k1, v1) List.mem_cons_self
    have hk12 : k1 < k2 := (List.pairwise_cons.mp h1Rest).1 (k2, v2) List.mem_cons_self
    unfold bstOfSortedFast
    simp only [assocGetD, BST.getD_node, BST.getD_empty, bcond_eq_ite, nat_beq_eq_true, nat_ble_eq_true]
    split_ifs <;> first | rfl | omega
  · set xsF := (k0, v0) :: (k1, v1) :: (k2, v2) :: p3 :: tl
    change (forceNat (lenList xsF 0) fun n =>
      let dep := bcond (Nat.ble n 15) depthFour (bcond (Nat.ble n 255) depthEight depth13)
      (BST.ofSortedAux dep n xsF).1).getD d idx = assocGetD d xsF idx
    simp only [forceNat_eq, lenList_eq, Nat.add_zero, bcond_eq_ite, nat_ble_eq_true]
    set dep := if xsF.length ≤ 15 then depthFour else if xsF.length ≤ 255 then depthEight else depth13
    have hCap : xsF.length ≤ dep.cap := by
      dsimp only [dep]
      split_ifs with h15 h255
      · rw [depthFour_cap]; omega
      · rw [depthEight_cap]; omega
      · rw [depth13_cap]; exact hLen
    have hSpec := (BST.ofSortedAux_spec dep xsF.length xsF (le_refl _) hCap hPair).2 d idx
    rwa [List.take_length] at hSpec

private theorem buildPowListRec_spec :
    ∀ (n Base i cur : ℕ) (acc : List (ℕ × ℕ)),
      cur = Base ^ i →
      buildPowListRec n Base i cur acc =
        acc.reverse ++ (List.range n).map (fun t => (i + t, Base ^ (i + t)))
  | 0, _, _, _, acc, _ => by
      change revList acc [] = _
      simp [revList_eq]
  | n + 1, Base, i, cur, acc, hcur => by
      change forceNat (Nat.mul cur Base) (fun nxt =>
        forceNat (Nat.add i 1) (fun i' => buildPowListRec n Base i' nxt ((i, cur) :: acc))) = _
      simp only [forceNat_eq, nat_mul_eq, nat_add_eq]
      have hnxt : cur * Base = Base ^ (i + 1) := by rw [hcur, pow_succ]
      rw [buildPowListRec_spec n Base (i + 1) (cur * Base) ((i, cur) :: acc) hnxt]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, hcur,
        List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      congr 2
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_def]
      have hEq : i + 1 + t = i + (t + 1) := by omega
      rw [hEq]

theorem buildPowBSTFast_getD (N Base : ℕ) (hN : N ≤ 16383) (d idx : ℕ) :
    (buildPowBSTFast N Base).getD d idx = if idx < N then Base ^ idx else d := by
  unfold buildPowBSTFast
  have hList : buildPowListRec N Base 0 1 [] = (List.range N).map (fun t => (t, Base ^ t)) := by
    simpa using buildPowListRec_spec N Base 0 1 [] (by simp)
  rw [hList]
  have hSort : ((List.range N).map (fun t => (t, Base ^ t))).Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]; exact List.pairwise_lt_range
  have hLen : ((List.range N).map (fun t => (t, Base ^ t))).length ≤ 16383 := by simpa using hN
  rw [bstOfSortedFast_getD _ hSort hLen]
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

theorem numberList_bstFast_getD {xs : List ℕ} (hLen : xs.length ≤ 16383) (k : ℕ) :
    (bstOfSortedFast (numberList xs 0 [])).getD 65537 k = xs.getD k 65537 := by
  have hNum : numberList xs 0 [] = (List.range xs.length).map (fun j => (j, xs.getD j 65537)) := by
    simpa using numberList_spec xs 0 []
  rw [hNum]
  have hSort : ((List.range xs.length).map (fun j => (j, xs.getD j 65537))).Pairwise
      (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]; exact List.pairwise_lt_range
  have hLen' : ((List.range xs.length).map (fun j => (j, xs.getD j 65537))).length ≤ 16383 := by
    simpa using hLen
  rw [bstOfSortedFast_getD _ hSort hLen', ← BST.getD_ofSorted _ hSort hLen',
      ← hNum, numberList_bst_getD hLen k]

/-! ## 2. Unified `256`-Bit Band Grouping and Zero-Band Skipping Soundness -/

def BandItemValid (it : BandItem) : Prop :=
  it.pTwo = 2 ^ (it.idx % 256)

def BandGroupValid (g : BandGroup) : Prop :=
  g.bandSum = (g.items.map BandItem.weight).sum ∧
  ∀ it ∈ g.items, it.idx / 256 = g.band ∧ BandItemValid it

def nonSepWeight (sepByA : BST (BST ℕ)) (selfIdx : ℕ) (it : BandItem) : ℕ :=
  if sepBit sepByA selfIdx it.idx then 0 else it.weight

private theorem groupByBand_nil (curBand curSum : ℕ) (curItems : List BandItem)
    (acc : List BandGroup) :
    groupByBand [] curBand curSum curItems acc =
      bcond curItems.isEmpty (revList acc [])
        (revList ({ band := curBand, bandSum := curSum, items := revList curItems [] } :: acc) []) := rfl

private theorem groupByBand_cons (bc : ℕ × BandItem) (cs : List (ℕ × BandItem))
    (curBand curSum : ℕ) (curItems : List BandItem) (acc : List BandGroup) :
    groupByBand (bc :: cs) curBand curSum curItems acc =
      (let b := bc.1; let item := bc.2
       bcond curItems.isEmpty
         (groupByBand cs b item.weight [item] acc)
         (bcond (Nat.beq b curBand)
           (forceNat (Nat.add curSum item.weight) fun s' =>
            groupByBand cs curBand s' (item :: curItems) acc)
           (groupByBand cs b item.weight [item]
             ({ band := curBand, bandSum := curSum, items := revList curItems [] } :: acc)))) := rfl

private theorem groupByBand_aux :
    ∀ (cs : List (ℕ × BandItem)) (curBand curSum : ℕ)
      (curItems : List BandItem) (acc : List BandGroup),
      (∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ BandItemValid p.2) →
      (curItems = [] ∨
        (curSum = (curItems.map BandItem.weight).sum ∧
         ∀ it ∈ curItems, it.idx / 256 = curBand ∧ BandItemValid it)) →
      (∀ g ∈ acc, BandGroupValid g) →
      (∀ g ∈ groupByBand cs curBand curSum curItems acc, BandGroupValid g) ∧
      (groupByBand cs curBand curSum curItems acc).flatMap BandGroup.items =
        acc.reverse.flatMap BandGroup.items ++ curItems.reverse ++ cs.map Prod.snd
  | [], curBand, curSum, curItems, acc, _, hCur, hAcc => by
      rw [groupByBand_nil]
      cases hEmp : curItems.isEmpty
      · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, revList_eq, List.append_nil,
          List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.map_nil]
        rcases hCur with rfl | ⟨hSum, hItValid⟩
        · simp at hEmp
        · refine ⟨?_, by simp⟩
          intro g hg
          rcases List.mem_append.mp hg with hgAcc | hgNew
          · exact hAcc g (List.mem_reverse.mp hgAcc)
          · simp only [List.mem_singleton] at hgNew
            subst hgNew
            refine ⟨?_, ?_⟩
            · dsimp only
              rw [List.map_reverse, List.sum_reverse]
              exact hSum
            · intro it hit
              exact hItValid it (List.mem_reverse.mp hit)
      · have hNil : curItems = [] := List.isEmpty_iff.mp hEmp
        subst hNil
        refine ⟨?_, ?_⟩
        · simp only [bcond_eq_ite, ↓reduceIte, revList_eq, List.append_nil]
          exact fun g hg => hAcc g (List.mem_reverse.mp hg)
        · simp [bcond_eq_ite, revList_eq]
  | (b, item) :: cs, curBand, curSum, curItems, acc, hCs, hCur, hAcc => by
      rw [groupByBand_cons]
      dsimp only
      rcases hCs (b, item) List.mem_cons_self with ⟨hbEq, hItemV⟩
      have hCsTl : ∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ BandItemValid p.2 :=
        fun p hp => hCs p (List.mem_cons_of_mem _ hp)
      cases hEmp : curItems.isEmpty
      · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, forceNat_eq, nat_add_eq]
        rcases hCur with rfl | ⟨hSum, hItValid⟩
        · simp at hEmp
        · cases hSame : Nat.beq b curBand
          · simp only [Bool.false_eq_true, ↓reduceIte, revList_eq, List.append_nil]
            have hNewG : BandGroupValid { band := curBand, bandSum := curSum, items := curItems.reverse } := by
              refine ⟨?_, fun it hit => hItValid it (List.mem_reverse.mp hit)⟩
              dsimp only
              rw [List.map_reverse, List.sum_reverse]
              exact hSum
            have hAcc' : ∀ g ∈ ({ band := curBand, bandSum := curSum, items := curItems.reverse } : BandGroup) :: acc,
                BandGroupValid g := by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | htl
              · exact hNewG
              · exact hAcc g htl
            have hCur' : [item] = [] ∨
                (item.weight = ([item].map BandItem.weight).sum ∧
                 ∀ it ∈ [item], it.idx / 256 = b ∧ BandItemValid it) := by
              refine Or.inr ⟨by simp, fun it hit => ?_⟩
              simp only [List.mem_singleton] at hit
              subst hit
              exact ⟨hbEq.symm, hItemV⟩
            rcases groupByBand_aux cs b item.weight [item]
              ({ band := curBand, bandSum := curSum, items := curItems.reverse } :: acc)
              hCsTl hCur' hAcc' with ⟨hG1, hG2⟩
            refine ⟨hG1, ?_⟩
            rw [hG2]
            simp [List.flatMap_append, List.append_assoc]
          · simp only [↓reduceIte]
            have hbCur : b = curBand := (nat_beq_eq_true _ _).mp hSame
            subst hbCur
            have hCur' : item :: curItems = [] ∨
                (curSum + item.weight = ((item :: curItems).map BandItem.weight).sum ∧
                 ∀ it ∈ item :: curItems, it.idx / 256 = b ∧ BandItemValid it) := by
              refine Or.inr ⟨by simp [hSum, Nat.add_comm], fun it hit => ?_⟩
              rcases List.mem_cons.mp hit with rfl | htl
              · exact ⟨hbEq.symm, hItemV⟩
              · exact hItValid it htl
            rcases groupByBand_aux cs b (curSum + item.weight) (item :: curItems) acc
              hCsTl hCur' hAcc with ⟨hG1, hG2⟩
            refine ⟨hG1, ?_⟩
            rw [hG2]
            simp [List.append_assoc]
      · have hNil : curItems = [] := List.isEmpty_iff.mp hEmp
        subst hNil
        simp only [bcond_eq_ite, ↓reduceIte]
        have hCur' : [item] = [] ∨
            (item.weight = ([item].map BandItem.weight).sum ∧
             ∀ it ∈ [item], it.idx / 256 = b ∧ BandItemValid it) := by
          refine Or.inr ⟨by simp, fun it hit => ?_⟩
          simp only [List.mem_singleton] at hit
          subst hit
          exact ⟨hbEq.symm, hItemV⟩
        rcases groupByBand_aux cs b item.weight [item] acc hCsTl hCur' hAcc with ⟨hG1, hG2⟩
        refine ⟨hG1, ?_⟩
        rw [hG2]
        simp [List.append_assoc]

theorem groupByBand_spec (cs : List (ℕ × BandItem))
    (hCs : ∀ p ∈ cs, p.1 = p.2.idx / 256 ∧ BandItemValid p.2) :
    (∀ g ∈ groupByBand cs 0 0 [] [], BandGroupValid g) ∧
    (groupByBand cs 0 0 [] []).flatMap BandGroup.items = cs.map Prod.snd := by
  rcases groupByBand_aux cs 0 0 [] [] hCs (Or.inl rfl) (fun _ h => nomatch h) with ⟨h1, h2⟩
  exact ⟨h1, by simpa using h2⟩

private theorem sumBandNonSep_nil (selfIdx bMask acc : ℕ) :
    sumBandNonSep selfIdx bMask [] acc = acc := rfl

private theorem sumBandNonSep_cons (selfIdx bMask : ℕ) (it : BandItem) (items : List BandItem) (acc : ℕ) :
    sumBandNonSep selfIdx bMask (it :: items) acc =
      (let isSep :=
         bcond (Nat.beq selfIdx it.idx) false
           (Nat.beq (Nat.mod (Nat.div bMask it.pTwo) 2) 1)
       bcond isSep (sumBandNonSep selfIdx bMask items acc)
         (forceNat (Nat.add acc it.weight) fun acc' => sumBandNonSep selfIdx bMask items acc')) := rfl

private theorem sumBandNonSep_spec (sepByA : BST (BST ℕ)) (selfIdx band bMask : ℕ)
    (hbMask : bMask = (sepByA.getD .empty selfIdx).getD 0 band) :
    ∀ (items : List BandItem) (acc : ℕ),
      (∀ it ∈ items, it.idx / 256 = band ∧ BandItemValid it) →
      sumBandNonSep selfIdx bMask items acc =
        acc + (items.map (nonSepWeight sepByA selfIdx)).sum
  | [], acc, _ => by simp [sumBandNonSep_nil]
  | it :: items, acc, hValid => by
      rw [sumBandNonSep_cons]
      rcases hValid it List.mem_cons_self with ⟨hBandEq, hP2Eq⟩
      have hRest : ∀ x ∈ items, x.idx / 256 = band ∧ BandItemValid x :=
        fun x hx => hValid x (List.mem_cons_of_mem _ hx)
      have hIsSepEq :
          bcond (Nat.beq selfIdx it.idx) false
            (Nat.beq (Nat.mod (Nat.div bMask it.pTwo) 2) 1) =
            sepBit sepByA selfIdx it.idx := by
        unfold sepBit
        unfold BandItemValid at hP2Eq
        simp only [bcond_eq_ite, nat_div_eq, nat_mod_eq, hP2Eq, hbMask, ← hBandEq]
        rw [← testBit_eq_div_pow_mod]
        cases Nat.beq selfIdx it.idx <;> simp
      rw [hIsSepEq]
      simp only [bcond_eq_ite, forceNat_eq, nat_add_eq, List.map_cons, List.sum_cons, nonSepWeight]
      cases hSep : sepBit sepByA selfIdx it.idx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumBandNonSep_spec sepByA selfIdx band bMask hbMask items (acc + it.weight) hRest]
        omega
      · simp only [↓reduceIte, Nat.zero_add]
        exact sumBandNonSep_spec sepByA selfIdx band bMask hbMask items acc hRest

private theorem evalBandGroups_nil (selfIdx : ℕ) (rowBands : BST ℕ) (acc : ℕ) :
    evalBandGroups selfIdx rowBands [] acc = acc := rfl

private theorem evalBandGroups_cons (selfIdx : ℕ) (rowBands : BST ℕ)
    (g : BandGroup) (gs : List BandGroup) (acc : ℕ) :
    evalBandGroups selfIdx rowBands (g :: gs) acc =
      (forceNat (rowBands.getD 0 g.band) fun bMask =>
       bcond (Nat.beq bMask 0)
         (forceNat (Nat.add acc g.bandSum) fun acc' => evalBandGroups selfIdx rowBands gs acc')
         (forceNat (sumBandNonSep selfIdx bMask g.items acc) fun acc' =>
           evalBandGroups selfIdx rowBands gs acc')) := rfl

theorem evalBandGroups_spec (sepByA : BST (BST ℕ)) (selfIdx : ℕ) :
    ∀ (gs : List BandGroup) (acc : ℕ),
      (∀ g ∈ gs, BandGroupValid g) →
      evalBandGroups selfIdx (sepByA.getD .empty selfIdx) gs acc =
        acc + ((gs.flatMap BandGroup.items).map (nonSepWeight sepByA selfIdx)).sum
  | [], acc, _ => by simp [evalBandGroups_nil]
  | g :: gs, acc, hGs => by
      rw [evalBandGroups_cons]
      simp only [forceNat_eq, bcond_eq_ite, nat_add_eq, List.flatMap_cons, List.map_append,
        List.sum_append]
      rcases hGs g List.mem_cons_self with ⟨hBandSum, hItemsV⟩
      have hRest : ∀ x ∈ gs, BandGroupValid x :=
        fun x hx => hGs x (List.mem_cons_of_mem _ hx)
      cases hMask0 : Nat.beq ((sepByA.getD .empty selfIdx).getD 0 g.band) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumBandNonSep_spec sepByA selfIdx g.band _ rfl g.items acc hItemsV,
            evalBandGroups_spec sepByA selfIdx gs _ hRest]
        omega
      · simp only [↓reduceIte]
        have hm0 : (sepByA.getD .empty selfIdx).getD 0 g.band = 0 :=
          (nat_beq_eq_true _ _).mp hMask0
        have hNoSep : g.items.map (nonSepWeight sepByA selfIdx) = g.items.map BandItem.weight := by
          apply List.map_congr_left
          intro it hit
          rcases hItemsV it hit with ⟨hB, _⟩
          unfold nonSepWeight sepBit
          simp [nat_div_eq, hB, hm0]
        rw [hNoSep, ← hBandSum, evalBandGroups_spec sepByA selfIdx gs (acc + g.bandSum) hRest]
        omega

/-! ## 3. General `nCols` Single-`Nat` Kronecker Inner-Product Theorem -/

theorem kroneckerN_dot_spec {X nCols : ℕ} (hX : 2 ≤ X) (hnCols : 0 < nCols)
    {cs ys : List ℕ}
    (hcsLen : cs.length = nCols) (hysLen : ys.length = nCols)
    (hcs01 : ∀ x ∈ cs, x ≤ 1) (hysSum : ys.sum < X) :
    let P := evalBase X cs
    let W := evalBase X ys
    P * W < X ^ nCols * X ^ nCols ∧
    ((P * W) / X ^ (nCols - 1)) % X =
      ((List.range nCols).map (fun k => cs.getD (nCols - 1 - k) 0 * ys.getD k 0)).sum := by
  have hXpos : 0 < X := by omega
  have hPLT : evalBase X cs < X ^ nCols := by
    rw [← hcsLen]
    exact evalBase_lt_pow hXpos (fun x hx => lt_of_le_of_lt (hcs01 x hx) hX)
  have hWLT : evalBase X ys < X ^ nCols := by
    rw [← hysLen]
    exact evalBase_lt_pow hXpos (fun y hy => lt_of_le_of_lt (list_mem_le_sum hy) hysSum)
  refine ⟨Nat.mul_lt_mul_of_lt_of_lt hPLT hWLT, ?_⟩
  rw [← evalBase_polyMul X cs ys,
      evalBase_div_pow_mod hXpos (polyMul cs ys) (nCols - 1) (polyMul_mem_lt hcs01 hysSum)]
  have hne : cs ≠ [] := by intro h; rw [h, List.length_nil] at hcsLen; omega
  have hPred : (polyMul cs ys).getD (nCols - 1) 0 = revConvDot cs ys := by
    have hIdx : nCols - 1 = cs.length - 1 := by rw [hcsLen]
    rw [hIdx]
    exact polyMul_getD_pred_len cs ys hne
  rw [hPred, revConvDot_eq_sum_range cs ys nCols hcsLen, evalBase_one_eq_sum]

/-! ## 4. `buildColBandsAndPowX` and `buildPreLFromAuList` Soundness -/

private def mkColPair (p256 : BST ℕ) (X a1 r : ℕ) : ℕ × BandItem :=
  (a1 / 256, { idx := a1, pTwo := p256.getD 1 (a1 % 256), weight := X ^ r })

private def colPairsOf (X : ℕ) (p256 : BST ℕ) : List ℕ → ℕ → List (ℕ × BandItem)
  | [], _ => []
  | a1 :: rxs, r => colPairsOf X p256 rxs (r + 1) ++ [mkColPair p256 X a1 r]

private theorem colPairsOf_valid {X : ℕ} {p256 : BST ℕ}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off) :
    ∀ (xs : List ℕ) (r : ℕ) (p : ℕ × BandItem),
      p ∈ colPairsOf X p256 xs r → p.1 = p.2.idx / 256 ∧ BandItemValid p.2
  | [], _, _, hp => nomatch hp
  | a1 :: rxs, r, p, hp => by
      simp only [colPairsOf, List.mem_append, List.mem_singleton] at hp
      rcases hp with hpTl | rfl
      · exact colPairsOf_valid hp256 rxs (r + 1) p hpTl
      · exact ⟨rfl, hp256 (a1 % 256) (Nat.mod_lt a1 (by decide))⟩

private theorem colPairsOf_nonSep_sum (sepLByA : BST (BST ℕ)) (selfA X : ℕ) (p256 : BST ℕ) :
    ∀ (xs : List ℕ) (r : ℕ),
      ((colPairsOf X p256 xs r).map (fun p => nonSepWeight sepLByA selfA p.2)).sum =
        X ^ r * evalBase X (xs.map (fun a1 => if sepBit sepLByA selfA a1 then 0 else 1))
  | [], _ => by simp [colPairsOf]
  | a1 :: rxs, r => by
      rw [colPairsOf, List.map_append, List.sum_append,
          colPairsOf_nonSep_sum sepLByA selfA X p256 rxs (r + 1),
          List.map_singleton, List.sum_singleton, List.map_cons, evalBase_cons, pow_succ]
      unfold mkColPair nonSepWeight
      dsimp only
      cases sepBit sepLByA selfA a1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem buildColBandsRec_nil (X : ℕ) (p256 : BST ℕ) (idxRev curX prevX : ℕ)
    (accC : List (ℕ × BandItem)) (accP : List (ℕ × ℕ)) :
    buildColBandsRec X p256 [] idxRev curX prevX accC accP =
      (groupByBand accC 0 0 [] [], bstOfSortedFast (revList accP []), curX, prevX) := rfl

private theorem buildColBandsRec_cons (X : ℕ) (p256 : BST ℕ) (a1 : ℕ) (rxs : List ℕ)
    (idxRev curX prevX : ℕ) (accC : List (ℕ × BandItem)) (accP : List (ℕ × ℕ)) :
    buildColBandsRec X p256 (a1 :: rxs) idxRev curX prevX accC accP =
      (forceNat (Nat.div a1 256) fun band =>
       forceNat (p256.getD 1 (Nat.mod a1 256)) fun p2 =>
       forceNat (Nat.mul curX X) fun nxtX =>
       forceNat (Nat.add idxRev 1) fun idxRev' =>
       buildColBandsRec X p256 rxs idxRev' nxtX curX
         ((band, { idx := a1, pTwo := p2, weight := curX }) :: accC)
         ((idxRev, curX) :: accP)) := rfl

private theorem buildColBandsRec_spec (X : ℕ) (p256 : BST ℕ) :
    ∀ (xs : List ℕ) (idxRev curX prevX : ℕ)
      (accC : List (ℕ × BandItem)) (accP : List (ℕ × ℕ)),
      curX = X ^ idxRev →
      buildColBandsRec X p256 xs idxRev curX prevX accC accP =
        (groupByBand (colPairsOf X p256 xs idxRev ++ accC) 0 0 [] [],
         bstOfSortedFast (accP.reverse ++
           (List.range xs.length).map (fun i => (idxRev + i, X ^ (idxRev + i)))),
         X ^ (idxRev + xs.length),
         if xs.length = 0 then prevX else X ^ (idxRev + xs.length - 1))
  | [], idxRev, curX, prevX, accC, accP, hcur => by
      rw [buildColBandsRec_nil, hcur]
      simp [colPairsOf, revList_eq]
  | a1 :: rxs, idxRev, curX, prevX, accC, accP, hcur => by
      rw [buildColBandsRec_cons]
      simp only [forceNat_eq, nat_div_eq, nat_mod_eq, nat_mul_eq, nat_add_eq]
      have hnxt : curX * X = X ^ (idxRev + 1) := by rw [hcur, pow_succ]
      have hPairEq : (a1 / 256, ({ idx := a1, pTwo := p256.getD 1 (a1 % 256), weight := curX } : BandItem)) =
          mkColPair p256 X a1 idxRev := by rw [hcur]; rfl
      rw [hPairEq,
          buildColBandsRec_spec X p256 rxs (idxRev + 1) (curX * X) curX
            (mkColPair p256 X a1 idxRev :: accC) ((idxRev, curX) :: accP) hnxt]
      have hC : groupByBand (colPairsOf X p256 rxs (idxRev + 1) ++ mkColPair p256 X a1 idxRev :: accC) 0 0 [] [] =
          groupByBand (colPairsOf X p256 (a1 :: rxs) idxRev ++ accC) 0 0 [] [] := by
        simp [colPairsOf, List.append_assoc]
      have hP : ((idxRev, curX) :: accP).reverse ++
          (List.range rxs.length).map (fun i => (idxRev + 1 + i, X ^ (idxRev + 1 + i))) =
          accP.reverse ++
          (List.range (a1 :: rxs).length).map (fun i => (idxRev + i, X ^ (idxRev + i))) := by
        rw [List.reverse_cons, hcur, List.length_cons, List.range_succ_eq_map]
        simp only [List.append_assoc, List.singleton_append, List.map_cons, Nat.add_zero, List.map_map]
        apply congrArg (fun m => accP.reverse ++ (idxRev, X ^ idxRev) :: m)
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_def]
        have hEq : idxRev + 1 + i = idxRev + (i + 1) := by omega
        rw [hEq]
      have hXN : X ^ (idxRev + 1 + rxs.length) = X ^ (idxRev + (a1 :: rxs).length) := by
        simp only [List.length_cons]
        have hEq : idxRev + 1 + rxs.length = idxRev + (rxs.length + 1) := by omega
        rw [hEq]
      have hXP : (if rxs.length = 0 then curX else X ^ (idxRev + 1 + rxs.length - 1)) =
          (if (a1 :: rxs).length = 0 then prevX else X ^ (idxRev + (a1 :: rxs).length - 1)) := by
        simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
        by_cases h0 : rxs.length = 0
        · simp [h0, hcur]
        · simp only [h0, ↓reduceIte]
          have hEq : idxRev + 1 + rxs.length - 1 = idxRev + (rxs.length + 1) - 1 := by omega
          rw [hEq]
      rw [hC, hP, hXN, hXP]

theorem buildColBandsAndPowX_sound {X : ℕ} {p256 : BST ℕ} {activeAv : List ℕ}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off)
    (hn0 : 0 < activeAv.length)
    (hLen : activeAv.length ≤ 16383) :
    let (colGroups, powXBST, xN, Xprev) := buildColBandsAndPowX X p256 activeAv
    (∀ (sepLByA : BST (BST ℕ)) (a : ℕ),
      evalBandGroups a (sepLByA.getD .empty a) colGroups 0 =
        evalBase X ((activeAv.reverse).map (fun a1 => if sepBit sepLByA a a1 then 0 else 1))) ∧
    (∀ k < activeAv.length, powXBST.getD 0 k = X ^ k) ∧
    xN = X ^ activeAv.length ∧
    Xprev = X ^ (activeAv.length - 1) := by
  unfold buildColBandsAndPowX
  rw [revList_eq, List.append_nil,
      buildColBandsRec_spec X p256 activeAv.reverse 0 1 1 [] [] (by simp)]
  dsimp only
  have hRevLen : activeAv.reverse.length = activeAv.length := List.length_reverse
  have hNe0 : activeAv.length ≠ 0 := by omega
  rcases groupByBand_spec (colPairsOf X p256 activeAv.reverse 0)
    (colPairsOf_valid hp256 activeAv.reverse 0) with ⟨hGsValid, hGsItems⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sepLByA a
    rw [List.append_nil, evalBandGroups_spec sepLByA a _ 0 hGsValid, Nat.zero_add, hGsItems, List.map_map]
    have hSum := colPairsOf_nonSep_sum sepLByA a X p256 activeAv.reverse 0
    simpa [Function.comp_def] using hSum
  · intro k hk
    simp only [List.reverse_nil, List.nil_append, Nat.zero_add, hRevLen]
    have hSort : ((List.range activeAv.length).map (fun i => (i, X ^ i))).Pairwise
        (fun p q => p.1 < q.1) := by
      rw [List.pairwise_map]; exact List.pairwise_lt_range
    have hPLen : ((List.range activeAv.length).map (fun i => (i, X ^ i))).length ≤ 16383 := by
      simpa using hLen
    rw [bstOfSortedFast_getD _ hSort hPLen]
    apply assocGetD_eq_of_mem hSort
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  · simp [hRevLen]
  · simp [hRevLen, hNe0]

private theorem buildPreLFromAuList_nil (groups : List BandGroup) (sepLByA : BST (BST ℕ))
    (acc : List (ℕ × ℕ)) :
    buildPreLFromAuList groups sepLByA [] acc = bstOfSortedFast (revList acc []) := rfl

private theorem buildPreLFromAuList_cons (groups : List BandGroup) (sepLByA : BST (BST ℕ))
    (a : ℕ) (aus : List ℕ) (acc : List (ℕ × ℕ)) :
    buildPreLFromAuList groups sepLByA (a :: aus) acc =
      (seqBST (sepLByA.getD .empty a) fun aBands =>
       forceNat (Nat.add (evalBandGroups a aBands groups 0) 1) fun poly1 =>
       buildPreLFromAuList groups sepLByA aus ((a, poly1) :: acc)) := rfl

private theorem buildPreLFromAuList_aux (groups : List BandGroup) (sepLByA : BST (BST ℕ)) :
    ∀ (aus : List ℕ) (acc : List (ℕ × ℕ)),
      buildPreLFromAuList groups sepLByA aus acc =
        bstOfSortedFast (acc.reverse ++
          aus.map (fun a => (a, evalBandGroups a (sepLByA.getD .empty a) groups 0 + 1)))
  | [], acc => by simp [buildPreLFromAuList_nil, revList_eq]
  | a :: aus, acc => by
      rw [buildPreLFromAuList_cons]
      simp only [seqBST_eq, forceNat_eq, nat_add_eq]
      rw [buildPreLFromAuList_aux groups sepLByA aus ((a, evalBandGroups a (sepLByA.getD .empty a) groups 0 + 1) :: acc)]
      simp [List.append_assoc]

theorem buildPreLFromAuList_sound {groups : List BandGroup} {sepLByA : BST (BST ℕ)}
    {auList : List ℕ}
    (hStrict : isStrictAsc auList 0 = true)
    (hLen : auList.length ≤ 16383) (a : ℕ)
    (hNe0 : (buildPreLFromAuList groups sepLByA auList []).getD 0 a ≠ 0) :
    (buildPreLFromAuList groups sepLByA auList []).getD 0 a - 1 =
      evalBandGroups a (sepLByA.getD .empty a) groups 0 := by
  rw [buildPreLFromAuList_aux groups sepLByA auList []] at hNe0 ⊢
  simp only [List.reverse_nil, List.nil_append] at hNe0 ⊢
  have hPair : (auList.map (fun x => (x, evalBandGroups x (sepLByA.getD .empty x) groups 0 + 1))).Pairwise
      (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    exact (isStrictAsc_spec hStrict).2
  have hMapLen : (auList.map (fun x => (x, evalBandGroups x (sepLByA.getD .empty x) groups 0 + 1))).length ≤ 16383 := by
    simpa using hLen
  rw [bstOfSortedFast_getD _ hPair hMapLen] at hNe0 ⊢
  have hMem := mem_of_assocGetD_ne 0 hNe0
  rcases List.mem_map.mp hMem with ⟨a', _, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, hVal⟩
  omega

/-! ## 5. `evalKJSingleStep`, `buildWGroups`, and Single-`Nat` Triple Weight Polynomials -/

instance : LawfulLoopState KJSingleState where
  branchLoop_preserves s k hs hk := by
    cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;>
      first | exact hs | exact hk _ hs

instance : LawfulLoopState MulEightState where
  branchLoop_preserves s k hs hk := by
    cases s <;> simp only [LoopState.branchLoop, seqList_eq] <;>
      first | exact hs | exact hk _ hs

private def KJSingleInv (b1 nCols vCnt X cnt0 : ℕ)
    (avBST powBBST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ))) : KJSingleState → Prop
  | .fail => True
  | .done w cnt =>
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
          memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
        w = (kjList.map (fun p => powBBST.getD 0 p.2 * X ^ p.1)).sum ∧
        cnt = cnt0 + kjList.length
  | .cont _ minCode curW cntAcc =>
      ∃ kjList : List (ℕ × ℕ),
        kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
        (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧ 256 * p.1 + p.2 < minCode ∧
          memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
        curW = (kjList.map (fun p => powBBST.getD 0 p.2 * X ^ p.1)).sum ∧
        cntAcc = cnt0 + kjList.length

private theorem evalKJSingleStep_inv {b1 nCols vCnt X cnt0 : ℕ}
    {avBST powBBST powXBST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    (hPowX : ∀ k < nCols, powXBST.getD 0 k = X ^ k)
    (st : KJSingleState)
    (h : KJSingleInv b1 nCols vCnt X cnt0 avBST powBBST vRowsBST st) :
    KJSingleInv b1 nCols vCnt X cnt0 avBST powBBST vRowsBST
      (evalKJSingleStep b1 nCols vCnt avBST powBBST powXBST vRowsBST st) := by
  cases st with
  | fail => exact trivial
  | done _ _ => exact h
  | cont n minCode curW cntAcc =>
      rcases h with ⟨kjList, hPair, hMem, hCurW, hCnt⟩
      unfold evalKJSingleStep
      simp only [bcond_eq_ite, forceNat_eq, nat_mod_eq, nat_div_eq, nat_sub_eq,
        nat_add_eq, nat_mul_eq]
      have finish_done :
          KJSingleInv b1 nCols vCnt X cnt0 avBST powBBST vRowsBST (.done curW cntAcc) :=
        ⟨kjList, hPair, (fun p hp => ⟨(hMem p hp).1, (hMem p hp).2.1, (hMem p hp).2.2.2⟩),
          hCurW, hCnt⟩
      cases hn0 : Nat.beq n 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hr0 : Nat.beq (n % 16777216) 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set code := n % 16777216 - 1
          cases hMinBad : Bool.not (Nat.ble minCode code)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hMinLe : minCode ≤ code := by simpa using hMinBad
            set k := code / 256
            set j := code % 256
            cases hBoundBad : Bool.not (Bool.and (Nat.ble (k + 1) nCols) (Nat.ble (j + 1) vCnt))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true, nat_ble_eq_true] at hBoundBad
              rcases hBoundBad with ⟨hkLt, hjLt⟩
              cases hMpBad : Bool.not (memPair (avBST.getD 65537 k) b1 (vRowsBST.getD [] j))
              · simp only [Bool.false_eq_true, ↓reduceIte, KJSingleInv]
                have hMp : memPair (avBST.getD 65537 k) b1 (vRowsBST.getD [] j) = true := by
                  simpa using hMpBad
                have hCodeEq : 256 * k + j = code := Nat.div_add_mod code 256
                refine ⟨kjList ++ [(k, j)], ?_, ?_, ?_, ?_⟩
                · rw [List.pairwise_append]
                  refine ⟨hPair, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
                  simp only [List.mem_singleton] at hq
                  subst hq
                  have hpLt := (hMem p hp).2.2.1
                  omega
                · intro p hp
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · rcases hMem p hpOld with ⟨h1, h2, h3, h4⟩
                    exact ⟨h1, h2, by omega, h4⟩
                  · simp only [List.mem_singleton] at hpNew
                    subst hpNew
                    exact ⟨by omega, by omega, by omega, hMp⟩
                · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                      hCurW, hPowX k (by omega)]
                · simp [hCnt, Nat.add_assoc]
              · simp only [↓reduceIte]; exact trivial
            · simp only [↓reduceIte]; exact trivial
          · simp only [↓reduceIte]; exact trivial
        · simp only [↓reduceIte]; exact finish_done
      · simp only [↓reduceIte]; exact finish_done

private theorem evalKJSingle_sound {tLoop : BLoop} {b1 nCols vCnt X kjPacked cnt : ℕ}
    {avBST powBBST powXBST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    {w cnt' : ℕ}
    (hPowX : ∀ k < nCols, powXBST.getD 0 k = X ^ k)
    (hRun : KJSingleState.toOption
      (iterateBLoop (evalKJSingleStep b1 nCols vCnt avBST powBBST powXBST vRowsBST)
        tLoop (.cont kjPacked 0 0 cnt)) = some (w, cnt')) :
    ∃ kjList : List (ℕ × ℕ),
      kjList.Pairwise (fun p q => 256 * p.1 + p.2 < 256 * q.1 + q.2) ∧
      (∀ p ∈ kjList, p.1 < nCols ∧ p.2 < vCnt ∧
        memPair (avBST.getD 65537 p.1) b1 (vRowsBST.getD [] p.2) = true) ∧
      w = (kjList.map (fun p => powBBST.getD 0 p.2 * X ^ p.1)).sum ∧
      cnt' = cnt + kjList.length :=
  iterateBLoop_of_toOption KJSingleState.toOption
    (KJSingleInv b1 nCols vCnt X cnt avBST powBBST vRowsBST)
    tLoop (.cont kjPacked 0 0 cnt) hRun
    ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), rfl, by simp⟩
    (evalKJSingleStep_inv hPowX)
    (fun s hs hOpt => by cases s <;> simp_all [KJSingleState.toOption, KJSingleInv])

private theorem buildWGroups_nil (tLoop : BLoop) (nCols vCnt : ℕ)
    (p256 avBST powBBST powXBST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ)))
    (minB cnt : ℕ) (acc : List (ℕ × BandItem)) :
    buildWGroups tLoop nCols vCnt p256 avBST powBBST powXBST vRowsBST [] minB cnt acc =
      some (groupByBand (revList acc []) 0 0 [] [], cnt) := rfl

private theorem buildWGroups_cons (tLoop : BLoop) (nCols vCnt : ℕ)
    (p256 avBST powBBST powXBST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ)))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB cnt : ℕ) (acc : List (ℕ × BandItem)) :
    buildWGroups tLoop nCols vCnt p256 avBST powBBST powXBST vRowsBST (p :: rest) minB cnt acc =
      (let b1 := p.1; let kjPacked := p.2
       bcond (Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)) none
         (match KJSingleState.toOption
             (iterateBLoop (evalKJSingleStep b1 nCols vCnt avBST powBBST powXBST vRowsBST)
               tLoop (.cont kjPacked 0 0 cnt)) with
          | some (w, cnt') =>
              forceNat w fun wF =>
              forceNat (Nat.div b1 256) fun band =>
              forceNat (p256.getD 1 (Nat.mod b1 256)) fun p2 =>
              buildWGroups tLoop nCols vCnt p256 avBST powBBST powXBST vRowsBST rest
                (Nat.add b1 1) cnt' ((band, { idx := b1, pTwo := p2, weight := wF }) :: acc)
          | none => none)) := rfl

private theorem buildWGroups_sound_aux {tLoop : BLoop} {nCols vCnt X : ℕ}
    {p256 avBST powBBST powXBST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off)
    (hPowX : ∀ k < nCols, powXBST.getD 0 k = X ^ k) :
    ∀ (bvs : List (ℕ × ℕ)) (minB cnt : ℕ) (acc : List (ℕ × BandItem))
      (wGroups : List BandGroup) (cnt' : ℕ),
      (∀ pair ∈ acc, pair.1 = pair.2.idx / 256 ∧ BandItemValid pair.2) →
      (∃ prevTriples : List (ℕ × ℕ × ℕ),
        prevTriples.Pairwise
          (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
        (∀ t ∈ prevTriples, t.1 < minB ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
          memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
        cnt = prevTriples.length ∧
        (∀ (sepRByA : BST (BST ℕ)) (b : ℕ),
          (acc.reverse.map (fun pair => nonSepWeight sepRByA b pair.2)).sum =
            (prevTriples.map (fun t =>
              (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum)) →
      buildWGroups tLoop nCols vCnt p256 avBST powBBST powXBST vRowsBST bvs minB cnt acc =
        some (wGroups, cnt') →
      ∃ allTriples : List (ℕ × ℕ × ℕ),
        allTriples.Pairwise
          (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
        (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
          memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
        cnt' = allTriples.length ∧
        (∀ (sepRByA : BST (BST ℕ)) (b : ℕ),
          evalBandGroups b (sepRByA.getD .empty b) wGroups 0 =
            (allTriples.map (fun t =>
              (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum)
  | [], _, cnt, acc, wGroups, cnt', hAccV, hPrev, hEq => by
      rw [buildWGroups_nil] at hEq
      simp only [Option.some.injEq, Prod.mk.injEq, revList_eq, List.append_nil] at hEq
      rcases hEq with ⟨hwEq, hcntEq⟩
      subst hwEq; subst hcntEq
      rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt, hSumEq⟩
      have hRevV : ∀ pair ∈ acc.reverse, pair.1 = pair.2.idx / 256 ∧ BandItemValid pair.2 :=
        fun pair hp => hAccV pair (List.mem_reverse.mp hp)
      rcases groupByBand_spec acc.reverse hRevV with ⟨hGsV, hGsItems⟩
      refine ⟨prevTriples, hpPair, (fun t ht => (hpMem t ht).2), hcnt, ?_⟩
      intro sepRByA b
      rw [evalBandGroups_spec sepRByA b _ 0 hGsV, Nat.zero_add, hGsItems, List.map_map]
      simpa [Function.comp_def] using hSumEq sepRByA b
  | (b1, kjPacked) :: rest, minB, cnt, acc, wGroups, cnt', hAccV, hPrev, hEq => by
      rw [buildWGroups_cons] at hEq
      dsimp only at hEq
      cases hBad : Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)
      · rw [hBad] at hEq
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at hEq
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
          nat_beq_eq_false] at hBad
        rcases hBad with ⟨hbMin, _⟩
        cases hRun : KJSingleState.toOption
            (iterateBLoop (evalKJSingleStep b1 nCols vCnt avBST powBBST powXBST vRowsBST)
              tLoop (.cont kjPacked 0 0 cnt)) with
        | none => rw [hRun] at hEq; simp at hEq
        | some wCnt =>
            rcases wCnt with ⟨w, cnt1⟩
            rw [hRun] at hEq
            dsimp only at hEq
            simp only [forceNat_eq, nat_div_eq, nat_mod_eq, nat_add_eq] at hEq
            rcases evalKJSingle_sound hPowX hRun with ⟨kjList, hkjPair, hkjMem, hwSum, hcnt1⟩
            rcases hPrev with ⟨prevTriples, hpPair, hpMem, hcnt, hPrevSum⟩
            let newItem : BandItem := { idx := b1, pTwo := p256.getD 1 (b1 % 256), weight := w }
            let newTriples : List (ℕ × ℕ × ℕ) := kjList.map (fun p => (b1, p.1, p.2))
            let combined := prevTriples ++ newTriples
            have hAccV' : ∀ pair ∈ (b1 / 256, newItem) :: acc,
                pair.1 = pair.2.idx / 256 ∧ BandItemValid pair.2 := by
              intro pair hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨rfl, hp256 (b1 % 256) (Nat.mod_lt b1 (by decide))⟩
              · exact hAccV pair htl
            have hCombPair : combined.Pairwise
                (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) := by
              refine List.pairwise_append.mpr ⟨hpPair, ?_, ?_⟩
              · rw [List.pairwise_map]
                exact hkjPair.imp (fun {p q} hpq => Or.inr ⟨rfl, hpq⟩)
              · intro x hx y hy
                rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
                exact Or.inl (Nat.lt_of_lt_of_le (hpMem x hx).1 hbMin)
            have hCombMem : ∀ t ∈ combined, t.1 < b1 + 1 ∧ t.2.1 < nCols ∧ t.2.2 < vCnt ∧
                memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true := by
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · rcases hpMem t ht with ⟨h1, h2, h3, h4⟩
                exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le h1 hbMin) (Nat.lt_succ_self b1), h2, h3, h4⟩
              · rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
                rcases hkjMem p hp with ⟨h2, h3, h4⟩
                exact ⟨Nat.lt_succ_self b1, h2, h3, h4⟩
            have hCntComb : cnt1 = combined.length := by
              rw [hcnt1, hcnt, List.length_append, List.length_map]
            have hCombSum : ∀ (sepRByA : BST (BST ℕ)) (b : ℕ),
                (((b1 / 256, newItem) :: acc).reverse.map (fun pair => nonSepWeight sepRByA b pair.2)).sum =
                  (combined.map (fun t =>
                    (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum := by
              intro sepRByA b
              rw [List.reverse_cons, List.map_append, List.sum_append, hPrevSum sepRByA b]
              dsimp only [combined, newTriples, newItem]
              rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              congr 1
              unfold nonSepWeight
              dsimp only
              rw [List.map_map, hwSum]
              cases hSR : sepBit sepRByA b b1
              · simp [Function.comp_def, hSR]
              · simp only [↓reduceIte]
                symm
                apply List.sum_eq_zero
                intro x hx
                rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
                simp [hSR]
            exact buildWGroups_sound_aux hp256 hPowX rest (b1 + 1) cnt1 ((b1 / 256, newItem) :: acc)
              wGroups cnt' hAccV' ⟨combined, hCombPair, hCombMem, hCntComb, hCombSum⟩ hEq
      · rw [hBad] at hEq; simp [bcond_eq_ite] at hEq

theorem buildWGroups_sound {tLoop : BLoop} {nCols vCnt X : ℕ}
    {p256 avBST powBBST powXBST : BST ℕ} {vRowsBST : BST (List (ℕ × ℕ))}
    {bvGroups : List (ℕ × ℕ)} {wGroups : List BandGroup} {cnt : ℕ}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off)
    (hPowX : ∀ k < nCols, powXBST.getD 0 k = X ^ k)
    (hEq : buildWGroups tLoop nCols vCnt p256 avBST powBBST powXBST vRowsBST bvGroups 0 0 [] =
      some (wGroups, cnt)) :
    ∃ allTriples : List (ℕ × ℕ × ℕ),
      allTriples.Pairwise
        (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ 256 * x.2.1 + x.2.2 < 256 * y.2.1 + y.2.2)) ∧
      (∀ t ∈ allTriples, t.2.1 < nCols ∧ t.2.2 < vCnt ∧
        memPair (avBST.getD 65537 t.2.1) t.1 (vRowsBST.getD [] t.2.2) = true) ∧
      cnt = allTriples.length ∧
      (∀ (sepRByA : BST (BST ℕ)) (b : ℕ),
        evalBandGroups b (sepRByA.getD .empty b) wGroups 0 =
          (allTriples.map (fun t =>
            (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum) :=
  buildWGroups_sound_aux hp256 hPowX bvGroups 0 0 [] wGroups cnt
    (fun _ h => nomatch h)
    ⟨[], List.Pairwise.nil, (fun _ h => nomatch h), rfl, (fun _ _ => rfl)⟩
    hEq

private theorem list_sum_map_add_local {α : Type} (f g : α → ℕ) :
    ∀ (xs : List α), (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: rxs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_add_local f g rxs]
      omega

private theorem list_sum_range_ite_const (v k0 nCols : ℕ) (hk0 : k0 < nCols) :
    ((List.range nCols).map (fun k => if k = k0 then v else 0)).sum = v := by
  rw [← evalBase_one_eq_sum, evalBase_map_range_delta 1 k0 v nCols]
  simp [hk0]

private theorem triple_col_poly_and_dot (X nCols : ℕ) (c : ℕ → ℕ) (g : (ℕ × ℕ × ℕ) → ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)), (∀ t ∈ ts, t.2.1 < nCols) →
      let ys := (List.range nCols).map (fun k => ((ts.filter (fun t => decide (t.2.1 = k))).map g).sum)
      (ts.map (fun t => g t * X ^ t.2.1)).sum = evalBase X ys ∧
      ys.sum = (ts.map g).sum ∧
      ((List.range nCols).map (fun k => c k * ys.getD k 0)).sum =
        (ts.map (fun t => c t.2.1 * g t)).sum
  | [], _ => by
      dsimp only
      have h0 : (List.range nCols).map
          (fun k => (([].filter (fun t : ℕ × ℕ × ℕ => decide (t.2.1 = k))).map g).sum) =
          List.replicate nCols 0 := by
        apply List.ext_getElem
        · simp
        · intro i _ _; simp
      have hDot0 : (List.range nCols).map (fun k => c k * (List.replicate nCols 0).getD k 0) =
          List.replicate nCols 0 := by
        apply List.ext_getElem
        · simp
        · intro i _ hi
          have hiLt : i < nCols := by simpa using hi
          rw [List.getElem_map, List.getElem_range, List.getElem_replicate,
              list_getD_eq_getElem _ 0 (by simp [hiLt]), List.getElem_replicate, Nat.mul_zero]
      rw [h0, evalBase_replicate_zero, hDot0, List.sum_replicate_nat]
      simp
  | t :: tl, hlt => by
      dsimp only
      have htLt : t.2.1 < nCols := hlt t List.mem_cons_self
      have htlLt : ∀ x ∈ tl, x.2.1 < nCols := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      rcases triple_col_poly_and_dot X nCols c g tl htlLt with ⟨hPolyTl, hSumTl, hDotTl⟩
      let ysTl := (List.range nCols).map (fun k => ((tl.filter (fun x => decide (x.2.1 = k))).map g).sum)
      let ysCur := (List.range nCols).map (fun k => (((t :: tl).filter (fun x => decide (x.2.1 = k))).map g).sum)
      have hYsSplit : ysCur =
          (List.range nCols).map (fun k =>
            (if k = t.2.1 then g t else 0) +
              ((tl.filter (fun x => decide (x.2.1 = k))).map g).sum) := by
        apply List.map_congr_left
        intro k _
        rw [List.filter_cons]
        by_cases hk : k = t.2.1
        · subst hk; simp
        · have hne : t.2.1 ≠ k := Ne.symm hk
          simp [hk, hne]
      have hDelta : g t * X ^ t.2.1 =
          evalBase X ((List.range nCols).map (fun k => if k = t.2.1 then g t else 0)) := by
        rw [evalBase_map_range_delta X t.2.1 (g t) nCols]
        simp [htLt]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        change g t * X ^ t.2.1 + (tl.map (fun x => g x * X ^ x.2.1)).sum = evalBase X ysCur
        rw [hYsSplit, evalBase_map_range_add, ← hDelta, hPolyTl]
      · simp only [List.map_cons, List.sum_cons]
        change ysCur.sum = g t + (tl.map g).sum
        rw [hYsSplit, list_sum_map_add_local, list_sum_range_ite_const (g t) t.2.1 nCols htLt, hSumTl]
      · simp only [List.map_cons, List.sum_cons]
        change ((List.range nCols).map (fun k => c k * ysCur.getD k 0)).sum =
          c t.2.1 * g t + (tl.map (fun x => c x.2.1 * g x)).sum
        have hDotSplit : (List.range nCols).map (fun k => c k * ysCur.getD k 0) =
            (List.range nCols).map (fun k =>
              (if k = t.2.1 then c t.2.1 * g t else 0) + c k * ysTl.getD k 0) := by
          apply List.map_congr_left
          intro k hkMem
          have hkLt : k < nCols := List.mem_range.mp hkMem
          have hkLen1 : k < ysCur.length := by simp [ysCur, hkLt]
          have hkLen2 : k < ysTl.length := by simp [ysTl, hkLt]
          rw [list_getD_eq_getElem ysCur 0 hkLen1, list_getD_eq_getElem ysTl 0 hkLen2]
          have hElem : ysCur[k] = (if k = t.2.1 then g t else 0) + ysTl[k] := by
            have h1 : ysCur[k] = ((List.range nCols).map (fun i =>
                (if i = t.2.1 then g t else 0) +
                  ((tl.filter (fun x => decide (x.2.1 = i))).map g).sum))[k]'(by simp [hkLt]) := by
              congr 1
            rw [h1]
            simp [ysTl]
          rw [hElem, Nat.mul_add]
          by_cases hkt : k = t.2.1
          · subst hkt; simp
          · simp [hkt]
        rw [hDotSplit, list_sum_map_add_local,
            list_sum_range_ite_const (c t.2.1 * g t) t.2.1 nCols htLt, hDotTl]

/-! ## 6. `CompactZEntryValid`, `mulEightStep`, `evalAllBuBanded`, and Full Tile Soundness -/

def CompactZEntryValid (sepLByA sepRByA : BST (BST ℕ)) (avBST powBBST : BST ℕ)
    (allTriples : List (ℕ × ℕ × ℕ)) (a b zv1 : ℕ) : Prop :=
  ∃ wt : (ℕ × ℕ × ℕ) → ℕ,
    (∀ t ∈ allTriples, wt t ≤ 1) ∧
    (∀ t ∈ allTriples, wt t = 0 →
      sepBit sepLByA a (avBST.getD 65537 t.2.1) = true ∨
      sepBit sepRByA b t.1 = true) ∧
    zv1 - 1 = (allTriples.map (fun t => wt t * powBBST.getD 0 t.2.2)).sum

private theorem compactSingleDot_spec {sepLByA sepRByA : BST (BST ℕ)}
    {avBST powBBST : BST ℕ} {activeAv : List ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)} {X Xprev Z nCols a b r1 preBF : ℕ}
    (hX2 : 2 ≤ X)
    (hnColsEq : nCols = activeAv.length)
    (hnColsPos : 0 < nCols)
    (hXprev : Xprev = X ^ (nCols - 1))
    (hZ : Z = X ^ nCols * X ^ nCols)
    (havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hr1 : r1 - 1 = evalBase X ((activeAv.reverse).map (fun a1 => if sepBit sepLByA a a1 then 0 else 1)))
    (hPreB : preBF = (allTriples.map (fun t =>
      (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum) :
    (r1 - 1) * preBF < Z ∧
    CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b
      ((((r1 - 1) * preBF) / Xprev) % X + 1) := by
  let cs := (activeAv.reverse).map (fun a1 => if sepBit sepLByA a a1 then 0 else 1)
  let g : (ℕ × ℕ × ℕ) → ℕ := fun t => if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2
  let ys := (List.range nCols).map (fun k => ((allTriples.filter (fun t => decide (t.2.1 = k))).map g).sum)
  have hcsLen : cs.length = nCols := by simp [cs, hnColsEq]
  have hysLen : ys.length = nCols := by simp [ys]
  have hcs01 : ∀ x ∈ cs, x ≤ 1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a1, _, rfl⟩
    cases sepBit sepLByA a a1 <;> decide
  rcases triple_col_poly_and_dot X nCols (fun k => cs.getD (nCols - 1 - k) 0) g
    allTriples hTriplesCol with ⟨hPolyW, hSumW, hDotW⟩
  have hysSumLtX : ys.sum < X := by
    rw [hSumW]
    have hLe : (allTriples.map g).sum ≤ (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum := by
      refine list_sum_map_le g (fun t => powBBST.getD 0 t.2.2) (fun t _ => ?_)
      dsimp only [g]
      cases sepBit sepRByA b t.1 <;> simp
    exact lt_of_le_of_lt hLe hSumLtX
  have hPreBEval : preBF = evalBase X ys := by rw [hPreB, hPolyW]
  rcases kroneckerN_dot_spec hX2 hnColsPos hcsLen hysLen hcs01 hysSumLtX with ⟨hProdLt, hDotEq⟩
  refine ⟨by rwa [hr1, hPreBEval, hZ], ?_⟩
  let wt : (ℕ × ℕ × ℕ) → ℕ :=
    fun t => if sepBit sepRByA b t.1 then 0 else cs.getD (nCols - 1 - t.2.1) 0
  refine ⟨wt, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only [wt]
    cases sepBit sepRByA b t.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk : t.2.1 < nCols := hTriplesCol t ht
      have hIdx : nCols - 1 - t.2.1 < cs.length := by rw [hcsLen]; omega
      rw [list_getD_eq_getElem cs 0 hIdx]
      exact hcs01 _ (List.getElem_mem hIdx)
    · simp
  · intro t ht hwt0
    dsimp only [wt] at hwt0
    cases hSR : sepBit sepRByA b t.1
    · rw [hSR] at hwt0
      simp only [Bool.false_eq_true, ↓reduceIte] at hwt0
      have hk : t.2.1 < nCols := hTriplesCol t ht
      have hIdx : nCols - 1 - t.2.1 < cs.length := by rw [hcsLen]; omega
      rw [list_getD_eq_getElem cs 0 hIdx] at hwt0
      have hElem : cs[nCols - 1 - t.2.1] =
          if sepBit sepLByA a (activeAv[t.2.1]'(by omega)) then 0 else 1 := by
        have hIdxEq : activeAv.length - 1 - (nCols - 1 - t.2.1) = t.2.1 := by omega
        dsimp only [cs]
        simp only [List.getElem_map, List.getElem_reverse, hIdxEq]
      rw [hElem] at hwt0
      have hAvK : avBST.getD 65537 t.2.1 = activeAv[t.2.1]'(by omega) := by
        rw [havGet t.2.1, list_getD_eq_getElem activeAv 65537 (by omega)]
      rw [hAvK]
      cases hSL : sepBit sepLByA a (activeAv[t.2.1]'(by omega))
      · rw [hSL] at hwt0; simp at hwt0
      · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Nat.add_sub_cancel, hr1, hPreBEval, hXprev, hDotEq, hDotW]
    congr 1
    apply List.map_congr_left
    intro t _
    dsimp only [wt, g]
    cases sepBit sepRByA b t.1 <;> simp

private theorem takeDropEight_append {α : Type} (xs : List α) :
    (takeDropEight xs).1 ++ (takeDropEight xs).2 = xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    rfl

private theorem packRowsZ_nil (Z : ℕ) (preLBST : BST ℕ) :
    packRowsZ Z preLBST [] = some 0 := rfl

private theorem packRowsZ_cons (Z : ℕ) (preLBST : BST ℕ) (a : ℕ) (as_ : List ℕ) :
    packRowsZ Z preLBST (a :: as_) =
      (let r1 := preLBST.getD 0 a
       bcond (Nat.beq r1 0) none
         (match packRowsZ Z preLBST as_ with
          | none => none
          | some hi =>
              forceNat (Nat.add (Nat.sub r1 1) (Nat.mul Z hi)) fun res =>
              some res)) := rfl

private theorem packRowsZ_spec (Z : ℕ) (preLBST : BST ℕ) :
    ∀ (as_ : List ℕ) (mA : ℕ),
      packRowsZ Z preLBST as_ = some mA →
      (∀ a ∈ as_, preLBST.getD 0 a ≠ 0) ∧
      mA = evalBase Z (as_.map (fun a => preLBST.getD 0 a - 1))
  | [], mA, h => by
      rw [packRowsZ_nil, Option.some.injEq] at h
      subst h
      exact ⟨(fun _ hm => nomatch hm), rfl⟩
  | a :: as_, mA, h => by
      rw [packRowsZ_cons] at h
      dsimp only at h
      cases hr0 : Nat.beq (preLBST.getD 0 a) 0
      · rw [hr0] at h
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at h
        cases hTl : packRowsZ Z preLBST as_ with
        | none => rw [hTl] at h; simp at h
        | some hi =>
            rw [hTl] at h
            simp only [forceNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, Option.some.injEq] at h
            rcases packRowsZ_spec Z preLBST as_ hi hTl with ⟨hNeTl, hHiEq⟩
            have haNe : preLBST.getD 0 a ≠ 0 := (nat_beq_eq_false _ _).mp hr0
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | htl
              · exact haNe
              · exact hNeTl x htl
            · rw [← h, hHiEq]; rfl
      · rw [hr0] at h; simp [bcond_eq_ite] at h

private theorem extractPushZ_nil (Xprev X Z cur : ℕ) (acc : List (ℕ × ℕ)) :
    extractPushZ Xprev X Z [] cur acc = acc := rfl

private theorem extractPushZ_cons (Xprev X Z a : ℕ) (as_ : List ℕ) (cur : ℕ)
    (acc : List (ℕ × ℕ)) :
    extractPushZ Xprev X Z (a :: as_) cur acc =
      (let chunk := Nat.mod cur Z
       let dot := Nat.mod (Nat.div chunk Xprev) X
       forceNat (Nat.add dot 1) fun dot1 =>
       forceNat (Nat.div cur Z) fun nxt =>
       extractPushZ Xprev X Z as_ nxt ((a, dot1) :: acc)) := rfl

private theorem extractPushZ_spec (Xprev X Z preB : ℕ) (preLBST : BST ℕ) (hZ : 0 < Z) :
    ∀ (as_ : List ℕ) (acc : List (ℕ × ℕ)),
      (∀ a ∈ as_, (preLBST.getD 0 a - 1) * preB < Z) →
      (extractPushZ Xprev X Z as_
        (evalBase Z (as_.map (fun a => preLBST.getD 0 a - 1)) * preB) acc).reverse =
        acc.reverse ++
          as_.map (fun a => (a, (((preLBST.getD 0 a - 1) * preB) / Xprev) % X + 1))
  | [], acc, _ => by simp [extractPushZ_nil]
  | a :: as_, acc, hLt => by
      have haLt : (preLBST.getD 0 a - 1) * preB < Z := hLt a List.mem_cons_self
      have hTlLt : ∀ x ∈ as_, (preLBST.getD 0 x - 1) * preB < Z :=
        fun x hx => hLt x (List.mem_cons_of_mem _ hx)
      have hMul : evalBase Z ((a :: as_).map (fun x => preLBST.getD 0 x - 1)) * preB =
          (preLBST.getD 0 a - 1) * preB +
            Z * (evalBase Z (as_.map (fun x => preLBST.getD 0 x - 1)) * preB) := by
        simp only [List.map_cons, evalBase_cons]; ring
      rw [hMul, extractPushZ_cons]
      simp only [forceNat_eq, nat_mod_eq, nat_div_eq, nat_add_eq]
      have hMod : ((preLBST.getD 0 a - 1) * preB +
          Z * (evalBase Z (as_.map (fun x => preLBST.getD 0 x - 1)) * preB)) % Z =
          (preLBST.getD 0 a - 1) * preB := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haLt]
      have hDiv : ((preLBST.getD 0 a - 1) * preB +
          Z * (evalBase Z (as_.map (fun x => preLBST.getD 0 x - 1)) * preB)) / Z =
          evalBase Z (as_.map (fun x => preLBST.getD 0 x - 1)) * preB := by
        rw [Nat.add_mul_div_left _ _ hZ, Nat.div_eq_of_lt haLt, Nat.zero_add]
      rw [hMod, hDiv, extractPushZ_spec Xprev X Z preB preLBST hZ as_ _ hTlLt]
      simp [List.append_assoc]

private def MulEightInv (Xprev X preB : ℕ) (preLBST : BST ℕ) (qAs0 : List ℕ) :
    MulEightState → Prop
  | .fail => True
  | .done pairs =>
      (∀ a ∈ qAs0, preLBST.getD 0 a ≠ 0) ∧
      pairs = qAs0.map (fun a => (a, (((preLBST.getD 0 a - 1) * preB) / Xprev) % X + 1))
  | .cont qAs revPairs =>
      ∃ doneAs : List ℕ,
        doneAs ++ qAs = qAs0 ∧
        (∀ a ∈ doneAs, preLBST.getD 0 a ≠ 0) ∧
        revPairs.reverse =
          doneAs.map (fun a => (a, (((preLBST.getD 0 a - 1) * preB) / Xprev) % X + 1))

private theorem mulEightStep_inv {Xprev X Z preB : ℕ} {preLBST : BST ℕ} {qAs0 : List ℕ}
    (hZ : 0 < Z)
    (hMulLt : ∀ a, preLBST.getD 0 a ≠ 0 → (preLBST.getD 0 a - 1) * preB < Z)
    (st : MulEightState)
    (hst : MulEightInv Xprev X preB preLBST qAs0 st) :
    MulEightInv Xprev X preB preLBST qAs0 (mulEightStep Xprev X Z preB preLBST st) := by
  cases st with
  | fail => exact trivial
  | done _ => exact hst
  | cont qAs revPairs =>
      rcases hst with ⟨doneAs, hSplit, hDoneNe, hRevEq⟩
      cases qAs with
      | nil =>
          unfold mulEightStep
          rw [List.append_nil] at hSplit
          subst hSplit
          exact ⟨hDoneNe, by simpa [revList_eq] using hRevEq⟩
      | cons a0 qTl =>
          unfold mulEightStep
          simp only [seqProd_eq, forceNat_eq, seqList_eq, bcond_eq_ite, nat_mul_eq]
          set batchAs := (takeDropEight (a0 :: qTl)).1
          set restAs := (takeDropEight (a0 :: qTl)).2
          have hBatchRest : batchAs ++ restAs = a0 :: qTl := takeDropEight_append (a0 :: qTl)
          cases hPack : packRowsZ Z preLBST batchAs with
          | none => exact trivial
          | some mA =>
              dsimp only
              rcases packRowsZ_spec Z preLBST batchAs mA hPack with ⟨hBatchNe, hmAEq⟩
              have hBatchLt : ∀ a ∈ batchAs, (preLBST.getD 0 a - 1) * preB < Z :=
                fun a ha => hMulLt a (hBatchNe a ha)
              rw [hmAEq]
              have hExt := extractPushZ_spec Xprev X Z preB preLBST hZ batchAs revPairs hBatchLt
              have hSplit' : (doneAs ++ batchAs) ++ restAs = qAs0 := by
                rw [List.append_assoc, hBatchRest, hSplit]
              have hNe' : ∀ a ∈ doneAs ++ batchAs, preLBST.getD 0 a ≠ 0 := by
                intro a ha
                rcases List.mem_append.mp ha with h1 | h2
                · exact hDoneNe a h1
                · exact hBatchNe a h2
              have hRev' : (extractPushZ Xprev X Z batchAs
                  (evalBase Z (batchAs.map (fun a => preLBST.getD 0 a - 1)) * preB) revPairs).reverse =
                  (doneAs ++ batchAs).map
                    (fun a => (a, (((preLBST.getD 0 a - 1) * preB) / Xprev) % X + 1)) := by
                rw [hExt, hRevEq, List.map_append]
              cases hEmp : restAs.isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte, MulEightInv]
                exact ⟨doneAs ++ batchAs, hSplit', hNe', hRev'⟩
              · simp only [↓reduceIte, MulEightInv, revList_eq, List.append_nil]
                have hRestNil : restAs = [] := List.isEmpty_iff.mp hEmp
                rw [hRestNil, List.append_nil] at hSplit'
                subst hSplit'
                exact ⟨hNe', hRev'⟩

private theorem mulEight_sound {tMul : BLoop} {Xprev X Z preB : ℕ} {preLBST : BST ℕ}
    {qAs : List ℕ} {azPairs : List (ℕ × ℕ)}
    (hZ : 0 < Z)
    (hMulLt : ∀ a, preLBST.getD 0 a ≠ 0 → (preLBST.getD 0 a - 1) * preB < Z)
    (hRun : MulEightState.toOption
      (iterateBLoop (mulEightStep Xprev X Z preB preLBST) tMul (.cont qAs [])) = some azPairs) :
    (∀ a ∈ qAs, preLBST.getD 0 a ≠ 0) ∧
    azPairs = qAs.map (fun a => (a, (((preLBST.getD 0 a - 1) * preB) / Xprev) % X + 1)) :=
  iterateBLoop_of_toOption MulEightState.toOption
    (MulEightInv Xprev X preB preLBST qAs)
    tMul (.cont qAs []) hRun
    ⟨[], List.nil_append qAs, (fun _ h => nomatch h), rfl⟩
    (mulEightStep_inv hZ hMulLt)
    (fun s hs hOpt => by cases s <;> simp_all [MulEightState.toOption, MulEightInv])

private theorem evalAllBuBanded_nil (tUnpack tMul : BLoop) (Xprev X Z : ℕ)
    (wGroups : List BandGroup) (sepRByA : BST (BST ℕ)) (preLBST : BST ℕ)
    (minB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST [] minB acc =
      some (bstOfSortedFast (revList acc [])) := rfl

private theorem evalAllBuBanded_cons (tUnpack tMul : BLoop) (Xprev X Z : ℕ)
    (wGroups : List BandGroup) (sepRByA : BST (BST ℕ)) (preLBST : BST ℕ)
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST (p :: rest) minB acc =
      (let b := p.1; let qAsPacked := p.2
       bcond (Bool.not (Nat.ble minB b)) none
         (bcond (Nat.beq qAsPacked 0) none
           (bcond (Nat.ble qAsPacked 65535)
             (forceNat (Nat.sub qAsPacked 1) fun a0 =>
              let r1 := preLBST.getD 0 a0
              bcond (Nat.beq r1 0) none
                (seqBST (sepRByA.getD .empty b) fun bBands =>
                 forceNat (evalBandGroups b bBands wGroups 0) fun preBF =>
                 forceNat (Nat.mul (Nat.sub r1 1) preBF) fun prod =>
                 forceNat (Nat.add (Nat.mod (Nat.div prod Xprev) X) 1) fun dot1 =>
                 evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST rest
                   (Nat.add b 1) ((b, .node a0 dot1 .empty .empty) :: acc)))
             (match unpackU16With tUnpack qAsPacked with
              | none => none
              | some qAs =>
                  bcond (Bool.or qAs.isEmpty
                      (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))))
                    none
                    (seqBST (sepRByA.getD .empty b) fun bBands =>
                     forceNat (evalBandGroups b bBands wGroups 0) fun preBF =>
                     match MulEightState.toOption
                         (iterateBLoop (mulEightStep Xprev X Z preBF preLBST) tMul (.cont qAs [])) with
                     | some azPairs =>
                         seqBST (bstOfSortedFast azPairs) fun inF =>
                         evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST rest
                           (Nat.add b 1) ((b, inF) :: acc)
                     | none => none))))) := rfl

private theorem evalAllBuBanded_sound_aux {tUnpack tMul : BLoop}
    {sepLByA sepRByA : BST (BST ℕ)} {avBST powBBST preLBST : BST ℕ}
    {activeAv : List ℕ} {wGroups : List BandGroup}
    {allTriples : List (ℕ × ℕ × ℕ)} {X Xprev Z nCols : ℕ}
    (hX2 : 2 ≤ X)
    (hnColsEq : nCols = activeAv.length)
    (hnColsPos : 0 < nCols)
    (hXprev : Xprev = X ^ (nCols - 1))
    (hZ : Z = X ^ nCols * X ^ nCols)
    (havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hPreL : ∀ a, preLBST.getD 0 a ≠ 0 →
      preLBST.getD 0 a - 1 =
        evalBase X ((activeAv.reverse).map (fun a1 => if sepBit sepLByA a a1 then 0 else 1)))
    (hWGroups : ∀ b, evalBandGroups b (sepRByA.getD .empty b) wGroups 0 =
      (allTriples.map (fun t =>
        (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum) :
    ∀ (bus : List (ℕ × ℕ)) (minB : ℕ) (acc : List (ℕ × BST ℕ)) (zByBBST : BST (BST ℕ)),
      bus.length + acc.length ≤ 16383 →
      acc.Pairwise (fun p q => q.1 < p.1) →
      (∀ p ∈ acc, p.1 < minB) →
      (∀ b a, (assocGetD .empty acc.reverse b).getD 0 a ≠ 0 →
        CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b
          ((assocGetD .empty acc.reverse b).getD 0 a)) →
      evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST bus minB acc =
        some zByBBST →
      ∀ b a, (zByBBST.getD .empty b).getD 0 a ≠ 0 →
        CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b
          ((zByBBST.getD .empty b).getD 0 a)
  | [], _, acc, zByBBST, hLen, hAccPair, _, hAccVal, hEq => by
      rw [evalAllBuBanded_nil] at hEq
      injection hEq with hBst
      have hSort : acc.reverse.Pairwise (fun p q => p.1 < q.1) := by
        rw [List.pairwise_reverse]; exact hAccPair
      have hLen' : acc.reverse.length ≤ 16383 := by simpa using hLen
      intro b a hNe0
      have hGet : zByBBST.getD .empty b = assocGetD .empty acc.reverse b := by
        rw [← hBst, revList_eq, List.append_nil, bstOfSortedFast_getD _ hSort hLen']
      rw [hGet] at hNe0 ⊢
      exact hAccVal b a hNe0
  | (b, qAsPacked) :: rest, minB, acc, zByBBST, hLen, hAccPair, hAccLt, hAccVal, hEq => by
      rw [evalAllBuBanded_cons] at hEq
      dsimp only at hEq
      cases hMinBad : Bool.not (Nat.ble minB b)
      · rw [hMinBad] at hEq
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at hEq
        have hMinLe : minB ≤ b := by simpa using hMinBad
        cases hZeroBad : Nat.beq qAsPacked 0
        · rw [hZeroBad] at hEq
          simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          have hPushInner : ∀ (inner : BST ℕ),
              (∀ a, inner.getD 0 a ≠ 0 →
                CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b (inner.getD 0 a)) →
              evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST rest
                (b + 1) ((b, inner) :: acc) = some zByBBST →
              ∀ x a, (zByBBST.getD .empty x).getD 0 a ≠ 0 →
                CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a x
                  ((zByBBST.getD .empty x).getD 0 a) := by
            intro inner hInner hRestEq
            refine evalAllBuBanded_sound_aux hX2 hnColsEq hnColsPos hXprev hZ havGet hTriplesCol
              hSumLtX hPreL hWGroups rest (b + 1) ((b, inner) :: acc) zByBBST
              (by simp only [List.length_cons] at hLen ⊢; omega)
              (List.Pairwise.cons (fun p hp => Nat.lt_of_lt_of_le (hAccLt p hp) hMinLe) hAccPair)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | htl
                · exact Nat.lt_succ_self b
                · exact Nat.lt_trans (Nat.lt_of_lt_of_le (hAccLt p htl) hMinLe) (Nat.lt_succ_self b))
              (fun x a hNe0 => ?_) hRestEq
            have hNotIn : ∀ p ∈ acc.reverse, p.1 ≠ b := by
              intro p hp hpEq
              exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hAccLt p (List.mem_reverse.mp hp)) hMinLe) hpEq
            have hRev : ((b, inner) :: acc).reverse = acc.reverse ++ [(b, inner)] := by simp
            rw [hRev, assocGetD_append_singleton .empty inner b x acc.reverse hNotIn] at hNe0 ⊢
            by_cases hxb : x = b
            · subst hxb; simp only [↓reduceIte] at hNe0 ⊢; exact hInner a hNe0
            · simp only [hxb, ↓reduceIte] at hNe0 ⊢; exact hAccVal x a hNe0
          cases hFast1 : Nat.ble qAsPacked 65535
          · rw [hFast1] at hEq
            simp only [Bool.false_eq_true, ↓reduceIte] at hEq
            cases hUnp : unpackU16With tUnpack qAsPacked with
            | none => rw [hUnp] at hEq; simp at hEq
            | some qAs =>
                rw [hUnp] at hEq
                dsimp only at hEq
                cases hqBad : Bool.or qAs.isEmpty
                    (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191)))
                · rw [hqBad] at hEq
                  simp only [Bool.false_eq_true, ↓reduceIte, seqBST_eq, forceNat_eq, nat_add_eq] at hEq
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
                    lenList_eq, Nat.add_zero] at hqBad
                  rcases hqBad with ⟨_, hqStrict, hqLen⟩
                  set preBF := evalBandGroups b (sepRByA.getD .empty b) wGroups 0
                  have hXPos : 0 < X := by omega
                  have hZPos : 0 < Z := by rw [hZ]; positivity
                  have hMulLt : ∀ a, preLBST.getD 0 a ≠ 0 → (preLBST.getD 0 a - 1) * preBF < Z :=
                    fun a haNe => (compactSingleDot_spec hX2 hnColsEq hnColsPos hXprev hZ havGet
                      hTriplesCol hSumLtX (hPreL a haNe) (hWGroups b)).1
                  cases hMul : MulEightState.toOption
                      (iterateBLoop (mulEightStep Xprev X Z preBF preLBST) tMul (.cont qAs [])) with
                  | none => rw [hMul] at hEq; simp at hEq
                  | some azPairs =>
                      rw [hMul] at hEq
                      dsimp only at hEq
                      rcases mulEight_sound hZPos hMulLt hMul with ⟨hqNe, hazEq⟩
                      refine hPushInner (bstOfSortedFast azPairs) (fun a hInNe => ?_) hEq
                      have hazSort : azPairs.Pairwise (fun p q => p.1 < q.1) := by
                        rw [hazEq, List.pairwise_map]
                        exact (isStrictAsc_spec hqStrict).2
                      have hazLen : azPairs.length ≤ 16383 := by
                        rw [hazEq, List.length_map]; omega
                      rw [bstOfSortedFast_getD _ hazSort hazLen] at hInNe ⊢
                      have hMem := mem_of_assocGetD_ne 0 hInNe
                      rw [hazEq] at hMem ⊢
                      rcases List.mem_map.mp hMem with ⟨a', ha'Mem, hPairEq⟩
                      simp only [Prod.mk.injEq] at hPairEq
                      rcases hPairEq with ⟨rfl, hValEq⟩
                      rw [← hValEq]
                      exact (compactSingleDot_spec hX2 hnColsEq hnColsPos hXprev hZ havGet
                        hTriplesCol hSumLtX (hPreL a' (hqNe a' ha'Mem)) (hWGroups b)).2
                · rw [hqBad] at hEq; simp at hEq
          · rw [hFast1] at hEq
            simp only [↓reduceIte, forceNat_eq, nat_sub_eq] at hEq
            set a0 := qAsPacked - 1
            cases hr0 : Nat.beq (preLBST.getD 0 a0) 0
            · rw [hr0] at hEq
              simp only [Bool.false_eq_true, ↓reduceIte, seqBST_eq,
                nat_mul_eq, nat_div_eq, nat_mod_eq, nat_add_eq] at hEq
              have hrNe : preLBST.getD 0 a0 ≠ 0 := (nat_beq_eq_false _ _).mp hr0
              set preBF := evalBandGroups b (sepRByA.getD .empty b) wGroups 0
              set dot1 := (((preLBST.getD 0 a0 - 1) * preBF) / Xprev) % X + 1
              refine hPushInner (.node a0 dot1 .empty .empty) (fun a hInNe => ?_) hEq
              rw [BST.getD_node, BST.getD_empty] at hInNe ⊢
              simp only [bcond_eq_ite, nat_beq_eq_true] at hInNe ⊢
              by_cases ha : a = a0
              · simp only [ha, ↓reduceIte]
                exact (compactSingleDot_spec hX2 hnColsEq hnColsPos hXprev hZ havGet
                  hTriplesCol hSumLtX (hPreL a0 hrNe) (hWGroups b)).2
              · simp [ha] at hInNe
            · rw [hr0] at hEq; simp at hEq
        · rw [hZeroBad] at hEq; simp at hEq
      · rw [hMinBad] at hEq; simp [bcond_eq_ite] at hEq

theorem evalAllBuBanded_sound {tUnpack tMul : BLoop}
    {sepLByA sepRByA : BST (BST ℕ)} {avBST powBBST preLBST : BST ℕ}
    {activeAv : List ℕ} {wGroups : List BandGroup}
    {allTriples : List (ℕ × ℕ × ℕ)} {X Xprev Z nCols : ℕ}
    {buGroups : List (ℕ × ℕ)} {zByBBST : BST (BST ℕ)}
    (hX2 : 2 ≤ X)
    (hnColsEq : nCols = activeAv.length)
    (hnColsPos : 0 < nCols)
    (hXprev : Xprev = X ^ (nCols - 1))
    (hZ : Z = X ^ nCols * X ^ nCols)
    (havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537)
    (hTriplesCol : ∀ t ∈ allTriples, t.2.1 < nCols)
    (hSumLtX : (allTriples.map (fun t => powBBST.getD 0 t.2.2)).sum < X)
    (hPreL : ∀ a, preLBST.getD 0 a ≠ 0 →
      preLBST.getD 0 a - 1 =
        evalBase X ((activeAv.reverse).map (fun a1 => if sepBit sepLByA a a1 then 0 else 1)))
    (hWGroups : ∀ b, evalBandGroups b (sepRByA.getD .empty b) wGroups 0 =
      (allTriples.map (fun t =>
        (if sepBit sepRByA b t.1 then 0 else powBBST.getD 0 t.2.2) * X ^ t.2.1)).sum)
    (hbuLen : buGroups.length ≤ 16383)
    (hEq : evalAllBuBanded tUnpack tMul Xprev X Z wGroups sepRByA preLBST buGroups 0 [] =
      some zByBBST) :
    ∀ b a, (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b
        ((zByBBST.getD .empty b).getD 0 a) :=
  evalAllBuBanded_sound_aux hX2 hnColsEq hnColsPos hXprev hZ havGet hTriplesCol hSumLtX
    hPreL hWGroups buGroups 0 [] zByBBST (by simpa using hbuLen) List.Pairwise.nil
    (fun _ h => nomatch h) (fun _ _ hNe0 => absurd rfl hNe0) hEq

/-! ## 7. `checkSliceMaskShift`, `verifyURangeDirect`, and `tileRectOK_of_compactBatch` -/

private theorem checkSliceMaskShift_zero (uIdx vLo B B4 j curYu remMask : ℕ) :
    checkSliceMaskShift 0 uIdx vLo B B4 j curYu remMask = Nat.beq remMask 0 := rfl

private theorem checkSliceMaskShift_succ (fuel uIdx vLo B B4 j curYu remMask : ℕ) :
    checkSliceMaskShift (fuel + 1) uIdx vLo B B4 j curYu remMask =
      bcond (Nat.beq remMask 0) true
        (bcond (Nat.beq (Nat.mod remMask 16) 0)
          (forceNat (Nat.div curYu B4) fun nxtYu4 =>
           forceNat (Nat.div remMask 16) fun nxtMask4 =>
           forceNat (Nat.add j 4) fun j4 =>
           checkSliceMaskShift fuel uIdx vLo B B4 j4 nxtYu4 nxtMask4)
          (forceNat (Nat.mod remMask 2) fun bit =>
           forceNat (Nat.div remMask 2) fun nxtMask =>
           forceNat (Nat.div curYu B) fun nxtYu =>
           forceNat (Nat.add j 1) fun j' =>
           bcond (Bool.or (Nat.beq bit 0) (Nat.ble (Nat.add vLo j) uIdx))
             (checkSliceMaskShift fuel uIdx vLo B B4 j' nxtYu nxtMask)
             (bcond (Nat.beq (Nat.mod curYu B) 0)
               (checkSliceMaskShift fuel uIdx vLo B B4 j' nxtYu nxtMask) false))) := rfl

theorem checkSliceMaskShift_sound (uIdx vLo B B4 : ℕ) (hB4 : B4 = B ^ 4) :
    ∀ (fuel j curYu remMask : ℕ),
      checkSliceMaskShift fuel uIdx vLo B B4 j curYu remMask = true →
      ∀ d : ℕ, uIdx < vLo + (j + d) → Nat.testBit remMask d = true →
        (curYu / B ^ d) % B = 0
  | 0, _, _, remMask, h, _, _, hBit => by
      rw [checkSliceMaskShift_zero, nat_beq_eq_true] at h
      subst h
      simp at hBit
  | fuel + 1, j, curYu, remMask, h, d, huLt, hBit => by
      rw [checkSliceMaskShift_succ] at h
      simp only [bcond_eq_ite, forceNat_eq, nat_mod_eq, nat_div_eq, nat_add_eq] at h
      cases hRem0 : Nat.beq remMask 0
      · rw [hRem0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hMod16 : Nat.beq (remMask % 16) 0
        · rw [hMod16] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases d with
          | zero =>
              rw [Nat.add_zero] at huLt
              rw [Nat.testBit_zero] at hBit
              have hMod1 : remMask % 2 = 1 := of_decide_eq_true hBit
              have hSkipF : Bool.or (Nat.beq (remMask % 2) 0) (Nat.ble (vLo + j) uIdx) = false := by
                rw [hMod1]
                simp only [Bool.or_eq_false_iff, nat_beq_eq_false, nat_ble_eq_false]
                exact ⟨by decide, huLt⟩
              rw [hSkipF] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hLane0 : Nat.beq (curYu % B) 0
              · rw [hLane0] at h; simp at h
              · simp [pow_zero, Nat.div_one, (nat_beq_eq_true _ _).mp hLane0]
          | succ d' =>
              rw [Nat.testBit_succ] at hBit
              have hNext : checkSliceMaskShift fuel uIdx vLo B B4 (j + 1) (curYu / B) (remMask / 2) = true := by
                cases hSkip : Bool.or (Nat.beq (remMask % 2) 0) (Nat.ble (vLo + j) uIdx)
                · rw [hSkip] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  cases hLane0 : Nat.beq (curYu % B) 0
                  · rw [hLane0] at h; simp at h
                  · rw [hLane0] at h; simpa using h
                · rw [hSkip] at h; simpa using h
              have hIdxEq : j + 1 + d' = j + (d' + 1) := by omega
              have huLt' : uIdx < vLo + (j + 1 + d') := by rw [hIdxEq]; exact huLt
              have hRes := checkSliceMaskShift_sound uIdx vLo B B4 hB4 fuel (j + 1) (curYu / B)
                (remMask / 2) hNext d' huLt' hBit
              rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hRes
        · rw [hMod16] at h
          simp only [↓reduceIte] at h
          have hm16 : remMask % 16 = 0 := (nat_beq_eq_true _ _).mp hMod16
          by_cases hd4 : d < 4
          · exfalso
            have h16 : (16 : ℕ) = 2 ^ 4 := by decide
            have hModBit : Nat.testBit (remMask % 2 ^ 4) d = true := by
              rw [Nat.testBit_mod_two_pow]
              simp [hd4, hBit]
            rw [← h16, hm16] at hModBit
            simp at hModBit
          · have hIdxEq : j + 4 + (d - 4) = j + d := by omega
            have huLt' : uIdx < vLo + (j + 4 + (d - 4)) := by rw [hIdxEq]; exact huLt
            have hBit' : Nat.testBit (remMask / 16) (d - 4) = true := by
              have h16 : (16 : ℕ) = 2 ^ 4 := by decide
              rw [h16, Nat.testBit_div_two_pow]
              have hdEq : d - 4 + 4 = d := by omega
              rwa [hdEq]
            have hRes := checkSliceMaskShift_sound uIdx vLo B B4 hB4 fuel (j + 4) (curYu / B4)
              (remMask / 16) h (d - 4) huLt' hBit'
            rw [hB4, Nat.div_div_eq_div_mul, ← pow_add] at hRes
            have hdEq : 4 + (d - 4) = d := by omega
            rwa [hdEq] at hRes
      · have hr0 : remMask = 0 := (nat_beq_eq_true _ _).mp hRem0
        subst hr0
        simp at hBit

private theorem verifyURangeDirect_zero (uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen : ℕ)
    (rowsPacked : BST ℕ) (sepGByA : BST (BST ℕ))
    (powBBST : BST ℕ) (zByBBST : BST (BST ℕ)) (uIdx : ℕ) :
    verifyURangeDirect 0 uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen
      rowsPacked sepGByA powBBST zByBBST uIdx = Nat.ble uEnd uIdx := rfl

private theorem verifyURangeDirect_succ (fuel uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen : ℕ)
    (rowsPacked : BST ℕ) (sepGByA : BST (BST ℕ))
    (powBBST : BST ℕ) (zByBBST : BST (BST ℕ)) (uIdx : ℕ) :
    verifyURangeDirect (fuel + 1) uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen
      rowsPacked sepGByA powBBST zByBBST uIdx =
      bcond (Nat.ble uEnd uIdx) true
        (let bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
         forceNat (Nat.mod (Nat.div bandMask vShift) vMaskMod) fun sliceMask =>
         let isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
         forceNat (Nat.add uIdx 1) fun uNxt =>
         bcond (Bool.and (Bool.not isDiag) (Nat.beq sliceMask 0))
           (verifyURangeDirect fuel uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen
             rowsPacked sepGByA powBBST zByBBST uNxt)
           (let row := unpackPairsFO (rowsPacked.getD 0 uIdx)
            forceNat (lenList row 0) fun rowLen =>
            bcond (Bool.or (Bool.not (isStrictPairs row))
                (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B)))
              false
              (match sumRowZ zByBBST row 0 with
               | none => false
               | some Yu =>
                   let diagOk :=
                     bcond isDiag
                       (let pU := powBBST.getD 0 (Nat.sub uIdx vLo)
                        Nat.beq (Nat.mod (Nat.div Yu pU) B) rowLen)
                       true
                   let sepOk := checkSliceMaskShift vCnt uIdx vLo B B4 0 Yu sliceMask
                   bcond (Bool.and diagOk sepOk)
                     (verifyURangeDirect fuel uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen
                       rowsPacked sepGByA powBBST zByBBST uNxt)
                     false))) := rfl

theorem verifyURangeDirect_sound {sepLByA sepRByA sepGByA zByBBST : BST (BST ℕ)}
    {avBST rowsPacked powBBST : BST ℕ}
    {allTriples : List (ℕ × ℕ × ℕ)}
    {uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen : ℕ}
    (hvCnt : vCnt = vHi - vLo)
    (hvBand : vBand = vLo / 256)
    (hvShift : vShift = 2 ^ (vLo % 256))
    (hvMaskMod : vMaskMod = 2 ^ vCnt)
    (hSameBand : vLo / 256 = (vHi - 1) / 256)
    (hB : 0 < B)
    (hB4 : B4 = B ^ 4)
    (hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j)
    (hAllNodup : allTriples.Nodup)
    (hTriplesJ : ∀ t ∈ allTriples, t.2.2 < vCnt)
    (hMaxV : ∀ j < vCnt, (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ≤ maxVRowLen)
    (hSurjAndCard : ∀ j < vCnt,
      (allTriples.filter (fun t => decide (t.2.2 = j))).length =
        (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length ∧
      ∀ q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j)),
        ∃ t ∈ allTriples, t.2.2 = j ∧ avBST.getD 65537 t.2.1 = q.1 ∧ t.1 = q.2)
    (hZValid : ∀ b a, (zByBBST.getD .empty b).getD 0 a ≠ 0 →
      CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples a b
        ((zByBBST.getD .empty b).getD 0 a)) :
    ∀ (fuel uIdx : ℕ),
      verifyURangeDirect fuel uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen
        rowsPacked sepGByA powBBST zByBBST uIdx = true →
      TilePairChecks sepLByA sepRByA rowsPacked sepGByA uIdx uEnd vLo vHi
  | 0, uIdx, h => by
      rw [verifyURangeDirect_zero, nat_ble_eq_true] at h
      intro u hu1 hu2
      omega
  | fuel + 1, uIdx, h => by
      rw [verifyURangeDirect_succ] at h
      simp only [bcond_eq_ite, forceNat_eq] at h
      cases hDone : Nat.ble uEnd uIdx
      · rw [hDone] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        set bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
        set sliceMask := Nat.mod (Nat.div bandMask vShift) vMaskMod
        have hSliceBit : ∀ v, vLo ≤ v → v < vHi → sepBit sepGByA uIdx v = true →
            Nat.testBit sliceMask (v - vLo) = true := by
          intro v hvLo hvHi hSepG
          unfold sepBit at hSepG
          simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hSepG
          have hvBandEq : v / 256 = vBand := by
            have h1 : vLo / 256 ≤ v / 256 := Nat.div_le_div_right hvLo
            have h2 : v / 256 ≤ (vHi - 1) / 256 := Nat.div_le_div_right (by omega)
            omega
          dsimp only [sliceMask, bandMask]
          rw [nat_mod_eq, nat_div_eq, hvShift, hvMaskMod, hvCnt,
              sliceMask_testBit_eq hSameBand hvLo hvHi, ← hvBandEq]
          exact hSepG.2
        set isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
        cases hSkip : Bool.and (Bool.not isDiag) (Nat.beq sliceMask 0)
        · rw [hSkip] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          set row := unpackPairsFO (rowsPacked.getD 0 uIdx)
          set rowLen := lenList row 0
          cases hRowGuard : Bool.or (Bool.not (isStrictPairs row))
              (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B))
          · rw [hRowGuard] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
              nat_add_eq, nat_mul_eq] at hRowGuard
            rcases hRowGuard with ⟨_, hNoOverflow⟩
            have hRowLenEq : rowLen = row.length := by
              dsimp only [rowLen]; rw [lenList_eq, Nat.add_zero]
            cases hSum : sumRowZ zByBBST row 0 with
            | none => rw [hSum] at h; simp at h
            | some Yu =>
                rw [hSum] at h
                dsimp only at h
                rcases sumRowZ_spec zByBBST row 0 Yu hSum with ⟨hRowZNe, hYuSum⟩
                rw [Nat.zero_add] at hYuSum
                cases hFinal : Bool.and
                    (if isDiag = true then
                      Nat.beq (Nat.mod (Nat.div Yu (powBBST.getD 0 (Nat.sub uIdx vLo))) B) rowLen
                     else true)
                    (checkSliceMaskShift vCnt uIdx vLo B B4 0 Yu sliceMask)
                · rw [hFinal] at h; simp at h
                · rw [hFinal] at h
                  simp only [↓reduceIte, nat_add_eq] at h
                  simp only [Bool.and_eq_true] at hFinal
                  rcases hFinal with ⟨hDiagOk, hSepOk⟩
                  have hTail := verifyURangeDirect_sound hvCnt hvBand hvShift hvMaskMod
                    hSameBand hB hB4 hPowB hAllNodup hTriplesJ hMaxV hSurjAndCard hZValid
                    fuel (uIdx + 1) h
                  have hLanes0 := checkSliceMaskShift_sound uIdx vLo B B4 hB4 vCnt 0 Yu sliceMask hSepOk
                  classical
                  have hPValid : ∀ p ∈ row,
                      CompactZEntryValid sepLByA sepRByA avBST powBBST allTriples p.1 p.2
                        ((zByBBST.getD .empty p.2).getD 0 p.1) :=
                    fun p hp => hZValid p.2 p.1 (hRowZNe p hp)
                  let wtOf (p : ℕ × ℕ) : (ℕ × ℕ × ℕ) → ℕ :=
                    if hp : p ∈ row then Classical.choose (hPValid p hp) else fun _ => 0
                  have hWtSpec : ∀ p (hp : p ∈ row),
                      (∀ t ∈ allTriples, wtOf p t ≤ 1) ∧
                      (∀ t ∈ allTriples, wtOf p t = 0 →
                        sepBit sepLByA p.1 (avBST.getD 65537 t.2.1) = true ∨
                        sepBit sepRByA p.2 t.1 = true) ∧
                      (zByBBST.getD .empty p.2).getD 0 p.1 - 1 =
                        (allTriples.map (fun t => wtOf p t * powBBST.getD 0 t.2.2)).sum := by
                    intro p hp
                    have hEqWt : wtOf p = Classical.choose (hPValid p hp) := by
                      simp only [wtOf, hp, ↓reduceDIte]
                    rw [hEqWt]
                    exact Classical.choose_spec (hPValid p hp)
                  let F (p : ℕ × ℕ) (j : ℕ) : ℕ :=
                    ((allTriples.filter (fun t => decide (t.2.2 = j))).map (wtOf p)).sum
                  let C (j : ℕ) : ℕ := (row.map (fun p => F p j)).sum
                  have hYuBase : Yu = evalBase B ((List.range vCnt).map C) := by
                    rw [hYuSum, ← row_sum_evalBase B vCnt F row]
                    congr 1
                    apply List.map_congr_left
                    intro p hp
                    rw [(hWtSpec p hp).2.2]
                    exact triple_sum_eq_evalBase B vCnt powBBST hPowB (wtOf p) allTriples hTriplesJ
                  have hCLtB : ∀ x ∈ (List.range vCnt).map C, x < B := by
                    intro x hx
                    rcases List.mem_map.mp hx with ⟨j, hjMem, rfl⟩
                    have hj : j < vCnt := List.mem_range.mp hjMem
                    have hEachLe : ∀ p ∈ row, F p j ≤ maxVRowLen := by
                      intro p hp
                      calc F p j ≤ (allTriples.filter (fun t => decide (t.2.2 = j))).length :=
                            filter_wt_le_One_sum_le (wtOf p) _
                              (fun t ht => (hWtSpec p hp).1 t (List.mem_of_mem_filter ht))
                        _ = (unpackPairsFO (rowsPacked.getD 0 (vLo + j))).length :=
                            (hSurjAndCard j hj).1
                        _ ≤ maxVRowLen := hMaxV j hj
                    have hSumLe : C j ≤ (row.map (fun _ => maxVRowLen)).sum :=
                      list_sum_map_le (fun p => F p j) (fun _ => maxVRowLen) hEachLe
                    have hConstSum : (row.map (fun _ => maxVRowLen)).sum = row.length * maxVRowLen := by
                      simp
                    rw [hRowLenEq] at hNoOverflow
                    omega
                  have hLaneExact : ∀ j < vCnt, (Yu / B ^ j) % B = C j := by
                    intro j hj
                    rw [hYuBase, evalBase_div_pow_mod hB _ j hCLtB]
                    have hjL : j < ((List.range vCnt).map C).length := by simp [hj]
                    rw [list_getD_eq_getElem _ 0 hjL]
                    simp
                  intro u hu1 hu2
                  rcases Nat.eq_or_lt_of_le hu1 with rfl | huGt
                  · refine ⟨?_, ?_⟩
                    · intro v hvLo hvHi huv hSepG p hp q hq
                      have hpRow : p ∈ row := hp
                      have hj : v - vLo < vCnt := by omega
                      have hvEq : vLo + (v - vLo) = v := by omega
                      have hC0 : C (v - vLo) = 0 := by
                        rw [← hLaneExact (v - vLo) hj]
                        have hRes := hLanes0 (v - vLo) (by omega) (hSliceBit v hvLo hvHi hSepG)
                        exact hRes
                      rcases (hSurjAndCard (v - vLo) hj).2 q (by rwa [hvEq]) with
                        ⟨t, htAll, htj, htA, htB⟩
                      have hFp0 : F p (v - vLo) = 0 := by
                        have hle := list_mem_le_sum (List.mem_map_of_mem hpRow (f := fun x => F x (v - vLo)))
                        dsimp only [C] at hC0
                        omega
                      have htInFilt : t ∈ allTriples.filter (fun x => decide (x.2.2 = v - vLo)) :=
                        List.mem_filter.mpr ⟨htAll, by simp [htj]⟩
                      have hwt0 : wtOf p t = 0 := by
                        have hle := list_mem_le_sum (List.mem_map_of_mem htInFilt (f := wtOf p))
                        dsimp only [F] at hFp0
                        omega
                      rcases (hWtSpec p hpRow).2.1 t htAll hwt0 with hSepL | hSepR
                      · rw [htA] at hSepL; exact Or.inl hSepL
                      · rw [htB] at hSepR; exact Or.inr hSepR
                    · intro huVLo huVHi p hp q hq hpqNe
                      have hpRow : p ∈ row := hp
                      have hqRow : q ∈ row := hq
                      have hIsDiagT : isDiag = true := by
                        dsimp only [isDiag]
                        simp [Bool.and_eq_true]
                        omega
                      rw [hIsDiagT] at hDiagOk
                      simp only [↓reduceIte, nat_beq_eq_true, nat_mod_eq, nat_div_eq,
                        nat_sub_eq] at hDiagOk
                      let j0 := uIdx - vLo
                      have hj0 : j0 < vCnt := by omega
                      have huEq : vLo + j0 = uIdx := by omega
                      have hCj0 : C j0 = row.length := by
                        rw [← hRowLenEq, ← hDiagOk]
                        dsimp only [j0]
                        rw [hPowB (uIdx - vLo) hj0, hLaneExact (uIdx - vLo) hj0]
                      have hSelfTriple : ∀ r ∈ row,
                          ∃ tr ∈ allTriples.filter (fun x => decide (x.2.2 = j0)),
                            avBST.getD 65537 tr.2.1 = r.1 ∧ tr.1 = r.2 ∧ wtOf r tr = 1 := by
                        intro r hr
                        have hrUnp : r ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j0)) := by
                          rw [huEq]; exact hr
                        rcases (hSurjAndCard j0 hj0).2 r hrUnp with ⟨tr, htrAll, htrj, htrA, htrB⟩
                        have htrFilt : tr ∈ allTriples.filter (fun x => decide (x.2.2 = j0)) :=
                          List.mem_filter.mpr ⟨htrAll, by simp [htrj]⟩
                        have htrLe1 : wtOf r tr ≤ 1 := (hWtSpec r hr).1 tr htrAll
                        have htrNe0 : wtOf r tr ≠ 0 := by
                          intro h0
                          rcases (hWtSpec r hr).2.1 tr htrAll h0 with hSL | hSR
                          · rw [htrA, sepBit_irrefl] at hSL; simp at hSL
                          · rw [htrB, sepBit_irrefl] at hSR; simp at hSR
                        exact ⟨tr, htrFilt, htrA, htrB, by omega⟩
                      have hFGe1 : ∀ r ∈ row, 1 ≤ F r j0 := by
                        intro r hr
                        rcases hSelfTriple r hr with ⟨tr, htrFilt, _, _, htr1⟩
                        have hle := list_mem_le_sum (List.mem_map_of_mem htrFilt (f := wtOf r))
                        dsimp only [F]
                        omega
                      have hFEq1 : ∀ r ∈ row, 1 = F r j0 := by
                        refine list_forall_eq_of_le_of_sum_eq (fun _ => 1) (fun r => F r j0) hFGe1 ?_
                        have hOnesSum : (row.map (fun _ => 1)).sum = row.length := by simp
                        rw [hOnesSum]
                        exact hCj0.symm
                      rcases hSelfTriple p hpRow with ⟨tp, htpFilt, htpA, htpB, htp1⟩
                      have hqUnp : q ∈ unpackPairsFO (rowsPacked.getD 0 (vLo + j0)) := by
                        rw [huEq]; exact hqRow
                      rcases (hSurjAndCard j0 hj0).2 q hqUnp with ⟨tq, htqAll, htqj, htqA, htqB⟩
                      have htqFilt : tq ∈ allTriples.filter (fun x => decide (x.2.2 = j0)) :=
                        List.mem_filter.mpr ⟨htqAll, by simp [htqj]⟩
                      have htqNeTp : tq ≠ tp := by
                        intro hEqT
                        apply hpqNe
                        apply Prod.ext
                        · rw [← htpA, ← htqA, hEqT]
                        · rw [← htpB, ← htqB, hEqT]
                      have hwtq0 : wtOf p tq = 0 :=
                        nodup_sum_eq_one_other_zero (hAllNodup.filter _) htpFilt htp1
                          (hFEq1 p hpRow).symm tq htqFilt htqNeTp
                      rcases (hWtSpec p hpRow).2.1 tq htqAll hwtq0 with hSepL | hSepR
                      · rw [htqA] at hSepL; exact Or.inl hSepL
                      · rw [htqB] at hSepR; exact Or.inr hSepR
                  · exact hTail u huGt hu2
          · rw [hRowGuard] at h; simp at h
        · rw [hSkip] at h
          simp only [↓reduceIte, nat_add_eq] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_true] at hSkip
          rcases hSkip with ⟨hNotDiag, hSlice0⟩
          have hTail := verifyURangeDirect_sound hvCnt hvBand hvShift hvMaskMod
            hSameBand hB hB4 hPowB hAllNodup hTriplesJ hMaxV hSurjAndCard hZValid
            fuel (uIdx + 1) h
          intro u hu1 hu2
          rcases Nat.eq_or_lt_of_le hu1 with rfl | huGt
          · refine ⟨?_, ?_⟩
            · intro v hvLo hvHi _ hSepG
              exfalso
              have hBit := hSliceBit v hvLo hvHi hSepG
              rw [hSlice0] at hBit
              simp at hBit
            · intro huVLo huVHi
              exfalso
              have hDiagT : isDiag = true := by
                dsimp only [isDiag]
                simp [Bool.and_eq_true]
                omega
              rw [hDiagT] at hNotDiag
              simp at hNotDiag
          · exact hTail u huGt hu2
      · have hGe : uEnd ≤ uIdx := (nat_ble_eq_true _ _).mp hDone
        intro u hu1 hu2
        omega

theorem checkCompactTileAux_sound {p256 : BST ℕ}
    {sepLByA sepRByA sepGByA : BST (BST ℕ)} {rowsPacked : BST ℕ}
    {nG : ℕ} {t : CompactTileSpec}
    (hp256 : ∀ off < 256, p256.getD 1 off = 2 ^ off)
    (hOk : checkCompactTileAux p256 sepLByA sepRByA rowsPacked sepGByA nG t = true) :
    TilePairChecks sepLByA sepRByA rowsPacked sepGByA
      t.uLo (min (min nG (t.vLo + t.V)) (t.uLo + t.uCnt)) t.vLo (min nG (t.vLo + t.V)) := by
  unfold checkCompactTileAux at hOk
  simp only [bcond_eq_ite] at hOk
  set vHi := capRangeEnd nG t.vLo t.V
  set uEnd := capRangeEnd vHi t.uLo t.uCnt
  have hvHiEq : vHi = min nG (t.vLo + t.V) := capRangeEnd_eq_min nG t.vLo t.V
  have huEndEq : uEnd = min vHi (t.uLo + t.uCnt) := capRangeEnd_eq_min vHi t.uLo t.uCnt
  rw [← hvHiEq, ← huEndEq]
  cases hEmptyTile : Bool.or (Nat.ble vHi t.vLo) (Nat.ble uEnd t.uLo)
  · rw [hEmptyTile] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    simp only [Bool.or_eq_false_iff, nat_ble_eq_false] at hEmptyTile
    rcases hEmptyTile with ⟨hvLoLt, huLoLt⟩
    cases hBadParam : Bool.or (Bool.not (Nat.ble t.V 64))
        (Bool.or (Nat.beq t.wBits 0)
          (Bool.not (Nat.beq (Nat.div t.vLo 256) (Nat.div (Nat.sub vHi 1) 256))))
    · rw [hBadParam] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
        nat_beq_eq_false, nat_beq_eq_true, nat_div_eq, nat_sub_eq] at hBadParam
      rcases hBadParam with ⟨hV64, hwBitsNe0, hSameBand⟩
      simp only [forceNat_eq, seqBST_eq, seqList_eq, seqProd_eq] at hOk
      set vCnt := Nat.sub vHi t.vLo
      have hvCntDef : vCnt = vHi - t.vLo := rfl
      set vBand := Nat.div t.vLo 256
      set vShift := p256.getD 1 (Nat.mod t.vLo 256)
      set vMaskMod := Nat.pow 2 vCnt
      set B := Nat.pow 2 t.wBits
      set B4 := Nat.mul (Nat.mul B B) (Nat.mul B B)
      set bPowV := Nat.pow B t.V
      set X := Nat.pow 2 (Nat.add (Nat.mul t.V t.wBits) 18)
      set powBBST := buildPowBSTFast t.V B
      have hvShiftDef : vShift = 2 ^ (t.vLo % 256) :=
        hp256 (t.vLo % 256) (Nat.mod_lt t.vLo (by decide))
      have hBDef : B = 2 ^ t.wBits := rfl
      have hB4Def : B4 = B ^ 4 := by
        dsimp only [B4]
        simp only [nat_mul_eq]
        ring
      have hbPowVDef : bPowV = B ^ t.V := rfl
      have hXDef : X = 2 ^ (t.V * t.wBits + 18) := rfl
      have hBPos : 0 < B := by rw [hBDef]; positivity
      have hvCntLeV : vCnt ≤ t.V := by omega
      have hPowB : ∀ j < vCnt, powBBST.getD 0 j = B ^ j := by
        intro j hj
        have hjV : j < t.V := lt_of_lt_of_le hj hvCntLeV
        dsimp only [powBBST]
        rw [buildPowBSTFast_getD t.V B (by omega) 0 j]
        simp [hjV]
      cases hVR : BuildVRState.toOption
          (iterateBLoop (buildVRStep vCnt t.vLo rowsPacked) bLoop8 (.cont 0 0 0 [])) with
      | none => rw [hVR] at hOk; simp at hOk
      | some vrTriple =>
          rcases vrTriple with ⟨vRowsPairs, expectedVTerms, maxVRowLen⟩
          rw [hVR] at hOk
          dsimp only at hOk
          rcases buildVR_sound hVR with ⟨_, hvRowsEq, hvRowsStrict, hExpEq, hMaxV⟩
          cases hExp0 : Nat.beq expectedVTerms 0
          · rw [hExp0] at hOk
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            cases hXGuard : Bool.not (Nat.ble (Nat.add (Nat.mul expectedVTerms bPowV) 1) X)
            · rw [hXGuard] at hOk
              simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              simp only [Bool.not_eq_false', nat_ble_eq_true, nat_add_eq, nat_mul_eq] at hXGuard
              cases hAv : unpackU16With bLoop10 t.actAvPacked with
              | none => rw [hAv] at hOk; simp at hOk
              | some activeAv =>
                  rw [hAv] at hOk
                  dsimp only at hOk
                  set nCols := lenList activeAv 0
                  have hnColsEq : nCols = activeAv.length := by
                    dsimp only [nCols]; rw [lenList_eq, Nat.add_zero]
                  cases hAvBad : Bool.or (Nat.beq nCols 0)
                      (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0)))
                  · rw [hAvBad] at hOk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_beq_eq_false,
                      nat_ble_eq_true] at hAvBad
                    rcases hAvBad with ⟨hnColsNe0, hnCols8191, hAvStrict⟩
                    have hnColsPos : 0 < nCols := by omega
                    rcases hCBSpec : buildColBandsAndPowX X p256 activeAv with
                      ⟨colGroups, powXBST, xN, Xprev⟩
                    have hCB := buildColBandsAndPowX_sound (X := X) hp256
                      (by omega) (by omega : activeAv.length ≤ 16383)
                    rw [hCBSpec] at hCB hOk
                    dsimp only at hCB hOk
                    rcases hCB with ⟨hColEval, hPowX, hxNEq, hXprevEq⟩
                    set avBST := bstOfSortedFast (numberList activeAv 0 [])
                    set vRowsBST := bstOfSortedFast vRowsPairs
                    have havGet : ∀ k, avBST.getD 65537 k = activeAv.getD k 65537 :=
                      fun k => numberList_bstFast_getD (by omega) k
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
                    have hvRowsGet : ∀ j < vCnt,
                        vRowsBST.getD [] j = unpackPairsFO (rowsPacked.getD 0 (t.vLo + j)) := by
                      intro j hj
                      dsimp only [vRowsBST]
                      have hvPairSort : vRowsPairs.Pairwise (fun p q => p.1 < q.1) := by
                        rw [hvRowsEq, List.pairwise_map]; exact List.pairwise_lt_range
                      have hvPairLen : vRowsPairs.length ≤ 16383 := by
                        rw [hvRowsEq, List.length_map, List.length_range]; omega
                      rw [bstOfSortedFast_getD vRowsPairs hvPairSort hvPairLen [] j]
                      apply assocGetD_eq_of_mem hvPairSort
                      rw [hvRowsEq]
                      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
                    cases hBvGuard : Bool.not (Nat.ble (lenList t.bvGroups 0) 8191)
                    · rw [hBvGuard] at hOk
                      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                      cases hWG : buildWGroups bLoop11 nCols vCnt p256 avBST powBBST powXBST
                          vRowsBST t.bvGroups 0 0 [] with
                      | none => rw [hWG] at hOk; simp at hOk
                      | some wgPair =>
                          rcases wgPair with ⟨wGroups, verifiedVTerms⟩
                          rw [hWG] at hOk
                          dsimp only at hOk
                          rcases buildWGroups_sound hp256 (by rwa [hnColsEq]) hWG with
                            ⟨allTriples, hTriplesPair, hTriplesMem, hVerEq, hWGroupsEval⟩
                          cases hVerBad : Bool.not (Nat.beq verifiedVTerms expectedVTerms)
                          · rw [hVerBad] at hOk
                            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                            have hVerExpEq : verifiedVTerms = expectedVTerms := by
                              simpa using hVerBad
                            cases hAu : unpackU16With bLoop13 t.auPacked with
                            | none => rw [hAu] at hOk; simp at hOk
                            | some auList =>
                                rw [hAu] at hOk
                                dsimp only at hOk
                                cases hAuBad : Bool.or (Bool.not (isStrictAsc auList 0))
                                    (Bool.not (Nat.ble (lenList auList 0) 8191))
                                · rw [hAuBad] at hOk
                                  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
                                    nat_ble_eq_true, lenList_eq, Nat.add_zero] at hAuBad
                                  rcases hAuBad with ⟨hAuStrict, hAuLen⟩
                                  set preLBST := buildPreLFromAuList colGroups sepLByA auList []
                                  have hPreL : ∀ a, preLBST.getD 0 a ≠ 0 →
                                      preLBST.getD 0 a - 1 =
                                        evalBase X ((activeAv.reverse).map
                                          (fun a1 => if sepBit sepLByA a a1 then 0 else 1)) := by
                                    intro a haNe
                                    rw [buildPreLFromAuList_sound hAuStrict (by omega) a haNe,
                                        hColEval sepLByA a]
                                  cases hBuBad : Bool.not (Nat.ble (lenList t.buGroups 0) 8191)
                                  · rw [hBuBad] at hOk
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                                    simp only [Bool.not_eq_false', nat_ble_eq_true,
                                      lenList_eq, Nat.add_zero] at hBuBad
                                    set Z := Nat.mul xN xN
                                    have hZ : Z = X ^ nCols * X ^ nCols := by
                                      dsimp only [Z]; rw [nat_mul_eq, hxNEq, hnColsEq]
                                    have hX2 : 2 ≤ X := by
                                      rw [hXDef]
                                      have : 2 ^ 1 ≤ 2 ^ (t.V * t.wBits + 18) :=
                                        Nat.pow_le_pow_right (by decide) (by omega)
                                      simpa using this
                                    have hSumLtX :
                                        (allTriples.map (fun tr => powBBST.getD 0 tr.2.2)).sum < X := by
                                      have hTermLe : ∀ tr ∈ allTriples,
                                          powBBST.getD 0 tr.2.2 ≤ bPowV := by
                                        intro tr htr
                                        have htj : tr.2.2 < vCnt := (hTriplesMem tr htr).2.1
                                        rw [hPowB tr.2.2 htj, hbPowVDef]
                                        exact Nat.pow_le_pow_right hBPos (by omega)
                                      have hLe1 := list_sum_map_le
                                        (fun tr : ℕ × ℕ × ℕ => powBBST.getD 0 tr.2.2)
                                        (fun _ => bPowV) hTermLe
                                      have hConst : (allTriples.map (fun _ => bPowV)).sum =
                                          allTriples.length * bPowV := by simp
                                      rw [hConst, ← hVerEq, hVerExpEq] at hLe1
                                      omega
                                    cases hEvalBu : evalAllBuBanded bLoop13 bLoop10 Xprev X Z
                                        wGroups sepRByA preLBST t.buGroups 0 [] with
                                    | none => rw [hEvalBu] at hOk; simp at hOk
                                    | some zByBBST =>
                                        rw [hEvalBu] at hOk
                                        dsimp only at hOk
                                        have hZValid := evalAllBuBanded_sound hX2 hnColsEq hnColsPos
                                          (by rw [hXprevEq, hnColsEq]) hZ havGet
                                          (fun tr htr => (hTriplesMem tr htr).1) hSumLtX hPreL
                                          (hWGroupsEval sepRByA) (by omega) hEvalBu
                                        have hAllNodup : allTriples.Nodup := by
                                          rw [List.Nodup]
                                          exact hTriplesPair.imp (fun {x y} hxy hEq => by
                                            subst hEq
                                            rcases hxy with h | ⟨_, h⟩ <;> omega)
                                        have hSurjAndCard := allTriples_surj_and_card hTriplesPair
                                          hTriplesMem havInj hvRowsGet hvRowsStrict
                                          (by rw [← hVerEq, hVerExpEq, hExpEq])
                                        exact verifyURangeDirect_sound rfl rfl hvShiftDef rfl
                                          hSameBand hBPos hB4Def hPowB hAllNodup
                                          (fun tr htr => (hTriplesMem tr htr).2.1) hMaxV
                                          hSurjAndCard hZValid (Nat.sub uEnd t.uLo) t.uLo hOk
                                  · rw [hBuBad] at hOk; simp at hOk
                                · rw [hAuBad] at hOk; simp at hOk
                          · rw [hVerBad] at hOk; simp at hOk
                    · rw [hBvGuard] at hOk; simp at hOk
                  · rw [hAvBad] at hOk; simp at hOk
            · rw [hXGuard] at hOk; simp at hOk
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
    · rw [hBadParam] at hOk; simp at hOk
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
      bcond (checkCompactTileAux pow256LitBST sepLByA sepRByA rowsPacked sepGByA nG t)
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
      cases hHd : checkCompactTileAux pow256LitBST sepLByA sepRByA rowsPacked sepGByA nG hd
      · rw [hHd] at hBatch; simp [bcond_eq_ite] at hBatch
      · rw [hHd] at hBatch
        simp only [bcond_eq_ite, ↓reduceIte] at hBatch
        rw [compactTileSpecRects_cons]
        intro rect hMem
        rcases List.mem_cons.mp hMem with rfl | htl
        · exact checkCompactTileAux_sound pow256LitBST_spec hHd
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
