import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Column-Loop Splitting Helpers for Low-RSS `decide +kernel` Certificates

Splits `bsMonomConvColsLoop` (`80 = 16 × 5` or `56 = 14 × 4` columns) across separate
top-level `private theorem` declarations inside each shard file so Lean's C++ kernel
frees `m_whnf_cache` after every 14–16 columns (< 4 GiB Peak RSS per file), without
modifying `BitK2SurrogateFast.lean`. -/

def bBSIntEq (a b : BSInt) : Bool :=
  match a, b with
  | .pos x, .pos y => Nat.beq x y
  | .neg x, .neg y => Nat.beq x y
  | _, _ => false

theorem eq_of_bBSIntEq {a b : BSInt} (h : bBSIntEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [bBSIntEq] at h <;> subst h <;> rfl

def bBSListEq (xs0 ys0 : List BSInt) : Bool :=
  @List.rec BSInt (fun _ => List BSInt → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys =>
      match ys with
      | [] => false
      | y :: ys' => bBSIntEq x y && ih ys')
    xs0 ys0

theorem eq_of_bBSListEq {xs : List BSInt} :
    ∀ {ys : List BSInt}, bBSListEq xs ys = true → xs = ys := by
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => simp [bBSListEq] at h
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp [bBSListEq] at h
      | cons y ys' =>
          dsimp [bBSListEq] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bBSIntEq h.1, ih h.2]

def bBSMatEq (A0 B0 : List (List BSInt)) : Bool :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Bool)
    (fun B => match B with | [] => true | _ :: _ => false)
    (fun r _ ih B =>
      match B with
      | [] => false
      | s :: ss => bBSListEq r s && ih ss)
    A0 B0

theorem eq_of_bBSMatEq {A : List (List BSInt)} :
    ∀ {B : List (List BSInt)}, bBSMatEq A B = true → A = B := by
  induction A with
  | nil =>
      intro B h
      cases B with
      | nil => rfl
      | cons _ _ => simp [bBSMatEq] at h
  | cons r rs ih =>
      intro B h
      cases B with
      | nil => simp [bBSMatEq] at h
      | cons s ss =>
          dsimp [bBSMatEq] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bBSListEq h.1, ih h.2]

def bBSTube2DEq (got exp : List (List BSInt) × Nat) : Bool :=
  bBSMatEq got.1 exp.1 && Nat.beq got.2 exp.2

theorem eq_of_bBSTube2DEq {got exp : List (List BSInt) × Nat}
    (h : bBSTube2DEq got exp = true) : got = exp := by
  rcases got with ⟨m1, e1⟩; rcases exp with ⟨m2, e2⟩
  simp only [bBSTube2DEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eq_of_bBSMatEq h.1, h.2]

def bsDropCols (k0 : Nat) (items0 : List (BSMonomPM × List (List BSInt))) :
    List (BSMonomPM × List (List BSInt)) :=
  @Nat.rec (fun _ => List (BSMonomPM × List (List BSInt)) → List (BSMonomPM × List (List BSInt)))
    (fun items => items)
    (fun _ ih items => ih (bsPeelMonomCols items [] []).2)
    k0 items0

private theorem bsDropCols_add (a b : Nat) (items : List (BSMonomPM × List (List BSInt))) :
    bsDropCols (a + b) items = bsDropCols a (bsDropCols b items) := by
  induction b generalizing items with
  | zero => rfl
  | succ b ih =>
      change bsDropCols (a + b) (bsPeelMonomCols items [] []).2 =
        bsDropCols a (bsDropCols b (bsPeelMonomCols items [] []).2)
      exact ih _

private theorem bsRevPlain_eq_rev_append {α : Type} (xs acc : List α) :
    bsRevPlain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      change bsRevPlain xs (x :: acc) = (x :: xs).reverse ++ acc
      rw [ih, List.reverse_cons, List.append_assoc]
      rfl

private theorem bsAppendPlain_eq_append {α : Type} (xs ys : List α) :
    bsAppendPlain xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change x :: bsAppendPlain xs ys = x :: (xs ++ ys)
      rw [ih]

theorem bsMonomConvColsLoop_acc (ctx : BSMonomFastCtx) (nRowsOut rem : Nat)
    (pmMts : List (BSMonomPM × List (List BSInt)))
    (accCols : List (List BSInt)) (eAcc : Nat) :
    bsMonomConvColsLoop ctx nRowsOut rem pmMts accCols eAcc =
      (accCols.reverse ++ (bsMonomConvColsLoop ctx nRowsOut rem pmMts [] 0).1,
       eAcc + (bsMonomConvColsLoop ctx nRowsOut rem pmMts [] 0).2) := by
  induction rem generalizing pmMts accCols eAcc with
  | zero =>
      change (bsRevPlain accCols [], eAcc) =
        (accCols.reverse ++ bsRevPlain [] [], eAcc + 0)
      rw [bsRevPlain_eq_rev_append, bsRevPlain_eq_rev_append]
      simp
  | succ rem ih =>
      have hStep : ∀ pm ac ea,
          bsMonomConvColsLoop ctx nRowsOut (rem + 1) pm ac ea =
            match bsPeelMonomCols pm [] [] with
            | (pairs, nextPm) =>
                match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
                | (cCol, eCol) =>
                    bsMonomConvColsLoop ctx nRowsOut rem nextPm
                      (bsNormList (bsPadTake nRowsOut cCol) :: ac) (ea + eCol) := by
        intro pm ac ea
        change
          (match bsPeelMonomCols pm [] [] with
           | (pairs, nextPm) =>
               match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
               | (cCol, eCol) =>
                   let cCol' := bsNormList (bsPadTake nRowsOut cCol)
                   match bsForceNatOpt (Nat.add ea eCol) with
                   | some eAcc' => bsMonomConvColsLoop ctx nRowsOut rem nextPm (cCol' :: ac) eAcc'
                   | none => ([], 0)) = _
        rcases bsPeelMonomCols pm [] [] with ⟨pairs, nextPm⟩
        rcases bsApplyMonomSumFast ctx 1 nRowsOut pairs with ⟨cCol, eCol⟩
        simp only [bsForceNatOpt_eq, Nat.add_eq]
      rw [hStep pmMts accCols eAcc, hStep pmMts [] 0]
      cases hPeel : bsPeelMonomCols pmMts [] [] with
      | mk pairs nextPm =>
        dsimp only
        cases hApp : bsApplyMonomSumFast ctx 1 nRowsOut pairs with
        | mk cCol eCol =>
          dsimp only
          rw [Nat.zero_add, ih nextPm _ (eAcc + eCol), ih nextPm [_] eCol]
          simp [List.reverse_cons, List.append_assoc, Nat.add_assoc]

theorem bsMonomConvColsLoop_add (ctx : BSMonomFastCtx) (nRowsOut a b : Nat)
    (pmMts : List (BSMonomPM × List (List BSInt))) :
    bsMonomConvColsLoop ctx nRowsOut (a + b) pmMts [] 0 =
      ((bsMonomConvColsLoop ctx nRowsOut b pmMts [] 0).1 ++
       (bsMonomConvColsLoop ctx nRowsOut a (bsDropCols b pmMts) [] 0).1,
       (bsMonomConvColsLoop ctx nRowsOut b pmMts [] 0).2 +
       (bsMonomConvColsLoop ctx nRowsOut a (bsDropCols b pmMts) [] 0).2) := by
  induction b generalizing pmMts with
  | zero =>
      change bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0 =
        ([] ++ (bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0).1,
         0 + (bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0).2)
      simp
  | succ b ih =>
      have hStep : ∀ k,
          bsMonomConvColsLoop ctx nRowsOut (k + 1) pmMts [] 0 =
            match bsPeelMonomCols pmMts [] [] with
            | (pairs, nextPm) =>
                match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
                | (cCol, eCol) =>
                    bsMonomConvColsLoop ctx nRowsOut k nextPm
                      [bsNormList (bsPadTake nRowsOut cCol)] eCol := by
        intro k
        change
          (match bsPeelMonomCols pmMts [] [] with
           | (pairs, nextPm) =>
               match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
               | (cCol, eCol) =>
                   let cCol' := bsNormList (bsPadTake nRowsOut cCol)
                   match bsForceNatOpt (Nat.add 0 eCol) with
                   | some eAcc' => bsMonomConvColsLoop ctx nRowsOut k nextPm [cCol'] eAcc'
                   | none => ([], 0)) = _
        rcases bsPeelMonomCols pmMts [] [] with ⟨pairs, nextPm⟩
        rcases bsApplyMonomSumFast ctx 1 nRowsOut pairs with ⟨cCol, eCol⟩
        simp only [bsForceNatOpt_eq, Nat.add_eq, Nat.zero_add]
      change bsMonomConvColsLoop ctx nRowsOut ((a + b) + 1) pmMts [] 0 = _
      rw [hStep (a + b), hStep b]
      have hDrop : bsDropCols (b + 1) pmMts = bsDropCols b (bsPeelMonomCols pmMts [] []).2 := rfl
      rw [hDrop]
      cases hPeel : bsPeelMonomCols pmMts [] [] with
      | mk pairs nextPm =>
        dsimp only
        cases hApp : bsApplyMonomSumFast ctx 1 nRowsOut pairs with
        | mk cCol eCol =>
          dsimp only
          rw [bsMonomConvColsLoop_acc ctx nRowsOut (a + b) nextPm _ eCol,
              bsMonomConvColsLoop_acc ctx nRowsOut b nextPm _ eCol,
              ih nextPm]
          simp [Nat.add_assoc]

theorem bsApplyMonomConvColsBatched_split5 (ctx : BSMonomFastCtx) (nRowsIn nRowsOut : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (c0 c1 c2 c3 c4 : List (List BSInt)) (de0 de1 de2 de3 de4 : Nat)
    (h0 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 0  (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c0, de0))
    (h1 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 16 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c1, de1))
    (h2 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 32 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c2, de2))
    (h3 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 48 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c3, de3))
    (h4 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 64 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c4, de4)) :
    bsApplyMonomConvColsBatched ctx nRowsIn 80 nRowsOut 10 items =
      let eBase := (bsPrepMonomConvCols nRowsIn 80 items 0 []).1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 (bsAppendPlain c3 c4)))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4))))
      fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 nRowsOut cols, eTot)) ([], 0) fun r => r := by
  unfold bsApplyMonomConvColsBatched
  rcases hPrep : bsPrepMonomConvCols nRowsIn 80 items 0 [] with ⟨eBase, pmMts⟩
  rw [hPrep] at h0 h1 h2 h3 h4
  dsimp only at h0 h1 h2 h3 h4 ⊢
  rw [bsMonomConvColsLoop_acc ctx nRowsOut 80 pmMts [] eBase]
  have h80 : (80 : Nat) = ((((16 + 16) + 16) + 16) + 16) := rfl
  rw [h80,
      bsMonomConvColsLoop_add ctx nRowsOut (((16 + 16) + 16) + 16) 16 pmMts,
      bsMonomConvColsLoop_add ctx nRowsOut ((16 + 16) + 16) 16 (bsDropCols 16 pmMts),
      bsMonomConvColsLoop_add ctx nRowsOut (16 + 16) 16 (bsDropCols 16 (bsDropCols 16 pmMts)),
      bsMonomConvColsLoop_add ctx nRowsOut 16 16 (bsDropCols 16 (bsDropCols 16 (bsDropCols 16 pmMts)))]
  simp only [← bsDropCols_add] at *
  rw [show (16 + 16 : Nat) = 32 from rfl,
      show (16 + 32 : Nat) = 48 from rfl,
      show (16 + 48 : Nat) = 64 from rfl]
  have hDrop0 : bsDropCols 0 pmMts = pmMts := rfl
  rw [hDrop0] at h0
  rw [h0, h1, h2, h3, h4]
  dsimp only
  simp only [bsAppendPlain_eq_append, List.reverse_nil, List.nil_append, Nat.add_eq]

theorem bsApplyMonomConvColsBatched_split4_56 (ctx : BSMonomFastCtx) (nRowsIn nRowsOut : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (c0 c1 c2 c3 : List (List BSInt)) (de0 de1 de2 de3 : Nat)
    (h0 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 0  (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c0, de0))
    (h1 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 14 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c1, de1))
    (h2 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 28 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c2, de2))
    (h3 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 42 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c3, de3)) :
    bsApplyMonomConvColsBatched ctx nRowsIn 56 nRowsOut 10 items =
      let eBase := (bsPrepMonomConvCols nRowsIn 56 items 0 []).1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 c3))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 de3)))
      fOptBind (bsForceTube2DOpt (bsMat2DTranspose 56 nRowsOut cols, eTot)) ([], 0) fun r => r := by
  unfold bsApplyMonomConvColsBatched
  rcases hPrep : bsPrepMonomConvCols nRowsIn 56 items 0 [] with ⟨eBase, pmMts⟩
  rw [hPrep] at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3 ⊢
  rw [bsMonomConvColsLoop_acc ctx nRowsOut 56 pmMts [] eBase]
  have h56 : (56 : Nat) = (((14 + 14) + 14) + 14) := rfl
  rw [h56,
      bsMonomConvColsLoop_add ctx nRowsOut ((14 + 14) + 14) 14 pmMts,
      bsMonomConvColsLoop_add ctx nRowsOut (14 + 14) 14 (bsDropCols 14 pmMts),
      bsMonomConvColsLoop_add ctx nRowsOut 14 14 (bsDropCols 14 (bsDropCols 14 pmMts))]
  simp only [← bsDropCols_add] at *
  rw [show (14 + 14 : Nat) = 28 from rfl,
      show (14 + 28 : Nat) = 42 from rfl]
  have hDrop0 : bsDropCols 0 pmMts = pmMts := rfl
  rw [hDrop0] at h0
  rw [h0, h1, h2, h3]
  dsimp only
  simp only [bsAppendPlain_eq_append, List.reverse_nil, List.nil_append, Nat.add_eq]

/-! ### Stage-Specific Split Checkers (`BCx`, `C2`, `E1L2G`, `E1L3`) -/

private theorem fOptBind_map {α β γ : Type} (g : β → γ) (opt : Option α) (d : β) (k : α → β) :
    g (fOptBind opt d k) = fOptBind opt (g d) (fun a => g (k a)) := by
  cases opt <;> rfl

private theorem bsWithSplit112_map {α β : Type} (g : α → β) (k : BSSplit208 → α) :
    g (bsWithSplit112 k) = bsWithSplit112 (fun s => g (k s)) :=
  fOptBind_map g (bsMkSplitPowCapOpt bsP2_112 256) (k (BSSplit208.mk 1 1 0 0)) k

def bsExpCols (nRowsOut nCols2D cOff cLen : Nat) (expM : List (List Int)) : List (List BSInt) :=
  bsSlice cOff cLen (bsNormMat (bsMat2DTranspose nRowsOut nCols2D (bsMatOfInt expM)))

def bsCheckConv80Slice (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 80 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 80 16 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 80 80 cOff 16 expM, expDe)

def bsCheckConv80Join (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat) : Bool :=
  match prep with
  | none => false
  | some (_, items) =>
      let eBase := (bsPrepMonomConvCols 56 80 items 0 []).1
      let c0 := bsExpCols 80 80 0  16 exp.1
      let c1 := bsExpCols 80 80 16 16 exp.1
      let c2 := bsExpCols 80 80 32 16 exp.1
      let c3 := bsExpCols 80 80 48 16 exp.1
      let c4 := bsExpCols 80 80 64 16 exp.1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 (bsAppendPlain c3 c4)))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4))))
      let out := bsTube2DToInt (fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 80 cols, eTot)) ([], 0) fun r => r)
      bTube2DEq out exp

theorem cert_conv80_of_slices
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice prep 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice prep 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice prep 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice prep 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice prep 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join prep exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq
      (fOptBind prep ([], 0) fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
      exp = true := by
  cases prep with
  | none => simp [bsCheckConv80Slice] at hs0
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [fOptBind]
      dsimp [bsCheckConv80Slice] at hs0 hs1 hs2 hs3 hs4
      dsimp [bsCheckConv80Join] at hj
      rw [bsApplyMonomConvColsBatched_split5 ctx 56 80 items _ _ _ _ _ de0 de1 de2 de3 de4
            (eq_of_bBSTube2DEq hs0) (eq_of_bBSTube2DEq hs1) (eq_of_bBSTube2DEq hs2)
            (eq_of_bBSTube2DEq hs3) (eq_of_bBSTube2DEq hs4)]
      exact hj

def bsCheckConv56Slice (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 56 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 56 14 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 56 56 cOff 14 expM, expDe)

def bsCheckConv56Join (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat) : Bool :=
  match prep with
  | none => false
  | some (_, items) =>
      let eBase := (bsPrepMonomConvCols 56 56 items 0 []).1
      let c0 := bsExpCols 56 56 0  14 exp.1
      let c1 := bsExpCols 56 56 14 14 exp.1
      let c2 := bsExpCols 56 56 28 14 exp.1
      let c3 := bsExpCols 56 56 42 14 exp.1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 c3))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 de3)))
      let out := bsTube2DToInt (fOptBind (bsForceTube2DOpt (bsMat2DTranspose 56 56 cols, eTot)) ([], 0) fun r => r)
      bTube2DEq out exp

theorem cert_conv56_of_slices
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice prep 0  exp.1 de0 = true)
    (hs1 : bsCheckConv56Slice prep 14 exp.1 de1 = true)
    (hs2 : bsCheckConv56Slice prep 28 exp.1 de2 = true)
    (hs3 : bsCheckConv56Slice prep 42 exp.1 de3 = true)
    (hj  : bsCheckConv56Join prep exp de0 de1 de2 de3 = true) :
    bTube2DEq
      (fOptBind prep ([], 0) fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2))
      exp = true := by
  cases prep with
  | none => simp [bsCheckConv56Slice] at hs0
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [fOptBind]
      dsimp [bsCheckConv56Slice] at hs0 hs1 hs2 hs3
      dsimp [bsCheckConv56Join] at hj
      rw [bsApplyMonomConvColsBatched_split4_56 ctx 56 56 items _ _ _ _ de0 de1 de2 de3
            (eq_of_bBSTube2DEq hs0) (eq_of_bBSTube2DEq hs1)
            (eq_of_bBSTube2DEq hs2) (eq_of_bBSTube2DEq hs3)]
      exact hj

def bsPrepBCx (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let seSub := bsSlice off len seC2aUvs
  if seSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
    | (_, vE56Sub) =>
        let vBp104 := bsExtractV88 104 sbpC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
        bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
        bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
        let t2dCxSub := bsMap2D (fun ueK =>
          let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
          bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []
        some (mctx56, bsZipMonomPMs pmVE56 t2dCxSub [])

private theorem bsBindOpt_map {α β γ : Type} (g : β → γ) (opt : Option α) (k : Option α → β) :
    g (bsBindOpt opt k) = bsBindOpt opt (fun a => g (k a)) := by
  cases opt <;> rfl

private theorem bsWithSpine_map {α β γ : Type} (g : β → γ) (xs : List α) (k : List α → β) :
    g (bsWithSpine xs k) = bsWithSpine xs (fun ys => g (k ys)) := by
  cases xs <;> rfl

private theorem bsWithSplit112_congr {α : Type} {f1 f2 : BSSplit208 → α}
    (h : ∀ s, f1 s = f2 s) : bsWithSplit112 f1 = bsWithSplit112 f2 :=
  congrArg bsWithSplit112 (funext h)

private theorem bsBindOpt_congr {α β : Type} (opt : Option α) {f1 f2 : Option α → β}
    (h : ∀ a, f1 a = f2 a) : bsBindOpt opt f1 = bsBindOpt opt f2 :=
  congrArg (bsBindOpt opt) (funext h)

private theorem bsWithSpine_congr {α β : Type} (xs : List α) {f1 f2 : List α → β}
    (h : ∀ ys, f1 ys = f2 ys) : bsWithSpine xs f1 = bsWithSpine xs f2 :=
  congrArg (bsWithSpine xs) (funext h)

private theorem fOptBind_congr {α β : Type} (opt : Option α) (d : β) {f1 f2 : α → β}
    (h : ∀ a, f1 a = f2 a) : fOptBind opt d f1 = fOptBind opt d f2 :=
  congrArg (fOptBind opt d) (funext h)

private theorem ite_false_eq_true {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

theorem fStageBCxChunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    fStageBCxChunk isCL off len sbpC2aUvs seC2aUvs =
      fOptBind (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2)) := by
  unfold fStageBCxChunk bsPrepBCx
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
  change (if (bsSlice off len seC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len seC2aUvs).isEmpty then none else _)
  cases (bsSlice off len seC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro hsCtx104
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUE
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pvBp104
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zBp
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageBCxChunk_split5 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageBCxChunk isCL off len sbpC2aUvs seC2aUvs) exp = true := by
  rw [fStageBCxChunk_eq_prep]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsPrepC2 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        let vEp104 := bsExtractV88 104 sepC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
        bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
        bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
        let w2Sub := bsMap1D (fun ubpK =>
          bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
        fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) none fun ttA =>
        let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
        bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
        let t2dCtCols := bsMap2D (fun w2 =>
          match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
          | (mHs, eHs) =>
              let mHsT := bsMat2DTranspose 56 80 mHs
              match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
              | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []
        some (mctx56, bsZipMonomPMs pmNegVBp t2dCtCols [])

theorem fStageC2Chunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    fStageC2Chunk isCL off len sbpC2aUvs sepC2aUvs =
      fOptBind (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2)) := by
  unfold fStageC2Chunk bsPrepC2
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro hsCtx104
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUEp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pvEp104
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zEp
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro ttA
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageC2Chunk_split5 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageC2Chunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  rw [fStageC2Chunk_eq_prep]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsPrepE1L2G (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let cMaxNum  : Nat   := if isCL then 96 else 48
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT cMaxNum 125)) none fun trCm =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vEp56) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        match bsL2D1OuterLoop5644 intCmNum trCm (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] [] with
        | (t2dL2Sub, gIISub) =>
            let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
            some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub)

theorem fStageE1L2GChunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs =
      fOptBind (bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs) (([], 0), ([], 0))
        (fun p => (bsTube2DToInt (bsApplyMonomConvColsBatched p.1.1 56 56 56 10 p.1.2), p.2)) := by
  unfold fStageE1L2GChunk bsPrepE1L2G
  let runOpt : Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)) →
      (List (List Int) × Nat) × (List Int × Nat) :=
    fun o => fOptBind o (([], 0), ([], 0))
      (fun p => (bsTube2DToInt (bsApplyMonomConvColsBatched p.1.1 56 56 56 10 p.1.2), p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then (([], 0), ([], 0)) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro trCm
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

def bsCheckE1L2GJoin (prep : Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat) : Bool :=
  bsCheckConv56Join (prep.map Prod.fst) exp.1 de0 de1 de2 de3 &&
  match prep with
  | none => false
  | some (_, conv1D) => bTube1DEq conv1D exp.2

theorem cert_fStageE1L2GChunk_split4 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 0  exp.1.1 de0 = true)
    (hs1 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 14 exp.1.1 de1 = true)
    (hs2 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 28 exp.1.1 de2 = true)
    (hs3 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 42 exp.1.1 de3 = true)
    (hj  : bsCheckE1L2GJoin   (bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs) exp de0 de1 de2 de3 = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  rw [fStageE1L2GChunk_eq_prep]
  unfold bsCheckE1L2GJoin at hj
  rw [Bool.and_eq_true] at hj
  have h2d := cert_conv56_of_slices ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst)
    exp.1 de0 de1 de2 de3 hs0 hs1 hs2 hs3 hj.1
  cases hP : bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs with
  | none => rw [hP] at hj; simp at hj
  | some p =>
      rcases p with ⟨⟨ctx, items⟩, conv1D⟩
      rw [hP] at h2d hj
      dsimp only [Option.map, fOptBind] at h2d hj ⊢
      unfold bTube2D1DEq
      dsimp only
      rw [h2d, hj.2]
      rfl

def bsPrepE1L3 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vE56) =>
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
        bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        let t2dL3Sub := bsMap2D (fun u1K =>
          let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
            (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
            (fun (u2L, v2L56) _ ih =>
              let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
              let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
              bsPushPair1D v2L56 myI ih)
            zE
          bsOuterSum2D 56 56 pairsL3) pUBp []
        some (mctx56, bsZipMonomPMs pmVBp t2dL3Sub [])

theorem fStageE1L3Chunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs =
      fOptBind (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2)) := by
  unfold fStageE1L3Chunk bsPrepE1L3
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUE
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zE
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageE1L3Chunk_split4 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 14 exp.1 de1 = true)
    (hs2 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 28 exp.1 de2 = true)
    (hs3 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 42 exp.1 de3 = true)
    (hj  : bsCheckConv56Join  (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) exp de0 de1 de2 de3 = true) :
    bTube2DEq (fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs) exp = true := by
  rw [fStageE1L3Chunk_eq_prep]
  exact cert_conv56_of_slices _ exp de0 de1 de2 de3 hs0 hs1 hs2 hs3 hj

end

end TruthMines.UnconditionalPrimeGaps
