import TruthMines.LebesgueUniversalCovering.KernelTypes

/-!
# Compositional Kernel Reduction Helpers for Large Branch-and-Bound Certificate Trees

This module provides compact constructor abbreviations and compositional Boolean cut lemmas
(`certNode_splitVar_cut`, `certNode_splitPlane_cut`, `pairJob_intro`) allowing large certificate
trees to be verified in `O(N)` kernel time via `≤ 300`-node `decide` subtrees without raising
`maxHeartbeats` or using `native_decide`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

def qmk (a b : ℤ) : ℚ := Rat.divInt a b
abbrev rhp (nx ny rhs : ℚ) : RatHalfPlane := ⟨nx, ny, rhs⟩
abbrev seg5 (v : Fin 5) (x y dx dy : ℤ) : SegSpec := ⟨v, x, y, dx, dy⟩
abbrev rwD (m k : Fin 8) (ux uy N : ℤ) : RuleWitness := .pairDiam m k ux uy N
abbrev rwB (idx : Nat) (m : Fin 8) : RuleWitness := .basePlane idx m
abbrev rwA (idx : Nat) (m : Fin 8) : RuleWitness := .activePlane idx m
abbrev psD (m : Fin 8) (ux uy N : ℤ) : PlaneSource := .disk m ux uy N
abbrev psB (idx : Nat) : PlaneSource := .base idx
abbrev psA (idx : Nat) : PlaneSource := .active idx
abbrev swD (m : Fin 8) : SupportWitness := .directDisk m
abbrev swC (a b : PlaneSource) : SupportWitness := .polarCone a b
abbrev hw6 (w0 w1 w2 w3 w4 w5 : SupportWitness) : HexWits := ⟨w0, w1, w2, w3, w4, w5⟩
abbrev scc (ch sh : Fin 4) (wx wy : SupportWitness) : SideCodeCert := ⟨ch, sh, wx, wy⟩
abbrev bcNo (y : ℤ) (hw : HexWits) : BracketCell := ⟨y, hw, .noRoot⟩
abbrev bcPl (y : ℤ) (hw : HexWits) (m : Fin 12) (cs : List SideCodeCert) : BracketCell := ⟨y, hw, .placed m cs⟩
abbrev pcF (m : Fin 12) (ws : List SupportWitness) : PlacementCert := .fixed m ws
abbrev pcB (ts : ℤ) (sp : Bool) (hw : HexWits) (cs : List BracketCell) : PlacementCert := .bracket ts sp hw cs

def mkBox5 (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 : ℤ) : Box5 := fun k =>
  match k.val with
  | 0 => (l0, h0)
  | 1 => (l1, h1)
  | 2 => (l2, h2)
  | 3 => (l3, h3)
  | _ => (l4, h4)

def box5Eq (b1 b2 : Box5) : Bool :=
  (b1 0 == b2 0) && (b1 1 == b2 1) && (b1 2 == b2 2) && (b1 3 == b2 3) && (b1 4 == b2 4)

theorem box5Eq_sound {b1 b2 : Box5} (h : box5Eq b1 b2 = true) : b1 = b2 := by
  unfold box5Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  funext k
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨_ + 5, hk⟩ => omega

def evalContractSym (useSym : Bool) (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ)) (b : Box5) (act : Array (ℤ × ℤ × ℤ))
    (steps : List RuleWitness) : Option Box5 :=
  match (if useSym then applyOneRule b (3, 0, 1, -1, 0) else some b) with
  | none => none
  | some b1 =>
    match contractWithSteps segs basePlanes act b1 steps with
    | none => none
    | some b2 => if useSym then applyOneRule b2 (3, 0, 1, -1, 0) else some b2

def checkSplitVarStep (useSym : Bool) (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ)) (b : Box5) (act : Array (ℤ × ℤ × ℤ))
    (steps : List RuleWitness) (j : Fin 5) (bL bR : Box5) : Bool :=
  match evalContractSym useSym segs basePlanes b act steps with
  | none => true
  | some b' =>
    let a := (b' j).1
    let hi := (b' j).2
    let mid := floorDiv (a + hi) 2
    (a < mid) && (mid < hi) &&
    box5Eq (Function.update b' j (a, mid)) bL &&
    box5Eq (Function.update b' j (mid, hi)) bR

theorem certNode_splitVar_cut {α : Type}
    {useSym : Bool} {segs : Fin 8 → SegSpec} {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {b bL bR : Box5} {act : Array (ℤ × ℤ × ℤ)}
    {steps : List RuleWitness} {j : Fin 5} {left right : CertNode α}
    (hL : verifyCertNodeOptSym useSym segs basePlanes leafOk bL act left = true)
    (hR : verifyCertNodeOptSym useSym segs basePlanes leafOk bR act right = true)
    (hStep : checkSplitVarStep useSym segs basePlanes b act steps j bL bR = true) :
    verifyCertNodeOptSym useSym segs basePlanes leafOk b act (.splitVar steps j left right) = true := by
  unfold checkSplitVarStep at hStep
  unfold verifyCertNodeOptSym
  change (match evalContractSym useSym segs basePlanes b act steps with
    | none => true
    | some b' => _) = true
  cases hEv : evalContractSym useSym segs basePlanes b act steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    simp only [Bool.and_eq_true] at hStep ⊢
    rcases hStep with ⟨⟨⟨ha, hhi⟩, heqL⟩, heqR⟩
    rw [box5Eq_sound heqL, box5Eq_sound heqR]
    exact ⟨⟨⟨ha, hhi⟩, hL⟩, hR⟩

def checkSplitPlaneStep (useSym : Bool) (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ)) (b : Box5) (act : Array (ℤ × ℤ × ℤ))
    (steps : List RuleWitness) (ux uy N M : ℤ) (bMid : Box5)
    (actL actR : Array (ℤ × ℤ × ℤ)) : Bool :=
  match evalContractSym useSym segs basePlanes b act steps with
  | none => true
  | some b' =>
    let limit := gridS * N
    (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) && (0 < M) && (M < limit) &&
    box5Eq b' bMid &&
    (act.push (ux, uy, M) == actL) &&
    (act.push (-ux, -uy, limit - M) == actR)

theorem certNode_splitPlane_cut {α : Type}
    {useSym : Bool} {segs : Fin 8 → SegSpec} {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {b bMid : Box5} {act actL actR : Array (ℤ × ℤ × ℤ)}
    {steps : List RuleWitness} {ux uy N M : ℤ} {left right : CertNode α}
    (hL : verifyCertNodeOptSym useSym segs basePlanes leafOk bMid actL left = true)
    (hR : verifyCertNodeOptSym useSym segs basePlanes leafOk bMid actR right = true)
    (hStep : checkSplitPlaneStep useSym segs basePlanes b act steps ux uy N M bMid actL actR = true) :
    verifyCertNodeOptSym useSym segs basePlanes leafOk b act (.splitPlane steps ux uy N M left right) = true := by
  unfold checkSplitPlaneStep at hStep
  unfold verifyCertNodeOptSym
  change (match evalContractSym useSym segs basePlanes b act steps with
    | none => true
    | some b' => _) = true
  cases hEv : evalContractSym useSym segs basePlanes b act steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hbEq⟩, haL⟩, haR⟩
    rw [box5Eq_sound hbEq, haL, haR]
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hL⟩, hR⟩

theorem pairJob_intro {α : Type}
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {useSym : Bool}
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {job : PairJobCert α}
    (hSeg : verifySegSpecs ym.1 ym.2 qi.1 qi.2 job.segs = true)
    (hTree : verifyCertNodeOptSym useSym job.segs basePlanes (leafBuilder job.segs) initBox5 #[] job.tree = true) :
    verifyOnePairJob ym qi useSym basePlanes leafBuilder job = true := by
  unfold verifyOnePairJob
  rw [hSeg, hTree]
  rfl

def fixedHexSeg (m : Fin 8) : SegSpec :=
  match m.val with
  | 1 => seg5 1 (-1) (-5773502692) 5000000000 2886751346
  | 2 => seg5 2 (-5000000001) (-2886751346) 1 5773502691
  | 4 => seg5 4 (-5000000001) (-2886751346) 5000000000 (-2886751346)
  | 5 => seg5 2 4999999999 (-2886751346) 1 5773502691
  | 6 => seg5 4 (-1) 5773502691 5000000000 (-2886751346)
  | _ => seg5 1 (-5000000001) 2886751345 5000000000 2886751346

def mkPairSegs (sQi sYm : SegSpec) : Fin 8 → SegSpec := fun m =>
  match m.val with
  | 0 => sQi
  | 3 => sYm
  | _ => fixedHexSeg m

def checkQiSeg (qi : (ℚ × ℚ) × (ℚ × ℚ)) (sQi : SegSpec) : Bool :=
  verifyOneSegSpec (0, 0) (0, 0) qi.1 qi.2 0 sQi

def checkYmSeg (ym : (ℚ × ℚ) × (ℚ × ℚ)) (sYm : SegSpec) : Bool :=
  verifyOneSegSpec ym.1 ym.2 (0, 0) (0, 0) 3 sYm

private theorem fixedHexSegs_valid :
    (verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 1 (fixedHexSeg 1) &&
     verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 2 (fixedHexSeg 2) &&
     verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 4 (fixedHexSeg 4) &&
     verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 5 (fixedHexSeg 5) &&
     verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 6 (fixedHexSeg 6) &&
     verifyOneSegSpec (0, 0) (0, 0) (0, 0) (0, 0) 7 (fixedHexSeg 7)) = true := by
  decide +kernel

theorem mkPairSegs_valid {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec}
    (hQi : checkQiSeg qi sQi = true) (hYm : checkYmSeg ym sYm = true) :
    verifySegSpecs ym.1 ym.2 qi.1 qi.2 (mkPairSegs sQi sYm) = true := by
  have hFix := fixedHexSegs_valid
  simp only [Bool.and_eq_true] at hFix
  rcases hFix with ⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩
  have hfin : (List.finRange 8 : List (Fin 8)) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold verifySegSpecs
  rw [hfin]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hQi, h1, h2, hYm, h4, h5, h6, h7⟩

theorem rowJobs_nil_ok {α : Type}
    (ym : (ℚ × ℚ) × (ℚ × ℚ)) (useSymFirst : Bool)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    verifyRowJobs ym useSymFirst basePlanes leafBuilder [] [] = true := rfl

theorem upperTriGrid_nil_ok {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    verifyUpperTriGrid basePlanes leafBuilder [] [] = true := rfl

theorem rectGrid_nil_ok {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (qiSegs : List ((ℚ × ℚ) × (ℚ × ℚ))) :
    verifyRectGrid basePlanes leafBuilder qiSegs [] [] = true := rfl

theorem rowJobs_cons_ok {α : Type}
    {ym q : (ℚ × ℚ) × (ℚ × ℚ)} {useSymFirst : Bool}
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {qs : List ((ℚ × ℚ) × (ℚ × ℚ))} {j : PairJobCert α} {js : List (PairJobCert α)}
    (h1 : verifyOnePairJob ym q useSymFirst basePlanes leafBuilder j = true)
    (h2 : verifyRowJobs ym false basePlanes leafBuilder qs js = true) :
    verifyRowJobs ym useSymFirst basePlanes leafBuilder (q :: qs) (j :: js) = true := by
  unfold verifyRowJobs
  rw [h1, h2]
  rfl

theorem upperTriGrid_cons_ok {α : Type}
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {s : (ℚ × ℚ) × (ℚ × ℚ)} {ss : List ((ℚ × ℚ) × (ℚ × ℚ))}
    {row : List (PairJobCert α)} {rows : List (List (PairJobCert α))}
    (h1 : verifyRowJobs s true basePlanes leafBuilder (s :: ss) row = true)
    (h2 : verifyUpperTriGrid basePlanes leafBuilder ss rows = true) :
    verifyUpperTriGrid basePlanes leafBuilder (s :: ss) (row :: rows) = true := by
  unfold verifyUpperTriGrid
  rw [h1, h2]
  rfl

theorem rectGrid_cons_ok {α : Type}
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    {leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    {qiSegs : List ((ℚ × ℚ) × (ℚ × ℚ))}
    {y : (ℚ × ℚ) × (ℚ × ℚ)} {ys : List ((ℚ × ℚ) × (ℚ × ℚ))}
    {row : List (PairJobCert α)} {rows : List (List (PairJobCert α))}
    (h1 : verifyRowJobs y false basePlanes leafBuilder qiSegs row = true)
    (h2 : verifyRectGrid basePlanes leafBuilder qiSegs ys rows = true) :
    verifyRectGrid basePlanes leafBuilder qiSegs (y :: ys) (row :: rows) = true := by
  unfold verifyRectGrid
  rw [h1, h2]
  rfl

/-! ## Fast Kernel-Reducer Evaluator (`verifyNodeF`) and Soundness Bridge -/

@[inline] def withStrictInt {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  match x with
  | .ofNat 0 => f (.ofNat 0)
  | .ofNat (k + 1) => f (.ofNat (k + 1))
  | .negSucc 0 => f (.negSucc 0)
  | .negSucc (k + 1) => f (.negSucc (k + 1))

theorem withStrictInt_eq {α : Type} (x : ℤ) (f : ℤ → α) : withStrictInt x f = f x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

inductive PTree (α : Type) where
  | empty
  | node (val : Option α) (even odd : PTree α)
  deriving DecidableEq, Repr

def PTree.insF {α : Type} : Nat → PTree α → Nat → α → PTree α
  | 0, t, _, _ => t
  | f + 1, .empty, n, v =>
    if Nat.beq n 0 then .node (some v) .empty .empty
    else if Nat.beq (n % 2) 0 then .node none (PTree.insF f .empty (n / 2 - 1) v) .empty
    else .node none .empty (PTree.insF f .empty (n / 2) v)
  | f + 1, .node cur l r, n, v =>
    if Nat.beq n 0 then .node (some v) l r
    else if Nat.beq (n % 2) 0 then .node cur (PTree.insF f l (n / 2 - 1) v) r
    else .node cur l (PTree.insF f r (n / 2) v)

def PTree.insert {α : Type} (t : PTree α) (n : Nat) (v : α) : PTree α :=
  PTree.insF 12 t n v

def PTree.findF {α : Type} : Nat → PTree α → Nat → Option α
  | 0, _, _ => none
  | _ + 1, .empty, _ => none
  | f + 1, .node v l r, n =>
    if Nat.beq n 0 then v
    else if Nat.beq (n % 2) 0 then PTree.findF f l (n / 2 - 1)
    else PTree.findF f r (n / 2)

def PTree.find? {α : Type} (t : PTree α) (n : Nat) : Option α :=
  PTree.findF 12 t n

def ptreeOfListAux {α : Type} : List α → Nat → PTree α → PTree α
  | [], _, acc => acc
  | x :: xs, i, acc => ptreeOfListAux xs (i + 1) (acc.insert i x)

def ptreeOfList {α : Type} (xs : List α) : PTree α :=
  ptreeOfListAux xs 0 .empty

private theorem nat_beq_eq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => simp only [Nat.beq, ih b]; exact decide_eq_decide.mpr (by omega)

private theorem nat_ble_eq (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => simp only [Nat.ble, ih b]; exact decide_eq_decide.mpr (by omega)

private theorem ptree_findF_empty {α : Type} (f k : Nat) :
    (PTree.empty : PTree α).findF f k = none := by
  cases f <;> rfl

private theorem ptree_findF_insF {α : Type} :
    ∀ (f : Nat) (t : PTree α) (n k : Nat) (v : α),
      n < 2 ^ f - 1 →
      (t.insF f n v).findF f k = if k = n then some v else t.findF f k
  | 0, _, n, _, _, hn => by simp at hn
  | f + 1, .empty, n, k, v, hn => by
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
    simp only [PTree.insF, nat_beq_eq]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [decide_true, ↓reduceIte, PTree.findF, nat_beq_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk2 : k % 2 = 0 <;> simp [hk0, hk2, ptree_findF_empty]
    · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hn2 : n % 2 = 0
      · simp only [decide_eq_true hn2, ↓reduceIte, PTree.findF, nat_beq_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [Ne.symm hn0]
        · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : k % 2 = 0
          · simp only [decide_eq_true hk2, ↓reduceIte]
            rw [ptree_findF_insF f .empty (n / 2 - 1) (k / 2 - 1) v (by omega), ptree_findF_empty]
            by_cases hkn : k = n
            · subst hkn; simp
            · have hneq : k / 2 - 1 ≠ n / 2 - 1 := by omega
              simp [hkn, hneq]
          · have hkn : k ≠ n := by omega
            simp [decide_eq_false hk2, hkn, ptree_findF_empty]
      · simp only [decide_eq_false hn2, Bool.false_eq_true, ↓reduceIte, PTree.findF, nat_beq_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [Ne.symm hn0]
        · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : k % 2 = 0
          · have hkn : k ≠ n := by omega
            simp [decide_eq_true hk2, hkn, ptree_findF_empty]
          · simp only [decide_eq_false hk2, Bool.false_eq_true, ↓reduceIte]
            rw [ptree_findF_insF f .empty (n / 2) (k / 2) v (by omega), ptree_findF_empty]
            by_cases hkn : k = n
            · subst hkn; simp
            · have hneq : k / 2 ≠ n / 2 := by omega
              simp [hkn, hneq]
  | f + 1, .node cur l r, n, k, v, hn => by
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
    simp only [PTree.insF, nat_beq_eq]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [decide_true, ↓reduceIte, PTree.findF, nat_beq_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hn2 : n % 2 = 0
      · simp only [decide_eq_true hn2, ↓reduceIte, PTree.findF, nat_beq_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [Ne.symm hn0]
        · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : k % 2 = 0
          · simp only [decide_eq_true hk2, ↓reduceIte]
            rw [ptree_findF_insF f l (n / 2 - 1) (k / 2 - 1) v (by omega)]
            by_cases hkn : k = n
            · subst hkn; simp
            · have hneq : k / 2 - 1 ≠ n / 2 - 1 := by omega
              simp [hkn, hneq]
          · have hkn : k ≠ n := by omega
            simp [decide_eq_false hk2, hkn]
      · simp only [decide_eq_false hn2, Bool.false_eq_true, ↓reduceIte, PTree.findF, nat_beq_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [Ne.symm hn0]
        · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : k % 2 = 0
          · have hkn : k ≠ n := by omega
            simp [decide_eq_true hk2, hkn]
          · simp only [decide_eq_false hk2, Bool.false_eq_true, ↓reduceIte]
            rw [ptree_findF_insF f r (n / 2) (k / 2) v (by omega)]
            by_cases hkn : k = n
            · subst hkn; simp
            · have hneq : k / 2 ≠ n / 2 := by omega
              simp [hkn, hneq]

theorem PTree.find_insert {α : Type} (t : PTree α) (n k : Nat) (v : α) (hn : n < 4095) :
    (t.insert n v).find? k = if k = n then some v else t.find? k :=
  ptree_findF_insF 12 t n k v (by simpa using hn)

private theorem ptreeOfListAux_find {α : Type} :
    ∀ (xs : List α) (i : Nat) (acc : PTree α) (k : Nat),
      i + xs.length ≤ 4095 →
      (∀ m, i ≤ m → acc.find? m = none) →
      (ptreeOfListAux xs i acc).find? k =
        if k < i then acc.find? k else xs[k - i]?
  | [], i, acc, k, _, hge => by
    dsimp [ptreeOfListAux]
    by_cases hk : k < i
    · simp [hk]
    · simp [hk, hge k (by omega)]
  | x :: xs, i, acc, k, hlen, hge => by
    dsimp [ptreeOfListAux]
    have hi : i < 4095 := by simp at hlen; omega
    rw [ptreeOfListAux_find xs (i + 1) (acc.insert i x) k (by simp at hlen ⊢; omega)]
    · by_cases hlt : k < i
      · have hlt1 : k < i + 1 := by omega
        have hne : k ≠ i := by omega
        simp [hlt, hlt1, PTree.find_insert acc i k x hi, hne]
      · by_cases heq : k = i
        · subst heq
          simp [PTree.find_insert acc k k x hi]
        · have hgt : ¬(k < i + 1) := by omega
          have hsub : k - i = (k - (i + 1)) + 1 := by omega
          simp [hlt, hgt, hsub]
    · intro m hm
      rw [PTree.find_insert acc i m x hi]
      have hne : m ≠ i := by omega
      simp [hne, hge m (by omega)]

theorem ptreeOfList_find {α : Type} (xs : List α) (hlen : xs.length ≤ 4095) (k : Nat) :
    (ptreeOfList xs).find? k = xs[k]? := by
  unfold ptreeOfList
  rw [ptreeOfListAux_find xs 0 .empty k (by omega) (fun m _ => ptree_findF_empty 12 m)]
  simp

@[inline] def ile : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.ble b a
@[inline] def ilt (a b : ℤ) : Bool := !ile b a
@[inline] def imax (a b : ℤ) : ℤ := if ile a b then b else a
@[inline] def imin (a b : ℤ) : ℤ := if ile a b then a else b
@[inline] def iabsFast : ℤ → ℤ
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (n + 1)
@[inline] def fdiv (a b : ℤ) : ℤ :=
  if ile (.ofNat 0) b then Int.ediv a b else Int.ediv (Int.neg a) (Int.neg b)
@[inline] def cdiv (a b : ℤ) : ℤ := Int.neg (Int.ediv (Int.neg a) b)

private theorem ile_eq (a b : ℤ) : ile a b = decide (a ≤ b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => dsimp [ile]; rw [nat_ble_eq]; exact decide_eq_decide.mpr (by omega)
    | negSucc n => dsimp [ile]; symm; exact decide_eq_false (by omega)
  | negSucc m =>
    cases b with
    | ofNat n => dsimp [ile]; symm; exact decide_eq_true (by omega)
    | negSucc n => dsimp [ile]; rw [nat_ble_eq]; exact decide_eq_decide.mpr (by omega)

private theorem ilt_eq (a b : ℤ) : ilt a b = decide (a < b) := by
  unfold ilt; rw [ile_eq]
  by_cases h : b ≤ a
  · rw [decide_eq_true h, Bool.not_true]; symm; exact decide_eq_false (by omega)
  · rw [decide_eq_false h, Bool.not_false]; symm; exact decide_eq_true (by omega)

private theorem imax_eq (a b : ℤ) : imax a b = max a b := by
  unfold imax; rw [ile_eq]
  by_cases h : a ≤ b <;> simp [h] <;> omega

private theorem imin_eq (a b : ℤ) : imin a b = min a b := by
  unfold imin; rw [ile_eq]
  by_cases h : a ≤ b <;> simp [h] <;> omega

private theorem iabsFast_eq (a : ℤ) : iabsFast a = Int.ofNat a.natAbs := by
  cases a <;> rfl

private theorem int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
private theorem int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
private theorem int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
private theorem int_neg_eq (a : ℤ) : Int.neg a = -a := rfl

private theorem fdiv_eq (a b : ℤ) : fdiv a b = floorDiv a b := by
  unfold fdiv floorDiv
  change (if ile 0 b = true then a / b else (-a) / (-b)) = if 0 ≤ b then a / b else (-a) / (-b)
  rw [ile_eq]
  by_cases h : (0 : ℤ) ≤ b <;> simp [h]

private theorem cdiv_eq (a b : ℤ) : cdiv a b = ceilDiv a b := rfl

def zS : ℤ := .ofNat 10000000000
def zhS : ℤ := .ofNat 5000000000
def zS6 : ℤ := .ofNat 10000000006
def z0 : ℤ := .ofNat 0
def z2 : ℤ := .ofNat 2
def z3 : ℤ := .ofNat 3
def z6 : ℤ := .ofNat 6
def z19 : ℤ := .ofNat 10000000000000000000
def z2_19 : ℤ := .ofNat 20000000000000000000
def zn19 : ℤ := .negSucc 9999999999999999999
def zn2_19 : ℤ := .negSucc 19999999999999999999
def zs3 : ℤ := .ofNat 17320508075688772935
def zns3 : ℤ := .negSucc 17320508075688772934
def zT2 : ℤ := .ofNat 1073741824
def z2T : ℤ := .ofNat 65536
def zDenBase : ℤ := .ofNat 20000000000000000000000000000
def zShiftHi : ℤ := .ofNat 7000000000
def zShiftLo : ℤ := .negSucc 6999999999
def z512 : ℤ := .ofNat 512

@[inline] def cos2F (j : Fin 6) : ℤ :=
  let i := j.val
  if Nat.ble i 2 then
    if Nat.beq i 0 then z2_19 else if Nat.beq i 1 then z19 else zn19
  else
    if Nat.beq i 3 then zn2_19 else if Nat.beq i 4 then zn19 else z19

@[inline] def sin2F (j : Fin 6) : ℤ :=
  let i := j.val
  if Nat.ble i 2 then
    if Nat.beq i 0 then z0 else zs3
  else
    if Nat.beq i 3 then z0 else zns3

private theorem cos2F_eq (j : Fin 6) : cos2F j = cos2_19 j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => omega

private theorem sin2F_eq (j : Fin 6) : sin2F j = sin2_19 j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => omega

structure BoxT where
  b0 : ℤ × ℤ
  b1 : ℤ × ℤ
  b2 : ℤ × ℤ
  b3 : ℤ × ℤ
  b4 : ℤ × ℤ
  deriving DecidableEq, Repr

def initBoxT : BoxT := ⟨(z0, zS), (z0, zS), (z0, zS), (z0, zS), (z0, zS)⟩

@[inline] def BoxT.get (b : BoxT) (k : Fin 5) : ℤ × ℤ :=
  let i := k.val
  if Nat.ble i 1 then (if Nat.beq i 0 then b.b0 else b.b1)
  else if Nat.ble i 3 then (if Nat.beq i 2 then b.b2 else b.b3)
  else b.b4

def BoxT.toBox5 (b : BoxT) : Box5 := fun k => b.get k

private theorem initBoxT_toBox5 : initBoxT.toBox5 = initBox5 := by
  funext k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  | ⟨_ + 5, h⟩ => omega

def BoxT.withSet {α : Type} (b : BoxT) (k : Fin 5) (lo hi : ℤ) (cont : BoxT → α) : α :=
  withStrictInt lo fun lo' =>
    withStrictInt hi fun hi' =>
      let v := (lo', hi')
      match b with
      | ⟨x0, x1, x2, x3, x4⟩ =>
        let i := k.val
        if Nat.ble i 1 then
          if Nat.beq i 0 then cont ⟨v, x1, x2, x3, x4⟩ else cont ⟨x0, v, x2, x3, x4⟩
        else if Nat.ble i 3 then
          if Nat.beq i 2 then cont ⟨x0, x1, v, x3, x4⟩ else cont ⟨x0, x1, x2, v, x4⟩
        else cont ⟨x0, x1, x2, x3, v⟩

def BoxT.set (b : BoxT) (k : Fin 5) (lo hi : ℤ) : BoxT :=
  b.withSet k lo hi id

def BoxT.setSome (b : BoxT) (k : Fin 5) (lo hi : ℤ) : Option BoxT :=
  b.withSet k lo hi some

private theorem BoxT.withSet_eq {α : Type} (b : BoxT) (k : Fin 5) (lo hi : ℤ) (cont : BoxT → α) :
    b.withSet k lo hi cont = cont (b.set k lo hi) := by
  dsimp only [BoxT.set, BoxT.withSet]
  simp only [withStrictInt_eq]
  cases b
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
  | ⟨_ + 5, h⟩ => omega

private theorem BoxT.set_toBox5 (b : BoxT) (k : Fin 5) (lo hi : ℤ) :
    (b.set k lo hi).toBox5 = Function.update b.toBox5 k (lo, hi) := by
  dsimp only [BoxT.set, BoxT.withSet]
  simp only [withStrictInt_eq]
  cases b
  funext m
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    match m with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    | ⟨_ + 5, hm⟩ => omega
  | ⟨_ + 5, hk⟩ => omega

structure SegsT where
  s0 : SegSpec
  s1 : SegSpec
  s2 : SegSpec
  s3 : SegSpec
  s4 : SegSpec
  s5 : SegSpec
  s6 : SegSpec
  s7 : SegSpec

@[inline] def SegsT.get (s : SegsT) (m : Fin 8) : SegSpec :=
  let i := m.val
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then s.s0 else s.s1)
    else (if Nat.beq i 2 then s.s2 else s.s3)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then s.s4 else s.s5)
    else (if Nat.beq i 6 then s.s6 else s.s7)

def mkPairSegsT (sQi sYm : SegSpec) : SegsT :=
  ⟨sQi, fixedHexSeg 1, fixedHexSeg 2, sYm, fixedHexSeg 4, fixedHexSeg 5, fixedHexSeg 6, fixedHexSeg 7⟩

private theorem mkPairSegsT_get (sQi sYm : SegSpec) (m : Fin 8) :
    (mkPairSegsT sQi sYm).get m = mkPairSegs sQi sYm m := by
  match m with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  | ⟨_ + 8, h⟩ => omega

structure SegEP where
  p0 : ℤ
  p1 : ℤ
  q0 : ℤ
  q1 : ℤ

structure EndPts8 where
  e0 : SegEP
  e1 : SegEP
  e2 : SegEP
  e3 : SegEP
  e4 : SegEP
  e5 : SegEP
  e6 : SegEP
  e7 : SegEP

@[inline] def EndPts8.get (e : EndPts8) (m : Fin 8) : SegEP :=
  let i := m.val
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then e.e0 else e.e1)
    else (if Nat.beq i 2 then e.e2 else e.e3)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then e.e4 else e.e5)
    else (if Nat.beq i 6 then e.e6 else e.e7)

@[inline] def withSegEP {α : Type} (sm : SegSpec) (iv : ℤ × ℤ) (k : SegEP → α) : α :=
  withStrictInt (Int.add sm.x (fdiv (Int.mul sm.dx iv.1) zS)) fun p0 =>
  withStrictInt (Int.add sm.y (fdiv (Int.mul sm.dy iv.1) zS)) fun p1 =>
  withStrictInt (Int.add sm.x (fdiv (Int.mul sm.dx iv.2) zS)) fun q0 =>
  withStrictInt (Int.add sm.y (fdiv (Int.mul sm.dy iv.2) zS)) fun q1 =>
    k ⟨p0, p1, q0, q1⟩

def withEndPts8 {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) : α :=
  withSegEP s.s0 (b.get s.s0.varId) fun e0 =>
  withSegEP s.s1 (b.get s.s1.varId) fun e1 =>
  withSegEP s.s2 (b.get s.s2.varId) fun e2 =>
  withSegEP s.s3 (b.get s.s3.varId) fun e3 =>
  withSegEP s.s4 (b.get s.s4.varId) fun e4 =>
  withSegEP s.s5 (b.get s.s5.varId) fun e5 =>
  withSegEP s.s6 (b.get s.s6.varId) fun e6 =>
  withSegEP s.s7 (b.get s.s7.varId) fun e7 =>
    k ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

def mkEndPts8 (s : SegsT) (b : BoxT) : EndPts8 := withEndPts8 s b id

private theorem withEndPts8_eq {α : Type} (s : SegsT) (b : BoxT) (k : EndPts8 → α) :
    withEndPts8 s b k = k (mkEndPts8 s b) := by
  unfold mkEndPts8 withEndPts8 withSegEP
  simp only [withStrictInt_eq]
  rfl

@[inline] def projEP (ep : SegEP) (ux uy : ℤ) : ℤ :=
  Int.add (imax (Int.add (Int.mul ep.p0 ux) (Int.mul ep.p1 uy)) (Int.add (Int.mul ep.q0 ux) (Int.mul ep.q1 uy)))
    (Int.mul z3 (Int.add (iabsFast ux) (iabsFast uy)))

private theorem projEP_eq (s : SegsT) (b : BoxT) (m : Fin 8) (ux uy : ℤ) :
    projEP ((mkEndPts8 s b).get m) ux uy = projSeg (s.get m) (b.toBox5 (s.get m).varId) ux uy := by
  have hm : (mkEndPts8 s b).get m = withSegEP (s.get m) (b.get (s.get m).varId) id := by
    unfold mkEndPts8 withEndPts8 withSegEP
    simp only [withStrictInt_eq]
    match m with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
    | ⟨_ + 8, h⟩ => omega
  rw [hm]
  unfold withSegEP projEP projSeg BoxT.toBox5
  simp only [withStrictInt_eq, id_eq, int_add_eq, int_mul_eq, imax_eq, fdiv_eq, iabsFast_eq]
  have hzS : zS = gridS := rfl
  have hz3 : z3 = 3 := rfl
  rw [hzS, hz3]; rfl

def evalPlaneSrcEP (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) : PlaneSource → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) then
      withStrictInt (Int.add (Int.mul N zS) (projEP (eps.get m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => bp.find? idx
  | .active idx => act.find? idx

def evalSupEP (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) (vx vy : ℤ) : SupportWitness → Option ℤ
  | .directDisk m =>
    withStrictInt (Int.add zS6 (cdiv (projEP (eps.get m) vx vy) zS)) some
  | .polarCone sA sB =>
    match evalPlaneSrcEP eps bp act sA, evalPlaneSrcEP eps bp act sB with
    | some (ax, ay, ha), some (bx, by_, hb) =>
      let d := Int.sub (Int.mul ax by_) (Int.mul ay bx)
      let la := Int.sub (Int.mul vx by_) (Int.mul vy bx)
      let lb := Int.sub (Int.mul ax vy) (Int.mul ay vx)
      if ilt z0 d && ile z0 la && ile z0 lb then
        withStrictInt (Int.add (cdiv (Int.add (Int.mul la ha) (Int.mul lb hb)) (Int.mul d zS)) z6) some
      else none
    | _, _ => none

private theorem evalPlaneSrcEP_eq (s : SegsT) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (src : PlaneSource) :
    evalPlaneSrcEP (mkEndPts8 s b) bp act src = evalPlaneSource s.get b.toBox5 bpArr actArr src := by
  cases src with
  | disk m ux uy N =>
    unfold evalPlaneSrcEP evalPlaneSource
    simp only [withStrictInt_eq, ile_eq, int_add_eq, int_mul_eq, projEP_eq]
    rfl
  | base idx => exact hbp idx
  | active idx => exact hact idx

private theorem evalSupEP_eq (s : SegsT) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (vx vy : ℤ) (wit : SupportWitness) :
    evalSupEP (mkEndPts8 s b) bp act vx vy wit =
      evalSupportUpper s.get b.toBox5 bpArr actArr vx vy wit := by
  cases wit with
  | directDisk m =>
    dsimp only [evalSupEP, evalSupportUpper]
    simp only [withStrictInt_eq, int_add_eq, cdiv_eq, projEP_eq]
    rfl
  | polarCone sA sB =>
    dsimp only [evalSupEP, evalSupportUpper]
    rw [evalPlaneSrcEP_eq s b hbp hact sA, evalPlaneSrcEP_eq s b hbp hact sB]
    cases evalPlaneSource s.get b.toBox5 bpArr actArr sA with
    | none => rfl
    | some pa =>
      cases evalPlaneSource s.get b.toBox5 bpArr actArr sB with
      | none => rfl
      | some pb =>
        rcases pa with ⟨ax, ay, ha⟩
        rcases pb with ⟨bx, by_, hb⟩
        simp only [withStrictInt_eq, ilt_eq, ile_eq, int_sub_eq, int_mul_eq, int_add_eq, cdiv_eq]
        rfl

structure RotTick where
  ct : ℤ
  st : ℤ
  den : ℤ

@[inline] def withRotTick {α : Type} (tick : ℤ) (k : RotTick → α) : α :=
  let t2 := Int.mul tick tick
  withStrictInt (Int.sub zT2 t2) fun ct =>
  withStrictInt (Int.mul z2T tick) fun st =>
  withStrictInt (Int.mul zDenBase (Int.add zT2 t2)) fun den =>
    k ⟨ct, st, den⟩

@[inline] def withRotVecAt {α : Type} (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool)
    (qx19 qy19 : ℤ) (cont : ℤ → ℤ → α) : α :=
  let qy' := if flipNeg then Int.neg qy19 else qy19
  let bx := Int.sub (Int.mul c2 qx19) (Int.mul s2 qy')
  let by_ := Int.add (Int.mul s2 qx19) (Int.mul c2 qy')
  withStrictInt (fdiv (Int.sub (Int.mul rt.ct bx) (Int.mul rt.st by_)) rt.den) fun rx =>
    withStrictInt (fdiv (Int.add (Int.mul rt.st bx) (Int.mul rt.ct by_)) rt.den) fun ry =>
      cont rx ry

private theorem withRotTick_vec_eq {α : Type} (qx19 qy19 tick : ℤ) (j : Fin 6) (flipNeg : Bool)
    (cont : ℤ → ℤ → α) :
    withRotTick tick (fun rt => withRotVecAt rt (cos2F j) (sin2F j) flipNeg qx19 qy19 cont) =
      cont (rotBaseModeVec qx19 qy19 tick j flipNeg).1 (rotBaseModeVec qx19 qy19 tick j flipNeg).2 := by
  unfold withRotTick withRotVecAt rotBaseModeVec
  simp only [withStrictInt_eq, cos2F_eq, sin2F_eq, fdiv_eq, int_mul_eq, int_add_eq, int_sub_eq, int_neg_eq]
  rfl

@[inline] def evalHexSupAt (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (rt : RotTick) (j : Fin 6) (w : SupportWitness) : Option ℤ :=
  withRotVecAt rt (cos2F j) (sin2F j) false z19 z0 fun vx vy => evalSupEP eps bp act vx vy w

def evalHexRowEP (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) (tick : ℤ) (hw : HexWits) : Option HexRow :=
  withRotTick tick fun rt =>
    match evalHexSupAt eps bp act rt 0 hw.w0, evalHexSupAt eps bp act rt 1 hw.w1,
          evalHexSupAt eps bp act rt 2 hw.w2, evalHexSupAt eps bp act rt 3 hw.w3,
          evalHexSupAt eps bp act rt 4 hw.w4, evalHexSupAt eps bp act rt 5 hw.w5 with
    | some u0, some u1, some u2, some u3, some u4, some u5 =>
      withStrictInt (Int.sub zhS u3) fun a0 => withStrictInt (Int.sub u0 zhS) fun b0 =>
      withStrictInt (Int.sub zhS u4) fun a1 => withStrictInt (Int.sub u1 zhS) fun b1 =>
      withStrictInt (Int.sub zhS u5) fun a2 => withStrictInt (Int.sub u2 zhS) fun b2 =>
      withStrictInt (Int.sub zhS u0) fun a3 => withStrictInt (Int.sub u3 zhS) fun b3 =>
      withStrictInt (Int.sub zhS u1) fun a4 => withStrictInt (Int.sub u4 zhS) fun b4 =>
      withStrictInt (Int.sub zhS u2) fun a5 => withStrictInt (Int.sub u5 zhS) fun b5 =>
        some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
    | _, _, _, _, _, _ => none

private theorem evalHexRowEP_eq (s : SegsT) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (tick : ℤ) (hw : HexWits) :
    evalHexRowEP (mkEndPts8 s b) bp act tick hw = evalHexRow s.get b.toBox5 bpArr actArr tick hw := by
  have hsup : ∀ (j : Fin 6) (w : SupportWitness),
      withRotTick tick (fun rt => evalHexSupAt (mkEndPts8 s b) bp act rt j w) =
      let v := rotBaseModeVec scale19 0 tick j false
      evalSupportUpper s.get b.toBox5 bpArr actArr v.1 v.2 w := by
    intro j w
    unfold evalHexSupAt
    rw [withRotTick_vec_eq z19 z0 tick j false, evalSupEP_eq s b hbp hact]
    rfl
  unfold evalHexRowEP evalHexRow
  have hrt : ∀ {α : Type} (f : RotTick → α), withRotTick tick f = f (withRotTick tick id) := by
    intro α f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
  rw [hrt]
  have hs0 := hsup 0 hw.w0; rw [hrt] at hs0
  have hs1 := hsup 1 hw.w1; rw [hrt] at hs1
  have hs2 := hsup 2 hw.w2; rw [hrt] at hs2
  have hs3 := hsup 3 hw.w3; rw [hrt] at hs3
  have hs4 := hsup 4 hw.w4; rw [hrt] at hs4
  have hs5 := hsup 5 hw.w5; rw [hrt] at hs5
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  dsimp only
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 0 false).1 (rotBaseModeVec scale19 0 tick 0 false).2 hw.w0 <;> try rfl
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 1 false).1 (rotBaseModeVec scale19 0 tick 1 false).2 hw.w1 <;> try rfl
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 2 false).1 (rotBaseModeVec scale19 0 tick 2 false).2 hw.w2 <;> try rfl
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 3 false).1 (rotBaseModeVec scale19 0 tick 3 false).2 hw.w3 <;> try rfl
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 4 false).1 (rotBaseModeVec scale19 0 tick 4 false).2 hw.w4 <;> try rfl
  cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec scale19 0 tick 5 false).1 (rotBaseModeVec scale19 0 tick 5 false).2 hw.w5 <;> try rfl
  simp only [withStrictInt_eq, int_sub_eq]
  rfl

@[inline] def mismLoF (hr : HexRow) : ℤ := Int.add (Int.add hr.r0.1 hr.r2.1) hr.r4.1
@[inline] def mismHiF (hr : HexRow) : ℤ := Int.add (Int.add hr.r0.2 hr.r2.2) hr.r4.2

@[inline] def sideGetF (sc : SideChoices) (c : Fin 4) : QuerySpec :=
  let i := c.val
  if Nat.ble i 1 then (if Nat.beq i 0 then sc.ch0 else sc.ch1)
  else (if Nat.beq i 2 then sc.ch2 else sc.ch3)

private theorem sideGetF_eq (sc : SideChoices) (c : Fin 4) : sideGetF sc c = sc.get c := by
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | ⟨_ + 4, h⟩ => omega

@[inline] def hexGetF (hr : HexRow) (m : Fin 6) : ℤ × ℤ :=
  let i := m.val
  if Nat.ble i 2 then
    if Nat.beq i 0 then hr.r0 else if Nat.beq i 1 then hr.r1 else hr.r2
  else
    if Nat.beq i 3 then hr.r3 else if Nat.beq i 4 then hr.r4 else hr.r5

private theorem hexGetF_eq (hr : HexRow) (m : Fin 6) : hexGetF hr m = hr.get m := by
  match m with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => omega

@[inline] def selectShiftF (qs : QuerySpec) (shiftId : Fin 4) : ℤ :=
  let i := shiftId.val
  if Nat.ble i 1 then (if Nat.beq i 0 then z0 else Int.neg qs.c0Lo)
  else (if Nat.beq i 2 then Int.neg qs.c1Lo else Int.neg qs.c2Lo)

private theorem selectShiftF_eq (qs : QuerySpec) (shiftId : Fin 4) :
    selectShiftF qs shiftId = selectShift qs shiftId := by
  match shiftId with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | ⟨_ + 4, h⟩ => omega

@[inline] def evalExcessF (qs : QuerySpec) (shift : ℤ) (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) : ℤ :=
  let a0 := Int.add qs.c0Lo shift; let b0 := Int.add qs.c0Hi shift
  let t0 := cdiv (imax (imax (Int.mul a0 f0.1) (Int.mul a0 f0.2)) (imax (Int.mul b0 f0.1) (Int.mul b0 f0.2))) zS
  let a1 := Int.add qs.c1Lo shift; let b1 := Int.add qs.c1Hi shift
  let t1 := cdiv (imax (imax (Int.mul a1 f1.1) (Int.mul a1 f1.2)) (imax (Int.mul b1 f1.1) (Int.mul b1 f1.2))) zS
  let a2 := Int.add qs.c2Lo shift; let b2 := Int.add qs.c2Hi shift
  let t2 := cdiv (imax (imax (Int.mul a2 f2.1) (Int.mul a2 f2.2)) (imax (Int.mul b2 f2.1) (Int.mul b2 f2.2))) zS
  Int.add (Int.add (Int.add (Int.sub uVal qs.offLo) t0) t1) t2

private theorem evalExcessF_eq (qs : QuerySpec) (shift : ℤ) (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) :
    evalExcessF qs shift f0 f1 f2 uVal = evalShiftedExcess qs shift f0 f1 f2 uVal := by
  unfold evalExcessF evalShiftedExcess max4Int
  simp only [int_add_eq, int_sub_eq, int_mul_eq, imax_eq, cdiv_eq]
  rfl

def verifyCellSidesEP (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (rtX rtY : RotTick) (negTwoTol c2 s2 : ℤ) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    List SideChoices → List SideCodeCert → Bool
  | [], [] => true
  | sc :: scs, scc :: sccs =>
    let qs := sideGetF sc scc.choice
    let shift := selectShiftF qs scc.shiftId
    if ilt shift zShiftLo || ilt zShiftHi shift then false
    else
      withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 fun vx1 vx2 =>
      withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 fun vy1 vy2 =>
      match evalSupEP eps bp act vx1 vx2 scc.witX, evalSupEP eps bp act vy1 vy2 scc.witY with
      | some ux, some uy =>
        ilt (evalExcessF qs shift fx0 fx1 fx2 ux) negTwoTol &&
        ilt (evalExcessF qs shift fy0 fy1 fy2 uy) negTwoTol &&
        verifyCellSidesEP eps bp act rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs
      | _, _ => false
  | _, _ => false

private theorem verifyCellSidesEP_eq (s : SegsT) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (x y tol : ℤ) (j : Fin 6) (flipNeg : Bool) (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    ∀ (scs : List SideChoices) (sccs : List SideCodeCert),
      withRotTick x (fun rtX => withRotTick y (fun rtY =>
        verifyCellSidesEP (mkEndPts8 s b) bp act rtX rtY (-(z2 * tol))
          (cos2F j) (sin2F j) flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs)) =
      verifyCellSides s.get b.toBox5 bpArr actArr x y tol j flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs
  | [], [] => by unfold withRotTick; simp [withStrictInt_eq, verifyCellSidesEP, verifyCellSides]
  | [], _ :: _ => by unfold withRotTick; simp [withStrictInt_eq, verifyCellSidesEP, verifyCellSides]
  | _ :: _, [] => by unfold withRotTick; simp [withStrictInt_eq, verifyCellSidesEP, verifyCellSides]
  | sc :: scs, scc :: sccs => by
    have hrt : ∀ {α : Type} (t : ℤ) (f : RotTick → α), withRotTick t f = f (withRotTick t id) := by
      intro α t f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
    rw [hrt x, hrt y]
    dsimp only [verifyCellSidesEP, verifyCellSides]
    rw [sideGetF_eq, selectShiftF_eq, ilt_eq, ilt_eq]
    have hsh1 : zShiftLo = -7000000000 := rfl
    have hsh3 : zShiftHi = 7000000000 := rfl
    rw [hsh1, hsh3]
    cases (decide (selectShift (sc.get scc.choice) scc.shiftId < -7000000000) ||
        decide (7000000000 < selectShift (sc.get scc.choice) scc.shiftId))
    · let qs := sc.get scc.choice
      have hvX := withRotTick_vec_eq (α := Bool) qs.qx19 qs.qy19 x j flipNeg
      have hvY := withRotTick_vec_eq (α := Bool) qs.qx19 qs.qy19 y j flipNeg
      rw [← hrt x (fun rtX => withRotVecAt rtX (cos2F j) (sin2F j) flipNeg qs.qx19 qs.qy19 _)]
      rw [hvX]
      rw [← hrt y (fun rtY => withRotVecAt rtY (cos2F j) (sin2F j) flipNeg qs.qx19 qs.qy19 _)]
      rw [hvY]
      rw [evalSupEP_eq s b hbp hact, evalSupEP_eq s b hbp hact]
      have ih := verifyCellSidesEP_eq s b hbp hact x y tol j flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs
      rw [hrt x, hrt y] at ih
      cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg).1 (rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg).2 scc.witX <;> try rfl
      cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg).1 (rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg).2 scc.witY <;> try rfl
      dsimp only; rw [ih, evalExcessF_eq, evalExcessF_eq, ilt_eq, ilt_eq]
      have hnt : -(z2 * tol) = -2 * tol := by change -(2 * tol) = -2 * tol; omega
      rw [hnt]
    · rfl

def verifyFixedEP (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) (rt0 : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) :
    List SideChoices → List SupportWitness → Bool
  | [], [] => true
  | sc :: scs, wit :: wits =>
    let qs := sc.ch0
    withRotVecAt rt0 c2 s2 flipNeg qs.qx19 qs.qy19 fun vx vy =>
    match evalSupEP eps bp act vx vy wit with
    | none => false
    | some uVal => ile uVal qs.offLo && verifyFixedEP eps bp act rt0 c2 s2 flipNeg scs wits
  | _, _ => false

private theorem verifyFixedEP_eq (s : SegsT) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (j : Fin 6) (flipNeg : Bool) :
    ∀ (scs : List SideChoices) (wits : List SupportWitness),
      withRotTick z0 (fun rt0 => verifyFixedEP (mkEndPts8 s b) bp act rt0 (cos2F j) (sin2F j) flipNeg scs wits) =
      verifyFixedSides s.get b.toBox5 bpArr actArr j flipNeg scs wits
  | [], [] => by unfold withRotTick; simp [withStrictInt_eq, verifyFixedEP, verifyFixedSides]
  | [], _ :: _ => by unfold withRotTick; simp [withStrictInt_eq, verifyFixedEP, verifyFixedSides]
  | _ :: _, [] => by unfold withRotTick; simp [withStrictInt_eq, verifyFixedEP, verifyFixedSides]
  | sc :: scs, wit :: wits => by
    have hrt : ∀ {α : Type} (f : RotTick → α), withRotTick z0 f = f (withRotTick z0 id) := by
      intro α f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
    rw [hrt]
    dsimp only [verifyFixedEP, verifyFixedSides]
    rw [← hrt (fun rt0 => withRotVecAt rt0 (cos2F j) (sin2F j) flipNeg sc.ch0.qx19 sc.ch0.qy19 _)]
    rw [withRotTick_vec_eq, evalSupEP_eq s b hbp hact]
    have ih := verifyFixedEP_eq s b hbp hact j flipNeg scs wits
    rw [hrt] at ih
    have hz0 : z0 = 0 := rfl
    rw [hz0] at ih ⊢
    cases evalSupportUpper s.get b.toBox5 bpArr actArr (rotBaseModeVec sc.ch0.qx19 sc.ch0.qy19 0 j flipNeg).1 (rotBaseModeVec sc.ch0.qx19 sc.ch0.qy19 0 j flipNeg).2 wit with
    | none => rfl
    | some uVal => dsimp only; rw [ih, ile_eq]

def nextJ2 (j : Fin 6) (flipNeg : Bool) : Fin 6 :=
  match j.val, flipNeg with
  | 0, true => 4 | 1, true => 5 | 2, true => 0 | 3, true => 1 | 4, true => 2 | _, true => 3
  | 0, false => 2 | 1, false => 3 | 2, false => 4 | 3, false => 5 | 4, false => 0 | _, false => 1

def nextJ4 (j : Fin 6) (flipNeg : Bool) : Fin 6 :=
  match j.val, flipNeg with
  | 0, true => 2 | 1, true => 3 | 2, true => 4 | 3, true => 5 | 4, true => 0 | _, true => 1
  | 0, false => 4 | 1, false => 5 | 2, false => 0 | 3, false => 1 | 4, false => 2 | _, false => 3

private theorem nextJ2_eq : ∀ (j : Fin 6) (flipNeg : Bool),
    nextJ2 j flipNeg = (if flipNeg then j - 2 else j + 2) := by decide

private theorem nextJ4_eq : ∀ (j : Fin 6) (flipNeg : Bool),
    nextJ4 j flipNeg = (if flipNeg then j - 4 else j + 4) := by decide

def verifyCellsEP (eps : EndPts8) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (startPos : Bool) (x : ℤ) (hrX : HexRow) : List BracketCell → Bool
  | [] => false
  | [cell] =>
    let y := cell.tickRight
    let dx := Int.sub y x
    if ile y x || ilt z512 dx then false
    else match evalHexRowEP eps bp act y cell.rightHexWits with
      | none => false
      | some hrY =>
        let endOk := if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY)
        if !endOk then false
        else
          withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
          match cell.kind with
          | .noRoot => ilt tol (imin (mismLoF hrX) (mismLoF hrY)) || ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := nextJ2 j flipNeg; let j4 := nextJ4 j flipNeg
            withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
            withRotTick x fun rtX =>
            withRotTick y fun rtY =>
              verifyCellSidesEP eps bp act rtX rtY n2t (cos2F j) (sin2F j) flipNeg
                (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4) st sccs
  | cell :: next :: rest =>
    let y := cell.tickRight
    let dx := Int.sub y x
    if ile y x || ilt z512 dx then false
    else match evalHexRowEP eps bp act y cell.rightHexWits with
      | none => false
      | some hrY =>
        withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
        let ok := match cell.kind with
          | .noRoot => ilt tol (imin (mismLoF hrX) (mismLoF hrY)) || ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := nextJ2 j flipNeg; let j4 := nextJ4 j flipNeg
            withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
            withRotTick x fun rtX =>
            withRotTick y fun rtY =>
              verifyCellSidesEP eps bp act rtX rtY n2t (cos2F j) (sin2F j) flipNeg
                (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4) st sccs
        ok && verifyCellsEP eps st bp act startPos y hrY (next :: rest)

private theorem verifyCellsEP_eq (s : SegsT) (st : List SideChoices) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (startPos : Bool) :
    ∀ (cells : List BracketCell) (x : ℤ) (hrX : HexRow),
      verifyCellsEP (mkEndPts8 s b) st bp act startPos x hrX cells =
      verifyBracketCells s.get st b.toBox5 bpArr actArr startPos x hrX cells
  | [], _, _ => rfl
  | [cell], x, hrX => by
    dsimp only [verifyCellsEP, verifyBracketCells]
    simp only [withStrictInt_eq, ile_eq, ilt_eq, imin_eq, imax_eq, cdiv_eq,
      int_sub_eq, int_mul_eq, int_neg_eq, evalHexRowEP_eq s b hbp hact]
    have htol : zS * ((cell.tickRight - x) * (cell.tickRight - x)) =
        gridS * (cell.tickRight - x) * (cell.tickRight - x) :=
      (Int.mul_assoc gridS (cell.tickRight - x) (cell.tickRight - x)).symm
    have hmL : ∀ hr, mismLoF hr = mismLo hr := fun _ => rfl
    have hmH : ∀ hr, mismHiF hr = mismHi hr := fun _ => rfl
    have hz0 : z0 = 0 := rfl
    have hz512 : z512 = 512 := rfl
    have hzT2 : zT2 = 32768 * 32768 := rfl
    rw [hz0, hz512, hzT2, htol]
    cases (decide (cell.tickRight ≤ x) || decide (512 < cell.tickRight - x))
    · cases evalHexRow s.get b.toBox5 bpArr actArr cell.tickRight cell.rightHexWits with
      | none => rfl
      | some hrY =>
        dsimp only
        simp only [hmL, hmH]
        cases (if startPos = true then decide (mismHi hrY < 0) else decide (0 < mismLo hrY))
        · rfl
        · cases cell.kind with
          | noRoot => rfl
          | placed mode sccs =>
            dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [hexGetF_eq, nextJ2_eq, nextJ4_eq]
            exact verifyCellSidesEP_eq s b hbp hact x cell.tickRight
              (ceilDiv (gridS * (cell.tickRight - x) * (cell.tickRight - x)) (32768 * 32768))
              (modeSpec mode).1 (modeSpec mode).2 _ _ _ _ _ _ st sccs
    · rfl
  | cell :: next :: rest, x, hrX => by
    have ih := verifyCellsEP_eq s st b hbp hact startPos (next :: rest) cell.tickRight
    dsimp only [verifyCellsEP, verifyBracketCells]
    simp only [withStrictInt_eq, ile_eq, ilt_eq, imin_eq, imax_eq, cdiv_eq,
      int_sub_eq, int_mul_eq, int_neg_eq, evalHexRowEP_eq s b hbp hact]
    have htol : zS * ((cell.tickRight - x) * (cell.tickRight - x)) =
        gridS * (cell.tickRight - x) * (cell.tickRight - x) :=
      (Int.mul_assoc gridS (cell.tickRight - x) (cell.tickRight - x)).symm
    have hmL : ∀ hr, mismLoF hr = mismLo hr := fun _ => rfl
    have hmH : ∀ hr, mismHiF hr = mismHi hr := fun _ => rfl
    have hz512 : z512 = 512 := rfl
    have hzT2 : zT2 = 32768 * 32768 := rfl
    rw [hz512, hzT2, htol]
    cases (decide (cell.tickRight ≤ x) || decide (512 < cell.tickRight - x))
    · cases evalHexRow s.get b.toBox5 bpArr actArr cell.tickRight cell.rightHexWits with
      | none => rfl
      | some hrY =>
        dsimp only
        rw [ih hrY]
        simp only [hmL, hmH]
        cases cell.kind with
        | noRoot => rfl
        | placed mode sccs =>
          simp only [hexGetF_eq, nextJ2_eq, nextJ4_eq]
          rw [verifyCellSidesEP_eq s b hbp hact x cell.tickRight
            (ceilDiv (gridS * (cell.tickRight - x) * (cell.tickRight - x)) (32768 * 32768))
            (modeSpec mode).1 (modeSpec mode).2 _ _ _ _ _ _ st sccs]
    · rfl

def verifyLeafF (segs : SegsT) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : PlacementCert) : Bool :=
  withEndPts8 segs b fun eps =>
    match cert with
    | .fixed mode sws =>
      let (j, flipNeg) := modeSpec mode
      withRotTick z0 fun rt0 =>
        verifyFixedEP eps bp act rt0 (cos2F j) (sin2F j) flipNeg st sws
    | .bracket ts sp hw cells =>
      match evalHexRowEP eps bp act ts hw with
      | none => false
      | some hrS =>
        let sOk := if sp then ilt z0 (mismLoF hrS) else ilt (mismHiF hrS) z0
        sOk && verifyCellsEP eps st bp act sp ts hrS cells

private theorem verifyLeafF_eq (s : SegsT) (st : List SideChoices) (b : BoxT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (cert : PlacementCert) :
    verifyLeafF s st bp act b cert = verifyPlacementLeaf s.get st bpArr b.toBox5 actArr cert := by
  unfold verifyLeafF verifyPlacementLeaf
  rw [withEndPts8_eq]
  cases cert with
  | fixed mode sws =>
    dsimp only
    exact verifyFixedEP_eq s b hbp hact (modeSpec mode).1 (modeSpec mode).2 st sws
  | bracket ts sp hw cells =>
    dsimp only
    rw [evalHexRowEP_eq s b hbp hact]
    cases evalHexRow s.get b.toBox5 bpArr actArr ts hw with
    | none => rfl
    | some hrS =>
      dsimp only
      rw [verifyCellsEP_eq s st b hbp hact sp cells ts hrS, ilt_eq, ilt_eq]
      rfl

def evalRuleF (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) : RuleWitness → Option (Fin 5 × Fin 5 × ℤ × ℤ × ℤ)
  | .pairDiam m k ux uy N =>
    if ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) then
      let sm := segs.get m; let sk := segs.get k
      some (sm.varId, sk.varId,
            Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy),
            Int.sub (Int.neg (Int.mul ux sk.dx)) (Int.mul uy sk.dy),
            Int.mul (Int.add (Int.sub (Int.sub (Int.mul zS N) (Int.mul ux (Int.sub sm.x sk.x)))
                      (Int.mul uy (Int.sub sm.y sk.y))) (Int.ofNat (4 * (ux.natAbs + uy.natAbs)))) zS)
    else none
  | .basePlane idx m =>
    match bp.find? idx with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs.get m
      some (sm.varId, sm.varId, Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy), z0,
            Int.mul (Int.add (Int.sub (Int.sub h (Int.mul sm.x ux)) (Int.mul sm.y uy))
                      (Int.ofNat (2 * (ux.natAbs + uy.natAbs)))) zS)
  | .activePlane idx m =>
    match act.find? idx with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs.get m
      some (sm.varId, sm.varId, Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy), z0,
            Int.mul (Int.add (Int.sub (Int.sub h (Int.mul sm.x ux)) (Int.mul sm.y uy))
                      (Int.ofNat (2 * (ux.natAbs + uy.natAbs)))) zS)

private theorem evalRuleF_eq (s : SegsT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (rw : RuleWitness) :
    evalRuleF s bp act rw = evalRuleWitness s.get bpArr actArr rw := by
  cases rw with
  | pairDiam m k ux uy N =>
    dsimp only [evalRuleF, evalRuleWitness]
    simp only [ile_eq, int_add_eq, int_sub_eq, int_mul_eq, int_neg_eq]
    have h1 : Int.ofNat (4 * (ux.natAbs + uy.natAbs)) = 4 * Int.ofNat (ux.natAbs + uy.natAbs) := rfl
    have h2 : -(ux * (s.get k).dx) = -ux * (s.get k).dx := Int.neg_mul_eq_neg_mul ux (s.get k).dx
    rw [h1, h2]; rfl
  | basePlane idx m =>
    dsimp only [evalRuleF, evalRuleWitness]
    rw [hbp idx]
    cases bpArr[idx]? with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      simp only [int_add_eq, int_sub_eq, int_mul_eq]
      have h1 : Int.ofNat (2 * (ux.natAbs + uy.natAbs)) = 2 * Int.ofNat (ux.natAbs + uy.natAbs) := rfl
      rw [h1]; rfl
  | activePlane idx m =>
    dsimp only [evalRuleF, evalRuleWitness]
    rw [hact idx]
    cases actArr[idx]? with
    | none => rfl
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      simp only [int_add_eq, int_sub_eq, int_mul_eq]
      have h1 : Int.ofNat (2 * (ux.natAbs + uy.natAbs)) = 2 * Int.ofNat (ux.natAbs + uy.natAbs) := rfl
      rw [h1]; rfl

def applyRuleF (b : BoxT) (r : Fin 5 × Fin 5 × ℤ × ℤ × ℤ) : Option BoxT :=
  let (i, j, e, f, c) := r
  let bj := b.get j; let bi := b.get i
  let A := Int.sub c (Int.mul f (if ile z0 f then bj.1 else bj.2))
  let b1? :=
    if ilt z0 e then
      let nhi := imin bi.2 (cdiv A e)
      if ile bi.1 nhi then b.setSome i bi.1 nhi else none
    else if ilt e z0 then
      let nlo := imax bi.1 (fdiv A e)
      if ile nlo bi.2 then b.setSome i nlo bi.2 else none
    else if ile z0 A then some b else none
  match b1? with
  | none => none
  | some b1 =>
    let bi' := b1.get i; let bj' := b1.get j
    let B := Int.sub c (Int.mul e (if ile z0 e then bi'.1 else bi'.2))
    if ilt z0 f then
      let nhi := imin bj'.2 (cdiv B f)
      if ile bj'.1 nhi then b1.setSome j bj'.1 nhi else none
    else if ilt f z0 then
      let nlo := imax bj'.1 (fdiv B f)
      if ile nlo bj'.2 then b1.setSome j nlo bj'.2 else none
    else if ile z0 B then some b1 else none

private theorem applyAxis_map (b : BoxT) (i : Fin 5) (e A : ℤ) :
    (let bi := b.get i
     if ilt z0 e then
       let nhi := imin bi.2 (cdiv A e)
       if ile bi.1 nhi then b.setSome i bi.1 nhi else none
     else if ilt e z0 then
       let nlo := imax bi.1 (fdiv A e)
       if ile nlo bi.2 then b.setSome i nlo bi.2 else none
     else if ile z0 A then some b else none).map BoxT.toBox5 =
    (if 0 < e then
       let nhi := min (b.toBox5 i).2 (ceilDiv A e)
       if (b.toBox5 i).1 > nhi then none else some (Function.update b.toBox5 i ((b.toBox5 i).1, nhi))
     else if e < 0 then
       let nlo := max (b.toBox5 i).1 (floorDiv A e)
       if nlo > (b.toBox5 i).2 then none else some (Function.update b.toBox5 i (nlo, (b.toBox5 i).2))
     else if A < 0 then none else some b.toBox5) := by
  have hset : ∀ (k : Fin 5) (lo hi : ℤ), b.setSome k lo hi = some (b.set k lo hi) := by
    intro k lo hi; unfold BoxT.setSome; rw [BoxT.withSet_eq]
  dsimp only [BoxT.toBox5]
  simp only [hset, ile_eq, ilt_eq, imin_eq, imax_eq, cdiv_eq, fdiv_eq]
  have hz0 : z0 = 0 := rfl; rw [hz0]
  by_cases he1 : (0 : ℤ) < e
  · simp only [he1, decide_true, ↓reduceIte]
    by_cases hle : (b.get i).1 ≤ min (b.get i).2 (ceilDiv A e)
    · have hng : ¬(min (b.get i).2 (ceilDiv A e) < (b.get i).1) := by omega
      simp [hle, hng, BoxT.set_toBox5]
    · have hg : min (b.get i).2 (ceilDiv A e) < (b.get i).1 := by omega
      simp [hle, hg]
  · simp only [he1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases he2 : e < 0
    · simp only [he2, decide_true, ↓reduceIte]
      by_cases hle : max (b.get i).1 (floorDiv A e) ≤ (b.get i).2
      · have hng : ¬((b.get i).2 < max (b.get i).1 (floorDiv A e)) := by omega
        simp [hle, hng, BoxT.set_toBox5]
      · have hg : (b.get i).2 < max (b.get i).1 (floorDiv A e) := by omega
        simp [hle, hg]
    · simp only [he2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : (0 : ℤ) ≤ A
      · have hnA : ¬(A < 0) := by omega
        simp [hA, hnA]
      · have hltA : A < 0 := by omega
        simp [hA, hltA]

private theorem applyRuleF_map (b : BoxT) (r : Fin 5 × Fin 5 × ℤ × ℤ × ℤ) :
    (applyRuleF b r).map BoxT.toBox5 = applyOneRule b.toBox5 r := by
  rcases r with ⟨i, j, e, f, c⟩
  unfold applyRuleF applyOneRule
  dsimp only
  have hA_eq : Int.sub c (Int.mul f (if ile z0 f then (b.get j).1 else (b.get j).2)) =
      c - f * (if 0 ≤ f then (b.toBox5 j).1 else (b.toBox5 j).2) := by
    by_cases hf : (0 : ℤ) ≤ f <;> simp [int_sub_eq, ile_eq, z0, BoxT.toBox5, hf]
  rw [hA_eq]
  let A := c - f * (if 0 ≤ f then (b.toBox5 j).1 else (b.toBox5 j).2)
  have h1 := applyAxis_map b i e A
  dsimp only at h1
  revert h1
  generalize (if ilt z0 e = true then _ else _) = o1
  generalize (if 0 < e then _ else _) = o2
  intro h12
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => simp at h12
  | some b1 =>
    cases o2 with
    | none => simp at h12
    | some b1' =>
      simp only [Option.map_some, Option.some.injEq] at h12
      subst h12
      dsimp only
      have hB_eq : Int.sub c (Int.mul e (if ile z0 e then (b1.get i).1 else (b1.get i).2)) =
          c - e * (if 0 ≤ e then (b1.toBox5 i).1 else (b1.toBox5 i).2) := by
        by_cases he : (0 : ℤ) ≤ e <;> simp [int_sub_eq, ile_eq, z0, BoxT.toBox5, he]
      rw [hB_eq]
      exact applyAxis_map b1 j f _

def symRuleF : Fin 5 × Fin 5 × ℤ × ℤ × ℤ := (3, 0, .ofNat 1, .negSucc 0, z0)

def contractF (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) : BoxT → List RuleWitness → Option BoxT
  | b, [] => some b
  | b, rw :: rest =>
    match evalRuleF segs bp act rw with
    | none => contractF segs bp act b rest
    | some r => match applyRuleF b r with | none => none | some b' => contractF segs bp act b' rest

private theorem contractF_map (s : SegsT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?) :
    ∀ (b : BoxT) (steps : List RuleWitness),
      (contractF s bp act b steps).map BoxT.toBox5 = contractWithSteps s.get bpArr actArr b.toBox5 steps
  | b, [] => rfl
  | b, rw :: rest => by
    unfold contractF contractWithSteps
    rw [evalRuleF_eq s hbp hact rw]
    cases evalRuleWitness s.get bpArr actArr rw with
    | none => exact contractF_map s hbp hact b rest
    | some r =>
      dsimp only
      have hm := applyRuleF_map b r
      cases hAp : applyRuleF b r with
      | none =>
        rw [hAp] at hm
        change none = applyOneRule b.toBox5 r at hm
        rw [← hm]; rfl
      | some b' =>
        rw [hAp] at hm
        change some b'.toBox5 = applyOneRule b.toBox5 r at hm
        rw [← hm]; dsimp only
        exact contractF_map s hbp hact b' rest

def evalContractSymF (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List RuleWitness) : Option BoxT :=
  match (if useSym then applyRuleF b symRuleF else some b) with
  | none => none
  | some b1 =>
    match contractF segs bp act b1 steps with
    | none => none
    | some b2 => if useSym then applyRuleF b2 symRuleF else some b2

private theorem evalContractSymF_map (useSym : Bool) (s : SegsT)
    {bp act : PTree (ℤ × ℤ × ℤ)} {bpArr actArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) (hact : ∀ k, act.find? k = actArr[k]?)
    (b : BoxT) (steps : List RuleWitness) :
    (evalContractSymF useSym s bp act b steps).map BoxT.toBox5 =
      evalContractSym useSym s.get bpArr b.toBox5 actArr steps := by
  unfold evalContractSymF evalContractSym
  have hsym : symRuleF = (3, 0, 1, -1, 0) := rfl
  cases useSym
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc := contractF_map s hbp hact b steps
    cases hC : contractF s bp act b steps with
    | none => rw [hC] at hc; change none = contractWithSteps _ _ _ _ _ at hc; rw [← hc]; rfl
    | some b2 => rw [hC] at hc; change some b2.toBox5 = contractWithSteps _ _ _ _ _ at hc; rw [← hc]; rfl
  · simp only [↓reduceIte, hsym]
    have h1 := applyRuleF_map b (3, 0, 1, -1, 0)
    cases hA : applyRuleF b (3, 0, 1, -1, 0) with
    | none => rw [hA] at h1; change none = applyOneRule _ _ at h1; rw [← h1]; rfl
    | some b1 =>
      rw [hA] at h1; change some b1.toBox5 = applyOneRule _ _ at h1; rw [← h1]; dsimp only
      have h2 := contractF_map s hbp hact b1 steps
      cases hC : contractF s bp act b1 steps with
      | none => rw [hC] at h2; change none = contractWithSteps _ _ _ _ _ at h2; rw [← h2]; rfl
      | some b2 =>
        rw [hC] at h2; change some b2.toBox5 = contractWithSteps _ _ _ _ _ at h2; rw [← h2]; dsimp only
        exact applyRuleF_map b2 (3, 0, 1, -1, 0)

def verifyNodeF (useSym : Bool) (segs : SegsT) (st : List SideChoices) (bp : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) : CertNode PlacementCert → Bool
  | .empty steps =>
    (evalContractSymF useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalContractSymF useSym segs bp act b steps with
    | none => true
    | some b' => verifyLeafF segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalContractSymF useSym segs bp act b steps with
    | none => true
    | some b' =>
      let iv := b'.get j
      withStrictInt (fdiv (Int.add iv.1 iv.2) z2) fun mid =>
        ilt iv.1 mid && ilt mid iv.2 &&
        b'.withSet j iv.1 mid (fun bL => verifyNodeF useSym segs st bp bL act actLen left) &&
        b'.withSet j mid iv.2 (fun bR => verifyNodeF useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalContractSymF useSym segs bp act b steps with
    | none => true
    | some b' =>
      let lim := Int.mul zS N
      Nat.ble actLen 4000 &&
      ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) &&
      ilt z0 M && ilt M lim &&
      withStrictInt (Int.sub lim M) fun mr =>
        verifyNodeF useSym segs st bp b' (act.insert actLen (ux, uy, M)) (actLen + 1) left &&
        verifyNodeF useSym segs st bp b' (act.insert actLen (Int.neg ux, Int.neg uy, mr)) (actLen + 1) right

def checkSplitVarF (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List RuleWitness) (j : Fin 5) (bL bR : BoxT) : Bool :=
  match evalContractSymF useSym segs bp act b steps with
  | none => true
  | some b' =>
    let iv := b'.get j
    withStrictInt (fdiv (Int.add iv.1 iv.2) z2) fun mid =>
      ilt iv.1 mid && ilt mid iv.2 &&
      (b'.set j iv.1 mid == bL) &&
      (b'.set j mid iv.2 == bR)

theorem certNodeF_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List RuleWitness} {j : Fin 5}
    {left right : CertNode PlacementCert}
    (hL : verifyNodeF useSym segs st bp bL act actLen left = true)
    (hR : verifyNodeF useSym segs st bp bR act actLen right = true)
    (hStep : checkSplitVarF useSym segs bp act b steps j bL bR = true) :
    verifyNodeF useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  unfold checkSplitVarF at hStep
  unfold verifyNodeF
  cases hEv : evalContractSymF useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [withStrictInt_eq] at hStep ⊢
    rw [BoxT.withSet_eq, BoxT.withSet_eq]
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨h1, h2⟩, heL⟩, heR⟩
    rw [heL, heR]
    exact ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩

def checkSplitPlaneF (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (b : BoxT) (steps : List RuleWitness) (ux uy N M : ℤ)
    (bMid : BoxT) (actL actR : PTree (ℤ × ℤ × ℤ)) : Bool :=
  match evalContractSymF useSym segs bp act b steps with
  | none => true
  | some b' =>
    let lim := Int.mul zS N
    Nat.ble actLen 4000 &&
    ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) &&
    ilt z0 M && ilt M lim &&
    (b' == bMid) &&
    withStrictInt (Int.sub lim M) fun mr =>
      (act.insert actLen (ux, uy, M) == actL) &&
      (act.insert actLen (Int.neg ux, Int.neg uy, mr) == actR)

theorem certNodeF_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List RuleWitness} {ux uy N M : ℤ}
    {left right : CertNode PlacementCert}
    (hL : verifyNodeF useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyNodeF useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkSplitPlaneF useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyNodeF useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  unfold checkSplitPlaneF at hStep
  unfold verifyNodeF
  cases hEv : evalContractSymF useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [withStrictInt_eq] at hStep ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hb⟩, haL, haR⟩
    rw [hb, haL, haR]
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hL, hR⟩

theorem verifyNodeF_sound (useSym : Bool) (s : SegsT) (st : List SideChoices)
    {bp : PTree (ℤ × ℤ × ℤ)} {bpArr : Array (ℤ × ℤ × ℤ)}
    (hbp : ∀ k, bp.find? k = bpArr[k]?) :
    ∀ (node : CertNode PlacementCert) (b : BoxT)
      (act : PTree (ℤ × ℤ × ℤ)) (actArr : Array (ℤ × ℤ × ℤ)),
      (∀ k, act.find? k = actArr[k]?) →
      verifyNodeF useSym s st bp b act actArr.size node = true →
      verifyCertNodeOptSym useSym s.get bpArr
        (fun b5 a c => verifyPlacementLeaf s.get st bpArr b5 a c) b.toBox5 actArr node = true
  | .empty steps, b, act, actArr, hact, hok => by
    unfold verifyNodeF at hok
    unfold verifyCertNodeOptSym
    change (match evalContractSym useSym s.get bpArr b.toBox5 actArr steps with | none => true | some _ => false) = true
    have hm := evalContractSymF_map useSym s hbp hact b steps
    cases hEv : evalContractSymF useSym s bp act b steps with
    | none => rw [hEv] at hm; change none = evalContractSym _ _ _ _ _ _ at hm; rw [← hm]
    | some _ => rw [hEv] at hok; simp at hok
  | .leaf steps cert, b, act, actArr, hact, hok => by
    unfold verifyNodeF at hok
    unfold verifyCertNodeOptSym
    change (match evalContractSym useSym s.get bpArr b.toBox5 actArr steps with | none => true | some b' => _) = true
    have hm := evalContractSymF_map useSym s hbp hact b steps
    cases hEv : evalContractSymF useSym s bp act b steps with
    | none => rw [hEv] at hm; change none = evalContractSym _ _ _ _ _ _ at hm; rw [← hm]
    | some b' =>
      rw [hEv] at hm hok
      simp only [Option.map_some] at hm
      rw [← hm]
      dsimp only at hok ⊢
      rw [← verifyLeafF_eq s st b' hbp hact cert]
      exact hok
  | .splitVar steps j left right, b, act, actArr, hact, hok => by
    unfold verifyNodeF at hok
    unfold verifyCertNodeOptSym
    change (match evalContractSym useSym s.get bpArr b.toBox5 actArr steps with | none => true | some b' => _) = true
    have hm := evalContractSymF_map useSym s hbp hact b steps
    cases hEv : evalContractSymF useSym s bp act b steps with
    | none => rw [hEv] at hm; change none = evalContractSym _ _ _ _ _ _ at hm; rw [← hm]
    | some b' =>
      rw [hEv] at hm hok
      simp only [Option.map_some] at hm
      rw [← hm]
      dsimp only at hok ⊢
      rw [withStrictInt_eq, BoxT.withSet_eq, BoxT.withSet_eq] at hok
      simp only [Bool.and_eq_true, ilt_eq, fdiv_eq, int_add_eq] at hok ⊢
      rcases hok with ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩
      have hz2 : z2 = 2 := rfl; rw [hz2] at h1 h2 hL hR
      have hL' := verifyNodeF_sound useSym s st hbp left _ act actArr hact hL
      have hR' := verifyNodeF_sound useSym s st hbp right _ act actArr hact hR
      rw [BoxT.set_toBox5] at hL' hR'
      exact ⟨⟨⟨h1, h2⟩, hL'⟩, hR'⟩
  | .splitPlane steps ux uy N M left right, b, act, actArr, hact, hok => by
    unfold verifyNodeF at hok
    unfold verifyCertNodeOptSym
    change (match evalContractSym useSym s.get bpArr b.toBox5 actArr steps with | none => true | some b' => _) = true
    have hm := evalContractSymF_map useSym s hbp hact b steps
    cases hEv : evalContractSymF useSym s bp act b steps with
    | none => rw [hEv] at hm; change none = evalContractSym _ _ _ _ _ _ at hm; rw [← hm]
    | some b' =>
      rw [hEv] at hm hok
      simp only [Option.map_some] at hm
      rw [← hm]
      dsimp only at hok ⊢
      rw [withStrictInt_eq] at hok
      simp only [Bool.and_eq_true, nat_ble_eq, ile_eq, ilt_eq, int_mul_eq, int_add_eq, int_sub_eq, int_neg_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨hsz, h1⟩, h2⟩, h3⟩, h4⟩, hL, hR⟩
      dsimp only [z0, zS, gridS] at h1 h2 h3 h4 hL hR ⊢
      have hpush_find : ∀ (v : ℤ × ℤ × ℤ) (k : Nat),
          (act.insert actArr.size v).find? k = (actArr.push v)[k]? := by
        intro v k
        rw [PTree.find_insert act actArr.size k v (by omega), Array.getElem?_push]
        by_cases hk : k = actArr.size
        · simp [hk]
        · simp [hk, hact k]
      have hszL : actArr.size + 1 = (actArr.push (ux, uy, M)).size := by simp
      have hszR : actArr.size + 1 = (actArr.push (-ux, -uy, gridS * N - M)).size := by simp
      rw [hszL] at hL
      rw [hszR] at hR
      have hL' := verifyNodeF_sound useSym s st hbp left b' _ _ (hpush_find (ux, uy, M)) hL
      have hR' := verifyNodeF_sound useSym s st hbp right b' _ _ (hpush_find (-ux, -uy, gridS * N - M)) hR
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨decide_eq_true (by omega), decide_eq_true h2⟩, decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩, hL'⟩, hR'⟩

theorem pairJobF_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices} {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {tree : CertNode PlacementCert}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyNodeF useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 tree = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, tree⟩ = true := by
  refine pairJob_intro (mkPairSegs_valid hQi hYm) ?_
  have hseg_eq : (mkPairSegsT sQi sYm).get = mkPairSegs sQi sYm := by
    funext m; exact mkPairSegsT_get sQi sYm m
  have hbp_find : ∀ k, bp.find? k = (Array.mk bpList)[k]? := by
    intro k
    rw [hBp, ptreeOfList_find bpList (of_decide_eq_true hLen) k]
    simp
  have hact_find : ∀ k, (PTree.empty : PTree (ℤ × ℤ × ℤ)).find? k = (#[] : Array (ℤ × ℤ × ℤ))[k]? := by
    intro k
    unfold PTree.find?
    rw [ptree_findF_empty 12 k]
    simp
  have hsound := verifyNodeF_sound useSym (mkPairSegsT sQi sYm) st hbp_find tree initBoxT .empty #[] hact_find hTree
  rwa [hseg_eq, initBoxT_toBox5] at hsound

end TruthMines.LebesgueUniversalCovering
