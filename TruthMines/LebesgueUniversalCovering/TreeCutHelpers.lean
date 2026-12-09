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

end TruthMines.LebesgueUniversalCovering
