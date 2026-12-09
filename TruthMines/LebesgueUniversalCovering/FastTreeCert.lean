import TruthMines.LebesgueUniversalCovering.TreeCutHelpers

/-!
# Witness-Deduplicated Fast Kernel Evaluator for Multi-Stage Certificate Trees

This module provides a zero-`Fin`, witness-deduplicated certificate AST (`FastNode`) together with:
1. Leaf-level deduplicated plane-source and polar-cone pools (`PTree`), evaluating each distinct
   support plane and cone determinant once per leaf rather than once per `(cell, side, endpoint)`.
2. O(1) interval-product upper bounds (`maxProdIv`, 1 multiplication instead of 4 when `lo ≤ hi`)
   and adjacent bracket-cell right/left endpoint reuse (`FastSideCert.sameY`).
3. Full soundness theorem `verifyFastNode_to_verifyNodeF` reducing directly to `verifyNodeF_sound`
   and `pairJobFast_intro` producing standard `verifyOnePairJob` theorems without `native_decide`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

def z4 : ℤ := .ofNat 4

@[inline] def fin4N (i : Nat) : Fin 4 :=
  if Nat.ble i 1 then
    if Nat.beq i 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  else
    if Nat.beq i 2 then ⟨2, by decide⟩ else ⟨3, by decide⟩

@[inline] def fin5N (i : Nat) : Fin 5 :=
  if Nat.ble i 1 then
    if Nat.beq i 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  else if Nat.ble i 3 then
    if Nat.beq i 2 then ⟨2, by decide⟩ else ⟨3, by decide⟩
  else ⟨4, by decide⟩

@[inline] def fin6N (i : Nat) : Fin 6 :=
  if Nat.ble i 2 then
    if Nat.beq i 0 then ⟨0, by decide⟩ else if Nat.beq i 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  else
    if Nat.beq i 3 then ⟨3, by decide⟩ else if Nat.beq i 4 then ⟨4, by decide⟩ else ⟨5, by decide⟩

@[inline] def fin8N (i : Nat) : Fin 8 :=
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
    else (if Nat.beq i 2 then ⟨2, by decide⟩ else ⟨3, by decide⟩)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then ⟨4, by decide⟩ else ⟨5, by decide⟩)
    else (if Nat.beq i 6 then ⟨6, by decide⟩ else ⟨7, by decide⟩)

@[inline] def fin12N (i : Nat) : Fin 12 :=
  if Nat.ble i 5 then
    if Nat.ble i 2 then
      if Nat.beq i 0 then ⟨0, by decide⟩ else if Nat.beq i 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    else
      if Nat.beq i 3 then ⟨3, by decide⟩ else if Nat.beq i 4 then ⟨4, by decide⟩ else ⟨5, by decide⟩
  else
    if Nat.ble i 8 then
      if Nat.beq i 6 then ⟨6, by decide⟩ else if Nat.beq i 7 then ⟨7, by decide⟩ else ⟨8, by decide⟩
    else
      if Nat.beq i 9 then ⟨9, by decide⟩ else if Nat.beq i 10 then ⟨10, by decide⟩ else ⟨11, by decide⟩

@[inline] def modeSpecN (i : Nat) : Nat × Bool :=
  if Nat.ble i 5 then
    if Nat.ble i 2 then
      if Nat.beq i 0 then (0, false) else if Nat.beq i 1 then (1, false) else (1, true)
    else
      if Nat.beq i 3 then (2, true) else if Nat.beq i 4 then (2, false) else (3, false)
  else
    if Nat.ble i 8 then
      if Nat.beq i 6 then (3, true) else if Nat.beq i 7 then (4, true) else (4, false)
    else
      if Nat.beq i 9 then (0, true) else if Nat.beq i 10 then (5, false) else (5, true)

-- Check modeSpecN against modeSpec (fin12N i) dynamically? Wait: modeSpec in KernelTypes has mode 9 => (0, false) or (0, true)?!
-- Let's define modeSpecFast via modeSpec (fin12N i) or exact match verified by decide!
@[inline] def cos2N (i : Nat) : ℤ :=
  if Nat.ble i 2 then
    if Nat.beq i 0 then z2_19 else if Nat.beq i 1 then z19 else zn19
  else
    if Nat.beq i 3 then zn2_19 else if Nat.beq i 4 then zn19 else z19

@[inline] def sin2N (i : Nat) : ℤ :=
  if Nat.ble i 2 then
    if Nat.beq i 0 then z0 else zs3
  else
    if Nat.beq i 3 then z0 else zns3

private theorem cos2N_eq (j : Fin 6) : cos2N j.val = cos2F j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => omega

private theorem sin2N_eq (j : Fin 6) : sin2N j.val = sin2F j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => omega

@[inline] def BoxT.getN (b : BoxT) (i : Nat) : ℤ × ℤ :=
  if Nat.ble i 1 then (if Nat.beq i 0 then b.b0 else b.b1)
  else if Nat.ble i 3 then (if Nat.beq i 2 then b.b2 else b.b3)
  else b.b4

private theorem BoxT.getN_eq (b : BoxT) (i : Nat) : b.getN i = b.get (fin5N i) := by
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

def BoxT.withSetN {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) : α :=
  withStrictInt lo fun lo' =>
    withStrictInt hi fun hi' =>
      let v := (lo', hi')
      match b with
      | ⟨x0, x1, x2, x3, x4⟩ =>
        if Nat.ble i 1 then
          if Nat.beq i 0 then cont ⟨v, x1, x2, x3, x4⟩ else cont ⟨x0, v, x2, x3, x4⟩
        else if Nat.ble i 3 then
          if Nat.beq i 2 then cont ⟨x0, x1, v, x3, x4⟩ else cont ⟨x0, x1, x2, v, x4⟩
        else cont ⟨x0, x1, x2, x3, v⟩

def BoxT.setN (b : BoxT) (i : Nat) (lo hi : ℤ) : BoxT := b.withSetN i lo hi id

private theorem BoxT.withSetN_eq {α : Type} (b : BoxT) (i : Nat) (lo hi : ℤ) (cont : BoxT → α) :
    b.withSetN i lo hi cont = b.withSet (fin5N i) lo hi cont := by
  cases b
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

@[inline] def SegsT.getN (s : SegsT) (i : Nat) : SegSpec :=
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then s.s0 else s.s1)
    else (if Nat.beq i 2 then s.s2 else s.s3)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then s.s4 else s.s5)
    else (if Nat.beq i 6 then s.s6 else s.s7)

private theorem SegsT.getN_eq (s : SegsT) (i : Nat) : s.getN i = s.get (fin8N i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

@[inline] def EndPts8.getN (e : EndPts8) (i : Nat) : SegEP :=
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then e.e0 else e.e1)
    else (if Nat.beq i 2 then e.e2 else e.e3)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then e.e4 else e.e5)
    else (if Nat.beq i 6 then e.e6 else e.e7)

private theorem EndPts8.getN_eq (e : EndPts8) (i : Nat) : e.getN i = e.get (fin8N i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

@[inline] def sideGetN (sc : SideChoices) (i : Nat) : QuerySpec :=
  if Nat.ble i 1 then (if Nat.beq i 0 then sc.ch0 else sc.ch1)
  else (if Nat.beq i 2 then sc.ch2 else sc.ch3)

private theorem sideGetN_eq (sc : SideChoices) (i : Nat) :
    sideGetN sc i = sideGetF sc (fin4N i) := by
  match i with
  | 0 | 1 | 2 | _ + 3 => rfl

@[inline] def selectShiftN (qs : QuerySpec) (i : Nat) : ℤ :=
  if Nat.ble i 1 then (if Nat.beq i 0 then z0 else Int.neg qs.c0Lo)
  else (if Nat.beq i 2 then Int.neg qs.c1Lo else Int.neg qs.c2Lo)

private theorem selectShiftN_eq (qs : QuerySpec) (i : Nat) :
    selectShiftN qs i = selectShiftF qs (fin4N i) := by
  match i with
  | 0 | 1 | 2 | _ + 3 => rfl

def checkQueryOrd (qs : QuerySpec) : Bool :=
  ile qs.c0Lo qs.c0Hi && ile qs.c1Lo qs.c1Hi && ile qs.c2Lo qs.c2Hi

def checkSideChoicesOrd (sc : SideChoices) : Bool :=
  checkQueryOrd sc.ch0 && checkQueryOrd sc.ch1 && checkQueryOrd sc.ch2 && checkQueryOrd sc.ch3

def checkSideTableOrd : List SideChoices → Bool
  | [] => true
  | sc :: rest => checkSideChoicesOrd sc && checkSideTableOrd rest

private theorem checkSideChoicesOrd_get (sc : SideChoices) (h : checkSideChoicesOrd sc = true)
    (c : Fin 4) : checkQueryOrd (sideGetF sc c) = true := by
  unfold checkSideChoicesOrd at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  match c with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨_ + 4, hc⟩ => omega

/-! ## Order & Safe Interval-Product Helpers (Works for Both `lo ≤ hi` and Empty `lo > hi`) -/

private theorem nat_ble_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => simp [Nat.ble]
  | succ a ih =>
    cases b with
    | zero => simp [Nat.ble]
    | succ b => simp [Nat.ble, ih b]

private theorem ile_true_iff (a b : ℤ) : ile a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => dsimp only [ile]; simp only [Int.ofNat_eq_natCast]; rw [nat_ble_true_iff]; omega
    | negSucc n =>
      dsimp only [ile]; simp only [Int.ofNat_eq_natCast]
      constructor
      · intro h; cases h
      · intro h; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      dsimp only [ile]
      constructor
      · intro _; simp only [Int.ofNat_eq_natCast]; omega
      · intro _; rfl
    | negSucc n => dsimp only [ile]; rw [nat_ble_true_iff]; omega

private theorem max_l {x y : ℤ} (h : y ≤ x) : max x y = x := by
  rw [Int.max_def]; split <;> omega

private theorem max_r {x y : ℤ} (h : x ≤ y) : max x y = y := by
  rw [Int.max_def]; split <;> omega

private theorem mul_le_nonpos_l {a b c : ℤ} (hab : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have h := Int.mul_le_mul_of_nonneg_left hab (show 0 ≤ -c by omega)
  rw [Int.neg_mul, Int.neg_mul] at h; omega

private theorem mul_le_nonpos_r {a b c : ℤ} (hab : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  have h := Int.mul_le_mul_of_nonneg_right hab (show 0 ≤ -c by omega)
  rw [Int.mul_neg, Int.mul_neg] at h; omega

private theorem imax_eq_max (a b : ℤ) : imax a b = max a b := by
  unfold imax
  rw [Int.max_def]
  cases h : ile a b
  · have hnot : ¬(a ≤ b) := fun hle => by rw [(ile_true_iff a b).mpr hle] at h; cases h
    simp [hnot]
  · have hle : a ≤ b := (ile_true_iff a b).mp h
    simp [hle]

@[inline] def maxProdSafe (a b lo hi : ℤ) : ℤ :=
  if ile lo hi then
    if ile z0 a then
      if ile z0 hi then Int.mul b hi else Int.mul a hi
    else if ile b z0 then
      if ile lo z0 then Int.mul a lo else Int.mul b lo
    else
      imax (Int.mul a lo) (Int.mul b hi)
  else
    if ile z0 a then
      if ile z0 lo then Int.mul b lo else Int.mul a lo
    else if ile b z0 then
      if ile hi z0 then Int.mul a hi else Int.mul b hi
    else
      imax (Int.mul a hi) (Int.mul b lo)

private theorem maxProdOrdered_eq (a b x y : ℤ) (hab : a ≤ b) (hxy : x ≤ y) :
    (if ile z0 a then
       if ile z0 y then Int.mul b y else Int.mul a y
     else if ile b z0 then
       if ile x z0 then Int.mul a x else Int.mul b x
     else
       imax (Int.mul a x) (Int.mul b y)) =
    max (max (a * x) (a * y)) (max (b * x) (b * y)) := by
  have hz0 : z0 = 0 := rfl
  have hmul : ∀ u v : ℤ, Int.mul u v = u * v := fun _ _ => rfl
  simp only [imax_eq_max, hmul]
  cases ha : ile z0 a
  · have ha' : ¬(0 ≤ a) := fun h => by rw [← hz0, ← ile_true_iff] at h; rw [h] at ha; cases ha
    cases hb : ile b z0
    · have hb' : ¬(b ≤ 0) := fun h => by rw [← hz0, ← ile_true_iff] at h; rw [h] at hb; cases hb
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : a * y ≤ a * x := mul_le_nonpos_l hxy (by omega)
      have h2 : b * x ≤ b * y := Int.mul_le_mul_of_nonneg_left hxy (by omega)
      rw [max_l h1, max_r h2]
    · have hb' : b ≤ 0 := by rw [hz0] at hb; exact (ile_true_iff b 0).mp hb
      cases hx : ile x z0
      · have hx' : ¬(x ≤ 0) := fun h => by rw [← hz0, ← ile_true_iff] at h; rw [h] at hx; cases hx
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : a * y ≤ a * x := mul_le_nonpos_l hxy (by omega)
        have h2 : b * y ≤ b * x := mul_le_nonpos_l hxy hb'
        have h3 : a * x ≤ b * x := Int.mul_le_mul_of_nonneg_right hab (by omega)
        rw [max_l h1, max_l h2, max_r h3]
      · have hx' : x ≤ 0 := by rw [hz0] at hx; exact (ile_true_iff x 0).mp hx
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : a * y ≤ a * x := mul_le_nonpos_l hxy (by omega)
        have h2 : b * y ≤ b * x := mul_le_nonpos_l hxy hb'
        have h3 : b * x ≤ a * x := mul_le_nonpos_r hab hx'
        rw [max_l h1, max_l h2, max_l h3]
  · have ha' : 0 ≤ a := by rw [hz0] at ha; exact (ile_true_iff 0 a).mp ha
    cases hy : ile z0 y
    · have hy' : ¬(0 ≤ y) := fun h => by rw [← hz0, ← ile_true_iff] at h; rw [h] at hy; cases hy
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : a * x ≤ a * y := Int.mul_le_mul_of_nonneg_left hxy ha'
      have h2 : b * x ≤ b * y := Int.mul_le_mul_of_nonneg_left hxy (by omega)
      have h3 : b * y ≤ a * y := mul_le_nonpos_r hab (by omega)
      rw [max_r h1, max_r h2, max_l h3]
    · have hy' : 0 ≤ y := by rw [hz0] at hy; exact (ile_true_iff 0 y).mp hy
      simp only [↓reduceIte]
      have h1 : a * x ≤ a * y := Int.mul_le_mul_of_nonneg_left hxy ha'
      have h2 : b * x ≤ b * y := Int.mul_le_mul_of_nonneg_left hxy (by omega)
      have h3 : a * y ≤ b * y := Int.mul_le_mul_of_nonneg_right hab hy'
      rw [max_r h1, max_r h2, max_r h3]

private theorem maxProdSafe_eq (a b lo hi : ℤ) (hab : ile a b = true) :
    maxProdSafe a b lo hi =
      imax (imax (Int.mul a lo) (Int.mul a hi)) (imax (Int.mul b lo) (Int.mul b hi)) := by
  have hab' : a ≤ b := (ile_true_iff a b).mp hab
  have hmul : ∀ u v : ℤ, Int.mul u v = u * v := fun _ _ => rfl
  unfold maxProdSafe
  cases hlh : ile lo hi
  · have hgt : hi ≤ lo := by
      have hn : ¬(lo ≤ hi) := fun h => by rw [(ile_true_iff lo hi).mpr h] at hlh; cases hlh
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [maxProdOrdered_eq a b hi lo hab' hgt]
    simp only [imax_eq_max, hmul]
    rw [Int.max_comm (a * hi) (a * lo), Int.max_comm (b * hi) (b * lo)]
  · have hle : lo ≤ hi := (ile_true_iff lo hi).mp hlh
    simp only [↓reduceIte]
    rw [maxProdOrdered_eq a b lo hi hab' hle]
    simp only [imax_eq_max, hmul]

@[inline] def evalExcessFast (qs : QuerySpec) (shiftId : Nat) (shift : ℤ)
    (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) : ℤ :=
  if Nat.beq shiftId 0 then
    let t0 := cdiv (maxProdSafe qs.c0Lo qs.c0Hi f0.1 f0.2) zS
    let t1 := cdiv (maxProdSafe qs.c1Lo qs.c1Hi f1.1 f1.2) zS
    let t2 := cdiv (maxProdSafe qs.c2Lo qs.c2Hi f2.1 f2.2) zS
    Int.add (Int.add (Int.add (Int.sub uVal qs.offLo) t0) t1) t2
  else
    let a0 := Int.add qs.c0Lo shift; let b0 := Int.add qs.c0Hi shift
    let t0 := cdiv (maxProdSafe a0 b0 f0.1 f0.2) zS
    let a1 := Int.add qs.c1Lo shift; let b1 := Int.add qs.c1Hi shift
    let t1 := cdiv (maxProdSafe a1 b1 f1.1 f1.2) zS
    let a2 := Int.add qs.c2Lo shift; let b2 := Int.add qs.c2Hi shift
    let t2 := cdiv (maxProdSafe a2 b2 f2.1 f2.2) zS
    Int.add (Int.add (Int.add (Int.sub uVal qs.offLo) t0) t1) t2

private theorem evalExcessFast_eq (qs : QuerySpec) (hqs : checkQueryOrd qs = true)
    (shiftId : Nat) (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) :
    evalExcessFast qs shiftId (selectShiftN qs shiftId) f0 f1 f2 uVal =
      evalExcessF qs (selectShiftN qs shiftId) f0 f1 f2 uVal := by
  unfold checkQueryOrd at hqs
  simp only [Bool.and_eq_true] at hqs
  rcases hqs with ⟨⟨hc0, hc1⟩, hc2⟩
  have hadd_le : ∀ a b s : ℤ, ile a b = true → ile (Int.add a s) (Int.add b s) = true := by
    intro a b s h; rw [ile_true_iff] at h ⊢; change a + s ≤ b + s; omega
  have hadd0 : ∀ a : ℤ, Int.add a z0 = a := Int.add_zero
  by_cases hsid : shiftId = 0
  · subst hsid
    have hsel0 : selectShiftN qs 0 = z0 := rfl
    rw [hsel0]
    unfold evalExcessFast evalExcessF
    have hb0 : Nat.beq 0 0 = true := rfl
    rw [hb0]
    rw [hadd0, hadd0, hadd0, hadd0, hadd0, hadd0,
        maxProdSafe_eq _ _ _ _ hc0,
        maxProdSafe_eq _ _ _ _ hc1,
        maxProdSafe_eq _ _ _ _ hc2]; rfl
  · have hbF : Nat.beq shiftId 0 = false := by
      cases hb : Nat.beq shiftId 0
      · rfl
      · exfalso; exact hsid ((Nat.beq_eq_true_eq shiftId 0).mp hb)
    unfold evalExcessFast evalExcessF
    rw [hbF]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [maxProdSafe_eq _ _ _ _ (hadd_le _ _ _ hc0),
        maxProdSafe_eq _ _ _ _ (hadd_le _ _ _ hc1),
        maxProdSafe_eq _ _ _ _ (hadd_le _ _ _ hc2)]

/-! ## Leaf-Level Deduplicated Plane & Cone Pools -/

inductive FastPlaneSrc where
  | disk (m : Nat) (ux uy N : ℤ)
  | base (idx : Nat)
  | active (idx : Nat)
  deriving DecidableEq, Repr

def FastPlaneSrc.toPlaneSource : FastPlaneSrc → PlaneSource
  | .disk m ux uy N => .disk (fin8N m) ux uy N
  | .base idx => .base idx
  | .active idx => .active idx

def evalFastPlaneSrc (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastPlaneSrc → Option (ℤ × ℤ × ℤ)
  | .disk m ux uy N =>
    if ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) then
      withStrictInt (Int.add (Int.mul N zS) (projEP (eps.getN m) ux uy)) fun h =>
        some (ux, uy, h)
    else none
  | .base idx => bp.find? idx
  | .active idx => act.find? idx

private theorem evalFastPlaneSrc_eq (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (fs : FastPlaneSrc) :
    evalFastPlaneSrc eps bp act fs = evalPlaneSrcEP eps bp act fs.toPlaneSource := by
  cases fs with
  | disk m ux uy N => dsimp [evalFastPlaneSrc, evalPlaneSrcEP, FastPlaneSrc.toPlaneSource]; rw [EndPts8.getN_eq]
  | base idx => rfl
  | active idx => rfl

def buildSrcTree (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    List FastPlaneSrc → Nat → PTree (ℤ × ℤ × ℤ) → Option (PTree (ℤ × ℤ × ℤ))
  | [], _, acc => some acc
  | fs :: rest, idx, acc =>
    if Nat.ble 4095 idx then none
    else match evalFastPlaneSrc eps bp act fs with
      | none => none
      | some pl => buildSrcTree eps bp act rest (idx + 1) (acc.insert idx pl)

private theorem buildSrcTree_find (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (srcs : List FastPlaneSrc) (idx : Nat) (acc res : PTree (ℤ × ℤ × ℤ)),
      (∀ k, acc.find? k ≠ none → k < idx ∧ ∃ fs, evalFastPlaneSrc eps bp act fs = acc.find? k) →
      (∀ k < idx, ∀ fs, acc.find? k = some fs → True) →
      buildSrcTree eps bp act srcs idx acc = some res →
      ∀ k, ∀ pl, res.find? k = some pl →
        if k < idx then acc.find? k = some pl
        else ∃ fs, srcs[k - idx]? = some fs ∧ evalFastPlaneSrc eps bp act fs = some pl
  | [], idx, acc, res, hacc, _, heq, k, pl, hfind => by
    simp [buildSrcTree] at heq; subst heq
    by_cases hk : k < idx
    · simp [hk, hfind]
    · exfalso; exact hk ((hacc k (by rw [hfind]; simp)).1)
  | fs :: rest, idx, acc, res, hacc, htriv, heq, k, pl, hfind => by
    unfold buildSrcTree at heq
    cases hble : Nat.ble 4095 idx
    · rw [hble] at heq
      have hidx : idx < 4095 := by
        by_contra hge
        have ht : Nat.ble 4095 idx = true := (nat_ble_true_iff 4095 idx).mpr (by omega)
        rw [ht] at hble; cases hble
      cases hev : evalFastPlaneSrc eps bp act fs with
      | none => rw [hev] at heq; simp at heq
      | some pl0 =>
        rw [hev] at heq
        have hacc' : ∀ m, (acc.insert idx pl0).find? m ≠ none →
            m < idx + 1 ∧ ∃ fs', evalFastPlaneSrc eps bp act fs' = (acc.insert idx pl0).find? m := by
          intro m hm
          rw [PTree.find_insert acc idx m pl0 hidx] at hm ⊢
          by_cases hmi : m = idx
          · subst hmi; simp; exact ⟨fs, hev⟩
          · simp [hmi] at hm ⊢
            rcases hacc m hm with ⟨hlt, fs', hfs'⟩
            exact ⟨by omega, fs', hfs'⟩
        have ih := buildSrcTree_find eps bp act rest (idx + 1) (acc.insert idx pl0) res hacc' (fun _ _ _ _ => trivial) heq k pl hfind
        by_cases hk1 : k < idx + 1
        · simp only [hk1, ↓reduceIte] at ih
          rw [PTree.find_insert acc idx k pl0 hidx] at ih
          by_cases hk0 : k < idx
          · have hne : k ≠ idx := by omega
            simp [hk0, hne] at ih ⊢; exact ih
          · have heqk : k = idx := by omega
            subst heqk; simp only [↓reduceIte, Option.some.injEq] at ih; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]; rw [← ih]; exact ⟨fs, rfl, hev⟩
        · have hnk0 : ¬(k < idx) := by omega
          simp only [hk1, hnk0, ↓reduceIte] at ih ⊢
          have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          rw [hsub]; simpa using ih
    · rw [hble] at heq; simp at heq

structure ConeVal where
  ax : ℤ
  ay : ℤ
  ha : ℤ
  bx : ℤ
  by_ : ℤ
  hb : ℤ
  dzS : ℤ

def buildConeTree (srcTree : PTree (ℤ × ℤ × ℤ)) :
    List (Nat × Nat) → Nat → PTree ConeVal → Option (PTree ConeVal)
  | [], _, acc => some acc
  | (ia, ib) :: rest, idx, acc =>
    if Nat.ble 4095 idx then none
    else match srcTree.find? ia, srcTree.find? ib with
      | some (ax, ay, ha), some (bx, by_, hb) =>
        let d := Int.sub (Int.mul ax by_) (Int.mul ay bx)
        if ilt z0 d then
          withStrictInt (Int.mul d zS) fun dzS =>
            buildConeTree srcTree rest (idx + 1) (acc.insert idx ⟨ax, ay, ha, bx, by_, hb, dzS⟩)
        else none
      | _, _ => none

private theorem buildConeTree_find (srcTree : PTree (ℤ × ℤ × ℤ)) :
    ∀ (cones : List (Nat × Nat)) (idx : Nat) (acc res : PTree ConeVal),
      (∀ k, acc.find? k ≠ none → k < idx) →
      buildConeTree srcTree cones idx acc = some res →
      ∀ k cv, res.find? k = some cv →
        if k < idx then acc.find? k = some cv
        else ∃ ia ib, cones[k - idx]? = some (ia, ib) ∧
          srcTree.find? ia = some (cv.ax, cv.ay, cv.ha) ∧
          srcTree.find? ib = some (cv.bx, cv.by_, cv.hb) ∧
          ilt z0 (Int.sub (Int.mul cv.ax cv.by_) (Int.mul cv.ay cv.bx)) = true ∧
          cv.dzS = Int.mul (Int.sub (Int.mul cv.ax cv.by_) (Int.mul cv.ay cv.bx)) zS
  | [], idx, acc, res, hacc, heq, k, cv, hfind => by
    simp [buildConeTree] at heq; subst heq
    by_cases hk : k < idx
    · simp [hk, hfind]
    · exfalso; exact hk (hacc k (by rw [hfind]; simp))
  | (ia, ib) :: rest, idx, acc, res, hacc, heq, k, cv, hfind => by
    unfold buildConeTree at heq
    cases hble : Nat.ble 4095 idx
    · rw [hble] at heq
      have hidx : idx < 4095 := by
        by_contra hge
        have ht : Nat.ble 4095 idx = true := (nat_ble_true_iff 4095 idx).mpr (by omega)
        rw [ht] at hble; cases hble
      cases hia : srcTree.find? ia with
      | none => rw [hia] at heq; simp at heq
      | some pa =>
        rcases pa with ⟨ax, ay, ha⟩
        cases hib : srcTree.find? ib with
        | none => rw [hia, hib] at heq; simp at heq
        | some pb =>
          rcases pb with ⟨bx, by_, hb⟩
          rw [hia, hib] at heq; dsimp only at heq
          cases hd : ilt z0 (Int.sub (Int.mul ax by_) (Int.mul ay bx))
          · rw [hd] at heq; simp at heq
          · rw [hd] at heq
            rw [withStrictInt_eq] at heq
            let cv0 : ConeVal := ⟨ax, ay, ha, bx, by_, hb, Int.mul (Int.sub (Int.mul ax by_) (Int.mul ay bx)) zS⟩
            have hacc' : ∀ m, (acc.insert idx cv0).find? m ≠ none → m < idx + 1 := by
              intro m hm
              rw [PTree.find_insert acc idx m cv0 hidx] at hm
              by_cases hmi : m = idx
              · omega
              · simp [hmi] at hm; have := hacc m hm; omega
            have ih := buildConeTree_find srcTree rest (idx + 1) (acc.insert idx cv0) res hacc' heq k cv hfind
            by_cases hk1 : k < idx + 1
            · simp only [hk1, ↓reduceIte] at ih
              rw [PTree.find_insert acc idx k cv0 hidx] at ih
              by_cases hk0 : k < idx
              · have hne : k ≠ idx := by omega
                simp [hk0, hne] at ih ⊢; exact ih
              · have heqk : k = idx := by omega
                subst heqk; simp only [↓reduceIte, Option.some.injEq] at ih; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
                rw [← ih]
                exact ⟨ia, ib, rfl, hia, hib, hd, rfl⟩
            · have hnk0 : ¬(k < idx) := by omega
              simp only [hk1, hnk0, ↓reduceIte] at ih ⊢
              have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
              rw [hsub]; simpa using ih
    · rw [hble] at heq; simp at heq

def decodeWit (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) (wId : Nat) : SupportWitness :=
  if Nat.ble wId 7 then .directDisk (fin8N wId)
  else match cones[wId - 8]? with
    | none => .directDisk ⟨0, by decide⟩
    | some (ia, ib) =>
      match srcs[ia]?, srcs[ib]? with
      | some sa, some sb => .polarCone sa.toPlaneSource sb.toPlaneSource
      | _, _ => .directDisk ⟨0, by decide⟩

@[inline] def evalFastSup (eps : EndPts8) (ct : PTree ConeVal) (vx vy : ℤ) (wId : Nat) : Option ℤ :=
  if Nat.ble wId 7 then
    withStrictInt (Int.add zS6 (cdiv (projEP (eps.getN wId) vx vy) zS)) some
  else
    match ct.find? (wId - 8) with
    | none => none
    | some cv =>
      let la := Int.sub (Int.mul vx cv.by_) (Int.mul vy cv.bx)
      let lb := Int.sub (Int.mul cv.ax vy) (Int.mul cv.ay vx)
      if ile z0 la && ile z0 lb then
        withStrictInt (Int.add (cdiv (Int.add (Int.mul la cv.ha) (Int.mul lb cv.hb)) cv.dzS) z6) some
      else none

private theorem evalFastSup_sound (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (st : PTree (ℤ × ℤ × ℤ)) (ct : PTree ConeVal)
    (hst : buildSrcTree eps bp act srcs 0 .empty = some st)
    (hct : buildConeTree st cones 0 .empty = some ct)
    (vx vy : ℤ) (wId : Nat) (u : ℤ)
    (hok : evalFastSup eps ct vx vy wId = some u) :
    evalSupEP eps bp act vx vy (decodeWit srcs cones wId) = some u := by
  have hempty_s : ∀ k, (PTree.empty : PTree (ℤ × ℤ × ℤ)).find? k = none := by
    intro k; change PTree.findF 12 .empty k = none
    cases k with
    | zero => rfl
    | succ k => unfold PTree.findF; simp
  have hempty_c : ∀ k, (PTree.empty : PTree ConeVal).find? k = none := by
    intro k; change PTree.findF 12 .empty k = none
    cases k with
    | zero => rfl
    | succ k => unfold PTree.findF; simp
  unfold evalFastSup at hok
  unfold decodeWit
  cases hble : Nat.ble wId 7
  · simp only [hble, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hc : ct.find? (wId - 8) with
    | none => rw [hc] at hok; simp at hok
    | some cv =>
      rw [hc] at hok; dsimp only at hok
      have hcf := buildConeTree_find st cones 0 .empty ct (fun k h => by rw [hempty_c k] at h; contradiction) hct (wId - 8) cv hc
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hcf
      rcases hcf with ⟨ia, ib, hcone, hia, hib, hd, hdzS⟩
      have hsf_a := buildSrcTree_find eps bp act srcs 0 .empty st (fun k h => by rw [hempty_s k] at h; contradiction) (fun _ h => by omega) hst ia _ hia
      have hsf_b := buildSrcTree_find eps bp act srcs 0 .empty st (fun k h => by rw [hempty_s k] at h; contradiction) (fun _ h => by omega) hst ib _ hib
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsf_a hsf_b
      rcases hsf_a with ⟨sa, hsa, heva⟩
      rcases hsf_b with ⟨sb, hsb, hevb⟩
      rw [evalFastPlaneSrc_eq] at heva hevb
      rw [hcone]; dsimp only
      rw [hsa, hsb]; dsimp only
      unfold evalSupEP; dsimp only
      rw [heva, hevb]; dsimp only
      rw [hd, Bool.true_and, ← hdzS]
      exact hok
  · simp only [hble, ↓reduceIte] at hok ⊢
    unfold evalSupEP; dsimp only
    rw [← EndPts8.getN_eq]
    exact hok
/-! ## Precomputed Hexagon Queries & Fast HexRow Evaluation -/

def hexBx0 : ℤ := Int.sub (Int.mul z2_19 z19) (Int.mul z0 z0)
def hexBy0 : ℤ := Int.add (Int.mul z0 z19) (Int.mul z2_19 z0)
def hexBx1 : ℤ := Int.sub (Int.mul z19 z19) (Int.mul zs3 z0)
def hexBy1 : ℤ := Int.add (Int.mul zs3 z19) (Int.mul z19 z0)
def hexBx2 : ℤ := Int.sub (Int.mul zn19 z19) (Int.mul zs3 z0)
def hexBy2 : ℤ := Int.add (Int.mul zs3 z19) (Int.mul zn19 z0)
def hexBx3 : ℤ := Int.sub (Int.mul zn2_19 z19) (Int.mul z0 z0)
def hexBy3 : ℤ := Int.add (Int.mul z0 z19) (Int.mul zn2_19 z0)
def hexBx4 : ℤ := Int.sub (Int.mul zn19 z19) (Int.mul zns3 z0)
def hexBy4 : ℤ := Int.add (Int.mul zns3 z19) (Int.mul zn19 z0)
def hexBx5 : ℤ := Int.sub (Int.mul z19 z19) (Int.mul zns3 z0)
def hexBy5 : ℤ := Int.add (Int.mul zns3 z19) (Int.mul z19 z0)

@[inline] def withPreRotVec {α : Type} (rt : RotTick) (bx by_ : ℤ) (cont : ℤ → ℤ → α) : α :=
  withStrictInt (fdiv (Int.sub (Int.mul rt.ct bx) (Int.mul rt.st by_)) rt.den) fun rx =>
    withStrictInt (fdiv (Int.add (Int.mul rt.st bx) (Int.mul rt.ct by_)) rt.den) fun ry =>
      cont rx ry

@[inline] def evalFastHexSup (eps : EndPts8) (ct : PTree ConeVal) (rt : RotTick)
    (bx by_ : ℤ) (wId : Nat) : Option ℤ :=
  withPreRotVec rt bx by_ fun vx vy => evalFastSup eps ct vx vy wId

def evalFastHexRowAt (eps : EndPts8) (ct : PTree ConeVal) (rt : RotTick)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRow :=
  match evalFastHexSup eps ct rt hexBx0 hexBy0 w0,
        evalFastHexSup eps ct rt hexBx1 hexBy1 w1,
        evalFastHexSup eps ct rt hexBx2 hexBy2 w2,
        evalFastHexSup eps ct rt hexBx3 hexBy3 w3,
        evalFastHexSup eps ct rt hexBx4 hexBy4 w4,
        evalFastHexSup eps ct rt hexBx5 hexBy5 w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    withStrictInt (Int.sub zhS u3) fun a0 => withStrictInt (Int.sub u0 zhS) fun b0 =>
    withStrictInt (Int.sub zhS u4) fun a1 => withStrictInt (Int.sub u1 zhS) fun b1 =>
    withStrictInt (Int.sub zhS u5) fun a2 => withStrictInt (Int.sub u2 zhS) fun b2 =>
    withStrictInt (Int.sub zhS u0) fun a3 => withStrictInt (Int.sub u3 zhS) fun b3 =>
    withStrictInt (Int.sub zhS u1) fun a4 => withStrictInt (Int.sub u4 zhS) fun b4 =>
    withStrictInt (Int.sub zhS u2) fun a5 => withStrictInt (Int.sub u5 zhS) fun b5 =>
      some ⟨(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)⟩
  | _, _, _, _, _, _ => none

private theorem evalFastHexRowAt_sound (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (st : PTree (ℤ × ℤ × ℤ)) (ct : PTree ConeVal)
    (hst : buildSrcTree eps bp act srcs 0 .empty = some st)
    (hct : buildConeTree st cones 0 .empty = some ct)
    (tick : ℤ) (w0 w1 w2 w3 w4 w5 : Nat) (hr : HexRow)
    (hok : withRotTick tick (fun rt => evalFastHexRowAt eps ct rt w0 w1 w2 w3 w4 w5) = some hr) :
    evalHexRowEP eps bp act tick
      ⟨decodeWit srcs cones w0, decodeWit srcs cones w1, decodeWit srcs cones w2,
       decodeWit srcs cones w3, decodeWit srcs cones w4, decodeWit srcs cones w5⟩ = some hr := by
  have hrt : ∀ {α : Type} (f : RotTick → α), withRotTick tick f = f (withRotTick tick id) := by
    intro α f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
  rw [hrt] at hok
  unfold evalHexRowEP
  rw [hrt]
  let rt := withRotTick tick id
  change evalFastHexRowAt eps ct rt w0 w1 w2 w3 w4 w5 = some hr at hok
  unfold evalFastHexRowAt at hok
  have hvec : ∀ (bx by_ c2 s2 : ℤ) (w : Nat) (u : ℤ),
      bx = Int.sub (Int.mul c2 z19) (Int.mul s2 z0) →
      by_ = Int.add (Int.mul s2 z19) (Int.mul c2 z0) →
      evalFastHexSup eps ct rt bx by_ w = some u →
      withRotVecAt rt c2 s2 false z19 z0 (fun vx vy => evalSupEP eps bp act vx vy (decodeWit srcs cones w)) = some u := by
    intro bx by_ c2 s2 w u hbx hby hev
    unfold evalFastHexSup withPreRotVec at hev
    unfold withRotVecAt
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hbx, ← hby]
    rw [withStrictInt_eq] at hev ⊢
    rw [withStrictInt_eq] at hev ⊢
    exact evalFastSup_sound eps bp act srcs cones st ct hst hct _ _ w u hev
  cases hu0 : evalFastHexSup eps ct rt hexBx0 hexBy0 w0 <;> rw [hu0] at hok <;> try simp at hok
  cases hu1 : evalFastHexSup eps ct rt hexBx1 hexBy1 w1 <;> rw [hu1] at hok <;> try simp at hok
  cases hu2 : evalFastHexSup eps ct rt hexBx2 hexBy2 w2 <;> rw [hu2] at hok <;> try simp at hok
  cases hu3 : evalFastHexSup eps ct rt hexBx3 hexBy3 w3 <;> rw [hu3] at hok <;> try simp at hok
  cases hu4 : evalFastHexSup eps ct rt hexBx4 hexBy4 w4 <;> rw [hu4] at hok <;> try simp at hok
  cases hu5 : evalFastHexSup eps ct rt hexBx5 hexBy5 w5 <;> rw [hu5] at hok <;> try simp at hok
  simp only [withStrictInt_eq, Option.some.injEq] at hok
  subst hok
  unfold evalHexSupAt
  rw [hvec hexBx0 hexBy0 (cos2F 0) (sin2F 0) w0 _ rfl rfl hu0,
      hvec hexBx1 hexBy1 (cos2F 1) (sin2F 1) w1 _ rfl rfl hu1,
      hvec hexBx2 hexBy2 (cos2F 2) (sin2F 2) w2 _ rfl rfl hu2,
      hvec hexBx3 hexBy3 (cos2F 3) (sin2F 3) w3 _ rfl rfl hu3,
      hvec hexBx4 hexBy4 (cos2F 4) (sin2F 4) w4 _ rfl rfl hu4,
      hvec hexBx5 hexBy5 (cos2F 5) (sin2F 5) w5 _ rfl rfl hu5]
  dsimp only
  simp only [withStrictInt_eq]

/-! ## Adjacent-Cell Caching Side & Bracket Verifiers -/

inductive FastSideCert where
  | sameY (witY : Nat)
  | full (choice shiftId witX witY : Nat)
  deriving DecidableEq, Repr

structure PrevSide where
  choice : Nat
  shiftId : Nat
  witY : Nat
  excessY : ℤ

def decodeFastSides (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) :
    List FastSideCert → List (Nat × Nat × Nat) → List SideCodeCert × List (Nat × Nat × Nat)
  | [], _ => ([], [])
  | .full ch sh wx wy :: rest, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    let (sccs, nextDec) := decodeFastSides srcs cones rest pTail
    (⟨fin4N ch, fin4N sh, decodeWit srcs cones wx, decodeWit srcs cones wy⟩ :: sccs,
     (ch, sh, wy) :: nextDec)
  | .sameY wy :: rest, (ch, sh, wx) :: pTail =>
    let (sccs, nextDec) := decodeFastSides srcs cones rest pTail
    (⟨fin4N ch, fin4N sh, decodeWit srcs cones wx, decodeWit srcs cones wy⟩ :: sccs,
     (ch, sh, wy) :: nextDec)
  | .sameY wy :: rest, [] =>
    let (sccs, nextDec) := decodeFastSides srcs cones rest []
    (⟨fin4N 0, fin4N 0, decodeWit srcs cones 0, decodeWit srcs cones wy⟩ :: sccs,
     (0, 0, wy) :: nextDec)

def verifyFastSides (eps : EndPts8) (ct : PTree ConeVal)
    (rtX rtY : RotTick) (negTwoTol c2 s2 : ℤ) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    List SideChoices → List FastSideCert → List PrevSide → Option (List PrevSide)
  | [], [], _ => some []
  | sc :: scs, .full ch sh wx wy :: fscs, prev =>
    let pTail := match prev with | [] => [] | _ :: ps => ps
    let qs := sideGetN sc ch
    let shift := selectShiftN qs sh
    if ilt shift zShiftLo || ilt zShiftHi shift then none
    else
      withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 fun vx1 vx2 =>
      match evalFastSup eps ct vx1 vx2 wx with
      | none => none
      | some ux =>
        let ex := evalExcessFast qs sh shift fx0 fx1 fx2 ux
        if !(ilt ex negTwoTol) then none
        else
          withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 fun vy1 vy2 =>
          match evalFastSup eps ct vy1 vy2 wy with
          | none => none
          | some uy =>
            withStrictInt (evalExcessFast qs sh shift fy0 fy1 fy2 uy) fun ey =>
              if !(ilt ey negTwoTol) then none
              else match verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
                | none => none
                | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | sc :: scs, .sameY wy :: fscs, ps :: pTail =>
    if !(ilt ps.excessY negTwoTol) then none
    else
      let ch := ps.choice
      let sh := ps.shiftId
      let qs := sideGetN sc ch
      let shift := selectShiftN qs sh
      withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 fun vy1 vy2 =>
      match evalFastSup eps ct vy1 vy2 wy with
      | none => none
      | some uy =>
        withStrictInt (evalExcessFast qs sh shift fy0 fy1 fy2 uy) fun ey =>
          if !(ilt ey negTwoTol) then none
          else match verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
            | none => none
            | some restPs => some (⟨ch, sh, wy, ey⟩ :: restPs)
  | _, _, _ => none

private def PrevSidesInv (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (rt : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) (f0 f1 f2 : ℤ × ℤ) :
    List SideChoices → List PrevSide → List (Nat × Nat × Nat) → Prop
  | _, [], [] => True
  | sc :: scs, ps :: pss, d :: ds =>
    d = (ps.choice, ps.shiftId, ps.witY) ∧
    let qs := sideGetF sc (fin4N ps.choice)
    let shift := selectShiftF qs (fin4N ps.shiftId)
    (ilt shift zShiftLo || ilt zShiftHi shift) = false ∧
    (∃ u, withRotVecAt rt c2 s2 flipNeg qs.qx19 qs.qy19
      (fun v1 v2 => evalSupEP eps bp act v1 v2 (decodeWit srcs cones ps.witY)) = some u ∧
      evalExcessF qs shift f0 f1 f2 u = ps.excessY) ∧
    PrevSidesInv eps bp act srcs cones rt c2 s2 flipNeg f0 f1 f2 scs pss ds
  | _, _, _ => False

private theorem verifyFastSides_sound (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (stTree : PTree (ℤ × ℤ × ℤ)) (ct : PTree ConeVal)
    (hst : buildSrcTree eps bp act srcs 0 .empty = some stTree)
    (hct : buildConeTree stTree cones 0 .empty = some ct)
    (rtX rtY : RotTick) (negTwoTol c2 s2 : ℤ) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    ∀ (scs : List SideChoices) (fscs : List FastSideCert)
      (prev : List PrevSide) (prevDec : List (Nat × Nat × Nat)) (nextPs : List PrevSide),
      checkSideTableOrd scs = true →
      PrevSidesInv eps bp act srcs cones rtX c2 s2 flipNeg fx0 fx1 fx2 scs prev prevDec →
      verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs prev = some nextPs →
      let (sccs, nextDec) := decodeFastSides srcs cones fscs prevDec
      verifyCellSidesEP eps bp act rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs = true ∧
      PrevSidesInv eps bp act srcs cones rtY c2 s2 flipNeg fy0 fy1 fy2 scs nextPs nextDec
  | [], [], _, _, nextPs, _, _, hok => by
    simp [verifyFastSides] at hok; subst hok
    simp [decodeFastSides, verifyCellSidesEP, PrevSidesInv]
  | [], _ :: _, _, _, _, _, _, hok => by simp [verifyFastSides] at hok
  | _ :: _, [], _, _, _, _, _, hok => by simp [verifyFastSides] at hok
  | sc :: scs, .full ch sh wx wy :: fscs, prev, prevDec, nextPs, hord, hinv, hok => by
    unfold checkSideTableOrd at hord
    simp only [Bool.and_eq_true] at hord
    rcases hord with ⟨hscOrd, hscsOrd⟩
    let pTail := match prev with | [] => [] | _ :: ps => ps
    let dTail := match prevDec with | [] => [] | _ :: ds => ds
    have hpTailInv : PrevSidesInv eps bp act srcs cones rtX c2 s2 flipNeg fx0 fx1 fx2 scs pTail dTail := by
      cases prev with
      | nil => cases prevDec with | nil => dsimp only [pTail, dTail]; cases scs <;> exact True.intro | cons _ _ => simp [PrevSidesInv] at hinv
      | cons _ ps => cases prevDec with | nil => simp [PrevSidesInv] at hinv | cons _ ds => exact hinv.2.2.2
    dsimp only [verifyFastSides] at hok
    rw [sideGetN_eq] at hok
    let qs := sideGetF sc (fin4N ch)
    have hqsOrd : checkQueryOrd qs = true := checkSideChoicesOrd_get sc hscOrd (fin4N ch)
    cases hshB : (ilt (selectShiftN qs sh) zShiftLo || ilt zShiftHi (selectShiftN qs sh))
    · rw [hshB] at hok
      have hvX2 : ∀ {α : Type} (f : ℤ → ℤ → α),
          withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 f =
          f (withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).1
            (withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).2 := by
        intro α f; unfold withRotVecAt; simp only [withStrictInt_eq]
      have hvY2 : ∀ {α : Type} (f : ℤ → ℤ → α),
          withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 f =
          f (withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).1
            (withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).2 := by
        intro α f; unfold withRotVecAt; simp only [withStrictInt_eq]
      rw [hvX2] at hok
      cases hux : evalFastSup eps ct _ _ wx with
      | none => rw [hux] at hok; simp at hok
      | some ux =>
        rw [hux] at hok; dsimp only at hok
        cases hex : ilt (evalExcessFast qs sh (selectShiftN qs sh) fx0 fx1 fx2 ux) negTwoTol
        · rw [hex] at hok; simp at hok
        · rw [hex] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          rw [hvY2] at hok
          cases huy : evalFastSup eps ct _ _ wy with
          | none => rw [huy] at hok; simp at hok
          | some uy =>
            rw [huy] at hok; dsimp only at hok
            rw [withStrictInt_eq] at hok
            cases hey : ilt (evalExcessFast qs sh (selectShiftN qs sh) fy0 fy1 fy2 uy) negTwoTol
            · rw [hey] at hok; simp at hok
            · rw [hey] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              change (match verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
                | none => none
                | some restPs => some (⟨ch, sh, wy, evalExcessFast qs sh (selectShiftN qs sh) fy0 fy1 fy2 uy⟩ :: restPs)) = some nextPs at hok
              cases hrest : verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
              | none => rw [hrest] at hok; simp at hok
              | some restPs =>
                rw [hrest] at hok; simp only [Option.some.injEq] at hok; subst hok
                have ih := verifyFastSides_sound eps bp act srcs cones stTree ct hst hct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail dTail restPs hscsOrd hpTailInv hrest
                dsimp only [decodeFastSides] at ih ⊢
                have hsupX := evalFastSup_sound eps bp act srcs cones stTree ct hst hct _ _ wx ux hux
                have hsupY := evalFastSup_sound eps bp act srcs cones stTree ct hst hct _ _ wy uy huy
                rw [evalExcessFast_eq qs hqsOrd sh fx0 fx1 fx2 ux] at hex
                rw [evalExcessFast_eq qs hqsOrd sh fy0 fy1 fy2 uy] at hey
                rw [selectShiftN_eq] at hshB hex hey
                refine ⟨?_, ?_⟩
                · unfold verifyCellSidesEP
                  change (if ilt (selectShiftF qs (fin4N sh)) zShiftLo || ilt zShiftHi (selectShiftF qs (fin4N sh)) then false else _) = true
                  rw [hshB]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hvX2, hvY2, hsupX, hsupY]; dsimp only
                  rw [hex, hey, ih.1]; rfl
                · refine ⟨rfl, hshB, ⟨uy, ?_, ?_⟩, ih.2⟩
                  · rw [hvY2]; exact hsupY
                  · rw [evalExcessFast_eq qs hqsOrd sh fy0 fy1 fy2 uy, selectShiftN_eq]
    · rw [hshB] at hok; simp at hok
  | sc :: scs, .sameY wy :: fscs, [], _, _, _, _, hok => by
    simp [verifyFastSides] at hok
  | sc :: scs, .sameY wy :: fscs, ps :: pTail, [], _, _, hinv, _ => by
    simp [PrevSidesInv] at hinv
  | sc :: scs, .sameY wy :: fscs, ps :: pTail, d :: dTail, nextPs, hord, hinv, hok => by
    unfold checkSideTableOrd at hord
    simp only [Bool.and_eq_true] at hord
    rcases hord with ⟨hscOrd, hscsOrd⟩
    rcases hinv with ⟨hdEq, hshB, ⟨ux, hsupX, hexEq⟩, hpTailInv⟩
    subst hdEq
    dsimp only [verifyFastSides] at hok
    cases hex : ilt ps.excessY negTwoTol
    · rw [hex] at hok; simp at hok
    · rw [hex] at hok
      rw [sideGetN_eq] at hok
      let qs := sideGetF sc (fin4N ps.choice)
      have hqsOrd : checkQueryOrd qs = true := checkSideChoicesOrd_get sc hscOrd (fin4N ps.choice)
      have hvX2 : ∀ {α : Type} (f : ℤ → ℤ → α),
          withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 f =
          f (withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).1
            (withRotVecAt rtX c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).2 := by
        intro α f; unfold withRotVecAt; simp only [withStrictInt_eq]
      have hvY2 : ∀ {α : Type} (f : ℤ → ℤ → α),
          withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 f =
          f (withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).1
            (withRotVecAt rtY c2 s2 flipNeg qs.qx19 qs.qy19 Prod.mk).2 := by
        intro α f; unfold withRotVecAt; simp only [withStrictInt_eq]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rw [hvY2] at hok
      cases huy : evalFastSup eps ct _ _ wy with
      | none => rw [huy] at hok; simp at hok
      | some uy =>
        rw [huy] at hok; dsimp only at hok
        rw [withStrictInt_eq] at hok
        cases hey : ilt (evalExcessFast qs ps.shiftId (selectShiftN qs ps.shiftId) fy0 fy1 fy2 uy) negTwoTol
        · rw [hey] at hok; simp at hok
        · rw [hey] at hok
          cases hrest : verifyFastSides eps ct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail with
          | none => rw [hrest] at hok; simp at hok
          | some restPs =>
            simp only [hrest, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hok; subst hok
            have ih := verifyFastSides_sound eps bp act srcs cones stTree ct hst hct rtX rtY negTwoTol c2 s2 flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs fscs pTail dTail restPs hscsOrd hpTailInv hrest
            dsimp only [decodeFastSides] at ih ⊢
            have hsupY := evalFastSup_sound eps bp act srcs cones stTree ct hst hct _ _ wy uy huy
            rw [hvX2] at hsupX
            rw [← hexEq] at hex
            rw [evalExcessFast_eq qs hqsOrd ps.shiftId fy0 fy1 fy2 uy, selectShiftN_eq] at hey
            refine ⟨?_, ?_⟩
            · unfold verifyCellSidesEP
              change (if ilt (selectShiftF qs (fin4N ps.shiftId)) zShiftLo || ilt zShiftHi (selectShiftF qs (fin4N ps.shiftId)) then false else _) = true
              rw [hshB]; dsimp only [Bool.false_eq_true, ↓reduceIte]
              rw [hvX2, hvY2, hsupX, hsupY]; dsimp only
              rw [hex, hey, ih.1]; rfl
            · refine ⟨rfl, hshB, ⟨uy, ?_, ?_⟩, ih.2⟩
              · rw [hvY2]; exact hsupY
              · rw [evalExcessFast_eq qs hqsOrd ps.shiftId fy0 fy1 fy2 uy, selectShiftN_eq]

/-! ## Fast Bracket Cells, Leaves, Rules, and Tree Nodes -/

inductive FastCell where
  | noRoot (tickRight : ℤ) (w0 w1 w2 w3 w4 w5 : Nat)
  | placed (tickRight : ℤ) (w0 w1 w2 w3 w4 w5 : Nat) (mode : Nat) (sides : List FastSideCert)
  deriving DecidableEq, Repr

def decodeFastCells (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) :
    Option (Nat × List (Nat × Nat × Nat)) → List FastCell → List BracketCell
  | _, [] => []
  | _, .noRoot y w0 w1 w2 w3 w4 w5 :: rest =>
    let hw : HexWits := ⟨decodeWit srcs cones w0, decodeWit srcs cones w1, decodeWit srcs cones w2,
                         decodeWit srcs cones w3, decodeWit srcs cones w4, decodeWit srcs cones w5⟩
    ⟨y, hw, .noRoot⟩ :: decodeFastCells srcs cones none rest
  | prevDec, .placed y w0 w1 w2 w3 w4 w5 mode fscs :: rest =>
    let hw : HexWits := ⟨decodeWit srcs cones w0, decodeWit srcs cones w1, decodeWit srcs cones w2,
                         decodeWit srcs cones w3, decodeWit srcs cones w4, decodeWit srcs cones w5⟩
    let dList := match prevDec with
      | some (pm, ds) => if Nat.beq pm mode then ds else []
      | none => []
    let (sccs, nextDs) := decodeFastSides srcs cones fscs dList
    ⟨y, hw, .placed (fin12N mode) sccs⟩ :: decodeFastCells srcs cones (some (mode, nextDs)) rest

def verifyFastCells (eps : EndPts8) (st : List SideChoices) (ct : PTree ConeVal)
    (startPos : Bool) (x : ℤ) (rtX : RotTick) (hrX : HexRow)
    (prevState : Option (Nat × List PrevSide)) : List FastCell → Bool
  | [] => false
  | [cell] =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      let dx := Int.sub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTick y fun rtY =>
        match evalFastHexRowAt eps ct rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY)
          if !endOk then false
          else
            withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
              ilt tol (imin (mismLoF hrX) (mismLoF hrY)) ||
              ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      let dx := Int.sub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTick y fun rtY =>
        match evalFastHexRowAt eps ct rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let endOk := if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY)
          if !endOk then false
          else
            let (j, fn) := modeSpec (fin12N mode)
            let j2 := nextJ2 j fn; let j4 := nextJ4 j fn
            let pList := match prevState with
              | some (pm, ps) => if Nat.beq pm mode then ps else []
              | none => []
            withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
            withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
              (verifyFastSides eps ct rtX rtY n2t (cos2F j) (sin2F j) fn
                (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4)
                st fscs pList).isSome
  | cell :: next :: rest =>
    match cell with
    | .noRoot y w0 w1 w2 w3 w4 w5 =>
      let dx := Int.sub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTick y fun rtY =>
        match evalFastHexRowAt eps ct rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let ok := withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
            ilt tol (imin (mismLoF hrX) (mismLoF hrY)) ||
            ilt (imax (mismHiF hrX) (mismHiF hrY)) (Int.neg tol)
          ok && verifyFastCells eps st ct startPos y rtY hrY none (next :: rest)
    | .placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      let dx := Int.sub y x
      if ile y x || ilt z512 dx then false
      else
        withRotTick y fun rtY =>
        match evalFastHexRowAt eps ct rtY w0 w1 w2 w3 w4 w5 with
        | none => false
        | some hrY =>
          let (j, fn) := modeSpec (fin12N mode)
          let j2 := nextJ2 j fn; let j4 := nextJ4 j fn
          let pList := match prevState with
            | some (pm, ps) => if Nat.beq pm mode then ps else []
            | none => []
          let res? :=
            withStrictInt (cdiv (Int.mul zS (Int.mul dx dx)) zT2) fun tol =>
            withStrictInt (Int.neg (Int.mul z2 tol)) fun n2t =>
              verifyFastSides eps ct rtX rtY n2t (cos2F j) (sin2F j) fn
                (hexGetF hrX j) (hexGetF hrX j2) (hexGetF hrX j4)
                (hexGetF hrY j) (hexGetF hrY j2) (hexGetF hrY j4)
                st fscs pList
          match res? with
          | none => false
          | some nextPs =>
            verifyFastCells eps st ct startPos y rtY hrY (some (mode, nextPs)) (next :: rest)

private def PrevCellInv (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (st : List SideChoices) (rt : RotTick) (hr : HexRow) :
    Option (Nat × List PrevSide) → Option (Nat × List (Nat × Nat × Nat)) → Prop
  | none, none => True
  | some (pm, ps), some (dm, ds) =>
    pm = dm ∧
    let (j, fn) := modeSpec (fin12N pm)
    PrevSidesInv eps bp act srcs cones rt (cos2F j) (sin2F j) fn
      (hexGetF hr j) (hexGetF hr (nextJ2 j fn)) (hexGetF hr (nextJ4 j fn)) st ps ds
  | _, _ => False

private theorem verifyFastCells_sound (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (stTree : PTree (ℤ × ℤ × ℤ)) (ct : PTree ConeVal)
    (hst : buildSrcTree eps bp act srcs 0 .empty = some stTree)
    (hct : buildConeTree stTree cones 0 .empty = some ct)
    (st : List SideChoices) (hstOrd : checkSideTableOrd st = true)
    (startPos : Bool) :
    ∀ (cells : List FastCell) (x : ℤ) (hrX : HexRow)
      (prevState : Option (Nat × List PrevSide))
      (prevDec : Option (Nat × List (Nat × Nat × Nat))),
      PrevCellInv eps bp act srcs cones st (withRotTick x id) hrX prevState prevDec →
      verifyFastCells eps st ct startPos x (withRotTick x id) hrX prevState cells = true →
      verifyCellsEP eps st bp act startPos x hrX (decodeFastCells srcs cones prevDec cells) = true
  | [], _, _, _, _, _, hok => by simp [verifyFastCells] at hok
  | [cell], x, hrX, prevState, prevDec, hpinv, hok => by
    have hrt : ∀ {α : Type} (t : ℤ) (f : RotTick → α), withRotTick t f = f (withRotTick t id) := by
      intro α t f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      dsimp only [verifyFastCells, decodeFastCells, verifyCellsEP] at hok ⊢
      cases hdx : (ile y x || ilt z512 (Int.sub y x))
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rw [hrt y] at hok
        cases hhrY : evalFastHexRowAt eps ct (withRotTick y id) w0 w1 w2 w3 w4 w5 with
        | none => rw [hhrY] at hok; simp at hok
        | some hrY =>
          simp only [hhrY] at hok
          have hhrY_eq := evalFastHexRowAt_sound eps bp act srcs cones stTree ct hst hct y w0 w1 w2 w3 w4 w5 hrY (by rw [hrt y]; exact hhrY)
          rw [hhrY_eq]; dsimp only
          exact hok
      · simp [hdx] at hok
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyFastCells, decodeFastCells] at hok ⊢
      cases hdx : (ile y x || ilt z512 (Int.sub y x))
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte] at hok
        rw [hrt y] at hok
        cases hhrY : evalFastHexRowAt eps ct (withRotTick y id) w0 w1 w2 w3 w4 w5 with
        | none => rw [hhrY] at hok; simp at hok
        | some hrY =>
          simp only [hhrY] at hok
          have hhrY_s := evalFastHexRowAt_sound eps bp act srcs cones stTree ct hst hct y w0 w1 w2 w3 w4 w5 hrY (by rw [hrt y]; exact hhrY)
          cases hend : (if startPos then ilt (mismHiF hrY) z0 else ilt z0 (mismLoF hrY))
          · rw [hend] at hok; simp at hok
          · simp only [hend, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withStrictInt_eq, Option.isSome_iff_exists] at hok
            rcases hok with ⟨nextPs, hvs⟩
            let j := (modeSpec (fin12N mode)).1
            let fn := (modeSpec (fin12N mode)).2
            let pList := match prevState with | some (pm, ps) => if Nat.beq pm mode then ps else [] | none => []
            let dList := match prevDec with | some (pm, ds) => if Nat.beq pm mode then ds else [] | none => []
            have hpListInv : PrevSidesInv eps bp act srcs cones (withRotTick x id) (cos2F j) (sin2F j) fn
                (hexGetF hrX j) (hexGetF hrX (nextJ2 j fn)) (hexGetF hrX (nextJ4 j fn)) st pList dList := by
              cases prevState with
              | none => cases prevDec with | none => dsimp only [pList, dList]; cases st <;> exact True.intro | some _ => simp [PrevCellInv] at hpinv
              | some pPair =>
                rcases pPair with ⟨pm, ps⟩
                cases prevDec with
                | none => simp [PrevCellInv] at hpinv
                | some dPair =>
                  rcases dPair with ⟨dm, ds⟩
                  rcases hpinv with ⟨hpmEq, hpsInv⟩
                  subst hpmEq
                  dsimp only [pList, dList]
                  cases hbeq : Nat.beq pm mode
                  · simp only [Bool.false_eq_true, ↓reduceIte]; cases st <;> exact True.intro
                  · have hmEq : pm = mode := (Nat.beq_eq_true_eq pm mode).mp hbeq
                    subst hmEq; exact hpsInv
            have hv := verifyFastSides_sound eps bp act srcs cones stTree ct hst hct
              (withRotTick x id) (withRotTick y id) _ (cos2F j) (sin2F j) fn
              _ _ _ _ _ _ st fscs pList dList nextPs hstOrd hpListInv hvs
            unfold verifyCellsEP
            simp only [hdx, Bool.false_eq_true, ↓reduceIte]
            rw [hhrY_s]; dsimp only
            simp only [hend, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withStrictInt_eq]
            rw [hrt x, hrt y]
            exact hv.1
      · simp [hdx] at hok
  | cell :: next :: rest, x, hrX, prevState, prevDec, hpinv, hok => by
    have hrt : ∀ {α : Type} (t : ℤ) (f : RotTick → α), withRotTick t f = f (withRotTick t id) := by
      intro α t f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
    cases cell with
    | noRoot y w0 w1 w2 w3 w4 w5 =>
      have hne : decodeFastCells srcs cones none (next :: rest) ≠ [] := by
        cases next <;> simp [decodeFastCells]
      dsimp only [verifyFastCells, decodeFastCells] at hok ⊢
      cases hdx : (ile y x || ilt z512 (Int.sub y x))
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte] at hok
        rw [hrt y] at hok
        cases hhrY : evalFastHexRowAt eps ct (withRotTick y id) w0 w1 w2 w3 w4 w5 with
        | none => rw [hhrY] at hok; simp at hok
        | some hrY =>
          simp only [hhrY, Bool.and_eq_true] at hok
          rcases hok with ⟨hokCell, hokRest⟩
          have hhrY_s := evalFastHexRowAt_sound eps bp act srcs cones stTree ct hst hct y w0 w1 w2 w3 w4 w5 hrY (by rw [hrt y]; exact hhrY)
          have ih := verifyFastCells_sound eps bp act srcs cones stTree ct hst hct st hstOrd startPos (next :: rest) y hrY none none trivial hokRest
          cases hdec : decodeFastCells srcs cones none (next :: rest) with
          | nil => contradiction
          | cons c2 cs2 =>
            rw [hdec] at ih
            unfold verifyCellsEP
            simp only [hdx, Bool.false_eq_true, ↓reduceIte]
            rw [hhrY_s]; dsimp only
            simp only [withStrictInt_eq] at hokCell ⊢
            rw [hokCell, ih]; rfl
      · simp [hdx] at hok
    | placed y w0 w1 w2 w3 w4 w5 mode fscs =>
      dsimp only [verifyFastCells, decodeFastCells] at hok ⊢
      cases hdx : (ile y x || ilt z512 (Int.sub y x))
      · simp only [hdx, Bool.false_eq_true, ↓reduceIte] at hok
        rw [hrt y] at hok
        cases hhrY : evalFastHexRowAt eps ct (withRotTick y id) w0 w1 w2 w3 w4 w5 with
        | none => rw [hhrY] at hok; simp at hok
        | some hrY =>
          simp only [hhrY, withStrictInt_eq] at hok
          have hhrY_s := evalFastHexRowAt_sound eps bp act srcs cones stTree ct hst hct y w0 w1 w2 w3 w4 w5 hrY (by rw [hrt y]; exact hhrY)
          let j := (modeSpec (fin12N mode)).1
          let fn := (modeSpec (fin12N mode)).2
          let pList := match prevState with | some (pm, ps) => if Nat.beq pm mode then ps else [] | none => []
          let dList := match prevDec with | some (pm, ds) => if Nat.beq pm mode then ds else [] | none => []
          have hpListInv : PrevSidesInv eps bp act srcs cones (withRotTick x id) (cos2F j) (sin2F j) fn
              (hexGetF hrX j) (hexGetF hrX (nextJ2 j fn)) (hexGetF hrX (nextJ4 j fn)) st pList dList := by
            cases prevState with
            | none => cases prevDec with | none => dsimp only [pList, dList]; cases st <;> exact True.intro | some _ => simp [PrevCellInv] at hpinv
            | some pPair =>
              rcases pPair with ⟨pm, ps⟩
              cases prevDec with
              | none => simp [PrevCellInv] at hpinv
              | some dPair =>
                rcases dPair with ⟨dm, ds⟩
                rcases hpinv with ⟨hpmEq, hpsInv⟩
                subst hpmEq
                dsimp only [pList, dList]
                cases hbeq : Nat.beq pm mode
                · simp only [Bool.false_eq_true, ↓reduceIte]; cases st <;> exact True.intro
                · have hmEq : pm = mode := (Nat.beq_eq_true_eq pm mode).mp hbeq
                  subst hmEq; exact hpsInv
          let n2t := Int.neg (Int.mul z2 (cdiv (Int.mul zS (Int.mul (Int.sub y x) (Int.sub y x))) zT2))
          change (match verifyFastSides eps ct (withRotTick x id) (withRotTick y id) n2t (cos2F j) (sin2F j) fn
              (hexGetF hrX j) (hexGetF hrX (nextJ2 j fn)) (hexGetF hrX (nextJ4 j fn))
              (hexGetF hrY j) (hexGetF hrY (nextJ2 j fn)) (hexGetF hrY (nextJ4 j fn))
              st fscs pList with
            | none => false
            | some nextPs => verifyFastCells eps st ct startPos y (withRotTick y id) hrY (some (mode, nextPs)) (next :: rest)) = true at hok
          cases hvs : verifyFastSides eps ct (withRotTick x id) (withRotTick y id) n2t (cos2F j) (sin2F j) fn
              (hexGetF hrX j) (hexGetF hrX (nextJ2 j fn)) (hexGetF hrX (nextJ4 j fn))
              (hexGetF hrY j) (hexGetF hrY (nextJ2 j fn)) (hexGetF hrY (nextJ4 j fn))
              st fscs pList with
          | none =>
            rw [hvs] at hok; simp at hok
          | some nextPs =>
            rw [hvs] at hok; dsimp only at hok
            have hv := verifyFastSides_sound eps bp act srcs cones stTree ct hst hct
              (withRotTick x id) (withRotTick y id) _ (cos2F j) (sin2F j) fn
              _ _ _ _ _ _ st fscs pList dList nextPs hstOrd hpListInv hvs
            have hnextInv : PrevCellInv eps bp act srcs cones st (withRotTick y id) hrY
                (some (mode, nextPs)) (some (mode, (decodeFastSides srcs cones fscs dList).2)) :=
              ⟨rfl, hv.2⟩
            have ih := verifyFastCells_sound eps bp act srcs cones stTree ct hst hct st hstOrd startPos
              (next :: rest) y hrY (some (mode, nextPs)) (some (mode, (decodeFastSides srcs cones fscs dList).2))
              hnextInv hok
            have hne : decodeFastCells srcs cones (some (mode, (decodeFastSides srcs cones fscs dList).2)) (next :: rest) ≠ [] := by
              cases next <;> simp [decodeFastCells]
            cases hdec : decodeFastCells srcs cones (some (mode, (decodeFastSides srcs cones fscs dList).2)) (next :: rest) with
            | nil => contradiction
            | cons c2 cs2 =>
              rw [hdec] at ih
              unfold verifyCellsEP
              simp only [hdx, Bool.false_eq_true, ↓reduceIte]
              rw [hhrY_s]; dsimp only
              simp only [withStrictInt_eq]
              rw [hrt x, hrt y, hv.1, ih]; rfl
      · simp [hdx] at hok

def verifyFastFixed (eps : EndPts8) (ct : PTree ConeVal) (rt0 : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) :
    List SideChoices → List Nat → Bool
  | [], [] => true
  | sc :: scs, wId :: wIds =>
    let qs := sc.ch0
    withRotVecAt rt0 c2 s2 flipNeg qs.qx19 qs.qy19 fun vx vy =>
    match evalFastSup eps ct vx vy wId with
    | none => false
    | some uVal => ile uVal qs.offLo && verifyFastFixed eps ct rt0 c2 s2 flipNeg scs wIds
  | _, _ => false

private theorem verifyFastFixed_sound (eps : EndPts8) (bp act : PTree (ℤ × ℤ × ℤ))
    (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
    (stTree : PTree (ℤ × ℤ × ℤ)) (ct : PTree ConeVal)
    (hst : buildSrcTree eps bp act srcs 0 .empty = some stTree)
    (hct : buildConeTree stTree cones 0 .empty = some ct)
    (rt0 : RotTick) (c2 s2 : ℤ) (flipNeg : Bool) :
    ∀ (scs : List SideChoices) (wIds : List Nat),
      verifyFastFixed eps ct rt0 c2 s2 flipNeg scs wIds = true →
      verifyFixedEP eps bp act rt0 c2 s2 flipNeg scs (wIds.map (decodeWit srcs cones)) = true
  | [], [], _ => rfl
  | [], _ :: _, hok => by simp [verifyFastFixed] at hok
  | _ :: _, [], hok => by simp [verifyFastFixed] at hok
  | sc :: scs, wId :: wIds, hok => by
    dsimp only [List.map, verifyFastFixed, verifyFixedEP] at hok ⊢
    have hv2 : ∀ {α : Type} (f : ℤ → ℤ → α),
        withRotVecAt rt0 c2 s2 flipNeg sc.ch0.qx19 sc.ch0.qy19 f =
        f (withRotVecAt rt0 c2 s2 flipNeg sc.ch0.qx19 sc.ch0.qy19 Prod.mk).1
          (withRotVecAt rt0 c2 s2 flipNeg sc.ch0.qx19 sc.ch0.qy19 Prod.mk).2 := by
      intro α f; unfold withRotVecAt; simp only [withStrictInt_eq]
    rw [hv2] at hok ⊢
    cases hu : evalFastSup eps ct _ _ wId with
    | none => rw [hu] at hok; simp at hok
    | some uVal =>
      rw [hu] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hle, hrest⟩
      have hsup := evalFastSup_sound eps bp act srcs cones stTree ct hst hct _ _ wId uVal hu
      have ih := verifyFastFixed_sound eps bp act srcs cones stTree ct hst hct rt0 c2 s2 flipNeg scs wIds hrest
      rw [hsup]; dsimp only
      rw [hle, ih]; rfl

inductive FastLeaf where
  | fixed (srcs : List FastPlaneSrc) (cones : List (Nat × Nat)) (mode : Nat) (wits : List Nat)
  | bracket (srcs : List FastPlaneSrc) (cones : List (Nat × Nat))
      (tickStart : ℤ) (startPos : Bool) (w0 w1 w2 w3 w4 w5 : Nat) (cells : List FastCell)
  deriving DecidableEq, Repr

def FastLeaf.toPlacementCert : FastLeaf → PlacementCert
  | .fixed srcs cones mode wits =>
    .fixed (fin12N mode) (wits.map (decodeWit srcs cones))
  | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    .bracket ts sp
      ⟨decodeWit srcs cones w0, decodeWit srcs cones w1, decodeWit srcs cones w2,
       decodeWit srcs cones w3, decodeWit srcs cones w4, decodeWit srcs cones w5⟩
      (decodeFastCells srcs cones none cells)

def verifyFastLeaf (segs : SegsT) (st : List SideChoices) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (cert : FastLeaf) : Bool :=
  withEndPts8 segs b fun eps =>
    match cert with
    | .fixed srcs cones mode wits =>
      match buildSrcTree eps bp act srcs 0 .empty with
      | none => false
      | some stTree =>
        match buildConeTree stTree cones 0 .empty with
        | none => false
        | some ct =>
          let (j, fn) := modeSpec (fin12N mode)
          withRotTick z0 fun rt0 => verifyFastFixed eps ct rt0 (cos2F j) (sin2F j) fn st wits
    | .bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
      match buildSrcTree eps bp act srcs 0 .empty with
      | none => false
      | some stTree =>
        match buildConeTree stTree cones 0 .empty with
        | none => false
        | some ct =>
          withRotTick ts fun rtS =>
          match evalFastHexRowAt eps ct rtS w0 w1 w2 w3 w4 w5 with
          | none => false
          | some hrS =>
            let sOk := if sp then ilt z0 (mismLoF hrS) else ilt (mismHiF hrS) z0
            sOk && verifyFastCells eps st ct sp ts rtS hrS none cells

private theorem verifyFastLeaf_sound (segs : SegsT) (st : List SideChoices)
    (hstOrd : checkSideTableOrd st = true)
    (bp act : PTree (ℤ × ℤ × ℤ)) (b : BoxT) (cert : FastLeaf)
    (hok : verifyFastLeaf segs st bp act b cert = true) :
    verifyLeafF segs st bp act b cert.toPlacementCert = true := by
  have hrt : ∀ {α : Type} (t : ℤ) (f : RotTick → α), withRotTick t f = f (withRotTick t id) := by
    intro α t f; unfold withRotTick; simp only [withStrictInt_eq]; rfl
  have hep : ∀ {α : Type} (f : EndPts8 → α), withEndPts8 segs b f = f (mkEndPts8 segs b) := by
    intro α f; unfold mkEndPts8 withEndPts8 withSegEP; simp only [withStrictInt_eq]; rfl
  unfold verifyFastLeaf at hok
  unfold verifyLeafF
  rw [hep] at hok ⊢
  let eps := mkEndPts8 segs b
  cases cert with
  | fixed srcs cones mode wits =>
    dsimp only [FastLeaf.toPlacementCert] at hok ⊢
    cases hst : buildSrcTree (mkEndPts8 segs b) bp act srcs 0 .empty with
    | none => simp [hst] at hok
    | some stTree =>
      simp only [hst] at hok
      cases hct : buildConeTree stTree cones 0 .empty with
      | none => simp [hct] at hok
      | some ct =>
        simp only [hct] at hok
        rw [hrt z0] at hok ⊢
        exact verifyFastFixed_sound eps bp act srcs cones stTree ct hst hct (withRotTick z0 id) _ _ _ st wits hok
  | bracket srcs cones ts sp w0 w1 w2 w3 w4 w5 cells =>
    dsimp only [FastLeaf.toPlacementCert] at hok ⊢
    cases hst : buildSrcTree (mkEndPts8 segs b) bp act srcs 0 .empty with
    | none => simp [hst] at hok
    | some stTree =>
      simp only [hst] at hok
      cases hct : buildConeTree stTree cones 0 .empty with
      | none => simp [hct] at hok
      | some ct =>
        simp only [hct] at hok
        rw [hrt ts] at hok
        cases hhrS : evalFastHexRowAt (mkEndPts8 segs b) ct (withRotTick ts id) w0 w1 w2 w3 w4 w5 with
        | none => simp [hhrS] at hok
        | some hrS =>
          simp only [hhrS, Bool.and_eq_true] at hok
          rcases hok with ⟨hsOk, hcells⟩
          have hhrS_s := evalFastHexRowAt_sound eps bp act srcs cones stTree ct hst hct ts w0 w1 w2 w3 w4 w5 hrS (by rw [hrt ts]; exact hhrS)
          rw [hhrS_s]; dsimp only
          rw [hsOk, verifyFastCells_sound eps bp act srcs cones stTree ct hst hct st hstOrd sp cells ts hrS none none trivial hcells]; rfl

/-! ## Fast Contraction Rules & Tree Verification -/

inductive FastRule where
  | diam (m k : Nat) (ux uy N : ℤ)
  | base (idx m : Nat)
  | active (idx m : Nat)
  deriving DecidableEq, Repr

def FastRule.toRuleWitness : FastRule → RuleWitness
  | .diam m k ux uy N => .pairDiam (fin8N m) (fin8N k) ux uy N
  | .base idx m => .basePlane idx (fin8N m)
  | .active idx m => .activePlane idx (fin8N m)

def evalFastRule (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) :
    FastRule → Option (Fin 5 × Fin 5 × ℤ × ℤ × ℤ)
  | .diam m k ux uy N =>
    if ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) then
      let sm := segs.getN m; let sk := segs.getN k
      some (sm.varId, sk.varId,
            Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy),
            Int.sub (Int.neg (Int.mul ux sk.dx)) (Int.mul uy sk.dy),
            Int.mul (Int.add (Int.sub (Int.sub (Int.mul zS N) (Int.mul ux (Int.sub sm.x sk.x)))
                      (Int.mul uy (Int.sub sm.y sk.y)))
                      (Int.mul z4 (Int.add (iabsFast ux) (iabsFast uy)))) zS)
    else none
  | .base idx m =>
    match bp.find? idx with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs.getN m
      some (sm.varId, sm.varId, Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy), z0,
            Int.mul (Int.add (Int.sub (Int.sub h (Int.mul sm.x ux)) (Int.mul sm.y uy))
                      (Int.mul z2 (Int.add (iabsFast ux) (iabsFast uy)))) zS)
  | .active idx m =>
    match act.find? idx with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs.getN m
      some (sm.varId, sm.varId, Int.add (Int.mul ux sm.dx) (Int.mul uy sm.dy), z0,
            Int.mul (Int.add (Int.sub (Int.sub h (Int.mul sm.x ux)) (Int.mul sm.y uy))
                      (Int.mul z2 (Int.add (iabsFast ux) (iabsFast uy)))) zS)

private theorem iabs_mul4_eq (ux uy : ℤ) :
    Int.mul z4 (Int.add (iabsFast ux) (iabsFast uy)) = Int.ofNat (4 * (ux.natAbs + uy.natAbs)) := by
  cases ux <;> cases uy <;> rfl

private theorem iabs_mul2_eq (ux uy : ℤ) :
    Int.mul z2 (Int.add (iabsFast ux) (iabsFast uy)) = Int.ofNat (2 * (ux.natAbs + uy.natAbs)) := by
  cases ux <;> cases uy <;> rfl

private theorem evalFastRule_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) (fr : FastRule) :
    evalFastRule segs bp act fr = evalRuleF segs bp act fr.toRuleWitness := by
  cases fr with
  | diam m k ux uy N =>
    unfold evalFastRule evalRuleF FastRule.toRuleWitness
    dsimp only
    rw [SegsT.getN_eq, SegsT.getN_eq, iabs_mul4_eq]
  | base idx m =>
    unfold evalFastRule evalRuleF FastRule.toRuleWitness
    dsimp only
    cases bp.find? idx with
    | none => rfl
    | some pl => rcases pl with ⟨ux, uy, h⟩; dsimp only; rw [SegsT.getN_eq, iabs_mul2_eq]
  | active idx m =>
    unfold evalFastRule evalRuleF FastRule.toRuleWitness
    dsimp only
    cases act.find? idx with
    | none => rfl
    | some pl => rcases pl with ⟨ux, uy, h⟩; dsimp only; rw [SegsT.getN_eq, iabs_mul2_eq]

def contractFast (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) : BoxT → List FastRule → Option BoxT
  | b, [] => some b
  | b, fr :: rest =>
    match evalFastRule segs bp act fr with
    | none => contractFast segs bp act b rest
    | some r => match applyRuleF b r with | none => none | some b' => contractFast segs bp act b' rest

private theorem contractFast_eq (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ)) :
    ∀ (b : BoxT) (steps : List FastRule),
      contractFast segs bp act b steps = contractF segs bp act b (steps.map FastRule.toRuleWitness)
  | _, [] => rfl
  | b, fr :: rest => by
    dsimp only [List.map]
    unfold contractFast contractF
    rw [evalFastRule_eq]
    cases evalRuleF segs bp act fr.toRuleWitness with
    | none => exact contractFast_eq segs bp act b rest
    | some r =>
      dsimp only
      cases applyRuleF b r with
      | none => rfl
      | some b' => exact contractFast_eq segs bp act b' rest

def evalContractSymFast (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) : Option BoxT :=
  match (if useSym then applyRuleF b symRuleF else some b) with
  | none => none
  | some b1 =>
    match contractFast segs bp act b1 steps with
    | none => none
    | some b2 => if useSym then applyRuleF b2 symRuleF else some b2

private theorem evalContractSymFast_eq (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) :
    evalContractSymFast useSym segs bp act b steps =
      evalContractSymF useSym segs bp act b (steps.map FastRule.toRuleWitness) := by
  unfold evalContractSymFast evalContractSymF
  cases (if useSym then applyRuleF b symRuleF else some b) with
  | none => rfl
  | some b1 => dsimp only; rw [contractFast_eq]; rfl

inductive FastNode where
  | empty (steps : List FastRule)
  | leaf (steps : List FastRule) (cert : FastLeaf)
  | splitVar (steps : List FastRule) (j : Nat) (left right : FastNode)
  | splitPlane (steps : List FastRule) (ux uy N M : ℤ) (left right : FastNode)
  deriving DecidableEq, Repr

def FastNode.toCertNode : FastNode → CertNode PlacementCert
  | .empty steps => .empty (steps.map FastRule.toRuleWitness)
  | .leaf steps cert => .leaf (steps.map FastRule.toRuleWitness) cert.toPlacementCert
  | .splitVar steps j left right =>
    .splitVar (steps.map FastRule.toRuleWitness) (fin5N j) left.toCertNode right.toCertNode
  | .splitPlane steps ux uy N M left right =>
    .splitPlane (steps.map FastRule.toRuleWitness) ux uy N M left.toCertNode right.toCertNode

def verifyFastNode (useSym : Bool) (segs : SegsT) (st : List SideChoices) (bp : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat) : FastNode → Bool
  | .empty steps =>
    (evalContractSymFast useSym segs bp act b steps).isNone
  | .leaf steps cert =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' => verifyFastLeaf segs st bp act b' cert
  | .splitVar steps j left right =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' =>
      let iv := b'.getN j
      withStrictInt (fdiv (Int.add iv.1 iv.2) z2) fun mid =>
        ilt iv.1 mid && ilt mid iv.2 &&
        b'.withSetN j iv.1 mid (fun bL => verifyFastNode useSym segs st bp bL act actLen left) &&
        b'.withSetN j mid iv.2 (fun bR => verifyFastNode useSym segs st bp bR act actLen right)
  | .splitPlane steps ux uy N M left right =>
    match evalContractSymFast useSym segs bp act b steps with
    | none => true
    | some b' =>
      let lim := Int.mul zS N
      Nat.ble actLen 4000 &&
      ile z0 N && ile (Int.add (Int.mul ux ux) (Int.mul uy uy)) (Int.mul N N) &&
      ilt z0 M && ilt M lim &&
      withStrictInt (Int.sub lim M) fun mr =>
        verifyFastNode useSym segs st bp b' (act.insert actLen (ux, uy, M)) (actLen + 1) left &&
        verifyFastNode useSym segs st bp b' (act.insert actLen (Int.neg ux, Int.neg uy, mr)) (actLen + 1) right

def checkFastSplitVar (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (b : BoxT) (steps : List FastRule) (j : Nat) (bL bR : BoxT) : Bool :=
  match evalContractSymFast useSym segs bp act b steps with
  | none => true
  | some b' =>
    let iv := b'.getN j
    withStrictInt (fdiv (Int.add iv.1 iv.2) z2) fun mid =>
      ilt iv.1 mid && ilt mid iv.2 &&
      (b'.setN j iv.1 mid == bL) &&
      (b'.setN j mid iv.2 == bR)

theorem fastNode_splitVar_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bL bR : BoxT} {steps : List FastRule} {j : Nat}
    {left right : FastNode}
    (hL : verifyFastNode useSym segs st bp bL act actLen left = true)
    (hR : verifyFastNode useSym segs st bp bR act actLen right = true)
    (hStep : checkFastSplitVar useSym segs bp act b steps j bL bR = true) :
    verifyFastNode useSym segs st bp b act actLen (.splitVar steps j left right) = true := by
  unfold checkFastSplitVar at hStep
  unfold verifyFastNode
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [withStrictInt_eq] at hStep ⊢
    have hws : ∀ (lo hi : ℤ) (k : BoxT → Bool), b'.withSetN j lo hi k = k (b'.setN j lo hi) := by
      intro lo hi k; unfold BoxT.setN BoxT.withSetN; simp only [withStrictInt_eq]; cases b'
      match j with
      | 0 | 1 | 2 | 3 | _ + 4 => rfl
    rw [hws, hws]
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨h1, h2⟩, heL⟩, heR⟩
    rw [heL, heR]
    exact ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩

def checkFastSplitPlane (useSym : Bool) (segs : SegsT) (bp act : PTree (ℤ × ℤ × ℤ))
    (actLen : Nat) (b : BoxT) (steps : List FastRule) (ux uy N M : ℤ)
    (bMid : BoxT) (actL actR : PTree (ℤ × ℤ × ℤ)) : Bool :=
  match evalContractSymFast useSym segs bp act b steps with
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

theorem fastNode_splitPlane_cut
    {useSym : Bool} {segs : SegsT} {st : List SideChoices} {bp act actL actR : PTree (ℤ × ℤ × ℤ)}
    {actLen : Nat} {b bMid : BoxT} {steps : List FastRule} {ux uy N M : ℤ}
    {left right : FastNode}
    (hL : verifyFastNode useSym segs st bp bMid actL (actLen + 1) left = true)
    (hR : verifyFastNode useSym segs st bp bMid actR (actLen + 1) right = true)
    (hStep : checkFastSplitPlane useSym segs bp act actLen b steps ux uy N M bMid actL actR = true) :
    verifyFastNode useSym segs st bp b act actLen (.splitPlane steps ux uy N M left right) = true := by
  unfold checkFastSplitPlane at hStep
  unfold verifyFastNode
  cases hEv : evalContractSymFast useSym segs bp act b steps with
  | none => rfl
  | some b' =>
    rw [hEv] at hStep
    dsimp only at hStep ⊢
    rw [withStrictInt_eq] at hStep ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hStep ⊢
    rcases hStep with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hb⟩, haL, haR⟩
    rw [hb, haL, haR]
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hL, hR⟩

theorem verifyFastNode_to_verifyNodeF (useSym : Bool) (segs : SegsT) (st : List SideChoices)
    (hstOrd : checkSideTableOrd st = true) (bp : PTree (ℤ × ℤ × ℤ)) :
    ∀ (fn : FastNode) (b : BoxT) (act : PTree (ℤ × ℤ × ℤ)) (actLen : Nat),
      verifyFastNode useSym segs st bp b act actLen fn = true →
      verifyNodeF useSym segs st bp b act actLen fn.toCertNode = true
  | .empty steps, b, act, actLen, hok => by
    dsimp only [verifyFastNode, FastNode.toCertNode, verifyNodeF] at hok ⊢
    rwa [← evalContractSymFast_eq]
  | .leaf steps cert, b, act, actLen, hok => by
    dsimp only [verifyFastNode, FastNode.toCertNode, verifyNodeF] at hok ⊢
    rw [← evalContractSymFast_eq]
    cases hev : evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      rw [hev] at hok; dsimp only at hok ⊢
      exact verifyFastLeaf_sound segs st hstOrd bp act b' cert hok
  | .splitVar steps j left right, b, act, actLen, hok => by
    dsimp only [verifyFastNode, FastNode.toCertNode, verifyNodeF] at hok ⊢
    rw [← evalContractSymFast_eq]
    cases hev : evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      rw [hev] at hok; dsimp only at hok ⊢
      rw [BoxT.getN_eq] at hok
      rw [withStrictInt_eq] at hok ⊢
      rw [BoxT.withSetN_eq, BoxT.withSetN_eq] at hok
      have hws : ∀ (lo hi : ℤ) (k : BoxT → Bool), b'.withSet (fin5N j) lo hi k = k (b'.set (fin5N j) lo hi) := by
        intro lo hi k; unfold BoxT.set BoxT.withSet; simp only [withStrictInt_eq]; cases b'
        match fin5N j with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
        | ⟨_ + 5, h⟩ => omega
      rw [hws, hws] at hok ⊢
      simp only [Bool.and_eq_true] at hok ⊢
      rcases hok with ⟨⟨⟨h1, h2⟩, hL⟩, hR⟩
      exact ⟨⟨⟨h1, h2⟩,
              verifyFastNode_to_verifyNodeF useSym segs st hstOrd bp left _ act actLen hL⟩,
              verifyFastNode_to_verifyNodeF useSym segs st hstOrd bp right _ act actLen hR⟩
  | .splitPlane steps ux uy N M left right, b, act, actLen, hok => by
    dsimp only [verifyFastNode, FastNode.toCertNode, verifyNodeF] at hok ⊢
    rw [← evalContractSymFast_eq]
    cases hev : evalContractSymFast useSym segs bp act b steps with
    | none => rfl
    | some b' =>
      rw [hev] at hok; dsimp only at hok ⊢
      rw [withStrictInt_eq] at hok ⊢
      simp only [Bool.and_eq_true] at hok ⊢
      rcases hok with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hL, hR⟩
      exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩,
             verifyFastNode_to_verifyNodeF useSym segs st hstOrd bp left b' _ (actLen + 1) hL,
             verifyFastNode_to_verifyNodeF useSym segs st hstOrd bp right b' _ (actLen + 1) hR⟩

theorem pairJobFast_intro
    {ym qi : (ℚ × ℚ) × (ℚ × ℚ)} {sQi sYm : SegSpec} {useSym : Bool}
    {st : List SideChoices}
    {bp : PTree (ℤ × ℤ × ℤ)} {bpList : List (ℤ × ℤ × ℤ)}
    {fn : FastNode}
    (hQi : checkQiSeg qi sQi = true)
    (hYm : checkYmSeg ym sYm = true)
    (hOrd : checkSideTableOrd st = true)
    (hBp : bp = ptreeOfList bpList)
    (hLen : decide (bpList.length ≤ 4095) = true)
    (hTree : verifyFastNode useSym (mkPairSegsT sQi sYm) st bp initBoxT .empty 0 fn = true) :
    verifyOnePairJob ym qi useSym (Array.mk bpList)
      (fun segs b act c => verifyPlacementLeaf segs st (Array.mk bpList) b act c)
      ⟨mkPairSegs sQi sYm, fn.toCertNode⟩ = true := by
  exact pairJobF_intro hQi hYm hBp hLen
    (verifyFastNode_to_verifyNodeF useSym (mkPairSegsT sQi sYm) st hOrd bp fn initBoxT .empty 0 hTree)

abbrev frD (m k : Nat) (ux uy N : ℤ) : FastRule := .diam m k ux uy N
abbrev frB (idx m : Nat) : FastRule := .base idx m
abbrev frA (idx m : Nat) : FastRule := .active idx m
abbrev fpD (m : Nat) (ux uy N : ℤ) : FastPlaneSrc := .disk m ux uy N
abbrev fpB (idx : Nat) : FastPlaneSrc := .base idx
abbrev fpA (idx : Nat) : FastPlaneSrc := .active idx
abbrev fsS (wy : Nat) : FastSideCert := .sameY wy
abbrev fsF (ch sh wx wy : Nat) : FastSideCert := .full ch sh wx wy
abbrev fcN (y : ℤ) (w0 w1 w2 w3 w4 w5 : Nat) : FastCell := .noRoot y w0 w1 w2 w3 w4 w5
abbrev fcP (y : ℤ) (w0 w1 w2 w3 w4 w5 mode : Nat) (cs : List FastSideCert) : FastCell :=
  .placed y w0 w1 w2 w3 w4 w5 mode cs

end TruthMines.LebesgueUniversalCovering
