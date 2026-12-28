module

public import TruthMines.Results.InverseGaloisOverQ.AutDelta

/-!
# Certified V8 Fast `L2448` Arithmetic (`L2448Fast`)

This module provides 100% single-argument structural-recursion, strict tail-reversed (`revListGo`),
power-of-two bit-shift Kronecker multiplication and fused modular reduction in `L2448`:
1. `ok18Kron1DShiftMt` and `ok18Kron2DShiftMt` (proved `= ok18Kron1DFast` and `= ok18Kron2DFast`).
2. `l2448RedFused` (proved `= l2448Red`).
3. Single-unpack fused 2D Kronecker difference/sum `ok18Kron2DPairShiftCps`, `cert2DSubCheckV8`,
   `cert2DAddCheckV8`, and structural equality `poly3DEqFast`, suitable for `by decide +kernel`
   within GitHub Actions CI memory budgets.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Strict Tail-Recursive Forcing and Transposition (`= id`) -/

def revListGo {T α : Type*} : List T → List T → (List T → α) → α
  | [], acc, k => k acc
  | x :: xs, acc, k => revListGo xs (x :: acc) k

lemma revListGo_eq {T α : Type*} (xs acc : List T) (k : List T → α) :
    revListGo xs acc k = k (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp [revListGo]
  | cons x xs ih => simp [revListGo, ih]

def forceVecSGo {α : Type*} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => revListGo acc [] k
  | x :: xs, acc, k => forceInt x fun x' => forceVecSGo xs (x' :: acc) k

lemma forceVecSGo_eq {α : Type*} (xs acc : List ℤ) (k : List ℤ → α) :
    forceVecSGo xs acc k = k (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [forceVecSGo, revListGo_eq]
  | cons x xs ih => simp [forceVecSGo, forceInt_eq, ih]

def forceVecS {α : Type*} (v : List ℤ) (k : List ℤ → α) : α :=
  forceVecSGo v [] k

lemma forceVecS_eq {α : Type*} (v : List ℤ) (k : List ℤ → α) :
    forceVecS v k = k v :=
  forceVecSGo_eq v [] k

def forcePoly1DSGo {α : Type*} : List (List ℤ) → List (List ℤ) → (List (List ℤ) → α) → α
  | [], acc, k => revListGo acc [] k
  | v :: vs, acc, k => forceVecS v fun v' => forcePoly1DSGo vs (v' :: acc) k

lemma forcePoly1DSGo_eq {α : Type*} (vs acc : List (List ℤ)) (k : List (List ℤ) → α) :
    forcePoly1DSGo vs acc k = k (acc.reverse ++ vs) := by
  induction vs generalizing acc with
  | nil => simp [forcePoly1DSGo, revListGo_eq]
  | cons v vs ih => simp [forcePoly1DSGo, forceVecS_eq, ih]

def forcePoly1DS {α : Type*} (p : List (List ℤ)) (k : List (List ℤ) → α) : α :=
  forcePoly1DSGo p [] k

lemma forcePoly1DS_eq {α : Type*} (p : List (List ℤ)) (k : List (List ℤ) → α) :
    forcePoly1DS p k = k p :=
  forcePoly1DSGo_eq p [] k

def forcePoly2DSGo {α : Type*} :
    List (List (List ℤ)) → List (List (List ℤ)) → (List (List (List ℤ)) → α) → α
  | [], acc, k => revListGo acc [] k
  | p :: ps, acc, k => forcePoly1DS p fun p' => forcePoly2DSGo ps (p' :: acc) k

lemma forcePoly2DSGo_eq {α : Type*} (ps acc : List (List (List ℤ)))
    (k : List (List (List ℤ)) → α) :
    forcePoly2DSGo ps acc k = k (acc.reverse ++ ps) := by
  induction ps generalizing acc with
  | nil => simp [forcePoly2DSGo, revListGo_eq]
  | cons p ps ih => simp [forcePoly2DSGo, forcePoly1DS_eq, ih]

def forcePoly2DS {α : Type*} (A : List (List (List ℤ))) (k : List (List (List ℤ)) → α) : α :=
  forcePoly2DSGo A [] k

lemma forcePoly2DS_eq {α : Type*} (A : List (List (List ℤ))) (k : List (List (List ℤ)) → α) :
    forcePoly2DS A k = k A :=
  forcePoly2DSGo_eq A [] k

def splitHeadsTailsS {α : Type*} :
    List (List ℤ) → List ℤ → List (List ℤ) → (List ℤ → List (List ℤ) → α) → α
  | [], hs, ts, k => revListGo hs [] fun hs' => revListGo ts [] fun ts' => k hs' ts'
  | [] :: cs, hs, ts, k => splitHeadsTailsS cs (.ofNat 0 :: hs) ([] :: ts) k
  | (x :: xs) :: cs, hs, ts, k => splitHeadsTailsS cs (x :: hs) (xs :: ts) k

lemma splitHeadsTailsS_eq {α : Type*} (cs : List (List ℤ)) (hs : List ℤ) (ts : List (List ℤ))
    (k : List ℤ → List (List ℤ) → α) :
    splitHeadsTailsS cs hs ts k = splitHeadsTailsGo cs hs ts k := by
  induction cs generalizing hs ts with
  | nil => simp [splitHeadsTailsS, splitHeadsTailsGo, revListGo_eq]
  | cons c cs ih =>
    cases c with
    | nil => exact ih (0 :: hs) ([] :: ts)
    | cons x xs => exact ih (x :: hs) (xs :: ts)

def transposeMatS : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, cols => splitHeadsTailsS cols [] [] fun hs ts => hs :: transposeMatS n ts

lemma transposeMatS_eq : ∀ (L : ℕ) (cols : List (List ℤ)),
    transposeMatS L cols = transposeMat L cols
  | 0, _ => rfl
  | n + 1, cols => by
    rw [transposeMatS, transposeMat, splitHeadsTailsS_eq, splitHeadsTailsGo_eq, splitHeadsTailsGo_eq]
    simp [transposeMatS_eq n]

def splitAtS {T α : Type*} : ℕ → List T → List T → (List T → List T → α) → α
  | 0, xs, acc, k => revListGo acc [] fun slice => k slice xs
  | _ + 1, [], acc, k => revListGo acc [] fun slice => k slice []
  | m + 1, x :: xs, acc, k => splitAtS m xs (x :: acc) k

lemma splitAtS_eq {T α : Type*} :
    ∀ (K : ℕ) (xs acc : List T) (k : List T → List T → α),
      splitAtS K xs acc k = splitAtGo K xs acc k
  | 0, xs, acc, k => by simp [splitAtS, splitAtGo, revListGo_eq]
  | m + 1, [], acc, k => by simp [splitAtS, splitAtGo, revListGo_eq]
  | m + 1, x :: xs, acc, k => splitAtS_eq m xs (x :: acc) k

def unflatSlicesS (K : ℕ) : ℕ → List (List ℤ) → List (List (List ℤ))
  | 0, _ => []
  | n + 1, rows => splitAtS K rows [] fun slice rest => slice :: unflatSlicesS K n rest

lemma unflatSlicesS_eq (K : ℕ) : ∀ (N : ℕ) (rows : List (List ℤ)),
    unflatSlicesS K N rows = unflatSlices K N rows
  | 0, _ => rfl
  | n + 1, rows => by
    rw [unflatSlicesS, unflatSlices, splitAtS_eq, splitAtGo_eq, splitAtGo_eq]
    simp [unflatSlicesS_eq K n]

/-! ## Section 2: Structural Zero and Equality Predicates -/

def isZeroIntFast : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

lemma isZeroIntFast_eq (z : ℤ) : isZeroIntFast z = (z == 0) := by
  rcases z with (_ | n) | n <;> rfl

def vecAllZeroFast : List ℤ → Bool
  | [] => true
  | x :: xs => if isZeroIntFast x then vecAllZeroFast xs else false

lemma vecAllZeroFast_eq : ∀ (v : List ℤ), vecAllZeroFast v = intVecAllZero v
  | [] => rfl
  | x :: xs => by
    rw [vecAllZeroFast, intVecAllZero, isZeroIntFast_eq, vecAllZeroFast_eq xs]
    cases (x == 0) <;> rfl

def matAllZeroFast : List (List ℤ) → Bool
  | [] => true
  | r :: rs => if vecAllZeroFast r then matAllZeroFast rs else false

lemma matAllZeroFast_eq : ∀ (p : List (List ℤ)), matAllZeroFast p = allZero2D p
  | [] => rfl
  | r :: rs => by
    unfold matAllZeroFast allZero2D
    rw [List.all_cons, vecAllZeroFast_eq, matAllZeroFast_eq rs]
    change (if intVecAllZero r then allZero2D rs else false) = (intVecAllZero r && allZero2D rs)
    cases intVecAllZero r <;> rfl

def poly3DAllZeroFast : List (List (List ℤ)) → Bool
  | [] => true
  | p :: ps => if matAllZeroFast p then poly3DAllZeroFast ps else false

lemma poly3DAllZeroFast_eq : ∀ (A : List (List (List ℤ))), poly3DAllZeroFast A = allZero3D A
  | [] => rfl
  | p :: ps => by
    unfold poly3DAllZeroFast allZero3D
    rw [List.all_cons, matAllZeroFast_eq, poly3DAllZeroFast_eq ps]
    change (if allZero2D p then allZero3D ps else false) = (allZero2D p && allZero3D ps)
    cases allZero2D p <;> rfl

def intEqFast : ℤ → ℤ → Bool
  | .ofNat a, y =>
    match y with
    | .ofNat b => Nat.beq a b
    | .negSucc _ => false
  | .negSucc a, y =>
    match y with
    | .ofNat _ => false
    | .negSucc b => Nat.beq a b

lemma intEqFast_eq_true {x y : ℤ} (h : intEqFast x y = true) : x = y := by
  cases x <;> cases y <;> simp [intEqFast, Nat.beq_eq] at h <;> simp [h]

def vecEqFast : List ℤ → List ℤ → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => if intEqFast x y then vecEqFast xs ys' else false

lemma vecEqFast_eq_true : ∀ {u v : List ℤ}, vecEqFast u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    dsimp only [vecEqFast] at h
    split_ifs at h with hxy
    rw [intEqFast_eq_true hxy, vecEqFast_eq_true h]

def matEqFast : List (List ℤ) → List (List ℤ) → Bool
  | [], qs =>
    match qs with
    | [] => true
    | _ :: _ => false
  | p :: ps, qs =>
    match qs with
    | [] => false
    | q :: qs' => if vecEqFast p q then matEqFast ps qs' else false

lemma matEqFast_eq_true : ∀ {P Q : List (List ℤ)}, matEqFast P Q = true → P = Q
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | p :: ps, q :: qs, h => by
    dsimp only [matEqFast] at h
    split_ifs at h with hpq
    rw [vecEqFast_eq_true hpq, matEqFast_eq_true h]

def poly3DEqFast : List (List (List ℤ)) → List (List (List ℤ)) → Bool
  | [], Bs =>
    match Bs with
    | [] => true
    | _ :: _ => false
  | A :: As, Bs =>
    match Bs with
    | [] => false
    | B :: Bs' => if matEqFast A B then poly3DEqFast As Bs' else false

theorem poly3DEqFast_eq_true : ∀ {A B : List (List (List ℤ))}, poly3DEqFast A B = true → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | A :: As, B :: Bs, h => by
    dsimp only [poly3DEqFast] at h
    split_ifs at h with hAB
    rw [matEqFast_eq_true hAB, poly3DEqFast_eq_true h]

/-! ## Section 3: Fused Structural `l2448RedFused` (`= l2448Red`) -/

def vecAddFusedGo {α : Type*} : List ℤ → List ℤ → List ℤ → (List ℤ → α) → α
  | [], qs, acc, k => forceVecSGo qs acc k
  | r :: rs, qs, acc, k =>
    match qs with
    | [] => forceVecSGo (r :: rs) acc k
    | q :: qs' => forceInt (Int.add r q) fun z => vecAddFusedGo rs qs' (z :: acc) k

lemma vecAddFusedGo_eq {α : Type*} :
    ∀ (rs qs acc : List ℤ) (k : List ℤ → α),
      vecAddFusedGo rs qs acc k = k (acc.reverse ++ intVecAdd rs qs)
  | [], qs, acc, k => by simp [vecAddFusedGo, forceVecSGo_eq, intVecAdd]
  | r :: rs, [], acc, k => by simp [vecAddFusedGo, forceVecSGo_eq, intVecAdd]
  | r :: rs, q :: qs, acc, k => by
    simp [vecAddFusedGo, forceInt_eq, vecAddFusedGo_eq rs qs, intVecAdd]

def vecNegGo {α : Type*} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => revListGo acc [] k
  | q :: qs, acc, k => forceInt (Int.neg q) fun z => vecNegGo qs (z :: acc) k

lemma vecNegGo_eq {α : Type*} :
    ∀ (qs acc : List ℤ) (k : List ℤ → α),
      vecNegGo qs acc k = k (acc.reverse ++ intVecNeg qs)
  | [], acc, k => by simp [vecNegGo, revListGo_eq, intVecNeg]
  | q :: qs, acc, k => by simp [vecNegGo, forceInt_eq, vecNegGo_eq qs, intVecNeg]

def vecSubFusedGo {α : Type*} : List ℤ → List ℤ → List ℤ → (List ℤ → α) → α
  | [], qs, acc, k => vecNegGo qs acc k
  | r :: rs, qs, acc, k =>
    match qs with
    | [] => forceVecSGo (r :: rs) acc k
    | q :: qs' => forceInt (Int.sub r q) fun z => vecSubFusedGo rs qs' (z :: acc) k

@[simp] lemma intVecAdd_nil_right (rs : List ℤ) : intVecAdd rs [] = rs := by
  cases rs <;> rfl

@[simp] lemma intMatAdd_nil_right (rs : List (List ℤ)) : intMatAdd rs [] = rs := by
  cases rs <;> rfl

lemma int_sub_eq_add_neg_def (r q : ℤ) : Int.sub r q = Int.add r (Int.neg q) :=
  @Int.sub_eq_add_neg r q

lemma vecSubFusedGo_eq {α : Type*} :
    ∀ (rs qs acc : List ℤ) (k : List ℤ → α),
      vecSubFusedGo rs qs acc k = k (acc.reverse ++ intVecSub rs qs)
  | [], qs, acc, k => by simp [vecSubFusedGo, vecNegGo_eq, intVecSub, intVecAdd]
  | r :: rs, [], acc, k => by simp [vecSubFusedGo, forceVecSGo_eq, intVecSub, intVecNeg]
  | r :: rs, q :: qs, acc, k => by
    simp [vecSubFusedGo, forceInt_eq, vecSubFusedGo_eq rs qs, intVecSub, intVecNeg, intVecAdd,
      int_sub_eq_add_neg_def]

def dotVecAcc : List ℤ → List ℤ → ℤ → ℤ
  | [], _, acc => acc
  | a :: as, bs, acc =>
    match bs with
    | [] => acc
    | b :: bs' =>
      if isZeroIntFast a then dotVecAcc as bs' acc
      else dotVecAcc as bs' (Int.add acc (Int.mul a b))

lemma dotVecAcc_eq : ∀ (u v : List ℤ) (acc : ℤ),
    dotVecAcc u v acc = acc + dotVecPure u v
  | [], _, acc => by simp [dotVecAcc, dotVecPure]
  | _ :: _, [], acc => by simp [dotVecAcc, dotVecPure]
  | a :: as, b :: bs, acc => by
    unfold dotVecAcc
    dsimp only
    rw [isZeroIntFast_eq]
    split_ifs with ha
    · rw [dotVecAcc_eq as bs acc]
      have ha0 : a = 0 := beq_iff_eq.mp ha
      simp [dotVecPure, ha0]
    · rw [dotVecAcc_eq as bs (Int.add acc (Int.mul a b))]
      change (acc + a * b) + dotVecPure as bs = acc + (a * b + dotVecPure as bs)
      ring

lemma dotVecAcc_zero_eq_dotVec (u v : List ℤ) :
    dotVecAcc u v 0 = dotVec u v 0 := by
  rw [dotVecAcc_eq, dotVec_eq]

def vecSubApplyMatGo {α : Type*} (v : List ℤ) :
    List (List ℤ) → List ℤ → List ℤ → (List ℤ → α) → α
  | [], r, acc, k => forceVecSGo r acc k
  | col :: cols, r, acc, k =>
    match r with
    | [] =>
      forceInt (Int.neg (dotVecAcc v col (.ofNat 0))) fun z =>
      vecSubApplyMatGo v cols [] (z :: acc) k
    | r0 :: rs =>
      forceInt (Int.sub r0 (dotVecAcc v col (.ofNat 0))) fun z =>
      vecSubApplyMatGo v cols rs (z :: acc) k

lemma vecSubApplyMatGo_eq {α : Type*} (v : List ℤ) :
    ∀ (cols : List (List ℤ)) (r acc : List ℤ) (k : List ℤ → α),
      vecSubApplyMatGo v cols r acc k =
        k (acc.reverse ++ intVecSub r (cols.map (fun col => dotVec v col 0)))
  | [], r, acc, k => by
    cases r <;> simp [vecSubApplyMatGo, forceVecSGo_eq, intVecSub, intVecNeg, intVecAdd]
  | col :: cols, [], acc, k => by
    change forceInt (Int.neg (dotVecAcc v col 0))
      (fun z => vecSubApplyMatGo v cols [] (z :: acc) k) = _
    simp [forceInt_eq, dotVecAcc_zero_eq_dotVec,
      vecSubApplyMatGo_eq v cols [], intVecSub, intVecNeg, intVecAdd]
  | col :: cols, r0 :: rs, acc, k => by
    change forceInt (Int.sub r0 (dotVecAcc v col 0))
      (fun z => vecSubApplyMatGo v cols rs (z :: acc) k) = _
    simp [forceInt_eq, dotVecAcc_zero_eq_dotVec,
      vecSubApplyMatGo_eq v cols rs, intVecSub, intVecNeg, intVecAdd, int_sub_eq_add_neg_def]

def vecSubApplyMatFused {α : Type*} (matT : List (List ℤ)) (r v : List ℤ)
    (k : List ℤ → α) : α :=
  if vecAllZeroFast v then forceVecS r k
  else vecSubApplyMatGo v matT r [] k

lemma vecSubApplyMatFused_eq {α : Type*} (matT : List (List ℤ)) (r v : List ℤ)
    (k : List ℤ → α) :
    vecSubApplyMatFused matT r v k = k (intVecSub r (applyMatT matT v)) := by
  unfold vecSubApplyMatFused applyMatT
  rw [vecAllZeroFast_eq]
  split_ifs with hv0
  · rw [forceVecS_eq]
    cases r <;> rfl
  · rw [vecSubApplyMatGo_eq, List.reverse_nil, List.nil_append]

def poly2DNegMatGo {α : Type*} (matT : List (List ℤ)) :
    List (List ℤ) → List (List ℤ) → (List (List ℤ) → α) → α
  | [], acc, k => revListGo acc [] k
  | q :: qs, acc, k =>
    vecSubApplyMatFused matT [] q fun w => poly2DNegMatGo matT qs (w :: acc) k

lemma poly2DNegMatGo_eq {α : Type*} (matT : List (List ℤ)) :
    ∀ (qs acc : List (List ℤ)) (k : List (List ℤ) → α),
      poly2DNegMatGo matT qs acc k =
        k (acc.reverse ++ poly2DNeg (qs.map (applyMatT matT)))
  | [], acc, k => by simp [poly2DNegMatGo, revListGo_eq, poly2DNeg]
  | q :: qs, acc, k => by
    simp [poly2DNegMatGo, vecSubApplyMatFused_eq, poly2DNegMatGo_eq matT qs,
      poly2DNeg, intVecSub, intVecAdd]

def poly2DSubMatGo {α : Type*} (matT : List (List ℤ)) :
    List (List ℤ) → List (List ℤ) → List (List ℤ) → (List (List ℤ) → α) → α
  | [], qs, acc, k => poly2DNegMatGo matT qs acc k
  | r :: rs, qs, acc, k =>
    match qs with
    | [] => forceVecS r fun r' => poly2DSubMatGo matT rs [] (r' :: acc) k
    | q :: qs' => vecSubApplyMatFused matT r q fun w => poly2DSubMatGo matT rs qs' (w :: acc) k

lemma poly2DSubMatGo_eq {α : Type*} (matT : List (List ℤ)) :
    ∀ (rs qs acc : List (List ℤ)) (k : List (List ℤ) → α),
      poly2DSubMatGo matT rs qs acc k =
        k (acc.reverse ++ poly2DSub rs (mulMatPoly1D matT qs))
  | [], qs, acc, k => by
    simp [poly2DSubMatGo, poly2DNegMatGo_eq, poly2DSub, poly2DAdd, intMatAdd,
      mulMatPoly1D, forcePoly1D_eq]
  | r :: rs, [], acc, k => by
    have hmul0 : mulMatPoly1D matT [] = [] := rfl
    simp [poly2DSubMatGo, forceVecS_eq, poly2DSubMatGo_eq matT rs [], hmul0,
      poly2DSub, poly2DNeg, poly2DAdd]
  | r :: rs, q :: qs, acc, k => by
    have hmul : mulMatPoly1D matT (q :: qs) = applyMatT matT q :: mulMatPoly1D matT qs := by
      simp [mulMatPoly1D, forcePoly1D_eq]
    simp [poly2DSubMatGo, vecSubApplyMatFused_eq, poly2DSubMatGo_eq matT rs qs,
      hmul, poly2DSub, poly2DNeg, poly2DAdd, intMatAdd, intVecSub]

def vecNegScaleGo {α : Type*} (f : ℤ) :
    List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => revListGo acc [] k
  | q :: qs, acc, k =>
    forceInt (Int.neg (Int.mul f q)) fun z => vecNegScaleGo f qs (z :: acc) k

lemma vecNegScaleGo_eq {α : Type*} (f : ℤ) :
    ∀ (qs acc : List ℤ) (k : List ℤ → α),
      vecNegScaleGo f qs acc k = k (acc.reverse ++ intVecNeg (intVecScale f qs))
  | [], acc, k => by simp [vecNegScaleGo, revListGo_eq, intVecScale, intVecNeg]
  | q :: qs, acc, k => by
    simp [vecNegScaleGo, forceInt_eq, vecNegScaleGo_eq f qs, intVecScale, intVecNeg]

def vecSubScaleGo {α : Type*} (f : ℤ) :
    List ℤ → List ℤ → List ℤ → (List ℤ → α) → α
  | [], qs, acc, k => vecNegScaleGo f qs acc k
  | r :: rs, qs, acc, k =>
    match qs with
    | [] => forceInt r fun z => vecSubScaleGo f rs [] (z :: acc) k
    | q :: qs' => forceInt (Int.sub r (Int.mul f q)) fun z => vecSubScaleGo f rs qs' (z :: acc) k

lemma vecSubScaleGo_eq {α : Type*} (f : ℤ) :
    ∀ (rs qs acc : List ℤ) (k : List ℤ → α),
      vecSubScaleGo f rs qs acc k = k (acc.reverse ++ intVecSub rs (intVecScale f qs))
  | [], qs, acc, k => by
    simp [vecSubScaleGo, vecNegScaleGo_eq, intVecSub, intVecAdd]
  | r :: rs, [], acc, k => by
    simp [vecSubScaleGo, forceInt_eq, vecSubScaleGo_eq f rs [], intVecScale, intVecSub,
      intVecNeg]
  | r :: rs, q :: qs, acc, k => by
    simp [vecSubScaleGo, forceInt_eq, vecSubScaleGo_eq f rs qs, intVecScale, intVecSub,
      intVecNeg, intVecAdd, int_sub_eq_add_neg_def]

def poly2DNegScaleGo {α : Type*} (f : ℤ) :
    List (List ℤ) → List (List ℤ) → (List (List ℤ) → α) → α
  | [], acc, k => revListGo acc [] k
  | q :: qs, acc, k =>
    vecNegScaleGo f q [] fun w => poly2DNegScaleGo f qs (w :: acc) k

lemma poly2DNegScaleGo_eq {α : Type*} (f : ℤ) :
    ∀ (qs acc : List (List ℤ)) (k : List (List ℤ) → α),
      poly2DNegScaleGo f qs acc k = k (acc.reverse ++ poly2DNeg (poly2DScaleZ f qs))
  | [], acc, k => by simp [poly2DNegScaleGo, revListGo_eq, poly2DScaleZ, poly2DNeg]
  | q :: qs, acc, k => by
    simp [poly2DNegScaleGo, vecNegScaleGo_eq, poly2DNegScaleGo_eq f qs, poly2DScaleZ, poly2DNeg]

def poly2DSubScaleGo {α : Type*} (f : ℤ) :
    List (List ℤ) → List (List ℤ) → List (List ℤ) → (List (List ℤ) → α) → α
  | [], qs, acc, k => poly2DNegScaleGo f qs acc k
  | r :: rs, qs, acc, k =>
    match qs with
    | [] => forceVecS r fun r' => poly2DSubScaleGo f rs [] (r' :: acc) k
    | q :: qs' => vecSubScaleGo f r q [] fun w => poly2DSubScaleGo f rs qs' (w :: acc) k

lemma poly2DSubScaleGo_eq {α : Type*} (f : ℤ) :
    ∀ (rs qs acc : List (List ℤ)) (k : List (List ℤ) → α),
      poly2DSubScaleGo f rs qs acc k = k (acc.reverse ++ poly2DSub rs (poly2DScaleZ f qs))
  | [], qs, acc, k => by
    simp [poly2DSubScaleGo, poly2DNegScaleGo_eq, poly2DSub, poly2DAdd, intMatAdd]
  | r :: rs, [], acc, k => by
    simp [poly2DSubScaleGo, forceVecS_eq, poly2DSubScaleGo_eq f rs [], poly2DScaleZ,
      poly2DSub, poly2DNeg, poly2DAdd]
  | r :: rs, q :: qs, acc, k => by
    simp [poly2DSubScaleGo, vecSubScaleGo_eq, poly2DSubScaleGo_eq f rs qs, poly2DScaleZ,
      poly2DSub, poly2DNeg, poly2DAdd, intMatAdd, intVecSub]

def zipSubScaleFused {α : Type*} (Q : List (List ℤ)) :
    List (List (List ℤ)) → List ℤ → List (List (List ℤ)) → (List (List (List ℤ)) → α) → α
  | [], _, acc, k => revListGo acc [] k
  | R :: Rs, fs, acc, k =>
    match fs with
    | [] => revListGo acc [] k
    | f :: fs' =>
      if isZeroIntFast f then zipSubScaleFused Q Rs fs' (R :: acc) k
      else poly2DSubScaleGo f R Q [] fun w => zipSubScaleFused Q Rs fs' (w :: acc) k

lemma zipSubScaleFused_eq {α : Type*} (Q : List (List ℤ)) :
    ∀ (Rs : List (List (List ℤ))) (fs : List ℤ) (acc : List (List (List ℤ)))
      (k : List (List (List ℤ)) → α),
      zipSubScaleFused Q Rs fs acc k =
        k (acc.reverse ++ List.zipWith (fun R f => poly2DSubScaleZ R f Q) Rs fs)
  | [], _, acc, k => by simp [zipSubScaleFused, revListGo_eq]
  | _ :: _, [], acc, k => by simp [zipSubScaleFused, revListGo_eq]
  | R :: Rs, f :: fs, acc, k => by
    dsimp only [zipSubScaleFused, List.zipWith_cons_cons]
    rw [isZeroIntFast_eq, poly2DSubScaleZ]
    split_ifs with hf0
    · simp [zipSubScaleFused_eq Q Rs fs]
    · simp [poly2DSubScaleGo_eq, forcePoly1D_eq, zipSubScaleFused_eq Q Rs fs]

def redF18ShiftFused (f18t : List ℤ) (P : List (List ℤ)) (st : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  forcePoly1DS P fun P' =>
  match st with
  | [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =>
    if matAllZeroFast u17 then
      [P', u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
    else
      zipSubScaleFused u17
        [P', u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
        f18t [] id
  | _ => st

lemma redF18ShiftFused_eq (P : List (List ℤ)) {st : List (List (List ℤ))} (hst : st.length = 18) :
    redF18ShiftFused f18IntTail P st = redF18ShiftAdd P st := by
  rcases st with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8,
    _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | ⟨u16, _ | ⟨u17,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hst; done)
  unfold redF18ShiftFused redF18ShiftAdd
  rw [forcePoly1DS_eq]
  dsimp only [List.getD, List.take, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some]
  rw [matAllZeroFast_eq]
  split_ifs
  · rfl
  · rw [zipSubScaleFused_eq]; rfl

def zipSubMatFused {α : Type*} (Q : List (List ℤ)) :
    List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ)) →
      (List (List (List ℤ)) → α) → α
  | [], _, acc, k => revListGo acc [] k
  | R :: Rs, ms, acc, k =>
    match ms with
    | [] => revListGo acc [] k
    | matT :: ms' =>
      poly2DSubMatGo matT R Q [] fun w => zipSubMatFused Q Rs ms' (w :: acc) k

lemma zipSubMatFused_eq {α : Type*} (Q : List (List ℤ)) :
    ∀ (Rs ms acc : List (List (List ℤ))) (k : List (List (List ℤ)) → α),
      zipSubMatFused Q Rs ms acc k =
        k (acc.reverse ++ List.zipWith
          (fun R matT => forcePoly1D (poly2DSub R (mulMatPoly1D matT Q)) id) Rs ms)
  | [], _, acc, k => by simp [zipSubMatFused, revListGo_eq]
  | _ :: _, [], acc, k => by simp [zipSubMatFused, revListGo_eq]
  | R :: Rs, matT :: ms, acc, k => by
    simp [zipSubMatFused, poly2DSubMatGo_eq, forcePoly1D_eq, zipSubMatFused_eq Q Rs ms]

def redB17Fused (mGs : List (List (List ℤ))) : List (List (List ℤ)) → List (List (List ℤ))
  | [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17] =>
    if matAllZeroFast u17 then
      [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
    else
      zipSubMatFused u17
        [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
        mGs [] id
  | st => st.take 17

lemma redB17Fused_eq {st : List (List (List ℤ))} (hst : st.length = 18) :
    redB17Fused mGsT st = redB17 st := by
  rcases st with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8,
    _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | ⟨u16, _ | ⟨u17,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hst; done)
  unfold redB17Fused redB17
  dsimp only [List.getD, List.take, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  rw [matAllZeroFast_eq]
  by_cases hQ : allZero2D u17 = true <;> simp [hQ, zipSubMatFused_eq]

def e144ShiftAddFused (m0 m2 m4 m6 : List (List ℤ)) (c : List ℤ) :
    List (List ℤ) → List (List ℤ)
  | [u0, u1, u2, u3, u4, u5, u6, u7] =>
    if vecAllZeroFast u7 then
      [c, u0, u1, u2, u3, u4, u5, u6]
    else
      vecSubApplyMatFused m0 c  u7 fun v0 =>
      vecSubApplyMatFused m2 u1 u7 fun v2 =>
      vecSubApplyMatFused m4 u3 u7 fun v4 =>
      vecSubApplyMatFused m6 u5 u7 fun v6 =>
      [v0, u0, v2, u2, v4, u4, v6, u6]
  | st => st

lemma e144ShiftAddFused_eq (c : List ℤ) (st : List (List ℤ)) :
    e144ShiftAddFused mC0T mC2T mC4T mC6T c st = e144ShiftAdd c st := by
  rcases st with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  dsimp only [e144ShiftAddFused, e144ShiftAdd]
  rw [vecAllZeroFast_eq]
  split_ifs
  · rfl
  · simp [vecSubApplyMatFused_eq, forceVec_eq]

def e144RedFused (m0 m2 m4 m6 : List (List ℤ)) (p : List (List ℤ)) : List (List ℤ) :=
  p.foldr (e144ShiftAddFused m0 m2 m4 m6) e144Zero

lemma e144RedFused_eq : ∀ (p : List (List ℤ)),
    e144RedFused mC0T mC2T mC4T mC6T p = e144Red p
  | [] => rfl
  | c :: cs => by
    change e144ShiftAddFused mC0T mC2T mC4T mC6T c (e144RedFused mC0T mC2T mC4T mC6T cs) =
      e144ShiftAdd c (e144Red cs)
    rw [e144RedFused_eq cs, e144ShiftAddFused_eq]

def mapE144RedFused {α : Type*} (m0 m2 m4 m6 : List (List ℤ)) :
    List (List (List ℤ)) → List (List (List ℤ)) → (List (List (List ℤ)) → α) → α
  | [], acc, k => revListGo acc [] k
  | P :: Ps, acc, k =>
    forcePoly1DS (e144RedFused m0 m2 m4 m6 P) fun P' =>
    mapE144RedFused m0 m2 m4 m6 Ps (P' :: acc) k

lemma mapE144RedFused_eq {α : Type*} :
    ∀ (Ps acc : List (List (List ℤ))) (k : List (List (List ℤ)) → α),
      mapE144RedFused mC0T mC2T mC4T mC6T Ps acc k =
        k (acc.reverse ++ Ps.map e144Red)
  | [], acc, k => by simp [mapE144RedFused, revListGo_eq]
  | P :: Ps, acc, k => by
    simp [mapE144RedFused, forcePoly1DS_eq, e144RedFused_eq, mapE144RedFused_eq Ps]

def l2448RedFused (A : List (List (List ℤ))) : List (List (List ℤ)) :=
  forceVecS f18IntTail fun f18t =>
  forcePoly1DS mC0T fun m0 =>
  forcePoly1DS mC2T fun m2 =>
  forcePoly1DS mC4T fun m4 =>
  forcePoly1DS mC6T fun m6 =>
  forcePoly2DS mGsT fun mGs =>
  forcePoly2DS (A.foldr (redF18ShiftFused f18t) redF18Zero) fun st1 =>
  forcePoly2DS (redB17Fused mGs st1) fun st2 =>
  mapE144RedFused m0 m2 m4 m6 st2 [] id

theorem l2448RedFused_eq (A : List (List (List ℤ))) :
    l2448RedFused A = l2448Red A := by
  unfold l2448RedFused l2448Red
  simp only [forceVecS_eq, forcePoly1DS_eq, forcePoly2DS_eq]
  have hfold : A.foldr (redF18ShiftFused f18IntTail) redF18Zero = redF18 A := by
    induction A with
    | nil => rfl
    | cons P Ps ih =>
      change redF18ShiftFused f18IntTail P (Ps.foldr (redF18ShiftFused f18IntTail) redF18Zero) =
        redF18ShiftAdd P (redF18 Ps)
      rw [ih, redF18ShiftFused_eq P (redF18_length Ps)]
  rw [hfold, redB17Fused_eq (redF18_length A), mapE144RedFused_eq]
  rfl

theorem evalL2448_l2448RedFused (A : List (List (List ℤ))) :
    evalL2448 (l2448RedFused A) = evalL2448 A := by
  rw [l2448RedFused_eq, evalL2448_l2448Red]

theorem evalL2448_zero_of_l2448RedFused {A : List (List (List ℤ))}
    (h : poly3DAllZeroFast (l2448RedFused A) = true) :
    evalL2448 A = 0 := by
  rw [poly3DAllZeroFast_eq, l2448RedFused_eq] at h
  exact evalL2448_zero_of_l2448Red h

/-! ## Section 4: Bit-Shift Kronecker Packing, Unpacking, and Single-Unpack Pair Checkpoints -/

lemma shiftLeft_one_eq_two_pow (n : ℕ) : (1 <<< n : ℕ) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

def shiftLeftInt (b : ℕ) : ℤ → ℤ
  | .ofNat n => .ofNat (n <<< b)
  | .negSucc n => Int.negOfNat ((n + 1) <<< b)

lemma shiftLeftInt_eq (b : ℕ) (z : ℤ) : shiftLeftInt b z = ((1 <<< b : ℕ) : ℤ) * z := by
  cases z with
  | ofNat n =>
    change (((n <<< b : ℕ) : ℤ)) = ((1 <<< b : ℕ) : ℤ) * (n : ℤ)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    push_cast
    ring
  | negSucc n =>
    have hnegOfNat : ∀ m : ℕ, Int.negOfNat m = -(m : ℤ) := by
      intro m; cases m <;> rfl
    change Int.negOfNat ((n + 1) <<< b) = ((1 <<< b : ℕ) : ℤ) * (-(((n + 1 : ℕ) : ℤ)))
    rw [hnegOfNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    push_cast
    ring

def packPairsShift (b : ℕ) : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => Int.add x (shiftLeftInt b y) :: packPairsShift b rest

lemma packPairsShift_eq (b : ℕ) : ∀ (xs : List ℤ),
    packPairsShift b xs = packPairsInt ((1 <<< b : ℕ) : ℤ) xs
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
    simp only [packPairsShift, packPairsInt, shiftLeftInt_eq, packPairsShift_eq b rest]
    rfl

def packTreeShift : ℕ → ℕ → List ℤ → ℤ
  | 0, b, xs => evalIntPoly (Int.cast : ℤ → ℤ) xs (.ofNat (1 <<< b))
  | d + 1, b, xs =>
    match xs with
    | [] => .ofNat 0
    | [x] => x
    | _ :: _ :: _ =>
      forceNat (b * 2) fun b2 =>
      forceVecS (packPairsShift b xs) fun xs2 =>
      packTreeShift d b2 xs2

lemma two_shiftLeft_mul_int (b : ℕ) :
    (((1 <<< b : ℕ) : ℤ) * ((1 <<< b : ℕ) : ℤ)) = ((1 <<< (b * 2) : ℕ) : ℤ) := by
  rw [shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow,
    show b * 2 = b + b by omega, pow_add]
  push_cast
  rfl

lemma packTreeShift_eq : ∀ (d b : ℕ) (xs : List ℤ),
    packTreeShift d b xs = packTreeAux d ((1 <<< b : ℕ) : ℤ) xs
  | 0, _, _ => rfl
  | d + 1, _, [] => rfl
  | d + 1, _, [x] => rfl
  | d + 1, b, x :: y :: rest => by
    simp only [packTreeShift, packTreeAux, forceNat_eq, forceVecS_eq, packPairsShift_eq,
      packTreeShift_eq d (b * 2), two_shiftLeft_mul_int]

def unpackShiftAcc (M : ℤ) (b : ℕ) : ℕ → ℕ → ℕ → List ℤ → List ℤ
  | _, 0, _, acc => acc
  | 0, _, u, acc => forceInt (Int.sub (Int.ofNat u) M) fun z => z :: acc
  | d + 1, limit, u, acc =>
    let half := 1 <<< d
    let sh := half * b
    if limit ≤ half then
      forceNat (u - ((u >>> sh) <<< sh)) fun ulo =>
      unpackShiftAcc M b d limit ulo acc
    else
      forceNat (u >>> sh) fun uhi =>
      forceNat (u - (uhi <<< sh)) fun ulo =>
      let accHi := unpackShiftAcc M b d (limit - half) uhi acc
      unpackShiftAcc M b d half ulo accHi

lemma makePowsDesc_snd_shift (X : ℕ) : ∀ d : ℕ, (makePowsDesc X d).2 = (1 <<< d)
  | 0 => rfl
  | d + 1 => by
    have h := (makePowsDesc_valid X (d + 1)).2
    rw [h, shiftLeft_one_eq_two_pow]

lemma makePowsDesc_fst_succ_shift (b : ℕ) : ∀ d : ℕ,
    (makePowsDesc (1 <<< b) (d + 1)).1 =
      ((1 <<< d, 1 <<< ((1 <<< d) * b)) :: (makePowsDesc (1 <<< b) d).1)
  | 0 => by
    change [(1, 1 <<< b)] = [(1 <<< 0, 1 <<< ((1 <<< 0) * b))]
    have h0 : (1 <<< 0 : ℕ) = 1 := rfl
    rw [h0, one_mul]
  | d + 1 => by
    have ih := makePowsDesc_fst_succ_shift b d
    have hsnd := makePowsDesc_snd_shift (1 <<< b) (d + 1)
    conv_lhs => unfold makePowsDesc
    rcases hmd : makePowsDesc (1 <<< b) (d + 1) with ⟨ps, h⟩
    have hps : ps = (1 <<< d, 1 <<< ((1 <<< d) * b)) :: (makePowsDesc (1 <<< b) d).1 := by
      simpa [hmd] using ih
    have hh : h = 1 <<< (d + 1) := by simpa [hmd] using hsnd
    subst hps hh
    dsimp only
    congr 2
    simp only [shiftLeft_one_eq_two_pow, ← pow_add]
    congr 1
    ring

lemma shiftRight_eq_div_shiftLeft (u sh : ℕ) : u >>> sh = u / (1 <<< sh) := by
  rw [Nat.shiftRight_eq_div_pow, shiftLeft_one_eq_two_pow]

lemma sub_shiftRight_shiftLeft_eq_mod (u sh : ℕ) :
    u - ((u >>> sh) <<< sh) = u % (1 <<< sh) := by
  have hdiv := Nat.div_add_mod u (1 <<< sh)
  rw [shiftRight_eq_div_shiftLeft, Nat.shiftLeft_eq, ← shiftLeft_one_eq_two_pow,
    Nat.mul_comm _ (1 <<< sh)]
  omega

lemma unpackShiftAcc_eq (M : ℤ) (b : ℕ) :
    ∀ (d limit u : ℕ) (acc : List ℤ),
      unpackShiftAcc M b d limit u acc =
        unpackSubAcc M (makePowsDesc (1 <<< b) d).1 limit u acc
  | d, 0, u, acc => by simp [unpackShiftAcc, unpackSubAcc]
  | 0, limit + 1, u, acc => by
    change forceInt (Int.sub (Int.ofNat u) M) (fun z => z :: acc) =
      forceInt ((u : ℤ) - M) (fun z => z :: acc)
    rfl
  | d + 1, limit + 1, u, acc => by
    rw [makePowsDesc_fst_succ_shift b d]
    simp only [unpackShiftAcc, unpackSubAcc]
    set half := 1 <<< d
    set sh := half * b
    split_ifs with hle
    · rw [forceNat_eq, forceNat_eq, sub_shiftRight_shiftLeft_eq_mod,
        unpackShiftAcc_eq M b d (limit + 1)]
    · rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq,
        sub_shiftRight_shiftLeft_eq_mod, shiftRight_eq_div_shiftLeft,
        unpackShiftAcc_eq M b d (limit + 1 - half),
        unpackShiftAcc_eq M b d half]

def sumNatAbsAcc : List ℤ → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc => sumNatAbsAcc cs (Nat.add acc c.natAbs)

lemma sumNatAbsAcc_eq : ∀ (cs : List ℤ) (acc : ℕ), sumNatAbsAcc cs acc = acc + sumNatAbs cs
  | [], acc => by simp [sumNatAbsAcc, sumNatAbs]
  | c :: cs, acc => by
    simp only [sumNatAbsAcc, sumNatAbs, sumNatAbsAcc_eq cs]
    change (acc + c.natAbs) + sumNatAbs cs = acc + (c.natAbs + sumNatAbs cs)
    omega

def ok18Kron1DShiftMt (mt : List (List (List ℤ))) (treeDepth : ℕ)
    (p q : List (List ℤ)) : List (List ℤ) :=
  forceNat (p.length + q.length) fun L =>
  if L = 0 then [] else
  forcePoly1DS ((List.range 18).map (coord1D p)) fun colsP =>
  forcePoly1DS ((List.range 18).map (coord1D q)) fun colsQ =>
  forceNat ((colsP.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumP =>
  forceNat ((colsQ.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumQ =>
  forceNat (((sumP * sumQ) <<< 64) + 1) fun bnd1 =>
  forceNat (findHalfBits bnd1) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  forceVecS (colsP.map (packTreeShift treeDepth b)) fun pa =>
  forceVecS (colsQ.map (packTreeShift treeDepth b)) fun pb =>
  forcePoly1DS (outerInt pa pb) fun prodMat =>
  forceVecS (contractOk18Aux prodMat mt) fun pc =>
  forceInt (packTreeShift treeDepth b (List.replicate L (.ofNat M))) fun bias =>
  let colsC := pc.map (fun z =>
    forceNat (Int.add z bias).toNat fun uNat =>
      unpackShiftAcc (.ofNat M) b treeDepth L uNat [])
  transposeMatS L colsC

lemma ok18Kron1DShiftMt_eq (treeDepth : ℕ) (p q : List (List ℤ)) :
    ok18Kron1DShiftMt mtOk18 treeDepth p q = ok18Kron1DFast treeDepth p q := by
  unfold ok18Kron1DShiftMt ok18Kron1DFast
  simp only [forceNat_eq, forcePoly1DS_eq, forceVecS_eq, forceInt_eq,
    forceVec_eq, forcePoly1D_eq, forcePows_eq, makePowsStrict_eq,
    transposeMatS_eq]
  split_ifs with hL
  · rfl
  · have hsum : (fun c : List ℤ => sumNatAbsAcc c 0) = sumNatAbs := by
      funext c; simp [sumNatAbsAcc_eq]
    have hadd : Nat.add = (· + · : ℕ → ℕ → ℕ) := rfl
    rw [hsum, hadd]
    set sumP := (((List.range 18).map (coord1D p)).map sumNatAbs).foldl (· + ·) 0
    set sumQ := (((List.range 18).map (coord1D q)).map sumNatAbs).foldl (· + ·) 0
    set halfBits := findHalfBits (((sumP * sumQ) <<< 64) + 1)
    have hpack : packTreeShift treeDepth (halfBits + 1) =
        packTreeStrict treeDepth ((1 <<< (halfBits + 1) : ℕ) : ℤ) := by
      funext xs
      rw [packTreeShift_eq, packTreeStrict_eq]
    rw [hpack]
    congr 1
    apply List.map_congr_left
    intro z _
    exact unpackShiftAcc_eq ((1 <<< halfBits : ℕ) : ℤ) (halfBits + 1) treeDepth
      (p.length + q.length) (z + _).toNat []

def ok18Kron2DShiftMt (mt : List (List (List ℤ))) (K : ℕ)
    (A B : List (List (List ℤ))) : List (List (List ℤ)) :=
  forceNat (A.length + B.length) fun N =>
  if N = 0 then [] else
  forcePoly2DS (unflatSlicesS K N (ok18Kron1DShiftMt mt 9 (flatPoly2D K A) (flatPoly2D K B))) id

theorem ok18Kron2DShiftMt_eq (K : ℕ) (A B : List (List (List ℤ))) :
    ok18Kron2DShiftMt mtOk18 K A B = ok18Kron2DFast K A B := by
  unfold ok18Kron2DShiftMt ok18Kron2DFast
  simp only [forceNat_eq, forcePoly2DS_eq, id_eq, unflatSlicesS_eq, ok18Kron1DShiftMt_eq]

/-! ## Section 5: Fused Single-Unpack 2D Kronecker Difference/Sum Checkpoints -/

def ok18Kron1DPairShiftMt (isSub : Bool) (mt : List (List (List ℤ))) (treeDepth L : ℕ)
    (p1 q1 p2 q2 : List (List ℤ)) : List (List ℤ) :=
  if L = 0 then [] else
  forcePoly1DS ((List.range 18).map (coord1D p1)) fun colsA =>
  forcePoly1DS ((List.range 18).map (coord1D q1)) fun colsB =>
  forcePoly1DS ((List.range 18).map (coord1D p2)) fun colsC =>
  forcePoly1DS ((List.range 18).map (coord1D q2)) fun colsD =>
  forceNat ((colsA.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumA =>
  forceNat ((colsB.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumB =>
  forceNat ((colsC.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumC =>
  forceNat ((colsD.map (fun c => sumNatAbsAcc c 0)).foldl Nat.add 0) fun sumD =>
  forceNat (((sumA * sumB + sumC * sumD) <<< 64) + 1) fun bnd =>
  forceNat (findHalfBits bnd) fun halfBits =>
  forceNat (1 <<< halfBits) fun M =>
  forceNat (halfBits + 1) fun b =>
  forceVecS (colsA.map (packTreeShift treeDepth b)) fun pa =>
  forceVecS (colsB.map (packTreeShift treeDepth b)) fun pb =>
  forcePoly1DS (outerInt pa pb) fun prodAB =>
  forceVecS (contractOk18Aux prodAB mt) fun pc1 =>
  forceVecS (colsC.map (packTreeShift treeDepth b)) fun pc_in =>
  forceVecS (colsD.map (packTreeShift treeDepth b)) fun pd_in =>
  forcePoly1DS (outerInt pc_in pd_in) fun prodCD =>
  forceVecS (contractOk18Aux prodCD mt) fun pc2 =>
  (if isSub then vecSubFusedGo pc1 pc2 [] else vecAddFusedGo pc1 pc2 []) fun pcPair =>
  forceInt (packTreeShift treeDepth b (List.replicate L (.ofNat M))) fun bias =>
  let colsOut := pcPair.map (fun z =>
    forceNat (Int.add z bias).toNat fun uNat =>
      unpackShiftAcc (.ofNat M) b treeDepth L uNat [])
  transposeMatS L colsOut

lemma evalOk18Poly_poly2DNeg {R : Type*} [CommRing R] [Algebra K18 R] (x : R) :
    ∀ (p : List (List ℤ)), evalOk18Poly (poly2DNeg p) x = -evalOk18Poly p x
  | [] => by simp [poly2DNeg, evalOk18Poly]
  | u :: us => by
    have ih := evalOk18Poly_poly2DNeg x us
    unfold poly2DNeg at ih ⊢
    simp only [List.map_cons, evalOk18Poly, evalOk18_neg, map_neg, ih]
    ring

lemma toZPoly_coord1D_poly2DNeg (p : List (List ℤ)) (k : ℕ) :
    toZPoly (coord1D (poly2DNeg p) k) = -toZPoly (coord1D p k) := by
  induction p with
  | nil => simp [poly2DNeg, coord1D, toZPoly]
  | cons u us ih =>
    unfold poly2DNeg at ih ⊢
    rw [List.map_cons, coord1D_cons, coord1D_cons, toZPoly, toZPoly,
      getD_intVecNeg, map_neg, ih]
    ring

lemma intMatAdd_length : ∀ (a b : List (List ℤ)),
    (intMatAdd a b).length = max a.length b.length
  | [], b => by simp [intMatAdd]
  | a, [] => by cases a <;> simp [intMatAdd]
  | _ :: as, _ :: bs => by simp [intMatAdd, intMatAdd_length as bs, Nat.succ_max_succ]

set_option maxHeartbeats 1200000 in
theorem evalOk18Poly_ok18Kron1DPairShiftMt {R : Type*} [CommRing R] [Algebra K18 R]
    (isSub : Bool) (treeDepth L : ℕ) (p1 q1 p2 q2 : List (List ℤ))
    (hL1 : p1.length + q1.length ≤ L) (hL2 : p2.length + q2.length ≤ L)
    (hcap : L ≤ 2 ^ treeDepth) (x : R) :
    evalOk18Poly (ok18Kron1DPairShiftMt isSub mtOk18 treeDepth L p1 q1 p2 q2) x =
      if isSub then
        evalOk18Poly p1 x * evalOk18Poly q1 x - evalOk18Poly p2 x * evalOk18Poly q2 x
      else
        evalOk18Poly p1 x * evalOk18Poly q1 x + evalOk18Poly p2 x * evalOk18Poly q2 x := by
  set m1 := polyMulOk1D p1 q1
  set m2 := polyMulOk1D p2 q2
  set mOut := if isSub then poly2DSub m1 m2 else intMatAdd m1 m2
  have hmOut_eval :
      evalOk18Poly mOut x =
        if isSub then
          evalOk18Poly p1 x * evalOk18Poly q1 x - evalOk18Poly p2 x * evalOk18Poly q2 x
        else
          evalOk18Poly p1 x * evalOk18Poly q1 x + evalOk18Poly p2 x * evalOk18Poly q2 x := by
    dsimp only [mOut, m1, m2]
    cases isSub
    · simp [evalOk18Poly_intMatAdd, evalOk18Poly_polyMulOk1D]
    · simp [poly2DSub, poly2DAdd, evalOk18Poly_intMatAdd, evalOk18Poly_poly2DNeg,
        evalOk18Poly_polyMulOk1D, sub_eq_add_neg]
  rw [← hmOut_eval]
  have hmOut_len : mOut.length ≤ L := by
    have hm1 : m1.length ≤ L := le_trans (polyMulOk1D_length_le p1 q1) hL1
    have hm2 : m2.length ≤ L := le_trans (polyMulOk1D_length_le p2 q2) hL2
    dsimp only [mOut]
    cases isSub <;> simp [poly2DSub, poly2DAdd, poly2DNeg, intMatAdd_length] <;> omega
  unfold ok18Kron1DPairShiftMt
  by_cases hL0 : L = 0
  · simp only [hL0, ↓reduceIte]
    have hm0 : mOut = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hm0]
  · simp only [hL0, ↓reduceIte, forcePoly1DS_eq, forceNat_eq, forceVecS_eq, forceInt_eq,
      transposeMatS_eq]
    have hsum_fn : (fun c : List ℤ => sumNatAbsAcc c 0) = sumNatAbs := by
      funext c; simp [sumNatAbsAcc_eq]
    have hadd_fn : Nat.add = (· + · : ℕ → ℕ → ℕ) := rfl
    rw [hsum_fn, hadd_fn]
    set colsA := (List.range 18).map (coord1D p1)
    set colsB := (List.range 18).map (coord1D q1)
    set colsC := (List.range 18).map (coord1D p2)
    set colsD := (List.range 18).map (coord1D q2)
    generalize hsumA_def : (colsA.map sumNatAbs).foldl (· + ·) 0 = sumA
    generalize hsumB_def : (colsB.map sumNatAbs).foldl (· + ·) 0 = sumB
    generalize hsumC_def : (colsC.map sumNatAbs).foldl (· + ·) 0 = sumC
    generalize hsumD_def : (colsD.map sumNatAbs).foldl (· + ·) 0 = sumD
    generalize hbnd_def : ((sumA * sumB + sumC * sumD) <<< 64) + 1 = bnd
    have hbnd_gt : (sumA * sumB + sumC * sumD) * 2 ^ 64 < bnd := by
      rw [← hbnd_def, Nat.shiftLeft_eq]
      omega
    clear hbnd_def
    generalize hhb_def : findHalfBits bnd = halfBits
    generalize hM_def : (1 <<< halfBits : ℕ) = M
    set b := halfBits + 1
    set X := 1 <<< b
    have hM_eq : M = 2 ^ halfBits := by rw [← hM_def, shiftLeft_one_eq_two_pow]
    have hX_eq : X = 2 * M := by
      dsimp only [X, b]
      rw [hM_eq, shiftLeft_one_eq_two_pow, pow_succ']
    have hM_pos : 0 < M := by rw [hM_eq]; exact Nat.pow_pos (by decide)
    have hbnd_lt_M : (sumA * sumB + sumC * sumD) * 2 ^ 64 < M := by
      rw [hM_eq, ← hhb_def]
      exact lt_trans hbnd_gt (lt_two_pow_findHalfBits bnd)
    clear hM_def hM_eq hhb_def hbnd_gt bnd
    have hX_pos : 0 < X := by omega
    have hpack_fn : packTreeShift treeDepth b = packTreeAux treeDepth (X : ℤ) :=
      funext (packTreeShift_eq treeDepth b)
    rw [hpack_fn]
    set pa := colsA.map (packTreeAux treeDepth (X : ℤ))
    set pb := colsB.map (packTreeAux treeDepth (X : ℤ))
    set pc_in := colsC.map (packTreeAux treeDepth (X : ℤ))
    set pd_in := colsD.map (packTreeAux treeDepth (X : ℤ))
    have hpa_len : pa.length = 18 := by simp [pa, colsA]
    have hpb_len : pb.length = 18 := by simp [pb, colsB]
    have hpc_in_len : pc_in.length = 18 := by simp [pc_in, colsC]
    have hpd_in_len : pd_in.length = 18 := by simp [pd_in, colsD]
    have hca1 : contractOk18Aux (outerInt pa pb) mtOk18 = contractOk18 (outerInt pa pb) := rfl
    have hca2 : contractOk18Aux (outerInt pc_in pd_in) mtOk18 = contractOk18 (outerInt pc_in pd_in) := rfl
    rw [hca1, hca2]
    generalize hpc1_def : contractOk18 (outerInt pa pb) = pc1
    generalize hpc2_def : contractOk18 (outerInt pc_in pd_in) = pc2
    have hpc1_len : pc1.length = 18 := hpc1_def ▸ contractOk18_nonempty_length pa pb hpa_len hpb_len
    have hpc2_len : pc2.length = 18 := hpc2_def ▸ contractOk18_nonempty_length pc_in pd_in hpc_in_len hpd_in_len
    set pcPair := if isSub then intVecSub pc1 pc2 else intVecAdd pc1 pc2
    have hfused : ∀ (k : List ℤ → List (List ℤ)),
        (if isSub then vecSubFusedGo pc1 pc2 [] else vecAddFusedGo pc1 pc2 []) k = k pcPair := by
      intro k
      dsimp only [pcPair]
      cases isSub
      · simp [vecAddFusedGo_eq]
      · simp [vecSubFusedGo_eq]
    rw [hfused]
    have hpcPair_len : pcPair.length = 18 := by
      dsimp only [pcPair]
      cases isSub
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [intVecAdd_length, hpc1_len, hpc2_len, max_self]
      · simp only [↓reduceIte]
        have hneg_len : ∀ u : List ℤ, (intVecNeg u).length = u.length := by
          intro u; induction u <;> simp [intVecNeg, *]
        rw [intVecSub, intVecAdd_length, hneg_len, hpc1_len, hpc2_len, max_self]
    have hrepM : List.replicate L (Int.ofNat M) = List.replicate L (M : ℤ) := rfl
    rw [hrepM]
    generalize hbias_def : packTreeAux treeDepth (X : ℤ) (List.replicate L (M : ℤ)) = bias
    set pows := (makePowsDesc X treeDepth).1
    have hpows_valid : ValidPows X pows (2 ^ treeDepth) := by
      obtain ⟨hv, h2⟩ := makePowsDesc_valid X treeDepth
      exact h2 ▸ hv
    have hunp : (fun z : ℤ => unpackShiftAcc (.ofNat M) b treeDepth L (Int.add z bias).toNat []) =
        (fun z : ℤ => unpackSubAcc (M : ℤ) pows L (z + bias).toNat []) := by
      funext z
      exact unpackShiftAcc_eq (M : ℤ) b treeDepth L (z + bias).toNat []
    rw [hunp]
    set colsOut := pcPair.map (fun z => unpackSubAcc (M : ℤ) pows L (z + bias).toNat [])
    have htoZ_mOut : ∀ k,
        toZPoly (coord1D mOut k) =
          if isSub then toZPoly (coord1D m1 k) - toZPoly (coord1D m2 k)
          else toZPoly (coord1D m1 k) + toZPoly (coord1D m2 k) := by
      intro k
      dsimp only [mOut]
      cases isSub
      · simp [toZPoly_coord1D_intMatAdd]
      · simp [poly2DSub, poly2DAdd, toZPoly_coord1D_intMatAdd, toZPoly_coord1D_poly2DNeg,
          sub_eq_add_neg]
    have hcolOut : ∀ k < 18,
        colsOut.getD k [] = padZ L (coord1D mOut k) := by
      intro k hk
      have hk_p : k < pcPair.length := hpcPair_len ▸ hk
      have hgetC : colsOut.getD k [] = unpackSubAcc (M : ℤ) pows L (pcPair[k] + bias).toNat [] := by
        simp only [colsOut, List.getD, List.getElem?_map, List.getElem?_eq_getElem hk_p,
          Option.map_some, Option.getD_some]
      rw [hgetC, unpackSubAcc_eq, List.append_nil]
      generalize hck_def : padZ L (coord1D mOut k) = ck
      have hck_len : ck.length = L := hck_def ▸ padZ_length L _
      have hraw_len : (coord1D mOut k).length ≤ L := by
        rw [coord1D, List.length_map]; exact hmOut_len
      have hpc1_k : pc1.getD k 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D m1 k) (X : ℤ) := by
        have hg : pc1.getD k 0 = (ok18Mul pa pb).getD k 0 := by
          unfold ok18Mul; rw [hpc1_def]
        rw [hg, getD_ok18Mul, evalIntPoly_eq_eval₂_toZPoly (X : ℤ) (coord1D m1 k)]
        dsimp only [m1]
        rw [toZPoly_coord1D_polyMulOk1D]
        simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Int.coe_castRingHom]
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        have hi18 : i < 18 := Finset.mem_range.mp hi
        have hj18 : j < 18 := Finset.mem_range.mp hj
        have hpai : pa.getD i 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D p1 i) (X : ℤ) := by
          simp [pa, colsA, List.getD, hi18, evalIntPoly_id_packTreeAux]
        have hpbj : pb.getD j 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D q1 j) (X : ℤ) := by
          simp [pb, colsB, List.getD, hj18, evalIntPoly_id_packTreeAux]
        rw [hpai, hpbj, evalIntPoly_eq_eval₂_toZPoly, evalIntPoly_eq_eval₂_toZPoly]
        rfl
      have hpc2_k : pc2.getD k 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D m2 k) (X : ℤ) := by
        have hg : pc2.getD k 0 = (ok18Mul pc_in pd_in).getD k 0 := by
          unfold ok18Mul; rw [hpc2_def]
        rw [hg, getD_ok18Mul, evalIntPoly_eq_eval₂_toZPoly (X : ℤ) (coord1D m2 k)]
        dsimp only [m2]
        rw [toZPoly_coord1D_polyMulOk1D]
        simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Int.coe_castRingHom]
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        have hi18 : i < 18 := Finset.mem_range.mp hi
        have hj18 : j < 18 := Finset.mem_range.mp hj
        have hpci : pc_in.getD i 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D p2 i) (X : ℤ) := by
          simp [pc_in, colsC, List.getD, hi18, evalIntPoly_id_packTreeAux]
        have hpdj : pd_in.getD j 0 = evalIntPoly (Int.cast : ℤ → ℤ) (coord1D q2 j) (X : ℤ) := by
          simp [pd_in, colsD, List.getD, hj18, evalIntPoly_id_packTreeAux]
        rw [hpci, hpdj, evalIntPoly_eq_eval₂_toZPoly, evalIntPoly_eq_eval₂_toZPoly]
        rfl
      have hpck : pcPair[k] = evalIntPoly (Int.cast : ℤ → ℤ) ck (X : ℤ) := by
        have hgk : pcPair[k] = pcPair.getD k 0 := by
          simp [List.getD, List.getElem?_eq_getElem hk_p]
        rw [hgk, evalIntPoly_eq_eval₂_toZPoly (X : ℤ) ck, ← hck_def,
          toZPoly_padZ L _ hraw_len, htoZ_mOut k]
        dsimp only [pcPair]
        cases isSub
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [getD_intVecAdd, hpc1_k, hpc2_k, evalIntPoly_eq_eval₂_toZPoly,
            evalIntPoly_eq_eval₂_toZPoly, Polynomial.eval₂_add]
        · simp only [↓reduceIte]
          rw [intVecSub, getD_intVecAdd, getD_intVecNeg, ← sub_eq_add_neg,
            hpc1_k, hpc2_k, evalIntPoly_eq_eval₂_toZPoly, evalIntPoly_eq_eval₂_toZPoly,
            Polynomial.eval₂_sub]
      have hbias_eq : bias = evalIntPoly (Int.cast : ℤ → ℤ) (List.replicate L (M : ℤ)) (X : ℤ) := by
        rw [← hbias_def]
        exact evalIntPoly_id_packTreeAux treeDepth (X : ℤ) _
      have hck_bnd : ∀ c ∈ ck, c.natAbs < M := by
        intro c hc
        rcases List.mem_iff_getElem.mp hc with ⟨m, hm, rfl⟩
        have hcoeff : ck[m] = (toZPoly (coord1D mOut k)).coeff m := by
          rw [← toZPoly_padZ L _ hraw_len, hck_def, coeff_toZPoly]
          change ck[m] = ck[m]?.getD 0
          rw [List.getElem?_eq_getElem hm]; rfl
        rw [hcoeff, htoZ_mOut k]
        have hle1 := coeff_coord1D_polyMulOk1D_natAbs_le p1 q1 k m
        have hle2 := coeff_coord1D_polyMulOk1D_natAbs_le p2 q2 k m
        have hsp1 : ((List.range 18).map (fun i => sumNatAbs (coord1D p1 i))) = colsA.map sumNatAbs := by
          simp [colsA, List.map_map]
        have hsq1 : ((List.range 18).map (fun j => sumNatAbs (coord1D q1 j))) = colsB.map sumNatAbs := by
          simp [colsB, List.map_map]
        have hsp2 : ((List.range 18).map (fun i => sumNatAbs (coord1D p2 i))) = colsC.map sumNatAbs := by
          simp [colsC, List.map_map]
        have hsq2 : ((List.range 18).map (fun j => sumNatAbs (coord1D q2 j))) = colsD.map sumNatAbs := by
          simp [colsD, List.map_map]
        rw [hsp1, hsq1, hsumA_def, hsumB_def] at hle1
        rw [hsp2, hsq2, hsumC_def, hsumD_def] at hle2
        have htri :
            ((if isSub then toZPoly (coord1D m1 k) - toZPoly (coord1D m2 k)
              else toZPoly (coord1D m1 k) + toZPoly (coord1D m2 k)).coeff m).natAbs ≤
            ((toZPoly (coord1D m1 k)).coeff m).natAbs +
              ((toZPoly (coord1D m2 k)).coeff m).natAbs := by
          cases isSub
          · simpa using Int.natAbs_add_le ((toZPoly (coord1D m1 k)).coeff m)
              ((toZPoly (coord1D m2 k)).coeff m)
          · simpa [sub_eq_add_neg] using Int.natAbs_add_le ((toZPoly (coord1D m1 k)).coeff m)
              (-((toZPoly (coord1D m2 k)).coeff m))
        have htot :
            ((if isSub then toZPoly (coord1D m1 k) - toZPoly (coord1D m2 k)
              else toZPoly (coord1D m1 k) + toZPoly (coord1D m2 k)).coeff m).natAbs ≤
            (sumA * sumB + sumC * sumD) * 2 ^ 64 := by
          calc _ ≤ (sumA * sumB) * 2 ^ 64 + (sumC * sumD) * 2 ^ 64 :=
                  le_trans htri (Nat.add_le_add hle1 hle2)
            _ = (sumA * sumB + sumC * sumD) * 2 ^ 64 := by ring
        exact lt_of_le_of_lt htot hbnd_lt_M
      set us : List ℕ := ck.map (fun c => (c + (M : ℤ)).toNat)
      have hus_len : us.length = L := by simp [us, hck_len]
      have hus_lt : ∀ u ∈ us, u < X := by
        intro u hu
        rw [List.mem_map] at hu
        rcases hu with ⟨c, hc, rfl⟩
        have hlt : (c.natAbs : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr (hck_bnd c hc)
        have h1 : -(c.natAbs : ℤ) ≤ c := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
        have h2 : c ≤ (c.natAbs : ℤ) := le_of_abs_le (by rw [← Int.natCast_natAbs])
        have hltZ : c + (M : ℤ) < (X : ℤ) := by rw [hX_eq]; push_cast; omega
        exact (Int.toNat_lt (by omega)).mpr hltZ
      have heval_sum : pcPair[k] + bias = (evalBaseNat X us : ℤ) := by
        rw [hpck, hbias_eq, ← evalIntPoly_intVecAdd]
        have hzip : intVecAdd ck (List.replicate L (M : ℤ)) = us.map (Nat.cast : ℕ → ℤ) := by
          have hgen : ∀ (xs : List ℤ), (∀ c ∈ xs, c.natAbs < M) →
              intVecAdd xs (List.replicate xs.length (M : ℤ)) =
                (xs.map (fun c => (c + (M : ℤ)).toNat)).map (Nat.cast : ℕ → ℤ) := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons c xs' ih =>
              intro hb
              have hcM : 0 ≤ c + (M : ℤ) := by
                have hlt : (c.natAbs : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr (hb c List.mem_cons_self)
                have h1 : -(c.natAbs : ℤ) ≤ c := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
                omega
              simp only [List.length_cons, List.replicate_succ, intVecAdd, List.map_cons]
              congr 1
              · change c + (M : ℤ) = ((c + (M : ℤ)).toNat : ℤ)
                exact (Int.toNat_of_nonneg hcM).symm
              · exact ih (fun y hy => hb y (List.mem_cons_of_mem c hy))
          rw [← hck_len]
          exact hgen ck hck_bnd
        rw [hzip]
        have hbase : ∀ (ns : List ℕ),
            evalIntPoly (Int.cast : ℤ → ℤ) (ns.map (Nat.cast : ℕ → ℤ)) (X : ℤ) =
              (evalBaseNat X ns : ℤ) := by
          intro ns
          induction ns with
          | nil => rfl
          | cons n ns' ih =>
            simp only [List.map_cons, evalIntPoly, evalBaseNat, ih]
            push_cast
            rfl
        exact hbase us
      have htoNat : (pcPair[k] + bias).toNat = evalBaseNat X us := by
        rw [heval_sum]; exact Int.toNat_natCast _
      rw [htoNat, ← hus_len,
        unpackPrunedNat_evalBaseNat hX_pos hpows_valid us (hus_len ▸ hcap) hus_lt]
      dsimp only [us]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ck]
      apply List.map_congr_left
      intro c hc
      have hlt : (c.natAbs : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr (hck_bnd c hc)
      have h1 : -(c.natAbs : ℤ) ≤ c := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
      change (((c + (M : ℤ)).toNat : ℤ) - (M : ℤ)) = c
      have hnn : 0 ≤ c + (M : ℤ) := by omega
      rw [Int.toNat_of_nonneg hnn]
      omega
    rw [transposeMat_eq_range]
    apply evalOk18Poly_eq_of_getD_eq x L _ mOut (by simp) hmOut_len
    intro m hm
    have hget_lhs : ((List.range L).map (fun m => colsOut.map (fun col => col.getD m 0))).getD m [] =
        colsOut.map (fun col => col.getD m 0) := by
      simp [List.getD, hm]
    rw [hget_lhs, evalOk18_eq_range18 (mOut.getD m [])]
    congr 1
    have hcolsOut_len : colsOut.length = 18 := by simp [colsOut, hpcPair_len]
    apply List.ext_getElem (by simp [hcolsOut_len])
    intro k hk1 _
    simp only [List.getElem_map, List.getElem_range]
    have hk18 : k < 18 := by simpa [hcolsOut_len] using hk1
    have hk_c : k < colsOut.length := hcolsOut_len ▸ hk18
    have hcol_k : colsOut[k] = padZ L (coord1D mOut k) := by
      have hg := hcolOut k hk18
      change colsOut[k]?.getD [] = _ at hg
      rw [List.getElem?_eq_getElem hk_c] at hg
      exact hg
    rw [hcol_k]
    have hpad_get : (padZ L (coord1D mOut k)).getD m 0 =
        (coord1D mOut k).getD m 0 := by
      have hraw_len : (coord1D mOut k).length ≤ L := by
        rw [coord1D, List.length_map]; exact hmOut_len
      have hcoeff := congrArg (fun P => P.coeff m) (toZPoly_padZ L (coord1D mOut k) hraw_len)
      simpa [coeff_toZPoly] using hcoeff
    rw [hpad_get]
    unfold coord1D
    by_cases hm_pq : m < mOut.length
    · simp [List.getD, List.getElem?_eq_getElem hm_pq]
    · simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hm_pq)]

def ok18Kron2DPairShiftCps {α : Type*} (isSub : Bool) (mt : List (List (List ℤ))) (K : ℕ)
    (A B C D : List (List (List ℤ))) (k : List (List (List ℤ)) → α) : α :=
  forceNat (max (A.length + B.length) (C.length + D.length)) fun N =>
  if N = 0 then k [] else
  forceNat (K * N) fun L =>
  forcePoly1DS (flatPoly2D K A) fun fA =>
  forcePoly1DS (flatPoly2D K B) fun fB =>
  forcePoly1DS (flatPoly2D K C) fun fC =>
  forcePoly1DS (flatPoly2D K D) fun fD =>
  let rows := ok18Kron1DPairShiftMt isSub mt 9 L fA fB fC fD
  forcePoly2DS (unflatSlicesS K N rows) k

lemma coeff_mul_toK18Poly2D_eq_zero_of_length {A B : List (List (List ℤ))} {m : ℕ}
    (hm : A.length + B.length ≤ m) :
    (toK18Poly2D A * toK18Poly2D B).coeff m = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : A.length ≤ u
  · have hnil : A.getD u [] = [] := by simp [List.getD, List.getElem?_eq_none hu]
    rw [coeff_toK18Poly2D A, hnil, toK18Poly, zero_mul]
  · have hv : B.length ≤ v := by omega
    have hnil : B.getD v [] = [] := by simp [List.getD, List.getElem?_eq_none hv]
    rw [coeff_toK18Poly2D B, hnil, toK18Poly, mul_zero]

lemma coeff_coeff_mul_toK18Poly2D_eq_zero {sA sB K : ℕ} {A B : List (List (List ℤ))}
    (hsA : ∀ p ∈ A, p.length ≤ sA) (hsB : ∀ q ∈ B, q.length ≤ sB)
    (hsAB : sA + sB ≤ K + 1) (m j : ℕ) (hj : K ≤ j) :
    (((toK18Poly2D A * toK18Poly2D B).coeff m).coeff j) = 0 := by
  have hAm : ∀ u r, sA ≤ r → ((toK18Poly2D A).coeff u).coeff r = 0 := by
    intro u r hr
    rw [coeff_toK18Poly2D, coeff_toK18Poly]
    by_cases hu : u < A.length
    · have hp_mem : A.getD u [] ∈ A := by
        simp only [List.getD, List.getElem?_eq_getElem hu, Option.getD_some]
        exact List.getElem_mem hu
      have hlen : (A.getD u []).length ≤ r := le_trans (hsA _ hp_mem) hr
      have hnil : (A.getD u []).getD r [] = [] := by
        change (A.getD u [])[r]?.getD [] = []
        rw [List.getElem?_eq_none hlen]; rfl
      rw [hnil, evalOk18_nil]
    · have hnil : A.getD u [] = [] := by simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hu)]
      rw [hnil]; simp [evalOk18_nil]
  have hBm : ∀ v s, sB ≤ s → ((toK18Poly2D B).coeff v).coeff s = 0 := by
    intro v s hs
    rw [coeff_toK18Poly2D, coeff_toK18Poly]
    by_cases hv : v < B.length
    · have hq_mem : B.getD v [] ∈ B := by
        simp only [List.getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact List.getElem_mem hv
      have hlen : (B.getD v []).length ≤ s := le_trans (hsB _ hq_mem) hs
      have hnil : (B.getD v []).getD s [] = [] := by
        change (B.getD v [])[s]?.getD [] = []
        rw [List.getElem?_eq_none hlen]; rfl
      rw [hnil, evalOk18_nil]
    · have hnil : B.getD v [] = [] := by simp [List.getD, List.getElem?_eq_none (Nat.not_lt.mp hv)]
      rw [hnil]; simp [evalOk18_nil]
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨u, v⟩ _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ hrs
  rw [Finset.mem_antidiagonal] at hrs
  by_cases hr : sA ≤ r
  · rw [hAm u r hr, zero_mul]
  · rw [hBm v s (by omega), mul_zero]

theorem evalL2448_ok18Kron2DPairShiftCps
    {K nA sA nB sB nC sC nD sD : ℕ} (isSub : Bool)
    (A B C D : List (List (List ℤ)))
    (hvA : valid2D nA sA A = true) (hvB : valid2D nB sB B = true)
    (hvC : valid2D nC sC C = true) (hvD : valid2D nD sD D = true)
    (hK : 0 < K)
    (hsAK : sA ≤ K) (hsBK : sB ≤ K) (hsCK : sC ≤ K) (hsDK : sD ≤ K)
    (hsAB : sA + sB ≤ K + 1) (hsCD : sC + sD ≤ K + 1)
    (hcapAB : K * (nA + nB) ≤ 512) (hcapCD : K * (nC + nD) ≤ 512) :
    evalL2448 (ok18Kron2DPairShiftCps isSub mtOk18 K A B C D id) =
      if isSub then evalL2448 A * evalL2448 B - evalL2448 C * evalL2448 D
      else evalL2448 A * evalL2448 B + evalL2448 C * evalL2448 D := by
  obtain ⟨hnA, hsA⟩ := (valid2D_iff nA sA A).mp hvA
  obtain ⟨hnB, hsB⟩ := (valid2D_iff nB sB B).mp hvB
  obtain ⟨hnC, hsC⟩ := (valid2D_iff nC sC C).mp hvC
  obtain ⟨hnD, hsD⟩ := (valid2D_iff nD sD D).mp hvD
  unfold ok18Kron2DPairShiftCps
  simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq, id_eq, unflatSlicesS_eq]
  set N := max (A.length + B.length) (C.length + D.length)
  by_cases hN0 : N = 0
  · simp only [hN0, ↓reduceIte]
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hC0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hA0, hC0]
    cases isSub <;> simp [evalL2448]
  · simp only [hN0, ↓reduceIte]
    set L := K * N
    have hL1 : (flatPoly2D K A).length + (flatPoly2D K B).length ≤ L := by
      rw [flatPoly2D_length, flatPoly2D_length, ← Nat.mul_add]
      exact Nat.mul_le_mul_left K (le_max_left _ _)
    have hL2 : (flatPoly2D K C).length + (flatPoly2D K D).length ≤ L := by
      rw [flatPoly2D_length, flatPoly2D_length, ← Nat.mul_add]
      exact Nat.mul_le_mul_left K (le_max_right _ _)
    have hL_cap : L ≤ 2 ^ 9 := by
      have h1 : K * (A.length + B.length) ≤ 512 :=
        le_trans (Nat.mul_le_mul_left K (Nat.add_le_add hnA hnB)) hcapAB
      have h2 : K * (C.length + D.length) ≤ 512 :=
        le_trans (Nat.mul_le_mul_left K (Nat.add_le_add hnC hnD)) hcapCD
      have hN_le : N ≤ nA + nB ∨ N ≤ nC + nD := by
        dsimp only [N]; omega
      rcases hN_le with hN1 | hN2
      · exact le_trans (Nat.mul_le_mul_left K hN1) (by simpa using hcapAB)
      · exact le_trans (Nat.mul_le_mul_left K hN2) (by simpa using hcapCD)
    set rows := ok18Kron1DPairShiftMt isSub mtOk18 9 L
      (flatPoly2D K A) (flatPoly2D K B) (flatPoly2D K C) (flatPoly2D K D)
    set H := if isSub then toK18Poly2D A * toK18Poly2D B - toK18Poly2D C * toK18Poly2D D
             else toK18Poly2D A * toK18Poly2D B + toK18Poly2D C * toK18Poly2D D
    have hrows : toK18Poly rows = strideHomK18 K H := by
      dsimp only [rows, H]
      rw [toK18Poly_eq_evalOk18Poly,
        evalOk18Poly_ok18Kron1DPairShiftMt isSub 9 L _ _ _ _ hL1 hL2 hL_cap (Polynomial.X : K18[X])]
      cases isSub <;>
        simp [← toK18Poly_eq_evalOk18Poly,
          toK18Poly_flatPoly2D K A (fun p hp => le_trans (hsA p hp) hsAK),
          toK18Poly_flatPoly2D K B (fun q hq => le_trans (hsB q hq) hsBK),
          toK18Poly_flatPoly2D K C (fun p hp => le_trans (hsC p hp) hsCK),
          toK18Poly_flatPoly2D K D (fun q hq => le_trans (hsD q hq) hsDK),
          map_add, map_sub, map_mul]
    have hN_deg : ∀ m, N ≤ m → H.coeff m = 0 := by
      intro m hm
      have hm1 : A.length + B.length ≤ m := le_trans (le_max_left _ _) hm
      have hm2 : C.length + D.length ≤ m := le_trans (le_max_right _ _) hm
      dsimp only [H]
      cases isSub <;>
        simp [coeff_mul_toK18Poly2D_eq_zero_of_length hm1,
          coeff_mul_toK18Poly2D_eq_zero_of_length hm2]
    have hK_deg : ∀ m j, K ≤ j → (H.coeff m).coeff j = 0 := by
      intro m j hj
      dsimp only [H]
      cases isSub <;>
        simp [coeff_coeff_mul_toK18Poly2D_eq_zero hsA hsB hsAB m j hj,
          coeff_coeff_mul_toK18Poly2D_eq_zero hsC hsD hsCD m j hj]
    have hunf : toK18Poly2D (unflatSlices K N rows) = H :=
      toK18Poly2D_unflatSlices_eq hK H rows hrows hN_deg hK_deg
    rw [evalL2448_eq_evL2448Hom, hunf]
    dsimp only [H]
    cases isSub <;>
      simp [map_add, map_sub, map_mul, ← evalL2448_eq_evL2448Hom]

def cert2DSubCheckV8 (K : ℕ) (A B C D : List (List (List ℤ))) : Bool :=
  forcePoly2DS mtOk18 fun mt =>
  forcePoly2DS A fun A' =>
  forcePoly2DS B fun B' =>
  forcePoly2DS C fun C' =>
  forcePoly2DS D fun D' =>
  ok18Kron2DPairShiftCps true mt K A' B' C' D' fun diff =>
  poly3DAllZeroFast (l2448RedFused diff)

def cert2DAddCheckV8 (K : ℕ) (A B C D : List (List (List ℤ))) : Bool :=
  forcePoly2DS mtOk18 fun mt =>
  forcePoly2DS A fun A' =>
  forcePoly2DS B fun B' =>
  forcePoly2DS C fun C' =>
  forcePoly2DS D fun D' =>
  ok18Kron2DPairShiftCps false mt K A' B' C' D' fun sum =>
  poly3DAllZeroFast (l2448RedFused sum)

theorem cert2D_mul_eq_of_subCheckV8 {A B C D : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true) (hD : valid2D 17 8 D = true)
    (hz : cert2DSubCheckV8 15 A B C D = true) :
    evalL2448 A * evalL2448 B = evalL2448 C * evalL2448 D := by
  unfold cert2DSubCheckV8 at hz
  simp only [forcePoly2DS_eq] at hz
  have hcont :
      ok18Kron2DPairShiftCps true mtOk18 15 A B C D
        (fun diff => poly3DAllZeroFast (l2448RedFused diff)) =
      poly3DAllZeroFast (l2448RedFused (ok18Kron2DPairShiftCps true mtOk18 15 A B C D id)) := by
    unfold ok18Kron2DPairShiftCps
    simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq]
    split_ifs <;> rfl
  rw [hcont] at hz
  have h0 := evalL2448_zero_of_l2448RedFused hz
  rw [evalL2448_ok18Kron2DPairShiftCps true A B C D hA hB hC hD
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)] at h0
  simpa [sub_eq_zero] using h0

theorem cert2D_mul_dl_of_subCheckV8 {A B C : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true)
    (hz : cert2DSubCheckV8 15 A B C dlOk18 = true) :
    evalL2448 A * evalL2448 B = evalL2448 C * evalL2448 dlOk18 :=
  cert2D_mul_eq_of_subCheckV8 hA hB hC (by decide) hz

theorem cert2D_add_zero_of_addCheckV8 {A B C D : List (List (List ℤ))}
    (hA : valid2D 17 8 A = true) (hB : valid2D 17 8 B = true)
    (hC : valid2D 17 8 C = true) (hD : valid2D 17 8 D = true)
    (hz : cert2DAddCheckV8 15 A B C D = true) :
    evalL2448 A * evalL2448 B + evalL2448 C * evalL2448 D = 0 := by
  unfold cert2DAddCheckV8 at hz
  simp only [forcePoly2DS_eq] at hz
  have hcont :
      ok18Kron2DPairShiftCps false mtOk18 15 A B C D
        (fun sum => poly3DAllZeroFast (l2448RedFused sum)) =
      poly3DAllZeroFast (l2448RedFused (ok18Kron2DPairShiftCps false mtOk18 15 A B C D id)) := by
    unfold ok18Kron2DPairShiftCps
    simp only [forceNat_eq, forcePoly1DS_eq, forcePoly2DS_eq]
    split_ifs <;> rfl
  rw [hcont] at hz
  have h0 := evalL2448_zero_of_l2448RedFused hz
  rw [evalL2448_ok18Kron2DPairShiftCps false A B C D hA hB hC hD
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)] at h0
  simpa using h0

end TruthMines.Results.InverseGaloisOverQ
