module

public import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Results.RectilinearCrossingNumber.PlanarCrossingFoundations

/-!
# Certified Pure-Kernel Angular-Sweep Verifier for Rectilinear Crossing Bounds

This module implements an `O(n^2 log n)` pure-kernel certificate checker `verifyNatSweepCert`
using `Nat`-shifted integer coordinates and the shared binary lookup/coverage trees (`PTree` from
`TruthMines.Core.Verification.PureKernelStreamEngine`), and proves that `verifyNatSweepCert t pts ords c = true`
implies `RectilinearCrossingUpperBound pts.length c` directly from
`eight_mul_cr_eq_sum_imbalance_sq`.
-/

@[expose] public section

namespace TruthMines.Results.RectilinearCrossingNumber

open scoped BigOperators

export TruthMines.Core.Verification.PureKernelStream (
  PTree natLt natLt_eq_true natLt_eq_false lookup_mapFalse lookup_markTrue
)

namespace PTree
export TruthMines.Core.Verification.PureKernelStream.PTree (empty leaf node lookup mapFalse markTrue ofList)
end PTree

abbrev NatPt := ℕ × ℕ

def natToIntPt (p : NatPt) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

def natToRealPt (p : NatPt) : Point := intPoint (natToIntPt p)

lemma natToIntPt_injective : Function.Injective natToIntPt := by
  intro a b h
  simp only [natToIntPt, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma natToRealPt_injective : Function.Injective natToRealPt :=
  intPoint_injective.comp natToIntPt_injective

/-- Upper-half-plane signed ray representation in pure `Nat` arithmetic. -/
structure NatRay where
  negX : Bool
  adx  : ℕ
  dy   : ℕ
  pos  : Bool

def rayLt (u w : NatRay) : Bool :=
  match u.negX, w.negX with
  | false, false => natLt (w.adx * u.dy) (u.adx * w.dy)
  | false, true  => natLt 0 (u.adx * w.dy + u.dy * w.adx)
  | true,  false => false
  | true,  true  => natLt (u.adx * w.dy) (w.adx * u.dy)

def inUHPNat (u : NatRay) : Bool :=
  if natLt 0 u.dy then
    if u.negX then natLt 0 u.adx else true
  else
    (!u.negX) && natLt 0 u.adx

def mkNatRay (p q : NatPt) : NatRay :=
  if natLt p.2 q.2 then
    let dy := q.2 - p.2
    if Nat.ble p.1 q.1 then ⟨false, q.1 - p.1, dy, true⟩
    else ⟨true, p.1 - q.1, dy, true⟩
  else if Nat.beq p.2 q.2 then
    if Nat.ble p.1 q.1 then ⟨false, q.1 - p.1, 0, true⟩
    else ⟨false, p.1 - q.1, 0, false⟩
  else
    let dy := p.2 - q.2
    if Nat.ble q.1 p.1 then ⟨false, p.1 - q.1, dy, false⟩
    else ⟨true, q.1 - p.1, dy, false⟩

def natAbsDiffSq (a b : ℕ) : ℕ :=
  let d := if Nat.ble a b then b - a else a - b
  d * d

def verifyTreeLookup (t : PTree NatPt) : List NatPt → ℕ → Bool
  | [], _ => true
  | p :: ps, i =>
    match t.lookup i with
    | some q => Nat.beq p.1 q.1 && Nat.beq p.2 q.2 && verifyTreeLookup t ps (i + 1)
    | none => false

def isStrictlySortedLexNat : List NatPt → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    (if natLt a.1 b.1 then true else if Nat.beq a.1 b.1 then natLt a.2 b.2 else false) &&
    isStrictlySortedLexNat (b :: rest)

def sweepVertexForward (t : PTree NatPt) (n : ℕ) (p : NatPt) :
    List ℕ → PTree Bool → Option NatRay → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | [], _, _, _, _, pRem, nRem =>
    if Nat.beq pRem 0 && Nat.beq nRem 0 then some 0 else none
  | j :: js, seen, prevOpt, pBef, nBef, pRem, nRem =>
    if natLt j n then
      match seen.markTrue j, t.lookup j with
      | some seen', some q =>
        let r := mkNatRay p q
        let ok :=
          match prevOpt with
          | none => inUHPNat r
          | some prev => rayLt prev r && inUHPNat r
        if ok then
          if r.pos then
            if natLt 0 pRem then
              let pAft := pRem - 1
              let d2 := natAbsDiffSq (pAft + nBef) (nRem + pBef)
              match sweepVertexForward t n p js seen' (some r) (pBef + 1) nBef pAft nRem with
              | some rest => some (d2 + rest)
              | none => none
            else none
          else
            if natLt 0 nRem then
              let nAft := nRem - 1
              let d2 := natAbsDiffSq (pRem + nBef) (nAft + pBef)
              match sweepVertexForward t n p js seen' (some r) pBef (nBef + 1) pRem nAft with
              | some rest => some (d2 + rest)
              | none => none
            else none
        else none
      | _, _ => none
    else none

def checkAllVerticesForward (t : PTree NatPt) (initSeen : PTree Bool) (n m : ℕ) :
    List NatPt → List (ℕ × List ℕ) → ℕ → Option ℕ
  | [], [], _ => some 0
  | p :: ps, (posCnt, ord) :: ords, i =>
    if Nat.ble posCnt m then
      match initSeen.markTrue i with
      | none => none
      | some seen0 =>
        match sweepVertexForward t n p ord seen0 none 0 0 posCnt (m - posCnt) with
        | none => none
        | some v =>
          match checkAllVerticesForward t initSeen n m ps ords (i + 1) with
          | some rest => some (v + rest)
          | none => none
    else none
  | _, _, _ => none

def verifyNatSweepCert (t : PTree NatPt) (pts : List NatPt) (ords : List (ℕ × List ℕ)) (c : ℕ) : Bool :=
  let n := pts.length
  Nat.ble 3 n &&
  isStrictlySortedLexNat pts &&
  verifyTreeLookup t pts 0 &&
  match checkAllVerticesForward t t.mapFalse n (n - 1) pts ords 0 with
  | none => false
  | some sqSum => Nat.ble sqSum (8 * c + n * (n - 1) * (n - 2))

/-! ### Soundness of Binary Lookup/Coverage Trees and Lexicographic Distinctness -/

lemma verifyTreeLookup_spec {t : PTree NatPt} :
    ∀ (ps : List NatPt) (start : ℕ),
      verifyTreeLookup t ps start = true →
      ∀ k, k < ps.length → t.lookup (start + k) = some (ps.getD k (0, 0)) := by
  intro ps
  induction ps with
  | nil =>
    intro start _ k hk
    simp at hk
  | cons p ps ih =>
    intro start h k hk
    simp only [verifyTreeLookup] at h
    cases hlk : t.lookup start with
    | none => rw [hlk] at h; simp at h
    | some q =>
      rw [hlk] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨⟨hq1, hq2⟩, hrest⟩
      have hpq : q = p := Prod.ext hq1.symm hq2.symm
      subst hpq
      cases k with
      | zero =>
        simp [List.getD, hlk]
      | succ k' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
        have hstep := ih (start + 1) hrest k' hk
        have hidx : start + (k' + 1) = (start + 1) + k' := by omega
        rw [hidx, hstep]
        simp [List.getD]

def lexLtNat (a b : NatPt) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

lemma lexLtNat_trans {a b c : NatPt} (hab : lexLtNat a b) (hbc : lexLtNat b c) :
    lexLtNat a c := by
  dsimp [lexLtNat] at *
  omega

lemma lexLtNat_irrefl (a : NatPt) : ¬ lexLtNat a a := by
  dsimp [lexLtNat]
  omega

lemma isStrictlySortedLexNat_pairwise :
    ∀ (pts : List NatPt), isStrictlySortedLexNat pts = true → List.Pairwise lexLtNat pts
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySortedLexNat, Bool.and_eq_true] at h
    rcases h with ⟨hab_b, hrest⟩
    have hab : lexLtNat a b := by
      by_cases h1 : natLt a.1 b.1 = true
      · exact Or.inl (natLt_eq_true.mp h1)
      · have h1f : natLt a.1 b.1 = false := Bool.eq_false_iff.mpr h1
        rw [h1f] at hab_b
        simp only [Bool.false_eq_true, ↓reduceIte] at hab_b
        by_cases h2 : Nat.beq a.1 b.1 = true
        · simp only [h2, ↓reduceIte] at hab_b
          exact Or.inr ⟨Nat.beq_eq.mp h2, natLt_eq_true.mp hab_b⟩
        · simp [h2] at hab_b
    have hpw := isStrictlySortedLexNat_pairwise (b :: rest) hrest
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun c hc => ?_, List.pairwise_cons.mpr hpw⟩
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hab
    · exact lexLtNat_trans hab (hpw.1 c hc)

lemma nodup_of_isStrictlySortedLexNat {pts : List NatPt}
    (h : isStrictlySortedLexNat pts = true) : pts.Nodup := by
  refine (isStrictlySortedLexNat_pairwise pts h).imp ?_
  intro a b hlt heq
  subst heq
  exact lexLtNat_irrefl a hlt

/-! ### Upper-Half-Plane Signed Ray Semantics -/

def NatRay.vec (r : NatRay) : ℤ × ℤ :=
  (if r.negX then -(r.adx : ℤ) else (r.adx : ℤ), (r.dy : ℤ))

def NatRay.eps (r : NatRay) : ℤ :=
  if r.pos then 1 else -1

lemma NatRay.eps_sq (r : NatRay) : r.eps * r.eps = 1 := by
  dsimp [NatRay.eps]; cases r.pos <;> rfl

lemma NatRay.eps_ne_zero (r : NatRay) : r.eps ≠ 0 := by
  dsimp [NatRay.eps]; cases r.pos <;> decide

def uhpVec (v : ℤ × ℤ) : Prop :=
  0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)

def uhpCross (u w : ℤ × ℤ) : ℤ :=
  u.1 * w.2 - u.2 * w.1

lemma mkNatRay_vec (p q : NatPt) :
    ((q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ)) =
      ((mkNatRay p q).eps * (mkNatRay p q).vec.1,
       (mkNatRay p q).eps * (mkNatRay p q).vec.2) := by
  dsimp [mkNatRay]
  by_cases h1 : natLt p.2 q.2 = true
  · simp only [h1, ↓reduceIte]
    have hpq2 : p.2 < q.2 := natLt_eq_true.mp h1
    by_cases h2 : Nat.ble p.1 q.1 = true
    · simp only [h2, ↓reduceIte]
      have hpq1 : p.1 ≤ q.1 := Nat.ble_eq.mp h2
      simp only [NatRay.eps, NatRay.vec, ↓reduceIte, Bool.false_eq_true, one_mul, Prod.mk.injEq]
      omega
    · have h2f : Nat.ble p.1 q.1 = false := Bool.eq_false_iff.mpr h2
      rw [h2f]
      have hpq1 : q.1 < p.1 := by
        have : ¬ (p.1 ≤ q.1) := by rw [← Nat.ble_eq, h2f]; decide
        omega
      simp only [NatRay.eps, NatRay.vec, Bool.false_eq_true, ↓reduceIte, one_mul, Prod.mk.injEq]
      omega
  · have h1f : natLt p.2 q.2 = false := Bool.eq_false_iff.mpr h1
    rw [h1f]
    have hqp2 : q.2 ≤ p.2 := natLt_eq_false.mp h1f
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases heq2 : Nat.beq p.2 q.2 = true
    · simp only [heq2, ↓reduceIte]
      have hp2eq : p.2 = q.2 := Nat.beq_eq.mp heq2
      by_cases h2 : Nat.ble p.1 q.1 = true
      · simp only [h2, ↓reduceIte]
        have hpq1 : p.1 ≤ q.1 := Nat.ble_eq.mp h2
        simp only [NatRay.eps, NatRay.vec, ↓reduceIte, Bool.false_eq_true, one_mul, Prod.mk.injEq]
        omega
      · have h2f : Nat.ble p.1 q.1 = false := Bool.eq_false_iff.mpr h2
        rw [h2f]
        have hpq1 : q.1 < p.1 := by
          have : ¬ (p.1 ≤ q.1) := by rw [← Nat.ble_eq, h2f]; decide
          omega
        simp only [NatRay.eps, NatRay.vec, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        omega
    · have heq2f : Nat.beq p.2 q.2 = false := Bool.eq_false_iff.mpr heq2
      rw [heq2f]
      have hqp2_lt : q.2 < p.2 := by
        have hne : p.2 ≠ q.2 := fun hh => heq2 (Nat.beq_eq.mpr hh)
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : Nat.ble q.1 p.1 = true
      · simp only [h2, ↓reduceIte]
        have hqp1 : q.1 ≤ p.1 := Nat.ble_eq.mp h2
        simp only [NatRay.eps, NatRay.vec, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        omega
      · have h2f : Nat.ble q.1 p.1 = false := Bool.eq_false_iff.mpr h2
        rw [h2f]
        have hqp1 : p.1 < q.1 := by
          have : ¬ (q.1 ≤ p.1) := by rw [← Nat.ble_eq, h2f]; decide
          omega
        simp only [NatRay.eps, NatRay.vec, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        omega

lemma intOrient_natToIntPt_eq_ray (p q₁ q₂ : NatPt) :
    intOrient (natToIntPt p) (natToIntPt q₁) (natToIntPt q₂) =
      (mkNatRay p q₁).eps * (mkNatRay p q₂).eps *
        uhpCross (mkNatRay p q₁).vec (mkNatRay p q₂).vec := by
  have h1 := mkNatRay_vec p q₁
  have h2 := mkNatRay_vec p q₂
  have h1x : (q₁.1 : ℤ) - (p.1 : ℤ) = (mkNatRay p q₁).eps * (mkNatRay p q₁).vec.1 :=
    congrArg Prod.fst h1
  have h1y : (q₁.2 : ℤ) - (p.2 : ℤ) = (mkNatRay p q₁).eps * (mkNatRay p q₁).vec.2 :=
    congrArg Prod.snd h1
  have h2x : (q₂.1 : ℤ) - (p.1 : ℤ) = (mkNatRay p q₂).eps * (mkNatRay p q₂).vec.1 :=
    congrArg Prod.fst h2
  have h2y : (q₂.2 : ℤ) - (p.2 : ℤ) = (mkNatRay p q₂).eps * (mkNatRay p q₂).vec.2 :=
    congrArg Prod.snd h2
  dsimp [intOrient, natToIntPt, uhpCross]
  rw [h1x, h1y, h2x, h2y]
  ring

lemma inUHPNat_spec {r : NatRay} (h : inUHPNat r = true) : uhpVec r.vec := by
  dsimp [inUHPNat] at h
  by_cases hdy : natLt 0 r.dy = true
  · exact Or.inl (by simp [NatRay.vec]; exact natLt_eq_true.mp hdy)
  · have hdyf : natLt 0 r.dy = false := Bool.eq_false_iff.mpr hdy
    rw [hdyf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hdy0 : r.dy = 0 := by have := natLt_eq_false.mp hdyf; omega
    have hadx : 0 < r.adx := natLt_eq_true.mp h.2
    refine Or.inr ⟨by simp [NatRay.vec, hdy0], ?_⟩
    simp [NatRay.vec, h.1, hadx]

lemma rayLt_spec {u w : NatRay} (h : rayLt u w = true) :
    0 < uhpCross u.vec w.vec := by
  dsimp [rayLt] at h
  cases hu : u.negX <;> cases hw : w.negX <;> rw [hu, hw] at h
  · have hlt : w.adx * u.dy < u.adx * w.dy := natLt_eq_true.mp h
    dsimp [uhpCross, NatRay.vec]
    rw [hu, hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    zify at hlt; linarith
  · have hlt : 0 < u.adx * w.dy + u.dy * w.adx := natLt_eq_true.mp h
    dsimp [uhpCross, NatRay.vec]
    rw [hu, hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    zify at hlt; linarith
  · simp at h
  · have hlt : u.adx * w.dy < w.adx * u.dy := natLt_eq_true.mp h
    dsimp [uhpCross, NatRay.vec]
    rw [hu, hw]
    simp only [↓reduceIte]
    zify at hlt; linarith

lemma uhpCross_trans {u v w : ℤ × ℤ}
    (hu : uhpVec u) (hv : uhpVec v) (hw : uhpVec w)
    (huv : 0 < uhpCross u v) (hvw : 0 < uhpCross v w) :
    0 < uhpCross u w := by
  have hid : uhpCross u w * v.2 = uhpCross u v * w.2 + uhpCross v w * u.2 := by
    dsimp [uhpCross]; ring
  have hu2 : 0 ≤ u.2 := by rcases hu with h | ⟨h, _⟩ <;> omega
  have hv2 : 0 < v.2 := by
    rcases hv with h | ⟨hv0, hv1⟩
    · exact h
    · exfalso
      dsimp [uhpCross] at huv
      rw [hv0] at huv
      nlinarith
  have hw2 : 0 < w.2 := by
    rcases hw with h | ⟨hw0, hw1⟩
    · exact h
    · exfalso
      dsimp [uhpCross] at hvw
      rw [hw0] at hvw
      nlinarith
  nlinarith

lemma natAbsDiffSq_cast (a b : ℕ) :
    ((natAbsDiffSq a b : ℕ) : ℤ) = ((a : ℤ) - (b : ℤ)) ^ 2 := by
  dsimp [natAbsDiffSq]
  by_cases h : Nat.ble a b = true
  · simp only [h, ↓reduceIte]
    have hab : a ≤ b := Nat.ble_eq.mp h
    push_cast [hab]
    ring
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr h
    rw [hf]
    have hba : b ≤ a := by
      have : ¬ (a ≤ b) := by rw [← Nat.ble_eq, hf]; decide
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast [hba]
    ring

/-! ### Forward Angular-Sweep Specification and Crossing-Count Theorem -/

def ptAt (pts : List NatPt) (j : ℕ) : NatPt :=
  pts.getD j (0, 0)

def realPtAt (pts : List NatPt) (j : ℕ) : Point :=
  natToRealPt (ptAt pts j)

lemma ptAt_eq_getElem {pts : List NatPt} {j : ℕ} (hj : j < pts.length) :
    ptAt pts j = pts[j] := by
  simp [ptAt, List.getD, hj]

lemma realPtAt_injOn {pts : List NatPt} (hnodup : pts.Nodup) :
    Set.InjOn (realPtAt pts) (Finset.range pts.length : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hpt : ptAt pts i = ptAt pts j := natToRealPt_injective heq
  rw [ptAt_eq_getElem hi, ptAt_eq_getElem hj] at hpt
  exact (List.Nodup.getElem_inj_iff hnodup).mp hpt

def listSweepSqSum (rOf : ℕ → NatRay) : List ℕ → ℤ → ℤ
  | [], _ => 0
  | j :: js, eBef =>
    let eAft := (js.map (fun k => (rOf k).eps)).sum
    (eAft - eBef) ^ 2 + listSweepSqSum rOf js (eBef + (rOf j).eps)

lemma sweepVertexForward_spec {t : PTree NatPt} {pts : List NatPt} {p : NatPt}
    (hTree : ∀ k, k < pts.length → t.lookup k = some (ptAt pts k)) :
    ∀ (js : List ℕ) (seen : PTree Bool) (prevOpt : Option NatRay)
      (pBef nBef pRem nRem val : ℕ),
      sweepVertexForward t pts.length p js seen prevOpt pBef nBef pRem nRem = some val →
      let rOf := fun k => mkNatRay p (ptAt pts k)
      (∀ j ∈ js, j < pts.length ∧ seen.lookup j = some false) ∧
      js.Nodup ∧
      (∀ j ∈ js, uhpVec (rOf j).vec) ∧
      (match prevOpt with
       | none => True
       | some prev => uhpVec prev.vec → ∀ j ∈ js, 0 < uhpCross prev.vec (rOf j).vec) ∧
      List.Pairwise (fun j₁ j₂ => 0 < uhpCross (rOf j₁).vec (rOf j₂).vec) js ∧
      (js.map (fun k => (rOf k).eps)).sum = (pRem : ℤ) - (nRem : ℤ) ∧
      js.length = pRem + nRem ∧
      (val : ℤ) = listSweepSqSum rOf js ((pBef : ℤ) - (nBef : ℤ)) := by
  intro js
  induction js with
  | nil =>
    intro seen prevOpt pBef nBef pRem nRem val h
    simp only [sweepVertexForward] at h
    by_cases hp0 : (Nat.beq pRem 0 && Nat.beq nRem 0) = true
    · simp only [hp0, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hp0
      rcases hp0 with ⟨rfl, rfl⟩
      subst h
      refine ⟨by simp, List.nodup_nil, by simp, ?_, List.Pairwise.nil, by simp, by simp, by simp [listSweepSqSum]⟩
      cases prevOpt <;> simp
    · simp [hp0] at h
  | cons j js ih =>
    intro seen prevOpt pBef nBef pRem nRem val h
    let rOf := fun k => mkNatRay p (ptAt pts k)
    simp only [sweepVertexForward] at h
    by_cases hjlt_b : natLt j pts.length = true
    · simp only [hjlt_b, ↓reduceIte] at h
      have hjlt : j < pts.length := natLt_eq_true.mp hjlt_b
      rw [hTree j hjlt] at h
      cases hmark : seen.markTrue j with
      | none => rw [hmark] at h; simp at h
      | some seen' =>
        rw [hmark] at h
        dsimp only at h
        rcases lookup_markTrue hmark with ⟨hseen_j, hseen'_all⟩
        have hr_eq : mkNatRay p (ptAt pts j) = rOf j := rfl
        rw [hr_eq] at h
        have ⟨huhp_j, hprev_j, h⟩ :
            uhpVec (rOf j).vec ∧
            (match prevOpt with
             | none => True
             | some prev => 0 < uhpCross prev.vec (rOf j).vec) ∧
            (if (rOf j).pos = true then
              if natLt 0 pRem = true then
                match sweepVertexForward t pts.length p js seen' (some (rOf j))
                    (pBef + 1) nBef (pRem - 1) nRem with
                | some rest => some (natAbsDiffSq (pRem - 1 + nBef) (nRem + pBef) + rest)
                | none => none
              else none
            else
              if natLt 0 nRem = true then
                match sweepVertexForward t pts.length p js seen' (some (rOf j))
                    pBef (nBef + 1) pRem (nRem - 1) with
                | some rest => some (natAbsDiffSq (pRem + nBef) (nRem - 1 + pBef) + rest)
                | none => none
              else none) = some val := by
          cases prevOpt with
          | none =>
            dsimp only at h
            by_cases hc : inUHPNat (rOf j) = true
            · simp only [hc, ↓reduceIte] at h
              exact ⟨inUHPNat_spec hc, trivial, h⟩
            · simp [hc] at h
          | some prev =>
            dsimp only at h
            by_cases hc : (rayLt prev (rOf j) && inUHPNat (rOf j)) = true
            · simp only [hc, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hc
              exact ⟨inUHPNat_spec hc.2, rayLt_spec hc.1, h⟩
            · simp [hc] at h
        cases hpos : (rOf j).pos with
          | true =>
            simp only [hpos, ↓reduceIte] at h
            by_cases hprem_b : natLt 0 pRem = true
            · simp only [hprem_b, ↓reduceIte] at h
              have hprem : 0 < pRem := natLt_eq_true.mp hprem_b
              cases hrec : sweepVertexForward t pts.length p js seen' (some (rOf j))
                  (pBef + 1) nBef (pRem - 1) nRem with
              | none => rw [hrec] at h; simp at h
              | some rest =>
                rw [hrec] at h
                dsimp only at h
                injection h with h
                subst h
                rcases ih seen' (some (rOf j)) (pBef + 1) nBef (pRem - 1) nRem rest hrec with
                  ⟨hmem_js, hnodup_js, huhp_js, hprev_js, hpw_js, hsum_js, hlen_js, hval_js⟩
                have hj_not_js : j ∉ js := by
                  intro hjm
                  have hfalse := (hmem_js j hjm).2
                  rw [hseen'_all j] at hfalse
                  simp at hfalse
                have heps_j : (mkNatRay p (ptAt pts j)).eps = 1 := by
                  change (rOf j).eps = 1; simp [NatRay.eps, hpos]
                refine ⟨?_, List.nodup_cons.mpr ⟨hj_not_js, hnodup_js⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact ⟨hjlt, hseen_j⟩
                  · rcases hmem_js x hx with ⟨hxlt, hxseen'⟩
                    have hxj : x ≠ j := fun h => hj_not_js (h ▸ hx)
                    rw [hseen'_all x] at hxseen'
                    simp only [hxj, ↓reduceIte] at hxseen'
                    exact ⟨hxlt, hxseen'⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact huhp_j
                  · exact huhp_js x hx
                · cases prevOpt with
                  | none => trivial
                  | some prev =>
                    intro hprev_uhp x hx
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact hprev_j
                    · exact uhpCross_trans hprev_uhp huhp_j (huhp_js x hx)
                        hprev_j (hprev_js huhp_j x hx)
                · exact List.pairwise_cons.mpr ⟨hprev_js huhp_j, hpw_js⟩
                · dsimp only [rOf] at hsum_js ⊢
                  rw [List.map_cons, List.sum_cons, heps_j, hsum_js]
                  omega
                · simp only [List.length_cons, hlen_js]
                  omega
                · dsimp only [rOf] at hsum_js hval_js ⊢
                  push_cast
                  rw [natAbsDiffSq_cast, hval_js]
                  simp only [listSweepSqSum, hsum_js, heps_j]
                  push_cast [hprem]
                  have harg : (pBef : ℤ) + 1 - (nBef : ℤ) = (pBef : ℤ) - (nBef : ℤ) + 1 := by ring
                  rw [harg]
                  ring
            · simp [hprem_b] at h
          | false =>
            rw [hpos] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnrem_b : natLt 0 nRem = true
            · simp only [hnrem_b, ↓reduceIte] at h
              have hnrem : 0 < nRem := natLt_eq_true.mp hnrem_b
              cases hrec : sweepVertexForward t pts.length p js seen' (some (rOf j))
                  pBef (nBef + 1) pRem (nRem - 1) with
              | none => rw [hrec] at h; simp at h
              | some rest =>
                rw [hrec] at h
                dsimp only at h
                injection h with h
                subst h
                rcases ih seen' (some (rOf j)) pBef (nBef + 1) pRem (nRem - 1) rest hrec with
                  ⟨hmem_js, hnodup_js, huhp_js, hprev_js, hpw_js, hsum_js, hlen_js, hval_js⟩
                have hj_not_js : j ∉ js := by
                  intro hjm
                  have hfalse := (hmem_js j hjm).2
                  rw [hseen'_all j] at hfalse
                  simp at hfalse
                have heps_j : (mkNatRay p (ptAt pts j)).eps = -1 := by
                  change (rOf j).eps = -1; simp [NatRay.eps, hpos]
                refine ⟨?_, List.nodup_cons.mpr ⟨hj_not_js, hnodup_js⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact ⟨hjlt, hseen_j⟩
                  · rcases hmem_js x hx with ⟨hxlt, hxseen'⟩
                    have hxj : x ≠ j := fun h => hj_not_js (h ▸ hx)
                    rw [hseen'_all x] at hxseen'
                    simp only [hxj, ↓reduceIte] at hxseen'
                    exact ⟨hxlt, hxseen'⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact huhp_j
                  · exact huhp_js x hx
                · cases prevOpt with
                  | none => trivial
                  | some prev =>
                    intro hprev_uhp x hx
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hx
                    · exact hprev_j
                    · exact uhpCross_trans hprev_uhp huhp_j (huhp_js x hx)
                        hprev_j (hprev_js huhp_j x hx)
                · exact List.pairwise_cons.mpr ⟨hprev_js huhp_j, hpw_js⟩
                · dsimp only [rOf] at hsum_js ⊢
                  rw [List.map_cons, List.sum_cons, heps_j, hsum_js]
                  omega
                · simp only [List.length_cons, hlen_js]
                  omega
                · dsimp only [rOf] at hsum_js hval_js ⊢
                  push_cast
                  rw [natAbsDiffSq_cast, hval_js]
                  simp only [listSweepSqSum, hsum_js, heps_j]
                  push_cast [hnrem]
                  have harg : (pBef : ℤ) - ((nBef : ℤ) + 1) = (pBef : ℤ) - (nBef : ℤ) + -1 := by ring
                  rw [harg]
                  ring
            · simp [hnrem_b] at h
    · simp [hjlt_b] at h

lemma eps_choice (r : NatRay) : r.eps = 1 ∨ r.eps = -1 := by
  dsimp [NatRay.eps]; cases r.pos <;> simp

lemma sign_mul_pos {a x : ℤ} (ha : a = 1 ∨ a = -1) (hx : 0 < x) :
    (if 0 < a * x then (1 : ℤ) else -1) = a := by
  rcases ha with rfl | rfl <;> split_ifs <;> linarith

lemma sign_mul_neg {a x : ℤ} (ha : a = 1 ∨ a = -1) (hx : x < 0) :
    (if 0 < a * x then (1 : ℤ) else -1) = -a := by
  rcases ha with rfl | rfl <;> split_ifs <;> linarith

lemma uhpCross_swap (u w : ℤ × ℤ) : uhpCross u w = -uhpCross w u := by
  dsimp [uhpCross]; ring

lemma listSweepSqSum_eq_pairSum (rOf : ℕ → NatRay) :
    ∀ (js pref : List ℕ),
      (pref ++ js).Nodup →
      List.Pairwise (fun j₁ j₂ => 0 < uhpCross (rOf j₁).vec (rOf j₂).vec) (pref ++ js) →
      listSweepSqSum rOf js ((pref.map (fun k => (rOf k).eps)).sum) =
        (js.map (fun j =>
          (∑ k ∈ (pref ++ js).toFinset.erase j,
            if 0 < (rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec
            then (1 : ℤ) else -1) ^ 2)).sum := by
  intro js
  induction js with
  | nil =>
    intro pref _ _
    simp [listSweepSqSum]
  | cons j js' ih =>
    intro pref hnodup hpw
    simp only [listSweepSqSum, List.map_cons, List.sum_cons]
    have happ : pref ++ (j :: js') = (pref ++ [j]) ++ js' := by simp
    have hnodup' : ((pref ++ [j]) ++ js').Nodup := happ ▸ hnodup
    have hpw' : List.Pairwise (fun j₁ j₂ => 0 < uhpCross (rOf j₁).vec (rOf j₂).vec)
        ((pref ++ [j]) ++ js') := happ ▸ hpw
    have hpref_sum : ((pref ++ [j]).map (fun k => (rOf k).eps)).sum =
        (pref.map (fun k => (rOf k).eps)).sum + (rOf j).eps := by
      simp
    rw [← hpref_sum, ih (pref ++ [j]) hnodup' hpw']
    have hfin_eq : ((pref ++ [j]) ++ js').toFinset = (pref ++ (j :: js')).toFinset := by
      rw [← happ]
    simp only [hfin_eq]
    congr 1
    -- Show (eAft - eBef)^2 equals the squared sum over (pref ++ (j :: js')).toFinset.erase j
    rcases List.nodup_append.mp hnodup with ⟨hnodup_pref, hnodup_jjs, hdisj_pref⟩
    rcases List.nodup_cons.mp hnodup_jjs with ⟨hj_not_js', hnodup_js'⟩
    have hj_not_pref : j ∉ pref := fun hjp => hdisj_pref j hjp j List.mem_cons_self rfl
    have hdisj_sets : Disjoint pref.toFinset js'.toFinset := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hdisj_pref k (List.mem_toFinset.mp hk1) k
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp hk2)) rfl
    have herase_eq : (pref ++ (j :: js')).toFinset.erase j = pref.toFinset ∪ js'.toFinset := by
      ext k
      simp only [Finset.mem_erase, List.toFinset_append, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨hkj, hk | rfl | hk⟩
        · exact Or.inl hk
        · exact absurd rfl hkj
        · exact Or.inr hk
      · rintro (hk | hk)
        · exact ⟨fun h => hj_not_pref (h ▸ hk), Or.inl hk⟩
        · exact ⟨fun h => hj_not_js' (h ▸ hk), Or.inr (Or.inr hk)⟩
    rw [herase_eq, Finset.sum_union hdisj_sets]
    rcases List.pairwise_append.mp hpw with ⟨_, hpw_jjs, hrel_pref⟩
    rcases List.pairwise_cons.mp hpw_jjs with ⟨hrel_js', _⟩
    have hsum_pref : ∑ k ∈ pref.toFinset,
        (if 0 < (rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec then (1 : ℤ) else -1) =
        -(rOf j).eps * (pref.map (fun k => (rOf k).eps)).sum := by
      have hterm : ∀ k ∈ pref.toFinset,
          (if 0 < (rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec then (1 : ℤ) else -1) =
          -((rOf j).eps * (rOf k).eps) := by
        intro k hk
        have hpos_kj : 0 < uhpCross (rOf k).vec (rOf j).vec :=
          hrel_pref k (List.mem_toFinset.mp hk) j List.mem_cons_self
        have hneg_jk : uhpCross (rOf j).vec (rOf k).vec < 0 := by
          rw [uhpCross_swap]; linarith
        have hea : (rOf j).eps * (rOf k).eps = 1 ∨ (rOf j).eps * (rOf k).eps = -1 := by
          rcases eps_choice (rOf j) with h1 | h1 <;> rcases eps_choice (rOf k) with h2 | h2 <;>
            simp [h1, h2]
        exact sign_mul_neg hea hneg_jk
      rw [Finset.sum_congr rfl hterm]
      have hmap : ∑ k ∈ pref.toFinset, -((rOf j).eps * (rOf k).eps) =
          -(rOf j).eps * ∑ k ∈ pref.toFinset, (rOf k).eps := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hmap, List.sum_toFinset _ hnodup_pref]
    have hsum_js' : ∑ k ∈ js'.toFinset,
        (if 0 < (rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec then (1 : ℤ) else -1) =
        (rOf j).eps * (js'.map (fun k => (rOf k).eps)).sum := by
      have hterm : ∀ k ∈ js'.toFinset,
          (if 0 < (rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec then (1 : ℤ) else -1) =
          (rOf j).eps * (rOf k).eps := by
        intro k hk
        have hpos_jk : 0 < uhpCross (rOf j).vec (rOf k).vec :=
          hrel_js' k (List.mem_toFinset.mp hk)
        have hea : (rOf j).eps * (rOf k).eps = 1 ∨ (rOf j).eps * (rOf k).eps = -1 := by
          rcases eps_choice (rOf j) with h1 | h1 <;> rcases eps_choice (rOf k) with h2 | h2 <;>
            simp [h1, h2]
        exact sign_mul_pos hea hpos_jk
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, List.sum_toFinset _ hnodup_js']
    rw [hsum_pref, hsum_js']
    have he2 : (rOf j).eps * (rOf j).eps = 1 := NatRay.eps_sq (rOf j)
    calc ((js'.map (fun k => (rOf k).eps)).sum - (pref.map (fun k => (rOf k).eps)).sum) ^ 2
      _ = ((rOf j).eps * (rOf j).eps) *
            ((js'.map (fun k => (rOf k).eps)).sum - (pref.map (fun k => (rOf k).eps)).sum) ^ 2 := by
          rw [he2, one_mul]
      _ = (-(rOf j).eps * (pref.map (fun k => (rOf k).eps)).sum +
            (rOf j).eps * (js'.map (fun k => (rOf k).eps)).sum) ^ 2 := by ring

lemma pairwise_rel_or_symm {α : Type} {R : α → α → Prop} {l : List α}
    (hpw : List.Pairwise R l) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    R x y ∨ R y x := by
  induction hpw with
  | nil => simp at hx
  | @cons a as ha _ ih =>
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hne
    · exact Or.inl (ha y hy)
    · exact Or.inr (ha x hx)
    · exact ih hx hy

lemma singleVertex_orient_and_sum {t : PTree NatPt} {pts : List NatPt} {i : ℕ}
    {posCnt v : ℕ} {ord : List ℕ}
    (_hn3 : 3 ≤ pts.length)
    (hTree : ∀ k, k < pts.length → t.lookup k = some (ptAt pts k))
    (hi : i < pts.length)
    (hpos : posCnt ≤ pts.length - 1)
    (hstep : (match t.mapFalse.markTrue i with
      | none => none
      | some seen0 =>
        sweepVertexForward t pts.length (ptAt pts i) ord seen0 none 0 0 posCnt (pts.length - 1 - posCnt))
      = some v) :
    (∀ j₁ ∈ (Finset.range pts.length).erase i,
      ∀ j₂ ∈ (Finset.range pts.length).erase i, j₁ ≠ j₂ →
        orient (realPtAt pts i) (realPtAt pts j₁) (realPtAt pts j₂) ≠ 0) ∧
    (v : ℤ) = ∑ j ∈ (Finset.range pts.length).erase i,
      (∑ k ∈ ((Finset.range pts.length).erase i).erase j,
        if 0 < orient (realPtAt pts i) (realPtAt pts j) (realPtAt pts k) then (1 : ℤ) else -1) ^ 2 := by
  cases hm0 : t.mapFalse.markTrue i with
  | none => rw [hm0] at hstep; simp at hstep
  | some seen0 =>
    rw [hm0] at hstep
    rcases lookup_markTrue hm0 with ⟨_, hseen0_all⟩
    rcases sweepVertexForward_spec hTree ord seen0 none 0 0 posCnt (pts.length - 1 - posCnt) v hstep with
      ⟨hmem_ord, hnodup_ord, _, _, hpw_ord, _, hlen_ord, hval_ord⟩
    let rOf := fun k => mkNatRay (ptAt pts i) (ptAt pts k)
    have hord_len : ord.length = pts.length - 1 := by omega
    have hord_sub : ord.toFinset ⊆ (Finset.range pts.length).erase i := by
      intro j hj
      rw [List.mem_toFinset] at hj
      rcases hmem_ord j hj with ⟨hjlt, hjseen⟩
      have hji : j ≠ i := by
        intro h
        subst h
        rw [hseen0_all j] at hjseen
        simp at hjseen
      exact Finset.mem_erase.mpr ⟨hji, Finset.mem_range.mpr hjlt⟩
    have hord_fin : ord.toFinset = (Finset.range pts.length).erase i := by
      apply Finset.eq_of_subset_of_card_le hord_sub
      rw [List.toFinset_card_of_nodup hnodup_ord, hord_len,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
    have horient_eq : ∀ j k : ℕ,
        orient (realPtAt pts i) (realPtAt pts j) (realPtAt pts k) =
          (((rOf j).eps * (rOf k).eps * uhpCross (rOf j).vec (rOf k).vec : ℤ) : ℝ) := by
      intro j k
      dsimp [realPtAt, natToRealPt, rOf]
      rw [orient_intPoint, intOrient_natToIntPt_eq_ray]
    refine ⟨?_, ?_⟩
    · intro j₁ hj₁ j₂ hj₂ hne
      rw [← hord_fin, List.mem_toFinset] at hj₁ hj₂
      rw [horient_eq j₁ j₂]
      have hcross_ne : uhpCross (rOf j₁).vec (rOf j₂).vec ≠ 0 := by
        rcases pairwise_rel_or_symm hpw_ord hj₁ hj₂ hne with hgt | hgt
        · exact ne_of_gt hgt
        · rw [uhpCross_swap]; linarith
      have hprod_ne : (rOf j₁).eps * (rOf j₂).eps * uhpCross (rOf j₁).vec (rOf j₂).vec ≠ 0 :=
        mul_ne_zero (mul_ne_zero (NatRay.eps_ne_zero _) (NatRay.eps_ne_zero _)) hcross_ne
      exact_mod_cast hprod_ne
    · have hp0 : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (([] : List ℕ).map (fun k => (rOf k).eps)).sum := by
        simp
      rw [hval_ord, hp0, listSweepSqSum_eq_pairSum rOf ord [] (by simpa using hnodup_ord)
        (by simpa using hpw_ord)]
      simp only [List.nil_append]
      rw [← List.sum_toFinset _ hnodup_ord, hord_fin]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [horient_eq j k]
      simp only [Int.cast_pos]

lemma checkAllVerticesForward_spec {t : PTree NatPt} {pts : List NatPt}
    (hn3 : 3 ≤ pts.length)
    (hTree : ∀ k, k < pts.length → t.lookup k = some (ptAt pts k)) :
    ∀ (ps : List NatPt) (ords : List (ℕ × List ℕ)) (start totalVal : ℕ),
      start + ps.length = pts.length →
      (∀ idx, idx < ps.length → ps.getD idx (0, 0) = ptAt pts (start + idx)) →
      checkAllVerticesForward t t.mapFalse pts.length (pts.length - 1) ps ords start = some totalVal →
      (∀ r, r < ps.length →
        ∀ j₁ ∈ (Finset.range pts.length).erase (start + r),
        ∀ j₂ ∈ (Finset.range pts.length).erase (start + r), j₁ ≠ j₂ →
          orient (realPtAt pts (start + r)) (realPtAt pts j₁) (realPtAt pts j₂) ≠ 0) ∧
      (totalVal : ℤ) = ∑ r ∈ Finset.range ps.length,
        ∑ j ∈ (Finset.range pts.length).erase (start + r),
          (∑ k ∈ ((Finset.range pts.length).erase (start + r)).erase j,
            if 0 < orient (realPtAt pts (start + r)) (realPtAt pts j) (realPtAt pts k)
            then (1 : ℤ) else -1) ^ 2 := by
  intro ps
  induction ps with
  | nil =>
    intro ords start totalVal _ _ h
    cases ords with
    | nil =>
      simp only [checkAllVerticesForward, Option.some.injEq] at h
      subst h
      exact ⟨fun r hr => by simp at hr, by simp⟩
    | cons _ _ => simp [checkAllVerticesForward] at h
  | cons p ps' ih =>
    intro ords start totalVal hlen hps_eq h
    cases ords with
    | nil => simp [checkAllVerticesForward] at h
    | cons po ords' =>
      rcases po with ⟨posCnt, ord⟩
      simp only [checkAllVerticesForward] at h
      by_cases hpos_b : Nat.ble posCnt (pts.length - 1) = true
      · simp only [hpos_b, ↓reduceIte] at h
        have hpos : posCnt ≤ pts.length - 1 := Nat.ble_eq.mp hpos_b
        have hp_eq : p = ptAt pts start := by
          simpa using hps_eq 0 (by simp)
        have hstart_lt : start < pts.length := by simp at hlen; omega
        cases hstep : (match t.mapFalse.markTrue start with
          | none => none
          | some seen0 =>
            sweepVertexForward t pts.length p ord seen0 none 0 0 posCnt
              (pts.length - 1 - posCnt)) with
        | none =>
          cases hm : t.mapFalse.markTrue start with
          | none => rw [hm] at h; simp at h
          | some s0 =>
            rw [hm] at hstep h
            dsimp only at hstep h
            rw [hstep] at h
            simp at h
        | some v =>
          have hrest_call : (match checkAllVerticesForward t t.mapFalse pts.length (pts.length - 1)
              ps' ords' (start + 1) with
            | some rest => some (v + rest)
            | none => none) = some totalVal := by
            cases hm : t.mapFalse.markTrue start with
            | none => rw [hm] at hstep; simp at hstep
            | some s0 =>
              rw [hm] at hstep h
              dsimp only at hstep h
              rw [hstep] at h
              exact h
          cases hrec : checkAllVerticesForward t t.mapFalse pts.length (pts.length - 1)
              ps' ords' (start + 1) with
          | none => rw [hrec] at hrest_call; simp at hrest_call
          | some restVal =>
            rw [hrec] at hrest_call
            dsimp only at hrest_call
            injection hrest_call with hrest_call
            subst hrest_call
            rw [hp_eq] at hstep
            rcases singleVertex_orient_and_sum hn3 hTree hstart_lt hpos hstep with ⟨hgp0, hsum0⟩
            have hlen' : (start + 1) + ps'.length = pts.length := by simp at hlen; omega
            have hps_eq' : ∀ idx, idx < ps'.length →
                ps'.getD idx (0, 0) = ptAt pts ((start + 1) + idx) := by
              intro idx _hidx
              have := hps_eq (idx + 1) (by simp; omega)
              have hadd : start + (idx + 1) = (start + 1) + idx := by omega
              simpa [hadd] using this
            rcases ih ords' (start + 1) restVal hlen' hps_eq' hrec with ⟨hgp_rest, hsum_rest⟩
            refine ⟨?_, ?_⟩
            · intro r hr
              cases r with
              | zero => simpa using hgp0
              | succ r' =>
                simp only [List.length_cons, Nat.add_lt_add_iff_right] at hr
                have hadd : start + (r' + 1) = (start + 1) + r' := by omega
                rw [hadd]
                exact hgp_rest r' hr
            · simp only [List.length_cons]
              rw [Finset.sum_range_succ']
              simp only [Nat.add_zero]
              push_cast
              rw [hsum0, hsum_rest]
              have hshift : ∑ k ∈ Finset.range ps'.length,
                  ∑ j ∈ (Finset.range pts.length).erase (start + (k + 1)),
                    (∑ m ∈ ((Finset.range pts.length).erase (start + (k + 1))).erase j,
                      if 0 < orient (realPtAt pts (start + (k + 1))) (realPtAt pts j) (realPtAt pts m)
                      then (1 : ℤ) else -1) ^ 2 =
                ∑ k ∈ Finset.range ps'.length,
                  ∑ j ∈ (Finset.range pts.length).erase ((start + 1) + k),
                    (∑ m ∈ ((Finset.range pts.length).erase ((start + 1) + k)).erase j,
                      if 0 < orient (realPtAt pts ((start + 1) + k)) (realPtAt pts j) (realPtAt pts m)
                      then (1 : ℤ) else -1) ^ 2 := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                have hadd : start + (k + 1) = (start + 1) + k := by omega
                rw [hadd]
              rw [hshift]
              ring
      · simp [hpos_b] at h

/-- Main pure-kernel soundness theorem for the `Nat` angular-sweep certificate verifier:
if `verifyNatSweepCert t pts ords c = true`, then `pts` embeds into `ℝ²` as a general-position
planar configuration of size `pts.length` with at most `c` rectilinear crossings. -/
theorem rectCrossingUpperBound_of_natSweepCert
    (t : PTree NatPt) (pts : List NatPt) (ords : List (ℕ × List ℕ)) (c : ℕ)
    (h : verifyNatSweepCert t pts ords c = true) :
    RectilinearCrossingUpperBound pts.length c := by
  classical
  dsimp [verifyNatSweepCert] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hn3_b, hlex⟩, htree_b⟩, hmatch⟩
  have hn3 : 3 ≤ pts.length := Nat.ble_eq.mp hn3_b
  have hnodup : pts.Nodup := nodup_of_isStrictlySortedLexNat hlex
  have hTree : ∀ k, k < pts.length → t.lookup k = some (ptAt pts k) := by
    intro k hk
    simpa [ptAt] using verifyTreeLookup_spec pts 0 htree_b k hk
  cases hall : checkAllVerticesForward t t.mapFalse pts.length (pts.length - 1) pts ords 0 with
  | none => rw [hall] at hmatch; simp at hmatch
  | some sqSum =>
    rw [hall] at hmatch
    have hbound_nat : sqSum ≤ 8 * c + pts.length * (pts.length - 1) * (pts.length - 2) :=
      Nat.ble_eq.mp hmatch
    rcases checkAllVerticesForward_spec hn3 hTree pts ords 0 sqSum (by simp)
      (fun idx _ => by simp [ptAt]) hall with ⟨hgp_idx, hsq_eq⟩
    simp only [zero_add] at hgp_idx hsq_eq
    let n := pts.length
    let f := realPtAt pts
    let S := (Finset.range n).image f
    have hinj : Set.InjOn f (Finset.range n : Set ℕ) := realPtAt_injOn hnodup
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hgp : GeneralPosition S := by
      intro P hP Q hQ R hR hPQ hPR hQR
      rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hQ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hR with ⟨j₂, hj₂, rfl⟩
      have hij₁ : j₁ ≠ i := fun h => hPQ (congrArg f h.symm)
      have hij₂ : j₂ ≠ i := fun h => hPR (congrArg f h.symm)
      have hj₁₂ : j₁ ≠ j₂ := fun h => hQR (congrArg f h)
      exact hgp_idx i (Finset.mem_range.mp hi)
        j₁ (Finset.mem_erase.mpr ⟨hij₁, hj₁⟩)
        j₂ (Finset.mem_erase.mpr ⟨hij₂, hj₂⟩) hj₁₂
    refine ⟨S, hgp, hcard, ?_⟩
    have hid := eight_mul_cr_eq_sum_imbalance_sq S hgp
    rw [hcard] at hid
    -- Relate ∑ pq ∈ S.offDiag, imbalance^2 to sqSum
    have himb_cell : ∀ i ∈ Finset.range n, ∀ j ∈ (Finset.range n).erase i,
        imbalance S (f i) (f j) =
          ∑ k ∈ ((Finset.range n).erase i).erase j,
            if 0 < orient (f i) (f j) (f k) then (1 : ℤ) else -1 := by
      intro i hi j hj
      have hj_range : j ∈ Finset.range n := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hA : (S.erase (f i)).erase (f j) =
          (((Finset.range n).erase i).erase j).image f := by
        ext X
        simp only [Finset.mem_erase, Finset.mem_image, S]
        constructor
        · rintro ⟨hXj, hXi, ⟨k, hk, rfl⟩⟩
          exact ⟨k, ⟨fun h => hXj (congrArg f h), fun h => hXi (congrArg f h), hk⟩, rfl⟩
        · rintro ⟨k, ⟨hkj, hki, hk⟩, rfl⟩
          exact ⟨fun h => hkj (hinj hk hj_range h),
            fun h => hki (hinj hk hi h), ⟨k, hk, rfl⟩⟩
      dsimp [imbalance, leftCount, rightCount]
      rw [hA, Finset.filter_image, Finset.filter_image]
      have hinj_sub : Set.InjOn f ((((Finset.range n).erase i).erase j : Finset ℕ) : Set ℕ) :=
        hinj.mono (fun k hk => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
      rw [Finset.card_image_of_injOn (hinj_sub.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
          Finset.card_image_of_injOn (hinj_sub.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hneg_iff : ∀ k ∈ ((Finset.range n).erase i).erase j,
          orient (f i) (f j) (f k) < 0 ↔ ¬ (0 < orient (f i) (f j) (f k)) := by
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk_er : k ∈ (Finset.range n).erase i := Finset.mem_of_mem_erase hk
        have hne0 : orient (f i) (f j) (f k) ≠ 0 :=
          hgp_idx i (Finset.mem_range.mp hi) j hj k hk_er hkj.symm
        constructor
        · intro hlt; linarith
        · intro hnot; exact lt_of_le_of_ne (not_lt.mp hnot) hne0
      have hfilt_eq : Finset.filter (fun k => orient (f i) (f j) (f k) < 0)
          (((Finset.range n).erase i).erase j) =
          Finset.filter (fun k => ¬ (0 < orient (f i) (f j) (f k)))
          (((Finset.range n).erase i).erase j) :=
        Finset.filter_congr hneg_iff
      rw [hfilt_eq, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
    have hoff_eq_sum : ∑ pq ∈ S.offDiag, (imbalance S pq.1 pq.2) ^ 2 = (sqSum : ℤ) := by
      have hoff_prod : ∑ pq ∈ S.offDiag, (imbalance S pq.1 pq.2) ^ 2 =
          ∑ P ∈ S, ∑ Q ∈ S.erase P, (imbalance S P Q) ^ 2 := by
        have hsigma : S.offDiag = (S.sigma (fun P => S.erase P)).image (fun x => (x.1, x.2)) := by
          ext ⟨P, Q⟩
          simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_sigma, Finset.mem_erase,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hP, hQ, hne⟩
            exact ⟨⟨P, Q⟩, ⟨hP, hne.symm, hQ⟩, rfl, rfl⟩
          · rintro ⟨⟨P', Q'⟩, ⟨hP', hne', hQ'⟩, rfl, rfl⟩
            exact ⟨hP', hQ', hne'.symm⟩
        rw [hsigma, Finset.sum_image (by
          rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2))]
        rw [Finset.sum_sigma]
      rw [hoff_prod]
      dsimp [S]
      rw [Finset.sum_image hinj]
      rw [hsq_eq]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have herase_img : ((Finset.range n).image f).erase (f i) =
          ((Finset.range n).erase i).image f := by
        ext X
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hXi, ⟨j, hj, rfl⟩⟩
          exact ⟨j, ⟨fun h => hXi (congrArg f h), hj⟩, rfl⟩
        · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
          exact ⟨fun h => hji (hinj hj hi h), ⟨j, hj, rfl⟩⟩
      rw [herase_img, Finset.sum_image (hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [himb_cell i hi j hj]
    rw [hoff_eq_sum] at hid
    have hn_sub : ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
      have hn1 : 1 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      push_cast [hn1, hn2]
      ring
    have hbound_int : (sqSum : ℤ) ≤ 8 * (c : ℤ) + ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
      exact_mod_cast hbound_nat
    omega

end TruthMines.Results.RectilinearCrossingNumber
