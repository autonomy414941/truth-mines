import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSubEighthAndGlobalTubes

/-!
# Pure-Kernel Dyadic McCormick-OBBT Farkas Engine and Critical `12`-D Ball / `3`-vs-`1` Wiring

Establishes a reusable pure-kernel (`decide +kernel`) dyadic-integer
(`scale = 65536`) McCormick-envelope Optimization-Based Bound Tightening (OBBT) Farkas certificate
engine over binary tries (`BinTrie`, `IntTrie`, `RealTrie`), together with:

1. **Real-Valued Soundness (`execTighten_sound`, `runSteps_sound`)**:
   Every verified tightening step preserves `BoxHolds` over `ℝ`, and every verified `refute` step
   yields `False` against any real solution satisfying the base linear rows and bilinear product
   equations `(scale : ℝ) * X z = X a * X b`.
2. **Universal `PolarPool` Minor & Hub-Support Wiring (`ballTwelve_wiring`, `coneThreeVsOne_wiring`)**:
   Connects `HasSubcaseTwoBPolarCertificate c` directly to the `183`-variable `12`-dimensional
   perturbation DAG around `(eps, alpha) = (1 / 12, 2 / 3)` (radius `1 / 2048`) and the
   `213`-variable parameterized `3`-vs-`1` `(eps, alpha * eps)` cone DAG.
-/

namespace TruthMines.HadwigerCoveringFourDim

/-! ## Section 1: Pure-Kernel Binary Tries and Dyadic McCormick-OBBT Soundness -/

inductive BinTrie (α : Type) : Type
  | empty : BinTrie α
  | leaf : α → BinTrie α
  | branch : BinTrie α → BinTrie α → BinTrie α

def BinTrie.getD {α : Type} (defVal : α) : Nat → BinTrie α → Nat → α
  | _, .empty, _ => defVal
  | 0, .leaf v, _ => v
  | 0, .branch _ _, _ => defVal
  | _ + 1, .leaf _, _ => defVal
  | d + 1, .branch l r, idx =>
      match Nat.beq (idx % 2) 0 with
      | true => BinTrie.getD defVal d l (idx / 2)
      | false => BinTrie.getD defVal d r (idx / 2)

def BinTrie.AllHold {α : Type} (P : α → Prop) : BinTrie α → Prop
  | .empty => True
  | .leaf v => P v
  | .branch l r => BinTrie.AllHold P l ∧ BinTrie.AllHold P r

lemma BinTrie.getD_holds {α : Type} {P : α → Prop} (defVal : α) (hDef : P defVal)
    (d : Nat) (tr : BinTrie α) (hTr : BinTrie.AllHold P tr) (idx : Nat) :
    P (BinTrie.getD defVal d tr idx) := by
  induction d generalizing tr idx with
  | zero =>
    cases tr with
    | empty => exact hDef
    | leaf v => exact hTr
    | branch _ _ => exact hDef
  | succ d ih =>
    cases tr with
    | empty => exact hDef
    | leaf _ => exact hDef
    | branch l r =>
      dsimp [BinTrie.getD]
      cases Nat.beq (idx % 2) 0
      · exact ih r hTr.2 (idx / 2)
      · exact ih l hTr.1 (idx / 2)

def mkFullFourTrie {α : Type} (vAlpha vBeta vGamma vDelta vEpsilon vZeta vEta vTheta vIota vKappa vLambda vMu vNu vXi vOmicron vPi : α) : BinTrie α :=
  (.branch (.branch (.branch (.branch (.leaf vAlpha) (.leaf vIota)) (.branch (.leaf vEpsilon) (.leaf vNu))) (.branch (.branch (.leaf vGamma) (.leaf vLambda)) (.branch (.leaf vEta) (.leaf vOmicron)))) (.branch (.branch (.branch (.leaf vBeta) (.leaf vKappa)) (.branch (.leaf vZeta) (.leaf vXi))) (.branch (.branch (.leaf vDelta) (.leaf vMu)) (.branch (.leaf vTheta) (.leaf vPi)))))

def mkSpineFourTrie {α : Type} (tAlpha tBeta tGamma tDelta tEpsilon tZeta tEta tTheta tIota tKappa tLambda tMu tNu tXi tOmicron tPi : BinTrie α) : BinTrie α :=
  (.branch (.branch (.branch (.branch tAlpha tIota) (.branch tEpsilon tNu)) (.branch (.branch tGamma tLambda) (.branch tEta tOmicron))) (.branch (.branch (.branch tBeta tKappa) (.branch tZeta tXi)) (.branch (.branch tDelta tMu) (.branch tTheta tPi))))

inductive IntTrie : Type
  | zero : IntTrie
  | leaf : Int → IntTrie
  | branch : IntTrie → IntTrie → IntTrie
  deriving DecidableEq

def IntTrie.getVal : Nat → IntTrie → Nat → Int
  | _, .zero, _ => 0
  | 0, .leaf v, _ => v
  | 0, .branch _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .branch l r, idx =>
      match Nat.beq (idx % 2) 0 with
      | true => IntTrie.getVal d l (idx / 2)
      | false => IntTrie.getVal d r (idx / 2)

def IntTrie.leftChild : IntTrie → IntTrie
  | .branch l _ => l
  | _ => .zero

def IntTrie.rightChild : IntTrie → IntTrie
  | .branch _ r => r
  | _ => .zero

def intEqZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def intPos : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

def intNeg : Int → Bool
  | .negSucc _ => true
  | .ofNat _ => false

def intLe (a b : Int) : Bool := intNonneg (b - a)
def intLt (a b : Int) : Bool := intPos (b - a)

lemma intEqZero_iff {z : Int} : intEqZero z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m => exact ⟨fun h => Bool.noConfusion h, fun h => absurd (Int.ofNat.inj h) (Nat.succ_ne_zero m)⟩
  | negSucc _ => simp [intEqZero]

lemma intNonneg_iff {z : Int} : intNonneg z = true ↔ 0 ≤ z := by
  cases z <;> simp [intNonneg]

lemma intPos_iff {z : Int} : intPos z = true ↔ 0 < z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [intPos]
    | succ m => exact ⟨fun _ => by rw [Int.ofNat_eq_natCast]; exact_mod_cast Nat.succ_pos m, fun _ => rfl⟩
  | negSucc _ => simp [intPos]

lemma intNeg_iff {z : Int} : intNeg z = true ↔ z < 0 := by
  cases z <;> simp [intNeg]

lemma intLe_iff {a b : Int} : intLe a b = true ↔ a ≤ b := by
  simp only [intLe, intNonneg_iff]; omega

lemma intLt_iff {a b : Int} : intLt a b = true ↔ a < b := by
  simp only [intLt, intPos_iff]; omega

def mkLeafStrict (s : Int) : IntTrie :=
  match s with
  | .ofNat n =>
      match Nat.beq n 0 with
      | true => .zero
      | false => .leaf (.ofNat n)
  | .negSucc n =>
      match Nat.beq n 0 with
      | true => .leaf (.negSucc 0)
      | false => .leaf (.negSucc n)

lemma getVal_mkLeafStrict (s : Int) (j : Nat) :
    IntTrie.getVal 0 (mkLeafStrict s) j = s := by
  cases s with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

def mkBranchStrict (l r : IntTrie) : IntTrie :=
  match l with
  | .zero =>
      match r with
      | .zero => .zero
      | .leaf rv => .branch .zero (.leaf rv)
      | .branch rl rr => .branch .zero (.branch rl rr)
  | .leaf lv =>
      match r with
      | .zero => .branch (.leaf lv) .zero
      | .leaf rv => .branch (.leaf lv) (.leaf rv)
      | .branch rl rr => .branch (.leaf lv) (.branch rl rr)
  | .branch ll lr =>
      match r with
      | .zero => .branch (.branch ll lr) .zero
      | .leaf rv => .branch (.branch ll lr) (.leaf rv)
      | .branch rl rr => .branch (.branch ll lr) (.branch rl rr)

def IntTrie.addValAux : Nat → IntTrie → Nat → Int → IntTrie
  | 0, .zero, _, dv => mkLeafStrict dv
  | 0, .leaf v, _, dv => mkLeafStrict (v + dv)
  | 0, .branch _ _, _, dv => mkLeafStrict dv
  | d + 1, .zero, idx, dv =>
      match Nat.beq (idx % 2) 0 with
      | true => mkBranchStrict (IntTrie.addValAux d .zero (idx / 2) dv) .zero
      | false => mkBranchStrict .zero (IntTrie.addValAux d .zero (idx / 2) dv)
  | d + 1, .leaf _, idx, dv =>
      match Nat.beq (idx % 2) 0 with
      | true => mkBranchStrict (IntTrie.addValAux d .zero (idx / 2) dv) .zero
      | false => mkBranchStrict .zero (IntTrie.addValAux d .zero (idx / 2) dv)
  | d + 1, .branch l r, idx, dv =>
      match Nat.beq (idx % 2) 0 with
      | true => mkBranchStrict (IntTrie.addValAux d l (idx / 2) dv) r
      | false => mkBranchStrict l (IntTrie.addValAux d r (idx / 2) dv)

def IntTrie.addVal (d : Nat) (tr : IntTrie) (idx : Nat) (dv : Int) : IntTrie :=
  match intEqZero dv with
  | true => tr
  | false => IntTrie.addValAux d tr idx dv

def IntTrie.setVal (d : Nat) (tr : IntTrie) (idx : Nat) (newVal : Int) : IntTrie :=
  IntTrie.addVal d tr idx (newVal - IntTrie.getVal d tr idx)

def IntTrie.force : Nat → IntTrie → IntTrie
  | _, .zero => .zero
  | 0, .leaf v => mkLeafStrict v
  | 0, .branch _ _ => .zero
  | _ + 1, .leaf _ => .zero
  | d + 1, .branch l r => mkBranchStrict (IntTrie.force d l) (IntTrie.force d r)

def IntTrie.resLower : Nat → IntTrie → IntTrie → IntTrie → Option Nat → Int
  | _, .zero, _, _, _ => 0
  | 0, .leaf c, loTr, hiTr, skip =>
      match skip with
      | some 0 => 0
      | _ =>
          match intNonneg c with
          | true => c * IntTrie.getVal 0 loTr 0
          | false => c * IntTrie.getVal 0 hiTr 0
  | 0, .branch _ _, _, _, _ => 0
  | _ + 1, .leaf _, _, _, _ => 0
  | d + 1, .branch lAcc rAcc, loTr, hiTr, skip =>
      let (lLo, rLo) := match loTr with | .branch l r => (l, r) | _ => (.zero, .zero)
      let (lHi, rHi) := match hiTr with | .branch l r => (l, r) | _ => (.zero, .zero)
      let lSkip := match skip with
        | some s => match Nat.beq (s % 2) 0 with | true => some (s / 2) | false => none
        | none => none
      let rSkip := match skip with
        | some s => match Nat.beq (s % 2) 0 with | true => none | false => some (s / 2)
        | none => none
      IntTrie.resLower d lAcc lLo lHi lSkip +
      IntTrie.resLower d rAcc rLo rHi rSkip

structure BaseRow : Type where
  terms : List (Nat × Int)
  rhs : Int

structure MulNode : Type where
  prodIdx : Nat
  leftIdx : Nat
  rightIdx : Nat

inductive FastStep : Type
  | refute : List (Nat × Nat) → FastStep
  | tightenHi : Nat → Int → List (Nat × Nat) → FastStep
  | tightenLo : Nat → Int → List (Nat × Nat) → FastStep

def addTermsTrie (d : Nat) (w : Int) : List (Nat × Int) → IntTrie → IntTrie
  | [], acc => acc
  | (j, cf) :: rest, acc =>
      match IntTrie.addVal d acc j (w * cf) with
      | .zero => addTermsTrie d w rest .zero
      | .leaf v => addTermsTrie d w rest (.leaf v)
      | .branch l r => addTermsTrie d w rest (.branch l r)

def evalMcRow (d : Nat) (scale : Int) (loTr hiTr : IntTrie)
    (nd : Option MulNode) (mode : Nat) : BaseRow :=
  match nd with
  | none => (BaseRow.mk [] 0)
  | some m =>
      let loA := IntTrie.getVal d loTr m.leftIdx
      let hiA := IntTrie.getVal d hiTr m.leftIdx
      let loB := IntTrie.getVal d loTr m.rightIdx
      let hiB := IntTrie.getVal d hiTr m.rightIdx
      match Nat.beq mode 0 with
      | true =>
          { terms := [(m.rightIdx, loA), (m.leftIdx, loB), (m.prodIdx, -scale)],
            rhs := loA * loB }
      | false =>
          match Nat.beq mode 1 with
          | true =>
              { terms := [(m.rightIdx, hiA), (m.leftIdx, hiB), (m.prodIdx, -scale)],
                rhs := hiA * hiB }
          | false =>
              match Nat.beq mode 2 with
              | true =>
                  { terms := [(m.prodIdx, scale), (m.rightIdx, -hiA), (m.leftIdx, -loB)],
                    rhs := -hiA * loB }
              | false =>
                  { terms := [(m.prodIdx, scale), (m.rightIdx, -loA), (m.leftIdx, -hiB)],
                    rhs := -loA * hiB }

def accumComb (d : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) (loTr hiTr : IntTrie) :
    List (Nat × Nat) → IntTrie → Int → Option (IntTrie × Int)
  | [], acc, rhsAcc => some (acc, rhsAcc)
  | (code, wNat) :: es, acc, rhsAcc =>
      match wNat with
      | 0 => none
      | _ + 1 =>
          let w := Int.ofNat wNat
          let row :=
            match Nat.beq (code % 2) 0 with
            | true => BinTrie.getD (BaseRow.mk [] 0) d baseTr (code / 2)
            | false =>
                let q := code / 2
                evalMcRow d scale loTr hiTr (BinTrie.getD none d mulTr (q / 4)) (q % 4)
          match addTermsTrie d w row.terms acc, rhsAcc + w * row.rhs with
          | .zero, .ofNat 0 => accumComb d scale baseTr mulTr loTr hiTr es .zero (.ofNat 0)
          | .zero, .ofNat (rn + 1) =>
              accumComb d scale baseTr mulTr loTr hiTr es .zero (.ofNat (rn + 1))
          | .zero, .negSucc rn => accumComb d scale baseTr mulTr loTr hiTr es .zero (.negSucc rn)
          | .leaf av, .ofNat 0 =>
              accumComb d scale baseTr mulTr loTr hiTr es (.leaf av) (.ofNat 0)
          | .leaf av, .ofNat (rn + 1) =>
              accumComb d scale baseTr mulTr loTr hiTr es (.leaf av) (.ofNat (rn + 1))
          | .leaf av, .negSucc rn =>
              accumComb d scale baseTr mulTr loTr hiTr es (.leaf av) (.negSucc rn)
          | .branch al ar, .ofNat 0 =>
              accumComb d scale baseTr mulTr loTr hiTr es (.branch al ar) (.ofNat 0)
          | .branch al ar, .ofNat (rn + 1) =>
              accumComb d scale baseTr mulTr loTr hiTr es (.branch al ar) (.ofNat (rn + 1))
          | .branch al ar, .negSucc rn =>
              accumComb d scale baseTr mulTr loTr hiTr es (.branch al ar) (.negSucc rn)

def execTighten (d cap : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) :
    IntTrie → IntTrie → List FastStep → Option (IntTrie × IntTrie)
  | loTr, hiTr, [] => some (loTr, hiTr)
  | loTr, hiTr, step :: rest =>
      match step with
      | .refute _ => none
      | .tightenHi target newHi comb =>
          match Nat.ble (target + 1) cap with
          | false => none
          | true =>
              match accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
              | none => none
              | some (acc, rhsAcc) =>
                  let cT := IntTrie.getVal d acc target
                  let res := IntTrie.resLower d acc loTr hiTr (some target)
                  match intPos cT && intLe (rhsAcc - res) (cT * newHi) with
                  | true =>
                      let curHi := IntTrie.getVal d hiTr target
                      let nextHi := match intLt newHi curHi with
                        | true => IntTrie.force d (IntTrie.setVal d hiTr target newHi)
                        | false => hiTr
                      match nextHi with
                      | .zero => execTighten d cap scale baseTr mulTr loTr .zero rest
                      | .leaf v => execTighten d cap scale baseTr mulTr loTr (.leaf v) rest
                      | .branch l r => execTighten d cap scale baseTr mulTr loTr (.branch l r) rest
                  | false => none
      | .tightenLo target newLo comb =>
          match Nat.ble (target + 1) cap with
          | false => none
          | true =>
              match accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
              | none => none
              | some (acc, rhsAcc) =>
                  let cT := IntTrie.getVal d acc target
                  let res := IntTrie.resLower d acc loTr hiTr (some target)
                  match intNeg cT && intLe (rhsAcc - res) (cT * newLo) with
                  | true =>
                      let curLo := IntTrie.getVal d loTr target
                      let nextLo := match intLt curLo newLo with
                        | true => IntTrie.force d (IntTrie.setVal d loTr target newLo)
                        | false => loTr
                      match nextLo with
                      | .zero => execTighten d cap scale baseTr mulTr .zero hiTr rest
                      | .leaf v => execTighten d cap scale baseTr mulTr (.leaf v) hiTr rest
                      | .branch l r => execTighten d cap scale baseTr mulTr (.branch l r) hiTr rest
                  | false => none

def runSteps (d cap : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) :
    IntTrie → IntTrie → List FastStep → Bool
  | _, _, [] => false
  | loTr, hiTr, step :: rest =>
      match step with
      | .refute comb =>
          match accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
          | none => false
          | some (acc, rhsAcc) => intLt rhsAcc (IntTrie.resLower d acc loTr hiTr none)
      | .tightenHi target newHi comb =>
          match Nat.ble (target + 1) cap with
          | false => false
          | true =>
              match accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
              | none => false
              | some (acc, rhsAcc) =>
                  let cT := IntTrie.getVal d acc target
                  let res := IntTrie.resLower d acc loTr hiTr (some target)
                  match intPos cT && intLe (rhsAcc - res) (cT * newHi) with
                  | true =>
                      let curHi := IntTrie.getVal d hiTr target
                      let nextHi := match intLt newHi curHi with
                        | true => IntTrie.force d (IntTrie.setVal d hiTr target newHi)
                        | false => hiTr
                      match nextHi with
                      | .zero => runSteps d cap scale baseTr mulTr loTr .zero rest
                      | .leaf v => runSteps d cap scale baseTr mulTr loTr (.leaf v) rest
                      | .branch l r => runSteps d cap scale baseTr mulTr loTr (.branch l r) rest
                  | false => false
      | .tightenLo target newLo comb =>
          match Nat.ble (target + 1) cap with
          | false => false
          | true =>
              match accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
              | none => false
              | some (acc, rhsAcc) =>
                  let cT := IntTrie.getVal d acc target
                  let res := IntTrie.resLower d acc loTr hiTr (some target)
                  match intNeg cT && intLe (rhsAcc - res) (cT * newLo) with
                  | true =>
                      let curLo := IntTrie.getVal d loTr target
                      let nextLo := match intLt curLo newLo with
                        | true => IntTrie.force d (IntTrie.setVal d loTr target newLo)
                        | false => loTr
                      match nextLo with
                      | .zero => runSteps d cap scale baseTr mulTr .zero hiTr rest
                      | .leaf v => runSteps d cap scale baseTr mulTr (.leaf v) hiTr rest
                      | .branch l r => runSteps d cap scale baseTr mulTr (.branch l r) hiTr rest
                  | false => false

noncomputable section

def IntTrie.evalReal : Nat → IntTrie → (Nat → ℝ) → ℝ
  | _, .zero, _ => 0
  | 0, .leaf c, X => (c : ℝ) * X 0
  | 0, .branch _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .branch l r, X =>
      IntTrie.evalReal d l (fun k => X (2 * k)) +
      IntTrie.evalReal d r (fun k => X (2 * k + 1))

@[simp]
lemma IntTrie.getVal_zero (d idx : Nat) : IntTrie.getVal d .zero idx = 0 := by
  cases d <;> rfl

private lemma nat_beq_zero_of_eq {n : Nat} (h : n = 0) : Nat.beq n 0 = true := by
  subst h; rfl

private lemma nat_beq_zero_of_ne {n : Nat} (h : n ≠ 0) : Nat.beq n 0 = false := by
  cases n with
  | zero => exact absurd rfl h
  | succ _ => rfl

private lemma intTrie_split_pair (tr : IntTrie) :
    (match tr with | .branch l r => (l, r) | _ => (.zero, .zero)) =
      (IntTrie.leftChild tr, IntTrie.rightChild tr) := by
  cases tr <;> rfl

lemma IntTrie.getVal_succ (d : Nat) (tr : IntTrie) (idx : Nat) :
    IntTrie.getVal (d + 1) tr idx =
      match Nat.beq (idx % 2) 0 with
      | true => IntTrie.getVal d (IntTrie.leftChild tr) (idx / 2)
      | false => IntTrie.getVal d (IntTrie.rightChild tr) (idx / 2) := by
  cases tr <;> simp only [IntTrie.getVal, IntTrie.leftChild, IntTrie.rightChild] <;>
    cases Nat.beq (idx % 2) 0 <;> rfl

lemma IntTrie.evalReal_mkLeafStrict (s : Int) (X : Nat → ℝ) :
    IntTrie.evalReal 0 (mkLeafStrict s) X = (s : ℝ) * X 0 := by
  cases s with
  | ofNat n =>
    cases n with
    | zero => simp [mkLeafStrict, IntTrie.evalReal]
    | succ m => rfl
  | negSucc n =>
    cases n <;> rfl

lemma IntTrie.getVal_mkBranchStrict (d : Nat) (l r : IntTrie) (j : Nat) :
    IntTrie.getVal (d + 1) (mkBranchStrict l r) j = IntTrie.getVal (d + 1) (.branch l r) j := by
  cases l with
  | zero =>
    cases r with
    | zero =>
      dsimp [mkBranchStrict, IntTrie.getVal]
      cases Nat.beq (j % 2) 0 <;> simp [IntTrie.getVal_zero]
    | leaf _ => rfl
    | branch _ _ => rfl
  | leaf _ => cases r <;> rfl
  | branch _ _ => cases r <;> rfl

lemma IntTrie.evalReal_mkBranchStrict (d : Nat) (l r : IntTrie) (X : Nat → ℝ) :
    IntTrie.evalReal (d + 1) (mkBranchStrict l r) X = IntTrie.evalReal (d + 1) (.branch l r) X := by
  have hZero : ∀ Y, IntTrie.evalReal d .zero Y = 0 := by
    intro Y
    cases d <;> rfl
  cases l <;> cases r <;> simp [mkBranchStrict, IntTrie.evalReal, hZero]

lemma IntTrie.getVal_force (d : Nat) (tr : IntTrie) (j : Nat) :
    IntTrie.getVal d (IntTrie.force d tr) j = IntTrie.getVal d tr j := by
  induction d generalizing tr j with
  | zero =>
    cases tr with
    | zero => rfl
    | branch _ _ => rfl
    | leaf v => exact getVal_mkLeafStrict v j
  | succ d ih =>
    cases tr with
    | zero => simp [IntTrie.force, IntTrie.getVal]
    | leaf _ => simp [IntTrie.force, IntTrie.getVal]
    | branch l r =>
      dsimp [IntTrie.force]
      rw [IntTrie.getVal_mkBranchStrict]
      dsimp [IntTrie.getVal]
      cases Nat.beq (j % 2) 0
      · exact ih r (j / 2)
      · exact ih l (j / 2)

lemma IntTrie.getVal_addValAux (d : Nat) (tr : IntTrie) (i j : Nat) (dv : Int)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    IntTrie.getVal d (IntTrie.addValAux d tr i dv) j =
      IntTrie.getVal d tr j + (if j = i then dv else 0) := by
  induction d generalizing tr i j with
  | zero =>
    have hiZ : i = 0 := by omega
    have hjZ : j = 0 := by omega
    subst hiZ; subst hjZ
    cases tr <;> simp [IntTrie.addValAux, getVal_mkLeafStrict, IntTrie.getVal]
  | succ d ih =>
    have hiHalf : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    have hjHalf : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    have hStep : IntTrie.addValAux (d + 1) tr i dv =
        match Nat.beq (i % 2) 0 with
        | true => mkBranchStrict (IntTrie.addValAux d (IntTrie.leftChild tr) (i / 2) dv) (IntTrie.rightChild tr)
        | false => mkBranchStrict (IntTrie.leftChild tr) (IntTrie.addValAux d (IntTrie.rightChild tr) (i / 2) dv) := by
      cases tr <;> rfl
    rw [hStep, IntTrie.getVal_succ d tr j]
    by_cases hiEven : i % 2 = 0 <;> by_cases hjEven : j % 2 = 0
    · have hBeqI : Nat.beq (i % 2) 0 = true := nat_beq_zero_of_eq hiEven
      have hBeqJ : Nat.beq (j % 2) 0 = true := nat_beq_zero_of_eq hjEven
      rw [hBeqI, IntTrie.getVal_mkBranchStrict, hBeqJ]
      dsimp [IntTrie.getVal]
      rw [hBeqJ, ih _ _ _ hiHalf hjHalf]
      have hEq : (j / 2 = i / 2) ↔ (j = i) := by omega
      simp [hEq]
    · have hBeqI : Nat.beq (i % 2) 0 = true := nat_beq_zero_of_eq hiEven
      have hBeqJ : Nat.beq (j % 2) 0 = false := nat_beq_zero_of_ne hjEven
      rw [hBeqI, IntTrie.getVal_mkBranchStrict, hBeqJ]
      dsimp [IntTrie.getVal]
      rw [hBeqJ]
      have hNe : j ≠ i := by omega
      simp [hNe]
    · have hBeqI : Nat.beq (i % 2) 0 = false := nat_beq_zero_of_ne hiEven
      have hBeqJ : Nat.beq (j % 2) 0 = true := nat_beq_zero_of_eq hjEven
      rw [hBeqI, IntTrie.getVal_mkBranchStrict, hBeqJ]
      dsimp [IntTrie.getVal]
      rw [hBeqJ]
      have hNe : j ≠ i := by omega
      simp [hNe]
    · have hBeqI : Nat.beq (i % 2) 0 = false := nat_beq_zero_of_ne hiEven
      have hBeqJ : Nat.beq (j % 2) 0 = false := nat_beq_zero_of_ne hjEven
      rw [hBeqI, IntTrie.getVal_mkBranchStrict, hBeqJ]
      dsimp [IntTrie.getVal]
      rw [hBeqJ, ih _ _ _ hiHalf hjHalf]
      have hEq : (j / 2 = i / 2) ↔ (j = i) := by omega
      simp [hEq]

lemma IntTrie.getVal_addVal (d : Nat) (tr : IntTrie) (i j : Nat) (dv : Int)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    IntTrie.getVal d (IntTrie.addVal d tr i dv) j =
      IntTrie.getVal d tr j + (if j = i then dv else 0) := by
  dsimp [IntTrie.addVal]
  cases hEq : intEqZero dv
  · exact IntTrie.getVal_addValAux d tr i j dv hi hj
  · rw [intEqZero_iff.mp hEq]; simp

lemma IntTrie.getVal_setVal (d : Nat) (tr : IntTrie) (i j : Nat) (v : Int)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    IntTrie.getVal d (IntTrie.setVal d tr i v) j =
      if j = i then v else IntTrie.getVal d tr j := by
  dsimp [IntTrie.setVal]
  rw [IntTrie.getVal_addVal d tr i j _ hi hj]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

lemma IntTrie.evalReal_addValAux (d : Nat) (tr : IntTrie) (i : Nat) (dv : Int)
    (X : Nat → ℝ) (hi : i < 2 ^ d) :
    IntTrie.evalReal d (IntTrie.addValAux d tr i dv) X =
      IntTrie.evalReal d tr X + (dv : ℝ) * X i := by
  induction d generalizing tr i X with
  | zero =>
    have hiZ : i = 0 := by omega
    subst hiZ
    cases tr with
    | zero => simp [IntTrie.addValAux, IntTrie.evalReal_mkLeafStrict, IntTrie.evalReal]
    | branch _ _ => simp [IntTrie.addValAux, IntTrie.evalReal_mkLeafStrict, IntTrie.evalReal]
    | leaf v =>
      simp only [IntTrie.addValAux, IntTrie.evalReal_mkLeafStrict, IntTrie.evalReal, Int.cast_add]
      ring
  | succ d ih =>
    have hiHalf : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
    have hStep : IntTrie.addValAux (d + 1) tr i dv =
        match Nat.beq (i % 2) 0 with
        | true => mkBranchStrict (IntTrie.addValAux d (IntTrie.leftChild tr) (i / 2) dv) (IntTrie.rightChild tr)
        | false => mkBranchStrict (IntTrie.leftChild tr) (IntTrie.addValAux d (IntTrie.rightChild tr) (i / 2) dv) := by
      cases tr <;> rfl
    have hCh : IntTrie.evalReal (d + 1) tr X =
        IntTrie.evalReal d (IntTrie.leftChild tr) (fun k => X (2 * k)) +
        IntTrie.evalReal d (IntTrie.rightChild tr) (fun k => X (2 * k + 1)) := by
      cases tr <;> simp [IntTrie.evalReal, IntTrie.leftChild, IntTrie.rightChild]
    rw [hStep, hCh]
    by_cases hiEven : i % 2 = 0
    · have hBeq : Nat.beq (i % 2) 0 = true := nat_beq_zero_of_eq hiEven
      rw [hBeq, IntTrie.evalReal_mkBranchStrict]; dsimp [IntTrie.evalReal]
      rw [ih _ _ _ hiHalf]
      have hIdx : 2 * (i / 2) = i := by omega
      rw [hIdx]; ring
    · have hBeq : Nat.beq (i % 2) 0 = false := nat_beq_zero_of_ne hiEven
      rw [hBeq, IntTrie.evalReal_mkBranchStrict]; dsimp [IntTrie.evalReal]
      rw [ih _ _ _ hiHalf]
      have hIdx : 2 * (i / 2) + 1 = i := by omega
      rw [hIdx]; ring

lemma IntTrie.evalReal_addVal (d : Nat) (tr : IntTrie) (i : Nat) (dv : Int)
    (X : Nat → ℝ) (hi : i < 2 ^ d) :
    IntTrie.evalReal d (IntTrie.addVal d tr i dv) X =
      IntTrie.evalReal d tr X + (dv : ℝ) * X i := by
  dsimp [IntTrie.addVal]
  cases hEq : intEqZero dv
  · exact IntTrie.evalReal_addValAux d tr i dv X hi
  · rw [intEqZero_iff.mp hEq]; simp

def BoxHolds (d : Nat) (loTr hiTr : IntTrie) (X : Nat → ℝ) : Prop :=
  ∀ j < 2 ^ d, (IntTrie.getVal d loTr j : ℝ) ≤ X j ∧ X j ≤ (IntTrie.getVal d hiTr j : ℝ)

lemma boxHolds_left (d : Nat) {loTr hiTr : IntTrie} {X : Nat → ℝ}
    (hBox : BoxHolds (d + 1) loTr hiTr X) :
    BoxHolds d (IntTrie.leftChild loTr) (IntTrie.leftChild hiTr) (fun k => X (2 * k)) := by
  intro k hk
  have hkTwo : 2 * k < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  have hAt := hBox (2 * k) hkTwo
  have hBeq : Nat.beq ((2 * k) % 2) 0 = true := nat_beq_zero_of_eq (by omega)
  have hDiv : (2 * k) / 2 = k := by omega
  have hLo : IntTrie.getVal (d + 1) loTr (2 * k) = IntTrie.getVal d (IntTrie.leftChild loTr) k := by
    rw [IntTrie.getVal_succ, hBeq, hDiv]
  have hHi : IntTrie.getVal (d + 1) hiTr (2 * k) = IntTrie.getVal d (IntTrie.leftChild hiTr) k := by
    rw [IntTrie.getVal_succ, hBeq, hDiv]
  rwa [hLo, hHi] at hAt

lemma boxHolds_right (d : Nat) {loTr hiTr : IntTrie} {X : Nat → ℝ}
    (hBox : BoxHolds (d + 1) loTr hiTr X) :
    BoxHolds d (IntTrie.rightChild loTr) (IntTrie.rightChild hiTr) (fun k => X (2 * k + 1)) := by
  intro k hk
  have hkTwo : 2 * k + 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  have hAt := hBox (2 * k + 1) hkTwo
  have hBeq : Nat.beq ((2 * k + 1) % 2) 0 = false := nat_beq_zero_of_ne (by omega)
  have hDiv : (2 * k + 1) / 2 = k := by omega
  have hLo : IntTrie.getVal (d + 1) loTr (2 * k + 1) =
      IntTrie.getVal d (IntTrie.rightChild loTr) k := by
    rw [IntTrie.getVal_succ, hBeq, hDiv]
  have hHi : IntTrie.getVal (d + 1) hiTr (2 * k + 1) =
      IntTrie.getVal d (IntTrie.rightChild hiTr) k := by
    rw [IntTrie.getVal_succ, hBeq, hDiv]
  rwa [hLo, hHi] at hAt

lemma boxHolds_base (loTr hiTr : IntTrie) (X : Nat → ℝ)
    (hLo : (IntTrie.getVal 0 loTr 0 : ℝ) ≤ X 0)
    (hHi : X 0 ≤ (IntTrie.getVal 0 hiTr 0 : ℝ)) :
    BoxHolds 0 loTr hiTr X := by
  intro j hj
  have hjZ : j = 0 := by omega
  subst hjZ
  exact ⟨hLo, hHi⟩

lemma boxHolds_step (d : Nat) (loTr hiTr : IntTrie) (lX rX : BinTrie ℝ)
    (hEven : BoxHolds d (IntTrie.leftChild loTr) (IntTrie.leftChild hiTr) (BinTrie.getD 0 d lX))
    (hOdd : BoxHolds d (IntTrie.rightChild loTr) (IntTrie.rightChild hiTr) (BinTrie.getD 0 d rX)) :
    BoxHolds (d + 1) loTr hiTr (BinTrie.getD 0 (d + 1) (.branch lX rX)) := by
  intro j hj
  have hjHalf : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
  rw [IntTrie.getVal_succ d loTr j, IntTrie.getVal_succ d hiTr j]
  dsimp [BinTrie.getD]
  cases hBeq : Nat.beq (j % 2) 0
  · exact hOdd (j / 2) hjHalf
  · exact hEven (j / 2) hjHalf

lemma boxHolds_empty_all (d : Nat) :
    BoxHolds d .zero .zero (BinTrie.getD 0 d .empty) := by
  intro j _
  have hZ : BinTrie.getD (0 : ℝ) d .empty j = 0 := by cases d <;> rfl
  rw [IntTrie.getVal_zero, hZ]
  simp

lemma IntTrie.resLower_none_le (d : Nat) (acc loTr hiTr : IntTrie) (X : Nat → ℝ)
    (hBox : BoxHolds d loTr hiTr X) :
    (IntTrie.resLower d acc loTr hiTr none : ℝ) ≤ IntTrie.evalReal d acc X := by
  induction d generalizing acc loTr hiTr X with
  | zero =>
    cases acc with
    | zero => simp [IntTrie.resLower, IntTrie.evalReal]
    | branch _ _ => simp [IntTrie.resLower, IntTrie.evalReal]
    | leaf c =>
      have hZero := hBox 0 (by decide)
      dsimp [IntTrie.resLower, IntTrie.evalReal]
      cases hNn : intNonneg c
      · have hcNeg : (c : ℝ) ≤ 0 := by
          have hNot : ¬ (0 ≤ c) := fun h => by rw [intNonneg_iff.mpr h] at hNn; nomatch hNn
          exact_mod_cast le_of_not_ge hNot
        push_cast
        exact mul_le_mul_of_nonpos_left hZero.2 hcNeg
      · have hcPos : 0 ≤ (c : ℝ) := by exact_mod_cast intNonneg_iff.mp hNn
        push_cast
        exact mul_le_mul_of_nonneg_left hZero.1 hcPos
  | succ d ih =>
    cases acc with
    | zero => simp [IntTrie.resLower, IntTrie.evalReal]
    | leaf _ => simp [IntTrie.resLower, IntTrie.evalReal]
    | branch lAcc rAcc =>

      dsimp [IntTrie.resLower, IntTrie.evalReal]
      rw [intTrie_split_pair loTr, intTrie_split_pair hiTr]
      push_cast
      exact add_le_add (ih lAcc _ _ _ (boxHolds_left d hBox))
        (ih rAcc _ _ _ (boxHolds_right d hBox))

lemma IntTrie.resLower_some_le (d : Nat) (acc loTr hiTr : IntTrie) (s : Nat) (X : Nat → ℝ)
    (hs : s < 2 ^ d) (hBox : BoxHolds d loTr hiTr X) :
    (IntTrie.resLower d acc loTr hiTr (some s) : ℝ) +
      (IntTrie.getVal d acc s : ℝ) * X s ≤ IntTrie.evalReal d acc X := by
  induction d generalizing acc loTr hiTr s X with
  | zero =>
    have hsZ : s = 0 := by omega
    subst hsZ
    cases acc <;> simp [IntTrie.resLower, IntTrie.getVal, IntTrie.evalReal]
  | succ d ih =>
    have hsHalf : s / 2 < 2 ^ d := by rw [Nat.pow_succ] at hs; omega
    cases acc with
    | zero => simp [IntTrie.resLower, IntTrie.getVal, IntTrie.evalReal]
    | leaf _ => simp [IntTrie.resLower, IntTrie.getVal, IntTrie.evalReal]
    | branch lAcc rAcc =>

      dsimp [IntTrie.resLower, IntTrie.getVal, IntTrie.evalReal]
      rw [intTrie_split_pair loTr, intTrie_split_pair hiTr]
      by_cases hsEven : s % 2 = 0
      · have hBeq : Nat.beq (s % 2) 0 = true := nat_beq_zero_of_eq hsEven
        have hIdx : 2 * (s / 2) = s := by omega
        have hL := ih lAcc _ _ (s / 2) (fun k => X (2 * k)) hsHalf (boxHolds_left d hBox)
        have hR := IntTrie.resLower_none_le d rAcc _ _ (fun k => X (2 * k + 1))
          (boxHolds_right d hBox)
        rw [hBeq]
        rw [hIdx] at hL
        push_cast
        linarith
      · have hBeq : Nat.beq (s % 2) 0 = false := nat_beq_zero_of_ne hsEven
        have hIdx : 2 * (s / 2) + 1 = s := by omega
        have hL := IntTrie.resLower_none_le d lAcc _ _ (fun k => X (2 * k))
          (boxHolds_left d hBox)
        have hR := ih rAcc _ _ (s / 2) (fun k => X (2 * k + 1)) hsHalf (boxHolds_right d hBox)
        rw [hBeq]
        rw [hIdx] at hR
        push_cast
        linarith

def evalTermsReal : List (Nat × Int) → (Nat → ℝ) → ℝ
  | [], _ => 0
  | (j, cf) :: rest, X => (cf : ℝ) * X j + evalTermsReal rest X

def BaseRowValid (d : Nat) (X : Nat → ℝ) (row : BaseRow) : Prop :=
  (∀ p ∈ row.terms, p.1 < 2 ^ d) ∧ evalTermsReal row.terms X ≤ (row.rhs : ℝ)

def MulNodeValid (d : Nat) (scale : Int) (X : Nat → ℝ) (nd : Option MulNode) : Prop :=
  match nd with
  | none => True
  | some m =>
      m.prodIdx < 2 ^ d ∧ m.leftIdx < 2 ^ d ∧ m.rightIdx < 2 ^ d ∧
      (scale : ℝ) * X m.prodIdx = X m.leftIdx * X m.rightIdx

private lemma match_intTrie_id {β : Type} (t : IntTrie) (f : IntTrie → β) :
    (match t with | .zero => f .zero | .leaf v => f (.leaf v) | .branch l r => f (.branch l r)) =
      f t := by
  cases t <;> rfl

private lemma match_acc_rhs_id {β : Type} (t : IntTrie) (z : Int) (f : IntTrie → Int → β) :
    (match t, z with
      | .zero, .ofNat 0 => f .zero (.ofNat 0)
      | .zero, .ofNat (rn + 1) => f .zero (.ofNat (rn + 1))
      | .zero, .negSucc rn => f .zero (.negSucc rn)
      | .leaf av, .ofNat 0 => f (.leaf av) (.ofNat 0)
      | .leaf av, .ofNat (rn + 1) => f (.leaf av) (.ofNat (rn + 1))
      | .leaf av, .negSucc rn => f (.leaf av) (.negSucc rn)
      | .branch al ar, .ofNat 0 => f (.branch al ar) (.ofNat 0)
      | .branch al ar, .ofNat (rn + 1) => f (.branch al ar) (.ofNat (rn + 1))
      | .branch al ar, .negSucc rn => f (.branch al ar) (.negSucc rn)) = f t z := by
  cases t <;> (cases z with | ofNat n => cases n <;> rfl | negSucc _ => rfl)

lemma evalReal_addTermsTrie (d : Nat) (w : Int) (terms : List (Nat × Int))
    (acc : IntTrie) (X : Nat → ℝ) (hDom : ∀ p ∈ terms, p.1 < 2 ^ d) :
    IntTrie.evalReal d (addTermsTrie d w terms acc) X =
      IntTrie.evalReal d acc X + (w : ℝ) * evalTermsReal terms X := by
  induction terms generalizing acc with
  | nil => simp [addTermsTrie, evalTermsReal]
  | cons p rest ih =>
    rcases p with ⟨j, cf⟩
    dsimp [addTermsTrie, evalTermsReal]
    rw [match_intTrie_id (IntTrie.addVal d acc j (w * cf)) (fun t => addTermsTrie d w rest t),
      ih _ (fun q hq => hDom q (List.mem_cons_of_mem _ hq)),
      IntTrie.evalReal_addVal d acc j (w * cf) X (hDom (j, cf) List.mem_cons_self)]
    push_cast; ring

lemma evalMcRow_valid (d : Nat) (scale : Int) (loTr hiTr : IntTrie) (X : Nat → ℝ)
    (hBox : BoxHolds d loTr hiTr X) (nd : Option MulNode)
    (hNd : MulNodeValid d scale X nd) (mode : Nat) :
    BaseRowValid d X (evalMcRow d scale loTr hiTr nd mode) := by
  cases nd with
  | none => exact ⟨by simp [evalMcRow], by simp [evalMcRow, evalTermsReal]⟩
  | some m =>
    obtain ⟨hZ, hA, hB, hProd⟩ := hNd
    have hBoxA := hBox m.leftIdx hA
    have hBoxB := hBox m.rightIdx hB
    dsimp [evalMcRow]
    cases Nat.beq mode 0 <;> (try cases Nat.beq mode 1) <;> (try cases Nat.beq mode 2) <;>
      { refine ⟨?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        · dsimp [evalTermsReal]
          push_cast
          nlinarith [hProd, hBoxA.1, hBoxA.2, hBoxB.1, hBoxB.2] }

lemma accumComb_sound (d : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) (loTr hiTr : IntTrie) (X : Nat → ℝ)
    (hBase : BinTrie.AllHold (BaseRowValid d X) baseTr)
    (hMul : BinTrie.AllHold (MulNodeValid d scale X) mulTr)
    (hBox : BoxHolds d loTr hiTr X)
    (comb : List (Nat × Nat)) (acc : IntTrie) (rhsAcc : Int)
    (hInit : IntTrie.evalReal d acc X ≤ (rhsAcc : ℝ))
    {accOut : IntTrie} {rhsOut : Int}
    (hRun : accumComb d scale baseTr mulTr loTr hiTr comb acc rhsAcc = some (accOut, rhsOut)) :
    IntTrie.evalReal d accOut X ≤ (rhsOut : ℝ) := by
  induction comb generalizing acc rhsAcc with
  | nil =>
    simp only [accumComb, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, rfl⟩
    exact hInit
  | cons pair es ih =>
    rcases pair with ⟨code, wNat⟩
    cases wNat with
    | zero => simp [accumComb] at hRun
    | succ wm =>
      have hUnf : accumComb d scale baseTr mulTr loTr hiTr ((code, wm + 1) :: es) acc rhsAcc =
          let row := match Nat.beq (code % 2) 0 with
            | true => BinTrie.getD (BaseRow.mk [] 0) d baseTr (code / 2)
            | false => evalMcRow d scale loTr hiTr
                (BinTrie.getD none d mulTr ((code / 2) / 4)) ((code / 2) % 4)
          accumComb d scale baseTr mulTr loTr hiTr es
            (addTermsTrie d (Int.ofNat (wm + 1)) row.terms acc)
            (rhsAcc + Int.ofNat (wm + 1) * row.rhs) := by
        conv_lhs => unfold accumComb
        exact match_acc_rhs_id _ _ (fun a r => accumComb d scale baseTr mulTr loTr hiTr es a r)
      rw [hUnf] at hRun
      have hwPos : (0 : ℝ) ≤ (Int.ofNat (wm + 1) : ℝ) := by simp only [Int.ofNat_eq_natCast]; positivity
      have hRowValid : BaseRowValid d X
          (match Nat.beq (code % 2) 0 with
            | true => BinTrie.getD (BaseRow.mk [] 0) d baseTr (code / 2)
            | false =>
                evalMcRow d scale loTr hiTr (BinTrie.getD none d mulTr ((code / 2) / 4))
                  ((code / 2) % 4)) := by
        cases Nat.beq (code % 2) 0
        · exact evalMcRow_valid d scale loTr hiTr X hBox _
            (BinTrie.getD_holds none trivial d mulTr hMul _) _
        · exact BinTrie.getD_holds (BaseRow.mk [] 0)
            ⟨by simp, by simp [evalTermsReal]⟩ d baseTr hBase _
      refine ih _ _ ?_ hRun
      rw [evalReal_addTermsTrie d (Int.ofNat (wm + 1)) _ acc X hRowValid.1]
      push_cast
      nlinarith [hInit, hRowValid.2, hwPos]

private lemma tighten_hi_box_preserved (d : Nat) {loTr hiTr : IntTrie} {X : Nat → ℝ}
    {target : Nat} {newHi : Int} (hT : target < 2 ^ d)
    (hBox : BoxHolds d loTr hiTr X) (hXtLe : X target ≤ (newHi : ℝ)) :
    BoxHolds d loTr
      (match intLt newHi (IntTrie.getVal d hiTr target) with
        | true => IntTrie.force d (IntTrie.setVal d hiTr target newHi)
        | false => hiTr) X := by
  cases intLt newHi (IntTrie.getVal d hiTr target)
  · exact hBox
  · intro j hj
    rw [IntTrie.getVal_force, IntTrie.getVal_setVal d hiTr target j newHi hT hj]
    by_cases hjt : j = target
    · subst hjt; exact ⟨(hBox j hj).1, by simpa using hXtLe⟩
    · simp [hjt, (hBox j hj).1, (hBox j hj).2]

private lemma tighten_lo_box_preserved (d : Nat) {loTr hiTr : IntTrie} {X : Nat → ℝ}
    {target : Nat} {newLo : Int} (hT : target < 2 ^ d)
    (hBox : BoxHolds d loTr hiTr X) (hXtGe : (newLo : ℝ) ≤ X target) :
    BoxHolds d
      (match intLt (IntTrie.getVal d loTr target) newLo with
        | true => IntTrie.force d (IntTrie.setVal d loTr target newLo)
        | false => loTr) hiTr X := by
  cases intLt (IntTrie.getVal d loTr target) newLo
  · exact hBox
  · intro j hj
    rw [IntTrie.getVal_force, IntTrie.getVal_setVal d loTr target j newLo hT hj]
    by_cases hjt : j = target
    · subst hjt; exact ⟨by simpa using hXtGe, (hBox j hj).2⟩
    · simp [hjt, (hBox j hj).1, (hBox j hj).2]

theorem execTighten_sound (d : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) (X : Nat → ℝ)
    (hBase : BinTrie.AllHold (BaseRowValid d X) baseTr)
    (hMul : BinTrie.AllHold (MulNodeValid d scale X) mulTr)
    (loTr hiTr : IntTrie) (steps : List FastStep) {loOut hiOut : IntTrie}
    (hBox : BoxHolds d loTr hiTr X)
    (hOk : execTighten d (2 ^ d) scale baseTr mulTr loTr hiTr steps = some (loOut, hiOut)) :
    BoxHolds d loOut hiOut X := by
  induction steps generalizing loTr hiTr with
  | nil =>
    simp only [execTighten, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    exact hBox
  | cons step rest ih =>
    cases step with
    | refute _ => simp [execTighten] at hOk
    | tightenHi target newHi comb =>
      dsimp [execTighten] at hOk
      cases hBle : Nat.ble (target + 1) (2 ^ d)
      · rw [hBle] at hOk; nomatch hOk
      · rw [hBle] at hOk
        have hT : target < 2 ^ d := by have := Nat.ble_eq.mp hBle; omega
        cases hAcc : accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
        | none => rw [hAcc] at hOk; nomatch hOk
        | some pair =>
          rcases pair with ⟨acc, rhsAcc⟩
          rw [hAcc] at hOk; dsimp only at hOk
          cases hCond : (intPos (IntTrie.getVal d acc target) &&
              intLe (rhsAcc - IntTrie.resLower d acc loTr hiTr (some target))
                (IntTrie.getVal d acc target * newHi))
          · rw [hCond] at hOk; nomatch hOk
          · rw [hCond] at hOk; dsimp only at hOk
            rw [match_intTrie_id _ (fun t => execTighten d (2 ^ d) scale baseTr mulTr loTr t rest)] at hOk
            rcases Bool.and_eq_true_iff.mp hCond with ⟨hP, hL⟩
            have hUpper := accumComb_sound d scale baseTr mulTr loTr hiTr X hBase hMul hBox
              comb .zero 0 (by simp [IntTrie.evalReal]) hAcc
            have hLower := IntTrie.resLower_some_le d acc loTr hiTr target X hT hBox
            have hcPos : 0 < (IntTrie.getVal d acc target : ℝ) := by
              exact_mod_cast intPos_iff.mp hP
            have hBnd : (rhsAcc : ℝ) - (IntTrie.resLower d acc loTr hiTr (some target) : ℝ) ≤
                (IntTrie.getVal d acc target : ℝ) * (newHi : ℝ) := by
              exact_mod_cast intLe_iff.mp hL
            exact ih loTr _ (tighten_hi_box_preserved d hT hBox (by nlinarith)) hOk
    | tightenLo target newLo comb =>
      dsimp [execTighten] at hOk
      cases hBle : Nat.ble (target + 1) (2 ^ d)
      · rw [hBle] at hOk; nomatch hOk
      · rw [hBle] at hOk
        have hT : target < 2 ^ d := by have := Nat.ble_eq.mp hBle; omega
        cases hAcc : accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
        | none => rw [hAcc] at hOk; nomatch hOk
        | some pair =>
          rcases pair with ⟨acc, rhsAcc⟩
          rw [hAcc] at hOk; dsimp only at hOk
          cases hCond : (intNeg (IntTrie.getVal d acc target) &&
              intLe (rhsAcc - IntTrie.resLower d acc loTr hiTr (some target))
                (IntTrie.getVal d acc target * newLo))
          · rw [hCond] at hOk; nomatch hOk
          · rw [hCond] at hOk; dsimp only at hOk
            rw [match_intTrie_id _ (fun t => execTighten d (2 ^ d) scale baseTr mulTr t hiTr rest)] at hOk
            rcases Bool.and_eq_true_iff.mp hCond with ⟨hN, hL⟩
            have hUpper := accumComb_sound d scale baseTr mulTr loTr hiTr X hBase hMul hBox
              comb .zero 0 (by simp [IntTrie.evalReal]) hAcc
            have hLower := IntTrie.resLower_some_le d acc loTr hiTr target X hT hBox
            have hcNeg : (IntTrie.getVal d acc target : ℝ) < 0 := by
              exact_mod_cast intNeg_iff.mp hN
            have hBnd : (rhsAcc : ℝ) - (IntTrie.resLower d acc loTr hiTr (some target) : ℝ) ≤
                (IntTrie.getVal d acc target : ℝ) * (newLo : ℝ) := by
              exact_mod_cast intLe_iff.mp hL
            exact ih _ hiTr (tighten_lo_box_preserved d hT hBox (by nlinarith)) hOk

theorem runSteps_sound (d : Nat) (scale : Int) (baseTr : BinTrie BaseRow)
    (mulTr : BinTrie (Option MulNode)) (X : Nat → ℝ)
    (hBase : BinTrie.AllHold (BaseRowValid d X) baseTr)
    (hMul : BinTrie.AllHold (MulNodeValid d scale X) mulTr)
    (loTr hiTr : IntTrie) (steps : List FastStep)
    (hBox : BoxHolds d loTr hiTr X)
    (hOk : runSteps d (2 ^ d) scale baseTr mulTr loTr hiTr steps = true) : False := by
  induction steps generalizing loTr hiTr with
  | nil => simp [runSteps] at hOk
  | cons step rest ih =>
    cases step with
    | refute comb =>
      dsimp [runSteps] at hOk
      cases hAcc : accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
      | none => rw [hAcc] at hOk; nomatch hOk
      | some pair =>
        rcases pair with ⟨acc, rhsAcc⟩
        rw [hAcc] at hOk; dsimp only at hOk
        have hUpper := accumComb_sound d scale baseTr mulTr loTr hiTr X hBase hMul hBox
          comb .zero 0 (by simp [IntTrie.evalReal]) hAcc
        have hLower := IntTrie.resLower_none_le d acc loTr hiTr X hBox
        have hStrict : (rhsAcc : ℝ) < (IntTrie.resLower d acc loTr hiTr none : ℝ) := by
          exact_mod_cast intLt_iff.mp hOk
        linarith
    | tightenHi target newHi comb =>
      dsimp [runSteps] at hOk
      cases hBle : Nat.ble (target + 1) (2 ^ d)
      · rw [hBle] at hOk; nomatch hOk
      · rw [hBle] at hOk
        have hT : target < 2 ^ d := by have := Nat.ble_eq.mp hBle; omega
        cases hAcc : accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
        | none => rw [hAcc] at hOk; nomatch hOk
        | some pair =>
          rcases pair with ⟨acc, rhsAcc⟩
          rw [hAcc] at hOk; dsimp only at hOk
          cases hCond : (intPos (IntTrie.getVal d acc target) &&
              intLe (rhsAcc - IntTrie.resLower d acc loTr hiTr (some target))
                (IntTrie.getVal d acc target * newHi))
          · rw [hCond] at hOk; nomatch hOk
          · rw [hCond] at hOk; dsimp only at hOk
            rw [match_intTrie_id _ (fun t => runSteps d (2 ^ d) scale baseTr mulTr loTr t rest)] at hOk
            rcases Bool.and_eq_true_iff.mp hCond with ⟨hP, hL⟩
            have hUpper := accumComb_sound d scale baseTr mulTr loTr hiTr X hBase hMul hBox
              comb .zero 0 (by simp [IntTrie.evalReal]) hAcc
            have hLower := IntTrie.resLower_some_le d acc loTr hiTr target X hT hBox
            have hcPos : 0 < (IntTrie.getVal d acc target : ℝ) := by
              exact_mod_cast intPos_iff.mp hP
            have hBnd : (rhsAcc : ℝ) - (IntTrie.resLower d acc loTr hiTr (some target) : ℝ) ≤
                (IntTrie.getVal d acc target : ℝ) * (newHi : ℝ) := by
              exact_mod_cast intLe_iff.mp hL
            exact ih loTr _ (tighten_hi_box_preserved d hT hBox (by nlinarith)) hOk
    | tightenLo target newLo comb =>
      dsimp [runSteps] at hOk
      cases hBle : Nat.ble (target + 1) (2 ^ d)
      · rw [hBle] at hOk; nomatch hOk
      · rw [hBle] at hOk
        have hT : target < 2 ^ d := by have := Nat.ble_eq.mp hBle; omega
        cases hAcc : accumComb d scale baseTr mulTr loTr hiTr comb .zero 0 with
        | none => rw [hAcc] at hOk; nomatch hOk
        | some pair =>
          rcases pair with ⟨acc, rhsAcc⟩
          rw [hAcc] at hOk; dsimp only at hOk
          cases hCond : (intNeg (IntTrie.getVal d acc target) &&
              intLe (rhsAcc - IntTrie.resLower d acc loTr hiTr (some target))
                (IntTrie.getVal d acc target * newLo))
          · rw [hCond] at hOk; nomatch hOk
          · rw [hCond] at hOk; dsimp only at hOk
            rw [match_intTrie_id _ (fun t => runSteps d (2 ^ d) scale baseTr mulTr t hiTr rest)] at hOk
            rcases Bool.and_eq_true_iff.mp hCond with ⟨hN, hL⟩
            have hUpper := accumComb_sound d scale baseTr mulTr loTr hiTr X hBase hMul hBox
              comb .zero 0 (by simp [IntTrie.evalReal]) hAcc
            have hLower := IntTrie.resLower_some_le d acc loTr hiTr target X hT hBox
            have hcNeg : (IntTrie.getVal d acc target : ℝ) < 0 := by
              exact_mod_cast intNeg_iff.mp hN
            have hBnd : (rhsAcc : ℝ) - (IntTrie.resLower d acc loTr hiTr (some target) : ℝ) ≤
                (IntTrie.getVal d acc target : ℝ) * (newLo : ℝ) := by
              exact_mod_cast intLe_iff.mp hL
            exact ih _ hiTr (tighten_lo_box_preserved d hT hBox (by nlinarith)) hOk


/-! ## Section 2: General `PolarPool` Minor Bounds, Hub Support, and `0 ↔ 2` Symmetry -/

lemma scaled_mul_box {a b : ℝ}
    (ha : ((-65536 : Int) : ℝ) ≤ 65536 * a ∧ 65536 * a ≤ ((65536 : Int) : ℝ))
    (hb : ((-65536 : Int) : ℝ) ≤ 65536 * b ∧ 65536 * b ≤ ((65536 : Int) : ℝ)) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (a * b) ∧ 65536 * (a * b) ≤ ((65536 : Int) : ℝ) := by
  have haOne : -1 ≤ a ∧ a ≤ 1 := ⟨by push_cast at ha; linarith, by push_cast at ha; linarith⟩
  have hbOne : -1 ≤ b ∧ b ≤ 1 := ⟨by push_cast at hb; linarith, by push_cast at hb; linarith⟩
  have hAbs : |a * b| ≤ 1 := by
    rw [abs_mul]
    calc |a| * |b| ≤ 1 * 1 :=
          mul_le_mul (abs_le.mpr haOne) (abs_le.mpr hbOne) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hPair := abs_le.mp hAbs
  refine ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma scaled_abs_le_one {v : ℝ} (hv : |v| ≤ 1) :
    ((-65536 : Int) : ℝ) ≤ 65536 * v ∧ 65536 * v ≤ ((65536 : Int) : ℝ) := by
  have hp := abs_le.mp hv
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma scaled_unit_box {v : ℝ} (hLo : 0 ≤ v) (hHi : v ≤ 1) :
    ((0 : Int) : ℝ) ≤ 65536 * v ∧ 65536 * v ≤ ((65536 : Int) : ℝ) :=
  ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma obbt_polar_coord_abs_le_one
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hw : w ∈ PolarPool) (r : Fin 4) :
    |w r| ≤ 1 := by
  have hB := hPolar w hw (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2
  have hEq : (∑ k : Fin 4, w k * (c r k - (c r - stdBasis r) k)) = w r := by
    fin_cases r <;>
      simp [Pi.sub_apply, stdBasis]
  rwa [hEq] at hB

lemma polar_hub_chord_properties
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {w : Fin 4 → ℝ} (hw : w ∈ PolarPool) {j : Fin 4}
    (hEq : (∑ r : Fin 4, w r * (c 3 r - c j r)) = 1) :
    (∀ pt ∈ PointPool, (∑ r : Fin 4, w r * (pt r - c 3 r)) ≤ 0) ∧
    (∀ pt ∈ PointPool, (∑ r : Fin 4, w r * (c j r - pt r)) ≤ 0) ∧
    0 ≤ w 3 ∧
    0 ≤ -w j := by
  have hSup : ∀ pt ∈ PointPool, (∑ r : Fin 4, w r * (pt r - c 3 r)) ≤ 0 := by
    intro pt hpt
    have hB := (abs_le.mp (hPolar w hw pt hpt (c j) (hChords j).1)).2
    have hId : (∑ r : Fin 4, w r * (pt r - c 3 r)) =
        (∑ r : Fin 4, w r * (pt r - c j r)) - (∑ r : Fin 4, w r * (c 3 r - c j r)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  have hMin : ∀ pt ∈ PointPool, (∑ r : Fin 4, w r * (c j r - pt r)) ≤ 0 := by
    intro pt hpt
    have hB := (abs_le.mp (hPolar w hw (c 3) (hChords 3).1 pt hpt)).2
    have hId : (∑ r : Fin 4, w r * (c j r - pt r)) =
        (∑ r : Fin 4, w r * (c 3 r - pt r)) - (∑ r : Fin 4, w r * (c 3 r - c j r)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  have hwThree : 0 ≤ w 3 := by
    have hAt := hSup (c 3 - stdBasis 3) (hChords 3).2
    have hId : (∑ r : Fin 4, w r * ((c 3 - stdBasis 3) r - c 3 r)) = -w 3 := by
      simp [Pi.sub_apply, stdBasis]
    linarith
  have hwJ : 0 ≤ -w j := by
    have hAt := hMin (c j - stdBasis j) (hChords j).2
    have hId : (∑ r : Fin 4, w r * (c j r - (c j - stdBasis j) r)) = w j := by
      fin_cases j <;>
        simp [Pi.sub_apply, stdBasis]
    linarith
  exact ⟨hSup, hMin, hwThree, hwJ⟩

lemma polar_two_minor_bounds
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {vA vB : Fin 4 → ℝ} (hvA : vA ∈ PolarPool) (hvB : vB ∈ PolarPool) :
    |vA 0 * vB 1 - vA 1 * vB 0| ≤ 1 ∧
    |vA 0 * vB 2 - vA 2 * vB 0| ≤ 1 ∧
    |vA 0 * vB 3 - vA 3 * vB 0| ≤ 1 ∧
    |vA 1 * vB 2 - vA 2 * vB 1| ≤ 1 ∧
    |vA 1 * vB 3 - vA 3 * vB 1| ≤ 1 ∧
    |vA 2 * vB 3 - vA 3 * vB 2| ≤ 1 := by
  have mkMem (p q : Fin 4) : ∀ r : Fin 4, (![vA, vB, stdBasis p, stdBasis q] : Fin 4 → _) r ∈ PolarPool := by
    intro r; fin_cases r <;> simp [hvA, hvB, hBasis]
  have hZO := hMaxDet ![vA, vB, stdBasis 2, stdBasis 3] (mkMem 2 3)
  have hZT := hMaxDet ![vA, vB, stdBasis 1, stdBasis 3] (mkMem 1 3)
  have hZTh := hMaxDet ![vA, vB, stdBasis 1, stdBasis 2] (mkMem 1 2)
  have hOT := hMaxDet ![vA, vB, stdBasis 0, stdBasis 3] (mkMem 0 3)
  have hOTh := hMaxDet ![vA, vB, stdBasis 0, stdBasis 2] (mkMem 0 2)
  have hTTh := hMaxDet ![vA, vB, stdBasis 0, stdBasis 1] (mkMem 0 1)
  have eZO : (Matrix.of ![vA, vB, stdBasis 2, stdBasis 3]).det = vA 0 * vB 1 - vA 1 * vB 0 := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  have eZT : (Matrix.of ![vA, vB, stdBasis 1, stdBasis 3]).det = -(vA 0 * vB 2 - vA 2 * vB 0) := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  have eZTh : (Matrix.of ![vA, vB, stdBasis 1, stdBasis 2]).det = vA 0 * vB 3 - vA 3 * vB 0 := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  have eOT : (Matrix.of ![vA, vB, stdBasis 0, stdBasis 3]).det = vA 1 * vB 2 - vA 2 * vB 1 := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  have eOTh : (Matrix.of ![vA, vB, stdBasis 0, stdBasis 2]).det = -(vA 1 * vB 3 - vA 3 * vB 1) := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  have eTTh : (Matrix.of ![vA, vB, stdBasis 0, stdBasis 1]).det = vA 2 * vB 3 - vA 3 * vB 2 := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis]; norm_num; try ring
  rw [eZO] at hZO
  rw [eZT, abs_neg] at hZT
  rw [eZTh] at hZTh
  rw [eOT] at hOT
  rw [eOTh, abs_neg] at hOTh
  rw [eTTh] at hTTh
  exact ⟨hZO, hZT, hZTh, hOT, hOTh, hTTh⟩

def minorThreeExpr (cA cB cC : Fin 4) (vA vB vC : Fin 4 → ℝ) : ℝ :=
  vA cA * (vB cB * vC cC - vB cC * vC cB) -
  vA cB * (vB cA * vC cC - vB cC * vC cA) +
  vA cC * (vB cA * vC cB - vB cB * vC cA)

lemma polar_three_minor_bounds
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {vA vB vC : Fin 4 → ℝ} (hvA : vA ∈ PolarPool) (hvB : vB ∈ PolarPool) (hvC : vC ∈ PolarPool) :
    |minorThreeExpr 1 2 3 vA vB vC| ≤ 1 ∧
    |minorThreeExpr 0 2 3 vA vB vC| ≤ 1 ∧
    |minorThreeExpr 0 1 3 vA vB vC| ≤ 1 ∧
    |minorThreeExpr 0 1 2 vA vB vC| ≤ 1 := by
  have mkMem (p : Fin 4) : ∀ r : Fin 4, (![vA, vB, vC, stdBasis p] : Fin 4 → _) r ∈ PolarPool := by
    intro r; fin_cases r <;> simp [hvA, hvB, hvC, hBasis]
  have hZ := hMaxDet ![vA, vB, vC, stdBasis 0] (mkMem 0)
  have hO := hMaxDet ![vA, vB, vC, stdBasis 1] (mkMem 1)
  have hT := hMaxDet ![vA, vB, vC, stdBasis 2] (mkMem 2)
  have hTh := hMaxDet ![vA, vB, vC, stdBasis 3] (mkMem 3)
  have eZ : (Matrix.of ![vA, vB, vC, stdBasis 0]).det = -minorThreeExpr 1 2 3 vA vB vC := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis, minorThreeExpr]; norm_num; try ring
  have eO : (Matrix.of ![vA, vB, vC, stdBasis 1]).det = minorThreeExpr 0 2 3 vA vB vC := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis, minorThreeExpr]; norm_num; try ring
  have eT : (Matrix.of ![vA, vB, vC, stdBasis 2]).det = -minorThreeExpr 0 1 3 vA vB vC := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis, minorThreeExpr]; norm_num; try ring
  have eTh : (Matrix.of ![vA, vB, vC, stdBasis 3]).det = minorThreeExpr 0 1 2 vA vB vC := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, stdBasis, minorThreeExpr]; norm_num; try ring
  rw [eZ, abs_neg] at hZ
  rw [eO] at hO
  rw [eT, abs_neg] at hT
  rw [eTh] at hTh
  exact ⟨hZ, hO, hT, hTh⟩

lemma polar_four_det_bound
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    {wA wB wC u : Fin 4 → ℝ}
    (hA : wA ∈ PolarPool) (hB : wB ∈ PolarPool) (hC : wC ∈ PolarPool) (hU : u ∈ PolarPool) :
    |-u 0 * minorThreeExpr 1 2 3 wA wB wC + u 1 * minorThreeExpr 0 2 3 wA wB wC -
      u 2 * minorThreeExpr 0 1 3 wA wB wC + u 3 * minorThreeExpr 0 1 2 wA wB wC| ≤ 1 := by
  have hDet := hMaxDet ![wA, wB, wC, u] (fun r => by fin_cases r <;> simp [hA, hB, hC, hU])
  have hEq : (Matrix.of ![wA, wB, wC, u]).det =
      -u 0 * minorThreeExpr 1 2 3 wA wB wC + u 1 * minorThreeExpr 0 2 3 wA wB wC -
       u 2 * minorThreeExpr 0 1 3 wA wB wC + u 3 * minorThreeExpr 0 1 2 wA wB wC := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, minorThreeExpr]; norm_num; try ring
  rwa [hEq] at hDet

lemma contactQuarterDir_swap_zero_two_diagFaceUpperThree
    (c : Fin 4 → (Fin 4 → ℝ)) (r : Fin 4) :
    contactQuarterDir (permutedContactMatrix (Equiv.swap (0 : Fin 4) 2) c)
      diagFaceUpperThreeIndex r =
      coordPermLinearEquiv (Equiv.swap (0 : Fin 4) 2)
        (contactQuarterDir c diagFaceUpperThreeIndex) r := by
  fin_cases r <;>
    { simp only [contactQuarterDir, diagFaceUpperThreeIndex, symmetricQuarterBox,
        permutedContactMatrix, coordPermLinearEquiv_apply, fin88ToIndex_indexToFin88,
        Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
        cyclicOffset, endPtSeg, stdBasis, Equiv.swap_apply_def, ↓reduceIte]
      norm_num
      ring }

/-- Extracts the `8`-vector subsystem `(wA, wB, wC, u, yMin)` at tip `3` and
`diagFaceUpperThreeIndex` from `HasSubcaseTwoBPolarCertificate c`, applying the `0 ↔ 2`
coordinate-swap symmetry when `u 2 < u 0` so that `u 0 ≤ u 2` holds WLOG. -/
lemma extract_wlog_hub_subsystem {c : Fin 4 → (Fin 4 → ℝ)}
    (hCert : HasSubcaseTwoBPolarCertificate c) :
    ∃ (c' : Fin 4 → (Fin 4 → ℝ)) (PointPool PolarPool : Set (Fin 4 → ℝ))
      (wA wB wC u yMin : Fin 4 → ℝ),
      (c' = c ∨ c' = permutedContactMatrix (Equiv.swap (0 : Fin 4) 2) c) ∧
      (∀ j : Fin 4, c' j j = 1) ∧
      (∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
      (∀ k : Fin 4, c' k ∈ PointPool ∧ c' k - stdBasis k ∈ PointPool) ∧
      (∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
        |∑ k : Fin 4, w k * (x k - y k)| ≤ 1) ∧
      (∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
        |(Matrix.of wTuple).det| ≤ 1) ∧
      (∀ k : Fin 4, stdBasis k ∈ PolarPool) ∧
      (∀ i j : Fin 4, i ≠ j →
        ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c' i k - c' j k)) = 1) ∧
      wA ∈ PolarPool ∧ wB ∈ PolarPool ∧ wC ∈ PolarPool ∧ u ∈ PolarPool ∧ yMin ∈ PointPool ∧
      (∑ k : Fin 4, wA k * (c' 3 k - c' 0 k)) = 1 ∧
      (∑ k : Fin 4, wB k * (c' 3 k - c' 1 k)) = 1 ∧
      (∑ k : Fin 4, wC k * (c' 3 k - c' 2 k)) = 1 ∧
      (∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c' 3 k) ∧
      0 ≤ (∑ k : Fin 4, u k * contactQuarterDir c' diagFaceUpperThreeIndex k) ∧
      (∑ k : Fin 4, u k * (c' 3 k - yMin k)) = 1 ∧
      u 0 ≤ u 2 := by
  obtain ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩ := hCert
  obtain ⟨wA, hwAMem, hwAEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wB, hwBMem, hwBEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wC, hwCMem, hwCEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨u, huMem, yMin, hyMem, huSup, huDir, huWid⟩ := hBlocks 3 diagFaceUpperThreeIndex
  by_cases hLe : u 0 ≤ u 2
  · exact ⟨c, PointPool, PolarPool, wA, wB, wC, u, yMin, Or.inl rfl, hcTop, hCube, hChords,
      hPolar, hMaxDet, hBasis, hPairs, hwAMem, hwBMem, hwCMem, huMem, hyMem, hwAEq, hwBEq, hwCEq,
      huSup, huDir, huWid, hLe⟩
  · let τ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
    have hτThree : τ 3 = 3 := by decide
    have hτZero : τ 0 = 2 := by decide
    have hτOne : τ 1 = 1 := by decide
    have hτTwo : τ 2 = 0 := by decide
    refine ⟨permutedContactMatrix τ c,
      coordPermLinearEquiv τ '' PointPool,
      coordPermLinearEquiv τ '' PolarPool,
      coordPermLinearEquiv τ wC,
      coordPermLinearEquiv τ wB,
      coordPermLinearEquiv τ wA,
      coordPermLinearEquiv τ u,
      coordPermLinearEquiv τ yMin,
      Or.inr rfl,
      fun j => hcTop (τ j),
      ?_, ?_, ?_, ?_, ?_, ?_,
      Set.mem_image_of_mem _ hwCMem,
      Set.mem_image_of_mem _ hwBMem,
      Set.mem_image_of_mem _ hwAMem,
      Set.mem_image_of_mem _ huMem,
      Set.mem_image_of_mem _ hyMem,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ k; exact hCube x hx (τ k)
    · intro k
      refine ⟨⟨c (τ k), (hChords (τ k)).1, rfl⟩, ⟨c (τ k) - stdBasis (τ k), (hChords (τ k)).2, ?_⟩⟩
      ext r
      have hb := congr_fun (coordPerm_stdBasis τ k) r
      simp only [Pi.sub_apply, coordPermLinearEquiv_apply, permutedContactMatrix] at hb ⊢
      linarith
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hEq : (∑ k : Fin 4, coordPermLinearEquiv τ w k *
          (coordPermLinearEquiv τ x k - coordPermLinearEquiv τ y k)) =
          ∑ k : Fin 4, w k * (x k - y k) := by
        simpa using sum_mul_coordPerm τ w (fun k => x k - y k)
      rw [hEq]; exact hPolar w hw x hx y hy
    · intro wTuple hwTuple
      choose wOrig hwOrigMem hwOrigEq using hwTuple
      have hMat : wTuple = fun r => coordPermLinearEquiv τ (wOrig r) := by
        ext r k; rw [← hwOrigEq r]
      rw [hMat, abs_det_coordPerm]
      exact hMaxDet wOrig hwOrigMem
    · intro k; exact ⟨stdBasis (τ k), hBasis (τ k), coordPerm_stdBasis τ k⟩
    · intro i j hij
      obtain ⟨w, hwMem, hwEq⟩ := hPairs (τ i) (τ j) (fun h => hij (τ.injective h))
      refine ⟨coordPermLinearEquiv τ w, Set.mem_image_of_mem _ hwMem, ?_⟩
      have hS := sum_mul_coordPerm τ w (fun k => c (τ i) k - c (τ j) k)
      simpa [permutedContactMatrix] using hS.trans hwEq
    · have hS := sum_mul_coordPerm τ wC (fun k => c 3 k - c 2 k)
      simpa [permutedContactMatrix, hτThree, hτZero] using hS.trans hwCEq
    · have hS := sum_mul_coordPerm τ wB (fun k => c 3 k - c 1 k)
      simpa [permutedContactMatrix, hτThree, hτOne] using hS.trans hwBEq
    · have hS := sum_mul_coordPerm τ wA (fun k => c 3 k - c 0 k)
      simpa [permutedContactMatrix, hτThree, hτTwo] using hS.trans hwAEq
    · rintro _ ⟨y, hy, rfl⟩
      rw [sum_mul_coordPerm τ u y]
      have hR : (∑ k : Fin 4, coordPermLinearEquiv τ u k * permutedContactMatrix τ c 3 k) =
          ∑ k : Fin 4, u k * c 3 k := by
        simpa [permutedContactMatrix, hτThree] using sum_mul_coordPerm τ u (c 3)
      rw [hR]; exact huSup y hy
    · have hDirEq : (∑ k : Fin 4, coordPermLinearEquiv τ u k *
          contactQuarterDir (permutedContactMatrix τ c) diagFaceUpperThreeIndex k) =
          ∑ k : Fin 4, u k * contactQuarterDir c diagFaceUpperThreeIndex k := by
        dsimp only [τ]
        simp_rw [contactQuarterDir_swap_zero_two_diagFaceUpperThree]
        exact sum_mul_coordPerm τ u (contactQuarterDir c diagFaceUpperThreeIndex)
      rwa [hDirEq]
    · have hW := sum_mul_coordPerm τ u (fun k => c 3 k - yMin k)
      simpa [permutedContactMatrix, hτThree] using hW.trans huWid
    · simp only [coordPermLinearEquiv_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith

def chordEndpoint (c : Fin 4 → (Fin 4 → ℝ)) (isBase : Bool) (idx : Fin 4) : Fin 4 → ℝ :=
  if isBase then c idx - stdBasis idx else c idx

lemma chordEndpoint_mem {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (isBase : Bool) (idx : Fin 4) :
    chordEndpoint c isBase idx ∈ PointPool := by
  cases isBase <;> simp [chordEndpoint, (hChords idx).1, (hChords idx).2]

lemma ball_single_endpoint_err
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1) (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    {v : Fin 4 → ℝ} (hv : ∀ r : Fin 4, |v r| ≤ 1)
    (isBase : Bool) (idx : Fin 4) :
    |∑ r : Fin 4, v r * (chordEndpoint c isBase idx r - chordEndpoint cRef isBase idx r)| ≤
      3 * δ := by
  have hDiffEq : ∀ r : Fin 4,
      chordEndpoint c isBase idx r - chordEndpoint cRef isBase idx r = c idx r - cRef idx r := by
    intro r; cases isBase; rfl; { dsimp [chordEndpoint]; ring }
  simp_rw [hDiffEq]
  have hTerm : ∀ r : Fin 4, |v r * (c idx r - cRef idx r)| ≤ if r = idx then 0 else δ := by
    intro r
    by_cases hr : r = idx
    · subst hr; simp [hcTop, hRefTop]
    · simp only [hr, ↓reduceIte]
      rw [abs_mul]
      calc |v r| * |c idx r - cRef idx r| ≤ 1 * δ :=
            mul_le_mul (hv r) (le_of_lt (hBall idx r hr)) (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ
  calc |∑ r : Fin 4, v r * (c idx r - cRef idx r)|
      ≤ ∑ r : Fin 4, |v r * (c idx r - cRef idx r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin 4, (if r = idx then 0 else δ) := Finset.sum_le_sum (fun r _ => hTerm r)
    _ = 3 * δ := by fin_cases idx <;> { norm_num [Fin.sum_univ_four]; ring }

lemma ball_pair_endpoint_err
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1) (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    {v : Fin 4 → ℝ} (hv : ∀ r : Fin 4, |v r| ≤ 1)
    (isBase : Bool) (idx j : Fin 4) :
    |∑ r : Fin 4, v r * ((chordEndpoint c isBase idx r - c j r) -
        (chordEndpoint cRef isBase idx r - cRef j r))| ≤ 6 * δ := by
  have hDiffEq : ∀ r : Fin 4,
      (chordEndpoint c isBase idx r - c j r) - (chordEndpoint cRef isBase idx r - cRef j r) =
        (c idx r - cRef idx r) - (c j r - cRef j r) := by
    intro r; cases isBase <;> { dsimp [chordEndpoint]; ring }
  simp_rw [hDiffEq]
  by_cases hij : idx = j
  · subst hij; simp; linarith
  · have hEnt : ∀ p r : Fin 4, |c p r - cRef p r| ≤ if r = p then 0 else δ := by
      intro p r
      by_cases hr : r = p
      · subst hr; simp [hcTop, hRefTop]
      · simp [hr, le_of_lt (hBall p r hr)]
    have hTerm : ∀ r : Fin 4,
        |v r * ((c idx r - cRef idx r) - (c j r - cRef j r))| ≤
          (if r = idx then 0 else δ) + (if r = j then 0 else δ) := by
      intro r
      rw [abs_mul]
      have hSub : |(c idx r - cRef idx r) - (c j r - cRef j r)| ≤
          (if r = idx then 0 else δ) + (if r = j then 0 else δ) := by
        calc |(c idx r - cRef idx r) - (c j r - cRef j r)|
            ≤ |c idx r - cRef idx r| + |c j r - cRef j r| := abs_sub _ _
          _ ≤ _ := add_le_add (hEnt idx r) (hEnt j r)
      have hNn : 0 ≤ (if r = idx then 0 else δ) + (if r = j then 0 else δ) := by
        split_ifs <;> linarith
      calc |v r| * |(c idx r - cRef idx r) - (c j r - cRef j r)|
          ≤ 1 * ((if r = idx then 0 else δ) + (if r = j then 0 else δ)) :=
            mul_le_mul (hv r) hSub (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc |∑ r : Fin 4, v r * ((c idx r - cRef idx r) - (c j r - cRef j r))|
        ≤ ∑ r : Fin 4, |v r * ((c idx r - cRef idx r) - (c j r - cRef j r))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 4, ((if r = idx then 0 else δ) + (if r = j then 0 else δ)) :=
          Finset.sum_le_sum (fun r _ => hTerm r)
      _ = 6 * δ := by
          fin_cases idx <;> fin_cases j <;>
            first
            | contradiction
            | { norm_num [Fin.sum_univ_four]; ring }

lemma ball_contactQuarterDir_err
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcTop : ∀ j : Fin 4, c j j = 1) (hRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < δ)
    {u : Fin 4 → ℝ} (hu : ∀ r : Fin 4, |u r| ≤ 1)
    (hDir : 0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c diagFaceUpperThreeIndex r) :
    -4 * δ ≤ ∑ r : Fin 4, u r * contactQuarterDir cRef diagFaceUpperThreeIndex r := by
  have hValid := symmetricQuarterBox_valid diagFaceUpperThreeIndex
  have hSideRat := symmetricQuarterBox_sideSum diagFaceUpperThreeIndex
  have hW : ∀ k : Fin 4, 0 ≤ ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ) := by
    intro k; dsimp [QBox.width]; exact_mod_cast sub_nonneg.mpr (hValid k).2.1
  have hWSum : (∑ k : Fin 4, ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ)) = 1 := by
    dsimp [QBox.sideSum] at hSideRat; exact_mod_cast hSideRat
  have hEnt : ∀ p r : Fin 4, |c p r - cRef p r| ≤ δ := by
    intro p r
    by_cases hr : r = p
    · subst hr; simp [hcTop, hRefTop, hδ]
    · exact le_of_lt (hBall p r hr)
  have hCoord : ∀ r : Fin 4,
      |u r * (contactQuarterDir c diagFaceUpperThreeIndex r -
        contactQuarterDir cRef diagFaceUpperThreeIndex r)| ≤ δ := by
    intro r
    have hId : contactQuarterDir c diagFaceUpperThreeIndex r -
        contactQuarterDir cRef diagFaceUpperThreeIndex r =
        ∑ k : Fin 4, ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ) *
          (c k r - cRef k r) := by
      dsimp [contactQuarterDir]; simp only [Fin.sum_univ_four]; ring
    have hD : |contactQuarterDir c diagFaceUpperThreeIndex r -
        contactQuarterDir cRef diagFaceUpperThreeIndex r| ≤ δ := by
      rw [hId]
      calc |∑ k : Fin 4, ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ) *
              (c k r - cRef k r)|
          ≤ ∑ k : Fin 4, |((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ) *
              (c k r - cRef k r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 4, ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ) * δ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hW k)]
            exact mul_le_mul_of_nonneg_left (hEnt k r) (hW k)
        _ = (∑ k : Fin 4, ((symmetricQuarterBox diagFaceUpperThreeIndex).width k : ℝ)) * δ :=
            (Finset.sum_mul _ _ _).symm
        _ = δ := by rw [hWSum, one_mul]
    rw [abs_mul]
    calc |u r| * _ ≤ 1 * δ := mul_le_mul (hu r) hD (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hZ := (abs_le.mp (hCoord 0)).2
  have hO := (abs_le.mp (hCoord 1)).2
  have hTw := (abs_le.mp (hCoord 2)).2
  have hTh := (abs_le.mp (hCoord 3)).2
  simp only [Fin.sum_univ_four] at hDir ⊢
  linarith

lemma ball_twelfth_two_thirds_quadrants
    {PointPool : Set (Fin 4 → ℝ)} {c cRef : Fin 4 → (Fin 4 → ℝ)}
    (hRef : IsThreeVsOneContactMatrix cRef (1 / 12) (2 / 3))
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c j k - cRef j k| < (1 / 2048 : ℝ))
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1) (hyMem : yMin ∈ PointPool)
    (huSup : ∀ y ∈ PointPool, (∑ r : Fin 4, u r * y r) ≤ ∑ r : Fin 4, u r * c 3 r)
    (huDir : 0 ≤ ∑ r : Fin 4, u r * contactQuarterDir c diagFaceUpperThreeIndex r)
    (huWid : (∑ r : Fin 4, u r * (c 3 r - yMin r)) = 1)
    (huWlog : u 0 ≤ u 2) :
    0 ≤ u 3 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
  have hδ : (0 : ℝ) ≤ 1 / 2048 := by norm_num
  have hUThree : 0 ≤ u 3 := by
    have hSub := huSup (c 3 - stdBasis 3) (hChords 3).2
    have hId : (∑ r : Fin 4, u r * c 3 r) - (∑ r : Fin 4, u r * (c 3 - stdBasis 3) r) = u 3 := by
      norm_num [Fin.sum_univ_four, Pi.sub_apply, stdBasis]; ring
    linarith
  have hDirRef := ball_contactQuarterDir_err hδ hcTop hRef.1 hBall huAbs huDir
  obtain ⟨hD0, hD1, hD2, hD3⟩ := threeVsOne_contactQuarterDir_diagFaceUpperThree hRef
  have hDirLin : (1 / 24 : ℝ) * u 0 - (5 / 12 : ℝ) * u 1 + (1 / 24 : ℝ) * u 2 +
      (7 / 12 : ℝ) * u 3 ≤ 4 * (1 / 2048 : ℝ) := by
    simp only [Fin.sum_univ_four] at hDirRef
    rw [hD0, hD1, hD2, hD3] at hDirRef
    linarith
  have mkSup (isB : Bool) (idx : Fin 4) :
      (∑ r : Fin 4, u r * (chordEndpoint cRef isB idx r - cRef 3 r)) ≤ 6 * (1 / 2048 : ℝ) := by
    have hAct := huSup (chordEndpoint c isB idx) (chordEndpoint_mem hChords isB idx)
    have hErr := (abs_le.mp (ball_pair_endpoint_err hδ hcTop hRef.1 hBall huAbs isB idx 3)).1
    simp only [Fin.sum_univ_four] at hAct hErr ⊢
    linarith
  have hC1 := mkSup false 1
  have hB0 := mkSup true 0
  have hB2 := mkSup true 2
  have hR10 : cRef 1 0 = 5 / 12 := by have := hRef.2.1 1 0 (by decide) (by decide); linarith
  have hR11 : cRef 1 1 = 1 := hRef.1 1
  have hR12 : cRef 1 2 = 5 / 12 := by have := hRef.2.1 1 2 (by decide) (by decide); linarith
  have hR13 : cRef 1 3 = 5 / 12 := by have := hRef.2.1 1 3 (by decide) (by decide); linarith
  have hR00 : cRef 0 0 = 1 := hRef.1 0
  have hR01 : cRef 0 1 = 5 / 12 := by have := hRef.2.1 0 1 (by decide) (by decide); linarith
  have hR02 : cRef 0 2 = 5 / 12 := by have := hRef.2.1 0 2 (by decide) (by decide); linarith
  have hR03 : cRef 0 3 = 5 / 12 := by have := hRef.2.1 0 3 (by decide) (by decide); linarith
  have hR20 : cRef 2 0 = 5 / 12 := by have := hRef.2.1 2 0 (by decide) (by decide); linarith
  have hR21 : cRef 2 1 = 5 / 12 := by have := hRef.2.1 2 1 (by decide) (by decide); linarith
  have hR22 : cRef 2 2 = 1 := hRef.1 2
  have hR23 : cRef 2 3 = 5 / 12 := by have := hRef.2.1 2 3 (by decide) (by decide); linarith
  have hR30 : cRef 3 0 = 5 / 9 := by have := hRef.2.2 0 (by decide); linarith
  have hR31 : cRef 3 1 = 5 / 9 := by have := hRef.2.2 1 (by decide); linarith
  have hR32 : cRef 3 2 = 5 / 9 := by have := hRef.2.2 2 (by decide); linarith
  have hR33 : cRef 3 3 = 1 := hRef.1 3
  simp only [Fin.sum_univ_four, chordEndpoint, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply,
    stdBasis, Fin.isValue, hR10, hR11, hR12, hR13, hR00, hR01, hR02, hR03, hR20, hR21, hR22, hR23,
    hR30, hR31, hR32, hR33] at hC1 hB0 hB2
  norm_num at hC1 hB0 hB2
  have hOneLeSumAbs : 1 ≤ |u 0| + |u 1| + |u 2| + u 3 := by
    have hTerm : ∀ r : Fin 4, u r * (c 3 r - yMin r) ≤ |u r| := by
      intro r
      have hcB := hCube (c 3) (hChords 3).1 r
      have hyB := hCube yMin hyMem r
      have hDiff : |c 3 r - yMin r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc u r * (c 3 r - yMin r) ≤ |u r * (c 3 r - yMin r)| := le_abs_self _
        _ = |u r| * |c 3 r - yMin r| := abs_mul _ _
        _ ≤ |u r| * 1 := mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)
        _ = |u r| := mul_one _
    have h0 := hTerm 0; have h1 := hTerm 1; have h2 := hTerm 2; have h3 := hTerm 3
    rw [abs_of_nonneg hUThree] at h3
    simp only [Fin.sum_univ_four] at huWid
    linarith
  have hUOne : 0 ≤ u 1 := by
    by_contra hNeg
    have hAbs1 : |u 1| = -u 1 := abs_of_neg (lt_of_not_ge hNeg)
    by_cases h2 : 0 ≤ u 2
    · have hAbs2 : |u 2| = u 2 := abs_of_nonneg h2
      by_cases h0 : 0 ≤ u 0
      · have hAbs0 : |u 0| = u 0 := abs_of_nonneg h0
        linarith
      · have hAbs0 : |u 0| = -u 0 := abs_of_neg (lt_of_not_ge h0)
        linarith
    · have hAbs2 : |u 2| = -u 2 := abs_of_neg (lt_of_not_ge h2)
      have hAbs0 : |u 0| = -u 0 := abs_of_neg (lt_of_le_of_lt huWlog (lt_of_not_ge h2))
      linarith
  have hUTwo : 0 ≤ u 2 := by
    by_contra hNeg2
    have hAbs1 : |u 1| = u 1 := abs_of_nonneg hUOne
    have hAbs2 : |u 2| = -u 2 := abs_of_neg (lt_of_not_ge hNeg2)
    have hAbs0 : |u 0| = -u 0 := abs_of_neg (lt_of_le_of_lt huWlog (lt_of_not_ge hNeg2))
    linarith
  exact ⟨hUThree, hUOne, hUTwo⟩

lemma threeVsOne_rMin_pair_bound
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha epsMax : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsLe : eps ≤ epsMax) (hepsMaxLt : epsMax < (1 / 4 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ i j : Fin 4, i ≠ j → ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1)
    {u : Fin 4 → ℝ} (huMem : u ∈ PolarPool) :
    ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (u 0 + u 1) ≤ 1 ∧
    ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (u 0 + u 2) ≤ 1 ∧
    ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (u 1 + u 2) ≤ 1 := by
  have hrMinNn : 0 ≤ (1 - 2 * epsMax) / (1 + 2 * epsMax) :=
    div_nonneg (by linarith) (by linarith)
  have hrMinLeOne : (1 - 2 * epsMax) / (1 + 2 * epsMax) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hrMinMono : (1 - 2 * epsMax) / (1 + 2 * epsMax) ≤ (1 - 2 * eps) / (1 + 2 * eps) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have huAbs : ∀ r : Fin 4, |u r| ≤ 1 := obbt_polar_coord_abs_le_one hChords hPolar huMem
  have provePair (a b : Fin 4) (hab : a ≠ b) (ha3 : a ≠ 3) (hb3 : b ≠ 3) :
      ∀ (hDet : ∀ v ∈ PolarPool, |v a * u b - v b * u a| ≤ 1),
        ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (u a + u b) ≤ 1 := by
    intro hDet
    by_cases haNn : 0 ≤ u a
    · by_cases hbNn : 0 ≤ u b
      · obtain ⟨v, hvMem, hvEq⟩ := hPairs a b hab
        have hvA := (abs_le.mp (obbt_polar_coord_abs_le_one hChords hPolar hvMem a)).2
        have hvB := (abs_le.mp (obbt_polar_coord_abs_le_one hChords hPolar hvMem b)).1
        have hChord : (∑ k : Fin 4, v k * (c a k - c b k)) = (1 / 2 + eps) * (v a - v b) := by
          have hC00 := hc.1 0; have hC11 := hc.1 1; have hC22 := hc.1 2
          have hC01 := hc.2.1 0 1 (by decide) (by decide)
          have hC02 := hc.2.1 0 2 (by decide) (by decide)
          have hC03 := hc.2.1 0 3 (by decide) (by decide)
          have hC10 := hc.2.1 1 0 (by decide) (by decide)
          have hC12 := hc.2.1 1 2 (by decide) (by decide)
          have hC13 := hc.2.1 1 3 (by decide) (by decide)
          have hC20 := hc.2.1 2 0 (by decide) (by decide)
          have hC21 := hc.2.1 2 1 (by decide) (by decide)
          have hC23 := hc.2.1 2 3 (by decide) (by decide)
          fin_cases a <;> fin_cases b <;>
            first
            | exact absurd rfl hab
            | exact absurd rfl ha3
            | exact absurd rfl hb3
            | { simp [Fin.sum_univ_four, hC00, hC11, hC22, hC01, hC02, hC03,
                  hC10, hC12, hC13, hC20, hC21, hC23]
                ring }
        rw [hChord] at hvEq
        have hDiff : v a - v b = 2 / (1 + 2 * eps) := by
          apply eq_div_of_mul_eq (by linarith)
          linarith
        have hGeR : (1 - 2 * eps) / (1 + 2 * eps) ≤ v a ∧
            (1 - 2 * eps) / (1 + 2 * eps) ≤ -v b := by
          have hSub : 2 / (1 + 2 * eps) - 1 = (1 - 2 * eps) / (1 + 2 * eps) := by
            field_simp [show (1 + 2 * eps) ≠ 0 by linarith]; ring
          exact ⟨by linarith, by linarith⟩
        have hD := (abs_le.mp (hDet v hvMem)).2
        have hComb : ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (u a + u b) ≤
            v a * u b - v b * u a := by
          nlinarith [hrMinMono, hGeR.1, hGeR.2, haNn, hbNn]
        linarith
      · have huA := (abs_le.mp (huAbs a)).2
        nlinarith [hrMinNn, hrMinLeOne]
    · have huB := (abs_le.mp (huAbs b)).2
      nlinarith [hrMinNn, hrMinLeOne]
  refine ⟨provePair 0 1 (by decide) (by decide) (by decide)
      (fun v hv => (polar_two_minor_bounds hMaxDet hBasis hv huMem).1),
    provePair 0 2 (by decide) (by decide) (by decide)
      (fun v hv => (polar_two_minor_bounds hMaxDet hBasis hv huMem).2.1),
    provePair 1 2 (by decide) (by decide) (by decide)
      (fun v hv => (polar_two_minor_bounds hMaxDet hBasis hv huMem).2.2.2.1)⟩


/-! ## Section 3: Reusable `12`-D Critical Ball and `3`-vs-`1` Parameterized DAG Wiring -/

def coneRefMat (eps alpha : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 1 else if i ≠ 3 then 1 / 2 - eps else 1 / 2 + alpha * eps

lemma eq_coneRefMat_of_isThreeVsOneContactMatrix
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    c = coneRefMat eps alpha := by
  ext i j
  dsimp [coneRefMat]
  by_cases hij : i = j
  · subst hij; simp [hc.1]
  · simp only [hij, ↓reduceIte]
    by_cases hi : i = 3
    · subst hi
      simp only [not_true_eq_false, ↓reduceIte]
      exact hc.2.2 j (Ne.symm hij)
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact hc.2.1 i j hij hi

lemma isThreeVsOneContactMatrix_coneRefMat (eps alpha : ℝ) :
    IsThreeVsOneContactMatrix (coneRefMat eps alpha) eps alpha := by
  refine ⟨fun i => by dsimp [coneRefMat]; simp, fun i j hij hi => ?_, fun j hj => ?_⟩
  · dsimp [coneRefMat]; simp [hij, hi]
  · dsimp [coneRefMat]; simp [Ne.symm hj]

lemma coneRefMat_swap_zero_two (eps alpha : ℝ) :
    permutedContactMatrix (Equiv.swap (0 : Fin 4) 2) (coneRefMat eps alpha) =
      coneRefMat eps alpha := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [permutedContactMatrix, coneRefMat, Equiv.swap_apply_def]

lemma pad_zero_le : ((0 : Int) : ℝ) ≤ BinTrie.getD 0 0 (.leaf (0 : ℝ)) 0 := by
  dsimp [BinTrie.getD]; norm_num

lemma pad_le_zero : BinTrie.getD 0 0 (.leaf (0 : ℝ)) 0 ≤ ((0 : Int) : ℝ) := by
  dsimp [BinTrie.getD]; norm_num

def termsAllLtTwoPowEight : List (Nat × Int) → Bool
  | [] => true
  | (k, _) :: ts => Nat.blt k 256 && termsAllLtTwoPowEight ts

lemma termsAllLtTwoPowEight_sound :
    ∀ {ts : List (Nat × Int)}, termsAllLtTwoPowEight ts = true → ∀ p ∈ ts, p.1 < 2 ^ 8
  | [], _, p, hp => nomatch hp
  | (_, _) :: ts, h, p, hp => by
    simp only [termsAllLtTwoPowEight, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hp with rfl | hMem
    · exact h.1
    · exact termsAllLtTwoPowEight_sound h.2 p hMem

lemma mulNodeValid_of_vals {X : Nat → ℝ} {z a b : Nat} {va vb : ℝ}
    (hIdx : (Nat.blt z 256 && Nat.blt a 256 && Nat.blt b 256) = true)
    (hXz : X z = 65536 * (va * vb)) (hXa : X a = 65536 * va) (hXb : X b = 65536 * vb) :
    MulNodeValid 8 65536 X (some { prodIdx := z, leftIdx := a, rightIdx := b }) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at hIdx
  refine ⟨hIdx.1.1, hIdx.1.2, hIdx.2, ?_⟩
  rw [hXz, hXa, hXb]
  push_cast; ring

lemma baseRowValid_of_eq_zero {X : Nat → ℝ} {row : BaseRow}
    (hIdx : termsAllLtTwoPowEight row.terms = true)
    (hRhs : (0 : ℝ) ≤ (row.rhs : ℝ))
    (hEq : evalTermsReal row.terms X = 0) :
    BaseRowValid 8 X row :=
  ⟨termsAllLtTwoPowEight_sound hIdx, by rw [hEq]; exact hRhs⟩

lemma baseRowValid_of_scaled_le {X : Nat → ℝ} {row : BaseRow} {mult expr bnd : ℝ}
    (hIdx : termsAllLtTwoPowEight row.terms = true)
    (hMult : 0 ≤ mult)
    (hBnd : expr ≤ bnd)
    (hRhs : mult * bnd ≤ (row.rhs : ℝ))
    (hEq : evalTermsReal row.terms X = mult * expr) :
    BaseRowValid 8 X row :=
  ⟨termsAllLtTwoPowEight_sound hIdx, by rw [hEq]; exact le_trans (mul_le_mul_of_nonneg_left hBnd hMult) hRhs⟩

structure PolarMinorHyp (wA wB wC u : Fin 4 → ℝ) : Prop where
  twoAB :
    |wA 0 * wB 1 - wA 1 * wB 0| ≤ 1 ∧ |wA 0 * wB 2 - wA 2 * wB 0| ≤ 1 ∧
    |wA 0 * wB 3 - wA 3 * wB 0| ≤ 1 ∧ |wA 1 * wB 2 - wA 2 * wB 1| ≤ 1 ∧
    |wA 1 * wB 3 - wA 3 * wB 1| ≤ 1 ∧ |wA 2 * wB 3 - wA 3 * wB 2| ≤ 1
  twoAC :
    |wA 0 * wC 1 - wA 1 * wC 0| ≤ 1 ∧ |wA 0 * wC 2 - wA 2 * wC 0| ≤ 1 ∧
    |wA 0 * wC 3 - wA 3 * wC 0| ≤ 1 ∧ |wA 1 * wC 2 - wA 2 * wC 1| ≤ 1 ∧
    |wA 1 * wC 3 - wA 3 * wC 1| ≤ 1 ∧ |wA 2 * wC 3 - wA 3 * wC 2| ≤ 1
  twoAU :
    |wA 0 * u 1 - wA 1 * u 0| ≤ 1 ∧ |wA 0 * u 2 - wA 2 * u 0| ≤ 1 ∧
    |wA 0 * u 3 - wA 3 * u 0| ≤ 1 ∧ |wA 1 * u 2 - wA 2 * u 1| ≤ 1 ∧
    |wA 1 * u 3 - wA 3 * u 1| ≤ 1 ∧ |wA 2 * u 3 - wA 3 * u 2| ≤ 1
  twoBC :
    |wB 0 * wC 1 - wB 1 * wC 0| ≤ 1 ∧ |wB 0 * wC 2 - wB 2 * wC 0| ≤ 1 ∧
    |wB 0 * wC 3 - wB 3 * wC 0| ≤ 1 ∧ |wB 1 * wC 2 - wB 2 * wC 1| ≤ 1 ∧
    |wB 1 * wC 3 - wB 3 * wC 1| ≤ 1 ∧ |wB 2 * wC 3 - wB 3 * wC 2| ≤ 1
  twoBU :
    |wB 0 * u 1 - wB 1 * u 0| ≤ 1 ∧ |wB 0 * u 2 - wB 2 * u 0| ≤ 1 ∧
    |wB 0 * u 3 - wB 3 * u 0| ≤ 1 ∧ |wB 1 * u 2 - wB 2 * u 1| ≤ 1 ∧
    |wB 1 * u 3 - wB 3 * u 1| ≤ 1 ∧ |wB 2 * u 3 - wB 3 * u 2| ≤ 1
  twoCU :
    |wC 0 * u 1 - wC 1 * u 0| ≤ 1 ∧ |wC 0 * u 2 - wC 2 * u 0| ≤ 1 ∧
    |wC 0 * u 3 - wC 3 * u 0| ≤ 1 ∧ |wC 1 * u 2 - wC 2 * u 1| ≤ 1 ∧
    |wC 1 * u 3 - wC 3 * u 1| ≤ 1 ∧ |wC 2 * u 3 - wC 3 * u 2| ≤ 1
  threeABC :
    |minorThreeExpr 1 2 3 wA wB wC| ≤ 1 ∧ |minorThreeExpr 0 2 3 wA wB wC| ≤ 1 ∧
    |minorThreeExpr 0 1 3 wA wB wC| ≤ 1 ∧ |minorThreeExpr 0 1 2 wA wB wC| ≤ 1
  threeUAB :
    |minorThreeExpr 1 2 3 u wA wB| ≤ 1 ∧ |minorThreeExpr 0 2 3 u wA wB| ≤ 1 ∧
    |minorThreeExpr 0 1 3 u wA wB| ≤ 1 ∧ |minorThreeExpr 0 1 2 u wA wB| ≤ 1
  threeUAC :
    |minorThreeExpr 1 2 3 u wA wC| ≤ 1 ∧ |minorThreeExpr 0 2 3 u wA wC| ≤ 1 ∧
    |minorThreeExpr 0 1 3 u wA wC| ≤ 1 ∧ |minorThreeExpr 0 1 2 u wA wC| ≤ 1
  threeUBC :
    |minorThreeExpr 1 2 3 u wB wC| ≤ 1 ∧ |minorThreeExpr 0 2 3 u wB wC| ≤ 1 ∧
    |minorThreeExpr 0 1 3 u wB wC| ≤ 1 ∧ |minorThreeExpr 0 1 2 u wB wC| ≤ 1
  fourABCU :
    |-u 0 * minorThreeExpr 1 2 3 wA wB wC + u 1 * minorThreeExpr 0 2 3 wA wB wC -
      u 2 * minorThreeExpr 0 1 3 wA wB wC + u 3 * minorThreeExpr 0 1 2 wA wB wC| ≤ 1

structure HubBaseBoxHyp (u yMin wA wB wC : Fin 4 → ℝ) : Prop where
  minors : PolarMinorHyp wA wB wC u
  uZeroFull : ((-65536 : Int) : ℝ) ≤ 65536 * (u 0) ∧ 65536 * (u 0) ≤ ((65536 : Int) : ℝ)
  uOneUnit : ((0 : Int) : ℝ) ≤ 65536 * (u 1) ∧ 65536 * (u 1) ≤ ((65536 : Int) : ℝ)
  uTwoUnit : ((0 : Int) : ℝ) ≤ 65536 * (u 2) ∧ 65536 * (u 2) ≤ ((65536 : Int) : ℝ)
  uThreeUnit : ((0 : Int) : ℝ) ≤ 65536 * (u 3) ∧ 65536 * (u 3) ≤ ((65536 : Int) : ℝ)
  yZeroUnit : ((0 : Int) : ℝ) ≤ 65536 * (yMin 0) ∧ 65536 * (yMin 0) ≤ ((65536 : Int) : ℝ)
  yOneUnit : ((0 : Int) : ℝ) ≤ 65536 * (yMin 1) ∧ 65536 * (yMin 1) ≤ ((65536 : Int) : ℝ)
  yTwoUnit : ((0 : Int) : ℝ) ≤ 65536 * (yMin 2) ∧ 65536 * (yMin 2) ≤ ((65536 : Int) : ℝ)
  yThreeUnit : ((0 : Int) : ℝ) ≤ 65536 * (yMin 3) ∧ 65536 * (yMin 3) ≤ ((65536 : Int) : ℝ)
  wAOneFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wA 1) ∧ 65536 * (wA 1) ≤ ((65536 : Int) : ℝ)
  wATwoFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wA 2) ∧ 65536 * (wA 2) ≤ ((65536 : Int) : ℝ)
  wBZeroFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wB 0) ∧ 65536 * (wB 0) ≤ ((65536 : Int) : ℝ)
  wBTwoFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wB 2) ∧ 65536 * (wB 2) ≤ ((65536 : Int) : ℝ)
  wCZeroFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wC 0) ∧ 65536 * (wC 0) ≤ ((65536 : Int) : ℝ)
  wCOneFull : ((-65536 : Int) : ℝ) ≤ 65536 * (wC 1) ∧ 65536 * (wC 1) ≤ ((65536 : Int) : ℝ)
  wAThreeUnit : ((0 : Int) : ℝ) ≤ 65536 * (wA 3) ∧ 65536 * (wA 3) ≤ ((65536 : Int) : ℝ)
  wBThreeUnit : ((0 : Int) : ℝ) ≤ 65536 * (wB 3) ∧ 65536 * (wB 3) ≤ ((65536 : Int) : ℝ)
  wCThreeUnit : ((0 : Int) : ℝ) ≤ 65536 * (wC 3) ∧ 65536 * (wC 3) ≤ ((65536 : Int) : ℝ)
  wANegZeroUnit : ((0 : Int) : ℝ) ≤ 65536 * (-wA 0) ∧ 65536 * (-wA 0) ≤ ((65536 : Int) : ℝ)
  wBNegOneUnit : ((0 : Int) : ℝ) ≤ 65536 * (-wB 1) ∧ 65536 * (-wB 1) ≤ ((65536 : Int) : ℝ)
  wCNegTwoUnit : ((0 : Int) : ℝ) ≤ 65536 * (-wC 2) ∧ 65536 * (-wC 2) ≤ ((65536 : Int) : ℝ)

lemma mk_hubBaseBoxHyp
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    {wA wB wC u yMin : Fin 4 → ℝ}
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hwA : wA ∈ PolarPool) (hwB : wB ∈ PolarPool) (hwC : wC ∈ PolarPool)
    (hu : u ∈ PolarPool) (hy : yMin ∈ PointPool)
    (hwAEq : (∑ k : Fin 4, wA k * (c 3 k - c 0 k)) = 1)
    (hwBEq : (∑ k : Fin 4, wB k * (c 3 k - c 1 k)) = 1)
    (hwCEq : (∑ k : Fin 4, wC k * (c 3 k - c 2 k)) = 1)
    (huOneNn : 0 ≤ u 1) (huTwoNn : 0 ≤ u 2) (huThreeNn : 0 ≤ u 3) :
    HubBaseBoxHyp u yMin wA wB wC := by
  have huAbs := obbt_polar_coord_abs_le_one hChords hPolar hu
  have hwAAbs := obbt_polar_coord_abs_le_one hChords hPolar hwA
  have hwBAbs := obbt_polar_coord_abs_le_one hChords hPolar hwB
  have hwCAbs := obbt_polar_coord_abs_le_one hChords hPolar hwC
  have hwAHub := polar_hub_chord_properties hChords hPolar hwA hwAEq
  have hwBHub := polar_hub_chord_properties hChords hPolar hwB hwBEq
  have hwCHub := polar_hub_chord_properties hChords hPolar hwC hwCEq
  refine
    { minors :=
        { twoAB := polar_two_minor_bounds hMaxDet hBasis hwA hwB
          twoAC := polar_two_minor_bounds hMaxDet hBasis hwA hwC
          twoAU := polar_two_minor_bounds hMaxDet hBasis hwA hu
          twoBC := polar_two_minor_bounds hMaxDet hBasis hwB hwC
          twoBU := polar_two_minor_bounds hMaxDet hBasis hwB hu
          twoCU := polar_two_minor_bounds hMaxDet hBasis hwC hu
          threeABC := polar_three_minor_bounds hMaxDet hBasis hwA hwB hwC
          threeUAB := polar_three_minor_bounds hMaxDet hBasis hu hwA hwB
          threeUAC := polar_three_minor_bounds hMaxDet hBasis hu hwA hwC
          threeUBC := polar_three_minor_bounds hMaxDet hBasis hu hwB hwC
          fourABCU := polar_four_det_bound hMaxDet hwA hwB hwC hu }
      uZeroFull := scaled_abs_le_one (huAbs 0)
      uOneUnit := scaled_unit_box huOneNn (abs_le.mp (huAbs 1)).2
      uTwoUnit := scaled_unit_box huTwoNn (abs_le.mp (huAbs 2)).2
      uThreeUnit := scaled_unit_box huThreeNn (abs_le.mp (huAbs 3)).2
      yZeroUnit := scaled_unit_box (hCube yMin hy 0).1 (hCube yMin hy 0).2
      yOneUnit := scaled_unit_box (hCube yMin hy 1).1 (hCube yMin hy 1).2
      yTwoUnit := scaled_unit_box (hCube yMin hy 2).1 (hCube yMin hy 2).2
      yThreeUnit := scaled_unit_box (hCube yMin hy 3).1 (hCube yMin hy 3).2
      wAOneFull := scaled_abs_le_one (hwAAbs 1)
      wATwoFull := scaled_abs_le_one (hwAAbs 2)
      wBZeroFull := scaled_abs_le_one (hwBAbs 0)
      wBTwoFull := scaled_abs_le_one (hwBAbs 2)
      wCZeroFull := scaled_abs_le_one (hwCAbs 0)
      wCOneFull := scaled_abs_le_one (hwCAbs 1)
      wAThreeUnit := scaled_unit_box hwAHub.2.2.1 (abs_le.mp (hwAAbs 3)).2
      wBThreeUnit := scaled_unit_box hwBHub.2.2.1 (abs_le.mp (hwBAbs 3)).2
      wCThreeUnit := scaled_unit_box hwCHub.2.2.1 (abs_le.mp (hwCAbs 3)).2
      wANegZeroUnit := scaled_unit_box hwAHub.2.2.2 (by have := (abs_le.mp (hwAAbs 0)).1; linarith)
      wBNegOneUnit := scaled_unit_box hwBHub.2.2.2 (by have := (abs_le.mp (hwBAbs 1)).1; linarith)
      wCNegTwoUnit := scaled_unit_box hwCHub.2.2.2 (by have := (abs_le.mp (hwCAbs 2)).1; linarith) }

private def coneXSubAlpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (u 0)) (65536 * (wC 3)) (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) (65536 * ((-wA 0) * (-wB 1))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (65536 * ((u 2) * (yMin 2))) (65536 * ((yMin 0) * (wB 0))) (65536 * ((wC 0) * (alpha * eps))) (65536 * ((u 0) * (wC 3))) (0 : ℝ) (0 : ℝ)
private def coneXSubBeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (u 1)) (65536 * (-wA 0)) (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (65536 * ((wA 1) * (wB 0))) (65536 * ((wA 2) * (wB 3))) (65536 * ((-wA 0) * (-wC 2))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))) (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (65536 * ((u 3) * (yMin 3))) (65536 * ((yMin 1) * (-wB 1))) (65536 * ((wC 1) * (alpha * eps))) (65536 * ((u 3) * (wC 1))) (0 : ℝ) (0 : ℝ)
private def coneXSubGamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (u 2)) (65536 * (-wB 1)) (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) (65536 * ((wB 2) * (wA 3))) (65536 * ((wA 2) * (wC 0))) (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (65536 * ((wA 1) * eps)) (65536 * ((yMin 2) * (wB 2))) (65536 * ((-wC 2) * (alpha * eps))) (65536 * ((u 1) * (wC 3))) (0 : ℝ) (0 : ℝ)
private def coneXSubDelta (u yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (u 3)) (65536 * (-wC 2)) (65536 * ((wC 3) * (-wB 1))) (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (65536 * ((wA 2) * eps)) (65536 * ((yMin 3) * (wB 3))) (65536 * ((u 3) * (-wA 0))) (65536 * ((u 3) * (-wC 2))) (0 : ℝ) (0 : ℝ)
private def coneXSubEpsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (yMin 0)) (65536 * eps) (65536 * ((wC 1) * (wB 3))) (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))) (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))) (65536 * ((wC 1) * (-wA 0))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (65536 * ((wA 3) * eps)) (65536 * ((wB 0) * eps)) (65536 * ((u 0) * (wA 3))) (65536 * ((u 2) * (wC 3))) (0 : ℝ) (0 : ℝ)
private def coneXSubZeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (yMin 1)) (65536 * (alpha * eps)) (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (65536 * ((wA 1) * (wC 0))) (65536 * ((wA 2) * (wC 3))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (65536 * ((yMin 0) * (-wA 0))) (65536 * ((wB 0) * (alpha * eps))) (65536 * ((u 3) * (wA 1))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubEta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (yMin 2)) (65536 * ((-wB 1) * (-wC 2))) (65536 * ((wB 0) * (wC 3))) (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) (65536 * ((wA 3) * (-wC 2))) (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (65536 * ((yMin 1) * (wA 1))) (65536 * ((-wB 1) * (alpha * eps))) (65536 * ((u 1) * (wA 3))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubTheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (yMin 3)) (65536 * ((wB 2) * (wC 1))) (65536 * ((wC 0) * (wB 3))) (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (65536 * ((wA 1) * (wB 3))) (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (65536 * ((u 0) * eps)) (65536 * ((yMin 2) * (wA 2))) (65536 * ((wB 2) * (alpha * eps))) (65536 * ((u 3) * (wA 2))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubIota (u yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wA 1)) (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (65536 * ((wA 3) * (-wB 1))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))) (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))) (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (65536 * ((u 2) * eps)) (65536 * ((yMin 3) * (wA 3))) (65536 * ((wC 1) * eps)) (65536 * ((u 2) * (wA 3))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubKappa (u _yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wA 2)) (65536 * ((wB 0) * (-wC 2))) (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (65536 * ((u 1) * eps)) (65536 * ((-wA 0) * eps)) (65536 * ((-wC 2) * eps)) (65536 * ((u 3) * (wB 0))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubLambda (u _yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wB 0)) (65536 * ((wB 2) * (wC 0))) (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (65536 * ((wA 1) * (wB 2))) (65536 * ((wB 3) * (-wA 0))) (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (65536 * ((u 3) * eps)) (65536 * ((-wA 0) * (alpha * eps))) (65536 * ((wC 3) * eps)) (65536 * ((u 0) * (wB 3))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubMu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wB 2)) (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (65536 * ((wA 2) * (-wB 1))) (65536 * ((wB 0) * (wA 3))) (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))) (65536 * ((wA 1) * (wC 3))) (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (65536 * ((u 0) * (alpha * eps))) (65536 * ((wA 1) * (alpha * eps))) (65536 * ((yMin 0) * (wC 0))) (65536 * ((u 3) * (-wB 1))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubNu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wC 0)) (65536 * ((wB 0) * (wC 1))) (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (65536 * ((wC 1) * (wA 3))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (65536 * ((u 1) * (alpha * eps))) (65536 * ((wA 2) * (alpha * eps))) (65536 * ((yMin 1) * (wC 1))) (65536 * ((u 1) * (wB 3))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubXi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wC 1)) (65536 * ((wC 0) * (-wB 1))) (65536 * ((wB 2) * (wC 3))) (65536 * ((wB 2) * (-wA 0))) (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))) (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (65536 * ((u 2) * (alpha * eps))) (65536 * ((-wB 1) * eps)) (65536 * ((yMin 2) * (-wC 2))) (65536 * ((u 3) * (wB 2))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubOmicron (u yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wA 3)) (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) (65536 * ((wB 3) * (-wC 2))) (65536 * ((wA 2) * (wB 0))) (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (65536 * ((wA 1) * (-wC 2))) (65536 * ((wC 3) * (-wA 0))) (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (65536 * ((u 0) * (yMin 0))) (65536 * ((wB 2) * eps)) (65536 * ((yMin 3) * (wC 3))) (65536 * ((u 2) * (wB 3))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
private def coneXSubPi (u yMin wA wB wC : Fin 4 → ℝ) (eps _alpha : ℝ) : BinTrie ℝ :=
  mkFullFourTrie (65536 * (wB 3)) (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (65536 * ((wA 2) * (wC 1))) (65536 * ((wC 0) * (wA 3))) (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))) (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (65536 * ((u 1) * (yMin 1))) (65536 * ((wB 3) * eps)) (65536 * ((wC 0) * eps)) (65536 * ((u 3) * (wC 0))) (0 : ℝ) (0 : ℝ) (0 : ℝ)
def coneThreeVsOneXTrie (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : BinTrie ℝ :=
  mkSpineFourTrie (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha)

def coneThreeVsOneX (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) : Nat → ℝ :=
  BinTrie.getD 0 8 (coneThreeVsOneXTrie u yMin wA wB wC eps alpha)
private lemma coneX_val_alpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 0 = 65536 * (u 0) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_beta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 1 = 65536 * (u 1) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_gamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 2 = 65536 * (u 2) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_delta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 3 = 65536 * (u 3) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_epsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 4 = 65536 * (yMin 0) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_zeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 5 = 65536 * (yMin 1) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_eta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 6 = 65536 * (yMin 2) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_theta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 7 = 65536 * (yMin 3) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_iota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 8 = 65536 * (wA 1) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_kappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 9 = 65536 * (wA 2) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_lambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 10 = 65536 * (wB 0) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_mu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 11 = 65536 * (wB 2) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_nu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 12 = 65536 * (wC 0) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_xi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 13 = 65536 * (wC 1) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_omicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 14 = 65536 * (wA 3) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_pi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 15 = 65536 * (wB 3) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_betaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 16 = 65536 * (wC 3) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_betabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 17 = 65536 * (-wA 0) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_betagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 18 = 65536 * (-wB 1) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_betadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 19 = 65536 * (-wC 2) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_betaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 20 = 65536 * eps := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_betazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 21 = 65536 * (alpha * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_betaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 22 = 65536 * ((-wB 1) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_betatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 23 = 65536 * ((wB 2) * (wC 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_betaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 24 = 65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_betakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 25 = 65536 * ((wB 0) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_betalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 26 = 65536 * ((wB 2) * (wC 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_betamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 27 = 65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_betanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 28 = 65536 * ((wB 0) * (wC 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_betaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 29 = 65536 * ((wC 0) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_betaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 30 = 65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_betapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 31 = 65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_gammaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 32 = 65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_gammabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 33 = 65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_gammagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 34 = 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_gammadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 35 = 65536 * ((wC 3) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_gammaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 36 = 65536 * ((wC 1) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_gammazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 37 = 65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_gammaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 38 = 65536 * ((wB 0) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_gammatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 39 = 65536 * ((wC 0) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_gammaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 40 = 65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_gammakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 41 = 65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_gammalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 42 = 65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_gammamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 43 = 65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_gammanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 44 = 65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_gammaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 45 = 65536 * ((wB 2) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_gammaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 46 = 65536 * ((wB 3) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_gammapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 47 = 65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_deltaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 48 = 65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_deltabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 49 = 65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_deltagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 50 = 65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_deltadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 51 = 65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_deltaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 52 = 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_deltazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 53 = 65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_deltaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 54 = 65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_deltatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 55 = 65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_deltaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 56 = 65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_deltakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 57 = 65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_deltalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 58 = 65536 * ((wA 1) * (wB 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_deltamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 59 = 65536 * ((wA 2) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_deltanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 60 = 65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_deltaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 61 = 65536 * ((wB 2) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_deltaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 62 = 65536 * ((wA 2) * (wB 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_deltapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 63 = 65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_epsilonalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 64 = 65536 * ((-wA 0) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_epsilonbeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 65 = 65536 * ((wA 1) * (wB 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_epsilongamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 66 = 65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_epsilondelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 67 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_epsilonepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 68 = 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_epsilonzeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 69 = 65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_epsiloneta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 70 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_epsilontheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 71 = 65536 * ((wA 1) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_epsiloniota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 72 = 65536 * ((wA 3) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_epsilonkappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 73 = 65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_epsilonlambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 74 = 65536 * ((wB 3) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_epsilonmu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 75 = 65536 * ((wB 0) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_epsilonnu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 76 = 65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_epsilonxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 77 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_epsilonomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 78 = 65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_epsilonpi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 79 = 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_zetaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 80 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_zetabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 81 = 65536 * ((wA 2) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_zetagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 82 = 65536 * ((wB 2) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_zetadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 83 = 65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_zetaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 84 = 65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_zetazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 85 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_zetaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 86 = 65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_zetatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 87 = 65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_zetaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 88 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_zetakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 89 = 65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_zetalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 90 = 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_zetamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 91 = 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_zetanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 92 = 65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_zetaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 93 = 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_zetaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 94 = 65536 * ((wA 1) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_zetapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 95 = 65536 * ((wA 2) * (wC 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_etaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 96 = 65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_etabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 97 = 65536 * ((-wA 0) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_etagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 98 = 65536 * ((wA 2) * (wC 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_etadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 99 = 65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_etaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 100 = 65536 * ((wC 1) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_etazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 101 = 65536 * ((wA 1) * (wC 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_etaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 102 = 65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_etatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 103 = 65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_etaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 104 = 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_etakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 105 = 65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_etalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 106 = 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_etamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 107 = 65536 * ((wA 1) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_etanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 108 = 65536 * ((wC 1) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_etaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 109 = 65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_etaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 110 = 65536 * ((wC 3) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_etapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 111 = 65536 * ((wC 0) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_thetaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 112 = 65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_thetabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 113 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_thetagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 114 = 65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_thetadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 115 = 65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_thetaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 116 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_thetazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 117 = 65536 * ((wA 2) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_thetaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 118 = 65536 * ((wA 3) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_thetatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 119 = 65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_thetaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 120 = 65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_thetakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 121 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_thetalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 122 = 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_thetamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 123 = 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_thetanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 124 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_thetaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 125 = 65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_thetaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 126 = 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_thetapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 127 = 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_iotaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 128 = 65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_iotabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 129 = 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_iotagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 130 = 65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_iotadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 131 = 65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_iotaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 132 = 65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_iotazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 133 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_iotaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 134 = 65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_iotatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 135 = 65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_iotaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 136 = 65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_iotakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 137 = 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_iotalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 138 = 65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_iotamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 139 = 65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_iotanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 140 = 65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_iotaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 141 = 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_iotaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 142 = 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_iotapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 143 = 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_kappaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 144 = 65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_kappabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 145 = 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_kappagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 146 = 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_kappadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 147 = 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_kappaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 148 = 65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_kappazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 149 = 65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_kappaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 150 = 65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_kappatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 151 = 65536 * ((u 0) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_kappaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 152 = 65536 * ((u 2) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_kappakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 153 = 65536 * ((u 1) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_kappalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 154 = 65536 * ((u 3) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_kappamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 155 = 65536 * ((u 0) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_kappanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 156 = 65536 * ((u 1) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_kappaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 157 = 65536 * ((u 2) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_kappaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 158 = 65536 * ((u 0) * (yMin 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_kappapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 159 = 65536 * ((u 1) * (yMin 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_lambdaalpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 160 = 65536 * ((u 2) * (yMin 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_lambdabeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 161 = 65536 * ((u 3) * (yMin 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_lambdagamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 162 = 65536 * ((wA 1) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_lambdadelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 163 = 65536 * ((wA 2) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_lambdaepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 164 = 65536 * ((wA 3) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_lambdazeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 165 = 65536 * ((yMin 0) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_lambdaeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 166 = 65536 * ((yMin 1) * (wA 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_lambdatheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 167 = 65536 * ((yMin 2) * (wA 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_lambdaiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 168 = 65536 * ((yMin 3) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_lambdakappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 169 = 65536 * ((-wA 0) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_lambdalambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 170 = 65536 * ((-wA 0) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_lambdamu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 171 = 65536 * ((wA 1) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_lambdanu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 172 = 65536 * ((wA 2) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_lambdaxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 173 = 65536 * ((-wB 1) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_lambdaomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 174 = 65536 * ((wB 2) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_lambdapi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 175 = 65536 * ((wB 3) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_mualpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 176 = 65536 * ((yMin 0) * (wB 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_mubeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 177 = 65536 * ((yMin 1) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_mugamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 178 = 65536 * ((yMin 2) * (wB 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_mudelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 179 = 65536 * ((yMin 3) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_muepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 180 = 65536 * ((wB 0) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_muzeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 181 = 65536 * ((wB 0) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_mueta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 182 = 65536 * ((-wB 1) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_mutheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 183 = 65536 * ((wB 2) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_muiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 184 = 65536 * ((wC 1) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_mukappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 185 = 65536 * ((-wC 2) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_mulambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 186 = 65536 * ((wC 3) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_mumu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 187 = 65536 * ((yMin 0) * (wC 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_munu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 188 = 65536 * ((yMin 1) * (wC 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_muxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 189 = 65536 * ((yMin 2) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_muomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 190 = 65536 * ((yMin 3) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_mupi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 191 = 65536 * ((wC 0) * eps) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_nualpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 192 = 65536 * ((wC 0) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_nubeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 193 = 65536 * ((wC 1) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_nugamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 194 = 65536 * ((-wC 2) * (alpha * eps)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_nudelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 195 = 65536 * ((u 3) * (-wA 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_nuepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 196 = 65536 * ((u 0) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl
private lemma coneX_val_nuzeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 197 = 65536 * ((u 3) * (wA 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubZeta]; rfl
private lemma coneX_val_nueta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 198 = 65536 * ((u 1) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEta]; rfl
private lemma coneX_val_nutheta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 199 = 65536 * ((u 3) * (wA 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubTheta]; rfl
private lemma coneX_val_nuiota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 200 = 65536 * ((u 2) * (wA 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubIota]; rfl
private lemma coneX_val_nukappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 201 = 65536 * ((u 3) * (wB 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubKappa]; rfl
private lemma coneX_val_nulambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 202 = 65536 * ((u 0) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubLambda]; rfl
private lemma coneX_val_numu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 203 = 65536 * ((u 3) * (-wB 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubMu]; rfl
private lemma coneX_val_nunu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 204 = 65536 * ((u 1) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubNu]; rfl
private lemma coneX_val_nuxi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 205 = 65536 * ((u 3) * (wB 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubXi]; rfl
private lemma coneX_val_nuomicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 206 = 65536 * ((u 2) * (wB 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubOmicron]; rfl
private lemma coneX_val_nupi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 207 = 65536 * ((u 3) * (wC 0)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubPi]; rfl
private lemma coneX_val_xialpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 208 = 65536 * ((u 0) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubAlpha]; rfl
private lemma coneX_val_xibeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 209 = 65536 * ((u 3) * (wC 1)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubBeta]; rfl
private lemma coneX_val_xigamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 210 = 65536 * ((u 1) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubGamma]; rfl
private lemma coneX_val_xidelta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 211 = 65536 * ((u 3) * (-wC 2)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubDelta]; rfl
private lemma coneX_val_xiepsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    coneThreeVsOneX u yMin wA wB wC eps alpha 212 = 65536 * ((u 2) * (wC 3)) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, coneXSubEpsilon]; rfl

private structure ConeBaseBoxHyp (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ)
    (epsLoI epsHiI gamLoI gamHiI : Int) : Prop where
  hub : HubBaseBoxHyp u yMin wA wB wC
  epsFull : ((-65536 : Int) : ℝ) ≤ 65536 * eps ∧ 65536 * eps ≤ ((65536 : Int) : ℝ)
  gamFull : ((-65536 : Int) : ℝ) ≤ 65536 * (alpha * eps) ∧ 65536 * (alpha * eps) ≤ ((65536 : Int) : ℝ)
  epsBox : (epsLoI : ℝ) ≤ 65536 * eps ∧ 65536 * eps ≤ (epsHiI : ℝ)
  gamBox : (gamLoI : ℝ) ≤ 65536 * (alpha * eps) ∧ 65536 * (alpha * eps) ≤ (gamHiI : ℝ)

private lemma coneX_box_alpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (u 0) ∧ 65536 * (u 0) ≤ ((65536 : Int) : ℝ) :=
  H.hub.uZeroFull
private lemma coneX_box_beta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (u 1) ∧ 65536 * (u 1) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.uOneUnit.1, H.hub.uOneUnit.2⟩
private lemma coneX_box_gamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (u 2) ∧ 65536 * (u 2) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.uTwoUnit.1, H.hub.uTwoUnit.2⟩
private lemma coneX_box_delta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (u 3) ∧ 65536 * (u 3) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.uThreeUnit.1, H.hub.uThreeUnit.2⟩
private lemma coneX_box_epsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (yMin 0) ∧ 65536 * (yMin 0) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.yZeroUnit.1, H.hub.yZeroUnit.2⟩
private lemma coneX_box_zeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (yMin 1) ∧ 65536 * (yMin 1) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.yOneUnit.1, H.hub.yOneUnit.2⟩
private lemma coneX_box_eta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (yMin 2) ∧ 65536 * (yMin 2) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.yTwoUnit.1, H.hub.yTwoUnit.2⟩
private lemma coneX_box_theta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (yMin 3) ∧ 65536 * (yMin 3) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.yThreeUnit.1, H.hub.yThreeUnit.2⟩
private lemma coneX_box_iota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wA 1) ∧ 65536 * (wA 1) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wAOneFull
private lemma coneX_box_kappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wA 2) ∧ 65536 * (wA 2) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wATwoFull
private lemma coneX_box_lambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wB 0) ∧ 65536 * (wB 0) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wBZeroFull
private lemma coneX_box_mu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wB 2) ∧ 65536 * (wB 2) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wBTwoFull
private lemma coneX_box_nu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wC 0) ∧ 65536 * (wC 0) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wCZeroFull
private lemma coneX_box_xi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wC 1) ∧ 65536 * (wC 1) ≤ ((65536 : Int) : ℝ) :=
  H.hub.wCOneFull
private lemma coneX_box_omicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wA 3) ∧ 65536 * (wA 3) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wAThreeUnit.1, H.hub.wAThreeUnit.2⟩
private lemma coneX_box_pi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wB 3) ∧ 65536 * (wB 3) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wBThreeUnit.1, H.hub.wBThreeUnit.2⟩
private lemma coneX_box_betaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (wC 3) ∧ 65536 * (wC 3) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wCThreeUnit.1, H.hub.wCThreeUnit.2⟩
private lemma coneX_box_betabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (-wA 0) ∧ 65536 * (-wA 0) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wANegZeroUnit.1, H.hub.wANegZeroUnit.2⟩
private lemma coneX_box_betagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (-wB 1) ∧ 65536 * (-wB 1) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wBNegOneUnit.1, H.hub.wBNegOneUnit.2⟩
private lemma coneX_box_betadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (-wC 2) ∧ 65536 * (-wC 2) ≤ ((65536 : Int) : ℝ) :=
  ⟨le_trans (by norm_num) H.hub.wCNegTwoUnit.1, H.hub.wCNegTwoUnit.2⟩
private lemma coneX_box_betaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * eps ∧ 65536 * eps ≤ ((65536 : Int) : ℝ) :=
  H.epsFull
private lemma coneX_box_betazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * (alpha * eps) ∧ 65536 * (alpha * eps) ≤ ((65536 : Int) : ℝ) :=
  H.gamFull
private lemma coneX_box_betaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wB 1) * (-wC 2)) ∧ 65536 * ((-wB 1) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betagamma H) (coneX_box_betadelta H)
private lemma coneX_box_betatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (wC 1)) ∧ 65536 * ((wB 2) * (wC 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_xi H)
private lemma coneX_box_betaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))) ∧ 65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))) = (wB 1 * wC 2 - wB 2 * wC 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoBC.2.2.2.1
private lemma coneX_box_betakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * (-wC 2)) ∧ 65536 * ((wB 0) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_betadelta H)
private lemma coneX_box_betalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (wC 0)) ∧ 65536 * ((wB 2) * (wC 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_nu H)
private lemma coneX_box_betamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))) ∧ 65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))) = (-(wB 0 * wC 2 - wB 2 * wC 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoBC.2.1)
private lemma coneX_box_betanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * (wC 1)) ∧ 65536 * ((wB 0) * (wC 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_xi H)
private lemma coneX_box_betaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 0) * (-wB 1)) ∧ 65536 * ((wC 0) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_nu H) (coneX_box_betagamma H)
private lemma coneX_box_betaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))) ∧ 65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))) = (wB 0 * wC 1 - wB 1 * wC 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoBC.1
private lemma coneX_box_betapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ∧ 65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_betaiota H)
private lemma coneX_box_gammaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) ∧ 65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_betamu H)
private lemma coneX_box_gammabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ∧ 65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_betaomicron H)
private lemma coneX_box_gammagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ∧ 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) = (minorThreeExpr 0 1 2 wA wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeABC.2.2.2
private lemma coneX_box_gammadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 3) * (-wB 1)) ∧ 65536 * ((wC 3) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betaalpha H) (coneX_box_betagamma H)
private lemma coneX_box_gammaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 1) * (wB 3)) ∧ 65536 * ((wC 1) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_xi H) (coneX_box_pi H)
private lemma coneX_box_gammazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))) ∧ 65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))) = (wB 1 * wC 3 - wB 3 * wC 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoBC.2.2.2.2.1
private lemma coneX_box_gammaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * (wC 3)) ∧ 65536 * ((wB 0) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_betaalpha H)
private lemma coneX_box_gammatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 0) * (wB 3)) ∧ 65536 * ((wC 0) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_nu H) (coneX_box_pi H)
private lemma coneX_box_gammaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))) ∧ 65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))) = (-(wB 0 * wC 3 - wB 3 * wC 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoBC.2.2.1)
private lemma coneX_box_gammakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) ∧ 65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_gammazeta H)
private lemma coneX_box_gammalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ∧ 65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_gammaiota H)
private lemma coneX_box_gammamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ∧ 65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_betaomicron H)
private lemma coneX_box_gammanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ∧ 65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) = (minorThreeExpr 0 1 3 wA wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeABC.2.2.1
private lemma coneX_box_gammaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (wC 3)) ∧ 65536 * ((wB 2) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_betaalpha H)
private lemma coneX_box_gammaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 3) * (-wC 2)) ∧ 65536 * ((wB 3) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_pi H) (coneX_box_betadelta H)
private lemma coneX_box_gammapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))) ∧ 65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))) = (wB 2 * wC 3 - wB 3 * wC 2) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoBC.2.2.2.2.2
private lemma coneX_box_deltaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))) ∧ 65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))) = (wB 0 * wC 2 - wB 2 * wC 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoBC.2.1
private lemma coneX_box_deltabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ∧ 65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_gammapi H)
private lemma coneX_box_deltagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ∧ 65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_gammaiota H)
private lemma coneX_box_deltadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) ∧ 65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_deltaalpha H)
private lemma coneX_box_deltaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) ∧ 65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) = (minorThreeExpr 0 2 3 wA wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeABC.2.1
private lemma coneX_box_deltazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))) ∧ 65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))) = (-(wB 1 * wC 3 - wB 3 * wC 1)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoBC.2.2.2.2.1)
private lemma coneX_box_deltaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ∧ 65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_gammapi H)
private lemma coneX_box_deltatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) ∧ 65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_deltazeta H)
private lemma coneX_box_deltaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ∧ 65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_betaiota H)
private lemma coneX_box_deltakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) ∧ 65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) = (minorThreeExpr 1 2 3 wA wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeABC.1
private lemma coneX_box_deltalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (wB 2)) ∧ 65536 * ((wA 1) * (wB 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_mu H)
private lemma coneX_box_deltamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (-wB 1)) ∧ 65536 * ((wA 2) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_betagamma H)
private lemma coneX_box_deltanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))) ∧ 65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))) = (wA 1 * wB 2 - wA 2 * wB 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAB.2.2.2.1
private lemma coneX_box_deltaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (-wA 0)) ∧ 65536 * ((wB 2) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_betabeta H)
private lemma coneX_box_deltaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (wB 0)) ∧ 65536 * ((wA 2) * (wB 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_lambda H)
private lemma coneX_box_deltapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))) ∧ 65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))) = (-(wA 0 * wB 2 - wA 2 * wB 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAB.2.1)
private lemma coneX_box_epsilonalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * (-wB 1)) ∧ 65536 * ((-wA 0) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_betagamma H)
private lemma coneX_box_epsilonbeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (wB 0)) ∧ 65536 * ((wA 1) * (wB 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_lambda H)
private lemma coneX_box_epsilongamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))) ∧ 65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))) = (wA 0 * wB 1 - wA 1 * wB 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAB.1
private lemma coneX_box_epsilondelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_deltanu H)
private lemma coneX_box_epsilonepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_deltapi H)
private lemma coneX_box_epsilonzeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) ∧ 65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_epsilongamma H)
private lemma coneX_box_epsiloneta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) = (minorThreeExpr 0 1 2 u wA wB) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAB.2.2.2
private lemma coneX_box_epsilontheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (wB 3)) ∧ 65536 * ((wA 1) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_pi H)
private lemma coneX_box_epsiloniota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * (-wB 1)) ∧ 65536 * ((wA 3) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_betagamma H)
private lemma coneX_box_epsilonkappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))) ∧ 65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))) = (wA 1 * wB 3 - wA 3 * wB 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAB.2.2.2.2.1
private lemma coneX_box_epsilonlambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 3) * (-wA 0)) ∧ 65536 * ((wB 3) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_pi H) (coneX_box_betabeta H)
private lemma coneX_box_epsilonmu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * (wA 3)) ∧ 65536 * ((wB 0) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_omicron H)
private lemma coneX_box_epsilonnu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))) ∧ 65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))) = (-(wA 0 * wB 3 - wA 3 * wB 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAB.2.2.1)
private lemma coneX_box_epsilonxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_epsilonkappa H)
private lemma coneX_box_epsilonomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_epsilonnu H)
private lemma coneX_box_epsilonpi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) ∧ 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_epsilongamma H)
private lemma coneX_box_zetaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) = (minorThreeExpr 0 1 3 u wA wB) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAB.2.2.1
private lemma coneX_box_zetabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (wB 3)) ∧ 65536 * ((wA 2) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_pi H)
private lemma coneX_box_zetagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (wA 3)) ∧ 65536 * ((wB 2) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_omicron H)
private lemma coneX_box_zetadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))) ∧ 65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))) = (wA 2 * wB 3 - wA 3 * wB 2) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAB.2.2.2.2.2
private lemma coneX_box_zetaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))) ∧ 65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))) = (wA 0 * wB 2 - wA 2 * wB 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAB.2.1
private lemma coneX_box_zetazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_zetadelta H)
private lemma coneX_box_zetaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) ∧ 65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_epsilonnu H)
private lemma coneX_box_zetatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))) ∧ 65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_zetaepsilon H)
private lemma coneX_box_zetaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) = (minorThreeExpr 0 2 3 u wA wB) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAB.2.1
private lemma coneX_box_zetakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))) ∧ 65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))) = (-(wA 1 * wB 3 - wA 3 * wB 1)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAB.2.2.2.2.1)
private lemma coneX_box_zetalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_zetadelta H)
private lemma coneX_box_zetamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) ∧ 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_zetakappa H)
private lemma coneX_box_zetanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) ∧ 65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_deltanu H)
private lemma coneX_box_zetaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) ∧ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) = (minorThreeExpr 1 2 3 u wA wB) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAB.1
private lemma coneX_box_zetaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (-wC 2)) ∧ 65536 * ((wA 1) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_betadelta H)
private lemma coneX_box_zetapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (wC 1)) ∧ 65536 * ((wA 2) * (wC 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_xi H)
private lemma coneX_box_etaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))) ∧ 65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))) = (wA 1 * wC 2 - wA 2 * wC 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAC.2.2.2.1
private lemma coneX_box_etabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * (-wC 2)) ∧ 65536 * ((-wA 0) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_betadelta H)
private lemma coneX_box_etagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (wC 0)) ∧ 65536 * ((wA 2) * (wC 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_nu H)
private lemma coneX_box_etadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))) ∧ 65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))) = (-(wA 0 * wC 2 - wA 2 * wC 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAC.2.1)
private lemma coneX_box_etaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 1) * (-wA 0)) ∧ 65536 * ((wC 1) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_xi H) (coneX_box_betabeta H)
private lemma coneX_box_etazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (wC 0)) ∧ 65536 * ((wA 1) * (wC 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_nu H)
private lemma coneX_box_etaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))) ∧ 65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))) = (wA 0 * wC 1 - wA 1 * wC 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAC.1
private lemma coneX_box_etatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) ∧ 65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_etaalpha H)
private lemma coneX_box_etaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) ∧ 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_etadelta H)
private lemma coneX_box_etakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) ∧ 65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_etaeta H)
private lemma coneX_box_etalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) = (minorThreeExpr 0 1 2 u wA wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAC.2.2.2
private lemma coneX_box_etamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (wC 3)) ∧ 65536 * ((wA 1) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_betaalpha H)
private lemma coneX_box_etanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 1) * (wA 3)) ∧ 65536 * ((wC 1) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_xi H) (coneX_box_omicron H)
private lemma coneX_box_etaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))) ∧ 65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))) = (wA 1 * wC 3 - wA 3 * wC 1) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAC.2.2.2.2.1
private lemma coneX_box_etaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 3) * (-wA 0)) ∧ 65536 * ((wC 3) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betaalpha H) (coneX_box_betabeta H)
private lemma coneX_box_etapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 0) * (wA 3)) ∧ 65536 * ((wC 0) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_nu H) (coneX_box_omicron H)
private lemma coneX_box_thetaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))) ∧ 65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))) = (-(wA 0 * wC 3 - wA 3 * wC 0)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAC.2.2.1)
private lemma coneX_box_thetabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_etaxi H)
private lemma coneX_box_thetagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_thetaalpha H)
private lemma coneX_box_thetadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) ∧ 65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_etaeta H)
private lemma coneX_box_thetaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) = (minorThreeExpr 0 1 3 u wA wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAC.2.2.1
private lemma coneX_box_thetazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (wC 3)) ∧ 65536 * ((wA 2) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_betaalpha H)
private lemma coneX_box_thetaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * (-wC 2)) ∧ 65536 * ((wA 3) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_betadelta H)
private lemma coneX_box_thetatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))) ∧ 65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))) = (wA 2 * wC 3 - wA 3 * wC 2) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAC.2.2.2.2.2
private lemma coneX_box_thetaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))) ∧ 65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))) = (wA 0 * wC 2 - wA 2 * wC 0) := by ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.twoAC.2.1
private lemma coneX_box_thetakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_thetatheta H)
private lemma coneX_box_thetalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) ∧ 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_thetaalpha H)
private lemma coneX_box_thetamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))) ∧ 65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_thetaiota H)
private lemma coneX_box_thetanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) = (minorThreeExpr 0 2 3 u wA wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAC.2.1
private lemma coneX_box_thetaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))) ∧ 65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))) = (-(wA 1 * wC 3 - wA 3 * wC 1)) := by ring
  rw [hId]; exact scaled_abs_le_one (by rw [abs_neg]; exact H.hub.minors.twoAC.2.2.2.2.1)
private lemma coneX_box_thetaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_thetatheta H)
private lemma coneX_box_thetapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) ∧ 65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_thetaxi H)
private lemma coneX_box_iotaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) ∧ 65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_etaalpha H)
private lemma coneX_box_iotabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) ∧ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) = (minorThreeExpr 1 2 3 u wA wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUAC.1
private lemma coneX_box_iotagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_betaiota H)
private lemma coneX_box_iotadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_betamu H)
private lemma coneX_box_iotaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ∧ 65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_betaomicron H)
private lemma coneX_box_iotazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) = (minorThreeExpr 0 1 2 u wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUBC.2.2.2
private lemma coneX_box_iotaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) ∧ 65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_gammazeta H)
private lemma coneX_box_iotatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ∧ 65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_gammaiota H)
private lemma coneX_box_iotaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ∧ 65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betaomicron H)
private lemma coneX_box_iotakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) = (minorThreeExpr 0 1 3 u wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUBC.2.2.1
private lemma coneX_box_iotalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_gammapi H)
private lemma coneX_box_iotamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ∧ 65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_gammaiota H)
private lemma coneX_box_iotanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) ∧ 65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_deltaalpha H)
private lemma coneX_box_iotaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) ∧ 65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) = (minorThreeExpr 0 2 3 u wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUBC.2.1
private lemma coneX_box_iotaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ∧ 65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_gammapi H)
private lemma coneX_box_iotapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) ∧ 65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_deltazeta H)
private lemma coneX_box_kappaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ∧ 65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betaiota H)
private lemma coneX_box_kappabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) ∧ 65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) = (minorThreeExpr 1 2 3 u wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.threeUBC.1
private lemma coneX_box_kappagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) ∧ 65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_deltakappa H)
private lemma coneX_box_kappadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) ∧ 65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_deltaepsilon H)
private lemma coneX_box_kappaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) ∧ 65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_gammanu H)
private lemma coneX_box_kappazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) ∧ 65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_gammagamma H)
private lemma coneX_box_kappaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ∧ 65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ≤ ((65536 : Int) : ℝ) := by
  have hId : ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) = (-u 0 * minorThreeExpr 1 2 3 wA wB wC + u 1 * minorThreeExpr 0 2 3 wA wB wC - u 2 * minorThreeExpr 0 1 3 wA wB wC + u 3 * minorThreeExpr 0 1 2 wA wB wC) := by dsimp only [minorThreeExpr]; ring
  rw [hId]; exact scaled_abs_le_one H.hub.minors.fourABCU
private lemma coneX_box_kappatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * eps) ∧ 65536 * ((u 0) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_betaepsilon H)
private lemma coneX_box_kappaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * eps) ∧ 65536 * ((u 2) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_betaepsilon H)
private lemma coneX_box_kappakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * eps) ∧ 65536 * ((u 1) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_betaepsilon H)
private lemma coneX_box_kappalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * eps) ∧ 65536 * ((u 3) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betaepsilon H)
private lemma coneX_box_kappamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * (alpha * eps)) ∧ 65536 * ((u 0) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_betazeta H)
private lemma coneX_box_kappanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * (alpha * eps)) ∧ 65536 * ((u 1) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_betazeta H)
private lemma coneX_box_kappaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * (alpha * eps)) ∧ 65536 * ((u 2) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_betazeta H)
private lemma coneX_box_kappaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * (yMin 0)) ∧ 65536 * ((u 0) * (yMin 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_epsilon H)
private lemma coneX_box_kappapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * (yMin 1)) ∧ 65536 * ((u 1) * (yMin 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_zeta H)
private lemma coneX_box_lambdaalpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * (yMin 2)) ∧ 65536 * ((u 2) * (yMin 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_eta H)
private lemma coneX_box_lambdabeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (yMin 3)) ∧ 65536 * ((u 3) * (yMin 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_theta H)
private lemma coneX_box_lambdagamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * eps) ∧ 65536 * ((wA 1) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdadelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * eps) ∧ 65536 * ((wA 2) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdaepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 3) * eps) ∧ 65536 * ((wA 3) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_omicron H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdazeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 0) * (-wA 0)) ∧ 65536 * ((yMin 0) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_epsilon H) (coneX_box_betabeta H)
private lemma coneX_box_lambdaeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 1) * (wA 1)) ∧ 65536 * ((yMin 1) * (wA 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_zeta H) (coneX_box_iota H)
private lemma coneX_box_lambdatheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 2) * (wA 2)) ∧ 65536 * ((yMin 2) * (wA 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_eta H) (coneX_box_kappa H)
private lemma coneX_box_lambdaiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 3) * (wA 3)) ∧ 65536 * ((yMin 3) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_theta H) (coneX_box_omicron H)
private lemma coneX_box_lambdakappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * eps) ∧ 65536 * ((-wA 0) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdalambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wA 0) * (alpha * eps)) ∧ 65536 * ((-wA 0) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betabeta H) (coneX_box_betazeta H)
private lemma coneX_box_lambdamu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 1) * (alpha * eps)) ∧ 65536 * ((wA 1) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_iota H) (coneX_box_betazeta H)
private lemma coneX_box_lambdanu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wA 2) * (alpha * eps)) ∧ 65536 * ((wA 2) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_kappa H) (coneX_box_betazeta H)
private lemma coneX_box_lambdaxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wB 1) * eps) ∧ 65536 * ((-wB 1) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betagamma H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdaomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * eps) ∧ 65536 * ((wB 2) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_betaepsilon H)
private lemma coneX_box_lambdapi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 3) * eps) ∧ 65536 * ((wB 3) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_pi H) (coneX_box_betaepsilon H)
private lemma coneX_box_mualpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 0) * (wB 0)) ∧ 65536 * ((yMin 0) * (wB 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_epsilon H) (coneX_box_lambda H)
private lemma coneX_box_mubeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 1) * (-wB 1)) ∧ 65536 * ((yMin 1) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_zeta H) (coneX_box_betagamma H)
private lemma coneX_box_mugamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 2) * (wB 2)) ∧ 65536 * ((yMin 2) * (wB 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_eta H) (coneX_box_mu H)
private lemma coneX_box_mudelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 3) * (wB 3)) ∧ 65536 * ((yMin 3) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_theta H) (coneX_box_pi H)
private lemma coneX_box_muepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * eps) ∧ 65536 * ((wB 0) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_betaepsilon H)
private lemma coneX_box_muzeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 0) * (alpha * eps)) ∧ 65536 * ((wB 0) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_lambda H) (coneX_box_betazeta H)
private lemma coneX_box_mueta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wB 1) * (alpha * eps)) ∧ 65536 * ((-wB 1) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betagamma H) (coneX_box_betazeta H)
private lemma coneX_box_mutheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wB 2) * (alpha * eps)) ∧ 65536 * ((wB 2) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_mu H) (coneX_box_betazeta H)
private lemma coneX_box_muiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 1) * eps) ∧ 65536 * ((wC 1) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_xi H) (coneX_box_betaepsilon H)
private lemma coneX_box_mukappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wC 2) * eps) ∧ 65536 * ((-wC 2) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betadelta H) (coneX_box_betaepsilon H)
private lemma coneX_box_mulambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 3) * eps) ∧ 65536 * ((wC 3) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betaalpha H) (coneX_box_betaepsilon H)
private lemma coneX_box_mumu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 0) * (wC 0)) ∧ 65536 * ((yMin 0) * (wC 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_epsilon H) (coneX_box_nu H)
private lemma coneX_box_munu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 1) * (wC 1)) ∧ 65536 * ((yMin 1) * (wC 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_zeta H) (coneX_box_xi H)
private lemma coneX_box_muxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 2) * (-wC 2)) ∧ 65536 * ((yMin 2) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_eta H) (coneX_box_betadelta H)
private lemma coneX_box_muomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((yMin 3) * (wC 3)) ∧ 65536 * ((yMin 3) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_theta H) (coneX_box_betaalpha H)
private lemma coneX_box_mupi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 0) * eps) ∧ 65536 * ((wC 0) * eps) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_nu H) (coneX_box_betaepsilon H)
private lemma coneX_box_nualpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 0) * (alpha * eps)) ∧ 65536 * ((wC 0) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_nu H) (coneX_box_betazeta H)
private lemma coneX_box_nubeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((wC 1) * (alpha * eps)) ∧ 65536 * ((wC 1) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_xi H) (coneX_box_betazeta H)
private lemma coneX_box_nugamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((-wC 2) * (alpha * eps)) ∧ 65536 * ((-wC 2) * (alpha * eps)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_betadelta H) (coneX_box_betazeta H)
private lemma coneX_box_nudelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (-wA 0)) ∧ 65536 * ((u 3) * (-wA 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betabeta H)
private lemma coneX_box_nuepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * (wA 3)) ∧ 65536 * ((u 0) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_omicron H)
private lemma coneX_box_nuzeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wA 1)) ∧ 65536 * ((u 3) * (wA 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_iota H)
private lemma coneX_box_nueta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * (wA 3)) ∧ 65536 * ((u 1) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_omicron H)
private lemma coneX_box_nutheta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wA 2)) ∧ 65536 * ((u 3) * (wA 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_kappa H)
private lemma coneX_box_nuiota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * (wA 3)) ∧ 65536 * ((u 2) * (wA 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_omicron H)
private lemma coneX_box_nukappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wB 0)) ∧ 65536 * ((u 3) * (wB 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_lambda H)
private lemma coneX_box_nulambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * (wB 3)) ∧ 65536 * ((u 0) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_pi H)
private lemma coneX_box_numu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (-wB 1)) ∧ 65536 * ((u 3) * (-wB 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betagamma H)
private lemma coneX_box_nunu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * (wB 3)) ∧ 65536 * ((u 1) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_pi H)
private lemma coneX_box_nuxi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wB 2)) ∧ 65536 * ((u 3) * (wB 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_mu H)
private lemma coneX_box_nuomicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * (wB 3)) ∧ 65536 * ((u 2) * (wB 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_pi H)
private lemma coneX_box_nupi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wC 0)) ∧ 65536 * ((u 3) * (wC 0)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_nu H)
private lemma coneX_box_xialpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 0) * (wC 3)) ∧ 65536 * ((u 0) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_alpha H) (coneX_box_betaalpha H)
private lemma coneX_box_xibeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (wC 1)) ∧ 65536 * ((u 3) * (wC 1)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_xi H)
private lemma coneX_box_xigamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 1) * (wC 3)) ∧ 65536 * ((u 1) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_beta H) (coneX_box_betaalpha H)
private lemma coneX_box_xidelta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 3) * (-wC 2)) ∧ 65536 * ((u 3) * (-wC 2)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_delta H) (coneX_box_betadelta H)
private lemma coneX_box_xiepsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    ((-65536 : Int) : ℝ) ≤ 65536 * ((u 2) * (wC 3)) ∧ 65536 * ((u 2) * (wC 3)) ≤ ((65536 : Int) : ℝ) :=
  scaled_mul_box (coneX_box_gamma H) (coneX_box_betaalpha H)
def coneBaseSubZeta : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(22, (-1 : Int)), (23, (1 : Int)), (24, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (1 : Int)), (16, (1 : Int)), (19, (-1 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (191, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(97, (-1 : Int)), (98, (1 : Int)), (120, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(3, (-1 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(71, (-1 : Int)), (72, (-1 : Int)), (73, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(13, (1 : Int)), (16, (-1 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(9, (1 : Int)), (14, (1 : Int)), (17, (-1 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (169, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(71, (-1 : Int)), (72, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(25, (1 : Int)), (26, (1 : Int)), (48, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (2, (1 : Int)), (3, (1 : Int)), (151, (-2 : Int)), (152, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(146, (1 : Int)), (147, (-1 : Int)), (148, (1 : Int)), (149, (-1 : Int)), (150, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(197, (-1 : Int)), (198, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(94, (1 : Int)), (95, (1 : Int)), (96, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (-1 : Int)), (16, (-1 : Int)), (184, (-2 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (11, (1 : Int)), (15, (1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (180, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(22, (-1 : Int)), (23, (1 : Int))], rhs := (65536 : Int) })))))
def coneBaseSubEta : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(22, (1 : Int)), (23, (-1 : Int)), (24, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (-1 : Int)), (16, (-1 : Int)), (19, (1 : Int)), (185, (-2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (191, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(97, (1 : Int)), (98, (-1 : Int)), (120, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (-1 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(71, (1 : Int)), (72, (1 : Int)), (73, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(13, (-1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (185, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(9, (-1 : Int)), (14, (-1 : Int)), (17, (1 : Int)), (163, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (169, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(74, (1 : Int)), (75, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(25, (-1 : Int)), (26, (-1 : Int)), (48, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (2, (-1 : Int)), (3, (-1 : Int)), (151, (2 : Int)), (152, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(146, (-1 : Int)), (147, (1 : Int)), (148, (-1 : Int)), (149, (1 : Int)), (150, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(199, (1 : Int)), (200, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(94, (-1 : Int)), (95, (-1 : Int)), (96, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (1 : Int)), (19, (-1 : Int)), (185, (-2 : Int)), (191, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (11, (-1 : Int)), (15, (-1 : Int)), (174, (2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (180, (2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubTheta : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(25, (-1 : Int)), (26, (-1 : Int)), (27, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (1 : Int)), (13, (1 : Int)), (16, (1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (191, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(121, (-1 : Int)), (122, (-1 : Int)), (123, (-1 : Int)), (124, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(74, (-1 : Int)), (75, (-1 : Int)), (76, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(2, (1 : Int)), (3, (-1 : Int)), (151, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (14, (1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (169, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(74, (-1 : Int)), (75, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(49, (1 : Int)), (50, (-1 : Int)), (51, (-1 : Int)), (52, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (1, (1 : Int)), (3, (1 : Int)), (151, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(0, (1 : Int)), (2, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(199, (-1 : Int)), (200, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(97, (1 : Int)), (98, (-1 : Int)), (99, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(1, (-1 : Int)), (3, (-1 : Int)), (151, (-2 : Int)), (152, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (15, (1 : Int)), (18, (-1 : Int)), (173, (2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (180, (-2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubIota : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(25, (1 : Int)), (26, (1 : Int)), (27, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (184, (2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (191, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(121, (1 : Int)), (122, (1 : Int)), (123, (1 : Int)), (124, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (-1 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(74, (1 : Int)), (75, (1 : Int)), (76, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(9, (1 : Int)), (14, (-1 : Int)), (162, (-2 : Int)), (164, (-2 : Int)), (169, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (14, (-1 : Int)), (17, (1 : Int)), (162, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (169, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(64, (1 : Int)), (65, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(49, (-1 : Int)), (50, (1 : Int)), (51, (1 : Int)), (52, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (1, (-1 : Int)), (3, (-1 : Int)), (151, (2 : Int)), (153, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(1, (-1 : Int)), (3, (1 : Int)), (151, (1 : Int)), (152, (1 : Int)), (153, (2 : Int)), (154, (2 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(201, (1 : Int)), (202, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(97, (-1 : Int)), (98, (1 : Int)), (99, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(8, (-1 : Int)), (14, (-1 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (169, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (15, (-1 : Int)), (18, (1 : Int)), (173, (-2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (180, (2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubKappa : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(28, (-1 : Int)), (29, (-1 : Int)), (30, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (1 : Int)), (13, (1 : Int)), (19, (-1 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (192, (2 : Int)), (193, (2 : Int)), (194, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(107, (1 : Int)), (108, (-1 : Int)), (125, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (1 : Int)), (18, (-1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(77, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (80, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(9, (-1 : Int)), (17, (-1 : Int)), (163, (-2 : Int)), (169, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (9, (1 : Int)), (17, (-1 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (170, (-2 : Int)), (171, (2 : Int)), (172, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(64, (-1 : Int)), (65, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(35, (-1 : Int)), (36, (-1 : Int)), (53, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (1, (1 : Int)), (2, (1 : Int)), (155, (2 : Int)), (156, (2 : Int)), (157, (2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(0, (1 : Int)), (1, (1 : Int)), (2, (1 : Int)), (3, (2 : Int)), (155, (2 : Int)), (156, (2 : Int)), (157, (2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(201, (-1 : Int)), (202, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(100, (1 : Int)), (101, (1 : Int)), (102, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(8, (1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (169, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (11, (1 : Int)), (18, (-1 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (181, (2 : Int)), (182, (-2 : Int)), (183, (2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubLambda : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(28, (1 : Int)), (29, (1 : Int)), (30, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (-1 : Int)), (13, (-1 : Int)), (19, (1 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(107, (-1 : Int)), (108, (1 : Int)), (125, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (-1 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(77, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (80, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(11, (1 : Int)), (15, (-1 : Int)), (173, (2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (9, (-1 : Int)), (17, (1 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(117, (1 : Int)), (118, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(35, (1 : Int)), (36, (1 : Int)), (53, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (1, (-1 : Int)), (2, (-1 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(0, (-1 : Int)), (1, (-1 : Int)), (2, (-1 : Int)), (3, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (-131072 : Int) }) (.leaf { terms := [(203, (-1 : Int)), (204, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(100, (-1 : Int)), (101, (-1 : Int)), (102, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (-1 : Int)), (18, (1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (11, (-1 : Int)), (18, (1 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubMu : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(31, (1 : Int)), (32, (-1 : Int)), (33, (-1 : Int)), (34, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (2 : Int)), (1, (1 : Int)), (2, (1 : Int)), (3, (1 : Int)), (152, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(126, (-1 : Int)), (127, (-1 : Int)), (128, (-1 : Int)), (129, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(81, (-1 : Int)), (82, (1 : Int)), (83, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(11, (-1 : Int)), (18, (-1 : Int)), (173, (-2 : Int)), (174, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (2 : Int)), (11, (1 : Int)), (15, (1 : Int)), (18, (-1 : Int)), (173, (2 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(117, (-1 : Int)), (118, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(54, (-1 : Int)), (55, (-1 : Int)), (56, (-1 : Int)), (57, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (3, (-1 : Int)), (152, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (9, (1 : Int)), (14, (1 : Int)), (17, (-2 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(203, (1 : Int)), (204, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(103, (-1 : Int)), (104, (-1 : Int)), (105, (-1 : Int)), (106, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(18, (-1 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(12, (2 : Int)), (13, (1 : Int)), (16, (1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubNu : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(31, (-1 : Int)), (32, (1 : Int)), (33, (1 : Int)), (34, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-2 : Int)), (1, (-1 : Int)), (2, (-1 : Int)), (3, (-1 : Int)), (152, (2 : Int)), (153, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(126, (1 : Int)), (127, (1 : Int)), (128, (1 : Int)), (129, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (1 : Int)), (17, (1 : Int)), (162, (2 : Int)), (163, (2 : Int)), (164, (2 : Int)), (170, (-2 : Int)), (171, (2 : Int)), (172, (2 : Int))], rhs := (131072 : Int) }))) (.branch (.branch (.leaf { terms := [(81, (1 : Int)), (82, (-1 : Int)), (83, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (-1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-2 : Int)), (11, (-1 : Int)), (15, (-1 : Int)), (18, (1 : Int)), (173, (-2 : Int)), (174, (2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(110, (1 : Int)), (111, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(54, (1 : Int)), (55, (1 : Int)), (56, (1 : Int)), (57, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (-1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (17, (2 : Int)), (162, (2 : Int)), (163, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(205, (1 : Int)), (206, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(103, (1 : Int)), (104, (1 : Int)), (105, (1 : Int)), (106, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(13, (-1 : Int)), (16, (-1 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(12, (-2 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (1 : Int)), (184, (2 : Int)), (185, (-2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubXi : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (1, (2 : Int)), (2, (1 : Int)), (3, (1 : Int)), (151, (-2 : Int)), (152, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(130, (-1 : Int)), (131, (-1 : Int)), (132, (-1 : Int)), (133, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (-1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (-131072 : Int) }))) (.branch (.branch (.leaf { terms := [(61, (1 : Int)), (62, (1 : Int)), (84, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (-1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (11, (1 : Int)), (15, (1 : Int)), (18, (-2 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (180, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(110, (-1 : Int)), (111, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(58, (-1 : Int)), (59, (-1 : Int)), (60, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(10, (1 : Int)), (15, (-1 : Int)), (173, (2 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (2 : Int)), (9, (1 : Int)), (14, (1 : Int)), (17, (-1 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (169, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(205, (-1 : Int)), (206, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(107, (-1 : Int)), (108, (1 : Int)), (109, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(13, (1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (185, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(12, (1 : Int)), (13, (2 : Int)), (16, (1 : Int)), (19, (-1 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (191, (-2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubOmicron : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(35, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (1, (-2 : Int)), (2, (-1 : Int)), (3, (-1 : Int)), (151, (2 : Int)), (152, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(130, (1 : Int)), (131, (1 : Int)), (132, (1 : Int)), (133, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (1 : Int)), (18, (1 : Int)), (174, (2 : Int)), (175, (2 : Int)), (180, (2 : Int)), (181, (2 : Int)), (182, (-2 : Int)), (183, (2 : Int))], rhs := (131072 : Int) }))) (.branch (.branch (.leaf { terms := [(61, (-1 : Int)), (62, (-1 : Int)), (84, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (-1 : Int)), (18, (-1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (11, (-1 : Int)), (15, (-1 : Int)), (18, (2 : Int)), (174, (2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (180, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(97, (1 : Int)), (98, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(58, (1 : Int)), (59, (1 : Int)), (60, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(10, (-1 : Int)), (18, (-1 : Int)), (173, (-2 : Int)), (180, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-2 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (17, (1 : Int)), (163, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (169, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(207, (1 : Int)), (208, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(107, (1 : Int)), (108, (-1 : Int)), (109, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(2, (-1 : Int)), (3, (-1 : Int)), (151, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(12, (-1 : Int)), (13, (-2 : Int)), (16, (-1 : Int)), (19, (1 : Int)), (185, (-2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (191, (2 : Int))], rhs := (131072 : Int) }) .empty))))
def coneBaseSubPi : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf { terms := [(38, (1 : Int)), (39, (-1 : Int)), (40, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (1, (1 : Int)), (2, (2 : Int)), (3, (1 : Int)), (151, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(134, (-1 : Int)), (135, (-1 : Int)), (136, (-1 : Int)), (137, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (-1 : Int)), (18, (-1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (-131072 : Int) }))) (.branch (.branch (.leaf { terms := [(85, (-1 : Int)), (86, (-1 : Int)), (87, (-1 : Int)), (88, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (-1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (11, (2 : Int)), (15, (1 : Int)), (18, (-1 : Int)), (173, (2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (180, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(97, (-1 : Int)), (98, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(61, (-1 : Int)), (62, (-1 : Int)), (63, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (1 : Int)), (16, (-1 : Int)), (184, (-2 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (9, (2 : Int)), (14, (1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (169, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(207, (-1 : Int)), (208, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(110, (-1 : Int)), (111, (-1 : Int)), (112, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(9, (-1 : Int)), (14, (-1 : Int)), (162, (-2 : Int)), (164, (-2 : Int)), (169, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(12, (1 : Int)), (13, (1 : Int)), (16, (1 : Int)), (19, (-2 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (191, (-2 : Int))], rhs := (131072 : Int) }) .empty))))
def mkConeBaseSubAlpha (rHead : BaseRow) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf rHead) (.leaf { terms := [(12, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (2 : Int)), (184, (2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (191, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(110, (1 : Int)), (111, (1 : Int)), (112, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(9, (1 : Int)), (17, (-1 : Int)), (163, (-2 : Int)), (169, (-2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(61, (1 : Int)), (62, (1 : Int)), (63, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(12, (-1 : Int)), (19, (-1 : Int)), (185, (-2 : Int)), (191, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (9, (-2 : Int)), (14, (-1 : Int)), (17, (1 : Int)), (162, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (169, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(209, (1 : Int)), (210, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(38, (-1 : Int)), (39, (1 : Int)), (40, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (1, (-1 : Int)), (2, (-2 : Int)), (3, (-1 : Int)), (151, (2 : Int)), (153, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(134, (1 : Int)), (135, (1 : Int)), (136, (1 : Int)), (137, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (1 : Int)), (19, (1 : Int)), (184, (2 : Int)), (186, (2 : Int)), (191, (2 : Int)), (192, (2 : Int)), (193, (2 : Int)), (194, (-2 : Int))], rhs := (131072 : Int) }))) (.branch (.branch (.leaf { terms := [(85, (1 : Int)), (86, (1 : Int)), (87, (1 : Int)), (88, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (3, (-1 : Int)), (152, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (11, (-2 : Int)), (15, (-1 : Int)), (18, (1 : Int)), (173, (-2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (180, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(45, (1 : Int)), (46, (1 : Int))], rhs := (65536 : Int) })))))
def mkConeBaseSubBeta (rHead : BaseRow) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf rHead) (.leaf { terms := [(12, (1 : Int)), (13, (1 : Int)), (16, (2 : Int)), (19, (-1 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int)), (192, (2 : Int)), (193, (2 : Int)), (194, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(113, (-1 : Int)), (114, (-1 : Int)), (115, (-1 : Int)), (116, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(11, (-1 : Int)), (15, (-1 : Int)), (173, (2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(64, (-1 : Int)), (65, (1 : Int)), (66, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(1, (1 : Int)), (3, (-1 : Int)), (151, (-2 : Int)), (152, (-2 : Int)), (154, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (9, (1 : Int)), (14, (2 : Int)), (17, (-1 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int)), (170, (-2 : Int)), (171, (2 : Int)), (172, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(209, (-1 : Int)), (210, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(41, (1 : Int)), (42, (-1 : Int)), (43, (-1 : Int)), (44, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (1 : Int)), (1, (1 : Int)), (2, (1 : Int)), (3, (2 : Int)), (155, (2 : Int)), (156, (2 : Int)), (157, (2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(138, (-1 : Int)), (139, (-1 : Int)), (140, (-1 : Int)), (141, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (-1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (-131072 : Int) }))) (.branch (.branch (.leaf { terms := [(71, (1 : Int)), (72, (1 : Int)), (89, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(14, (-1 : Int)), (17, (1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (1 : Int)), (11, (1 : Int)), (15, (2 : Int)), (18, (-1 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int)), (181, (2 : Int)), (182, (-2 : Int)), (183, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(45, (-1 : Int)), (46, (-1 : Int))], rhs := (65536 : Int) })))))
def mkConeBaseSubGamma (rHead : BaseRow) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf rHead) (.leaf { terms := [(12, (-1 : Int)), (13, (-1 : Int)), (16, (-2 : Int)), (19, (1 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(113, (1 : Int)), (114, (1 : Int)), (115, (1 : Int)), (116, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(11, (1 : Int)), (18, (-1 : Int)), (173, (-2 : Int)), (174, (-2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(64, (1 : Int)), (65, (-1 : Int)), (66, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(8, (1 : Int)), (14, (-1 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (169, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (9, (-1 : Int)), (14, (-2 : Int)), (17, (1 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int)), (170, (2 : Int)), (171, (-2 : Int)), (172, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(211, (-1 : Int)), (212, (-1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(41, (-1 : Int)), (42, (1 : Int)), (43, (1 : Int)), (44, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(0, (-1 : Int)), (1, (-1 : Int)), (2, (-1 : Int)), (3, (-2 : Int)), (155, (-2 : Int)), (156, (-2 : Int)), (157, (-2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(138, (1 : Int)), (139, (1 : Int)), (140, (1 : Int)), (141, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(195, (-1 : Int)), (196, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(71, (-1 : Int)), (72, (-1 : Int)), (89, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(17, (-1 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(10, (-1 : Int)), (11, (-1 : Int)), (15, (-2 : Int)), (18, (1 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(35, (1 : Int)), (36, (1 : Int))], rhs := (65536 : Int) })))))
def mkConeBaseSubDelta (rHead : BaseRow) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf rHead) (.leaf { terms := [(13, (1 : Int)), (16, (1 : Int)), (19, (-1 : Int)), (184, (-2 : Int)), (185, (2 : Int)), (186, (-2 : Int)), (187, (-2 : Int)), (188, (-2 : Int)), (189, (2 : Int)), (190, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(117, (-1 : Int)), (118, (-1 : Int)), (119, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(16, (-1 : Int)), (19, (1 : Int)), (184, (-2 : Int)), (186, (-2 : Int)), (191, (-2 : Int)), (192, (-2 : Int)), (193, (-2 : Int)), (194, (2 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (70, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(8, (-1 : Int)), (17, (-1 : Int)), (162, (-2 : Int)), (169, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (1 : Int)), (9, (1 : Int)), (14, (1 : Int)), (162, (-2 : Int)), (163, (-2 : Int)), (164, (-2 : Int)), (165, (2 : Int)), (166, (-2 : Int)), (167, (-2 : Int)), (168, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(211, (1 : Int)), (212, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(45, (-1 : Int)), (46, (-1 : Int)), (47, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(1, (1 : Int)), (2, (1 : Int)), (3, (1 : Int)), (152, (-2 : Int)), (153, (-2 : Int)), (154, (-2 : Int)), (158, (-2 : Int)), (159, (-2 : Int)), (160, (-2 : Int)), (161, (-2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(142, (-1 : Int)), (143, (-1 : Int)), (144, (-1 : Int)), (145, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(195, (1 : Int)), (196, (1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(90, (-1 : Int)), (91, (-1 : Int)), (92, (-1 : Int)), (93, (1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(10, (-1 : Int)), (15, (-1 : Int)), (173, (2 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(11, (1 : Int)), (15, (1 : Int)), (18, (-1 : Int)), (173, (2 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (176, (-2 : Int)), (177, (2 : Int)), (178, (-2 : Int)), (179, (-2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(35, (-1 : Int)), (36, (-1 : Int))], rhs := (65536 : Int) })))))
def mkConeBaseSubEpsilon (rHead : BaseRow) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (.leaf rHead) (.leaf { terms := [(13, (-1 : Int)), (16, (-1 : Int)), (19, (1 : Int)), (184, (2 : Int)), (185, (-2 : Int)), (186, (2 : Int)), (187, (2 : Int)), (188, (2 : Int)), (189, (-2 : Int)), (190, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(117, (1 : Int)), (118, (1 : Int)), (119, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(19, (-1 : Int))], rhs := (0 : Int) }))) (.branch (.branch (.leaf { terms := [(67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (70, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(15, (-1 : Int)), (18, (-1 : Int)), (174, (-2 : Int)), (175, (-2 : Int)), (180, (-2 : Int)), (181, (-2 : Int)), (182, (2 : Int)), (183, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(8, (-1 : Int)), (9, (-1 : Int)), (14, (-1 : Int)), (162, (2 : Int)), (163, (2 : Int)), (164, (2 : Int)), (165, (-2 : Int)), (166, (2 : Int)), (167, (2 : Int)), (168, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(71, (1 : Int)), (72, (1 : Int))], rhs := (65536 : Int) })))) (.branch (.branch (.branch (.leaf { terms := [(45, (1 : Int)), (46, (1 : Int)), (47, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(1, (-1 : Int)), (2, (-1 : Int)), (3, (-1 : Int)), (152, (2 : Int)), (153, (2 : Int)), (154, (2 : Int)), (158, (2 : Int)), (159, (2 : Int)), (160, (2 : Int)), (161, (2 : Int))], rhs := (131072 : Int) })) (.branch (.leaf { terms := [(142, (1 : Int)), (143, (1 : Int)), (144, (1 : Int)), (145, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(197, (1 : Int)), (198, (-1 : Int))], rhs := (65536 : Int) }))) (.branch (.branch (.leaf { terms := [(90, (1 : Int)), (91, (1 : Int)), (92, (1 : Int)), (93, (-1 : Int))], rhs := (0 : Int) }) (.leaf { terms := [(10, (1 : Int)), (18, (-1 : Int)), (173, (-2 : Int)), (180, (-2 : Int))], rhs := (0 : Int) })) (.branch (.leaf { terms := [(11, (-1 : Int)), (15, (-1 : Int)), (18, (1 : Int)), (173, (-2 : Int)), (174, (2 : Int)), (175, (2 : Int)), (176, (2 : Int)), (177, (-2 : Int)), (178, (2 : Int)), (179, (2 : Int))], rhs := (131072 : Int) }) (.leaf { terms := [(22, (1 : Int)), (23, (-1 : Int))], rhs := (65536 : Int) })))))
def mkConeBaseTr (aLoNum aLoDen aHiNum aHiDen rNum rRhs : Int) : BinTrie BaseRow :=
  (.branch (.branch (.branch (.branch (mkConeBaseSubAlpha { terms := [(20, aLoNum), (21, -aLoDen)], rhs := 0 }) coneBaseSubIota) (.branch (mkConeBaseSubEpsilon { terms := [(1, rNum), (2, rNum)], rhs := rRhs }) coneBaseSubNu)) (.branch (.branch (mkConeBaseSubGamma { terms := [(0, rNum), (1, rNum)], rhs := rRhs }) coneBaseSubLambda) (.branch coneBaseSubEta coneBaseSubOmicron))) (.branch (.branch (.branch (mkConeBaseSubBeta { terms := [(20, -aHiNum), (21, aHiDen)], rhs := 0 }) coneBaseSubKappa) (.branch coneBaseSubZeta coneBaseSubXi)) (.branch (.branch (mkConeBaseSubDelta { terms := [(0, rNum), (2, rNum)], rhs := rRhs }) coneBaseSubMu) (.branch coneBaseSubTheta coneBaseSubPi))))
def coneMulSubAlpha : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 22, leftIdx := 18, rightIdx := 19 })) (.leaf (some { prodIdx := 191, leftIdx := 12, rightIdx := 20 }))) (.branch (.leaf (some { prodIdx := 117, leftIdx := 9, rightIdx := 16 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 69, leftIdx := 2, rightIdx := 66 })) .empty) (.branch (.leaf (some { prodIdx := 159, leftIdx := 1, rightIdx := 5 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 45, leftIdx := 11, rightIdx := 16 })) (.leaf (some { prodIdx := 207, leftIdx := 3, rightIdx := 12 }))) (.branch (.leaf (some { prodIdx := 140, leftIdx := 3, rightIdx := 48 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 94, leftIdx := 8, rightIdx := 19 })) .empty) (.branch (.leaf (some { prodIdx := 175, leftIdx := 15, rightIdx := 20 })) .empty))))
def coneMulSubBeta : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 23, leftIdx := 11, rightIdx := 13 })) (.leaf (some { prodIdx := 192, leftIdx := 12, rightIdx := 21 }))) (.branch (.leaf (some { prodIdx := 118, leftIdx := 14, rightIdx := 19 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 71, leftIdx := 8, rightIdx := 15 })) .empty) (.branch (.leaf (some { prodIdx := 160, leftIdx := 2, rightIdx := 6 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 46, leftIdx := 15, rightIdx := 19 })) (.leaf (some { prodIdx := 208, leftIdx := 0, rightIdx := 16 }))) (.branch (.leaf (some { prodIdx := 142, leftIdx := 1, rightIdx := 47 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 95, leftIdx := 9, rightIdx := 13 })) .empty) (.branch (.leaf (some { prodIdx := 176, leftIdx := 4, rightIdx := 10 })) .empty))))
def coneMulSubGamma : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 25, leftIdx := 10, rightIdx := 19 })) (.leaf (some { prodIdx := 193, leftIdx := 13, rightIdx := 21 }))) (.branch (.leaf (some { prodIdx := 121, leftIdx := 0, rightIdx := 119 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 72, leftIdx := 14, rightIdx := 18 })) .empty) (.branch (.leaf (some { prodIdx := 161, leftIdx := 3, rightIdx := 7 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 49, leftIdx := 17, rightIdx := 47 })) (.leaf (some { prodIdx := 209, leftIdx := 3, rightIdx := 13 }))) (.branch (.leaf (some { prodIdx := 143, leftIdx := 2, rightIdx := 53 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 97, leftIdx := 17, rightIdx := 19 })) .empty) (.branch (.leaf (some { prodIdx := 177, leftIdx := 5, rightIdx := 18 })) .empty))))
def coneMulSubDelta : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 26, leftIdx := 11, rightIdx := 12 })) (.leaf (some { prodIdx := 194, leftIdx := 19, rightIdx := 21 }))) (.branch (.leaf (some { prodIdx := 122, leftIdx := 2, rightIdx := 112 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 74, leftIdx := 15, rightIdx := 17 })) .empty) (.branch (.leaf (some { prodIdx := 162, leftIdx := 8, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 50, leftIdx := 9, rightIdx := 40 })) (.leaf (some { prodIdx := 210, leftIdx := 1, rightIdx := 16 }))) (.branch (.leaf (some { prodIdx := 144, leftIdx := 3, rightIdx := 24 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 98, leftIdx := 9, rightIdx := 12 })) .empty) (.branch (.leaf (some { prodIdx := 178, leftIdx := 6, rightIdx := 11 })) .empty))))
def coneMulSubEpsilon : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 28, leftIdx := 10, rightIdx := 13 })) (.leaf (some { prodIdx := 195, leftIdx := 3, rightIdx := 17 }))) (.branch (.leaf (some { prodIdx := 123, leftIdx := 3, rightIdx := 120 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 75, leftIdx := 10, rightIdx := 14 })) .empty) (.branch (.leaf (some { prodIdx := 163, leftIdx := 9, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 51, leftIdx := 14, rightIdx := 48 })) (.leaf (some { prodIdx := 211, leftIdx := 3, rightIdx := 19 }))) (.branch (.leaf (some { prodIdx := 146, leftIdx := 0, rightIdx := 57 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 100, leftIdx := 13, rightIdx := 17 })) .empty) (.branch (.leaf (some { prodIdx := 179, leftIdx := 7, rightIdx := 15 })) .empty))))
def coneMulSubZeta : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 29, leftIdx := 12, rightIdx := 18 })) (.leaf (some { prodIdx := 196, leftIdx := 0, rightIdx := 14 }))) (.branch (.leaf (some { prodIdx := 126, leftIdx := 1, rightIdx := 119 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 77, leftIdx := 0, rightIdx := 73 })) .empty) (.branch (.leaf (some { prodIdx := 164, leftIdx := 14, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 54, leftIdx := 8, rightIdx := 47 })) (.leaf (some { prodIdx := 212, leftIdx := 2, rightIdx := 16 }))) (.branch (.leaf (some { prodIdx := 147, leftIdx := 1, rightIdx := 52 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 101, leftIdx := 8, rightIdx := 12 })) .empty) (.branch (.leaf (some { prodIdx := 180, leftIdx := 10, rightIdx := 20 })) .empty))))
def coneMulSubEta : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 31, leftIdx := 17, rightIdx := 24 })) (.leaf (some { prodIdx := 197, leftIdx := 3, rightIdx := 8 }))) (.branch (.leaf (some { prodIdx := 127, leftIdx := 2, rightIdx := 125 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 78, leftIdx := 1, rightIdx := 76 })) .empty) (.branch (.leaf (some { prodIdx := 165, leftIdx := 4, rightIdx := 17 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 55, leftIdx := 9, rightIdx := 53 })) .empty) (.branch (.leaf (some { prodIdx := 148, leftIdx := 2, rightIdx := 44 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 103, leftIdx := 0, rightIdx := 96 })) .empty) (.branch (.leaf (some { prodIdx := 181, leftIdx := 10, rightIdx := 21 })) .empty))))
def coneMulSubTheta : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 32, leftIdx := 8, rightIdx := 27 })) (.leaf (some { prodIdx := 198, leftIdx := 1, rightIdx := 14 }))) (.branch (.leaf (some { prodIdx := 128, leftIdx := 3, rightIdx := 96 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 79, leftIdx := 3, rightIdx := 66 })) .empty) (.branch (.leaf (some { prodIdx := 166, leftIdx := 5, rightIdx := 8 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 56, leftIdx := 14, rightIdx := 24 })) .empty) (.branch (.leaf (some { prodIdx := 149, leftIdx := 3, rightIdx := 34 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 104, leftIdx := 1, rightIdx := 99 })) .empty) (.branch (.leaf (some { prodIdx := 182, leftIdx := 18, rightIdx := 21 })) .empty))))
def coneMulSubIota : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 33, leftIdx := 9, rightIdx := 30 })) (.leaf (some { prodIdx := 199, leftIdx := 3, rightIdx := 9 }))) (.branch (.leaf (some { prodIdx := 130, leftIdx := 0, rightIdx := 24 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 81, leftIdx := 9, rightIdx := 15 })) .empty) (.branch (.leaf (some { prodIdx := 167, leftIdx := 6, rightIdx := 9 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 58, leftIdx := 8, rightIdx := 11 })) .empty) (.branch (.leaf (some { prodIdx := 151, leftIdx := 0, rightIdx := 20 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 105, leftIdx := 2, rightIdx := 102 })) .empty) (.branch (.leaf (some { prodIdx := 183, leftIdx := 11, rightIdx := 21 })) .empty))))
def coneMulSubKappa : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 35, leftIdx := 16, rightIdx := 18 })) (.leaf (some { prodIdx := 200, leftIdx := 2, rightIdx := 14 }))) (.branch (.leaf (some { prodIdx := 131, leftIdx := 1, rightIdx := 27 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 82, leftIdx := 11, rightIdx := 14 })) .empty) (.branch (.leaf (some { prodIdx := 168, leftIdx := 7, rightIdx := 14 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 59, leftIdx := 9, rightIdx := 18 })) .empty) (.branch (.leaf (some { prodIdx := 152, leftIdx := 2, rightIdx := 20 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 107, leftIdx := 8, rightIdx := 16 })) .empty) (.branch (.leaf (some { prodIdx := 184, leftIdx := 13, rightIdx := 20 })) .empty))))
def coneMulSubLambda : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 36, leftIdx := 13, rightIdx := 15 })) (.leaf (some { prodIdx := 201, leftIdx := 3, rightIdx := 10 }))) (.branch (.leaf (some { prodIdx := 132, leftIdx := 2, rightIdx := 30 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 85, leftIdx := 0, rightIdx := 83 })) .empty) (.branch (.leaf (some { prodIdx := 169, leftIdx := 17, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 61, leftIdx := 11, rightIdx := 17 })) .empty) (.branch (.leaf (some { prodIdx := 153, leftIdx := 1, rightIdx := 20 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 108, leftIdx := 13, rightIdx := 14 })) .empty) (.branch (.leaf (some { prodIdx := 185, leftIdx := 19, rightIdx := 20 })) .empty))))
def coneMulSubMu : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 38, leftIdx := 10, rightIdx := 16 })) (.leaf (some { prodIdx := 202, leftIdx := 0, rightIdx := 15 }))) (.branch (.leaf (some { prodIdx := 134, leftIdx := 0, rightIdx := 37 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 86, leftIdx := 2, rightIdx := 76 })) .empty) (.branch (.leaf (some { prodIdx := 170, leftIdx := 17, rightIdx := 21 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 62, leftIdx := 9, rightIdx := 10 })) .empty) (.branch (.leaf (some { prodIdx := 154, leftIdx := 3, rightIdx := 20 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 110, leftIdx := 16, rightIdx := 17 })) .empty) (.branch (.leaf (some { prodIdx := 186, leftIdx := 16, rightIdx := 20 })) .empty))))
def coneMulSubNu : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 39, leftIdx := 12, rightIdx := 15 })) (.leaf (some { prodIdx := 203, leftIdx := 3, rightIdx := 18 }))) (.branch (.leaf (some { prodIdx := 135, leftIdx := 1, rightIdx := 40 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 87, leftIdx := 3, rightIdx := 84 })) .empty) (.branch (.leaf (some { prodIdx := 171, leftIdx := 8, rightIdx := 21 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 64, leftIdx := 17, rightIdx := 18 })) .empty) (.branch (.leaf (some { prodIdx := 155, leftIdx := 0, rightIdx := 21 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 111, leftIdx := 12, rightIdx := 14 })) .empty) (.branch (.leaf (some { prodIdx := 187, leftIdx := 4, rightIdx := 12 })) .empty))))
def coneMulSubXi : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 41, leftIdx := 17, rightIdx := 37 })) (.leaf (some { prodIdx := 204, leftIdx := 1, rightIdx := 15 }))) (.branch (.leaf (some { prodIdx := 136, leftIdx := 3, rightIdx := 30 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 90, leftIdx := 1, rightIdx := 83 })) .empty) (.branch (.leaf (some { prodIdx := 172, leftIdx := 9, rightIdx := 21 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 65, leftIdx := 8, rightIdx := 10 })) .empty) (.branch (.leaf (some { prodIdx := 156, leftIdx := 1, rightIdx := 21 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 113, leftIdx := 0, rightIdx := 109 })) .empty) (.branch (.leaf (some { prodIdx := 188, leftIdx := 5, rightIdx := 13 })) .empty))))
def coneMulSubOmicron : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 42, leftIdx := 8, rightIdx := 40 })) (.leaf (some { prodIdx := 205, leftIdx := 3, rightIdx := 11 }))) (.branch (.leaf (some { prodIdx := 138, leftIdx := 0, rightIdx := 47 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 91, leftIdx := 2, rightIdx := 89 })) .empty) (.branch (.leaf (some { prodIdx := 173, leftIdx := 18, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 67, leftIdx := 0, rightIdx := 60 })) .empty) (.branch (.leaf (some { prodIdx := 157, leftIdx := 2, rightIdx := 21 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 114, leftIdx := 1, rightIdx := 112 })) .empty) (.branch (.leaf (some { prodIdx := 189, leftIdx := 6, rightIdx := 19 })) .empty))))
def coneMulSubPi : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch (.leaf (some { prodIdx := 43, leftIdx := 14, rightIdx := 30 })) (.leaf (some { prodIdx := 206, leftIdx := 2, rightIdx := 15 }))) (.branch (.leaf (some { prodIdx := 139, leftIdx := 2, rightIdx := 40 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 92, leftIdx := 3, rightIdx := 60 })) .empty) (.branch (.leaf (some { prodIdx := 174, leftIdx := 11, rightIdx := 20 })) .empty))) (.branch (.branch (.branch (.leaf (some { prodIdx := 68, leftIdx := 1, rightIdx := 63 })) .empty) (.branch (.leaf (some { prodIdx := 158, leftIdx := 0, rightIdx := 4 })) .empty)) (.branch (.branch (.leaf (some { prodIdx := 115, leftIdx := 3, rightIdx := 102 })) .empty) (.branch (.leaf (some { prodIdx := 190, leftIdx := 7, rightIdx := 16 })) .empty))))
def coneThreeVsOneMulTr : BinTrie (Option MulNode) :=
  (.branch (.branch (.branch (.branch coneMulSubAlpha coneMulSubIota) (.branch coneMulSubEpsilon coneMulSubNu)) (.branch (.branch coneMulSubGamma coneMulSubLambda) (.branch coneMulSubEta coneMulSubOmicron))) (.branch (.branch (.branch coneMulSubBeta coneMulSubKappa) (.branch coneMulSubZeta coneMulSubXi)) (.branch (.branch coneMulSubDelta coneMulSubMu) (.branch coneMulSubTheta coneMulSubPi))))
def coneLoSubAlphaCaseA : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubAlphaCaseA : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubAlphaCaseB : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubAlphaCaseB : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubBeta : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubBeta : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubGamma : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubGamma : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubDelta : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubDelta : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def mkConeLoSubEpsilon (epsVal : Int) : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf epsVal) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def mkConeHiSubEpsilon (epsVal : Int) : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf epsVal) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def mkConeLoSubZeta (gamVal : Int) : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf gamVal) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def mkConeHiSubZeta (gamVal : Int) : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf gamVal) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubEta : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubEta : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubTheta : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubTheta : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubIota : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubIota : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubKappa : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubKappa : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubLambda : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubLambda : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubMu : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubMu : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubNu : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubNu : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubXi : IntTrie := (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubXi : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubOmicron : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubOmicron : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def coneLoSubPi : IntTrie := (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))))
def coneHiSubPi : IntTrie := (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))))
def mkConeCaseALoTr (epsLoI gamLoI : Int) : IntTrie :=
  (.branch (.branch (.branch (.branch coneLoSubAlphaCaseA coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) (.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))))
def mkConeCaseAHiTr (epsHiI gamHiI : Int) : IntTrie :=
  (.branch (.branch (.branch (.branch coneHiSubAlphaCaseA coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) (.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))))
def mkConeCaseBLoTr (epsLoI gamLoI : Int) : IntTrie :=
  (.branch (.branch (.branch (.branch coneLoSubAlphaCaseB coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) (.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))))
def mkConeCaseBHiTr (epsHiI gamHiI : Int) : IntTrie :=
  (.branch (.branch (.branch (.branch coneHiSubAlphaCaseB coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) (.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))))

private structure ConeThreeVsOneHyp (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ)
    (aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int) : Prop where
  box : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI
  rowZeroValid : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(20, aLoNum), (21, -aLoDen)], rhs := 0 }
  rowOneValid : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(20, -aHiNum), (21, aHiDen)], rhs := 0 }
  rowTwoValid : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(0, rNum), (1, rNum)], rhs := rRhs }
  rowThreeValid : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(0, rNum), (2, rNum)], rhs := rRhs }
  rowFourValid : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(1, rNum), (2, rNum)], rhs := rRhs }
  uWlog : u 0 - u 2 ≤ 0
  uDir : -(u 0 * (-eps / 2) + u 1 * (1 / 2 - eps) + u 2 * (-eps / 2) + u 3 * (-(1 / 2 + eps))) ≤ 0
  uWidPos : (∑ r : Fin 4, u r * (coneRefMat eps alpha 3 r - yMin r)) ≤ 1
  uWidNeg : -(∑ r : Fin 4, u r * (coneRefMat eps alpha 3 r - yMin r)) ≤ -1
  wAChordPos : (∑ r : Fin 4, wA r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 0 r)) ≤ 1
  wAChordNeg : -(∑ r : Fin 4, wA r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 0 r)) ≤ -1
  wBChordPos : (∑ r : Fin 4, wB r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 1 r)) ≤ 1
  wBChordNeg : -(∑ r : Fin 4, wB r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 1 r)) ≤ -1
  wCChordPos : (∑ r : Fin 4, wC r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 2 r)) ≤ 1
  wCChordNeg : -(∑ r : Fin 4, wC r * (coneRefMat eps alpha 3 r - coneRefMat eps alpha 2 r)) ≤ -1
  uSup : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, u r * (chordEndpoint (coneRefMat eps alpha) isB idx r - coneRefMat eps alpha 3 r)) ≤ 0
  wASup : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wA r * (chordEndpoint (coneRefMat eps alpha) isB idx r - coneRefMat eps alpha 3 r)) ≤ 0
  wBSup : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wB r * (chordEndpoint (coneRefMat eps alpha) isB idx r - coneRefMat eps alpha 3 r)) ≤ 0
  wCSup : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wC r * (chordEndpoint (coneRefMat eps alpha) isB idx r - coneRefMat eps alpha 3 r)) ≤ 0
  wAMin : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wA r * (coneRefMat eps alpha 0 r - chordEndpoint (coneRefMat eps alpha) isB idx r)) ≤ 0
  wBMin : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wB r * (coneRefMat eps alpha 1 r - chordEndpoint (coneRefMat eps alpha) isB idx r)) ≤ 0
  wCMin : ∀ (isB : Bool) (idx : Fin 4),
      (∑ r : Fin 4, wC r * (coneRefMat eps alpha 2 r - chordEndpoint (coneRefMat eps alpha) isB idx r)) ≤ 0
  wAPolar : ∀ (isB : Bool) (idx : Fin 4),
      |∑ r : Fin 4, wA r * (chordEndpoint (coneRefMat eps alpha) isB idx r - yMin r)| ≤ 1
  wBPolar : ∀ (isB : Bool) (idx : Fin 4),
      |∑ r : Fin 4, wB r * (chordEndpoint (coneRefMat eps alpha) isB idx r - yMin r)| ≤ 1
  wCPolar : ∀ (isB : Bool) (idx : Fin 4),
      |∑ r : Fin 4, wC r * (chordEndpoint (coneRefMat eps alpha) isB idx r - yMin r)| ≤ 1
  uPolar : ∀ (isB : Bool) (idx : Fin 4),
      |∑ r : Fin 4, u r * (chordEndpoint (coneRefMat eps alpha) isB idx r - yMin r)| ≤ 1

private lemma coneBaseSub_valid_alpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) (mkConeBaseSubAlpha { terms := [(20, aLoNum), (21, -aLoDen)], rhs := 0 }) :=
  ⟨⟨⟨⟨H.rowZeroValid, baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaomicron, coneX_val_etapi, coneX_val_thetaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaxi, coneX_val_deltaomicron, coneX_val_deltapi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoCU.2.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xibeta, coneX_val_xigamma]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaeta, coneX_val_gammatheta, coneX_val_gammaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotaeta, coneX_val_iotatheta, coneX_val_iotaiota, coneX_val_iotakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wCChordPos (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetazeta, coneX_val_zetaeta, coneX_val_zetatheta, coneX_val_zetaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBC.2.2.2.2.2).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaxi, coneX_val_gammaomicron]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_beta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) (mkConeBaseSubBeta { terms := [(20, -aHiNum), (21, aHiDen)], rhs := 0 }) :=
  ⟨⟨⟨⟨H.rowOneValid, baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetabeta, coneX_val_thetagamma, coneX_val_thetadelta, coneX_val_thetaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_pi, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonalpha, coneX_val_epsilonbeta, coneX_val_epsilongamma]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_beta, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoCU.2.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xibeta, coneX_val_xigamma]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammakappa, coneX_val_gammalambda, coneX_val_gammamu, coneX_val_gammanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotalambda, coneX_val_iotamu, coneX_val_iotanu, coneX_val_iotaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wCChordNeg (show (131072 : ℝ) * (-1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota, coneX_val_zetakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBC.2.2.2.2.2)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaxi, coneX_val_gammaomicron]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_gamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) (mkConeBaseSubGamma { terms := [(0, rNum), (1, rNum)], rhs := rRhs }) :=
  ⟨⟨⟨⟨H.rowTwoValid, baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetabeta, coneX_val_thetagamma, coneX_val_thetadelta, coneX_val_thetaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonalpha, coneX_val_epsilonbeta, coneX_val_epsilongamma]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_omicron, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdakappa, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoCU.2.2.2.2.2).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xidelta, coneX_val_xiepsilon]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammakappa, coneX_val_gammalambda, coneX_val_gammamu, coneX_val_gammanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotalambda, coneX_val_iotamu, coneX_val_iotanu, coneX_val_iotaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAU.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nudelta, coneX_val_nuepsilon]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota, coneX_val_zetakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wAMin true 0) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar false 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBC.2.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_delta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) (mkConeBaseSubDelta { terms := [(0, rNum), (2, rNum)], rhs := rRhs }) :=
  ⟨⟨⟨⟨H.rowThreeValid, baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetazeta, coneX_val_thetaeta, coneX_val_thetatheta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilondelta, coneX_val_epsilonepsilon, coneX_val_epsilonzeta, coneX_val_epsiloneta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoCU.2.2.2.2.2)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xidelta, coneX_val_xiepsilon]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaxi, coneX_val_gammaomicron, coneX_val_gammapi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotaomicron, coneX_val_iotapi, coneX_val_kappaalpha, coneX_val_kappabeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAU.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nudelta, coneX_val_nuepsilon]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetalambda, coneX_val_zetamu, coneX_val_zetanu, coneX_val_zetaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_pi, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBC.2.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_epsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) (mkConeBaseSubEpsilon { terms := [(1, rNum), (2, rNum)], rhs := rRhs }) :=
  ⟨⟨⟨⟨H.rowFourValid, baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetazeta, coneX_val_thetaeta, coneX_val_thetatheta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wCMin true 2) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betadelta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilondelta, coneX_val_epsilonepsilon, coneX_val_epsilonzeta, coneX_val_epsiloneta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAB.2.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaxi, coneX_val_gammaomicron, coneX_val_gammapi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotaomicron, coneX_val_iotapi, coneX_val_kappaalpha, coneX_val_kappabeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAU.2.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nuzeta, coneX_val_nueta]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetalambda, coneX_val_zetamu, coneX_val_zetanu, coneX_val_zetaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar true 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBC.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaeta, coneX_val_betatheta]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_zeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubZeta :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaeta, coneX_val_betatheta, coneX_val_betaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma, coneX_val_thetaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.uSup true 3) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_delta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota, coneX_val_epsilonkappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betaalpha, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAB.2.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betakappa, coneX_val_betalambda, coneX_val_deltaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappagamma, coneX_val_kappadelta, coneX_val_kappaepsilon, coneX_val_kappazeta, coneX_val_kappaeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAU.2.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nuzeta, coneX_val_nueta]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetaomicron, coneX_val_zetapi, coneX_val_etaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betaalpha, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBC.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaeta, coneX_val_betatheta]; push_cast; ring)⟩⟩⟩⟩
private lemma coneBaseSub_valid_eta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubEta :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaeta, coneX_val_betatheta, coneX_val_betaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma, coneX_val_thetaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wASup true 3) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilontheta, coneX_val_epsiloniota, coneX_val_epsilonkappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin false 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAB.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonlambda, coneX_val_epsilonmu]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betakappa, coneX_val_betalambda, coneX_val_deltaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappagamma, coneX_val_kappadelta, coneX_val_kappaepsilon, coneX_val_kappazeta, coneX_val_kappaeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAU.2.2.2.2.2).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nutheta, coneX_val_nuiota]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetaomicron, coneX_val_zetapi, coneX_val_etaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin true 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar true 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_theta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubTheta :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betakappa, coneX_val_betalambda, coneX_val_betamu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_muiota, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetakappa, coneX_val_thetalambda, coneX_val_thetamu, coneX_val_thetanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin true 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonlambda, coneX_val_epsilonmu, coneX_val_epsilonnu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAB.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonlambda, coneX_val_epsilonmu]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltabeta, coneX_val_deltagamma, coneX_val_deltadelta, coneX_val_deltaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) H.uWlog (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_gamma]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAU.2.2.2.2.2)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nutheta, coneX_val_nuiota]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma, coneX_val_etadelta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_beta, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_iota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubIota :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betakappa, coneX_val_betalambda, coneX_val_betamu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_muiota, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetakappa, coneX_val_thetalambda, coneX_val_thetamu, coneX_val_thetanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wBSup true 3) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonlambda, coneX_val_epsilonmu, coneX_val_epsilonnu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_omicron, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdakappa, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAB.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonalpha, coneX_val_epsilonbeta]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltabeta, coneX_val_deltagamma, coneX_val_deltadelta, coneX_val_deltaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.uDir (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_beta, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBU.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nukappa, coneX_val_nulambda]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma, coneX_val_etadelta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_omicron, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdakappa, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar true 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_kappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubKappa :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betanu, coneX_val_betaxi, coneX_val_betaomicron]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betadelta, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etamu, coneX_val_etanu, coneX_val_thetaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin true 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonxi, coneX_val_epsilonomicron, coneX_val_epsilonpi, coneX_val_zetaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_betabeta, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAB.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonalpha, coneX_val_epsilonbeta]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon, coneX_val_deltazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.uWidPos (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBU.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nukappa, coneX_val_nulambda]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaepsilon, coneX_val_etazeta, coneX_val_etaeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_betagamma, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_lambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubLambda :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betanu, coneX_val_betaxi, coneX_val_betaomicron]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betadelta, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etamu, coneX_val_etanu, coneX_val_thetaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wCSup true 3) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_epsilonxi, coneX_val_epsilonomicron, coneX_val_epsilonpi, coneX_val_zetaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_pi, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_betabeta, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAC.2.2.2.2.2).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetazeta, coneX_val_thetaeta]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon, coneX_val_deltazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.uWidNeg (show (131072 : ℝ) * (-1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBU.2.2.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_numu, coneX_val_nunu]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaepsilon, coneX_val_etazeta, coneX_val_etaeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar true 3)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_betagamma, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_mu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubMu :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betapi, coneX_val_gammaalpha, coneX_val_gammabeta, coneX_val_gammagamma]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetaomicron, coneX_val_thetapi, coneX_val_iotaalpha, coneX_val_iotabeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin true 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetabeta, coneX_val_zetagamma, coneX_val_zetadelta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_mu, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAC.2.2.2.2.2)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetazeta, coneX_val_thetaeta]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaeta, coneX_val_deltatheta, coneX_val_deltaiota, coneX_val_deltakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBU.2.2.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_numu, coneX_val_nunu]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etatheta, coneX_val_etaiota, coneX_val_etakappa, coneX_val_etalambda]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (H.wBMin true 1) (show (65536 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betagamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_nu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubNu :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betapi, coneX_val_gammaalpha, coneX_val_gammabeta, coneX_val_gammagamma]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappaiota, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_thetaomicron, coneX_val_thetapi, coneX_val_iotaalpha, coneX_val_iotabeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wAChordPos (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetabeta, coneX_val_zetagamma, coneX_val_zetadelta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup false 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAC.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaomicron, coneX_val_etapi]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaeta, coneX_val_deltatheta, coneX_val_deltaiota, coneX_val_deltakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoBU.2.2.2.2.2).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nuxi, coneX_val_nuomicron]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etatheta, coneX_val_etaiota, coneX_val_etakappa, coneX_val_etalambda]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betaalpha, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar false 0)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_xi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubXi :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon, coneX_val_gammazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotagamma, coneX_val_iotadelta, coneX_val_iotaepsilon, coneX_val_iotazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wAChordNeg (show (131072 : ℝ) * (-1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaxi, coneX_val_deltaomicron, coneX_val_zetaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wAMin false 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAC.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaomicron, coneX_val_etapi]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltalambda, coneX_val_deltamu, coneX_val_deltanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBSup false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_pi, coneX_val_lambdaxi, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoBU.2.2.2.2.2)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nuxi, coneX_val_nuomicron]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etamu, coneX_val_etanu, coneX_val_etaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin true 1) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_xi, coneX_val_betadelta, coneX_val_muiota, coneX_val_mukappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_omicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubOmicron :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammadelta, coneX_val_gammaepsilon, coneX_val_gammazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.uPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappaiota, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotagamma, coneX_val_iotadelta, coneX_val_iotaepsilon, coneX_val_iotazeta]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wBChordPos (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaxi, coneX_val_deltaomicron, coneX_val_zetaepsilon]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin false 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wBPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoAC.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltalambda, coneX_val_deltamu, coneX_val_deltanu]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wBMin false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wAPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdadelta, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp H.box.hub.minors.twoCU.2.2.1).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nupi, coneX_val_xialpha]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etamu, coneX_val_etanu, coneX_val_etaxi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.uSup true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappamu, coneX_val_kappanu, coneX_val_kappaxi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.wCPolar false 1)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_mukappa, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneBaseSub_valid_pi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI) :
    BinTrie.AllHold (BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneBaseSubPi :=
  ⟨⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_gammaeta, coneX_val_gammatheta, coneX_val_gammaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.uPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_alpha, coneX_val_beta, coneX_val_gamma, coneX_val_delta, coneX_val_kappatheta, coneX_val_kappakappa, coneX_val_kappalambda, coneX_val_kappaomicron, coneX_val_kappapi, coneX_val_lambdaalpha, coneX_val_lambdabeta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iotaeta, coneX_val_iotatheta, coneX_val_iotaiota, coneX_val_iotakappa]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) H.wBChordNeg (show (131072 : ℝ) * (-1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaomicron, coneX_val_lambdapi, coneX_val_muepsilon, coneX_val_muzeta, coneX_val_mueta, coneX_val_mutheta]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_zetazeta, coneX_val_zetaeta, coneX_val_zetatheta, coneX_val_zetaiota]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCMin false 3) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mupi, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wBPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_lambda, coneX_val_mu, coneX_val_pi, coneX_val_betagamma, coneX_val_lambdaxi, coneX_val_lambdapi, coneX_val_mualpha, coneX_val_mubeta, coneX_val_mugamma, coneX_val_mudelta, coneX_val_muepsilon]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoAC.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etabeta, coneX_val_etagamma]; push_cast; ring)⟩⟩⟩, ⟨⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_deltaxi, coneX_val_deltaomicron, coneX_val_deltapi]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wCSup false 0) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_betaalpha, coneX_val_muiota, coneX_val_mukappa, coneX_val_mulambda, coneX_val_nualpha, coneX_val_nubeta, coneX_val_nugamma]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wAPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_iota, coneX_val_kappa, coneX_val_omicron, coneX_val_betabeta, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdazeta, coneX_val_lambdaeta, coneX_val_lambdatheta, coneX_val_lambdaiota, coneX_val_lambdakappa]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (65536 : ℝ) by norm_num) (abs_le.mp (by rw [abs_neg]; exact H.box.hub.minors.twoCU.2.2.1)).2 (show (65536 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nupi, coneX_val_xialpha]; push_cast; ring)⟩⟩, ⟨⟨baseRowValid_of_eq_zero rfl (by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_etaomicron, coneX_val_etapi, coneX_val_thetaalpha]; push_cast; ring), baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (H.wASup true 2) (show (131072 : ℝ) * (0 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_kappa, coneX_val_omicron, coneX_val_lambdagamma, coneX_val_lambdaepsilon, coneX_val_lambdakappa, coneX_val_lambdalambda, coneX_val_lambdamu, coneX_val_lambdanu]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring)⟩, ⟨baseRowValid_of_scaled_le rfl (show 0 ≤ (131072 : ℝ) by norm_num) (abs_le.mp (H.wCPolar false 2)).2 (show (131072 : ℝ) * (1 : ℝ) ≤ _ by norm_num) (by dsimp only [evalTermsReal]; rw [coneX_val_nu, coneX_val_xi, coneX_val_betaalpha, coneX_val_betadelta, coneX_val_muiota, coneX_val_mulambda, coneX_val_mumu, coneX_val_munu, coneX_val_muxi, coneX_val_muomicron, coneX_val_mupi]; push_cast; (conv_rhs => norm_num [Fin.sum_univ_four, chordEndpoint, coneRefMat, stdBasis, Pi.sub_apply]); ring), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_alpha (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubAlpha :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betaeta _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_mupi _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetazeta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonzeta _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_epsilongamma _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappapi _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_zeta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammaxi _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nupi _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotanu _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_deltaalpha _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetaomicron _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdapi _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_beta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubBeta :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betatheta _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nualpha _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetaeta _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilontheta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaalpha _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_eta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammaomicron _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_xialpha _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotaomicron _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_gammapi _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetapi _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mualpha _ _ _ _ _ _ _) (coneX_val_epsilon _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_gamma (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubGamma :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betakappa _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nubeta _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetakappa _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_thetatheta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsiloniota _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdabeta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_theta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltabeta _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_gammapi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_xibeta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotapi _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_deltazeta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etabeta _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mubeta _ _ _ _ _ _ _) (coneX_val_zeta _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_delta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubDelta :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betalambda _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nugamma _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetalambda _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_thetaalpha _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonlambda _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdagamma _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltagamma _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_gammaiota _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_xigamma _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappaalpha _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betaiota _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etagamma _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mugamma _ _ _ _ _ _ _) (coneX_val_eta _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_epsilon (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubEpsilon :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betanu _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nudelta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetamu _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_thetaiota _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonmu _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdadelta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltadelta _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_deltaalpha _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_xidelta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappagamma _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_deltakappa _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etaepsilon _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mudelta _ _ _ _ _ _ _) (coneX_val_theta _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_zeta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubZeta :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betaxi _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nuepsilon _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetaomicron _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_thetatheta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonxi _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_epsilonkappa _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaepsilon _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltaeta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_gammapi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_xiepsilon _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappadelta _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_deltaepsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etazeta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_muepsilon _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_eta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubEta :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_betapi _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_betaiota _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nuzeta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_thetapi _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_thetaxi _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonomicron _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_epsilonnu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdazeta _ _ _ _ _ _ _) (coneX_val_epsilon _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltatheta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_deltazeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappaepsilon _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_gammanu _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etatheta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_etaalpha _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_muzeta _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_theta (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubTheta :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammaalpha _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_betamu _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nueta _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotaalpha _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_etaalpha _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonpi _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_epsilongamma _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaeta _ _ _ _ _ _ _) (coneX_val_zeta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltaiota _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_betaiota _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappazeta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_gammagamma _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etaiota _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_etadelta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mueta _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_iota (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubIota :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammabeta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_betaomicron _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nutheta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotagamma _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_betaiota _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetabeta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdatheta _ _ _ _ _ _ _) (coneX_val_eta _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltalambda _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappatheta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etakappa _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_etaeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mutheta _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_kappa (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubKappa :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammadelta _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nuiota _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotadelta _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_betamu _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetagamma _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaiota _ _ _ _ _ _ _) (coneX_val_theta _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltamu _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappaiota _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etamu _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_muiota _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_lambda (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubLambda :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammaepsilon _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nukappa _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotaepsilon _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_betaomicron _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetazeta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_zetadelta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdakappa _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltaxi _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappakappa _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etanu _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mukappa _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_mu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubMu :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammaeta _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nulambda _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotaeta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_gammazeta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetaeta _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_epsilonnu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdalambda _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_deltaomicron _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappalambda _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etaomicron _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mulambda _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_nu (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubNu :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammatheta _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_numu _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotatheta _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_gammaiota _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetatheta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_zetaepsilon _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdamu _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonalpha _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappamu _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_etapi _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_mumu _ _ _ _ _ _ _) (coneX_val_epsilon _ _ _ _ _ _ _) (coneX_val_nu _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_xi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubXi :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammakappa _ _ _ _ _ _ _) (coneX_val_betabeta _ _ _ _ _ _ _) (coneX_val_gammazeta _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nunu _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotaiota _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_betaomicron _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetalambda _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_zetadelta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdanu _ _ _ _ _ _ _) (coneX_val_kappa _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonbeta _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_lambda _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappanu _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_thetabeta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_etaxi _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_munu _ _ _ _ _ _ _) (coneX_val_zeta _ _ _ _ _ _ _) (coneX_val_xi _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_omicron (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubOmicron :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammalambda _ _ _ _ _ _ _) (coneX_val_iota _ _ _ _ _ _ _) (coneX_val_gammaiota _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nuxi _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotalambda _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_gammapi _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetamu _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_zetakappa _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaxi _ _ _ _ _ _ _) (coneX_val_betagamma _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilondelta _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_deltanu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappaxi _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_betazeta _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_thetagamma _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_thetaalpha _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_muxi _ _ _ _ _ _ _) (coneX_val_eta _ _ _ _ _ _ _) (coneX_val_betadelta _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneMulSub_valid_pi (u yMin wA wB wC : Fin 4 → ℝ) (eps alpha : ℝ) :
    BinTrie.AllHold (MulNodeValid 8 65536 (coneThreeVsOneX u yMin wA wB wC eps alpha)) coneMulSubPi :=
  ⟨⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_gammamu _ _ _ _ _ _ _) (coneX_val_omicron _ _ _ _ _ _ _) (coneX_val_betaomicron _ _ _ _ _ _ _), mulNodeValid_of_vals rfl (coneX_val_nuomicron _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_pi _ _ _ _ _ _ _)⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_iotamu _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) (coneX_val_gammaiota _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_zetanu _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_deltanu _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_lambdaomicron _ _ _ _ _ _ _) (coneX_val_mu _ _ _ _ _ _ _) (coneX_val_betaepsilon _ _ _ _ _ _ _), trivial⟩⟩⟩, ⟨⟨⟨mulNodeValid_of_vals rfl (coneX_val_epsilonepsilon _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_deltapi _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_kappaomicron _ _ _ _ _ _ _) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_epsilon _ _ _ _ _ _ _), trivial⟩⟩, ⟨⟨mulNodeValid_of_vals rfl (coneX_val_thetadelta _ _ _ _ _ _ _) (coneX_val_delta _ _ _ _ _ _ _) (coneX_val_etaeta _ _ _ _ _ _ _), trivial⟩, ⟨mulNodeValid_of_vals rfl (coneX_val_muomicron _ _ _ _ _ _ _) (coneX_val_theta _ _ _ _ _ _ _) (coneX_val_betaalpha _ _ _ _ _ _ _), trivial⟩⟩⟩⟩
private lemma coneBoxSub_caseA_alpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) (huZeroPos : ((0 : Int) : ℝ) ≤ 65536 * (u 0)) :
    BoxHolds 4 coneLoSubAlphaCaseA coneHiSubAlphaCaseA (BinTrie.getD 0 4 (coneXSubAlpha u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubAlpha, mkFullFourTrie, coneLoSubAlphaCaseA, coneHiSubAlphaCaseA]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (u 0)))) (huZeroPos) (H.hub.uZeroFull.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) ((coneX_box_iotaalpha H).1) ((coneX_box_iotaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * (-wB 1))))) ((coneX_box_epsilonalpha H).1) ((coneX_box_epsilonalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * (alpha * eps))))) ((coneX_box_nualpha H).1) ((coneX_box_nualpha H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) ((coneX_box_gammaalpha H).1) ((coneX_box_gammaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (yMin 2))))) ((coneX_box_lambdaalpha H).1) ((coneX_box_lambdaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) ((coneX_box_etaalpha H).1) ((coneX_box_etaalpha H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wC 3)))) (H.hub.wCThreeUnit.1) (H.hub.wCThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) ((coneX_box_kappaalpha H).1) ((coneX_box_kappaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))))) ((coneX_box_zetaalpha H).1) ((coneX_box_zetaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (wC 3))))) ((coneX_box_xialpha H).1) ((coneX_box_xialpha H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) ((coneX_box_deltaalpha H).1) ((coneX_box_deltaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 0) * (wB 0))))) ((coneX_box_mualpha H).1) ((coneX_box_mualpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) ((coneX_box_thetaalpha H).1) ((coneX_box_thetaalpha H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_beta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubBeta coneHiSubBeta (BinTrie.getD 0 4 (coneXSubBeta u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubBeta, mkFullFourTrie, coneLoSubBeta, coneHiSubBeta]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (u 1))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 0)))) (.leaf (65536 * ((wC 1) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (yMin 3))))) (.branch (.leaf (65536 * ((-wA 0) * (-wC 2)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (-wA 0))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 2) * (wB 3)))) (.leaf (65536 * ((u 3) * (wC 1)))))) (.branch (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((yMin 1) * (-wB 1))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (u 1))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 0)))) (.leaf (65536 * ((wC 1) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (yMin 3))))) (.branch (.leaf (65536 * ((-wA 0) * (-wC 2)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (u 1))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 0)))) (.leaf (65536 * ((wC 1) * (alpha * eps))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (u 1))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (u 1)))) (H.hub.uOneUnit.1) (H.hub.uOneUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))))) ((coneX_box_iotabeta H).1) ((coneX_box_iotabeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * (wB 0)))) (.leaf (65536 * ((wC 1) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (wB 0))))) ((coneX_box_epsilonbeta H).1) ((coneX_box_epsilonbeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 1) * (alpha * eps))))) ((coneX_box_nubeta H).1) ((coneX_box_nubeta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (yMin 3))))) (.branch (.leaf (65536 * ((-wA 0) * (-wC 2)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (yMin 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ((coneX_box_gammabeta H).1) ((coneX_box_gammabeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (yMin 3))))) ((coneX_box_lambdabeta H).1) ((coneX_box_lambdabeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-wA 0) * (-wC 2)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * (-wC 2))))) ((coneX_box_etabeta H).1) ((coneX_box_etabeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (-wA 0))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 2) * (wB 3)))) (.leaf (65536 * ((u 3) * (wC 1)))))) (.branch (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((yMin 1) * (-wB 1))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (-wA 0))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) (.branch (.leaf (65536 * ((wA 2) * (wB 3)))) (.leaf (65536 * ((u 3) * (wC 1))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (-wA 0))) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (-wA 0)))) (H.hub.wANegZeroUnit.1) (H.hub.wANegZeroUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) ((coneX_box_kappabeta H).1) ((coneX_box_kappabeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * (wB 3)))) (.leaf (65536 * ((u 3) * (wC 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (wB 3))))) ((coneX_box_zetabeta H).1) ((coneX_box_zetabeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wC 1))))) ((coneX_box_xibeta H).1) ((coneX_box_xibeta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((yMin 1) * (-wB 1))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((yMin 1) * (-wB 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) ((coneX_box_deltabeta H).1) ((coneX_box_deltabeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 1) * (-wB 1))))) ((coneX_box_mubeta H).1) ((coneX_box_mubeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))))) ((coneX_box_thetabeta H).1) ((coneX_box_thetabeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_gamma {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubGamma coneHiSubGamma (BinTrie.getD 0 4 (coneXSubGamma u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubGamma, mkFullFourTrie, coneLoSubGamma, coneHiSubGamma]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (u 2))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (.leaf (65536 * ((-wC 2) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 1) * eps)))) (.branch (.leaf (65536 * ((wA 2) * (wC 0)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (-wB 1))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))))) (.branch (.leaf (65536 * ((wB 2) * (wA 3)))) (.leaf (65536 * ((u 1) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((yMin 2) * (wB 2))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (u 2))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (.leaf (65536 * ((-wC 2) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 1) * eps)))) (.branch (.leaf (65536 * ((wA 2) * (wC 0)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (u 2))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (.leaf (65536 * ((-wC 2) * (alpha * eps))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (u 2))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (u 2)))) (H.hub.uTwoUnit.1) (H.hub.uTwoUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) ((coneX_box_iotagamma H).1) ((coneX_box_iotagamma H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))) (.leaf (65536 * ((-wC 2) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) ((coneX_box_epsilongamma H).1) ((coneX_box_epsilongamma H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wC 2) * (alpha * eps))))) ((coneX_box_nugamma H).1) ((coneX_box_nugamma H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 1) * eps)))) (.branch (.leaf (65536 * ((wA 2) * (wC 0)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 1) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) ((coneX_box_gammagamma H).1) ((coneX_box_gammagamma H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * eps)))) ((coneX_box_lambdagamma H).1) ((coneX_box_lambdagamma H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 2) * (wC 0)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (wC 0))))) ((coneX_box_etagamma H).1) ((coneX_box_etagamma H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (-wB 1))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))))) (.branch (.leaf (65536 * ((wB 2) * (wA 3)))) (.leaf (65536 * ((u 1) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((yMin 2) * (wB 2))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (-wB 1))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))))) (.branch (.leaf (65536 * ((wB 2) * (wA 3)))) (.leaf (65536 * ((u 1) * (wC 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (-wB 1))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (-wB 1)))) (H.hub.wBNegOneUnit.1) (H.hub.wBNegOneUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))))) ((coneX_box_kappagamma H).1) ((coneX_box_kappagamma H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 2) * (wA 3)))) (.leaf (65536 * ((u 1) * (wC 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (wA 3))))) ((coneX_box_zetagamma H).1) ((coneX_box_zetagamma H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * (wC 3))))) ((coneX_box_xigamma H).1) ((coneX_box_xigamma H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((yMin 2) * (wB 2))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((yMin 2) * (wB 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) ((coneX_box_deltagamma H).1) ((coneX_box_deltagamma H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 2) * (wB 2))))) ((coneX_box_mugamma H).1) ((coneX_box_mugamma H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))))) ((coneX_box_thetagamma H).1) ((coneX_box_thetagamma H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_delta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubDelta coneHiSubDelta (BinTrie.getD 0 4 (coneXSubDelta u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubDelta, mkFullFourTrie, coneLoSubDelta, coneHiSubDelta]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (u 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (-wA 0)))))) (.branch (.branch (.leaf (65536 * ((wC 3) * (-wB 1)))) (.leaf (65536 * ((wA 2) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (-wC 2))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (.leaf (65536 * ((u 3) * (-wC 2)))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((yMin 3) * (wB 3))))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (u 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (-wA 0)))))) (.branch (.branch (.leaf (65536 * ((wC 3) * (-wB 1)))) (.leaf (65536 * ((wA 2) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (u 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (-wA 0))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (u 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (u 3)))) (H.hub.uThreeUnit.1) (H.hub.uThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) ((coneX_box_iotadelta H).1) ((coneX_box_iotadelta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (-wA 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) ((coneX_box_epsilondelta H).1) ((coneX_box_epsilondelta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (-wA 0))))) ((coneX_box_nudelta H).1) ((coneX_box_nudelta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wC 3) * (-wB 1)))) (.leaf (65536 * ((wA 2) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wC 3) * (-wB 1)))) (.leaf (65536 * ((wA 2) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 3) * (-wB 1))))) ((coneX_box_gammadelta H).1) ((coneX_box_gammadelta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * eps)))) ((coneX_box_lambdadelta H).1) ((coneX_box_lambdadelta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))))) ((coneX_box_etadelta H).1) ((coneX_box_etadelta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (-wC 2))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (.leaf (65536 * ((u 3) * (-wC 2)))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((yMin 3) * (wB 3))))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (-wC 2))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (.leaf (65536 * ((u 3) * (-wC 2))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (-wC 2))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (-wC 2)))) (H.hub.wCNegTwoUnit.1) (H.hub.wCNegTwoUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))))) ((coneX_box_kappadelta H).1) ((coneX_box_kappadelta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))) (.leaf (65536 * ((u 3) * (-wC 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) ((coneX_box_zetadelta H).1) ((coneX_box_zetadelta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (-wC 2))))) ((coneX_box_xidelta H).1) ((coneX_box_xidelta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((yMin 3) * (wB 3))))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((yMin 3) * (wB 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) ((coneX_box_deltadelta H).1) ((coneX_box_deltadelta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 3) * (wB 3))))) ((coneX_box_mudelta H).1) ((coneX_box_mudelta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) ((coneX_box_thetadelta H).1) ((coneX_box_thetadelta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_epsilon {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 (mkConeLoSubEpsilon epsLoI) (mkConeHiSubEpsilon epsHiI) (BinTrie.getD 0 4 (coneXSubEpsilon u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubEpsilon, mkFullFourTrie, mkConeLoSubEpsilon, mkConeHiSubEpsilon]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf epsLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf epsHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (yMin 0))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf (65536 * ((u 0) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((wC 1) * (wB 3)))) (.leaf (65536 * ((wA 3) * eps)))) (.branch (.leaf (65536 * ((wC 1) * (-wA 0)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * eps)) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((u 2) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.leaf (65536 * ((wB 0) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (yMin 0))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf (65536 * ((u 0) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((wC 1) * (wB 3)))) (.leaf (65536 * ((wA 3) * eps)))) (.branch (.leaf (65536 * ((wC 1) * (-wA 0)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (yMin 0))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf (65536 * ((u 0) * (wA 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (yMin 0))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (yMin 0)))) (H.hub.yZeroUnit.1) (H.hub.yZeroUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ((coneX_box_iotaepsilon H).1) ((coneX_box_iotaepsilon H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf (65536 * ((u 0) * (wA 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))))) ((coneX_box_epsilonepsilon H).1) ((coneX_box_epsilonepsilon H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (wA 3))))) ((coneX_box_nuepsilon H).1) ((coneX_box_nuepsilon H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wC 1) * (wB 3)))) (.leaf (65536 * ((wA 3) * eps)))) (.branch (.leaf (65536 * ((wC 1) * (-wA 0)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wC 1) * (wB 3)))) (.leaf (65536 * ((wA 3) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 1) * (wB 3))))) ((coneX_box_gammaepsilon H).1) ((coneX_box_gammaepsilon H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * eps)))) ((coneX_box_lambdaepsilon H).1) ((coneX_box_lambdaepsilon H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wC 1) * (-wA 0)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 1) * (-wA 0))))) ((coneX_box_etaepsilon H).1) ((coneX_box_etaepsilon H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf epsLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf epsHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * eps)) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((u 2) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.leaf (65536 * ((wB 0) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf epsLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf epsHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * eps)) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((u 2) * (wC 3))))) (boxHolds_step 0 (.branch (.leaf epsLoI) (.leaf (-65536 : Int))) (.branch (.leaf epsHiI) (.leaf (65536 : Int))) (.leaf (65536 * eps)) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (boxHolds_base (.leaf epsLoI) (.leaf epsHiI) (BinTrie.getD 0 0 (.leaf (65536 * eps))) (H.epsBox.1) (H.epsBox.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) ((coneX_box_kappaepsilon H).1) ((coneX_box_kappaepsilon H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((u 2) * (wC 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) ((coneX_box_zetaepsilon H).1) ((coneX_box_zetaepsilon H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (wC 3))))) ((coneX_box_xiepsilon H).1) ((coneX_box_xiepsilon H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.leaf (65536 * ((wB 0) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.leaf (65536 * ((wB 0) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) ((coneX_box_deltaepsilon H).1) ((coneX_box_deltaepsilon H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * eps)))) ((coneX_box_muepsilon H).1) ((coneX_box_muepsilon H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))))) ((coneX_box_thetaepsilon H).1) ((coneX_box_thetaepsilon H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_zeta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 (mkConeLoSubZeta gamLoI) (mkConeHiSubZeta gamHiI) (BinTrie.getD 0 4 (coneXSubZeta u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubZeta, mkFullFourTrie, mkConeLoSubZeta, mkConeHiSubZeta]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf gamLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf gamHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (yMin 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wA 1)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((yMin 0) * (-wA 0))))) (.branch (.leaf (65536 * ((wA 1) * (wC 0)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (alpha * eps))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((wB 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 2) * (wC 3)))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (yMin 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wA 1)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((yMin 0) * (-wA 0))))) (.branch (.leaf (65536 * ((wA 1) * (wC 0)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (yMin 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wA 1))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (yMin 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (yMin 1)))) (H.hub.yOneUnit.1) (H.hub.yOneUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) ((coneX_box_iotazeta H).1) ((coneX_box_iotazeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wA 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) ((coneX_box_epsilonzeta H).1) ((coneX_box_epsilonzeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wA 1))))) ((coneX_box_nuzeta H).1) ((coneX_box_nuzeta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((yMin 0) * (-wA 0))))) (.branch (.leaf (65536 * ((wA 1) * (wC 0)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((yMin 0) * (-wA 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) ((coneX_box_gammazeta H).1) ((coneX_box_gammazeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 0) * (-wA 0))))) ((coneX_box_lambdazeta H).1) ((coneX_box_lambdazeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 1) * (wC 0)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (wC 0))))) ((coneX_box_etazeta H).1) ((coneX_box_etazeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf gamLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf gamHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (alpha * eps))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((wB 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 2) * (wC 3)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf gamLoI) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf gamHiI) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * (alpha * eps))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf gamLoI) (.leaf (-65536 : Int))) (.branch (.leaf gamHiI) (.leaf (65536 : Int))) (.leaf (65536 * (alpha * eps))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (boxHolds_base (.leaf gamLoI) (.leaf gamHiI) (BinTrie.getD 0 0 (.leaf (65536 * (alpha * eps)))) (H.gamBox.1) (H.gamBox.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) ((coneX_box_kappazeta H).1) ((coneX_box_kappazeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))))) ((coneX_box_zetazeta H).1) ((coneX_box_zetazeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((wB 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 2) * (wC 3)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))) (.leaf (65536 * ((wB 0) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) ((coneX_box_deltazeta H).1) ((coneX_box_deltazeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * (alpha * eps))))) ((coneX_box_muzeta H).1) ((coneX_box_muzeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 2) * (wC 3)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (wC 3))))) ((coneX_box_thetazeta H).1) ((coneX_box_thetazeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_eta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubEta coneHiSubEta (BinTrie.getD 0 4 (coneXSubEta u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubEta, mkFullFourTrie, coneLoSubEta, coneHiSubEta]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (yMin 2))) (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 1) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((wB 0) * (wC 3)))) (.leaf (65536 * ((yMin 1) * (wA 1))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((-wB 1) * (-wC 2)))) (.leaf (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((-wB 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 3) * (-wC 2)))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (yMin 2))) (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 1) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((wB 0) * (wC 3)))) (.leaf (65536 * ((yMin 1) * (wA 1))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (yMin 2))) (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 1) * (wA 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (yMin 2))) (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (yMin 2)))) (H.hub.yTwoUnit.1) (H.hub.yTwoUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))))) ((coneX_box_iotaeta H).1) ((coneX_box_iotaeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 1) * (wA 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))))) ((coneX_box_epsiloneta H).1) ((coneX_box_epsiloneta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * (wA 3))))) ((coneX_box_nueta H).1) ((coneX_box_nueta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 0) * (wC 3)))) (.leaf (65536 * ((yMin 1) * (wA 1))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 0) * (wC 3)))) (.leaf (65536 * ((yMin 1) * (wA 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * (wC 3))))) ((coneX_box_gammaeta H).1) ((coneX_box_gammaeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 1) * (wA 1))))) ((coneX_box_lambdaeta H).1) ((coneX_box_lambdaeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) ((coneX_box_etaeta H).1) ((coneX_box_etaeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((-wB 1) * (-wC 2)))) (.leaf (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((-wB 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 3) * (-wC 2)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-wB 1) * (-wC 2)))) (.leaf (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wB 1) * (-wC 2)))) (.leaf (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wB 1) * (-wC 2))))) ((coneX_box_betaeta H).1) ((coneX_box_betaeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) + (-1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))) + (1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))))) ((coneX_box_kappaeta H).1) ((coneX_box_kappaeta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))))) ((coneX_box_zetaeta H).1) ((coneX_box_zetaeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((-wB 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 3) * (-wC 2)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (.leaf (65536 * ((-wB 1) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) ((coneX_box_deltaeta H).1) ((coneX_box_deltaeta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wB 1) * (alpha * eps))))) ((coneX_box_mueta H).1) ((coneX_box_mueta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 3) * (-wC 2)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * (-wC 2))))) ((coneX_box_thetaeta H).1) ((coneX_box_thetaeta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_theta {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubTheta coneHiSubTheta (BinTrie.getD 0 4 (coneXSubTheta u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubTheta, mkFullFourTrie, coneLoSubTheta, coneHiSubTheta]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (yMin 3))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 3)))) (.leaf (65536 * ((u 3) * (wA 2)))))) (.branch (.branch (.leaf (65536 * ((wC 0) * (wB 3)))) (.leaf (65536 * ((yMin 2) * (wA 2))))) (.branch (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 1)))) (.leaf (65536 * ((u 0) * eps)))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((wB 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (yMin 3))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 3)))) (.leaf (65536 * ((u 3) * (wA 2)))))) (.branch (.branch (.leaf (65536 * ((wC 0) * (wB 3)))) (.leaf (65536 * ((yMin 2) * (wA 2))))) (.branch (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (yMin 3))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wA 1) * (wB 3)))) (.leaf (65536 * ((u 3) * (wA 2))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (yMin 3))) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (yMin 3)))) (H.hub.yThreeUnit.1) (H.hub.yThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) ((coneX_box_iotatheta H).1) ((coneX_box_iotatheta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * (wB 3)))) (.leaf (65536 * ((u 3) * (wA 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (wB 3))))) ((coneX_box_epsilontheta H).1) ((coneX_box_epsilontheta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wA 2))))) ((coneX_box_nutheta H).1) ((coneX_box_nutheta H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wC 0) * (wB 3)))) (.leaf (65536 * ((yMin 2) * (wA 2))))) (.branch (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wC 0) * (wB 3)))) (.leaf (65536 * ((yMin 2) * (wA 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * (wB 3))))) ((coneX_box_gammatheta H).1) ((coneX_box_gammatheta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 2) * (wA 2))))) ((coneX_box_lambdatheta H).1) ((coneX_box_lambdatheta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) ((coneX_box_etatheta H).1) ((coneX_box_etatheta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 1)))) (.leaf (65536 * ((u 0) * eps)))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((wB 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 2) * (wC 1)))) (.leaf (65536 * ((u 0) * eps)))) (.branch (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 2) * (wC 1)))) (.leaf (65536 * ((u 0) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (wC 1))))) ((coneX_box_betatheta H).1) ((coneX_box_betatheta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * eps)))) ((coneX_box_kappatheta H).1) ((coneX_box_kappatheta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))))) ((coneX_box_zetatheta H).1) ((coneX_box_zetatheta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((wB 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((wB 2) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))))) ((coneX_box_deltatheta H).1) ((coneX_box_deltatheta H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (alpha * eps))))) ((coneX_box_mutheta H).1) ((coneX_box_mutheta H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) ((coneX_box_thetatheta H).1) ((coneX_box_thetatheta H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_iota {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubIota coneHiSubIota (BinTrie.getD 0 4 (coneXSubIota u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubIota, mkFullFourTrie, coneLoSubIota, coneHiSubIota]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wA 1))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((wA 3) * (-wB 1)))) (.leaf (65536 * ((u 2) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (.leaf (65536 * ((yMin 3) * (wA 3))))) (.branch (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (.leaf (65536 * ((u 2) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((wC 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wA 1))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((wA 3) * (-wB 1)))) (.leaf (65536 * ((u 2) * (wA 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (.leaf (65536 * ((yMin 3) * (wA 3))))) (.branch (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wA 1))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.branch (.leaf (65536 * ((wA 3) * (-wB 1)))) (.leaf (65536 * ((u 2) * (wA 3))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wA 1))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wA 1)))) ((coneX_box_iota H).1) ((coneX_box_iota H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ((coneX_box_iotaiota H).1) ((coneX_box_iotaiota H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 3) * (-wB 1)))) (.leaf (65536 * ((u 2) * (wA 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * (-wB 1))))) ((coneX_box_epsiloniota H).1) ((coneX_box_epsiloniota H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (wA 3))))) ((coneX_box_nuiota H).1) ((coneX_box_nuiota H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (.leaf (65536 * ((yMin 3) * (wA 3))))) (.branch (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))) (.leaf (65536 * ((yMin 3) * (wA 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) ((coneX_box_gammaiota H).1) ((coneX_box_gammaiota H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 3) * (wA 3))))) ((coneX_box_lambdaiota H).1) ((coneX_box_lambdaiota H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0))))))) ((coneX_box_etaiota H).1) ((coneX_box_etaiota H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (.leaf (65536 * ((u 2) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((wC 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (.leaf (65536 * ((u 2) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))) (.leaf (65536 * ((u 2) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) ((coneX_box_betaiota H).1) ((coneX_box_betaiota H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * eps)))) ((coneX_box_kappaiota H).1) ((coneX_box_kappaiota H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0))))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 2) * (-wA 0)) + (-1 : ℝ) * ((wA 2) * (wB 0)))))))) ((coneX_box_zetaiota H).1) ((coneX_box_zetaiota H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((wC 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((wC 1) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) ((coneX_box_deltaiota H).1) ((coneX_box_deltaiota H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 1) * eps)))) ((coneX_box_muiota H).1) ((coneX_box_muiota H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) ((coneX_box_thetaiota H).1) ((coneX_box_thetaiota H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_kappa {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubKappa coneHiSubKappa (BinTrie.getD 0 4 (coneXSubKappa u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubKappa, mkFullFourTrie, coneLoSubKappa, coneHiSubKappa]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wA 2))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf (65536 * ((u 3) * (wB 0)))))) (.branch (.branch (.leaf (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((wB 0) * (-wC 2)))) (.leaf (65536 * ((u 1) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.leaf (65536 * ((-wC 2) * eps)))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wA 2))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf (65536 * ((u 3) * (wB 0)))))) (.branch (.branch (.leaf (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wA 2))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf (65536 * ((u 3) * (wB 0))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wA 2))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wA 2)))) ((coneX_box_kappa H).1) ((coneX_box_kappa H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) ((coneX_box_iotakappa H).1) ((coneX_box_iotakappa H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf (65536 * ((u 3) * (wB 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))))) ((coneX_box_epsilonkappa H).1) ((coneX_box_epsilonkappa H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wB 0))))) ((coneX_box_nukappa H).1) ((coneX_box_nukappa H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3))))))) ((coneX_box_gammakappa H).1) ((coneX_box_gammakappa H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * eps)))) ((coneX_box_lambdakappa H).1) ((coneX_box_lambdakappa H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) ((coneX_box_etakappa H).1) ((coneX_box_etakappa H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((wB 0) * (-wC 2)))) (.leaf (65536 * ((u 1) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.leaf (65536 * ((-wC 2) * eps)))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 0) * (-wC 2)))) (.leaf (65536 * ((u 1) * eps)))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 0) * (-wC 2)))) (.leaf (65536 * ((u 1) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * (-wC 2))))) ((coneX_box_betakappa H).1) ((coneX_box_betakappa H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * eps)))) ((coneX_box_kappakappa H).1) ((coneX_box_kappakappa H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))))) ((coneX_box_zetakappa H).1) ((coneX_box_zetakappa H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.leaf (65536 * ((-wC 2) * eps)))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.leaf (65536 * ((-wC 2) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((wA 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))))) ((coneX_box_deltakappa H).1) ((coneX_box_deltakappa H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wC 2) * eps)))) ((coneX_box_mukappa H).1) ((coneX_box_mukappa H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))))) ((coneX_box_thetakappa H).1) ((coneX_box_thetakappa H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_lambda {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubLambda coneHiSubLambda (BinTrie.getD 0 4 (coneXSubLambda u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubLambda, mkFullFourTrie, coneLoSubLambda, coneHiSubLambda]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wB 0))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((wB 3) * (-wA 0)))) (.leaf (65536 * ((u 0) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 0)))) (.leaf (65536 * ((u 3) * eps)))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 1) * (wB 2)))) (.leaf (65536 * ((wC 3) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wB 0))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((wB 3) * (-wA 0)))) (.leaf (65536 * ((u 0) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wB 0))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((wB 3) * (-wA 0)))) (.leaf (65536 * ((u 0) * (wB 3))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wB 0))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wB 0)))) ((coneX_box_lambda H).1) ((coneX_box_lambda H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) ((coneX_box_iotalambda H).1) ((coneX_box_iotalambda H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 3) * (-wA 0)))) (.leaf (65536 * ((u 0) * (wB 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 3) * (-wA 0))))) ((coneX_box_epsilonlambda H).1) ((coneX_box_epsilonlambda H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (wB 3))))) ((coneX_box_nulambda H).1) ((coneX_box_nulambda H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (.leaf (65536 * ((-wA 0) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) ((coneX_box_gammalambda H).1) ((coneX_box_gammalambda H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * (alpha * eps))))) ((coneX_box_lambdalambda H).1) ((coneX_box_lambdalambda H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0))))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))) + (1 : ℝ) * ((u 1) * ((-1 : ℝ) * ((-wA 0) * (-wC 2)) + (1 : ℝ) * ((wA 2) * (wC 0)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wC 1) * (-wA 0)) + (-1 : ℝ) * ((wA 1) * (wC 0)))))))) ((coneX_box_etalambda H).1) ((coneX_box_etalambda H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 0)))) (.leaf (65536 * ((u 3) * eps)))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 1) * (wB 2)))) (.leaf (65536 * ((wC 3) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 2) * (wC 0)))) (.leaf (65536 * ((u 3) * eps)))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 2) * (wC 0)))) (.leaf (65536 * ((u 3) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (wC 0))))) ((coneX_box_betalambda H).1) ((coneX_box_betalambda H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * eps)))) ((coneX_box_kappalambda H).1) ((coneX_box_kappalambda H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3))))))) ((coneX_box_zetalambda H).1) ((coneX_box_zetalambda H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 1) * (wB 2)))) (.leaf (65536 * ((wC 3) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * (wB 2)))) (.leaf (65536 * ((wC 3) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (wB 2))))) ((coneX_box_deltalambda H).1) ((coneX_box_deltalambda H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 3) * eps)))) ((coneX_box_mulambda H).1) ((coneX_box_mulambda H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))))) ((coneX_box_thetalambda H).1) ((coneX_box_thetalambda H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_mu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubMu coneHiSubMu (BinTrie.getD 0 4 (coneXSubMu u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubMu, mkFullFourTrie, coneLoSubMu, coneHiSubMu]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wB 2))) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wB 0) * (wA 3)))) (.leaf (65536 * ((u 3) * (-wB 1)))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((wA 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 1) * (wC 3)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((u 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * (-wB 1)))) (.leaf (65536 * ((yMin 0) * (wC 0))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wB 2))) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wB 0) * (wA 3)))) (.leaf (65536 * ((u 3) * (-wB 1)))))) (.branch (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((wA 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 1) * (wC 3)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wB 2))) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) (.branch (.leaf (65536 * ((wB 0) * (wA 3)))) (.leaf (65536 * ((u 3) * (-wB 1))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wB 2))) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wB 2)))) ((coneX_box_mu H).1) ((coneX_box_mu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3))))))) ((coneX_box_iotamu H).1) ((coneX_box_iotamu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 0) * (wA 3)))) (.leaf (65536 * ((u 3) * (-wB 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * (wA 3))))) ((coneX_box_epsilonmu H).1) ((coneX_box_epsilonmu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (-wB 1))))) ((coneX_box_numu H).1) ((coneX_box_numu H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((wA 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((wA 1) * (wC 3)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) (.leaf (65536 * ((wA 1) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) ((coneX_box_gammamu H).1) ((coneX_box_gammamu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (alpha * eps))))) ((coneX_box_lambdamu H).1) ((coneX_box_lambdamu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 1) * (wC 3)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (wC 3))))) ((coneX_box_etamu H).1) ((coneX_box_etamu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((u 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * (-wB 1)))) (.leaf (65536 * ((yMin 0) * (wC 0))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((u 0) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((u 0) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) ((coneX_box_betamu H).1) ((coneX_box_betamu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (alpha * eps))))) ((coneX_box_kappamu H).1) ((coneX_box_kappamu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1))))))) ((coneX_box_zetamu H).1) ((coneX_box_zetamu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 2) * (-wB 1)))) (.leaf (65536 * ((yMin 0) * (wC 0))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * (-wB 1)))) (.leaf (65536 * ((yMin 0) * (wC 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (-wB 1))))) ((coneX_box_deltamu H).1) ((coneX_box_deltamu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 0) * (wC 0))))) ((coneX_box_mumu H).1) ((coneX_box_mumu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))))) ((coneX_box_thetamu H).1) ((coneX_box_thetamu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_nu {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubNu coneHiSubNu (BinTrie.getD 0 4 (coneXSubNu u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubNu, mkFullFourTrie, coneLoSubNu, coneHiSubNu]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wC 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (.leaf (65536 * ((u 1) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((wC 1) * (wA 3)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((wB 0) * (wC 1)))) (.leaf (65536 * ((u 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (.leaf (65536 * ((yMin 1) * (wC 1))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wC 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (.leaf (65536 * ((u 1) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((wC 1) * (wA 3)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wC 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (.leaf (65536 * ((u 1) * (wB 3))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wC 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wC 0)))) ((coneX_box_nu H).1) ((coneX_box_nu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) ((coneX_box_iotanu H).1) ((coneX_box_iotanu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))) (.leaf (65536 * ((u 1) * (wB 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) ((coneX_box_epsilonnu H).1) ((coneX_box_epsilonnu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * (wB 3))))) ((coneX_box_nunu H).1) ((coneX_box_nunu H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((wC 1) * (wA 3)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))))) (.leaf (65536 * ((wA 2) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((-wA 0) * ((-1 : ℝ) * ((wC 3) * (-wB 1)) + (-1 : ℝ) * ((wC 1) * (wB 3)))) + (1 : ℝ) * ((wA 1) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((wA 3) * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))))) ((coneX_box_gammanu H).1) ((coneX_box_gammanu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (alpha * eps))))) ((coneX_box_lambdanu H).1) ((coneX_box_lambdanu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wC 1) * (wA 3)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 1) * (wA 3))))) ((coneX_box_etanu H).1) ((coneX_box_etanu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((wB 0) * (wC 1)))) (.leaf (65536 * ((u 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (.leaf (65536 * ((yMin 1) * (wC 1))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 0) * (wC 1)))) (.leaf (65536 * ((u 1) * (alpha * eps))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 0) * (wC 1)))) (.leaf (65536 * ((u 1) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 0) * (wC 1))))) ((coneX_box_betanu H).1) ((coneX_box_betanu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * (alpha * eps))))) ((coneX_box_kappanu H).1) ((coneX_box_kappanu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) ((coneX_box_zetanu H).1) ((coneX_box_zetanu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (.leaf (65536 * ((yMin 1) * (wC 1))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))) (.leaf (65536 * ((yMin 1) * (wC 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))) ((coneX_box_deltanu H).1) ((coneX_box_deltanu H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 1) * (wC 1))))) ((coneX_box_munu H).1) ((coneX_box_munu H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0))))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 0)))))))) ((coneX_box_thetanu H).1) ((coneX_box_thetanu H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_xi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubXi coneHiSubXi (BinTrie.getD 0 4 (coneXSubXi u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubXi, mkFullFourTrie, coneLoSubXi, coneHiSubXi]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wC 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (wB 2)))))) (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 3)))) (.leaf (65536 * ((-wB 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((wC 0) * (-wB 1)))) (.leaf (65536 * ((u 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wB 2) * (-wA 0)))) (.leaf (65536 * ((yMin 2) * (-wC 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wC 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (wB 2)))))) (.branch (.branch (.leaf (65536 * ((wB 2) * (wC 3)))) (.leaf (65536 * ((-wB 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wC 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) (.branch (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (wB 2))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wC 1))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wC 1)))) ((coneX_box_xi H).1) ((coneX_box_xi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wB 0) * (wC 3)) + (1 : ℝ) * ((wC 0) * (wB 3)))) + (1 : ℝ) * ((u 3) * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))))) ((coneX_box_iotaxi H).1) ((coneX_box_iotaxi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))))) (.leaf (65536 * ((u 3) * (wB 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1))))))) ((coneX_box_epsilonxi H).1) ((coneX_box_epsilonxi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wB 2))))) ((coneX_box_nuxi H).1) ((coneX_box_nuxi H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 2) * (wC 3)))) (.leaf (65536 * ((-wB 1) * eps)))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 2) * (wC 3)))) (.leaf (65536 * ((-wB 1) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (wC 3))))) ((coneX_box_gammaxi H).1) ((coneX_box_gammaxi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wB 1) * eps)))) ((coneX_box_lambdaxi H).1) ((coneX_box_lambdaxi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wA 1) * (wC 3)) + (-1 : ℝ) * ((wC 1) * (wA 3)))))) ((coneX_box_etaxi H).1) ((coneX_box_etaxi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((wC 0) * (-wB 1)))) (.leaf (65536 * ((u 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wB 2) * (-wA 0)))) (.leaf (65536 * ((yMin 2) * (-wC 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wC 0) * (-wB 1)))) (.leaf (65536 * ((u 2) * (alpha * eps))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wC 0) * (-wB 1)))) (.leaf (65536 * ((u 2) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * (-wB 1))))) ((coneX_box_betaxi H).1) ((coneX_box_betaxi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (alpha * eps))))) ((coneX_box_kappaxi H).1) ((coneX_box_kappaxi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1))))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wA 2) * (wB 3)) + (-1 : ℝ) * ((wB 2) * (wA 3)))) + (1 : ℝ) * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wB 3)) + (-1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((wA 1) * (wB 2)) + (1 : ℝ) * ((wA 2) * (-wB 1)))))))) ((coneX_box_zetaxi H).1) ((coneX_box_zetaxi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 2) * (-wA 0)))) (.leaf (65536 * ((yMin 2) * (-wC 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 2) * (-wA 0)))) (.leaf (65536 * ((yMin 2) * (-wC 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * (-wA 0))))) ((coneX_box_deltaxi H).1) ((coneX_box_deltaxi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 2) * (-wC 2))))) ((coneX_box_muxi H).1) ((coneX_box_muxi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))))) ((coneX_box_thetaxi H).1) ((coneX_box_thetaxi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_omicron {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubOmicron coneHiSubOmicron (BinTrie.getD 0 4 (coneXSubOmicron u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubOmicron, mkFullFourTrie, coneLoSubOmicron, coneHiSubOmicron]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wA 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf (65536 * ((u 2) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((wB 3) * (-wC 2)))) (.leaf (65536 * ((wB 2) * eps)))) (.branch (.leaf (65536 * ((wC 3) * (-wA 0)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (.leaf (65536 * ((u 0) * (yMin 0))))) (.branch (.leaf (65536 * ((wA 1) * (-wC 2)))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * (wB 0)))) (.leaf (65536 * ((yMin 3) * (wC 3))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wA 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf (65536 * ((u 2) * (wB 3)))))) (.branch (.branch (.leaf (65536 * ((wB 3) * (-wC 2)))) (.leaf (65536 * ((wB 2) * eps)))) (.branch (.leaf (65536 * ((wC 3) * (-wA 0)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wA 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf (65536 * ((u 2) * (wB 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wA 3))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wA 3)))) (H.hub.wAThreeUnit.1) (H.hub.wAThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))))) ((coneX_box_iotaomicron H).1) ((coneX_box_iotaomicron H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))))) (.leaf (65536 * ((u 2) * (wB 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3))))))) ((coneX_box_epsilonomicron H).1) ((coneX_box_epsilonomicron H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (wB 3))))) ((coneX_box_nuomicron H).1) ((coneX_box_nuomicron H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wB 3) * (-wC 2)))) (.leaf (65536 * ((wB 2) * eps)))) (.branch (.leaf (65536 * ((wC 3) * (-wA 0)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wB 3) * (-wC 2)))) (.leaf (65536 * ((wB 2) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 3) * (-wC 2))))) ((coneX_box_gammaomicron H).1) ((coneX_box_gammaomicron H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 2) * eps)))) ((coneX_box_lambdaomicron H).1) ((coneX_box_lambdaomicron H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wC 3) * (-wA 0)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 3) * (-wA 0))))) ((coneX_box_etaomicron H).1) ((coneX_box_etaomicron H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (.leaf (65536 * ((u 0) * (yMin 0))))) (.branch (.leaf (65536 * ((wA 1) * (-wC 2)))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((wA 2) * (wB 0)))) (.leaf (65536 * ((yMin 3) * (wC 3))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (.leaf (65536 * ((u 0) * (yMin 0))))) (.branch (.leaf (65536 * ((wA 1) * (-wC 2)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1))))) (.leaf (65536 * ((u 0) * (yMin 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wB 0) * (wC 1)) + (1 : ℝ) * ((wC 0) * (-wB 1)))))) ((coneX_box_betaomicron H).1) ((coneX_box_betaomicron H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (yMin 0))))) ((coneX_box_kappaomicron H).1) ((coneX_box_kappaomicron H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 1) * (-wC 2)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * (-wC 2))))) ((coneX_box_zetaomicron H).1) ((coneX_box_zetaomicron H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 2) * (wB 0)))) (.leaf (65536 * ((yMin 3) * (wC 3))))) (.branch (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 2) * (wB 0)))) (.leaf (65536 * ((yMin 3) * (wC 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (wB 0))))) ((coneX_box_deltaomicron H).1) ((coneX_box_deltaomicron H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 3) * (wC 3))))) ((coneX_box_muomicron H).1) ((coneX_box_muomicron H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * ((1 : ℝ) * ((wA 2) * (wC 3)) + (1 : ℝ) * ((wA 3) * (-wC 2))))))) ((coneX_box_thetaomicron H).1) ((coneX_box_thetaomicron H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneBoxSub_shared_pi {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) :
    BoxHolds 4 coneLoSubPi coneHiSubPi (BinTrie.getD 0 4 (coneXSubPi u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubPi, mkFullFourTrie, coneLoSubPi, coneHiSubPi]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (wB 3))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wC 0)))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (.leaf (65536 * ((wB 3) * eps)))) (.branch (.leaf (65536 * ((wC 0) * (wA 3)))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((u 1) * (yMin 1))))) (.branch (.leaf (65536 * ((wA 2) * (wC 1)))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((wC 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wB 3))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wC 0)))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (.leaf (65536 * ((wB 3) * eps)))) (.branch (.leaf (65536 * ((wC 0) * (wA 3)))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wB 3))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))))) (.branch (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wC 0))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wB 3))) (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wB 3)))) (H.hub.wBThreeUnit.1) (H.hub.wBThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((1 : ℝ) * ((wC 3) * (-wB 1)) + (1 : ℝ) * ((wC 1) * (wB 3))))))) ((coneX_box_iotapi H).1) ((coneX_box_iotapi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))) (.leaf (65536 * ((u 3) * (wC 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) ((coneX_box_epsilonpi H).1) ((coneX_box_epsilonpi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * (wC 0))))) ((coneX_box_nupi H).1) ((coneX_box_nupi H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (.leaf (65536 * ((wB 3) * eps)))) (.branch (.leaf (65536 * ((wC 0) * (wA 3)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2))))) (.leaf (65536 * ((wB 3) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (wC 3)) + (1 : ℝ) * ((wB 3) * (-wC 2)))))) ((coneX_box_gammapi H).1) ((coneX_box_gammapi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wB 3) * eps)))) ((coneX_box_lambdapi H).1) ((coneX_box_lambdapi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wC 0) * (wA 3)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * (wA 3))))) ((coneX_box_etapi H).1) ((coneX_box_etapi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((u 1) * (yMin 1))))) (.branch (.leaf (65536 * ((wA 2) * (wC 1)))) (.leaf ((0 : ℝ))))) (.branch (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((wC 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((u 1) * (yMin 1))))) (.branch (.leaf (65536 * ((wA 2) * (wC 1)))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (.leaf (65536 * ((u 1) * (yMin 1)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) ((coneX_box_betapi H).1) ((coneX_box_betapi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 1) * (yMin 1))))) ((coneX_box_kappapi H).1) ((coneX_box_kappapi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((wA 2) * (wC 1)))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 2) * (wC 1))))) ((coneX_box_zetapi H).1) ((coneX_box_zetapi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((wC 0) * eps)))) (.branch (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0))))) (.leaf (65536 * ((wC 0) * eps))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wB 2) * (-wA 0)) + (1 : ℝ) * ((wA 2) * (wB 0)))))) ((coneX_box_deltapi H).1) ((coneX_box_deltapi H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * eps)))) ((coneX_box_mupi H).1) ((coneX_box_mupi H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3)))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * ((-1 : ℝ) * ((wA 1) * (wC 3)) + (1 : ℝ) * ((wC 1) * (wA 3))))))) ((coneX_box_thetapi H).1) ((coneX_box_thetapi H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneThreeVsOne_boxHolds_caseA {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) (huZeroPos : ((0 : Int) : ℝ) ≤ 65536 * (u 0)) :
    BoxHolds 8 (mkConeCaseALoTr epsLoI gamLoI) (mkConeCaseAHiTr epsHiI gamHiI) (coneThreeVsOneX u yMin wA wB wC eps alpha) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, mkSpineFourTrie, mkConeCaseALoTr, mkConeCaseAHiTr]
  exact boxHolds_step 7 ((.branch (.branch (.branch (.branch coneLoSubAlphaCaseA coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) (.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))))) ((.branch (.branch (.branch (.branch coneHiSubAlphaCaseA coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) (.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))))) ((.branch (.branch (.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha)) (.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha))) (.branch (.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha)) (.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha))))) ((.branch (.branch (.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha)) (.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha))) (.branch (.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha)) (.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha))))) (boxHolds_step 6 ((.branch (.branch (.branch coneLoSubAlphaCaseA coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron)))) ((.branch (.branch (.branch coneHiSubAlphaCaseA coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron)))) ((.branch (.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha)) (.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha)))) ((.branch (.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha)) (.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha)))) (boxHolds_step 5 ((.branch (.branch coneLoSubAlphaCaseA coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu))) ((.branch (.branch coneHiSubAlphaCaseA coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu))) ((.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha))) ((.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubAlphaCaseA coneLoSubIota)) ((.branch coneHiSubAlphaCaseA coneHiSubIota)) ((coneXSubAlpha u yMin wA wB wC eps alpha)) ((coneXSubIota u yMin wA wB wC eps alpha)) ((coneBoxSub_caseA_alpha H huZeroPos)) ((coneBoxSub_shared_iota H))) (boxHolds_step 4 ((.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) ((.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) ((coneXSubEpsilon u yMin wA wB wC eps alpha)) ((coneXSubNu u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_epsilon H)) ((coneBoxSub_shared_nu H)))) (boxHolds_step 5 ((.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) ((.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) ((.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha))) ((.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubGamma coneLoSubLambda)) ((.branch coneHiSubGamma coneHiSubLambda)) ((coneXSubGamma u yMin wA wB wC eps alpha)) ((coneXSubLambda u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_gamma H)) ((coneBoxSub_shared_lambda H))) (boxHolds_step 4 ((.branch coneLoSubEta coneLoSubOmicron)) ((.branch coneHiSubEta coneHiSubOmicron)) ((coneXSubEta u yMin wA wB wC eps alpha)) ((coneXSubOmicron u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_eta H)) ((coneBoxSub_shared_omicron H))))) (boxHolds_step 6 ((.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi)))) ((.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi)))) ((.branch (.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha)) (.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha)))) ((.branch (.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha)) (.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha)))) (boxHolds_step 5 ((.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi))) ((.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi))) ((.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha))) ((.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubBeta coneLoSubKappa)) ((.branch coneHiSubBeta coneHiSubKappa)) ((coneXSubBeta u yMin wA wB wC eps alpha)) ((coneXSubKappa u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_beta H)) ((coneBoxSub_shared_kappa H))) (boxHolds_step 4 ((.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) ((.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) ((coneXSubZeta u yMin wA wB wC eps alpha)) ((coneXSubXi u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_zeta H)) ((coneBoxSub_shared_xi H)))) (boxHolds_step 5 ((.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))) ((.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))) ((.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha))) ((.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubDelta coneLoSubMu)) ((.branch coneHiSubDelta coneHiSubMu)) ((coneXSubDelta u yMin wA wB wC eps alpha)) ((coneXSubMu u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_delta H)) ((coneBoxSub_shared_mu H))) (boxHolds_step 4 ((.branch coneLoSubTheta coneLoSubPi)) ((.branch coneHiSubTheta coneHiSubPi)) ((coneXSubTheta u yMin wA wB wC eps alpha)) ((coneXSubPi u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_theta H)) ((coneBoxSub_shared_pi H)))))
private lemma coneBoxSub_caseB_alpha {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) (huZeroNeg : 65536 * (u 0) ≤ ((0 : Int) : ℝ)) :
    BoxHolds 4 coneLoSubAlphaCaseB coneHiSubAlphaCaseB (BinTrie.getD 0 4 (coneXSubAlpha u yMin wA wB wC eps alpha)) := by
  dsimp only [coneXSubAlpha, mkFullFourTrie, coneLoSubAlphaCaseB, coneHiSubAlphaCaseB]
  exact boxHolds_step 3 (.branch (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)))) (.branch (.branch (.branch (.branch .zero (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)))) (.branch (.branch (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ)))))) (.branch (.branch (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ)))))) (boxHolds_step 2 (.branch (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch .zero (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))))) (.branch (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch .zero (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) (.branch (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps))))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch .zero (.leaf (65536 : Int))) (.leaf (65536 * (u 0))) (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) (boxHolds_base (.leaf (-65536 : Int)) .zero (BinTrie.getD 0 0 (.leaf (65536 * (u 0)))) (H.hub.uZeroFull.1) (huZeroNeg)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))))) ((coneX_box_iotaalpha H).1) ((coneX_box_iotaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-wA 0) * (-wB 1)))) (.leaf (65536 * ((wC 0) * (alpha * eps)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-wA 0) * (-wB 1))))) ((coneX_box_epsilonalpha H).1) ((coneX_box_epsilonalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wC 0) * (alpha * eps))))) ((coneX_box_nualpha H).1) ((coneX_box_nualpha H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2))))) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0)))))) (.leaf (65536 * ((u 2) * (yMin 2)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((wA 1) * ((1 : ℝ) * ((wB 0) * (-wC 2)) + (1 : ℝ) * ((wB 2) * (wC 0))))))) ((coneX_box_gammaalpha H).1) ((coneX_box_gammaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 2) * (yMin 2))))) ((coneX_box_lambdaalpha H).1) ((coneX_box_lambdaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wA 1) * (-wC 2)) + (-1 : ℝ) * ((wA 2) * (wC 1)))))) ((coneX_box_etaalpha H).1) ((coneX_box_etaalpha H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero))))) (boxHolds_step 2 (.branch (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero))) (.branch (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero))) (.branch (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))))) (.branch (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ))))) (boxHolds_step 1 (.branch (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int)))) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int)))) (.branch (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3))))) (boxHolds_step 0 (.branch .zero (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * (wC 3))) (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1)))))) (boxHolds_base .zero (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * (wC 3)))) (H.hub.wCThreeUnit.1) (H.hub.wCThreeUnit.2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 3) * ((1 : ℝ) * ((-wB 1) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 1))))))) ((coneX_box_kappaalpha H).1) ((coneX_box_kappaalpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0))))))) (.leaf (65536 * ((u 0) * (wC 3)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((u 0) * ((1 : ℝ) * ((wA 1) * (wB 3)) + (1 : ℝ) * ((wA 3) * (-wB 1)))) + (1 : ℝ) * ((u 1) * ((1 : ℝ) * ((wB 3) * (-wA 0)) + (1 : ℝ) * ((wB 0) * (wA 3)))) + (1 : ℝ) * ((u 3) * ((1 : ℝ) * ((-wA 0) * (-wB 1)) + (-1 : ℝ) * ((wA 1) * (wB 0)))))))) ((coneX_box_zetaalpha H).1) ((coneX_box_zetaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((u 0) * (wC 3))))) ((coneX_box_xialpha H).1) ((coneX_box_xialpha H).2)))) (boxHolds_step 1 (.branch (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (-65536 : Int)) .zero)) (.branch (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.branch (.leaf (65536 : Int)) .zero)) (.branch (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0))))) (.branch (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ)))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) (.leaf (-65536 : Int))) (.branch (.leaf (65536 : Int)) (.leaf (65536 : Int))) (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0))))) (.leaf (65536 * ((yMin 0) * (wB 0)))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((-1 : ℝ) * ((wB 0) * (-wC 2)) + (-1 : ℝ) * ((wB 2) * (wC 0)))))) ((coneX_box_deltaalpha H).1) ((coneX_box_deltaalpha H).2)) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((yMin 0) * (wB 0))))) ((coneX_box_mualpha H).1) ((coneX_box_mualpha H).2))) (boxHolds_step 0 (.branch (.leaf (-65536 : Int)) .zero) (.branch (.leaf (65536 : Int)) .zero) (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3))))) (.leaf ((0 : ℝ))) (boxHolds_base (.leaf (-65536 : Int)) (.leaf (65536 : Int)) (BinTrie.getD 0 0 (.leaf (65536 * ((1 : ℝ) * ((wC 3) * (-wA 0)) + (1 : ℝ) * ((wC 0) * (wA 3)))))) ((coneX_box_thetaalpha H).1) ((coneX_box_thetaalpha H).2)) (boxHolds_base .zero .zero (BinTrie.getD 0 0 (.leaf ((0 : ℝ)))) (pad_zero_le) (pad_le_zero)))))
private lemma coneThreeVsOne_boxHolds_caseB {u yMin wA wB wC : Fin 4 → ℝ} {eps alpha : ℝ} {epsLoI epsHiI gamLoI gamHiI : Int} (H : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI) (huZeroNeg : 65536 * (u 0) ≤ ((0 : Int) : ℝ)) :
    BoxHolds 8 (mkConeCaseBLoTr epsLoI gamLoI) (mkConeCaseBHiTr epsHiI gamHiI) (coneThreeVsOneX u yMin wA wB wC eps alpha) := by
  dsimp only [coneThreeVsOneX, coneThreeVsOneXTrie, mkSpineFourTrie, mkConeCaseBLoTr, mkConeCaseBHiTr]
  exact boxHolds_step 7 ((.branch (.branch (.branch (.branch coneLoSubAlphaCaseB coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) (.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))))) ((.branch (.branch (.branch (.branch coneHiSubAlphaCaseB coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) (.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))))) ((.branch (.branch (.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha)) (.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha))) (.branch (.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha)) (.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha))))) ((.branch (.branch (.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha)) (.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha))) (.branch (.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha)) (.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha))))) (boxHolds_step 6 ((.branch (.branch (.branch coneLoSubAlphaCaseB coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) (.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron)))) ((.branch (.branch (.branch coneHiSubAlphaCaseB coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) (.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron)))) ((.branch (.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha)) (.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha)))) ((.branch (.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha)) (.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha)))) (boxHolds_step 5 ((.branch (.branch coneLoSubAlphaCaseB coneLoSubIota) (.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu))) ((.branch (.branch coneHiSubAlphaCaseB coneHiSubIota) (.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu))) ((.branch (coneXSubAlpha u yMin wA wB wC eps alpha) (coneXSubIota u yMin wA wB wC eps alpha))) ((.branch (coneXSubEpsilon u yMin wA wB wC eps alpha) (coneXSubNu u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubAlphaCaseB coneLoSubIota)) ((.branch coneHiSubAlphaCaseB coneHiSubIota)) ((coneXSubAlpha u yMin wA wB wC eps alpha)) ((coneXSubIota u yMin wA wB wC eps alpha)) ((coneBoxSub_caseB_alpha H huZeroNeg)) ((coneBoxSub_shared_iota H))) (boxHolds_step 4 ((.branch (mkConeLoSubEpsilon epsLoI) coneLoSubNu)) ((.branch (mkConeHiSubEpsilon epsHiI) coneHiSubNu)) ((coneXSubEpsilon u yMin wA wB wC eps alpha)) ((coneXSubNu u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_epsilon H)) ((coneBoxSub_shared_nu H)))) (boxHolds_step 5 ((.branch (.branch coneLoSubGamma coneLoSubLambda) (.branch coneLoSubEta coneLoSubOmicron))) ((.branch (.branch coneHiSubGamma coneHiSubLambda) (.branch coneHiSubEta coneHiSubOmicron))) ((.branch (coneXSubGamma u yMin wA wB wC eps alpha) (coneXSubLambda u yMin wA wB wC eps alpha))) ((.branch (coneXSubEta u yMin wA wB wC eps alpha) (coneXSubOmicron u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubGamma coneLoSubLambda)) ((.branch coneHiSubGamma coneHiSubLambda)) ((coneXSubGamma u yMin wA wB wC eps alpha)) ((coneXSubLambda u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_gamma H)) ((coneBoxSub_shared_lambda H))) (boxHolds_step 4 ((.branch coneLoSubEta coneLoSubOmicron)) ((.branch coneHiSubEta coneHiSubOmicron)) ((coneXSubEta u yMin wA wB wC eps alpha)) ((coneXSubOmicron u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_eta H)) ((coneBoxSub_shared_omicron H))))) (boxHolds_step 6 ((.branch (.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) (.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi)))) ((.branch (.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) (.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi)))) ((.branch (.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha)) (.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha)))) ((.branch (.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha)) (.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha)))) (boxHolds_step 5 ((.branch (.branch coneLoSubBeta coneLoSubKappa) (.branch (mkConeLoSubZeta gamLoI) coneLoSubXi))) ((.branch (.branch coneHiSubBeta coneHiSubKappa) (.branch (mkConeHiSubZeta gamHiI) coneHiSubXi))) ((.branch (coneXSubBeta u yMin wA wB wC eps alpha) (coneXSubKappa u yMin wA wB wC eps alpha))) ((.branch (coneXSubZeta u yMin wA wB wC eps alpha) (coneXSubXi u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubBeta coneLoSubKappa)) ((.branch coneHiSubBeta coneHiSubKappa)) ((coneXSubBeta u yMin wA wB wC eps alpha)) ((coneXSubKappa u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_beta H)) ((coneBoxSub_shared_kappa H))) (boxHolds_step 4 ((.branch (mkConeLoSubZeta gamLoI) coneLoSubXi)) ((.branch (mkConeHiSubZeta gamHiI) coneHiSubXi)) ((coneXSubZeta u yMin wA wB wC eps alpha)) ((coneXSubXi u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_zeta H)) ((coneBoxSub_shared_xi H)))) (boxHolds_step 5 ((.branch (.branch coneLoSubDelta coneLoSubMu) (.branch coneLoSubTheta coneLoSubPi))) ((.branch (.branch coneHiSubDelta coneHiSubMu) (.branch coneHiSubTheta coneHiSubPi))) ((.branch (coneXSubDelta u yMin wA wB wC eps alpha) (coneXSubMu u yMin wA wB wC eps alpha))) ((.branch (coneXSubTheta u yMin wA wB wC eps alpha) (coneXSubPi u yMin wA wB wC eps alpha))) (boxHolds_step 4 ((.branch coneLoSubDelta coneLoSubMu)) ((.branch coneHiSubDelta coneHiSubMu)) ((coneXSubDelta u yMin wA wB wC eps alpha)) ((coneXSubMu u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_delta H)) ((coneBoxSub_shared_mu H))) (boxHolds_step 4 ((.branch coneLoSubTheta coneLoSubPi)) ((.branch coneHiSubTheta coneHiSubPi)) ((coneXSubTheta u yMin wA wB wC eps alpha)) ((coneXSubPi u yMin wA wB wC eps alpha)) ((coneBoxSub_shared_theta H)) ((coneBoxSub_shared_pi H)))))

theorem coneThreeVsOne_wiring
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha epsLo epsMax aLo aHi : ℝ}
    (aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI : Int)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLoPos : 0 < epsLo) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hepsMaxLt : epsMax < (1 / 4 : ℝ))
    (haLoNn : 0 ≤ aLo) (haLo : aLo ≤ alpha) (haHi : alpha ≤ aHi) (haHiLe : aHi ≤ 1)
    (hRowZero : (aLoNum : ℝ) / (aLoDen : ℝ) = aLo ∧ 0 < (aLoDen : ℝ))
    (hRowOne : (aHiNum : ℝ) / (aHiDen : ℝ) = aHi ∧ 0 < (aHiDen : ℝ))
    (hRowR : (rNum : ℝ) / (rRhs : ℝ) = ((1 - 2 * epsMax) / (1 + 2 * epsMax)) / 65536 ∧
      0 < (rRhs : ℝ))
    (hEpsLoI : (epsLoI : ℝ) ≤ 65536 * epsLo)
    (hEpsHiI : 65536 * epsMax ≤ (epsHiI : ℝ))
    (hGamLoI : (gamLoI : ℝ) ≤ 65536 * (aLo * epsLo))
    (hGamHiI : 65536 * (aHi * epsMax) ≤ (gamHiI : ℝ))
    (hCert : HasSubcaseTwoBPolarCertificate c) :
    ∃ X : Nat → ℝ,
      BinTrie.AllHold (BaseRowValid 8 X)
        (mkConeBaseTr aLoNum aLoDen aHiNum aHiDen rNum rRhs) ∧
      BinTrie.AllHold (MulNodeValid 8 65536 X) coneThreeVsOneMulTr ∧
      (BoxHolds 8 (mkConeCaseALoTr epsLoI gamLoI) (mkConeCaseAHiTr epsHiI gamHiI) X ∨
      BoxHolds 8 (mkConeCaseBLoTr epsLoI gamLoI) (mkConeCaseBHiTr epsHiI gamHiI) X) := by
  obtain ⟨c', PointPool, PolarPool, wA, wB, wC, u, yMin, hcOr, _hc'Top, hCube, hChords,
    hPolar, hMaxDet, hBasis, hPairs, hwA, hwB, hwC, hu, hy, hwAEq, hwBEq, hwCEq,
    huSup, huDir, huWid, huWlog⟩ := extract_wlog_hub_subsystem hCert
  have hcEq := eq_coneRefMat_of_isThreeVsOneContactMatrix hc
  have hc'Eq : c' = coneRefMat eps alpha := by
    rcases hcOr with rfl | rfl
    · exact hcEq
    · rw [hcEq, coneRefMat_swap_zero_two]
  have hc' : IsThreeVsOneContactMatrix c' eps alpha := by
    rw [hc'Eq]; exact isThreeVsOneContactMatrix_coneRefMat eps alpha
  have hepsPos : 0 < eps := lt_of_lt_of_le hepsLoPos hepsLo
  have hepsLtQ : eps < (1 / 4 : ℝ) := lt_of_le_of_lt hepsHi hepsMaxLt
  have halphaLo : 0 ≤ alpha := le_trans haLoNn haLo
  have halphaHi : alpha ≤ 1 := le_trans haHi haHiLe
  obtain ⟨huThreeNn, huOnePos, _, huZeroAddTwoNn, _, _, _⟩ :=
    threeVsOne_diagFaceUpperThree_blocker_structure hc' hepsPos hepsLtQ halphaLo halphaHi
      hCube hChords hy huSup huDir huWid
  have huOneNn : 0 ≤ u 1 := le_of_lt huOnePos
  have huTwoNn : 0 ≤ u 2 := by linarith
  have hHub := mk_hubBaseBoxHyp hCube hChords hPolar hMaxDet hBasis hwA hwB hwC hu hy
    hwAEq hwBEq hwCEq huOneNn huTwoNn huThreeNn
  have hGamLo : aLo * epsLo ≤ alpha * eps :=
    mul_le_mul haLo hepsLo (le_of_lt hepsLoPos) halphaLo
  have hGamHi : alpha * eps ≤ aHi * epsMax :=
    mul_le_mul haHi hepsHi (le_of_lt hepsPos) (le_trans halphaLo haHi)
  have hGamNn : 0 ≤ alpha * eps := mul_nonneg halphaLo (le_of_lt hepsPos)
  have hGamLeOne : alpha * eps ≤ 1 := by nlinarith only [halphaHi, hepsLtQ, halphaLo, hepsPos]
  have hBoxHyp : ConeBaseBoxHyp u yMin wA wB wC eps alpha epsLoI epsHiI gamLoI gamHiI :=
    { hub := hHub
      epsFull := ⟨by push_cast; linarith only [hepsPos], by push_cast; linarith only [hepsLtQ]⟩
      gamFull := ⟨by push_cast; linarith only [hGamNn], by push_cast; linarith only [hGamLeOne]⟩
      epsBox := ⟨by linarith only [hEpsLoI, hepsLo], by linarith only [hEpsHiI, hepsHi]⟩
      gamBox := ⟨by linarith only [hGamLoI, hGamLo], by linarith only [hGamHiI, hGamHi]⟩ }
  obtain ⟨hPairZO, hPairZT, hPairOT⟩ :=
    threeVsOne_rMin_pair_bound hc' hepsPos hepsHi hepsMaxLt hChords hPolar hMaxDet hBasis hPairs hu
  have hRZero : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(20, aLoNum), (21, -aLoDen)], rhs := 0 } := by
    refine ⟨termsAllLtTwoPowEight_sound rfl, ?_⟩
    dsimp only [evalTermsReal]
    rw [coneX_val_betaepsilon, coneX_val_betazeta]
    have hLe : (aLoNum : ℝ) ≤ alpha * (aLoDen : ℝ) := by
      have h1 : (aLoNum : ℝ) / (aLoDen : ℝ) ≤ alpha := by linarith only [hRowZero.1, haLo]
      exact (div_le_iff₀ hRowZero.2).mp h1
    push_cast; nlinarith only [hLe, hepsPos]
  have hROne : BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
      { terms := [(20, -aHiNum), (21, aHiDen)], rhs := 0 } := by
    refine ⟨termsAllLtTwoPowEight_sound rfl, ?_⟩
    dsimp only [evalTermsReal]
    rw [coneX_val_betaepsilon, coneX_val_betazeta]
    have hLe : alpha * (aHiDen : ℝ) ≤ (aHiNum : ℝ) := by
      have h1 : alpha ≤ (aHiNum : ℝ) / (aHiDen : ℝ) := by linarith only [hRowOne.1, haHi]
      exact (le_div_iff₀ hRowOne.2).mp h1
    push_cast; nlinarith only [hLe, hepsPos]
  have mkRPair {iA iB : Nat} {uA uB : ℝ}
      (hiA : iA < 2 ^ 8) (hiB : iB < 2 ^ 8)
      (hVA : coneThreeVsOneX u yMin wA wB wC eps alpha iA = 65536 * uA)
      (hVB : coneThreeVsOneX u yMin wA wB wC eps alpha iB = 65536 * uB)
      (hP : ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (uA + uB) ≤ 1) :
      BaseRowValid 8 (coneThreeVsOneX u yMin wA wB wC eps alpha)
       { terms := [(iA, rNum), (iB, rNum)], rhs := rRhs } := by
    refine ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption, ?_⟩
    dsimp only [evalTermsReal]
    rw [hVA, hVB]
    have hNumEq : (rNum : ℝ) = (((1 - 2 * epsMax) / (1 + 2 * epsMax)) / 65536) * (rRhs : ℝ) :=
      (div_eq_iff (ne_of_gt hRowR.2)).mp hRowR.1
    rw [hNumEq]
    have hAlg : (((1 - 2 * epsMax) / (1 + 2 * epsMax)) / 65536 * (rRhs : ℝ)) * (65536 * uA) +
       ((((1 - 2 * epsMax) / (1 + 2 * epsMax)) / 65536 * (rRhs : ℝ)) * (65536 * uB) + 0) =
       (rRhs : ℝ) * (((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (uA + uB)) := by ring
    have hProd := mul_le_mul_of_nonneg_left hP (le_of_lt hRowR.2)
    linarith only [hAlg, hProd]
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceUpperThree hc'
  have huDirCone : -(u 0 * (-eps / 2) + u 1 * (1 / 2 - eps) + u 2 * (-eps / 2) +
      u 3 * (-(1 / 2 + eps))) ≤ 0 := by
    simp only [Fin.sum_univ_four, dZ, dO, dTw, dTh] at huDir; linarith
  have hwAHub := polar_hub_chord_properties hChords hPolar hwA hwAEq
  have hwBHub := polar_hub_chord_properties hChords hPolar hwB hwBEq
  have hwCHub := polar_hub_chord_properties hChords hPolar hwC hwCEq
  subst hc'Eq
  have H : ConeThreeVsOneHyp u yMin wA wB wC eps alpha
      aLoNum aLoDen aHiNum aHiDen rNum rRhs epsLoI epsHiI gamLoI gamHiI :=
    { box := hBoxHyp
      rowZeroValid := hRZero
      rowOneValid := hROne
      rowTwoValid := mkRPair (by decide) (by decide) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_beta _ _ _ _ _ _ _) hPairZO
      rowThreeValid := mkRPair (by decide) (by decide) (coneX_val_alpha _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) hPairZT
      rowFourValid := mkRPair (by decide) (by decide) (coneX_val_beta _ _ _ _ _ _ _) (coneX_val_gamma _ _ _ _ _ _ _) hPairOT
      uWlog := by linarith only [huWlog]
      uDir := huDirCone
      uWidPos := by linarith only [huWid]
      uWidNeg := by linarith only [huWid]
      wAChordPos := by linarith only [hwAEq]
      wAChordNeg := by linarith only [hwAEq]
      wBChordPos := by linarith only [hwBEq]
      wBChordNeg := by linarith only [hwBEq]
      wCChordPos := by linarith only [hwCEq]
      wCChordNeg := by linarith only [hwCEq]
      uSup := fun isB idx => by
        have h := huSup (chordEndpoint (coneRefMat eps alpha) isB idx) (chordEndpoint_mem hChords isB idx)
        simp only [Fin.sum_univ_four] at h ⊢; linarith only [h]
      wASup := fun isB idx => hwAHub.1 _ (chordEndpoint_mem hChords isB idx)
      wBSup := fun isB idx => hwBHub.1 _ (chordEndpoint_mem hChords isB idx)
      wCSup := fun isB idx => hwCHub.1 _ (chordEndpoint_mem hChords isB idx)
      wAMin := fun isB idx => hwAHub.2.1 _ (chordEndpoint_mem hChords isB idx)
      wBMin := fun isB idx => hwBHub.2.1 _ (chordEndpoint_mem hChords isB idx)
      wCMin := fun isB idx => hwCHub.2.1 _ (chordEndpoint_mem hChords isB idx)
      wAPolar := fun isB idx => hPolar wA hwA _ (chordEndpoint_mem hChords isB idx) yMin hy
      wBPolar := fun isB idx => hPolar wB hwB _ (chordEndpoint_mem hChords isB idx) yMin hy
      wCPolar := fun isB idx => hPolar wC hwC _ (chordEndpoint_mem hChords isB idx) yMin hy
      uPolar := fun isB idx => hPolar u hu _ (chordEndpoint_mem hChords isB idx) yMin hy }
  refine ⟨coneThreeVsOneX u yMin wA wB wC eps alpha, ⟨⟨⟨⟨(coneBaseSub_valid_alpha H), (coneBaseSub_valid_iota H)⟩, ⟨(coneBaseSub_valid_epsilon H), (coneBaseSub_valid_nu H)⟩⟩, ⟨⟨(coneBaseSub_valid_gamma H), (coneBaseSub_valid_lambda H)⟩, ⟨(coneBaseSub_valid_eta H), (coneBaseSub_valid_omicron H)⟩⟩⟩, ⟨⟨⟨(coneBaseSub_valid_beta H), (coneBaseSub_valid_kappa H)⟩, ⟨(coneBaseSub_valid_zeta H), (coneBaseSub_valid_xi H)⟩⟩, ⟨⟨(coneBaseSub_valid_delta H), (coneBaseSub_valid_mu H)⟩, ⟨(coneBaseSub_valid_theta H), (coneBaseSub_valid_pi H)⟩⟩⟩⟩, ⟨⟨⟨⟨(coneMulSub_valid_alpha u yMin wA wB wC eps alpha), (coneMulSub_valid_iota u yMin wA wB wC eps alpha)⟩, ⟨(coneMulSub_valid_epsilon u yMin wA wB wC eps alpha), (coneMulSub_valid_nu u yMin wA wB wC eps alpha)⟩⟩, ⟨⟨(coneMulSub_valid_gamma u yMin wA wB wC eps alpha), (coneMulSub_valid_lambda u yMin wA wB wC eps alpha)⟩, ⟨(coneMulSub_valid_eta u yMin wA wB wC eps alpha), (coneMulSub_valid_omicron u yMin wA wB wC eps alpha)⟩⟩⟩, ⟨⟨⟨(coneMulSub_valid_beta u yMin wA wB wC eps alpha), (coneMulSub_valid_kappa u yMin wA wB wC eps alpha)⟩, ⟨(coneMulSub_valid_zeta u yMin wA wB wC eps alpha), (coneMulSub_valid_xi u yMin wA wB wC eps alpha)⟩⟩, ⟨⟨(coneMulSub_valid_delta u yMin wA wB wC eps alpha), (coneMulSub_valid_mu u yMin wA wB wC eps alpha)⟩, ⟨(coneMulSub_valid_theta u yMin wA wB wC eps alpha), (coneMulSub_valid_pi u yMin wA wB wC eps alpha)⟩⟩⟩⟩, ?_⟩
  by_cases huZ : 0 ≤ u 0
  · exact Or.inl (coneThreeVsOne_boxHolds_caseA hBoxHyp (by push_cast; linarith only [huZ]))
  · exact Or.inr (coneThreeVsOne_boxHolds_caseB hBoxHyp (by push_cast; linarith only [huZ]))

end

end TruthMines.HadwigerCoveringFourDim
