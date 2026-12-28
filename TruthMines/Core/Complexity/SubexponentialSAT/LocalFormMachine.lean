module

public import TruthMines.Core.Complexity.SubexponentialSAT.GuardedTerm
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceAddresses
public import TruthMines.Core.Complexity.SubexponentialSAT.RectangularFold

/-! The scalar local-form summand evaluated at each physical slot.
The target rank/label and factor group are read once outside the scan;
the source rank, label, factor color and group assignment are read
by bounded expressions at the current slot. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression

variable {S A : Type}

structure Roles (S A : Type) where
  addr : LabelExpression.Roles S
  targetLabel : S
  targetCopy : S
  targetColor : S
  group : S
  modulus : S
  active : A
  label : A
  ranks : A
  vc : A
  ec : A
  groupRanks : A
  digits : A
  magnitudes : A
  signs : A

def sourceColor (r : Roles S A) (t : ℕ) : Expr S A :=
  .lookup r.vc (varAddress r.addr t)
def groupBit (r : Roles S A) (t : ℕ) : Expr S A :=
  GroupBit.expr r.vc r.groupRanks r.digits (varAddress r.addr t) r.group

def rankGuard (r : Roles S A) : Expr S A :=
  .binary .eq (.lookup r.ranks (.reg r.addr.idx)) (.reg r.targetCopy)
def colorGuard (r : Roles S A) (t : ℕ) : Expr S A :=
  .binary .eq (sourceColor r t) (.reg r.targetColor)
def activeGuard (r : Roles S A) : Expr S A := .lookup r.active (.reg r.addr.idx)
def coefficient (r : Roles S A) (D t : ℕ) : Expr S A :=
  signedLookup r.magnitudes r.signs
    (CoefficientTable.address D (.constant t) (.reg r.targetLabel) (.lookup r.label (.reg r.addr.idx))) r.modulus

def term (r : Roles S A) (D t : ℕ) : Expr S A :=
  guardedTerm (coefficient r D t) [activeGuard r,rankGuard r,colorGuard r t,groupBit r t]

structure Data {d k Q g b p : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) : Prop where
  addresses : LabelExpression.Data hd r.addr r.vc r.ec vs es M B w
  targetLabel : M.scalar r.targetLabel=(labelPack hg ((scanIncidenceLayout hd hg G hw vs es hCounts).label i)).val
  targetCopy : M.scalar r.targetCopy=((scanIncidenceLayout hd hg G hw vs es hCounts).copy i).val
  targetColor : M.scalar r.targetColor=(es (factorCode G hw i.1) t).val
  group : M.scalar r.group=a.val
  prime : M.scalar r.modulus=p
  active : ArraySpec (fun j => (rectActive (k:=k) G j).toNat) (M.array r.active)
  label : ArraySpec (fun j => (rectLabel hd hg vs es j).val) (M.array r.label)
  rankLength : (M.array r.ranks).length=(clauseBase (2*d))^k*(2*d)
  rankValue : ∀ j : Fin ((clauseBase (2*d))^k*(2*d)),rectActive (k:=k) G j=true →
    (M.array r.ranks)[j.val]?.getD 0=bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) j.val (rectLabel hd hg vs es j)
  groupRanks : ArraySpec (groupRankAt hd vs) (M.array r.groupRanks)
  digits : ArraySpec (paddedGroupBit hd hg vs t a x suffix) (M.array r.digits)
  magnitudes : ArraySpec (fun j => (CoefficientTable.localValue (Q:=Q) hg R j).natAbs) (M.array r.magnitudes)
  signs : ArraySpec (fun j => negativeBit (CoefficientTable.localValue (Q:=Q) hg R j)) (M.array r.signs)

noncomputable def summand {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (i : LiteralIndex G) (R : ℕ) (w : Fin ((clauseBase (2*d))^k*(2*d))) : ZMod p :=
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  if rectActive (k:=k) G w=true ∧
      bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=(L.copy i).val ∧
      vs (rectVariable hd w) t=es (factorCode G hw i.1) t ∧
      extendGroup (fun v => vs v t) a x (rectVariable hd w)=true then
    (integerLocalCoefficient R (L.label i) (fun s => (vs (rectVariable hd w) s,es (rectFactor hd w) s)) t : ZMod p)
  else 0

theorem term_eval {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R M B w)
    (hQ : Q≤B) (hB : 2*p≤B) (hT : (Q*((g*g)^Q))*((g*g)^Q)≤B) :
    (term r ((g*g)^Q) t.val).Good B M ∧
      (term r ((g*g)^Q) t.val).eval M=(summand (p:=p) hd hg G hw vs es hCounts t a x i R w).val := by
  let D := (g*g)^Q
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let l := labelPack hg (L.label i)
  let s := rectLabel hd hg vs es w
  have hm := h.addresses.bounded
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hOne : 1≤B := by omega
  have hTwo : 2≤B := by omega
  obtain ⟨haG,haV⟩ := lookup_index M B r.active r.addr.idx hm h.active w h.addresses.idx
  obtain ⟨hlG,hlV⟩ := lookup_index M B r.label r.addr.idx hm h.label w h.addresses.idx
  have hrI : M.scalar r.addr.idx < (M.array r.ranks).length := by rw [h.addresses.idx,h.rankLength]; exact w.isLt
  have hrG : (Expr.lookup r.ranks (.reg r.addr.idx)).Good B M := ⟨hm.scalar _,hrI,by
    change (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0≤B
    rw [List.getElem?_eq_getElem hrI,Option.getD_some]
    exact hm.cell _ _ (List.getElem_mem _)⟩
  obtain ⟨hvG,hvV⟩ := varAddress_good hd r.addr r.vc r.ec vs es M B w h.addresses hQ hTwo t
  obtain ⟨hcG,hcV⟩ := lookup_expr M B r.vc (varAddress r.addr t.val) hm h.addresses.vTable
    (tableIndex t (rectVariable hd w)) hvV hvG
  rw [tableAt_index] at hcV
  obtain ⟨hbG,hbV⟩ := GroupBit.expr_eval hd hg vs t a x suffix r.vc r.groupRanks r.digits
    (varAddress r.addr t.val) r.group M B (rectVariable hd w) hm hOne hvV hvG h.group h.addresses.vTable h.groupRanks h.digits
  obtain ⟨hAd,hAdV⟩ := CoefficientTable.address_good hg (.constant t.val) (.reg r.targetLabel)
    (.lookup r.label (.reg r.addr.idx)) t l s M B (t.isLt.le.trans hQ) (hm.scalar _) hlG rfl h.targetLabel hlV hT
  let indic := CoefficientTable.index t l s
  have hcoefG := signedLookup_good (p:=p) (CoefficientTable.localValue (Q:=Q) hg R) r.magnitudes r.signs
    (CoefficientTable.address D (.constant t.val) (.reg r.targetLabel) (.lookup r.label (.reg r.addr.idx)))
    r.modulus M indic B hB hm hAd hAdV h.prime h.magnitudes h.signs
  have hcoefV := signedLookup_eval (p:=p) (CoefficientTable.localValue (Q:=Q) hg R) r.magnitudes r.signs
    (CoefficientTable.address D (.constant t.val) (.reg r.targetLabel) (.lookup r.label (.reg r.addr.idx)))
    r.modulus M indic hAdV h.prime h.magnitudes.value h.signs.value
  change (coefficient r D t.val).eval M=(CoefficientTable.localValue (Q:=Q) hg R indic : ZMod p).val at hcoefV
  have hcoefLt : (coefficient r D t.val).eval M < p := by rw [hcoefV]; exact ZMod.val_lt _
  have ha1 : (activeGuard r).eval M≤1 := by
    change (Expr.lookup r.active (.reg r.addr.idx)).eval M≤1
    rw [haV]
    cases rectActive (k:=k) G w <;> decide
  have hr1 : (rankGuard r).eval M≤1 := by
    change (if (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy then 1 else 0)≤1
    by_cases hh : (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy <;> simp [hh]
  have hc1 : (colorGuard r t.val).eval M≤1 := by
    change (if (sourceColor r t.val).eval M=M.scalar r.targetColor then 1 else 0)≤1
    by_cases hh : (sourceColor r t.val).eval M=M.scalar r.targetColor <;> simp [hh]
  have hb1 : (groupBit r t.val).eval M≤1 := by
    change (GroupBit.expr r.vc r.groupRanks r.digits (varAddress r.addr t.val) r.group).eval M≤1
    rw [hbV]; cases extendGroup (fun v => vs v t) a x (rectVariable hd w) <;> decide
  have hrGuard := eq_good (.lookup r.ranks (.reg r.addr.idx)) (.reg r.targetCopy) M B hrG (hm.scalar _) hOne
  have hcGuard := eq_good (sourceColor r t.val) (.reg r.targetColor) M B hcG (hm.scalar _) hOne
  have hguards : ∀ z∈[activeGuard r,rankGuard r,colorGuard r t.val,groupBit r t.val],z.Good B M ∧ z.eval M≤1 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨haG,ha1⟩
    · exact ⟨hrGuard,hr1⟩
    · exact ⟨hcGuard,hc1⟩
    · exact ⟨hbG,hb1⟩
  refine ⟨(guardedTerm_good _ _ M B p hcoefG hcoefLt (by omega) hguards).1,?_⟩
  have hAct : (activeGuard r).eval M=(rectActive (k:=k) G w).toNat := haV
  have hColor : (colorGuard r t.val).eval M=if vs (rectVariable hd w) t=es (factorCode G hw i.1) t then 1 else 0 := by
    change (if (Expr.lookup r.vc (varAddress r.addr t.val)).eval M=M.scalar r.targetColor then 1 else 0)=_
    rw [hcV,h.targetColor]
    simp [Fin.ext_iff]
  have hBit : (groupBit r t.val).eval M=(extendGroup (fun v => vs v t) a x (rectVariable hd w)).toNat := hbV
  by_cases ha : rectActive (k:=k) G w=true
  · have hRank : (rankGuard r).eval M=if bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val
        (rectLabel hd hg vs es w)=(L.copy i).val then 1 else 0 := by
      change (if (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy then 1 else 0)=_
      rw [h.addresses.idx,h.rankValue w ha,h.targetCopy]
    unfold term
    rw [guardedTerm_eval]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hAct,ha,Bool.toNat_true,hRank,hColor,hBit,
      one_mul,mul_one,summand,true_and]
    have hC : CoefficientTable.localValue (Q:=Q) hg R indic=
        integerLocalCoefficient R (L.label i) (fun u => (vs (rectVariable hd w) u,es (rectFactor hd w) u)) t := by
      exact CoefficientTable.localValue_index hg R t _ _
    rw [show (coefficient r ((g*g)^Q) t.val).eval M=(CoefficientTable.localValue hg R indic : ZMod p).val from hcoefV,hC]
    by_cases hr : bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=(L.copy i).val <;>
      by_cases hc : vs (rectVariable hd w) t=es (factorCode G hw i.1) t <;>
      cases hx : extendGroup (fun v => vs v t) a x (rectVariable hd w) <;> simp [L,hr,hc]
  · have hAf : rectActive (k:=k) G w=false := by simpa using ha
    rw [show (term r D t.val).eval M=0 from guardedTerm_zero _ _ M (activeGuard r) (by simp)
      (by rw [hAct,hAf]; rfl)]
    simp [summand,ha]

end TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine
