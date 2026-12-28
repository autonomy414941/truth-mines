module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMath
public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormLoop

/-! Actual measurement summand. Its arithmetic modulus is the
centered-digit alphabet size, which need not be prime. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped BigOperators Classical

variable {S A : Type}

structure Roles (S A : Type) where
  addr : LabelExpression.Roles S
  targetCopy : S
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

noncomputable def modeValue {Q g : ℕ} (hg : 0 < g) (R : ℕ)
    (z : Fin ((exceptionalModes (Fin g) Q R).card*((g*g)^Q))) : ℤ :=
  let (m,l) := (anyPairEquiv (exceptionalModes (Fin g) Q R).card ((g*g)^Q)).symm z
  arrayIntegerMode ((MeasurementTable.modeEquiv R).symm m).val ((packedLabelEquiv hg).symm l)

theorem modeValue_index {Q g : ℕ} (hg : 0 < g) (R : ℕ) (m : ↥(exceptionalModes (Fin g) Q R))
    (l : ArrayLabel (Fin Q) (Fin g)) :
    modeValue hg R (addressedGroup (MeasurementTable.modeEquiv R m) (labelPack hg l))=arrayIntegerMode m.val l := by
  unfold modeValue
  rw [← anyPairEquiv_apply,Equiv.symm_apply_apply]
  simp

def activeGuard (r : Roles S A) : Expr S A := .lookup r.active (.reg r.addr.idx)
def rankGuard (r : Roles S A) : Expr S A :=
  .binary .eq (.lookup r.ranks (.reg r.addr.idx)) (.reg r.targetCopy)
def groupBit (r : Roles S A) (t : ℕ) : Expr S A :=
  GroupBit.expr r.vc r.groupRanks r.digits (varAddress r.addr t) r.group
def coefficient (r : Roles S A) (D m : ℕ) : Expr S A :=
  signedLookup r.magnitudes r.signs (pairAddress D (.constant m) (.lookup r.label (.reg r.addr.idx))) r.modulus
def term (r : Roles S A) (D t m : ℕ) : Expr S A :=
  guardedTerm (coefficient r D m) [activeGuard r,rankGuard r,groupBit r t]

structure Data {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (c : Fin b) (R : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) : Prop where
  addresses : LabelExpression.Data hd r.addr r.vc r.ec vs es M B w
  targetCopy : M.scalar r.targetCopy=c.val
  group : M.scalar r.group=a.val
  modulus : M.scalar r.modulus=2*((g*g)^Q)+1
  active : ArraySpec (fun j => (rectActive (k:=k) G j).toNat) (M.array r.active)
  label : ArraySpec (fun j => (rectLabel hd hg vs es j).val) (M.array r.label)
  rankLength : (M.array r.ranks).length=(clauseBase (2*d))^k*(2*d)
  rankValue : ∀ j : Fin ((clauseBase (2*d))^k*(2*d)),rectActive (k:=k) G j=true →
    (M.array r.ranks)[j.val]?.getD 0=bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) j.val (rectLabel hd hg vs es j)
  groupRanks : ArraySpec (groupRankAt hd vs) (M.array r.groupRanks)
  digits : ArraySpec (paddedGroupBit hd hg vs t a x suffix) (M.array r.digits)
  magnitudes : ArraySpec (fun j => (modeValue (Q:=Q) hg R j).natAbs) (M.array r.magnitudes)
  signs : ArraySpec (fun j => negativeBit (modeValue (Q:=Q) hg R j)) (M.array r.signs)

theorem term_eval {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (c : Fin b) (R : ℕ) (m : ↥(exceptionalModes (Fin g) Q R)) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd hg r G vs es t a x suffix c R M B w)
    (hQ : Q≤B) (hB : 2*(2*((g*g)^Q)+1)≤B) :
    (term r ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val).Good B M ∧
      (term r ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val).eval M=
        (summand hd hg G hw vs es hCounts t a x c m.val w : ZMod (2*((g*g)^Q)+1)).val := by
  let D := (g*g)^Q
  let q := 2*D+1
  let _ : NeZero q := ⟨by omega⟩
  let E := (exceptionalModes (Fin g) Q R).card
  let mi : Fin E := MeasurementTable.modeEquiv R m
  let s := rectLabel hd hg vs es w
  have hm := h.addresses.bounded
  have hTwo : 2≤B := by omega
  have hOne : 1≤B := by omega
  obtain ⟨haG,haV⟩ := lookup_index M B r.active r.addr.idx hm h.active w h.addresses.idx
  obtain ⟨hlG,hlV⟩ := lookup_index M B r.label r.addr.idx hm h.label w h.addresses.idx
  have hrI : M.scalar r.addr.idx < (M.array r.ranks).length := by rw [h.addresses.idx,h.rankLength]; exact w.isLt
  have hrG : (Expr.lookup r.ranks (.reg r.addr.idx)).Good B M := ⟨hm.scalar _,hrI,by
    change (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0≤B
    rw [List.getElem?_eq_getElem hrI,Option.getD_some]
    exact hm.cell _ _ (List.getElem_mem _)⟩
  obtain ⟨hvG,hvV⟩ := varAddress_good hd r.addr r.vc r.ec vs es M B w h.addresses hQ hTwo t
  obtain ⟨hbG,hbV⟩ := GroupBit.expr_eval hd hg vs t a x suffix r.vc r.groupRanks r.digits
    (varAddress r.addr t.val) r.group M B (rectVariable hd w) hm hOne hvV hvG h.group h.addresses.vTable h.groupRanks h.digits
  have hLen := hm.length r.magnitudes
  rw [h.magnitudes.length] at hLen
  have hD : 0 < D := by positivity
  have hE : E≤B := (Nat.le_mul_of_pos_right _ hD).trans hLen
  obtain ⟨hAd,hAdV⟩ := pairAddress_good hD (.constant mi.val) (.lookup r.label (.reg r.addr.idx))
    mi s M B (mi.isLt.le.trans hE) hlG rfl hlV hLen
  let j := addressedGroup mi s
  have hCg := signedLookup_good (p:=q) (modeValue hg R) r.magnitudes r.signs _ r.modulus M j B hB hm hAd hAdV
    h.modulus h.magnitudes h.signs
  have hCv := signedLookup_eval (p:=q) (modeValue hg R) r.magnitudes r.signs _ r.modulus M j hAdV h.modulus
    h.magnitudes.value h.signs.value
  change (coefficient r D mi.val).eval M=(modeValue hg R j : ZMod q).val at hCv
  have hCLt : (coefficient r D mi.val).eval M<q := by rw [hCv]; exact ZMod.val_lt _
  have hAct : (activeGuard r).eval M=(rectActive (k:=k) G w).toNat := haV
  have ha1 : (activeGuard r).eval M≤1 := by rw [hAct]; cases rectActive (k:=k) G w <;> decide
  have hr1 : (rankGuard r).eval M≤1 := by
    change (if (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy then 1 else 0)≤1
    by_cases hh : (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy <;> simp [hh]
  have hBit : (groupBit r t.val).eval M=(extendGroup (fun v => vs v t) a x (rectVariable hd w)).toNat := hbV
  have hb1 : (groupBit r t.val).eval M≤1 := by
    rw [hBit]; cases extendGroup (fun v => vs v t) a x (rectVariable hd w) <;> decide
  have hrGuard := eq_good (.lookup r.ranks (.reg r.addr.idx)) (.reg r.targetCopy) M B hrG (hm.scalar _) hOne
  have hguards : ∀ e∈[activeGuard r,rankGuard r,groupBit r t.val],e.Good B M ∧ e.eval M≤1 := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨haG,ha1⟩
    · exact ⟨hrGuard,hr1⟩
    · exact ⟨hbG,hb1⟩
  refine ⟨(guardedTerm_good _ _ M B q hCg hCLt (by omega) hguards).1,?_⟩
  by_cases ha : rectActive (k:=k) G w=true
  · have hRank : (rankGuard r).eval M=if bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val
        (rectLabel hd hg vs es w)=c.val then 1 else 0 := by
      change (if (M.array r.ranks)[M.scalar r.addr.idx]?.getD 0=M.scalar r.targetCopy then 1 else 0)=_
      rw [h.addresses.idx,h.rankValue w ha,h.targetCopy]
    unfold term
    rw [guardedTerm_eval]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hAct,ha,Bool.toNat_true,hRank,hBit,one_mul,mul_one,summand,true_and]
    rw [show (coefficient r ((g*g)^Q) (MeasurementTable.modeEquiv R m).val).eval M=(modeValue hg R j : ZMod q).val from hCv]
    have he : modeValue hg R j=arrayIntegerMode m.val (fun u => (vs (rectVariable hd w) u,es (rectFactor hd w) u)) :=
      modeValue_index hg R m _
    rw [he]
    by_cases hc : bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=c.val <;>
      cases hx : extendGroup (fun v => vs v t) a x (rectVariable hd w) <;> simp [hc]
  · have hAf : rectActive (k:=k) G w=false := by simpa using ha
    rw [show (term r D t.val mi.val).eval M=0 from guardedTerm_zero _ _ M (activeGuard r) (by simp)
      (by rw [hAct,hAf]; rfl)]
    simp [summand,ha]

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
