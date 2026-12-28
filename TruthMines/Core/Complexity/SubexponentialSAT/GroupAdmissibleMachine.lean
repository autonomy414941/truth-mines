module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.AllRange
public import TruthMines.Core.Complexity.SubexponentialSAT.RadixSupport

/-! Check exactly the support bits required in the local variable
group. The check scans the uncompressed variable table, whereas the
actual binary assignment is indexed by the compressed group ranks. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

variable {S A : Type}

structure Roles (S A : Type) where
  idx : S
  size : S
  group : S
  colors : A
  ranks : A
  digits : A
  support : A

def addr (r : Roles S A) (t : ℕ) : Expr S A :=
  .binary .add (.binary .mul (.constant t) (.reg r.size)) (.reg r.idx)

def groupGuard (r : Roles S A) (t : ℕ) : Expr S A :=
  .binary .eq (.lookup r.colors (addr r t)) (.reg r.group)
def required (r : Roles S A) : Expr S A :=
  .binary .sub (.constant 1) (.binary .eq (.lookup r.support (.reg r.idx)) (.constant 0))
def assigned (r : Roles S A) (t : ℕ) : Expr S A :=
  GroupBit.expr r.colors r.ranks r.digits (addr r t) r.group
def term (r : Roles S A) (t : ℕ) : Expr S A :=
  .binary .sub (.constant 1) (guardedTerm (.binary .sub (.constant 1) (assigned r t)) [required r,groupGuard r t])

theorem term_eval {d Q g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (vs : Fin d→Fin Q→Fin g) (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (suffix : Fin d→Bool) (H U : Finset (Fin d)) (M : Registers S A) (B : ℕ) (v : Fin d)
    (hM : BoundedLanguage.Bounded B M) (hB : 2≤B) (hQ : Q≤B)
    (hI : M.scalar r.idx=v.val) (hN : M.scalar r.size=d) (hG : M.scalar r.group=a.val)
    (hColor : ArraySpec (tableAt hd vs) (M.array r.colors))
    (hRank : ArraySpec (groupRankAt hd vs) (M.array r.ranks))
    (hDigit : ArraySpec (paddedGroupBit hd hg vs t a x suffix) (M.array r.digits))
    (hSupport : M.array r.support=supportPairWord H U) :
    (term r t.val).Good B M ∧ (term r t.val).eval M=
      if v∈H ∧ vs v t=a then (extendGroup (fun v => vs v t) a x v).toNat else 1 := by
  have hLen := hM.length r.colors
  rw [hColor.length] at hLen
  have hA : (addr r t.val).eval M=(tableIndex t v).val := by
    change t.val*M.scalar r.size+M.scalar r.idx=_
    rw [hN,hI]
    rfl
  have hAG : (addr r t.val).Good B M := ⟨⟨t.isLt.le.trans hQ,hM.scalar _,by
    change t.val*M.scalar r.size≤B
    rw [hN]
    exact (Nat.mul_le_mul_right _ t.isLt.le).trans hLen⟩,hM.scalar _,by
    change (addr r t.val).eval M≤B
    rw [hA]
    exact (tableIndex t v).isLt.le.trans hLen⟩
  obtain ⟨hcG,hcV⟩ := lookup_expr M B r.colors (addr r t.val) hM hColor (tableIndex t v) hA hAG
  rw [tableAt_index] at hcV
  have hGroupG := eq_good (.lookup r.colors (addr r t.val)) (.reg r.group) M B hcG (hM.scalar _) (by omega)
  have hGroupV : (groupGuard r t.val).eval M=if vs v t=a then 1 else 0 := by
    change (if (Expr.lookup r.colors (addr r t.val)).eval M=M.scalar r.group then 1 else 0)=_
    rw [hcV,hG]; simp [Fin.ext_iff]
  have hSp : ArraySpec (fun v : Fin d => if v∈H then if v∈U then 2 else 1 else 0) (M.array r.support) := by
    rw [hSupport]
    exact ArraySpec.ofFn _
  obtain ⟨hsG,hsV⟩ := lookup_index M B r.support r.idx hM hSp v hI
  have hEqG := eq_good (.lookup r.support (.reg r.idx)) (.constant 0) M B hsG (Nat.zero_le _) (by omega)
  have hReqV : (required r).eval M=if v∈H then 1 else 0 := by
    change 1-(if (Expr.lookup r.support (.reg r.idx)).eval M=0 then 1 else 0)=_
    rw [hsV]
    by_cases hH : v∈H <;> by_cases hU : v∈U <;> simp [hH,hU]
  have hReqG : (required r).Good B M := ⟨by change 1≤B; omega,hEqG,by
    change (required r).eval M≤B; rw [hReqV]; split <;> omega⟩
  obtain ⟨hxG,hxV⟩ := GroupBit.expr_eval hd hg vs t a x suffix r.colors r.ranks r.digits (addr r t.val)
    r.group M B v hM (by omega) hA hAG hG hColor hRank hDigit
  let e : Expr S A := .binary .sub (.constant 1) (assigned r t.val)
  have heLt : e.eval M < 2 := by change 1-(assigned r t.val).eval M < 2; omega
  have heG : e.Good B M := ⟨by change 1≤B; omega,hxG,heLt.le.trans hB⟩
  have hguards : ∀ z∈[required r,groupGuard r t.val],z.Good B M ∧ z.eval M≤1 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨hReqG,by rw [hReqV]; split <;> omega⟩
    · exact ⟨hGroupG,by rw [hGroupV]; split <;> omega⟩
  obtain ⟨hBad,hBadLt⟩ := guardedTerm_good e [required r,groupGuard r t.val] M B 2 heG heLt hB hguards
  refine ⟨⟨by change 1≤B; omega,hBad,by
    change 1-(guardedTerm e [required r,groupGuard r t.val]).eval M≤B
    omega⟩,?_⟩
  change 1-(guardedTerm e [required r,groupGuard r t.val]).eval M=_
  rw [guardedTerm_eval]
  have heV : e.eval M=1-(extendGroup (fun v => vs v t) a x v).toNat := by
    change 1-(GroupBit.expr r.colors r.ranks r.digits (addr r t.val) r.group).eval M=_
    rw [hxV]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hReqV,hGroupV,heV,mul_one]
  by_cases hH : v∈H <;> by_cases hG' : vs v t=a <;> cases hX : extendGroup (fun v => vs v t) a x v <;>
    simp [hH,hG']

theorem all_iff {V α : Type} [DecidableEq V] [DecidableEq α] (f : V→α) (a : α)
    (x : GroupVariables f a→Bool) (H : Finset V) :
    (∀ v : V, v∈H ∧ f v=a→extendGroup f a x v=true)↔∀ v : GroupVariables f a,v.val∈H→x v=true := by
  constructor
  · intro h v hv
    simpa [extendGroup,v.prop] using h v.val ⟨hv,v.prop⟩
  · rintro h v ⟨hv,ha⟩
    simp [extendGroup,ha,h ⟨v,ha⟩ hv]

end TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleMachine
