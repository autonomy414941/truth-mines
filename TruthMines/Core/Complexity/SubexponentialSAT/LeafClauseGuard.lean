module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafProduct

/-! Exact active-clause selection at physical incidence positions. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def clauseGuard : Expr Scalar Buffer :=
  .binary .mul (.lookup bitmap (.reg slot)) (.binary .eq (.binary .div (.reg slot) (.reg literalCount)) (.reg clause))

theorem clauseGuard_eval {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {G : GroupContext C R}
    {M : Registers Scalar Buffer} (h : InputData C G p J B M)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (c : Fin ((clauseBase (2*d))^k))
    (hw : M.scalar slot=w.val) (hc : M.scalar clause=c.val) :
    clauseGuard.Good B M ∧ clauseGuard.eval M=(decide (inClause C.hd C.G c w)).toNat := by
  obtain ⟨haG,haV⟩ := lookup_index M B bitmap slot h.bounded (reference_bitmap h) w hw
  have hB : 1≤B := h.one' ▸ h.bounded.scalar one
  have hDiv : (Expr.binary .div (.reg slot) (.reg literalCount) : Expr Scalar Buffer).Good B M :=
    ⟨h.bounded.scalar _,h.bounded.scalar _,Nat.div_le_self _ _ |>.trans (h.bounded.scalar _)⟩
  have hEq := eq_good (.binary .div (.reg slot) (.reg literalCount)) (.reg clause) M B hDiv
    (h.bounded.scalar _) hB
  have hEqV : (Expr.binary .eq (.binary .div (.reg slot) (.reg literalCount)) (.reg clause) : Expr Scalar Buffer).eval M=
      (decide (rectFactor C.hd w=c)).toNat := by
    change (if M.scalar slot/M.scalar literalCount=M.scalar clause then 1 else 0)=_
    rw [hw,h.literals,hc]
    have he : w.val/(2*d)=c.val↔rectFactor C.hd w=c := by
      change (rectFactor C.hd w).val=c.val↔rectFactor C.hd w=c
      exact Fin.ext_iff.symm
    by_cases he' : rectFactor C.hd w=c <;> simp [he,he']
  have hVal : clauseGuard.eval M=(decide (inClause C.hd C.G c w)).toNat := by
    change (Expr.lookup bitmap (.reg slot) : Expr Scalar Buffer).eval M *
      (Expr.binary .eq (.binary .div (.reg slot) (.reg literalCount)) (.reg clause) : Expr Scalar Buffer).eval M=_
    rw [haV,hEqV]
    unfold inClause
    by_cases ha : rectActive (k:=k) C.G w=true <;>
      by_cases hc' : rectFactor C.hd w=c <;> simp [ha,hc',Bool.toNat]
  exact ⟨⟨haG,hEq,by change clauseGuard.eval M≤B; rw [hVal]; cases decide (inClause C.hd C.G c w) <;> simp [hB]⟩,hVal⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
