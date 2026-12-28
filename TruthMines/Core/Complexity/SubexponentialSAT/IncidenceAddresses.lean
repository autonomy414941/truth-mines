module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupBit

/-! Verified physical row addresses for an occupied or unoccupied slot.
Both color lookups are valid on the entire rectangular range. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LabelExpression

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

variable {S A : Type}

theorem varAddress_good {d k Q g : ℕ} (hd : 0 < d) (r : Roles S) (vc ec : A)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (M : Registers S A) (B : ℕ) (i : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd r vc ec vs es M B i) (hQ : Q≤B) (hTwo : 2≤B) (t : Fin Q) :
    (varAddress (A:=A) r t.val).Good B M ∧
      (varAddress (A:=A) r t.val).eval M=(tableIndex t (rectVariable hd i)).val := by
  let v := rectVariable hd i
  have hv : (varIndex (A:=A) r).eval M=v.val := by simp [varIndex,v,rectVariable,Expr.eval,Op.eval,h.idx,h.literals]
  have hvA : (varAddress (A:=A) r t.val).eval M=(tableIndex t v).val := by
    simp [varAddress,Expr.eval,Op.eval,h.vcount,tableIndex,hv]
  have hvLen := h.bounded.length vc
  rw [h.vTable.length] at hvLen
  have hmod : (Expr.binary .mod (.reg r.idx) (.reg r.literals) : Expr S A).Good B M :=
    ⟨h.bounded.scalar _,h.bounded.scalar _,(Nat.mod_le _ _).trans (h.bounded.scalar _)⟩
  have hvG : (varIndex (A:=A) r).Good B M := ⟨hmod,hTwo,by
    change (varIndex (A:=A) r).eval M≤B
    rw [hv]
    exact v.isLt.le.trans (h.vcount ▸ h.bounded.scalar r.vcount)⟩
  have hvProd : t.val*d≤B := (Nat.mul_le_mul_right _ t.isLt.le).trans hvLen
  exact ⟨⟨⟨t.isLt.le.trans hQ,h.bounded.scalar _,by change t.val*M.scalar r.vcount≤B; rw [h.vcount]; exact hvProd⟩,
      hvG,by change (varAddress (A:=A) r t.val).eval M≤B; rw [hvA]; exact (tableIndex t v).isLt.le.trans hvLen⟩,hvA⟩

theorem factorAddress_good {d k Q g : ℕ} (hd : 0 < d) (r : Roles S) (vc ec : A)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (M : Registers S A) (B : ℕ) (i : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd r vc ec vs es M B i) (hQ : Q≤B) (t : Fin Q) :
    (factorAddress (A:=A) r t.val).Good B M ∧
      (factorAddress (A:=A) r t.val).eval M=(tableIndex t (rectFactor hd i)).val := by
  let e := rectFactor hd i
  have he : (factorIndex (A:=A) r).eval M=e.val := by simp [factorIndex,e,rectFactor,Expr.eval,Op.eval,h.idx,h.literals]
  have heA : (factorAddress (A:=A) r t.val).eval M=(tableIndex t e).val := by
    simp [factorAddress,Expr.eval,Op.eval,h.fcount,tableIndex,he]
  have heLen := h.bounded.length ec
  rw [h.eTable.length] at heLen
  have heG : (factorIndex (A:=A) r).Good B M :=
    ⟨h.bounded.scalar _,h.bounded.scalar _,(Nat.div_le_self _ _).trans (h.bounded.scalar _)⟩
  have heProd : t.val*((clauseBase (2*d))^k)≤B := (Nat.mul_le_mul_right _ t.isLt.le).trans heLen
  exact ⟨⟨⟨t.isLt.le.trans hQ,h.bounded.scalar _,by change t.val*M.scalar r.fcount≤B; rw [h.fcount]; exact heProd⟩,
      heG,by change (factorAddress (A:=A) r t.val).eval M≤B; rw [heA]; exact (tableIndex t e).isLt.le.trans heLen⟩,heA⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LabelExpression
