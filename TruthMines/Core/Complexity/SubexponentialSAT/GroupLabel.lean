module

public import TruthMines.Core.Complexity.SubexponentialSAT.LabelExpression
public import TruthMines.Core.Complexity.SubexponentialSAT.LabelRankEquiv

/-! One scan over the flattened node-variable table gives all group
occupancies and within-group ranks simultaneously. Distinct nodes
have disjoint group labels, so this is exactly the independent
assignment domain used by the separated count. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.GroupLabel

open Finset LabelExpression FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def groupCode {n Q g : ℕ} (hn : 0 < n) (f : Fin n→Fin Q→Fin g)
    (i : Fin (Q*n)) : Fin (Q*g) :=
  ⟨(i.val/n)*g+tableAt hn f i,by
    have hDiv : i.val/n < Q := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
    have hVal : tableAt hn f i < g := (f _ _).isLt
    have hMul := Nat.mul_le_mul_right g (Nat.succ_le_of_lt hDiv)
    rw [Nat.succ_mul] at hMul
    omega⟩

def addressedGroup {Q g : ℕ} (t : Fin Q) (a : Fin g) : Fin (Q*g) :=
  ⟨t.val*g+a.val,by
    have hh := Nat.mul_le_mul_right g (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at hh
    have := a.isLt
    omega⟩

theorem addressedGroup_inj {Q g : ℕ} (hg : 0 < g) {t u : Fin Q} {a b : Fin g}
    (h : addressedGroup t a=addressedGroup u b) : t=u ∧ a=b := by
  have hval := congrArg Fin.val h
  change t.val*g+a.val=u.val*g+b.val at hval
  constructor
  · apply Fin.ext
    have hh := congrArg (fun x => x/g) hval
    rw [Nat.add_comm (t.val*g),Nat.add_comm (u.val*g),Nat.mul_comm t.val g,Nat.mul_comm u.val g,
      Nat.add_mul_div_left _ _ hg,Nat.add_mul_div_left _ _ hg,Nat.div_eq_of_lt a.isLt,
      Nat.div_eq_of_lt b.isLt,zero_add,zero_add] at hh
    exact hh
  · apply Fin.ext
    have hh := congrArg (fun x => x%g) hval
    rw [Nat.add_comm (t.val*g),Nat.add_comm (u.val*g),Nat.mul_comm t.val g,Nat.mul_comm u.val g,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at hh
    exact hh

theorem groupCode_index {n Q g : ℕ} (hn : 0 < n) (f : Fin n→Fin Q→Fin g) (t : Fin Q) (v : Fin n) :
    groupCode hn f (tableIndex t v)=addressedGroup t (f v t) := by
  apply Fin.ext
  change (t.val*n+v.val)/n*g+tableAt hn f (tableIndex t v)=t.val*g+(f v t).val
  rw [Nat.add_comm (t.val*n) v.val,Nat.mul_comm t.val n,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt v.isLt,zero_add,
    tableAt_index]

theorem groupCode_eq_iff {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (i : Fin (Q*n)) (t : Fin Q) (a : Fin g) :
    groupCode hn f i=addressedGroup t a ↔ i.val/n=t.val ∧ f ⟨i.val%n,Nat.mod_lt _ hn⟩ t=a := by
  let u : Fin Q := ⟨i.val/n,Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)⟩
  let v : Fin n := ⟨i.val%n,Nat.mod_lt _ hn⟩
  have hi : tableIndex u v=i := by
    apply Fin.ext
    change (i.val/n)*n+i.val%n=i.val
    rw [Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hGroup : groupCode hn f i=addressedGroup u (f v u) := by rw [← hi,groupCode_index]
  constructor
  · intro he
    rw [hGroup] at he
    obtain ⟨hu,ha⟩ := addressedGroup_inj hg he
    exact ⟨congrArg Fin.val hu,by simpa only [← hu] using ha⟩
  · rintro ⟨hu,hf⟩
    have hu' : u=t := Fin.ext hu
    rw [hGroup,hu',hf]

noncomputable def groupFiberEquiv {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) :
    GroupVariables (fun v => f v t) a ≃ BucketFiber (fun _ : Fin (Q*n) => true) (groupCode hn f) (addressedGroup t a) where
  toFun v := ⟨tableIndex t v.val,⟨rfl,by
    rw [groupCode_index hn f t v.val]
    have hv : f v.val t=a := v.prop
    rw [hv]⟩⟩
  invFun i := ⟨⟨i.val.val%n,Nat.mod_lt _ hn⟩,((groupCode_eq_iff hn hg f i.val t a).mp i.prop.2).2⟩
  left_inv v := by
    apply Subtype.ext
    apply Fin.ext
    change (t.val*n+v.val.val)%n=v.val.val
    rw [Nat.add_comm,Nat.mul_comm t.val n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.val.isLt]
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    have ht := ((groupCode_eq_iff hn hg f i.val t a).mp i.prop.2).1
    change t.val*n+i.val.val%n=i.val.val
    rw [← ht,Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div _ _

theorem groupCard_eq {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) :
    Fintype.card (GroupVariables (fun v => f v t) a)=
      bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f) (Q*n) (addressedGroup t a) := by
  rw [Fintype.card_congr (groupFiberEquiv hn hg f t a),bucketFiber_card]

noncomputable def groupRankEquiv {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) :
    GroupVariables (fun v => f v t) a ≃ Fin (bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f) (Q*n) (addressedGroup t a)) :=
  (groupFiberEquiv hn hg f t a).trans (bucketRankEquiv _ _ _)

variable {S A : Type}

def expr (idx n : S) (colors : A) (g : ℕ) : Expr S A :=
  .binary .add (.binary .mul (.binary .div (.reg idx) (.reg n)) (.constant g)) (.lookup colors (.reg idx))

theorem expr_eval {n Q g : ℕ} (hn : 0 < n) (_hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (idx size : S) (colors : A) (M : Registers S A) (i : Fin (Q*n)) (B : ℕ)
    (hM : BoundedLanguage.Bounded B M) (hI : M.scalar idx=i.val) (hN : M.scalar size=n)
    (hT : ArraySpec (tableAt hn f) (M.array colors)) (hgB : g≤B) (hQB : Q*g≤B) :
    (expr idx size colors g).Good B M ∧ (expr idx size colors g).eval M=(groupCode hn f i).val := by
  obtain ⟨hG,hV⟩ := lookup_index M B colors idx hM hT i hI
  have hdiv : (Expr.binary .div (.reg idx) (.reg size) : Expr S A).Good B M :=
    ⟨hM.scalar _,hM.scalar _,(Nat.div_le_self _ _).trans (hM.scalar _)⟩
  have hdivVal : (Expr.binary .div (.reg idx) (.reg size) : Expr S A).eval M=i.val/n := by simp [Expr.eval,Op.eval,hI,hN]
  have hdivLt : i.val/n < Q := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
  have hm : (i.val/n)*g≤B := (Nat.mul_le_mul_right _ hdivLt.le).trans hQB
  have he : (expr idx size colors g).eval M=(groupCode hn f i).val := by
    change ((Expr.binary .div (.reg idx) (.reg size) : Expr S A).eval M)*g+
      (Expr.lookup colors (.reg idx)).eval M=_
    rw [hdivVal,hV]
    rfl
  refine ⟨⟨⟨hdiv,hgB,?_⟩,hG,?_⟩,he⟩
  · change ((Expr.binary .div (.reg idx) (.reg size) : Expr S A).eval M)*g≤B
    rwa [hdivVal]
  · change (expr idx size colors g).eval M≤B
    rw [he]
    exact (groupCode hn f i).isLt.le.trans hQB

end TruthMines.Core.Complexity.SubexponentialSAT.GroupLabel
