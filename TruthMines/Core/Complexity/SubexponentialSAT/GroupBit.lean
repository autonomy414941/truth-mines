module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupLabel

/-! Evaluate the canonical zero extension of a local assignment using
the within-group rank and the actual padded binary digit array. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset LabelExpression GroupLabel FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

theorem groupRank_value {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (v : GroupVariables (fun v => f v t) a) :
    (groupRankEquiv hn hg f t a v).val =
      bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f)
        (tableIndex t v.val).val (addressedGroup t a) := by rfl

theorem groupCount_le {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) :
    bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f) (Q*n) (addressedGroup t a)≤n := by
  rw [← groupCard_eq hn hg f t a,Fintype.card_subtype]
  exact (card_filter_le _ _).trans_eq (Fintype.card_fin _)

def groupRankAt {n Q g : ℕ} (hn : 0 < n) (f : Fin n→Fin Q→Fin g) (i : Fin (Q*n)) : ℕ :=
  bucketPrefix (fun _ => true) (groupCode hn f) i.val (groupCode hn f i)

theorem groupRankAt_lt {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (v : Fin n) : groupRankAt hn f (tableIndex t v) < n := by
  unfold groupRankAt
  have h := bucketRank_lt (fun _ => true) (groupCode hn f) (tableIndex t v) rfl
  rw [groupCode_index] at h ⊢
  exact h.trans_le (groupCount_le hn hg f t (f v t))

noncomputable def paddedGroupBit {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => f v t) a→Bool)
    (suffix : Fin n→Bool) (j : Fin n) : ℕ :=
  if h : j.val < bucketPrefix (fun _ => true) (groupCode hn f) (Q*n) (addressedGroup t a) then
    (x ((groupRankEquiv hn hg f t a).symm ⟨j.val,h⟩)).toNat else (suffix j).toNat

theorem paddedGroupBit_le {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => f v t) a→Bool) (suffix : Fin n→Bool)
    (j : Fin n) : paddedGroupBit hn hg f t a x suffix j≤1 := by
  unfold paddedGroupBit
  split
  · cases x _ <;> decide
  · cases suffix j <;> decide

theorem paddedGroupBit_rank {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => f v t) a→Bool) (suffix : Fin n→Bool)
    (v : Fin n) (hv : f v t=a) :
    paddedGroupBit hn hg f t a x suffix ⟨groupRankAt hn f (tableIndex t v),groupRankAt_lt hn hg f t v⟩=
      (x ⟨v,hv⟩).toNat := by
  unfold paddedGroupBit
  have he : groupRankAt hn f (tableIndex t v)=(groupRankEquiv hn hg f t a ⟨v,hv⟩).val := by
    rw [groupRank_value,groupRankAt,groupCode_index,hv]
  have hh : groupRankAt hn f (tableIndex t v) <
      bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f) (Q*n) (addressedGroup t a) := by
    rw [he]
    exact (groupRankEquiv hn hg f t a ⟨v,hv⟩).isLt
  simp only [dite_eq_left hh]
  have hfin : (⟨groupRankAt hn f (tableIndex t v),hh⟩ :
      Fin (bucketPrefix (fun _ : Fin (Q*n) => true) (groupCode hn f) (Q*n) (addressedGroup t a)))=
      groupRankEquiv hn hg f t a ⟨v,hv⟩ := Fin.ext he
  rw [hfin,Equiv.symm_apply_apply]

namespace BoundedLanguage.Expression

variable {S A : Type}

/-- Lookup by an arbitrary verified bounded index expression. -/
theorem lookup_expr {n : ℕ} {f : Fin n→ℕ} (M : Registers S A) (B : ℕ) (a : A) (e : Expr S A)
    (hM : BoundedLanguage.Bounded B M) (h : ArraySpec f (M.array a)) (i : Fin n)
    (hi : e.eval M=i.val) (he : e.Good B M) :
    (Expr.lookup a e).Good B M ∧ (Expr.lookup a e).eval M=f i := by
  have hidx : e.eval M < (M.array a).length := by rw [hi,h.length]; exact i.isLt
  have hv : (Expr.lookup a e).eval M=f i := by
    change (M.array a)[e.eval M]?.getD 0=f i
    rw [hi]
    exact h.value i
  have hb : (Expr.lookup a e).eval M≤B := by
    change (M.array a)[e.eval M]?.getD 0≤B
    rw [List.getElem?_eq_getElem hidx,Option.getD_some]
    exact hM.cell a _ (List.getElem_mem _)
  exact ⟨⟨he,hidx,hb⟩,hv⟩

end BoundedLanguage.Expression

namespace GroupBit

variable {S A : Type}

def expr (colors ranks digits : A) (addr : Expr S A) (group : S) : Expr S A :=
  .binary .mul (.lookup digits (.lookup ranks addr)) (.binary .eq (.lookup colors addr) (.reg group))

theorem expr_eval {n Q g : ℕ} (hn : 0 < n) (hg : 0 < g) (f : Fin n→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => f v t) a→Bool) (suffix : Fin n→Bool)
    (colors ranks digits : A) (addr : Expr S A) (group : S) (M : Registers S A) (B : ℕ)
    (v : Fin n) (hM : BoundedLanguage.Bounded B M) (hB : 1≤B)
    (hA : addr.eval M=(tableIndex t v).val) (hAG : addr.Good B M) (hGroup : M.scalar group=a.val)
    (hColor : ArraySpec (tableAt hn f) (M.array colors))
    (hRank : ArraySpec (groupRankAt hn f) (M.array ranks))
    (hDigits : ArraySpec (paddedGroupBit hn hg f t a x suffix) (M.array digits)) :
    (expr colors ranks digits addr group).Good B M ∧
      (expr colors ranks digits addr group).eval M=(extendGroup (fun v => f v t) a x v).toNat := by
  obtain ⟨hCg,hCv⟩ := lookup_expr M B colors addr hM hColor (tableIndex t v) hA hAG
  obtain ⟨hRg,hRv⟩ := lookup_expr M B ranks addr hM hRank (tableIndex t v) hA hAG
  let j : Fin n := ⟨groupRankAt hn f (tableIndex t v),groupRankAt_lt hn hg f t v⟩
  obtain ⟨hDg,hDv⟩ := lookup_expr M B digits (.lookup ranks addr) hM hDigits j hRv hRg
  rw [tableAt_index] at hCv
  let e := Expr.binary .eq (.lookup colors addr) (.reg group)
  have he : e.eval M=if f v t=a then 1 else 0 := by
    change (if (Expr.lookup colors addr).eval M=M.scalar group then 1 else 0)=_
    rw [hCv,hGroup]
    simp [Fin.ext_iff]
  have he1 : e.eval M≤1 := by rw [he]; split <;> omega
  have hE : e.Good B M := ⟨hCg,hM.scalar _,he1.trans hB⟩
  have hD1 : (Expr.lookup digits (.lookup ranks addr)).eval M≤1 := by
    rw [hDv]
    exact paddedGroupBit_le hn hg f t a x suffix j
  refine ⟨⟨hDg,hE,(Nat.mul_le_mul hD1 he1).trans (by simpa using hB)⟩,?_⟩
  change (Expr.lookup digits (.lookup ranks addr)).eval M*e.eval M=_
  rw [hDv,he]
  by_cases h : f v t=a
  · rw [ite_eq_left h,mul_one,paddedGroupBit_rank hn hg f t a x suffix v h]
    simp [extendGroup,h]
  · simp [h,extendGroup]

end GroupBit

end TruthMines.Core.Complexity.SubexponentialSAT
