module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetal

/-! The complete canonical-code execution for set difference. The
source codes are read-only throughout and can be noncanonical. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetal

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure OuterData (r : Roles S) (M : Registers S A) (B z w : ℕ) : Prop where
  bound : ∀ j : Fin 20, (∀ i : Fin 8, buildIndex i ≠ j) → M.scalar (r j) ≤ B
  source1 : M.scalar (r 9)=z
  source2 : M.scalar (r 12)=w

theorem buildIndex_large : ∀ i : Fin 8, 9 ≤ (buildIndex i).val := by decide
theorem buildIndex_ne9 : ∀ i : Fin 8, buildIndex i≠9 := by decide
theorem buildIndex_ne12 : ∀ i : Fin 8, buildIndex i≠12 := by decide
theorem buildIndex_ne16 : ∀ i : Fin 8, buildIndex i≠16 := by decide
theorem buildIndex_ne18 : ∀ i : Fin 8, i.val < 7 → buildIndex i≠18 := by decide

omit [DecidableEq A] in
theorem OuterData.set {r : Roles S} {M : Registers S A} {B z w : ℕ}
    (h : OuterData r M B z w) (i : Fin 8) (v : ℕ) :
    OuterData r (M.setScalar (buildRoles r i) v) B z w := by
  constructor
  · intro j hj
    rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (hj i).symm)]
    exact h.bound j hj
  · rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (buildIndex_ne9 i).symm),h.source1]
  · rw [buildRoles_apply,Registers.scalar_set_ne _ (ne r (buildIndex_ne12 i).symm),h.source2]

omit [DecidableEq S] [DecidableEq A] in
theorem allBound {r : Roles S} {M : Registers S A} {B m k z w i : ℕ}
    (h : RegisterClauseBuild.BuildData (buildRoles r) M B m (decodeClause m k z \ decodeClause m k w) i)
    (hQ : OuterData r M B z w) : ∀ j : Fin 20, M.scalar (r j)≤B := by
  intro j
  by_cases hj : ∃ l : Fin 8, buildIndex l=j
  · obtain ⟨l,rfl⟩ := hj
    exact h.bound l
  · exact hQ.bound j (fun l hl => hj ⟨l,hl⟩)

omit [DecidableEq S] [DecidableEq A] in
theorem member_preservesBuild (r : Roles S) (k : ℕ) (j : Fin 8) (hj : j.val<7) :
    ¬ (member r k : RegCmd S A).writesScalar (buildRoles r j) := by
  apply member_writesScalar
  · intro i hi
    exact ne r (fun he => by have hv := congrArg Fin.val he; have := buildIndex_large j; omega)
  · exact ne r (buildIndex_ne16 j).symm
  · exact ne r (buildIndex_ne18 j hj).symm

def construct (r : Roles S) (k : ℕ) : RegCmd S A :=
  RegisterClauseBuild.build (buildRoles r) (member r k)

/-- Exact construction of the canonical difference code in the
actual machine semantics, with polynomial work in the code bound. -/
theorem construct_exec (r : Roles S) (k B m z w : ℕ)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (M : Registers S A)
    (h : RegisterClauseBuild.BuildData (buildRoles r) M B m (decodeClause m k z \ decodeClause m k w) 1)
    (hQ : OuterData r M B z w)
    (hi : M.scalar (r 11)=1) (hr : M.scalar (r 17)=m) :
    ∃ N t, t ≤ (700*(B+3)*(B+3)*(k+1)+101*(B+3)*(B+3)+3)*m+1 ∧
      RegExec (construct r k) M N t ∧ (∀ i, N.scalar (r i)≤B) ∧
      N.scalar (r 9)=z ∧ N.scalar (r 12)=w ∧
      N.scalar (r 13)=clauseCode k (decodeClause m k z \ decodeClause m k w) := by
  let c := decodeClause m k z \ decodeClause m k w
  have hc : c.card≤k := (card_le_card sdiff_subset).trans (decodeClause_width m k z)
  have htest : ∀ i < m+1, ∀ M : Registers S A, RegisterClauseBuild.BuildData (buildRoles r) M B m c i →
      M.scalar (buildRoles r 0)=i → M.scalar (buildRoles r 1)=m+1-i → OuterData r M B z w →
      ∃ N t, t ≤ 700*(B+3)*(B+3)*(k+1) ∧ RegExec (member r k) M N t ∧ OuterData r N B z w ∧
        N.scalar (buildRoles r 7)=(clauseMember c (i-1)).toNat := by
    intro i hi' M h1 hi hr hQ
    have hi0 := h1.idx_pos
    have hb : M.scalar (r 10)=clauseBase m := h1.base
    obtain ⟨N,t,ht,hN,hNB,hmem⟩ := member_exec r k B M (allBound h1 hQ)
      (by rw [hb]; simp [clauseBase])
    have hsource (j : Fin 20) (hj : 9 ≤ j.val) (h16 : j≠16) (h18 : j≠18) :
        N.scalar (r j)=M.scalar (r j) :=
      hN.scalar_preserved _ (member_writesScalar r k _ (fun l hl => ne r (fun he => by
        have hv := congrArg Fin.val he; omega)) (ne r h16.symm) (ne r h18.symm))
    have hQ' : OuterData r N B z w :=
      ⟨fun j _ => hNB j,(hsource 9 (by decide) (by decide) (by decide)).trans hQ.source1,
        (hsource 12 (by decide) (by decide) (by decide)).trans hQ.source2⟩
    refine ⟨N,t,ht,hN,hQ',?_⟩
    have hidx : M.scalar (r 11)=i := hi
    have hlt : i-1<m := by omega
    have hie : i-1+1=i := by omega
    change N.scalar (r 18) = _
    rw [hmem,hidx,hb,hQ.source1,hQ.source2]
    simp only [clauseMember,dite_eq_left hlt,c,mem_sdiff,decodeClause,mem_filter,mem_univ,true_and,hie]
    by_cases hp : i ∈ positionalDigits (clauseBase m) k z <;>
      by_cases hq : i ∈ positionalDigits (clauseBase m) k w <;> simp [hp,hq]
  obtain ⟨N,t,ht,hN,hD,hQ',hc'⟩ := RegisterClauseBuild.build_exec (buildRoles r) (member r k)
    m k B _ c hc hB hmB (fun M => OuterData r M B z w)
    (fun M j v h => h.set j v) (member_preservesBuild r k) htest M h hi hr hQ
  exact ⟨N,t,ht,hN,allBound hD hQ',hQ'.source1,hQ'.source2,hc'⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetal
