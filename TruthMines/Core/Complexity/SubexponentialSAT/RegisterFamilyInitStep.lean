module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit

/-! One actual input-clause insertion, with the complete polynomial
code construction and an exact bitset update. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit

open FiniteStackTM2.Structured CookLevin Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 22} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

private theorem clauseFrame (r : Roles S) (a : Arrays A) {P N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterNativeClause.construct (clauseRoles r) (sourceArrays a)) P N t)
    (i : Fin 22) (hi : 18 ≤ i.val) : N.scalar (r i)=P.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterNativeClause.construct_writesScalar
  intro j hj hj'
  exact ne r (fun he => by have hv := congrArg Fin.val he; dsimp at hv; omega)

omit [DecidableEq S] in
private theorem sourceFrame (a : Arrays A) (Q : Registers S A) (xs : List ℕ) (j : Fin 3) :
    (Q.setArray (a 3) xs).array (sourceArrays a j)=Q.array (sourceArrays a j) := by
  apply Registers.array_set_ne
  intro he
  have hh := congrArg Fin.val (a.injective he)
  dsimp [sourceArrays] at hh
  have := j.isLt
  omega

def codeCost (B d : ℕ) : ℕ :=
  (30*(B+3)+(500*(B+3)+3)*B+1+101*(B+3)*(B+3)+3)*(2*d)+1

/-- A complete insertion, costing a fixed polynomial for fixed clause
width and bounded input geometry. -/
theorem step_exec (r : Roles S) (a : Arrays A) (k B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) (j : Fin φ.length)
    (hw : φ[j.val].length≤k) (hB : (clauseBase (2*d))^k≤B) (hmB : 2*d+2≤B)
    (M : Registers S A) (hd : Data r a M B φ d L) (hj : M.scalar (r 0)=j.val)
    (F : ClauseFamily (Fin (2*d))) (hF : FamilyBits k F (M.array (a 3))) :
    ∃ N t, t ≤ codeCost B d+100*(B+3) ∧ RegExec (step r a) M N t ∧
      Data r a N B φ d L ∧ FamilyBits k (insert (L.indexedClause j) F) (N.array (a 3)) := by
  let P := prepState r M
  obtain ⟨t,ht,h₁,hPd,hPb,hPo,hP1,hP12⟩ := prepare_exec r a B φ d L j M hd hj hmB
  obtain ⟨Q,u,hu,h₂,hQb,hQr,hQl,hQ0,hQ18,hQ14⟩ :=
    RegisterNativeClause.construct_exec (clauseRoles r) (sourceArrays a) k B
      φ d L j hw hB hmB P hPb hPo hP1 hP12
  have ha (x : A) : Q.array x=M.array x :=
    h₂.array_preserved x (RegisterNativeClause.construct_writesArray _ _ _)
  have hQb' (i : Fin 22) : Q.scalar (r i) ≤ B := by
    by_cases hi : i.val<19
    · exact hQb ⟨i.val,hi⟩
    · rw [clauseFrame r a h₂ i (by omega)]
      exact hPd.bound i
  have hFQ : FamilyBits k F (Q.array (a 3)) := by rwa [ha]
  let code := clauseCode k (L.indexedClause j)
  have hc := (L.indexedClause_width j).trans hw
  have hcode : code < (clauseBase (2*d))^k := clauseCode_bound hc
  have hidx : Q.scalar (r 14)<(Q.array (a 3)).length := by
    change Q.scalar (r 14)=code at hQ14
    rw [hQ14,hFQ.length]
    exact hcode
  let V := Q.setScalar (r 21) 1
  let N := V.setArray (a 3) ((Q.array (a 3)).set code 1)
  let w := (2*Q.scalar (r 21)+1)+(1+(6*(encodeCells (Q.array (a 3))).length+10*Q.scalar (r 14)+6*1+10))
  have h₃ : RegExec (mark r a) Q N w := by
    apply RegCmd.evalStraight_correct
    simp [mark,RegCmd.evalStraight,V,N,w,hidx,code]
    have he : Q.scalar (r 14)=clauseCode k (L.indexedClause j) := hQ14
    rw [he]
  have hframe (i : Fin 3) : N.array (sourceArrays a i)=Q.array (sourceArrays a i) :=
    sourceFrame a V _ i
  have hNdata : Data r a N B φ d L := by
    constructor
    · exact hQl.congr_sources hframe
    · exact hQr.congr_sources hframe
    · intro i
      by_cases hi : i=21
      · subst i; simp [N,V]; omega
      · simpa [N,V,hi] using hQb' i
    · change V.scalar (r 19)=2*d
      rw [show V.scalar (r 19)=Q.scalar (r 19) by simp [V],clauseFrame r a h₂ 19 (by decide)]
      exact hPd.literalCount
    · have he : N.array (a 0)=Q.array (a 0) := hframe 0
      change Q.scalar (r 18)=(Q.array (a 0)).length at hQ18
      rw [show N.scalar (r 18)=Q.scalar (r 18) by simp [N,V],he]
      exact hQ18
  have hNbits : FamilyBits k (insert (L.indexedClause j) F) (N.array (a 3)) := by
    simpa [N,code] using hFQ.insert (L.indexedClause j) hc
  refine ⟨N,t+(u+w),?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hNdata,hNbits⟩
  have hs := hFQ.size
  have hb14 := hQb' 14; have hb21 := hQb' 21
  have hw : w≤60*(B+3) := by dsimp [w]; omega
  change u≤codeCost B d at hu
  omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit
