module

public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormSum

/-! The scalar local form has an actual bounded modular summation
program. Its output is the residue of the mathematical form, and the
slot, assignment and coefficient tables remain unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped BigOperators Classical

variable {S A : Type}

def staticScalars (r : Roles S A) : List S :=
  [r.addr.literals,r.addr.vcount,r.addr.fcount,r.targetLabel,r.targetCopy,r.targetColor,r.group,r.modulus]

theorem Data.transfer {d k Q g b p : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R : ℕ) (M N : Registers S A) (B : ℕ)
    (w j : Fin ((clauseBase (2*d))^k*(2*d))) (rem acc : S)
    (h : Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R M B w)
    (hb : BoundedLanguage.Bounded B N) (hI : N.scalar r.addr.idx=j.val)
    (hf : SumFrame r.addr.idx rem acc M N)
    (hne : ∀ u∈staticScalars r,u≠r.addr.idx ∧ u≠rem ∧ u≠acc) :
    Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R N B j := by
  have hs (u : S) (hu : u∈staticScalars r) : N.scalar u=M.scalar u :=
    hf.scalar u (hne u hu).1 (hne u hu).2.1 (hne u hu).2.2
  refine ⟨⟨hb,?_,?_,hI,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [hf.array] using h.addresses.vTable
  · simpa [hf.array] using h.addresses.eTable
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.literals
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.vcount
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.fcount
  · exact (hs _ (by simp [staticScalars])).trans h.targetLabel
  · exact (hs _ (by simp [staticScalars])).trans h.targetCopy
  · exact (hs _ (by simp [staticScalars])).trans h.targetColor
  · exact (hs _ (by simp [staticScalars])).trans h.group
  · exact (hs _ (by simp [staticScalars])).trans h.prime
  · simpa [hf.array] using h.active
  · simpa [hf.array] using h.label
  · simpa [hf.array] using h.rankLength
  · simpa [hf.array] using h.rankValue
  · simpa [hf.array] using h.groupRanks
  · simpa [hf.array] using h.digits
  · simpa [hf.array] using h.magnitudes
  · simpa [hf.array] using h.signs

variable [DecidableEq S] [DecidableEq A]

def loop (r : Roles S A) (D t : ℕ) (rem one acc : S) : Stmt S A :=
  modSumLoop r.addr.idx rem one acc r.modulus (term r D t)

theorem loop_run {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (rem one acc : S)
    (h : Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R M B w)
    (hQ : Q≤B) (hB : 2*p≤B) (hT : (Q*((g*g)^Q))*((g*g)^Q)≤B)
    (hir : r.addr.idx≠rem) (hio : r.addr.idx≠one) (hro : rem≠one)
    (hia : r.addr.idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (hne : ∀ u∈staticScalars r,u≠r.addr.idx ∧ u≠rem ∧ u≠acc)
    (hI : M.scalar r.addr.idx=0) (hR : M.scalar rem=(clauseBase (2*d))^k*(2*d))
    (ho : M.scalar one=1) (ha : M.scalar acc=0) :
    ∃ N u,u≤((term r ((g*g)^Q) t.val).slots+14)*((clauseBase (2*d))^k*(2*d))+1 ∧
      Run B (loop r ((g*g)^Q) t.val rem one acc) M N u ∧
      BoundedLanguage.Bounded B N ∧ SumFrame r.addr.idx rem acc M N ∧
      N.scalar acc=(ringLocalForm (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts)
        R t (extendGroup (fun v => vs v t) a x) i).val := by
  let n := (clauseBase (2*d))^k*(2*d)
  let f (j : ℕ) : ℕ := if hj : j<n then (summand (p:=p) hd hg G hw vs es hCounts t a x i R ⟨j,hj⟩).val else 0
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm := hne r.modulus (by simp [staticScalars])
  obtain ⟨N,u,hu,hN,hNb,hFr,hAcc⟩ := modSumLoop_run r.addr.idx rem one acc r.modulus hir hio hro hia hra hoa
    hm.1.symm hm.2.1.symm hm.2.2.symm (term r ((g*g)^Q) t.val) B p n 0 hp hp
    f M h.addresses.bounded hI hR ho ha h.prime (by
      intro j hj P hP hFP hj' _ hAcc
      let j' : Fin n := ⟨j,hj⟩
      have hD := h.transfer hd hg r G hw vs es hCounts t a x suffix i R M P B w j' rem acc hP hj' hFP hne
      obtain ⟨hG,hV⟩ := term_eval hd hg r G hw vs es hCounts t a x suffix i R P B j' hD hQ hB hT
      have hv : f j=(summand (p:=p) hd hg G hw vs es hCounts t a x i R j').val := by simp [f,hj,j']
      have hlt : f j<p := by rw [hv]; exact ZMod.val_lt _
      have haccLt : P.scalar acc<p := by rw [hAcc]; exact Nat.mod_lt _ hp
      exact ⟨hG,hV.trans hv.symm,by omega⟩)
  refine ⟨N,u,hu,hN,hNb,hFr,?_⟩
  rw [hAcc,zero_add,← summand_sum hd hg G hw vs es hCounts t a x i R]
  have he : ∑ j∈Finset.range n,f j=∑ j : Fin n,(summand (p:=p) hd hg G hw vs es hCounts t a x i R j).val := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [f,j.isLt]
  rw [he]
  have hh : ((∑ j : Fin n,(summand (p:=p) hd hg G hw vs es hCounts t a x i R j).val : ℕ) : ZMod p)=
      ∑ j : Fin n,summand (p:=p) hd hg G hw vs es hCounts t a x i R j := by
    push_cast
    simp
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

end TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine
