module
public import TruthMines.Core.Complexity.SubexponentialSAT.SlotTable

/-! Complete rectangular incidence bitmap scan. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.SlotTable

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]


def loop (r : SlotQuery.Roles S) (family bitmap : A) (count rem : S) (k : ℕ) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) rem (r 4) (step r family bitmap count k)

omit [DecidableEq S] [DecidableEq A] in
theorem step_frame (r : SlotQuery.Roles S) (family bitmap : A) (count x : S) (k : ℕ)
    (h2 : r 2≠x) (h3 : r 3≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h8 : r 8≠x)
    (h9 : r 9≠x) (h10 : r 10≠x) (h11 : r 11≠x) (hc : count≠x) :
    ¬(step r family bitmap count k).writesScalar x := by
  simp [step,BoundedLanguage.Cmd.writesScalar,hc,
    SlotQuery.query_writesScalar r family k x h2 h3 h5 h6 h8 h9 h10 h11]

theorem loop_exec (r : SlotQuery.Roles S) (family bitmap : A) (hne : bitmap≠family)
    (count rem : S) (hc : ∀ i : Fin 12,r i≠count) (hr : ∀ i : Fin 12,r i≠rem)
    (hcr : count≠rem) (B m k : ℕ) (hm : 0 < m)
    (F : ClauseFamily (Fin m)) (hB : (clauseBase m)^k*m≤B)
    (M : Registers S A) (hI : M.scalar (r 0)=0) (hR : M.scalar rem=(clauseBase m)^k*m)
    (h : Data r family bitmap count M B m k 0 F) :
    ∃ N t,t≤(5*k+14)*((clauseBase m)^k*m)+1 ∧
      BoundedLanguage.Exec B (loop r family bitmap count rem k) M N t ∧
      Data r family bitmap count N B m k ((clauseBase m)^k*m) F := by
  let I (i : ℕ) (N : Registers S A) := Data r family bitmap count N B m k i F
  let E := (clauseBase m)^k*m
  have hbody : ∀ i < E,∀ M : Registers S A,M.scalar (r 0)=i → M.scalar rem=E-i →
      M.scalar (r 4)=1 → Bounded B M → I i M →
      ∃ N t,t≤5*k+11 ∧ BoundedLanguage.Exec B (step r family bitmap count k) M N t ∧
        Bounded B N ∧ I (i+1) ((N.setScalar (r 0) (i+1)).setScalar rem (E-(i+1))) := by
    intro i hi M hI' _ _ _ hD
    obtain ⟨N,hN,hDat⟩ := step_exec r family bitmap hne count hc B m k i hm F hB hi M hI' hD
    have hU := (hDat.query.bounded.setScalar (r 0) (i+1) (by omega)).setScalar rem (E-(i+1)) (by omega)
    refine ⟨N,5*k+11,le_rfl,hN,hDat.query.bounded,⟨⟨hU,hDat.query.family,?_,?_,?_⟩,hDat.outPrefix,?_⟩⟩
    · rw [Registers.scalar_set_ne _ (hr 1),Registers.scalar_set_ne _ (SlotQuery.ne r (by decide)),hDat.query.literals]
    · rw [Registers.scalar_set_ne _ (hr 7),Registers.scalar_set_ne _ (SlotQuery.ne r (by decide)),hDat.query.base]
    · rw [Registers.scalar_set_ne _ (hr 4),Registers.scalar_set_ne _ (SlotQuery.ne r (by decide)),hDat.query.one]
    · rw [Registers.scalar_set_ne _ hcr,Registers.scalar_set_ne _ (hc 0).symm,hDat.count]
  have hframe (i : Fin 12) (h2 : i≠2) (h3 : i≠3) (h5 : i≠5) (h6 : i≠6)
      (h8 : i≠8) (h9 : i≠9) (h10 : i≠10) (h11 : i≠11) :
      ¬(step r family bitmap count k).writesScalar (r i) :=
    step_frame r family bitmap count _ k (SlotQuery.ne r h2.symm) (SlotQuery.ne r h3.symm)
      (SlotQuery.ne r h5.symm) (SlotQuery.ne r h6.symm) (SlotQuery.ne r h8.symm) (SlotQuery.ne r h9.symm)
      (SlotQuery.ne r h10.symm) (SlotQuery.ne r h11.symm) (hc i).symm
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) rem (r 4)
    (hr 0) (SlotQuery.ne r (by decide)) (hr 4).symm (step r family bitmap count k) B E (5*k+11) hB I
    (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (step_frame r family bitmap count rem k (hr 2) (hr 3) (hr 5) (hr 6) (hr 8) (hr 9) (hr 10) (hr 11) hcr)
    (hframe 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hbody M 0 (by omega) hI (by simpa [E]) h.query.one h.query.bounded h
  exact ⟨N,t,by simpa [E,Nat.add_assoc] using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.SlotTable
