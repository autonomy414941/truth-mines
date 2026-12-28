module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

/-! The computed sum starts at D and reduces modulo 2D+1. Since the
true integer measurement lies in [-D,D], the resulting natural residue
is its exact centered digit, not merely a congruence test. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped BigOperators Classical

variable {S A : Type}

def staticScalars (r : Roles S A) : List S :=
  [r.addr.literals,r.addr.vcount,r.addr.fcount,r.targetCopy,r.group,r.modulus]

theorem Data.transfer {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (c : Fin b) (R : ℕ) (M N : Registers S A) (B : ℕ)
    (w j : Fin ((clauseBase (2*d))^k*(2*d))) (rem acc : S)
    (h : Data hd hg r G vs es t a x suffix c R M B w)
    (hb : BoundedLanguage.Bounded B N) (hI : N.scalar r.addr.idx=j.val)
    (hf : SumFrame r.addr.idx rem acc M N)
    (hne : ∀ u∈staticScalars r,u≠r.addr.idx ∧ u≠rem ∧ u≠acc) :
    Data hd hg r G vs es t a x suffix c R N B j := by
  have hs (u : S) (hu : u∈staticScalars r) : N.scalar u=M.scalar u :=
    hf.scalar u (hne u hu).1 (hne u hu).2.1 (hne u hu).2.2
  refine ⟨⟨hb,?_,?_,hI,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [hf.array] using h.addresses.vTable
  · simpa [hf.array] using h.addresses.eTable
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.literals
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.vcount
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.fcount
  · exact (hs _ (by simp [staticScalars])).trans h.targetCopy
  · exact (hs _ (by simp [staticScalars])).trans h.group
  · exact (hs _ (by simp [staticScalars])).trans h.modulus
  · simpa [hf.array] using h.active
  · simpa [hf.array] using h.label
  · simpa [hf.array] using h.rankLength
  · simpa [hf.array] using h.rankValue
  · simpa [hf.array] using h.groupRanks
  · simpa [hf.array] using h.digits
  · simpa [hf.array] using h.magnitudes
  · simpa [hf.array] using h.signs

variable [DecidableEq S] [DecidableEq A]

def loop (r : Roles S A) (D t m : ℕ) (rem one acc : S) : Stmt S A :=
  modSumLoop r.addr.idx rem one acc r.modulus (term r D t m)

theorem loop_run {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (c : Fin b) (R : ℕ) (m : ↥(exceptionalModes (Fin g) Q R)) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (rem one acc : S)
    (h : Data hd hg r G vs es t a x suffix c R M B w)
    (hQ : Q≤B) (hB : 2*(2*((g*g)^Q)+1)≤B)
    (hir : r.addr.idx≠rem) (hio : r.addr.idx≠one) (hro : rem≠one)
    (hia : r.addr.idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (hne : ∀ u∈staticScalars r,u≠r.addr.idx ∧ u≠rem ∧ u≠acc)
    (hI : M.scalar r.addr.idx=0) (hR : M.scalar rem=(clauseBase (2*d))^k*(2*d))
    (ho : M.scalar one=1) (ha : M.scalar acc=(g*g)^Q) :
    ∃ N u,u≤((term r ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val).slots+14)*((clauseBase (2*d))^k*(2*d))+1 ∧
      Run B (loop r ((g*g)^Q) t.val (MeasurementTable.modeEquiv R m).val rem one acc) M N u ∧
      BoundedLanguage.Bounded B N ∧ SumFrame r.addr.idx rem acc M N ∧
      N.scalar acc=(measurementDigit ((g*g)^Q) (MeasurementTable.measurementCast
        (groupMeasurements (scanIncidenceLayout hd hg G hw vs es hCounts) R t a x (c,m)))).val := by
  let n := (clauseBase (2*d))^k*(2*d)
  let D := (g*g)^Q
  let q := 2*D+1
  let _ : NeZero q := ⟨by omega⟩
  let f (j : ℕ) : ℕ := if hj : j<n then (summand hd hg G hw vs es hCounts t a x c m.val ⟨j,hj⟩ : ZMod q).val else 0
  have hq : 0 < q := by omega
  have hm := hne r.modulus (by simp [staticScalars])
  obtain ⟨N,u,hu,hN,hNb,hFr,hAcc⟩ := modSumLoop_run r.addr.idx rem one acc r.modulus hir hio hro hia hra hoa
    hm.1.symm hm.2.1.symm hm.2.2.symm (term r D t.val (MeasurementTable.modeEquiv R m).val) B q n D hq (by omega)
    f M h.addresses.bounded hI hR ho ha h.modulus (by
      intro j hj P hP hFP hj' _ hAcc
      let j' : Fin n := ⟨j,hj⟩
      have hD := h.transfer hd hg r G vs es t a x suffix c R M P B w j' rem acc hP hj' hFP hne
      obtain ⟨hG,hV⟩ := term_eval hd hg r G hw vs es hCounts t a x suffix c R m P B j' hD hQ hB
      have hv : f j=(summand hd hg G hw vs es hCounts t a x c m.val j' : ZMod q).val := by simp [f,hj,j']
      have hlt : f j<q := by rw [hv]; exact ZMod.val_lt _
      have haccLt : P.scalar acc<q := by rw [hAcc]; exact Nat.mod_lt _ hq
      exact ⟨hG,hV.trans hv.symm,by omega⟩)
  refine ⟨N,u,hu,hN,hNb,hFr,?_⟩
  let z := MeasurementTable.measurementCast (groupMeasurements (scanIncidenceLayout hd hg G hw vs es hCounts) R t a x (c,m))
  change N.scalar acc=(measurementDigit D z).val
  rw [hAcc,← measurementDigit_residue]
  have he : ∑ j∈Finset.range n,f j=
      ∑ j : Fin n,(summand hd hg G hw vs es hCounts t a x c m.val j : ZMod q).val := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [f,j.isLt]
  rw [he]
  have hh : ((D+∑ j : Fin n,(summand hd hg G hw vs es hCounts t a x c m.val j : ZMod q).val : ℕ) : ZMod q)=
      ((z.val+(D:ℤ) : ℤ) : ZMod q) := by
    rw [Nat.cast_add,Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val,← Int.cast_sum,Int.cast_add,Int.cast_natCast]
    rw [summand_sum hd hg G hw vs es hCounts t a x c m.val]
    change (D:ZMod q)+(z.val:ZMod q)=(z.val:ZMod q)+(D:ZMod q)
    exact add_comm _ _
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
