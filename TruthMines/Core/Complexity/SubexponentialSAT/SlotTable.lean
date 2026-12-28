module

public import TruthMines.Core.Complexity.SubexponentialSAT.SlotQuery
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Populate the actual active-incidence bitmap and count precisely
its occupied slots. Inactive rectangular addresses cost only a
polynomial scan; they never count toward the analytic incidence bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.SlotTable

open scoped BigOperators
open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem slotBit_le {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (i : ℕ) :
    slotBit k F i ≤ 1 := by unfold slotBit; split <;> decide

def slotCount {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (n : ℕ) : ℕ :=
  ∑ i∈range n,slotBit k F i

theorem slotCount_le {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (n : ℕ) : slotCount k F n ≤ n := by
  induction n with
  | zero => simp [slotCount]
  | succ n ih =>
    rw [slotCount,sum_range_succ]
    have hh := slotBit_le k F n
    change slotCount k F n+slotBit k F n ≤ n+1
    omega

theorem slotCount_full {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) :
    slotCount k F ((clauseBase m)^k*m)=Fintype.card (ActiveSlot k F) := by
  classical
  unfold slotCount
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.card_subtype]
  have he (i : Fin ((clauseBase m)^k*m)) : slotBit k F i.val=(if slotBit k F i.val=1 then 1 else 0) := by
    have := slotBit_le k F i.val
    split <;> omega
  calc
    ∑ i : Fin ((clauseBase m)^k*m),slotBit k F i.val =
        ∑ i : Fin ((clauseBase m)^k*m),if slotBit k F i.val=1 then 1 else 0 :=
      sum_congr rfl (fun i _ => he i)
    _ = _ := by simp

structure Prefix {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (i : ℕ) (xs : List ℕ) : Prop where
  length : xs.length=(clauseBase m)^k*m
  bound : ∀ x∈xs,x ≤ 1
  value : ∀ j < i,j < xs.length → xs[j]?.getD 0=slotBit k F j

theorem Prefix.extend {m : ℕ} {k : ℕ} {F : ClauseFamily (Fin m)} {i : ℕ} {xs : List ℕ}
    (h : Prefix k F i xs) (_hi : i < xs.length) :
    Prefix k F (i+1) (xs.set i (slotBit k F i)) := by
  constructor
  · simp [h.length]
  · intro x hx
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_set] at he
    split at he
    · rw [← he]; exact slotBit_le k F i
    · rw [← he]; exact h.bound _ (List.getElem_mem _)
  · intro j hj hlen
    have hlen' : j < xs.length := by simpa using hlen
    rw [List.getElem?_eq_getElem hlen,Option.getD_some,List.getElem_set]
    by_cases he : i=j
    · subst j; simp
    · simp [he]
      simpa [List.getElem?_eq_getElem hlen'] using h.value j (by omega) hlen'

theorem Prefix.zero {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) :
    Prefix k F 0 (List.replicate ((clauseBase m)^k*m) 0) := by
  constructor
  · simp
  · intro x hx; have := List.eq_of_mem_replicate hx; omega
  · intro j hj; omega

def step (r : SlotQuery.Roles S) (family bitmap : A) (count : S) (k : ℕ) : BoundedLanguage.Cmd S A :=
  .seq (SlotQuery.query r family k)
    (.seq (.put bitmap (r 0) (r 9) (SlotQuery.ne r (by decide))) (.assign .add count count (r 9)))

structure Data (r : SlotQuery.Roles S) (family bitmap : A) (count : S)
    (M : Registers S A) (B m k i : ℕ) (F : ClauseFamily (Fin m)) : Prop where
  query : SlotQuery.Data r family M B m k F
  outPrefix : Prefix k F i (M.array bitmap)
  count : M.scalar count=slotCount k F i

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : SlotQuery.Roles S) (family bitmap : A) (count x : S) (k : ℕ)
    (h : ∀ i : Fin 12, r i≠x) (hc : count≠x) :
    ¬(step r family bitmap count k).writesScalar x := by
  simp [step,BoundedLanguage.Cmd.writesScalar,hc,
    SlotQuery.query_writesScalar r family k x (h 2) (h 3) (h 5) (h 6) (h 8) (h 9) (h 10) (h 11)]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : SlotQuery.Roles S) (family bitmap a : A) (count : S) (k : ℕ)
    (h : bitmap≠a) : ¬(step r family bitmap count k).writesArray a := by
  simp [step,BoundedLanguage.Cmd.writesArray,SlotQuery.query_writesArray,h]

theorem step_exec (r : SlotQuery.Roles S) (family bitmap : A) (hne : bitmap≠family)
    (count : S) (hc : ∀ i : Fin 12,r i≠count) (B m k i : ℕ) (hm : 0 < m)
    (F : ClauseFamily (Fin m)) (hB : (clauseBase m)^k*m ≤ B) (hi : i < (clauseBase m)^k*m)
    (M : Registers S A) (hI : M.scalar (r 0)=i) (h : Data r family bitmap count M B m k i F) :
    ∃ N, BoundedLanguage.Exec B (step r family bitmap count k) M N (5*k+11) ∧
      Data r family bitmap count N B m k (i+1) F := by
  obtain ⟨P,h₁,hP,hbit,_,_⟩ := SlotQuery.query_exec r family M B m k i hm F hi hI h.query
  have ha (a : A) : P.array a=M.array a := h₁.array_preserved _ (SlotQuery.query_writesArray _ _ _ _)
  have hPI : P.scalar (r 0)=i := (h₁.scalar_preserved _ (SlotQuery.query_writesScalar _ _ _ _
    (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide))
    (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide)) (SlotQuery.ne r (by decide)))).trans hI
  have hPc : P.scalar count=slotCount k F i := (h₁.scalar_preserved _ (SlotQuery.query_writesScalar _ _ _ _
    (hc 2) (hc 3) (hc 5) (hc 6) (hc 8) (hc 9) (hc 10) (hc 11))).trans h.count
  let Q := P.setArray bitmap ((M.array bitmap).set i (slotBit k F i))
  let N := Q.setScalar count (slotCount k F (i+1))
  have hi' : P.scalar (r 0) < (P.array bitmap).length := by rwa [hPI,ha,h.outPrefix.length]
  have h₂ : BoundedLanguage.Exec B (.put bitmap (r 0) (r 9) (SlotQuery.ne r (by decide))) P Q 1 := by
    simpa [Q,hPI,ha,hbit] using BoundedLanguage.Exec.put P bitmap (r 0) (r 9) (SlotQuery.ne r (by decide)) hP.bounded hi'
  have hQ : Bounded B Q := by
    simpa [Q,ha,hbit] using hP.bounded.setCell bitmap i (P.scalar (r 9)) (hP.bounded.scalar (r 9))
  have h₃ : BoundedLanguage.Exec B (.assign .add count count (r 9)) Q N 1 := by
    simpa [N,Q,Op.eval,hPc,hbit,slotCount,sum_range_succ] using
      BoundedLanguage.Exec.assign Q .add count count (r 9) hQ
  have hN : Bounded B N := hQ.setScalar _ _ ((slotCount_le _ _ _).trans (by omega))
  have hNF : FamilyBits k F (N.array family) := by
    simpa [N,Q,Registers.array_set_ne _ hne.symm] using hP.family
  have hPrefix : Prefix k F (i+1) (N.array bitmap) := by
    simpa [N,Q] using h.outPrefix.extend (by rwa [h.outPrefix.length])
  refine ⟨N,?_,⟨⟨hN,hNF,?_,?_,?_⟩,hPrefix,by simp [N]⟩⟩
  · have hh := BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃)
    simpa [step,Nat.add_assoc] using hh
  · simp [N,Q,Registers.scalar_set_ne _ (hc 1),hP.literals]
  · simp [N,Q,Registers.scalar_set_ne _ (hc 7),hP.base]
  · simp [N,Q,Registers.scalar_set_ne _ (hc 4),hP.one]

end TruthMines.Core.Complexity.SubexponentialSAT.SlotTable
