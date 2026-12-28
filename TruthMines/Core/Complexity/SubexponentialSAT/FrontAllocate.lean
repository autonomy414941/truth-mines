module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontSizes
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterArraySetup

/-! Allocate the three family bitsets and the entire bounded-weight
mask with actual array initialization, preserving the parsed records. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured Sparsification RegisterSetup BoundedLanguage BoundedLanguage.Expression
open LeafRegisters ReplayMachine

def allocations (p : Stmt Scalar Buffer) : List (A × S p) :=
  [(scratch,leafScalar p factorCount),(root,leafScalar p factorCount),(current,leafScalar p factorCount),
    (mask,maskLength p)]

def allocateMany (p : Stmt Scalar Buffer) : List (A × S p)→RegCmd (S p) A
  | [] => .skip
  | (a,s)::as => .seq (fillZeros (fillRoles p) a (.scalar s)) (allocateMany p as)

theorem allocateMany_exec (p : Stmt Scalar Buffer) (as : List (A × S p)) (M : Registers (S p) A)
    (B : ℕ) (hM : Bounded B M) (hNodup : (as.map Prod.fst).Nodup)
    (hSrc : ∀ a∈as,fillRoles p 1≠a.2 ∧ fillRoles p 2≠a.2) :
    ∃ N t,t≤60*(B+3)^2*as.length+1 ∧ RegExec (allocateMany p as) M N t ∧ Bounded B N ∧
      (∀ x,fillRoles p 1≠x→fillRoles p 2≠x→N.scalar x=M.scalar x) ∧
      (∀ a∈as,N.array a.1=List.replicate (M.scalar a.2) 0) ∧
      (∀ a,(∀ q∈as,q.1≠a)→N.array a=M.array a) := by
  induction as generalizing M with
  | nil => exact ⟨M,1,by simp,.skip M,hM,fun _ _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons q as ih =>
    rcases q with ⟨a,s⟩
    obtain ⟨P,u,hu,hP,hPa,hPs⟩ := fillZeros_exec (fillRoles p) a (.scalar s) M B hM.scalar trivial (hM.length a) (hM.cell a)
    have hPframe (x : S p) (h1 : fillRoles p 1≠x) (h2 : fillRoles p 2≠x) : P.scalar x=M.scalar x :=
      hP.scalar_preserved _ (fillZeros_writesScalar _ _ _ _ h1 h2)
    have hPArr (b : A) (hb : a≠b) : P.array b=M.array b :=
      hP.array_preserved _ (fillZeros_writesArray _ _ _ _ hb)
    have hPB : Bounded B P := by
      refine ⟨hPs,?_,?_⟩
      · intro b
        by_cases hb : a=b
        · subst b; rw [hPa,List.length_replicate]; exact hM.scalar s
        · rw [hPArr _ hb]; exact hM.length _
      · intro b n hn
        by_cases hb : a=b
        · subst b; rw [hPa] at hn
          have hz := (List.mem_replicate.mp hn).2
          simp [hz]
        · rw [hPArr _ hb] at hn; exact hM.cell _ _ hn
    obtain ⟨N,t,ht,hN,hNB,hNS,hNA,hNF⟩ := ih P hPB (List.nodup_cons.mp hNodup).2
      (fun q hq => hSrc q (List.mem_cons_of_mem _ hq))
    refine ⟨N,u+t,?_,.seq hP hN,hNB,fun x h1 h2 => (hNS x h1 h2).trans (hPframe x h1 h2),?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [hNF a (fun q hq he => (List.nodup_cons.mp hNodup).1 (List.mem_map.mpr ⟨q,hq,he⟩))]
        exact hPa
      · have hs := hSrc q (List.mem_cons_of_mem _ hq)
        exact (hNA q hq).trans (congrArg (fun z => List.replicate z 0) (hPframe q.2 hs.1 hs.2))
    · intro b hb
      exact (hNF b (fun q hq => hb q (List.mem_cons_of_mem _ hq))).trans (hPArr _ (hb _ List.mem_cons_self))

def allocateBuffers (p : Stmt Scalar Buffer) : RegCmd (S p) A := allocateMany p (allocations p)

theorem allocateBuffers_exec (p : Stmt Scalar Buffer) (a d k B : ℕ) (M : Registers (S p) A)
    (hM : Bounded B M) (hS : PreparedSizes p a d k M) :
    ∃ N t,t≤240*(B+3)^2+1 ∧ RegExec (allocateBuffers p) M N t ∧ Bounded B N ∧
      (∀ x,fillRoles p 1≠x→fillRoles p 2≠x→N.scalar x=M.scalar x) ∧
      N.array scratch=List.replicate ((clauseBase (2*d))^k) 0 ∧
      N.array root=List.replicate ((clauseBase (2*d))^k) 0 ∧
      N.array current=List.replicate ((clauseBase (2*d))^k) 0 ∧
      N.array mask=List.replicate (introBudget a k*(2*d)) 0 ∧
      (∀ x,scratch≠x → root≠x → current≠x → mask≠x → N.array x=M.array x) := by
  obtain ⟨N,t,ht,hN,hNB,hNS,hNA,hNF⟩ := allocateMany_exec p (allocations p) M B hM
    (by simp [allocations,scratch,root,current,mask])
    (by intro q hq; simp only [allocations,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> simp [leafScalar,maskLength,outerControl])
  refine ⟨N,t,ht.trans (by simp [allocations]; ring_nf; omega),hN,hNB,hNS,?_,?_,?_,?_,?_⟩
  · simpa only [hS.dimensions.factors] using hNA (scratch,leafScalar p factorCount) (by simp [allocations])
  · simpa only [hS.dimensions.factors] using hNA (root,leafScalar p factorCount) (by simp [allocations])
  · simpa only [hS.dimensions.factors] using hNA (current,leafScalar p factorCount) (by simp [allocations])
  · simpa only [hS.depth] using hNA (mask,maskLength p) (by simp [allocations])
  · intro x hs hr hc hm
    apply hNF
    intro q hq
    simp only [allocations,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact hs
    · exact hr
    · exact hc
    · exact hm

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
