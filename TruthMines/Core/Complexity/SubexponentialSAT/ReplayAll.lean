module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayBody

/-! The full sparse decision procedure starts from one retained
pruned family and visits every valid mask using the same compiled
leaf program. The mathematical tree is only used in the proof. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine

open Finset Sparsification FiniteStackTM2.Structured
open BoundedLanguage.Expression LeafRegisters
open scoped Classical

variable {U V : Type} [DecidableEq U] [DecidableEq V]

def replayAll (p : Stmt Scalar Buffer) (k a : ℕ) : MixedMachine.Program (ScalarBank p U) (ArrayBank V) :=
  MixedMachine.visit (enumRoles p) mask (maskLength p) (Ne.symm (enum_ne_len p 1)) (body p k a)

def replayVisitCost (B m k D W : ℕ) : ℕ :=
  RegisterReplay.fromRootCost B m k D+BoundedLanguage.stepCost B*W+2*B+5+120*(D+4)*(D+1)+1

theorem replayAll_exec {p : Stmt Scalar Buffer} {a d k B W : ℕ}
    {G : ClauseFamily (Fin d×Bool)} {T : Tree (thresholdFor a) (prune (indexedFamily G))}
    (ha : 1<a) (hT : canonicalTree (k:=k) T) (hw : ∀ c∈G,c.card≤k) (hn : ∀ c∈G,c.Nonempty)
    (hTBound : ∀ j≤k,thresholdFor a j≤B) (hk : k≤B) (hCap : (clauseBase (2*d))^k≤B)
    (hm : 2*d+2≤B) (hD : introBudget a k*(2*d)≤B) (hR : k*(2*d)/a≤B)
    (hLaw : LeafLaw p d k (∑ j∈Icc 1 k,thresholdFor a (j-1)) B W)
    {M : Registers (ScalarBank p U) (ArrayBank V)}
    (hReady : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p)
      (introBudget a k*(2*d)) (k*(2*d)/a) (List.replicate (introBudget a k*(2*d)) false) M)
    (hM : ReplayData p k B T [] M) :
    ∃ N t,t≤replayVisitCost B (2*d) k (introBudget a k*(2*d)) W*
      (replayMasks (introBudget a k*(2*d)) (k*(2*d)/a)).card+1 ∧
      MixedMachine.Run B (replayAll p k a) M N t ∧ PayloadBound p B N ∧
      N.scalar (found p)=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) := by
  let C := RegisterReplay.fromRootCost B (2*d) k (introBudget a k*(2*d))+BoundedLanguage.stepCost B*W+2*B+5
  obtain ⟨N,l,t,_,hList,ht,hN,hD'⟩ := MixedMachine.visit_all_masks (enumRoles p) mask (maskLength p)
    (enum_ne_len p) (introBudget a k*(2*d)) (k*(2*d)/a) B C (body p k a)
    (ReplayData p k B T)
    (fun _ _ _ hF hM => hM.reframe hF)
    (fun _ _ _ hReady hM => body_exec ha hT hw hn hTBound hk hCap hm hD hR hLaw hReady hM)
    M hReady hM
  have hSeen : seenSat T l.reverse ↔ ∃ x : Fin d→Bool,Covers G (trueLiterals x) := by
    rw [replayWords_sat ha G hw hn T]
    unfold seenSat wordSat
    apply exists_congr
    intro xs
    rw [List.mem_reverse,←List.mem_toFinset,hList]
  exact ⟨N,t,ht,hN,hD'.bound,by by_cases h : ∃ x : Fin d→Bool,Covers G (trueLiterals x) <;> simp [hD'.result,hSeen,h]⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine
