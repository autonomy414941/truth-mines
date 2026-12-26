module

public import TruthMines.Results.EqualPower.Race

/-!
# A continuation after every swappable pair
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}


namespace Match

variable {x y : Config P (kit T I K V) Bool} {R : Pairing T} {n : ℕ}
  {p q : P} {c d : Request P T I K V} {f : c.Result → Tree P (kit T I K V) Bool}
  {g : d.Result → Tree P (kit T I K V) Bool}

theorem one (eq : x.pc = y.pc) (hp : x.pc p = .ask c f)
    (er : (c.eval p x.mem).2 = (c.eval p y.mem).2) :
    (x.move p).pc = (y.move p).pc := by
  rw [Config.moved hp, Config.moved ((congrFun eq.symm p).trans hp),eq,er]

theorem common [Fintype P] [Nontrivial P] (eq : x.pc = y.pc)
    (h : Close R i x.mem y.mem) (hf : Fuel x n) :
    ∃ b, x.Possible b ∧ y.Possible b := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases active : ∀ p : P, ∃ c f, x.pc p = .ask c f
    case neg =>
      push Not at active
      obtain ⟨p,hp⟩ := active
      cases ep : x.pc p with
      | done b => exact ⟨b,⟨[],p,ep⟩,[],p,(congrFun eq.symm p).trans ep⟩
      | ask c f => exact (hp c f ep).elim
    obtain ⟨p,q,ne⟩ := exists_pair_ne P
    obtain ⟨c,f,hp⟩ := active p
    obtain ⟨d,g,hq⟩ := active q
    obtain ⟨m,hm,hf'⟩ := hf.step hp
    rcases h.advance p q c d with ⟨e,l⟩ | ⟨e,l⟩ | ⟨e,e',l⟩
    · have h' : Close R i (x.move p).mem (y.move p).mem := by
        rw [Config.moved hp,Config.moved ((congrFun eq.symm p).trans hp)]
        exact l
      obtain ⟨b,j,k⟩ := ih m hm (one eq hp e) h' hf'
      exact ⟨b,j.of_next,k.of_next⟩
    · obtain ⟨v,hv,hv'⟩ := hf.step hq
      have h' : Close R i (x.move q).mem (y.move q).mem := by
        rw [Config.moved hq,Config.moved ((congrFun eq.symm q).trans hq)]
        exact l
      obtain ⟨b,j,k⟩ := ih v hv (one eq hq e) h' hv'
      exact ⟨b,j.of_next,k.of_next⟩
    · have hq' := (Config.other (x := x) ne.symm).trans hq
      have yq := (Config.other (x := y) ne.symm).trans ((congrFun eq.symm q).trans hq)
      obtain ⟨v,hv,hv'⟩ := hf'.step hq'
      have h' : Close R i ((x.move p).move q).mem ((y.move p).move q).mem := by
        rw [Config.moved hq',Config.moved yq,Config.moved hp,
          Config.moved ((congrFun eq.symm p).trans hp)]
        exact l
      have e'' : (d.eval q (x.move p).mem).2 = (d.eval q (y.move p).mem).2 := by
        rw [Config.moved hp,Config.moved ((congrFun eq.symm p).trans hp)]
        exact e'
      obtain ⟨b,j,k⟩ := ih v (hv.trans hm) (one (one eq hp e) hq' e'') h' hv'
      exact ⟨b,j.of_next.of_next,k.of_next.of_next⟩

theorem swap [Fintype P] [Nontrivial P] (ne : p ≠ q)
    (hp : x.pc p = .ask c f) (hq : x.pc q = .ask d g) (race : Race R i x.mem p c q d)
    (hf : Fuel x n) : ∃ b, (x.move p).Possible b ∧ (x.move q).Possible b := by
  have hp' := (Config.other (x := x) ne).trans hp
  have hq' := (Config.other (x := x) ne.symm).trans hq
  obtain ⟨m,_,hm⟩ := hf.step hp
  obtain ⟨k,_,hk⟩ := hm.step hq'
  have eq : ((x.move p).move q).pc = ((x.move q).move p).pc := by
    rw [Config.moved hq',Config.moved hp',Config.moved hp,Config.moved hq]
    simp only [race.left,race.right]
    exact update_comm ne _ _ _
  have close : Close R i ((x.move p).move q).mem ((x.move q).move p).mem := by
    rw [Config.moved hq',Config.moved hp',Config.moved hp,Config.moved hq]
    exact race.close
  obtain ⟨b,j,l⟩ := common eq close hk
  exact ⟨b,j.of_next,l.of_next⟩

end Match

end TruthMines.Results.EqualPower
