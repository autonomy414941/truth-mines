module

public import TruthMines.Results.Nonrobust.Statement
import TruthMines.Results.Nonrobust.Correct
import TruthMines.Results.Nonrobust.VerifierBound
import TruthMines.Results.Nonrobust.OracleBound
import Mathlib.Data.Fintype.BigOperators

/-!
# Proofs for Nonrobustness of the Deterministic Wait-Free Consensus Hierarchy
-/

namespace TruthMines.Results.Nonrobust

noncomputable section

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

private theorem actor_count : Fintype.card Actor = 8912896 := by
  let e : Actor ≃ Bool × Bool × Fin 17 × (Fin 17 → Bool) :=
    ⟨fun p => (p.win,p.rest),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  decide

private theorem single : SingleReads Mixed.protocol := by
  intro p s f h
  change Mixed.next p s = _ at h
  cases s <;> cases h
  next w => exact ⟨w,fun _ _ e => congrArg Mixed.PC.halt e⟩

private theorem together : Together Actor (device .X) (device .Y) := by
  refine ⟨Mixed.kit,?_,Mixed.PC,Mixed.protocol,Mixed.ordinary,single,Mixed.solves,
    fun _ _ _ _ => Mixed.participated⟩
  rintro (w|_|_)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem finite_device (k : Kind) : FiniteType (device k) :=
  ⟨inferInstanceAs (Finite State),inferInstanceAs (Finite Op),inferInstanceAs (Finite Reply)⟩

public theorem nonrobust : Claim.nonrobust := by
  refine ⟨Actor,inferInstance,device .X,device .Y,actor_count,finite_device _,finite_device _,
    ?_,?_,together⟩
  · rintro ⟨I,R,V,S,M,h⟩
    exact Verify.impossible M h
  · rintro ⟨I,R,V,S,M,h⟩
    exact Oracle.impossible M h

end

end TruthMines.Results.Nonrobust
