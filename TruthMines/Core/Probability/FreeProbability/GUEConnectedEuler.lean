/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUETwoTrace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! # Connected Wick pairing Euler bound

The primal and boundary incidence matrices are orthogonal, and the
connectedness hypothesis makes their potential kernels exactly constants.
Sylvester's rank inequality thus gives the multi-boundary Euler bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Equiv
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def incidenceDifference (a b : E→V) : Matrix E V ℚ :=
  fun e v=>(if a e=v then 1 else 0)-(if b e=v then 1 else 0)

theorem incidenceDifference_apply (a b : E→V) (f : V→ℚ) (e : E) :
    (incidenceDifference a b).mulVecLin f e=f (a e)-f (b e) := by
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,incidenceDifference,sub_mul,sum_sub_distrib]

def constantPotential : ℚ→ₗ[ℚ] (V→ℚ) :=
  LinearMap.pi (fun _=>LinearMap.id)

theorem incidenceDifference_rank (a b : E→V) [Nonempty V]
    (hconn : ∀ f : V→ℚ,(∀ e,f (a e)=f (b e))→∀ i j,f i=f j) :
    (incidenceDifference a b).rank+1=Fintype.card V := by
  classical
  let D := incidenceDifference a b
  have he : D.mulVecLin.ker=(constantPotential (V:=V)).range := by
    ext f
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro h
      let v : V := Classical.choice inferInstance
      refine ⟨f v,?_⟩
      funext j
      change f v=f j
      apply hconn f
      intro e
      have h' := congrFun h e
      change (incidenceDifference a b).mulVecLin f e=0 at h'
      rw [incidenceDifference_apply,sub_eq_zero] at h'
      exact h'
    · rintro ⟨x,rfl⟩
      funext e
      change (incidenceDifference a b).mulVecLin (constantPotential x) e=0
      rw [incidenceDifference_apply]
      simp [constantPotential]
  have hinj : Function.Injective (constantPotential (V:=V)) := by
    intro a b h
    exact congrFun h (Classical.choice inferInstance)
  have h := D.mulVecLin.finrank_range_add_finrank_ker
  rw [he,LinearMap.finrank_range_of_inj hinj,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at h
  exact h

section Euler
variable {α : Type*} [Fintype α] [LinearOrder α]
abbrev BoundaryVertex (γ : Perm α) := Quotient (Equiv.Perm.SameCycle.setoid γ)
def boundaryVertex (γ : Perm α) (i : α) : BoundaryVertex γ := Quotient.mk _ i
theorem boundaryVertex_step (γ : Perm α) (i : α) :
    boundaryVertex γ (γ i)=boundaryVertex γ i := by
  apply Quotient.sound
  exact (show γ.SameCycle i (γ i) from ⟨1,by simp⟩).symm

def WickConnected (P : FullPairing α) (γ : Perm α) : Prop :=
  ∀ i j,Relation.EqvGen (fun a b=>b=γ a ∨ b=pairingPerm P a) i j

theorem wickConnected_constant (P : FullPairing α) (γ : Perm α) (hc : WickConnected P γ)
    {C : Type*} (f : α→C) (hf : ∀ i,f (γ i)=f i) (hp : ∀ i,f (pairingPerm P i)=f i)
    (i j : α) : f i=f j := by
  induction hc i j with
  | rel a b h => rcases h with rfl|rfl; exact (hf a).symm; exact (hp a).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def pairRep (P : FullPairing α) (B : P.val.parts) : α :=
  B.val.min' (P.val.nonempty_of_mem_parts B.property)

theorem pairRep_mem (P : FullPairing α) (B : P.val.parts) :
    pairRep P B∈B.val := min'_mem _ _

theorem pairRep_block (P : FullPairing α) (B : P.val.parts) :
    B.val={pairRep P B,pairingPerm P (pairRep P B)} := by
  rw [← P.val.part_eq_of_mem B.property (pairRep_mem P B),pair_part,pairingPerm_apply]

theorem pairRep_part (P : FullPairing α) (i : α) :
    pairRep P ⟨P.val.part i,P.val.part_mem.mpr (mem_univ i)⟩=i ∨
      pairRep P ⟨P.val.part i,P.val.part_mem.mpr (mem_univ i)⟩=pairingPerm P i := by
  let m := pairRep P ⟨P.val.part i,P.val.part_mem.mpr (mem_univ i)⟩
  have h : m∈P.val.part i := pairRep_mem P ⟨P.val.part i,P.val.part_mem.mpr (mem_univ i)⟩
  change m=i ∨ m=pairingPerm P i
  rw [pair_part,← pairingPerm_apply,mem_insert,mem_singleton] at h
  exact h

theorem pairRep_invariant (P : FullPairing α) {C : Type*} (f : α→C)
    (h : ∀ B : P.val.parts,f (pairRep P B)=f (pairingPerm P (pairRep P B))) (i : α) :
    f i=f (pairingPerm P i) := by
  have he := h ⟨P.val.part i,P.val.part_mem.mpr (mem_univ i)⟩
  rcases pairRep_part P i with he'|he'
  · rw [he'] at he
    exact he
  · rw [he',pairingPerm_sq] at he
    exact he.symm

def primalIncidence (P : FullPairing α) (γ : Perm α) : Matrix P.val.parts (PairCycleVertex P γ) ℚ := by
  classical
  exact incidenceDifference (fun B=>cycleVertex P γ (pairRep P B))
    (fun B=>cycleVertex P γ (pairingPerm P (pairRep P B)))

def boundaryIncidence (P : FullPairing α) (γ : Perm α) : Matrix P.val.parts (BoundaryVertex γ) ℚ := by
  classical
  exact incidenceDifference (fun B=>boundaryVertex γ (pairRep P B))
    (fun B=>boundaryVertex γ (pairingPerm P (pairRep P B)))

theorem primal_potentials_constant (P : FullPairing α) (γ : Perm α) (hc : WickConnected P γ)
    (f : PairCycleVertex P γ→ℚ)
    (he : ∀ B : P.val.parts,f (cycleVertex P γ (pairRep P B))=f (cycleVertex P γ (pairingPerm P (pairRep P B))))
    (u v : PairCycleVertex P γ) : f u=f v := by
  have hp := pairRep_invariant P (fun i=>f (cycleVertex P γ i)) he
  have hg (i : α) : f (cycleVertex P γ (γ i))=f (cycleVertex P γ i) := by
    rw [cycleVertex_step]
    exact (hp i).symm
  refine Quotient.inductionOn₂ u v ?_
  intro i j
  exact wickConnected_constant P γ hc (fun i=>f (cycleVertex P γ i)) hg (fun i=>(hp i).symm) i j

theorem boundary_potentials_constant (P : FullPairing α) (γ : Perm α) (hc : WickConnected P γ)
    (f : BoundaryVertex γ→ℚ)
    (he : ∀ B : P.val.parts,f (boundaryVertex γ (pairRep P B))=f (boundaryVertex γ (pairingPerm P (pairRep P B))))
    (u v : BoundaryVertex γ) : f u=f v := by
  have hp := pairRep_invariant P (fun i=>f (boundaryVertex γ i)) he
  have hg (i : α) : f (boundaryVertex γ (γ i))=f (boundaryVertex γ i) :=
    congrArg f (boundaryVertex_step γ i)
  refine Quotient.inductionOn₂ u v ?_
  intro i j
  exact wickConnected_constant P γ hc (fun i=>f (boundaryVertex γ i)) hg (fun i=>(hp i).symm) i j

theorem incidence_orthogonal (P : FullPairing α) (γ : Perm α) :
    (primalIncidence P γ)ᵀ*(boundaryIncidence P γ)=0 := by
  classical
  ext v b
  let u (i : α) : ℚ := if cycleVertex P γ i=v then 1 else 0
  let w (i : α) : ℚ := if boundaryVertex γ i=b then 1 else 0
  let τ := pairingPerm P
  change (∑ B : P.val.parts,(u (pairRep P B)-u (τ (pairRep P B)))*
      (w (pairRep P B)-w (τ (pairRep P B))))=0
  calc
    _ = ∑ B : P.val.parts,∑ i∈B.val,(u i-u (τ i))*w i := by
      apply sum_congr rfl
      intro B _
      let i := pairRep P B
      have hB : B.val={i,τ i} := pairRep_block P B
      change (u i-u (τ i))*(w i-w (τ i))=∑ j∈B.val,(u j-u (τ j))*w j
      rw [hB,sum_pair (show i≠τ i from (partner_ne P i).symm)]
      have hh : τ (τ i)=i := pairingPerm_sq P i
      rw [hh]
      ring
    _ = ∑ B∈P.val.parts,∑ i∈B,(u i-u (τ i))*w i := by
      exact sum_attach P.val.parts (fun B=>∑ i∈B,(u i-u (τ i))*w i)
    _ = ∑ i∈P.val.parts.biUnion id,(u i-u (τ i))*w i := (sum_biUnion P.val.disjoint).symm
    _ = ∑ i : α,(u i-u (τ i))*w i := by rw [P.val.biUnion_parts]
    _ = 0 := by
      have hs : (∑ i : α,u (τ i)*w i)=∑ i : α,u i*w i := by
        calc
          _ = ∑ i : α,u (γ i)*w (γ i) := by
            apply sum_congr rfl
            intro i _
            simp only [u,w,cycleVertex_step,boundaryVertex_step]
            rfl
          _ = _ := Fintype.sum_equiv γ _ _ (fun _=>rfl)
      simp_rw [sub_mul,sum_sub_distrib,hs,sub_self]

theorem connected_pairing_euler (P : FullPairing α) (γ : Perm α) [Nonempty α]
    (hc : WickConnected P γ) :
    Nat.card (PairCycleVertex P γ)+Nat.card (BoundaryVertex γ)≤P.val.parts.card+2 := by
  classical
  letI : Fintype (PairCycleVertex P γ) := Fintype.ofFinite _
  letI : Fintype (BoundaryVertex γ) := Fintype.ofFinite _
  letI : Nonempty (PairCycleVertex P γ) := ⟨cycleVertex P γ (Classical.choice inferInstance)⟩
  letI : Nonempty (BoundaryVertex γ) := ⟨boundaryVertex γ (Classical.choice inferInstance)⟩
  let D := primalIncidence P γ
  let T := boundaryIncidence P γ
  have hD : D.rank+1=Fintype.card (PairCycleVertex P γ) :=
    incidenceDifference_rank _ _ (primal_potentials_constant P γ hc)
  have hT : T.rank+1=Fintype.card (BoundaryVertex γ) :=
    incidenceDifference_rank _ _ (boundary_potentials_constant P γ hc)
  have h := Matrix.rank_mul_ge Dᵀ T
  rw [Matrix.rank_transpose,show Dᵀ*T=0 from incidence_orthogonal P γ,Matrix.rank_zero,zero_add,Fintype.card_coe] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

end Euler

end TruthMines.Core.Probability.GaussianWick
