module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Persistent
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Preorder.Finite

/-!
# The full monodromy has no nonzero finite orbit

A single growing orbit suffices. All vectors with finite orbit
form a rational invariant subspace, hence it has to be zero.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


def Generator (a : Sq 8) : Prop := a = axis1 ∨ a = axis2 ∨ a = axis3 ∨ a = axis4

def Invariant (S : Set RatEight) : Prop :=
  ∀ a, Generator a → ∀ x ∈ S, move a x ∈ S

def finitePart : Submodule ℚ RatEight where
  carrier := {x | ∃ S : Set RatEight, S.Finite ∧ Invariant S ∧ x ∈ S}
  zero_mem' := by
    refine ⟨{0},Set.finite_singleton _,?_,rfl⟩
    intro a _ x hx
    rw [Set.mem_singleton_iff.mp hx,map_zero]
    exact Set.mem_singleton _
  add_mem' := by
    rintro x y ⟨S,hS,hI,hx⟩ ⟨T,hT,hJ,hy⟩
    refine ⟨Set.image2 (· + ·) S T,hS.image2 _ hT,?_,x,hx,y,hy,rfl⟩
    rintro a ha _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,hI a ha u hu,_,hJ a ha v hv,(map_add (move a) u v).symm⟩
  smul_mem' := by
    rintro c x ⟨S,hS,hI,hx⟩
    refine ⟨(fun z => c • z) '' S,hS.image _,?_,x,hx,rfl⟩
    rintro a ha _ ⟨u,hu,rfl⟩
    exact ⟨_,hI a ha u hu,(map_smul (move a) c u).symm⟩

theorem finite_stable : Stable finitePart := by
  have h (a) (ha : Generator a) (x) (hx : x ∈ finitePart) : move a x ∈ finitePart := by
    obtain ⟨S,hs,hi,hx⟩ := hx
    exact ⟨S,hs,hi,hi a ha x hx⟩
  exact ⟨h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl)),
    h _ (Or.inr (Or.inr (Or.inl rfl))),h _ (Or.inr (Or.inr (Or.inr rfl)))⟩

private def cone (x : RatEight) : Prop :=
  0 < x 0 ∧ 0 ≤ x 1 ∧ x 2 ≤ 0 ∧ x 3 ≤ 0 ∧ 0 ≤ x 0 + x 2 ∧ 0 ≤ x 1 + x 3 ∧
    x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0

private theorem growing (x : RatEight) (h : cone x) :
    let y := move axis1 (move axis2 x)
    cone y ∧ x 0 < y 0 := by
  have q (a : Sq 8) (x : RatEight) : move a x = x - difference a x := by
    simp [difference]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,e₄,e₅,e₆,e₇⟩ := h
  simp only [q axis1, q axis2, pMove, rMove, cone, Pi.sub_apply]
  simp [pLine,rLine,e₄,e₅,e₆,e₇]
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · linarith

theorem no_finite_orbit {S : Set RatEight} (h : S.Finite) (hi : Invariant S)
    {x : RatEight} (hx : x ∈ S) : x = 0 := by
  rcases finite_stable.irreducible with e | e
  · have hmem : x ∈ finitePart := ⟨S,h,hi,hx⟩
    rwa [e,Submodule.mem_bot] at hmem
  have hmem : pLine 1 0 ∈ finitePart := by rw [e]; trivial
  obtain ⟨U,hu,gu,hv⟩ := hmem
  let V := {v ∈ U | cone v}
  have hf : V.Finite := hu.subset fun _ h => h.1
  have hn : V.Nonempty := ⟨pLine 1 0,hv,by norm_num [cone,pLine]⟩
  obtain ⟨v,⟨hv,hc⟩,hm⟩ := hf.exists_maximalFor (fun x : RatEight => x 0) V hn
  obtain ⟨hp,hg⟩ := growing v hc
  have hr := gu axis2 (Or.inr (Or.inl rfl)) v hv
  have he := gu axis1 (Or.inl rfl) _ hr
  exact (hg.not_ge (hm ⟨he,hp⟩ hg.le)).elim

end Bend

end

end TruthMines.ElevenTwist
