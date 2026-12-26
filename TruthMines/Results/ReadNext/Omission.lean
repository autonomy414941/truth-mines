module

public import TruthMines.Results.ReadNext.Signals

/-!
# Removing one representative per cycle
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

variable {P D : Type} {g d : ℕ} {a b : Seat g d} {i j : P}
  {F : Assignment P g d} {y : Bell P g d}

theorem redundant (hd : 2 ≤ d) (u : Fin g) (h : Leader F y u) :
    ∃ b : Seat g d, b.1 = u ∧ ∀ j,
      Selected F y (F b) j → Selected F y (F (after b)) j := by
  rcases h with empty|⟨b,hb,hf,hp⟩
  · let b : Seat g d := (u,⟨0,by omega⟩)
    refine ⟨b,rfl,?_⟩
    intro j hj
    have := hj.at
    rw [empty b rfl] at this
    contradiction
  refine ⟨b,hb,?_⟩
  intro j hj
  rw [hj.at] at hp
  cases Option.some.inj (hp.resolve_left (by simp))
  exact .inr ⟨_,rfl,hf⟩

theorem representatives [Fintype P] (hd : 2 ≤ d) (h : ∀ u, Leader F y u) :
    ∃ T : Finset P, T.card = Fintype.card P - g ∧
      ∀ i j, Selected F y i j → ∃ p ∈ T, Selected F y p j := by
  choose b same drop using fun u => redundant hd u (h u)
  let f := fun u => F (b u)
  have inj : Injective f := by
    intro u v e
    exact (same u).symm.trans ((congrArg Prod.fst (F.injective e)).trans (same v))
  refine ⟨univ \ univ.image f,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
      card_univ,card_univ,Fintype.card_fin]
  intro i j hij
  by_cases e : i ∈ univ.image f
  · obtain ⟨u,_,rfl⟩ := mem_image.mp e
    refine ⟨_,mem_sdiff.mpr ⟨mem_univ _,?_⟩,drop u _ hij⟩
    intro hmem
    obtain ⟨v,_,eq⟩ := mem_image.mp hmem
    have h₁ := F.injective eq
    have h₂ : v = u := (same v).symm.trans ((congrArg Prod.fst h₁).trans (same u))
    subst v
    exact after_ne hd _ h₁.symm
  exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,e⟩,hij⟩

theorem count [Fintype P] (hd : 2 ≤ d) (h : ∀ u, Leader F y u)
    (input : P → D) (O : Finset D)
    (ho : ∀ v ∈ O, ∃ i j, Selected F y i j ∧ input j = v) :
    O.card ≤ Fintype.card P - g := by
  obtain ⟨T,sz,cover⟩ := representatives hd h
  let f (i : P) := if H : ∃ j, Selected F y i j then input H.choose else input i
  have sub : O ⊆ T.image f := by
    intro v hv
    obtain ⟨i,j,hij,rfl⟩ := ho v hv
    obtain ⟨p,hp,kin⟩ := cover _ _ hij
    refine mem_image.mpr ⟨p,hp,?_⟩
    have ex : ∃ j, Selected F y p j := ⟨j,kin⟩
    simp [f,ex,ex.choose_spec.unique kin]
  exact ((card_le_card sub).trans card_image_le).trans_eq sz

end TruthMines.Results.ReadNext
