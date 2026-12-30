module

public import TruthMines.Results.RegularClique.Pullback

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

variable {V I J : Type} {k : ℕ} {G : SimpleGraph V}

/-- A clique with a specified type of positions. -/
def Along (G : SimpleGraph V) (f : I → V) : Prop :=
  ∀ i j, i ≠ j → G.Adj (f i) (f j)

lemma Along.inj {f : I → V} (h : Along G f) : Function.Injective f := by
  intro i j e
  exact by_contra (fun ne => (h i j ne).ne e)

lemma Along.large [Fintype I] {f : I → V} (h : Along G f)
    (hk : k ≤ Fintype.card I) : ¬G.CliqueFree k := by
  intro hc
  apply CliqueFree.mono hk hc (univ.image f)
  refine ⟨?_, by rw [card_image_of_injective _ h.inj, card_univ]⟩
  intro u hu v hv ne
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  exact h i j (fun e => ne (congrArg f e))

lemma along_of_not_free (h : ¬G.CliqueFree k) :
    ∃ f : Fin k → V, Along G f := by
  obtain ⟨s, hs⟩ := not_forall.mp h
  have t : G.IsNClique k s := not_not.mp hs
  let e := Fintype.equivOfCardEq (α := Fin k) (β := ↥s)
    (by rw [Fintype.card_fin, Fintype.card_coe, t.card_eq])
  refine ⟨fun i => (e i).1, fun i j hne => ?_⟩
  exact t.isClique (e i).2 (e j).2 (fun a => hne (e.injective (Subtype.ext a)))

lemma free_congr (G : SimpleGraph V) (e : I ≃ V) (k : ℕ) :
    (G.comap e).CliqueFree k ↔ G.CliqueFree k := by
  apply not_iff_not.mp
  constructor
  · intro h
    obtain ⟨f, hf⟩ := along_of_not_free h
    exact Along.large (G := G) (f := e ∘ f) hf (by simp)
  · intro h
    obtain ⟨f, hf⟩ := along_of_not_free h
    refine Along.large (G := G.comap e) (f := e.symm ∘ f) ?_ (by simp)
    intro i j ne
    change G.Adj (e (e.symm (f i))) (e (e.symm (f j)))
    simpa using hf i j ne

lemma regular_congr [Fintype V] [Fintype I] (e : I ≃ V) {d : ℕ}
    (h : G.IsRegularOfDegree d) : (G.comap e).IsRegularOfDegree d := by
  intro x
  rw [← (SimpleGraph.Iso.comap e G).degree_eq x]
  exact h _

lemma Along.sub {f : I → V} (h : Along G f)
    (P : I → Prop) : Along G (fun i : {a // P a} => f i.1) :=
  fun i j ne => h i.val j.val (fun e => ne (Subtype.ext e))

lemma enough [Fintype I] (P : I → Prop) [DecidablePred P] (s : ℕ)
    (u : Fintype.card {i // ¬P i} ≤ s)
    (big : k + s ≤ Fintype.card I) :
    k ≤ Fintype.card {i // P i} := by
  rw [Fintype.card_subtype_compl] at u
  omega

end TruthMines.Results.RegularClique
