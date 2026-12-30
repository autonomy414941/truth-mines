module

public import TruthMines.Results.RegularClique.Extension
public import TruthMines.Results.RegularClique.Rectangle

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

lemma upgrade {X V : Type} [Fintype V] {I : Set (X → Bool)} {F : X → SimpleGraph V}
    (hi : I.Nonempty) (hs : Signed I F) (M : ℕ) (hm : Fintype.card V + 2 = M) :
    ∃ H : X → SimpleGraph (Fin (4 * M)), Signed I H ∧
      ∀ x, (H x).IsRegularOfDegree (2 * M) ∧
        ∀ k, 3 ≤ k → ((H x).CliqueFree (k + 2) ↔ (F x).CliqueFree k) := by
  let e := Fintype.equivOfCardEq (α := Fin (4 * M)) (β := (V ⊕ Bool) × Tag)
    (by simp [Tag, ← hm, mul_comm])
  have h : Signed I (fun x => switch (planted (F x))) :=
    switch_signed hi (block_signed hi hs _ _)
  refine ⟨fun x => (switch (planted (F x))).comap e, fun i j => h (e i) (e j),
    fun x => ⟨regular_congr e ?_, fun k hk => ?_⟩⟩
  · simpa [hm] using regular_switch (planted (F x))
  · exact (free_congr _ e _).trans (switch_free _ hk)

lemma regularize : Claim.regularization := by
  intro n
  have h : (edges (Fin n)).Nonempty := ⟨_, Or.inr ⟨false, rfl⟩⟩
  have s : Signed (edges (Fin n)) id := by
    intro u v
    exact ⟨_, Or.inl ⟨u, v, rfl⟩, id, fun _ => decide_eq_true_iff⟩
  exact upgrade h s _ (by simp)

lemma project : Claim.projection := by
  intro a b p h M k ha hb hp hh hk hm
  let z := k - (h + 4)
  let u := 2 * a * p + 2 * b * h + z + 2
  let r := M - u
  have hu : u ≤ M := hm
  have hi := bits_nonempty ha hb hp hh
  let F := fun x : Table a b p h => block
    (block (rectangle x) (⊤ : SimpleGraph (Fin z)) True)
    (⊥ : SimpleGraph (Fin r)) False
  have sz : Fintype.card ((Seat a b p h ⊕ Fin z) ⊕ Fin r) + 2 = M := by
    simp only [Seat, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    have h1 : 2 * (a * p) = 2 * a * p := by ring
    have h2 : h * (b * 2) = 2 * b * h := by ring
    dsimp only [u, r] at *
    omega
  have s : Signed _ F :=
    block_signed hi (block_signed hi (signed_rect hi) _ _) _ _
  obtain ⟨H, hh', good⟩ := upgrade hi s M sz
  refine ⟨H, hh', fun x => ⟨(good x).1, ?_⟩⟩
  let ℓ := h + 2 + z
  have hℓ : 3 ≤ ℓ := by unfold ℓ; omega
  have he : k = ℓ + 2 := by unfold ℓ z; omega
  rw [he, (good x).2 ℓ hℓ]
  have iso : (⊥ : SimpleGraph (Fin r)).CliqueFree ℓ := cliqueFree_bot (by omega)
  refine (disjoint_free _ _ (by omega) iso).trans ?_
  have j := join_free (rectangle x) (Fin z) (h + 2)
  rw [Fintype.card_fin] at j
  exact j.trans (rect_free x hh)

lemma transfer_size : Claim.transfer := by
  intro a b p h M k s ha hb hp hh hk hm circ
  obtain ⟨F, hF, good⟩ := project a b p h M k ha hb hp hh hk hm
  exact through (bits_nonempty ha hb hp hh) hF (R := fun G => G.IsRegularOfDegree (2 * M))
    (T := fun G => ¬G.CliqueFree k) (fun x => (good x).1)
    (fun x => not_not.trans (good x).2) circ

end TruthMines.Results.RegularClique
