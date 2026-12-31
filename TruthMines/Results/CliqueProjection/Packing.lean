module

public import TruthMines.Results.CliqueProjection.Decode

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

open RegularClique

variable {a c p h g q b : ℕ}

lemma make_layout (size : h ≤ g * q * b) :
    ∃ e : Layout h g q b, ∀ n : Fin h, ∃ y, e y = some n := by
  obtain ⟨f⟩ : Nonempty (Fin h ↪ Grid g q b) := Function.Embedding.nonempty_of_card_le
    (by simpa [Grid])
  exact ⟨Function.extend f some (fun _ => none), fun n => ⟨f n, f.injective.extend_apply _ _ n⟩⟩

lemma has_box (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) : (boxes a c p h b).Nonempty := by
  refine ⟨fun _ => true, ⟨0, ha⟩, ⟨0, hc⟩, ⟨0, hp⟩, fun _ => false, fun _ => none, ?_⟩
  simp

lemma one_box (e : Layout h g q b) (u : Row a p g) (v : Column c q g b) :
    Literal (boxes a c p h b) (fun x => matchBlock e x u v) := by
  refine ⟨fun x => decide (matchBlock e x u v), ?_, id, fun _ => decide_eq_true_iff⟩
  exact ⟨u.2.1, v.2.1, u.2.2, v.2.2 u.1.2, fun l => e ((u.1.2, v.1), l),
    fun x => decide_eq_true_iff⟩

lemma boxes_grid (e : Layout h g q b) (hi : (boxes a c p h b).Nonempty) :
    Signed (boxes a c p h b) (arrayGraph e) := by
  rintro (u|u) (v|v)
  · exact Literal.fixed hi (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ (u.1.1 = v.1.1 ↔ u.2.2 = v.2.2))
  · exact one_box e u v
  · exact one_box e v u
  · exact Literal.fixed hi (u.1 ≠ v.1 ∧ u.2.1 = v.2.1)

lemma node_count :
    Fintype.card (Node a c p g q b) = 2 * g * a * p + q * c * 2 ^ (g * b) := by
  simp only [Node, Row, Column, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  rw [mul_comm b g]
  ring

lemma packed : Claim.packing := by
  intro a c p h g q b M k ha hc hp _ hg hq _ cap hk hm
  obtain ⟨e, cover⟩ := make_layout cap
  have hi : (boxes a c p h b).Nonempty := has_box ha hc hp
  let z := k - (2 * g + q + 2)
  let u := 2 * g * a * p + q * c * 2 ^ (g * b) + z + 2
  let r := M - u
  have hu : u ≤ M := hm
  let F := fun x : Table a c p h => block (block (arrayGraph e x)
    (⊤ : SimpleGraph (Fin z)) True) (⊥ : SimpleGraph (Fin r)) False
  have sz : Fintype.card ((Node a c p g q b ⊕ Fin z) ⊕ Fin r) + 2 = M := by
    rw [Fintype.card_sum, Fintype.card_sum, node_count, Fintype.card_fin, Fintype.card_fin]
    dsimp only [u, r] at *
    omega
  have sf : Signed _ F := block_signed hi (block_signed hi (boxes_grid e hi) _ _) _ _
  obtain ⟨H, hH, good⟩ := upgrade hi sf M sz
  refine ⟨H, hH, fun x => ⟨(good x).1, ?_⟩⟩
  let n := 2 * g + q + z
  have hn : 3 ≤ n := by unfold n; omega
  have he : k = n + 2 := by unfold n z; omega
  rw [he, (good x).2 n hn]
  have iso : (⊥ : SimpleGraph (Fin r)).CliqueFree n := cliqueFree_bot (by omega)
  refine (disjoint_free _ _ (by omega) iso).trans ?_
  have j := join_free (arrayGraph e x) (Fin z) (2 * g + q)
  rw [Fintype.card_fin] at j
  exact j.trans (detects e hg hq cover x)


lemma literal_grid {V : Type} (hi : (bits a c p h).Nonempty)
    {F : Table a c p h → SimpleGraph V} (hs : Signed (boxes a c p h 1) F) :
    Signed (bits a c p h) F := by
  intro v w
  obtain ⟨f, ⟨i, j, s, z, e, hf⟩, op, ho⟩ := hs v w
  have eq (x : Table a c p h) :
      f x = decide ((e 0).elim false (fun n => x (i,j,s,n)) = z 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [hf, decide_eq_true_iff]
    exact ⟨fun t => t 0, fun t l => by rw [Subsingleton.elim l 0]; exact t⟩
  cases he : e 0 with
  | none =>
    obtain ⟨g, hg⟩ := hi
    refine ⟨g, hg, fun _ => op (decide (false = z 0)), fun x => ?_⟩
    simpa only [eq x, he, Option.elim_none] using ho x
  | some n =>
    refine ⟨_, ⟨(i,j,s,n), rfl⟩, fun t => op (decide (t = z 0)), fun x => ?_⟩
    simpa only [eq x, he, Option.elim_some] using ho x

lemma to_circuit : Claim.transfer := by
  intro a c p h g q M k s ha hc hp hh hg hq cap hk hm circ
  obtain ⟨F, hs, good⟩ := packed a c p h g q 1 M k ha hc hp hh hg hq (by decide)
    (by simpa) hk (by simpa)
  have hi := bits_nonempty ha hc hp hh
  exact through hi (literal_grid hi hs) (R := fun G => G.IsRegularOfDegree (2 * M))
    (T := fun G => ¬G.CliqueFree k) (fun x => (good x).1)
    (fun x => not_not.trans (good x).2) circ

end TruthMines.Results.CliqueProjection
