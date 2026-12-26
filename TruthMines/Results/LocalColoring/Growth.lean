module

public import TruthMines.Results.LocalColoring.Exchange
public import TruthMines.Results.LocalColoring.Binomial

/-!
# A center with large balls at all radii

Use the induction hypothesis inside the complement of the maximizing set.
All distances stay in the original graph, so the center obtained there
works for every layer exchange.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.LocalColoring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {W A : Finset V}
    {a r d : ℕ} {b : V → Fin (a+1)} {x : V}

private theorem layer_count (ha : 0 < a) (hl : Local G a r) (h : Largest G W A b)
    {p : ℕ → ℕ} (hp : ∀ j ≤ r, p j ≤ ((W \ A) ∩ ball G x j).card) :
    ∀ j ≤ r, layers a p j ≤ (A ∩ ball G x j).card := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro; exact Nat.zero_le _
  | one => intro; exact Nat.zero_le _
  | more j ih _ =>
    intro hj
    have h₀ : A ∩ ball G x j ⊆ A ∩ ball G x (j+2) :=
      inter_subset_inter_left (ball_mono _ _ (by omega))
    rw [layers, add_comm, ← card_sdiff_add_card_eq_card h₀]
    refine Nat.add_le_add ((gain_le ha).mpr ?_) (ih (by omega))
    exact (Nat.mul_le_mul_left _ (hp j (by omega))).trans (h.two_layers hl x hj)

private theorem subset_growth (ha : 0 < a) (hl : Local G a r)
    (hd : 1 ≤ d) (hw : ¬ Paint G W (d*a)) :
    ∃ x ∈ W, ∀ j ≤ r, profile a d j ≤ (W ∩ ball G x j).card := by
  induction d, hd using Nat.le_induction generalizing W with
  | base =>
    rw [one_mul] at hw
    obtain ⟨T, ht, hc⟩ := critical_subset hw
    obtain ⟨x, hx⟩ := hc.nonempty
    refine ⟨x, ht hx, fun j hj ↦ ?_⟩
    rw [profile]
    apply le_trans _ (card_le_card (inter_subset_inter_right ht))
    exact max_le (hc.linear hl hx hj) (hc.packing hl hx hj (by omega))
  | succ d hd ih =>
    obtain ⟨A, b, h⟩ := exists_largest G W a
    rw [Nat.succ_mul] at hw
    obtain ⟨x, hx, hp⟩ := ih (h.remainder hw)
    refine ⟨x, (mem_sdiff.mp hx).1, fun j hj ↦ ?_⟩
    have he : (W \ A) ∩ ball G x j = (W ∩ ball G x j) \ (A ∩ ball G x j) := by
      ext z
      simp only [mem_sdiff, mem_inter]
      tauto
    have hs : A ∩ ball G x j ⊆ W ∩ ball G x j := inter_subset_inter_right h.sub
    have hn := Nat.add_le_add (hp j hj) (layer_count ha hl h hp j hj)
    rw [he, card_sdiff_add_card_eq_card hs] at hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < d from hd))
    exact hn

theorem growth (ha : 0 < a) (hd : 0 < d) (hl : Local G a r)
    (hχ : ¬ G.Colorable (d*a+1)) :
    ∃ x, ∀ j ≤ r, profile a d j ≤ (ball G x j).card := by
  have hw : ¬ Paint G univ (d*a) := by
    rintro ⟨f, hf⟩
    exact hχ ⟨Coloring.mk f (fun {_ _} e ↦ hf e (mem_univ _) (mem_univ _))⟩
  obtain ⟨x, _, hx⟩ := subset_growth ha hl hd hw
  exact ⟨x, fun j hj ↦ (hx j hj).trans (card_le_card inter_subset_right)⟩

private theorem local_of_balls
    (hl : ∀ x : V, (G.induce {y | G.edist x y ≤ r}).Colorable (a+1)) :
    Local G a r := by
  intro x j hj
  obtain ⟨f⟩ := hl x
  let g (v : V) := if h : G.edist x v ≤ r then f ⟨v, h⟩ else 0
  refine ⟨g, ?_⟩
  intro y z e hy
  have hy' := mem_ball.mp (ball_mono G x hj.le hy)
  have hz' := mem_ball.mp (ball_mono G x hj (step e hy))
  simp only [g, dite_eq_left hy', dite_eq_left hz']
  exact f.valid (induce_adj.mpr e)

/-- Local coloring bound. The radius is measured in G, and a single
vertex realizes the lower bounds simultaneously at every radius. -/
theorem local_growth_proof (ha : 0 < a) (hd : 0 < d)
    (hl : ∀ x : V, (G.induce {y | G.edist x y ≤ r}).Colorable (a+1))
    (hχ : ¬ G.Colorable (d*a+1)) :
    ∃ x, ∀ j ≤ r, profile a d j ≤ (ball G x j).card ∧
      2*(a+1)^(d-1)*j^d ≤ (2*a)^(d-1)*d.factorial*(ball G x j).card ∧
      ∀ t u v w : ℕ, 2*t ≤ j → 0 < v → 0 < w → a*u^2 ≤ (a+1)*(v*w) →
        (d+1)*(u+v) = (t+1)*(u+w) →
        (u+v)^t*(u+w)^d ≤ (t+1)*(d+1)*v^t*w^d*(ball G x j).card := by
  obtain ⟨x, hx⟩ := growth ha hd (local_of_balls hl) hχ
  refine ⟨x, fun j hj ↦ ⟨hx j hj,
    (profile_power ha hd j).trans (Nat.mul_le_mul_left _ (hx j hj)), ?_⟩⟩
  intro t u v w ht hv hw hcost hmode
  exact (profile_ratio ha hd ht hv hw hcost hmode).trans (Nat.mul_le_mul_left _ (hx j hj))

end TruthMines.Results.LocalColoring
