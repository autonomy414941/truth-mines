module

public import TruthMines.Results.SetRendezvous.ColumnDeficit

/-!
# Transporting the layer bounds through a common word

Group the rows by the current location of their distinguished fiber.
A first bound charges the first layer in full and uses the transported
weight estimate on the other two. Once the weight limit drops below
`2n`, integer multiplicities let us charge just the excess above one
against the deficit. We can then use all three layers together.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.SetRendezvous.Column.Table

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {s t p p' : ℕ} {T : Table A s}

private lemma transport {v : List α} {a b d m : ℕ} (hn : 0 < Fintype.card Q)
    (hD : 1000 * (∑ z, T.deficit z) ≤ 41 * (Fintype.card Q * Fintype.card Q))
    (hN : ∀ z, a * (#(fiber A v z) * Fintype.card Q) ≤
      b * Fintype.card Q + 1000 * (∑ x ∈ fiber A v z, T.deficit x))
    (f : Q → ℕ) (hd : ∀ z, f z ≤ d)
    (hm : 1000 * (∑ z, f z) ≤ m * Fintype.card Q) :
    1000 * (a * ∑ y, f (A.eval y v)) ≤ (b*m + 41000*d) * Fintype.card Q := by
  let n := Fintype.card Q
  have he : (∑ y, f (A.eval y v)) = ∑ z, #(fiber A v z) * f z := by
    rw [← sum_fiberwise univ (fun y => A.eval y v) (fun y => f (A.eval y v))]
    refine sum_congr rfl fun z _ => ?_
    change ∑ y ∈ fiber A v z, f (A.eval y v) = _
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => congrArg f (mem_fiber.mp hy)
  have hc (z : Q) : a*n*(#(fiber A v z) * f z) ≤
      b*n*f z + (1000*d)*(∑ x ∈ fiber A v z, T.deficit x) := by
    have hh := Nat.mul_le_mul_right (f z) (hN z)
    have h' := Nat.mul_le_mul_left (1000 * (∑ x ∈ fiber A v z, T.deficit x)) (hd z)
    change a * (_ * n) * _ ≤ (b*n + _) * _ at hh
    linarith only [hh, h']
  have hu := sum_le_sum (s := univ) (fun z _ => hc z)
  rw [← mul_sum, ← he, sum_add_distrib, ← mul_sum, ← mul_sum] at hu
  have hd' : ∑ z, ∑ x ∈ fiber A v z, T.deficit x = ∑ x, T.deficit x :=
    sum_fiberwise univ (fun y => A.eval y v) T.deficit
  rw [hd'] at hu
  apply Nat.le_of_mul_le_mul_right _ hn
  change 1000 * (a * ∑ y, f (A.eval y v)) * n ≤ (b*m + 41000*d)*n*n
  change 1000 * (∑ z, T.deficit z) ≤ 41 * (n*n) at hD
  change 1000 * (∑ z, f z) ≤ m*n at hm
  linarith only [hu, Nat.mul_le_mul_left (b*n) hm, Nat.mul_le_mul_left (1000*d) hD]

private lemma excess {n k E : ℕ} (hlo : 1000 ≤ p) (hhi : p < 2000)
    (h : 1000 * (k*n) ≤ p*n + 1000*E) :
    (2000-p) * (k*n) ≤ (2000-p)*n + 1000*E := by
  by_cases hk : k ≤ 1
  · have := Nat.mul_le_mul_left (2000-p) (Nat.mul_le_mul_right n hk)
    rw [one_mul] at this
    omega
  have he := congrArg (· * n) (Nat.sub_add_cancel hhi.le)
  have ha := congrArg (· * (k*n)) (Nat.sub_add_cancel hhi.le)
  have hy := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (p-1000) (show 2 ≤ k by omega))
  have hz := congrArg (· * n) (Nat.sub_add_cancel hlo)
  have hw := congrArg (· * (k*n)) (Nat.sub_add_cancel hlo)
  linarith only [h, he, ha, hy, hz, hw]

/-- One step of the numerical recurrence. The two alternatives use the
upper layers and integrality respectively. -/
def Step (p p' : ℕ) : Prop :=
  1082000 + 400*p ≤ 1000*p' ∨
    1000 ≤ p ∧ p < 2000 ∧ 1090*(2000-p) + 123000 ≤ p'*(2000-p)

instance (p p' : ℕ) : Decidable (Step p p') := by unfold Step; infer_instance

lemma limited_step (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 300 ≤ Fintype.card Q)
    (hD : 1000 * (∑ z, T.deficit z) ≤ 41 * (Fintype.card Q * Fintype.card Q))
    (ht : t + Fintype.card Q ≤ horizon (Fintype.card Q))
    (hp : T.Limited (t + Fintype.card Q) p) (hstep : Step p p') : T.Limited t p' := by
  intro w hw x
  let n := Fintype.card Q
  let : Nonempty Q := ⟨x⟩
  have hn' : 0 < Fintype.card Q := by omega
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := targets s hsync hn _ ht
  have steer (r : Q) : ∃ v : List α, v.length ≤ t+n ∧ T.load w x ≤
      ∑ i, room A s (t+n) (A.eval i v) r := by
    obtain ⟨u, hu, he⟩ := A.exists_word_le_pred_card hsc x r
    have hh : (w ++ u).length ≤ t + Fintype.card Q := by rw [List.length_append]; omega
    exact ⟨_, hh, (T.extend w u x).trans (by rw [he]; exact T.load_bound ht hh r)⟩
  rcases hstep with hs | ⟨hlo, hhi, hs⟩
  · obtain ⟨v, hv, hl⟩ := steer y
    have hu := transport hn' hD (T.count_le hp hv) (fun q => upper A s (t+n) q y)
      (fun q => upper_le ..) hy
    have h₁ := sum_le_sum (s := univ) fun i _ => layer_le A s (t+n) 1 (A.eval i v) y
    rw [sum_const, card_univ, smul_eq_mul, mul_one] at h₁
    simp only [room, sum_add_distrib] at hl
    have := Nat.mul_le_mul_right (Fintype.card Q) hs
    dsimp [n] at hu hl h₁
    linarith only [hl, hu, h₁, this]
  · obtain ⟨v, hv, hl⟩ := steer z
    have hu := transport hn' hD (fun q => excess hlo hhi (T.count_le hp hv q))
      (fun q => room A s (t+n) q z) (fun q => room_le ..) hz
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hhi)
    linarith only [Nat.mul_le_mul_left (2000-p) hl, hu, Nat.mul_le_mul_right (Fintype.card Q) hs]

end TruthMines.Results.SetRendezvous.Column.Table
