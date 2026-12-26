module

public import TruthMines.Results.SetRendezvous.SteeringTable

/-!
# Bounding the deficit of the steering table

The three-layer bound is symmetric before any common continuation.
Its rows have sum at least `n-s`, so the same is true of its columns.
The difference between its total and the mass actually present therefore
controls the total amount by which columns fall short of `n`.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.SetRendezvous.Column.Table

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {s t p : ℕ} (T : Table A s)

def weight (x : Q) : ℕ := ∑ y, T.m y x

def deficit (x : Q) : ℕ := Fintype.card Q - T.weight x

def load (v : List α) (z : Q) : ℕ := ∑ x ∈ fiber A v z, T.weight x

/-- A common continuation of length at most `t` can collect at most
`p n / 1000` units of column weight at any single state. -/
def Limited (t p : ℕ) : Prop :=
  ∀ v : List α, v.length ≤ t → ∀ z, 1000 * T.load v z ≤ p * Fintype.card Q

lemma load_bound {h : ℕ} (hh : h ≤ horizon (Fintype.card Q))
    {v : List α} (hv : v.length ≤ h) (z : Q) :
    T.load v z ≤ ∑ y, room A s h (A.eval y v) z := by
  unfold load weight
  rw [sum_comm]
  exact sum_le_sum fun y _ => T.bound h hh v hv y z

lemma initial : T.Limited (horizon (Fintype.card Q)) 3000 := by
  intro v hv z
  have hh := (T.load_bound le_rfl hv z).trans (sum_le_sum fun y _ =>
    room_le A s (horizon (Fintype.card Q)) (A.eval y v) z)
  rw [sum_const, card_univ, smul_eq_mul] at hh
  omega

lemma extend (v u : List α) (z : Q) :
    T.load v z ≤ T.load (v ++ u) (A.eval z u) := by
  apply sum_le_sum_of_subset
  intro x hx
  rw [mem_fiber, A.eval_append, mem_fiber.mp hx]

private lemma entry (y z : Q) : T.m y z ≤ room A s 0 y z := by
  have hh := T.bound 0 (Nat.zero_le _) [] le_rfl y z
  have hnil : fiber A [] z = {z} := by ext q; simp
  simpa only [hnil, sum_singleton, Automaton.eval_nil] using hh

lemma total_deficit (hsync : A.IsSynchronizing) (hn : 300 ≤ Fintype.card Q)
    (hs : 3*s ≤ 2*Fintype.card Q) :
    1000 * (∑ z, T.deficit z) ≤ 41 * (Fintype.card Q * Fintype.card Q) := by
  let n := Fintype.card Q
  have hcol (z : Q) : T.deficit z + T.weight z ≤ (∑ y, room A s 0 y z) + s := by
    have hu : T.weight z ≤ ∑ y, room A s 0 y z := sum_le_sum fun y _ => T.entry y z
    have hl : ∑ y, T.m z y ≤ ∑ y, room A s 0 y z :=
      sum_le_sum fun y _ => (T.entry z y).trans_eq (room_symm A s 0 z y)
    have := T.mass z
    unfold deficit
    omega
  have hsum := sum_le_sum (s := univ) (fun z _ => hcol z)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hsum
  have hw : (∑ z, T.weight z) + n*s = n*n := by
    unfold weight
    rw [sum_comm, show n*s = ∑ _y : Q, s by simp [n], ← sum_add_distrib]
    simp only [T.mass, sum_const, card_univ, smul_eq_mul, n]
  have hl : ∑ z, T.weight z ≤ ∑ z, ∑ y, room A s 0 y z :=
    sum_le_sum fun z _ => sum_le_sum fun y _ => T.entry y z
  have hcap := initial_room hsync hn hs (hw.ge.trans (Nat.add_le_add_right hl _))
  change (∑ z, T.weight z) + Fintype.card Q*s = Fintype.card Q * Fintype.card Q at hw
  omega

/-- Turn any bound on column weight into a bound on ordinary fiber
size, charging its input deficit. -/
lemma count_le (hp : T.Limited t p) {v : List α} (hv : v.length ≤ t) (z : Q) :
    1000 * (#(fiber A v z) * Fintype.card Q) ≤
      p * Fintype.card Q + 1000 * (∑ x ∈ fiber A v z, T.deficit x) := by
  have h : ∑ _x ∈ fiber A v z, Fintype.card Q ≤
      ∑ x ∈ fiber A v z, (T.weight x + T.deficit x) :=
    sum_le_sum fun x _ => by unfold deficit; omega
  rw [sum_const, smul_eq_mul, sum_add_distrib] at h
  have := hp v hv z
  unfold load at this
  omega

end TruthMines.Results.SetRendezvous.Column.Table
