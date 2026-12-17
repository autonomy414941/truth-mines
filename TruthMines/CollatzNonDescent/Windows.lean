module

public import TruthMines.CollatzNonDescent.Separation
public import TruthMines.CollatzNonDescent.Comparison

/-!
# From endpoint collisions to coupled binary trees

A, B and C are three consecutive parity words, of lengths r, b and c.
On a fixed odd-count slice, conditioning a collision in C on its two
A-words determines an integer translation between the two starts.
-/

@[expose] public section

namespace TruthMines.CollatzNonDescent

open Finset Function

def middle (r b n : ℕ) := word b (T^[r] n)
def lastWord (r b c n : ℕ) := word c (T^[r+b] n)

structure Slice (r b c a j : ℕ) (S : Finset ℕ) : Prop where
  small : ∀ x ∈ S, x < 2^(r+b)
  large : ∀ x ∈ S, r+b+c ≤ x
  alive : ∀ x ∈ S, Survives (r+b+c) x
  first : ∀ x ∈ S, count r x = a
  second : ∀ x ∈ S, ones (middle r b x) = j

variable {r b c a j : ℕ} {S : Finset ℕ}

namespace Slice

theorem total (s : Slice r b c a j S) {x : ℕ} (hx : x ∈ S) :
    count (r+b) x = a+j := by
  rw [count_add,s.first _ hx]
  exact congrArg (a + ·) (s.second _ hx)

theorem total_bound (s : Slice r b c a j S) {x : ℕ} (hx : x ∈ S) :
    3^(a+j) * x ≤ 2^(r+b) * T^[r+b] x ∧
    2^(r+b) * T^[r+b] x ≤ 3^(a+j) * (x+(r+b)) := by
  rw [← s.total hx]
  exact affine ((s.alive _ hx).mono (by omega)) ((Nat.le_add_right ..).trans (s.large _ hx))

theorem first_bound (s : Slice r b c a j S) {x : ℕ} (hx : x ∈ S) :
    3^a * x ≤ 2^r * T^[r] x ∧ 2^r * T^[r] x ≤ 3^a * (x+r) := by
  rw [← s.first _ hx]
  exact affine ((s.alive _ hx).mono (by omega)) (by have := s.large _ hx; omega)

private theorem fits (s : Slice r b c a j S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    Fits (r+b) (a+j) (x+y) (T^[r+b] x + T^[r+b] y) := by
  constructor
  · have := s.small _ hx
    have := s.small _ hy
    omega
  · rw [mul_add,mul_add]
    exact Nat.add_le_add (s.total_bound hx).1 (s.total_bound hy).1
  · rw [mul_add,show x+y+2*(r+b) = (x+(r+b))+(y+(r+b)) by omega,mul_add (3^(a+j))]
    exact Nat.add_le_add (s.total_bound hx).2 (s.total_bound hy).2

end Slice

noncomputable def pairs (S : Finset ℕ) (r b c : ℕ) (p : Word r × Word r) :=
  block S (word r) (lastWord r b c) p

variable {p : Word r × Word r} {z z' : ℕ × ℕ}

private theorem firsts (hz : z ∈ pairs S r b c p) (hz' : z' ∈ pairs S r b c p) :
    word r z.1 = word r z'.1 ∧ word r z.2 = word r z'.2 :=
  Prod.mk.inj ((mem_part.mp hz).2.trans (mem_part.mp hz').2.symm)

theorem Slice.translate (s : Slice r b c a j S) (h : Rigid r b c (a+j))
    (hz : z ∈ pairs S r b c p) (hz' : z' ∈ pairs S r b c p) :
    z.1 + z'.2 = z'.1 + z.2 := by
  obtain ⟨⟨hx,hy⟩,he⟩ := mem_edges.mp (mem_part.mp hz).1
  obtain ⟨⟨hx',hy'⟩,he'⟩ := mem_edges.mp (mem_part.mp hz').1
  obtain ⟨ha,hb⟩ := firsts hz hz'
  refine h _ _ _ _ (s.fits hx hy') (s.fits hx' hy)
    ((word_iff.mp ha).add (word_iff.mp hb).symm) ?_
  rw [add_comm (T^[r+b] z'.1)]
  exact (word_iff.mp he).add (word_iff.mp he').symm

theorem Slice.injective (s : Slice r b c a j S) (h : Rigid r b c (a+j))
    (p : Word r × Word r) :
    Set.InjOn (fun z : ℕ × ℕ ↦ middle r b z.1) (pairs S r b c p) := by
  intro z hz z' hz' he
  have hh := s.translate h hz hz'
  have hu := (append_iff (b := b) (firsts hz hz').1).mp he
  have hx := (mem_edges.mp (mem_part.mp hz).1).1.1
  have hx' := (mem_edges.mp (mem_part.mp hz').1).1.1
  have := hu.eq_of_lt_of_lt (s.small _ hx) (s.small _ hx')
  exact Prod.ext this (by omega)

private theorem middle_iff {x y i : ℕ} (ha : word r x = word r y) (hi : i ≤ b) :
    (∀ j : Fin b, j.val < i → middle r b x j = middle r b y j) ↔
    x ≡ y [MOD 2^(r+i)] := by
  rw [← append_iff ha,word_iff,← prefix_iff]
  exact ⟨fun h t ht ↦ h ⟨t,ht.trans_le hi⟩ ht,fun h j hj ↦ h _ hj⟩

private theorem eq_congr {x y u v m : ℕ} (h : x+v = u+y) :
    x ≡ u [MOD m] ↔ y ≡ v [MOD m] := by
  constructor
  · intro hx
    apply Nat.ModEq.add_left_cancel' u
    rw [← h]
    exact hx.add_right _
  · intro hy
    apply Nat.ModEq.add_right_cancel' v
    rw [h]
    exact hy.add_left _

theorem Slice.paired (s : Slice r b c a j S) (h : Rigid r b c (a+j))
    (p : Word r × Word r) :
    Paired (pairs S r b c p) (fun z ↦ middle r b z.1) (fun z ↦ middle r b z.2) := by
  intro z hz z' hz' i hp
  have hh := s.translate h hz hz'
  obtain ⟨ha,hb⟩ := firsts hz hz'
  have ht (k : ℕ) (hk : k ≤ b) :=
    (middle_iff ha hk).trans ((eq_congr hh).trans (middle_iff hb hk).symm)
  have hq := (ht i i.isLt.le).mp hp
  constructor
  · intro he
    refine (ht _ i.isLt).mp ?_ i (Nat.lt_succ_self _)
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with heq|hl
    · rwa [Fin.ext heq]
    exact hp k hl
  · intro he
    refine (ht _ i.isLt).mpr ?_ i (Nat.lt_succ_self _)
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with heq|hl
    · rwa [Fin.ext heq]
    exact hq k hl

end TruthMines.CollatzNonDescent
