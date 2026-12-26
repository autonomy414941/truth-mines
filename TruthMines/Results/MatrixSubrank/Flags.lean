module

public import TruthMines.Results.MatrixSubrank.Profile

/-! Opposite flags in the space of contracted indices. -/

@[expose] public section

open Finset Module

namespace TruthMines.Results.MatrixSubrank
noncomputable section

variable {n : ℕ} {F R : Type} [Field F] [Fintype R]

def initial (e : Equiv.Perm (Fin n)) (k : ℕ) :=
  univ.filter fun j => (e.symm j).val < k

theorem mem_initial (e : Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :
    j ∈ initial e k ↔ (e.symm j).val < k := by simp [initial]

private theorem initial_succ (e : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    initial e (k+1) = insert (e ⟨k,hk⟩) (initial e k) := by
  ext j
  rw [mem_insert,mem_initial,mem_initial,← Equiv.symm_apply_eq,Fin.ext_iff]
  dsimp
  omega

private theorem initial_card (e : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (initial e k).card = k := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    rw [initial_succ e hk,card_insert_of_notMem,ih (by omega)]
    simp [mem_initial]

variable {A B : R → Matrix (Fin n) (Fin n) F}

/-- Two combinations with disjoint row supports must already have
disjoint coefficient supports. -/
def Separated (A B : R → Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ x y, (∀ j, row A j x = 0 ∨ row B j y = 0) → ∀ i, x i = 0 ∨ y i = 0

theorem Separated.symm (h : Separated A B) : Separated B A :=
  fun x y hxy i => (h y x (fun j => (hxy j).symm) i).symm

theorem Separated.full (h : Separated A B) (e : Equiv.Perm (Fin n)) :
    nullity A (initial e n) = 0 := by
  have he : (rows A (initial e n)).ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hz (j : Fin n) : row A j x = 0 :=
      (mem_kernel _ _ _).mp hx j ((mem_initial _ _ _).mpr (e.symm j).isLt)
    exact (show x = 0 from funext fun i =>
      (h x (fun _ => 1) (fun j => Or.inl (hz j)) i).resolve_right one_ne_zero)
  rw [nullity,he,finrank_bot]

private theorem flag_bound (ha : Mobile A) (h : Separated A B)
    (e : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    2 * (m+1) * Fintype.card R ≤ (∑ k ∈ range (n+1), (used A (initial e k)).card) +
      Fintype.card R + (m+1)*m*n := by
  refine one_flag (d := fun k => nullity A (initial e k)) ?_ ?_ (h.full e) ?_ m hm
  · intro k hk
    simpa only [initial_card e hk.le,initial_succ e hk] using
      support_step ha (initial e k) (e ⟨k,hk⟩)
  · exact (rows A (initial e 0)).ker.finrank_le.trans_eq (finrank_pi F)
  · intro k hk
    simpa only [initial_card e hk,Fintype.card_fin] using nullity_bound A (initial e k)

theorem flag_estimate (ha : Mobile A) (hb : Mobile B) (h : Separated A B) :
    2 * Fintype.card R ≤ n*(n+1) ∧ (0 < n → Even n → 2 * Fintype.card R < n*(n+1)) := by
  classical
  have hsmall := nullity_bound A (initial (Equiv.refl _) n)
  rw [initial_card _ le_rfl,Fintype.card_fin,h.full,add_zero] at hsmall
  apply half_bound hsmall
  refine two_flags (s := fun k => (used A (initial (Equiv.refl _) k)).card)
    (t := fun k => (used B (initial Fin.revPerm k)).card) ?_
    (flag_bound ha h _) (flag_bound hb h.symm _)
  intro k hk
  let S := initial (Equiv.refl (Fin n)) k
  let T := initial (Fin.revPerm (n := n)) (n-k)
  have hc (j : Fin n) : j ∈ S ∨ j ∈ T := by
    rw [mem_initial,mem_initial]
    change j.val < k ∨ j.rev.val < n-k
    rw [Fin.val_rev]
    omega
  have hd : Disjoint (used A S) (used B T) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨x,hx,hxi⟩ := (mem_used A S i).mp hi
    obtain ⟨y,hy,hyi⟩ := (mem_used B T i).mp hi'
    have hz := h x y (fun j => (hc j).imp ((mem_kernel _ _ _).mp hx j)
      ((mem_kernel _ _ _).mp hy j)) i
    exact hyi (hz.resolve_left hxi)
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

end
end TruthMines.Results.MatrixSubrank
