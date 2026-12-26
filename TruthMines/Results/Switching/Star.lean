module

public import TruthMines.Results.Switching.Align
public import TruthMines.Results.Switching.Fit
public import TruthMines.Results.Switching.Lift

/-! For each selected vertex, give it demand two, discard vertices
with higher labels and give the remaining vertices demand one. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

variable {n : ℕ}

def demand (z v : Site n) : ℕ :=
  if v = z then 2 else if label z < label v then 0 else 1

theorem demand_le {z v : Site n} {i : ℕ} (h : i < demand z v) : label v ≤ label z := by
  unfold demand at h
  split_ifs at h with e l
  · rw [e]
  · omega
  · exact le_of_not_gt l

theorem demand_extra {z v : Site n} {i : ℕ} (h : i < demand z v) (hi : i ≠ 0) :
    v = z ∧ i = 1 := by
  unfold demand at h
  split_ifs at h with e <;> first | exact ⟨e,by omega⟩ | omega

def turn (z : Site n) (p : Letter) := (align (first (label z)) (first p)).choose

def placed (f : Guess n) (z v : Site n) : Space := turn z (prediction f z v) (vec v)

theorem at_top (f : Guess n) (z v : Site n) (e : label v = label z) :
    placed f z v = axis 0 := by
  unfold placed vec
  rw [e]
  exact (align _ _).choose_spec.2.1

theorem placed_self (f : Guess n) (z v : Site n) : placed f z v ⬝ᵥ placed f z v = 1 :=
  ((align _ _).choose_spec.1 _ _).trans (self_vec v)

theorem placed_below (f : Guess n) (z v w : Site n)
    (e : (lift f).Adj v w) (hv : label v ≤ label z) (hw : label w ≤ label z) :
    placed f z v ⬝ᵥ placed f z w = 0 := by
  let T := turn z
  have he (p : Letter) : T p (vec v) ⬝ᵥ T p (vec w) = 0 :=
    ((align _ _).choose_spec.1 _ _).trans e.1
  rcases hv.eq_or_lt with a|a
  · have eq : T (prediction f z w) (vec v) = axis 0 := by
      unfold vec
      rw [a]
      exact (align _ _).choose_spec.2.1
    rw [at_top _ _ _ a,← eq]
    exact he _
  rcases hw.eq_or_lt with b|b
  · have eq : T (prediction f z v) (vec w) = axis 0 := by
      unfold vec
      rw [b]
      exact (align _ _).choose_spec.2.1
    rw [at_top _ _ _ b,← eq]
    exact he _
  unfold placed
  rw [below e z a b]
  exact he _

theorem placed_extra (f : Guess n) (z w : Site n) (e : (lift f).Adj z w)
    (hw : label w ≤ label z) :
    rowExtra ⬝ᵥ placed f z w = 0 ∧ placed f z w ⬝ᵥ colExtra = 0 := by
  unfold placed
  rw [(hit e hw).2]
  exact (align (first (label z)) (first (label w))).choose_spec.2.2 e.1

def starFit (f : Guess n) (z : Site n) : Fit (lift f) (demand z) where
  row v i := if i = 0 then placed f z v else rowExtra
  col v i := if i = 0 then placed f z v else colExtra
  diag v i j hi hj := by
    by_cases a : i = 0 <;> by_cases b : j = 0
    · simp [a,b,placed_self]
    · obtain ⟨rfl,rfl⟩ := demand_extra hj b
      simp [a,at_top _ _ _ rfl, colExtra, dotProduct_add]
    · obtain ⟨rfl,rfl⟩ := demand_extra hi a
      simp [b,at_top _ _ _ rfl, rowExtra, add_dotProduct]
    · obtain ⟨-,rfl⟩ := demand_extra hi a
      obtain ⟨-,rfl⟩ := demand_extra hj b
      simp [rowExtra,colExtra, add_dotProduct, dotProduct_add]
  edge v w e i j hi hj := by
    split_ifs with a b b
    · exact placed_below _ _ _ _ e (demand_le hi) (demand_le hj)
    · obtain ⟨rfl,-⟩ := demand_extra hj b
      exact (placed_extra _ _ _ e.symm (demand_le hi)).2
    · obtain ⟨rfl,-⟩ := demand_extra hi a
      exact (placed_extra _ _ _ e (demand_le hj)).1
    · exact False.elim (e.ne ((demand_extra hi a).1.trans (demand_extra hj b).1.symm))

end TruthMines.Results.Switching
