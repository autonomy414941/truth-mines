module

public import TruthMines.Results.ChainSandglass.Test

/-!
# Splitting the transition between adjacent letters

At a cut l,h=l+1 give all first letters up to l weight one,
and h weight t. Give all second letters above l weight one
and l weight 1−t. The two distributions on the transition
outputs are identical.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {d : ℕ}

namespace Cut

def mix (l h : Letter d) (t : ℝ) (z : Letter d) := (1-t)*delta l z + t*delta h z

def r (l h : Letter d) (t : ℝ) (x : Letter d) :=
  if x ≤ l then 1 else if x = h then t else 0

def s (l : Letter d) (t : ℝ) (y : Letter d) :=
  if l < y then 1 else if y = l then 1-t else 0

def M (l h : Letter d) (t : ℝ) (y z : Letter d) :=
  if l < y then delta y z else if y = l then mix l h t z else 0

def N (l h : Letter d) (t : ℝ) (x z : Letter d) :=
  if x ≤ l then delta x z else if x = h then mix l h t z else 0

variable {l h : Letter d} {t : ℝ}

theorem mix_nonneg (ht : 0 ≤ t) (hu : t ≤ 1) (z : Letter d) : 0 ≤ mix l h t z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (delta_nonneg ..))
    (mul_nonneg ht (delta_nonneg ..))

theorem mix_sum (l h : Letter d) (t : ℝ) : ∑ z, mix l h t z = 1 := by
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum,delta_sum,delta_sum]
  ring

theorem factor (he : h.val = l.val+1) (x y : Letter d) :
    M l h t y (x ⊔ y) * N l h t x (x ⊓ y) = r l h t x * s l t y := by
  have hl : l < h := by change l.val < h.val; rw [he]; exact Nat.lt_succ_self _
  by_cases hx : x ≤ l
  · rcases lt_trichotomy y l with hy|rfl|hy
    · simp [M,s,hy.ne,hy.not_gt]
    · simp [M,N,r,s,mix,delta,hx,hl.ne]
    have hxy := hx.trans hy.le
    simp [M,N,r,s,delta,hx,hy,sup_eq_right.mpr hxy,inf_eq_left.mpr hxy]
  by_cases hx' : x = h
  · subst x
    rcases lt_trichotomy y l with hy|rfl|hy
    · simp [M,s,hy.ne,hy.not_gt]
    · simp [M,N,r,s,mix,delta,hx,hl.ne,hl.ne',sup_eq_left.mpr hl.le,inf_eq_right.mpr hl.le]
    have hxy : h ≤ y := by change h.val ≤ y.val; rw [he]; exact hy
    simp [M,N,r,s,mix,delta,hx,hy,hl.ne',sup_eq_right.mpr hxy,inf_eq_left.mpr hxy]
  simp [N,r,hx,hx']

def test (he : h.val = l.val+1) (ht : 0 ≤ t) (hu : t ≤ 1) : Test d where
  r := r l h t
  s := s l t
  M := M l h t
  N := N l h t
  r_bounds x := by unfold r; split_ifs <;> constructor <;> linarith
  s_bounds y := by unfold s; split_ifs <;> constructor <;> linarith
  m_nn y z := by
    unfold M
    split_ifs
    · exact delta_nonneg ..
    · exact mix_nonneg ht hu _
    exact le_rfl
  n_nn x z := by
    unfold N
    split_ifs
    · exact delta_nonneg ..
    · exact mix_nonneg ht hu _
    exact le_rfl
  m_sum y := by
    unfold M
    by_cases h₁ : l < y
    · simp [h₁,delta_sum]
    by_cases h₂ : y = l <;> simp [h₁,h₂,mix_sum]
  n_sum x := by
    unfold N
    by_cases h₁ : x ≤ l
    · simp [h₁,delta_sum]
    simp only [ite_eq_right h₁]
    by_cases h₂ : x = h <;> simp [h₂,mix_sum]
  factor := factor he

end Cut


end TruthMines.ChainSandglass
