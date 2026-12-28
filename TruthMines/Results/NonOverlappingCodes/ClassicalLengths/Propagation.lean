/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Start

/-!
# Propagation while one residual mass is substantial

The smaller side pays for its new residual mass with its first
coefficient. On the larger side, use either a large boundary term
or at least three quarters of the earlier weight.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

def smaller (A B : ℕ → ℝ) (i : ℕ) := min (rest A i) (rest B i)

lemma smaller_comm (A B : ℕ → ℝ) : smaller A B = smaller B A := by
  funext i; exact min_comm _ _

lemma smaller_anti (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hij : i ≤ j) :
    smaller A B j ≤ smaller A B i :=
  min_le_min (rest_anti ha hij) (rest_anti hb hij)

private lemma branch (f : Capped h A B (1/2) d) (z : Target r d M)
    (hj : r+2 < j) (hu : j ≤ h)
    (hs : smaller A B (j-1) ≤ 1/100)
    (hl : 5*d ≤ max (rest A (j-1)) (rest B (j-1)))
    (hp : rest B (j-1) < rest A (j-1) → rest A (j-1) < 1/8 → rest A (j-(r+2)) ≤ 1/4)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M)
    (hd : ∀ i, r+2 ≤ i → i < j → smaller A B i ≤ M-W i) :
    smaller A B j ≤ M*rest A (j-1) - A j + credit A W M j := by
  have hh : 1/2 ≤ M := by linarith [z.lower,f.positive]
  have hx := f.rem_nonneg (i := j-1) (by omega)
  have hy := f.flip.rem_nonneg (i := j-1) (by omega)
  have hh' := mul_le_mul_of_nonneg_right hh hx
  rcases le_or_gt (rest A (j-1)) (rest B (j-1)) with hle|hgt
  · have hm := hd (j-1) (by omega) (by omega)
    rw [smaller,min_eq_left hle] at hm
    have hc := credit_one f.left ih (by omega)
    have ht := mul_le_mul f.left_one hm hx (f.left 1)
    refine (min_le_left _ _).trans ?_
    linarith only [hc,ht,hh',prev A (show 1 ≤ j by omega)]
  rw [max_eq_left hgt.le] at hl
  have hs' := hs
  rw [smaller,min_eq_right hgt.le] at hs'
  have hu' := f.available (m := j) (by omega) hu
  have hbase : rest A (j-1)/4 ≤ M*rest A (j-1)-A j := by
    linarith only [hl,hu',f.right j,mul_le_mul_of_nonneg_left hs' hx,hh',hx]
  refine (smaller_anti f.left f.right (by omega : j-1 ≤ j)).trans ?_
  rcases le_or_gt (1/8) (rest A (j-1)) with hbig|hsmall
  · linarith only [hs,hbig,hbase,credit_nonneg f.left ih]
  have hq : 3/4 ≤ ∑ i ∈ Icc 1 (j-(r+2)), A i := by
    have hv := hp hgt hsmall
    unfold rest at hv
    linarith
  have hm : 0 ≤ smaller A B (j-1) := le_min hx hy
  have hc : 3/4 * smaller A B (j-1) ≤ credit A W M j := by
    refine le_trans (mul_le_mul_of_nonneg_right hq hm) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (credit_part f.left ih (by omega))
    intro i hi
    have := mem_Icc.mp hi
    exact mul_le_mul_of_nonneg_left ((smaller_anti f.left f.right
      (by omega : j-i ≤ j-1)).trans (hd _ (by omega) (by omega))) (f.left i)
  have hm' : smaller A B (j-1) ≤ rest A (j-1) := min_le_left _ _
  linarith only [hc,hbase,hm']

namespace Long

variable (p : Long k n r A B W d t)
include p

lemma propagate (z : Target r d M) (hj : r+2 < j) (hu : j ≤ n/2)
    (hl : 5*d ≤ max (rest A (j-1)) (rest B (j-1)))
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M)
    (hd : ∀ i, r+2 ≤ i → i < j → smaller A B i ≤ M-W i) :
    smaller A B j ≤ M-W j := by
  have hs : smaller A B (j-1) ≤ 1/100 :=
    (min_le_left _ _).trans (p.xsmall (by omega))
  apply gaps p.w (by omega) hu
  · refine branch p.f z hj hu hs hl ?_ ih hd
    intro hlt _
    have hj' : 2 ≤ j-(r+2) := by
      by_contra! h
      linarith only [p.ylarge (i := j-1) (by omega) (by omega), hlt,
        p.xsmall (i := j-1) (by omega)]
    refine (rest_anti p.f.left hj').trans ?_
    rw [prev A (by decide : 1 ≤ 2),show 2-1=1 by rfl,rest_one,p.a1,p.a2]
    nlinarith [p.t_lo]
  · rw [smaller_comm] at hd hs ⊢
    rw [max_comm] at hl
    refine branch p.f.flip z hj hu hs hl ?_ ih hd
    intro _ hlt
    linarith only [hlt,p.recent (i := j-(r+2)) (j := j-1) (by omega)
      (by omega) (by omega) (by omega)]

lemma before (z : Target r d M) (hj : 1 ≤ j) (hu : j ≤ n/2)
    (hl : 5*d ≤ max (rest A (j-1)) (rest B (j-1))) :
    W j ≤ M ∧ (r+2 ≤ j → smaller A B j ≤ M-W j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j (r+2) with hlt | hge
    · exact ⟨p.start z hj hlt,by omega⟩
    suffices hd : smaller A B j ≤ M-W j from
      ⟨sub_nonneg.mp ((le_min (p.f.rem_nonneg hu) (p.f.flip.rem_nonneg hu)).trans hd),fun _ => hd⟩
    rcases hge.eq_or_lt with he|ht
    · subst j
      refine (min_le_left _ _).trans ?_
      linarith only [p.start_gap z,p.pos]
    have aux (i : ℕ) (hi : 1 ≤ i) (hij : i < j) :=
      ih i hij hi (by omega) (hl.trans (max_le_max
        (rest_anti p.f.left (by omega)) (rest_anti p.f.right (by omega))))
    exact p.propagate z ht hu hl (fun i hi hij => (aux i hi hij).1)
      (fun i hi hij => (aux i (by omega) hij).2 hi)

end Long

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
