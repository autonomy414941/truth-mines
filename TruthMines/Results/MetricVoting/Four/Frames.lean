module

public import TruthMines.Results.MetricVoting.Four.Packed
public import TruthMines.Results.MetricVoting.Four.Cones
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certifying a linear choice of lottery on a cone

For weights w equal to a nonnegative combination of the four rows of R,
use the same coefficients on the four rows of P and normalize the result.
For a fixed voter order the resulting expression before normalization is
quadratic. It suffices to check ten coefficients, including the diagonals.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four.Packed

open Finset

def turn (R : Mat) : Mat := ![R 3,R 0,R 1,R 2]
def swap (R : Mat) : Mat := ![R 1,R 0,R 2,R 3]
def add (R : Mat) : Mat := ![R 0,fun j => R 0 j + R 1 j,R 2,R 3]
def start : Mat :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]

def leaf (rs : List Rank) (f : C → C) (R P : Mat) : Bool :=
  let check (i j : C) := checkPair (table rs f)
    (pack rs (fun _ => 1)) (pack rs (fun _ => 2^63)) (R i) (R j) (P i) (P j)
  decide (0 < mass (P 0)) && decide (0 < mass (P 1)) &&
  decide (0 < mass (P 2)) && decide (0 < mass (P 3)) &&
  check 0 0 && check 0 1 && check 0 2 && check 0 3 &&
  check 1 1 && check 1 2 && check 1 3 &&
  check 2 2 && check 2 3 && check 3 3

def verified (rs : List Rank) (f : C → C) (t : Tree Mat) : Bool :=
  Tree.check turn swap add (leaf rs f) t start

noncomputable def mix (R : Mat) (θ : C → ℝ) (i : C) : ℝ :=
  ∑ k, θ k * (R k i : ℝ)

/-- Only weights strictly positive on all four names are needed here. -/
def Good (L : ℝ) (rs : List Rank) (f : C → C) (R : Mat) : Prop :=
  ∀ (w θ : C → ℝ), (∀ i, 0 < w i) → (∀ i, 0 ≤ θ i) → w = mix R θ →
    ∃ p : Lottery C, ∀ r ∈ rs, ∑ i, w i * ∑ j, p.prob j * entry L r i (f i) j ≤ 0

variable {L : ℝ} {rs : List Rank} {f : C → C} {R P : Mat}

private theorem from_turn (h : Good L rs f (turn R)) : Good L rs f R := by
  intro w θ hw hθ he
  refine h w ![θ 3,θ 0,θ 1,θ 2] hw ?_ ?_
  · intro i
    fin_cases i <;> apply hθ
  · rw [he]
    ext i
    norm_num [mix,turn,C,Fin.sum_univ_succ]
    ring

private theorem from_swap (h : Good L rs f (swap R)) : Good L rs f R := by
  intro w θ hw hθ he
  refine h w ![θ 1,θ 0,θ 2,θ 3] hw ?_ ?_
  · intro i
    fin_cases i <;> apply hθ
  · rw [he]
    ext i
    norm_num [mix,swap,C,Fin.sum_univ_succ]
    ring

private theorem from_add (hl : Good L rs f (add R)) (hr : Good L rs f (add (swap R))) :
    Good L rs f R := by
  intro w θ hw hθ he
  rcases le_total (θ 1) (θ 0) with h | h
  · refine hl w ![θ 0-θ 1,θ 1,θ 2,θ 3] hw ?_ ?_
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr h
      all_goals apply hθ
    · rw [he]
      ext i
      norm_num [mix,add,C,Fin.sum_univ_succ]
      ring
  · refine hr w ![θ 1-θ 0,θ 0,θ 2,θ 3] hw ?_ ?_
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr h
      all_goals apply hθ
    · rw [he]
      ext i
      norm_num [mix,add,swap,C,Fin.sum_univ_succ]
      ring

private theorem coefficients (hL : (52478:ℝ)/100000 ≤ L) (h : leaf rs f R P = true) :
    (∀ i, 0 < mass (P i)) ∧ ∀ r ∈ rs, ∀ i j,
      value L f r (R i) (P j) + value L f r (R j) (P i) ≤ 0 := by
  simp only [leaf, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h00⟩,h01⟩,h02⟩,h03⟩,h11⟩,h12⟩,h13⟩,h22⟩,h23⟩,h33⟩
  constructor
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  intro r hr i j
  have p00 := pair_sound hL h00 r hr
  have p01 := pair_sound hL h01 r hr
  have p02 := pair_sound hL h02 r hr
  have p03 := pair_sound hL h03 r hr
  have p11 := pair_sound hL h11 r hr
  have p12 := pair_sound hL h12 r hr
  have p13 := pair_sound hL h13 r hr
  have p22 := pair_sound hL h22 r hr
  have p23 := pair_sound hL h23 r hr
  have p33 := pair_sound hL h33 r hr
  fin_cases i <;> fin_cases j <;> first | assumption | rwa [add_comm]

private theorem nonpos (θ : C → ℝ) (hθ : ∀ i, 0 ≤ θ i) (B : C → C → ℝ)
    (hB : ∀ i j, B i j + B j i ≤ 0) : ∑ i, θ i * ∑ j, θ j * B i j ≤ 0 := by
  have h : ∑ i, θ i * ∑ j, θ j * (B i j + B j i) ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hθ i)
      (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hθ j) (hB i j))
  simp only [mul_add,sum_add_distrib,mul_sum] at h
  have e : (∑ i, ∑ j, θ i * (θ j * B j i)) = ∑ i, ∑ j, θ i * (θ j * B i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [e] at h
  simp only [mul_sum]
  linarith

private theorem linear (θ : C → ℝ) (R : Mat) (F : C → ℝ) :
    ∑ i, mix R θ i * F i = ∑ k, θ k * ∑ i, (R k i : ℝ) * F i := by
  simp only [mix, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

private theorem raw_le (θ : C → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (r : Rank) (h : ∀ i j, value L f r (R i) (P j) + value L f r (R j) (P i) ≤ 0) :
    ∑ i, mix R θ i * ∑ j, mix P θ j * entry L r i (f i) j ≤ 0 := by
  have H := nonpos θ hθ (fun i j => value L f r (R i) (P j)) h
  rw [linear]
  apply le_trans _ H
  refine le_of_eq (sum_congr rfl fun k _ => congrArg (θ k * ·) ?_)
  simp only [value,linear θ P,mul_sum]
  conv_lhs =>
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    mul_left_comm _ _ _

private theorem from_leaf (hL : (52478:ℝ)/100000 ≤ L) (h : leaf rs f R P = true) :
    Good L rs f R := by
  obtain ⟨hp,hq⟩ := coefficients hL h
  intro w θ hw hθ he
  have hn (j) : 0 ≤ mix P θ j :=
    sum_nonneg fun k _ => mul_nonneg (hθ _) (Nat.cast_nonneg _)
  let m := ∑ j, mix P θ j
  have hm : 0 < m := by
    have hex : ∃ k, 0 < θ k := by
      by_contra! h
      have hh (k) : θ k = 0 := le_antisymm (h k) (hθ k)
      have := hw 0
      simp [he,mix,hh] at this
    obtain ⟨k,hk⟩ := hex
    have heq : m = ∑ i, θ i * (mass (P i) : ℝ) := by
      simp only [m,mix,mass_eq,Nat.cast_sum,mul_sum]
      rw [sum_comm]
    rw [heq]
    exact sum_pos' (fun i _ => mul_nonneg (hθ i) (Nat.cast_nonneg _))
      ⟨k,mem_univ _,mul_pos hk (Nat.cast_pos.mpr (hp k))⟩
  let p : Lottery C := ⟨fun j => mix P θ j * m⁻¹,
    fun j => mul_nonneg (hn _) (inv_nonneg.mpr hm.le),
    by rw [← sum_mul]; exact mul_inv_cancel₀ hm.ne'⟩
  refine ⟨p,fun r hr => ?_⟩
  have hh := raw_le θ hθ r (hq r hr)
  have heq (j) : p.prob j = m⁻¹ * mix P θ j := mul_comm _ _
  rw [he]
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hm.le) hh)
  simp only [heq,mul_assoc,← mul_sum,mul_left_comm _ m⁻¹]
  exact le_rfl

theorem defense (hL : (52478:ℝ)/100000 ≤ L) (t : Tree Mat)
    (h : verified rs f t = true) (w : C → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ p : Lottery C, ∀ r ∈ rs, ∑ i, w i * ∑ j, p.prob j * entry L r i (f i) j ≤ 0 := by
  have H := Tree.sound turn swap add (leaf rs f) (Good L rs f)
    (fun _ => from_turn) (fun _ => from_swap) (fun _ => from_add)
    (fun _ _ => from_leaf hL) t start h
  refine H w w hw (fun i => (hw i).le) ?_
  ext i
  fin_cases i <;> norm_num [mix,start,C,Fin.sum_univ_succ]

end TruthMines.MetricVoting.Four.Packed
