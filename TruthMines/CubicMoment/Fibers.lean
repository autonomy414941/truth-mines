import TruthMines.CubicMoment.TwoCubes
import TruthMines.UniformSquarefree.Costs

/-! # Coordinate fibers inside a large residue class -/

open Filter Real Finset
open scoped Classical
noncomputable section
namespace CubicMoment

lemma limit_divisors (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2*(X^K)^3 → #n.divisors * 2 ≤ X := by
  let k := 1 + K*3
  have hk : 0 < k := by unfold k; omega
  let δ := (2*(k:ℝ))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,h⟩ := UniformSquarefree.divisor_cost hd
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2*A)^2))] with X hx ha n hn hu
  have hn' : n ≤ X^k := hu.trans (by unfold k; rw [pow_add,pow_one,pow_mul]; gcongr)
  have he : (n:ℝ)^δ ≤ √(X:ℝ) := by
    calc
      _ ≤ ((X:ℝ)^k)^δ := rpow_le_rpow (by positivity) (by exact_mod_cast hn') hd.le
      _ = _ := by
        rw [← rpow_natCast_mul (by positivity),sqrt_eq_rpow]
        congr 1
        unfold δ
        field_simp
  have hx' : 0 ≤ (X:ℝ) := by positivity
  have hs : 2*A ≤ √(X:ℝ) := (le_sqrt (by positivity) hx').mpr ha
  have hb : (#n.divisors : ℝ) * 2 ≤ X := by
    nlinarith [h n hn,sq_sqrt hx',mul_le_mul_of_nonneg_right hs (sqrt_nonneg (X:ℝ)),
      mul_le_mul_of_nonneg_left he hA.le]
  exact_mod_cast hb

variable {B X n : ℕ} {s : Finset Triple}

lemma fibers (hd : ∀ t : ℕ, 0 < t → t ≤ 2*B^3 → #t.divisors * 2 ≤ X)
    (hs : ∀ x ∈ s, Box B x ∧ cubes x = n) (i : J) (t : ℕ) :
    #{x ∈ s | x i = t} ≤ X := by
  let e := Equiv.swap (0:J) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  let u := s.filter fun x => x i = t
  have hp (x) (hx : x ∈ u) : x (e 0) = t := by rw [he]; exact (mem_filter.mp hx).2
  have hb (x) (hx : x ∈ u) := (hs x (mem_filter.mp hx).1).1
  have hg (x) (hx : x ∈ u) : x (e 1)^3+x (e 2)^3 = n-t^3 := by
    have hu : ∑ j, x (e j)^3 = n :=
      (Equiv.sum_comp e (fun j => x j^3)).trans (hs _ (mem_filter.mp hx).1).2
    rw [Fin.sum_univ_three,hp x hx] at hu
    omega
  by_cases h : u.Nonempty
  · obtain ⟨x,hx⟩ := h
    apply (pair_fiber hb hg (fun x hx y hy => (hp x hx).trans (hp y hy).symm)).trans
    apply hd
    · rw [← hg x hx]
      have := (hb x hx (e 1)).1
      positivity
    · rw [← hg x hx,two_mul]
      exact add_le_add (Nat.pow_le_pow_left (hb _ hx _).2 _) (Nat.pow_le_pow_left (hb _ hx _).2 _)
  · change #u ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end CubicMoment
