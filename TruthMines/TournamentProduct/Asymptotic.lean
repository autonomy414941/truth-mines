module

public import TruthMines.TournamentProduct.Coloring
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pell approximants and the asymptotic ratio. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.TournamentProduct

namespace Scale

/-- Two steps of the Pell recurrence keep the parity and the side
of approximation fixed. -/
def nextScale (s : Scale) : Scale where
  p := 5*s.p+2*s.q
  q := 2*s.p+s.q
  pos := by have := s.pos; omega
  norm := by nlinarith only [s.norm]
  odd := by have := s.odd; omega

theorem unbounded (n : ℕ) : ∃ s : Scale, n ≤ s.p := by
  induction n with
  | zero => exact ⟨⟨1,0,by decide,by decide,by decide⟩, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨s.nextScale, ?_⟩
    change n+1 ≤ 5*s.p+2*s.q
    have := s.pos
    omega

variable (s : Scale)

theorem rate : 2*((s.p : ℝ)+1) ≤ (2-Real.sqrt 2)*s.R + 3 := by
  have hn : (s.p : ℝ)*s.p = (2*s.p + (s.q : ℝ))*s.q + 1 := by exact_mod_cast s.norm
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have he : Real.sqrt 2 * s.p ≤ (s.p : ℝ) + s.q + 1 := by
    have e : (Real.sqrt 2 * s.p)^2 ≤ ((s.p : ℝ) + s.q + 1)^2 := by
      rw [mul_pow, hs]
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  have hl : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hu : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  unfold R
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu), hl,
    congrArg (· * (s.p : ℝ)) hs]

theorem near (n : ℕ) :
    ∃ j, n ≤ s.order j ∧ s.order j ≤ n + 3 * (s.L * s.R) := by
  let d := s.L*s.R
  have hd : 0 < 2*d := by
    have := s.l_pos
    have := s.r_pos
    unfold d
    positivity
  let i := n/(2*d)
  refine ⟨i+1, ?_⟩
  have he : s.order (i+1) = (2*d)*i + 3*d := by
    unfold order blocks d
    ring
  rw [he]
  have hl : 2*d*i + n%(2*d) = n := Nat.div_add_mod n (2*d)
  have hm := Nat.mod_lt n hd
  change n ≤ 2*d*i+3*d ∧ 2*d*i+3*d ≤ n+3*d
  omega

theorem palette_bound (ε : ℝ) (hε : 0 < ε) (hp : 6 ≤ ε*s.p) (j : ℕ) :
    (s.colors j : ℝ) ≤ (2-Real.sqrt 2+ε/2)*s.order j := by
  have hr : 0 < (s.R : ℝ) := by exact_mod_cast s.r_pos
  have hl : (s.p : ℝ) ≤ s.R := by exact_mod_cast (show s.p ≤ s.R by unfold R; omega)
  have h : 2*((s.p : ℝ)+1) ≤ (2-Real.sqrt 2+ε/2)*s.R := by
    nlinarith only [s.rate, hp, mul_le_mul_of_nonneg_left hl hε.le]
  have eq : (s.R : ℝ) * s.colors j = 2*((s.p : ℝ)+1)*s.order j := by
    exact_mod_cast s.colors_mul j
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [eq]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

end Scale

/-- For every positive error and every sufficiently large n there
are two n-vertex tournaments whose product can be colored with at
most (2 − √2 + ε)n colors. -/
theorem tournament_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (S T : Tournament (Fin n)) (k : ℕ),
      (product S T).Colorable k ∧ (k : ℝ) ≤ (2-Real.sqrt 2+ε)*n := by
  obtain ⟨p,hp⟩ := exists_nat_gt (6 / ε)
  obtain ⟨s,hs⟩ := Scale.unbounded p
  have hp' : 6 ≤ ε*s.p := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact hp.le.trans (by exact_mod_cast hs)
  let a := 2-Real.sqrt 2+ε/2
  have ha : 0 ≤ a := by
    have h : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    unfold a
    linarith
  let d := 3 * (s.L*s.R)
  obtain ⟨N,hN⟩ := exists_nat_gt (a*d / (ε/2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j,hj,hj'⟩ := s.near n
  refine ⟨_, _, _, s.colorable j hj, (s.palette_bound ε hε hp' j).trans ?_⟩
  have h₁ : a*d ≤ (n : ℝ)*(ε/2) := by
    rw [← div_le_iff₀ (by positivity)]
    exact hN.le.trans (by exact_mod_cast hn)
  have h₂ : (s.order j : ℝ) ≤ n + (d : ℝ) := by exact_mod_cast hj'
  exact (mul_le_mul_of_nonneg_left h₂ ha).trans (by unfold a at *; linarith)

end TruthMines.TournamentProduct
