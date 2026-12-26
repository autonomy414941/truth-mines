module

public import TruthMines.Results.TridiscGrowth.Waves
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An ordered product at each vertex

Store the first row as `(1 + A, B)`. Right multiplication by the matrix
with rows `(1, F)` and `(-conj F, 1)` preserves its squared length up to the
factor `1 + |F|²`. Only the linear term in the upper right entry contributes
new singleton coefficients.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Classical

namespace TruthMines.Results.TridiscGrowth

variable {m t : ℕ} {S T U : Set (Leaf m)} {A B F : Wave m} {b : Axis}

def newA (A B F : Wave m) : Wave m := A ++ scale (-1) (times B (adj F))
def newB (A B F : Wave m) : Wave m := B ++ F ++ times A F

lemma row_identity (u v w : ℂ) :
    ‖u - v * conj w‖ ^ 2 + ‖v + u * w‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma row_update {z : Z} (hz : OnTorus z) (A B F : Wave m) :
    ‖1 + value (newA A B F) z‖ ^ 2 + ‖value (newB A B F) z‖ ^ 2 =
      (‖1 + value A z‖ ^ 2 + ‖value B z‖ ^ 2) * (1 + ‖value F z‖ ^ 2) := by
  rw [← row_identity]
  simp only [newA, newB, value_append, value_scale, value_times hz, value_adj hz]
  rw [show 1 + (value A z + -1 * (value B z * conj (value F z))) =
      (1 + value A z) - value B z * conj (value F z) by ring,
    show value B z + value F z + value A z * value F z =
      value B z + (1 + value A z) * value F z by ring]

lemma Split.newA_support (s : Split b S T U) (hA : Supported S (mixed b) A)
    (hB : Supported S plus B) (hF : Supported T plus F) :
    Supported U (mixed b) (newA A B F) := by
  exact (hA.weaken s.left).append ((s.times_support hB hF.adj).scale _)

lemma Split.newB_support (s : Split b S T U) (hA : Supported S (mixed b) A)
    (hB : Supported S plus B) (hF : Supported T plus F) :
    Supported U plus (newB A B F) := by
  refine ((hB.weaken s.left).append (hF.weaken s.right)).append ?_
  have h := s.times_support hA hF
  have e : (fun a => if b = a then mixed b a else plus a) = plus := by
    funext a
    by_cases hba : b = a <;> simp [hba, mixed, plus]
  rw [e] at h
  exact h

/-- Boundedness is only needed on the torus during multiplication. -/
def Good (S : Set (Leaf m)) (c : ℂ) : Prop :=
  ∃ F : Wave m, Supported S plus F ∧ mass F = c ∧
    ∀ z, OnTorus z → ‖value F z‖ ≤ 1

lemma good_atom {j : Leaf m} (hj : j ∈ S) : Good S 1 := by
  refine ⟨[(atom j, 1)], ?_, ?_, ?_⟩
  · intro p hp
    obtain rfl : p = (atom j, (1 : ℂ)) := List.mem_singleton.mp hp
    exact atom_fits hj
  · simp [mass, show IsAtom (atom j) from ⟨j, rfl⟩]
  · intro z hz
    simp [value, character_norm hz]

def partialRow (S : Set (Leaf m)) (b : Axis) (t k : ℕ) (c : ℂ) : Prop :=
  ∃ A B : Wave m, Supported S (mixed b) A ∧ Supported S plus B ∧
    mass B = k * ((t : ℂ)⁻¹ * c) ∧ ∀ z, OnTorus z →
      ‖1 + value A z‖ ^ 2 + ‖value B z‖ ^ 2 ≤ (1 + ((t : ℝ)⁻¹) ^ 2) ^ k

lemma emptyRow (S : Set (Leaf m)) (b : Axis) (t : ℕ) (c : ℂ) :
    partialRow S b t 0 c := by
  refine ⟨[], [], by simp [Supported], by simp [Supported], by simp [mass], ?_⟩
  intro z _
  simp [value]

lemma partialRow.extend {c : ℂ} {k : ℕ} (h : partialRow S b t k c)
    (s : Split b S T U) (g : Good T c) : partialRow U b t (k + 1) c := by
  obtain ⟨A, B, hA, hB, hmass, hnorm⟩ := h
  obtain ⟨F, hF, hm, hn⟩ := g
  let G := scale (t : ℂ)⁻¹ F
  have hG : Supported T plus G := hF.scale _
  refine ⟨newA A B G, newB A B G, s.newA_support hA hB hG,
    s.newB_support hA hB hG, ?_, ?_⟩
  · rw [newB, mass_append, mass_append, s.times_mass hA hG, hmass]
    simp only [G, mass_scale, hm, Nat.cast_add, Nat.cast_one]
    ring
  · intro z hz
    have hg : ‖value G z‖ ≤ (t : ℝ)⁻¹ := by
      simp only [G, value_scale, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_of_le_one_right (by positivity) (hn z hz)
    rw [row_update hz, pow_succ]
    exact mul_le_mul (hnorm z hz)
      (by gcongr) (by positivity) (pow_nonneg (by positivity) _)

lemma row_cost (ht : 0 < t) :
    (1 + ((t : ℝ)⁻¹) ^ 2) ^ (t ^ 2) ≤ 4 := by
  have he : 1 + (t : ℝ)⁻¹ ^ 2 ≤ Real.exp ((t : ℝ)⁻¹ ^ 2) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have ht' : (t : ℝ) ≠ 0 := by positivity
  refine (pow_le_pow_left₀ (by positivity) he (t ^ 2)).trans ?_
  rw [← Real.exp_nat_mul, Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ht')]
  linarith [Real.exp_one_lt_three]

lemma partialRow.finish {c : ℂ} (ht : 0 < t) (h : partialRow S b t (t ^ 2) c) :
    Good S ((t : ℂ) / 2 * c) := by
  obtain ⟨_, B, _, hB, hmass, hnorm⟩ := h
  refine ⟨scale (1 / 2) B, hB.scale _, ?_, ?_⟩
  · rw [mass_scale, hmass, Nat.cast_pow]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  · intro z hz
    have hb := (hnorm z hz).trans (row_cost ht)
    have hle : ‖value B z‖ ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hb.trans (by norm_num))
    rw [value_scale, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith

end TruthMines.Results.TridiscGrowth
