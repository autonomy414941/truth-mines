module

public import TruthMines.PairedTrees.Continuation

/-! The hypothesis only involves the observed words, with hidden states
summed *before* squaring. A normalized vector r carries mass rᵢ wᵢ on port i.
The terminal rule squares its total mass. At the start we set r = w,
giving the actual occurrence frequencies wᵢ². Each recursive step sums over
one more reduced letter. By the transport identity for a matching, the
result is the sum of the squares of the reading probabilities. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

namespace Model
variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable (a : Model A P)

/-- Sum of squared word probabilities, starting with letter `s` and
the specified initial distribution on its ports. -/
def collision : ℕ → (s : Letter T) → (P s.2 → ℝ) → ℝ
  | 0, s, r => (∑ i, r i * a.width s.2 i) ^ 2
  | n + 1, s, r => ∑ u ∈ univ.erase (rev s), collision n u (a.advance s u r)

/-- Finite total collision mass, letter by letter. Exponential decay of
the sums of squared word probabilities more than suffices. -/
def WordDecay : Prop :=
  ∀ s : Letter T, Summable (fun n => a.collision n s (a.width s.2))

theorem cost_bound :
    ∃ C : ℝ, ∀ n : ℕ, ∀ s : Letter T, ∀ r : P s.2 → ℝ, (∀ i, 0 ≤ r i) →
      a.cost n s r ≤ C * a.collision n s r := by
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun p : Σ t, P t => (a.width p.1 p.2 ^ 2)⁻¹)
  let C := max 0 M
  refine ⟨C, ?_⟩
  intro n
  induction n with
  | zero =>
    intro s r hr
    rw [cost_zero, collision]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg
      fun i _ => mul_nonneg (hr i) (a.wide s.2 i).le) (le_max_left 0 M))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : (a.width s.2 i ^ 2)⁻¹ ≤ C := (hM ⟨s.2, i⟩).trans (le_max_right ..)
    rw [mul_pow, mul_left_comm]
    have he := (inv_le_iff_one_le_mul₀ (pow_pos (a.wide s.2 i) 2)).mp hi
    exact le_mul_of_one_le_right (sq_nonneg _) he
  | succ n ih =>
    intro s r hr
    rw [cost_succ, collision, Finset.mul_sum]
    exact sum_le_sum fun u _ => ih _ _ (a.advance_nonneg _ u hr)

omit [Fintype T] [∀ t, Fintype (P t)] in
theorem turn_nonneg (s u : Letter T) (i : P s.2) (j : P u.2) :
    0 ≤ turn a.incidence s u i j := by
  simp only [turn, Matrix.mul_apply, incidence, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  exact sum_nonneg fun x _ => Complex.nonneg_iff.mpr
    ⟨mul_nonneg (a.entry_nonneg ..) (a.entry_nonneg ..), rfl⟩

theorem paths_nonneg (n : ℕ) (s : Letter T) (i j : P s.2) :
    0 ≤ paths a.incidence n s i j := by
  induction n generalizing s with
  | zero =>
    rw [paths, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [paths, Matrix.sum_apply]
    refine sum_nonneg fun u _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply]
    refine sum_nonneg fun k _ => mul_nonneg (sum_nonneg fun l _ =>
      mul_nonneg (a.turn_nonneg s u i l) (ih u l k)) ?_
    have ht := a.turn_nonneg s u j k
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp ht).2.symm]
    exact ht

end Model

namespace Model
variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable (a : Model A P)

/-- A single nonnegative contribution is controlled by the whole
collision cost. No lower bound uniform in the model is required. -/
theorem entry_bound (n : ℕ) (s : Letter T) (i j : P s.2) :
    a.width s.2 i * ‖paths a.incidence n s i j‖ * a.width s.2 j ≤
      a.cost n s (a.width s.2) := by
  have he : ‖paths a.incidence n s i j‖ = (paths a.incidence n s i j).re := by
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp
      (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (a.paths_nonneg n s i j)).2.symm)
    have h := (Complex.nonneg_iff.mp (a.paths_nonneg n s i j)).1
    rw [hr, Complex.ofReal_re] at h
    rw [hr, Complex.norm_of_nonneg h, Complex.ofReal_re]
  simp only [he, cost, Matrix.mul_apply, asRow, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  have hn (k l : P s.2) :
      0 ≤ a.width s.2 k * (paths a.incidence n s k l).re * a.width s.2 l :=
    mul_nonneg (mul_nonneg (a.wide s.2 k).le (Complex.nonneg_iff.mp
      (a.paths_nonneg n s k l)).1) (a.wide s.2 l).le
  exact le_trans (single_le_sum (fun k _ => hn k j) (mem_univ i))
    (single_le_sum (fun l _ => sum_nonneg (fun k _ => hn k l)) (mem_univ j))

theorem WordDecay.decay {a : Model A P} (h : a.WordDecay) : Decay a.incidence := by
  obtain ⟨C, hC⟩ := a.cost_bound
  intro s
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  refine Summable.of_norm_bounded (((h s).mul_left C).div_const
    (a.width s.2 i * a.width s.2 j)) (fun n => ?_)
  rw [le_div_iff₀ (mul_pos (a.wide _ i) (a.wide _ j)), ← mul_assoc, mul_comm _ (a.width s.2 i)]
  exact (a.entry_bound n s i j).trans (hC n s (a.width s.2) fun k => (a.wide _ k).le)

end Model

end TruthMines.PairedTrees
