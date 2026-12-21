module

public import TruthMines.Core.NumberTheory.AbcCounting.Triples
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Unimodular cluster bases and placewise endpoint-versus-difference frame selection

For a centre and a finite family `ι` of satellites, we equip the affine coordinates `1, x₀, x₁, …`
with unimodular reflection frames (`frames : Choice ι → (Matrix (Axis ι) (Axis ι) ℤ)ˣ`):
either an independent endpoint choice (`xᵢ` vs `1 - xᵢ`) at each coordinate (`some b`), or the
single difference frame (`none`) fixing `1` and the centre `x₀` while sending every satellite to
`x₀ - xᵢ`.

At infinity, `score_inf` extracts `|ι| * L` from a cluster of logarithmic diameter `exp(-L) / 2`.
At a finite place, `score_fin` shows that switching to `none` when all complementary fractions are
units pays at least one local step whenever any difference is a nonunit, while any nonunit radical
is paid directly by `AdelicPlaceCharges.contribution (rad (y i))`.
-/

@[expose] public noncomputable section

open Real Finset NumberField
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges

namespace TruthMines.Core.NumberTheory.AbcCounting

variable {ι : Type}

/-- An extra coordinate for `1`, then the centre, then the satellites. -/
abbrev Axis (ι : Type) := Option (Option ι)

/-- The extra frame `none` measures differences from the centre. -/
abbrev Choice (ι : Type) := Option (Option ι → Bool)

/-- Indices for `1`, pairs of complementary coordinates, and differences. -/
abbrev Label (ι : Type) := Option (Option ι × Bool) ⊕ ι

def values {K : Type} [Ring K] (x : Option ι → K) : Label ι → K
  | .inl none => 1
  | .inl (some (i, false)) => x i
  | .inl (some (i, true)) => 1 - x i
  | .inr i => x none - x (some i)

def index : Choice ι → Axis ι → Label ι
  | _, none => .inl none
  | some b, some i => .inl (some (i, b i))
  | none, some none => .inl (some (none, false))
  | none, some (some i) => .inr i

def identityFrame : Choice ι := some fun _ => false

lemma values_ne {K : Type} [Field K] {x : Option ι → K}
    (h₀ : ∀ i, x i ≠ 0) (h₁ : ∀ i, x i ≠ 1)
    (hd : ∀ i, x none ≠ x (some i)) (j : Label ι) :
    values x j ≠ 0 := by
  rcases j with (_ | ⟨i, _ | _⟩) | i
  · exact one_ne_zero
  · exact h₀ i
  · exact sub_ne_zero.mpr (h₁ i).symm
  · exact sub_ne_zero.mpr (hd i)

def pivot : Choice ι → Axis ι → Option (Axis ι)
  | _, none => none
  | some b, some i => if b i then some none else none
  | none, some none => none
  | none, some (some _) => some (some none)

private lemma pivot_fixed {b : Choice ι} {i j : Axis ι} (h : pivot b i = some j) :
    pivot b j = none := by
  rcases i with _ | (_ | i) <;> cases b <;> simp [pivot] at h
  · rw [← h.2]; rfl
  · rw [← h]; rfl
  · rw [← h.2]; rfl

section Frames

variable [DecidableEq ι]

def reflection (R : Type) [Ring R] (b : Choice ι) : Matrix (Axis ι) (Axis ι) R :=
  Matrix.of fun i j =>
    match pivot b i with
    | none => if i = j then 1 else 0
    | some k => (if k = j then 1 else 0) - (if i = j then 1 else 0)

private lemma reflection_cast (R : Type) [Ring R] (b : Choice ι) :
    (reflection ℤ b).map (Int.castRingHom R) = reflection R b := by
  ext i j
  cases h : pivot b i <;> simp [reflection, h]

variable [Fintype ι]

private lemma act {R : Type} [Ring R] (b : Choice ι) (v : Axis ι → R) (i : Axis ι) :
    (reflection R b).mulVec v i = (pivot b i).elim (v i) (fun k => v k - v i) := by
  cases h : pivot b i <;>
    simp [Matrix.mulVec, dotProduct, reflection, h, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma involution (b : Choice ι) : reflection ℤ b * reflection ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext i
  rw [act]
  cases h : pivot b i with
  | none => simp [act, h]
  | some j => simp [act, h, pivot_fixed h]

def frames (b : Choice ι) : (Matrix (Axis ι) (Axis ι) ℤ)ˣ :=
  ⟨_, _, involution b, involution b⟩

lemma frames_apply {K : Type} [Field K] (x : Option ι → K) (b : Choice ι) :
    ((frames b).val.map (Int.castRingHom K)).mulVec (values x ∘ index b) =
      values x ∘ index identityFrame := by
  change ((reflection ℤ b).map _).mulVec _ = _
  rw [reflection_cast]
  funext i
  rw [act]
  rcases i with _ | i
  · simp [pivot, index, values, identityFrame]
  cases b with
  | none => cases i <;> simp [pivot, index, values, identityFrame]
  | some b => cases h : b i <;> simp [pivot, h, index, values, identityFrame]

end Frames

/-- Ordinary frame choosing the smaller of `|xᵢ|_v` and `|1 - xᵢ|_v` at each coordinate. -/
def endpoints (x : Option ι → ℚ) (v : Place ℚ) : Choice ι :=
  some fun i => decide (v.abv (1 - x i) ≤ v.abv (x i))

def score [Fintype ι] (x : Option ι → ℚ) (v : Place ℚ) (b : Choice ι) : ℝ :=
  ∑ i : Option ι, -log (v.abv (values x (index b (some i))))

private lemma close_ratio {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L)
    (h : |log x - log y| ≤ exp (-L) / 2) : |x - y| ≤ exp (-L) * y := by
  let t := x / y
  have ht : 0 < t := div_pos hx hy
  rw [← log_div hx.ne' hy.ne', abs_le] at h
  have h₁ := log_le_sub_one_of_pos ht
  have h₂ := one_sub_inv_le_log_of_pos ht
  have h₃ : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  change -_ ≤ log t ∧ log t ≤ _ at h
  have hb : (2 : ℝ)⁻¹ ≤ t⁻¹ := by linarith
  have ht₂ : t ≤ 2 := (inv_le_inv₀ (by norm_num) ht).mp hb
  have he : |t - 1| ≤ exp (-L) := by
    rw [abs_le]
    constructor
    · linarith [exp_pos (-L)]
    have : (1 - t⁻¹) * t ≤ exp (-L) / 2 * t :=
      mul_le_mul_of_nonneg_right (h₂.trans h.2) ht.le
    rw [sub_mul, one_mul, inv_mul_cancel₀ ht.ne'] at this
    nlinarith only [this, mul_le_mul_of_nonneg_left ht₂ (exp_pos (-L)).le]
  have hw := mul_le_mul_of_nonneg_right he hy.le
  rwa [← abs_of_pos hy, ← abs_mul, sub_mul, one_mul, abs_of_pos hy, show t * y = x from
    div_mul_cancel₀ x hy.ne'] at hw

section LocalScores

variable [Fintype ι]

lemma score_star (x : Option ι → ℚ) (v : Place ℚ) :
    score x v none = -log (v.abv (x none)) +
      ∑ i, -log (v.abv (x none - x (some i))) := by
  rw [score, Fintype.sum_option]
  rfl

lemma score_inf {x : Option ι → ℚ} (v : InfinitePlace ℚ)
    (hx : ∀ i, 0 < x i) (ho : ∀ i, x i ≤ 1 - x i)
    (hd : ∀ i, x none ≠ x (some i)) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (x none : ℝ) - log (x (some i) : ℝ)| ≤ exp (-L) / 2) :
    score x (.inf v) (endpoints x (.inf v)) + Fintype.card ι * L ≤
      score x (.inf v) none := by
  have hp (i) : 0 < (x i : ℝ) := by exact_mod_cast hx i
  have hsc : score x (.inf v) (endpoints x (.inf v)) =
      ∑ i, -log (x i : ℝ) := by
    unfold score
    refine sum_congr rfl fun i _ => ?_
    have he : (Place.inf v).abv (x i) = (x i : ℝ) := by
      rw [at_infinity, abs_of_pos (hp i)]
    have hle : (Place.inf v).abv (x i) ≤ (Place.inf v).abv (1 - x i) := by
      rw [he, at_infinity]
      exact le_trans (by exact_mod_cast ho i) (le_abs_self _)
    rw [endpoints, index]
    by_cases h' : (Place.inf v).abv (1 - x i) ≤ (Place.inf v).abv (x i)
    · rw [decide_eq_true h', values, h'.antisymm hle, he]
    · rw [decide_eq_false h', values, he]
  rw [hsc, Fintype.sum_option, score_star, at_infinity, abs_of_pos (hp none), add_assoc]
  apply add_le_add_right
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn : (x none : ℝ) ≠ x (some i) := by exact_mod_cast hd i
  have hm := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hn))
    (close_ratio (hp none) (hp _) hL (h i))
  rw [log_mul (exp_pos _).ne' (hp _).ne', log_exp] at hm
  rw [at_infinity, Rat.cast_sub]
  linarith

private lemma unit_score {x : Option ι → ℚ} {v : FinPlace ℚ}
    (hu : ∀ i, v.abv (x i) = 1 ∧ v.abv (1 - x i) = 1) :
    score x v.place (endpoints x v.place) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  change -log (v.abv _) = 0
  rw [endpoints, index]
  cases decide (v.place.abv (1 - x i) ≤ v.place.abv (x i)) <;>
    simp only [values, (hu i).1, (hu i).2, log_one, neg_zero]

private lemma satellite_step {x : Option ι → ℚ} {v : FinPlace ℚ}
    (hu : ∀ i, v.abv (x i) = 1 ∧ v.abv (1 - x i) = 1)
    (hd : ∀ i, x none ≠ x (some i))
    (h : ¬∀ j, v.abv (values x j) = 1) :
    log v.step ≤ score x v.place none := by
  have hle (i : ι) : v.abv (x none - x (some i)) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans ?_
    simp [(hu none).1, (hu (some i)).1]
  have he : ∃ i, v.abv (x none - x (some i)) < 1 := by
    by_contra! h'
    apply h
    rintro ((_ | ⟨i, _ | _⟩) | i)
    · exact map_one _
    · exact (hu i).1
    · exact (hu i).2
    · exact (hle i).antisymm (h' i)
  obtain ⟨i, hi⟩ := he
  rw [score_star, show v.place.abv = v.abv from rfl, (hu none).1, log_one, neg_zero, zero_add]
  exact (log_step_le v (sub_ne_zero.mpr (hd i)) hi).trans (single_le_sum
    (f := fun j => -log (v.abv (x none - x (some j))))
    (fun j _ => neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (hle j))) (mem_univ i))

/-- The extra difference labels introduce no unpaid finite-place ramification term. -/
lemma score_fin {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) (v : FinPlace ℚ)
    (r : ℝ) (hr : r ≤ log v.step)
    (hzero : (∀ j, v.abv (values (frac ∘ y) j) = 1) → r = 0) :
    ∃ b, score (frac ∘ y) v.place (endpoints (frac ∘ y) v.place) + r ≤
      score (frac ∘ y) v.place b + ∑ i, contribution (rad (y i)) v.place := by
  have nn (i : Option ι) := contribution_nonneg v (rad (y i))
  by_cases hu : ∀ i, v.abv (rad (y i) : ℚ) = 1
  · have hf := fun i => unit_fractions (hy i) v (hu i)
    by_cases hj : ∀ j, v.abv (values (frac ∘ y) j) = 1
    · exact ⟨_, add_le_add le_rfl ((hzero hj).le.trans (sum_nonneg fun i _ => nn i))⟩
    refine ⟨none, ?_⟩
    rw [unit_score (x := frac ∘ y) hf, zero_add]
    exact (hr.trans (satellite_step hf hd hj)).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i))
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  refine ⟨_, add_le_add le_rfl (hr.trans (le_trans ?_ (single_le_sum
    (f := fun j => contribution (rad (y j)) v.place) (fun j _ => nn j) (mem_univ i))))⟩
  rw [contribution_fin]
  exact log_step_le v (Nat.cast_ne_zero.mpr (rad_pos _).ne') ((nat_le v _).lt_of_ne hi)

end LocalScores

end TruthMines.Core.NumberTheory.AbcCounting
