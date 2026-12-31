module

public import TruthMines.Results.PadicDynamics.Escape
public import TruthMines.Results.PadicDynamics.NoGap

/-!
# Reading an orbit from a fixed table

An entry may describe an ordinary block or the fixed point of a
nonempty return word. In the latter case its coefficient is a difference
of two shifts. We keep this difference together, so its contribution
is the increment over an actual orbit segment in both cases.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Core Core.NumberTheory Arith Cobham Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.Analysis
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  {v w : Place K} {x : A → ℕ → K} {Y p q : ℕ → K}

/-- A linear combination with all contributions exponentially small at `w`. -/
def Covered (w : Place K) (Y : ℕ → K) (x : A → ℕ → K) (p : ℕ → K) : Prop :=
  ∃ c : A → ℕ → K, (∀ a, c a ∈ coeff K) ∧ (∑ a, x a * c a) =ᶠ[along] p ∧
    ∀ a, ExpGap w.abv along (x a * c a) Y

theorem Covered.zero : Covered w Y x 0 := by
  refine ⟨fun _ => 0, fun _ => (coeff K).zero_mem, by simp, fun a => ?_⟩
  rw [mul_zero]
  exact .zero

theorem Covered.extend (h : Covered w Y x p) (a : A) {b : ℕ → K} (hb : b ∈ coeff K)
    (he : x a * b =ᶠ[along] q - p) (hg : ExpGap w.abv along (q - p) Y) :
    Covered w Y x q := by
  obtain ⟨c,hc,hc',h⟩ := h
  let e (i : A) : ℕ → K := if i = a then b else 0
  have he' : (∑ i, x i * e i) = x a * b := by simp [e,mul_ite]
  refine ⟨fun i => c i + e i,fun i => (coeff K).add_mem (hc i) ?_,?_,fun i => ?_⟩
  · unfold e
    split
    · exact hb
    · exact (coeff K).zero_mem
  · simp only [mul_add,Finset.sum_add_distrib,he']
    simpa only [add_sub_cancel] using hc'.add he
  · rw [mul_add]
    refine (h i).add ?_ along_le
    by_cases hi : i = a
    · subst i
      simpa only [e,ite_true] using hg.congr he.symm .rfl
    · simp only [e,ite_eq_right hi,mul_zero]
      exact .zero

variable {r t : ℤ → K} {d : ℕ → ℤ} {y : ℕ → K} {τ i j : ℕ → ℕ}

def Within (τ i : ℕ → ℕ) : Prop :=
  ∃ L : ℕ, ∀ᶠ n in along, τ n ≤ i n ∧ i n ≤ τ n + L*n

def accum (r t : ℤ → K) (d : ℕ → ℤ) (τ i : ℕ → ℕ) (n : ℕ) :=
  part r t d (τ n) (i n - τ n)

def weight (r : ℤ → K) (d : ℕ → ℤ) (τ i : ℕ → ℕ) (n : ℕ) :=
  ratio r d (τ n) (i n - τ n)

theorem Covered.initial : Covered w (y ∘ τ) x (accum r t d τ τ) := by
  have h : accum r t d τ τ = 0 := by ext; simp [accum]
  rw [h]; exact .zero

theorem Within.shift (hi : Within τ i) (h : Orbit v r t d y) :
    weight r d τ i ∈ shifts K := by
  obtain ⟨L,hL⟩ := hi
  exact h.shift (L := L) (m := fun n => i n - τ n)
    (τ := τ) (hL.mono fun _ hn => by omega)

theorem Within.gap (hi : Within τ i) (hy : Large w y τ) (h : Orbit v r t d y) :
    ExpGap w.abv along (accum r t d τ i) (y ∘ τ) := by
  obtain ⟨L,hL⟩ := hi
  exact hy.gap h (L := L) (m := fun n => i n - τ n) (hL.mono fun _ hn => by omega)

omit [NumberField K] in
private theorem increments (r t : ℤ → K) (d : ℕ → ℤ) (hi : Within τ i)
    (hij : ∀ᶠ n in along, i n ≤ j n) :
    ∀ᶠ n in along, accum r t d τ j n - accum r t d τ i n =
      weight r d τ i n * part r t d (i n) (j n - i n) ∧
      weight r d τ j n = weight r d τ i n * ratio r d (i n) (j n - i n) := by
  obtain ⟨_,hL⟩ := hi
  filter_upwards [hL,hij] with n hn hn'
  unfold accum weight
  rw [show j n - τ n = (i n - τ n) + (j n - i n) by omega, part_add,ratio_add,
    Nat.add_sub_of_le hn.1,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem Covered.normal (hp : Covered w (y ∘ τ) x (accum r t d τ i))
    (h : Orbit v r t d y) (hy : Large w y τ) (hi : Within τ i) (hj : Within τ j)
    (a : A) (he : ∀ᶠ n in along, i n ≤ j n ∧ part r t d (i n) (j n - i n) = x a n) :
    Covered w (y ∘ τ) x (accum r t d τ j) := by
  refine hp.extend a (coeff_mem (hi.shift h)) ?_
    ((hj.gap hy h).sub (hi.gap hy h) along_le)
  filter_upwards [he,increments r t d hi (he.mono fun _ h => h.1)] with n hn hu
  rw [Pi.mul_apply,Pi.sub_apply,hu.1,hn.2,mul_comm]

theorem Covered.loop (hp : Covered w (y ∘ τ) x (accum r t d τ i))
    (h : Orbit v r t d y) (hy : Large w y τ) (hi : Within τ i) (hj : Within τ j)
    (a : A) (he : ∀ᶠ n in along, i n ≤ j n ∧
      part r t d (i n) (j n - i n) = (1 - ratio r d (i n) (j n - i n)) * x a n) :
    Covered w (y ∘ τ) x (accum r t d τ j) := by
  refine hp.extend a ((coeff K).sub_mem (coeff_mem (hi.shift h)) (coeff_mem (hj.shift h))) ?_
    ((hj.gap hy h).sub (hi.gap hy h) along_le)
  filter_upwards [he,increments r t d hi (he.mono fun _ h => h.1)] with n hn hu
  rw [Pi.mul_apply,Pi.sub_apply,Pi.sub_apply,hu.1,hu.2,hn.2]
  ring

theorem impossible (h : Orbit v r t d y) (hy : Large w y τ) (hm : Moderate (y ∘ τ))
    (hx : ∀ a, Moderate (x a)) (hp : ∀ L : ℕ, ∃ i : ℕ → ℕ, (∀ᶠ n in along, τ n + L*n ≤ i n) ∧
      Covered w (y ∘ τ) x (accum r t d τ i)) : False := by
  apply no_approximation (v := v) (w := w) hx hm hy.nonzero
  intro W _
  obtain ⟨c,hc,hr⟩ := h.accuracy
  obtain ⟨L,hL⟩ := exists_nat_gt (W / c)
  obtain ⟨i,hi,b,hb,he,hg⟩ := hp L
  refine ⟨b,hb,?_,hg⟩
  filter_upwards [hi,he] with n hn he'
  let m := i n - τ n
  have hl : (L : ℝ) * n ≤ m := by exact_mod_cast (show L*n ≤ m by dsimp [m]; omega)
  have heq : y (τ n) - part r t d (τ n) m = ratio r d (τ n) m * y (τ n + m) :=
    sub_eq_iff_eq_add'.mpr (h.read _ _)
  rw [Pi.sub_apply,he',Function.comp_apply,accum,heq,map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (h.unit _)).trans
    ((hr _ _).trans (exp_le_exp.mpr (neg_le_neg ?_)))
  rw [div_lt_iff₀' hc] at hL
  exact (mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hc.le)

end TruthMines.PadicDynamics
