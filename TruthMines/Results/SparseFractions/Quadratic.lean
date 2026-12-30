module

public import TruthMines.Results.SparseFractions.Grid
public import TruthMines.Results.SparseFractions.Pencil
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The two eigenlines of a repeated partial quotient

For the background digit a the positive tail θ satisfies θ(a+θ)=1.
Its second eigenline has slope −(a+θ). In this basis a digit change
of size e is measured in units of √(a²+4).
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

/-- A real embedding and the positive fixed point of the background letter. -/
structure Root (a : ℤ) (K : Type) [Field K] where
  σ : K →+* ℝ
  θ : K
  positive : 1 ≤ a
  eqn : θ * (a + θ) = 1
  pos : 0 < σ θ

variable {a : ℤ}

theorem root_exists (ha : 1 ≤ a) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Root a K) := by
  let r := √((a : ℝ)^2 + 4)
  have he : r^2 = (a : ℝ)^2 + 4 := sq_sqrt (by positivity)
  have hr : (a : ℝ) < r := by
    have hr : 0 ≤ r := sqrt_nonneg _
    by_contra! h
    nlinarith
  let y := (r - a) / 2
  have hy : 0 < y := half_pos (sub_pos.mpr hr)
  have hq : y * ((a : ℝ) + y) = 1 := by
    unfold y
    linear_combination he / 4
  have hy' : IsAlgebraic ℚ y := by
    have h : IsAlgebraic ℚ r := by
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [he]
      exact ((isAlgebraic_intCast a).pow 2).add (by simpa using
        (isAlgebraic_natCast (R := ℚ) (A := ℝ) 4))
    unfold y
    rw [div_eq_mul_inv]
    exact (h.sub (isAlgebraic_intCast a)).mul (IsAlgebraic.inv (by simpa using
      (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)))
  let K := IntermediateField.adjoin ℚ {y}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hy'.isIntegral
  have : NumberField K := NumberField.mk
  let t : K := ⟨y,IntermediateField.subset_adjoin ℚ {y} (Set.mem_singleton y)⟩
  refine ⟨K,inferInstance,inferInstance,⟨K.val.toRingHom,t,ha,?_,hy⟩⟩
  apply K.val.injective
  rw [map_mul,map_add,map_intCast,map_one]
  exact hq

namespace Root

variable {K : Type} [Field K] (r : Root a K)

def leading : K := a + r.θ

def ratio : K := -(r.θ ^ 2)

def gap : K := (a : K) + 2 * r.θ

def change (b : ℤ) : K := ((b : K) - a) / r.gap

theorem norm_eq : r.σ r.θ * ((a : ℝ) + r.σ r.θ) = 1 := by
  simpa using congrArg r.σ r.eqn

theorem lt_one : r.σ r.θ < 1 := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast r.positive
  nlinarith [r.pos,r.norm_eq]

theorem leading_ne : r.leading ≠ 0 :=
  right_ne_zero_of_mul_eq_one r.eqn

theorem gap_pos : 0 < r.σ r.gap := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast r.positive
  rw [gap,map_add,map_intCast,map_mul,map_ofNat]
  linarith [r.pos]

theorem gap_ne : r.gap ≠ 0 := fun h => r.gap_pos.ne' (by rw [h,map_zero])

theorem gap_sq : r.gap ^ 2 = (a : K) ^ 2 + 4 := by
  unfold gap
  linear_combination 4 * r.eqn

private theorem nonsquare (ha : 1 ≤ a) (n : ℤ) : n ^ 2 ≠ a ^ 2 + 4 := by
  intro he
  have h : |n| ^ 2 = a ^ 2 + 4 := by rwa [sq_abs]
  have hl : a < |n| := by
    by_contra! hle
    nlinarith [abs_nonneg n]
  rcases eq_or_lt_of_le ha with he | ha
  · subst a
    rcases le_or_gt |n| 2 with hm | hm <;> nlinarith
  · have := show a + 1 ≤ |n| by omega
    nlinarith

theorem gap_not_int (n : ℤ) : (n : K) ≠ r.gap := by
  intro h
  have he := r.gap_sq
  rw [← h] at he
  have he' := congrArg r.σ he
  simp only [map_pow,map_intCast,map_add,map_ofNat] at he'
  exact nonsquare r.positive n (by exact_mod_cast he')

theorem change_ne_one (b : ℤ) : r.change b ≠ 1 := by
  rw [change,ne_eq,div_eq_iff r.gap_ne,one_mul]
  simpa using r.gap_not_int (b-a)

theorem change_ne_neg_one (b : ℤ) : r.change b ≠ -1 := by
  rw [change,ne_eq,div_eq_iff r.gap_ne,neg_one_mul]
  intro h
  exact r.gap_not_int (a-b) (by rw [Int.cast_sub,← neg_sub (b : K) (a : K),h,neg_neg])

theorem change_inj {b c : ℤ} : r.change b = r.change c ↔ b = c := by
  simp only [change, div_left_inj' r.gap_ne, sub_left_inj]
  exact ⟨fun h => by have := congrArg r.σ h; simpa using this,fun h => h ▸ rfl⟩

theorem change_zero {b : ℤ} : r.change b = 0 ↔ b = a := by
  rw [← r.change_inj (b := b) (c := a)]
  simp [change]

theorem regular {I : Type} {d : I → ℤ}
    (hd : ∀ i j, d i + d j = 2*a → d i = d j) :
    Regular (fun i => r.change (d i)) := by
  refine ⟨fun i => r.change_ne_one _,fun i => r.change_ne_neg_one _,?_⟩
  intro i j h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact he
  rw [r.change_inj]
  apply hd
  rw [change, change, ← neg_div, div_left_inj' r.gap_ne] at he
  have ha := congrArg r.σ he
  simp only [map_sub,map_neg,map_intCast] at ha
  exact_mod_cast (show (d i : ℝ) + d j = 2 * (a : ℝ) by linarith)

end Root

end TruthMines.SparseFractions
