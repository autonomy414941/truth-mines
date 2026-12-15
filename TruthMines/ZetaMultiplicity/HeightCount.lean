module

public import TruthMines.ZetaMultiplicity.Orders
public import TruthMines.ZetaMultiplicity.ZeroCounts
import Mathlib.Tactic.Linarith

/-! # Count nontrivial zeros with both signs of the imaginary part -/

@[expose] public noncomputable section

open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

/-- Count a divisor up to absolute height `x`, with multiplicities. -/
def heightCount (m : ℂ → ℤ) (x : ℝ) : ℝ :=
  ∑ᶠ z, if |z.im| ≤ x then (m z : ℝ) else 0

/-- Count only zeros of multiplicity at least `n`, still with multiplicities. -/
def large (n : ℕ) (m : ℂ → ℤ) (z : ℂ) : ℤ :=
  if (n : ℤ) ≤ m z then m z else 0

theorem height_sum (m : ℂ → ℤ) (x : ℝ) {S : Finset ℂ}
    (h : ∀ z, |z.im| ≤ x → m z ≠ 0 → z ∈ S) :
    heightCount m x = ∑ z ∈ S, if |z.im| ≤ x then (m z : ℝ) else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if |z.im| ≤ x then (m z : ℝ) else 0) ≠ 0 at hz
  by_cases hx : |z.im| ≤ x
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem disk_sum (m : ℂ → ℤ) (x : ℝ) {S : Finset ℂ}
    (h : ∀ z, ‖-1 - z‖ ≤ x → m z ≠ 0 → z ∈ S) :
    diskCount m x = ∑ z ∈ S, if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0) ≠ 0 at hz
  by_cases hx : ‖-1 - z‖ ≤ x
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem height_le_radius (z : ℂ) : |z.im| ≤ ‖-1 - z‖ := by
  simpa using Complex.abs_im_le_norm (-1 - z)

variable (K : Type) [Field K] [NumberField K]

theorem radius_le_height {z : ℂ} (h : multiplicity K z ≠ 0) :
    ‖-1 - z‖ ≤ |z.im| + 2 := by
  have ⟨hl, hu⟩ := mult_strip K h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_neg]
  rw [abs_of_neg (by linarith : -1 - z.re < 0)]
  linarith

def zerosUpTo (x : ℝ) : Finset ℂ :=
  ((mult_finite K (x + 2)).subset
    (show {z : ℂ | |z.im| ≤ x ∧ multiplicity K z ≠ 0} ⊆ _ from
      fun _ h => ⟨(radius_le_height K h.2).trans (by linarith [h.1]), h.2⟩)).toFinset

theorem mem_zerosUpTo (x : ℝ) (z : ℂ) :
    z ∈ zerosUpTo K x ↔ |z.im| ≤ x ∧ multiplicity K z ≠ 0 := Set.Finite.mem_toFinset _

theorem count_bounds (x : ℝ) :
    diskCount (multiplicity K) x ≤ heightCount (multiplicity K) x ∧
    heightCount (multiplicity K) x ≤ diskCount (multiplicity K) (x + 2) := by
  let S := (mult_finite K (x + 2)).toFinset
  have h : ∀ z, ‖-1 - z‖ ≤ x + 2 → multiplicity K z ≠ 0 → z ∈ S :=
    fun z hz hm => (Set.Finite.mem_toFinset _).mpr ⟨hz, hm⟩
  rw [height_sum _ _ (S := S) (fun z hz hm =>
    h z ((radius_le_height K hm).trans (by linarith)) hm),
    disk_sum _ _ h, disk_sum _ _ (S := S) (fun z hz hm => h z (by linarith) hm)]
  constructor <;> apply Finset.sum_le_sum <;> intro z _
  · split
    next ht => rw [ite_eq_left ((height_le_radius z).trans ht)]
    split
    · exact_mod_cast multiplicity_nonneg K z
    · exact le_rfl
  · by_cases hm : multiplicity K z = 0
    · simp [hm]
    split
    next ht => rw [ite_eq_left ((radius_le_height K hm).trans (by linarith))]
    split
    · exact_mod_cast multiplicity_nonneg K z
    · exact le_rfl

end TruthMines.ZetaMultiplicity
