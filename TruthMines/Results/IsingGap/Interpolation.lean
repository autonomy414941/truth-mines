module

public import TruthMines.Results.IsingGap.BondChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Variational interpolation in a single coupling. Compare the
quasiconcavity argument of Y. Soga, Physics Commons PC-651, issue 104.
Here we keep the conditional predictors fixed while tilting the mass. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Excess over a proposed gap r, using the update predictors from K. -/
def excess (J K : Bonds V) (r : ℝ) (f : Obs V) :=
  (∑ k, pairing J (residual K k f) (residual K k f)) - r * pairing J f f

def tilt (J K : Bonds V) (i j : V) (r : ℝ) (f : Obs V) :=
  (∑ k, pairing J (bond i j * residual K k f) (residual K k f)) -
    r * pairing J (bond i j * f) f

theorem excess_change (J K : Bonds V) (i j : V) (r t : ℝ) (f : Obs V) :
    excess (strengthen J i j t) K r f =
    Real.cosh t * (excess J K r f + Real.tanh t * tilt J K i j r f) := by
  simp only [excess, tilt, pairing_strengthen]
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  ring

variable [Nonempty V] {J K : Bonds V} {i j : V} {s t r : ℝ} {f : Obs V}

theorem excess_nonneg (hJ : Ferromagnetic J) (hK : Ferromagnetic K)
    (hr : r ≤ gap J) (hf : Antisymmetric f) : 0 ≤ excess J K r f := by
  have hh := (poincare J).2 _ (hf.centered J)
  rw [generator_pair hJ] at hh
  apply sub_nonneg.mpr
  refine ((mul_le_mul_of_nonneg_right hr (pairing_nonneg J f)).trans hh).trans (sum_le_sum ?_)
  intro k _
  exact projection_minimal hJ k f _ (update_flip hK k f)

omit [Nonempty V] in
theorem excess_gap (hJ : Ferromagnetic J) (hf : Slow J f) (r : ℝ) :
    excess J J r f = (gap J - r) * pairing J f f := by
  rw [excess, ← generator_pair hJ, hf.energy, sub_mul]

theorem bond_interpolation (hJ : Ferromagnetic J) (hne : i ≠ j) (hs : 0 ≤ s)
    (hst : s ≤ t) (h0 : r ≤ gap J) (ht : r ≤ gap (strengthen J i j t)) :
    r ≤ gap (strengthen J i j s) := by
  let K := strengthen J i j s
  have hK : Ferromagnetic K := hJ.strengthen hne hs
  obtain ⟨f, hf⟩ := slow_exists hK
  have hA := excess_nonneg hJ hK h0 hf.odd
  have hB := excess_nonneg (hJ.strengthen hne (hs.trans hst)) hK ht hf.odd
  rw [excess_change] at hB
  have hC : 0 ≤ excess J K r f + Real.tanh s * tilt J K i j r f := by
    rcases le_total 0 (tilt J K i j r f) with hu | hu
    · exact add_nonneg hA (mul_nonneg (tanh_nonneg hs) hu)
    · exact (nonneg_of_mul_nonneg_right hB (Real.cosh_pos t)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonpos_right (tanh_le hst) hu))
  have he := mul_nonneg (Real.cosh_pos s).le hC
  rw [← excess_change, excess_gap hK hf] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (pairing_pos K hf.nonzero))


/-- Quantitative version using the same two endpoint tests. -/
theorem bond_drop (hJ : Ferromagnetic J) (hne : i ≠ j) (hs : 0 ≤ s)
    (hst : s ≤ t) (h0 : r ≤ gap J) (ht : r ≤ gap (strengthen J i j t)) :
    (Real.tanh t - Real.tanh s) * (gap J - r) ≤
      2 * Real.tanh t * (gap (strengthen J i j s) - r) := by
  let K := strengthen J i j s
  have hK : Ferromagnetic K := hJ.strengthen hne hs
  obtain ⟨f, hf⟩ := slow_exists hK
  have hc : 0 ≤ gap K - r := sub_nonneg.mpr (bond_interpolation hJ hne hs hst h0 ht)
  have hA : (gap J - r) * pairing J f f ≤ excess J K r f := by
    have hh := excess_nonneg hJ hK le_rfl hf.odd
    unfold excess at hh ⊢
    linarith
  have hB := excess_nonneg (hJ.strengthen hne (hs.trans hst)) hK ht hf.odd
  rw [excess_change] at hB
  have he : Real.cosh s * ((Real.tanh t - Real.tanh s) * ((gap J - r) * pairing J f f)) ≤
      Real.tanh t * excess K K r f := by
    unfold K
    rw [excess_change, mul_left_comm (Real.tanh t)]
    apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos s).le
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (tanh_le hst)),
      mul_nonneg (tanh_nonneg hs) (nonneg_of_mul_nonneg_right hB (Real.cosh_pos t))]
  rw [excess_gap hK hf] at he
  have hp := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pairing_growth J i j f hs) hc) (tanh_nonneg (hs.trans hst))
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.cosh_pos s) (pairing_pos J hf.nonzero))).mp
  change _ ≤ _ * (2 * _ * (gap K - r))
  linarith

end TruthMines.Results.IsingGap
