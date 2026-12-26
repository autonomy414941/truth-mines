module

public import TruthMines.Results.IsingGap.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local bias estimates from the averaged toggle bound. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def multiplier (J : Bonds V) (i : V) := spin i * bias J i

variable {J : Bonds V} {W : Weight V}

private theorem product_small (hJ : Ferromagnetic J)
    (hW : Controlled J W) (i : V) {a : ℝ} (ha : |a| = 1) (f : Obs V) :
    mass W ((productAt J i a - 1) * f) ≤ 1 / 16 * mass W f := by
  apply mass_factor_product hW.nonneg
  intro g
  refine le_trans (sum_le_sum ?_) (hW.pair i g)
  intro j _
  rw [localFactor, smul_mul_assoc, mass_scale, abs_mul, ha,
    abs_of_nonneg (hJ.strength_nonneg _ _), one_mul]

/-- Uniform in the cardinality of the graph and in the minimum site weight. -/
theorem multiplier_small (hJ : Ferromagnetic J)
    (hW : Controlled J W) (i : V) (f : Obs V) :
    mass W (multiplier J i * f) ≤ 1 / 10 * mass W f := by
  let P := productAt J i 1 - 1
  let Q := productAt J i (-1) - 1
  let u := multiplier J i * f
  have hp (g : Obs V) : mass W (P * g) ≤ 1 / 16 * mass W g :=
    product_small hJ hW i (by norm_num) _
  have hq (g : Obs V) : mass W (Q * g) ≤ 1 / 16 * mass W g :=
    product_small hJ hW i (by norm_num) _
  have he : (2 : ℝ) • u = (P * f - Q * f) - (P * u + Q * u) := by
    have hh := congrArg (fun z : Obs V => z * f) (product_identity J i)
    unfold P Q u multiplier
    rw [two_smul]
    change (productAt J i 1 + productAt J i (-1)) * (spin i * bias J i) * f =
      (productAt J i 1 - productAt J i (-1)) * f at hh
    rw [eq_sub_iff_add_eq]
    calc
      _ = (productAt J i 1 + productAt J i (-1)) * (spin i * bias J i) * f := by ring
      _ = _ := by rw [hh]; ring
  have hb := mass_sub hW.nonneg (P * f - Q * f) (P * u + Q * u)
  rw [← he, mass_scale, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  change mass W u ≤ _
  linarith [mass_add hW.nonneg (P * u) (Q * u), mass_sub hW.nonneg (P * f) (Q * f),
    hp f, hq f, hp u, hq u, mass_nonneg hW.nonneg f]

theorem square_multiplier (hJ : Ferromagnetic J)
    (hW : Controlled J W) (i : V) (f : Obs V) :
    mass W (bias J i * bias J i * f) ≤ 1 / 100 * mass W f := by
  have he : bias J i * bias J i = multiplier J i * multiplier J i := by
    unfold multiplier
    rw [mul_mul_mul_comm, show spin i * spin i = 1 by ext; simp, one_mul]
  rw [he, mul_assoc]
  linarith [multiplier_small hJ hW i (multiplier J i * f), multiplier_small hJ hW i f]

end TruthMines.Results.IsingGap
