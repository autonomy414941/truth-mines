module

public import TruthMines.Results.IndependentBases.FiniteBounds
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.SinglePlaceForms

/-!
# The common-divisor inequality

There are (D+1)²−1 coordinates. Each gains the full common
divisor outside the marked set. The one exceptional term is
the logarithm of the upper corner, of order D.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.NumberTheory.Transcendence.CurvePeriods

namespace Grid

variable [Sampling] {v w : Place ℚ} {S : Marks ℚ} {X Y G : ℕ → ℚ} {D : ℕ}

private theorem grid_height (hD : 0 < D) (hx : X ∈ shifts ℚ) (hy : Y ∈ shifts ℚ)
    (ht : TransverseRates v w X Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, projHt (point (D := D) (X n) (Y n)) ≤ B*n := by
  have : Nonempty (Index D) := ⟨origin hD⟩
  let M (i : Square D) := X^i.1.val * Y^i.2.val
  have hm (i : Square D) : M i ∈ coeff ℚ :=
    coeff_mem ((shifts ℚ).mul_mem ((shifts ℚ).pow_mem hx _) ((shifts ℚ).pow_mem hy _))
  have hz (i : Index D) : Moderate (fun n => point (X n) (Y n) i) :=
    coeff_moderate ((coeff ℚ).sub_mem (hm i.val) (hm (corner D)))
  obtain ⟨B,hB,h⟩ := height_sum hz
  refine ⟨B,hB,?_⟩
  filter_upwards [h,(escapes_grid D hx hy ht).eventually_ne] with n hn hne
  exact (projHt_le_heights hne).trans hn

omit [Sampling] in
private theorem outside {x y g : ℚ} {v : Place ℚ} (hv : v ∉ S)
    (hx : Supported S x) (hy : Supported S y)
    (h₁ : v.abv (x-1) ≤ v.abv g) (h₂ : v.abv (y-1) ≤ v.abv g) (i : Index D) :
    v.abv (point x y i) ≤ v.abv g := by
  have hne : v ≠ realPlace := by rintro rfl; exact hv trivial
  obtain ⟨p,hp,rfl⟩ := prime_of_not_real hne
  exact point_close (hx.out _ hv).le (hy.out _ hv).le h₁ h₂ i

theorem grid_bound (hD : 0 < D) (hx : X ∈ shifts ℚ) (hy : Y ∈ shifts ℚ)
    (ht : TransverseRates v w X Y)
    (hs : ∀ n, Supported S (X n)) (hs' : ∀ n, Supported S (Y n))
    (hpos : ∀ᶠ n in along, 1 ≤ (X n:ℝ) ∧ 1 ≤ (Y n:ℝ))
    (hint : ∀ᶠ n in along, ∀ p : ℕ, ∀ [Fact p.Prime],
      (primePlace p).abv (X n) ≤ 1 ∧ (primePlace p).abv (Y n) ≤ 1)
    (hg : ∀ᶠ n in along, ∀ v : Place ℚ, v ∉ S →
      v.abv (X n-1) ≤ v.abv (G n) ∧ v.abv (Y n-1) ≤ v.abv (G n)) :
    ∀ᶠ n in along, Fintype.card (Index D) * (∑ z, vector S (G n) z) ≤
      log (realPlace.abv (monomial (X n) (Y n) (corner D))) + n := by
  let z := infinity S
  have : Nonempty (Index D) := ⟨origin hD⟩
  have hd : 2 ≤ Fintype.card (Index D) := by
    rw [card]
    have := Nat.mul_le_mul (show 2 ≤ D+1 by omega) (show 2 ≤ D+1 by omega)
    omega
  obtain ⟨B,hB,hHt⟩ := grid_height hD hx hy ht
  obtain ⟨σ,hσ⟩ := realize z.val
  let A : Index D → Index D → closureAt z.val.base := pivot (origin hD)
  have hA (i j) : A i j ∈ coeffFieldAt PeriodComplex z.val.base := by
    unfold A pivot
    split <;> split <;> simp
  have he := escapes_grid D hx hy ht
  have h := matrix_log hd he hB hHt z σ hσ A hA
    (pivot_independent _) one_pos
  filter_upwards [h,he.eventually_ne,eventually_all.mpr he.coord,hpos,hint,hg]
    with n hn hne hne' hp hi hg'
  obtain ⟨hf,hh⟩ := hn
  have hu := total_charge hf hD (hs n) (hs' n) (fun p _ => (hi p).1) (fun p _ => (hi p).2)
    hne' (pivot_bound σ hσ hD hp.1 hp.2)
  have hv := projHt_outside_divisor (S := S) (g := G n) hne fun v hv =>
    outside hv (hs n) (hs' n) (hg' v hv).1 (hg' v hv).2
  have hm := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (Fintype.card (Index D)))
  linarith only [hu,hh,hm]

end Grid

end TruthMines.IndependentBases
