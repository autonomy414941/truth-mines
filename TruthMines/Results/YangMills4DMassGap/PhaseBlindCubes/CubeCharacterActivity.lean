module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Threshold lower bounds for the elementary three-cube character activity

The activity uses the canonical relative SU(2) Wilson coefficients,
one nontrivial spin across the six faces, with the dimension squared.
The coefficient-level formula, not a hypothesis about a continuum
measure, is the input to the finite phase-blind graph obstruction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes

open Finset TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

def cubeCharacterTerm (β : ℝ) (m : ℕ) : ℝ :=
  ((m+2 : ℕ) : ℝ)^2 * normalizedRatio (m+1) β ^ 6

def cubeCharacterActivity (β : ℝ) : ℝ := ∑' m : ℕ, cubeCharacterTerm β m

theorem cubeCharacterActivity_eq_bessel {β : ℝ} (hβ : 0 < β) :
    cubeCharacterActivity β =
      ∑' m : ℕ, ((m+2 : ℕ) : ℝ)^2 *
        (modifiedBesselI (m+2) β / modifiedBesselI 1 β)^6 := by
  unfold cubeCharacterActivity cubeCharacterTerm
  congr 1
  funext m
  rw [normalizedRatio_eq_I _ hβ]

theorem cubeCharacterActivity_eq_wilsonCoeff {β : ℝ} (hβ : 0 ≤ β) :
    cubeCharacterActivity β =
      ∑' m : ℕ, ((m+2 : ℕ) : ℝ)^2 * wilsonNormalizedCoeff (m+1) β ^ 6 := by
  unfold cubeCharacterActivity cubeCharacterTerm
  simp_rw [wilsonNormalizedCoeff_eq_normalizedRatio _ hβ]

private theorem spinCharacter_at_identity (m : ℕ) :
    spinCharacter m (1 : SUN 2) = ((m+1 : ℕ) : ℝ) := by
  have h : halfTrace (1 : SUN 2) = 1 := by
    norm_num [halfTrace, Matrix.trace, Fin.sum_univ_two]
  rw [spinCharacter, h, Polynomial.Chebyshev.U_eval_one]
  push_cast
  rfl

theorem cubeCharacterTerm_nonneg {β : ℝ} (_hβ : 0 ≤ β) (m : ℕ) :
    0 ≤ cubeCharacterTerm β m := by
  unfold cubeCharacterTerm
  positivity

theorem cubeCharacterTerm_summable {β : ℝ} (hβ : 0 ≤ β) :
    Summable (cubeCharacterTerm β) := by
  have hs := (hasSum_wilsonNormalizedCharacterExpansion hβ (1 : SUN 2)).summable
  simp_rw [spinCharacter_at_identity, wilsonNormalizedCoeff_eq_normalizedRatio _ hβ] at hs
  have hs' := (summable_nat_add_iff 1).mpr hs
  refine Summable.of_norm_bounded hs' fun m => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (cubeCharacterTerm_nonneg hβ m)]
  have h0 := normalizedRatio_nonneg (m+1) hβ
  have h1 := normalizedRatio_le_one (m+1) hβ
  have hp : normalizedRatio (m+1) β ^ 6 ≤ normalizedRatio (m+1) β := by
    simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ (6 : ℕ) by decide)
  unfold cubeCharacterTerm
  calc _ ≤ ((m+2 : ℕ) : ℝ)^2 * normalizedRatio (m+1) β :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by push_cast; ring

theorem cubeCharacterActivity_monoOn : MonotoneOn cubeCharacterActivity (Set.Ici 0) := by
  intro a ha b hb hab
  unfold cubeCharacterActivity
  refine (cubeCharacterTerm_summable ha).tsum_le_tsum (fun m => ?_)
    (cubeCharacterTerm_summable hb)
  unfold cubeCharacterTerm
  gcongr
  · exact normalizedRatio_nonneg (m+1) ha
  · exact normalizedRatio_monoOn_nonneg (m+1) ha hb hab

theorem linkThreshold_lt_cubeActivity_at_endpoint :
    (73/5000 : ℝ) < cubeCharacterActivity (1761/1000) := by
  let lo := (normalizedRationalBounds (1761/1000 : ℚ) 8 1).1
  have hlo : (0 : ℚ) ≤ lo := by
    norm_num [lo,normalizedRationalBounds,adjacentRationalBounds,adjacentRationalStep,min_def]
  have hnum : (73/5000 : ℚ) < 4*lo^6 := by
    norm_num [lo,normalizedRationalBounds,adjacentRationalBounds,adjacentRationalStep,min_def]
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hr := (normalizedRatio_mem_rationalBounds
    (x := (1761/1000 : ℚ)) (by norm_num) 8 1).1
  have hr' : (lo : ℝ) ≤ normalizedRatio 1 (1761/1000) := by
    simpa [lo] using hr
  have hh := (cubeCharacterTerm_summable (β := (1761/1000 : ℝ)) (by norm_num)).sum_le_tsum
    ({0} : Finset ℕ) (fun m _ => cubeCharacterTerm_nonneg (by norm_num) m)
  calc
    _ < 4*(lo : ℝ)^6 := by
      have hR : ((73/5000 : ℚ) : ℝ) < ((4*lo^6 : ℚ) : ℝ) := Rat.cast_lt.mpr hnum
      push_cast at hR
      exact hR
    _ ≤ 4 * normalizedRatio 1 (1761/1000)^6 := by gcongr
    _ = ∑ m ∈ ({0} : Finset ℕ), cubeCharacterTerm (1761/1000) m := by
      norm_num [cubeCharacterTerm]
    _ ≤ _ := hh

theorem plaquetteThreshold_lt_cubeActivity_at_endpoint :
    (117/2500 : ℝ) < cubeCharacterActivity (2279/1000) := by
  let l₁ := (normalizedRationalBounds (2279/1000 : ℚ) 8 1).1
  let l₂ := (normalizedRationalBounds (2279/1000 : ℚ) 8 2).1
  have hl₁ : (0 : ℚ) ≤ l₁ := by
    norm_num [l₁,normalizedRationalBounds,adjacentRationalBounds,adjacentRationalStep,min_def]
  have hl₂ : (0 : ℚ) ≤ l₂ := by
    norm_num [l₂,normalizedRationalBounds,adjacentRationalBounds,adjacentRationalStep,min_def]
  have hnum : (117/2500 : ℚ) < 4*l₁^6 + 9*l₂^6 := by
    norm_num [l₁,l₂,normalizedRationalBounds,adjacentRationalBounds,adjacentRationalStep,min_def]
  have hl₁R : (0 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl₁
  have hl₂R : (0 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl₂
  have hr₁ := (normalizedRatio_mem_rationalBounds
    (x := (2279/1000 : ℚ)) (by norm_num) 8 1).1
  have hr₂ := (normalizedRatio_mem_rationalBounds
    (x := (2279/1000 : ℚ)) (by norm_num) 8 2).1
  have hr₁' : (l₁ : ℝ) ≤ normalizedRatio 1 (2279/1000) := by
    simpa [l₁] using hr₁
  have hr₂' : (l₂ : ℝ) ≤ normalizedRatio 2 (2279/1000) := by
    simpa [l₂] using hr₂
  have hh := (cubeCharacterTerm_summable (β := (2279/1000 : ℝ)) (by norm_num)).sum_le_tsum
    ({0,1} : Finset ℕ) (fun m _ => cubeCharacterTerm_nonneg (by norm_num) m)
  calc
    _ < 4*(l₁ : ℝ)^6 + 9*(l₂ : ℝ)^6 := by
      have hR : ((117/2500 : ℚ) : ℝ) < ((4*l₁^6+9*l₂^6 : ℚ) : ℝ) := Rat.cast_lt.mpr hnum
      push_cast at hR
      exact hR
    _ ≤ 4 * normalizedRatio 1 (2279/1000)^6 +
        9 * normalizedRatio 2 (2279/1000)^6 := by gcongr
    _ = ∑ m ∈ ({0,1} : Finset ℕ), cubeCharacterTerm (2279/1000) m := by
      norm_num [cubeCharacterTerm, Finset.sum_insert, Finset.sum_singleton]
    _ ≤ _ := hh

theorem linkThreshold_lt_cubeActivity {β : ℝ} (hβ : (1761/1000 : ℝ) ≤ β) :
    (73/5000 : ℝ) < cubeCharacterActivity β :=
  linkThreshold_lt_cubeActivity_at_endpoint.trans_le
    (cubeCharacterActivity_monoOn (by norm_num) (Set.mem_Ici.mpr (by linarith)) hβ)

theorem plaquetteThreshold_lt_cubeActivity {β : ℝ} (hβ : (2279/1000 : ℝ) ≤ β) :
    (117/2500 : ℝ) < cubeCharacterActivity β :=
  plaquetteThreshold_lt_cubeActivity_at_endpoint.trans_le
    (cubeCharacterActivity_monoOn (by norm_num) (Set.mem_Ici.mpr (by linarith)) hβ)

end TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes
