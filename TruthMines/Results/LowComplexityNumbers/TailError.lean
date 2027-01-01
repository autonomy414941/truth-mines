module

public import TruthMines.Results.LowComplexityNumbers.TailStart

/-!
# Recovering the approximation error from a digit suffix

The correction term uses the same initial power as the first digit
of the suffix. This keeps all the coefficients on one ray.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a p : ℕ} {x D : ℝ}

def suffix (a : ℕ) (x : ℝ) (m k : ℕ) := digit a x (m+k)

private theorem corrected (ha : 1 < a) (x : ℝ) (r : ℚ) (m i : ℕ) :
    x - (r:ℝ) -
        (((chunk (a:ℚ)⁻¹ (fun d => (d:ℚ)/a) (suffix a x m) 0 i : ℚ):ℝ) -
          (shadow a x r m:ℝ)) * (((a:ℚ)⁻¹ ^ m : ℚ):ℝ) =
      x - ((pref a x 0:ℝ) + (fractional a x (m+i):ℝ)) := by
  have he : fractional a x (m+i) = fractional a x m + (a:ℚ)⁻¹ ^ m *
      chunk (a:ℚ)⁻¹ (fun d => (d:ℚ)/a) (suffix a x m) 0 i := by
    unfold fractional
    rw [chunk_add]
    simp [suffix,chunk]
  rw [he,Rat.cast_add,← add_assoc,partial_sum ha,tail_eq,shadow]
  push_cast
  simp only [inv_pow]
  field_simp
  ring

variable [Sampling] {T : Type} [Fintype T] {z : T → ℕ → ℚ}
  {t r s : ℕ → ℚ} {i : ℕ → ℕ} {L : ℕ} {R : ℝ}

theorem suffix_error (ha : 1 < a) (hD : 0 < D) (hr : Moderate r)
    (hs : Moderate s) (he : ∀ n, s n = shadow a x (r n) (start a D n))
    (ht : Moderate t) (hR : -(L*log a) < R)
    (hi : ∀ᶠ n in along, L*n ≤ i n ∧
        t n = chunk (a:ℚ)⁻¹ (fun d => (d:ℚ)/a) (suffix a x (start a D n)) 0 (i n)) :
    Small R ((real x - value r) - (value t - value s) * value (firstPower a D)) := by
  have hm := (firstPower_mem ha hD).1.1
  rw [value_def hr,value_def ht,value_def hs,value_def hm,real,RingHom.comp_apply,
    ← map_sub,← map_sub,← map_mul,← map_sub]
  refine ⟨_,-(L*log a),rfl,hR,?_⟩
  filter_upwards [hi] with n hn
  change ‖x - (r n:ℝ) - ((t n:ℝ) - (s n:ℝ)) * (firstPower a D n:ℝ)‖ ≤ _
  rw [hn.2,he,firstPower,corrected ha,norm_sub_rev]
  exact fractional_error ha x (hn.1.trans (Nat.le_add_left _ _))

theorem suffix_written [Fact p.Prime] (ha : 1 < a)
    (hz : ∀ j, Moderate (z j)) (ht : t ∈ shiftedBy (powers (a:ℚ)⁻¹) z) :
    Moderate t ∧ Printed z (primePlace p) (ray (direction p a) 0) (value t) := by
  obtain ⟨c,hc,rfl⟩ := shiftedBy_bands powers_le (fun _ => power_ray (p := p) ha) ht
  have hm (j) := coeff_moderate (band_coeff (hc j))
  have hm' (j) := (hz j).mul (hm j)
  refine ⟨Moderate.sum hm',value ∘ c,fun j => ⟨_,hc j,rfl⟩,?_⟩
  rw [value_sum hm']
  exact Finset.sum_congr rfl fun j _ => (value_mul (hz j) (hm j)).symm

theorem corrected_written [Fact p.Prime] (ha : 1 < a) (hD : 0 < D)
    {d : ℕ → ℚ} (hd : Moderate d) (hs : Moderate s) (hz : ∀ j, Moderate (z j))
    (ht : Printed z (primePlace p) (ray (direction p a) 0) (value t)) :
    Printed (fun j : Option T => d * j.elim s z) (primePlace p) (ray (direction p a) D)
      (value d * ((value t - value s) * value (firstPower a D))) := by
  rw [← mul_assoc,mul_sub]
  let Z : Option T → Limit := fun j => value (d * j.elim s z)
  have ho : InBand (primePlace p) (ray (direction p a) 0) 1 := by
    simpa using InBand.rat (w := primePlace p) (P := ray (direction p a) 0)
      (by simp [ray,line]) 1
  have hm (j : Option T) (hj : Moderate (j.elim s z)) :
      Written (primePlace p) (ray (direction p a) 0) Z (value d * value (j.elim s z)) := by
    rw [← value_mul hd hj]
    simpa only [mul_one] using Written.entry Z j ho
  have h₁ := Written.transform (x := value ∘ z) ht (v := value d)
    (R := ray (direction p a) 0) (fun j => hm (some j) (hz j))
    (fun u v u' v' h h' => ⟨by linarith only [h.1,h'.1],line_add _ _ _ _ _ h.2 h'.2⟩)
  exact (h₁.sub (hm none hs)).mul (firstPower_ray ha hD)
    (fun u v u' v' h h' => ⟨by linarith only [h.1,h'.1],line_add _ _ _ _ _ h.2 h'.2⟩)

end TruthMines.LowComplexityNumbers
