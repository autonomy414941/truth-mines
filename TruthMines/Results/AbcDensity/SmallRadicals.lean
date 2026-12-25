module

public import TruthMines.Results.AbcDensity.Remainders

/-!
# Repetitions whose radical product is at most the height
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {N : ℕ} {u : RawTriple} {X Y z δ σ : ℝ}

def small (X δ : ℝ) :=
  (cube ⌊X⌋₊).filter fun u => (volume (radicals u):ℝ) ≤ X ∧ (volume u:ℝ) ≤ X^(1+δ)

def prod3 (f : ℕ → ℝ) (u : RawTriple) := f u.1 * f u.2.1 * f u.2.2
def reciprocal (n : ℕ) := (n:ℝ)⁻¹

lemma prod3_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ cube N, prod3 f u = (∑ i ∈ Icc 1 N, f i)^3 := by
  simpa only [one_mul,prod3,pow_succ,pow_zero] using cube_sum N 1 f f f

lemma prod3_reciprocal (u : RawTriple) :
    prod3 reciprocal u = (volume u:ℝ)⁻¹ := by
  simp only [prod3,reciprocal,volume,Nat.cast_mul,mul_inv]

lemma prod3_mass (u : RawTriple) (σ : ℝ) :
    prod3 (mass σ) u = 1/((volume (radicals u):ℝ) * (volume u:ℝ)^σ) := by
  simp only [prod3,mass,volume,radicals,Nat.cast_mul,
    one_div_mul_one_div]
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity)]
  congr 1
  ring

lemma prod3_nonneg {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) (u : RawTriple) :
    0 ≤ prod3 f u := mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _)

lemma small_tilt (hx : 0 < X) (hl : 1 < log X) (hz : 0 < z)
    (hs : tilt z (log X) ≤ 1) (hu : u ∈ small X δ) :
    (1:ℝ) ≤ estimate 1 (δ*z) X * prod3 (mass (tilt z (log X))) (repeats u) *
      prod3 reciprocal (rests u) := by
  obtain ⟨hu,hW,hV⟩ := mem_filter.mp hu
  let σ := tilt z (log X)
  have hs₀ : 0 < σ := tilt_pos hz hl
  have hp : (0:ℝ) < volume (radicals u) := Nat.cast_pos.mpr (radicals_pos _)
  have ht := cube_repeat hu
  have hy : (0:ℝ) < volume (repeats u) := Nat.cast_pos.mpr (cube_volume ht.1)
  have hh : (0:ℝ) < volume (rests u) := Nat.cast_pos.mpr (cube_volume ht.2)
  have hR : (0:ℝ) < volume (radicals (repeats u)) := Nat.cast_pos.mpr (radicals_pos _)
  have hv : (volume (repeats u):ℝ)^σ * volume (radicals u) ≤ estimate 1 (δ*z) X := by
    have h := mul_le_mul (rpow_le_rpow (by positivity) hV hs₀.le)
      (rpow_le_rpow hp.le hW (sub_nonneg.mpr hs)) (by positivity) (by positivity)
    rw [← repeat_split u,Nat.cast_mul,mul_rpow hy.le hp.le,mul_assoc,← rpow_add hp,
      show σ + (1-tilt z (log X)) = 1 by unfold σ; ring,rpow_one,
      ← rpow_mul hx.le,← rpow_add hx] at h
    rw [estimate_eq _ _ hx hl,show 1+tilt (δ*z) (log X) =
      (1+δ)*σ + (1-tilt z (log X)) by unfold σ tilt; ring]
    exact h
  rw [← rest_split hu,Nat.cast_mul] at hv
  rw [prod3_mass,prod3_reciprocal,mul_one_div,← div_eq_mul_inv,
    le_div_iff₀ hh,one_mul,le_div_iff₀ (by positivity)]
  convert hv using 1
  unfold σ
  ring

lemma harmonic_cube (hx : 1 ≤ X) :
    ∑ u ∈ cube ⌊X⌋₊, prod3 reciprocal u ≤ (1+log X)^3 := by
  rw [prod3_sum]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
    (harmonic_cutoff hx) _

end TruthMines.Results.AbcDensity
