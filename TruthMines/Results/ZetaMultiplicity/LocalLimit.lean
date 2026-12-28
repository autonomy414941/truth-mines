module

public import TruthMines.Results.ZetaMultiplicity.PoissonLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A positive test of increasing resolution

The test uses only the ordinate, so the same function can be used
for a signed combination of fields. Its integral against the zero
measure has the correct main term as long as 4^N is small compared
with the logarithm of the height.
-/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

def offset (t : ℝ) (z : ℂ) : ℂ := 1 + ↑(t-z.im) * Complex.I

@[simp] theorem offset_re (t : ℝ) (z : ℂ) : (offset t z).re = 1 := by simp [offset]
@[simp] theorem offset_im (t : ℝ) (z : ℂ) : (offset t z).im = t-z.im := by simp [offset]

def focus (N : ℕ) (t : ℝ) (z : ℂ) : ℝ := fejer N (offset t z)⁻¹

theorem focus_nonneg (N : ℕ) (t : ℝ) (z : ℂ) : 0 ≤ focus N t z :=
  fejer_vertical_nonneg (offset_re t z) N

theorem focus_le (N : ℕ) (t : ℝ) (z : ℂ) : focus N t z ≤ (N : ℝ)^2 :=
  fejer_vertical_upper (offset_re t z) N

theorem focus_tail {M : ℕ} {t : ℝ} {z : ℂ} (h : 4 ≤ M * |t-z.im|) (N : ℕ) :
    M * focus N t z ≤ 4 * ∑ j ∈ range M, focus (j+1) t z :=
  fejer_vertical_tail (offset_re t z) (by rwa [offset_im]) N

structure Slow (N : ℝ → ℕ) : Prop where
  grows : Tendsto N atTop atTop
  small : Tendsto (fun t => (4:ℝ)^(N t) / log t) atTop (𝓝 0)

/-- Smoothed count at the natural normalization for our test. -/
def normalized (m : ℂ → ℤ) (N : ℝ → ℕ) (x : ℝ × ℝ) : ℝ :=
  tested m x.2 (focus (N x.1) x.1) / ((N x.1:ℝ) * log x.1)

variable (K : Type) [Field K] [NumberField K]

theorem focus_error (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 1 ≤ N → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (focus N t) -
        N * tested (multiplicity K) R (poissonTest 2 t)| ≤
          C * 4^N * N + tested (multiplicity K) R (poissonTest 2 t) := by
  obtain ⟨C,hC,h⟩ := tested_jet K
  refine ⟨C,hC,fun t ht N hN => ?_⟩
  have hr : 3/2 ≤ (site 1 t).re := by norm_num
  have hi : 2 ≤ |(site 1 t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
  filter_upwards [h N hN _ hr hi] with R hR
  let f := jetKernel N (site 1 t)
  let g := fun z => focus N t z - N * poissonTest 2 t z
  rw [← tested_mul, ← tested_sub]
  change |tested (multiplicity K) R g| ≤ _
  rw [show tested (multiplicity K) R g = tested (multiplicity K) R f +
        tested (multiplicity K) R (fun z => g z - f z) by rw [tested_sub K R g f, add_sub_cancel]]
  refine (abs_add_le ..).trans (add_le_add hR ?_)
  rw [zeta_tested, zeta_tested]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun z hz => ?_
  have hn := line z ((mem_diskZeros K R z).mp hz).2
  have hs : site 1 t - z = offset t z := by apply Complex.ext <;> simp [hn]
  have hs' : (site 1 t + 2 - z).re = 3 := by norm_num [hn]
  have hu : 0 ≤ (multiplicity K z : ℝ) := by exact_mod_cast multiplicity_nonneg K z
  rw [abs_mul, abs_of_nonneg hu]
  apply mul_le_mul_of_nonneg_left _ hu
  simp only [f,g,jetKernel,focus,hs,sub_sub_sub_cancel_left,poissonTest]
  simpa using
    fejer_shift_error hs' N

theorem focus_limit (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2)
    {N : ℝ → ℕ} (hN : Slow N) :
    Tendsto (normalized (multiplicity K) N) highDisks
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  obtain ⟨C,_,h⟩ := focus_error K line
  let p := fun x : ℝ × ℝ => tested (multiplicity K) x.2 (poissonTest 2 x.1) / log x.1
  have hp := poisson_limit K line
  have hg := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (hN.grows.comp height_top)
  have he := ((hN.small.comp height_top).const_mul C).add (hp.div_atTop hg)
  rw [mul_zero,add_zero] at he
  suffices hh : Tendsto (fun x => normalized (multiplicity K) N x - p x) highDisks (𝓝 0) by
    simpa [p] using hh.add hp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ he
  rw [disks_iff]
  filter_upwards [eventually_ge_atTop (2:ℝ), hN.grows.eventually (eventually_ge_atTop 1)]
    with t ht hn
  filter_upwards [h t ht _ hn] with R hR
  have hu : 0 < (N t : ℝ) := by exact_mod_cast hn
  have hl := log_pos (show 1 < t by linarith)
  simp only [normalized, p, Function.comp_apply]
  convert div_le_div_of_nonneg_right hR (by positivity : 0 ≤ (N t : ℝ) * log t) using 1
  · conv_rhs => rw [← abs_of_pos (mul_pos hu hl), ← abs_div]
    congr 1
    field_simp
  · field_simp

end TruthMines.ZetaMultiplicity
