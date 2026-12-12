module

public import TruthMines.RamseyMultiplicity.QuadraticOptimum

/-!
# The asymptotic optimum in the uniform quadratic family

The positive count admits a decreasing upper envelope and a lower estimate
from any finite stage. The negative count converges to one. The resulting
interval for the optimal factor has width 10⁻¹².
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Filter Topology

def redEnvelope (n : ℕ) := red n (-d n) + d n

theorem red_diagonal_nonneg (n : ℕ) : 0 ≤ red n (-d n) := by
  by_cases hn : n = 0
  · subst n; simp [red]
  · exact red_nonneg _ _ (by omega)

theorem redEnvelope_anti : Antitone redEnvelope := by
  apply antitone_nat_of_succ_le
  intro n
  have hp := d_pos (n+1)
  have he : 2 * -d (n+1) = -d n := by rw [d_succ]; ring
  have hc : 2^(n+1) * -d (n+1) * -d (n+1) = d (n+1) := by
    rw [mul_neg (2^(n+1)), d_cancel]; ring
  unfold redEnvelope
  rw [red, hc, he]
  have hr := red_unit n _ hp.le (d_mono (Nat.le_succ n))
  have hs : 0 ≤ d (n+1) + d n*d (n+1) := by have := d_pos n; positivity
  linarith [mul_le_mul_of_nonneg_left hr hp.le, mul_nonneg hs (red_diagonal_nonneg n), d_succ n]

noncomputable def redLimit : ℝ := ⨅ n, (redEnvelope n : ℝ)
noncomputable def quadraticLimit : ℝ := (redLimit + 1)/2

theorem envelope_tendsto : Tendsto (fun n => (redEnvelope n : ℝ)) atTop (𝓝 redLimit) := by
  apply tendsto_atTop_ciInf
  · intro m n h
    exact (Rat.cast_le (K := ℝ)).mpr (redEnvelope_anti h)
  · refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    have hp : (0:ℚ) ≤ redEnvelope n := add_nonneg (red_diagonal_nonneg n) (d_pos n).le
    exact Rat.cast_nonneg.mpr hp

theorem d_tendsto : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans (by exact_mod_cast d_pos n)
  · intro a ha
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha (show (1/2:ℝ) < 1 by norm_num)
    refine eventually_atTop.mpr ⟨m, fun n hn => lt_of_le_of_lt ?_ hm⟩
    have hu := (Rat.cast_le (K := ℝ)).mpr (d_mono hn)
    unfold d at *
    push_cast at hu ⊢
    exact hu

theorem red_tendsto : Tendsto (fun n => (red n (-d n) : ℝ)) atTop (𝓝 redLimit) := by
  simpa [redEnvelope] using envelope_tendsto.sub d_tendsto

theorem blue_tendsto : Tendsto (fun n => (blue n (-1) (-d n) : ℝ)) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => (d ((n+1)/2) : ℝ)) atTop (𝓝 0) := by
    apply d_tendsto.comp (f := fun n : ℕ => (n+1)/2)
    exact tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨2*k, fun n hn => by omega⟩
  have he : ∀ᶠ n in atTop, 1 - 4 * (d ((n+1)/2) : ℝ) ≤ (blue n (-1) (-d n) : ℝ) ∧
      (blue n (-1) (-d n) : ℝ) ≤ 1 + 8 * (d ((n+1)/2) : ℝ) := by
    refine eventually_atTop.mpr ⟨6, fun n hn => ?_⟩
    have hc := cost_d n
    have hu := d_mono (show 3 ≤ (n+1)/2 by omega)
    rw [show d 3 = 1/8 by norm_num [d]] at hu
    have hl := blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) (d_pos n).le (by linarith)
    obtain ⟨hb,hp⟩ := blue_product n _ (-1) _ (.inr rfl) (.inr rfl) (d_pos n).le (by linarith)
    have hx : blue n (-1) (-d n) ≤ 2 := by
      linarith [mul_nonneg hb (show 0 ≤ 1/2 - cost n * d n by linarith)]
    have hi : blue n (-1) (-d n) ≤ 1 + 8*d ((n+1)/2) := by
      linarith [mul_le_mul_of_nonneg_left hc.le hb,
        mul_le_mul_of_nonneg_right hx (d_pos ((n+1)/2)).le]
    exact ⟨by exact_mod_cast (show 1-4*d ((n+1)/2) ≤ blue n (-1) (-d n) by linarith),
      by exact_mod_cast hi⟩
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)
  · simpa using h1.sub (hd.const_mul 4)
  · simpa using h1.add (hd.const_mul 8)

theorem optimum_tendsto :
    Tendsto (fun n => (optimum n : ℝ)) atTop (𝓝 quadraticLimit) := by
  apply ((red_tendsto.add blue_tendsto).div_const 2).congr'
  refine eventually_atTop.mpr ⟨7, fun n hn => ?_⟩
  simp [optimum, bestExponent, show ¬ n ≤ 6 by omega, ellipticSum]

/-- Every finite stage gives a certified enclosure for the limit. -/
theorem limit_enclosure (n : ℕ) (hn : 2 ≤ n) :
    (((red n (-d n) / (1 + 2*d n) + 1)/2 : ℚ) : ℝ) ≤ quadraticLimit ∧
    quadraticLimit ≤ (((redEnvelope n + 1)/2 : ℚ) : ℝ) := by
  let a := red n (-d n) / (1 + 2*d n)
  have hp : 0 ≤ a := div_nonneg (red_diagonal_nonneg n) (by have := d_pos n; positivity)
  have hl (m : ℕ) (hm : n ≤ m) : a + 2*a*d m ≤ red m (-d m) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have he : a * (1 + 2*d n) = red n (-d n) :=
        div_mul_cancel₀ _ (by have := d_pos n; positivity)
      linarith
    | succ m hm ih => exact red_propagate m m a hp (by omega) ih
  have ha : (a : ℝ) ≤ redLimit := by
    apply ge_of_tendsto red_tendsto
    refine eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
    exact_mod_cast (show a ≤ red m (-d m) by linarith [hl m hm, mul_nonneg hp (d_pos m).le])
  have hb : redLimit ≤ (redEnvelope n : ℝ) := by
    apply le_of_tendsto envelope_tendsto
    exact eventually_atTop.mpr ⟨n, fun m hm => by exact_mod_cast redEnvelope_anti hm⟩
  change (((a+1)/2 : ℚ) : ℝ) ≤ _ ∧ _
  unfold quadraticLimit
  push_cast
  constructor <;> linarith

theorem quadraticLimit_bounds :
    760438370746/1000000000000 < quadraticLimit ∧
    quadraticLimit < 760438370747/1000000000000 := by
  obtain ⟨hl,hu⟩ := limit_enclosure 42 (by omega)
  have he : (760438370746:ℚ)/1000000000000 <
      (red 42 (-d 42) / (1 + 2*d 42) + 1)/2 ∧
      (redEnvelope 42 + 1)/2 < 760438370747/1000000000000 := by decide +kernel
  have h1 := (Rat.cast_lt (K := ℝ)).mpr he.1
  have h2 := (Rat.cast_lt (K := ℝ)).mpr he.2
  push_cast at h1 h2 hl hu
  exact ⟨h1.trans_le hl, hu.trans_lt h2⟩

end TruthMines.RamseyMultiplicity
