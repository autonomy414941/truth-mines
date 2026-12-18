import TruthMines.AbcSpectrum.PrimeSupply
import TruthMines.AbcSpectrum.Window

/-!
# A uniform count with a free logarithmic budget

Here `X` bounds the prime support in the multiplicative relation. It
can be chosen independently at each sufficiently large real value.
-/

open Filter Real CrossPacking TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology Classical

noncomputable section

namespace AbcSpectrum

/-- The height coefficient of the spherical test after optimizing the scale. -/
def coefficient : ℝ := 0.85172 * exp (-0.89510)

lemma coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem number_atTop : Tendsto number atTop atTop := by
  apply (number_ratio.pos_mul_atTop zero_lt_one tendsto_div_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne'

private lemma overhead :
    ∀ᶠ X in atTop, 16 * (number X * (exp (-0.89510)*X)^2 + 1) < exp (0.00002 * number X) := by
  have hL : Tendsto (fun X => log X ^ 2 / X) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (32 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 2), hL.eventually (eventually_lt_nhds
      (show (0:ℝ) < 0.000002 by norm_num)),
    number_ratio.eventually (eventually_gt_nhds (show (0.5:ℝ) < 1 by norm_num)),
    number_ratio.eventually (eventually_lt_nhds one_lt_two)] with X hx hℓ hL' hn hn'
  have hx' : 0 < X := by linarith
  have hl : 0 < log X := by linarith
  have h₀ : 0 ≤ number X := Nat.cast_nonneg _
  have hs : exp (-0.89510)*X ≤ X :=
    mul_le_of_le_one_left hx'.le (exp_le_one_iff.mpr (by norm_num))
  have hl' : 4 * log X < 0.00002 * number X := by
    have h₁ := (div_lt_iff₀ hx').mp hL'
    have h₂ := (lt_div_iff₀ (div_pos hx' hl)).mp hn
    rw [← mul_div_assoc, div_lt_iff₀ hl] at h₂
    exact lt_of_mul_lt_mul_right (by linarith only [h₁,h₂,hx] :
      4 * log X * log X < 0.00002 * number X * log X) hl.le
  have hnX : number X ≤ X := by
    have h := (div_lt_iff₀ (div_pos hx' hl)).mp hn'
    rw [← mul_div_assoc] at h
    exact h.le.trans ((div_le_iff₀ hl).mpr (by nlinarith))
  calc
    _ ≤ 16 * (X*X^2 + 1) := by gcongr
    _ ≤ 16 * (X^3 + X^3) := by rw [← pow_succ']; gcongr; exact one_le_pow₀ (by linarith)
    _ = 32 * X^3 := by ring
    _ ≤ X * X^3 := by gcongr
    _ = exp (4 * log X) := by
      conv_rhs => rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hx']
      ring
    _ < _ := exp_lt_exp.mpr hl'

private lemma member {X : ℝ} (i : ↥(primes X)) :
    i.val.Prime ∧ 2 < i.val ∧ (i.val : ℝ) ≤ X := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp i.property
  obtain ⟨hi, hp⟩ := Nat.mem_primesLE.mp hm
  have hu := Nat.le_floor_iff' hp.ne_zero |>.mp hi
  exact ⟨hp, hp.two_le.lt_of_ne hne.symm, hu⟩

private lemma finite_count :
    ∀ᶠ X in atTop, ∀ {H L U : ℝ}, 0 ≤ L → 0 ≤ U →
      coefficient * X * number X * log X ≤ H →
      cost X + L + U ≤ number X * log X + number X →
      exp U < ((window (cost X) H L).ncard : ℝ) := by
  obtain ⟨D,N,_,_,hcodes⟩ := codes
  filter_upwards [overhead, number_atTop.eventually (eventually_ge_atTop (N:ℝ)),
    (tendsto_id.const_mul_atTop (exp_pos (-0.89510))).eventually (eventually_ge_atTop D),
    eventually_gt_atTop 1] with X ho hn hD hX H L U hl hu hh hb
  let ι := ↥(primes X)
  have he : (Fintype.card ι : ℝ) = number X := by simp [ι, number]
  have hc : ∑ i : ι, log (i.val : ℝ) = cost X := Finset.sum_attach (primes X) (fun p => log p)
  rw [← he] at hn ho hh hb
  obtain ⟨W,inst,F,h⟩ := hcodes (ι := ι) (Nat.cast_le.mp hn) (exp (-0.89510)*X) hD
  rw [← hc] at hb ⊢
  apply count_window (p := fun i : ι => i.val) h (fun i => (member i).1)
    Subtype.val_injective (fun i => (member i).2.1) (fun i => (member i).2.2)
    hX.le _ ho _ hl hu hb
  · rw [log_mul (exp_pos _).ne' (zero_lt_one.trans hX).ne', log_exp]
    ring
  · rwa [← mul_assoc, ← coefficient]

/-- At every large enough scale there are exponentially many distinct primitive
triples even after imposing a prescribed exponential gain over the radical. -/
theorem scale_count {a d k : ℝ} (ha : coefficient < a) (hd : 0 < d) (hd' : d < 2)
    (hk : k < 1) :
    ∀ᶠ X in atTop, ∀ {H L U : ℝ}, 0 ≤ L → 0 ≤ U → a * X^2 ≤ H →
      L + U ≤ d * (X/log X) → exp U < ((window (k*X) H L).ncard : ℝ) := by
  have hd₂ : d/2 < 1 := by linarith
  have hc := coefficient_pos
  filter_upwards [finite_count, saving (half_pos hd) hd₂,
    number_ratio.eventually (eventually_gt_nhds hd₂),
    number_ratio.eventually (eventually_lt_nhds ((one_lt_div hc).mpr ha)),
    cost_ratio.eventually (eventually_gt_nhds hk), eventually_gt_atTop 1]
    with X h hs hn hn' hcost hX H L U hl hu hh hb
  have h₀ := zero_lt_one.trans hX
  have hℓ := log_pos hX
  have hp : k * X ≤ cost X := ((lt_div_iff₀ h₀).mp hcost).le
  refine lt_of_lt_of_le (h (H := H) (L := L) (U := U) hl hu ?_ ?_)
    (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (window_finite _ _ _)))
  · apply le_trans _ hh
    have hv := (div_lt_iff₀ (div_pos h₀ hℓ)).mp hn'
    rw [← mul_div_assoc, lt_div_iff₀ hℓ, div_mul_eq_mul_div, lt_div_iff₀ hc] at hv
    linarith only [mul_le_mul_of_nonneg_right hv.le h₀.le]
  · linarith [(lt_div_iff₀ (div_pos h₀ hℓ)).mp hn]
  · rintro t ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₁,h₂,h₃,h₄,hp.trans_lt h₅,h₆⟩

end AbcSpectrum
