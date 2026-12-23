module

public import TruthMines.ThermalPressure.Columns
public import TruthMines.ThermalPressure.Sequence

/-!
# Removing the spectral cutoff
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {m p t : ℕ} {s : Finset T.Index}

theorem columns_sum {p : ℕ} (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun i => T.mass p i * ‖A (T.basis i)‖ ^ 2) (T.pair p 0 0 A).re := by
  refine (Complex.reCLM.hasSum (T.hasSum_pair p 0 0 (by simpa using hp) A)).congr_fun
    fun i => ?_
  simp only [Complex.reCLM_apply, ThermalTransfer.row, mul_zero, add_zero,
    Nat.sub_zero, pow_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    ThermalTransfer.mass]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change _ = _ * ((↑‖A (T.basis i)‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private def finiteMass (p : ℕ) (A : H →L[ℂ] H) (s : Finset T.Index) : ℝ :=
  T.Z p / partialZ T p s * ∑ i ∈ s, T.mass p i * ‖A (T.basis i)‖ ^ 2

private def finiteBand (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) (s : Finset T.Index) : ℝ :=
  T.Z p / partialZ T p s * ∑ ij ∈ s ×ˢ s,
    if r * T.value ij.1 ≤ T.value ij.2 then T.weight p 0 0 A ij else 0

private theorem finite_mass (h : 0 < partialZ T (2*m) s) (hm : 0 < 2*m)
    (A : H →L[ℂ] H) :
    (columns T h).mass A = finiteMass T (2*m) A s := by
  have hz := T.pos _ hm
  rw [finiteMass, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [columns_weight T h, ThermalTransfer.mass]
  change _ * ‖A (T.basis i)‖ ^ 2 = _
  field_simp

private theorem finite_band (h : 0 < partialZ T (2*m) s) (hm : 0 < 2*m)
    (r : ℝ) (A : H →L[ℂ] H) :
    (columns T h).selected (fun i j : s => r * T.value i ≤ T.value j) A =
      finiteBand T (2*m) r A s := by
  have hz := T.pos _ hm
  rw [finiteBand, Finset.sum_product, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [columns_weight T h, Ensemble.matrix_apply, ThermalTransfer.weight, mul_zero,
    add_zero, Nat.sub_zero, pow_zero, mul_one]
  split
  · change _ * ‖⟪T.basis j, A (T.basis i)⟫_ℂ‖ ^ 2 = _
    field_simp
  rw [mul_zero]

private theorem factor_limit (hp : 0 < p) :
    Tendsto (fun s => T.Z p / partialZ T p s) atTop (𝓝 1) := by
  have h : Tendsto (partialZ T p) atTop (𝓝 (T.Z p)) := T.powers p hp
  simpa only [div_self (T.pos p hp).ne'] using! (tendsto_const_nhds (x := T.Z p)).div h (T.pos p hp).ne'

private theorem mass_limit (hp : 0 < p) (A : H →L[ℂ] H) :
    Tendsto (finiteMass T p A) atTop (𝓝 (T.pair p 0 0 A).re) := by
  have h : Tendsto (fun s : Finset T.Index => ∑ i ∈ s, T.mass p i * ‖A (T.basis i)‖ ^ 2)
      atTop (𝓝 (T.pair p 0 0 A).re) := columns_sum T hp A
  unfold finiteMass
  simpa only [one_mul] using (factor_limit T hp).mul h

private theorem band_limit (hp : 0 < p) (r : ℝ) (A : H →L[ℂ] H) :
    Tendsto (finiteBand T p r A) atTop (𝓝 (band T p r A)) := by
  have h : Tendsto (fun s : Finset (T.Index × T.Index) => ∑ ij ∈ s,
      if r * T.value ij.1 ≤ T.value ij.2 then T.weight p 0 0 A ij else 0)
      atTop (𝓝 (band T p r A)) := (band_summable T hp r A).hasSum
  have hd : Tendsto (fun s : Finset T.Index => (s,s)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  unfold finiteBand
  simpa only [one_mul, Function.comp_apply] using (factor_limit T hp).mul
    (h.comp (tendsto_finsetProd_atTop.comp hd))

/-- Extensive cost of one-way spectral transitions. The entropy of the
purification is charged only once for the whole family. -/
theorem band_cost {r η : ℝ} (ht : 0 < t) (hm : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η)
    {Z : Type*} (A : Z → H →L[ℂ] H) (hn : ∀ z, ‖A z‖ ≤ 1) (u : Finset Z)
    (hc : ∀ x ∈ u, ∀ z ∈ u, x ≠ z → Commute (A x) (A z) ∧ Commute (A x) (star (A z))) :
    r^(2*m) * η * (∑ z ∈ u, (band T (2*m) r (A z) - 2 * reverseMass T (2*m) (A z) - η)) ≤
      2048 * thermalCost T t (2*m) := by
  have hp := ht.trans hm
  have hz := T.pos _ hp
  have hl : Tendsto (partialZ T (2*m)) atTop (𝓝 (T.Z (2*m))) := T.powers _ hp
  have h1 := tendsto_finsetSum u (fun z _ =>
    ((band_limit T hp r (A z)).sub ((mass_limit T hp (star (A z))).const_mul 2)).sub_const η)
  have h2 := ((tendsto_const_nhds (x := (↑(2*m : ℕ) : ℝ) * Real.log (T.Z t))).sub
    ((hl.log hz.ne').const_mul (↑t : ℝ))).div_const ((↑(2*m : ℕ) : ℝ) - t)
  apply le_of_tendsto_of_tendsto (h1.const_mul (r^(2*m) * η)) (h2.const_mul 2048)
  filter_upwards [hl.eventually (lt_mem_nhds hz)] with s hs
  have h := (columns T hs).selected_entropy
    (fun i j : s => r * T.value i ≤ T.value j) A (pow_nonneg hr m) he
    (columns_ratio T hr hs) hn u hc
  simp only [finite_band T hs hp, finite_mass T hs hp, ← pow_mul, mul_comm m 2] at h
  exact h.trans (mul_le_mul_of_nonneg_left (entropy_columns T hs ht hm) (by norm_num))

end TruthMines.ThermalPressure
