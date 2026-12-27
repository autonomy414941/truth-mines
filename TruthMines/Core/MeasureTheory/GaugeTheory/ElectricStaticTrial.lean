module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumnGram

/-!
# The averaged isometric trial for a static pair

Each move of the charge embeds one sector isometrically into a new
space. An average Rayleigh bound on the original eigenvectors gives
a comparison of full power traces, even on infinite bases. All moved
sectors here have the same power trace by symmetry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

open Filter
open scoped InnerProductSpace

variable {E ι κ M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

private theorem subprob (s : Finset ι) {w r : ι → ℝ} (hm : 1 ≤ m)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * r i)^m ≤ ∑ i ∈ s, w i * r i^m := by
  let D := ∑ i ∈ s, w i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hw i)
  have hR := Finset.sum_nonneg (s := s) fun i _ => mul_nonneg (hw i) (pow_nonneg (hr i) m)
  rcases hD.eq_or_lt with h|h
  · have hw₀ := (Finset.sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => hw i)).mp h.symm
    rw [show (∑ i ∈ s, w i * r i) = 0 from Finset.sum_eq_zero
      (fun i hi => by rw [hw₀ i hi,zero_mul]), zero_pow (by omega)]
    exact hR
  have hd : D^m ≤ D := by
    have h₁ : D^(m-1) ≤ 1 := pow_le_one₀ h.le hs
    simpa only [← pow_succ,Nat.sub_add_cancel hm,one_mul] using
      mul_le_mul_of_nonneg_right h₁ h.le
  have h₁ : ∑ i ∈ s, w i / D = 1 := by
    rw [show (1:ℝ) = D/D from (div_self h.ne').symm]
    simp only [D,div_eq_mul_inv,Finset.sum_mul]
  have H := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i / D) r
    (fun i _ => div_nonneg (hw i) h.le) h₁ (fun i _ => hr i) m
  simp only [div_mul_eq_mul_div] at H
  have hJ : ((∑ i ∈ s, w i * r i)/D)^m ≤ (∑ i ∈ s, w i * r i^m)/D := by
    simpa only [div_eq_mul_inv,Finset.sum_mul] using H
  rw [div_pow,div_le_div_iff₀ (pow_pos h _) h] at hJ
  exact le_of_mul_le_mul_right (hJ.trans (mul_le_mul_of_nonneg_left hd hR)) h

/-- The vectors w are the images of an eigenbasis. Rayleigh values y
can be supplied by the expansion in the target basis b. -/
theorem isometric_sum (b : HilbertBasis κ ℂ E) {w : ι → E} {r : κ → ℝ}
    {y : ι → ℝ} {C : ℝ} (hm : 1 ≤ m) (hw : Orthonormal ℂ w)
    (hr : ∀ i, 0 ≤ r i) (hC : HasSum (fun i => r i ^ m) C)
    (hy : ∀ i, HasSum (fun j => ‖⟪b j,w i⟫_ℂ‖^2 * r j) (y i))
    (s : Finset ι) : (∑ i ∈ s, y i^m) ≤ C := by
  apply le_of_tendsto (tendsto_finsetSum s fun i _ => (hy i).pow m)
  refine Eventually.of_forall fun F => ?_
  refine le_trans (Finset.sum_le_sum fun i _ => subprob F hm
    (fun _ => sq_nonneg _) hr ?_) ?_
  · simpa only [hw.norm_eq_one,one_pow] using b.orthonormal.sum_inner_products_le
      (s := F) (w i)
  rw [Finset.sum_comm]
  refine le_trans ?_ (sum_le_hasSum F (fun j _ => pow_nonneg (hr j) _) hC)
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left (pow_nonneg (hr j) _)
  simp_rw [norm_inner_symm (b j)]
  simpa only [b.orthonormal.norm_eq_one,one_pow] using hw.sum_inner_products_le
    (s := s) (b j)

theorem static_trial [Fintype M] [Nonempty M] (hm : 1 ≤ m)
    (b : M → HilbertBasis κ ℂ E) {w : M → ι → E} {r : M → κ → ℝ}
    {a : ι → ℝ} {y : M → ι → ℝ} {q C V : ℝ}
    (hw : ∀ e, Orthonormal ℂ (w e)) (hr : ∀ e j, 0 ≤ r e j)
    (ha : ∀ i, 0 ≤ a i) (hq : 0 ≤ q)
    (hV : HasSum (fun i => a i ^ m) V)
    (hC : ∀ e, HasSum (fun j => r e j ^ m) C)
    (hy : ∀ e i, HasSum (fun j => ‖⟪b e j,w e i⟫_ℂ‖^2 * r e j) (y e i))
    (h : ∀ i, q * a i ≤ ∑ e, (Fintype.card M:ℝ)⁻¹ * y e i) :
    q^m * V ≤ C := by
  let u := (Fintype.card M:ℝ)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : ∑ _ : M, u = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hy' (e : M) (i : ι) : 0 ≤ y e i := by
    simpa only [Finset.sum_empty] using sum_le_hasSum ∅
      (fun j _ => mul_nonneg (sq_nonneg _) (hr e j)) (hy e i)
  apply le_of_tendsto (hV.mul_left (q^m))
  refine Eventually.of_forall fun s => ?_
  have h₁ (i : ι) : q^m * (a i)^m ≤ ∑ e, u * (y e i)^m := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hq (ha i)) (h i) m).trans
      (Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => u) (fun e => y e i)
        (fun _ _ => hu) hu' (fun e _ => hy' e i) m)
  refine (Finset.sum_le_sum (s := s) (fun i _ => h₁ i)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : M, u*C := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (isometric_sum (b e) hm (hw e) (hr e) (hC e) (hy e) s) hu
    _ = C := by rw [← Finset.sum_mul,hu',one_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
