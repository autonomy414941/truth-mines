module

public import TruthMines.Results.SubWeyl.Supply

/-!
# Averaging over simultaneous shifts

All translates are summed over one finite set. The underlying shifts
are lattice points, so the same shift occurs in both real coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset
open scoped ComplexConjugate

def corr (W : Points → ℂ) (h : Points) :=
  ∑' x, W (x+h) * conj (W x)

theorem basicCS (T : Finset Points) (a b : Points → ℂ) :
    ‖∑ z ∈ T, a z * b z‖^2 ≤ (∑ z ∈ T, ‖a z‖^2) * ∑ z ∈ T, ‖b z‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private theorem corr_sum (S D : Finset Points) (W : Points → ℂ)
    (hS : ∀ d ∈ D, ∀ x ∉ S, W (x+d) = 0) :
    ((∑ x ∈ S, ‖∑ d ∈ D, W (x+d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ D, ∑ e ∈ D, corr W (d-e) := by
  have he : ∀ d ∈ D, ∀ e : Points, corr W (d-e) =
      ∑ x ∈ S, W (x+d) * conj (W (x+e)) := by
    intro d hd e
    unfold corr
    rw [← (Equiv.addRight e).tsum_eq]
    simp only [Equiv.coe_addRight, add_assoc, add_sub_cancel]
    exact tsum_eq_sum (fun i hi => by rw [hS d hd i hi, zero_mul])
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul, mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => (he d hd e).symm

private theorem energy (S D : Finset Points) (W : Points → ℂ)
    (hS : ∀ d ∈ D, ∀ x ∉ S, W (x+d) = 0) {J K : ℝ}
    (hJ : ‖corr W 0‖ ≤ J) (hK : 0 ≤ K)
    (hD : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ‖corr W (d-e)‖ ≤ K) :
    ∑ x ∈ S, ‖∑ d ∈ D, W (x+d)‖ ^ 2 ≤ (D.card : ℝ) * (J + D.card*K) := by
  have hb : ∀ d ∈ D, ∑ e ∈ D, ‖corr W (d-e)‖ ≤ J + D.card*K := by
    intro d hd
    calc
      _ ≤ ∑ e ∈ D, ((if d = e then J else 0) + K) := by
        refine sum_le_sum fun e he => ?_
        by_cases h : d = e
        · rw [ite_eq_left h, h,sub_self]
          exact hJ.trans (le_add_of_nonneg_right hK)
        · rw [ite_eq_right h,zero_add]
          exact hD d hd e he h
      _ = _ := by simp [sum_add_distrib,hd]
  rw [← Real.norm_of_nonneg (sum_nonneg (fun i _ => sq_nonneg _)), ← Complex.norm_real,
    corr_sum S D W hS]
  refine (norm_sum_le _ _).trans ?_
  have h₁ := sum_le_sum (s := D) fun d hd => (norm_sum_le _ _).trans (hb d hd)
  simpa only [sum_const,nsmul_eq_mul] using h₁

theorem shift_weighted {S D : Finset Points} {W : Points → ℂ} {K : ℝ}
    (a : Points → ℂ) (ha : ∀ d ∈ D, ∀ z, a (z+d) = a z)
    (hS : ∀ d ∈ D, ∀ x ∉ S, W (x+d) = 0) (h : D.Nonempty)
    (hK : 0 ≤ K) (hD : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ‖corr W (d-e)‖ ≤ K) :
    ‖∑' x, a x * W x‖ ^ 2 ≤ (∑ z ∈ S, ‖a z‖^2) * (‖corr W 0‖ * (D.card : ℝ)⁻¹ + K) := by
  have he : ∑ x ∈ S, a x * (∑ d ∈ D, W (x+d)) =
      (D.card : ℂ) * ∑' x, a x * W x := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    have hi : ∀ d ∈ D, ∑ x ∈ S, a x * W (x+d) = ∑' x, a x * W x := by
      intro d hd
      rw [← (Equiv.addRight d).tsum_eq]
      simp only [Equiv.coe_addRight,ha d hd]
      exact (tsum_eq_sum (fun x hx => by rw [hS d hd x hx,mul_zero])).symm
    rw [sum_congr rfl hi, sum_const, nsmul_eq_mul]
  have hc := (basicCS S a (fun x => ∑ d ∈ D, W (x+d))).trans
    (mul_le_mul_of_nonneg_left (energy S D W hS le_rfl hK hD)
      (sum_nonneg fun _ _ => sq_nonneg _))
  rw [he,norm_mul,Complex.norm_natCast,mul_pow] at hc
  have hp : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr h
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  exact hc.trans_eq (by field_simp)

theorem shift_square {S D : Finset Points} {W : Points → ℂ} {K : ℝ}
    (hS : ∀ d ∈ D, ∀ x ∉ S, W (x+d) = 0) (h : D.Nonempty)
    (hK : 0 ≤ K) (hD : ∀ d ∈ D, ∀ e ∈ D, d ≠ e → ‖corr W (d-e)‖ ≤ K) :
    ‖∑' x, W x‖ ^ 2 ≤ (S.card : ℝ) * (‖corr W 0‖ * (D.card : ℝ)⁻¹ + K) := by
  simpa using shift_weighted (fun _ => 1) (fun _ _ _ => rfl) hS h hK hD

theorem worst_shift {D : Finset Points} (W : Points → ℂ) (h : 1 < D.card) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧
      ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ‖corr W (a-b)‖ ≤ ‖corr W (d-e)‖ := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  let S := (D ×ˢ D).filter (fun p => p.1 ≠ p.2)
  have hn : S.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  obtain ⟨⟨d,e⟩,hd,hm⟩ := S.exists_max_image (fun p => ‖corr W (p.1-p.2)‖) hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  obtain ⟨hd,he⟩ := mem_product.mp h₁
  exact ⟨d,hd,e,he,h₂, fun a ha b hb hab =>
    hm (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩)⟩

end TruthMines.Results.SubWeyl
