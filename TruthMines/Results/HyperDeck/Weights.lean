module

public import TruthMines.Results.HyperDeck.Cosine

/-!
# Polynomial surrogates for damped geometric weights

For spectral aperture at most 1/4, accuracy exp(-L) on lengths 0 to n
costs degree at most the ceiling of 2 L sqrt(n) once L ≥ 3+log n.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real

variable {n m K : ℕ} {L δ : ℝ} {u z : ℂ}

open AverageTrace

structure Guide (n K : ℕ) (L δ : ℝ) : Prop where
  length : 4 ≤ (n:ℝ)
  accuracy : 3 + log n ≤ L
  degree : 2*L*√(n:ℝ) ≤ K
  aperture : δ ≤ 1/4

lemma Guide.radius (h : Guide n K L δ) : 0 < (√(n:ℝ))⁻¹ ∧ (√(n:ℝ))⁻¹ ≤ 1/2 := by
  have hn : 0 < (n:ℝ) := by linarith [h.length]
  refine ⟨by positivity, (inv_le_comm₀ (by positivity) (by norm_num)).mpr ?_⟩
  rw [inv_div,div_one]
  nlinarith [sq_sqrt hn.le,sqrt_nonneg (n:ℝ),h.length]

lemma Guide.error (h : Guide n K L δ) :
    2*(exp 2*(1-(√(n:ℝ))⁻¹)^K/(1-(1-(√(n:ℝ))⁻¹))) ≤ exp (-L) := by
  have hn : 0 < (n:ℝ) := by linarith [h.length]
  have hr := h.radius
  have hs : √(n:ℝ) ≤ n := by nlinarith [h.length,sq_sqrt hn.le]
  have hd : (K:ℝ)*(-(√(n:ℝ))⁻¹) ≤ -(2*L) := by
    rw [mul_neg,neg_le_neg_iff,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h.degree
  have ht : (1-(√(n:ℝ))⁻¹)^K ≤ exp (-(2*L)) :=
    (pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(√(n:ℝ))⁻¹)] :
      1-(√(n:ℝ))⁻¹ ≤ exp (-(√(n:ℝ))⁻¹)) K).trans (by rw [← exp_nat_mul]; exact exp_le_exp.mpr hd)
  rw [sub_sub_cancel,div_inv_eq_mul]
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have he : √(n:ℝ) ≤ exp (log n) := by rwa [exp_log hn]
  refine le_trans (b := exp 1*(exp 2*exp (-(2*L))*exp (log n))) ?_ ?_
  · have ha : 0 ≤ 1-(√(n:ℝ))⁻¹ := by linarith
    gcongr
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith [h.accuracy]

/-- Every length function of degree one on the Boolean cube is allowed. -/
def Weight (n K : ℕ) (L : ℝ) (z : ℂ) (P : ℕ → ℂ) :=
  (∀ m ≤ n, ‖z^m - P m‖ ≤ exp (-L)) ∧
  ∀ f : Mask → ℕ, Low 1 (fun I => (f I:ℂ)) → Low K (fun I => P (f I))

def liftExp (n : ℕ) (z w : ℂ) :=
  Complex.exp ((Complex.log z * point w)*(↑((n:ℝ)/4):ℂ))

lemma lift_smooth (n : ℕ) (z : ℂ) : Smooth (liftExp n z) := by
  intro w hw
  unfold liftExp point
  fun_prop (disch := assumption)

lemma lift_value (hn : 0 < n) (hz : z ≠ 0) (hu : u+u⁻¹ = (4:ℂ)/n*m-2) :
    liftExp n z u = z^m := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [liftExp,point,hu,sub_add_cancel,show (↑((n:ℝ)/4):ℂ) = n/4 by push_cast; rfl,
    show Complex.log z * (4/n*m) * (n/4) = m*Complex.log z by field_simp,
    Complex.exp_nat_mul,Complex.exp_log hz]

lemma Guide.lift_small (h : Guide n K L δ) (hz : Disk 0 δ 1 z)
    (w : ℂ) (hw : ‖w‖ = 1-(√(n:ℝ))⁻¹ ∨ ‖w‖ = (1-(√(n:ℝ))⁻¹)⁻¹) :
    ‖liftExp n z w‖ ≤ exp 2 := by
  have hn : 0 < (n:ℝ) := by linarith [h.length]
  obtain ⟨ht,ht'⟩ := h.radius
  rw [liftExp,Complex.norm_exp,exp_le_exp,Complex.mul_re _ (↑((n:ℝ)/4):ℂ),
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_right (growth hz h.aperture ht ht' hw)
    (by positivity : 0 ≤ (n:ℝ)/4)).trans ?_
  rw [inv_pow,sq_sqrt hn.le]
  field_simp
  norm_num

lemma Guide.weights (h : Guide n K L δ) (hz : Disk 0 δ 1 z) :
    ∃ P, Weight n K L z P := by
  have hn : 0 < (n:ℝ) := by linarith [h.length]
  obtain ⟨ht,ht'⟩ := h.radius
  have he (u : ℂ) : liftExp n z u⁻¹ = liftExp n z u := by
    rw [liftExp,liftExp,point,inv_inv,add_comm u⁻¹,point]
  obtain ⟨c,e,hh⟩ := symmetrize (lift_smooth n z) he (by linarith : 0 < 1-(√(n:ℝ))⁻¹)
    (by linarith) (h.lift_small hz) K
  refine ⟨fun m => approx K c e ((4:ℂ)/n*m-2),fun m hm => ?_,fun f hf =>
    approx_low ((Low.scale ((4:ℂ)/n) hf).sub (Low.const 2)) K c e⟩
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨u,hu,he⟩ := to_circle hn' hm
  have ht := hh u hu
  rw [lift_value hn' (log_bounds hz h.aperture).1 he,he] at ht
  exact ht.trans h.error

end

end TruthMines.Results.HyperDeck
