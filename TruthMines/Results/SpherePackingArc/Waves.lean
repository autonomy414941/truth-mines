module

public import TruthMines.Results.SpherePackingArc.Packet

/-!
# Finite sums of modulated Gaussians

This file collects the integral identities and estimates used for the two
packet families in the circle argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate
namespace SpherePackingArc

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def wave (t : ℝ) (x u : ι → E) (p : ι → ℝ) (w : E) : ℂ :=
  ∑ i, p i * packet (t/2) (x i) (u i) w

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {t s : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma wave_product (x u : ι → E) (p : ι → ℝ) (y v : κ → E) (q : κ → ℝ) (w : E) :
    wave t x u p w * conj (wave s y v q w) =
    ∑ i, ∑ j, (↑(p i * q j) : ℂ) *
       (packet (t/2) (x i) (u i) w * conj (packet (s/2) (y j) (v j) w)) := by
  simp only [wave, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
    Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma wave_pair_integrable (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t) (hs : 0 < s)
    (x u : ι → E) (p : ι → ℝ) (y v : κ → E) (q : κ → ℝ) :
    Integrable (fun w => wave t x u p w * conj (wave s y v q w)) := by
  simp_rw [wave_product]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (packet_pair_integrable hd (half_pos ht) (half_pos hs) _ _ _ _).const_mul _

lemma wave_pair (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t) (hs : 0 < s)
    (x u : ι → E) (p : ι → ℝ) (y v : κ → E) (q : κ → ℝ) :
    (∫ w, wave t x u p w * conj (wave s y v q w)) =
      ∑ i, ∑ j, (↑(p i * q j) : ℂ) *
        ∫ w, packet (t/2) (x i) (u i) w * conj (packet (s/2) (y j) (v j) w) := by
  have h i j := (packet_pair_integrable hd (half_pos ht) (half_pos hs)
    (x i) (y j) (u i) (v j)).const_mul (↑(p i * q j) : ℂ)
  simp_rw [wave_product]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => h i j)]
    simp_rw [integral_const_mul]

private lemma norm_sq_integral (f : E → ℂ) :
    (∫ w, ‖f w‖ ^ 2) = ‖∫ w, f w * conj (f w)‖ := by
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc : (∫ w, ((‖f w‖ ^ 2 : ℝ) : ℂ)) = ((∫ w, ‖f w‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun w => ‖f w‖ ^ 2)
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact integral_nonneg fun _ => sq_nonneg _

lemma wave_sq_integrable (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t)
    (x u : ι → E) (p : ι → ℝ) : Integrable (fun w => ‖wave t x u p w‖ ^ 2) := by
  simpa only [norm_mul, RCLike.norm_conj, sq] using
    (wave_pair_integrable hd ht ht x u p x u p).norm

lemma wave_sq_le (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t)
    (x u : ι → E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∫ w, ‖wave t x u p w‖ ^ 2) ≤
      t⁻¹ ^ m * ∑ i, ∑ j, p i * p j * (gauss (t/4) (x i - x j) * gauss t⁻¹ (u i - u j)) := by
  rw [norm_sq_integral, wave_pair hd ht ht]
  simp_rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_packet_pair hd ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hp i) (hp j))]
  exact le_of_eq (by ring)

/-- Weighted arithmetic-geometric mean on the frequency side. -/
lemma integral_pair_le {h f : E → ℂ} (hh : Integrable fun w => ‖h w‖ ^ 2)
    (hf : Integrable fun w => ‖f w‖ ^ 2)
    (hm : Integrable fun w => h w * conj (f w)) {M : ℝ} (hM : 0 < M) :
    4 * M * ‖∫ w, h w * conj (f w)‖ ≤
      (∫ w, ‖h w‖ ^ 2) + 4 * M^2 * (∫ w, ‖f w‖ ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
    0 ≤ 4 * M)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hh (hf.const_mul (4*M^2))]
  refine integral_mono (hm.norm.const_mul _) (hh.add (hf.const_mul _)) fun w => ?_
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖h w‖ - 2*M*‖f w‖)]

end SpherePackingArc
