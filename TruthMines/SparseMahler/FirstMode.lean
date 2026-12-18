module

public import TruthMines.SparseMahler.Conjugates

/-!
# An effective first angular moment estimate

Use the logarithmic kernel with inward displacement 1/D on a Galois orbit
of size D. The discriminant controls the off-diagonal terms and each
diagonal term costs at most log(D+1). This is the one Fourier mode needed
from quantitative equidistribution of small points.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseMahler

open Polynomial Finset SparseLehmer Real
open scoped Classical ComplexConjugate

variable {s : Finset O} {φ : O →+* ℂ}

private lemma first_energy {f : O → ℂ} (h : ∀ x ∈ s, ‖f x‖ < 1) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ energy s f f := by
  have hn := energy_series h h
  have h0 (n : ℕ) (_ : n ≠ 1) :
      0 ≤ (moment s f n * conj (moment s f n)).re / n := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    positivity
  simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    moment,pow_one,Nat.cast_one,div_one] using le_hasSum hn 1 h0

lemma kernel_bound {D : ℝ} (hd : 0 < D) (x y : ℂ) :
    kernel (point (1/D) x) (point (1/D) y) ≤ log (D+1) := by
  let z := point (1/D) x
  have ht : 0 < 1/D := by positivity
  have hu : ‖z‖ ≤ 1 / (1 + 1/D) := by
    rw [show z = point _ _ from rfl, point_norm, div_le_div_iff₀ (denom_pos _ _) (by positivity)]
    rw [one_mul, mul_comm, denom]
    exact mul_le_mul (by linarith [add_one_le_exp (1/D)])
      ((norm_le_size x).trans (le_self_pow₀ (size_one x) (by decide)))
      (norm_nonneg _) (exp_pos _).le
  have he : 1 / (D+1) = 1 - 1 / (1 + 1/D) := by field_simp; ring
  have hdist : 1 / (D+1) ≤ ‖1 - z * conj (point (1/D) y)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * conj (point (1/D) y))
    rw [norm_one, norm_mul, Complex.norm_conj] at h
    rw [he]
    exact le_trans (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg z)
      (point_inside ht y).le).trans hu) _) h
  have hh := log_le_log (by positivity) hdist
  rw [one_div, log_inv] at hh
  exact neg_le.mp hh

lemma kernel_self {D : ℝ} (hd : 0 < D) (x : ℂ) :
    kernel (point (1/D) x) (point (1/D) x) ≤ log (D+1) :=
  kernel_bound hd x x

/-- The discriminant controls the full logarithmic energy at any
smoothing radius. The first moment estimate takes D equal to the degree. -/
theorem energy_discriminant (hs : Orbit s) (hφ : Function.Injective φ)
    {D : ℝ} (hd : 0 < D) :
    energy s (fun x ↦ point (1/D) (φ x)) (fun x ↦ point (1/D) (φ x)) ≤
      #s * (2 * logMass s φ + #s * (1/D) + log (D+1)) := by
  have ht : 0 < 1 / D := by positivity
  let F (x y : O) := if x = y then 1 else x-y
  have he (σ : G) (x y : O) : act σ (F x y) = F (act σ x) (act σ y) := by
    by_cases h : x = y <;> simp [F, h, (act σ).injective.eq_iff]
  have hn (x : O) (_ : x ∈ s) (y : O) (_ : y ∈ s) : φ (F x y) ≠ 0 := by
    by_cases h : x = y <;> simp [F,h,sub_ne_zero,hφ.eq_iff]
  have hdisc := double_log_lower hs φ F he hn (n := 1) one_pos (by simp)
  have hub (x : O) (_ : x ∈ s) (y : O) (_ : y ∈ s) :
      kernel (point (1/D) (φ x)) (point (1/D) (φ y)) ≤
        cost (φ x) + cost (φ y) + 1/D - log ‖φ (F x y)‖ +
          if x = y then log (D+1) else 0 := by
    by_cases h : x = y
    · subst y
      simp only [F, ite_true, map_one, norm_one, log_one]
      have h0 : 0 ≤ cost (φ x) := log_nonneg (size_one _)
      linarith [kernel_self hd (φ x)]
    · have hxy : φ x ≠ φ y := mt hφ.eq_iff.mp h
      rw [show F x y = x-y from ite_eq_right h, map_sub, ite_eq_right h]
      linarith [kernel_chord ht.le ht.le hxy]
  have hsum := sum_le_sum (s := s) fun x hx ↦ sum_le_sum (s := s) (hub x hx)
  simp only [Nat.cast_one,log_one,mul_zero] at hdisc
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_ite_eq, sum_ite_mem, inter_self] at hsum
  unfold energy logMass
  linarith

private lemma point_sum (hs : Orbit s) (hφ : Function.Injective φ)
    {D : ℝ} (hD : D = #s) :
    ‖∑ x ∈ s, point (1/D) (φ x)‖^2 ≤
      D * (2 * logMass s φ + 1 + log (D+1)) := by
  have hd : 0 < D := hD.symm ▸ (by exact_mod_cast card_pos.mpr hs.inhabited : (0 : ℝ) < #s)
  have ht : 0 < 1 / D := by positivity
  refine (first_energy (f := fun x ↦ point (1/D) (φ x)) (fun _ _ ↦ point_inside ht _)).trans ?_
  have he := energy_discriminant hs hφ hd
  rw [← hD,show D * (1/D) = 1 by field_simp] at he
  exact he

lemma radial_loss {z : ℂ} (hz : z ≠ 0) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖phase z - z / (R : ℂ)‖ ≤ log R - log ‖z‖ := by
  have hn := norm_pos_iff.mpr hz
  have hr := hn.trans_le hR
  have h : phase z - z / (R : ℂ) = (((1 - ‖z‖ / R : ℝ)) : ℂ) * phase z := by
    push_cast
    rw [phase]
    have h1 := Complex.ofReal_ne_zero.mpr hn.ne'
    have h2 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
  rw [h, norm_mul, Complex.norm_real, phase_norm hz, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hR))]
  have hl := log_le_sub_one_of_pos (div_pos hn hr)
  rw [log_div hn.ne' hr.ne'] at hl
  linarith

private lemma phase_loss (hs : Orbit s) (φ : O →+* ℂ) {D : ℝ} (hD : D = #s) :
    ‖∑ x ∈ s, phase (φ x)‖ ≤ ‖∑ x ∈ s, point (1/D) (φ x)‖ + 1 + 2 * logMass s φ := by
  have hd : 0 < D := hD.symm ▸ (by exact_mod_cast card_pos.mpr hs.inhabited : (0 : ℝ) < #s)
  have he (x : O) (hx : x ∈ s) :
      ‖phase (φ x) - point (1/D) (φ x)‖ ≤ 1/D + 2 * cost (φ x) - log ‖φ x‖ := by
    have hu := ((hs.unit x hx).map φ).ne_zero
    have hR : ‖φ x‖ ≤ denom (1/D) (φ x) := calc
      _ ≤ size (φ x) ^ 2 := (norm_le_size _).trans (le_self_pow₀ (size_one _) (by decide))
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_iff.mpr (by positivity))
    have h := radial_loss hu hR
    rw [denom,log_mul (exp_pos _).ne' (pow_ne_zero _ (size_pos _).ne'),log_exp,
      log_pow, Nat.cast_ofNat] at h
    exact h
  have h := (norm_sum_le _ _).trans (sum_le_sum he)
  rw [sum_sub_distrib,sum_sub_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← hD, ← mul_sum,
    show D * (1/D) = 1 by field_simp] at h
  unfold logMass
  linarith [orbit_log_prod hs φ, norm_sub_norm_le (∑ x ∈ s, phase (φ x))
    (∑ x ∈ s, point (1/D) (φ x))]


def heightFactor (m : ℝ) := 10^20 * m^16

lemma square_le_factor {m : ℝ} (hm : 1 ≤ m) : m^2 ≤ heightFactor m := by
  have he := pow_le_pow_right₀ hm (show 2 ≤ 16 by decide)
  unfold heightFactor
  linarith [sq_nonneg m]

private lemma moment_arithmetic {m D H u v : ℝ} (hm : 1 ≤ m) (hd : 0 < D)
    (hh : 0 < H) (hlo : 1 ≤ 10^19 * D^3 * H) (hhi : heightFactor m * H ≤ D)
    (hu : u^2 ≤ D * (2*H + 1 + log (D+1))) (hv : v ≤ u + 1 + 2*H) :
    m * v ≤ 8*D := by
  have hm0 : 0 < m := by linarith
  have h4 : m^4 ≤ D := by
    by_contra! h
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le h.le 4)
      (by positivity : 0 ≤ (10:ℝ)^19 * H)
    rw [← pow_mul, show 4*4=16 from rfl] at hc
    unfold heightFactor at hhi
    linarith [mul_le_mul_of_nonneg_left hlo hd.le]
  have h2 := (pow_le_pow_right₀ hm (by decide : 2 ≤ 4)).trans h4
  have hH := (mul_le_mul_of_nonneg_right (square_le_factor hm) hh.le).trans hhi
  have hlog : m^2 * log (D+1) ≤ 3*D := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < (D+1)/m^2)
    rw [log_div (by positivity) (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg m)
    have h'' := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity : 0 < m^2)) (sq_nonneg m)
    rw [mul_sub _ (_ / _), mul_div_cancel₀ _ (by positivity : m^2 ≠ 0)] at h'
    linarith [one_le_pow₀ hm (n := 2)]
  have hmu : m*u ≤ 3*D := by
    have he := mul_le_mul_of_nonneg_left hu (sq_nonneg m)
    have hb : m^2 * (2*H + 1 + log (D+1)) ≤ 6*D := by linarith
    nlinarith only [he, mul_le_mul_of_nonneg_left hb hd.le, hd]
  have hm2 := le_self_pow₀ hm (by decide : 2 ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hv hm0.le,mul_le_mul_of_nonneg_right hm2 hh.le]

theorem first_mode_small (hs : Orbit s) (hφ : Function.Injective φ)
    {m : ℝ} (hm : 1 ≤ m) (hh : 0 < logMass s φ) (hsmall : heightFactor m * logMass s φ ≤ #s) :
    m * ‖∑ x ∈ s, phase (φ x)‖ ≤ 8 * #s :=
  moment_arithmetic hm (by exact_mod_cast card_pos.mpr hs.inhabited) hh
    (degree_lower hs hh) hsmall (point_sum hs hφ rfl) (phase_loss hs φ rfl)

end TruthMines.SparseMahler
