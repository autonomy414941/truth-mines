module

public import TruthMines.Results.SparseGap.DegreeOrbit
public import TruthMines.Results.SparseMahler.FactorHeight

/-!
# The degree estimate for arbitrary integer polynomials

Choose an irreducible factor of positive log measure, normalize the sign
and apply the orbit bound. The parameter m will be chosen from the number
of terms of the original polynomial.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer SparseMahler
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)

variable {P : ℤ[X]} {m : ℕ}

private lemma unit_measure (hu : IsUnit P) : (overC P).mahlerMeasure = 1 := by
  obtain ⟨z,hz,rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [overC,map_C,mahlerMeasure_const]
  rcases Int.isUnit_iff.mp hz with rfl | rfl <;> simp

private lemma choose_factor (h : 1 < (overC P).mahlerMeasure) :
    ∃ Q : ℤ[X], Q ∣ P ∧ Irreducible Q ∧ 1 < (overC Q).mahlerMeasure := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => norm_num [overC] at h
  | unit u hu => rw [unit_measure hu] at h; exact (lt_irrefl _ h).elim
  | mul R Q _ hi ih =>
    rcases (one_le_mahlerMeasure_of_ne_zero hi.ne_zero).eq_or_lt with he | he
    · rw [show overC (Q*R) = overC Q * overC R from Polynomial.map_mul _,
        mahlerMeasure_mul,← he,one_mul] at h
      obtain ⟨T,ht,hT,h⟩ := ih h
      exact ⟨_, ht.trans (dvd_mul_left R Q),hT,h⟩
    · exact ⟨Q,dvd_mul_right _ _,hi,he⟩

private lemma monic_degree (hp : P.Monic) (hi : Irreducible P) (hu : IsUnit (P.coeff 0))
    (h : 1 < (overC P).mahlerMeasure) (hm : (1000:ℝ) ≤ m)
    (hd : log (P.natDegree + 1 : ℝ) ≤ m * log m / 1000) :
    1 / (100 * (m : ℝ)^3) ≤ log (overC P).mahlerMeasure := by
  obtain ⟨s,hs,he⟩ := exists_orbit hp hi hu
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ := e.toRingHom.comp (algebraMap O K)
  have hφ : Function.Injective φ := e.injective.comp Subtype.val_injective
  have hh := log_pos h
  rw [mass_eq he φ] at hh ⊢
  rw [orbit_degree he hp] at hd
  exact degree_orbit hs hφ hh hm ((log_le_log (Nat.cast_pos.mpr (card_pos.mpr hs.inhabited))
    (le_add_of_nonneg_right zero_le_one)).trans hd)

private lemma irreducible_degree (hi : Irreducible P) (h : 1 < (overC P).mahlerMeasure)
    (h2 : (overC P).mahlerMeasure < 2) (hm : (1000:ℝ) ≤ m)
    (hd : log (P.natDegree + 1 : ℝ) ≤ m * log m / 1000) :
    1 / (100 * (m : ℝ)^3) ≤ log (overC P).mahlerMeasure := by
  have h0 : P.coeff 0 ≠ 0 := by
    intro hz
    obtain ⟨u,he⟩ := irreducible_X.associated_of_dvd hi (X_dvd_iff.mpr hz)
    have hx : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C (0 : ℂ)
    rw [← he,overC,Polynomial.map_mul,map_X,mahlerMeasure_mul,hx,unit_measure u.isUnit,
      mul_one] at h
    exact lt_irrefl _ h
  obtain ⟨hu,hp | hp⟩ := unit_endpoints h2 h0
  · exact monic_degree hp hi hu h hm hd
  · have hi' : Irreducible (-P) := (show Associated P (-P) from ⟨-1, by simp⟩).irreducible hi
    have hu' : IsUnit ((-P).coeff 0) := by rw [coeff_neg]; exact hu.neg
    have he := monic_degree hp hi' hu' (by rwa [measure_neg]) hm (by rwa [natDegree_neg])
    rwa [measure_neg] at he

theorem degree_bound (h : 1 < (overC P).mahlerMeasure) (hm : (1000:ℝ) ≤ m)
    (hd : log (P.natDegree + 1 : ℝ) ≤ m * log m / 1000) :
    1 / (100 * (m : ℝ)^3) ≤ log (overC P).mahlerMeasure := by
  by_cases h2 : (overC P).mahlerMeasure < 2
  · have hp : P ≠ 0 := by rintro rfl; norm_num [overC] at h
    obtain ⟨Q,hq,hi,hQ⟩ := choose_factor h
    have hdeg := natDegree_le_of_dvd hq hp
    have hle : (overC Q).mahlerMeasure ≤ (overC P).mahlerMeasure := by
      obtain ⟨R,rfl⟩ := hq
      rw [overC,overC,Polynomial.map_mul,mahlerMeasure_mul]
      exact le_mul_of_one_le_right (mahlerMeasure_nonneg _)
        (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hp))
    apply le_trans _ (log_le_log (zero_lt_one.trans hQ) hle)
    apply irreducible_degree hi hQ (hle.trans_lt h2) hm
    exact (log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hdeg) le_rfl)).trans hd
  · apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 2) (le_of_not_gt h2))
    refine le_trans ?_ log_two_lower
    have h3 := one_le_pow₀ (show (1:ℝ) ≤ m by linarith) (n := 3)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith

end TruthMines.Results.SparseGap
