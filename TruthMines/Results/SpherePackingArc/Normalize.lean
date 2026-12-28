module

public import TruthMines.Results.SpherePackingArc.Control
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalizing a large real Gaussian energy

We use nonnegative weights of Euclidean norm one. Only the off-diagonal
part enters the supremum used for dilation.
-/

@[expose] public section
noncomputable section
open Real Set
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

open Classical in
/-- Off-diagonal mass of an ordered pair. -/
def mass (u : ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else u i * u j

omit [Fintype ι] in
lemma mass_nonneg {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (i j : ι) : 0 ≤ mass u i j := by
  unfold mass
  split
  · exact le_rfl
  · exact mul_nonneg (hu i) (hu j)

def off (X : ι → E) (u : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, mass u i j * gauss t (X i - X j)

lemma split_energy (X : ι → E) (t : ℝ) (u : ι → ℝ) :
    energy X t u = (∑ i, u i ^ 2) + off X u t := by
  classical
  unfold energy off
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  have he (j : ι) :
      u i * u j * gauss t (X i - X j) - mass u i j * gauss t (X i - X j) =
      if i = j then u i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [mass, gauss, sq]
    · simp [mass, hij]
  simp_rw [he]
  simp

/-- A large control factor has a witness in the weighted off-diagonal sum. -/
lemma control_witness (X : ι → E) (m : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (h : B < control X m) :
    ∃ (u : ι → ℝ) (t : ℝ), (∀ i, 0 ≤ u i) ∧ (∑ i, u i ^ 2) = 1 ∧
      0 < t ∧ B < t^m * off X u t := by
  by_contra hn
  apply (not_le.mpr h)
  apply csSup_le ⟨1, Set.mem_insert _ _⟩
  rintro _ (rfl | ⟨t, v, ht, hv, rfl⟩)
  · exact hB
  let S := ∑ i, v i ^ 2
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs.eq_or_lt with h0|h0
  · rw [show (∑ i, v i ^ 2) = 0 from h0.symm, mul_zero, div_zero]
    exact zero_le_one.trans hB
  let u i := v i / √S
  have hu : ∀ i, 0 ≤ u i := fun _ => div_nonneg (hv _) (sqrt_nonneg _)
  have hu1 : ∑ i, u i ^ 2 = 1 := by
    simp only [u, div_pow, Real.sq_sqrt hs, ← Finset.sum_div]
    exact div_self h0.ne'
  have hb : t ^ m * off X u t ≤ B := le_of_not_gt fun h' => hn ⟨u,t,hu,hu1,ht,h'⟩
  have huE : energy X t u = energy X t v / S := by
    unfold energy
    simp only [Finset.sum_div, u, div_mul_div_comm, ← sq (√S), Real.sq_sqrt hs]
    simp only [div_mul_eq_mul_div]
  have he : energy X t v / S ≤ B * (1 + t⁻¹ ^ m) := by
    rw [← huE, split_energy, hu1, mul_add, mul_one, inv_pow, ← div_eq_mul_inv]
    have hx : off X u t ≤ B / t^m := (le_div_iff₀ (pow_pos ht m)).mpr (by rwa [mul_comm])
    exact add_le_add hB hx
  exact (div_le_iff₀ (mul_pos (by positivity) h0)).mpr
    (by rw [← mul_assoc]; exact (div_le_iff₀ h0).mp he)

/-- Values of the real supremum normalization. -/
def values (X : ι → E) (u : ι → ℝ) (m : ℕ) : Set ℝ :=
  (fun t : ℝ => t ^ m * off X u t) '' Set.Ioi 0

private lemma values_bounded (X : ι → E) {m : ℕ} {q : ℝ} (hq : 0 < q)
    (hsep : ∀ i j, i ≠ j → m * q ≤ π * ‖X i - X j‖ ^ 2)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) : BddAbove (values X u m) := by
  refine ⟨∑ i, ∑ j, mass u i j * q⁻¹ ^ m, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  change 0 < t at ht
  simp only [off, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [mass, hij]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hu i j)
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hq _), mul_right_comm, ← mul_pow, gauss]
  calc
    _ ≤ Real.exp (t*q)^m * Real.exp (-π*t*‖X i-X j‖^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (t*q)]) _) (Real.exp_pos _).le
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [mul_le_mul_of_nonneg_left (hsep i j hij) ht.le]

private lemma off_dilate [NormedSpace ℝ E] (X : ι → E) (u : ι → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    off (fun i => √s • X i) u t = off X u (s*t) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, gauss, gauss, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
  have e : -π * t * (s * ‖X i - X j‖ ^ 2) = -π * (s*t) * ‖X i - X j‖ ^ 2 := by ring
  rw [e]

private lemma dilate_lub [NormedSpace ℝ E] (X : ι → E) (u : ι → ℝ)
    {s : ℝ} (hs : 0 < s) {m : ℕ} (h : IsLUB (values X u m) (s^m)) :
    IsLUB (values (fun i => √s • X i) u m) 1 := by
  constructor
  · rintro v ⟨t,ht,rfl⟩
    change 0 < t at ht
    change t^m * off (fun i => √s • X i) u t ≤ 1
    rw [off_dilate X u hs]
    apply le_of_mul_le_mul_left _ (pow_pos hs m)
    rw [← mul_assoc, ← mul_pow, mul_one]
    exact h.1 ⟨s*t,mul_pos hs ht,rfl⟩
  · intro b hb
    apply le_of_mul_le_mul_left _ (pow_pos hs m)
    rw [mul_one]
    apply h.2
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t at ht
    have he := hb (show (t/s)^m * off (fun i => √s • X i) u (t/s) ∈
      values (fun i => √s • X i) u m from ⟨_,div_pos ht hs,rfl⟩)
    rw [off_dilate X u hs, mul_div_cancel₀ t hs.ne', div_pow, div_mul_eq_mul_div] at he
    rw [mul_comm (s^m)]
    exact (div_le_iff₀ (pow_pos hs m)).mp he

/-- An exponential excess can be turned into a strict gain in the minimum
energy of a configuration with unit supremum normalization. -/
lemma normalized_family [NormedSpace ℝ E] (X : ι → E)
    {m : ℕ} (hm : 0 < m) {q D : ℝ} (hq : 0 < q) (hD : 1 ≤ D)
    (hsep : ∀ i j, i ≠ j → m * q ≤ π * ‖X i - X j‖ ^ 2)
    (h : D^m < control X m) :
    ∃ (Y : ι → E) (u : ι → ℝ), (∀ i, 0 ≤ u i) ∧ (∑ i, u i ^ 2) = 1 ∧
      (∀ i j, i ≠ j → m * (D*q) ≤ π * ‖Y i - Y j‖ ^ 2) ∧ IsLUB (values Y u m) 1 := by
  obtain ⟨u,t,hu,h1,ht,hv⟩ := control_witness X m (one_le_pow₀ hD) h
  have hv' : t ^ m * off X u t ∈ values X u m := ⟨t,ht,rfl⟩
  let L := sSup (values X u m)
  have hL := isLUB_csSup ⟨_,hv'⟩ (values_bounded X hq hsep hu)
  have hL' : D^m < L := hv.trans_le (hL.1 hv')
  have hp : 0 < L := zero_lt_one.trans_le ((one_le_pow₀ hD).trans hL'.le)
  let s := Real.exp (Real.log L / m)
  have hs : 0 < s := Real.exp_pos _
  have he : s^m = L := by
    dsimp [s]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0), Real.exp_log hp]
  have hDs : D < s := by
    by_contra! hn
    exact hL'.not_ge (he ▸ pow_le_pow_left₀ hs.le hn m)
  refine ⟨fun i => √s • X i, u, hu, h1, ?_, dilate_lub X u hs (by rw [he]; exact hL)⟩
  intro i j hij
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
  calc
    _ ≤ m * (s*q) := by gcongr
    _ = s * (m*q) := by ring
    _ ≤ s * (π * ‖X i - X j‖ ^ 2) := mul_le_mul_of_nonneg_left (hsep i j hij) hs.le
    _ = _ := by ring

end SpherePackingArc
