module

public import TruthMines.Results.SparseLehmer.Mahler
public import TruthMines.Results.SparseMahler.Multiplicity
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Minimal polynomials and powering a unit orbit

Use the irreducible sparse bound with at most degree plus one terms.
Even this weak degree bound will suffice to control the diagonal term
in an equidistribution estimate, including when a power loses degree.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer Real
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

variable {s : Finset O} {P : ℤ[X]} {φ : O →+* ℂ}

private lemma unit_minpoly {x : O} (hx : IsUnit x) :
    IsUnit ((minpoly ℤ x).coeff 0) := by
  obtain ⟨u,rfl⟩ := hx
  let v := u⁻¹
  let R := minpoly ℤ (v : O)
  have he : aeval (u : O) R.reverse = 0 := by
    let _ := v.invertible
    have h := (eval₂_reverse_eq_zero_iff (algebraMap ℤ O) (v : O) R).mpr
      (by rw [← aeval_def]; exact minpoly.aeval _ _)
    rw [invOf_units,show v⁻¹ = u from inv_inv u] at h
    exact h
  have hv : R.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (v : O))
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (u : O)) he
  have hf : R.reverse.coeff 0 = 1 := (coeff_zero_reverse R).trans hv.leadingCoeff
  rw [hQ, coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero] at hf
  exact isUnit_of_dvd_unit ⟨_,hf.symm⟩ isUnit_one

lemma orbit_polynomial (hs : Orbit s) :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.map (algebraMap ℤ O) = poly s := by
  obtain ⟨x,hx⟩ := hs.inhabited
  have hi : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral _
  have hm := minpoly.monic hi
  have hir := minpoly.irreducible hi
  obtain ⟨t,ht,he⟩ := exists_orbit hm hir (unit_minpoly (hs.unit x hx))
  have hx' : x ∈ t := by
    have h := minpoly.aeval ℤ x
    rw [poly_aeval he,prod_eq_zero_iff] at h
    obtain ⟨y,hy,hxy⟩ := h
    rwa [sub_eq_zero.mp hxy]
  have hst : s = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨σ,rfl⟩ := hs.transitive _ hx _ hy
      exact ht.stable σ x hx'
    · intro hy
      obtain ⟨σ,rfl⟩ := ht.transitive _ hx' _ hy
      exact hs.stable σ x hx
  exact ⟨_,hm,hir,by rw [he,hst]⟩

lemma product_overC (hP : P.map (algebraMap ℤ O) = poly s) (φ : O →+* ℂ) :
    overC P = ∏ x ∈ s, (X - C (φ x)) := by
  rw [overC, RingHom.ext_int (Int.castRingHom ℂ) (φ.comp (algebraMap ℤ O)),
    ← Polynomial.map_map,hP,poly,Polynomial.map_prod]
  simp

lemma mass_eq (hP : P.map (algebraMap ℤ O) = poly s) (φ : O →+* ℂ) :
    log (overC P).mahlerMeasure = logMass s φ := by
  have hprod (t : Finset O) :
      (∏ x ∈ t, (X - C (φ x))).mahlerMeasure = ∏ x ∈ t, size (φ x) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha, mahlerMeasure_mul, ih, mahlerMeasure_X_sub_C]
      rfl
  rw [product_overC hP φ, hprod, log_prod (fun x _ ↦ (size_pos _).ne')]
  rfl

lemma orbit_degree (hP : P.map (algebraMap ℤ O) = poly s) (hm : P.Monic) :
    P.natDegree = #s := by
  rw [← hm.natDegree_map (algebraMap ℤ O), hP, poly_degree]


private lemma lower_log {D A : ℝ} (hd : 1 ≤ D)
    (ha : 1 + 1 / (10^18 * D^3) ≤ A) :
    1 ≤ 10^19 * D^3 * log A := by
  let x := 1 / (10^18 * D^3)
  have hd0 : 0 < D := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (10:ℝ)^18 * D^3)).mpr
    linarith [one_le_pow₀ hd (n := 3)]
  have he : x / 2 ≤ 1 - (1+x)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have h := he.trans ((one_sub_inv_le_log_of_pos (by positivity : 0 < 1+x)).trans
    (log_le_log (by positivity) ha))
  have hb : 1 ≤ (10:ℝ)^18 * D^3 * (2 * log A) :=
    (div_le_iff₀' (by positivity)).mp (by change x ≤ _; linarith)
  linarith

theorem degree_lower (hs : Orbit s) (hH : 0 < logMass s φ) :
    1 ≤ 10^19 * (#s : ℝ)^3 * logMass s φ := by
  obtain ⟨P,hm,hi,he⟩ := orbit_polynomial hs
  have hd : 1 ≤ #s := card_pos.mpr hs.inhabited
  have hp : 0 < #P.support := card_pos.mpr (support_nonempty.mpr hm.ne_zero)
  have hsub : P.support ⊆ range (#s+1) := fun _ h ↦ mem_range.mpr (by
    rw [← orbit_degree he hm]
    exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp h)))
  have hb := card_le_card hsub
  rw [card_range] at hb
  rw [← mass_eq he φ] at hH ⊢
  have hm0 := mahlerMeasure_pos_of_ne_zero (overC_ne_zero hm.ne_zero)
  have h1 : 1 < (overC P).mahlerMeasure := by
    by_contra! h
    exact hH.not_ge (log_nonpos hm0.le h)
  apply lower_log (by exact_mod_cast hd)
  apply le_trans _ (sparse_mahler_gap_proof hm hi h1)
  apply add_le_add le_rfl
  have hp' : 0 < (#P.support : ℝ) := by exact_mod_cast hp
  apply one_div_le_one_div_of_le (by positivity)
  have h2 : (#P.support : ℝ) ≤ 2 * (#s : ℝ) := by exact_mod_cast (by omega : #P.support ≤ 2 * #s)
  linarith [pow_le_pow_left₀ hp'.le h2 3, show 0 ≤ (#s : ℝ)^3 by positivity]


lemma phase_pow (z : ℂ) (n : ℕ) : phase (z ^ n) = phase z ^ n := by
  rw [phase, phase, div_pow, norm_pow, Complex.ofReal_pow]

/-- Passing to the distinct powered conjugates leaves all the fibers the same
size. Record the degree, mass and Fourier coefficient identities together. -/
theorem power_image (hs : Orbit s) (φ : O →+* ℂ) (n : ℕ) :
    ∃ (t : Finset O) (q : ℕ), Orbit t ∧ 0 < q ∧ #s = q * #t ∧
      (n : ℝ) * logMass s φ = q * logMass t φ ∧
      ∑ x ∈ s, phase (φ x) ^ n = (q : ℂ) * ∑ y ∈ t, phase (φ y) := by
  let t := s.image (fun x ↦ x ^ n)
  have hmap (x : O) (hx : x ∈ s) : x ^ n ∈ t := mem_image_of_mem _ hx
  obtain ⟨x₀,h₀⟩ := hs.inhabited
  have ht : Orbit t := by
    refine ⟨⟨_,hmap x₀ h₀⟩, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (hs.unit x hx).pow _
    · intro σ y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [map_pow]
      exact hmap _ (hs.stable σ x hx)
    · intro x hx y hy
      obtain ⟨u,hu,hu'⟩ := mem_image.mp hx
      obtain ⟨v,hv,hv'⟩ := mem_image.mp hy
      obtain ⟨σ,hσ⟩ := hs.transitive _ hu _ hv
      exact ⟨σ,by rw [← hu', ← hv', map_pow, hσ]⟩
  let F (y : O) := s.filter (fun x ↦ x ^ n = y)
  let q := #(F (x₀ ^ n))
  have hq : 0 < q := card_pos.mpr ⟨x₀,mem_filter.mpr ⟨h₀,rfl⟩⟩
  have hsize (y : O) (hy : y ∈ t) : #(s.filter (fun x ↦ x ^ n = y)) = q := by
    obtain ⟨σ,rfl⟩ := ht.transitive _ (hmap x₀ h₀) _ hy
    conv_lhs => rw [← hs.moved σ, filter_image, card_image_of_injective _ (act σ).injective]
    simp_rw [← map_pow, (act σ).injective.eq_iff]
    rfl
  have hf {R : Type} [Semiring R] (f : O → R) :
      ∑ x ∈ s, f (x ^ n) = q * ∑ y ∈ t, f y := by
    rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    have he (x : O) (hx : x ∈ s.filter (fun x ↦ x ^ n = y)) :
        f (x ^ n) = f y := congrArg f (mem_filter.mp hx).2
    rw [sum_congr rfl he, sum_const, hsize y hy, nsmul_eq_mul]
  have hcard := card_eq_sum_card_fiberwise (f := fun x ↦ x ^ n) (s := s) (t := t) hmap
  rw [sum_congr rfl hsize, sum_const, smul_eq_mul, mul_comm] at hcard
  refine ⟨t,q,ht,hq,hcard,?_,?_⟩
  · simpa only [logMass, map_pow, cost_pow, ← mul_sum] using hf (fun y ↦ cost (φ y))
  · simpa only [map_pow, phase_pow] using hf (fun y ↦ phase (φ y))

end TruthMines.Results.SparseMahler
