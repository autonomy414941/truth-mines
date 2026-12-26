module

public import TruthMines.Results.SparseMahler.Relation
public import TruthMines.Results.SparseMahler.Binomials

/-!
# Summing the sparse relation bound over irreducible factors

An analogue of E. Dobrowolski (2006), Lemma 1, using the mean height
estimate for a nonzero root of a sparse polynomial. All multiplicities
are retained. The bound will be used on a short witness.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer Real
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

variable {P Q : ℤ[X]} {k : ℕ}

lemma measure_neg (P : ℤ[X]) : (overC (-P)).mahlerMeasure = (overC P).mahlerMeasure := by
  rw [overC, Polynomial.map_neg]
  have he : -overC P = C (-1 : ℂ) * overC P := by simp
  change (-overC P).mahlerMeasure = _
  rw [he,mahlerMeasure_mul,mahlerMeasure_const,norm_neg,norm_one,one_mul]

private lemma coeff_unit (h : (overC P).mahlerMeasure < 2) {i : ℕ}
    (hi : P.coeff i ≠ 0) (hn : (overC P).natDegree.choose i = 1) : IsUnit (P.coeff i) := by
  have hc := norm_coeff_le_choose_mul_mahlerMeasure i (overC P)
  rw [hn, Nat.cast_one,one_mul,overC,coeff_map,Int.coe_castRingHom,Complex.norm_intCast] at hc
  have hb : |P.coeff i| < 2 := by exact_mod_cast hc.trans_lt h
  exact Int.isUnit_iff_abs_eq.mpr (by have := Int.one_le_abs hi; omega)

lemma unit_endpoints (h : (overC P).mahlerMeasure < 2) (h0 : P.coeff 0 ≠ 0) :
    IsUnit (P.coeff 0) ∧ (P.Monic ∨ (-P).Monic) := by
  have hn : P ≠ 0 := fun h ↦ h0 (by rw [h,coeff_zero])
  have he : (overC P).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective _
  have hi : P.coeff P.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  have hu := coeff_unit h hi (by rw [he, Nat.choose_self])
  rw [coeff_natDegree,Int.isUnit_iff] at hu
  exact ⟨coeff_unit h h0 (Nat.choose_zero_right _),hu.imp_right (fun he ↦ by
    rw [Monic,leadingCoeff_neg,he,neg_neg])⟩

private lemma measure_factor (hq : Q ∣ P) (hp : P ≠ 0) :
    (overC Q).mahlerMeasure ≤ (overC P).mahlerMeasure := by
  obtain ⟨R,rfl⟩ := hq
  rw [overC,overC,Polynomial.map_mul,mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _)
    (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hp))

private lemma free_zero (h0 : Q.coeff 0 ≠ 0) (h : (overC Q).mahlerMeasure = 1) :
    freeRoots (overC Q) = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro z hz
  obtain ⟨hz,hn⟩ := Multiset.mem_filter.mp hz
  apply hn
  have hq : Q ≠ 0 := fun h ↦ h0 (by rw [h,coeff_zero])
  have hnz : z ≠ 0 := by
    intro he
    have hr := (mem_roots (overC_ne_zero hq)).mp hz
    rw [IsRoot,he,← coeff_zero_eq_eval_zero,overC,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at hr
    exact h0 hr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  apply pow_eq_one_of_mahlerMeasure_eq_one h hnz
  rwa [aroots_def, RingHom.ext_int (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]

private lemma monic_factor (hp : P ≠ 0) (hk : #P.support ≤ k) (hm : Q.Monic)
    (hi : Irreducible Q) (h0 : IsUnit (Q.coeff 0)) (hq : Q ∣ P) :
    ((freeRoots (overC Q)).card : ℝ) ≤
      heightFactor (10 * k) * (P.natDegree * log (overC Q).mahlerMeasure) := by
  rcases (one_le_mahlerMeasure_of_ne_zero hm.ne_zero).eq_or_lt with he | he
  · rw [free_zero h0.ne_zero he.symm, ← he]
    simp
  obtain ⟨s,hs,hQ⟩ := exists_orbit hm hi h0
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ := e.toRingHom.comp (algebraMap O K)
  have hφ : Function.Injective φ := e.injective.comp Subtype.val_injective
  have hmass := mass_eq hQ φ
  have hH : 0 < logMass s φ := hmass ▸ log_pos he
  have hroot (x : O) (hx : x ∈ s) : (overC P).IsRoot (φ x) := by
    apply IsRoot.dvd (p := overC Q) _ (Polynomial.map_dvd _ hq)
    rw [IsRoot, product_overC hQ φ, eval_prod]
    exact prod_eq_zero hx (by simp)
  have hdeg : (freeRoots (overC Q)).card ≤ #s :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((card_roots' _).trans (natDegree_map_le.trans (orbit_degree hQ hm).le))
  rw [hmass]
  exact (Nat.cast_le.mpr hdeg).trans (relation_height hs hφ hH hp hk hroot)


private lemma irreducible_factor (hp : P ≠ 0) (hk : #P.support ≤ k) (h0 : P.coeff 0 ≠ 0)
    (h2 : (overC P).mahlerMeasure < 2) (hi : Irreducible Q) (hq : Q ∣ P) :
    ((freeRoots (overC Q)).card : ℝ) ≤
      heightFactor (10 * k) * (P.natDegree * log (overC Q).mahlerMeasure) := by
  have hn : Q.coeff 0 ≠ 0 := by
    intro he
    exact h0 (X_dvd_iff.mp ((X_dvd_iff.mpr he).trans hq))
  have hm := (measure_factor hq hp).trans_lt h2
  obtain ⟨hu,hm | hm⟩ := unit_endpoints hm hn
  · exact monic_factor hp hk hm hi hu hq
  · have hi' : Irreducible (-Q) := (show Associated Q (-Q) from ⟨-1, by simp⟩).irreducible hi
    have hu' : IsUnit ((-Q).coeff 0) := by rw [coeff_neg]; exact hu.neg
    have hh := monic_factor hp hk hm hi' hu' (neg_dvd.mpr hq)
    rwa [measure_neg,freeRoots,overC,Polynomial.map_neg,roots_neg] at hh

/-- Count all nontorsion roots, with multiplicity, at the same sparse
height threshold. -/
theorem total_height (hk : #P.support ≤ k) (h0 : P.coeff 0 ≠ 0)
    (h2 : (overC P).mahlerMeasure < 2) :
    ((freeRoots (overC P)).card : ℝ) ≤
      heightFactor (10 * k) * (P.natDegree * log (overC P).mahlerMeasure) := by
  have hp : P ≠ 0 := fun h ↦ h0 (by rw [h, coeff_zero])
  suffices ∀ Q : ℤ[X], Q ∣ P → ((freeRoots (overC Q)).card : ℝ) ≤
      heightFactor (10 * k) * (P.natDegree * log (overC Q).mahlerMeasure) from
    this P dvd_rfl
  intro Q
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h ↦ (hp (zero_dvd_iff.mp h)).elim
  | unit u hu =>
    intro _
    obtain ⟨n,hn,rfl⟩ := Polynomial.isUnit_iff.mp hu
    have hC : overC (C n) = C (n : ℂ) := map_C _
    rw [hC,mahlerMeasure_const,freeRoots,roots_C]
    rcases Int.isUnit_iff.mp hn with rfl | rfl <;> simp
  | mul R Q hr hi ih =>
    intro h
    have hQ := irreducible_factor hp hk h0 h2 hi ((dvd_mul_right Q R).trans h)
    have hR := ih ((dvd_mul_left R Q).trans h)
    have hnr := overC_ne_zero hr
    have hnq := overC_ne_zero hi.ne_zero
    rw [show overC (Q*R) = overC Q * overC R from Polynomial.map_mul _,
      free_mul (mul_ne_zero hnq hnr),Multiset.card_add,Nat.cast_add,mahlerMeasure_mul,
      Real.log_mul (mahlerMeasure_pos_of_ne_zero hnq).ne' (mahlerMeasure_pos_of_ne_zero hnr).ne',
      mul_add,mul_add]
    exact add_le_add hQ hR

end TruthMines.Results.SparseMahler
