module

public import TruthMines.MahlerCount.Filter
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The root data of an integer polynomial
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


def overC (p : Polynomial ℤ) := p.map (Int.castRingHom ℂ)
def reciprocal (p : Polynomial ℤ) : Series := (overC p).reverse
def powers {d : ℕ} (z : Fin d → ℂ) : Series := ∑ i, moment (z i)

theorem overC_degree (p : Polynomial ℤ) : (overC p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective _

theorem overC_lead (p : Polynomial ℤ) : (overC p).leadingCoeff = (p.leadingCoeff : ℂ) :=
  Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective _

theorem reciprocal_coeff {d n : ℕ} {p : Polynomial ℤ} (hp : p.natDegree = d) (hn : n ≤ d) :
    coeff n (reciprocal p) = (p.coeff (d-n) : ℂ) := by
  rw [reciprocal, Polynomial.coeff_coe, Polynomial.coeff_reverse, overC_degree, hp,
    Polynomial.revAt_le hn, overC, Polynomial.coeff_map]
  rfl

theorem reciprocal_constant (p : Polynomial ℤ) :
    constantCoeff (reciprocal p) = (p.leadingCoeff : ℂ) := by
  rw [reciprocal, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, overC_lead]

private theorem linear_reverse (a : ℂ) :
    ((Polynomial.X - Polynomial.C a).reverse : Series) = ray a := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _|_|n
  · simp [Polynomial.revAt_le, ray]
  · simp [Polynomial.revAt_le, ray]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [ray, coeff_one, Polynomial.coeff_X]

private theorem product_data (r : Multiset ℂ) (d : ℕ) (hr : r.card = d) :
    ∃ z : Fin d → ℂ,
      (↑((r.map (fun x => Polynomial.X - Polynomial.C x)).prod.reverse) : Series) =
        ∏ i, ray (z i) ∧
      (r.map (fun x => max 1 ‖x‖)).prod = (∏ i, max 1 ‖z i‖) ∧
      univ.val.map z = r := by
  induction r using Multiset.induction_on generalizing d with
  | empty =>
    simp at hr
    subst d
    have hone : (1 : Polynomial ℂ).reverse = 1 := by
      simpa using Polynomial.reverse_C (1 : ℂ)
    exact ⟨fun _ => 0, by simp [hone], by simp, by simp⟩
  | @cons a r ih =>
    rw [Multiset.card_cons] at hr
    subst d
    obtain ⟨z, h, h', hz⟩ := ih _ rfl
    refine ⟨Fin.cons a z, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
        Polynomial.coe_mul, linear_reverse, h, Fin.prod_univ_succ]
      simp
    · rw [Multiset.map_cons, Multiset.prod_cons, h', Fin.prod_univ_succ]
      simp
    · rw [Fin.univ_succ]
      change (a ::ₘ ((univ.val.map (Fin.succ : Fin _ → Fin _)).map (Fin.cons a z))) = _
      rw [Multiset.map_map]
      simpa [Function.comp_def] using congrArg (fun s => a ::ₘ s) hz

theorem euler_prod {ι : Type*} (s : Finset ι) (f m : ι → Series)
    (h : ∀ i ∈ s, f i * m i = -euler (f i)) :
    (∏ i ∈ s, f i) * (∑ i ∈ s, m i) = -euler (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [euler]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, euler_mul]
    linear_combination
      (∏ j ∈ s, f j) * h i (mem_insert_self ..) +
      f i * ih (fun j hj => h j (mem_insert_of_mem hj))

/-- The properties of the ordered root tuple used by the encoding. -/
structure RootData (d : ℕ) (T : ℝ) (p : Polynomial ℤ) where
  z : Fin d → ℂ
  degree : p.natDegree = d
  lead : p.leadingCoeff ≠ 0
  bounded : ‖(p.leadingCoeff : ℂ)‖ ≤ T
  budget : ∏ i, max 1 ‖z i‖ ≤ T
  trace_eq : reciprocal p * powers z = -euler (reciprocal p)

theorem root_data_with_roots {d : ℕ} {T : ℝ} {p : Polynomial ℤ} (hn : p ≠ 0)
    (hp : p.natDegree = d) (hT : (overC p).mahlerMeasure ≤ T) :
    ∃ P : RootData d T p, univ.val.map P.z = (overC p).roots := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hc : 1 ≤ ‖(overC p).leadingCoeff‖ := by
    rw [overC_lead, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hl
  have hs := IsAlgClosed.splits (overC p)
  obtain ⟨z, hpoly, hprod, hz⟩ := product_data (overC p).roots d
    (hs.natDegree_eq_card_roots.symm.trans ((overC_degree p).trans hp))
  refine ⟨⟨z, hp, hl, ?_, ?_, ?_⟩, hz⟩
  · rw [← overC_lead]
    exact (Polynomial.leadingCoeff_le_mahlerMeasure _).trans hT
  · rw [← hprod]
    exact (Polynomial.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hc).trans hT
  · have hform : reciprocal p = C (overC p).leadingCoeff * ∏ i, ray (z i) := by
      unfold reciprocal
      nth_rw 1 [hs.eq_prod_roots]
      rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, Polynomial.coe_mul,
        Polynomial.coe_C, hpoly]
    rw [hform, mul_assoc, powers, euler_prod _ _ _ (fun i _ => ray_log (z i)), euler_mul]
    simp [euler]

theorem root_data {d : ℕ} {T : ℝ} {p : Polynomial ℤ} (hd : 0 < d)
    (hp : p.natDegree = d) (hT : (overC p).mahlerMeasure ≤ T) :
    Nonempty (RootData d T p) := by
  have hn : p ≠ 0 := by
    rintro rfl
    simp at hp
    omega
  obtain ⟨P,_⟩ := root_data_with_roots hn hp hT
  exact ⟨P⟩

end TruthMines.MahlerCount
