module

public import TruthMines.ThermalPressure.Portion

/-!
# Charging a family of uniformly bounded forward images
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable {Z : Type*} {t m : ℕ} {M r η : ℝ}

private theorem contraction {B : H →L[ℂ] H} (hm : 0 < M) (hb : ‖B‖ ≤ M) :
    ‖(↑(M⁻¹) : ℂ) • star B‖ ≤ 1 := by
  rw [norm_smul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hm, mul_one]
  exact hb

private theorem normalize (hp : 0 < p) (hm : 0 < M) (B : H →L[ℂ] H) (r η : ℝ) :
    let C := (↑(M⁻¹) : ℂ) • star B
    band T p r C - 2 * reverseMass T p C - M⁻¹^2 * η =
      M⁻¹^2 * (band T p r (star B) - 2 * thermalSq T p B - η) := by
  let P (z : T.Index × T.Index) := r * T.value z.1 ≤ T.value z.2
  change portion T p P ((↑(M⁻¹) : ℂ) • star B) -
      2 * thermalSq T p (star ((↑(M⁻¹) : ℂ) • star B)) - _ =
    M⁻¹^2 * (portion T p P (star B) - 2 * thermalSq T p B - η)
  rw [portion_scale T _ hp, star_smul, star_star, thermalSq_scale T hp,
    norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

omit [CompleteSpace H] in
private theorem scale_commute (A B : H →L[ℂ] H) (h : Commute A B) (a b : ℂ) :
    Commute (a • A) (b • B) := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, h.eq, smul_comm]

/-- Apply the entropy estimate to the adjoints of bounded forward images. -/
theorem bounded_cost (ht : 0 < t) (hp : t < 2*m) (hr : 0 ≤ r) (he : 0 ≤ η)
    (hm : 0 < M) (W : Z → H →L[ℂ] H) (hw : ∀ z, ‖W z‖ ≤ M) (s : Finset Z)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Commute (star (W i)) (star (W j)) ∧ Commute (star (W i)) (W j)) :
    r^(2*m) * (∑ z ∈ s, (band T (2*m) r (star (W z)) - 2 * thermalSq T (2*m) (W z) - η)) *
      (M⁻¹^2 * η * M⁻¹^2) ≤ 2048 * thermalCost T t (2*m) := by
  let A := fun z => (↑(M⁻¹) : ℂ) • star (W z)
  have ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Commute (A i) (A j) ∧ Commute (A i) (star (A j)) := by
    intro i hi j hj hij
    obtain ⟨ha,hb⟩ := hc i hi j hj hij
    unfold A
    rw [star_smul, star_star]
    exact ⟨scale_commute _ _ ha _ _, scale_commute _ _ hb _ _⟩
  have h := band_cost T ht hp hr (mul_nonneg (sq_nonneg M⁻¹) he) A
    (fun z => contraction hm (hw z)) s ha
  simp only [A, normalize T (ht.trans hp) hm, ← Finset.mul_sum] at h
  apply le_of_eq_of_le _ h
  ring

end TruthMines.ThermalPressure
