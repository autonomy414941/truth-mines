module

public import TruthMines.LogarithmicLehmer.Witness
public import TruthMines.UniformCantor.Rationality
public import TruthMines.AngularLehmer.Presentation

/-!
# A uniform Lehmer gap at bounded positive logarithmic integral
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

open AngularLehmer (sparse_presentation budget gapSize)
open UniformCantor (uniform_cantor)

private theorem terms (P : ℤ[X]) : #(liftC P).support ≤ UniformCantor.length P := by
  refine (card_le_card (support_map_subset _ _)).trans ?_
  calc
    _ = ∑ _ ∈ P.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun i hi => Int.natAbs_pos.mpr (mem_support_iff.mp hi)

private theorem unit_measure {D Q : ℤ[X]} (hd : D.coeff 0 = 1)
    (hu : (liftC Q).mahlerMeasure = 1)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖(liftC D).eval z‖ = ‖(liftC Q).eval z‖) :
    (liftC D).mahlerMeasure = 1 := by
  have hn : D ≠ 0 := by rintro rfl; simp at hd
  have hh : (liftC D).logMahlerMeasure = (liftC Q).logMahlerMeasure := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    dsimp only
    rw [he z (by simpa [Metric.mem_sphere] using hz)]
  rw [mahlerMeasure,ite_eq_left (liftC_ne hn),hh,logMahlerMeasure_eq_log_MahlerMeasure,
    hu,Real.log_one,Real.exp_zero]

theorem short (L : ℝ) :
    ∃ K : ℕ, ∀ P Q : ℤ[X], (liftC Q).mahlerMeasure = 1 → height P Q ≤ L →
      ∃ (D : ℤ[X]) (A B : ℂ[X]), (liftC D).mahlerMeasure = 1 ∧ B ≠ 0 ∧
        liftC P * B = liftC D * A ∧ #A.support + #B.support ≤ K := by
  obtain ⟨K,hK⟩ := uniform_cantor (capacity L)
  refine ⟨K,?_⟩
  intro P Q hu hl
  obtain ⟨D,hd,he⟩ := normalize hu
  obtain ⟨F,hF⟩ := series_exists P hd
  obtain ⟨G,H,h₀,h₁,h₂⟩ := witness hu hl hd he hF
  obtain ⟨U,V,hv,hk,h⟩ := hK F G H h₀ h₁ h₂
  refine ⟨D,liftC U,liftC V,unit_measure hd hu he,liftC_ne hv,?_,
    (Nat.add_le_add (terms U) (terms V)).trans hk⟩
  have hp : P*V = D*U := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul,Polynomial.coe_mul,h,← hF]
    ring
  simp only [liftC,← Polynomial.map_mul,hp]

private theorem positive (s : ℕ) : 0 < gapSize s := by
  have h : (1:ℝ) ≤ budget s := by exact_mod_cast (show 1 ≤ budget s by unfold budget; omega)
  have := Real.log_nonneg h
  unfold gapSize
  positivity

/-- **Uniform logarithmic gap.** For every fixed cap on the normalized
integral of the positive part of log |P/Q|, there is a uniform positive
Mahler gap. The correction Q can be any integer polynomial of measure one.
There is no bound on degree, number of terms or height of coefficients. -/
theorem logarithmic_gap (L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : ℤ[X],
      1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
      (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 →
      Real.circleAverage (fun z =>
        max (Real.log ‖(P.map (Int.castRingHom ℂ)).eval z‖ -
          Real.log ‖(Q.map (Int.castRingHom ℂ)).eval z‖) 0) 0 1 ≤ L →
      1 + δ < (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨K,hK⟩ := short L
  obtain ⟨s,_,hs⟩ := exists_min_image (range (K+1)) gapSize (by simp)
  refine ⟨gapSize s,positive s,?_⟩
  intro P Q hp hq hl
  obtain ⟨D,A,B,hd,hb,he,hk⟩ := hK P Q hq hl
  exact lt_of_le_of_lt (add_le_add_right (hs _ (mem_range.mpr (Nat.lt_succ_of_le hk))) _)
    (sparse_presentation hp hd hb he)

end TruthMines.LogarithmicLehmer
