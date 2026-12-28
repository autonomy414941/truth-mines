module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Seam
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.LocalPressure

/-!
# Gluing the independent tori

A source with pointwise cost at most one changes the exponent across
the seams by at most 12β+1 per affected site. This controls the pressure
comparison in both directions, for the source and for the original law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

namespace Cover

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

variable {β θ ε : ℝ}

private theorem interior (d : Direction) (b : Label) (x : Site4D L)
    (hx : ∀ i, x i ≠ -1) (U : GaugeConfig N (doubled L)) :
    localTerm β θ d (site L (b, x)) U = localTerm β θ d x (split N L U b) := by
  have he (e : Direction) :
      torusPlaqDefect β (face (site L (b, x)) e) U =
        torusPlaqDefect β (face x e) (split N L U b) := by
    simp only [torusPlaqDefect, face, plaquetteHolonomy, split_apply, site_shift b x _ (hx _)]
  simp only [localTerm, obs, he]

private theorem local_error (hN : 1 ≤ N) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hs : θ * Real.exp (2 * β) ≤ 1) (d : Direction) (b : Label) (x : Site4D L)
    (U : GaugeConfig N (doubled L)) :
    |localTerm β θ d (site L (b, x)) U - localTerm β θ d x (split N L U b)| ≤
      (12 * β + 1) * seam x := by
  by_cases hx : ∀ i, x i ≠ -1
  · rw [interior d b x hx U, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (seam_nonneg x)
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 12 * β + 1) (seam_ge hi))
  obtain ⟨a, b'⟩ := localTerm_bound hN hβ hθ hs d (site L (b, x)) U
  obtain ⟨c, e⟩ := localTerm_bound hN hβ hθ hs d x (split N L U b)
  exact abs_le.mpr ⟨by linarith only [a, e], by linarith only [b', c]⟩

private def cut (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β θ : ℝ) (d : Direction) (U : GaugeConfig N (doubled L)) :=
  ∑ b : Label, exponent β θ d (split N L U b)

private theorem exponent_error (hN : 1 ≤ N) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hs : θ * Real.exp (2 * β) ≤ 1) (d : Direction)
    (hL : ∀ i, 4 * (12 * β + 1) ≤ ε * (L i : ℝ)) (U : GaugeConfig N (doubled L)) :
    |exponent β θ d U - cut N L β θ d U| ≤
      Fintype.card (Site4D (doubled L)) * ε := by
  rw [exponent_eq, ← (site L).sum_comp (fun y => localTerm β θ d y U),
    Fintype.sum_prod_type, cut, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (b : Label) :
      |(∑ x : Site4D L, localTerm β θ d (site L (b, x)) U) -
        exponent β θ d (split N L U b)| ≤ ε * Fintype.card (Site4D L) := by
    rw [exponent_eq, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => local_error hN hβ hθ hs d b x U).trans (seam_bound hL))
  refine (Finset.sum_le_sum (fun b _ => hb b)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_eq, Nat.cast_mul]
  ring

private theorem cut_int (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β θ : ℝ) (d : Direction) :
    (∫ U, Real.exp (cut N L β θ d U) ∂(configHaar N (doubled L))) =
      modifiedZ N L β θ d ^ Fintype.card Label := by
  simp_rw [cut, Real.exp_sum]
  have he := (split_haar N L).integral_comp (split N L).measurableEmbedding
    (fun F => ∏ b : Label, Real.exp (exponent β θ d (F b)))
  refine he.trans ?_
  exact integral_fintype_prod_eq_pow (fun V => Real.exp (exponent β θ d V))

private theorem integral_compare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {K : ℝ} (hf : Integrable (fun U => Real.exp (f U)) μ)
    (hg : Integrable (fun U => Real.exp (g U)) μ) (h : ∀ U, f U - g U ≤ K) :
    (∫ U, Real.exp (f U) ∂μ) ≤ Real.exp K * ∫ U, Real.exp (g U) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hf (hg.const_mul _)
  intro U
  change Real.exp (f U) ≤ Real.exp K * Real.exp (g U)
  rw [← Real.exp_add, Real.exp_le_exp]
  exact sub_le_iff_le_add.mp (h U)

theorem compareZ (hN : 1 ≤ N) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hs : θ * Real.exp (2 * β) ≤ 1) (d : Direction)
    (hL : ∀ i, 4 * (12 * β + 1) ≤ ε * (L i : ℝ)) :
    let R := Real.exp (Fintype.card (Site4D (doubled L)) * ε)
    modifiedZ N (doubled L) β θ d ≤ R * modifiedZ N L β θ d ^ Fintype.card Label ∧
    modifiedZ N L β θ d ^ Fintype.card Label ≤ R * modifiedZ N (doubled L) β θ d := by
  intro R
  have ha : Integrable (fun U => Real.exp (exponent β θ d U)) (configHaar N (doubled L)) :=
    (Real.continuous_exp.comp (continuous_exponent _ _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (cut N L β θ d) := by
    unfold cut
    apply continuous_finsetSum
    intro b _
    apply (continuous_exponent β θ d).comp
    apply continuous_pi
    rintro ⟨x, i⟩
    simp_rw [split_apply]
    exact continuous_apply _
  have hi : Integrable (fun U => Real.exp (cut N L β θ d U)) (configHaar N (doubled L)) :=
    (Real.continuous_exp.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := exponent_error hN hβ hθ hs d hL
  rw [← cut_int]
  exact ⟨integral_compare ha hi fun U => (abs_le.mp (he U)).2,
    integral_compare hi ha fun U => by linarith only [(abs_le.mp (he U)).1]⟩

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
