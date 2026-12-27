module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCornerHaar

/-!
# Local duals for the covariance matrix of all Wilson plaquettes

The price of deleting the faces through the two tips is local.
After the deletion, one Haar projection extracts the coefficient of
the target plaquette. No uniform lower bound on the global density
is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner

open _root_.MeasureTheory WilsonGradient WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def cost (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig 2 L) :=
  β * ∑ q ∈ S, plaquetteActionDefect U q

def dual (β : ℝ) (p : Plaquette4D L) (U : GaugeConfig 2 L) :=
  Real.exp (cost β (starFaces p) U) * u p U

def removed (β : ℝ) (p : Plaquette4D L) (U : GaugeConfig 2 L) :=
  Real.exp (-cost β (starFaces p)ᶜ U)

theorem continuous_cost (β : ℝ) (S : Finset (Plaquette4D L)) :
    Continuous (cost β S) :=
  continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_plaquetteActionDefect q)

theorem continuous_dual (β : ℝ) (p : Plaquette4D L) :
    Continuous (dual β p) :=
  (Real.continuous_exp.comp (continuous_cost β (starFaces p))).mul (continuous_u p)

theorem continuous_removed (β : ℝ) (p : Plaquette4D L) :
    Continuous (removed β p) := Real.continuous_exp.comp (continuous_cost β (starFaces p)ᶜ).neg

theorem fixed_cost {e : Link4D L} {S : Finset (Plaquette4D L)}
    (he : e ∉ occupiedLinks S) (β : ℝ) : Fixed e (cost β S) := by
  intro a U
  apply congrArg (β * ·)
  apply Finset.sum_congr rfl
  intro q hq
  have hu := plaquetteHolonomy_eq_of_edge_agreement q (fun i =>
    turn_other (fun h => he (mem_occupiedLinks.mpr ⟨q,hq,i,h⟩)) a U)
  unfold plaquetteActionDefect
  rw [hu]

theorem fixed_dual {p : Plaquette4D L} {e : Link4D L}
    (he : e ∉ occupiedLinks (starFaces p)) (β : ℝ) : Fixed e (dual β p) := by
  have hf : ∀ i, plaquetteEdge p i ≠ e :=
    fun i hi => he (mem_occupiedLinks.mpr ⟨p,self_mem p,i,hi⟩)
  intro a U
  unfold dual
  rw [fixed_cost he β a U, fixed_u hf a U]

theorem fixed_removed {p : Plaquette4D L} {e : Link4D L}
    (he : e ∈ tips p) (β : ℝ) : Fixed e (removed β p) := by
  have hv : e ∉ occupiedLinks (starFaces p)ᶜ := by
    intro h
    obtain ⟨q,hq,i,hi⟩ := mem_occupiedLinks.mp h
    exact Finset.mem_compl.mp hq ((mem_sourceFaces _ _).mpr ⟨i,hi.symm ▸ he⟩)
  intro a U
  unfold removed
  rw [fixed_cost hv β a U]

theorem strip (β : ℝ) (p : Plaquette4D L) (U : GaugeConfig 2 L) :
    Real.exp (cost β (starFaces p) U) * boltzmannWeight β U = removed β p U := by
  unfold removed boltzmannWeight cost
  have hs : wilsonAction β U = β * ∑ q, plaquetteActionDefect U q := rfl
  rw [← Real.exp_add,hs, ← Finset.sum_add_sum_compl (starFaces p) (plaquetteActionDefect U)]
  congr 1
  ring

theorem cost_bounds {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D L) (U : GaugeConfig 2 L) :
    0 ≤ cost β (starFaces p) U ∧ cost β (starFaces p) U ≤ 24 * β := by
  have hp : ∀ q, 0 ≤ plaquetteActionDefect U q ∧ plaquetteActionDefect U q ≤ 2 :=
    fun q => plaquetteActionDefect_bounds (by decide) U q
  unfold cost
  refine ⟨mul_nonneg hβ (Finset.sum_nonneg fun q _ => (hp q).1), ?_⟩
  rw [mul_comm 24]
  apply mul_le_mul_of_nonneg_left _ hβ
  calc
    _ ≤ ∑ _q ∈ starFaces p, (2:ℝ) := Finset.sum_le_sum fun q _ => (hp q).2
    _ = ((starFaces p).card:ℝ)*2 := by simp
    _ ≤ 24 := by linarith only [show ((starFaces p).card:ℝ) ≤ 12 by
                                  exact_mod_cast starFaces_card p]

theorem sq_dual {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D L) (U : GaugeConfig 2 L) :
    (dual β p U)^2 ≤ Real.exp (24 * β) * (dual β p U * u p U) := by
  unfold dual
  have he := Real.exp_le_exp.mpr (cost_bounds hβ p U).2
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (Real.exp_pos (cost β (starFaces p) U)).le (sq_nonneg (u p U)))]

theorem dual_integral (β : ℝ) (p : Plaquette4D L) (g : GaugeConfig 2 L → ℝ) :
    ∫ U, dual β p U * g U ∂wilsonMeasure 2 L β =
      (∫ U, removed β p U * (u p U * g U) ∂configHaar 2 L) /
      partitionFunction 2 L β := by
  rw [integral_wilsonMeasure,wilsonExpectation]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [← strip]
  unfold dual
  ring

variable (hL : ∀ i, 2 ≤ L i) (β : ℝ)

include hL

theorem orthogonal {p : Plaquette4D L} {e : Link4D L} (he : e ∈ tips p)
    {g : GaugeConfig 2 L → ℝ} (hg : Continuous g) (hf : Fixed e g) :
    ∫ U, dual β p U * g U ∂wilsonMeasure 2 L β = 0 := by
  have hi := project hL he ((continuous_removed β p).mul hg)
    ((fixed_removed he β).mul hf) id continuous_id
  simp only [id, mean_zero,mul_zero,Pi.mul_apply] at hi
  rw [dual_integral, ← zero_div (partitionFunction 2 L β), ← hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  ring

theorem dual_zero (p : Plaquette4D L) :
    (∫ U, dual β p U ∂wilsonMeasure 2 L β) = 0 := by
  simpa using orthogonal hL β (left_mem p) (g := fun _ => 1)
    continuous_const (fun _ _ => rfl)

theorem dual_off {p q : Plaquette4D L} (h : q ≠ p) :
    ∫ U, dual β p U * u q U ∂wilsonMeasure 2 L β = 0 := by
  obtain ⟨e,he,hf⟩ := outside_tip hL h
  exact orthogonal hL β he (continuous_u q) (fixed_u hf)

theorem dual_distant {p q : Plaquette4D L} (h : p ∉ neighbors q) :
    ∫ U, dual β p U * dual β q U ∂wilsonMeasure 2 L β = 0 :=
  orthogonal hL β (left_mem p) (continuous_dual β q) (fixed_dual (outside_neighbor h) β)

theorem dual_on (hβ : 0 ≤ β) (p : Plaquette4D L) :
    1/4 ≤ ∫ U, dual β p U * u p U ∂wilsonMeasure 2 L β := by
  have hs : partitionFunction 2 L β ≤ ∫ U, removed β p U ∂configHaar 2 L := by
    apply integral_mono ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((continuous_removed β p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    intro U
    rw [← strip]
    exact le_mul_of_one_le_left (boltzmannWeight_pos β U).le
      (Real.one_le_exp_iff.mpr (cost_bounds hβ p U).1)
  have hi := project hL (left_mem p) (continuous_removed β p) (fixed_removed (left_mem p) β)
    (fun x => x^2) (continuous_id.pow 2)
  rw [dual_integral,le_div_iff₀ (partitionFunction_pos _ _ _)]
  simp only [mean_sq] at hi
  simp only [← sq]
  rw [hi]
  linarith only [hs]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner
