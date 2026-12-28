module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileEntropyAndGaussianCoupling

/-!
# Adding a soft source for one plaquette orientation

Retain the original Wilson action in the probability law. A bounded
auxiliary source for exp(B) is used only to compare pressures. Write
the perturbed exponent as a sum of local terms.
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

abbrev Direction := {d : Fin 4 × Fin 4 // d.1 < d.2}

def face (x : Site4D L) (d : Direction) : Plaquette4D L := ⟨(x, d.1), d.2⟩

def obs (β : ℝ) (d : Direction) (x : Site4D L) (U : GaugeConfig N L) :=
  Real.exp (torusPlaqDefect β (face x d) U)

omit [∀ i, NeZero (L i)] in
theorem continuous_obs (β : ℝ) (d : Direction) (x : Site4D L) :
    Continuous (obs (N := N) β d x) :=
  Real.continuous_exp.comp (continuous_torusPlaqDefect _ _)

omit [∀ i, NeZero (L i)] in
theorem obs_bound (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D L)
    (U : GaugeConfig N L) : torusPlaqDefect β p U ≤ 2 * β := by
  have ht := (abs_le.mp (abs_re_trace_le_dim_of_mem_unitaryGroup
    (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)).1
  have hd : -(1 : ℝ) ≤ (plaquetteHolonomy U p).1.trace.re / (N : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < N)]
    simpa only [neg_mul, one_mul] using ht
  rw [torusPlaqDefect, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hd]) hβ

def source (β : ℝ) (d : Direction) (U : GaugeConfig N L) := ∑ x : Site4D L, obs β d x U

theorem continuous_source (β : ℝ) (d : Direction) :
    Continuous (source (N := N) (L := L) β d) :=
  continuous_finsetSum _ fun x _ => continuous_obs _ _ x

def localTerm (β θ : ℝ) (d : Direction) (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  θ * obs β d x U - ∑ e : Direction, torusPlaqDefect β (face x e) U

omit [∀ i, NeZero (L i)] in
theorem localTerm_bound (hN : 1 ≤ N) {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hs : θ * Real.exp (2 * β) ≤ 1) (d : Direction) (x : Site4D L) (U : GaugeConfig N L) :
    -(12 * β) ≤ localTerm β θ d x U ∧ localTerm β θ d x U ≤ 1 := by
  have h1 : 0 ≤ θ * obs β d x U := mul_nonneg hθ (Real.exp_pos _).le
  have h2 : θ * obs β d x U ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (obs_bound hN hβ _ U)) hθ).trans hs
  have h3 : 0 ≤ ∑ e : Direction, torusPlaqDefect β (face x e) U :=
    Finset.sum_nonneg fun e _ => torusPlaqDefect_nonneg hN hβ _ _
  have h4 : (∑ e : Direction, torusPlaqDefect β (face x e) U) ≤ 12 * β := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => obs_bound hN hβ (face x e) U)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card Direction = 6 by decide,
      nsmul_eq_mul]
    push_cast
    linarith
  unfold localTerm
  constructor <;> linarith

private def faces (L : Fin 4 → ℕ) : Site4D L × Direction ≃ Plaquette4D L where
  toFun p := face p.1 p.2
  invFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def exponent (β θ : ℝ) (d : Direction) (U : GaugeConfig N L) :=
  θ * source β d U - wilsonAction β U

theorem continuous_exponent (β θ : ℝ) (d : Direction) :
    Continuous (exponent (N := N) (L := L) β θ d) :=
  (continuous_const.mul (continuous_source _ _)).sub (continuous_wilsonAction _)

theorem exponent_eq (β θ : ℝ) (d : Direction) (U : GaugeConfig N L) :
    exponent β θ d U = ∑ x, localTerm β θ d x U := by
  have ht := (faces L).sum_comp (fun p => torusPlaqDefect β p U)
  rw [Fintype.sum_prod_type] at ht
  rw [exponent, source, Finset.mul_sum, wilsonAction, Finset.mul_sum]
  simp only [localTerm, Finset.sum_sub_distrib]
  exact congrArg (_ - ·) ht.symm

def modifiedZ (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β θ : ℝ) (d : Direction) :=
  ∫ U : GaugeConfig N L, Real.exp (exponent β θ d U) ∂(configHaar N L)

theorem modifiedZ_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β : ℝ) (d : Direction) :
    modifiedZ N L β 0 d = partitionFunction N L β := by
  simp only [modifiedZ, exponent, zero_mul, zero_sub, partitionFunction, boltzmannWeight]

theorem modifiedZ_eq (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β θ : ℝ) (d : Direction) :
    modifiedZ N L β θ d =
      (∫ U, Real.exp (θ * source β d U) ∂(wilsonMeasure N L β)) * partitionFunction N L β := by
  rw [integral_wilsonMeasure, wilsonExpectation,
    div_mul_cancel₀ _ (partitionFunction_pos N L β).ne']
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change Real.exp (θ * source β d U - wilsonAction β U) =
    Real.exp (θ * source β d U) * Real.exp (-wilsonAction β U)
  rw [sub_eq_add_neg, Real.exp_add]

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
