module

public import TruthMines.Results.TwistDensity.Rectangle
import all TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Overlap

/-! # Sampling the box with a local multiplicity bound -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic
open Finset MeasureTheory Complex
open scoped Classical

variable {ι : Type*} {B : Box} {σ W : ℝ} {S : Finset ι}

private theorem sum_rect (b t : ι → ℝ)
    (hb : ∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) (ht : ∀ i ∈ S, |t i| ≤ B.H)
    (hw : ∀ u : ℝ, ((S.filter fun i => |t i - u| ≤ 1).card : ℝ) ≤ W)
    (f : ℂ → ℂ) (hf : Continuous f) :
    (∑ i ∈ S, inghamRectangleNormSquare f (b i) (t i) 1) ≤ W * rect B σ f := by
  let R (i : ι) := Set.Icc (b i) (b i+1) ×ˢ Set.Icc (t i) (t i+1)
  let D := Set.Icc σ 2 ×ˢ Set.Icc (-(B.H+1)) (B.H+1)
  let F (p : ℝ × ℝ) := ‖f ((p.1 : ℂ) + (p.2 : ℂ)*I)‖ ^ 2
  have hF : Continuous F := by unfold F; fun_prop
  have hi : IntegrableOn F D (volume.prod volume : Measure (ℝ × ℝ)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hRD (i : ι) (hi : i ∈ S) : R i ⊆ D := by
    obtain ⟨hl,hr⟩ := hb i hi
    obtain ⟨htl,htr⟩ := abs_le.mp (ht i hi)
    exact Set.prod_mono (Set.Icc_subset_Icc hl (by linarith))
      (Set.Icc_subset_Icc (by linarith) (by linarith))
  have he := ingham_weighted_setIntegral_le (C := W) S (fun _ => 1) R D
    (measurableSet_Icc.prod measurableSet_Icc) hi (fun p _ => sq_nonneg _)
    (fun _ _ => measurableSet_Icc.prod measurableSet_Icc) hRD (fun p _ => by
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (hw p.2)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi
      obtain ⟨his,hp⟩ := hi
      obtain ⟨hl,hr⟩ := Set.mem_Icc.mp hp.2
      exact mem_filter.mpr ⟨his, abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  have hrect (i : ι) : (∫ p in R i, F p ∂(volume.prod volume : Measure (ℝ × ℝ))) =
      inghamRectangleNormSquare f (b i) (t i) 1 := integral_rect f hf _ _ _ _
  simp only [one_mul, hrect] at he
  rw [show (∫ p in D,F p ∂(volume.prod volume : Measure (ℝ × ℝ))) = rect B σ f from
    integral_rect f hf _ _ _ _] at he
  exact he

abbrev Index := Σ q : ℕ, DirichletCharacter ℂ q

def indices (B : Box) : Finset Index :=
  B.D.sigma fun q => univ.filter fun χ : DirichletCharacter ℂ q => χ.IsPrimitive

def eval (N : ℕ) (a : ℕ → ℂ) (j : Index) : ℂ → ℂ := inghamPolynomial j.2 N a

def derivCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ := a n * (-(Real.log n : ℂ))

structure Grid (B : Box) (S : Finset ι) (j : ι → Index) (b t : ι → ℝ) (σ W : ℝ) : Prop where
  rows : ∀ i ∈ S, j i ∈ indices B
  abscissa : ∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1
  ordinate : ∀ i ∈ S, |t i| ≤ B.H
  mass : ∀ y : Index, ∀ u : ℝ,
    (((S.filter fun i => j i = y).filter fun i => |t i - u| ≤ 1).card : ℝ) ≤ W

variable {j : ι → Index} {b t : ι → ℝ}

theorem Grid.rectangles (g : Grid B S j b t σ W) (N : ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ S, inghamRectangleNormSquare (eval N a (j i)) (b i) (t i) 1) ≤
    W * ∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      rect B σ (inghamPolynomial χ N a) := by
  rw [sum_sigma', ← sum_fiberwise_of_maps_to g.rows, mul_sum]
  apply sum_le_sum
  intro y _
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_rect b t
    (fun i hi => g.abscissa i (mem_filter.mp hi).1)
    (fun i hi => g.ordinate i (mem_filter.mp hi).1)
    (g.mass y) (eval N a y) (continuous_inghamPolynomial _ _ _))
  rw [(mem_filter.mp hi).2]

theorem Grid.discrete (g : Grid B S j b t σ W) (N : ℕ) (a : ℕ → ℂ)
    {C E : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (h : ∀ c : ℕ → ℂ, (∑ q ∈ B.D, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      rect B σ (inghamPolynomial χ N c)) ≤ C * cost B N σ c)
    (ha : cost B N σ a ≤ E) (ha' : cost B N σ (derivCoeff a) ≤ E)
    (ha'' : cost B N σ (derivCoeff (derivCoeff a)) ≤ E) :
    (∑ i ∈ S, ‖eval N a (j i) ((b i : ℂ) + (t i : ℂ) * I)‖ ^ 2) ≤ 16 * W * C * E := by
  have hu (c : ℕ → ℂ) (hc : cost B N σ c ≤ E) :
      (∑ i ∈ S, inghamRectangleNormSquare (eval N c (j i)) (b i) (t i) 1) ≤
        W * (C * E) := (g.rectangles N c).trans
    (mul_le_mul_of_nonneg_left ((h c).trans (mul_le_mul_of_nonneg_left hc hC)) hW)
  have hv (i : ι) := ingham_norm_sq_rectangle_le_integral
    (hasDerivAt_inghamPolynomial (j i).2 N a)
    (hasDerivAt_inghamPolynomial (j i).2 N (derivCoeff a))
    (continuous_inghamPolynomial _ _ _) (b i) (t i) (δ := 1) zero_lt_one
  refine le_trans (sum_le_sum fun i _ => hv i) ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h1 := hu a ha
  have h2 := hu _ ha'
  have h3 := hu _ ha''
  unfold eval derivCoeff at *
  linarith

end TruthMines.Results.TwistDensity
