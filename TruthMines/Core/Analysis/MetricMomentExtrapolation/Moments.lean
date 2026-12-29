/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Definitions
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace TruthMines.Core.Analysis.MetricMomentExtrapolation

open scoped BigOperators
open Finset

variable {ι : Type} [Fintype ι]

/-- Finite weighted mean, using the native dot product. -/
abbrev mean (w f : ι → ℝ) : ℝ := dotProduct w f

/-- Weights of a finite probability vector, viewed in the native standard simplex. -/
abbrev Prob (w : ι → ℝ) : Prop :=
  w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι => (t.weights : ι → ℝ))

theorem prob_iff {w : ι → ℝ} : Prob w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  unfold Prob
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp

private theorem mean_mono {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  dotProduct_le_dotProduct_of_nonneg_left h hw

private theorem mean_nonneg {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ mean w f :=
  dotProduct_nonneg_of_nonneg hw hf

@[simp] theorem mean_const {w : ι → ℝ} (hw : Prob w) (a : ℝ) :
    mean w (fun _ => a) = a := by
  simp [mean, dotProduct, ← sum_mul, (prob_iff.mp hw).2]

private theorem mean_add (w f g : ι → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  exact dotProduct_add w f g

private theorem mean_sub (w f g : ι → ℝ) :
    mean w (fun i => f i - g i) = mean w f - mean w g := by
  exact dotProduct_sub w f g

private theorem mean_mul_const (w f : ι → ℝ) (c : ℝ) :
    mean w (fun i => c * f i) = c * mean w f := by
  exact dotProduct_smul c w f

theorem abs_mean_le {w f : ι → ℝ} (hw : Prob w) :
    |mean w f| ≤ mean w (fun i => |f i|) := by
  unfold mean dotProduct
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro i _
  rw [abs_mul, abs_of_nonneg ((prob_iff.mp hw).1 i)]

theorem mean_rpow_le {w f : ι → ℝ} (hw : Prob w) (hf : ∀ i, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    mean w f ^ q ≤ mean w (fun i => f i ^ q) := by
  unfold mean dotProduct
  exact Real.rpow_arith_mean_le_arith_mean_rpow univ w f (fun i _ => (prob_iff.mp hw).1 i)
    (prob_iff.mp hw).2 (fun i _ => hf i) hq

theorem rpow_add_bound {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a+b)^q ≤ (2:ℝ)^(q-1)*(a^q+b^q) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hq

theorem rpow_three_bound {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hq : 1 ≤ q) :
    (a+b+c)^q ≤ (3:ℝ)^(q-1)*(a^q+b^q+c^q) := by
  let z : Fin 3 → ℝ := ![a,b,c]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ z i := by
    intro i _
    fin_cases i <;> simp [z, ha, hb, hc]
  simpa [z, Fin.sum_univ_succ, Finset.card_univ, add_assoc] using
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := z) hq hz

variable {n : ℕ}

def vertexMean (f : Fin n → ℝ) : ℝ := (∑ i, f i) / n

def uniformWeight (n : ℕ) : Fin n → ℝ := fun _ => (n:ℝ)⁻¹

def pairWeight (n : ℕ) : Fin n × Fin n → ℝ := fun _ => ((n:ℝ)^2)⁻¹

def stepWeight {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n × Fin n → ℝ :=
  fun ij => A ij.1 ij.2 / n

theorem vertex_eq_mean (f : Fin n → ℝ) : vertexMean f = mean (uniformWeight n) f := by
  simp [vertexMean,mean,dotProduct,uniformWeight,div_eq_mul_inv, mul_comm, ← sum_mul]

theorem pair_eq_mean (f : Fin n → Fin n → ℝ) :
    pairMean f = mean (pairWeight n) (fun ij => f ij.1 ij.2) := by
  simp [pairMean,mean,dotProduct,pairWeight,Fintype.sum_prod_type, div_eq_mul_inv, mul_comm, ← sum_mul]

theorem step_eq_mean (A f : Fin n → Fin n → ℝ) :
    stepMean A f = mean (stepWeight A) (fun ij => f ij.1 ij.2) := by
  simp_rw [stepMean,mean,dotProduct,stepWeight,Fintype.sum_prod_type, div_eq_mul_inv]
  simp_rw [mul_right_comm _ ((n:ℝ)⁻¹), ← sum_mul]

theorem uniform_prob (hn : 0 < n) : Prob (uniformWeight n) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply prob_iff.mpr
  constructor
  · intro i; unfold uniformWeight; positivity
  · simp [uniformWeight, h]

theorem pair_prob (hn : 0 < n) : Prob (pairWeight n) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply prob_iff.mpr
  constructor
  · intro i; unfold pairWeight; positivity
  · simp [pairWeight, Fintype.card_prod, pow_two]
    field_simp

theorem step_prob (hn : 0 < n) {A : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A) :
    Prob (stepWeight A) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply prob_iff.mpr
  constructor
  · intro i; unfold stepWeight; positivity [hA.nonneg i.1 i.2]
  · simp [stepWeight, Fintype.sum_prod_type, ← sum_div, hA.sum_row, h]

theorem vertex_pair (f : Fin n → Fin n → ℝ) :
    pairMean f = vertexMean (fun i => vertexMean (f i)) := by
  simp [pairMean,vertexMean, ← sum_div, div_div, pow_two]

theorem vertex_const (hn : 0 < n) (a : ℝ) : vertexMean (fun _ : Fin n => a) = a := by
  rw [vertex_eq_mean,mean_const (uniform_prob hn)]

theorem vertex_add (f g : Fin n → ℝ) :
    vertexMean (fun i => f i + g i) = vertexMean f + vertexMean g := by
  simp_rw [vertex_eq_mean,mean_add]

theorem vertex_sub (f g : Fin n → ℝ) :
    vertexMean (fun i => f i - g i) = vertexMean f - vertexMean g := by
  simp_rw [vertex_eq_mean,mean_sub]


theorem vertex_mono {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) :
    vertexMean f ≤ vertexMean g := by
  rw [vertex_eq_mean,vertex_eq_mean]
  exact mean_mono (fun _ => by unfold uniformWeight; positivity) h

theorem vertex_nonneg {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ vertexMean f := by
  exact div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

theorem pair_const (hn : 0 < n) (a : ℝ) : pairMean (fun _ _ : Fin n => a) = a := by
  rw [pair_eq_mean,mean_const (pair_prob hn)]

theorem pair_add (f g : Fin n → Fin n → ℝ) :
    pairMean (fun i j => f i j + g i j) = pairMean f + pairMean g := by
  simp_rw [pair_eq_mean,mean_add]


theorem pair_mul_const (f : Fin n → Fin n → ℝ) (a : ℝ) :
    pairMean (fun i j => a * f i j) = a * pairMean f := by
  simp_rw [pair_eq_mean,mean_mul_const]

theorem pair_mono {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairMean f ≤ pairMean g := by
  rw [pair_eq_mean,pair_eq_mean]
  exact mean_mono (fun _ => by unfold pairWeight; positivity) (fun ij => h ij.1 ij.2)

theorem pair_nonneg {f : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ pairMean f := by
  rw [pair_eq_mean]
  exact mean_nonneg (fun _ => by unfold pairWeight; positivity) (fun ij => h ij.1 ij.2)

theorem pair_fst (hn : 0 < n) (f : Fin n → ℝ) :
    pairMean (fun i _ => f i) = vertexMean f := by
  rw [vertex_pair]
  simp_rw [vertex_const hn]

theorem pair_snd (hn : 0 < n) (f : Fin n → ℝ) :
    pairMean (fun _ j => f j) = vertexMean f := by
  rw [vertex_pair, vertex_const hn]

theorem pair_swap (f : Fin n → Fin n → ℝ) :
    pairMean (fun i j => f j i) = pairMean f := by
  unfold pairMean; rw [sum_comm]


theorem step_add (A f g : Fin n → Fin n → ℝ) :
    stepMean A (fun i j => f i j + g i j) = stepMean A f + stepMean A g := by
  simp_rw [step_eq_mean,mean_add]

theorem step_mul_const (A f : Fin n → Fin n → ℝ) (a : ℝ) :
    stepMean A (fun i j => a * f i j) = a * stepMean A f := by
  simp_rw [step_eq_mean,mean_mul_const]

theorem step_mono {A f g : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (h : ∀ i j, f i j ≤ g i j) : stepMean A f ≤ stepMean A g := by
  rw [step_eq_mean,step_eq_mean]
  exact mean_mono (fun ij => by unfold stepWeight; positivity [hA.nonneg ij.1 ij.2])
    (fun ij => h ij.1 ij.2)

theorem step_nonneg {A f : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (h : ∀ i j, 0 ≤ f i j) : 0 ≤ stepMean A f := by
  rw [step_eq_mean]
  exact mean_nonneg (fun ij => by unfold stepWeight; positivity [hA.nonneg ij.1 ij.2])
    (fun ij => h ij.1 ij.2)

theorem step_fst {A : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (f : Fin n → ℝ) : stepMean A (fun i _ => f i) = vertexMean f := by
  simp [stepMean, vertexMean, ← sum_mul, hA.sum_row]

theorem step_swap {A : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (f : Fin n → Fin n → ℝ) : stepMean A (fun i j => f j i) = stepMean A f := by
  unfold stepMean
  conv_lhs => rw [sum_comm]
  simp_rw [hA.apply_symm]

theorem step_snd {A : Fin n → Fin n → ℝ} (hA : SymmetricStochastic A)
    (f : Fin n → ℝ) : stepMean A (fun _ j => f j) = vertexMean f := by
  exact (step_swap hA (fun i _ => f i)).trans (step_fst hA f)

theorem abs_vertex_le (hn : 0 < n) (f : Fin n → ℝ) :
    |vertexMean f| ≤ vertexMean (fun i => |f i|) := by
  simp_rw [vertex_eq_mean]; exact abs_mean_le (uniform_prob hn)

theorem vertex_jensen (hn : 0 < n) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    vertexMean f ^ q ≤ vertexMean (fun i => f i ^ q) := by
  simp_rw [vertex_eq_mean]; exact mean_rpow_le (uniform_prob hn) hf hq

theorem pair_jensen (hn : 0 < n) {f : Fin n → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) {q : ℝ} (hq : 1 ≤ q) :
    pairMean f ^ q ≤ pairMean (fun i j => f i j ^ q) := by
  simp_rw [pair_eq_mean]; exact mean_rpow_le (pair_prob hn) (fun ij => hf ij.1 ij.2) hq

theorem step_jensen {A : Fin n → Fin n → ℝ} (hn : 0 < n)
    (hA : SymmetricStochastic A) {f : Fin n → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) {q : ℝ} (hq : 1 ≤ q) :
    stepMean A f ^ q ≤ stepMean A (fun i j => f i j ^ q) := by
  simp_rw [step_eq_mean]; exact mean_rpow_le (step_prob hn hA) (fun ij => hf ij.1 ij.2) hq

end TruthMines.Core.Analysis.MetricMomentExtrapolation
