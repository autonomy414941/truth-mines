module

public import TruthMines.Results.IndependentBases.HalfPlanes
public import TruthMines.Results.PadicDynamics.Elimination
public import TruthMines.Results.PadicDynamics.Extraction

/-!
# Simultaneous reduction to independent blocks

Clear the same denominator for all half-planes, all precisions and
all expressions in a table. Only the positions of the bounding lines
can change. Their directions are preserved.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  {x : A → ℕ → K} {c : ℕ → A → ℕ → K} {u : ℕ → ℕ → K}
  {v w : Place K} {p : ℝ × ℝ}

def form (x : A → ℕ → K) (c : ℕ → A → ℕ → K) (j : ℕ) := ∑ i, x i * c j i

def uses (v w : Place K) (p : ℝ × ℝ) (x : A → ℕ → K) (u : ℕ → ℕ → K) :=
  ∃ c, (∀ a, controlled v w p (fun j => c j a)) ∧ ∀ j, atScale (u j) = atScale (form x c j)

theorem moderate_form (hm : ∀ i, Moderate (x i))
    (hc : ∀ i, controlled v w p (fun j => c j i)) (j : ℕ) :
    Moderate (form x c j) :=
  Moderate.sum (fun i => (hm i).mul (coeff_moderate ((hc i).coefficient j)))

private theorem uses.reduce (h : uses v w p x u) {b : A → ℕ → K}
    (hb : ∀ i, b i ∈ coeff K) (he : atScale (∑ i, x i * b i) = 0) (k : A) :
    uses v w p (fun i : {i // i ≠ k} => x i) (fun j => u j * b k) := by
  obtain ⟨c,hc,hu⟩ := h
  refine ⟨fun j => PadicDynamics.reduce b k (c j),fun i => ?_,fun j => ?_⟩
  · simp only [PadicDynamics.reduce, mul_comm (b i)]
    exact ((hc i).mul (hb k)).sub ((hc k).mul (hb i))
  · simp only [form,reduced_sum he k,map_mul,hu]

theorem clear_denominator {A : Type} [Fintype A] {x : A → ℕ → K} (hm : ∀ i, Moderate (x i)) :
    ∃ (I : Type) (_ : Fintype I) (z : I → ℕ → K) (d : ℕ → K),
      (∀ i, Moderate (z i)) ∧ Free z ∧ d ∈ coeff K ∧ atScale d ≠ 0 ∧
        ∀ ⦃v w : Place K⦄ ⦃p : ℝ × ℝ⦄ ⦃u⦄, uses v w p x u →
          uses v w p z (fun j => u j * d) := by
  by_cases hx : Free x
  · refine ⟨A,inferInstance,x,1,hm,hx,coeff_mem (shifts K).one_mem,
      shift_ne (shifts K).one_mem,fun v w p u hu => ?_⟩
    simpa only [mul_one] using hu
  unfold Free FreeOn at hx
  push Not at hx
  obtain ⟨b,hb,he,k,hk⟩ := hx
  obtain ⟨I,hI,z,d,hz,hf,hd,hn,h⟩ := clear_denominator
    (x := fun i : {i // i ≠ k} => x i) (fun i => hm i)
  refine ⟨I,hI,z,b k * d,hz,hf,coeff_mul (hb k) hd,?_,fun v w p u hu => ?_⟩
  · intro h'
    obtain ⟨n,h₁,h₂,h₃⟩ := ((ne_along hk).and ((ne_along hn).and
      (atScale_eq.mp (h'.trans (map_zero _).symm)))).exists
    exact mul_ne_zero h₁ h₂ h₃
  · simpa only [mul_assoc] using h (hu.reduce hb he k)
termination_by Fintype.card A
decreasing_by exact Fintype.card_subtype_lt (x := k) (not_not.mpr rfl)

/-- A sufficiently small linear combination with free blocks forces a
given rate bound on each coefficient, uniformly over all coefficients. -/
theorem extract_on {S : Submonoid (ℕ → K)} (hS : S ≤ shifts K) (v : Place K)
    (hm : ∀ i, Moderate (x i)) (hf : FreeOn S x) (r : ℝ) :
    ∃ s : ℝ, ∀ b : A → ℕ → K, (∀ i, b i ∈ coeffOn S) →
      (∑ i, x i * b i) ∈ slower v s → ∀ i, b i ∈ slower v r := by
  have hM {u : ℕ → K} (hu : u ∈ coeffOn S) : Moderate u :=
    coeff_moderate (Submodule.span_mono (show (S : Set (ℕ → K)) ⊆ shifts K from hS) hu)
  by_cases hn : ∃ i, atScale (x i) ≠ 0
  · obtain ⟨W,_,h⟩ := PadicDynamics.FreeOn.accuracy hf hS hm hn v (1 - r)
    refine ⟨-W,fun b hb ht i => ⟨hM (hb i),fun hi => ?_⟩⟩
    have hu := tiny_of_below ht
    rw [neg_neg] at hu
    have hl := rate_le_of_tiny (hM (hb i)) (h b hb hu i) hi
    linarith
  push Not at hn
  refine ⟨0,fun b hb _ i => ⟨hM (hb i),fun hi => (hi (hf b hb ?_ i)).elim⟩⟩
  simp only [map_sum,map_mul,hn,zero_mul,Finset.sum_const_zero]

/-- A sufficiently small linear combination with free blocks forces a
given rate bound on each coefficient, uniformly over all coefficients. -/
theorem extract (v : Place K) (hm : ∀ i, Moderate (x i)) (hf : Free x) (r : ℝ) :
    ∃ s : ℝ, ∀ b : A → ℕ → K, (∀ i, b i ∈ coeff K) →
      (∑ i, x i * b i) ∈ slower v s → ∀ i, b i ∈ slower v r :=
  extract_on (S := shifts K) le_rfl v hm hf r

theorem extract_coherent (hm : ∀ i, Moderate (x i)) (hf : Free x)
    (hc : ∀ i, controlled v w p (fun j => c j i)) (hu : coherent v (form x c))
    (i : A) : coherent v (fun j => c j i) := by
  intro r
  obtain ⟨s,h⟩ := extract v hm hf r
  filter_upwards [hu s] with j hj
  filter_upwards [hj] with k hk
  refine h (fun i => c j i - c k i)
    (fun i => Submodule.sub_mem _ ((hc i).coefficient _) ((hc i).coefficient _)) ?_ i
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact hk

theorem extract_small (hm : ∀ i, Moderate (x i)) (hf : Free x)
    (hc : ∀ j i, c j i ∈ coeff K) (hu : negligible v (form x c))
    (i : A) : negligible v (fun j => c j i) := by
  intro r
  obtain ⟨s,h⟩ := extract v hm hf r
  exact (hu s).mono fun j hj => h (c j) (hc j) hj i

end TruthMines.IndependentBases
