module

public import TruthMines.Results.IndependentBases.Reduction

/-!
# Limits common to two systems of shifts

Two approximation processes built from fixed block tables and
transverse half-planes of rates cannot have the same limit unless
that limit has a single representative of linear logarithmic height.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A B : Type} [Field K] [NumberField K] [Sampling] [Fintype A] [Fintype B]
  {x : A → ℕ → K} {y : B → ℕ → K} {u t : ℕ → ℕ → K}
  {v w : Place K} {p q : ℝ × ℝ}

theorem uses.moderate (hm : ∀ i, Moderate (x i)) (hu : uses v w p x u) (j : ℕ) :
    Moderate (u j) := by
  obtain ⟨c,hc,he⟩ := hu
  obtain ⟨H,hH,h⟩ := moderate_iff.mp (moderate_form hm hc j)
  refine moderate_iff.mpr ⟨H,hH,?_⟩
  filter_upwards [h,atScale_eq.mp (he j)] with n hn he'
  rwa [he']

theorem uses.left (hu : uses v w p x u) (y : B → ℕ → K) :
    uses v w p (Sum.elim x y) u := by
  obtain ⟨c,hc,he⟩ := hu
  refine ⟨fun j => Sum.elim (c j) 0, ?_,fun j => ?_⟩
  · rintro (a|b)
    · exact hc a
    · exact .zero _ _ _
  · simpa [form,Fintype.sum_sum_type] using he j

theorem uses.right (ht : uses v w q y t) (x : A → ℕ → K) :
    uses v w q (Sum.elim x y) t := by
  obtain ⟨c,hc,he⟩ := ht
  refine ⟨fun j => Sum.elim 0 (c j), ?_,fun j => ?_⟩
  · rintro (a|b)
    · exact .zero _ _ _
    · exact hc b
  · simpa [form,Fintype.sum_sum_type] using he j

theorem uses.sub (hu : uses v w p x u) (ht : uses v w p x t) :
    uses v w p x (fun j => u j - t j) := by
  obtain ⟨a,ha,ha'⟩ := hu
  obtain ⟨b,hb,hb'⟩ := ht
  refine ⟨fun j i => a j i - b j i,fun i => (ha i).sub (hb i),fun j => ?_⟩
  rw [map_sub,ha',hb']
  simp only [form,mul_sub,Finset.sum_sub_distrib,map_sub]

theorem common_limit (h : transverse p q)
    (hx : ∀ i, Moderate (x i)) (hy : ∀ i, Moderate (y i))
    (hu : uses v w p x u) (ht : uses v w q y t)
    (hc : coherent v u) (he : negligible v (fun j => u j - t j)) :
    stabilizes v u := by
  obtain ⟨I,hI,z,d,hz,hf,hd,hn,hred⟩ := clear_denominator (x := Sum.elim x y)
    (by rintro (i|i); exact hx i; exact hy i)
  obtain ⟨a,ha,ha'⟩ := hred (hu.left y)
  obtain ⟨b,hb,hb'⟩ := hred (ht.right x)
  have hc' := (hc.mul (coeff_moderate hd)).congr (moderate_form hz ha) ha'
  have he' : negligible v (form z (fun j i => a j i - b j i)) := by
    refine (he.mul (coeff_moderate hd)).congr (fun j => ?_) (fun j => ?_)
    · simp only [form,mul_sub,Finset.sum_sub_distrib]
      exact moderate_sub (moderate_form hz ha j) (moderate_form hz hb j)
    · rw [sub_mul,map_sub,ha',hb']
      simp only [form,mul_sub,Finset.sum_sub_distrib,map_sub]
  have hi := extract_small hz hf (fun j i => (coeff K).sub_mem
    ((ha i).coefficient j) ((hb i).coefficient j)) he'
  refine stabilizes.from_product (hu.moderate hx) (coeff_moderate hd) hn ha' ?_
  exact stabilizes.sum hz (c := a) fun i =>
    controlled.stable h (ha i) (hb i) (extract_coherent hz hf ha hc' i) (hi i)

/-- A positive comparison of the rates on one system suffices when
the limit at the first place is zero. -/
theorem move_limit {a : ℝ} (ha : 0 < a) (hx : ∀ i, Moderate (x i))
    (hu : uses v w (-a,1) x u) (he : negligible v u) : negligible w u := by
  obtain ⟨I,hI,z,d,hz,hf,hd,hn,hred⟩ := clear_denominator hx
  obtain ⟨b,hb,hb'⟩ := hred hu
  have he' := (he.mul (coeff_moderate hd)).congr (moderate_form hz hb) hb'
  have hi := extract_small hz hf (fun j i => (hb i).coefficient j) he'
  refine from_product (hu.moderate hx) (coeff_moderate hd) hn hb' ?_
  intro r
  filter_upwards [eventually_all.mpr
    (fun i => ((hb i).transfer ha (hi i)).mul (hz i) r)] with j hj
  exact Submodule.sum_mem _ fun i _ => by rw [mul_comm]; exact hj i

/-- Resolve a shifted sum on its original table, retaining a common
constraint on the pair of rates of every shift. -/
theorem shiftedBy_bands {S : Submonoid (ℕ → K)} (hs : S ≤ shifts K)
    {P : ℝ → ℝ → Prop} (h : ∀ f ∈ S, P (rate v f) (rate w f)) {z : ℕ → K}
    (hu : z ∈ shiftedBy S x) :
    ∃ c : A → ℕ → K, (∀ i, c i ∈ band v w P) ∧ (∑ i, x i * c i) = z := by
  unfold shiftedBy at hu
  induction hu using Submodule.span_induction with
  | zero => exact ⟨0,fun _ => Submodule.zero_mem _,by simp⟩
  | mem t ht =>
    obtain ⟨i,f,hf,rfl⟩ := ht
    refine ⟨Pi.single i f,fun k => ?_,?_⟩
    · rw [Pi.single_apply]
      split
      · exact Submodule.subset_span ⟨hs hf,h _ hf⟩
      · exact Submodule.zero_mem _
    · simp [Pi.single_apply]
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨a,ha,rfl⟩ := h₁
    obtain ⟨b,hb,rfl⟩ := h₂
    exact ⟨a+b, fun i => Submodule.add_mem _ (ha i) (hb i),
      by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]⟩
  | smul t _ _ h' =>
    obtain ⟨a,ha,rfl⟩ := h'
    exact ⟨t • a,fun i => Submodule.smul_mem _ _ (ha i),
      by simp only [Pi.smul_apply,mul_smul_comm,Finset.smul_sum]⟩

/-- A power-shift dictionary can be fed into either limit theorem. -/
theorem uses_of_shifted {S : Submonoid (ℕ → K)} (hs : S ≤ shifts K)
    (h : ∀ f ∈ S, region p 0 (rate v f) (rate w f)) (hu : ∀ j, u j ∈ shiftedBy S x) :
    uses v w p x u := by
  have hex (j : ℕ) := shiftedBy_bands hs h (hu j)
  choose c hc he using hex
  exact ⟨c,fun i => ⟨0,fun j => hc j i⟩,fun j => congrArg atScale (he j).symm⟩

end TruthMines.IndependentBases
