/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.HeightCompact
public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
public import TruthMines.Core.NumberTheory.Arith.Place.Product

/-! # The product-formula comparison of finite and infinite entry bounds -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set NumberField Topology
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Arith.Adele

variable {K : Type*} [Field K] [NumberField K]

/-- The actual finite-place part of the product height. -/
def finiteEntryHeight (x : Adele K) : ℝ :=
  ∏ᶠ v : FinPlace K,max 1 ((Place.fin v).moduleCharacter (x (.fin v)))

theorem finiteEntryHeight_le_height (x : Adele K) : finiteEntryHeight x ≤ x.height := by
  rw [Adele.height,Place.finprod_split x.finite_height]
  change finiteEntryHeight x≤_ * finiteEntryHeight x
  refine le_mul_of_one_le_left ?_ ?_
  · exact zero_le_one.trans (one_le_finprod fun _=>le_max_left _ _)
  · exact Finset.one_le_prod₀ fun _ _=>le_max_left _ _

theorem finiteEntryHeight_congr {x y : Adele K} (h : ∀ v : FinPlace K,x (.fin v)=y (.fin v)) :
    finiteEntryHeight x=finiteEntryHeight y := by
  apply finprod_congr
  intro v
  rw [h v]

private theorem arch_product_bound (x : Adele K) (H : ℝ) (_hH : 0≤H)
    (h : ∀ v : InfinitePlace K, ‖x (.inf v)‖≤H) :
    (∏ v : InfinitePlace K,(Place.inf v).moduleCharacter (x (.inf v)))≤H^(Module.finrank ℚ K) := by
  simp only [Place.moduleCharacter_def,Place.deg_inf]
  calc
    _ ≤ ∏ v : InfinitePlace K,H^v.mult :=
      Finset.prod_le_prod₀ (fun _ _=>by positivity)
        (fun v _=>pow_le_pow_left₀ (norm_nonneg _) (h v) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

/-- The finite and infinite bounds also bound the full actual additive
adele height, including entries that are zero. -/
theorem height_le_of_finite_arch (x : Adele K) (B H : ℝ) (hB : finiteEntryHeight x≤B)
    (hH : 1≤H) (h : ∀ v : InfinitePlace K,‖x (.inf v)‖≤H) :
    x.height≤B*H^(Module.finrank ℚ K) := by
  rw [Adele.height,Place.finprod_split x.finite_height]
  change (∏ v : InfinitePlace K,max 1 ((Place.inf v).moduleCharacter (x (.inf v))))*
    finiteEntryHeight x≤_
  have ha : (∏ v : InfinitePlace K,max 1 ((Place.inf v).moduleCharacter (x (.inf v))))≤
      H^(Module.finrank ℚ K) := by
    calc
      _ ≤ ∏ v : InfinitePlace K,H^v.mult := by
        apply Finset.prod_le_prod₀
        · intro v _
          exact zero_le_one.trans (le_max_left _ _)
        · intro v _
          apply max_le
          · exact one_le_pow₀ hH
          · simp only [Place.moduleCharacter_def,Place.deg_inf]
            exact pow_le_pow_left₀ (norm_nonneg _) (h v) _
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  rw [mul_comm B]
  exact mul_le_mul ha hB (by exact zero_le_one.trans (one_le_finprod fun _=>le_max_left _ _)) (by positivity)

/-- A nonzero rational entry subject to a uniformly bounded finite
height and archimedean exponential estimate cannot have arbitrarily
negative exponent. This is the exact normalized product formula. -/
theorem rational_entry_exponent_lowerBound (x : K) (hx : x≠0)
    (B H d : ℝ) (hB : 1≤B) (hH : 1≤H)
    (hf : finiteEntryHeight (algebraMap K (Adele K) x)≤B)
    (ha : ∀ v : InfinitePlace K,‖(algebraMap K (Adele K) x) (.inf v)‖≤H*Real.exp d) :
    - Real.log (B*H^(Module.finrank ℚ K))/(Module.finrank ℚ K:ℝ)≤d := by
  let z := algebraMap K (Adele K) x
  let t := Idele.diag (Units.mk0 x hx)
  have htz (v : Place K) : (t v : v.Completion)=z v := rfl
  have hfinite : Function.HasFiniteMulSupport (fun v : Place K=>v.moduleCharacter (z v)) := by
    simpa only [htz] using t.finite_moduleCharacter
  have hprod : ∏ᶠ v : Place K,v.moduleCharacter (z v)=1 := by
    have h : Idele.moduleCharacter t=1 := Idele.moduleCharacter_diag _
    simpa only [Idele.moduleCharacter_def,htz] using h
  rw [Place.finprod_split hfinite] at hprod
  have hfin : (∏ᶠ v : FinPlace K,(Place.fin v).moduleCharacter (z (.fin v)))≤B := by
    refine le_trans ?_ hf
    apply finprod_le_finprod₀
    · exact Function.HasFiniteMulSupport.comp_of_injective Place.fin_injective hfinite
    · intro v
      simp only [Place.moduleCharacter_def]
      positivity
    · exact Function.HasFiniteMulSupport.fun_comp_of_injective (g:=Place.fin (K:=K)) Place.fin_injective z.finite_height
    · intro v
      exact le_max_right _ _
  have harch := arch_product_bound z (H*Real.exp d) (by positivity) ha
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hH' : 0<H := zero_lt_one.trans_le hH
  have hdeg : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have h1 : 1≤(H*Real.exp d)^(Module.finrank ℚ K)*B := by
    rw [← hprod]
    exact mul_le_mul harch hfin (finprod_nonneg fun v=>by
      simp only [Place.moduleCharacter_def]; positivity) (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,mul_right_comm,mul_comm (H^_)] at h1
  have hlog := Real.log_le_log zero_lt_one h1
  rw [Real.log_one,Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp] at hlog
  exact (div_le_iff₀ hdeg).2 (by linarith)

theorem finite_rational_height_sublevel (B : ℝ) :
    {x : K | (algebraMap K (Adele K) x).height≤B}.Finite := by
  let P := Adele.principal K
  let C : Set (Adele K) := {x | x.height≤B}
  have hc := Adele.isCompact_height_le (K:=K) B
  have hclosed : IsClosed (P : Set (Adele K)) := P.isClosed_of_discreteTopology
  have hpc : IsCompact ((Subtype.val : P→Adele K) ⁻¹' C) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hf : ((Subtype.val : P→Adele K) ⁻¹' C).Finite := isCompact_iff_finite.mp hpc
  apply (hf.image (Adele.principalEquiv K).symm).subset
  intro x hx
  refine ⟨Adele.principalEquiv K x,hx,?_⟩
  exact (Adele.principalEquiv K).symm_apply_apply x

end TruthMines.Core.NumberTheory.Arith.Adele
