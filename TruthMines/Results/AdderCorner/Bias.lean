module

public import TruthMines.Results.AdderCorner.Query
public import TruthMines.Core.InformationTheory.FiniteConditional
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Entropy cost of bias in one conditional bit

We use the quadratic upper bound on binary entropy at the fair bit.
The free multiplier t will allow a trade between the entropy deficit
of the first code and an error per coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] (p : Law Ω) (b : Ω → Bool)
  {t L : ℝ} (ht : 0 < t)

include ht

private theorem bit_bias (f : Bool → ℝ) (hf : ∀ i j, f i - f j ≤ L) :
    p.mean (fun a ↦ f (b a)) + t * p.info b ≤
      (f true + f false)/2 + t * log 2 + L^2/(8*t) := by
  let x := p.cell b false
  have hx : x ≤ 1 := by linarith only [split_cell p b,p.cell_nonneg b true]
  have hh := binEntropy_quadratic_upper (p.cell_nonneg b false) hx (y := 1/2)
    (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,one_div,log_inv] at hh
  have hsq : (f false-f true)^2 ≤ L^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hf true false))
      (sub_nonneg.mpr (hf false true))]
  have hh' : (x-1/2)*(f false-f true) ≤ 2*t*(x-1/2)^2 + L^2/(8*t) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [hsq,sq_nonneg (4*t*(x-1/2)-(f false-f true))]
  rw [mean_bit,p.info_bool,eq_sub_of_add_eq (split_cell p b)]
  unfold x at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hh ht.le]

theorem conditional_bias [Fintype Γ] (o : Ω → Γ) (f : Γ → Bool → ℝ)
    (hf : ∀ z i j, f z i - f z j ≤ L) :
    p.mean (fun a ↦ f (o a) (b a)) + t * p.info (Law.join o b) ≤
      p.mean (fun a ↦ (f (o a) true + f (o a) false)/2) + t * p.info o +
        (t * log 2 + L^2/(8*t)) := by
  have hc := p.code_cond o b (fun z ↦ (Law.posterior p o z).cell b)
    (fun z _ ↦ Law.cell_nonneg ..)
    (fun z ↦ ((Law.posterior p o z).observe b).total.le)
    (fun a ha ↦ Law.cell_pos _ _ (Law.posterior_pos p o ha))
  have hh := p.mono (fun a _ ↦ bit_bias (Law.posterior p o (o a)) b ht (f (o a)) (hf (o a)))
  rw [Law.add,Law.mul,Law.add,Law.add,Law.const,Law.const,
    Law.condition_eval p o (fun z a ↦ f z (b a))] at hh
  unfold Law.info at hh
  rw [Law.condition_eval p o (fun z a ↦ -log ((Law.posterior p o z).cell b (b a)))] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hc ht.le]

end TruthMines.AdderCorner
