module

public import TruthMines.Results.SidonNoise.Entropy
public import TruthMines.Core.InformationTheory.FiniteProductInformation

/-!
# Two independent blocks of noise
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Law (fluct variance fluct_mean)

variable {Z W : Type} [Fintype Z] [Fintype W]

def joined (p : Law Z) (r : Law W) : Law (Z × W) where
  w t := p.w t.1 * r.w t.2
  nonneg t := mul_nonneg (p.nonneg _) (r.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

theorem joined_mean (p : Law Z) (r : Law W) (f : Z × W → ℝ) :
    (joined p r).mean f = p.mean (fun z ↦ r.mean (fun w ↦ f (z,w))) := by
  simp only [Law.mean, joined, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem joined_add (p : Law Z) (r : Law W) (f : Z → ℝ) (g : W → ℝ) :
    (joined p r).mean (fun t ↦ f t.1 + g t.2) = p.mean f + r.mean g := by
  rw [joined_mean]
  simp only [Law.add, Law.const]

variable {p : Law Z} {r : Law W}

theorem joined_entropy (hp : ∀ z, 0 < p.w z) (hr : ∀ w, 0 < r.w w) :
    (joined p r).entropy = p.entropy + r.entropy := by
  have he (t : Z × W) : -log ((joined p r).w t) = -log (p.w t.1) + -log (r.w t.2) := by
    simp only [joined, log_mul (hp _).ne' (hr _).ne', neg_add]
  rw [Law.entropy]
  simp only [he]
  exact joined_add p r (fun z ↦ -log (p.w z)) (fun w ↦ -log (r.w w))

theorem joined_var (hp : ∀ z, 0 < p.w z) (hr : ∀ w, 0 < r.w w) :
    variance (joined p r) = variance p + variance r := by
  have he (t : Z × W) : fluct (joined p r) t = fluct p t.1 + fluct r t.2 := by
    rw [fluct, joined_entropy hp hr, fluct, fluct]
    simp only [joined, log_mul (hp _).ne' (hr _).ne']
    ring
  have hm (z : Z) : r.mean (fun w ↦ fluct (joined p r) (z,w) ^ 2) =
      fluct p z ^ 2 + variance r := by
    simp only [he, add_sq]
    rw [Law.add, Law.add, Law.const, Law.mul, fluct_mean, mul_zero, add_zero]
    rfl
  rw [variance, joined_mean]
  simp only [hm, Law.add, Law.const]
  rfl

end TruthMines.Results.SidonNoise
