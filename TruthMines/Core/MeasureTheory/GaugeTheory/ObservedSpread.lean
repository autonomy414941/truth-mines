module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedRecovery
import Mathlib.Tactic

/-!
# A test using the scalar variance of a bounded kernel

The variance is measured with independent endpoints. The proof
retains a positive transfer but needs no positivity of the kernel
after subtracting the mean.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem hs_triangle {A : Form X} {r : ℝ} (hr : 0 ≤ r)
    (h : hs μ μ A ≤ r^2) : cube μ A ≤ r^3 := by
  have he : cube μ A = close μ μ A (join μ A A) := by
    rw [cube, triangle_integral]
    rfl
  have hq := close_sq μ μ A (join μ A A)
  have hj := hs_join μ μ μ A A
  have h₂ := pow_le_pow_left₀ (hs_nonneg μ μ A) h 3
  rw [he]
  have ht : close μ μ A (join μ A A)^2 ≤ (r^3)^2 := by
    calc
      _ ≤ hs μ μ A * (hs μ μ A * hs μ μ A) :=
        hq.trans (mul_le_mul_of_nonneg_left hj (hs_nonneg μ μ A))
      _ = hs μ μ A ^ 3 := by ring
      _ ≤ _ := by simpa only [← pow_mul,show (2:ℕ)*3=3*2 by decide] using h₂
  nlinarith only [ht, pow_nonneg hr 3]

variable {K : Form X} {l r : ℝ}

theorem constant_gap (h : Sym K) (p : Positive μ K)
    (hl : 0 ≤ l) (hb : sixth μ K ≤ l^6) :
    cube μ K ≤ l^3 +
      cube μ (K - rank (energy μ K 1 • (1 : C(X, ℝ))) 1) := by
  have ha := p 1
  have ht := trial_le μ h hl hb
  have hu := positive_step μ h p hl hb 1
  rw [← evaluate] at hu
  rw [peel, act_smul, act_smul]
  have he (f : C(X, ℝ)) (x : ℝ) : dot μ 1 (x • f) = x * dot μ 1 f := by
    rw [dot_comm, dot_smul, dot_comm μ f]
  rw [he, he, one_one, he, ← evaluate]
  linarith only [mul_le_mul_of_nonneg_left hu ha,
    pow_nonneg (sub_nonneg.mpr ht) 3, mul_nonneg ha (sq_nonneg (l-energy μ K 1))]

def scatter (K : Form X) := hs μ μ (K - rank (energy μ K 1 • (1 : C(X, ℝ))) 1)

theorem scatter_ratio (h : Sym K) (p : Positive μ K) (hr : 0 ≤ r)
    (hl : 0 < sixth μ K) (hk : 0 ≤ cube μ K)
    (he : scatter μ K ≤ (r * energy μ K 1)^2) :
    cube μ K ^ 2 / sixth μ K ≤ (1+r^3)^2 := by
  let l := (sixth μ K)^((1:ℝ)/6)
  have ha : 0 ≤ l := Real.rpow_nonneg hl.le _
  have hb : l^6 = sixth μ K := by
    unfold l
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have hx := constant_gap μ h p ha hb.ge
  have hv := trial_le μ h ha hb.ge
  have hs := hs_triangle μ (mul_nonneg hr (p 1)) he
  have ht := hs.trans (pow_le_pow_left₀ (mul_nonneg hr (p 1))
    (mul_le_mul_of_nonneg_left hv hr) 3)
  have hh : cube μ K ≤ (1+r^3)*l^3 := by linarith only [hx,ht]
  have hq := pow_le_pow_left₀ hk hh 2
  rw [mul_pow, ← pow_mul, show 3*2=6 by decide, hb] at hq
  exact (div_le_iff₀ hl).mpr hq


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
