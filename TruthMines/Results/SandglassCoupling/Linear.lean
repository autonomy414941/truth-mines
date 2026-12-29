module

public import TruthMines.Results.SandglassCoupling.Combine
public import TruthMines.Results.Sandglass.Linear
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Supporting lines for the two difference probabilities and the mask

The curvature estimate and the identity measuring the imbalance of
the marginals are the same as for the independent second draw.
The intercepts, slopes and weights change.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

open TruthMines.Core.InformationTheory.Grid

theorem growth_lower : 0.788002 ≤ log (2.199 : ℝ) := by
  have hh := log_lower (n := 2199) (d := 1000) (x := 788002000) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

private theorem diff_tangent {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p ≤ 0.2218944 + 1.3925562*p - (p-0.199)^2 := by
  have h₀ : -log (1 - 0.199) ≤ 0.2218944 := by
    have hh := log_upper (n := 1000) (d := 801) (x := 221894400) (by decide +kernel)
    rw [← log_inv]
    norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
    exact hh
  have h₁ : log (1 - 0.199) - log 0.199 ≤ 1.3925562 := by
    have hh := log_upper (n := 801) (d := 199) (x := 1392556200) (by decide +kernel)
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
    exact hh
  have hh := binEntropy_tangent (y := 0.199) hp hp1 (by norm_num) (by norm_num)
  linarith only [hh,h₀,mul_le_mul_of_nonneg_right h₁ hp]

private theorem mask_tangent {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    binEntropy z ≤ 0.3638435 + 0.8236002*z := by
  have h₀ : -log (1 - 0.305) ≤ 0.3638435 := by
    have hh := log_upper (n := 1000) (d := 695) (x := 363843500) (by decide +kernel)
    rw [← log_inv]
    norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
    exact hh
  have h₁ : log (1 - 0.305) - log 0.305 ≤ 0.8236002 := by
    have hh := log_upper (n := 695) (d := 305) (x := 823600200) (by decide +kernel)
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
    exact hh
  have hh := binEntropy_tangent (y := 0.305) hz hz1 (by norm_num) (by norm_num)
  linarith only [hh,h₀,mul_le_mul_of_nonneg_right h₁ hz,sq_nonneg (z-0.305)]

theorem global_linear {p q z u v : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : u-v = q-p) (hs : u+v = p+q+40/13*z) :
    globalCost p q z u v ≤ 0.698619 + 0.088122*(p+q) + 0.657284*z := by
  have hm := product_at 0.199 hu hv hd hs
  unfold globalCost
  linarith only [hp,hq,hz,diff_tangent hp hp1,diff_tangent hq hq1,mask_tangent hz hz1,
    mul_le_mul_of_nonneg_left odds_upper hz,hm,sq_nonneg (p-0.199),sq_nonneg (q-0.199)]


end TruthMines.Sandglass.Antithetic
