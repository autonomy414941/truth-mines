module

public import TruthMines.Results.FlatMarginal.Projection
public import TruthMines.Results.FlatMarginal.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lower spectral estimate on the span of the output ranges
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

def Gap (A : Op R) (a b : ℝ) : Prop :=
  ∀ x, a * RCLike.re ⟪x, A x⟫_ℂ ≤ b * ‖A x‖^2

theorem ensemble_gap {v : E → I → ℂ} {T : I → I → Op (S × J)}
    (hv : Ensemble v η) (hb : CompletelyPositive T) (hp : Private T c)
    (hc : 0 ≤ c) (he : 0 ≤ η) (hf : Flat fun a => output T (v a)) :
    Gap (Finset.expect Finset.univ fun a => output T (v a)) (1 - η * (Fintype.card J * c)) (1 - η) := by
  intro x
  have h₁ := hv.second T x
  have h₂ := mul_le_mul_of_nonneg_left (hb.averaged hp hc x) he
  have h := hf.average x
  rw [hv.first] at h ⊢
  linarith only [h₁,h₂,h]

variable {P : E → Op R} {x y z : Vec R} {a b : ℝ}

theorem Flat.cs (hp : Flat P) (x y : Vec R) (h : 0 ≤ RCLike.re ⟪x, Finset.expect Finset.univ P y⟫_ℂ) :
    RCLike.re ⟪x, Finset.expect Finset.univ P y⟫_ℂ ^ 2 ≤
      RCLike.re ⟪x, Finset.expect Finset.univ P x⟫_ℂ * RCLike.re ⟪y, Finset.expect Finset.univ P y⟫_ℂ := by
  have hu : RCLike.re ⟪x, Finset.expect Finset.univ P y⟫_ℂ ≤ Finset.expect Finset.univ (fun i => ‖P i x‖ * ‖P i y‖) := by
    rw [meanOp_re]
    refine Finset.expect_le_expect fun i _ => ?_
    have h₀ := re_inner_le_norm (𝕜 := ℂ) (P i x) (P i y)
    rw [(hp i).1, hp.proj] at h₀
    exact h₀
  apply le_trans (pow_le_pow_left₀ h hu 2)
  rw [hp.average, hp.average]
  exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖P i x‖) (fun i => ‖P i y‖)

theorem Flat.range_bound (hp : Flat P) (hg : Gap (Finset.expect Finset.univ P) a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y ∈ LinearMap.range (Finset.expect Finset.univ P))
    (he : RCLike.re ⟪x,y⟫_ℂ = ‖y‖^2) :
    a * ‖y‖^2 ≤ b * RCLike.re ⟪x, Finset.expect Finset.univ P x⟫_ℂ := by
  by_cases h : y = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg hb (hp.nonneg x)
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
  have hc := hp.cs x v (by rw [he]; positivity)
  rw [he] at hc
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  linarith only [mul_le_mul_of_nonneg_left hc ha, mul_le_mul_of_nonneg_left (hg v) (hp.nonneg x)]

theorem Flat.augment (hp : Flat P) (hg : Gap (Finset.expect Finset.univ P) a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : E) (hz : z ∈ LinearMap.range (Finset.expect Finset.univ P)) (hn : ‖z‖ = 1) (hk : P i z = 0)
    (x : Vec R) :
    a * (RCLike.re ⟪x, P i x⟫_ℂ + ‖⟪z,x⟫_ℂ‖^2) ≤
      b * RCLike.re ⟪x, Finset.expect Finset.univ P x⟫_ℂ := by
  let w := P i x + ⟪z,x⟫_ℂ • z
  have hw : w ∈ LinearMap.range (Finset.expect Finset.univ P) :=
    Submodule.add_mem _ (hp.in_range i x) (Submodule.smul_mem _ _ hz)
  have h₁ : ‖w‖^2 = RCLike.re ⟪x, P i x⟫_ℂ + ‖⟪z,x⟫_ℂ‖^2 := by
    rw [hp.energy, norm_add_sq (𝕜 := ℂ), norm_smul, hn, inner_smul_right, (hp i).1, hk,
      inner_zero_right, mul_zero, map_zero]
    ring
  have h₂ : RCLike.re ⟪x,w⟫_ℂ = ‖w‖^2 := by
    rw [h₁, inner_add_right, inner_smul_right, map_add,
      ← inner_conj_symm x z, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← h₁]
  exact hp.range_bound hg ha hb hw h₂


end TruthMines.Results.FlatMarginal
