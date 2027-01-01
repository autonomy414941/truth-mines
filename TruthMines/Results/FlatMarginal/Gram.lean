module

public import TruthMines.Results.FlatMarginal.Choi
public import TruthMines.Results.FlatMarginal.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square of a Choi column and variance of the projected inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

def supported (j : I) (x : Vec R) : I → Vec R :=
  fun i => if i = j then x else 0

theorem form_supported (B : I → I → Op R) (j : I) (x : Vec R) (y : I → Vec R) :
    form B y (supported j x) = ∑ i, RCLike.re ⟪y i, B i j x⟫_ℂ := by
  unfold form
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · simp [supported]
  · intro a _ h
    simp [supported, h]
  · simp

theorem form_one (B : I → I → Op R) (j : I) (x : Vec R) :
    form B (supported j x) (supported j x) = RCLike.re ⟪x, B j j x⟫_ℂ := by
  rw [form_supported, sum_eq_single j]
  · simp [supported]
  · intro a _ h
    simp [supported, h]
  · simp

theorem real_right (x y : Vec R) (t : ℝ) :
    RCLike.re ⟪x, (t : ℂ) • y⟫_ℂ = t * RCLike.re ⟪x, y⟫_ℂ := by
  rw [inner_smul_right]
  exact RCLike.re_ofReal_mul (K := ℂ) _ _

theorem form_real (B : I → I → Op R) (x y : I → Vec R) (t : ℝ) :
    form B x ((t : ℂ) • y) = t * form B x y := by
  simp only [form, Pi.smul_apply, map_smul, real_right, mul_sum]

variable {B : I → I → Op R}

theorem CompletelyPositive.gram (hb : CompletelyPositive B) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x, form B x x ≤ K * ∑ i, ‖x i‖^2) (j : I) (x : Vec R) :
    ∑ i, ‖B i j x‖^2 ≤ K * RCLike.re ⟪x, B j j x⟫_ℂ := by
  let w := fun i => B i j x
  let z := supported j x
  have hf : form B w z = ∑ i, ‖B i j x‖^2 := by
    rw [form_supported]
    exact sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hz := form_one B j x
  change form B z z = _ at hz
  have hw : form B w w ≤ K * ∑ i, ‖B i j x‖^2 := h w
  rcases hk.eq_or_lt with h₀|h₀
  · have h₁ := h z
    have h₂ := hb.cross w z
    rw [← h₀] at h₁ hw ⊢
    linarith only [hf,h₁,h₂,hw]
  have hq : 0 ≤ form B (w - (K : ℂ) • z) (w - (K : ℂ) • z) := hb.positive _
  rw [form_diff, hb.comm ((K : ℂ) • z) w, form_real, form_real,
    hb.comm ((K : ℂ) • z) z, form_real, hf, hz] at hq
  apply le_of_mul_le_mul_left _ h₀
  linarith only [hq,hw]

theorem CompletelyPositive.averaged {T : I → I → Op (S × J)}
    (hb : CompletelyPositive T) (hp : Private T c) (hc : 0 ≤ c) (x : Vec (S × J)) :
    Finset.expect Finset.univ (fun j => ∑ i, ‖T i j x‖^2) ≤
      (Fintype.card J * c) * RCLike.re ⟪x, diagonal T x⟫_ℂ := by
  rw [diagonal, meanOp_re, Finset.mul_expect]
  exact Finset.expect_le_expect fun j _ =>
    hb.gram (mul_nonneg (Nat.cast_nonneg _) hc) (hb.private_bound hp) j x


end TruthMines.Results.FlatMarginal
