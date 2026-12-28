module

public import TruthMines.Results.FewDistances.Gaps
public import TruthMines.Results.FewDistances.Centers

/-!
# Separation estimates for normalized displacements

Fix a functional of norm at most one attaining the distance between x and y.
A scale where the two centers agree contributes exactly the distance
divided by the scale. For a smaller compatible scale, bound the two
one-center substitutions separately using the gaps in the distance list.
-/

@[expose] public section

namespace TruthMines.FewDistances

open Finset
noncomputable section

def loss (K : ℝ) (m : ℕ) := 2 * (m : ℝ) / K ^ 4

theorem loss_nonneg {K : ℝ} (m : ℕ) : 0 ≤ loss K m := by unfold loss; positivity

theorem loss_total {K : ℝ} (hK : 2 ≤ K) {m n : ℕ} (hm : (m : ℝ) + 1 ≤ K) (hn : n ≤ m) :
    (n : ℝ) * loss K m ≤ 1 / 2 := by
  have hp : 0 < K := by linarith
  have nm : (n : ℝ) ≤ m := by exact_mod_cast hn
  have h₂ : 2 * (m : ℝ) ≤ K^2 := by nlinarith [sq_nonneg (K - 1)]
  have h₄ := mul_self_le_mul_self (by positivity) h₂
  unfold loss
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right nm (Nat.cast_nonneg (α := ℝ) m)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Finset E} {T : Finset ℝ} {K s t : ℝ} {x y : E} {c : E → E}

def step (s : ℝ) (c : E → E) (x : E) : E := s⁻¹ • (x - c x)

theorem step_norm (hs : 0 < s) (hc : Centers K S s c) (hx : x ∈ S) :
    ‖step s c x‖ ≤ K * base K := by
  rw [step, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    ← dist_eq_norm, inv_mul_le_iff₀ hs, mul_comm s]
  exact hc.close x hx

theorem project_le (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x y : E) :
    f (x-y) ≤ dist x y := by
  have e := f.le_of_opNorm_le hf (x-y)
  rw [Real.norm_eq_abs, one_mul, ← dist_eq_norm] at e
  exact (le_abs_self _).trans e

theorem project_shared (hc : Centers K S s c)
    (hx : x ∈ S) (hy : y ∈ S) (hd : dist x y ≤ base K * s)
    (f : E →L[ℝ] ℝ) (hf : f (x-y) = dist x y) :
    f (step s c x - step s c y) = dist x y / s := by
  rw [step, step, ← smul_sub, hc.shared x hx y hy hd, sub_sub_sub_cancel_right,
    map_smul, hf, smul_eq_mul, div_eq_inv_mul]

omit [NormedSpace ℝ E] in
private theorem shift (hK : 2 ≤ K) (hs : 0 < s) (hsT : s ∈ T)
    (hst : s < t) (ok : s ∉ forbidden K (distances S) T t) (hc : Centers K S s c)
    (hx : x ∈ S) (hy : y ∈ S) (hlo : t ≤ dist x y) (hhi : dist x y ≤ base K * t) :
    K ^ 4 * (dist (c x) y - dist x y) ≤ (#(distances S) : ℝ) * s := by
  by_cases he : c x = y
  · rw [he, dist_self]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr dist_nonneg)).trans (by positivity)
  have hn := dist_pos.mp (hs.trans (hst.trans_le hlo))
  refine perturb hK hs hsT hst ok (distance_mem hx hy hn)
    (distance_mem (hc.mem x hx) hy he) hlo hhi ?_
  linarith [dist_triangle_left (c x) y x, hc.close x hx]

theorem project_small (hK : 2 ≤ K) (hs : 0 < s) (hsT : s ∈ T)
    (hst : s < t) (ok : s ∉ forbidden K (distances S) T t) (hc : Centers K S s c)
    (hx : x ∈ S) (hy : y ∈ S) (hlo : t ≤ dist x y) (hhi : dist x y ≤ base K * t)
    (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (he : f (x-y) = dist x y) :
    -loss K #(distances S) ≤ f (step s c x - step s c y) := by
  have kp : 0 < K := by linarith
  have a := shift hK hs hsT hst ok hc hx hy hlo hhi
  have b := shift hK hs hsT hst ok hc hy hx (by rwa [dist_comm]) (by rwa [dist_comm])
  rw [dist_comm (c y), dist_comm y] at b
  have h₁ := mul_le_mul_of_nonneg_left (project_le f hf (c x) y) (pow_nonneg kp.le 4)
  have h₂ := mul_le_mul_of_nonneg_left (project_le f hf x (c y)) (pow_nonneg kp.le 4)
  rw [step, step, ← smul_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul, loss,
    ← neg_div, div_le_div_iff₀ (by positivity) hs]
  simp only [map_sub] at he h₁ h₂ ⊢
  linarith [congrArg (fun z => K^4 * z) he]

end
end TruthMines.FewDistances
