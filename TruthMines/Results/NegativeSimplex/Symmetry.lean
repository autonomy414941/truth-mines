module

public import TruthMines.Results.NegativeSimplex.Winner

/-!
# First and second moments of the simplex cones
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

theorem simplex_top (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun x : V => g (top x)) G) (i : ι) :
    (∫ x, simplex i x * g (x i) ∂G) = (∫ x : V, g (top x) ∂G) / q := by
  let h (j : ι) (x : V) := simplex j x * g (top x)
  have he (j : ι) : (∫ x, h j x ∂G) = ∫ x, h i x ∂G := by
    let p := Equiv.swap i j
    have hh : Measurable (h j) :=
      (simplex_cell j).measurable.mul (hg.comp top_cont.measurable)
    rw [change_coords (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p) _ hh]
    have hc (x : V) : h j (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x) = h i x := by
      have hh := perm_cell p x i
      rw [show p i = j from Equiv.swap_apply_left ..] at hh
      unfold h
      rw [hh, perm_top]
    exact integral_congr_ae (ae_of_all _ hc)
  have hw : (∫ x, ∑ j, h j x ∂G) = ∫ x : V, g (top x) ∂G := by
    apply integral_congr_ae
    filter_upwards [simplex_partition.total] with x hx
    unfold h
    rw [← sum_mul, hx, one_mul]
  rw [integral_finsetSum _ (fun j _ => (simplex_cell j).weighted hi)] at hw
  rw [show (∑ j, ∫ x, h j x ∂G) = ∑ _j : ι, ∫ x, h i x ∂G from
    sum_congr rfl fun j _ => he j] at hw
  rw [sum_const, card_univ, nsmul_eq_mul] at hw
  rw [← hw, mul_div_cancel_left₀ _ (by positivity)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold h simplex
  split <;> simp [*]

theorem simplex_mass (i : ι) : mass (simplex i) = 1/q := by
  simpa [mass] using simplex_top (fun _ => 1) measurable_const (integrable_const _) i

theorem winner_first (i : ι) : ⟪e i,moment (simplex i)⟫ = price ι / q := by
  rw [← (simplex_cell i).first_mean]
  simp_rw [coord_dot]
  exact simplex_top id measurable_id coords_int i

def H (i k l : ι) := entry (simplex i) (e k) (e l)

theorem H_eq (i k l : ι) : H i k l =
    (∫ x : V, simplex i x * (x k * x l) ∂G) - 1/q * ⟪e k,e l⟫ := by
  rw [H, (simplex_cell i).entry_eq, simplex_mass]
  simp_rw [coord_dot]

theorem H_diag (i : ι) : H i i i = (topSquare ι - 1) / q := by
  rw [H_eq, real_inner_self_eq_norm_sq, (e).norm_eq_one]
  have hw := simplex_top (fun u => u^2) (by fun_prop) top_sq_int i
  simp only [← sq, hw, topSquare, one_pow, mul_one, sub_div]

theorem H_symm (i k l : ι) : H i k l = H i l k := by
  rw [H_eq, H_eq, real_inner_comm (e l) (e k)]
  simp_rw [show ∀ x : V, x k * x l = x l * x k from fun _ => mul_comm _ _]

theorem H_perm (p : Equiv.Perm ι) (i k l : ι) :
    H (p i) (p k) (p l) = H i k l := by
  rw [H_eq, H_eq]
  have he : ⟪e (p k), e (p l)⟫ = ⟪e k,e l⟫ := by
    by_cases h : k = l
    · simp [h]
    rw [(e).orthonormal.inner_eq_zero h, (e).orthonormal.inner_eq_zero (p.injective.ne h)]
  have hm := (simplex_cell (p i)).measurable
  rw [he, change_coords (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p)
    (fun x : V => simplex (p i) x * (x (p k) * x (p l))) (by fun_prop)]
  simp_rw [perm_cell, permute]

theorem H_sum (k l : ι) : ∑ i, H i k l = 0 := by
  let g (x : V) := hess (e k) (e l) x
  have hi : Integrable g G := (hess_lp _ _).integrable (by norm_num)
  unfold H entry
  rw [← integral_finsetSum _ fun i _ => (simplex_cell i).weighted hi]
  have he : (∫ x, g x ∂G) = 0 := by
    unfold g hess
    rw [integral_sub (pair_int _ _) (integrable_const _), pair_mean]
    simp
  rw [← he]
  apply integral_congr_ae
  filter_upwards [simplex_partition.total] with x hx
  rw [← sum_mul, hx, one_mul]
