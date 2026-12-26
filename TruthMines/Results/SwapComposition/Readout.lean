module

public import TruthMines.Results.SwapComposition.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Norm control and sesquilinearity for measurements after a partial readout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

variable (U : Vec A →ₗᵢ[ℂ] Vec (Q × E))

omit [Fintype B] in
theorem observed_prod (x : Vec A) (u : Vec B) (e : E) :
    observed U (prodVec x u) e = prodVec (slice (U x) e) u := by
  ext ⟨i,b⟩
  have h : slice (prodVec x u) b = u b • x := by
    ext a
    exact mul_comm _ _
  change U (slice (prodVec x u) b) (i,e) = U x (i,e) * u b
  rw [h, map_smul]
  exact mul_comm _ _

omit [Fintype B] in
theorem observed_add (x y : Vec (A × B)) (e : E) :
    observed U (x+y) e = observed U x e + observed U y e := by
  ext ⟨i,b⟩
  change U (slice x b + slice y b) (i,e) = U (slice x b) (i,e) + U (slice y b) (i,e)
  rw [map_add]
  rfl

omit [Fintype B] in
theorem observed_smul (c : ℂ) (x : Vec (A × B)) (e : E) :
    observed U (c • x) e = c • observed U x e := by
  ext ⟨i,b⟩
  change U (c • slice x b) (i,e) = c * U (slice x b) (i,e)
  rw [map_smul]
  rfl

theorem slice_sq (x : Vec (A × B)) : ∑ b, ‖slice x b‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact sum_comm

theorem readout_sq (x : Vec (A × B)) :
    ∑ e, ‖observed U x e‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← slice_sq (observed U x _)]
  rw [sum_comm, ← slice_sq x]
  refine sum_congr rfl fun b _ => ?_
  change ∑ e, ‖slice (U (slice x b)) e‖^2 = _
  rw [slice_sq, LinearIsometry.norm_map]

namespace Tester

variable (H : Tester A B Q E T) (t : T)

theorem form_add_left (x y z : Vec (A × B)) :
    H.form t (x+y) z = H.form t x z + H.form t y z := by
  simp only [form, observed_add, inner_add_left, sum_add_distrib]

theorem form_add_right (x y z : Vec (A × B)) :
    H.form t x (y+z) = H.form t x y + H.form t x z := by
  simp only [form, observed_add, map_add, inner_add_right, sum_add_distrib]

theorem form_smul (c : ℂ) (x y : Vec (A × B)) :
    H.form t (c • x) (c • y) = ↑(‖c‖^2 : ℝ) * H.form t x y := by
  simp only [form, observed_smul, map_smul, inner_smul_left, inner_smul_right, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, ← complex_mul_star_eq_norm_sq]
  rfl

theorem form_norm (x y : Vec (A × B)) : ‖H.form t x y‖ ≤ ‖x‖ * ‖y‖ := by
  let f := fun e => observed (H.read t) x e
  let g := fun e => observed (H.read t) y e
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ =>
    (norm_inner_le_norm (f e) (H.op t (g e))).trans
      (mul_le_mul_of_nonneg_left (H.contract t (g e)) (norm_nonneg _))).trans ?_)
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖f i‖) (fun i => ‖g i‖)).trans_eq ?_
  unfold f g
  rw [readout_sq, readout_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem contrast (x y : Vec (A × B)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (H.form t x x).re - (H.form t y y).re ≤ 2 * ‖x-y‖ := by
  have h₁ := (Complex.re_le_norm _).trans (H.form_norm t (x-y) x)
  have h₂ := (Complex.re_le_norm _).trans (H.form_norm t y (x-y))
  have he : H.form t (x-y) x + H.form t y (x-y) = H.form t x x - H.form t y y := by
    have hl := H.form_add_left t (x-y) y x
    have hr := H.form_add_right t y (x-y) y
    rw [sub_add_cancel] at hl hr
    rw [hl,hr]
    ring
  have hh := congrArg Complex.re he
  rw [Complex.add_re, Complex.sub_re] at hh
  rw [hx] at h₁
  rw [hy] at h₂
  linarith

theorem energy_lip (x y : Vec (A × B)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    H.energy x ≤ H.energy y + ‖x-y‖ := by
  unfold energy
  rw [← H.law.const ‖x-y‖, ← Law.add]
  exact Law.mono _ fun i _ => by linarith [H.contrast i x y hx hy]

end Tester

end TruthMines.Results.SwapComposition
