module

public import TruthMines.Results.StabilizerBarrier.Failure
public import TruthMines.Results.StabilizerBarrier.Functional
public import TruthMines.Results.StabilizerBarrier.Witness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative bound uniform on the completed sign space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Model

variable (M : Model Ω l m) {k g : ℕ} {T : Finset (Label l)} {v w : Vec Ω} {t : ℝ}

theorem tilted_test (hl : M.Local k g) (hv : M.Outcome T v) (hw : w ∈ M.frame.fixed v T)
    (ht : 0 ≤ t) (a : Label l) (ha : a ∈ T) :
    ‖M.frame.failTest v a (M.tilt t w)‖ ≤ t * g * ‖M.tilt t w‖ := by
  obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub ha)
  have hz := M.frame.fail_zero (M.damp_fix (hw a ha) t)
  have hh := (M.frame.norm_fail v a _).trans (M.damp_dist (hl.2 i a hi) ht (M.tilt t w))
  rwa [map_sub,hz,sub_zero] at hh

theorem tilted_space (hl : M.Local k g) (hv : M.Outcome T v) (hw : w ∈ M.frame.fixed v T)
    (ht : 0 ≤ t) {R : Finset (Label l)} (hr : R ⊆ T) (hs : R.card ≤ 2 * k) :
    ∃ x ∈ M.frame.fixed v R, ‖x‖ ≤ ‖M.tilt t w‖ ∧
      ‖M.tilt t w - x‖ ≤ Real.sqrt (2 * k) * (t * g * ‖M.tilt t w‖) := by
  let z := M.tilt t w
  have hc : M.frame.Compatible R := fun a ha b hb => hv.selected.compatible a (hr ha) b (hr hb)
  obtain ⟨x,hx,hn,hd,_⟩ := M.frame.union_bound v R hc z
  refine ⟨x,hx,hn,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine hd.trans ?_
  calc
    _ ≤ ∑ _a ∈ R, (t * g * ‖z‖)^2 :=
      sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _)
        (M.tilted_test hl hv hw ht a (hr ha)) _
    _ = (R.card : ℝ) * (t * g * ‖z‖)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)

theorem tilted_site (hl : M.Local k g) (hv : M.Outcome T v) (hw : w ∈ M.frame.fixed v T)
    (ht : 0 ≤ t) (i : Fin m) :
    energy (diag (M.h i)) (M.tilt t w) ≤
      (energy (diag (M.h i)) v + 2 * t * g * Real.sqrt (2 * k)) * ‖M.tilt t w‖^2 := by
  obtain ⟨R,hr,hs,he⟩ := M.witness hl hv i
  obtain ⟨x,hx,hn,hd⟩ := M.tilted_space hl hv hw ht hr hs
  refine (energy_perturb M i _ _ hn).trans ?_
  rw [he x hx,add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (energy_nonneg ..)
  · exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * ‖M.tilt t w‖)).trans
      (le_of_eq (by ring))

theorem tilted_energy (hl : M.Local k g) (hv : M.Outcome T v) (hw : w ∈ M.frame.fixed v T)
    (ht : 0 ≤ t) :
    energy (diag M.total) (M.tilt t w) ≤
      (energy (diag M.total) v + m * (2 * t * g * Real.sqrt (2 * k))) * ‖M.tilt t w‖^2 := by
  rw [total_energy,total_energy]
  refine (sum_le_sum fun i _ => M.tilted_site hl hv hw ht i).trans (le_of_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end Model

end TruthMines.Results.StabilizerBarrier
