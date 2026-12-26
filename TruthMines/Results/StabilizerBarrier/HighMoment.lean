module

public import TruthMines.Results.StabilizerBarrier.Binomial
public import TruthMines.Results.StabilizerBarrier.MomentScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# An estimate for every moment on the entire completed sign space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Model

variable (M : Model Ω l m) {T : Finset (Label l)} {v w : Vec Ω}
    {Y : Op Ω} {L : Label l → Op Ω} {k g : ℕ}

theorem norm_split (h : M.frame.Split v T Y L) (x : Vec Ω) :
    ‖x‖ ≤ ‖Y x‖ + ‖M.rows T L 0 x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he := h.squares x
  rw [add_sq,M.rows_sq]
  simp only [pow_zero,Module.End.one_apply]
  linarith only [he,mul_nonneg (norm_nonneg (Y x)) (norm_nonneg (M.rows T L 0 x))]

theorem energy_fluctuation (hl : M.Local k g) (hv : M.Outcome T v)
    (h : M.frame.Split v T Y L) {x : Vec Ω} (hx : x ∈ M.frame.fixed v T) :
    ‖M.centered (energy (diag M.total) v) x‖ ≤ Real.sqrt (g * (m : ℝ)) * ‖x‖ := by
  let E := energy (diag M.total) v
  let A := M.centered E
  have hy : Y (A x) = 0 := by
    have hz := M.centered_orthogonal hl hv (h.passes (A x)) hx
    have he : (⟪Y (A x),Y (A x)⟫_ℂ).re = 0 :=
      (congrArg Complex.re (h.inner _ (h.passes _) (A x))).trans hz
    rw [show (⟪Y (A x),Y (A x)⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hg (a : Label l) (ha : a ∈ T) : (M.active a).card ≤ g := by
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub ha)
    exact hl.2 i a hi
  refine (M.norm_split h (A x)).trans ?_
  rw [hy,norm_zero,zero_add]
  simpa [A] using M.off_estimate h hx hg E 1

theorem central_estimate (hl : M.Local k g) (hv : M.Outcome T v)
    (h : M.frame.Split v T Y L) (x : Vec Ω) :
    ‖Y (M.centered (energy (diag M.total) v) x)‖ ≤ Real.sqrt (g * (m : ℝ)) * ‖x‖ := by
  let A := M.centered (energy (diag M.total) v)
  let y := Y (A x)
  by_cases hz : y = 0
  · show ‖y‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have hs : A.IsSymmetric := diagonal_symmetric _
  have hmem : y ∈ M.frame.fixed v T := h.passes _
  have he : ⟪y,y⟫_ℂ = ⟪A y,x⟫_ℂ := (h.inner y hmem (A x)).trans (hs y x).symm
  change ‖y‖ ≤ _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← sq,← inner_self_eq_norm_sq (𝕜 := ℂ),he]
  have h₀ : (⟪A y,x⟫_ℂ).re ≤ ‖A y‖ * ‖x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  exact h₀.trans ((mul_le_mul_of_nonneg_right (M.energy_fluctuation hl hv h hmem)
    (norm_nonneg x)).trans_eq (mul_right_comm ..))

theorem high_moment (hl : M.Local k g) (hv : M.Outcome T v)
    (hw : w ∈ M.frame.fixed v T) (t : ℕ) :
    ‖(M.centered (energy (diag M.total) v) ^ t) w‖ ≤
      (3 * t * Real.sqrt (g * (m : ℝ))) ^ t * ‖w‖ := by
  obtain ⟨Y,L,h⟩ := M.frame.first_failure v T hv.selected.compatible
  have hg (a : Label l) (ha : a ∈ T) : (M.active a).card ≤ g := by
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub ha)
    exact hl.2 i a hi
  let E := energy (diag M.total) v
  let X (j : ℕ) := ‖(M.centered E ^ j) w‖
  have h0 : X 0 = ‖w‖ := by simp [X]
  rw [← h0]
  refine recurrence X (Real.sqrt_nonneg _) (norm_nonneg _) ?_ t
  intro q
  refine (M.norm_split h ((M.centered E ^ (q+1)) w)).trans
    (add_le_add ?_ (M.off_estimate h hw hg E (q+1)))
  rw [pow_succ',Module.End.mul_apply]
  exact M.central_estimate hl hv h _

end Model

end TruthMines.Results.StabilizerBarrier
