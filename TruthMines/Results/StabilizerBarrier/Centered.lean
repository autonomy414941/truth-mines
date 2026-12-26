module

public import TruthMines.Results.StabilizerBarrier.Functional
public import TruthMines.Results.StabilizerBarrier.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering on the completed space and removing a test neighborhood
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem diagonal_symmetric (h : Ω → ℝ) : (diag h).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply,RCLike.inner_apply,diag_apply,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => by ring

theorem diag_sub (a b : Ω → ℝ) : diag (fun x => a x - b x) = diag a - diag b := by
  ext v x
  simp [sub_mul]

theorem diag_scalar (E : ℝ) (x : Vec Ω) : diag (fun _ => E) x = (E : ℂ) • x := by
  ext i
  rfl

theorem energy_sub_scalar (h : Ω → ℝ) (E : ℝ) (x : Vec Ω) :
    energy (diag (fun i => h i - E)) x = energy (diag h) x - E * ‖x‖^2 := by
  rw [diagonal_energy,diagonal_energy]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,EuclideanSpace.norm_sq_eq]

theorem cross_zero (A : Op Ω) (hs : A.IsSymmetric) {V : Submodule ℂ (Vec Ω)}
    (he : ∀ x ∈ V, energy A x = 0) {x y : Vec Ω} (hx : x ∈ V) (hy : y ∈ V) :
    (⟪x,A y⟫_ℂ).re = 0 := by
  have h₁ := he x hx
  have h₂ := he y hy
  have h₃ := he (x+y) (V.add_mem hx hy)
  have e := congrArg Complex.re (inner_conj_symm (A x) y)
  rw [Complex.conj_re,hs x y] at e
  simp only [energy,map_add,inner_add_left,inner_add_right,Complex.add_re] at h₁ h₂ h₃
  linarith

namespace Model

variable (M : Model Ω l m) {k g : ℕ} {T : Finset (Label l)} {v : Vec Ω}

def centered (E : ℝ) := diag (fun i => M.total i - E)

theorem centered_orthogonal (hl : M.Local k g) (hv : M.Outcome T v)
    {x y : Vec Ω} (hx : x ∈ M.frame.fixed v T) (hy : y ∈ M.frame.fixed v T) :
    (⟪x,M.centered (energy (diag M.total) v) y⟫_ℂ).re = 0 := by
  refine cross_zero (M.centered (energy (diag M.total) v)) (diagonal_symmetric _) ?_ hx hy
  intro z hz
  rw [centered,energy_sub_scalar,total_energy,total_energy,sub_eq_zero,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨R,hr,_,h⟩ := M.witness hl hv i
  exact h z fun a ha => hz a (hr ha)

theorem remove_neighborhood (E : ℝ) (a : Label l) (v : Vec Ω) :
    Commute (M.frame.signed v a) (M.centered E - diag (M.changed a)) := by
  have eq : M.centered E - diag (M.changed a) =
      diag (fun x => M.total x - M.changed a x) - diag (fun _ => E) := by
    unfold centered
    rw [← diag_sub,← diag_sub]
    congr 1
    funext x
    ring
  rw [eq]
  apply Commute.sub_right
  · rcases M.frame.signed_cases v a with h|h <;> rw [h]
    · exact M.outside_comm a
    · exact (M.outside_comm a).neg_left
  · show _ * _ = _ * _
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply,Module.End.mul_apply,diag_scalar,diag_scalar,map_smul]

end Model

end TruthMines.Results.StabilizerBarrier
