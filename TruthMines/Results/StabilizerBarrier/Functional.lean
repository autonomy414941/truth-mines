module

public import TruthMines.Results.StabilizerBarrier.Completion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutation with arbitrary diagonal functions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem vec_sum_apply {ι : Type} (s : Finset ι) (f : ι → Vec Ω) (x : Ω) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (EuclideanSpace.proj (𝕜 := ℂ) x) f s

theorem point_eigen {h : Ω → ℝ} {c : ℝ} {x : Vec Ω} (hx : diag h x = (c : ℂ) • x)
    (f : ℝ → ℝ) : diag (fun i => f (h i)) x = (f c : ℂ) • x := by
  ext i
  change (f (h i) : ℂ) * x i = (f c : ℂ) * x i
  have e : (h i : ℂ) * x i = (c : ℂ) * x i := congrArg (fun v : Vec Ω => v i) hx
  by_cases h0 : x i = 0
  · simp [h0]
  · rw [Complex.ofReal_injective (mul_right_cancel₀ h0 e)]

theorem functional {h : Ω → ℝ} {A : Op Ω} (hc : Commute A (diag h))
    (f : ℝ → ℝ) (v : Vec Ω) :
    A (diag (fun i => f (h i)) v) = diag (fun i => f (h i)) (A v) := by
  let u (j : Ω) : Vec Ω := WithLp.toLp 2 fun i => if j = i then v j else 0
  have hv : ∑ j, u j = v := by
    ext i
    rw [vec_sum_apply]
    simp [u]
  have he (j : Ω) : diag h (u j) = (h j : ℂ) • u j := by
    ext i
    by_cases e : j = i
    · subst j; rfl
    · simp [u,e]
  have ha (j : Ω) : diag h (A (u j)) = (h j : ℂ) • A (u j) := by
    rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply,he,map_smul]
  rw [← hv,map_sum,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [point_eigen (he j) f, point_eigen (ha j) f,map_smul]

namespace Model

variable (M : Model Ω l m)

def changed (a : Label l) (x : Ω) := ∑ i ∈ M.active a, M.h i x

theorem outside_comm (a : Label l) :
    Commute (M.frame.W a) (diag fun x => M.total x - M.changed a x) := by
  have he : (fun x => M.total x - M.changed a x) =
      (fun x => ∑ i ∈ univ \ M.active a, M.h i x) := by
    funext x
    exact (sum_sdiff_eq_sub (subset_univ _) (f := fun i => M.h i x)).symm
  rw [he,diag_sum]
  show _ * _ = _ * _
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_sdiff.mp hi).2
  exact (M.comm a i h).eq

end Model

end TruthMines.Results.StabilizerBarrier
