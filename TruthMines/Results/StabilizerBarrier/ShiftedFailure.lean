module

public import TruthMines.Results.StabilizerBarrier.CopyTransfer
public import TruthMines.Results.StabilizerBarrier.GateEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The shifted filter has only boundary errors after logical transport
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν]
  {l m g : ℕ} {b z K : ℝ}
open Boundary

namespace Model

variable (M : Model (Sector ρ ν) l m)
  {v x : Vec (Sector ρ ν)} {T : Finset (Label l)}
  {Y : Op (Sector ρ ν)} {L : Label l → Op (Sector ρ ν)}

theorem shifted_move (hp : Protected M b) (z K : ℝ) (p : Label l) (a c : Fin 3)
    (x : Vec (Sector ρ ν)) :
    M.shifted z K p (moveCopy a c x) = moveCopy a c (M.shifted z K p x) := by
  refine move_diag (h := fun i => gate z K (M.total i - M.changed p i)) ?_ a c x
  intro r s i
  rw [M.same_total hp r s i,M.same_changed hp p r s i]

theorem smooth_move (hp : Protected M b) (z K : ℝ) (a c : Fin 3)
    (x : Vec (Sector ρ ν)) :
    M.smooth z K (moveCopy a c x) = moveCopy a c (M.smooth z K x) := by
  refine move_diag (h := fun i => gate z K (M.total i)) ?_ a c x
  intro r s i
  rw [M.same_total hp r s i]

def edgePart (z K t : ℝ) (A : Finset (Fin m)) : Op (Sector ρ ν) :=
  diag fun i =>
    let u := M.total i - ∑ j ∈ A, M.h j i
    if u < t then 0 else gate z K u

theorem edgePart_bound (hK : 0 < K) (t : ℝ) (A : Finset (Fin m)) (x : Vec (Sector ρ ν)) :
    ‖M.edgePart z K t A x‖ ≤ gate z K t * ‖x‖ := by
  apply diagonal_bound _ (Real.exp_pos _).le
  intro i
  dsimp only
  split
  · rw [abs_zero]; exact (Real.exp_pos _).le
  · rename_i h
    rw [abs_of_pos (show 0 < gate z K (M.total i - ∑ j ∈ A, M.h j i) from Real.exp_pos _)]
    exact gate_mono hK (not_lt.mp h)

theorem shifted_boundary (hp : Protected M b) (z K : ℝ)
    (h : M.frame.Split v T Y L) {p : Label l} (ht : p ∈ T)
    (hw : p ∈ M.words) (hg : (M.active p).card ≤ g)
    (hx : x ∈ M.frame.fixed v T) (a c : Fin 3) :
    L p (M.shifted z K p (moveCopy a c x)) =
      L p (moveCopy a c (M.edgePart z K (b*m-g) (M.active p) x)) := by
  let f (t : ℝ) := if t < b*m-g then gate z K t else 0
  let u (i : Sector ρ ν) := M.total i - M.changed p i
  let y := diag (fun i => f (u i)) x
  have he (i : ν) : b*m-g ≤ u (.inr i) := by
    refine sub_le_sub (hp.1 i) ?_
    refine (sum_le_sum fun j _ => (M.effect j (.inr i)).2).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).mpr hg
  have hi : inside y = y := by
    apply inside_of_exterior
    funext i
    change (f (u (.inr i)) : ℂ) * x (.inr i) = 0
    simp [f,not_lt.mpr (he i)]
  have hc : Commute (M.frame.signed v p) (diag u) := by
    rcases M.frame.signed_cases v p with e|e <;> rw [e]
    · exact M.outside_comm p
    · exact (M.outside_comm p).neg_left
  have hy : M.frame.signed v p y = y := by
    simpa only [hx p ht] using functional hc f x
  have hm := transfer_fixed (M.identical_signed hp hw v) (M.frame.norm_signed v p)
    hi hy a c
  have hz := h.kills p ht _ hm
  have hs : M.shifted z K p x - y =
      diag (fun i => gate z K (u i) - f (u i)) x := by
    rw [diag_sub]
    rfl
  rw [M.shifted_move hp,← sub_zero (L p _),← hz,← map_sub,← map_sub]
  rw [hs]
  have e : (fun i => gate z K (u i) - f (u i)) =
      (fun i => if u i < b*m-g then 0 else gate z K (u i)) := by
    funext i
    unfold f
    split <;> simp
  rw [e]
  rfl

theorem shifted_total (hp : Protected M b) (hK : 0 < K)
    (h : M.frame.Split v T Y L) (hw : T ⊆ M.words)
    (hg : ∀ p ∈ T, (M.active p).card ≤ g)
    (hx : x ∈ M.frame.fixed v T) (a c : Fin 3) :
    ‖M.shiftedRows T L z K (moveCopy a c x)‖ ≤
      (T.image M.active).card * gate z K (b*m-g) * ‖x‖ := by
  let J := T.image M.active
  let y := fun A => moveCopy a c (M.edgePart z K (b*m-g) A x)
  have h₁ : 0 < gate z K (b*m-g) := Real.exp_pos _
  have ho : ‖M.shiftedRows T L z K (moveCopy a c x)‖^2 =
      ∑ p ∈ T, ‖L p (M.shifted z K p (moveCopy a c x))‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_attach T (fun p => ‖L p (M.shifted z K p (moveCopy a c x))‖^2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ho]
  calc
    _ ≤ ∑ p ∈ T, ∑ A ∈ J, ‖L p (y A)‖^2 := by
      refine sum_le_sum fun p ht => ?_
      rw [M.shifted_boundary hp z K h ht (hw ht) (hg p ht) hx]
      exact single_le_sum (f := fun A => ‖L p (y A)‖^2) (fun _ _ => sq_nonneg _)
        (mem_image_of_mem M.active ht)
    _ ≤ ∑ _A ∈ J, (gate z K (b*m-g) * ‖x‖)^2 := by
      rw [sum_comm]
      refine sum_le_sum fun A _ => (h.squares_le (y A)).trans ?_
      exact pow_le_pow_left₀ (norm_nonneg _) ((move_norm ..).trans
        (M.edgePart_bound hK _ A x)) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc,mul_pow (J.card : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show J.card ≤ J.card ^ 2 from Nat.le_self_pow (by decide : 2 ≠ 0) _)

end Model

end TruthMines.Results.StabilizerBarrier
