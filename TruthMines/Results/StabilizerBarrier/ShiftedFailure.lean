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
  {l m k g : ℕ} {b z K : ℝ}
open Boundary

theorem Frame.Split.one_contraction {F : Frame Ω l} {v : Vec Ω} {T : Finset (Label l)}
    {Y : Op Ω} {L : Label l → Op Ω} (h : F.Split v T Y L)
    {p : Label l} (hp : p ∈ T) (x : Vec Ω) : ‖L p x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((single_le_sum (f := fun a => ‖L a x‖^2) (fun _ _ => sq_nonneg _) hp).trans
      (h.squares_le x))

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

theorem shifted_boundary (hp : Protected M b) (hK : 0 < K)
    (h : M.frame.Split v T Y L) {p : Label l} (ht : p ∈ T)
    (hw : p ∈ M.words) (hg : (M.active p).card ≤ g)
    (hx : x ∈ M.frame.fixed v T) (a c : Fin 3) :
    ‖L p (M.shifted z K p (moveCopy a c x))‖ ≤ gate z K (b*m-g) * ‖x‖ := by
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
  apply (h.one_contraction ht _).trans
  apply (move_norm a c _).trans
  rw [hs]
  apply diagonal_bound _ (Real.exp_pos _).le
  intro i
  by_cases hu : u i < b*m-g
  · simp only [f,ite_eq_left hu,sub_self,abs_zero]
    exact (Real.exp_pos _).le
  · simp only [f,ite_eq_right hu,sub_zero,abs_of_pos (show 0 < gate z K (u i)
      from Real.exp_pos _)]
    exact gate_mono hK (not_lt.mp hu)

theorem shifted_total (hp : Protected M b) (hK : 0 < K)
    (h : M.frame.Split v T Y L) (hw : T ⊆ M.words)
    (hg : ∀ p ∈ T, (M.active p).card ≤ g)
    (hx : x ∈ M.frame.fixed v T) (a c : Fin 3) :
    ‖M.shiftedRows T L z K (moveCopy a c x)‖ ≤ T.card * gate z K (b*m-g) * ‖x‖ := by
  have h₁ : 0 < gate z K (b*m-g) := Real.exp_pos _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum (s := (univ : Finset T)) fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (M.shifted_boundary (z := z) hp hK h i.property (hw i.property) (hg i.val i.property) hx a c)
    2).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc,mul_pow (T.card : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show T.card ≤ T.card ^ 2 from Nat.le_self_pow (by decide : 2 ≠ 0) _)

end Model

end TruthMines.Results.StabilizerBarrier
