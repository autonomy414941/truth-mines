module

public import TruthMines.Results.StabilizerBarrier.ShiftedFailure
public import TruthMines.Results.StabilizerBarrier.TransferRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The boundary argument at separation of order sqrt(g m) times a double logarithm of the cone count
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

open Boundary

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν]
  {l m g : ℕ} {b δ R z : ℝ}

namespace Model

theorem norm_failed (M : Model Ω l m) {v : Vec Ω} {T : Finset (Label l)}
    {Y : Op Ω} {L : Label l → Op Ω} (h : M.frame.Split v T Y L)
    (x : Vec Ω) : ‖M.rows T L 0 x‖ = ‖x - Y x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rows_sq,h.residual]
  simp only [pow_zero,Module.End.one_apply]
  linarith only [h.squares x]

theorem failed_delta (M : Model Ω l m) {v : Vec Ω} {T : Finset (Label l)}
    {Y : Op Ω} {L : Label l → Op Ω} (h : M.frame.Split v T Y L)
    (x y : Vec Ω) : ‖M.rows T L 0 x - M.rows T L 0 y‖ ≤ ‖x-y‖ := by
  have hd : M.rows T L 0 x - M.rows T L 0 y = M.rows T L 0 (x-y) := by
    apply PiLp.ext
    intro a
    simp [rows]
  rw [hd,M.norm_failed h]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h.residual]
  exact sub_le_self _ (sq_nonneg _)

variable (M : Model (Sector ρ ν) l m)
  {v x : Vec (Sector ρ ν)} {T C : Finset (Label l)}
  {Y : Op (Sector ρ ν)} {L : Label l → Op (Sector ρ ν)}

theorem move_error (hp : Protected M b)
    (h : M.frame.Split v C Y L) (hw : C ⊆ M.words)
    (hg : ∀ p ∈ C, (M.active p).card ≤ g)
    (hx : x ∈ M.frame.fixed v C) (hR : 0 < R) (hr : Real.sqrt (g*(m:ℝ)) = R)
    {E : ℝ} (he : ‖M.centered E x‖ ≤ R*‖x‖) (hz : E+8*(64*R) ≤ z)
    (ht : (C.image M.active).card * gate z (64*R) (b*m-g) ≤ 1/32) (a c : Fin 3) :
    ‖moveCopy a c x - Y (moveCopy a c x)‖ ≤ ‖x‖/8 := by
  let u := moveCopy a c x
  let s := M.smooth z (64*R)
  let w := M.shiftedRows C L z (64*R) u
  have h₁ : ‖w‖ ≤ (1/32) * ‖x‖ :=
    (M.shifted_total hp (by positivity) h hw hg hx a c).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h₂ : ‖M.rows C L 0 (s u) - w‖ ≤ ‖x‖/63 := by
    rw [norm_sub_rev]
    exact (M.shift_bound h hg hR hr z u).trans (by gcongr; exact move_norm ..)
  have h₃ : ‖M.rows C L 0 u - M.rows C L 0 (s u)‖ ≤ ‖x‖/32 := by
    refine (M.failed_delta h _ _).trans ?_
    unfold u s
    rw [M.smooth_move hp,← map_sub]
    exact (move_norm ..).trans (M.smooth_error he hR hz)
  rw [← M.norm_failed h]
  linarith only [h₁,h₂,h₃,norm_le_norm_sub_add (M.rows C L 0 u) (M.rows C L 0 (s u)),
    norm_le_norm_sub_add (M.rows C L 0 (s u)) w,norm_nonneg x]

theorem boundary_rank {q : ℕ} (hm : 0 < m) (hg : 0 < g) (hδ : 0 < δ)
    (hl : M.Local g) (hp : Protected M b)
    (hv : M.Outcome T v) (hv' : energy (diag M.total) v ≤ (b-δ)*m)
    (hs : (T.image M.active).card ≤ q)
    (hd : 64 * Real.sqrt (g*(m : ℝ)) ≤ δ*m)
    (ht : (q : ℝ) * Real.exp (-Real.exp
       ((δ*m-g)/(64*Real.sqrt (g*(m:ℝ))) - 8)) ≤ 1/32) :
    3 ∣ Module.finrank ℂ (M.frame.fixed v T) := by
  obtain ⟨Y,L,h⟩ := M.frame.first_failure v T hv.selected.compatible
  have ha (p : Label l) (hh : p ∈ T) : (M.active p).card ≤ g := by
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub hh)
    exact hl i p hi
  let R := Real.sqrt (g*(m:ℝ))
  let z := (b-δ)*m+8*(64*R)
  have hR : 0 < R := by unfold R; positivity
  have hgate : (T.image M.active).card * gate z (64*R) (b*m-g) ≤ 1/32 := by
    have hc' : ((T.image M.active).card : ℝ) ≤ q := by exact_mod_cast hs
    unfold gate
    have eq : (b*m-g-z)/(64*R) = (δ*m-g)/(64*R)-8 := by
      unfold z
      field_simp
      ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans ht
  refine h.rank_of_transfer ?_ ?_
  · intro y hy
    have hf := M.energy_fluctuation hl hv h hy
    exact M.move_error hp h hv.selected.sub ha hy hR rfl hf
      (add_le_add_left hv' (8*(64*R))) hgate
  · intro y hy
    exact M.interior hp hv' hδ hm (M.energy_fluctuation hl hv h hy) hd

end Model

end TruthMines.Results.StabilizerBarrier
