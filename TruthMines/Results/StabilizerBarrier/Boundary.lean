module

public import TruthMines.Results.StabilizerBarrier.ShiftedFailure
public import TruthMines.Results.StabilizerBarrier.TransferRank
public import TruthMines.Results.StabilizerBarrier.MomentLeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The boundary argument at separation of order sqrt(g m) log log(m k)
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate


open Boundary

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν]
  {l m k g : ℕ} {b δ R z : ℝ}

namespace Model

theorem generators (M : Model Ω l m) {T : Finset (Label l)} {v : Vec Ω}
    (hl : M.Local k g) (hv : M.Outcome T v) :
    ∃ C ⊆ T, C.card ≤ m*k ∧ M.frame.fixed v C = M.frame.fixed v T := by
  choose C hc hs he using M.small_selected hl hv
  let A := univ.biUnion C
  have ha : A ⊆ T := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hc i hi
  refine ⟨A,ha,?_,le_antisymm ?_ ?_⟩
  · refine (card_biUnion_le ..).trans ((sum_le_sum fun i _ => hs i).trans ?_)
    simp
  · intro x hx p hp
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub hp)
    exact he i x (fun q hq => hx q (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩)) p hp hi
  · exact fun _ hx p hp => hx p (ha hp)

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
    (ht : C.card * gate z (64*R) (b*m-g) ≤ 1/32) (a c : Fin 3) :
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

theorem boundary_rank (hm : 0 < m) (hg : 0 < g) (hδ : 0 < δ)
    (hl : M.Local k g) (hp : Protected M b)
    (hv : M.Outcome T v) (hv' : energy (diag M.total) v ≤ (b-δ)*m)
    (hd : 64 * Real.sqrt (g*(m : ℝ)) ≤ δ*m)
    (ht : (m : ℝ)*k * Real.exp (-Real.exp
       ((δ*m-g)/(64*Real.sqrt (g*(m:ℝ))) - 8)) ≤ 1/32) :
    3 ∣ Module.finrank ℂ (M.frame.fixed v T) := by
  obtain ⟨C,hc,hs,hw⟩ := M.generators hl hv
  have hsub : C ⊆ M.words := hc.trans hv.selected.sub
  obtain ⟨Y,L,h⟩ := M.frame.first_failure v C
    (fun p a q e => hv.selected.compatible p (hc a) q (hc e))
  obtain ⟨_,_,h₀⟩ := M.frame.first_failure v T hv.selected.compatible
  have ha (p : Label l) (hh : p ∈ C) : (M.active p).card ≤ g := by
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hsub hh)
    exact hl.2 i p hi
  let R := Real.sqrt (g*(m:ℝ))
  let z := (b-δ)*m+8*(64*R)
  have hR : 0 < R := by unfold R; positivity
  have hgate : C.card * gate z (64*R) (b*m-g) ≤ 1/32 := by
    have hc' : (C.card : ℝ) ≤ m * (k:ℝ) := by exact_mod_cast hs
    unfold gate
    have eq : (b*m-g-z)/(64*R) = (δ*m-g)/(64*R)-8 := by
      unfold z
      field_simp
      ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans ht
  rw [← hw]
  refine h.rank_of_transfer ?_ ?_
  · intro y hy
    have hf := M.energy_fluctuation hl hv h₀ (show y ∈ M.frame.fixed v T by rwa [← hw])
    exact M.move_error hp h hsub ha hy hR rfl hf
      (add_le_add_left hv' (8*(64*R))) hgate
  · intro y hy
    have he := M.high_leakage hm hδ hl hp hv hv' (show y ∈ M.frame.fixed v T by rwa [← hw])
      1 (by push_cast; linarith only [hd,hR])
    norm_num at he
    linarith only [he,split_norm y,sq_nonneg ‖y‖]

end Model

end TruthMines.Results.StabilizerBarrier
