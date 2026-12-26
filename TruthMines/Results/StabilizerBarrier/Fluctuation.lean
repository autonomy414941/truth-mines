module

public import TruthMines.Results.StabilizerBarrier.Centered
public import TruthMines.Results.StabilizerBarrier.RowBound
public import TruthMines.Results.StabilizerBarrier.Protection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A second moment on the whole completed sign space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω ρ ν : Type} [Fintype Ω] [Fintype ρ] [Fintype ν] {l m g : ℕ}

namespace Model

variable (M : Model Ω l m) {T : Finset (Label l)} {v : Vec Ω}
    {Y : Op Ω} {L : Label l → Op Ω}

theorem energy_fluctuation (hl : M.Local g) (hv : M.Outcome T v)
    (h : M.frame.Split v T Y L) {x : Vec Ω} (hx : x ∈ M.frame.fixed v T) :
    ‖M.centered (energy (diag M.total) v) x‖ ≤ Real.sqrt (g * (m : ℝ)) * ‖x‖ := by
  let E := energy (diag M.total) v
  let A := M.centered E
  have hy : Y (A x) = 0 := by
    have hz := M.centered_orthogonal hv (h.passes (A x)) hx
    have he : (⟪Y (A x),Y (A x)⟫_ℂ).re = 0 :=
      (congrArg Complex.re (h.inner _ (h.passes _) (A x))).trans hz
    rw [show (⟪Y (A x),Y (A x)⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  have hg (a : Label l) (ha : a ∈ T) : (M.active a).card ≤ g := by
    obtain ⟨i,hi⟩ := (M.mem_words _).mp (hv.selected.sub ha)
    exact hl i a hi
  have he (a : Label l) (ha : a ∈ T) : L a (A x) = L a (M.restrictedSum a x) := by
    rw [← sub_eq_zero,← map_sub,← LinearMap.sub_apply]
    apply h.kills _ ha
    have hc : Commute (M.frame.signed v a) (A - M.restrictedSum a) :=
      M.remove_neighborhood E a v
    rw [← Module.End.mul_apply,hc.eq,Module.End.mul_apply,hx a ha]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hs := h.squares (A x)
  rw [hy,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hs
  rw [← hs,mul_pow,Real.sq_sqrt (by positivity)]
  have H := M.counted_powers h hg 1 x
  simp only [pow_one] at H
  exact (sum_congr rfl fun a ha => congrArg (fun z => ‖z‖^2) (he a ha)).trans_le H

variable (D : Model (Sector ρ ν) l m) {b δ E : ℝ}

theorem interior (hp : Protected D b) (he : E ≤ (b-δ)*m) (hδ : 0 < δ) (hm : 0 < m)
    {w : Vec (Sector ρ ν)} {R : ℝ}
    (hs : ‖D.centered E w‖ ≤ R * ‖w‖) (hd : 64 * R ≤ δ * m) :
    ‖w‖^2 ≤ 2 * ‖inside w‖^2 := by
  have hy : (δ * m)^2 * outside w ≤ ‖D.centered E w‖^2 := by
    rw [centered,diagonal_norm,Fintype.sum_sum_type,outside,mul_sum]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => ?_)
      (sum_le_sum fun i _ => ?_)
    · positivity
    · have ha : δ * m ≤ D.total (.inr i) - E := by linarith only [he,hp.1 i]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) (sq_nonneg _)
  have hu := hs.trans (mul_le_mul_of_nonneg_right (show R ≤ δ * m / 2 by
    linarith only [hd,show 0 < δ * m by positivity]) (norm_nonneg w))
  have hb := hy.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  have hout : outside w ≤ ‖w‖^2 / 4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ * (m:ℝ))^2)
    linarith only [hb]
  linarith only [hout,split_norm w,sq_nonneg ‖w‖]

end Model

end TruthMines.Results.StabilizerBarrier
