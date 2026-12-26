module

public import TruthMines.Results.SubWeyl.Normal

/-!
# Uniform estimate on the critical line

Both logarithmic frequencies may vary. No lower bound on either of them
is needed, including at a transition where one archimedean twist vanishes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

variable (A : Angle) {u : ℝ} (hu : 1 < u) (w : Word) {ε : ℝ}

theorem Word.central_nonneg (v : Word) : 0 ≤ v.pair.central := by
  unfold Pair.central
  linarith [v.good.k₀,v.good.l₀]

theorem height_ge (u : ℝ) (j : ℤ) (t : ℝ) : 1 ≤ height u j t :=
  (conductor_ge _ _).trans (vertical_cond u j t)

theorem window_factor (c t : ℝ) :
    mellinWindow (band hu) (c*Complex.I-vertical t) =
      character (mellinWindow (band hu) (-(1:ℂ)/2)) (verticalFreq c t) := by
  funext x
  simp only [character,mellinWindow,vertical_factor,mul_assoc]

theorem critical_shell (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, ∀ t : ℝ, ∀ n : ℕ,
      ‖shellSum A hu j (vertical t) n‖ ≤
        C * (u^(-ε/2))^n * (height u j t)^(w.pair.central+ε) := by
  have hb := band_shape hu
  let z := -(1:ℂ)/2
  obtain ⟨C,hC,h⟩ := uniform_shell A w hb.cpt hb.away (isCompact_singleton (x := z))
    hb.joint (fun a _ => mellin_support _ _) hb.joint (fun a _ => mellin_support _ _) hε
  refine ⟨C,hC,fun j t n => ?_⟩
  have hm := h z (mem_singleton _) (unitFrame u n)
    (verticalFreq (angleFreq u j) t) (verticalFreq (-angleFreq u j) t) (frame_ge hu n)
  rw [frame_volume hu,← window_factor,← window_factor] at hm
  have he : first u j (vertical t) = (angleFreq u j:ℂ)*Complex.I-vertical t := rfl
  have he' : second u j (vertical t) = ↑(-angleFreq u j)*Complex.I-vertical t := by
    simp only [second,beta,Complex.ofReal_neg,neg_mul]
  have hp := pow_pos (zero_lt_one.trans hu) n
  rw [shellSum,norm_mul,scalar_norm hu,he,he',vertical_re]
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hp.le _)).trans ?_
  let p := verticalFreq (angleFreq u j) t
  let q := verticalFreq (-angleFreq u j) t
  calc
    _ = C * (u^n)^(-(1/2:ℝ) + (1/2-ε/2)) * (conductor p q)^(w.pair.central+ε) := by
      rw [Real.rpow_add hp]
      unfold p q
      ring
    _ ≤ _ := by
      rw [show -(1/2:ℝ)+(1/2-ε/2) = -ε/2 by ring,geom_power hu]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (conductor_pos p q).le
        (vertical_cond u j t) (add_nonneg w.central_nonneg hε.le)) (by positivity)

theorem critical_estimate (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, j ≠ 0 → ∀ t : ℝ,
      ‖continuation A hu j (vertical t)‖ ≤ C * (height u j t)^(w.pair.central+ε) := by
  obtain ⟨C,hC,h⟩ := critical_shell A hu w hε
  obtain ⟨D,hD,hd⟩ := correction_uniform hu
  let v := fun n : ℕ => C*(u^(-ε/2))^n
  have hp := zero_lt_one.trans hu
  have hv : Summable v := (geom_summable hu (show -ε/2 < 0 by linarith)).mul_left C
  have hV : 0 ≤ ∑' n, v n := tsum_nonneg fun n => by unfold v; positivity
  have ha := A.pos
  refine ⟨((∑' n, v n)+D/(2*A.d))/2,by positivity,fun j hj t => ?_⟩
  let H := (height u j t)^(w.pair.central+ε)
  have hH : 1 ≤ H := Real.one_le_rpow (height_ge u j t) (add_nonneg w.central_nonneg hε.le)
  have hs := (shell_summable A hu j (vertical t)).norm
  have hh := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (h j t) (hv.mul_right H))
  rw [tsum_mul_right] at hh
  have dd : ‖correction hu j (vertical t) / ((2*A.d : ℝ) : ℂ)‖ ≤ D/(2*A.d)*H := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*A.d)]
    exact (div_le_div_of_nonneg_right (hd j hj t) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hH)
  rw [continuation,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hh dd))
    (by norm_num)).trans_eq ?_
  change ((∑' n, v n)*H+D/(2*A.d)*H)/2 = ((∑' n, v n)+D/(2*A.d))/2*H
  ring


end TruthMines.Results.SubWeyl
