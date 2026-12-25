module

public import TruthMines.Results.StrictStability.Interpolation
public import TruthMines.Results.StrictStability.Extraction

/-!
A fixed pair of rational matrices whose nonempty products are uniformly
comparable, in maximum entry, to the exponential of the real score.
Neither a change of basis over a number field nor an extra spectral
component is required.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix Real

variable {U V : Type} [Fintype U] [Fintype V]

private theorem coordinate_bound [Nonempty V] (D : Matrix V U ℚ) :
    ∃ b : ℝ, ∀ {T : Type} (A : Matrix T V ℚ) i j, ∃ k,
      |((A*D) i j : ℝ)| ≤ exp b * |(A i k : ℝ)| := by
  let c := ∑ k, ∑ j, |(D k j:ℝ)|
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨log (1+c),fun {_} A i j => ?_⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun l => |(A i l:ℝ)|) Finset.univ_nonempty
  refine ⟨k,?_⟩
  rw [exp_log (by linarith),Matrix.mul_apply]
  push_cast
  calc
    _ ≤ ∑ l, |(A i l:ℝ) * (D l j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (∑ z, |(D l z:ℝ)|) * |(A i k:ℝ)| := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul,mul_comm]
      exact mul_le_mul (Finset.single_le_sum (f := fun z => |(D l z:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (hk _ hl) (abs_nonneg _) (by positivity)
    _ = c * |(A i k:ℝ)| := by rw [←Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith

structure ClockMatrix (U : Type) [Fintype U] [DecidableEq U] where
  letters : Bool → Matrix U U ℚ
  C : ℝ
  B : ℝ
  radius : ℝ
  s : ℝ
  R : ℝ
  fine : Fine C B radius s
  upper (w : Word) (hw : w ≠ []) (i j : U) :
    |(wordProd letters w i j:ℝ)| ≤ exp (R + 210*energy s w)
  witness (w : Word) (hw : w ≠ []) :
    ∃ i j, exp (-R + 210*energy s w) ≤ |(wordProd letters w i j:ℝ)|

theorem interpolate_clock [DecidableEq U] {r : Word → ℚ} (P : Interpolator r U V)
    {C B δ s : ℝ} (h : Fine C B δ s) (hr : ∀ w, (r w:ℂ) = traced s w) :
    Nonempty (ClockMatrix U) := by
  let : Nonempty U := ⟨P.rows.zero⟩
  let : Nonempty V := ⟨P.cols.zero⟩
  obtain ⟨G,hG⟩ := inner_inverse (P.slice [])
  obtain ⟨a,ha⟩ := coordinate_bound G
  obtain ⟨b,hb⟩ := coordinate_bound (P.slice [])
  have hlog (w : Word) (hw : w ≠ []) :
      |log |(r w:ℝ)| - 210 * energy s w| ≤ 64*C*s := by
    rw [←Complex.norm_ratCast,hr]
    exact h.control.log_cost w hw
  have hn (w : Word) : 0 < |(r w:ℝ)| := by
    rw [←Complex.norm_ratCast,hr]
    exact norm_pos_iff.mpr (traced_ne h.control.range w)
  let R := max (a+64*C*s+840*(budget C B*s)) (b+64*C*s)
  refine ⟨P.letters G,C,B,δ,s,R,h,?_,?_⟩
  · intro w hw i j
    rw [P.product hG w hw]
    obtain ⟨k,hk⟩ := ha (P.slice w) i j
    refine hk.trans ?_
    let u := P.rows.word i ++ w ++ P.cols.word k
    change exp a * |(r u:ℝ)| ≤ _
    have hu : u ≠ [] := by simp [u,hw]
    have he := (abs_le.mp (hlog u hu)).2
    have hh : energy s u ≤ energy s w + 4*(budget C B*s) := h.sub_bound _ _ _
    rw [←exp_log (hn u),←exp_add,exp_le_exp]
    linarith only [he,hh,le_max_left (a+64*C*s+840*(budget C B*s)) (b+64*C*s)]
  · intro w hw
    obtain ⟨k,hk⟩ := hb (wordProd (P.letters G) w) P.rows.zero P.cols.zero
    rw [P.reconstruct hG,P.at_zero] at hk
    refine ⟨P.rows.zero,k,le_of_mul_le_mul_left ?_ (exp_pos b)⟩
    refine le_trans ?_ hk
    rw [←exp_add,←exp_log (hn w),exp_le_exp]
    linarith only [(abs_le.mp (hlog w hw)).1,le_max_right (a+64*C*s+840*(budget C B*s)) (b+64*C*s)]

theorem rational_clock :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U), Nonempty (ClockMatrix U) := by
  classical
  obtain ⟨C,B,δ,s,h⟩ := fine_rational
  choose r hr using traced_rational s h.pos h.control.range
  have hf : FiniteKernel (fun u v => (r (u++v):ℂ)) := by
    simp only [hr]
    exact finite_traced _
  obtain ⟨U,V,hU,hV,⟨P⟩⟩ := finite_representation r hf
  exact ⟨U,hU,inferInstance,interpolate_clock P h hr⟩

end TruthMines.Results.StrictStability
