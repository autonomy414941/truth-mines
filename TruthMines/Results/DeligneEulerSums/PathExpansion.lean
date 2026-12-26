module

public import TruthMines.Results.DeligneEulerSums.Distribution
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Straight

/-!
# Evaluation of the path at a complex endpoint

The path on the line punctured at zero and the reciprocal endpoint
gives the nested polylogarithm series. The comparison uses uniqueness
of the differential equation on the open interval and the one-sided
limits at both tangential base points.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums.Expansion

open TruthMines.Core.NumberTheory.Transcendence Curves Tangent MixedTate.Hoffman
open Filter Topology

variable {b : Bool} {w : List Bool} {ξ : ℂˣ}

@[simp] theorem value_nil (z : ℂ) : value [] z = 1 := by
  simp [value, coeff, apply_ite Complex.ofReal, ite_mul]

@[simp] theorem value_zero (b : Bool) (w : List Bool) : value (b::w) 0 = 0 := by
  rw [value, (summable _ (by simp : ‖(0:ℂ)‖ < 1)).tsum_eq_zero_add]
  simp

theorem along (hz : ‖(ξ:ℂ)‖ ≤ 1) (hw : (b::w).getLast? ≠ some false)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ => value (b::w) ((ξ:ℂ)*(t:ℂ)))
      (value w ((ξ:ℂ)*(t:ℂ)) / ((t:ℂ) - liPole ξ b)) t := by
  have hn := sub_ne_zero.mpr ((mem_poleDomain _ _).mp (liPole_clear ξ hz t ht) b)
  have he : (ξ:ℂ) * ((t:ℂ) - liPole ξ b) = (ξ:ℂ) * t - if b then 1 else 0 := by
    cases b <;> simp [mul_sub]
  have hd := (deriv (b::w) (radial_lt hz ht)).comp (t:ℂ)
    ((hasDerivAt_id' (t:ℂ)).const_mul (ξ:ℂ))
  convert hd.comp_ofReal using 1
  all_goals try rfl
  rw [div_eq_iff hn, mul_one, mul_assoc, he, mul_comm (gradient _ _), equation hw (radial_lt hz ht)]

theorem forward_value (hz : ‖(ξ:ℂ)‖ ≤ 1) (hw : w.getLast? ≠ some false) :
    Set.EqOn (fun t : ℝ => forward (liPole ξ) t w)
      (fun t => value w ((ξ:ℂ)*(t:ℂ))) (Set.Ioo 0 1) := by
  induction w with
  | nil =>
    intro t ht
    simp only [value_nil]
    exact (traverse_forward (liPole_clear ξ hz) ht).aug
  | cons b w ih =>
    have he : (b::w).getLast? = some true := by simpa [List.getLast?_cons] using hw
    apply eq_path (forward_tendsto_zero _ _ true (List.mem_of_getLast? he) (by simp))
    · have h : Tendsto (fun t : ℝ => (ξ:ℂ)*t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousWithinAt
          (s := Set.Ioi 0) (x := (0:ℝ))).tendsto.const_mul (ξ:ℂ)
      simpa only [value_zero, Function.comp_def] using
        (deriv (b::w) (by simp : ‖(0:ℂ)‖ < 1)).continuousAt.tendsto.comp h
    intro t ht
    have hw' : w.getLast? ≠ some false := fun e => hw (by simp [List.getLast?_cons,e])
    exact ⟨_, forward_deriv_cons (liPole_clear ξ hz) ht _ _,
      by
        have e : forward (liPole ξ) t w = value w ((ξ:ℂ)*(t:ℂ)) := ih hw' ht
        rw [e]; exact along hz hw ht⟩

theorem straight_eq (hz : ‖(ξ:ℂ)‖ ≤ 1) (hne : (ξ:ℂ) ≠ 1)
    (hw : w.getLast? ≠ some false) :
    straight (liPole ξ) w = boundary w ξ := by
  have ht : Tendsto (fun t : ℝ => forward (liPole ξ) t w) (𝓝[<] 1)
      (𝓝 (straight (liPole ξ) w)) := by
    cases w with
    | nil =>
      have he : straight (liPole ξ) [] = 1 := (traverse_straight (liPole_clear ξ hz)).aug
      rw [he]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact (traverse_forward (liPole_clear ξ hz) ht).aug.symm
    | cons b w =>
      exact forward_tendsto_one (liPole_clear ξ hz) b w (by cases b <;> simp [hne])
  exact tendsto_nhds_unique_of_eventuallyEq ht (radial hw hz hne)
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using forward_value hz hw ht)

theorem straight_multipleLi (hz : ‖(ξ:ℂ)‖ ≤ 1) (hne : (ξ:ℂ) ≠ 1)
    {s : List ℕ} (hs : Positive s) :
    straight (liPole ξ) (word s) = (-1:ℂ)^s.length * multipleLi ξ s := by
  rw [straight_eq (w := word s) hz hne (code_end s.reverse), multipleLi_eq hs hz hne, ← mul_assoc, ← mul_pow]
  simp

end TruthMines.Results.DeligneEulerSums.Expansion
