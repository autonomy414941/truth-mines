module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Sheets
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonChessboard

/-!
# Electric-flux projection and the static-quark reflection bound

The signed insertion is not pointwise positive. Its *reflected inner product*
has the exact electric-sector weight (one minus the twisted partition ratio,
divided by two). A bounded boundary observable odd under the intervening
link change has squared expectation at most four times that weight.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Normalized weight of the odd electric-flux sector. -/
noncomputable def electricFlux (β : ℝ) (d : Fin 4) (v : ZMod (L d)) : ℝ :=
  (1 - twistedPartition β (stack d v 0) / partitionFunction 2 L β) / 2

theorem reflectedCS {M : ℕ} (hM : L 0 = 2*M) (β : ℝ) (f g : GaugeConfig 2 L → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ U V, (∀ e, IsClosedPosHalfLink M e → U e = V e) → f U = f V)
    (hg' : ∀ U V, (∀ e, IsClosedPosHalfLink M e → U e = V e) → g U = g V) :
    wilsonExpectation 2 L β (fun U => f (siteReflectConfig U) * g U) ^ 2 ≤
    wilsonExpectation 2 L β (fun U => f (siteReflectConfig U) * f U) *
    wilsonExpectation 2 L β (fun U => g (siteReflectConfig U) * g U) := by
  have h := wilsonExpectationC_siteReflect_cauchy_schwarz hM β
    (fun (_ : Unit) U => (f U : ℂ)) (fun (_ : Unit) U => (g U : ℂ))
    (fun _ => Complex.continuous_ofReal.comp hf) (fun _ => Complex.continuous_ofReal.comp hg)
    (fun _ U V hw => congrArg Complex.ofReal (hf' U V hw))
    (fun _ U V hw => congrArg Complex.ofReal (hg' U V hw))
  simpa only [Fintype.sum_unique, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, wilsonExpectationC_ofReal_eq, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.ofReal_re] using h

theorem electricFlux_boundary_sq {M : ℕ} (hM : L 0 = 2*M) (β : ℝ)
    (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d)) (P : GaugeConfig 2 L → ℝ)
    (hc : Continuous P) (hb : ∀ U, |P U| ≤ 1)
    (hlocal : ∀ U V, (∀ e, IsClosedPosHalfLink M e → U e = V e) → P U = P V)
    (hθ : ∀ U, P (siteReflectConfig U) = P U)
    (hodd : ∀ U, P (flipConfig (seam d v) U) = -P U) :
    wilsonExpectation 2 L β P ^ 2 ≤ 4 * electricFlux β d v := by
  let A := insertion β (stack d v 0)
  let B := insertion β (stack d v (-1))
  let μ := wilsonMeasure 2 L β
  let E := fun f : GaugeConfig 2 L → ℝ => ∫ U, f U ∂μ
  have e (f : GaugeConfig 2 L → ℝ) : wilsonExpectation 2 L β f = E f :=
    (integral_wilsonMeasure β f).symm
  have contA : Continuous A := continuous_insertion β _
  have contB : Continuous B := continuous_insertion β _
  have I {f : GaugeConfig 2 L → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eSub (f g : GaugeConfig 2 L → ℝ) (hf : Continuous f) (hg : Continuous g) :
      E (fun U => f U - g U) = E f - E g := integral_sub (I hf) (I hg)
  have eAdd (f g : GaugeConfig 2 L → ℝ) (hf : Continuous f) (hg : Continuous g) :
      E (fun U => f U + g U) = E f + E g := integral_add (I hf) (I hg)
  have reflA (U : GaugeConfig 2 L) : A (siteReflectConfig U) = B U := by
    simp only [A, B, insertion_siteReflect, stack_reflect d hd]
  have ea : E A = twistedPartition β (stack d v 0) / partitionFunction 2 L β := by
    rw [← e]; exact expectation_insertion β _
  have eb : E B = E A := by rw [← e, ← e, expectation_insertion, expectation_insertion,
    partition_stack_eq β d hd]
  have disj (p : Plaquette4D L) (h : stack d v 0 p = true) : stack d v (-1) p = false := by
    have hxy := (of_decide_eq_true h : _ ∧ _ ∧ _ ∧ _).2.2.1
    have hlen : 1 < L 0 := by have := NeZero.pos (L 0); omega
    have hn : (1 : ZMod (L 0)) ≠ 0 := by
      intro H
      have hh := congrArg ZMod.val H
      have hv : (1 : ZMod (L 0)).val = 1 := by
        simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n := L 0) hlen
      simp [hv] at hh
    simp [stack, hxy, hn]
  have eab : E (fun U => A U * B U) = 1 := by
    rw [← e]
    simp only [A, B, insertion_disjoint_mul β _ _ disj, expectation_insertion,
      partition_stack_pair β d hd, div_self (partitionFunction_pos 2 L β).ne']
  have odd0 : E (fun U => A U * P U) = 0 := by
    have hcng := expectation_insertion_change β (stack d v 0) (seam d v) P
    have hb' : E (fun U => B U * P U) = E (fun U => A U * P U) := by
      simpa only [e, reflA, hθ] using wilsonExpectation_comp_siteReflect β (fun U => A U * P U)
    have hneg : E (fun U => B U * -P U) = - E (fun U => B U * P U) := by
      simp only [E, mul_neg, integral_neg]
    simp only [seam_moves_stack d hd, hodd, e] at hcng
    change E (fun U => A U * P U) = E (fun U => B U * -P U) at hcng
    rw [hneg, hb'] at hcng
    linarith
  let Q := fun U => 1 - A U
  have CS := reflectedCS hM β P Q hc (continuous_const.sub contA) hlocal
    (fun U V hw => congrArg (1 - ·) (insertion_stack_local hM β d hd v U V hw))
  simp only [e, hθ, Q, reflA] at CS
  have cross : E (fun U => P U * (1 - A U)) = E P := by
    have heq (U) : P U * (1 - A U) = P U - A U * P U := by ring
    simp only [heq]
    rw [eSub P (fun U => A U * P U) hc (contA.mul hc), odd0, sub_zero]
  have quad : E (fun U => (1 - B U) * (1 - A U)) = 4 * electricFlux β d v := by
    have alg (U) : (1 - B U) * (1 - A U) = (1 - B U) - A U + A U * B U := by ring
    have hx : E (fun U => (1 - B U) - A U + A U * B U) =
        (1 - E B) - E A + E (fun U => A U * B U) := by
      rw [eAdd (fun U => (1 - B U) - A U) (fun U => A U * B U)
            ((continuous_const.sub contB).sub contA) (contA.mul contB),
          eSub (fun U => 1-B U) A (continuous_const.sub contB) contA,
          eSub (fun _ => 1) B continuous_const contB]
      simp [E, μ]
    simp only [alg, hx, eab, eb, ea, electricFlux]
    ring
  have hp : E (fun U => P U * P U) ≤ 1 := by
    calc
      _ ≤ ∫ _ : GaugeConfig 2 L, (1:ℝ) ∂μ := integral_mono (I (hc.mul hc)) (integrable_const _)
        (fun U => by change P U * P U ≤ 1; obtain ⟨b₁,b₂⟩ := abs_le.mp (hb U); nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - P U) (by linarith : 0 ≤ 1 + P U)])
      _ = _ := by simp
  rw [cross, quad] at CS
  have hq0 : 0 ≤ 4 * electricFlux β d v := by
    have pos := (wilsonExpectationC_siteReflect_pos hM β (F := fun U => (Q U : ℂ))
      (Complex.continuous_ofReal.comp (continuous_const.sub contA))
      (fun U V hw => congrArg Complex.ofReal (congrArg (1 - ·) (insertion_stack_local hM β d hd v U V hw)))).2
    simpa only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, wilsonExpectationC_ofReal_eq,
      Complex.ofReal_re, e, Q, reflA, quad] using pos
  rw [e]
  exact CS.trans ((mul_le_mul_of_nonneg_right hp hq0).trans_eq (one_mul _))

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
