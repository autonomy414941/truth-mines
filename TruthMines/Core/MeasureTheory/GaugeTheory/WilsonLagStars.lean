module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLagObstruction

/-!
# A 27-observable test at spatial side sixteen

The three blocks have multiplicities 3, 12 and 12. Real winding lines
at zero, axial and diagonal transverse momenta motivate these sizes.
All hypotheses below refer to exact linear operators and exact moments.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect.Winding

open WilsonShapeTwo WilsonThermal

abbrev K := Fin 3 ⊕ Fin 12 ⊕ Fin 12

def levels (a b c : ℝ) : K → ℝ :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c))

theorem levels_sum (a b c : ℝ) :
    ∑ k, levels a b c k ^ 12 = 3*a^12 + 12*b^12 + 12*c^12 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [levels]
  ring

variable {N : ℕ} {β : ℝ}

abbrev cyl (N : ℕ) (hβ : 0 ≤ β) := transfer N (axes (4*4) (4*4) (4*4)) hβ

structure Data (N : ℕ) (hβ : 0 ≤ β) (A : K → ProbeSpace N 4 →L[ℂ] ProbeSpace N 4)
    (B : K → ℝ) : Prop where
  pos : ∀ k, 0 < B k
  op : ∀ k, ‖A k‖^2 ≤ 128
  symm : ∀ k, (cyl N hβ).ReversibleEntries (A k)
  odd : ∀ k m, 0 < m → (cyl N hβ).mean (12*m) 0 (A k) = 0
  early : (cyl N hβ).GramBound 36 1 A B

variable {hβ : 0 ≤ β} {A : K → ProbeSpace N 4 →L[ℂ] ProbeSpace N 4} {B : K → ℝ}

theorem Data.violates (D : Data N hβ A B) {x z e : ℝ} {r : K → ℝ} (hx : 0 < x)
    (hz : 0 ≤ z) (hz' : x ≤ z^12) (hc : 0.54^2*z^30 ≤ 0.000001)
    (ht : z^36*128 ≤ e) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 0.54)
    (hs : x < ∑ k, r k^12)
    (hu : ∀ k, (r k^2 + 0.000001) * B k + e ≤ (cyl N hβ).lag 36 3 (A k)) :
    ¬ProbeBudget N hβ 4 x := by
  intro hb
  let ρ := x ^ ((1:ℝ)/12)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hx.le _
  have he : ρ^12 = x := by
    unfold ρ
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hle : ρ ≤ z := (pow_le_pow_iff_left₀ hρ hz (by decide : 12 ≠ 0)).mp (he.trans_le hz')
  apply hs.not_ge
  refine hb (i := 1) (p := 36) (d := 2) (by decide) (by decide) (by decide) hρ he D.odd
    ⟨by decide,D.symm,D.pos,fun k => (hr k).1,D.early,fun k => ?_⟩
  change r k^2 * B k * (1+ρ^30) + ρ^36 * ‖A k‖^2 ≤ _
  apply le_trans _ (hu k)
  apply add_le_add
  · have hw := (mul_le_mul (pow_le_pow_left₀ (hr k).1 (hr k).2 2)
      (pow_le_pow_left₀ hρ hle 30) (pow_nonneg hρ _) (sq_nonneg _)).trans hc
    linarith only [mul_le_mul_of_nonneg_right hw (D.pos k).le]
  · exact (mul_le_mul (pow_le_pow_left₀ hρ hle 36) (D.op k)
      (sq_nonneg _) (pow_nonneg hz _)).trans ht

theorem Data.reject_test (D : Data N hβ A B)
    (hu : ∀ k, (levels 0.54 0.493 0.444 k ^ 2 + 0.000001)*B k + 0.000016 ≤
      (cyl N hβ).lag 36 3 (A k)) : ¬Test N β 4 := by
  intro h
  apply D.violates (z := 0.643) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ hu (h.probe_budget hβ)
  · rintro (k|k|k) <;> norm_num [levels]
  · rw [levels_sum]
    norm_num

theorem reject_node {A : K → ProbeSpace 2 4 →L[ℂ] ProbeSpace 2 4} (D : Data 2 hβ A B)
    (hu : ∀ k, (levels 0.52 0.47 0.425 k ^ 2 + 0.000001)*B k + 0.000004 ≤
      (cyl 2 hβ).lag 36 3 (A k)) : ¬Node 4 β 0.004 := by
  intro h
  apply D.violates (z := 0.616) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ hu (h.probe_budget hβ)
  · rintro (k|k|k) <;> norm_num [levels]
  · rw [levels_sum]
    norm_num

end TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect.Winding
