module

public import TruthMines.Results.FiveBody.Motion

/-!
# Kinematics of a backward trace

A uniform bound on acceleration gives a quadratic error term in the
free-flight approximation. A large outward velocity along a fixed
direction prevents a return while the acceleration bound holds.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Motion

def Controlled (X : Motion) (t A : ℝ) :=
  X.Moves t ∧ ∃ a, X.Accel t a ∧ ‖a‖ ≤ A

variable {X Y : Motion} {A B t T R U : ℝ}

lemma Controlled.sub (hx : X.Controlled t A) (hy : Y.Controlled t B) :
    (X-Y).Controlled t (A+B) := by
  obtain ⟨h₁,a,h₂,h₃⟩ := hx
  obtain ⟨h₄,b,h₅,h₆⟩ := hy
  exact ⟨h₁.sub h₄,a-b,h₂.sub h₅,norm_sub_le_of_le h₃ h₆⟩

lemma Controlled.mono (hx : X.Controlled t A) (hle : A ≤ B) :
    X.Controlled t B := by
  obtain ⟨h,a,ha,hh⟩ := hx
  exact ⟨h,a,ha,hh.trans hle⟩

lemma impulse (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.u t - X.u 0‖ ≤ t*A := by
  simpa only [sub_zero] using change_le_const (f := X.u) ht (C := A) (fun s hs => (h s hs).2)

lemma drift (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, X.Moves s)
    (hu : ∀ s ∈ Icc 0 t, ‖X.u s‖ ≤ U) : ‖X.q t - X.q 0‖ ≤ t*U := by
  simpa only [sub_zero] using change_le_const (f := X.q) ht (C := U)
    (fun s hs => ⟨_,h s hs,hu s hs⟩)

lemma speed (hA : 0 ≤ A) (hu : ‖X.u 0‖ ≤ U) (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.u t‖ ≤ U + T*A := by
  have he := (norm_sub_norm_le _ _).trans (impulse ht.1 h)
  linarith [mul_le_mul_of_nonneg_right ht.2 hA]

lemma reach (hA : 0 ≤ A) (hu : ‖X.u 0‖ ≤ U) (hq : ‖X.q 0‖ ≤ R)
    (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.q t‖ ≤ R + T*(U+T*A) := by
  have hb : ∀ s ∈ Icc 0 t, ‖X.u s‖ ≤ U+T*A := by
    intro s hs
    exact speed hA hu ⟨hs.1,hs.2.trans ht.2⟩ fun z hz => h z (Icc_subset_Icc_right hs.2 hz)
  have he := (norm_sub_norm_le _ _).trans (drift ht.1 (fun s hs => (h s hs).1) hb)
  have hn := (norm_nonneg _).trans (hb t (right_mem_Icc.mpr ht.1))
  linarith [mul_le_mul_of_nonneg_right ht.2 hn]

lemma free_error (hA : 0 ≤ A) (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.q t - (X.q 0 + t • X.u 0)‖ ≤ T^2*A := by
  let f (s : ℝ) := X.q s - s • X.u 0
  have h₁ : ∀ s ∈ Icc 0 t, ∃ d, HasDerivAt f d s ∧ ‖d‖ ≤ T*A := by
    intro s hs
    have hu := (hasDerivAt_id' s).smul_const (X.u 0)
    rw [one_smul] at hu
    exact ⟨_,HasDerivAt.sub (h s hs).1 hu, (impulse hs.1
      (fun z hz => h z (Icc_subset_Icc_right hs.2 hz))).trans
        (mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hA)⟩
  have he := change_le_const ht.1 h₁
  rw [show f 0 = X.q 0 by simp [f],show f t = X.q t - t • X.u 0 by rfl,sub_zero,
    sub_sub,add_comm (t • X.u 0)] at he
  have hT := ht.1.trans ht.2
  exact he.trans (by rw [sq, mul_assoc]; gcongr; exact ht.2)

lemma outward {e : Space} (he : ‖e‖ = 1) (hA : 0 ≤ A) (ht : t ∈ Icc 0 T)
    (hu : T*A ≤ ⟪e,X.u 0⟫) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ⟪e,X.q 0⟫ ≤ ‖X.q t‖ := by
  have h₁ : ∀ s ∈ Icc 0 t, ∃ d, HasDerivAt (fun z => ⟪e,X.q z⟫) d s ∧ 0 ≤ d := by
    intro s hs
    have hp := (inner_bound he _).trans (impulse (X := X) hs.1
      (fun z hz => h z (Icc_subset_Icc_right hs.2 hz)))
    rw [inner_sub_right] at hp
    refine ⟨_,(hasDerivAt_const s e).inner ℝ (h s hs).1,?_⟩
    rw [inner_zero_left,add_zero]
    linarith [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hA]
  have hv := increase_le_change ht.1 h₁
  have := (le_abs_self _).trans (inner_bound he (X.q t))
  linarith

end Motion
end TruthMines.FiveBody
