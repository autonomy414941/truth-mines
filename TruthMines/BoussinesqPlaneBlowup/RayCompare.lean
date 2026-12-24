import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparison for linear first-order systems

For `u' = b v`, `v' = a u` with `b ≥ 0` the quotient `v / u` solves the Riccati equation
`R' = a - b R²`. We state comparison principles in the linear form, which also covers `u = 0`.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- A function whose derivative is at least `C D` wherever `D < 0` stays nonnegative. -/
theorem nonneg_of_deriv_ge {D D' : ℝ → ℝ} {C x₀ x₁ : ℝ} (hD : ContinuousOn D (Icc x₀ x₁))
    (hD' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt D (D' x) (Ici x) x) (h0 : 0 ≤ D x₀)
    (h : ∀ x ∈ Ico x₀ x₁, D x < 0 → C * D x ≤ D' x) : ∀ x ∈ Icc x₀ x₁, 0 ≤ D x := by
  intro x hx
  have key : ∀ e : ℝ, 0 < e → -D x ≤ e * Real.exp ((C + 1) * (x - x₀)) := by
    intro e he
    have hB : ∀ y : ℝ, HasDerivAt (fun y => e * Real.exp ((C + 1) * (y - x₀)))
        ((C + 1) * (e * Real.exp ((C + 1) * (y - x₀)))) y := fun y => by
      have h1 : HasDerivAt (fun y : ℝ => (C + 1) * (y - x₀)) (C + 1) y := by
        simpa using ((hasDerivAt_id y).sub_const x₀).const_mul (C + 1)
      refine (h1.exp.const_mul e).congr_deriv ?_
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => -D y) (f' := fun y => -D' y)
      hD.neg (fun y hy => (hD' y hy).neg) ?_ (fun y _ => (hB y).continuousAt.continuousWithinAt)
      (fun y _ => (hB y).hasDerivWithinAt) ?_ hx
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
    · intro y hy hy'
      have hpos : 0 < e * Real.exp ((C + 1) * (y - x₀)) := by positivity
      have h2 : D y < 0 := by linarith
      have h3 := h y hy h2
      have h4 : D y = -(e * Real.exp ((C + 1) * (y - x₀))) := by linarith
      rw [h4] at h3
      linarith
  have hlim : Tendsto (fun e : ℝ => e * Real.exp ((C + 1) * (x - x₀))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun e : ℝ => e * Real.exp ((C + 1) * (x - x₀))) (𝓝 0)
        (𝓝 (0 * Real.exp ((C + 1) * (x - x₀)))) := tendsto_id.mul_const _
    rw [zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 : -D x ≤ 0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun e he => key e he)
  linarith

/-- The system `u' = b v`, `v' = a u` on `[x₀, x₁]`, with derivatives from the right. -/
structure Sys (a b u v : ℝ → ℝ) (x₀ x₁ : ℝ) : Prop where
  cu : ContinuousOn u (Icc x₀ x₁)
  cv : ContinuousOn v (Icc x₀ x₁)
  du : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt u (b x * v x) (Ici x) x
  dv : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt v (a x * u x) (Ici x) x

namespace Sys

variable {a b u v : ℝ → ℝ} {x₀ x₁ : ℝ}

theorem of_Icc (hu : ∀ x ∈ Icc x₀ x₁, HasDerivWithinAt u (b x * v x) (Icc x₀ x₁) x)
    (hv : ∀ x ∈ Icc x₀ x₁, HasDerivWithinAt v (a x * u x) (Icc x₀ x₁) x) : Sys a b u v x₀ x₁ where
  cu := fun x hx => (hu x hx).continuousWithinAt
  cv := fun x hx => (hv x hx).continuousWithinAt
  du := fun x hx => (hu x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
  dv := fun x hx => (hv x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

theorem mono (h : Sys a b u v x₀ x₁) {y₀ y₁ : ℝ} (h0 : x₀ ≤ y₀) (h1 : y₁ ≤ x₁) :
    Sys a b u v y₀ y₁ where
  cu := h.cu.mono (Icc_subset_Icc h0 h1)
  cv := h.cv.mono (Icc_subset_Icc h0 h1)
  du := fun x hx => h.du x ⟨h0.trans hx.1, hx.2.trans_le h1⟩
  dv := fun x hx => h.dv x ⟨h0.trans hx.1, hx.2.trans_le h1⟩

/-- A subsolution of the Riccati equation stays below `v / u`. -/
theorem lower (h : Sys a b u v x₀ x₁) (hb : ContinuousOn b (Icc x₀ x₁)) {P P' : ℝ → ℝ}
    (hP : ContinuousOn P (Icc x₀ x₁)) (hP' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt P (P' x) (Ici x) x)
    (hu : ∀ x ∈ Icc x₀ x₁, 0 ≤ u x) (hsub : ∀ x ∈ Ico x₀ x₁, P' x ≤ a x - b x * P x ^ 2)
    (h0 : P x₀ * u x₀ ≤ v x₀) : ∀ x ∈ Icc x₀ x₁, P x * u x ≤ v x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.mul hb)
  have key := nonneg_of_deriv_ge (D := fun x => v x - P x * u x)
    (D' := fun x => a x * u x - (P' x * u x + P x * (b x * v x))) (C := C) (x₀ := x₀) (x₁ := x₁)
    (h.cv.sub (hP.mul h.cu)) (fun x hx => (h.dv x hx).sub ((hP' x hx).mul (h.du x hx)))
    (by linarith) (fun x hx hneg => ?_)
  · intro x hx; linarith [key x hx]
  have hx' := Ico_subset_Icc_self hx
  have h1 : |P x * b x| ≤ C := hC x hx'
  have h3 : 0 ≤ (a x - P' x - b x * P x ^ 2) * u x :=
    mul_nonneg (by linarith [hsub x hx]) (hu x hx')
  have h4 : a x * u x - (P' x * u x + P x * (b x * v x)) =
      (a x - P' x - b x * P x ^ 2) * u x - (P x * b x) * (v x - P x * u x) := by ring
  rw [h4]
  have h5 : (P x * b x) * (v x - P x * u x) ≤ -C * (v x - P x * u x) :=
    mul_le_mul_of_nonpos_right (abs_le.mp h1).1 hneg.le
  linarith

/-- A supersolution of the Riccati equation stays above `v / u`. -/
theorem upper (h : Sys a b u v x₀ x₁) (hb : ContinuousOn b (Icc x₀ x₁)) {P P' : ℝ → ℝ}
    (hP : ContinuousOn P (Icc x₀ x₁)) (hP' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt P (P' x) (Ici x) x)
    (hu : ∀ x ∈ Icc x₀ x₁, 0 ≤ u x) (hsup : ∀ x ∈ Ico x₀ x₁, a x - b x * P x ^ 2 ≤ P' x)
    (h0 : v x₀ ≤ P x₀ * u x₀) : ∀ x ∈ Icc x₀ x₁, v x ≤ P x * u x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.mul hb)
  have key := nonneg_of_deriv_ge (D := fun x => P x * u x - v x)
    (D' := fun x => (P' x * u x + P x * (b x * v x)) - a x * u x) (C := C) (x₀ := x₀) (x₁ := x₁)
    ((hP.mul h.cu).sub h.cv) (fun x hx => ((hP' x hx).mul (h.du x hx)).sub (h.dv x hx))
    (by linarith) (fun x hx hneg => ?_)
  · intro x hx; linarith [key x hx]
  have hx' := Ico_subset_Icc_self hx
  have h1 : |P x * b x| ≤ C := hC x hx'
  have h3 : 0 ≤ (P' x + b x * P x ^ 2 - a x) * u x :=
    mul_nonneg (by linarith [hsup x hx]) (hu x hx')
  have h4 : (P' x * u x + P x * (b x * v x)) - a x * u x =
      (P' x + b x * P x ^ 2 - a x) * u x - (P x * b x) * (P x * u x - v x) := by ring
  rw [h4]
  have h5 : (P x * b x) * (P x * u x - v x) ≤ -C * (P x * u x - v x) :=
    mul_le_mul_of_nonpos_right (abs_le.mp h1).1 hneg.le
  linarith

/-- Exponential lower bound for `u` when `b v ≥ m u`. -/
theorem exp_le (h : Sys a b u v x₀ x₁) {m : ℝ} (hm : ∀ x ∈ Ico x₀ x₁, m * u x ≤ b x * v x) :
    ∀ x ∈ Icc x₀ x₁, u x₀ * Real.exp (m * (x - x₀)) ≤ u x := by
  have hB : ∀ y : ℝ, HasDerivAt (fun y => u x₀ * Real.exp (m * (y - x₀)))
      (m * (u x₀ * Real.exp (m * (y - x₀)))) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => m * (y - x₀)) m y := by
      simpa using ((hasDerivAt_id y).sub_const x₀).const_mul m
    refine (h1.exp.const_mul (u x₀)).congr_deriv ?_
    ring
  have key := nonneg_of_deriv_ge (D := fun x => u x - u x₀ * Real.exp (m * (x - x₀)))
    (D' := fun x => b x * v x - m * (u x₀ * Real.exp (m * (x - x₀)))) (C := m) (x₀ := x₀) (x₁ := x₁)
    (h.cu.sub fun y _ => (hB y).continuousAt.continuousWithinAt)
    (fun x hx => (h.du x hx).sub (hB x).hasDerivWithinAt) (by simp) (fun x hx _ => ?_)
  · intro x hx; linarith [key x hx]
  have := hm x hx
  linarith [mul_sub m (u x) (u x₀ * Real.exp (m * (x - x₀)))]

/-- Exponential upper bound for `u` when `b v ≤ m u`. -/
theorem le_exp (h : Sys a b u v x₀ x₁) {m : ℝ} (hm : ∀ x ∈ Ico x₀ x₁, b x * v x ≤ m * u x) :
    ∀ x ∈ Icc x₀ x₁, u x ≤ u x₀ * Real.exp (m * (x - x₀)) := by
  have hB : ∀ y : ℝ, HasDerivAt (fun y => u x₀ * Real.exp (m * (y - x₀)))
      (m * (u x₀ * Real.exp (m * (y - x₀)))) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => m * (y - x₀)) m y := by
      simpa using ((hasDerivAt_id y).sub_const x₀).const_mul m
    refine (h1.exp.const_mul (u x₀)).congr_deriv ?_
    ring
  have key := nonneg_of_deriv_ge (D := fun x => u x₀ * Real.exp (m * (x - x₀)) - u x)
    (D' := fun x => m * (u x₀ * Real.exp (m * (x - x₀))) - b x * v x) (C := m) (x₀ := x₀) (x₁ := x₁)
    (ContinuousOn.sub (fun y _ => (hB y).continuousAt.continuousWithinAt) h.cu)
    (fun x hx => (hB x).hasDerivWithinAt.sub (h.du x hx)) (by simp) (fun x hx _ => ?_)
  · intro x hx; linarith [key x hx]
  have := hm x hx
  linarith [mul_sub m (u x₀ * Real.exp (m * (x - x₀))) (u x)]

/-- A subsolution bounded below keeps `u` positive. -/
theorem pos (h : Sys a b u v x₀ x₁) (hb : ContinuousOn b (Icc x₀ x₁))
    (hb0 : ∀ x ∈ Icc x₀ x₁, 0 ≤ b x) {P P' : ℝ → ℝ}
    (hP : ContinuousOn P (Icc x₀ x₁)) (hP' : ∀ x ∈ Ico x₀ x₁, HasDerivWithinAt P (P' x) (Ici x) x)
    (hsub : ∀ x ∈ Ico x₀ x₁, P' x ≤ a x - b x * P x ^ 2)
    (h0 : P x₀ * u x₀ ≤ v x₀) (hu0 : 0 < u x₀) : ∀ x ∈ Icc x₀ x₁, 0 < u x := by
  by_contra! hcon
  obtain ⟨y, hy, hyu⟩ := hcon
  set Z := Icc x₀ x₁ ∩ u ⁻¹' Iic 0 with hZ
  have hZc : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (h.cu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨t, htZ, htmin⟩ := hZc.exists_isLeast ⟨y, hy, hyu⟩
  have ht : t ∈ Icc x₀ x₁ := htZ.1
  have hpos : ∀ x ∈ Ico x₀ t, 0 < u x := fun x hx => by
    by_contra! hle
    exact absurd (htmin ⟨⟨hx.1, hx.2.le.trans ht.2⟩, hle⟩) (not_le.mpr hx.2)
  have hs := h.mono le_rfl ht.2
  have hsub' : Icc x₀ t ⊆ Icc x₀ x₁ := Icc_subset_Icc_right ht.2
  have hlt : x₀ < t := lt_of_le_of_ne ht.1 fun he => by
    have h1 : u t ≤ 0 := htZ.2
    rw [← he] at h1
    exact absurd hu0 (not_lt.mpr h1)
  have hut : 0 ≤ u t := by
    have hcl : t ∈ closure (Ico x₀ t) := by
      rw [closure_Ico hlt.ne]; exact ⟨hlt.le, le_rfl⟩
    have hne : (𝓝[Ico x₀ t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact ge_of_tendsto (((h.cu t ht).mono (Ico_subset_Icc_self.trans hsub')).tendsto)
      (eventually_nhdsWithin_of_forall fun x hx => (hpos x hx).le)
  have hu' : ∀ x ∈ Icc x₀ t, 0 ≤ u x := fun x hx => by
    rcases eq_or_lt_of_le hx.2 with he | hl
    · rw [he]; exact hut
    · exact (hpos x ⟨hx.1, hl⟩).le
  have hlow := hs.lower (hb.mono hsub') (hP.mono hsub')
    (fun x hx => hP' x ⟨hx.1, hx.2.trans_le ht.2⟩) hu'
    (fun x hx => hsub x ⟨hx.1, hx.2.trans_le ht.2⟩) h0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.mul hP)
  have h1 := hs.exp_le (m := -C) (fun x hx => by
    have hx' := Ico_subset_Icc_self hx
    have h2 : |b x * P x| ≤ C := hC x (hsub' hx')
    calc -C * u x ≤ (b x * P x) * u x :=
          mul_le_mul_of_nonneg_right (abs_le.mp h2).1 (hu' x hx')
      _ = b x * (P x * u x) := by ring
      _ ≤ b x * v x := mul_le_mul_of_nonneg_left (hlow x hx') (hb0 x (hsub' hx'))) t ⟨hlt.le, le_rfl⟩
  have h2 : 0 < u x₀ * Real.exp (-C * (t - x₀)) := by positivity
  have h3 : u t ≤ 0 := htZ.2
  linarith

end Sys

end TruthMines.BoussinesqPlaneBlowup.Ray
