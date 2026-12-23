import TruthMines.WaveComparison.ConeIdentity

/-!
# Time and space slices of a function on space-time

Partial derivatives of `u : ℝ → ℝ³ → ℝ` in terms of the derivatives of `(t, x) ↦ u t x`.
-/

open Set

namespace TruthMines.WaveComparison

section Bridge

variable {u : ℝ → E3 → ℝ} {D : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ}
  {D₂ : ℝ × E3 → ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ} {J : Set ℝ}

theorem hasFDerivAt_slice
    (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z => u z.1 z.2) (D z) z)
    {t : ℝ} (ht : t ∈ J) (y : E3) :
    HasFDerivAt (u t) ((D (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) y :=
  (hU (t, y) ⟨ht, mem_univ _⟩).comp y (hasFDerivAt_prodMk_right t y)

theorem fderiv_slice (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z => u z.1 z.2) (D z) z)
    {t : ℝ} (ht : t ∈ J) (y v : E3) : fderiv ℝ (u t) y v = D (t, y) (0, v) := by
  rw [(hasFDerivAt_slice hU ht y).fderiv]
  simp

theorem fderiv_fderiv_slice
    (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z => u z.1 z.2) (D z) z)
    (hD : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt D (D₂ z) z)
    {t : ℝ} (ht : t ∈ J) (y v w : E3) :
    fderiv ℝ (fderiv ℝ (u t)) y v w = D₂ (t, y) (0, v) (0, w) := by
  let L : (ℝ × E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E3 (ℝ × E3) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E3)
  have hfun : fderiv ℝ (u t) = fun y => L (D (t, y)) := by
    funext y
    rw [(hasFDerivAt_slice hU ht y).fderiv]
    rfl
  have h1 : HasFDerivAt (fun y => D (t, y))
      ((D₂ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) y :=
    (hD (t, y) ⟨ht, mem_univ _⟩).comp y (hasFDerivAt_prodMk_right t y)
  have h2 : HasFDerivAt (fun y => L (D (t, y)))
      (L.comp ((D₂ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3))) y :=
    L.hasFDerivAt.comp y h1
  rw [hfun, h2.fderiv]
  simp [L]

theorem hasDerivAt_pair (s : ℝ) (y : E3) :
    HasDerivAt (fun a : ℝ => (a, y)) ((1 : ℝ), (0 : E3)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s y)

theorem hasDerivAt_time_slice
    (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z => u z.1 z.2) (D z) z)
    {s : ℝ} (hs : s ∈ J) (y : E3) : HasDerivAt (fun a => u a y) (D (s, y) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × E3 => u z.1 z.2) (f := fun a : ℝ => (a, y)) s
    (hU (s, y) ⟨hs, mem_univ _⟩) (hasDerivAt_pair s y)

theorem hasDerivAt_time_slice_deriv
    (hD : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt D (D₂ z) z)
    {t : ℝ} (ht : t ∈ J) (y : E3) :
    HasDerivAt (fun a => D (a, y) (1, 0)) (D₂ (t, y) (1, 0) (1, 0)) t := by
  have h1 : HasDerivAt (fun a => D (a, y)) (D₂ (t, y) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := D) (f := fun a : ℝ => (a, y)) t
      (hD (t, y) ⟨ht, mem_univ _⟩) (hasDerivAt_pair t y)
  have h2 := h1.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : E3)))
  rwa [map_zero, add_zero] at h2

theorem iteratedDeriv_two_slice (hJ : IsOpen J)
    (hU : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z => u z.1 z.2) (D z) z)
    (hD : ∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt D (D₂ z) z)
    {t : ℝ} (ht : t ∈ J) (y : E3) :
    iteratedDeriv 2 (fun s => u s y) t = D₂ (t, y) (1, 0) (1, 0) := by
  have h3 : deriv (fun a => u a y) =ᶠ[nhds t] fun a => D (a, y) (1, 0) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (hasDerivAt_time_slice hU hs y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq,
    (hasDerivAt_time_slice_deriv hD ht y).deriv]

end Bridge

end TruthMines.WaveComparison
