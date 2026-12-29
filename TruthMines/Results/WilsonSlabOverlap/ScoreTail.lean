module

public import TruthMines.Results.WilsonSlabOverlap.Tilt
public import TruthMines.Results.WilsonSlabOverlap.Projection
public import TruthMines.Results.WilsonSlabOverlap.Peel

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

theorem rot_inner (g : G) (q r : ℍ) : ⟪rot g q,rot g r⟫ = ⟪q,r⟫ := by
  have h := norm_sub_sq_real (rot g q) (rot g r)
  rw [← rot_sub,rot_norm,rot_norm,rot_norm,norm_sub_sq_real] at h
  linarith

theorem adjoint_rot (g : G) (q r : ℍ) : ⟪rot g⁻¹ q,r⟫ = ⟪q,rot g r⟫ := by
  rw [← rot_inner g (rot g⁻¹ q), ← rot_mul, mul_inv_cancel, rot_one]

def scored (e : ι → Edge n) (P : ι → G) (W : Field n) : Rows ι :=
  rows fun i => rot (P i) (score W (e i))

theorem score_shift {e : ι → Edge n} (he : Function.Injective e)
    (hs : Sparse (Finset.univ.image e)) (P : ι → G) (u : Rows ι) (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 1 ≤ t) (K : ℝ) :
    ∃ f : Field n, Supported f (Finset.univ.image e) ∧ ∀ W,
      K < t * ⟪u, scored e P W⟫ → boltzmannWeight (t^2) W ≤
        Real.exp (6-K) * boltzmannWeight (t^2) (f * W) := by
  let v (i : ι) := rot (P i)⁻¹ (u i)
  have hv : ∑ i, ‖v i‖ ^ 2 ≤ 1 := by
    simp only [v,rot_norm,← PiLp.norm_sq_eq_of_L2,hu,one_pow,le_refl]
  obtain ⟨f,hf,h⟩ := vector_tilt he hs v hv ht
  refine ⟨f,hf,fun W hW => ?_⟩
  rw [PiLp.inner_apply] at hW
  have hw := h W
  simp only [v,adjoint_rot] at hw
  unfold scored at hW
  simp only [rows_get] at hW
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (boltzmannWeight_pos _ _).le
    (Real.one_le_exp_iff.mpr (by linarith))

theorem score_certificate {e : ι → Edge n} (he : Function.Injective e)
    (hs : Sparse (Finset.univ.image e)) (P : ι → G) (X : ι → ℍ)
    {t K : ℝ} (ht : 1 ≤ t) (hK : 0 ≤ K) :
    ∃ d : ℕ, d ≤ 16 ∧ ∃ f : Fin d × Bool → Field n,
      (∀ j, Supported (f j) (Finset.univ.image e)) ∧
        ∀ W, Loud t K X (scored e P W) → ∃ j, boltzmannWeight (t^2) W ≤
          Real.exp (6-K) * boltzmannWeight (t^2) (f j * W) := by
  obtain ⟨d,hd,u,hu,h⟩ := projection_test (t:=t) X hK
  let v (j : Fin d × Bool) := if j.2 then u j.1 else -u j.1
  have hv (j) : ‖v j‖ = 1 := by simp [v]; split <;> simp [hu]
  choose f hf hh using fun j => score_shift he hs P (v j) (hv j) ht K
  refine ⟨d,hd,f,hf,fun W hW => ?_⟩
  obtain ⟨j,hj⟩ := h _ hW
  rcases lt_abs.mp hj with hpos|hneg
  · exact ⟨(j,true),hh _ W hpos⟩
  · exact ⟨(j,false),hh _ W (by simpa [v] using hneg)⟩

end TruthMines.Results.WilsonSlabOverlap
