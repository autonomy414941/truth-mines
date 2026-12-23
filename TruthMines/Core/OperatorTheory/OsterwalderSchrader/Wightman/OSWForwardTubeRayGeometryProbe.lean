import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeActualKernelProbe

noncomputable section
open Complex Set Filter
open scoped Topology FourierTransform SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubePolarMargin OSWForwardTubeActualKernel OSWForwardTubeConeMask

namespace OSWForwardTubeRayGeometry

def rayPoint (n : ℕ) (x y : Flat n) (t : ℝ) : ComplexFlat n :=
  WithLp.toLp 2 fun j => (x j:ℂ)+((t*y j:ℝ):ℂ)*Complex.I

@[simp] theorem imaginary_rayPoint (n : ℕ) (x y : Flat n) (t : ℝ) :
    imaginary n (rayPoint n x y t)=t • y := by
  ext j
  simp [imaginary,rayPoint,Complex.mul_im,PiLp.smul_apply,smul_eq_mul]

theorem forwardImaginary_smul {k : ℕ} {y : Flat (k+1)} (hy : ForwardImaginary k y) {t : ℝ} (ht : 0<t) :
    ForwardImaginary k (t • y) := by
  intro j
  have he (q : Euclidean4) : spatialPart (t • q)=t • spatialPart q := by
    ext i
    simp [spatialPart,PiLp.smul_apply]
  change StrictFuture (((flat (k+1)).symm (t • y)) j.succ-((flat (k+1)).symm (t • y)) j.castSucc)
  rw [(flat (k+1)).symm.map_smul]
  change StrictFuture (t • ((flat (k+1)).symm y) j.succ-t • ((flat (k+1)).symm y) j.castSucc)
  rw [←smul_sub]
  change ‖spatialPart (t • _)‖<(t • (_ : Euclidean4)) 0
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht,PiLp.smul_apply,smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hy j) ht

theorem rayPoint_in_forwardTube {k : ℕ} (x y : Flat (k+1))
    (hy : ForwardImaginary k y) {t : ℝ} (ht : 0<t) :
    rayPoint (k+1) x y t∈forwardTube k := by
  change ForwardImaginary k (imaginary (k+1) (rayPoint (k+1) x y t))
  rw [imaginary_rayPoint]
  exact forwardImaginary_smul hy ht

/-- The real Fourier covector and the damping are paired with the
same sign and normalization as the absolute distribution. -/
def rayPair (n : ℕ) (x : Flat n) : Flat n→L[ℝ]ℝ :=
  (2*Real.pi:ℝ) • ((innerSL ℝ).flip x)

@[simp] theorem rayPair_apply (n : ℕ) (x p : Flat n) :
    rayPair n x p=2*Real.pi*inner ℝ p x := rfl

theorem phaseLinear_rayPoint (n : ℕ) (x y p : Flat n) (t : ℝ) :
    phaseLinear n (rayPoint n x y t) p =
      (rayPair n x p:ℂ)*Complex.I-((t*rayPair n y p:ℝ):ℂ) := by
  rw [phaseLinear_apply,rayPair_apply,rayPair_apply,PiLp.inner_apply,PiLp.inner_apply]
  simp only [rayPoint,PiLp.toLp_apply,real_inner_comm,real_inner_eq_re_inner,
    Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [inner,starRingEnd_apply,star_trivial,Complex.ofReal_mul,
    mul_add,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
  ring_nf
  have he : (∑ j : Fin n × Fin 4, Complex.I*(p j:ℂ)*(t:ℂ)*(y j:ℂ)) =
      (Complex.I*(t:ℂ))*∑ j : Fin n × Fin 4,(p j:ℂ)*(y j:ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The same cone mask works on the entire positive ray and all its
real spacetime translates. -/
theorem exists_uniform_rayMask {k : ℕ} {y : Flat (k+1)} (hy : ForwardImaginary k y) :
    ∃ (M : ConeMask k) (a b : ℝ), 0<a ∧ 0≤b ∧
      ∀ p∈tsupport M.χ, a*‖p‖-b≤rayPair (k+1) y p := by
  obtain ⟨δ,hδ,hS⟩ := absoluteSpectrum_uniform_margin hy
  obtain ⟨χ,U,hχ,hU,hSU,h₁,hdec⟩ := exists_cone_mask y hδ hS
  refine ⟨⟨χ,U,hχ,hU,hSU,h₁⟩,Real.pi*δ,2*Real.pi,by positivity,by positivity,fun p hp=>?_⟩
  rw [rayPair_apply]
  refine (show Real.pi*δ*‖p‖-2*Real.pi = (2*Real.pi)*(δ/2*‖p‖-1) by ring).le.trans ?_
  exact mul_le_mul_of_nonneg_left (hdec p hp) (by positivity)

#print axioms forwardImaginary_smul
#print axioms phaseLinear_rayPoint
#print axioms exists_uniform_rayMask
end OSWForwardTubeRayGeometry
