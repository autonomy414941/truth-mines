module

public import TruthMines.Results.SquarefulTriples.ResidueDensity

/-!
# The binary height as a Euclidean norm

A linear change of variables sends the positive definite form of
determinant D to a disk. We retain the leading coefficient in the
basis and the radius so that only one square root occurs in the basis.
-/

open Filter Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Planar

variable {A B C D : ℝ}

def binary (A B C : ℝ) (w : Dir) :=
  A * (w.1 : ℝ)^2 + 2*B*w.1*w.2 + C*(w.2 : ℝ)^2

def vectors (A B D : ℝ) : Fin 2 → ℂ := ![A,(B : ℂ) + √D * Complex.I]

lemma vector_det (A B D : ℝ) :
    Complex.basisOneI.det (vectors A B D) = A * √D := by
  simp [Module.Basis.det_apply,Matrix.det_fin_two,Module.Basis.toMatrix_apply,
    Complex.coe_basisOneI_repr,vectors]

lemma binary_basis (hA : 0 < A) (hD : 0 < D) (he : A*C-B^2 = D) :
    ∃ b : PlaneBasis, |Complex.basisOneI.det b| = A*√D ∧
      ∀ w, ‖place b w‖^2 = A * binary A B C w := by
  have hn : Complex.basisOneI.det (vectors A B D) ≠ 0 := by
    rw [vector_det]
    positivity
  obtain ⟨b,hb⟩ := realize _ hn
  refine ⟨b,by rw [hb,vector_det,abs_of_pos (by positivity)],?_⟩
  intro w
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [place,hb,vectors,binary,Complex.mul_re,Complex.mul_im]
  linear_combination (w.2 : ℝ)^2 * (Real.sq_sqrt hD.le) - (w.2 : ℝ)^2 * he

lemma fourth {x y z a c : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ha : 0 < a) (hc : 0 < c)
    (he : x^2 = a*y) :
    c*y^2 ≤ z^4 ↔ x ≤ z*√(a / √c) := by
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (he ▸ sq_nonneg x) ha
  have hp := Real.sqrt_pos_of_pos hc
  rw [← sq_le_sq₀ hx (by positivity),he,mul_pow,Real.sq_sqrt (by positivity),
    ← mul_div_assoc,le_div_iff₀ hp,show z^4 = (z^2)^2 by ring,
    show c*y^2 = (√c*y)^2 by rw [mul_pow,Real.sq_sqrt hc.le],
    sq_le_sq₀ (by positivity) (sq_nonneg _)]
  rw [show a*y*√c = a*(√c*y) by ring,mul_comm (z^2) a,mul_le_mul_iff_right₀ ha]

theorem binary_limit {P : Dir → Prop} {m : ℕ} {δ h : ℝ}
    (hm : 0 < m) (hp : ModDensity m P δ) (hh : 0 < h)
    (hA : 0 < A) (hD : 0 < D) (he : A*C-B^2 = D) :
    Tendsto (fun n : ℕ =>
      (({w | P w ∧ h * (binary A B C w)^2 ≤ (n : ℝ)^4} : Set Dir).ncard : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (δ * (π / √(D*h)))) := by
  obtain ⟨b,hb,hw⟩ := binary_basis hA hD he
  have ht := hp.disk hm b (by positivity : 0 < √(A / √h))
  rw [hb,Real.sq_sqrt (by positivity)] at ht
  have hl : A / √h * π / (A * √D) = π / √(D*h) := by
    rw [Real.sqrt_mul hD.le]
    field_simp
  rw [hl] at ht
  apply ht.congr'
  filter_upwards with n
  simp_rw [fun w => fourth (norm_nonneg _) (Nat.cast_nonneg (α := ℝ) n) hA hh (hw w)]

end SquarefulTriples.Planar
