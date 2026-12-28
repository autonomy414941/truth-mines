module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionDet

/-! # Subdividing an oriented gap keeps every tilted determinant sign -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- Coordinate pair relative to the two rays bounding an oriented gap. -/
noncomputable def orientedGapCoefficients (p q c : ℝ × ℝ) : ℝ × ℝ :=
  (projectedArea c q/projectedArea p q,projectedArea p c/projectedArea p q)

theorem ray_eq_combination_of_orientedGap {p q c : ℝ × ℝ} (h : projectedArea p q≠0) :
    c=(orientedGapCoefficients p q c).1 • p+(orientedGapCoefficients p q c).2 • q := by
  have hn : p.1*q.2-p.2*q.1≠0 := h
  apply Prod.ext
  · change c.1=(c.1*q.2-c.2*q.1)/(p.1*q.2-p.2*q.1)*p.1+
      (p.1*c.2-p.2*c.1)/(p.1*q.2-p.2*q.1)*q.1
    calc
      _ = (c.1*(p.1*q.2-p.2*q.1))*(p.1*q.2-p.2*q.1)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · change c.2=(c.1*q.2-c.2*q.1)/(p.1*q.2-p.2*q.1)*p.2+
      (p.1*c.2-p.2*c.1)/(p.1*q.2-p.2*q.1)*q.2
    calc
      _ = (c.2*(p.1*q.2-p.2*q.1))*(p.1*q.2-p.2*q.1)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
      _ = _ := by simp only [div_eq_mul_inv]; ring

theorem projectedArea_of_combination (p q u v : ℝ × ℝ) :
    projectedArea (u.1 • p+u.2 • q) (v.1 • p+v.2 • q)=projectedArea u v*projectedArea p q := by
  change (u.1*p.1+u.2*q.1)*(v.1*p.2+v.2*q.2)-
    (u.1*p.2+u.2*q.2)*(v.1*p.1+v.2*q.1)=(u.1*v.2-u.2*v.1)*(p.1*q.2-p.2*q.1)
  ring

theorem orientedGapCoefficients_area {p q c d : ℝ × ℝ} (h : projectedArea p q≠0) :
    projectedArea (orientedGapCoefficients p q c) (orientedGapCoefficients p q d)=
      projectedArea c d/projectedArea p q := by
  apply (eq_div_iff h).2
  conv_rhs => rw [ray_eq_combination_of_orientedGap (c := c) h,
    ray_eq_combination_of_orientedGap (c := d) h]
  rw [projectedArea_of_combination]

theorem tiltedVector_of_combination (tilt p q u : ℝ × ℝ) (z z' : ℝ) :
    tiltedVector tilt (u.1 • p+u.2 • q) (u.1*z+u.2*z') =
      u.1 • tiltedVector tilt p z+u.2 • tiltedVector tilt q z' := by
  apply Prod.ext
  · change (u.1*p.1+u.2*q.1)-(u.1*z+u.2*z')*tilt.1=
      u.1*(p.1-z*tilt.1)+u.2*(q.1-z'*tilt.1)
    ring
  · change (u.1*p.2+u.2*q.2)-(u.1*z+u.2*z')*tilt.2=
      u.1*(p.2-z*tilt.2)+u.2*(q.2-z'*tilt.2)
    ring

/-- The lift between two rays is determined by the horizontal interpolation;
any ordered subgap multiplies every original tilted area by the same
nonnegative factor. -/
theorem tiltedTurn_of_oriented_subgap {p q c d : ℝ × ℝ} (tilt : ℝ × ℝ) (z z' : ℝ)
    (h : 0<projectedArea p q) (hcd : 0≤projectedArea c d)
    (hPQ : 0≤tiltedTurn tilt p q z z') :
    0≤tiltedTurn tilt c d
      ((orientedGapCoefficients p q c).1*z+(orientedGapCoefficients p q c).2*z')
      ((orientedGapCoefficients p q d).1*z+(orientedGapCoefficients p q d).2*z') := by
  let a := orientedGapCoefficients p q c
  let b := orientedGapCoefficients p q d
  have hc : c=a.1 • p+a.2 • q := ray_eq_combination_of_orientedGap h.ne'
  have hd : d=b.1 • p+b.2 • q := ray_eq_combination_of_orientedGap h.ne'
  have hf : 0≤projectedArea a b := by
    change 0≤projectedArea _ _
    rw [orientedGapCoefficients_area h.ne']
    exact div_nonneg hcd h.le
  change 0≤projectedArea (tiltedVector tilt c (a.1*z+a.2*z'))
    (tiltedVector tilt d (b.1*z+b.2*z'))
  rw [hc,hd,tiltedVector_of_combination,tiltedVector_of_combination,projectedArea_of_combination]
  exact mul_nonneg hf hPQ

end TruthMines.FewDistances.ThreeDistance64
