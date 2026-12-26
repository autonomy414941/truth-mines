module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Local coercivity for an Abelian background in a four-cell box

The four partial products of transported link errors form a pentagon after closing
the endpoint to the identity. The signed area controls the nonlinear remainder in
a plaquette with nonzero background. The three-site Dirichlet estimate supplies
the transverse restoring term.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem edge (x y j : H) (hj : ‖j‖ = ‖x‖) (ho : inner ℝ x j = 0)
    (u v : ℝ) (hu : 0 < u) (hv : 74/25 ≤ 4*u*v) :
    7/5 * inner ℝ x y + inner ℝ j y ≤ u * ‖x‖^2 + v * ‖y‖^2 := by
  have hvp : 0 < v := by nlinarith
  have hs := sq_nonneg ‖((7/5 : ℝ) • x + j) - (2*v) • y‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, ho, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<7/5), abs_of_pos (by positivity : 0<2*v), hj] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*v)
  nlinarith only [hs, mul_le_mul_of_nonneg_right hv (sq_nonneg ‖x‖)]

/-- A rational symplectic polygon inequality in any real inner product space. -/
theorem pentagon (J : H →ₗ[ℝ] H) (hj : ∀ x, ‖J x‖ = ‖x‖)
    (ho : ∀ x, inner ℝ x (J x) = 0) (a b c d : H) :
    inner ℝ (J a) b + inner ℝ (J b) c + inner ℝ (J c) d ≤
    7/10 * (‖a‖^2 + ‖a-b‖^2 + ‖b-c‖^2 + ‖c-d‖^2 + ‖d‖^2) := by
  simp only [norm_sub_sq_real]
  linarith only [edge a b (J a) (hj a) (ho a) (7/5) (53/100) (by norm_num) (by norm_num),
    edge b c (J b) (hj b) (ho b) (87/100) (87/100) (by norm_num) (by norm_num),
    edge c d (J c) (hj c) (ho c) (53/100) (7/5) (by norm_num) (by norm_num)]

theorem closed_area (J : H →ₗ[ℝ] H) (hj : ∀ x, ‖J x‖ = ‖x‖)
    (ho : ∀ x, inner ℝ x (J x) = 0) (z a b c d : H) :
    inner ℝ (J z) a + inner ℝ (J a) b + inner ℝ (J b) c +
      inner ℝ (J c) d - inner ℝ (J z) d ≤
    7/10 * (‖a-z‖^2 + ‖b-a‖^2 + ‖c-b‖^2 + ‖d-c‖^2 + ‖d-z‖^2) := by
  have hs (x : H) : inner ℝ (J x) z = -inner ℝ (J z) x := by
    have h := ho (x+z)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      ho x, ho z, real_inner_comm (J z) x, real_inner_comm (J x) z] at h
    linarith
  have h := pentagon J hj ho (a-z) (b-z) (c-z) (d-z)
  simp only [sub_sub_sub_cancel_right, map_sub, inner_sub_left, inner_sub_right,
    hs a, hs b, hs c, real_inner_comm z (J z), ho z] at h
  rw [norm_sub_rev b a, norm_sub_rev c b, norm_sub_rev d c]
  linarith only [h]

theorem transverse (a b c : ℝ) :
    29/50 * (a^2+b^2+c^2) ≤ a^2+(b-a)^2+(c-b)^2+c^2 := by
  nlinarith only [sq_nonneg (71*a-50*b), sq_nonneg (71*c-50*b), sq_nonneg b]

open Real

theorem angle :
    0 ≤ sin (π/8) ∧ sin (π/8) ≤ 27/70 ∧ 9/10 ≤ cos (π/8) := by
  have hp := Real.pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0 ≤ π/8) (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x := π/8) ⟨by linarith, by linarith⟩
  have hl : 141/100 < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have h := Real.cos_two_mul (π/8)
  rw [show 2*(π/8) = π/4 by ring, Real.cos_pi_div_four] at h
  exact ⟨hs, by nlinarith [Real.sin_sq_add_cos_sq (π/8)], by nlinarith⟩

/-- A face records the identity and its four successive partial products. -/
structure Face (H : Type*) where
  z : H
  a : H
  b : H
  c : H
  d : H

noncomputable def Face.linear (p : Face H) (J : H →ₗ[ℝ] H) :=
  inner ℝ (J p.z) p.a + inner ℝ (J p.a) p.b + inner ℝ (J p.b) p.c + inner ℝ (J p.c) p.d

noncomputable def Face.edges (p : Face H) :=
  ‖p.a-p.z‖^2 + ‖p.b-p.a‖^2 + ‖p.c-p.b‖^2 + ‖p.d-p.c‖^2

noncomputable def Face.excess (p : Face H) (J : H →ₗ[ℝ] H) :=
  (cos (π/8) / 2) * ‖p.d-p.z‖^2 + sin (π/8) * inner ℝ (J p.z) p.d

theorem face_bound (J : H →ₗ[ℝ] H) (hj : ∀ x, ‖J x‖ = ‖x‖)
    (ho : ∀ x, inner ℝ x (J x) = 0) (p : Face H) :
    sin (π/8)*p.linear J - 27/100*p.edges ≤ p.excess J := by
  obtain ⟨hs, hu, hc⟩ := angle
  have h := mul_le_mul_of_nonneg_left (closed_area J hj ho p.z p.a p.b p.c p.d) hs
  have he : 0 ≤ p.edges := by unfold Face.edges; positivity
  have ht := mul_le_mul_of_nonneg_right hu (add_nonneg he (sq_nonneg ‖p.d-p.z‖))
  have hr := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖p.d-p.z‖)
  unfold Face.excess Face.linear Face.edges
  unfold Face.edges at ht
  linarith only [h, ht, hr, sq_nonneg ‖p.d-p.z‖]

/-- Matching the face errors against the transverse 3 by 3 Dirichlet form.
The hypotheses identify the linear cancellation, link incidences and the
transverse energy after choosing a gauge separately in each plane. -/
theorem box_bound {ι : Type*} [Fintype ι] (J : H →ₗ[ℝ] H) (hj : ∀ x, ‖J x‖ = ‖x‖)
    (ho : ∀ x, inner ℝ x (J x) = 0) (P : ι → Face H)
    (D : Fin 3 → Fin 3 → ℝ) (E : ℝ)
    (zero : ∑ i, (P i).linear J = 0)
    (count : ∑ i, (P i).edges ≤ 2 * ∑ j, ∑ k, D j k ^ 2)
    (cross : (∑ i, ((D i 0)^2 + (D i 1-D i 0)^2 + (D i 2-D i 1)^2 + (D i 2)^2)) +
      (∑ i, ((D 0 i)^2 + (D 1 i-D 0 i)^2 + (D 2 i-D 1 i)^2 + (D 2 i)^2)) ≤ 2*E) :
    (∑ j, ∑ k, D j k ^ 2) / 25 ≤ E + ∑ i, (P i).excess J := by
  have hf := Finset.sum_le_sum (s := Finset.univ) fun i _ => face_bound J hj ho (P i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, zero, mul_zero] at hf
  have hr := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    transverse (D i 0) (D i 1) (D i 2)
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    transverse (D 0 i) (D 1 i) (D 2 i)
  simp only [Fin.sum_univ_three] at cross hr hc count ⊢
  linarith only [hf, hr, hc, cross, count]

end TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox
