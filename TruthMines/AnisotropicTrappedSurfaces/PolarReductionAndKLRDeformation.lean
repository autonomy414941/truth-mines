module

public import TruthMines.AnisotropicTrappedSurfaces.SphereLaplaceBeltramiAndNullDeformation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Axisymmetric Polar Reduction on `S²` and the Klainerman–Luk–Rodnianski Null Deformation

This module proves:
1. Any profile `h : ℝ → ℝ` that is `C²` on `(-1/2, 5/2)` induces a globally `C²` function
   `polarProfile p h` on `S²` (`ω ↦ h(1 - ⟨p, ω⟩)`), with pole-free intrinsic differential
   identities valid at **every** `ω ∈ S²` (including `p` and `-p`):
   - `|∇_{S²}(polarProfile p h)(ω)|² = u (2 - u) (h'(u))²`,
   - `Δ_{S²}(polarProfile p h)(ω) = u (2 - u) h''(u) + (2 - 2 u) h'(u)`,
   where `u = 1 - ⟨p, ω⟩ ∈ [0, 2]`.
2. The Klainerman–Luk–Rodnianski deformed outgoing null-expansion elliptic operator on `(S², γ₀)`
   (`Invent. Math.` 198 (2014), Proposition 2 & eqs. (38)–(39)),
   `klrRadiusOp R = -Δ_{S²} R + |∇_{S²} R|² / R + R`,
   transforms identically under `R = r₀ e^{-φ}` (`r₀ > 0`) into
   `klrRadiusOp R (ω) = r₀ e^{-φ(ω)} (Δ_{S²} φ(ω) + 1)`, with a smooth inverse `φ = -log(R / r₀)`
   for every positive `C²(S²)` graph radius `R > 0`.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

open scoped BigOperators

/-- Degree-0 homogeneous polar height `H_p(x) = 1 - ⟨p, x⟩ / |x|` on `ℝ³ \ {0}`. -/
noncomputable def heightExt (p : UnitSphere2) (x : Vec3) : ℝ :=
  1 - dot3 p.1 x / norm3 x

/-- Axisymmetric spherical profile `ω ↦ h(1 - ⟨p, ω⟩)` around pole `p ∈ S²`. -/
def polarProfile (p : UnitSphere2) (h : ℝ → ℝ) (ω : UnitSphere2) : ℝ :=
  h (1 - dot3 p.1 ω.1)

lemma heightExt_coe_unit (p ω : UnitSphere2) :
    heightExt p ω.1 = 1 - dot3 p.1 ω.1 := by
  simp [heightExt, norm3, ω.2]

lemma heightExt_mem_Icc (p : UnitSphere2) {x : Vec3} (hx : x ≠ 0) :
    heightExt p x ∈ Set.Icc (0 : ℝ) 2 := by
  have hproj : heightExt p x = 1 - dot3 p.1 (projSphere2 x hx).1 := by
    unfold heightExt projSphere2 dot3
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hproj]
  have hmem := dot3_unit_mem_Icc p (projSphere2 x hx)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

lemma heightExt_mem_Ioo (p : UnitSphere2) {x : Vec3} (hx : x ≠ 0) :
    heightExt p x ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) := by
  have h := heightExt_mem_Icc p hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma homogExt_polarProfile_eq {p : UnitSphere2} {h : ℝ → ℝ} {x : Vec3} (hx : x ≠ 0) :
    homogExt (polarProfile p h) x = h (heightExt p x) := by
  rw [homogExt_eq_on_nonzero _ hx]
  unfold polarProfile heightExt projSphere2 dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

lemma contDiff_dot3_right (v : Vec3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Vec3 => dot3 v x) := by
  unfold dot3
  fun_prop

lemma contDiff_normSq3 {n : WithTop ℕ∞} :
    ContDiff ℝ n normSq3 := by
  unfold normSq3 dot3
  fun_prop

lemma contDiffAt_norm3 {x : Vec3} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n norm3 x := by
  unfold norm3
  exact (Real.contDiffAt_sqrt (ne_of_gt (normSq3_pos_of_ne_zero hx))).comp x
    contDiff_normSq3.contDiffAt

lemma contDiffAt_heightExt (p : UnitSphere2) {x : Vec3} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (heightExt p) x := by
  unfold heightExt
  refine contDiffAt_const.sub ?_
  exact (contDiff_dot3_right p.1).contDiffAt.div (contDiffAt_norm3 hx)
    (ne_of_gt (norm3_pos_of_ne_zero hx))

lemma hasDerivAt_line_zero {F : Vec3 → ℝ} {x : Vec3} (i : Fin 3)
    (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun s : ℝ => F (x + s • (Pi.single i 1 : Vec3)))
      (partialDeriv3 i F x) 0 := by
  simpa using hasDerivAt_line_at i 0 (by simpa using hF)

lemma hasDerivAt_coord_line (x : Vec3) (i j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (x + s • (Pi.single i 1 : Vec3)) j)
      (if j = i then 1 else 0) t := by
  have h1 : HasDerivAt (fun s : ℝ => x j + s * ((Pi.single i 1 : Vec3) j))
      (0 + 1 * ((Pi.single i 1 : Vec3) j)) t :=
    (hasDerivAt_const t (x j)).add ((hasDerivAt_id t).mul_const _)
  have h2 : (0 : ℝ) + 1 * (Pi.single i 1 : Vec3) j = if j = i then 1 else 0 := by
    simp [Pi.single_apply]
  rw [h2] at h1
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1

lemma partialDeriv3_dot3_right (v x : Vec3) (i : Fin 3) :
    partialDeriv3 i (fun y => dot3 v y) x = v i := by
  have hd : DifferentiableAt ℝ (fun y => dot3 v y) x :=
    (contDiff_dot3_right v (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hline := hasDerivAt_line_zero i hd
  have hexplicit : HasDerivAt (fun s : ℝ => dot3 v (x + s • (Pi.single i 1 : Vec3))) (v i) 0 := by
    unfold dot3
    have h0 := (hasDerivAt_coord_line x i 0 0).const_mul (v 0)
    have h1 := (hasDerivAt_coord_line x i 1 0).const_mul (v 1)
    have h2 := (hasDerivAt_coord_line x i 2 0).const_mul (v 2)
    have hsum := (h0.add h1).add h2
    have hval : v 0 * (if (0 : Fin 3) = i then 1 else 0) +
        v 1 * (if (1 : Fin 3) = i then 1 else 0) +
        v 2 * (if (2 : Fin 3) = i then 1 else 0) = v i := by
      fin_cases i <;> simp
    rwa [hval] at hsum
  exact hline.unique hexplicit

lemma partialDeriv3_normSq3 (x : Vec3) (i : Fin 3) :
    partialDeriv3 i normSq3 x = 2 * x i := by
  have hd : DifferentiableAt ℝ normSq3 x :=
    (contDiff_normSq3 (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hline := hasDerivAt_line_zero i hd
  have hexplicit : HasDerivAt (fun s : ℝ => normSq3 (x + s • (Pi.single i 1 : Vec3)))
      (2 * x i) 0 := by
    unfold normSq3 dot3
    have hc0 := hasDerivAt_coord_line x i 0 0
    have hc1 := hasDerivAt_coord_line x i 1 0
    have hc2 := hasDerivAt_coord_line x i 2 0
    have h0 := hc0.mul hc0
    have h1 := hc1.mul hc1
    have h2 := hc2.mul hc2
    have hsum := (h0.add h1).add h2
    simp only [zero_smul, add_zero] at hsum
    have hval : (((if (0 : Fin 3) = i then 1 else 0) * x 0 +
          x 0 * (if (0 : Fin 3) = i then 1 else 0)) +
        ((if (1 : Fin 3) = i then 1 else 0) * x 1 +
          x 1 * (if (1 : Fin 3) = i then 1 else 0))) +
        ((if (2 : Fin 3) = i then 1 else 0) * x 2 +
          x 2 * (if (2 : Fin 3) = i then 1 else 0)) = 2 * x i := by
      fin_cases i <;> simp <;> ring
    rw [hval] at hsum
    exact hsum
  exact hline.unique hexplicit

lemma partialDeriv3_norm3 {x : Vec3} (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv3 i norm3 x = x i / norm3 x := by
  have hd : DifferentiableAt ℝ norm3 x :=
    (contDiffAt_norm3 hx (n := 1)).differentiableAt one_ne_zero
  have hline := hasDerivAt_line_zero i hd
  have hd_sq : DifferentiableAt ℝ normSq3 x :=
    (contDiff_normSq3 (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hsq_line := hasDerivAt_line_zero i hd_sq
  rw [partialDeriv3_normSq3] at hsq_line
  have hsqrt : HasDerivAt (fun s : ℝ => norm3 (x + s • (Pi.single i 1 : Vec3)))
      (1 / (2 * Real.sqrt (normSq3 (x + (0 : ℝ) • (Pi.single i 1 : Vec3)))) * (2 * x i)) 0 :=
    (Real.hasDerivAt_sqrt (by simpa using ne_of_gt (normSq3_pos_of_ne_zero hx))).comp 0 hsq_line
  simp only [zero_smul, add_zero] at hsqrt
  have hval : 1 / (2 * Real.sqrt (normSq3 x)) * (2 * x i) = x i / norm3 x := by
    unfold norm3
    have hne : Real.sqrt (normSq3 x) ≠ 0 := ne_of_gt (norm3_pos_of_ne_zero hx)
    field_simp [hne]
  rw [hval] at hsqrt
  exact hline.unique hsqrt

lemma partialDeriv3_heightExt (p : UnitSphere2) {x : Vec3} (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv3 i (heightExt p) x =
      (-p.1 i * norm3 x ^ 2 + dot3 p.1 x * x i) / norm3 x ^ 3 := by
  have hd : DifferentiableAt ℝ (heightExt p) x :=
    (contDiffAt_heightExt p hx (n := 1)).differentiableAt one_ne_zero
  have hline := hasDerivAt_line_zero i hd
  have hd_dot : DifferentiableAt ℝ (fun y => dot3 p.1 y) x :=
    (contDiff_dot3_right p.1 (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hd_norm : DifferentiableAt ℝ norm3 x :=
    (contDiffAt_norm3 hx (n := 1)).differentiableAt one_ne_zero
  have hl_dot := hasDerivAt_line_zero i hd_dot
  have hl_norm := hasDerivAt_line_zero i hd_norm
  rw [partialDeriv3_dot3_right] at hl_dot
  rw [partialDeriv3_norm3 hx] at hl_norm
  have hhne : norm3 x ≠ 0 := ne_of_gt (norm3_pos_of_ne_zero hx)
  have hquot := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hl_dot.div hl_norm (by simpa using hhne))
  simp only [zero_smul, add_zero] at hquot
  have hval : 0 - (p.1 i * norm3 x - dot3 p.1 x * (x i / norm3 x)) / norm3 x ^ 2 =
      (-p.1 i * norm3 x ^ 2 + dot3 p.1 x * x i) / norm3 x ^ 3 := by
    field_simp [hhne]
    ring
  rw [hval] at hquot
  exact hline.unique hquot

lemma partialDeriv3_second_heightExt_unit (p ω : UnitSphere2) (i : Fin 3) :
    partialDeriv3 i (partialDeriv3 i (heightExt p)) ω.1 =
      2 * p.1 i * ω.1 i + dot3 p.1 ω.1 - 3 * dot3 p.1 ω.1 * (ω.1 i) ^ 2 := by
  have hx0 : ω.1 ≠ 0 := unit_coe_ne_zero ω
  have hd2 : DifferentiableAt ℝ (partialDeriv3 i (heightExt p)) ω.1 :=
    differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_heightExt p hx0 (n := 2))
  have hline := hasDerivAt_line_zero i hd2
  set num : Vec3 → ℝ := fun y => -p.1 i * normSq3 y + dot3 p.1 y * y i
  set den : Vec3 → ℝ := fun y => norm3 y ^ 3
  have heq : partialDeriv3 i (heightExt p) =ᶠ[nhds ω.1] fun y => num y / den y := by
    filter_upwards [isOpen_nonzero_vec3.mem_nhds hx0] with y hy
    have hy' : y ≠ 0 := hy
    rw [partialDeriv3_heightExt p hy' i]
    have hsq : norm3 y ^ 2 = normSq3 y := Real.sq_sqrt (normSq3_nonneg y)
    rw [hsq]
  have heq_line : (fun s : ℝ => partialDeriv3 i (heightExt p) (ω.1 + s • (Pi.single i 1 : Vec3)))
      =ᶠ[nhds 0] (fun s : ℝ => num (ω.1 + s • (Pi.single i 1 : Vec3)) /
        den (ω.1 + s • (Pi.single i 1 : Vec3))) := by
    have hca : ContinuousAt (fun s : ℝ => ω.1 + s • (Pi.single i 1 : Vec3)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : { y : Vec3 | partialDeriv3 i (heightExt p) y = num y / den y } ∈ nhds ω.1 := heq
    exact hca.preimage_mem_nhds (by simpa using hmem)
  have hl_sq := hasDerivAt_line_zero (x := ω.1) i
    ((contDiff_normSq3 (n := 1)).contDiffAt.differentiableAt one_ne_zero)
  have hl_dot := hasDerivAt_line_zero (x := ω.1) i
    ((contDiff_dot3_right p.1 (n := 1)).contDiffAt.differentiableAt one_ne_zero)
  have hl_norm := hasDerivAt_line_zero (x := ω.1) i
    ((contDiffAt_norm3 hx0 (n := 1)).differentiableAt one_ne_zero)
  have hl_yi := hasDerivAt_coord_line ω.1 i i 0
  rw [partialDeriv3_normSq3] at hl_sq
  rw [partialDeriv3_dot3_right] at hl_dot
  rw [partialDeriv3_norm3 hx0] at hl_norm
  have hl_num := (hl_sq.const_mul (-p.1 i)).add (hl_dot.mul hl_yi)
  have hl_den := hl_norm.pow 3
  have hnorm1 : norm3 ω.1 = 1 := by simp [norm3, ω.2]
  have hquot := (hl_num.div hl_den (by simp [hnorm1])).congr_of_eventuallyEq
    (heq_line.trans (Filter.Eventually.of_forall fun s => rfl))
  have hval := hline.unique hquot
  rw [hval]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply,
    zero_smul, add_zero, ite_true, hnorm1, ω.2]
  ring

/-- Any `C²` profile `h` on `(-1/2, 5/2)` induces a `C²` function `polarProfile p h` on `S²`. -/
theorem isC2OnSphere_polarProfile (p : UnitSphere2) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo (-1 / 2 : ℝ) (5 / 2))) :
    IsC2OnSphere (polarProfile p h) := by
  have hH : ContDiffOn ℝ 2 (heightExt p) { x : Vec3 | x ≠ 0 } :=
    fun x hx => (contDiffAt_heightExt p hx).contDiffWithinAt
  have hcomp : ContDiffOn ℝ 2 (fun x => h (heightExt p x)) { x : Vec3 | x ≠ 0 } :=
    hh.comp hH (fun x hx => heightExt_mem_Ioo p hx)
  refine hcomp.congr ?_
  intro x hx
  exact homogExt_polarProfile_eq hx

/-- **Global Polar Laplace–Beltrami Identity on `S²`** (valid at every `ω ∈ S²`, including `±p`):
`Δ_{S²} (h(1 - ⟨p, ω⟩)) = u (2 - u) h''(u) + (2 - 2 u) h'(u)` with `u = 1 - ⟨p, ω⟩`. -/
theorem sphereLaplacian_polarProfile (p : UnitSphere2) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo (-1 / 2 : ℝ) (5 / 2))) (ω : UnitSphere2) :
    sphereLaplacian (polarProfile p h) ω =
      (1 - dot3 p.1 ω.1) * (1 + dot3 p.1 ω.1) * deriv (deriv h) (1 - dot3 p.1 ω.1) +
        2 * dot3 p.1 ω.1 * deriv h (1 - dot3 p.1 ω.1) := by
  have hx0 : ω.1 ≠ 0 := unit_coe_ne_zero ω
  have hnorm1 : norm3 ω.1 = 1 := by simp [norm3, ω.2]
  have h2nd : ∀ i : Fin 3,
      partialDeriv3 i (partialDeriv3 i (homogExt (polarProfile p h))) ω.1 =
        deriv (deriv h) (1 - dot3 p.1 ω.1) * (-p.1 i + dot3 p.1 ω.1 * ω.1 i) ^ 2 +
          deriv h (1 - dot3 p.1 ω.1) *
            (2 * p.1 i * ω.1 i + dot3 p.1 ω.1 - 3 * dot3 p.1 ω.1 * (ω.1 i) ^ 2) := by
    intro i
    have heq1 : partialDeriv3 i (homogExt (polarProfile p h)) =ᶠ[nhds ω.1]
        fun x => deriv h (heightExt p x) * partialDeriv3 i (heightExt p) x := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx0] with x hx
      have hx_eq : homogExt (polarProfile p h) =ᶠ[nhds x] fun y => h (heightExt p y) := by
        filter_upwards [isOpen_nonzero_vec3.mem_nhds hx] with y hy
        exact homogExt_polarProfile_eq hy
      unfold partialDeriv3
      rw [hx_eq.fderiv_eq]
      have hd_h : DifferentiableAt ℝ h (heightExt p x) :=
        (hh.contDiffAt (isOpen_Ioo.mem_nhds (heightExt_mem_Ioo p hx))).differentiableAt
          (by norm_num)
      have hd_H : DifferentiableAt ℝ (heightExt p) x :=
        (contDiffAt_heightExt p hx (n := 1)).differentiableAt one_ne_zero
      change fderiv ℝ (h ∘ heightExt p) x (Pi.single i 1) = _
      rw [fderiv_comp x hd_h hd_H]
      simp [mul_comm]
    have hd_dh : DifferentiableAt ℝ (deriv h) (heightExt p ω.1) := by
      have hc2 : ContDiffAt ℝ 2 h (heightExt p ω.1) :=
        hh.contDiffAt (isOpen_Ioo.mem_nhds (heightExt_mem_Ioo p hx0))
      have hc1 : ContDiffAt ℝ 1 (fun t => fderiv ℝ h t 1) (heightExt p ω.1) :=
        (hc2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact hc1.differentiableAt one_ne_zero
    have hd_H : DifferentiableAt ℝ (heightExt p) ω.1 :=
      (contDiffAt_heightExt p hx0 (n := 1)).differentiableAt one_ne_zero
    have hd_dhcomp : DifferentiableAt ℝ (fun x => deriv h (heightExt p x)) ω.1 :=
      hd_dh.comp ω.1 hd_H
    have hd_pH : DifferentiableAt ℝ (partialDeriv3 i (heightExt p)) ω.1 :=
      differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_heightExt p hx0 (n := 2))
    unfold partialDeriv3 at heq1 ⊢
    rw [heq1.fderiv_eq]
    have hcomp_i : partialDeriv3 i (fun x => deriv h (heightExt p x)) ω.1 =
        deriv (deriv h) (heightExt p ω.1) * partialDeriv3 i (heightExt p) ω.1 := by
      unfold partialDeriv3
      change fderiv ℝ (deriv h ∘ heightExt p) ω.1 (Pi.single i 1) = _
      rw [fderiv_comp ω.1 hd_dh hd_H]
      simp [mul_comm]
    have hmul : fderiv ℝ (fun x => deriv h (heightExt p x) *
          fderiv ℝ (heightExt p) x (Pi.single i 1)) ω.1 (Pi.single i 1) =
        partialDeriv3 i (fun x => deriv h (heightExt p x)) ω.1 *
          partialDeriv3 i (heightExt p) ω.1 +
        deriv h (heightExt p ω.1) * partialDeriv3 i (partialDeriv3 i (heightExt p)) ω.1 := by
      change fderiv ℝ ((fun x => deriv h (heightExt p x)) *
          partialDeriv3 i (heightExt p)) ω.1 (Pi.single i 1) = _
      rw [fderiv_mul hd_dhcomp hd_pH]
      simp only [partialDeriv3, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hmul, hcomp_i, heightExt_coe_unit, partialDeriv3_heightExt p hx0 i,
      partialDeriv3_second_heightExt_unit p ω i, hnorm1]
    ring
  unfold sphereLaplacian
  simp only [Fin.sum_univ_three, h2nd]
  have hp1 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := p.2; simp only [normSq3, dot3] at this; linarith
  have hw1 : ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := by
    have := ω.2; simp only [normSq3, dot3] at this; linarith
  have hdot : dot3 p.1 ω.1 = p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2 := rfl
  rw [hdot]
  linear_combination
    deriv (deriv h) (1 - (p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2)) * hp1 +
    deriv (deriv h) (1 - (p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2)) *
      (p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2) ^ 2 * hw1 -
    3 * deriv h (1 - (p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2)) *
      (p.1 0 * ω.1 0 + p.1 1 * ω.1 1 + p.1 2 * ω.1 2) * hw1

/-! ## Klainerman–Luk–Rodnianski Deformed Null-Expansion Operator on `(S², γ₀)` -/

/-- The Klainerman–Luk–Rodnianski deformed outgoing null-expansion elliptic operator
`klrRadiusOp R (ω) = -Δ_{S²} R (ω) + |∇_{S²} R (ω)|² / R(ω) + R(ω)`
(`Invent. Math.` 198 (2014), Proposition 2 & eqs. (38)–(39)) governing graph cuts
`S_R = { u_bar = δ, 1 - u = R(ω) }` along an incoming vacuum null cone. -/
noncomputable def klrRadiusOp (R : UnitSphere2 → ℝ) (ω : UnitSphere2) : ℝ :=
  -sphereLaplacian R ω + sphereGradSq R ω / R ω + R ω

lemma isC2OnSphere_radiusOfPhi (r₀ : ℝ) {φ : UnitSphere2 → ℝ} (hφ : IsC2OnSphere φ) :
    IsC2OnSphere (fun ω => r₀ * Real.exp (-φ ω)) := by
  have hcomp : ContDiffOn ℝ 2 (fun x => r₀ * Real.exp (-homogExt φ x)) { x : Vec3 | x ≠ 0 } :=
    contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn hφ.neg)
  refine hcomp.congr ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [homogExt, hx']

/-- Under `R(ω) = r₀ e^{-φ(ω)}`, the quadratic gradient term `|∇_{S²} R|² / R` cancels the
exponential chain-rule term in `-Δ_{S²} R`, yielding the exact spherical Liouville operator
`klrRadiusOp (r₀ e^{-φ}) (ω) = r₀ e^{-φ(ω)} (Δ_{S²} φ(ω) + 1)`. -/
theorem klrRadiusOp_radiusOfPhi (r₀ : ℝ) (hr₀ : r₀ ≠ 0)
    {φ : UnitSphere2 → ℝ} (hφ : IsC2OnSphere φ) (ω : UnitSphere2) :
    klrRadiusOp (fun q => r₀ * Real.exp (-φ q)) ω =
      r₀ * Real.exp (-φ ω) * (sphereLaplacian φ ω + 1) := by
  set R : UnitSphere2 → ℝ := fun q => r₀ * Real.exp (-φ q)
  have hx0 : ω.1 ≠ 0 := unit_coe_ne_zero ω
  have hgrad : ∀ i : Fin 3,
      partialDeriv3 i (homogExt R) ω.1 =
        -r₀ * Real.exp (-φ ω) * partialDeriv3 i (homogExt φ) ω.1 := by
    intro i
    have heq : homogExt R =ᶠ[nhds ω.1] fun x => r₀ * Real.exp (-homogExt φ x) := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx0] with x hx
      have hx' : x ≠ 0 := hx
      simp [R, homogExt, hx']
    unfold partialDeriv3
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℝ (homogExt φ) ω.1 :=
      (contDiffAt_homogExt hφ hx0).differentiableAt (by norm_num)
    have hline := hasDerivAt_line_zero i hd
    have hexp := ((hline.neg).exp).const_mul r₀
    have hdR : DifferentiableAt ℝ (fun x => r₀ * Real.exp (-homogExt φ x)) ω.1 :=
      (hd.neg.exp).const_mul r₀
    have hlineR := hasDerivAt_line_zero i hdR
    unfold partialDeriv3 at hlineR hline
    rw [hlineR.unique hexp]
    simp only [Pi.neg_apply, zero_smul, add_zero, homogExt_coe_unit, partialDeriv3]
    ring
  have h2nd : ∀ i : Fin 3,
      partialDeriv3 i (partialDeriv3 i (homogExt R)) ω.1 =
        r₀ * Real.exp (-φ ω) *
          ((partialDeriv3 i (homogExt φ) ω.1) ^ 2 -
            partialDeriv3 i (partialDeriv3 i (homogExt φ)) ω.1) := by
    intro i
    have heq1 : partialDeriv3 i (homogExt R) =ᶠ[nhds ω.1]
        fun x => (-r₀ * Real.exp (-homogExt φ x)) * partialDeriv3 i (homogExt φ) x := by
      filter_upwards [isOpen_nonzero_vec3.mem_nhds hx0] with x hx
      have hx_eq : homogExt R =ᶠ[nhds x] fun y => r₀ * Real.exp (-homogExt φ y) := by
        filter_upwards [isOpen_nonzero_vec3.mem_nhds hx] with y hy
        have hy' : y ≠ 0 := hy
        simp [R, homogExt, hy']
      unfold partialDeriv3
      rw [hx_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (homogExt φ) x :=
        (contDiffAt_homogExt hφ hx).differentiableAt (by norm_num)
      have hline := hasDerivAt_line_zero i hd
      have hexp := ((hline.neg).exp).const_mul r₀
      have hdR : DifferentiableAt ℝ (fun y => r₀ * Real.exp (-homogExt φ y)) x :=
        (hd.neg.exp).const_mul r₀
      have hlineR := hasDerivAt_line_zero i hdR
      unfold partialDeriv3 at hlineR hline
      rw [hlineR.unique hexp]
      simp only [Pi.neg_apply, zero_smul, add_zero, partialDeriv3]
      ring
    unfold partialDeriv3 at heq1 ⊢
    rw [heq1.fderiv_eq]
    have hd_φ : DifferentiableAt ℝ (homogExt φ) ω.1 :=
      (contDiffAt_homogExt hφ hx0).differentiableAt (by norm_num)
    have hd_exp : DifferentiableAt ℝ (fun x => -r₀ * Real.exp (-homogExt φ x)) ω.1 :=
      (hd_φ.neg.exp).const_mul (-r₀)
    have hd_pφ : DifferentiableAt ℝ (fun x => fderiv ℝ (homogExt φ) x (Pi.single i 1)) ω.1 :=
      differentiableAt_partialDeriv3_of_contDiffAt i (contDiffAt_homogExt hφ hx0)
    change fderiv ℝ ((fun x => -r₀ * Real.exp (-homogExt φ x)) *
        (fun x => fderiv ℝ (homogExt φ) x (Pi.single i 1))) ω.1 (Pi.single i 1) = _
    rw [fderiv_mul hd_exp hd_pφ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hline_φ := hasDerivAt_line_zero i hd_φ
    have hline_exp := hasDerivAt_line_zero i hd_exp
    have hexp' := ((hline_φ.neg).exp).const_mul (-r₀)
    unfold partialDeriv3 at hline_exp hline_φ
    rw [hline_exp.unique hexp']
    simp only [Pi.neg_apply, zero_smul, add_zero, homogExt_coe_unit, partialDeriv3]
    ring
  unfold klrRadiusOp sphereLaplacian sphereGradSq sphereGradVec
  have hR_ne : R ω ≠ 0 := mul_ne_zero hr₀ (Real.exp_ne_zero _)
  simp only [Fin.sum_univ_three, hgrad, h2nd, R] at hR_ne ⊢
  field_simp [hR_ne]
  ring

/-- Inverse transformation `φ(ω) = -log(R(ω) / r₀)` for any positive `C²(S²)` radius `R > 0`. -/
theorem isC2OnSphere_phiOfRadius {r₀ : ℝ} (hr₀ : 0 < r₀)
    {R : UnitSphere2 → ℝ} (hR : IsC2OnSphere R) (hR_pos : ∀ ω, 0 < R ω) :
    IsC2OnSphere (fun ω => -Real.log (R ω / r₀)) := by
  have hdiv : ContDiffOn ℝ 2 (fun x => homogExt R x / r₀) { x : Vec3 | x ≠ 0 } :=
    hR.div_const r₀
  have hne : ∀ x ∈ ({ x : Vec3 | x ≠ 0 } : Set Vec3), homogExt R x / r₀ ≠ 0 := by
    intro x hx
    have hx' : x ≠ 0 := hx
    rw [homogExt_eq_on_nonzero R hx']
    exact ne_of_gt (div_pos (hR_pos _) hr₀)
  have hlog : ContDiffOn ℝ 2 (fun x => -Real.log (homogExt R x / r₀)) { x : Vec3 | x ≠ 0 } :=
    (hdiv.log hne).neg
  refine hlog.congr ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [homogExt, hx']

end TruthMines.AnisotropicTrappedSurfaces
