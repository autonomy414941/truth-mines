import TruthMines.BoussinesqPlaneBlowup.FieldSolver

/-!
# Algebra of the Newton step

The flow is `X = a + ξ` with `F = 1 + Dξ`. The equations `det F = 1` and `curl (Fᵀ (ϑ - ξ'')) = 0`
hold up to errors `D · r` and `g`. A correction `Y = F v`, where `v + r` solves the linear problem,
leaves errors that are quadratic in `Y`, `v` and `r`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} (d : Fin 2 → Shifts)

section Derivatives

theorem d0_add (a b : Jet τ) : d0 (a + b) = d0 a + d0 b := map_add d0 a b
theorem d2_add (a b : Jet τ) : d2 (a + b) = d2 a + d2 b := map_add d2 a b
theorem d0_sub (a b : Jet τ) : d0 (a - b) = d0 a - d0 b := map_sub d0 a b
theorem d0_smul (c : ℝ) (a : Jet τ) : d0 (c • a) = c • d0 a := map_smul d0 c a

theorem dir_tmul {a b : TF τ} (ha : IsSmooth a) (hb : IsSmooth b) (e : Shifts) :
    dir e (a ⋆ b) = dir e a ⋆ b + a ⋆ dir e b := dir_map₂ (tmul τ) tmul_shift ha hb e

theorem dir_d0 {a : Jet τ} (ha : IsSmooth a) (e : Shifts) : dir e (d0 a) = d0 (dir e a) :=
  dir_map d0 d0_shift ha e

theorem dir_d2 {a : Jet τ} (ha : IsSmooth a) (e : Shifts) : dir e (d2 a) = d2 (dir e a) :=
  dir_map d2 d2_shift ha e

end Derivatives

theorem IsSmooth.d0 {a : Jet τ} (ha : IsSmooth a) : IsSmooth (d0 a) := ha.map _ d0_shift
theorem IsSmooth.d1 {a : Jet τ} (ha : IsSmooth a) : IsSmooth (d1 a) := ha.map _ d1_shift
theorem IsSmooth.d2 {a : Jet τ} (ha : IsSmooth a) : IsSmooth (d2 a) := ha.map _ d2_shift

theorem IsSmooth.tmul {a b : TF τ} (ha : IsSmooth a) (hb : IsSmooth b) : IsSmooth (a ⋆ b) :=
  ha.map₂ _ tmul_shift hb

theorem IsSmooth.jmul {a b : Jet τ} (ha : IsSmooth a) (hb : IsSmooth b) :
    IsSmooth (jmul τ a b) := ha.map₂ _ jmul_shift hb

/-- The gradient `D_j ξ_i` of a displacement. -/
noncomputable def grad (ξ : Fin 2 → Jet τ) (i j : Fin 2) : Jet τ := dir (d j) (ξ i)

/-- The product `F v` with `F = 1 + Dξ`. -/
noncomputable def actF (ξ v : Fin 2 → Jet τ) (i : Fin 2) : Jet τ :=
  v i + ∑ j, jmul τ (grad d ξ i j) (v j)

/-- The vector `ϑ - ξ''`, where `ϑ` is the force per unit mass. For the flow of a fluid with buoyancy
`θ` it is `θ e₂`; at the end of a time interval we also use artificial forces. -/
noncomputable def force (ϑ : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ) (i : Fin 2) : TF τ :=
  ϑ i - d2 (ξ i)

/-- The coefficients of the linearized equation. -/
noncomputable def coef (ϑ : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ) : Coef τ := fun k i j =>
  if k = 0 then d0 (grad d ξ i j) + d0 (grad d ξ j i) + ∑ l, d0 (grad d ξ l i) ⋆ d0 (grad d ξ l j)
  else if k = 1 then d1 (grad d ξ i j) + ∑ l, d0 (grad d ξ l i) ⋆ d1 (grad d ξ l j)
  else d2 (grad d ξ i j) + ∑ l, d0 (grad d ξ l i) ⋆ d2 (grad d ξ l j) +
    (dir (d i) (force ϑ ξ j) + ∑ l, dir (d i) (force ϑ ξ l) ⋆ d0 (grad d ξ l j))

/-- The linearized expression `Fᵀ Y'' + (D(ϑ - ξ''))ᵀ Y`. -/
noncomputable def linE (ϑ : Fin 2 → TF τ) (ξ Y : Fin 2 → Jet τ) (i : Fin 2) : TF τ :=
  d2 (Y i) + ∑ k, d0 (grad d ξ k i) ⋆ d2 (Y k) + ∑ k, dir (d i) (force ϑ ξ k) ⋆ d0 (Y k)

theorem linE_actF (ϑ : Fin 2 → TF τ) (ξ v : Fin 2 → Jet τ) (i : Fin 2) :
    linE d ϑ ξ (actF d ξ v) i = d2 (v i) + ∑ j, (coef d ϑ ξ 0 i j ⋆ d2 (v j) +
      (2 : ℝ) • (coef d ϑ ξ 1 i j ⋆ d1 (v j)) + coef d ϑ ξ 2 i j ⋆ d0 (v j)) := by
  have n20 : ((2 : Fin 3) = 0) = False := by simp
  have n21 : ((2 : Fin 3) = 1) = False := by simp
  refine TF.ext fun t x => ?_
  simp only [linE, actF, coef, Fin.sum_univ_two, d0_add, d2_add, d0_jmul, d2_jmul, ev_add, ev_mul,
    ev_smul, ite_true, ite_false, one_ne_zero, n20, n21]
  ring

/-- The label form `Fᵀ (ϑ - ξ'') + g` of the pressure gradient. -/
noncomputable def presE (ϑ : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ) (g : Fin 2 → TF τ) (i : Fin 2) : TF τ :=
  force ϑ ξ i + ∑ k, d0 (grad d ξ k i) ⋆ force ϑ ξ k + g i

/-- The Jacobian determinant minus one. -/
noncomputable def jacE (ξ : Fin 2 → Jet τ) : TF τ :=
  d0 (grad d ξ 0 0) + d0 (grad d ξ 1 1) + d0 (grad d ξ 0 0) ⋆ d0 (grad d ξ 1 1) -
    d0 (grad d ξ 0 1) ⋆ d0 (grad d ξ 1 0)

/-- The divergence of a vector of jets. -/
noncomputable def divJ (r : Fin 2 → Jet τ) : Jet τ := dir (d 0) (r 0) + dir (d 1) (r 1)

/-- The curl of a vector of time-dependent fields. -/
noncomputable def curlT (q : Fin 2 → TF τ) : TF τ := dir (d 0) (q 1) - dir (d 1) (q 0)

/-- The error `(DY)ᵀ Y''` after the step. -/
noncomputable def newG (Y : Fin 2 → Jet τ) (i : Fin 2) : TF τ := ∑ k, d0 (grad d Y k i) ⋆ d2 (Y k)

/-- The error in the determinant after the step. -/
noncomputable def newR (r v Y : Fin 2 → Jet τ) (i : Fin 2) : Jet τ :=
  jmul τ (divJ d r) (v i) + (2⁻¹ : ℝ) • (if i = 0 then
    jmul τ (dir (d 1) (Y 1)) (Y 0) - jmul τ (dir (d 1) (Y 0)) (Y 1) else
    jmul τ (dir (d 0) (Y 0)) (Y 1) - jmul τ (dir (d 0) (Y 1)) (Y 0))

variable {d}

theorem grad_add {ξ Y : Fin 2 → Jet τ} (hξ : ∀ i, IsSmooth (ξ i)) (hY : ∀ i, IsSmooth (Y i))
    (i j : Fin 2) : grad d (ξ + Y) i j = grad d ξ i j + grad d Y i j :=
  dir_add (hξ i) (hY i) (d j)

theorem force_add (ϑ : Fin 2 → TF τ) (ξ Y : Fin 2 → Jet τ) (i : Fin 2) :
    force ϑ (ξ + Y) i = force ϑ ξ i - d2 (Y i) := by
  rw [force, force, Pi.add_apply, map_add]; abel

theorem isSmooth_force {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ : Fin 2 → Jet τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (i : Fin 2) : IsSmooth (force ϑ ξ i) := by
  exact (hϑ i).sub (hξ i).d2

theorem isSmooth_grad {ξ : Fin 2 → Jet τ} (hξ : ∀ i, IsSmooth (ξ i)) (i j : Fin 2) :
    IsSmooth (grad d ξ i j) := (hξ i).dir (d j)

/-- The pressure gradient after the step differs from the previous one by gradients. -/
theorem presE_step {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ Y : Fin 2 → Jet τ} {g q : Fin 2 → TF τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (hY : ∀ i, IsSmooth (Y i))
    (h : ∀ i, linE d ϑ ξ Y i + q i = -g i) (i : Fin 2) :
    presE d ϑ (ξ + Y) (newG d Y) i =
      presE d ϑ ξ g i + dir (d i) (∑ k, force ϑ ξ k ⋆ d0 (Y k)) + q i := by
  have hf := fun k => isSmooth_force hϑ hξ k
  have h1 : dir (d i) (∑ k, force ϑ ξ k ⋆ d0 (Y k)) =
      ∑ k, (dir (d i) (force ϑ ξ k) ⋆ d0 (Y k) + force ϑ ξ k ⋆ d0 (grad d Y k i)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, dir_add ((hf 0).tmul (hY 0).d0) ((hf 1).tmul (hY 1).d0),
      dir_tmul (hf 0) (hY 0).d0, dir_tmul (hf 1) (hY 1).d0, dir_d0 (hY 0), dir_d0 (hY 1)]
    rfl
  rw [h1]
  refine TF.ext fun t x => ?_
  have h2 := congrArg (fun z => ev z t x) (h i)
  simp only [linE, Fin.sum_univ_two, ev_add, ev_mul, ev_neg] at h2
  simp only [presE, newG, force_add, grad_add hξ hY, Fin.sum_univ_two, d0_add, ev_add, ev_sub,
    ev_mul]
  linear_combination -h2

/-- The Piola identity behind the determinant after the step. -/
theorem det_identity {a : Fin 2 → Fin 2 → TF τ} {u y : Fin 2 → TF τ}
    (ha : ∀ i j, IsSmooth (a i j)) (hu : ∀ i, IsSmooth (u i))
    (hsym : ∀ i, dir (d 0) (a i 1) = dir (d 1) (a i 0))
    (hy : ∀ i, y i = u i + (a i 0 ⋆ u 0 + a i 1 ⋆ u 1)) {δ : TF τ}
    (hδ : δ = a 0 0 + a 1 1 + a 0 0 ⋆ a 1 1 - a 0 1 ⋆ a 1 0)
    (hdiv : dir (d 0) (u 0) + dir (d 1) (u 1) = -δ) :
    (a 0 0 + dir (d 0) (y 0)) + (a 1 1 + dir (d 1) (y 1)) +
        (a 0 0 + dir (d 0) (y 0)) ⋆ (a 1 1 + dir (d 1) (y 1)) -
        (a 0 1 + dir (d 1) (y 0)) ⋆ (a 1 0 + dir (d 0) (y 1)) =
      dir (d 0) (δ ⋆ u 0 + (2⁻¹ : ℝ) • (dir (d 1) (y 1) ⋆ y 0 - dir (d 1) (y 0) ⋆ y 1)) +
        dir (d 1) (δ ⋆ u 1 + (2⁻¹ : ℝ) • (dir (d 0) (y 0) ⋆ y 1 - dir (d 0) (y 1) ⋆ y 0)) := by
  have hys : ∀ i, IsSmooth (y i) := fun i => by
    rw [hy]; exact (hu i).add (((ha i 0).tmul (hu 0)).add ((ha i 1).tmul (hu 1)))
  have hδs : IsSmooth δ := by
    rw [hδ]
    exact (((ha 0 0).add (ha 1 1)).add ((ha 0 0).tmul (ha 1 1))).sub ((ha 0 1).tmul (ha 1 0))
  have hb : ∀ i j, dir (d j) (y i) = dir (d j) (u i) +
      ((dir (d j) (a i 0) ⋆ u 0 + a i 0 ⋆ dir (d j) (u 0)) +
        (dir (d j) (a i 1) ⋆ u 1 + a i 1 ⋆ dir (d j) (u 1))) := fun i j => by
    rw [hy, dir_add (hu i) (((ha i 0).tmul (hu 0)).add ((ha i 1).tmul (hu 1))),
      dir_add ((ha i 0).tmul (hu 0)) ((ha i 1).tmul (hu 1)), dir_tmul (ha i 0) (hu 0),
      dir_tmul (ha i 1) (hu 1)]
  have hDδ : ∀ k, dir (d k) δ = dir (d k) (a 0 0) + dir (d k) (a 1 1) +
      (dir (d k) (a 0 0) ⋆ a 1 1 + a 0 0 ⋆ dir (d k) (a 1 1)) -
      (dir (d k) (a 0 1) ⋆ a 1 0 + a 0 1 ⋆ dir (d k) (a 1 0)) := fun k => by
    rw [hδ, dir_sub (((ha 0 0).add (ha 1 1)).add ((ha 0 0).tmul (ha 1 1)))
      ((ha 0 1).tmul (ha 1 0)), dir_add ((ha 0 0).add (ha 1 1)) ((ha 0 0).tmul (ha 1 1)),
      dir_add (ha 0 0) (ha 1 1), dir_tmul (ha 0 0) (ha 1 1), dir_tmul (ha 0 1) (ha 1 0)]
  have hterm : ∀ (e : Shifts) (c w₁ w₂ z₁ z₂ : TF τ), IsSmooth c → IsSmooth w₁ → IsSmooth w₂ →
      IsSmooth z₁ → IsSmooth z₂ → ∀ c' : TF τ, IsSmooth c' →
      dir e (c ⋆ c' + (2⁻¹ : ℝ) • (w₁ ⋆ z₁ - w₂ ⋆ z₂)) = (dir e c ⋆ c' + c ⋆ dir e c') +
        (2⁻¹ : ℝ) • ((dir e w₁ ⋆ z₁ + w₁ ⋆ dir e z₁) - (dir e w₂ ⋆ z₂ + w₂ ⋆ dir e z₂)) := by
    intro e c w₁ w₂ z₁ z₂ hc h1 h2 h3 h4 c' hc'
    rw [dir_add (hc.tmul hc') (((h1.tmul h3).sub (h2.tmul h4)).smul _),
      dir_smul _ ((h1.tmul h3).sub (h2.tmul h4)), dir_sub (h1.tmul h3) (h2.tmul h4),
      dir_tmul hc hc', dir_tmul h1 h3, dir_tmul h2 h4]
  rw [hterm _ _ _ _ _ _ hδs ((hys 1).dir _) ((hys 0).dir _) (hys 0) (hys 1) _ (hu 0),
    hterm _ _ _ _ _ _ hδs ((hys 0).dir _) ((hys 1).dir _) (hys 1) (hys 0) _ (hu 1),
    dir_comm (hys 1) (d 0) (d 1), dir_comm (hys 0) (d 0) (d 1)]
  refine TF.ext fun t x => ?_
  have h3 := congrArg (fun z => ev z t x) hdiv
  have s0 := congrArg (fun z => ev z t x) (hsym 0)
  have s1 := congrArg (fun z => ev z t x) (hsym 1)
  have hδ' := congrArg (fun z => ev z t x) hδ
  simp only [ev_add, ev_sub, ev_mul, ev_neg] at h3 s0 s1 hδ'
  simp only [ev_add, ev_sub, ev_mul, ev_smul, hDδ]
  simp only [hb, ev_add, ev_mul]
  rw [hδ'] at h3 ⊢
  simp only [s0, s1]
  linear_combination h3

theorem isSmooth_actF {ξ v : Fin 2 → Jet τ} (hξ : ∀ i, IsSmooth (ξ i)) (hv : ∀ i, IsSmooth (v i))
    (i : Fin 2) : IsSmooth (actF d ξ v i) :=
  (hv i).add (isSmooth_sum _ fun j _ => (isSmooth_grad hξ i j).jmul (hv j))

theorem isSmooth_divJ {r : Fin 2 → Jet τ} (hr : ∀ i, IsSmooth (r i)) : IsSmooth (divJ d r) :=
  ((hr 0).dir _).add ((hr 1).dir _)

theorem isSmooth_newR {r v Y : Fin 2 → Jet τ} (hr : ∀ i, IsSmooth (r i))
    (hv : ∀ i, IsSmooth (v i)) (hY : ∀ i, IsSmooth (Y i)) (i : Fin 2) :
    IsSmooth (newR d r v Y i) := by
  refine ((isSmooth_divJ hr).jmul (hv i)).add (IsSmooth.smul _ ?_)
  split_ifs
  exacts [(((hY 1).dir _).jmul (hY 0)).sub (((hY 0).dir _).jmul (hY 1)),
    (((hY 0).dir _).jmul (hY 1)).sub (((hY 1).dir _).jmul (hY 0))]

theorem isSmooth_newG {Y : Fin 2 → Jet τ} (hY : ∀ i, IsSmooth (Y i)) (i : Fin 2) :
    IsSmooth (newG d Y i) :=
  isSmooth_sum _ fun k _ => (isSmooth_grad hY k i).d0.tmul (hY k).d2

theorem d0_divJ {r : Fin 2 → Jet τ} (hr : ∀ i, IsSmooth (r i)) :
    d0 (divJ d r) = dir (d 0) (d0 (r 0)) + dir (d 1) (d0 (r 1)) := by
  rw [divJ, d0_add, dir_d0 (hr 0), dir_d0 (hr 1)]

/-- The determinant after the step. -/
theorem jacE_step {ξ r v : Fin 2 → Jet τ} (hξ : ∀ i, IsSmooth (ξ i)) (hr : ∀ i, IsSmooth (r i))
    (hv : ∀ i, IsSmooth (v i)) (h : jacE d ξ = d0 (divJ d r)) (hdiv : divJ d v = -divJ d r) :
    jacE d (ξ + actF d ξ v) = d0 (divJ d (newR d r v (actF d ξ v))) := by
  have hY := isSmooth_actF (d := d) hξ hv
  have h1 := det_identity (d := d) (a := fun i j => d0 (grad d ξ i j)) (u := fun i => d0 (v i))
    (y := fun i => d0 (actF d ξ v i)) (fun i j => (isSmooth_grad hξ i j).d0) (fun i => (hv i).d0)
    (fun i => by
      rw [dir_d0 (isSmooth_grad hξ i 1), dir_d0 (isSmooth_grad hξ i 0), grad, grad,
        dir_comm (hξ i) (d 0) (d 1)])
    (fun i => by
      simp only [actF, Fin.sum_univ_two, d0_add, d0_jmul])
    (δ := jacE d ξ) rfl
    (by rw [← d0_divJ hv, hdiv, map_neg, h])
  have h2 : ∀ i j, d0 (grad d (ξ + actF d ξ v) i j) =
      d0 (grad d ξ i j) + dir (d j) (d0 (actF d ξ v i)) := fun i j => by
    rw [grad_add hξ hY, d0_add, dir_d0 (hY i)]; rfl
  rw [jacE, h2, h2, h2, h2, h1, d0_divJ (isSmooth_newR hr hv hY), h]
  simp only [newR, d0_add, d0_smul, d0_jmul, d0_sub, ite_true, one_ne_zero, ite_false,
    dir_d0 (hY _)]

end TruthMines.BoussinesqPlaneBlowup
