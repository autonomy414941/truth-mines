/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.KuhnSimplicialDegreeZ4

/-!
# Exact `2 / 9` Hypercube Hurwitz Topological Unwinding Barrier vs. `1 - √2 / 2` Kuhn Anti-Antipodality on `ℤ⁴`

Formalizes the centered Hurwitz winding-1 frame `radialCenterSUN2` around `c = (1/2, 1/2, 1/2, 1/2)`
on `ℤ⁴` (which avoids all lattice vertices with `∑_k (x_k - 1/2)² ≥ 1` everywhere, yielding a
globally pure-gauge link configuration `radialCenterPureGaugeZ4` on `ℤ⁴` with winding-1 asymptotics
at infinity) and the 1-parameter geodesic unwinding family `hypercubeUnwindLinkZ4 θ` (`θ ∈ [0, π/3]`)
on the 32 edges of `[0, 1]⁴`:

1. **Exact Chiral Factorization Across All 24 Plaquettes of `[0, 1]⁴`**
   (`plaquetteDefectZ4_hypercubeUnwind_eq`): for every `θ : ℝ` and every elementary plaquette `p`
   contained in `[0, 1]⁴`, setting `c = cos θ` and `s = sin θ / √3`,
   `plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p = 8 * s ^ 2 * (c - s) ^ 2`,
   vanishing at both `θ = 0` (trivial vacuum) and `θ = π / 3` (Hurwitz winding-1 pure gauge).
2. **Sharp `2 / 9` Minimax Plaquette-Defect Barrier Inside Kuhn Anti-Antipodality**
   (`plaquetteDefectZ4_hypercubeUnwind_le_two_ninths`, `plaquetteDefectZ4_hypercubeUnwind_pi_div_six`,
   `two_ninths_lt_kuhn_antiantipodal_threshold`): for all `θ ∈ [0, π / 3]`, every 4-cube plaquette
   satisfies `plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p ≤ 2 / 9` (attained at `θ = π / 6`, with
   total 24-plaquette internal 4-cube action `16 / 3 < 12 * π² / 11`), and `2 / 9 < 1 - √2 / 2`,
   proving structurally that 1-step Kuhn 2-face anti-antipodality (`su2_four_plaquette_re_gt_neg_one`)
   does not prevent continuous hypercube topological unwinding once `δ_max ≥ 2 / 9`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. Unit-Quaternion Constructor `quatToSUN2` in `SUN 2` -/

/-- Explicit `2 × 2` complex matrix `[[w + i x, y + i z], [-y + i z, w - i x]]` for `(w, x, y, z) ∈ ℝ⁴`. -/
noncomputable def quatMatOfReal4 (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w : ℂ) + Complex.I * (x : ℂ), (y : ℂ) + Complex.I * (z : ℂ);
    -(y : ℂ) + Complex.I * (z : ℂ), (w : ℂ) - Complex.I * (x : ℂ)]

theorem quatMatOfReal4_conjTranspose (w x y z : ℝ) :
    (quatMatOfReal4 w x y z)ᴴ = quatMatOfReal4 w (-x) (-y) (-z) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [quatMatOfReal4, Matrix.conjTranspose_apply]

theorem quatMatOfReal4_mem_SUN2 {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    quatMatOfReal4 w x y z ∈ SUN 2 := by
  have hc : (w : ℂ) ^ 2 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 = 1 := by
    exact_mod_cast h
  rw [SUN, Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    change quatMatOfReal4 w x y z * (quatMatOfReal4 w x y z)ᴴ = 1
    rw [quatMatOfReal4_conjTranspose]
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [quatMatOfReal4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Complex.ofReal_neg]
      calc ((w : ℂ) + Complex.I * x) * ((w : ℂ) + Complex.I * (-(x : ℂ))) +
              ((y : ℂ) + Complex.I * z) * (-(-(y : ℂ)) + Complex.I * (-(z : ℂ)))
          = ((w : ℂ) ^ 2 - Complex.I ^ 2 * (x : ℂ) ^ 2) +
              ((y : ℂ) ^ 2 - Complex.I ^ 2 * (z : ℂ) ^ 2) := by ring
        _ = (w : ℂ) ^ 2 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = 1 := hc
    · simp only [quatMatOfReal4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
      rw [h1]; ring
    · simp only [quatMatOfReal4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
      rw [h1]; ring
    · simp only [quatMatOfReal4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Complex.ofReal_neg]
      calc (-(y : ℂ) + Complex.I * z) * (-(y : ℂ) + Complex.I * (-(z : ℂ))) +
              ((w : ℂ) - Complex.I * x) * ((w : ℂ) - Complex.I * (-(x : ℂ)))
          = ((y : ℂ) ^ 2 - Complex.I ^ 2 * (z : ℂ) ^ 2) +
              ((w : ℂ) ^ 2 - Complex.I ^ 2 * (x : ℂ) ^ 2) := by ring
        _ = (w : ℂ) ^ 2 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = 1 := hc
  · unfold quatMatOfReal4
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ((w : ℂ) + Complex.I * x) * ((w : ℂ) - Complex.I * x) -
            ((y : ℂ) + Complex.I * z) * (-(y : ℂ) + Complex.I * z)
        = ((w : ℂ) ^ 2 - Complex.I ^ 2 * (x : ℂ) ^ 2) +
            ((y : ℂ) ^ 2 - Complex.I ^ 2 * (z : ℂ) ^ 2) := by ring
      _ = (w : ℂ) ^ 2 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
          rw [Complex.I_sq]; ring
      _ = 1 := hc

/-- Unit quaternion `(w, x, y, z) ∈ S³` packaged as an element of `SUN 2`. -/
noncomputable def quatToSUN2 (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) : SUN 2 :=
  ⟨quatMatOfReal4 w x y z, quatMatOfReal4_mem_SUN2 h⟩

@[simp] theorem su2Re_quatToSUN2 {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    su2Re (quatToSUN2 w x y z h) = w := by
  rw [su2Re_eq_entry]; simp [quatToSUN2, quatMatOfReal4]

@[simp] theorem su2Im_zero_quatToSUN2 {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    su2Im 0 (quatToSUN2 w x y z h) = x := by
  rw [su2Im_zero_eq_entry]; simp [quatToSUN2, quatMatOfReal4]

@[simp] theorem su2Im_one_quatToSUN2 {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    su2Im 1 (quatToSUN2 w x y z h) = y := by
  rw [su2Im_one_eq_entry]; simp [quatToSUN2, quatMatOfReal4]

@[simp] theorem su2Im_two_quatToSUN2 {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    su2Im 2 (quatToSUN2 w x y z h) = z := by
  rw [su2Im_two_eq_entry]; simp [quatToSUN2, quatMatOfReal4]

theorem quatToSUN2_inv {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (quatToSUN2 w x y z h)⁻¹ =
      quatToSUN2 w (-x) (-y) (-z) (by linear_combination h) := by
  ext i j
  change ((quatMatOfReal4 w x y z)ᴴ) i j = quatMatOfReal4 w (-x) (-y) (-z) i j
  rw [quatMatOfReal4_conjTranspose]

theorem quatMatOfReal4_mul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ) :
    quatMatOfReal4 w₁ x₁ y₁ z₁ * quatMatOfReal4 w₂ x₂ y₂ z₂ =
      quatMatOfReal4
        (w₁ * w₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂)
        (w₁ * x₂ + x₁ * w₂ + y₁ * z₂ - z₁ * y₂)
        (w₁ * y₂ - x₁ * z₂ + y₁ * w₂ + z₁ * x₂)
        (w₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * w₂) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [quatMatOfReal4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem su2_eq_of_re_im_eq {A B : SUN 2}
    (hre : su2Re A = su2Re B)
    (h0 : su2Im 0 A = su2Im 0 B) (h1 : su2Im 1 A = su2Im 1 B) (h2 : su2Im 2 A = su2Im 2 B) :
    A = B := by
  rw [su2Re_eq_entry, su2Re_eq_entry] at hre
  rw [su2Im_zero_eq_entry, su2Im_zero_eq_entry] at h0
  rw [su2Im_one_eq_entry, su2Im_one_eq_entry] at h1
  rw [su2Im_two_eq_entry, su2Im_two_eq_entry] at h2
  have h00 : A.1 0 0 = B.1 0 0 := Complex.ext hre h0
  have h01 : A.1 0 1 = B.1 0 1 := Complex.ext h1 h2
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · change A.1 1 0 = B.1 1 0
    rw [su2_entry_one_zero A, su2_entry_one_zero B, h01]
  · change A.1 1 1 = B.1 1 1
    rw [su2_entry_one_one A, su2_entry_one_one B, h00]

/-! ### 2. Centered Radial Winding-1 Pure-Gauge Frame Around `c = (1/2, 1/2, 1/2, 1/2)` -/

/-- Squared Euclidean distance `∑_{k=0}^3 (x_k - 1/2)²` from lattice site `x ∈ ℤ⁴` to the
4-cube center `(1/2, 1/2, 1/2, 1/2) ∉ ℤ⁴`. -/
noncomputable def halfCenterNormSq (x : SiteZ4) : ℝ :=
  ∑ k : Fin 4, ((x k : ℝ) - 1 / 2) ^ 2

theorem one_le_halfCenterNormSq (x : SiteZ4) : 1 ≤ halfCenterNormSq x := by
  have hk : ∀ k : Fin 4, (1 / 4 : ℝ) ≤ ((x k : ℝ) - 1 / 2) ^ 2 := fun k => by
    have hodd : (1 : ℤ) ≤ (2 * x k - 1) ^ 2 := by
      have hne : 2 * x k - 1 ≠ 0 := by omega
      have hpos : (0 : ℤ) < (2 * x k - 1) ^ 2 := sq_pos_of_ne_zero hne
      omega
    have hr : (1 : ℝ) ≤ ((2 * x k - 1 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hodd
    push_cast at hr
    have hid : ((x k : ℝ) - 1 / 2) ^ 2 = (2 * (x k : ℝ) - 1) ^ 2 / 4 := by ring
    linarith
  unfold halfCenterNormSq
  calc (1 : ℝ) = ∑ _k : Fin 4, (1 / 4 : ℝ) := by simp
    _ ≤ ∑ k : Fin 4, ((x k : ℝ) - 1 / 2) ^ 2 := Finset.sum_le_sum fun k _ => hk k

/-- Centered radial winding-1 unit-quaternion frame `(x - c) / ‖x - c‖ ∈ SU(2)` defined smoothly
at **every** site `x ∈ ℤ⁴` without singularity. -/
noncomputable def radialCenterSUN2 (x : SiteZ4) : SUN 2 :=
  let r := Real.sqrt (halfCenterNormSq x)
  quatToSUN2 (((x 0 : ℝ) - 1 / 2) / r) (((x 1 : ℝ) - 1 / 2) / r)
    (((x 2 : ℝ) - 1 / 2) / r) (((x 3 : ℝ) - 1 / 2) / r) (by
      have hr2 : r ^ 2 = halfCenterNormSq x :=
        Real.sq_sqrt (le_trans zero_le_one (one_le_halfCenterNormSq x))
      have hne : halfCenterNormSq x ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_halfCenterNormSq x))
      simp only [div_pow]
      rw [← add_div, ← add_div, ← add_div, hr2]
      have hsum : ((x 0 : ℝ) - 1 / 2) ^ 2 + ((x 1 : ℝ) - 1 / 2) ^ 2 +
          ((x 2 : ℝ) - 1 / 2) ^ 2 + ((x 3 : ℝ) - 1 / 2) ^ 2 = halfCenterNormSq x := by
        unfold halfCenterNormSq; rw [Fin.sum_univ_four]
      rw [hsum]
      exact div_self hne)

/-- Globally pure-gauge `SU(2)` configuration `U(x, μ) = g(x)⁻¹ g(x + e_μ)` on `ℤ⁴` carrying
degree-1 radial winding asymptotics at infinity. -/
noncomputable def radialCenterPureGaugeZ4 : LinkField (SUN 2) :=
  gaugeTransformZ4 (fun x => (radialCenterSUN2 x)⁻¹) (fun _ => 1)

theorem isPureGaugeZ4_radialCenterPureGaugeZ4 : IsPureGaugeZ4 radialCenterPureGaugeZ4 :=
  ⟨fun x => (radialCenterSUN2 x)⁻¹, rfl⟩

/-! ### 3. Exact Hurwitz 4-Cube Edge Signs and Geodesic Unwinding Family `hypercubeUnwindLinkZ4` -/

/-- Sign `±1` corresponding to boolean corner bit `b` (`false ↦ -1`, `true ↦ +1`). -/
def bitPM (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem bitPM_sq (b : Bool) : bitPM b ^ 2 = 1 := by
  cases b <;> simp [bitPM]

/-- Exact unit-quaternion imaginary direction signs `(ε₁, ε₂, ε₃) ∈ {±1}³` of the Hurwitz
edge `g(v)⁻¹ g(v + e_μ)` along axis `μ` from corner `v` (`v μ = false`) of `[0, 1]⁴`. -/
def hurwitzEdgeSigns (v : Fin 4 → Bool) (μ : Fin 4) : ℝ × ℝ × ℝ :=
  match μ with
  | 0 => (-bitPM (v 1), -bitPM (v 2), -bitPM (v 3))
  | 1 => (bitPM (v 0), -bitPM (v 3), bitPM (v 2))
  | 2 => (bitPM (v 3), bitPM (v 0), -bitPM (v 1))
  | 3 => (-bitPM (v 2), bitPM (v 1), bitPM (v 0))

theorem hurwitzEdgeSigns_normSq (v : Fin 4 → Bool) (μ : Fin 4) :
    let e := hurwitzEdgeSigns v μ
    e.1 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2 = 3 := by
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl | rfl <;>
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;>
    simp [hurwitzEdgeSigns, bitPM] <;> norm_num

/-- Single-edge `SU(2)` geodesic rotation `cos θ + (sin θ / √3) (ε₁ i + ε₂ j + ε₃ k)` on `[0, 1]⁴`. -/
noncomputable def hurwitzEdgeSUN2 (v : Fin 4 → Bool) (μ : Fin 4) (θ : ℝ) : SUN 2 :=
  let c := Real.cos θ
  let s := Real.sin θ / Real.sqrt 3
  let e := hurwitzEdgeSigns v μ
  quatToSUN2 c (s * e.1) (s * e.2.1) (s * e.2.2) (by
    have he := hurwitzEdgeSigns_normSq v μ
    dsimp only at he
    have hs2 : s ^ 2 * 3 = Real.sin θ ^ 2 := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    calc c ^ 2 + (s * e.1) ^ 2 + (s * e.2.1) ^ 2 + (s * e.2.2) ^ 2
        = c ^ 2 + s ^ 2 * (e.1 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2) := by ring
      _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by rw [he, hs2]
      _ = 1 := Real.cos_sq_add_sin_sq θ)

/-- Decides whether lattice site `x ∈ ℤ⁴` is a corner of `[0, 1]⁴` with `x μ = 0`, returning
its boolean corner coordinates when so. -/
def cubeEdgeCornerOpt (x : SiteZ4) (μ : Fin 4) : Option (Fin 4 → Bool) :=
  if (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧
     (x 2 = 0 ∨ x 2 = 1) ∧ (x 3 = 0 ∨ x 3 = 1) ∧ x μ = 0 then
    some (fun k => decide (x k = 1))
  else
    none

private theorem cubeEdgeCornerOpt_cornerSiteEquiv (u : Fin 4 → Bool) (α : Fin 4)
    (huα : u α = false) :
    cubeEdgeCornerOpt (cornerSiteEquiv u originSiteZ4) α = some u := by
  unfold cubeEdgeCornerOpt
  have hbit : ∀ k : Fin 4, cornerSiteEquiv u originSiteZ4 k = if u k then 1 else 0 := fun k => by
    dsimp [cornerSiteEquiv, originSiteZ4]; cases u k <;> simp
  have h0 : cornerSiteEquiv u originSiteZ4 0 = 0 ∨ cornerSiteEquiv u originSiteZ4 0 = 1 := by
    rw [hbit 0]; cases u 0 <;> simp
  have h1 : cornerSiteEquiv u originSiteZ4 1 = 0 ∨ cornerSiteEquiv u originSiteZ4 1 = 1 := by
    rw [hbit 1]; cases u 1 <;> simp
  have h2 : cornerSiteEquiv u originSiteZ4 2 = 0 ∨ cornerSiteEquiv u originSiteZ4 2 = 1 := by
    rw [hbit 2]; cases u 2 <;> simp
  have h3 : cornerSiteEquiv u originSiteZ4 3 = 0 ∨ cornerSiteEquiv u originSiteZ4 3 = 1 := by
    rw [hbit 3]; cases u 3 <;> simp
  have hα0 : cornerSiteEquiv u originSiteZ4 α = 0 := by rw [hbit α, huα]; simp
  split_ifs with hcond
  · congr 1; ext k; rw [hbit k]; cases u k <;> simp
  · exfalso; exact hcond ⟨h0, h1, h2, h3, hα0⟩

private def updCornerTrue (v : Fin 4 → Bool) (μ : Fin 4) : Fin 4 → Bool :=
  fun k => if k = μ then true else v k

private theorem function_update_true_eq (v : Fin 4 → Bool) (μ : Fin 4) :
    Function.update v μ true = updCornerTrue v μ := by
  ext k
  by_cases hk : k = μ
  · subst hk; simp [updCornerTrue]
  · simp [updCornerTrue, hk]

/-- Geodesic hypercube unwinding link field on `ℤ⁴` (`θ ∈ [0, π / 3]`): equals `hurwitzEdgeSUN2 v μ θ`
on the 32 edges of `[0, 1]⁴` and `1` outside `[0, 1]⁴`. -/
noncomputable def hypercubeUnwindLinkZ4 (θ : ℝ) : LinkField (SUN 2) :=
  fun e =>
    match cubeEdgeCornerOpt e.1 e.2 with
    | some v => hurwitzEdgeSUN2 v e.2 θ
    | none => 1

theorem hypercubeUnwindLinkZ4_zero :
    hypercubeUnwindLinkZ4 0 = fun _ => 1 := by
  funext ⟨x, μ⟩
  unfold hypercubeUnwindLinkZ4
  cases cubeEdgeCornerOpt x μ with
  | none => rfl
  | some v =>
      have h1_re : su2Re (1 : SUN 2) = 1 := by rw [su2Re_eq_entry]; rfl
      have h1_0 : su2Im 0 (1 : SUN 2) = 0 := by rw [su2Im_zero_eq_entry]; rfl
      have h1_1 : su2Im 1 (1 : SUN 2) = 0 := by rw [su2Im_one_eq_entry]; rfl
      have h1_2 : su2Im 2 (1 : SUN 2) = 0 := by rw [su2Im_two_eq_entry]; rfl
      apply su2_eq_of_re_im_eq <;> simp [hurwitzEdgeSUN2, h1_re, h1_0, h1_1, h1_2]

/-- On every one of the 32 edges of `[0, 1]⁴`, `hypercubeUnwindLinkZ4 (π / 3)` coincides
identically with the globally pure-gauge winding-1 configuration `radialCenterPureGaugeZ4`. -/
theorem hypercubeUnwindLinkZ4_pi_div_three_eq_radial (v : Fin 4 → Bool) (μ : Fin 4)
    (hvμ : v μ = false) :
    hypercubeUnwindLinkZ4 (Real.pi / 3) (cornerSiteEquiv v originSiteZ4, μ) =
      radialCenterPureGaugeZ4 (cornerSiteEquiv v originSiteZ4, μ) := by
  let x := cornerSiteEquiv v originSiteZ4
  have hbit : ∀ k : Fin 4, x k = if v k then 1 else 0 := fun k => by
    dsimp [x, cornerSiteEquiv, originSiteZ4]; cases v k <;> simp
  have hopt : cubeEdgeCornerOpt x μ = some v := cubeEdgeCornerOpt_cornerSiteEquiv v μ hvμ
  have hnorm_corner : ∀ u : Fin 4 → Bool,
      halfCenterNormSq (cornerSiteEquiv u originSiteZ4) = 1 := fun u => by
    unfold halfCenterNormSq
    rw [Fin.sum_univ_four]
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
      simp [cornerSiteEquiv, originSiteZ4, h0, h1, h2, h3] <;> norm_num
  have hshift_eq : shiftSiteZ4 x μ = cornerSiteEquiv (Function.update v μ true) originSiteZ4 := by
    ext k
    by_cases hk : k = μ
    · subst hk; simp [shiftSiteZ4, hbit, hvμ, cornerSiteEquiv, originSiteZ4]
    · simp [shiftSiteZ4, Function.update_of_ne hk, hbit, cornerSiteEquiv, originSiteZ4]
  have hr_x : Real.sqrt (halfCenterNormSq x) = 1 := by
    dsimp [x]; rw [hnorm_corner v, Real.sqrt_one]
  have hr_y : Real.sqrt (halfCenterNormSq (shiftSiteZ4 x μ)) = 1 := by
    rw [hshift_eq, hnorm_corner, Real.sqrt_one]
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin (Real.pi / 3) / Real.sqrt 3 = 1 / 2 := by
    rw [Real.sin_pi_div_three]
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
  change (match cubeEdgeCornerOpt x μ with | some u => hurwitzEdgeSUN2 u μ (Real.pi / 3) | none => 1) =
    (radialCenterSUN2 x)⁻¹ * 1 * (radialCenterSUN2 (shiftSiteZ4 x μ))⁻¹⁻¹
  rw [hopt, mul_one, inv_inv]
  apply Subtype.ext
  have hlhs_mat : (hurwitzEdgeSUN2 v μ (Real.pi / 3)).1 =
      quatMatOfReal4 (1 / 2) ((1 / 2) * (hurwitzEdgeSigns v μ).1)
        ((1 / 2) * (hurwitzEdgeSigns v μ).2.1) ((1 / 2) * (hurwitzEdgeSigns v μ).2.2) := by
    change quatMatOfReal4 (Real.cos (Real.pi / 3))
      ((Real.sin (Real.pi / 3) / Real.sqrt 3) * (hurwitzEdgeSigns v μ).1)
      ((Real.sin (Real.pi / 3) / Real.sqrt 3) * (hurwitzEdgeSigns v μ).2.1)
      ((Real.sin (Real.pi / 3) / Real.sqrt 3) * (hurwitzEdgeSigns v μ).2.2) = _
    rw [hcos, hsin]
  have hrhs_mat1 : ((radialCenterSUN2 x)⁻¹).1 =
      quatMatOfReal4 ((x 0 : ℝ) - 1 / 2) (-((x 1 : ℝ) - 1 / 2))
        (-((x 2 : ℝ) - 1 / 2)) (-((x 3 : ℝ) - 1 / 2)) := by
    change (quatMatOfReal4 (((x 0 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq x))
      (((x 1 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq x))
      (((x 2 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq x))
      (((x 3 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq x)))ᴴ = _
    rw [hr_x, div_one, div_one, div_one, div_one, quatMatOfReal4_conjTranspose]
  have hrhs_mat2 : (radialCenterSUN2 (shiftSiteZ4 x μ)).1 =
      quatMatOfReal4 ((shiftSiteZ4 x μ 0 : ℝ) - 1 / 2) ((shiftSiteZ4 x μ 1 : ℝ) - 1 / 2)
        ((shiftSiteZ4 x μ 2 : ℝ) - 1 / 2) ((shiftSiteZ4 x μ 3 : ℝ) - 1 / 2) := by
    change quatMatOfReal4
      (((shiftSiteZ4 x μ 0 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq (shiftSiteZ4 x μ)))
      (((shiftSiteZ4 x μ 1 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq (shiftSiteZ4 x μ)))
      (((shiftSiteZ4 x μ 2 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq (shiftSiteZ4 x μ)))
      (((shiftSiteZ4 x μ 3 : ℝ) - 1 / 2) / Real.sqrt (halfCenterNormSq (shiftSiteZ4 x μ))) = _
    rw [hr_y, div_one, div_one, div_one, div_one]
  change (hurwitzEdgeSUN2 v μ (Real.pi / 3)).1 =
    ((radialCenterSUN2 x)⁻¹).1 * (radialCenterSUN2 (shiftSiteZ4 x μ)).1
  rw [hlhs_mat, hrhs_mat1, hrhs_mat2, quatMatOfReal4_mul]
  have hsh_bit : ∀ k : Fin 4, shiftSiteZ4 x μ k = if updCornerTrue v μ k then 1 else 0 := fun k => by
    rw [hshift_eq, function_update_true_eq]
    dsimp [cornerSiteEquiv, originSiteZ4]; cases updCornerTrue v μ k <;> simp
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ_cases with rfl | rfl | rfl | rfl <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    (first
      | (simp only [h0, h1, h2, h3] at hvμ; cases hvμ; done)
      | (congr 1 <;>
          simp only [hurwitzEdgeSigns, bitPM, hbit, hsh_bit, updCornerTrue,
            Fin.reduceEq, ↓reduceIte, Bool.false_eq_true, h0, h1, h2, h3] <;>
          norm_num))

/-! ### 4. Exact `8 s² (c - s)²` Chiral Factorization & Sharp `2 / 9` Ceiling Across All 24 Plaquettes -/

/-- Predicate identifying the 24 elementary plaquettes contained in the unit 4-cube `[0, 1]⁴`. -/
def IsUnit4CubePlaquette (p : PlaquetteZ4) : Prop :=
  ∃ v : Fin 4 → Bool,
    p.1.1 = cornerSiteEquiv v originSiteZ4 ∧ v p.1.2.1 = false ∧ v p.1.2.2 = false

private theorem su2Re_mul4_quat {w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ w₃ x₃ y₃ z₃ w₄ x₄ y₄ z₄ : ℝ}
    (h₁ : w₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1)
    (h₂ : w₂ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1)
    (h₃ : w₃ ^ 2 + x₃ ^ 2 + y₃ ^ 2 + z₃ ^ 2 = 1)
    (h₄ : w₄ ^ 2 + x₄ ^ 2 + y₄ ^ 2 + z₄ ^ 2 = 1) :
    su2Re (quatToSUN2 w₁ x₁ y₁ z₁ h₁ * quatToSUN2 w₂ x₂ y₂ z₂ h₂ *
        (quatToSUN2 w₃ x₃ y₃ z₃ h₃)⁻¹ * (quatToSUN2 w₄ x₄ y₄ z₄ h₄)⁻¹) =
      ((w₁ * w₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) * (w₄ * w₃ - x₄ * x₃ - y₄ * y₃ - z₄ * z₃) +
       (w₁ * x₂ + x₁ * w₂ + y₁ * z₂ - z₁ * y₂) * (w₄ * x₃ + x₄ * w₃ + y₄ * z₃ - z₄ * y₃) +
       (w₁ * y₂ - x₁ * z₂ + y₁ * w₂ + z₁ * x₂) * (w₄ * y₃ - x₄ * z₃ + y₄ * w₃ + z₄ * x₃) +
       (w₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * w₂) * (w₄ * z₃ + x₄ * y₃ - y₄ * x₃ + z₄ * w₃)) := by
  have hrev : quatToSUN2 w₁ x₁ y₁ z₁ h₁ * quatToSUN2 w₂ x₂ y₂ z₂ h₂ *
      (quatToSUN2 w₃ x₃ y₃ z₃ h₃)⁻¹ * (quatToSUN2 w₄ x₄ y₄ z₄ h₄)⁻¹ =
      (quatToSUN2 w₁ x₁ y₁ z₁ h₁ * quatToSUN2 w₂ x₂ y₂ z₂ h₂) *
        (quatToSUN2 w₄ x₄ y₄ z₄ h₄ * quatToSUN2 w₃ x₃ y₃ z₃ h₃)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc]
  rw [hrev, su2Re_eq_entry]
  change (((quatMatOfReal4 w₁ x₁ y₁ z₁ * quatMatOfReal4 w₂ x₂ y₂ z₂) *
      (quatMatOfReal4 w₄ x₄ y₄ z₄ * quatMatOfReal4 w₃ x₃ y₃ z₃)ᴴ) 0 0).re = _
  rw [quatMatOfReal4_mul, quatMatOfReal4_mul, quatMatOfReal4_conjTranspose, quatMatOfReal4_mul]
  simp only [quatMatOfReal4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Exact Chiral Algebraic Factorization Across All 24 Elementary Plaquettes of `[0, 1]⁴`**:
For every `θ : ℝ` and every elementary plaquette `p` of `[0, 1]⁴`, setting `c = cos θ` and
`s = sin θ / √3`, `plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p = 8 * s ^ 2 * (c - s) ^ 2`. -/
theorem plaquetteDefectZ4_hypercubeUnwind_eq (θ : ℝ) {p : PlaquetteZ4}
    (hp : IsUnit4CubePlaquette p) :
    let c := Real.cos θ
    let s := Real.sin θ / Real.sqrt 3
    plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p = 8 * s ^ 2 * (c - s) ^ 2 := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hp with ⟨v, hx_eq, hvμ, hvν⟩
  dsimp only at hx_eq hvμ hvν ⊢
  subst hx_eq
  have hne : μ ≠ ν := ne_of_lt hlt
  have hsh_μ : shiftSiteZ4 (cornerSiteEquiv v originSiteZ4) μ =
      cornerSiteEquiv (Function.update v μ true) originSiteZ4 := by
    ext k
    by_cases hk : k = μ
    · subst hk; simp [shiftSiteZ4, hvμ, cornerSiteEquiv, originSiteZ4]
    · simp [shiftSiteZ4, Function.update_of_ne hk, cornerSiteEquiv, originSiteZ4]
  have hsh_ν : shiftSiteZ4 (cornerSiteEquiv v originSiteZ4) ν =
      cornerSiteEquiv (Function.update v ν true) originSiteZ4 := by
    ext k
    by_cases hk : k = ν
    · subst hk; simp [shiftSiteZ4, hvν, cornerSiteEquiv, originSiteZ4]
    · simp [shiftSiteZ4, Function.update_of_ne hk, cornerSiteEquiv, originSiteZ4]
  rw [plaquetteDefectZ4_su2_eq]
  unfold plaquetteHolonomyZ4
  dsimp only
  rw [hsh_μ, hsh_ν]
  have hu1 : hypercubeUnwindLinkZ4 θ (cornerSiteEquiv v originSiteZ4, μ) =
      hurwitzEdgeSUN2 v μ θ := by
    unfold hypercubeUnwindLinkZ4; rw [cubeEdgeCornerOpt_cornerSiteEquiv v μ hvμ]
  have hu2 : hypercubeUnwindLinkZ4 θ (cornerSiteEquiv (Function.update v μ true) originSiteZ4, ν) =
      hurwitzEdgeSUN2 (Function.update v μ true) ν θ := by
    unfold hypercubeUnwindLinkZ4
    rw [cubeEdgeCornerOpt_cornerSiteEquiv _ ν (by rw [Function.update_of_ne hne.symm]; exact hvν)]
  have hu3 : hypercubeUnwindLinkZ4 θ (cornerSiteEquiv (Function.update v ν true) originSiteZ4, μ) =
      hurwitzEdgeSUN2 (Function.update v ν true) μ θ := by
    unfold hypercubeUnwindLinkZ4
    rw [cubeEdgeCornerOpt_cornerSiteEquiv _ μ (by rw [Function.update_of_ne hne]; exact hvμ)]
  have hu4 : hypercubeUnwindLinkZ4 θ (cornerSiteEquiv v originSiteZ4, ν) =
      hurwitzEdgeSUN2 v ν θ := by
    unfold hypercubeUnwindLinkZ4; rw [cubeEdgeCornerOpt_cornerSiteEquiv v ν hvν]
  rw [hu1, hu2, hu3, hu4, function_update_true_eq v μ, function_update_true_eq v ν]
  unfold hurwitzEdgeSUN2
  rw [su2Re_mul4_quat]
  have hcs : Real.cos θ ^ 2 + 3 * (Real.sin θ / Real.sqrt 3) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [Real.cos_sq_add_sin_sq θ]
  have h1_eq : (1 : ℝ) = (Real.cos θ ^ 2 + 3 * (Real.sin θ / Real.sqrt 3) ^ 2) ^ 2 := by
    rw [hcs]; norm_num
  have hlt' : μ < ν := hlt
  have hpair : (μ = 0 ∧ ν = 1) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 0 ∧ ν = 3) ∨
      (μ = 1 ∧ ν = 2) ∨ (μ = 1 ∧ ν = 3) ∨ (μ = 2 ∧ ν = 3) := by
    revert hlt'; fin_cases μ <;> fin_cases ν <;> decide
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    (first
      | (simp only [h0, h1, h2] at hvμ; cases hvμ; done)
      | (simp only [h1, h2, h3] at hvν; cases hvν; done)
      | (simp only [hurwitzEdgeSigns, bitPM, updCornerTrue, Fin.reduceEq, ↓reduceIte,
          Bool.false_eq_true, h0, h1, h2, h3];
         linear_combination h1_eq))

/-- At the midpoint `θ = π / 6`, every one of the 24 plaquettes of `[0, 1]⁴` attains exact
plaquette defect `2 / 9` (total internal 24-plaquette 4-cube defect `24 * (2 / 9) = 16 / 3`). -/
theorem plaquetteDefectZ4_hypercubeUnwind_pi_div_six {p : PlaquetteZ4}
    (hp : IsUnit4CubePlaquette p) :
    plaquetteDefectZ4 (hypercubeUnwindLinkZ4 (Real.pi / 6)) p = 2 / 9 := by
  rw [plaquetteDefectZ4_hypercubeUnwind_eq (Real.pi / 6) hp]
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : Real.sqrt 3 / 2 - (1 / 2 : ℝ) / Real.sqrt 3 = 1 / Real.sqrt 3 := by
    field_simp [hrt3_ne]
    nlinarith [hrt3_sq]
  rw [hdiff]
  field_simp [hrt3_ne]
  nlinarith [hrt3_sq]

/-- **Sharp `2 / 9` Plaquette-Defect Ceiling Along Hypercube Topological Unwinding**:
For every `θ ∈ [0, π / 3]` and every elementary plaquette `p` of `[0, 1]⁴`,
`plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p ≤ 2 / 9`. -/
theorem plaquetteDefectZ4_hypercubeUnwind_le_two_ninths {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) {p : PlaquetteZ4}
    (hp : IsUnit4CubePlaquette p) :
    plaquetteDefectZ4 (hypercubeUnwindLinkZ4 θ) p ≤ 2 / 9 := by
  rw [plaquetteDefectZ4_hypercubeUnwind_eq θ hp]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hrt3_pos
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (le_trans hθ.2 (by linarith [Real.pi_pos]))
  have hdiff_nn : 0 ≤ Real.sqrt 3 * Real.cos θ - Real.sin θ := by
    have hsub : Real.sin (Real.pi / 3 - θ) = (Real.sqrt 3 * Real.cos θ - Real.sin θ) / 2 := by
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    have hs_nn : 0 ≤ Real.sin (Real.pi / 3 - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
        (by linarith [hθ.1, Real.pi_pos])
    linarith
  have hprod_id : Real.sin θ * (Real.sqrt 3 * Real.cos θ - Real.sin θ) =
      Real.cos (2 * θ - Real.pi / 3) - 1 / 2 := by
    have hc1 : Real.cos (2 * θ - Real.pi / 3) =
        Real.cos (θ - (Real.pi / 3 - θ)) := by congr 1; ring
    have hc2 : (1 / 2 : ℝ) = Real.cos (θ + (Real.pi / 3 - θ)) := by
      rw [show θ + (Real.pi / 3 - θ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [hc1, hc2, Real.cos_sub, Real.cos_add]
    have hs_sub : Real.sin (Real.pi / 3 - θ) = (Real.sqrt 3 * Real.cos θ - Real.sin θ) / 2 := by
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    rw [hs_sub]; ring
  have hprod_le : Real.sin θ * (Real.sqrt 3 * Real.cos θ - Real.sin θ) ≤ 1 / 2 := by
    rw [hprod_id]; linarith [Real.cos_le_one (2 * θ - Real.pi / 3)]
  have hprod_nn : 0 ≤ Real.sin θ * (Real.sqrt 3 * Real.cos θ - Real.sin θ) :=
    mul_nonneg hsin_nn hdiff_nn
  have hsq_le : (Real.sin θ * (Real.sqrt 3 * Real.cos θ - Real.sin θ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hprod_nn hprod_le 2
  have hrt3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hrt3_sq]; norm_num
  have halg : 8 * (Real.sin θ / Real.sqrt 3) ^ 2 * (Real.cos θ - Real.sin θ / Real.sqrt 3) ^ 2 =
      (8 / 9 : ℝ) * (Real.sin θ * (Real.sqrt 3 * Real.cos θ - Real.sin θ)) ^ 2 := by
    field_simp [hrt3_ne]
    rw [hrt3_4]; ring
  rw [halg]
  linarith

/-- **Structural Separation Between the `2 / 9` Hypercube Topological Unwinding Barrier and the
`1 - √2 / 2` Kuhn 2-Face Anti-Antipodality Threshold**:
`2 / 9 < 1 - √2 / 2` (`0.2222… < 0.29289…`), and the total internal 24-plaquette 4-cube defect
at the barrier peak satisfies `24 * (2 / 9) = 16 / 3 < 12 * π² / 11`. -/
theorem two_ninths_lt_kuhn_antiantipodal_threshold :
    (2 / 9 : ℝ) < 1 - Real.sqrt 2 / 2 ∧
      (24 : ℝ) * (2 / 9 : ℝ) < 12 * Real.pi ^ 2 / 11 := by
  constructor
  · have hrt2_lt : Real.sqrt 2 < 14 / 9 := by
      have hsq : (2 : ℝ) < (14 / 9 : ℝ) ^ 2 := by norm_num
      have h := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at h
    linarith
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    linarith

end TruthMines.Results.YangMills4DStationaryGap
