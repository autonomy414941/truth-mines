module

public import TruthMines.Results.UnitDistanceDensity2D.BesselKernels
public import TruthMines.Results.UnitDistanceDensity2D.Periodization

/-!
# Planar `O(2)` Isometry Extension and `O(2) ⋉ 𝕋²` Congruence Moment Invariance

This module proves:
1. **`exists_planar_isometry_of_sqDist_eq`**: Any two finite indexed planar point configurations
   `p, q : Fin k → Space2` with equal pairwise squared distances (`‖p a - p b‖ ^ 2 = ‖q a - q b‖ ^ 2`
   for all `a, b`) differ by a global planar Euclidean isometry
   `q a = orthoMap σ₀ θ₀ (p a) + v₀` (`σ₀ : Bool`, `θ₀ : ℝ`, `v₀ : Space2`), including
   orientation-reversing reflections.
2. **`o2TorusExpectation_congruent_eq`**: Under uniform placement `(σ, θ, u) ∈ O(2) ⋉ 𝕋²`, any two
   congruent finite point configurations `p, q : Fin k → Space2` have identical joint membership
   moments in any measurable torus subset `S ⊆ UnitAddTorus (Fin 2)`. This machine-checks
   Proposition 3 of Ambrus, Csiszárik, Matolcsi, Varga, and Zsámboki (*Math. Program.* 207, 2024)
   in full generality.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

open MeasureTheory Set Filter Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

@[simp]
theorem orthoMap_false_zero (v : Space2) : orthoMap false 0 v = v := by
  ext i
  fin_cases i <;> simp [orthoMap, mk2]

theorem inner_orthoMap (σ : Bool) (θ : ℝ) (u v : Space2) :
    inner ℝ (orthoMap σ θ u) (orthoMap σ θ v) = inner ℝ u v := by
  rw [inner_eq_two, inner_eq_two]
  dsimp only [orthoMap]
  simp only [mk2_apply_zero, mk2_apply_one]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hs2 := signOfBool_sq σ
  calc (u 0 * Real.cos θ - signOfBool σ * u 1 * Real.sin θ) *
          (v 0 * Real.cos θ - signOfBool σ * v 1 * Real.sin θ) +
        (u 0 * Real.sin θ + signOfBool σ * u 1 * Real.cos θ) *
          (v 0 * Real.sin θ + signOfBool σ * v 1 * Real.cos θ)
    _ = (u 0 * v 0 + signOfBool σ ^ 2 * (u 1 * v 1)) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = u 0 * v 0 + u 1 * v 1 := by rw [hcs, hs2]; ring

/-- Rotating any nonzero vector `v : Space2` by `-arg(v₀ + i v₁)` aligns it with `(‖v‖, 0)`. -/
theorem exists_rot_to_pos_x (v : Space2) (hv : 0 < ‖v‖) :
    ∃ α : ℝ, orthoMap false (-α) v = mk2 ‖v‖ 0 := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_sq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, norm_sq_eq_two]
    ring
  have hz_norm : ‖z‖ = ‖v‖ := by
    nlinarith [norm_nonneg z, hv, hz_sq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    linarith
  let α : ℝ := Complex.arg z
  have hcos : v 0 = ‖v‖ * Real.cos α := by
    have hc := Complex.cos_arg hz_ne
    dsimp only [α, z] at hc ⊢
    rw [hz_norm] at hc
    field_simp [hv.ne'] at hc
    linarith
  have hsin : v 1 = ‖v‖ * Real.sin α := by
    have hs := Complex.sin_arg z
    dsimp only [α, z] at hs ⊢
    rw [hz_norm] at hs
    field_simp [hv.ne'] at hs
    linarith
  refine ⟨α, ?_⟩
  unfold orthoMap
  simp only [signOfBool_false, one_mul, Real.cos_neg, Real.sin_neg]
  congr 1
  · rw [hcos, hsin]
    have hcs := Real.sin_sq_add_cos_sq α
    calc ‖v‖ * Real.cos α * Real.cos α - ‖v‖ * Real.sin α * -Real.sin α
      _ = ‖v‖ * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      _ = ‖v‖ := by rw [hcs, mul_one]
  · rw [hcos, hsin]
    ring

/-- **Planar Finite Isometry Extension Theorem**:
If `p, q : Fin k → Space2` have identical pairwise squared Euclidean distances, then there is an
`O(2)` orthogonal map `orthoMap σ₀ θ₀` and a translation `v₀ : Space2` sending `p a` to `q a` for
every `a : Fin k`. -/
theorem exists_planar_isometry_of_sqDist_eq {k : ℕ} (p q : Fin k → Space2)
    (hd : ∀ a b : Fin k, ‖p a - p b‖ ^ 2 = ‖q a - q b‖ ^ 2) :
    ∃ (σ₀ : Bool) (θ₀ : ℝ) (v₀ : Space2), ∀ a : Fin k, q a = orthoMap σ₀ θ₀ (p a) + v₀ := by
  cases k with
  | zero =>
    exact ⟨false, 0, 0, fun a => Fin.elim0 a⟩
  | succ m =>
    let x : Fin (m + 1) → Space2 := fun a => p a - p 0
    let y : Fin (m + 1) → Space2 := fun a => q a - q 0
    have hnorm_sq : ∀ a : Fin (m + 1), ‖x a‖ ^ 2 = ‖y a‖ ^ 2 := fun a => hd a 0
    have hdiff_sq : ∀ a b : Fin (m + 1), ‖x a - x b‖ ^ 2 = ‖y a - y b‖ ^ 2 := by
      intro a b
      have hx : x a - x b = p a - p b := by dsimp only [x]; abel
      have hy : y a - y b = q a - q b := by dsimp only [y]; abel
      rw [hx, hy, hd a b]
    have hinner_eq : ∀ a b : Fin (m + 1), inner ℝ (x a) (x b) = inner ℝ (y a) (y b) := by
      intro a b
      have h1 := hnorm_sq a
      have h2 := hnorm_sq b
      have h3 := hdiff_sq a b
      rw [norm_sq_eq_two, norm_sq_eq_two] at h1 h2 h3
      rw [inner_eq_two, inner_eq_two]
      simp only [PiLp.sub_apply] at h3
      linarith
    suffices hortho : ∃ (σ₀ : Bool) (θ₀ : ℝ), ∀ a : Fin (m + 1), y a = orthoMap σ₀ θ₀ (x a) by
      rcases hortho with ⟨σ₀, θ₀, hxy⟩
      refine ⟨σ₀, θ₀, q 0 - orthoMap σ₀ θ₀ (p 0), fun a => ?_⟩
      have ha := hxy a
      dsimp only [x, y] at ha
      rw [orthoMap_sub] at ha
      ext i
      have hai := congr_arg (fun v : Space2 => v i) ha
      simp only [PiLp.sub_apply, PiLp.add_apply] at hai ⊢
      linarith
    by_cases h_all_zero : ∀ a : Fin (m + 1), x a = 0
    · refine ⟨false, 0, fun a => ?_⟩
      have hx0 := h_all_zero a
      have hy_sq : ‖y a‖ ^ 2 = 0 := by
        rw [← hnorm_sq a, hx0, norm_zero]
        norm_num
      have hy0 : y a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (y a), hy_sq])
      rw [hx0, hy0, orthoMap_zero]
    · push Not at h_all_zero
      rcases h_all_zero with ⟨a₁, ha₁_ne⟩
      have hr₁_pos : 0 < ‖x a₁‖ := norm_pos_iff.mpr ha₁_ne
      have hy₁_norm : ‖y a₁‖ = ‖x a₁‖ := by
        have hsq := hnorm_sq a₁
        nlinarith [norm_nonneg (y a₁), hr₁_pos, hsq]
      have hy₁_pos : 0 < ‖y a₁‖ := hy₁_norm.symm ▸ hr₁_pos
      rcases exists_rot_to_pos_x (x a₁) hr₁_pos with ⟨α, hα⟩
      rcases exists_rot_to_pos_x (y a₁) hy₁_pos with ⟨β, hβ⟩
      rw [hy₁_norm] at hβ
      let u : Fin (m + 1) → Space2 := fun a => orthoMap false (-α) (x a)
      let w : Fin (m + 1) → Space2 := fun a => orthoMap false (-β) (y a)
      have huw_inner : ∀ a b : Fin (m + 1), inner ℝ (u a) (u b) = inner ℝ (w a) (w b) := by
        intro a b
        dsimp only [u, w]
        rw [inner_orthoMap, inner_orthoMap, hinner_eq a b]
      have hw0_eq : ∀ a : Fin (m + 1), w a 0 = u a 0 := by
        intro a
        have h1 := huw_inner a a₁
        rw [inner_eq_two, inner_eq_two] at h1
        have hu1 : u a₁ = mk2 ‖x a₁‖ 0 := hα
        have hw1 : w a₁ = mk2 ‖x a₁‖ 0 := hβ
        rw [hu1, hw1] at h1
        simp only [mk2_apply_zero, mk2_apply_one, mul_zero, add_zero] at h1
        exact mul_right_cancel₀ hr₁_pos.ne' h1.symm
      have hw1_sq : ∀ a : Fin (m + 1), w a 1 ^ 2 = u a 1 ^ 2 := by
        intro a
        have h1 := huw_inner a a
        rw [inner_eq_two, inner_eq_two, hw0_eq a] at h1
        nlinarith
      have hex_sign : ∃ σ₀ : Bool, ∀ a : Fin (m + 1), w a = orthoMap σ₀ 0 (u a) := by
        by_cases h_collinear : ∀ a : Fin (m + 1), u a 1 = 0
        · refine ⟨false, fun a => ?_⟩
          have hu1_0 := h_collinear a
          have hw1_0 : w a 1 = 0 := by
            have hsq := hw1_sq a
            rw [hu1_0] at hsq
            nlinarith
          ext i
          fin_cases i
          · simp [orthoMap, mk2, hw0_eq a]
          · simp [orthoMap, mk2, hu1_0, hw1_0]
        · push Not at h_collinear
          rcases h_collinear with ⟨a₂, ha₂_ne⟩
          have h_or : w a₂ 1 = u a₂ 1 ∨ w a₂ 1 = -u a₂ 1 :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (hw1_sq a₂)
          let σ₀ : Bool := if w a₂ 1 = u a₂ 1 then false else true
          have hs₂ : w a₂ 1 = signOfBool σ₀ * u a₂ 1 := by
            by_cases hw : w a₂ 1 = u a₂ 1
            · simp [σ₀, hw, signOfBool]
            · have hneg : w a₂ 1 = -u a₂ 1 := h_or.resolve_left hw
              have hσ : σ₀ = true := by simp [σ₀, hw]
              rw [hσ, signOfBool_true, neg_one_mul]
              exact hneg
          refine ⟨σ₀, fun a => ?_⟩
          have h1 := huw_inner a a₂
          rw [inner_eq_two, inner_eq_two, hw0_eq a, hw0_eq a₂, hs₂] at h1
          have hw1_eq : w a 1 = signOfBool σ₀ * u a 1 := by
            have hcancel : u a 1 * u a₂ 1 = (w a 1 * signOfBool σ₀) * u a₂ 1 := by linarith
            have hmul := mul_right_cancel₀ ha₂_ne hcancel
            calc w a 1 = (w a 1 * signOfBool σ₀) * signOfBool σ₀ := by
                  rw [mul_assoc, signOfBool_mul_self, mul_one]
              _ = signOfBool σ₀ * u a 1 := by rw [← hmul, mul_comm]
          ext i
          fin_cases i
          · simp [orthoMap, mk2, hw0_eq a]
          · simp [orthoMap, mk2, hw1_eq]
      rcases hex_sign with ⟨σ₀, hσ₀⟩
      refine ⟨σ₀, β - signOfBool σ₀ * α, fun a => ?_⟩
      have hwa := congr_arg (orthoMap false β) (hσ₀ a)
      dsimp only [w, u] at hwa
      rw [orthoMap_comp, orthoMap_comp, orthoMap_comp] at hwa
      simp only [Bool.false_xor, signOfBool_false, one_mul, add_neg_cancel, orthoMap_false_zero,
        mul_neg] at hwa
      simpa [sub_eq_add_neg, add_zero] using hwa

/-- Measure-preserving right translation on `UnitAddTorus (Fin 2)`. -/
theorem measurePreserving_torus_add_right (w : UnitAddTorus (Fin 2)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin 2) => u + w) volume volume := by
  have hfun : (fun u : UnitAddTorus (Fin 2) => u + w) = fun u i => u i + w i := rfl
  rw [hfun]
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_add_right (volume : Measure UnitAddCircle) (w i)

/-- Joint `O(2) ⋉ 𝕋²` membership expectation of a `k`-tuple `p : Fin k → Space2` inside a torus
subset `S ⊆ UnitAddTorus (Fin 2)` at spatial scale `c : ℝ`. -/
def o2TorusExpectation (S : Set (UnitAddTorus (Fin 2))) (c : ℝ) {k : ℕ}
    (p : Fin k → Space2) : ℝ :=
  (1 / 2 : ℝ) *
    (((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∫ u : UnitAddTorus (Fin 2),
            ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
              (u + torusProj (c • orthoMap false θ (p a))))) +
     ((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∫ u : UnitAddTorus (Fin 2),
            ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
              (u + torusProj (c • orthoMap true θ (p a))))))

/-- **Proposition 3 (`O(2) ⋉ 𝕋²` Congruence Moment Invariance)**:
For any subset `S ⊆ UnitAddTorus (Fin 2)` and any two congruent finite configurations
`p, q : Fin k → Space2` (`∀ a b, ‖p a - p b‖ ^ 2 = ‖q a - q b‖ ^ 2`), their `O(2) ⋉ 𝕋²` joint
membership expectations coincide. -/
theorem o2TorusExpectation_congruent_eq (S : Set (UnitAddTorus (Fin 2))) (c : ℝ) {k : ℕ}
    (p q : Fin k → Space2)
    (hd : ∀ a b : Fin k, ‖p a - p b‖ ^ 2 = ‖q a - q b‖ ^ 2) :
    o2TorusExpectation S c p = o2TorusExpectation S c q := by
  obtain ⟨σ₀, θ₀, v₀, hiso⟩ := exists_planar_isometry_of_sqDist_eq p q hd
  let F : Bool → ℝ → ℝ := fun σ ψ =>
    ∫ u : UnitAddTorus (Fin 2),
      ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
        (u + torusProj (c • orthoMap σ ψ (p a)))
  have hF_per : ∀ σ : Bool, Function.Periodic (F σ) (2 * Real.pi) := by
    intro σ ψ
    dsimp only [F]
    congr 1
    ext u
    congr 1
    ext a
    have hper : orthoMap σ (ψ + 2 * Real.pi) (p a) = orthoMap σ ψ (p a) :=
      orthoMap_periodic σ (p a) ψ
    rw [hper]
  have hbranch : ∀ (τ : Bool) (φ : ℝ),
      (∫ u : UnitAddTorus (Fin 2),
        ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
          (u + torusProj (c • orthoMap τ φ (q a)))) =
        F (xor τ σ₀) (φ + signOfBool τ * θ₀) := by
    intro τ φ
    let shift : UnitAddTorus (Fin 2) := torusProj (c • orthoMap τ φ v₀)
    let g : UnitAddTorus (Fin 2) → ℝ := fun w =>
      ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
        (w + torusProj (c • orthoMap (xor τ σ₀) (φ + signOfBool τ * θ₀) (p a)))
    have hrew :
        (fun u : UnitAddTorus (Fin 2) =>
          ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj (c • orthoMap τ φ (q a)))) =
        fun u => g (u + shift) := by
      ext u
      dsimp only [g, shift]
      congr 1
      ext a
      rw [hiso a, orthoMap_add, smul_add, torusProj_add, orthoMap_comp]
      congr 1
      abel
    rw [hrew]
    have hmp := measurePreserving_torus_add_right shift
    have hemb : MeasurableEmbedding (fun u : UnitAddTorus (Fin 2) => u + shift) :=
      (Homeomorph.addRight shift).measurableEmbedding
    exact hmp.integral_comp hemb g
  have hint_branch : ∀ τ : Bool,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∫ u : UnitAddTorus (Fin 2),
          ∏ a : Fin k, S.indicator (fun _ => (1 : ℝ))
            (u + torusProj (c • orthoMap τ φ (q a))))) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (xor τ σ₀) ψ := by
    intro τ
    simp_rw [hbranch τ]
    let dθ : ℝ := signOfBool τ * θ₀
    have hshift := intervalIntegral.integral_comp_add_right (F (xor τ σ₀)) dθ
      (a := 0) (b := 2 * Real.pi)
    rw [zero_add] at hshift
    change (∫ φ in (0 : ℝ)..(2 * Real.pi), F (xor τ σ₀) (φ + dθ)) = _
    rw [hshift, add_comm (2 * Real.pi) dθ, (hF_per (xor τ σ₀)).intervalIntegral_add_eq dθ 0,
      zero_add]
  have hlhs : o2TorusExpectation S c p =
      (1 / 2 : ℝ) *
        (((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F false ψ) +
         ((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F true ψ)) := rfl
  have hrhs : o2TorusExpectation S c q =
      (1 / 2 : ℝ) *
        (((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (xor false σ₀) ψ) +
         ((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F (xor true σ₀) ψ)) := by
    unfold o2TorusExpectation
    rw [hint_branch false, hint_branch true]
  rw [hlhs, hrhs]
  cases σ₀
  · rfl
  · change (1 / 2 : ℝ) *
        (((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F false ψ) +
         ((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F true ψ)) =
      (1 / 2 : ℝ) *
        (((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F true ψ) +
         ((1 / (2 * Real.pi)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F false ψ))
    ring

end

end TruthMines.UnitDistanceDensity2D
