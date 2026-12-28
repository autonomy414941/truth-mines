module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.LebesgueUniversalCovering.ConstantWidthCompletion

/-!
# Pál's Regular Hexagon Theorem (1920) and the Baez–Bagdasaryan–Gibbs Slanted Octagon (2015)

Every planar body `K` of constant width `1` admits:
1. A rigid motion `f` inscribing `f '' K` in the centered regular hexagon of width `1`
   (`∀ m : Fin 6, supportFun (f '' K) (hexNorm m) = 1 / 2`, Pál 1920).
2. For any rational or real half-angle slant parameter `k = tan(σ / 2)`, a `60°`-multiple rotation
   of that inscribed placement such that `K` simultaneously avoids the `C` and `E` slanted corners
   (`supportFun K' (slashNorm k 1) ≤ 1 / 2` and `supportFun K' (slashNorm k 5) ≤ 1 / 2`,
   Baez–Bagdasaryan–Gibbs 2015), while leaving the `60°`-axis reflection `ρ` available.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Regular Hexagon Unit Normals and `60°` Rotations -/

/-- The six outward unit normals of the regular hexagon of width `1`, at `0°, 60°, …, 300°`. -/
noncomputable def hexNorm (m : Fin 6) : Plane :=
  match m with
  | ⟨0, _⟩ => mkPt 1 0
  | ⟨1, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨2, _⟩ => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | ⟨3, _⟩ => mkPt (-1) 0
  | ⟨4, _⟩ => mkPt (-1 / 2) (-Real.sqrt 3 / 2)
  | ⟨5, _⟩ => mkPt (1 / 2) (-Real.sqrt 3 / 2)

lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

lemma norm_hexNorm (m : Fin 6) : ‖hexNorm m‖ = 1 := by
  have hsq : ‖hexNorm m‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_eq_coords]
    fin_cases m <;> dsimp [hexNorm] <;> simp <;> linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma hexNorm_opposite :
    hexNorm 3 = -hexNorm 0 ∧ hexNorm 4 = -hexNorm 1 ∧ hexNorm 5 = -hexNorm 2 ∧
    hexNorm 0 = -hexNorm 3 ∧ hexNorm 1 = -hexNorm 4 ∧ hexNorm 2 = -hexNorm 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply mkPt_ext <;> dsimp [hexNorm] <;> ring

/-- Cosine and sine of `r * 60°` for `r : Fin 6`. -/
noncomputable def cos60 (r : Fin 6) : ℝ :=
  match r with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => -1 / 2
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -1 / 2
  | ⟨5, _⟩ => 1 / 2

noncomputable def sin60 (r : Fin 6) : ℝ :=
  match r with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Real.sqrt 3 / 2
  | ⟨2, _⟩ => Real.sqrt 3 / 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => -Real.sqrt 3 / 2
  | ⟨5, _⟩ => -Real.sqrt 3 / 2

lemma cos60_sq_add_sin60_sq (r : Fin 6) : cos60 r ^ 2 + sin60 r ^ 2 = 1 := by
  fin_cases r <;> dsimp [cos60, sin60]
  · norm_num
  · linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · norm_num
  · linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · linear_combination (1 / 4 : ℝ) * sq_sqrt_three

/-- Counterclockwise rotation by `r * 60°` around the origin. -/
noncomputable def rot60Motion (r : Fin 6) : Plane ≃ᵢ Plane :=
  planarRigidMotion (cos60 r) (sin60 r) (cos60_sq_add_sin60_sq r) false 0

lemma adjointDir_rot60_hexNorm (r m : Fin 6) :
    adjointDir (cos60 r) (sin60 r) false (hexNorm m) = hexNorm (m - r) := by
  fin_cases r <;> fin_cases m <;>
  · apply mkPt_ext <;> dsimp [adjointDir, cos60, sin60, hexNorm] <;>
    (ring_nf; try rw [sq_sqrt_three]; ring)

/-! ## Pál's Regular Hexagon Inscription Theorem (1920) -/

/-- **Pál's Hexagon Theorem (1920)**:
Every planar body `K` of constant width `1` admits a planar rigid motion `f` such that `f '' K`
is inscribed in the centered regular hexagon of width `1`:
`∀ m : Fin 6, supportFun (f '' K) (hexNorm m) = 1 / 2`. -/
theorem exists_inscribed_regularHexagon {K : Set Plane} (hK : IsConstantWidthOne K) :
    ∃ f : Plane ≃ᵢ Plane,
      IsConstantWidthOne (f '' K) ∧
      ∀ m : Fin 6, supportFun (f '' K) (hexNorm m) = 1 / 2 := by
  let dir (θ : ℝ) (m : Fin 6) : Plane :=
    adjointDir (Real.cos θ) (Real.sin θ) false (hexNorm m)
  let g (θ : ℝ) : ℝ :=
    (supportFun K (dir θ 0) - 1 / 2) +
    (supportFun K (dir θ 2) - 1 / 2) +
    (supportFun K (dir θ 4) - 1 / 2)
  have hcont_dir : ∀ m : Fin 6, Continuous (fun θ : ℝ => dir θ m) := by
    intro m
    have hc0 : Continuous (fun θ : ℝ => Real.cos θ * (hexNorm m) 0 + Real.sin θ * (hexNorm m) 1) :=
      (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
    have hc1 : Continuous (fun θ : ℝ => 1 * (-Real.sin θ * (hexNorm m) 0 + Real.cos θ * (hexNorm m) 1)) :=
      continuous_const.mul (((Real.continuous_sin.neg).mul continuous_const).add
        (Real.continuous_cos.mul continuous_const))
    have hEq : (fun θ : ℝ => dir θ m) = fun θ =>
        euc2EquivProd.symm (Real.cos θ * (hexNorm m) 0 + Real.sin θ * (hexNorm m) 1,
          1 * (-Real.sin θ * (hexNorm m) 0 + Real.cos θ * (hexNorm m) 1)) := by
      ext θ i; fin_cases i <;> simp [dir, adjointDir]
    rw [hEq]
    exact euc2EquivProd.symm.continuous.comp (hc0.prodMk hc1)
  have hcont_g : Continuous g := by
    dsimp [g]
    have hcs := continuous_supportFun hK.nonempty hK.isCompact
    exact (((hcs.comp (hcont_dir 0)).sub continuous_const).add
      ((hcs.comp (hcont_dir 2)).sub continuous_const)).add
      ((hcs.comp (hcont_dir 4)).sub continuous_const)
  -- Check `g (π / 3) = - g 0` via constant width `1`.
  have hdir0 : ∀ m : Fin 6, dir 0 m = hexNorm m := by
    intro m; apply mkPt_ext <;> simp [dir, adjointDir]
  have hdir_pi3_0 : dir (Real.pi / 3) 0 = -hexNorm 2 := by
    apply mkPt_ext <;> dsimp [dir, adjointDir, hexNorm] <;>
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  have hdir_pi3_2 : dir (Real.pi / 3) 2 = -hexNorm 4 := by
    apply mkPt_ext <;> dsimp [dir, adjointDir, hexNorm] <;>
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    · linear_combination (1 / 4 : ℝ) * sq_sqrt_three
    · ring
  have hdir_pi3_4 : dir (Real.pi / 3) 4 = -hexNorm 0 := by
    apply mkPt_ext <;> dsimp [dir, adjointDir, hexNorm] <;>
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    · linear_combination -(1 / 4 : ℝ) * sq_sqrt_three
    · ring
  have hg_anti : g (Real.pi / 3) = -g 0 := by
    dsimp [g]
    rw [hdir0 0, hdir0 2, hdir0 4, hdir_pi3_0, hdir_pi3_2, hdir_pi3_4]
    have hw0 := hK.width_one (hexNorm 0) (norm_hexNorm 0)
    have hw2 := hK.width_one (hexNorm 2) (norm_hexNorm 2)
    have hw4 := hK.width_one (hexNorm 4) (norm_hexNorm 4)
    linarith
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 3 := by positivity [Real.pi_pos]
  have hex_zero : ∃ θ₀ ∈ Icc (0 : ℝ) (Real.pi / 3), g θ₀ = 0 := by
    by_cases hg0 : g 0 ≤ 0
    · have hmem : (0 : ℝ) ∈ Icc (g 0) (g (Real.pi / 3)) := ⟨hg0, by linarith⟩
      exact intermediate_value_Icc hpi_nonneg hcont_g.continuousOn hmem
    · push Not at hg0
      have hmem : (0 : ℝ) ∈ Icc (g (Real.pi / 3)) (g 0) := ⟨by linarith, hg0.le⟩
      exact intermediate_value_Icc' hpi_nonneg hcont_g.continuousOn hmem
  rcases hex_zero with ⟨θ₀, _, hθ₀⟩
  let f₀ := supportFun K (dir θ₀ 0) - 1 / 2
  let f₂ := supportFun K (dir θ₀ 2) - 1 / 2
  let f₄ := supportFun K (dir θ₀ 4) - 1 / 2
  have hf_sum : f₀ + f₂ + f₄ = 0 := hθ₀
  let t : Plane :=
    mkPt (-(2 / 3) * f₀ + (1 / 3) * f₂ + (1 / 3) * f₄)
         (-(Real.sqrt 3 / 3) * (f₂ - f₄))
  have hcs₀ : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
  let motion := planarRigidMotion (Real.cos θ₀) (Real.sin θ₀) hcs₀ false t
  have hCW₁ : IsConstantWidthOne (motion '' K) :=
    hK.image_planarRigidMotion (Real.cos θ₀) (Real.sin θ₀) hcs₀ false t
  have hm0 : supportFun (motion '' K) (hexNorm 0) = 1 / 2 := by
    rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact, inner_eq_coords]
    change supportFun K (dir θ₀ 0) + (t 0 * 1 + t 1 * 0) = 1 / 2
    dsimp [t]; change supportFun K (dir θ₀ 0) + ((-(2 / 3) * f₀ + 1 / 3 * f₂ + 1 / 3 * f₄) * 1 + -(Real.sqrt 3 / 3) * (f₂ - f₄) * 0) = 1 / 2
    have : supportFun K (dir θ₀ 0) = f₀ + 1 / 2 := by dsimp [f₀]; ring
    rw [this]; linear_combination (1 / 3 : ℝ) * hf_sum
  have hm2 : supportFun (motion '' K) (hexNorm 2) = 1 / 2 := by
    rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact, inner_eq_coords]
    change supportFun K (dir θ₀ 2) + (t 0 * (-1 / 2) + t 1 * (Real.sqrt 3 / 2)) = 1 / 2
    have ht2 : t 0 * (-1 / 2) + t 1 * (Real.sqrt 3 / 2) = -f₂ := by
      dsimp [t]
      linear_combination -(1 / 6 : ℝ) * (f₂ - f₄) * sq_sqrt_three + (1 / 3 : ℝ) * hf_sum
    rw [ht2]; dsimp [f₂]; ring
  have hm4 : supportFun (motion '' K) (hexNorm 4) = 1 / 2 := by
    rw [supportFun_image_planarRigidMotion hK.nonempty hK.isCompact, inner_eq_coords]
    change supportFun K (dir θ₀ 4) + (t 0 * (-1 / 2) + t 1 * (-Real.sqrt 3 / 2)) = 1 / 2
    have ht4 : t 0 * (-1 / 2) + t 1 * (-Real.sqrt 3 / 2) = -f₄ := by
      dsimp [t]
      linear_combination (1 / 6 : ℝ) * (f₂ - f₄) * sq_sqrt_three + (1 / 3 : ℝ) * hf_sum
    rw [ht4]; dsimp [f₄]; ring
  refine ⟨motion, hCW₁, fun m => ?_⟩
  rcases hexNorm_opposite with ⟨h30, h41, h52, _, h14, _⟩
  fin_cases m
  · exact hm0
  · change supportFun (motion '' K) (hexNorm 1) = 1 / 2
    have hw := hCW₁.width_one (hexNorm 4) (norm_hexNorm 4)
    rw [← h14] at hw; linarith
  · exact hm2
  · change supportFun (motion '' K) (hexNorm 3) = 1 / 2
    have hw := hCW₁.width_one (hexNorm 0) (norm_hexNorm 0)
    rw [← h30] at hw; linarith
  · exact hm4
  · change supportFun (motion '' K) (hexNorm 5) = 1 / 2
    have hw := hCW₁.width_one (hexNorm 2) (norm_hexNorm 2)
    rw [← h52] at hw; linarith

/-! ## Baez–Bagdasaryan–Gibbs Slanted Octagon Theorem (2015) -/

/-- Rational-tangent cosine `(1 - k^2) / (1 + k^2)` and sine `2k / (1 + k^2)` of slant `σ`. -/
noncomputable def slantCos (k : ℝ) : ℝ := (1 - k ^ 2) / (1 + k ^ 2)
noncomputable def slantSin (k : ℝ) : ℝ := (2 * k) / (1 + k ^ 2)

lemma slantCos_sq_add_slantSin_sq (k : ℝ) :
    slantCos k ^ 2 + slantSin k ^ 2 = 1 := by
  have hpos : 0 < 1 + k ^ 2 := by positivity
  have hne : 1 + k ^ 2 ≠ 0 := ne_of_gt hpos
  unfold slantCos slantSin
  field_simp [hne]; ring

/-- The six unit outward normals of the `+σ`-slanted dual hexagon (`k = tan(σ / 2)`):
`0 = D`, `1 = C`, `2 = B`, `3 = A`, `4 = F`, `5 = E`. -/
noncomputable def slashNorm (k : ℝ) (m : Fin 6) : Plane :=
  mkPt (cos60 m * slantSin k + sin60 m * slantCos k)
       (sin60 m * slantSin k - cos60 m * slantCos k)

lemma norm_slashNorm (k : ℝ) (m : Fin 6) : ‖slashNorm k m‖ = 1 := by
  have hsq : ‖slashNorm k m‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_eq_coords]; dsimp [slashNorm]; simp
    calc (cos60 m * slantSin k + sin60 m * slantCos k) ^ 2 +
          (sin60 m * slantSin k - cos60 m * slantCos k) ^ 2
      _ = (cos60 m ^ 2 + sin60 m ^ 2) * (slantCos k ^ 2 + slantSin k ^ 2) := by ring
      _ = 1 * 1 := by rw [cos60_sq_add_sin60_sq m, slantCos_sq_add_slantSin_sq k]
      _ = 1 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma slashNorm_add_three (k : ℝ) :
    slashNorm k 3 = -slashNorm k 0 ∧
    slashNorm k 4 = -slashNorm k 1 ∧
    slashNorm k 5 = -slashNorm k 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply mkPt_ext <;> dsimp [slashNorm, cos60, sin60] <;> simp <;> ring

lemma adjointDir_rot60_slashNorm (k : ℝ) (r m : Fin 6) :
    adjointDir (cos60 r) (sin60 r) false (slashNorm k m) = slashNorm k (m - r) := by
  have hgeneral : ∀ a b : Fin 6,
      cos60 a * cos60 b + sin60 a * sin60 b = cos60 (b - a) ∧
      -sin60 a * cos60 b + cos60 a * sin60 b = sin60 (b - a) := by
    intro a b; fin_cases a <;> fin_cases b <;>
    constructor <;> dsimp [cos60, sin60] <;> (ring_nf; try rw [sq_sqrt_three]; ring)
  rcases hgeneral r m with ⟨hc, hs⟩
  apply mkPt_ext <;> dsimp [adjointDir, slashNorm]
  · linear_combination (slantSin k) * hc + (slantCos k) * hs
  · linear_combination (slantSin k) * hs - (slantCos k) * hc

private lemma boolean_pigeonhole_slanted :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (b0 || b3) = true → (b1 || b4) = true → (b2 || b5) = true →
      ((b1 && b5) || (b0 && b4) || (b5 && b3) || (b4 && b2) || (b3 && b1) || (b2 && b0)) = true := by
  decide

/-- **Baez–Bagdasaryan–Gibbs Slanted Octagon Inscription Theorem (2015)**:
For every planar body `K` of constant width `1` and every half-angle slant parameter `k : ℝ`,
there exists a planar rigid motion `f` such that `K' = f '' K` has constant width `1`, is
inscribed in the centered regular hexagon (`∀ m : Fin 6, supportFun K' (hexNorm m) = 1 / 2`),
and simultaneously avoids the `C` and `E` slanted corners:
`supportFun K' (slashNorm k 1) ≤ 1 / 2` and `supportFun K' (slashNorm k 5) ≤ 1 / 2`. -/
theorem exists_inscribed_slantedOctagon {K : Set Plane} (hK : IsConstantWidthOne K) (k : ℝ) :
    ∃ f : Plane ≃ᵢ Plane,
      IsConstantWidthOne (f '' K) ∧
      (∀ m : Fin 6, supportFun (f '' K) (hexNorm m) = 1 / 2) ∧
      supportFun (f '' K) (slashNorm k 1) ≤ 1 / 2 ∧
      supportFun (f '' K) (slashNorm k 5) ≤ 1 / 2 := by
  rcases exists_inscribed_regularHexagon hK with ⟨f₁, hCW₁, hhex₁⟩
  set K₁ := f₁ '' K
  let b (m : Fin 6) : Bool := decide (supportFun K₁ (slashNorm k m) ≤ 1 / 2)
  rcases slashNorm_add_three k with ⟨hs30, hs41, hs52⟩
  have hb03 : (b 0 || b 3) = true := by
    simp only [b, Bool.or_eq_true, decide_eq_true_eq]
    have hw := hCW₁.width_one (slashNorm k 0) (norm_slashNorm k 0)
    rw [← hs30] at hw
    by_cases h0 : supportFun K₁ (slashNorm k 0) ≤ 1 / 2
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hb14 : (b 1 || b 4) = true := by
    simp only [b, Bool.or_eq_true, decide_eq_true_eq]
    have hw := hCW₁.width_one (slashNorm k 1) (norm_slashNorm k 1)
    rw [← hs41] at hw
    by_cases h1 : supportFun K₁ (slashNorm k 1) ≤ 1 / 2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hb25 : (b 2 || b 5) = true := by
    simp only [b, Bool.or_eq_true, decide_eq_true_eq]
    have hw := hCW₁.width_one (slashNorm k 2) (norm_slashNorm k 2)
    rw [← hs52] at hw
    by_cases h2 : supportFun K₁ (slashNorm k 2) ≤ 1 / 2
    · exact Or.inl h2
    · exact Or.inr (by linarith)
  have hpig := boolean_pigeonhole_slanted (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) hb03 hb14 hb25
  -- Extract the rotation index `r : Fin 6` such that `b (1 - r) && b (5 - r)`.
  have hex_r : ∃ r : Fin 6,
      supportFun K₁ (slashNorm k (1 - r)) ≤ 1 / 2 ∧
      supportFun K₁ (slashNorm k (5 - r)) ≤ 1 / 2 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hpig
    rcases hpig with (((((h0 | h1) | h2) | h3) | h4) | h5)
    · exact ⟨0, by simpa [b] using h0.1, by simpa [b] using h0.2⟩
    · exact ⟨1, by simpa [b] using h1.1, by simpa [b] using h1.2⟩
    · exact ⟨2, by simpa [b] using h2.1, by simpa [b] using h2.2⟩
    · exact ⟨3, by simpa [b] using h3.1, by simpa [b] using h3.2⟩
    · exact ⟨4, by simpa [b] using h4.1, by simpa [b] using h4.2⟩
    · exact ⟨5, by simpa [b] using h5.1, by simpa [b] using h5.2⟩
  rcases hex_r with ⟨r, hr1, hr5⟩
  let rot := rot60Motion r
  have himg : (f₁.trans rot) '' K = rot '' K₁ := by
    ext x; simp [K₁, Set.mem_image]
  refine ⟨f₁.trans rot, ?_, ?_, ?_, ?_⟩
  · rw [himg]; exact hCW₁.image_planarRigidMotion _ _ _ _ _
  · intro m
    rw [himg]
    unfold rot rot60Motion
    rw [supportFun_image_planarRigidMotion hCW₁.nonempty hCW₁.isCompact,
      adjointDir_rot60_hexNorm, inner_zero_left, add_zero]
    exact hhex₁ (m - r)
  · rw [himg]
    unfold rot rot60Motion
    rw [supportFun_image_planarRigidMotion hCW₁.nonempty hCW₁.isCompact,
      adjointDir_rot60_slashNorm, inner_zero_left, add_zero]
    exact hr1
  · rw [himg]
    unfold rot rot60Motion
    rw [supportFun_image_planarRigidMotion hCW₁.nonempty hCW₁.isCompact,
      adjointDir_rot60_slashNorm, inner_zero_left, add_zero]
    exact hr5

end TruthMines.LebesgueUniversalCovering
