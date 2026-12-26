module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.OuterAlignedBochnerChart4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylOneFormPullbacks4

/-!
# Outer `SO(3)`-Aligned Chart `Φ_align`, Two-Ray Symmetry Axis, and `ρ_w`-Factored Asymptotics

Packages the global outer `SO(3)`-aligned Bochner chart `Φ_align : exteriorBall3 R_out → Q_out`
(`Q_out ⊆ S.Q_end ⊆ S.toExterior.Q`) built from `OuterAlignedBochnerChart4` and derives the
`ρ_w`-factored (`ρ_w = √(w₀² + w₁²)`, `r_w = ‖w‖`) outer asymptotic expansions needed for the
global Weyl reduction and Robinson–Mazur boundary comparison:

1. **Cylindrical Radius `cylRadius3`, Planar Rotation Generator `rotGenVec3`, and `rotMat3` Fixed
   Axis**:
   Establishes `euclidNorm3 (rotGenVec3 w) = cylRadius3 w`, `d/dα|_{0} (rotMat3 α *ᵥ w) = rotGenVec3 w`,
   and `(∀ α, rotMat3 α *ᵥ w = w) ↔ w₀ = 0 ∧ w₁ = 0`.
2. **Pullback Invariance of Killing Gram & Twist 1-Form across `stationaryEndMap4`**:
   Relates `killingNorm4`, `bilinForm4`, `orbitAreaInvariant4`, and `twistOneForm4` of
   `(S.toExterior.g, T, A.Z)` at `spacetimePoint4 0 (S.Φ_end y)` to those of
   `(endMetric4 S, T, endKillingVec4 S A)` at `spacetimePoint4 0 y` (`y ∈ exteriorBall3 S.R_end`).
3. **Complete Outer `SO(3)`-Aligned Package (`OuterAlignedBochnerData4`,
   `exists_outer_aligned_bochner_data4`)**:
   Constructs `Φ_align`, `Φ_align_inv`, proves exact `rotMat3`-equivariance, identifies the outer
   symmetry axis with the two open `w₃`-axis rays `{w₀ = w₁ = 0, |w₂| > R_out}`, and proves
   `X = ρ_w² (1 + O(r_w⁻¹))`, `W² = ρ_w² (1 + O(r_w⁻¹))`, `g(T, Z) = O(ρ_w / r_w²)`,
   `g(T, T) = -1 + O(r_w⁻¹)`, and `|(Φ_align^* ω^Z)_a| ≤ C ρ_w / r_w²`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Cylindrical radius `cylRadius3`, planar generator `rotGenVec3`, and `rotMat3` fixed points -/

/-- Cylindrical distance `ρ_w = √(w₀² + w₁²)` from the third coordinate axis in `ℝ³`. -/
def cylRadius3 (w : Vec3) : ℝ :=
  Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)

/-- Planar rotation tangent vector `(-w₁, w₀, 0)` generating `α ↦ rotMat3 α *ᵥ w`. -/
def rotGenVec3 (w : Vec3) : Vec3 :=
  ![-w 1, w 0, 0]

lemma cylRadius3_nonneg (w : Vec3) : 0 ≤ cylRadius3 w :=
  Real.sqrt_nonneg _

lemma sq_cylRadius3 (w : Vec3) : (cylRadius3 w) ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cylRadius3_le_euclidNorm3 (w : Vec3) : cylRadius3 w ≤ euclidNorm3 w := by
  unfold cylRadius3 euclidNorm3 euclidNormSq3
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three]
  linarith [sq_nonneg (w 2)]

lemma euclidNormSq3_rotGenVec3 (w : Vec3) :
    euclidNormSq3 (rotGenVec3 w) = (cylRadius3 w) ^ 2 := by
  rw [sq_cylRadius3]
  unfold euclidNormSq3 rotGenVec3
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma euclidNorm3_rotGenVec3 (w : Vec3) :
    euclidNorm3 (rotGenVec3 w) = cylRadius3 w := by
  unfold euclidNorm3
  rw [euclidNormSq3_rotGenVec3, Real.sqrt_sq (cylRadius3_nonneg w)]

lemma cylRadius3_rotMat3_mulVec (α : ℝ) (w : Vec3) :
    cylRadius3 ((rotMat3 α).mulVec w) = cylRadius3 w := by
  unfold cylRadius3
  congr 1
  simp only [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hcs := Real.sin_sq_add_cos_sq α
  linear_combination ((w 0) ^ 2 + (w 1) ^ 2) * hcs

lemma hasDerivAt_rotMat3_mulVec_zero (w : Vec3) (i : Fin 3) :
    HasDerivAt (fun α : ℝ => ((rotMat3 α).mulVec w) i) (rotGenVec3 w i) 0 := by
  fin_cases i
  · change HasDerivAt (fun α : ℝ => ((rotMat3 α).mulVec w) 0) (rotGenVec3 w 0) 0
    have hfn : (fun α : ℝ => ((rotMat3 α).mulVec w) 0) =
        fun α : ℝ => Real.cos α * w 0 - Real.sin α * w 1 := by
      ext α; simp [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hfn]
    have hd := ((Real.hasDerivAt_cos 0).mul_const (w 0)).fun_sub
      ((Real.hasDerivAt_sin 0).mul_const (w 1))
    simpa [rotGenVec3] using hd
  · change HasDerivAt (fun α : ℝ => ((rotMat3 α).mulVec w) 1) (rotGenVec3 w 1) 0
    have hfn : (fun α : ℝ => ((rotMat3 α).mulVec w) 1) =
        fun α : ℝ => Real.sin α * w 0 + Real.cos α * w 1 := by
      ext α; simp [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hfn]
    have hd := ((Real.hasDerivAt_sin 0).mul_const (w 0)).fun_add
      ((Real.hasDerivAt_cos 0).mul_const (w 1))
    simpa [rotGenVec3] using hd
  · change HasDerivAt (fun α : ℝ => ((rotMat3 α).mulVec w) 2) (rotGenVec3 w 2) 0
    have hfn : (fun α : ℝ => ((rotMat3 α).mulVec w) 2) = fun _ : ℝ => w 2 := by
      ext α; simp [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hfn]
    simpa [rotGenVec3] using hasDerivAt_const (0 : ℝ) (w 2)

lemma rotMat3_mulVec_fix_iff (w : Vec3) :
    (∀ α : ℝ, (rotMat3 α).mulVec w = w) ↔ w 0 = 0 ∧ w 1 = 0 := by
  constructor
  · intro hfix
    have hpi := hfix Real.pi
    have h0 := congr_fun hpi 0
    have h1 := congr_fun hpi 1
    simp only [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.cos_pi, Real.sin_pi] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hw0, hw1⟩ α
    ext i
    fin_cases i <;>
      simp [rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1]

/-! ### 2. Pullback invariance of Killing Gram invariants and `twistOneForm4` across `stationaryEndMap4` -/

/-- By `A.circularity` and `papapetrouFourForm4_eq_twist_contractions`, the `0`-th component of
`twistOneForm4 S.toExterior.g A.Z` vanishes everywhere on `S.toExterior.exteriorDomain`. -/
lemma twistOneForm4_exterior_zero_comp
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) :
    twistOneForm4 S.toExterior.g A.Z x 0 = 0 := by
  have hxΩ : x ∈ stationaryCylinder4 S.toExterior.Ω₃ := S.toExterior.Q_sub_Ω₃ hx
  have hlor : IsLorentzianMatrix4 (S.toExterior.g x) := S.toExterior.vacuum.lorentzian x hxΩ
  have hsdet_ne : Real.sqrt (-(S.toExterior.g x).det) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hlor.det_neg))
  have hpap0 : papapetrouFourForm4 stationaryVec4 A.Z A.Z S.toExterior.g x = 0 :=
    (A.circularity x hx).2
  have hrel := (papapetrouFourForm4_eq_twist_contractions
    (T := stationaryVec4) (Z := A.Z) hlor).2
  rw [hpap0] at hrel
  have hsum : (∑ σ : Fin 4, stationaryVec4 x σ * twistOneForm4 S.toExterior.g A.Z x σ) =
      twistOneForm4 S.toExterior.g A.Z x 0 := by
    simp [stationaryVec4, basisVec4_apply]
  rw [hsum] at hrel
  have hmul : Real.sqrt (-(S.toExterior.g x).det) * twistOneForm4 S.toExterior.g A.Z x 0 = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hsdet_ne

/-- `twistOneForm4 S.toExterior.g A.Z` is independent of the `0`-th coordinate (`t`) across
`S.toExterior.exteriorDomain`. -/
lemma twistOneForm4_exterior_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) (σ : Fin 4) :
    twistOneForm4 S.toExterior.g A.Z (stationaryFlow4 s x) σ =
      twistOneForm4 S.toExterior.g A.Z x σ := by
  let E : Set Vec4 := S.toExterior.exteriorDomain
  have hE_open : IsOpen E := isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
  have hE_sub_Ω : E ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
    stationaryCylinder4_mono S.toExterior.Q_sub_Ω₃
  have hgE : IsSmoothLorentzianMetric4 S.toExterior.g E :=
    { open_domain := hE_open
      smooth := fun μ ν => (S.toExterior.vacuum.smooth μ ν).mono hE_sub_Ω
      lorentzian := fun y hy => S.toExterior.vacuum.lorentzian y (hE_sub_Ω hy) }
  have hT_E : IsKillingField4 stationaryVec4 S.toExterior.g E :=
    { smooth := fun μ => (S.toExterior.stationary_killing.smooth μ).mono hE_sub_Ω
      killing := fun y hy a b => S.toExterior.stationary_killing.killing y (hE_sub_Ω hy) a b }
  have htw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => twistOneForm4 S.toExterior.g A.Z y σ) E :=
    contDiffOn_twistOneForm4 hgE A.periodic_flow.killing σ
  have h0_flow : stationaryFlow4 0 x = x := by
    ext μ; refine Fin.cases ?_ ?_ μ <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hhd : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => twistOneForm4 S.toExterior.g A.Z (stationaryFlow4 τ x) σ) 0 t := by
    intro t
    have htx : stationaryFlow4 t x ∈ E := by
      change spatialProj4 (stationaryFlow4 t x) ∈ S.toExterior.Q
      have hsp : spatialProj4 (stationaryFlow4 t x) = spatialProj4 x := by
        ext i; simp [spatialProj4, stationaryFlow4, spacetimePoint4]
      rw [hsp]
      exact hx
    have hlie := lieDeriv_twistOneForm4_eq_zero hgE A.periodic_flow.killing hT_E
      (fun y hy => A.periodic_flow.commutes_stationary y hy) htx σ
    have hp0 : pderiv4 0 (fun y => twistOneForm4 S.toExterior.g A.Z y σ) (stationaryFlow4 t x) = 0 := by
      simpa [stationaryVec4, basisVec4_apply, pderiv4_const] using hlie
    have hd : DifferentiableAt ℝ (fun y => twistOneForm4 S.toExterior.g A.Z y σ)
        (stationaryFlow4 t x) :=
      ((htw_cd.contDiffAt (hE_open.mem_nhds htx)).of_le (by simp)).differentiableAt one_ne_zero
    have hsh : HasDerivAt (fun τ : ℝ => stationaryFlow4 τ x) (basisVec4 0) t := by
      have hfn : (fun τ : ℝ => stationaryFlow4 τ x) =
          fun τ : ℝ => stationaryFlow4 t x + (τ - t) • basisVec4 0 := by
        ext τ μ; refine Fin.cases ?_ ?_ μ
        · simp [stationaryFlow4, basisVec4_apply]
        · intro i; simp [stationaryFlow4, basisVec4_apply]
      rw [hfn]
      have h1 : HasDerivAt (fun τ : ℝ => τ - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
      simpa using (h1.smul_const (basisVec4 0)).const_add (stationaryFlow4 t x)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hsh
    change HasDerivAt (fun τ : ℝ => twistOneForm4 S.toExterior.g A.Z (stationaryFlow4 τ x) σ)
      (pderiv4 0 (fun y => twistOneForm4 S.toExterior.g A.Z y σ) (stationaryFlow4 t x)) t at hcomp
    rwa [hp0] at hcomp
  have hc := is_const_of_deriv_eq_zero (fun t => (hhd t).differentiableAt)
    (fun t => (hhd t).deriv) s 0
  rwa [h0_flow] at hc

/-- The two frame vectors correspond under the end chart. The time component
follows by differentiating equivariance along a stationary orbit. -/
private lemma endMap_push_stationary
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (x : Vec4) (hx : x ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    let F := stationaryEndMap4 S.τ_end S.Φ_end
    (jacobianMat4 F x).mulVec (stationaryVec4 x) = stationaryVec4 (F x) := by
  intro F
  have hF : DifferentiableAt ℝ F x :=
    ((contDiffOn_stationaryEndMap4 S).differentiableOn (by simp)).differentiableAt
      ((isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)).mem_nhds hx)
  ext μ
  simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, stationaryVec4,
    basisVec4_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  apply pderiv4_eq_of_hasDerivAt ((coordCLM4 μ).differentiableAt.comp x hF)
  have he : (fun t : ℝ => F (x + t • basisVec4 0) μ) =
      fun t : ℝ => F x μ + t * basisVec4 0 μ := by
    funext t
    unfold F
    rw [← RotatingDegenerateVacuumExterior4.stationaryFlow4_eq_add_smul,
      stationaryEndMap4_stationaryFlow4, RotatingDegenerateVacuumExterior4.stationaryFlow4_eq_add_smul]
    rfl
  change HasDerivAt (fun t : ℝ => F (x + t • basisVec4 0) μ) _ 0
  rw [he]
  simpa [basisVec4_apply] using (((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add (F x μ))

private lemma endMap_push_axial
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (x : Vec4) (hx : x ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    let F := stationaryEndMap4 S.τ_end S.Φ_end
    (jacobianMat4 F x).mulVec (endKillingVec4 S A x) = A.Z (F x) := by
  intro F
  rw [endKillingVec4_eq_inv_jacobian_mulVec S A hx, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_jacobianMat4_stationaryEndMap4 S hx), Matrix.one_mulVec]

/-- Exact equality of all four Killing Gram invariants (`g(Z, Z)`, `g(T, T)`, `g(T, Z)`, `W²`) and
axis vanishing between `(endMetric4 S, stationaryVec4, endKillingVec4 S A)` at `spacetimePoint4 0 y`
and `(S.toExterior.g, stationaryVec4, A.Z)` at `spacetimePoint4 0 (S.Φ_end y)`. -/
lemma end_killing_invariants_eq_exterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) :
    let x_end : Vec4 := spacetimePoint4 0 y
    let x_ext : Vec4 := spacetimePoint4 0 (S.Φ_end y)
    killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end =
      killingNorm4 A.Z S.toExterior.g x_ext ∧
    killingNorm4 stationaryVec4 (endMetric4 S) x_end =
      killingNorm4 stationaryVec4 S.toExterior.g x_ext ∧
    bilinForm4 (endMetric4 S x_end) (stationaryVec4 x_end) (endKillingVec4 S A x_end) =
      bilinForm4 (S.toExterior.g x_ext) (stationaryVec4 x_ext) (A.Z x_ext) ∧
    orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S) x_end =
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g x_ext ∧
    (endKillingVec4 S A x_end = 0 ↔ A.Z x_ext = 0) := by
  intro x_end x_ext
  have hx_end : x_end ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 x_end ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_spacetimePoint4]
  let F : Vec4 → Vec4 := stationaryEndMap4 S.τ_end S.Φ_end
  let J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 F x_end
  have hFx_eq : F x_end = stationaryFlow4 (S.τ_end y) x_ext := by
    ext μ; refine Fin.cases ?_ ?_ μ
    · simp [F, stationaryEndMap4, x_end, x_ext, spacetimePoint4, stationaryFlow4]
    · intro i
      simp [F, stationaryEndMap4, x_end, x_ext, spacetimePoint4, stationaryFlow4]
  have hx_ext_Q : x_ext ∈ S.toExterior.exteriorDomain := by
    change spatialProj4 x_ext ∈ S.toExterior.Q
    rw [spatialProj4_spacetimePoint4]
    exact S.Q_end_sub_Q (S.Φ_end_maps hy)
  have hx_ext_Ω : x_ext ∈ stationaryCylinder4 S.toExterior.Ω₃ :=
    S.toExterior.Q_sub_Ω₃ hx_ext_Q
  have hg_shift : S.toExterior.g (F x_end) = S.toExterior.g x_ext := by
    rw [hFx_eq]; exact exteriorMetric_stationaryFlow4_eq S (S.τ_end y) hx_ext_Ω
  have hZ_shift : A.Z (F x_end) = A.Z x_ext := by
    rw [hFx_eq]; exact exteriorKilling_stationaryFlow4_eq S A (S.τ_end y) hx_ext_Q
  have hJZ := (endMap_push_axial S A x_end hx_end).trans hZ_shift
  have hJT : J.mulVec (stationaryVec4 x_end) = stationaryVec4 x_ext :=
    endMap_push_stationary S x_end hx_end
  have hbilin_pb : ∀ u v : Vec4,
      bilinForm4 (endMetric4 S x_end) u v =
        bilinForm4 (S.toExterior.g x_ext) (J.mulVec u) (J.mulVec v) := by
    intro u v
    unfold endMetric4
    rw [bilinForm4_pullback_mulVec_eq, hg_shift]
  have hZZ : killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end =
      killingNorm4 A.Z S.toExterior.g x_ext := by
    unfold killingNorm4 quadForm4
    rw [hbilin_pb, hJZ]
  have hTT : killingNorm4 stationaryVec4 (endMetric4 S) x_end =
      killingNorm4 stationaryVec4 S.toExterior.g x_ext := by
    unfold killingNorm4 quadForm4
    rw [hbilin_pb, hJT]
  have hTZ : bilinForm4 (endMetric4 S x_end) (stationaryVec4 x_end) (endKillingVec4 S A x_end) =
      bilinForm4 (S.toExterior.g x_ext) (stationaryVec4 x_ext) (A.Z x_ext) := by
    rw [hbilin_pb, hJT, hJZ]
  have hW2 : orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S) x_end =
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g x_ext := by
    unfold orbitAreaInvariant4
    rw [hZZ, hTT, hTZ]
  have hZ_zero : endKillingVec4 S A x_end = 0 ↔ A.Z x_ext = 0 := by
    constructor
    · intro h0
      rw [← hJZ, h0, Matrix.mulVec_zero]
    · intro h0
      rw [endKillingVec4_eq_inv_jacobian_mulVec S A hx_end, hZ_shift, h0, Matrix.mulVec_zero]
  exact ⟨hZZ, hTT, hTZ, hW2, hZ_zero⟩

/-- Suppress the time row of the end pullback of any stationary covector
annihilating the stationary field. Both twist and Weyl forms have this property. -/
private lemma endMap_spatial_pullback
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) (k : Fin 3)
    (form : Vec4 → Vec4) (h₀ : ∀ x ∈ S.toExterior.exteriorDomain, form x 0 = 0)
    (hform : ∀ t, ∀ x ∈ S.toExterior.exteriorDomain, ∀ i, form (stationaryFlow4 t x) i = form x i) :
    let F := stationaryEndMap4 S.τ_end S.Φ_end
    let x_end := spacetimePoint4 0 y
    let J := jacobianMat4 F x_end
    (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
      form (spacetimePoint4 0 (S.Φ_end y)) i.succ) =
    ∑ σ, J σ k.succ * form (F x_end) σ := by
  intro F x_end J
  let x_ext := spacetimePoint4 0 (S.Φ_end y)
  have hx_end := (mem_stationaryCylinder4_spacetimePoint4 (exteriorBall3 S.R_end) 0 y).mpr hy
  have hFx_Q : F x_end ∈ S.toExterior.exteriorDomain :=
    S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx_end)
  have hx_ext_Q : x_ext ∈ S.toExterior.exteriorDomain := by
    change spatialProj4 (spacetimePoint4 0 (S.Φ_end y)) ∈ S.toExterior.Q
    rw [spatialProj4_spacetimePoint4]
    exact S.Q_end_sub_Q (S.Φ_end_maps hy)
  have hFx_eq : F x_end = stationaryFlow4 (S.τ_end y) x_ext := by
    ext μ; refine Fin.cases ?_ ?_ μ <;>
      simp [F, stationaryEndMap4, x_end, x_ext, spacetimePoint4, stationaryFlow4]
  conv_rhs => rw [Fin.sum_univ_succ, h₀ _ hFx_Q, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hFx_eq, hform _ _ hx_ext_Q]
  congr 1
  symm
  change pderiv4 k.succ (fun z : Vec4 => S.Φ_end (spatialProj4 z) i) x_end =
    (fderiv ℝ S.Φ_end y (basisVec3 k)) i
  have hΦ_d : DifferentiableAt ℝ S.Φ_end y :=
    differentiableAt_pi.mpr fun m =>
      (((S.Φ_end_smooth m).contDiffAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hΦi_d : DifferentiableAt ℝ (fun u => S.Φ_end u i) y :=
    ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).differentiableAt).comp y hΦ_d
  rw [pderiv4_comp_spatialProj4 (x := x_end) (f₃ := fun u => S.Φ_end u i)
    (by rwa [show spatialProj4 x_end = y from spatialProj4_spacetimePoint4 _ _]), Fin.cases_succ]
  unfold pderiv3
  rw [show spatialProj4 x_end = y from spatialProj4_spacetimePoint4 _ _]
  change fderiv ℝ (((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) ∘ S.Φ_end) y (basisVec3 k) = _
  rw [fderiv_comp y (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).differentiableAt hΦ_d,
    ContinuousLinearMap.comp_apply, (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).fderiv]
  rfl

private lemma exterior_lorentzian
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    IsSmoothLorentzianMetric4 S.toExterior.g S.toExterior.exteriorDomain :=
  ⟨isOpen_stationaryCylinder4 S.toExterior.isOpen_Q,
    fun μ ν => (S.toExterior.vacuum.smooth μ ν).mono (stationaryCylinder4_mono S.toExterior.Q_sub_Ω₃),
    fun x hx => S.toExterior.vacuum.lorentzian x (S.toExterior.Q_sub_Ω₃ hx)⟩

/-- Spatial pullback of `twistOneForm4 S.toExterior.g A.Z` along `S.Φ_end` matches
`twistOneForm4 (endMetric4 S) (endKillingVec4 S A)` up to orientation sign `±1`:
`|∑_{i=0}^2 ∂_{y_k} Φ_end^i(y) * ω^{A.Z}_{i+1}(0, Φ_end y)| = |ω^{Z_end}_{k+1}(0, y)|`. -/
lemma abs_pullback_twistOneForm4_end_eq4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) (k : Fin 3) :
    |∑ i : Fin 3,
        (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
          twistOneForm4 S.toExterior.g A.Z (spacetimePoint4 0 (S.Φ_end y)) i.succ| =
      |twistOneForm4 (endMetric4 S) (endKillingVec4 S A) (spacetimePoint4 0 y) k.succ| := by
  let x_end : Vec4 := spacetimePoint4 0 y
  let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hx_end : x_end ∈ U_end := by
    change spatialProj4 x_end ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_spacetimePoint4]
  have hJ_det_ne := (isUnit_det_jacobianMat4_stationaryEndMap4 S hx_end).ne_zero
  have hpb := pullback_twistOneForm4_on_open hU_open (exterior_lorentzian S)
    A.periodic_flow.killing (contDiffOn_stationaryEndMap4 S)
    (fun _ hx => S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx))
    (fun _ hx => isUnit_det_jacobianMat4_stationaryEndMap4 S hx)
    (isKillingField4_endKillingVec4 S A).smooth (endMap_push_axial S A) hx_end k.succ
  rw [endMap_spatial_pullback S hy k (twistOneForm4 S.toExterior.g A.Z)
      (fun _ hx => twistOneForm4_exterior_zero_comp S A hx)
      (fun t _ hx => twistOneForm4_exterior_stationaryFlow4_eq S A t hx)]
  simpa only [endMetric4, abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr hJ_det_ne),
    one_mul] using congrArg abs hpb

/-! ### 2b. Covariant Weyl conjugate 1-form `weylConjugateOneForm4` & end pullback law -/

lemma weylConjugateOneForm4_zero_comp (g : Sym2Field4) (Z : VecField4) (x : Vec4) :
    weylConjugateOneForm4 g stationaryVec4 Z x 0 = 0 := by
  unfold weylConjugateOneForm4 crossQuotientForm4
  suffices h0 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α 0 * stationaryVec4 x μ * Z x ν * (g x)⁻¹ α lam *
          pderiv4 lam (orbitAreaInvariant4 stationaryVec4 Z g) x) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ = 0
  · subst hμ
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun α _ =>
      Finset.sum_eq_zero fun lam _ => ?_
    have hlev : leviCivita4 0 ν α 0 = 0 := by
      unfold leviCivita4; simp
    rw [hlev]; ring
  · refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun α _ =>
      Finset.sum_eq_zero fun lam _ => ?_
    have hT0 : stationaryVec4 x μ = 0 := by
      simp [stationaryVec4, basisVec4_apply, hμ]
    rw [hT0]; ring

lemma orbitAreaInvariant4_exterior_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) :
    orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (stationaryFlow4 s x) =
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g x := by
  have hxΩ : x ∈ stationaryCylinder4 S.toExterior.Ω₃ := S.toExterior.Q_sub_Ω₃ hx
  have hg := exteriorMetric_stationaryFlow4_eq S s hxΩ
  have hZ := exteriorKilling_stationaryFlow4_eq S A s hx
  have hT : stationaryVec4 (stationaryFlow4 s x) = stationaryVec4 x := rfl
  unfold orbitAreaInvariant4 killingNorm4 quadForm4
  rw [hg, hZ, hT]

lemma weylConjugateOneForm4_exterior_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) (σ : Fin 4) :
    weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z (stationaryFlow4 s x) σ =
      weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z x σ := by
  have hE_open : IsOpen S.toExterior.exteriorDomain :=
    isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
  have hxΩ : x ∈ stationaryCylinder4 S.toExterior.Ω₃ := S.toExterior.Q_sub_Ω₃ hx
  have hg := exteriorMetric_stationaryFlow4_eq S s hxΩ
  have hZ := exteriorKilling_stationaryFlow4_eq S A s hx
  have hW := orbitAreaInvariant4_exterior_stationaryFlow4_eq S A s hx
  have hpW : ∀ lam : Fin 4,
      pderiv4 lam (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g) (stationaryFlow4 s x) =
        pderiv4 lam (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g) x := by
    intro lam
    let W2 := orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
    have hev : (fun z => W2 (stationaryFlow4 s z)) =ᶠ[nhds x] W2 := by
      filter_upwards [hE_open.mem_nhds hx] with z hz
      exact orbitAreaInvariant4_exterior_stationaryFlow4_eq S A s hz
    have hE_sub : S.toExterior.exteriorDomain ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
      stationaryCylinder4_mono S.toExterior.Q_sub_Ω₃
    have hW2_cd : ContDiffOn ℝ (⊤ : ℕ∞) W2 S.toExterior.exteriorDomain := by
      unfold W2 orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      refine ContDiffOn.sub ?_ ?_
      · exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          (contDiffOn_const.mul ((S.toExterior.vacuum.smooth μ ν).mono hE_sub)).mul
            (A.periodic_flow.killing.smooth ν)).pow 2
      · refine ContDiffOn.mul ?_ ?_
        · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            (contDiffOn_const.mul ((S.toExterior.vacuum.smooth μ ν).mono hE_sub)).mul
              contDiffOn_const
        · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
            ((A.periodic_flow.killing.smooth μ).mul
              ((S.toExterior.vacuum.smooth μ ν).mono hE_sub)).mul
              (A.periodic_flow.killing.smooth ν)
    have hsx_E : stationaryFlow4 s x ∈ S.toExterior.exteriorDomain := by
      change spatialProj4 (stationaryFlow4 s x) ∈ S.toExterior.Q
      have hsp : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
        ext i; simp [spatialProj4, stationaryFlow4, spacetimePoint4]
      rw [hsp]; exact hx
    have hW2_d : DifferentiableAt ℝ W2 (stationaryFlow4 s x) :=
      ((hW2_cd.contDiffAt (hE_open.mem_nhds hsx_E)).of_le (by simp)).differentiableAt one_ne_zero
    have hfl_d : DifferentiableAt ℝ (stationaryFlow4 s) x :=
      ((contDiff_stationaryFlow4_top s).differentiable (by simp)).differentiableAt
    have lhs_eq := pderiv4_eq_of_eventuallyEq hev lam
    rw [pderiv4_comp_vec4 hW2_d hfl_d lam, jacobianMat4_stationaryFlow4 s x] at lhs_eq
    simpa [Matrix.one_apply] using lhs_eq
  unfold weylConjugateOneForm4 crossQuotientForm4
  rw [hg, hZ, hW]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lam _ => ?_
  rw [hpW lam]
  rfl

/-- Pullback of `weylConjugateOneForm4` across `stationaryEndMap4 S.τ_end S.Φ_end` with exact
orientation factor `J.det / |J.det| ∈ {1, -1}`. -/
lemma pullback_weylConjugateOneForm4_end_eq4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) (k : Fin 3) :
    let F : Vec4 → Vec4 := stationaryEndMap4 S.τ_end S.Φ_end
    let x_end : Vec4 := spacetimePoint4 0 y
    let J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 F x_end
    (J.det / |J.det|) *
      (∑ i : Fin 3,
        (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
          weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z
            (spacetimePoint4 0 (S.Φ_end y)) i.succ) =
      weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ := by
  intro F x_end J
  let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
  have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
  have hx_end : x_end ∈ U_end := by
    change spatialProj4 x_end ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_spacetimePoint4]
  rw [endMap_spatial_pullback S hy k (weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z)
    (fun x _ => weylConjugateOneForm4_zero_comp _ _ x)
    (fun t _ hx => weylConjugateOneForm4_exterior_stationaryFlow4_eq S A t hx)]
  exact pullback_weylConjugateOneForm4_on_open (T_dst := stationaryVec4) hU_open (exterior_lorentzian S)
    (fun _ => contDiffOn_const) A.periodic_flow.killing.smooth (contDiffOn_stationaryEndMap4 S)
    (fun _ hx => S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hx))
    (fun _ hx => isUnit_det_jacobianMat4_stationaryEndMap4 S hx)
    (endMap_push_stationary S) (endMap_push_axial S A) hx_end k.succ


/-- The Jacobian determinant sign `J.det / |J.det| ∈ {1, -1}` of `stationaryEndMap4 S.τ_end S.Φ_end`
is constant across the entire connected asymptotic end `exteriorBall3 S.R_end`. -/
lemma endMap_jacobian_sign_const4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    ∃ σ_end : ℝ,
      (σ_end = 1 ∨ σ_end = -1) ∧
      ∀ y ∈ exteriorBall3 S.R_end,
        let J := jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) (spacetimePoint4 0 y)
        J.det / |J.det| = σ_end := by
  let F : Vec4 → Vec4 := stationaryEndMap4 S.τ_end S.Φ_end
  let d : Vec3 → ℝ := fun y => (jacobianMat4 F (spacetimePoint4 0 y)).det
  have hd_ne : ∀ y ∈ exteriorBall3 S.R_end, d y ≠ 0 := by
    intro y hy
    have hx : spacetimePoint4 0 y ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
      change spatialProj4 (spacetimePoint4 0 y) ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_spacetimePoint4]
    exact (isUnit_det_jacobianMat4_stationaryEndMap4 S hx).ne_zero
  have hd_cont : ContinuousOn d (exteriorBall3 S.R_end) := by
    have hU : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
    have hF_cd := contDiffOn_stationaryEndMap4 S
    have hsp_cont : Continuous (fun y : Vec3 => spacetimePoint4 0 y) := by
      refine continuous_pi fun μ => Fin.cases continuous_const (fun i => ?_) μ
      exact continuous_apply i
    have hentry : ∀ μ a : Fin 4,
        ContinuousOn (fun y : Vec3 => jacobianMat4 F (spacetimePoint4 0 y) μ a)
          (exteriorBall3 S.R_end) := by
      intro μ a
      have hcd_p : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a (fun z => F z μ))
          (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
        contDiffOn_pderiv4_top a hU ((coordCLM4 μ).contDiff.comp_contDiffOn hF_cd)
      exact hcd_p.continuousOn.comp hsp_cont.continuousOn fun y hy => by
        change spatialProj4 (spacetimePoint4 0 y) ∈ exteriorBall3 S.R_end
        rwa [spatialProj4_spacetimePoint4]
    have hdet_eq : d = fun y => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, jacobianMat4 F (spacetimePoint4 0 y) (σ i) i := by
      ext y; unfold d; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => zsmul_eq_mul _ _
    rw [hdet_eq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hentry (σ i) i)
  let sgn : Vec3 → ℝ := fun y => d y / |d y|
  have hsgn_cont : ContinuousOn sgn (exteriorBall3 S.R_end) :=
    hd_cont.div hd_cont.abs fun y hy => abs_ne_zero.mpr (hd_ne y hy)
  have hsgn_cases : ∀ y ∈ exteriorBall3 S.R_end, sgn y = 1 ∨ sgn y = -1 := by
    intro y hy
    rcases lt_or_gt_of_ne (hd_ne y hy) with hlt | hgt
    · right; dsimp [sgn]; rw [abs_of_neg hlt]; field_simp [ne_of_lt hlt]
    · left; dsimp [sgn]; rw [abs_of_pos hgt]; exact div_self (ne_of_gt hgt)
  let y₀ : Vec3 := ![S.R_end + 1, 0, 0]
  have hy₀_off : y₀ ∈ {u ∈ exteriorBall3 S.R_end | u 0 ≠ 0 ∨ u 1 ≠ 0} := by
    refine ⟨?_, Or.inl (by simp [y₀]; linarith [S.R_end_pos])⟩
    change S.R_end ^ 2 < euclidNormSq3 y₀
    unfold euclidNormSq3
    simp only [y₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [S.R_end_pos]
  let σ_end : ℝ := sgn y₀
  refine ⟨σ_end, hsgn_cases y₀ hy₀_off.1, ?_⟩
  have hpc := isPathConnected_exteriorBall3_off_zAxis (le_of_lt S.R_end_pos)
  have hconst_off : ∀ y ∈ {u ∈ exteriorBall3 S.R_end | u 0 ≠ 0 ∨ u 1 ≠ 0}, sgn y = σ_end := by
    intro y hy
    obtain ⟨γ, hγ_in⟩ := hpc.joinedIn y₀ hy₀_off y hy
    let g_path : unitInterval → ℝ := fun t => sgn (γ t)
    have hg_cont : Continuous g_path :=
      (hsgn_cont.mono fun _ hu => hu.1).comp_continuous γ.continuous fun t => hγ_in t
    have hg_cases : ∀ t : unitInterval, g_path t = 1 ∨ g_path t = -1 :=
      fun t => hsgn_cases (γ t) (hγ_in t).1
    have hU_open : IsOpen (g_path ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hg_cont
    have hV_open : IsOpen (g_path ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hg_cont
    have hcov : (Set.univ : Set unitInterval) ⊆
        (g_path ⁻¹' Set.Ioi 0) ∪ (g_path ⁻¹' Set.Iio 0) := by
      intro t _
      rcases hg_cases t with h1 | hm1
      · left; change 0 < g_path t; linarith
      · right; change g_path t < 0; linarith
    have hg0 : g_path 0 = σ_end := by simp [g_path, σ_end]
    have hg1 : g_path 1 = sgn y := by simp [g_path]
    by_contra hne
    rcases hg_cases 0 with h0_pos | h0_neg <;> rcases hg_cases 1 with h1_pos | h1_neg
    · exact hne (hg1.symm.trans (h1_pos.trans (h0_pos.symm.trans hg0)))
    · obtain ⟨t, _, ht_both⟩ := isPreconnected_univ _ _ hU_open hV_open hcov
        ⟨0, Set.mem_univ _, by change 0 < g_path 0; linarith⟩
        ⟨1, Set.mem_univ _, by change g_path 1 < 0; linarith⟩
      exact absurd (lt_trans ht_both.1 ht_both.2) (lt_irrefl _)
    · obtain ⟨t, _, ht_both⟩ := isPreconnected_univ _ _ hU_open hV_open hcov
        ⟨1, Set.mem_univ _, by change 0 < g_path 1; linarith⟩
        ⟨0, Set.mem_univ _, by change g_path 0 < 0; linarith⟩
      exact absurd (lt_trans ht_both.1 ht_both.2) (lt_irrefl _)
    · exact hne (hg1.symm.trans (h1_neg.trans (h0_neg.symm.trans hg0)))
  intro y hy
  by_cases hoff : y 0 ≠ 0 ∨ y 1 ≠ 0
  · exact hconst_off y ⟨hy, hoff⟩
  · push Not at hoff
    -- Approximate `y = (0, 0, y₂)` by `y_n = (1 / (n + 1), 0, y₂) ∈ exteriorBall3 S.R_end`:
    let seq : ℕ → Vec3 := fun n => ![(1 : ℝ) / ((n : ℝ) + 1), 0, y 2]
    have hseq_off : ∀ n : ℕ, seq n ∈ {u ∈ exteriorBall3 S.R_end | u 0 ≠ 0 ∨ u 1 ≠ 0} := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨?_, Or.inl (ne_of_gt hpos)⟩
      change S.R_end ^ 2 < euclidNormSq3 (seq n)
      have hy_sq : S.R_end ^ 2 < euclidNormSq3 y := hy
      unfold euclidNormSq3 at hy_sq ⊢
      simp only [seq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hoff.1, hoff.2] at hy_sq ⊢
      nlinarith [sq_nonneg ((1 : ℝ) / ((n : ℝ) + 1))]
    have hseq_tend : Tendsto seq atTop (nhds y) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · change Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (y 0))
        rw [hoff.1]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (y 1))
        rw [hoff.2]; exact tendsto_const_nhds
      · exact tendsto_const_nhds
    have hsgn_tend : Tendsto (sgn ∘ seq) atTop (nhds (sgn y)) :=
      (hsgn_cont.continuousAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy)).tendsto.comp hseq_tend
    have hseq_eq : sgn ∘ seq = fun _ : ℕ => σ_end := by
      ext n; exact hconst_off (seq n) (hseq_off n)
    rw [hseq_eq] at hsgn_tend
    exact tendsto_nhds_unique hsgn_tend tendsto_const_nhds

/-! ### 2c. Near-Minkowski `4 × 4` determinant/inverse bounds & `3 × 3` Levi-Civita cross identity -/

lemma minkowskiMat4_mul_self : minkowskiMat4 * minkowskiMat4 = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiMat4, Matrix.mul_apply, Matrix.diagonal]

lemma minkowskiMat4_det : minkowskiMat4.det = -1 := by
  unfold minkowskiMat4
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Quantitative perturbation bounds for `M : Matrix (Fin 4) (Fin 4) ℝ` within `δ ≤ 1 / 2000`
of `minkowskiMat4`: `M.det ≤ -1 / 2`, `|M.det - (-1)| ≤ 768 * δ`, `|√(-M.det) - 1| ≤ 768 * δ`,
and `|M⁻¹ α β - minkowskiMat4 α β| ≤ 12288 * δ`. -/
lemma matrix4_near_minkowski_det_and_inv
    (M : Matrix (Fin 4) (Fin 4) ℝ) {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_small : δ ≤ 1 / 2000)
    (hM_diff : ∀ μ ν : Fin 4, |M μ ν - minkowskiMat4 μ ν| ≤ δ) :
    M.det ≤ -1 / 2 ∧
    |M.det - (-1)| ≤ 768 * δ ∧
    |Real.sqrt (-M.det) - 1| ≤ 768 * δ ∧
    ∀ α β : Fin 4, |M⁻¹ α β - minkowskiMat4 α β| ≤ 12288 * δ := by
  have hη_le : ∀ μ ν : Fin 4, |minkowskiMat4 μ ν| ≤ 1 := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4, Matrix.diagonal]
  have hM_le2 : ∀ μ ν : Fin 4, |M μ ν| ≤ 2 := by
    intro μ ν
    have hsplit : M μ ν = minkowskiMat4 μ ν + (M μ ν - minkowskiMat4 μ ν) := by ring
    calc |M μ ν|
        ≤ |minkowskiMat4 μ ν| + |M μ ν - minkowskiMat4 μ ν| := by
          conv_lhs => rw [hsplit]
          exact abs_add_le _ _
      _ ≤ 1 + δ := add_le_add (hη_le μ ν) (hM_diff μ ν)
      _ ≤ 2 := by linarith
  have hprod4_diff : ∀ (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ),
      |a₀| ≤ 2 → |a₁| ≤ 2 → |a₂| ≤ 2 → |a₃| ≤ 2 →
      |b₀| ≤ 2 → |b₁| ≤ 2 → |b₂| ≤ 2 → |b₃| ≤ 2 →
      |a₀ - b₀| ≤ δ → |a₁ - b₁| ≤ δ → |a₂ - b₂| ≤ δ → |a₃ - b₃| ≤ δ →
      |a₀ * a₁ * a₂ * a₃ - b₀ * b₁ * b₂ * b₃| ≤ 32 * δ := by
    intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hd0 hd1 hd2 hd3
    have htel :
        a₀ * a₁ * a₂ * a₃ - b₀ * b₁ * b₂ * b₃ =
        ((a₀ - b₀) * (a₁ * a₂ * a₃) + b₀ * (a₁ - b₁) * (a₂ * a₃)) +
        (b₀ * b₁ * (a₂ - b₂) * a₃ + b₀ * b₁ * b₂ * (a₃ - b₃)) := by ring
    rw [htel]
    have ht1 : |(a₀ - b₀) * (a₁ * a₂ * a₃)| ≤ 8 * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      have h8 : |a₁| * |a₂| * |a₃| ≤ 8 := by
        calc |a₁| * |a₂| * |a₃| ≤ (2 * 2) * 2 :=
              mul_le_mul (mul_le_mul ha1 ha2 (abs_nonneg _) (by norm_num)) ha3 (abs_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      calc |a₀ - b₀| * (|a₁| * |a₂| * |a₃|) ≤ δ * 8 :=
            mul_le_mul hd0 h8 (by positivity) hδ_nn
        _ = 8 * δ := by ring
    have ht2 : |b₀ * (a₁ - b₁) * (a₂ * a₃)| ≤ 8 * δ := by
      have hr : b₀ * (a₁ - b₁) * (a₂ * a₃) = (a₁ - b₁) * (b₀ * a₂ * a₃) := by ring
      rw [hr, abs_mul, abs_mul, abs_mul]
      have h8 : |b₀| * |a₂| * |a₃| ≤ 8 := by
        calc |b₀| * |a₂| * |a₃| ≤ (2 * 2) * 2 :=
              mul_le_mul (mul_le_mul hb0 ha2 (abs_nonneg _) (by norm_num)) ha3 (abs_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      calc |a₁ - b₁| * (|b₀| * |a₂| * |a₃|) ≤ δ * 8 :=
            mul_le_mul hd1 h8 (by positivity) hδ_nn
        _ = 8 * δ := by ring
    have ht3 : |b₀ * b₁ * (a₂ - b₂) * a₃| ≤ 8 * δ := by
      have hr : b₀ * b₁ * (a₂ - b₂) * a₃ = (a₂ - b₂) * (b₀ * b₁ * a₃) := by ring
      rw [hr, abs_mul, abs_mul, abs_mul]
      have h8 : |b₀| * |b₁| * |a₃| ≤ 8 := by
        calc |b₀| * |b₁| * |a₃| ≤ (2 * 2) * 2 :=
              mul_le_mul (mul_le_mul hb0 hb1 (abs_nonneg _) (by norm_num)) ha3 (abs_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      calc |a₂ - b₂| * (|b₀| * |b₁| * |a₃|) ≤ δ * 8 :=
            mul_le_mul hd2 h8 (by positivity) hδ_nn
        _ = 8 * δ := by ring
    have ht4 : |b₀ * b₁ * b₂ * (a₃ - b₃)| ≤ 8 * δ := by
      have hr : b₀ * b₁ * b₂ * (a₃ - b₃) = (a₃ - b₃) * (b₀ * b₁ * b₂) := by ring
      rw [hr, abs_mul, abs_mul, abs_mul]
      have h8 : |b₀| * |b₁| * |b₂| ≤ 8 := by
        calc |b₀| * |b₁| * |b₂| ≤ (2 * 2) * 2 :=
              mul_le_mul (mul_le_mul hb0 hb1 (abs_nonneg _) (by norm_num)) hb2 (abs_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      calc |a₃ - b₃| * (|b₀| * |b₁| * |b₂|) ≤ δ * 8 :=
            mul_le_mul hd3 h8 (by positivity) hδ_nn
        _ = 8 * δ := by ring
    calc |((a₀ - b₀) * (a₁ * a₂ * a₃) + b₀ * (a₁ - b₁) * (a₂ * a₃)) +
            (b₀ * b₁ * (a₂ - b₂) * a₃ + b₀ * b₁ * b₂ * (a₃ - b₃))|
        ≤ |(a₀ - b₀) * (a₁ * a₂ * a₃) + b₀ * (a₁ - b₁) * (a₂ * a₃)| +
          |b₀ * b₁ * (a₂ - b₂) * a₃ + b₀ * b₁ * b₂ * (a₃ - b₃)| := abs_add_le _ _
      _ ≤ (|(a₀ - b₀) * (a₁ * a₂ * a₃)| + |b₀ * (a₁ - b₁) * (a₂ * a₃)|) +
          (|b₀ * b₁ * (a₂ - b₂) * a₃| + |b₀ * b₁ * b₂ * (a₃ - b₃)|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ 32 * δ := by linarith
  have hdet_diff : |M.det - (-1)| ≤ 768 * δ := by
    rw [← minkowskiMat4_det, Matrix.det_apply M, Matrix.det_apply minkowskiMat4,
        ← Finset.sum_sub_distrib]
    calc |∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M (σ i) i -
             (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, minkowskiMat4 (σ i) i)|
        ≤ ∑ σ : Equiv.Perm (Fin 4),
            |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M (σ i) i -
             (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, minkowskiMat4 (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (32 * δ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign_abs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · simp [h1]
            · simp [hm1]
          have hsmul :
              (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 4, M (σ i) i) -
              (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 4, minkowskiMat4 (σ i) i) =
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ((∏ i : Fin 4, M (σ i) i) - (∏ i : Fin 4, minkowskiMat4 (σ i) i)) := by
            simp [zsmul_eq_mul, mul_sub]
          rw [hsmul, abs_mul, hsign_abs, one_mul]
          simp only [Fin.prod_univ_four]
          exact hprod4_diff _ _ _ _ _ _ _ _
            (hM_le2 _ _) (hM_le2 _ _) (hM_le2 _ _) (hM_le2 _ _)
            (le_trans (hη_le _ _) (by norm_num)) (le_trans (hη_le _ _) (by norm_num))
            (le_trans (hη_le _ _) (by norm_num)) (le_trans (hη_le _ _) (by norm_num))
            (hM_diff _ _) (hM_diff _ _) (hM_diff _ _) (hM_diff _ _)
      _ = 768 * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num; ring
  have hdet_le : M.det ≤ -1 / 2 := by
    have h1 := (abs_le.mp hdet_diff).2
    linarith
  have hsdet_diff : |Real.sqrt (-M.det) - 1| ≤ 768 * δ := by
    have hneg_pos : 0 < -M.det := by linarith
    have hs_pos : 0 < Real.sqrt (-M.det) := Real.sqrt_pos.mpr hneg_pos
    have hdenom : (1 : ℝ) ≤ Real.sqrt (-M.det) + 1 := by linarith
    have hident : Real.sqrt (-M.det) - 1 = (-(M.det - (-1))) / (Real.sqrt (-M.det) + 1) := by
      have hsq : (Real.sqrt (-M.det)) ^ 2 = -M.det := Real.sq_sqrt (le_of_lt hneg_pos)
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hdenom)]
      linarith
    rw [hident, abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hdenom)]
    exact le_trans (div_le_self (abs_nonneg _) hdenom) hdet_diff
  -- Bound `|M⁻¹ α β| ≤ 768` via `M⁻¹ = (M.det)⁻¹ • M.adjugate`:
  have hdet_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by linarith)
  have hupd_le2 : ∀ α β i j : Fin 4, |M.updateRow β (Pi.single α 1) i j| ≤ 2 := by
    intro α β i j
    by_cases hi : i = β
    · subst hi; rw [Matrix.updateRow_self]
      by_cases hj : j = α
      · subst hj; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hj]; norm_num
    · rw [Matrix.updateRow_ne hi]; exact hM_le2 i j
  have hadj_le : ∀ α β : Fin 4, |M.adjugate α β| ≤ 384 := by
    intro α β
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M.updateRow β (Pi.single α 1) (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin 4),
            |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M.updateRow β (Pi.single α 1) (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (16 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign_abs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · simp [h1]
            · simp [hm1]
          rw [zsmul_eq_mul, abs_mul, hsign_abs, one_mul, Fin.prod_univ_four,
              abs_mul, abs_mul, abs_mul]
          have h01 : |M.updateRow β (Pi.single α 1) (σ 0) 0| *
              |M.updateRow β (Pi.single α 1) (σ 1) 1| ≤ 4 := by
            calc _ ≤ (2 : ℝ) * 2 :=
                  mul_le_mul (hupd_le2 α β _ _) (hupd_le2 α β _ _) (abs_nonneg _) (by norm_num)
              _ = 4 := by norm_num
          have h012 : |M.updateRow β (Pi.single α 1) (σ 0) 0| *
              |M.updateRow β (Pi.single α 1) (σ 1) 1| *
              |M.updateRow β (Pi.single α 1) (σ 2) 2| ≤ 8 := by
            calc _ ≤ (4 : ℝ) * 2 :=
                  mul_le_mul h01 (hupd_le2 α β _ _) (abs_nonneg _) (by norm_num)
              _ = 8 := by norm_num
          calc _ ≤ (8 : ℝ) * 2 :=
                mul_le_mul h012 (hupd_le2 α β _ _) (abs_nonneg _) (by norm_num)
            _ = 16 := by norm_num
      _ = 384 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num
  have hinv_le : ∀ α β : Fin 4, |M⁻¹ α β| ≤ 768 := by
    intro α β
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    have hdet_abs_ge : (1 / 2 : ℝ) ≤ |M.det| := by
      rw [abs_of_neg (by linarith)]; linarith
    calc |M.det|⁻¹ * |M.adjugate α β|
        ≤ (1 / 2 : ℝ)⁻¹ * 384 :=
          mul_le_mul (inv_anti₀ (by norm_num) hdet_abs_ge) (hadj_le α β) (abs_nonneg _) (by norm_num)
      _ = 768 := by norm_num
  have hinv_diff : ∀ α β : Fin 4, |M⁻¹ α β - minkowskiMat4 α β| ≤ 12288 * δ := by
    have hmat_id : M⁻¹ - minkowskiMat4 = M⁻¹ * (minkowskiMat4 - M) * minkowskiMat4 := by
      symm
      calc M⁻¹ * (minkowskiMat4 - M) * minkowskiMat4
          = M⁻¹ * (minkowskiMat4 * minkowskiMat4) - (M⁻¹ * M) * minkowskiMat4 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = M⁻¹ - minkowskiMat4 := by
            rw [minkowskiMat4_mul_self, Matrix.nonsing_inv_mul M hdet_unit,
              Matrix.mul_one, Matrix.one_mul]
    intro α β
    have hentry := congr_fun (congr_fun hmat_id α) β
    simp only [Matrix.sub_apply, Matrix.mul_apply] at hentry
    rw [hentry]
    have hexp :
        (∑ ν : Fin 4, (∑ μ : Fin 4, M⁻¹ α μ * (minkowskiMat4 μ ν - M μ ν)) * minkowskiMat4 ν β) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, M⁻¹ α μ * (minkowskiMat4 μ ν - M μ ν) * minkowskiMat4 ν β := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    rw [hexp]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4, M⁻¹ α μ * (minkowskiMat4 μ ν - M μ ν) * minkowskiMat4 ν β|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |M⁻¹ α μ * (minkowskiMat4 μ ν - M μ ν) * minkowskiMat4 ν β| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (768 * δ * 1) := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul, abs_sub_comm]
          exact mul_le_mul
            (mul_le_mul (hinv_le α μ) (hM_diff μ ν) (abs_nonneg _) (by norm_num))
            (hη_le ν β) (abs_nonneg _) (by positivity)
      _ = 12288 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num; ring
  exact ⟨hdet_le, hdet_diff, hsdet_diff, hinv_diff⟩

/-- Exact `3 × 3` Levi-Civita determinant identity for spatial cross products under any linear
transformation `R : Matrix (Fin 3) (Fin 3) ℝ`. -/
lemma sum_leviCivita3_mulVec_eq_det
    (R : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3) (a : Fin 3) :
    (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
      leviCivita4 0 j.succ l.succ k.succ * (R.mulVec u) j * (R.mulVec v) l * R k a) =
    R.det * ∑ p : Fin 3, ∑ q : Fin 3, leviCivita4 0 p.succ q.succ a.succ * u p * v q := by
  fin_cases a <;>
    simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.mulVec, dotProduct,
      leviCivita4, Fin.isValue, Fin.succ, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;>
    ring

lemma det_cases_of_transpose_mul_self_eq_one3
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) :
    R.det = 1 ∨ R.det = -1 := by
  have hsq : R.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  exact sq_eq_one_iff.mp hsq

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
