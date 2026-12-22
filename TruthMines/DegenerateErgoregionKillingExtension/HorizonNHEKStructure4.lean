module

public import TruthMines.DegenerateErgoregionKillingExtension.HorizonNHEKGeometry4

/-!
# Bochner Polar Linearization, Rotation Weight `±1`, and Connected Regular Horizon Locus at `κ = 0`

Establishes the polar `S¹`-linearization and regular-locus topology on the `S¹`-invariant horizon
cross-section `unitSphere3` of any smooth (`C^∞`, non-analytic) 4D stationary pure-vacuum exterior
spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **`2π`-Periodic `O(2)` Subgroup Classification & Tangent Isometry of `S.sphereFlow3`**:
   Classifies smooth `2π`-periodic one-parameter orthogonal matrix subgroups (`so2_hom_eq_rot_int`)
   and proves that `S.sphereFlow3` acts by `S.sphereMetric3`-isometries on tangent spaces of
   `unitSphere3` while preserving `S.sphereGen3`.
2. **Bochner Polar Linearization, Rotation Weight `m = ±1`, and Path-Connected Regular Locus**:
   Combines `killing_eq_on_connected_of_jet_eq` with finite-sum Cartan–Bochner clopenness
   (`no_subperiod_fixed_jet4`) to rule out `|m| ≥ 2` and establish `m = ±1` at every zero of
   `S.sphereGen3` on `unitSphere3`, constructs the `3D`-extended Bochner chart (`bochner_pole_curve`)
   via `ContDiffAt.toOpenPartialHomeomorph`, and proves finiteness of `{u ∈ S² | Ẑ(u) = 0}` together
   with density and path-connectedness of `S.regSphere3 = {u ∈ S² | Ẑ(u) ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. `3D` orientation algebra, `S¹` tangent isometry, and `SO(2)` subgroup classification -/

/-- Scalar triple product `det [a, b, c]` of three vectors in `ℝ³`. -/
def det3 (a b c : Vec3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Euclidean cross product `a × b` in `ℝ³`. -/
def cross3 (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Three-column `3 × 3` matrix `[a | b | c]` whose columns are `a, b, c ∈ ℝ³`. -/
def colMat3 (a b c : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j with
    | 0 => a i
    | 1 => b i
    | 2 => c i

lemma det_colMat3 (a b c : Vec3) :
    (colMat3 a b c).det = det3 a b c := by
  simp only [colMat3, det3, Matrix.det_fin_three, Matrix.of_apply]
  ring

lemma dot_cross3_left (a b : Vec3) :
    (∑ i : Fin 3, a i * cross3 a b i) = 0 := by
  simp only [cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Vec3) 2 =
      a 0 * b 1 - a 1 * b 0 := rfl
  rw [h2]
  ring

lemma dot_cross3_right (a b : Vec3) :
    (∑ i : Fin 3, b i * cross3 a b i) = 0 := by
  simp only [cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Vec3) 2 =
      a 0 * b 1 - a 1 * b 0 := rfl
  rw [h2]
  ring

lemma det3_eq_dot_cross3 (a b c : Vec3) :
    det3 a b c = ∑ i : Fin 3, c i * cross3 a b i := by
  simp only [det3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Vec3) 2 =
      a 0 * b 1 - a 1 * b 0 := rfl
  rw [h2]
  ring

lemma euclidNormSq3_cross3 (a b : Vec3) :
    euclidNormSq3 (cross3 a b) =
      euclidNormSq3 a * euclidNormSq3 b - (∑ i : Fin 3, a i * b i) ^ 2 := by
  simp only [euclidNormSq3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Vec3) 2 =
      a 0 * b 1 - a 1 * b 0 := rfl
  rw [h2]
  ring

/-- Standard `2 × 2` rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

lemma rotMat2_zero : rotMat2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat2]

lemma rotMat2_add (θ₁ θ₂ : ℝ) : rotMat2 (θ₁ + θ₂) = rotMat2 θ₁ * rotMat2 θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rotMat2_neg_mul (θ : ℝ) : rotMat2 (-θ) * rotMat2 θ = 1 := by
  rw [← rotMat2_add, neg_add_cancel, rotMat2_zero]

lemma rotMat2_mul_neg (θ : ℝ) : rotMat2 θ * rotMat2 (-θ) = 1 := by
  rw [← rotMat2_add, add_neg_cancel, rotMat2_zero]

/-- Classification of smooth `2π`-periodic one-parameter orthogonal subgroups `ℝ → O(2)`:
any differentiable homomorphism `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` with `A(0) = I`,
`A(α + β) = A(α) A(β)`, `A(α)ᵀ A(α) = I`, and `A(2π) = I` has the form `A(α) = rotMat2 (m α)`
for an integer `m : ℤ`. -/
lemma so2_hom_eq_rot_int {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdiff : ∀ i j : Fin 2, Differentiable ℝ (fun α => A α i j))
    (hzero : A 0 = 1)
    (hadd : ∀ α β : ℝ, A (α + β) = A α * A β)
    (horth : ∀ α : ℝ, (A α)ᵀ * A α = 1)
    (hper : A (2 * Real.pi) = 1) :
    ∃ m : ℤ, ∀ α : ℝ, A α = rotMat2 ((m : ℝ) * α) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => deriv (fun α => A α i j) 0
  have hB_hd : ∀ i j : Fin 2, HasDerivAt (fun α => A α i j) (B i j) 0 :=
    fun i j => (hdiff i j 0).hasDerivAt
  -- Skew-symmetry `Bᵀ + B = 0` from differentiating `(A α)ᵀ * A α = 1` at `α = 0`
  have hB_skew : ∀ i j : Fin 2, B j i + B i j = 0 := by
    intro i j
    have hprod_d : HasDerivAt (fun α => ∑ k : Fin 2, A α k i * A α k j)
        (∑ k : Fin 2, (B k i * A 0 k j + A 0 k i * B k j)) 0 :=
      HasDerivAt.fun_sum fun k _ => (hB_hd k i).fun_mul (hB_hd k j)
    have hconst : (fun α => ∑ k : Fin 2, A α k i * A α k j) =
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      ext α
      have h1 := congr_fun (congr_fun (horth α) i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h1
    rw [hconst] at hprod_d
    have h0 := hprod_d.unique (hasDerivAt_const (0 : ℝ) _)
    rw [hzero] at h0
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.one_apply] at h0 ⊢ <;> linarith
  have hB00 : B 0 0 = 0 := by have := hB_skew 0 0; linarith
  have hB11 : B 1 1 = 0 := by have := hB_skew 1 1; linarith
  let c_rot : ℝ := B 1 0
  have hB01 : B 0 1 = -c_rot := by
    have := hB_skew 0 1
    dsimp only [c_rot]
    linarith
  -- Differential equation `d/dα (A α i j) = (A α * B) i j` everywhere
  have hA_deriv : ∀ (α₀ : ℝ) (i j : Fin 2),
      HasDerivAt (fun α => A α i j) ((A α₀ * B) i j) α₀ := by
    intro α₀ i j
    have hshift : HasDerivAt (fun s : ℝ => A (α₀ + s) i j) ((A α₀ * B) i j) 0 := by
      have heq : (fun s : ℝ => A (α₀ + s) i j) =
          fun s : ℝ => ∑ k : Fin 2, A α₀ i k * A s k j := by
        ext s
        have h1 := congr_fun (congr_fun (hadd α₀ s) i) j
        simpa [Matrix.mul_apply] using h1
      rw [heq]
      have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2)))
        fun k _ => (hB_hd k j).const_mul (A α₀ i k)
      simpa [Matrix.mul_apply] using hd
    rw [hasDerivAt_iff_tendsto_slope_zero] at hshift ⊢
    simpa only [zero_add, add_zero] using hshift
  -- Derivative of `rotMat2 (-c_rot * α)` is `- B * rotMat2 (-c_rot * α)`
  have hR_deriv : ∀ (α₀ : ℝ) (k j : Fin 2),
      HasDerivAt (fun α => rotMat2 (-c_rot * α) k j)
        (-(B * rotMat2 (-c_rot * α₀)) k j) α₀ := by
    intro α₀ k j
    have hlin : HasDerivAt (fun α : ℝ => -c_rot * α) (-c_rot) α₀ := by
      simpa using (hasDerivAt_id α₀).const_mul (-c_rot)
    have hcos_d : HasDerivAt (fun α : ℝ => Real.cos (-c_rot * α))
        (c_rot * Real.sin (-c_rot * α₀)) α₀ := by
      have hc := HasFDerivAt.comp_hasDerivAt α₀ (l := Real.cos)
        (f := fun α : ℝ => -c_rot * α) (Real.hasDerivAt_cos (-c_rot * α₀)).hasFDerivAt hlin
      have hval : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (-c_rot * α₀))) (-c_rot) =
          c_rot * Real.sin (-c_rot * α₀) := by
        simp
      change HasDerivAt (fun α : ℝ => Real.cos (-c_rot * α)) _ α₀ at hc
      rwa [hval] at hc
    have hsin_d : HasDerivAt (fun α : ℝ => Real.sin (-c_rot * α))
        (-c_rot * Real.cos (-c_rot * α₀)) α₀ := by
      have hs := HasFDerivAt.comp_hasDerivAt α₀ (l := Real.sin)
        (f := fun α : ℝ => -c_rot * α) (Real.hasDerivAt_sin (-c_rot * α₀)).hasFDerivAt hlin
      have hval : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (-c_rot * α₀))) (-c_rot) =
          -c_rot * Real.cos (-c_rot * α₀) := by
        simp
      change HasDerivAt (fun α : ℝ => Real.sin (-c_rot * α)) _ α₀ at hs
      rwa [hval] at hs
    fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hentry : -(B * rotMat2 (-c_rot * α₀)) 0 0 = c_rot * Real.sin (-c_rot * α₀) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hB00, hB01, rotMat2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hentry]
      simpa [rotMat2] using hcos_d
    · have hentry : -(B * rotMat2 (-c_rot * α₀)) 0 1 = -(-c_rot * Real.cos (-c_rot * α₀)) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hB00, hB01, rotMat2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hentry]
      have hneg := hsin_d.fun_neg
      simpa [rotMat2] using hneg
    · have hentry : -(B * rotMat2 (-c_rot * α₀)) 1 0 = -c_rot * Real.cos (-c_rot * α₀) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hB11, c_rot, rotMat2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hentry]
      simpa [rotMat2] using hsin_d
    · have hentry : -(B * rotMat2 (-c_rot * α₀)) 1 1 = c_rot * Real.sin (-c_rot * α₀) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hB11, c_rot, rotMat2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hentry]
      simpa [rotMat2] using hcos_d
  -- `M(α) := A α * rotMat2 (-c_rot * α)` is constant (`= 1`)
  have hM_eq_one : ∀ α : ℝ, A α * rotMat2 (-c_rot * α) = 1 := by
    intro α
    ext i j
    let f : ℝ → ℝ := fun t => (A t * rotMat2 (-c_rot * t)) i j
    have hf_d : ∀ t : ℝ, HasDerivAt f 0 t := by
      intro t
      have heq : f = fun s => ∑ k : Fin 2, A s i k * rotMat2 (-c_rot * s) k j := by
        ext s; simp [f, Matrix.mul_apply]
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun k _ =>
        (hA_deriv t i k).fun_mul (hR_deriv t k j)
      have hzero_sum :
          (∑ k : Fin 2,
            ((A t * B) i k * rotMat2 (-c_rot * t) k j +
              A t i k * -(B * rotMat2 (-c_rot * t)) k j)) = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rwa [hzero_sum] at hsum
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hf_d t).differentiableAt) (fun t => (hf_d t).deriv) α 0
    dsimp only [f] at hconst
    rw [hzero, mul_zero, rotMat2_zero, mul_one] at hconst
    exact hconst
  have hA_eq_rot : ∀ α : ℝ, A α = rotMat2 (c_rot * α) := by
    intro α
    have h1 := congr_arg (fun M => M * rotMat2 (c_rot * α)) (hM_eq_one α)
    rw [Matrix.mul_assoc, show -c_rot * α = -(c_rot * α) by ring,
        rotMat2_neg_mul, mul_one, one_mul] at h1
    exact h1
  -- Evaluate at `α = 2π` to deduce `c_rot ∈ ℤ`
  have h2pi := (hA_eq_rot (2 * Real.pi)).symm.trans hper
  have hsin0 : Real.sin (c_rot * (2 * Real.pi)) = 0 := by
    have := congr_fun (congr_fun h2pi 1) 0
    simpa [rotMat2] using this
  have hcos1 : Real.cos (c_rot * (2 * Real.pi)) = 1 := by
    have := congr_fun (congr_fun h2pi 0) 0
    simpa [rotMat2] using this
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
  -- `n * π = c_rot * (2π)`; check `n` must be even since `cos(n * π) = 1`
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m, fun α => ?_⟩
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hc_eq : c_rot = (m : ℝ) := by
      push_cast at hn
      apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hpi_ne)
      linarith
    rw [hA_eq_rot, hc_eq]
  · exfalso
    rw [← hn] at hcos1
    push_cast at hcos1
    have hodd_cos : Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (m : ℝ) + 1) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by ring]
      have hper_cos : Real.cos (Real.pi + (m : ℝ) * (2 * Real.pi)) = Real.cos Real.pi := by
        simp
      rw [hper_cos, Real.cos_pi]
    linarith

namespace RotatingDegenerateVacuumExterior4

lemma contDiffAt_sphereFlow3_fixed_angle (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (S.sphereFlow3 α) u := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
    isOpen_univ.prod S.isOpen_sphereShell3
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (α, u) :=
    S.contDiffOn_sphereFlow3.contDiffAt (hopen.mem_nhds ⟨trivial, hu⟩)
  exact hp.comp u (contDiffAt_const.prodMk contDiffAt_id)

lemma fderiv_sphereFlow3_tangent (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ unitSphere3) {v : Vec3}
    (horth : (∑ i : Fin 3, u i * v i) = 0) :
    (∑ i : Fin 3, S.sphereFlow3 α u i * (fderiv ℝ (S.sphereFlow3 α) u v) i) = 0 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hdiff : DifferentiableAt ℝ (S.sphereFlow3 α) u :=
    ((S.contDiffAt_sphereFlow3_fixed_angle α hsh).of_le (by simp)).differentiableAt one_ne_zero
  let w : Vec3 := fderiv ℝ (S.sphereFlow3 α) u v
  have hγ : HasDerivAt (fun t : ℝ => S.sphereFlow3 α (unitSphere3Curve u v t)) w 0 := by
    have hat : HasFDerivAt (S.sphereFlow3 α) (fderiv ℝ (S.sphereFlow3 α) u)
        (unitSphere3Curve u v 0) := by
      rw [unitSphere3Curve_zero]; exact hdiff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 α)
      (f := unitSphere3Curve u v) hat (hasDerivAt_unitSphere3Curve u v)
  have hnorm_d : HasDerivAt
      (fun t : ℝ => euclidNormSq3 (S.sphereFlow3 α (unitSphere3Curve u v t)))
      (∑ i : Fin 3, 2 * S.sphereFlow3 α u i * w i) 0 := by
    unfold euclidNormSq3
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi : HasDerivAt (fun t : ℝ => S.sphereFlow3 α (unitSphere3Curve u v t) i) (w i) 0 :=
      (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hp := hi.fun_mul hi
    rw [unitSphere3Curve_zero] at hp
    have hsq : (fun t : ℝ => (S.sphereFlow3 α (unitSphere3Curve u v t) i) ^ 2) =
        fun t : ℝ => S.sphereFlow3 α (unitSphere3Curve u v t) i *
          S.sphereFlow3 α (unitSphere3Curve u v t) i := by
      ext t; ring
    rw [hsq]
    convert hp using 1
    ring
  have hconst : (fun t : ℝ => euclidNormSq3 (S.sphereFlow3 α (unitSphere3Curve u v t))) =
      fun _ => (1 : ℝ) := by
    ext t
    exact S.sphereFlow3_preserves_unitSphere3 α (unitSphere3Curve_mem hu horth t)
  rw [hconst] at hnorm_d
  have h0 := hnorm_d.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have htwo : (∑ i : Fin 3, 2 * S.sphereFlow3 α u i * w i) =
      2 * (∑ i : Fin 3, S.sphereFlow3 α u i * w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma fderiv_Φ_col_tangEmbedVec4 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ unitSphere3) {v : Vec3}
    (horth : (∑ i : Fin 3, u i * v i) = 0) :
    fderiv ℝ (S.Φ_col α) (S.horizonEmbed4 u) (S.tangEmbedVec4 u v) =
      S.tangEmbedVec4 (S.sphereFlow3 α u) (fderiv ℝ (S.sphereFlow3 α) u v) := by
  let p := S.horizonEmbed4 u
  let u' := S.sphereFlow3 α u
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hsh' : u' ∈ S.sphereShell3 := S.sphereFlow3_maps_shell α hsh
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hΦ_diff : DifferentiableAt ℝ (S.Φ_col α) p := by
    let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
    have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
    have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2)
        ((Set.univ : Set ℝ) ×ˢ Ucol) :=
      contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
    have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) (α, p) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hp_col⟩)
    exact ((hp_cd.comp p (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hemb_u_diff : DifferentiableAt ℝ S.horizonEmbed4 u :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hemb_u'_diff : DifferentiableAt ℝ S.horizonEmbed4 u' :=
    ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh')).of_le
      (by simp)).differentiableAt one_ne_zero
  have hflow_diff : DifferentiableAt ℝ (S.sphereFlow3 α) u :=
    ((S.contDiffAt_sphereFlow3_fixed_angle α hsh).of_le (by simp)).differentiableAt one_ne_zero
  have hd_emb : HasDerivAt (fun t : ℝ => S.horizonEmbed4 (unitSphere3Curve u v t))
      (fderiv ℝ S.horizonEmbed4 u v) 0 := by
    have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 u)
        (unitSphere3Curve u v 0) := by
      rw [unitSphere3Curve_zero]; exact hemb_u_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
      (f := unitSphere3Curve u v) hat (hasDerivAt_unitSphere3Curve u v)
  have hd_lhs : HasDerivAt
      (fun t : ℝ => S.Φ_col α (S.horizonEmbed4 (unitSphere3Curve u v t)))
      (fderiv ℝ (S.Φ_col α) p (fderiv ℝ S.horizonEmbed4 u v)) 0 := by
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) p)
        (S.horizonEmbed4 (unitSphere3Curve u v 0)) := by
      rw [unitSphere3Curve_zero]; exact hΦ_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.Φ_col α)
      (f := fun t : ℝ => S.horizonEmbed4 (unitSphere3Curve u v t)) hat hd_emb
  have hd_flow : HasDerivAt (fun t : ℝ => S.sphereFlow3 α (unitSphere3Curve u v t))
      (fderiv ℝ (S.sphereFlow3 α) u v) 0 := by
    have hat : HasFDerivAt (S.sphereFlow3 α) (fderiv ℝ (S.sphereFlow3 α) u)
        (unitSphere3Curve u v 0) := by
      rw [unitSphere3Curve_zero]; exact hflow_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 α)
      (f := unitSphere3Curve u v) hat (hasDerivAt_unitSphere3Curve u v)
  have hd_rhs : HasDerivAt
      (fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 α (unitSphere3Curve u v t)))
      (fderiv ℝ S.horizonEmbed4 u' (fderiv ℝ (S.sphereFlow3 α) u v)) 0 := by
    have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 u')
        (S.sphereFlow3 α (unitSphere3Curve u v 0)) := by
      rw [unitSphere3Curve_zero]; exact hemb_u'_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
      (f := fun t : ℝ => S.sphereFlow3 α (unitSphere3Curve u v t)) hat hd_flow
  have heq_curves :
      (fun t : ℝ => S.Φ_col α (S.horizonEmbed4 (unitSphere3Curve u v t))) =
      fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 α (unitSphere3Curve u v t)) := by
    ext t μ
    rw [S.Φ_col_horizonEmbed4 α (S.unitSphere3_sub_sphereShell3 (unitSphere3Curve_mem hu horth t))]
  rw [heq_curves] at hd_lhs
  have htp_v : tangProj3 u v = v := tangProj3_eq_self_of_orth horth
  have htp_w : tangProj3 u' (fderiv ℝ (S.sphereFlow3 α) u v) = fderiv ℝ (S.sphereFlow3 α) u v :=
    tangProj3_eq_self_of_orth (S.fderiv_sphereFlow3_tangent α hu horth)
  unfold tangEmbedVec4
  rw [htp_v, htp_w]
  exact hd_lhs.unique hd_rhs

lemma sphereFlow3_isometry_tangent (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ unitSphere3) {v w : Vec3}
    (hv : (∑ i : Fin 3, u i * v i) = 0) (hw : (∑ i : Fin 3, u i * w i) = 0) :
    bilinForm3 (S.sphereMetric3 (S.sphereFlow3 α u))
      (fderiv ℝ (S.sphereFlow3 α) u v) (fderiv ℝ (S.sphereFlow3 α) u w) =
      bilinForm3 (S.sphereMetric3 u) v w := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hp_col : S.horizonEmbed4 u ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hv' := S.fderiv_sphereFlow3_tangent α hu hv
  have hw' := S.fderiv_sphereFlow3_tangent α hu hw
  rw [S.bilinForm3_sphereMetric3, S.bilinForm3_sphereMetric3,
      hv, hw, hv', hw', mul_zero, zero_add, zero_add,
      ← S.fderiv_Φ_col_tangEmbedVec4 α hu hv,
      ← S.fderiv_Φ_col_tangEmbedVec4 α hu hw,
      ← S.Φ_col_horizonEmbed4 α hsh,
      S.Φ_col_isometry α hp_col]

lemma fderiv_sphereFlow3_sphereGen3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {u : Vec3} (hu : u ∈ S.sphereShell3) :
    fderiv ℝ (S.sphereFlow3 α) u (S.sphereGen3 u) = S.sphereGen3 (S.sphereFlow3 α u) := by
  have hu' : S.sphereFlow3 α u ∈ S.sphereShell3 := S.sphereFlow3_maps_shell α hu
  have hflow_diff : DifferentiableAt ℝ (S.sphereFlow3 α) u :=
    ((S.contDiffAt_sphereFlow3_fixed_angle α hu).of_le (by simp)).differentiableAt one_ne_zero
  have hgen_u : HasDerivAt (fun s : ℝ => S.sphereFlow3 s u) (S.sphereGen3 u) 0 := by
    have h0 := S.hasDerivAt_sphereFlow3 hu 0
    rwa [← S.sphereGen3_eq_fderiv hu] at h0
  have hgen_u' : HasDerivAt (fun s : ℝ => S.sphereFlow3 s (S.sphereFlow3 α u))
      (S.sphereGen3 (S.sphereFlow3 α u)) 0 := by
    have h0 := S.hasDerivAt_sphereFlow3 hu' 0
    rwa [← S.sphereGen3_eq_fderiv hu'] at h0
  have hlhs : HasDerivAt (fun s : ℝ => S.sphereFlow3 α (S.sphereFlow3 s u))
      (fderiv ℝ (S.sphereFlow3 α) u (S.sphereGen3 u)) 0 := by
    have hat : HasFDerivAt (S.sphereFlow3 α) (fderiv ℝ (S.sphereFlow3 α) u)
        (S.sphereFlow3 0 u) := by
      rw [S.sphereFlow3_zero hu]; exact hflow_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 α)
      (f := fun s : ℝ => S.sphereFlow3 s u) hat hgen_u
  have hev : (fun s : ℝ => S.sphereFlow3 α (S.sphereFlow3 s u)) =
      fun s : ℝ => S.sphereFlow3 s (S.sphereFlow3 α u) := by
    ext s i
    rw [← S.sphereFlow3_add α s hu, add_comm α s, S.sphereFlow3_add s α hu]
  rw [hev] at hlhs
  exact hlhs.unique hgen_u'

/-- Existence of a positively oriented `S.sphereMetric3 u`-orthonormal frame `(e₁, e₂)` of `T_u S²`
at any `u ∈ unitSphere3`, satisfying `√(det (sphereMetric3 u)) * det3 u e₁ e₂ = 1`. -/
lemma exists_oriented_orthonormal_tangent_frame (S : RotatingDegenerateVacuumExterior4)
    {u : Vec3} (hu : u ∈ unitSphere3) :
    ∃ e₁ e₂ : Vec3,
      (∑ i : Fin 3, u i * e₁ i) = 0 ∧
      (∑ i : Fin 3, u i * e₂ i) = 0 ∧
      quadForm3 (S.sphereMetric3 u) e₁ = 1 ∧
      quadForm3 (S.sphereMetric3 u) e₂ = 1 ∧
      bilinForm3 (S.sphereMetric3 u) e₁ e₂ = 0 ∧
      0 < det3 u e₁ e₂ ∧
      Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂ = 1 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hsymm : (S.sphereMetric3 u).IsSymm := S.sphereMetric3_symm hsh
  have hu_norm : euclidNormSq3 u = 1 := hu
  have hu_dot : (∑ i : Fin 3, u i * u i) = 1 := by
    simpa [euclidNormSq3, sq] using hu_norm
  -- Pick `v₀` not collinear with `u`
  let v₀ : Vec3 := if (u 0) ^ 2 < (1 / 2 : ℝ) then basisVec3 0 else basisVec3 1
  let w₁ : Vec3 := tangProj3 u v₀
  have hw₁_orth : (∑ i : Fin 3, u i * w₁ i) = 0 := tangProj3_orth hu v₀
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    dsimp only [w₁, v₀] at h0
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    split_ifs at h0 with hlt
    · have hc := congr_fun h0 0
      simp only [tangProj3, basisVec3, h10, h20, ↓reduceIte, Fin.sum_univ_three,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have : (u 0) ^ 2 = 1 := by nlinarith
      linarith
    · have hc := congr_fun h0 1
      simp only [tangProj3, basisVec3, h01, h21, ↓reduceIte, Fin.sum_univ_three,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
      have hu1_sq : (u 1) ^ 2 = 1 := by nlinarith
      have hu2_nn : 0 ≤ (u 2) ^ 2 := sq_nonneg (u 2)
      simp only [euclidNormSq3, Fin.sum_univ_three] at hu_norm
      linarith
  have hq₁_pos : 0 < quadForm3 (S.sphereMetric3 u) w₁ := S.sphereMetric3_posDef hu hw₁_ne
  let s₁ : ℝ := (Real.sqrt (quadForm3 (S.sphereMetric3 u) w₁))⁻¹
  let e₁ : Vec3 := s₁ • w₁
  have he₁_orth : (∑ i : Fin 3, u i * e₁ i) = 0 := by
    have : (∑ i : Fin 3, u i * e₁ i) = s₁ * (∑ i : Fin 3, u i * w₁ i) := by
      simp only [e₁, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hw₁_orth, mul_zero]
  have he₁_unit : quadForm3 (S.sphereMetric3 u) e₁ = 1 := by
    have hscale : quadForm3 (S.sphereMetric3 u) e₁ =
        s₁ ^ 2 * quadForm3 (S.sphereMetric3 u) w₁ := by
      unfold quadForm3 bilinForm3
      simp only [e₁, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    dsimp only [s₁] at hscale
    rw [hscale, inv_pow, Real.sq_sqrt (le_of_lt hq₁_pos), inv_mul_cancel₀ (ne_of_gt hq₁_pos)]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    rw [h0] at he₁_unit
    unfold quadForm3 bilinForm3 at he₁_unit
    simp at he₁_unit
  have he₁_norm_pos : 0 < euclidNormSq3 e₁ := by
    by_contra hle
    push Not at hle
    have hnn : ∀ i : Fin 3, 0 ≤ (e₁ i) ^ 2 := fun i => sq_nonneg _
    have h0 : ∀ i : Fin 3, e₁ i = 0 := by
      intro i
      have hsq0 : (e₁ i) ^ 2 = 0 := by
        have hle_i := Finset.single_le_sum (f := fun j : Fin 3 => (e₁ j) ^ 2)
          (fun j _ => hnn j) (Finset.mem_univ i)
        unfold euclidNormSq3 at hle
        linarith [hnn i]
      exact sq_eq_zero_iff.mp hsq0
    exact he₁_ne (funext h0)
  -- Construct `w₂` from `cross3 u e₁` by `S.sphereMetric3 u`-orthogonalization against `e₁`
  let cr : Vec3 := cross3 u e₁
  let c₁₂ : ℝ := bilinForm3 (S.sphereMetric3 u) e₁ cr
  let w₂ : Vec3 := cr - c₁₂ • e₁
  have hcr_orth_u : (∑ i : Fin 3, u i * cr i) = 0 := dot_cross3_left u e₁
  have hw₂_orth : (∑ i : Fin 3, u i * w₂ i) = 0 := by
    have : (∑ i : Fin 3, u i * w₂ i) =
        (∑ i : Fin 3, u i * cr i) - c₁₂ * (∑ i : Fin 3, u i * e₁ i) := by
      simp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [this, hcr_orth_u, he₁_orth, mul_zero, sub_zero]
  have hdet_w₂ : det3 u e₁ w₂ = euclidNormSq3 e₁ := by
    have h1 : det3 u e₁ w₂ = det3 u e₁ cr := by
      simp only [det3, w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, det3_eq_dot_cross3]
    change (∑ i : Fin 3, (cross3 u e₁ i) * (cross3 u e₁ i)) = euclidNormSq3 e₁
    have hsq : (∑ i : Fin 3, cross3 u e₁ i * cross3 u e₁ i) = euclidNormSq3 (cross3 u e₁) := by
      simp [euclidNormSq3, sq]
    rw [hsq, euclidNormSq3_cross3, hu_norm, he₁_orth]
    ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hd0 : det3 u e₁ w₂ = 0 := by simp [det3, h0]
    linarith [hdet_w₂, he₁_norm_pos]
  have he₁_w₂_orth : bilinForm3 (S.sphereMetric3 u) e₁ w₂ = 0 := by
    have hlin : bilinForm3 (S.sphereMetric3 u) e₁ w₂ =
        bilinForm3 (S.sphereMetric3 u) e₁ cr - c₁₂ * quadForm3 (S.sphereMetric3 u) e₁ := by
      unfold quadForm3 bilinForm3
      simp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin, he₁_unit, mul_one]
    exact sub_self c₁₂
  have hq₂_pos : 0 < quadForm3 (S.sphereMetric3 u) w₂ := S.sphereMetric3_posDef hu hw₂_ne
  let s₂ : ℝ := (Real.sqrt (quadForm3 (S.sphereMetric3 u) w₂))⁻¹
  have hs₂_pos : 0 < s₂ := inv_pos.mpr (Real.sqrt_pos.mpr hq₂_pos)
  let e₂ : Vec3 := s₂ • w₂
  have he₂_orth : (∑ i : Fin 3, u i * e₂ i) = 0 := by
    have : (∑ i : Fin 3, u i * e₂ i) = s₂ * (∑ i : Fin 3, u i * w₂ i) := by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hw₂_orth, mul_zero]
  have he₂_unit : quadForm3 (S.sphereMetric3 u) e₂ = 1 := by
    have hscale : quadForm3 (S.sphereMetric3 u) e₂ = s₂ ^ 2 * quadForm3 (S.sphereMetric3 u) w₂ := by
      unfold quadForm3 bilinForm3
      simp only [e₂, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    dsimp only [s₂] at hscale
    rw [hscale, inv_pow, Real.sq_sqrt (le_of_lt hq₂_pos), inv_mul_cancel₀ (ne_of_gt hq₂_pos)]
  have he₁_e₂_orth : bilinForm3 (S.sphereMetric3 u) e₁ e₂ = 0 := by
    have hscale : bilinForm3 (S.sphereMetric3 u) e₁ e₂ =
        s₂ * bilinForm3 (S.sphereMetric3 u) e₁ w₂ := by
      unfold bilinForm3
      simp only [e₂, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hscale, he₁_w₂_orth, mul_zero]
  have hdet_pos : 0 < det3 u e₁ e₂ := by
    have hscale : det3 u e₁ e₂ = s₂ * det3 u e₁ w₂ := by
      simp only [det3, e₂, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hscale, hdet_w₂]
    exact mul_pos hs₂_pos he₁_norm_pos
  -- Show `(colMat3 u e₁ e₂)ᵀ * sphereMetric3 u * colMat3 u e₁ e₂ = 1`
  have htu : S.tangEmbedVec4 u u = 0 := by
    unfold tangEmbedVec4
    rw [tangProj3_self hu, map_zero]
  have hu_unit : quadForm3 (S.sphereMetric3 u) u = 1 := by
    unfold quadForm3
    rw [S.bilinForm3_sphereMetric3, hu_dot, mul_one, htu]
    unfold bilinForm4; simp
  have hu_e₁_orth : bilinForm3 (S.sphereMetric3 u) u e₁ = 0 := by
    rw [S.bilinForm3_sphereMetric3, hu_dot, he₁_orth, mul_zero, zero_add, htu]
    unfold bilinForm4; simp
  have hu_e₂_orth : bilinForm3 (S.sphereMetric3 u) u e₂ = 0 := by
    rw [S.bilinForm3_sphereMetric3, hu_dot, he₂_orth, mul_zero, zero_add, htu]
    unfold bilinForm4; simp
  have hbil_symm : ∀ a b : Vec3,
      bilinForm3 (S.sphereMetric3 u) a b = bilinForm3 (S.sphereMetric3 u) b a := by
    intro a b
    unfold bilinForm3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : S.sphereMetric3 u i j = S.sphereMetric3 u j i := by
      have := congr_fun (congr_fun hsymm j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  let E := colMat3 u e₁ e₂
  have hmat_id : Eᵀ * S.sphereMetric3 u * E = 1 := by
    have hentry : ∀ r s : Fin 3,
        (Eᵀ * S.sphereMetric3 u * E) r s =
          bilinForm3 (S.sphereMetric3 u) (fun i => E i r) (fun j => E j s) := by
      intro r s
      unfold bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    ext r s
    rw [hentry r s]
    fin_cases r <;> fin_cases s
    · simpa [E, colMat3, quadForm3] using hu_unit
    · simpa [E, colMat3] using hu_e₁_orth
    · simpa [E, colMat3] using hu_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using hu_e₁_orth
    · simpa [E, colMat3, quadForm3] using he₁_unit
    · simpa [E, colMat3] using he₁_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using hu_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using he₁_e₂_orth
    · simpa [E, colMat3, quadForm3] using he₂_unit
  have hdet_prod : (S.sphereMetric3 u).det * (det3 u e₁ e₂) ^ 2 = 1 := by
    have hd := congr_arg Matrix.det hmat_id
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
        det_colMat3] at hd
    linarith
  have hvol_one : Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂ = 1 := by
    have hdetM_nn : 0 ≤ (S.sphereMetric3 u).det := le_of_lt (S.sphereMetric3_det_pos hu)
    have hprod_nn : 0 ≤ Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂ :=
      mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hdet_pos)
    have hsq_one : (Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hdetM_nn, hdet_prod]
    nlinarith
  exact ⟨e₁, e₂, he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂_orth, hdet_pos, hvol_one⟩

lemma sphereFlow3_eq_self_of_sphereGen3_eq_zero (S : RotatingDegenerateVacuumExterior4)
    {u₀ : Vec3} (hsh : u₀ ∈ S.sphereShell3) (hzero : S.sphereGen3 u₀ = 0) (α : ℝ) :
    S.sphereFlow3 α u₀ = u₀ := by
  ext i
  let f : ℝ → ℝ := fun t => S.sphereFlow3 t u₀ i
  have hf_d : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hflow_d : DifferentiableAt ℝ (S.sphereFlow3 t) u₀ :=
      ((S.contDiffAt_sphereFlow3_fixed_angle t hsh).of_le (by simp)).differentiableAt one_ne_zero
    have hgen_0 : HasDerivAt (fun s : ℝ => S.sphereFlow3 s u₀) 0 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 hsh 0
      rwa [← S.sphereGen3_eq_fderiv hsh, hzero] at h0
    have hcomp : HasDerivAt (fun s : ℝ => S.sphereFlow3 t (S.sphereFlow3 s u₀))
        (fderiv ℝ (S.sphereFlow3 t) u₀ 0) 0 := by
      have hat : HasFDerivAt (S.sphereFlow3 t) (fderiv ℝ (S.sphereFlow3 t) u₀)
          (S.sphereFlow3 0 u₀) := by
        rw [S.sphereFlow3_zero hsh]; exact hflow_d.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 t)
        (f := fun s : ℝ => S.sphereFlow3 s u₀) hat hgen_0
    rw [map_zero] at hcomp
    have hci : HasDerivAt (fun s : ℝ => S.sphereFlow3 (t + s) u₀ i) 0 0 := by
      have heq : (fun s : ℝ => S.sphereFlow3 (t + s) u₀ i) =
          fun s : ℝ => S.sphereFlow3 t (S.sphereFlow3 s u₀) i := by
        ext s; rw [S.sphereFlow3_add t s hsh]
      rw [heq]
      exact (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hcomp
    rw [hasDerivAt_iff_tendsto_slope_zero] at hci ⊢
    simpa only [f, zero_add, add_zero] using hci
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hf_d t).differentiableAt) (fun t => (hf_d t).deriv) α 0
  dsimp only [f] at hconst
  rw [hconst, S.sphereFlow3_zero hsh]

/-- Finite-sum Cartan–Bochner clopenness lemma on `stationaryCylinder4 S.W_col`: no sub-period
angle `θ₀ = 2π / k` (`k ≥ 2`) can fix a collar point `p₀` together with its first-order tangent
map `d(Φ_col θ₀)_{p₀} = id`. -/
lemma no_subperiod_fixed_jet4 (S : RotatingDegenerateVacuumExterior4)
    {k : ℕ} (hk : 2 ≤ k) {p₀ : Vec4} (hp₀ : p₀ ∈ stationaryCylinder4 S.W_col)
    (hfix : S.Φ_col (2 * Real.pi / (k : ℝ)) p₀ = p₀)
    (hjet : fderiv ℝ (S.Φ_col (2 * Real.pi / (k : ℝ))) p₀ = ContinuousLinearMap.id ℝ Vec4) :
    False := by
  let θ₀ : ℝ := 2 * Real.pi / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hθ_pos : 0 < θ₀ := div_pos (mul_pos two_pos Real.pi_pos) hk_pos
  have hθ_lt : θ₀ < 2 * Real.pi := by
    dsimp only [θ₀]
    rw [div_lt_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hU_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hU_conn : IsConnected Ucol := by
    refine ⟨⟨p₀, hp₀⟩, ?_⟩
    -- `Ucol = ℝ × W_col` is preconnected because `ℝ` and `S.W_col` are preconnected
    have himg : Ucol = (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) ''
        ((Set.univ : Set ℝ) ×ˢ S.W_col) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_eta x⟩
      · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
        exact (mem_stationaryCylinder4_spacetimePoint4 S.W_col t q).mpr hq
    rw [himg]
    have hcont : Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
      rw [continuous_pi_iff]
      intro μ
      cases μ using Fin.cases with
      | zero => exact continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd
    exact (isPreconnected_univ.prod S.W_col_connected.isPreconnected).image _ hcont.continuousOn
  have hΦ_cd : ∀ α : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (S.Φ_col α) Ucol := by
    intro α
    rw [contDiffOn_pi]
    intro μ
    exact (S.periodic_collar_flow.flow_smooth μ).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨trivial, hx⟩)
  let Fix₁ : Set Vec4 :=
    {x ∈ Ucol | S.Φ_col θ₀ x = x ∧ fderiv ℝ (S.Φ_col θ₀) x = ContinuousLinearMap.id ℝ Vec4}
  -- Show `Fix₁` is open
  have hFix_open : IsOpen Fix₁ := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ ⟨hx₀_U, hx₀_fix, hx₀_jet⟩
    -- By induction on `j`, `Φ_col (j * θ₀) x₀ = x₀` and `fderiv (Φ_col (j * θ₀)) x₀ = id`
    have hiter : ∀ j : ℕ,
        S.Φ_col ((j : ℝ) * θ₀) x₀ = x₀ ∧
        HasFDerivAt (S.Φ_col ((j : ℝ) * θ₀)) (ContinuousLinearMap.id ℝ Vec4) x₀ := by
      intro j
      induction j with
      | zero =>
        rw [Nat.cast_zero, zero_mul]
        refine ⟨S.periodic_collar_flow.flow_zero x₀ hx₀_U, ?_⟩
        have hev0 : S.Φ_col 0 =ᶠ[nhds x₀] id := by
          filter_upwards [hU_open.mem_nhds hx₀_U] with z hz
          exact S.periodic_collar_flow.flow_zero z hz
        exact (hasFDerivAt_id x₀).congr_of_eventuallyEq hev0
      | succ j ih =>
        have hadd_eq : S.Φ_col (((j + 1 : ℕ) : ℝ) * θ₀) =ᶠ[nhds x₀]
            fun z => S.Φ_col θ₀ (S.Φ_col ((j : ℝ) * θ₀) z) := by
          filter_upwards [hU_open.mem_nhds hx₀_U] with z hz
          push_cast
          rw [add_mul, one_mul, add_comm ((j : ℝ) * θ₀) θ₀,
              S.periodic_collar_flow.flow_add θ₀ ((j : ℝ) * θ₀) z hz]
        have hfix_j1 : S.Φ_col (((j + 1 : ℕ) : ℝ) * θ₀) x₀ = x₀ := by
          push_cast
          rw [add_mul, one_mul, add_comm ((j : ℝ) * θ₀) θ₀,
              S.periodic_collar_flow.flow_add θ₀ ((j : ℝ) * θ₀) x₀ hx₀_U,
              ih.1, hx₀_fix]
        have hθ_hd : HasFDerivAt (S.Φ_col θ₀) (ContinuousLinearMap.id ℝ Vec4)
            (S.Φ_col ((j : ℝ) * θ₀) x₀) := by
          rw [ih.1, ← hx₀_jet]
          exact (((hΦ_cd θ₀).contDiffAt (hU_open.mem_nhds hx₀_U)).of_le
            (by simp)).differentiableAt one_ne_zero |>.hasFDerivAt
        have hcomp := hθ_hd.comp x₀ ih.2
        rw [ContinuousLinearMap.id_comp] at hcomp
        exact ⟨hfix_j1, hcomp.congr_of_eventuallyEq hadd_eq⟩
    -- Finite-sum Bochner linearizer `F(x) = k⁻¹ ∑_{j < k} (Φ_col (j θ₀) x - x₀)`
    let F : Vec4 → Vec4 := fun x =>
      (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (S.Φ_col ((j : ℝ) * θ₀) x - x₀)
    have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F x₀ := by
      refine ContDiffAt.const_smul _ ?_
      exact ContDiffAt.sum fun j _ =>
        ((hΦ_cd ((j : ℝ) * θ₀)).contDiffAt (hU_open.mem_nhds hx₀_U)).sub contDiffAt_const
    have hF_hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4) x₀ := by
      have hsum_hd : HasFDerivAt
          (fun x => ∑ j ∈ Finset.range k, (S.Φ_col ((j : ℝ) * θ₀) x - x₀))
          (∑ j ∈ Finset.range k, ContinuousLinearMap.id ℝ Vec4) x₀ :=
        HasFDerivAt.fun_sum fun j _ => (hiter j).2.sub_const x₀
      have hsmul := hsum_hd.const_smul (k : ℝ)⁻¹
      have hid_eq : (k : ℝ)⁻¹ • (∑ _j ∈ Finset.range k, ContinuousLinearMap.id ℝ Vec4) =
          (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4) := by
        ext v μ
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hk_ne]
      rwa [hid_eq] at hsmul
    let e := hF_cd.toOpenPartialHomeomorph F hF_hd (by simp)
    have hx₀_src : x₀ ∈ e.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hd (by simp)
    have hΦ_contAt : ContinuousAt (S.Φ_col θ₀) x₀ :=
      ((hΦ_cd θ₀).contDiffAt (hU_open.mem_nhds hx₀_U)).continuousAt
    have hpre_src : (S.Φ_col θ₀) ⁻¹' e.source ∈ nhds x₀ := by
      apply hΦ_contAt.preimage_mem_nhds
      rw [hx₀_fix]
      exact e.open_source.mem_nhds hx₀_src
    let V : Set Vec4 := Ucol ∩ e.source ∩ ((S.Φ_col θ₀) ⁻¹' e.source)
    have hV_open : IsOpen V := by
      have hcontOn : ContinuousOn (S.Φ_col θ₀) Ucol := (hΦ_cd θ₀).continuousOn
      have h1 : IsOpen (Ucol ∩ (S.Φ_col θ₀) ⁻¹' e.source) :=
        hcontOn.isOpen_inter_preimage hU_open e.open_source
      have heq_V : V = (Ucol ∩ (S.Φ_col θ₀) ⁻¹' e.source) ∩ e.source := by
        ext z
        simp only [V, Set.mem_inter_iff, Set.mem_preimage]
        tauto
      rw [heq_V]
      exact h1.inter e.open_source
    have hx₀_V : x₀ ∈ V := ⟨⟨hx₀_U, hx₀_src⟩, hpre_src |> mem_of_mem_nhds⟩
    -- On `V`, `F (Φ_col θ₀ z) = F z`, so `e`-injectivity forces `Φ_col θ₀ z = z`
    have hV_fix : ∀ z ∈ V, S.Φ_col θ₀ z = z := by
      intro z ⟨⟨hz_U, hz_src⟩, hz_Φsrc⟩
      have hF_inv : F (S.Φ_col θ₀ z) = F z := by
        dsimp only [F]
        congr 1
        have hterm : ∀ j : ℕ,
            S.Φ_col ((j : ℝ) * θ₀) (S.Φ_col θ₀ z) = S.Φ_col (((j + 1 : ℕ) : ℝ) * θ₀) z := by
          intro j
          push_cast
          rw [add_mul, one_mul, S.periodic_collar_flow.flow_add ((j : ℝ) * θ₀) θ₀ z hz_U]
        simp_rw [hterm]
        -- Cyclic shift `∑_{j < k} g(j + 1) = ∑_{j < k} g(j)` since `g(k) = g(0)`
        let g : ℕ → Vec4 := fun j => S.Φ_col ((j : ℝ) * θ₀) z - x₀
        change (∑ j ∈ Finset.range k, g (j + 1)) = ∑ j ∈ Finset.range k, g j
        have hgk : g k = g 0 := by
          dsimp only [g, θ₀]
          rw [mul_div_cancel₀ _ hk_ne, S.periodic_collar_flow.flow_period z hz_U,
              Nat.cast_zero, zero_mul, S.periodic_collar_flow.flow_zero z hz_U]
        have h1 := Finset.sum_range_succ' g k
        rw [Finset.sum_range_succ g k, hgk] at h1
        exact (add_right_cancel h1).symm
      have he_coe : (e : Vec4 → Vec4) = F := hF_cd.toOpenPartialHomeomorph_coe hF_hd (by simp)
      apply e.injOn hz_Φsrc hz_src
      rw [he_coe]
      exact hF_inv
    filter_upwards [hV_open.mem_nhds hx₀_V] with z hz
    refine ⟨hz.1.1, hV_fix z hz, ?_⟩
    have hev_z : S.Φ_col θ₀ =ᶠ[nhds z] id := by
      filter_upwards [hV_open.mem_nhds hz] with w hw
      exact hV_fix w hw
    exact ((hasFDerivAt_id z).congr_of_eventuallyEq hev_z).fderiv
  -- Show `Ucol \ Fix₁` is open (`Fix₁` is relatively closed in `Ucol`)
  have hCompl_open : IsOpen (Ucol \ Fix₁) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_U, hz_not⟩
    have h1_cont : ContinuousAt (fun w => S.Φ_col θ₀ w - w) z :=
      (((hΦ_cd θ₀).contDiffAt (hU_open.mem_nhds hz_U)).continuousAt).sub continuousAt_id
    have h2_cont : ContinuousAt (fderiv ℝ (S.Φ_col θ₀)) z :=
      (((hΦ_cd θ₀).fderiv_of_isOpen hU_open (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
        (hU_open.mem_nhds hz_U)).continuousAt
    by_cases hfix_z : S.Φ_col θ₀ z = z
    · have hjet_ne : fderiv ℝ (S.Φ_col θ₀) z ≠ ContinuousLinearMap.id ℝ Vec4 :=
        fun h => hz_not ⟨hz_U, hfix_z, h⟩
      filter_upwards [hU_open.mem_nhds hz_U,
        h2_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hjet_ne)] with w hw_U hw_ne
      exact ⟨hw_U, fun h => hw_ne h.2.2⟩
    · have hsub_ne : S.Φ_col θ₀ z - z ≠ 0 := sub_ne_zero.mpr hfix_z
      filter_upwards [hU_open.mem_nhds hz_U,
        h1_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hsub_ne)] with w hw_U hw_ne
      exact ⟨hw_U, fun h => hw_ne (sub_eq_zero.mpr h.2.1)⟩
  -- Connectedness of `Ucol` forces `Ucol ⊆ Fix₁`, contradicting `effective_period θ₀`
  have hp₀_Fix : p₀ ∈ Fix₁ := ⟨hp₀, hfix, hjet⟩
  have hU_sub_Fix : Ucol ⊆ Fix₁ := by
    by_contra hnot_sub
    obtain ⟨q, hq_U, hq_not⟩ := Set.not_subset.mp hnot_sub
    have hdisj : Disjoint (Ucol ∩ Fix₁) (Ucol ∩ (Ucol \ Fix₁)) := by
      rw [Set.disjoint_iff]
      rintro z ⟨⟨_, hz1⟩, ⟨_, _, hz2⟩⟩
      exact hz2 hz1
    have hcov : Ucol ⊆ Fix₁ ∪ (Ucol \ Fix₁) := fun z hz =>
      by_cases (fun h : z ∈ Fix₁ => Or.inl h) (fun h => Or.inr ⟨hz, h⟩)
    rcases hU_conn.isPreconnected Fix₁ (Ucol \ Fix₁) hFix_open hCompl_open hcov
      ⟨p₀, hp₀, hp₀_Fix⟩ ⟨q, hq_U, hq_U, hq_not⟩ with ⟨z, hz⟩
    exact Set.disjoint_iff.mp hdisj ⟨⟨hz.1, hz.2.1⟩, ⟨hz.1, hz.2.2⟩⟩
  obtain ⟨x_eff, hx_eff_U, hx_eff_ne⟩ :=
    S.periodic_collar_flow.effective_period θ₀ hθ_pos hθ_lt
  exact hx_eff_ne (hU_sub_Fix hx_eff_U).2.1

lemma tangent_eq_orthonormal_expansion (S : RotatingDegenerateVacuumExterior4)
    {u e₁ e₂ : Vec3} (hu : u ∈ unitSphere3)
    (he₁_orth : (∑ i : Fin 3, u i * e₁ i) = 0)
    (he₂_orth : (∑ i : Fin 3, u i * e₂ i) = 0)
    (he₁_unit : quadForm3 (S.sphereMetric3 u) e₁ = 1)
    (he₂_unit : quadForm3 (S.sphereMetric3 u) e₂ = 1)
    (he₁_e₂ : bilinForm3 (S.sphereMetric3 u) e₁ e₂ = 0)
    (hdet_pos : 0 < det3 u e₁ e₂)
    {v : Vec3} (hv_orth : (∑ i : Fin 3, u i * v i) = 0) :
    v = (bilinForm3 (S.sphereMetric3 u) e₁ v) • e₁ +
        (bilinForm3 (S.sphereMetric3 u) e₂ v) • e₂ := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu
  have hsymm : (S.sphereMetric3 u).IsSymm := S.sphereMetric3_symm hsh
  have hbil_symm : ∀ a b : Vec3,
      bilinForm3 (S.sphereMetric3 u) a b = bilinForm3 (S.sphereMetric3 u) b a := by
    intro a b
    unfold bilinForm3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : S.sphereMetric3 u i j = S.sphereMetric3 u j i := by
      have := congr_fun (congr_fun hsymm j) i
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  let c₁ := bilinForm3 (S.sphereMetric3 u) e₁ v
  let c₂ := bilinForm3 (S.sphereMetric3 u) e₂ v
  let d : Vec3 := v - (c₁ • e₁ + c₂ • e₂)
  have hd_u : (∑ i : Fin 3, u i * d i) = 0 := by
    have hcalc : (∑ i : Fin 3, u i * d i) =
        (∑ i : Fin 3, u i * v i) - c₁ * (∑ i : Fin 3, u i * e₁ i) -
          c₂ * (∑ i : Fin 3, u i * e₂ i) := by
      simp only [d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hcalc, hv_orth, he₁_orth, he₂_orth]
    ring
  have htu : S.tangEmbedVec4 u u = 0 := by
    unfold tangEmbedVec4; rw [tangProj3_self hu, map_zero]
  have hbil_u_d : bilinForm3 (S.sphereMetric3 u) u d = 0 := by
    rw [S.bilinForm3_sphereMetric3, hd_u, mul_zero, zero_add, htu]
    unfold bilinForm4; simp
  have hbil_e₁_d : bilinForm3 (S.sphereMetric3 u) e₁ d = 0 := by
    have hlin : bilinForm3 (S.sphereMetric3 u) e₁ d =
        c₁ - c₁ * quadForm3 (S.sphereMetric3 u) e₁ -
          c₂ * bilinForm3 (S.sphereMetric3 u) e₁ e₂ := by
      dsimp only [c₁, d]
      unfold quadForm3 bilinForm3
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin, he₁_unit, he₁_e₂]; ring
  have hbil_e₂_d : bilinForm3 (S.sphereMetric3 u) e₂ d = 0 := by
    have he₂_e₁ : bilinForm3 (S.sphereMetric3 u) e₂ e₁ = 0 := by
      rw [hbil_symm]; exact he₁_e₂
    have hlin : bilinForm3 (S.sphereMetric3 u) e₂ d =
        c₂ - c₁ * bilinForm3 (S.sphereMetric3 u) e₂ e₁ -
          c₂ * quadForm3 (S.sphereMetric3 u) e₂ := by
      dsimp only [c₂, d]
      unfold quadForm3 bilinForm3
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin, he₂_e₁, he₂_unit]; ring
  let M : Matrix (Fin 3) (Fin 3) ℝ := (colMat3 u e₁ e₂)ᵀ * S.sphereMetric3 u
  have hM_det : M.det ≠ 0 := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_transpose, det_colMat3]
    exact mul_ne_zero (ne_of_gt hdet_pos) (ne_of_gt (S.sphereMetric3_det_pos hu))
  have hM_d : M.mulVec d = 0 := by
    ext r
    have hr : (M.mulVec d) r =
        bilinForm3 (S.sphereMetric3 u) (fun i => colMat3 u e₁ e₂ i r) d := by
      unfold bilinForm3
      simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
      ring
    rw [hr]
    fin_cases r
    · simpa [colMat3] using hbil_u_d
    · simpa [colMat3] using hbil_e₁_d
    · simpa [colMat3] using hbil_e₂_d
  have hd0 : d = 0 := by
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
    have h1 := congr_arg (M⁻¹.mulVec) hM_d
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    exact h1
  ext i
  have hi := congr_fun hd0 i
  dsimp only [d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- At any zero `u₀ ∈ unitSphere3` of `S.sphereGen3`, the isotropy representation of
`S.sphereFlow3` in an oriented `S.sphereMetric3 u₀`-orthonormal tangent frame `(e₁, e₂)` has
rotation weight `m = +1` or `m = -1`. -/
lemma pole_rotation_weight_pm_one (S : RotatingDegenerateVacuumExterior4)
    {u₀ e₁ e₂ : Vec3} (hu₀ : u₀ ∈ unitSphere3) (hzero : S.sphereGen3 u₀ = 0)
    (he₁_orth : (∑ i : Fin 3, u₀ i * e₁ i) = 0)
    (he₂_orth : (∑ i : Fin 3, u₀ i * e₂ i) = 0)
    (he₁_unit : quadForm3 (S.sphereMetric3 u₀) e₁ = 1)
    (he₂_unit : quadForm3 (S.sphereMetric3 u₀) e₂ = 1)
    (he₁_e₂ : bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ = 0)
    (hdet_pos : 0 < det3 u₀ e₁ e₂) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
      ∀ α : ℝ,
        fderiv ℝ (S.sphereFlow3 α) u₀ e₁ =
          rotMat2 ((m : ℝ) * α) 0 0 • e₁ + rotMat2 ((m : ℝ) * α) 1 0 • e₂ ∧
        fderiv ℝ (S.sphereFlow3 α) u₀ e₂ =
          rotMat2 ((m : ℝ) * α) 0 1 • e₁ + rotMat2 ((m : ℝ) * α) 1 1 • e₂ := by
  have hsh : u₀ ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu₀
  have hfix3 : ∀ α : ℝ, S.sphereFlow3 α u₀ = u₀ :=
    S.sphereFlow3_eq_self_of_sphereGen3_eq_zero hsh hzero
  let e : Fin 2 → Vec3 := ![e₁, e₂]
  have he_orth : ∀ b : Fin 2, (∑ i : Fin 3, u₀ i * e b i) = 0 := by
    intro b; fin_cases b <;> assumption
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun α =>
    Matrix.of fun a b =>
      bilinForm3 (S.sphereMetric3 u₀) (e a) (fderiv ℝ (S.sphereFlow3 α) u₀ (e b))
  have hfderiv_e : ∀ (α : ℝ) (b : Fin 2),
      fderiv ℝ (S.sphereFlow3 α) u₀ (e b) = A α 0 b • e₁ + A α 1 b • e₂ := by
    intro α b
    have htan := S.fderiv_sphereFlow3_tangent α hu₀ (he_orth b)
    rw [hfix3 α] at htan
    exact S.tangent_eq_orthonormal_expansion hu₀ he₁_orth he₂_orth
      he₁_unit he₂_unit he₁_e₂ hdet_pos htan
  -- Differentiability of `A α a b` in `α`
  have hA_diff : ∀ a b : Fin 2, Differentiable ℝ (fun α => A α a b) := by
    intro a b
    let F : ℝ × Vec3 → Vec3 := fun p => S.sphereFlow3 p.1 p.2
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      isOpen_univ.prod S.isOpen_sphereShell3
    have hdfF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      S.contDiffOn_sphereFlow3.fderiv_of_isOpen hopen (by simp)
    have hvec_eq : ∀ α : ℝ,
        fderiv ℝ (S.sphereFlow3 α) u₀ (e b) = fderiv ℝ F (α, u₀) ((0 : ℝ), e b) := by
      intro α
      have hF_at : DifferentiableAt ℝ F (α, u₀) :=
        ((S.contDiffOn_sphereFlow3.contDiffAt (hopen.mem_nhds ⟨trivial, hsh⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasFDerivAt (fun w : Vec3 => (α, w))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) u₀ :=
        (hasFDerivAt_const α u₀).prodMk (hasFDerivAt_id u₀)
      have hc1 : HasFDerivAt (S.sphereFlow3 α)
          ((fderiv ℝ F (α, u₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) u₀ :=
        hF_at.hasFDerivAt.comp u₀ hin
      rw [hc1.fderiv]
      rfl
    have hvec_cd : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => fderiv ℝ (S.sphereFlow3 α) u₀ (e b)) := by
      simp_rw [hvec_eq]
      have hpath : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => (α, u₀)) :=
        contDiff_id.prodMk contDiff_const
      have hdf_α : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => fderiv ℝ F (α, u₀)) :=
        contDiffOn_univ.mp
          (hdfF.comp hpath.contDiffOn fun α _ => ⟨trivial, hsh⟩)
      exact (ContinuousLinearMap.apply ℝ Vec3 ((0 : ℝ), e b)).contDiff.comp hdf_α
    have hentry_cd : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => A α a b) := by
      dsimp only [A, Matrix.of_apply]
      unfold bilinForm3
      refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
      exact contDiff_const.mul ((coordCLM3 j).contDiff.comp hvec_cd)
    exact (hentry_cd.of_le (by simp)).differentiable one_ne_zero
  -- Orthonormality pairings `bilinForm3 (sphereMetric3 u₀) (e a) (e c) = if a = c then 1 else 0`
  have he_pair : ∀ a c : Fin 2,
      bilinForm3 (S.sphereMetric3 u₀) (e a) (e c) = if a = c then 1 else 0 := by
    intro a c
    have hsymm : (S.sphereMetric3 u₀).IsSymm := S.sphereMetric3_symm hsh
    fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simpa [e, quadForm3] using he₁_unit
    · simpa [e] using he₁_e₂
    · dsimp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h21 : bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ =
          bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ := by
        unfold bilinForm3
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : S.sphereMetric3 u₀ i j = S.sphereMetric3 u₀ j i := by
          have := congr_fun (congr_fun hsymm j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      rw [h21, he₁_e₂]; simp
    · simpa [e, quadForm3] using he₂_unit
  have hA0 : A 0 = 1 := by
    have hev0 : S.sphereFlow3 0 =ᶠ[nhds u₀] id := by
      filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with w hw
      exact S.sphereFlow3_zero hw
    have hfd0 : fderiv ℝ (S.sphereFlow3 0) u₀ = ContinuousLinearMap.id ℝ Vec3 :=
      ((hasFDerivAt_id u₀).congr_of_eventuallyEq hev0).fderiv
    ext a b
    dsimp only [A, Matrix.of_apply]
    rw [hfd0, ContinuousLinearMap.id_apply, he_pair a b, Matrix.one_apply]
  have hA_per : A (2 * Real.pi) = 1 := by
    have hevP : S.sphereFlow3 (2 * Real.pi) =ᶠ[nhds u₀] id := by
      filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with w hw
      exact S.sphereFlow3_period hw
    have hfdP : fderiv ℝ (S.sphereFlow3 (2 * Real.pi)) u₀ = ContinuousLinearMap.id ℝ Vec3 :=
      ((hasFDerivAt_id u₀).congr_of_eventuallyEq hevP).fderiv
    ext a b
    dsimp only [A, Matrix.of_apply]
    rw [hfdP, ContinuousLinearMap.id_apply, he_pair a b, Matrix.one_apply]
  have hA_add : ∀ α β : ℝ, A (α + β) = A α * A β := by
    intro α β
    have hev : S.sphereFlow3 (α + β) =ᶠ[nhds u₀]
        fun w => S.sphereFlow3 α (S.sphereFlow3 β w) := by
      filter_upwards [S.isOpen_sphereShell3.mem_nhds hsh] with w hw
      exact S.sphereFlow3_add α β hw
    have hdα : DifferentiableAt ℝ (S.sphereFlow3 α) u₀ :=
      ((S.contDiffAt_sphereFlow3_fixed_angle α hsh).of_le (by simp)).differentiableAt one_ne_zero
    have hdβ : DifferentiableAt ℝ (S.sphereFlow3 β) u₀ :=
      ((S.contDiffAt_sphereFlow3_fixed_angle β hsh).of_le (by simp)).differentiableAt one_ne_zero
    have hatα : HasFDerivAt (S.sphereFlow3 α) (fderiv ℝ (S.sphereFlow3 α) u₀)
        (S.sphereFlow3 β u₀) := by
      rw [hfix3 β]; exact hdα.hasFDerivAt
    have hcomp_fd : fderiv ℝ (S.sphereFlow3 (α + β)) u₀ =
        (fderiv ℝ (S.sphereFlow3 α) u₀).comp (fderiv ℝ (S.sphereFlow3 β) u₀) :=
      ((hatα.comp u₀ hdβ.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
    ext a b
    dsimp only [A, Matrix.of_apply]
    rw [hcomp_fd, ContinuousLinearMap.comp_apply, hfderiv_e β b,
        map_add, map_smul, map_smul]
    change bilinForm3 (S.sphereMetric3 u₀) (e a)
      (A β 0 b • fderiv ℝ (S.sphereFlow3 α) u₀ (e 0) +
        A β 1 b • fderiv ℝ (S.sphereFlow3 α) u₀ (e 1)) = _
    have hlin : bilinForm3 (S.sphereMetric3 u₀) (e a)
        (A β 0 b • fderiv ℝ (S.sphereFlow3 α) u₀ (e 0) +
          A β 1 b • fderiv ℝ (S.sphereFlow3 α) u₀ (e 1)) =
        A α a 0 * A β 0 b + A α a 1 * A β 1 b := by
      dsimp only [A, Matrix.of_apply]
      unfold bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin]
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_orth : ∀ α : ℝ, (A α)ᵀ * A α = 1 := by
    intro α
    ext a b
    have hiso := S.sphereFlow3_isometry_tangent α hu₀ (he_orth a) (he_orth b)
    rw [hfix3 α, hfderiv_e α a, hfderiv_e α b] at hiso
    have hexp : bilinForm3 (S.sphereMetric3 u₀)
        (A α 0 a • e₁ + A α 1 a • e₂) (A α 0 b • e₁ + A α 1 b • e₂) =
        A α 0 a * A α 0 b * bilinForm3 (S.sphereMetric3 u₀) (e 0) (e 0) +
        A α 0 a * A α 1 b * bilinForm3 (S.sphereMetric3 u₀) (e 0) (e 1) +
        A α 1 a * A α 0 b * bilinForm3 (S.sphereMetric3 u₀) (e 1) (e 0) +
        A α 1 a * A α 1 b * bilinForm3 (S.sphereMetric3 u₀) (e 1) (e 1) := by
      dsimp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hexp, he_pair 0 0, he_pair 0 1, he_pair 1 0, he_pair 1 1, he_pair a b] at hiso
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h10, mul_one, mul_zero, add_zero] at hiso
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using hiso
  obtain ⟨m, hm_rot⟩ := so2_hom_eq_rot_int hA_diff hA0 hA_add hA_orth hA_per
  -- Show `fderiv (Φ_col α) p₀ = id` whenever `rotMat2 ((m : ℝ) * α) = 1`
  let p₀ : Vec4 := S.horizonEmbed4 u₀
  have hp₀_col : p₀ ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hp₀_H : p₀ ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hu₀
  have hp₀_Ω : p₀ ∈ stationaryCylinder4 S.Ω₃ := S.W_col_sub hp₀_col
  have hfix4 : ∀ α : ℝ, S.Φ_col α p₀ = p₀ := by
    intro α
    dsimp only [p₀]
    rw [S.Φ_col_horizonEmbed4 α hsh, hfix3 α]
  have hZ_p₀ : S.Z_col p₀ = 0 := by
    dsimp only [p₀]
    rw [S.Z_col_horizonEmbed4 hsh, hzero, map_zero]
  have hfderiv4_id_of_rot_id : ∀ α : ℝ,
      rotMat2 ((m : ℝ) * α) = 1 →
      fderiv ℝ (S.Φ_col α) p₀ = ContinuousLinearMap.id ℝ Vec4 := by
    intro α hrot1
    have hT_fix : fderiv ℝ (S.Φ_col α) p₀ (stationaryVec4 p₀) = stationaryVec4 p₀ := by
      have h1 := S.fderiv_Φ_col_stationaryVec4 α hp₀_col
      rwa [hfix4 α] at h1
    have hL_fix : fderiv ℝ (S.Φ_col α) p₀ (S.outwardNull4 u₀) = S.outwardNull4 u₀ := by
      have h1 := S.fderiv_Φ_col_outwardNull4 α hu₀
      rwa [hfix3 α] at h1
    have he₁_fix : fderiv ℝ (S.Φ_col α) p₀ (S.tangEmbedVec4 u₀ e₁) = S.tangEmbedVec4 u₀ e₁ := by
      rw [S.fderiv_Φ_col_tangEmbedVec4 α hu₀ he₁_orth, hfix3 α]
      have hf1 := hfderiv_e α 0
      dsimp only [e, Matrix.cons_val_zero] at hf1
      rw [hm_rot α, hrot1] at hf1
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.one_apply, ↓reduceIte, h01, one_smul, zero_smul, add_zero] at hf1
      rw [hf1]
    have he₂_fix : fderiv ℝ (S.Φ_col α) p₀ (S.tangEmbedVec4 u₀ e₂) = S.tangEmbedVec4 u₀ e₂ := by
      rw [S.fderiv_Φ_col_tangEmbedVec4 α hu₀ he₂_orth, hfix3 α]
      have hf2 := hfderiv_e α 1
      dsimp only [e, Matrix.cons_val_one, Matrix.cons_val_zero] at hf2
      rw [hm_rot α, hrot1] at hf2
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Matrix.one_apply, ↓reduceIte, h01, one_smul, zero_smul, zero_add] at hf2
      rw [hf2]
    -- Every `v : Vec4` lies in `span {stationaryVec4 p₀, outwardNull4 u₀, tangEmbedVec4 u₀ e₁, tangEmbedVec4 u₀ e₂}`
    ext v μ
    have hL_dir_ne : dirDeriv4 S.horizonDef4 p₀ (S.outwardNull4 u₀) ≠ 0 :=
      ne_of_gt (S.dirDeriv4_horizonDef4_outwardNull4_pos hu₀)
    let r₀ : ℝ := dirDeriv4 S.horizonDef4 p₀ v / dirDeriv4 S.horizonDef4 p₀ (S.outwardNull4 u₀)
    let D : Vec4 := v - r₀ • S.outwardNull4 u₀
    have hD_dir : dirDeriv4 S.horizonDef4 p₀ D = 0 := by
      have hlin : dirDeriv4 S.horizonDef4 p₀ D =
          dirDeriv4 S.horizonDef4 p₀ v - r₀ * dirDeriv4 S.horizonDef4 p₀ (S.outwardNull4 u₀) := by
        unfold dirDeriv4
        simp only [D, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      rw [hlin]
      dsimp only [r₀]
      rw [div_mul_cancel₀ _ hL_dir_ne, sub_self]
    have hu_ext : u₀ ∈ exteriorBall3 S.r_in := hsh.1
    have hΨ_d : DifferentiableAt ℝ S.Ψ₃ u₀ :=
      ((S.contDiffOn_Ψ₃.contDiffAt ((isOpen_exteriorBall3 S.r_in).mem_nhds hu_ext)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨi_d : DifferentiableAt ℝ S.Ψ₃_inv (S.Ψ₃ u₀) :=
      ((S.contDiffOn_Ψ₃_inv.contDiffAt (S.isOpen_Ω₃.mem_nhds (S.W_col_sub hsh.2))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 u₀ :=
      ((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
        (by simp)).differentiableAt one_ne_zero
    let w₀ : Vec3 := fderiv ℝ S.Ψ₃_inv (S.Ψ₃ u₀) (spatialProj4 D)
    have hΨ_w₀ : fderiv ℝ S.Ψ₃ u₀ w₀ = spatialProj4 D := by
      have hat : HasFDerivAt S.Ψ₃ (fderiv ℝ S.Ψ₃ u₀) (S.Ψ₃_inv (S.Ψ₃ u₀)) := by
        rw [S.Ψ₃_left_inv u₀ hu_ext]; exact hΨ_d.hasFDerivAt
      have hc1 := hat.comp (S.Ψ₃ u₀) hΨi_d.hasFDerivAt
      have hev : (fun q : Vec3 => S.Ψ₃ (S.Ψ₃_inv q)) =ᶠ[nhds (S.Ψ₃ u₀)] id := by
        filter_upwards [S.isOpen_Ω₃.mem_nhds (S.W_col_sub hsh.2)] with q hq
        exact S.Ψ₃_right_inv q hq
      have hc2 := (hc1.congr_of_eventuallyEq hev.symm).fderiv
      simpa [w₀] using (congr_arg (fun L : Vec3 →L[ℝ] Vec3 => L (spatialProj4 D)) hc2).symm
    have hsp_emb : spatialProj4 (fderiv ℝ S.horizonEmbed4 u₀ w₀) = fderiv ℝ S.Ψ₃ u₀ w₀ := by
      let spCLM : Vec4 →L[ℝ] Vec3 :=
        ContinuousLinearMap.pi fun i : Fin 3 => coordCLM4 i.succ
      have hcomp : HasFDerivAt (fun z : Vec3 => spCLM (S.horizonEmbed4 z))
          (spCLM.comp (fderiv ℝ S.horizonEmbed4 u₀)) u₀ :=
        spCLM.hasFDerivAt.comp u₀ hemb_d.hasFDerivAt
      have hfn : (fun z : Vec3 => spCLM (S.horizonEmbed4 z)) = S.Ψ₃ := by
        ext z i; exact congr_fun (S.spatialProj4_horizonEmbed4 z) i
      rw [hfn] at hcomp
      rw [hcomp.fderiv]
      rfl
    let c₀ : ℝ := (D - fderiv ℝ S.horizonEmbed4 u₀ w₀) 0
    have hD_split : D = c₀ • stationaryVec4 p₀ + fderiv ℝ S.horizonEmbed4 u₀ w₀ := by
      ext ν
      cases ν using Fin.cases with
      | zero => simp [c₀, stationaryVec4, basisVec4]
      | succ i =>
        have hsp := congr_fun (hsp_emb.trans hΨ_w₀) i
        change D i.succ = c₀ * stationaryVec4 p₀ i.succ + (fderiv ℝ S.horizonEmbed4 u₀ w₀) i.succ
        have hst : stationaryVec4 p₀ i.succ = 0 := by simp [stationaryVec4, basisVec4]
        rw [hst, mul_zero, zero_add]
        exact hsp.symm
    have hdir_T : dirDeriv4 S.horizonDef4 p₀ (stationaryVec4 p₀) = 0 := by
      have hρ_diff : DifferentiableAt ℝ S.horizonDef4 p₀ :=
        ((S.contDiffOn_horizonDef4.contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp₀_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hp0 : pderiv4 0 S.horizonDef4 p₀ = 0 := by
        apply pderiv4_eq_zero_of_indep hρ_diff
        intro r
        have hsp : spatialProj4 (p₀ + r • basisVec4 0) = spatialProj4 p₀ := by
          ext j; simp [spatialProj4, basisVec4]
        unfold horizonDef4; rw [hsp]
      unfold dirDeriv4 stationaryVec4; simp [basisVec4, hp0]
    have hu_w₀ : (∑ i : Fin 3, u₀ i * w₀ i) = 0 := by
      rw [← S.dirDeriv4_horizonDef4_fderiv_horizonEmbed4 hsh w₀]
      have hlin : dirDeriv4 S.horizonDef4 p₀ D =
          c₀ * dirDeriv4 S.horizonDef4 p₀ (stationaryVec4 p₀) +
            dirDeriv4 S.horizonDef4 p₀ (fderiv ℝ S.horizonEmbed4 u₀ w₀) := by
        rw [hD_split]
        unfold dirDeriv4
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hD_dir, hdir_T, mul_zero, zero_add] at hlin
      exact hlin.symm
    have hw₀_exp := S.tangent_eq_orthonormal_expansion hu₀ he₁_orth he₂_orth
      he₁_unit he₂_unit he₁_e₂ hdet_pos hu_w₀
    let a₁ := bilinForm3 (S.sphereMetric3 u₀) e₁ w₀
    let a₂ := bilinForm3 (S.sphereMetric3 u₀) e₂ w₀
    have htang_w₀ : fderiv ℝ S.horizonEmbed4 u₀ w₀ =
        a₁ • S.tangEmbedVec4 u₀ e₁ + a₂ • S.tangEmbedVec4 u₀ e₂ := by
      rw [hw₀_exp, map_add, map_smul, map_smul]
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth he₁_orth, tangProj3_eq_self_of_orth he₂_orth]
    have hv_decomp : v = r₀ • S.outwardNull4 u₀ + c₀ • stationaryVec4 p₀ +
        a₁ • S.tangEmbedVec4 u₀ e₁ + a₂ • S.tangEmbedVec4 u₀ e₂ := by
      ext ν
      have hDν := congr_fun (hD_split.trans (by rw [htang_w₀])) ν
      dsimp only [D, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hDν ⊢
      linarith
    have hmap_v : fderiv ℝ (S.Φ_col α) p₀ v = v := by
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hL_fix, hT_fix, he₁_fix, he₂_fix, ← hv_decomp]
    rw [hmap_v, ContinuousLinearMap.id_apply]
  -- Rule out `m = 0` via `killing_eq_on_connected_of_jet_eq`
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have hall_id : ∀ α : ℝ, fderiv ℝ (S.Φ_col α) p₀ = ContinuousLinearMap.id ℝ Vec4 := by
      intro α
      apply hfderiv4_id_of_rot_id α
      rw [hm0, Int.cast_zero, zero_mul, rotMat2_zero]
    -- Show `pderiv4 ν (S.Z_col · σ) p₀ = 0` for all `ν, σ : Fin 4`
    let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
    have hU_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
    have hpderivZ_zero : ∀ ν σ : Fin 4, pderiv4 ν (fun z => S.Z_col z σ) p₀ = 0 := by
      intro ν σ
      let Ψ : ℝ × Vec4 → ℝ := fun p => S.Φ_col p.1 p.2 σ
      have hΨ_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ucol) := isOpen_univ.prod hU_open
      have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ ((Set.univ : Set ℝ) ×ˢ Ucol) :=
        S.periodic_collar_flow.flow_smooth σ
      have hdfΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
        hΨ_smooth.fderiv_of_isOpen hΨ_open (by simp)
      have hdfΨ_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, p₀) :=
        ((hdfΨ_smooth.contDiffAt
          (hΨ_open.mem_nhds ⟨trivial, hp₀_col⟩)).of_le (by simp)).differentiableAt one_ne_zero
      have hsymm : fderiv ℝ (fderiv ℝ Ψ) (0, p₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 ν) =
          fderiv ℝ (fderiv ℝ Ψ) (0, p₀) ((0 : ℝ), basisVec4 ν) ((1 : ℝ), (0 : Vec4)) := by
        refine second_derivative_symmetric_of_eventually (f := Ψ) ?_ hdfΨ_diff.hasFDerivAt _ _
        filter_upwards [hΨ_open.mem_nhds ⟨trivial, hp₀_col⟩] with p hp
        exact (((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero).hasFDerivAt
      have hlhs : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (s, p₀) ((0 : ℝ), basisVec4 ν))
          (fderiv ℝ (fderiv ℝ Ψ) (0, p₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 ν)) 0 := by
        have hin : HasDerivAt (fun s : ℝ => (s, p₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p₀)
        have hc1 := HasFDerivAt.comp_hasDerivAt 0 (l := fderiv ℝ Ψ)
          (f := fun s : ℝ => (s, p₀)) hdfΨ_diff.hasFDerivAt hin
        exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 ν)).hasFDerivAt.comp_hasDerivAt 0 hc1
      have hlhs_const : (fun s : ℝ => fderiv ℝ Ψ (s, p₀) ((0 : ℝ), basisVec4 ν)) =
          fun _ => basisVec4 ν σ := by
        ext s
        have hΨ_at : DifferentiableAt ℝ Ψ (s, p₀) :=
          ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hp₀_col⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin_y : HasFDerivAt (fun z : Vec4 => (s, z))
            (ContinuousLinearMap.inr ℝ ℝ Vec4) p₀ :=
          (hasFDerivAt_const s p₀).prodMk (hasFDerivAt_id p₀)
        have hc1 : HasFDerivAt (fun z : Vec4 => S.Φ_col s z σ)
            ((fderiv ℝ Ψ (s, p₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) p₀ :=
          hΨ_at.hasFDerivAt.comp p₀ hin_y
        have hΦs_diff : DifferentiableAt ℝ (S.Φ_col s) p₀ := by
          have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) (s, p₀) :=
            (contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ).contDiffAt
              (hΨ_open.mem_nhds ⟨trivial, hp₀_col⟩)
          exact ((hp_cd.comp p₀ (contDiffAt_const.prodMk contDiffAt_id)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hc2 : HasFDerivAt (fun z : Vec4 => S.Φ_col s z σ)
            ((coordCLM4 σ).comp (fderiv ℝ (S.Φ_col s) p₀)) p₀ :=
          (coordCLM4 σ).hasFDerivAt.comp p₀ hΦs_diff.hasFDerivAt
        have heq_clm := hc1.unique hc2
        have happ := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 ν)) heq_clm
        simpa [hall_id s] using happ
      rw [hlhs_const] at hlhs
      have hlhs_zero :
          fderiv ℝ (fderiv ℝ Ψ) (0, p₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 ν) = 0 :=
        hlhs.unique (hasDerivAt_const (0 : ℝ) (basisVec4 ν σ))
      have hrhs_Z : fderiv ℝ (fderiv ℝ Ψ) (0, p₀) ((0 : ℝ), basisVec4 ν) ((1 : ℝ), (0 : Vec4)) =
          pderiv4 ν (fun z => S.Z_col z σ) p₀ := by
        have hin_z : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
            (ContinuousLinearMap.inr ℝ ℝ Vec4) p₀ :=
          (hasFDerivAt_const (0 : ℝ) p₀).prodMk (hasFDerivAt_id p₀)
        have hc1 : HasFDerivAt (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4)))
            (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).comp
              (fderiv ℝ (fderiv ℝ Ψ) (0, p₀))).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) p₀ :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).hasFDerivAt.comp (0, p₀)
            hdfΨ_diff.hasFDerivAt).comp p₀ hin_z
        have hev_Z : (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) =ᶠ[nhds p₀]
            fun z : Vec4 => S.Z_col z σ := by
          filter_upwards [hU_open.mem_nhds hp₀_col] with z hz
          have hΨ_z : DifferentiableAt ℝ Ψ (0, z) :=
            ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hz⟩)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hd_z : HasDerivAt (fun s : ℝ => S.Φ_col s z σ)
              (fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (l := Ψ) (f := fun s : ℝ => (s, z))
              hΨ_z.hasFDerivAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
          rw [← S.periodic_collar_flow.flow_generator z hz σ]
          exact hd_z.deriv.symm
        have hcZ := hc1.congr_of_eventuallyEq hev_Z.symm
        simpa [pderiv4] using (congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 ν)) hcZ.fderiv).symm
      linarith
    -- Deduce `covDerivCovec4 S.g S.Z_col p₀ a b = 0`
    have hcov_zero : ∀ a b : Fin 4,
        covDerivCovec4 S.g S.Z_col p₀ a b = covDerivCovec4 S.g (fun _ => 0) p₀ a b := by
      intro a b
      have h0_rhs : covDerivCovec4 S.g (fun _ => 0) p₀ a b = 0 := by
        unfold covDerivCovec4
        have hlow0 : covectorLower4 S.g (fun _ => 0) = fun _ _ => (0 : ℝ) := by
          ext z δ; unfold covectorLower4; simp
        rw [hlow0, pderiv4_const]
        simp
      rw [h0_rhs]
      unfold covDerivCovec4
      have hlow_p₀ : ∀ δ : Fin 4, covectorLower4 S.g S.Z_col p₀ δ = 0 := by
        intro δ; unfold covectorLower4; simp [hZ_p₀]
      have hp_low : pderiv4 a (fun y => covectorLower4 S.g S.Z_col y b) p₀ = 0 := by
        unfold covectorLower4
        have hg_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => S.g y b μ) p₀ := fun μ =>
          (((S.vacuum.smooth b μ).contDiffAt
            ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp₀_Ω)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hZ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => S.Z_col y μ) p₀ := fun μ =>
          (((S.periodic_collar_flow.killing.smooth μ).contDiffAt
            (hU_open.mem_nhds hp₀_col)).of_le (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum Finset.univ (fun μ _ => (hg_d μ).fun_mul (hZ_d μ)) a]
        refine Finset.sum_eq_zero fun μ _ => ?_
        rw [pderiv4_mul (hg_d μ) (hZ_d μ) a, hZ_p₀, hpderivZ_zero a μ]
        simp
      rw [hp_low]
      simp [hlow_p₀]
    -- Apply `killing_eq_on_connected_of_jet_eq` on `Ucol`
    have hg_Ucol : IsSmoothLorentzianMetric4 S.g Ucol :=
      { open_domain := hU_open
        smooth := fun μ ν => (S.vacuum.smooth μ ν).mono fun _ hx => S.W_col_sub hx
        lorentzian := fun x hx => S.vacuum.lorentzian x (S.W_col_sub hx) }
    have hU_preconn : IsPreconnected Ucol := by
      have himg : Ucol = (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) ''
          ((Set.univ : Set ℝ) ×ˢ S.W_col) := by
        ext x
        constructor
        · intro hx; exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_eta x⟩
        · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
          exact (mem_stationaryCylinder4_spacetimePoint4 S.W_col t q).mpr hq
      rw [himg]
      have hcont : Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
        rw [continuous_pi_iff]
        intro μ
        cases μ using Fin.cases with
        | zero => exact continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
      exact (isPreconnected_univ.prod S.W_col_connected.isPreconnected).image _ hcont.continuousOn
    have hzero_kill : IsKillingField4 (fun _ => 0) S.g Ucol :=
      { smooth := fun _ => contDiffOn_const
        killing := fun x _ μ ν => by
          unfold lieDerivMetric4
          simp [pderiv4_const] }
    have hZ_eq_zero : ∀ x ∈ Ucol, S.Z_col x = 0 :=
      killing_eq_on_connected_of_jet_eq hg_Ucol hU_preconn
        S.periodic_collar_flow.killing hzero_kill hp₀_col hZ_p₀ hcov_zero
    -- Then `Φ_col π x = x` for every `x ∈ Ucol`, contradicting `effective_period π`
    obtain ⟨x_eff, hx_eff_U, hx_eff_ne⟩ :=
      S.periodic_collar_flow.effective_period Real.pi Real.pi_pos
        (by linarith [Real.pi_pos])
    apply hx_eff_ne
    ext μ
    let f : ℝ → ℝ := fun t => S.Φ_col t x_eff μ
    have hf_d : ∀ t : ℝ, HasDerivAt f 0 t := by
      intro t
      let y := S.Φ_col t x_eff
      have hy : y ∈ Ucol := S.periodic_collar_flow.flow_maps t x_eff hx_eff_U
      have hΨ_y : DifferentiableAt ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) :=
        (((S.periodic_collar_flow.flow_smooth μ).contDiffAt
          ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin_s : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec4)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      have hd1 : HasDerivAt (fun s : ℝ => S.Φ_col s y μ)
          (fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) ((1 : ℝ), (0 : Vec4))) 0 :=
        HasFDerivAt.comp_hasDerivAt 0
          (l := fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (f := fun s : ℝ => (s, y))
          hΨ_y.hasFDerivAt hin_s
      have hd2 := S.periodic_collar_flow.flow_generator y hy μ
      rw [hZ_eq_zero y hy, Pi.zero_apply] at hd2
      have hd_eq : fderiv ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) ((1 : ℝ), (0 : Vec4)) = 0 := by
        rw [← hd1.deriv, hd2]
      rw [hd_eq] at hd1
      have hsh_f : HasDerivAt (fun s : ℝ => f (t + s)) 0 0 := by
        have heq : (fun s : ℝ => f (t + s)) = fun s : ℝ => S.Φ_col s y μ := by
          ext s; dsimp only [f, y]
          rw [add_comm t s, S.periodic_collar_flow.flow_add s t x_eff hx_eff_U]
        rwa [heq]
      rw [hasDerivAt_iff_tendsto_slope_zero] at hsh_f ⊢
      simpa only [zero_add, add_zero] using hsh_f
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hf_d t).differentiableAt) (fun t => (hf_d t).deriv) Real.pi 0
    dsimp only [f] at hconst
    rw [hconst, S.periodic_collar_flow.flow_zero x_eff hx_eff_U]
  -- Rule out `|m| ≥ 2` via `no_subperiod_fixed_jet4`
  have hm_pm1 : m = 1 ∨ m = -1 := by
    by_contra hnot
    push Not at hnot
    let k : ℕ := m.natAbs
    have hk2 : 2 ≤ k := by
      dsimp only [k]; omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let θ₀ : ℝ := 2 * Real.pi / (k : ℝ)
    have hrot_θ₀ : rotMat2 ((m : ℝ) * θ₀) = 1 := by
      have hcast : (m : ℝ) = (k : ℝ) ∨ (m : ℝ) = -(k : ℝ) := by
        rcases Int.natAbs_eq m with h | h
        · left; rw [h]; simp [k]
        · right; rw [h]; simp [k]
      rcases hcast with hm_pos | hm_neg
      · dsimp only [θ₀]
        rw [hm_pos, mul_div_cancel₀ _ hk_ne]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2]
      · dsimp only [θ₀]
        rw [hm_neg, neg_mul, mul_div_cancel₀ _ hk_ne]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2]
    exact S.no_subperiod_fixed_jet4 hk2 hp₀_col (hfix4 θ₀) (hfderiv4_id_of_rot_id θ₀ hrot_θ₀)
  refine ⟨m, hm_pm1, fun α => ?_⟩
  have h1 := hfderiv_e α 0
  have h2 := hfderiv_e α 1
  dsimp only [e, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [hm_rot α] at h1 h2
  exact ⟨h1, h2⟩

/-- Regular (non-axis) horizon sphere locus `S²_reg = {u ∈ S² | Ẑ(u) ≠ 0}`. -/
def regSphere3 (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {u ∈ unitSphere3 | S.sphereGen3 u ≠ 0}

/-- Radial retraction `π_sph(y) = ‖y‖⁻¹ y` onto `unitSphere3` on `ℝ³ \ {0}`. -/
def radialProj3 (y : Vec3) : Vec3 :=
  (euclidNorm3 y)⁻¹ • y

lemma euclidNormSq3_pos_of_mem_exteriorBall3 {R : ℝ} {y : Vec3}
    (hy : y ∈ exteriorBall3 R) : 0 < euclidNormSq3 y :=
  lt_of_le_of_lt (sq_nonneg R) hy

lemma euclidNorm3_pos_of_mem_exteriorBall3 {R : ℝ} {y : Vec3}
    (hy : y ∈ exteriorBall3 R) : 0 < euclidNorm3 y :=
  Real.sqrt_pos.mpr (euclidNormSq3_pos_of_mem_exteriorBall3 hy)

lemma contDiffOn_euclidNorm3 {R : ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) euclidNorm3 (exteriorBall3 R) :=
  contDiff_euclidNormSq3.contDiffOn.sqrt fun _ hy =>
    ne_of_gt (euclidNormSq3_pos_of_mem_exteriorBall3 hy)

lemma contDiffOn_radialProj3 {R : ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) radialProj3 (exteriorBall3 R) := by
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 => (euclidNorm3 y)⁻¹) (exteriorBall3 R) := by
    have heq : (fun y : Vec3 => (euclidNorm3 y)⁻¹) = fun y : Vec3 => 1 / euclidNorm3 y := by
      ext y; exact (one_div _).symm
    rw [heq]
    exact contDiffOn_const.div contDiffOn_euclidNorm3 fun _ hy =>
      ne_of_gt (euclidNorm3_pos_of_mem_exteriorBall3 hy)
  exact hinv.smul contDiffOn_id

lemma radialProj3_mem_unitSphere3 {y : Vec3} (hy : 0 < euclidNormSq3 y) :
    radialProj3 y ∈ unitSphere3 := by
  change euclidNormSq3 (radialProj3 y) = 1
  unfold radialProj3 euclidNorm3
  rw [euclidNormSq3_smul, inv_pow, Real.sq_sqrt (le_of_lt hy), inv_mul_cancel₀ (ne_of_gt hy)]

lemma radialProj3_eq_self {u : Vec3} (hu : u ∈ unitSphere3) :
    radialProj3 u = u := by
  have hu1 : euclidNormSq3 u = 1 := hu
  simp [radialProj3, euclidNorm3, hu1]

lemma radialProj3_smul_pos {c : ℝ} (hc : 0 < c) (y : Vec3) :
    radialProj3 (c • y) = radialProj3 y := by
  unfold radialProj3 euclidNorm3
  rw [euclidNormSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc),
      mul_inv, smul_smul]
  congr 1
  field_simp [ne_of_gt hc]

lemma fderiv_radialProj3_on_unitSphere3 {u : Vec3} (hu : u ∈ unitSphere3) (v : Vec3) :
    fderiv ℝ radialProj3 u v = tangProj3 u v := by
  have hu_ext : u ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
    have hu1 : euclidNormSq3 u = 1 := hu
    rw [hu1]; norm_num
  have hdiff : DifferentiableAt ℝ radialProj3 u :=
    ((contDiffOn_radialProj3.contDiffAt
      ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu_ext)).of_le
      (by simp)).differentiableAt one_ne_zero
  -- Check `fderiv radialProj3 u u = 0` via radial curve `t ↦ (1 + t) • u`
  have hf_u : fderiv ℝ radialProj3 u u = 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 + t) • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u
    have hat : HasFDerivAt radialProj3 (fderiv ℝ radialProj3 u) (((1 : ℝ) + 0) • u) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := radialProj3)
      (f := fun t : ℝ => (1 + t) • u) hat hlin
    have hev : (fun t : ℝ => radialProj3 ((1 + t) • u)) =ᶠ[nhds (0 : ℝ)] fun _ => u := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      rw [radialProj3_smul_pos (by linarith) u, radialProj3_eq_self hu]
    exact ((hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) u))
  -- Check `fderiv radialProj3 u z = z` for `z = tangProj3 u v` via `unitSphere3Curve u z`
  let z := tangProj3 u v
  have hz_orth : (∑ i : Fin 3, u i * z i) = 0 := tangProj3_orth hu v
  have hf_z : fderiv ℝ radialProj3 u z = z := by
    have hat : HasFDerivAt radialProj3 (fderiv ℝ radialProj3 u) (unitSphere3Curve u z 0) := by
      rw [unitSphere3Curve_zero]; exact hdiff.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := radialProj3)
      (f := unitSphere3Curve u z) hat (hasDerivAt_unitSphere3Curve u z)
    have heq : radialProj3 ∘ unitSphere3Curve u z = unitSphere3Curve u z := by
      ext t i
      exact congr_fun (radialProj3_eq_self (unitSphere3Curve_mem hu hz_orth t)) i
    rw [heq] at hcomp
    exact hcomp.unique (hasDerivAt_unitSphere3Curve u z)
  have hv_split : v = (∑ i : Fin 3, u i * v i) • u + z := by
    dsimp only [z, tangProj3]; abel
  conv_lhs => rw [hv_split]
  rw [map_add, map_smul, hf_u, smul_zero, zero_add, hf_z]

lemma hasDerivAt_cos_const_mul_zero (c : ℝ) :
    HasDerivAt (fun β : ℝ => Real.cos (c * β)) 0 0 := by
  have hlin : HasDerivAt (fun β : ℝ => c * β) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hc := HasFDerivAt.comp_hasDerivAt 0 (l := Real.cos)
    (f := fun β : ℝ => c * β) (Real.hasDerivAt_cos (c * 0)).hasFDerivAt hlin
  have hval : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (c * 0))) c = 0 := by
    simp
  change HasDerivAt (fun β : ℝ => Real.cos (c * β)) _ 0 at hc
  rwa [hval] at hc

lemma hasDerivAt_sin_const_mul_zero (c : ℝ) :
    HasDerivAt (fun β : ℝ => Real.sin (c * β)) c 0 := by
  have hlin : HasDerivAt (fun β : ℝ => c * β) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hs := HasFDerivAt.comp_hasDerivAt 0 (l := Real.sin)
    (f := fun β : ℝ => c * β) (Real.hasDerivAt_sin (c * 0)).hasFDerivAt hlin
  have hval : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (c * 0))) c = c := by
    simp
  change HasDerivAt (fun β : ℝ => Real.sin (c * β)) _ 0 at hs
  rwa [hval] at hs

/-- Continuous linear map `v ↦ tangProj3 u v` on `Vec3`. -/
def tangProjCLM3 (u : Vec3) : Vec3 →L[ℝ] Vec3 :=
  ContinuousLinearMap.id ℝ Vec3 - (∑ r : Fin 3, u r • coordCLM3 r).smulRight u

lemma tangProjCLM3_apply (u v : Vec3) : tangProjCLM3 u v = tangProj3 u v := by
  ext k
  simp [tangProjCLM3, tangProj3, coordCLM3_apply]

/-- Continuous linear functional `v ↦ bilinForm3 M e v` on `Vec3`. -/
def bilinLeftCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) (e : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (∑ j : Fin 3, e j * M j i) • coordCLM3 i

lemma bilinLeftCLM3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (e v : Vec3) :
    bilinLeftCLM3 M e v = bilinForm3 M e v := by
  unfold bilinLeftCLM3 bilinForm3
  simp only [Fin.sum_univ_three, _root_.add_apply, FunLike.coe_smul,
    Pi.smul_apply, coordCLM3_apply, smul_eq_mul]
  ring

lemma continuous_det_clm3 :
    Continuous (fun L : Vec3 →L[ℝ] Vec3 => (L : Vec3 →ₗ[ℝ] Vec3).det) := by
  have heq_det : (fun L : Vec3 →L[ℝ] Vec3 => (L : Vec3 →ₗ[ℝ] Vec3).det) =
      fun L => (Matrix.of fun i j : Fin 3 => L (basisVec3 j) i).det := by
    ext L
    rw [← LinearMap.det_toMatrix' (L : Vec3 →ₗ[ℝ] Vec3)]
    congr 1
    ext i j
    rw [LinearMap.toMatrix'_apply]
    dsimp only [Matrix.of_apply, ContinuousLinearMap.coe_coe]
    have hb : basisVec3 j = Pi.single j (1 : ℝ) := by
      ext k
      by_cases hkj : k = j <;> simp [basisVec3, hkj]
    rw [hb]
  rw [heq_det]
  have hentry_c : ∀ i j : Fin 3,
      Continuous (fun L : Vec3 →L[ℝ] Vec3 => L (basisVec3 j) i) :=
    fun i j => (continuous_apply i).comp
      ((ContinuousLinearMap.apply ℝ Vec3 (basisVec3 j)).continuous)
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  continuity

/-- Continuous linear equivalence on `Vec3` decomposing `v` into `(⟨u₀, v⟩, g_S(e₁, v^⊤), g_S(e₂, v^⊤))`
for an oriented `S.sphereMetric3 u₀`-orthonormal tangent frame `(e₁, e₂)` at `u₀ ∈ unitSphere3`. -/
def bochnerFrameEquiv3 (S : RotatingDegenerateVacuumExterior4)
    {u₀ e₁ e₂ : Vec3} (hu₀ : u₀ ∈ unitSphere3)
    (he₁_orth : (∑ i : Fin 3, u₀ i * e₁ i) = 0)
    (he₂_orth : (∑ i : Fin 3, u₀ i * e₂ i) = 0)
    (he₁_unit : quadForm3 (S.sphereMetric3 u₀) e₁ = 1)
    (he₂_unit : quadForm3 (S.sphereMetric3 u₀) e₂ = 1)
    (he₁_e₂ : bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ = 0)
    (hdet_pos : 0 < det3 u₀ e₁ e₂) : Vec3 ≃L[ℝ] Vec3 := by
  let L_fwd : Vec3 →L[ℝ] Vec3 :=
    (∑ i : Fin 3, u₀ i • coordCLM3 i).smulRight (basisVec3 0) +
    ((bilinLeftCLM3 (S.sphereMetric3 u₀) e₁).comp (tangProjCLM3 u₀)).smulRight (basisVec3 1) +
    ((bilinLeftCLM3 (S.sphereMetric3 u₀) e₂).comp (tangProjCLM3 u₀)).smulRight (basisVec3 2)
  let L_inv : Vec3 →L[ℝ] Vec3 :=
    (coordCLM3 0).smulRight u₀ + (coordCLM3 1).smulRight e₁ + (coordCLM3 2).smulRight e₂
  have hL_fwd_apply : ∀ v : Vec3,
      L_fwd v =
        ![∑ i : Fin 3, u₀ i * v i,
          bilinForm3 (S.sphereMetric3 u₀) e₁ (tangProj3 u₀ v),
          bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v)] := by
    intro v
    ext k
    fin_cases k <;>
      simp [L_fwd, basisVec3, coordCLM3_apply, bilinLeftCLM3_apply, tangProjCLM3_apply]
  have hL_inv_apply : ∀ y : Vec3, L_inv y = y 0 • u₀ + y 1 • e₁ + y 2 • e₂ := fun _ => rfl
  have hu₀_dot : (∑ i : Fin 3, u₀ i * u₀ i) = 1 := by
    have h1 : euclidNormSq3 u₀ = 1 := hu₀
    simpa [euclidNormSq3, sq] using h1
  have hsh : u₀ ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu₀
  have hsymm_u₀ : (S.sphereMetric3 u₀).IsSymm := S.sphereMetric3_symm hsh
  have he₂_e₁ : bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ = 0 := by
    have h21 : bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ =
        bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ := by
      unfold bilinForm3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : S.sphereMetric3 u₀ i j = S.sphereMetric3 u₀ j i := by
        have := congr_fun (congr_fun hsymm_u₀ j) i
        simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    rw [h21, he₁_e₂]
  have hL_fwd_inv : ∀ y : Vec3, L_fwd (L_inv y) = y := by
    intro y
    rw [hL_fwd_apply, hL_inv_apply]
    have hdot : (∑ i : Fin 3, u₀ i * (y 0 • u₀ + y 1 • e₁ + y 2 • e₂) i) = y 0 := by
      have h1 : (∑ i : Fin 3, u₀ i * (y 0 • u₀ + y 1 • e₁ + y 2 • e₂) i) =
          y 0 * (∑ i : Fin 3, u₀ i * u₀ i) + y 1 * (∑ i : Fin 3, u₀ i * e₁ i) +
            y 2 * (∑ i : Fin 3, u₀ i * e₂ i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [h1, hu₀_dot, he₁_orth, he₂_orth]; ring
    have htp : tangProj3 u₀ (y 0 • u₀ + y 1 • e₁ + y 2 • e₂) = y 1 • e₁ + y 2 • e₂ := by
      rw [← tangProjCLM3_apply, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [tangProjCLM3_apply, tangProj3_self hu₀, tangProj3_eq_self_of_orth he₁_orth,
        tangProj3_eq_self_of_orth he₂_orth, smul_zero, zero_add]
    have hb1 : bilinForm3 (S.sphereMetric3 u₀) e₁ (y 1 • e₁ + y 2 • e₂) = y 1 := by
      have hlin : bilinForm3 (S.sphereMetric3 u₀) e₁ (y 1 • e₁ + y 2 • e₂) =
          y 1 * quadForm3 (S.sphereMetric3 u₀) e₁ +
            y 2 * bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin, he₁_unit, he₁_e₂]; ring
    have hb2 : bilinForm3 (S.sphereMetric3 u₀) e₂ (y 1 • e₁ + y 2 • e₂) = y 2 := by
      have hlin : bilinForm3 (S.sphereMetric3 u₀) e₂ (y 1 • e₁ + y 2 • e₂) =
          y 1 * bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ +
            y 2 * quadForm3 (S.sphereMetric3 u₀) e₂ := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin, he₂_e₁, he₂_unit]; ring
    rw [hdot, htp, hb1, hb2]
    ext k; fin_cases k <;> rfl
  have hL_inv_fwd : ∀ v : Vec3, L_inv (L_fwd v) = v := by
    intro v
    rw [hL_fwd_apply, hL_inv_apply]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![∑ i : Fin 3, u₀ i * v i,
        bilinForm3 (S.sphereMetric3 u₀) e₁ (tangProj3 u₀ v),
        bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v)] : Vec3) 2 =
        bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v) := rfl
    rw [h2]
    have htp_exp := S.tangent_eq_orthonormal_expansion hu₀ he₁_orth he₂_orth
      he₁_unit he₂_unit he₁_e₂ hdet_pos (tangProj3_orth hu₀ v)
    have hv_split : (∑ i : Fin 3, u₀ i * v i) • u₀ + tangProj3 u₀ v = v := by
      unfold tangProj3; abel
    rw [add_assoc, ← htp_exp, hv_split]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap L_fwd.toLinearMap L_inv.toLinearMap
        (LinearMap.ext hL_fwd_inv) (LinearMap.ext hL_inv_fwd)
      continuous_toFun := L_fwd.continuous
      continuous_invFun := L_inv.continuous }

lemma bochnerFrameEquiv3_apply (S : RotatingDegenerateVacuumExterior4)
    {u₀ e₁ e₂ : Vec3} (hu₀ : u₀ ∈ unitSphere3)
    (he₁_orth : (∑ i : Fin 3, u₀ i * e₁ i) = 0)
    (he₂_orth : (∑ i : Fin 3, u₀ i * e₂ i) = 0)
    (he₁_unit : quadForm3 (S.sphereMetric3 u₀) e₁ = 1)
    (he₂_unit : quadForm3 (S.sphereMetric3 u₀) e₂ = 1)
    (he₁_e₂ : bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ = 0)
    (hdet_pos : 0 < det3 u₀ e₁ e₂) (v : Vec3) :
    S.bochnerFrameEquiv3 hu₀ he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos v =
      ![∑ i : Fin 3, u₀ i * v i,
        bilinForm3 (S.sphereMetric3 u₀) e₁ (tangProj3 u₀ v),
        bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v)] := by
  ext k
  fin_cases k <;>
    simp [bochnerFrameEquiv3, basisVec3, coordCLM3_apply, bilinLeftCLM3_apply, tangProjCLM3_apply]

lemma bochnerFrameEquiv3_symm_apply (S : RotatingDegenerateVacuumExterior4)
    {u₀ e₁ e₂ : Vec3} (hu₀ : u₀ ∈ unitSphere3)
    (he₁_orth : (∑ i : Fin 3, u₀ i * e₁ i) = 0)
    (he₂_orth : (∑ i : Fin 3, u₀ i * e₂ i) = 0)
    (he₁_unit : quadForm3 (S.sphereMetric3 u₀) e₁ = 1)
    (he₂_unit : quadForm3 (S.sphereMetric3 u₀) e₂ = 1)
    (he₁_e₂ : bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ = 0)
    (hdet_pos : 0 < det3 u₀ e₁ e₂) (y : Vec3) :
    (S.bochnerFrameEquiv3 hu₀ he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos).symm y =
      y 0 • u₀ + y 1 • e₁ + y 2 • e₂ :=
  rfl

/-- `3D`-extended Bochner linearization around any zero `u₀ ∈ unitSphere3` of `S.sphereGen3`,
yielding an isolated-zero neighborhood `V₀` and a smooth normalized radial curve `γ_pole` on
`unitSphere3` through `u₀` with `Ẑ(γ_pole t) = (m t) • v₂(t)`. -/
lemma bochner_pole_curve (S : RotatingDegenerateVacuumExterior4)
    {u₀ : Vec3} (hu₀ : u₀ ∈ unitSphere3) (hzero : S.sphereGen3 u₀ = 0) :
    ∃ (e₁ e₂ : Vec3) (m : ℤ) (V₀ : Set Vec3) (δ₁ : ℝ) (γ_pole v₂ : ℝ → Vec3),
      (∑ i : Fin 3, u₀ i * e₁ i) = 0 ∧
      (∑ i : Fin 3, u₀ i * e₂ i) = 0 ∧
      quadForm3 (S.sphereMetric3 u₀) e₁ = 1 ∧
      quadForm3 (S.sphereMetric3 u₀) e₂ = 1 ∧
      bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ = 0 ∧
      Real.sqrt (S.sphereMetric3 u₀).det * det3 u₀ e₁ e₂ = 1 ∧
      (m = 1 ∨ m = -1) ∧
      IsOpen V₀ ∧ u₀ ∈ V₀ ∧
      (∀ w ∈ V₀ ∩ unitSphere3, S.sphereGen3 w = 0 ↔ w = u₀) ∧
      0 < δ₁ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ_pole (Metric.ball 0 δ₁) ∧
      ContinuousOn v₂ (Metric.ball 0 δ₁) ∧
      γ_pole 0 = u₀ ∧
      HasDerivAt γ_pole e₁ 0 ∧
      v₂ 0 = e₂ ∧
      (∀ t : ℝ, |t| < δ₁ → γ_pole t ∈ unitSphere3) ∧
      (∀ t : ℝ, |t| < δ₁ → S.sphereGen3 (γ_pole t) = ((m : ℝ) * t) • v₂ t) ∧
      (∀ t : ℝ, 0 < |t| → |t| < δ₁ → γ_pole t ∈ S.regSphere3) := by
  obtain ⟨e₁, e₂, he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂, hdet_pos, hvol_one⟩ :=
    S.exists_oriented_orthonormal_tangent_frame hu₀
  obtain ⟨m, hm_pm1, hm_fderiv⟩ := S.pole_rotation_weight_pm_one hu₀ hzero
    he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos
  have hsh : u₀ ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu₀
  have hu₀_ext : u₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u₀
    have h1 : euclidNormSq3 u₀ = 1 := hu₀
    rw [h1]; norm_num
  have hfix3 : ∀ α : ℝ, S.sphereFlow3 α u₀ = u₀ :=
    S.sphereFlow3_eq_self_of_sphereGen3_eq_zero hsh hzero
  have hm_ne : (m : ℝ) ≠ 0 := by
    rcases hm_pm1 with rfl | rfl <;> norm_num
  let e_frame : Fin 2 → Vec3 := ![e₁, e₂]
  -- Define `3D` Bochner map `Ψ_B : Vec3 → Vec3` on `exteriorBall3 (1 / 2)` via `radialProj3`
  let U_dom : Set Vec3 := exteriorBall3 (1 / 2 : ℝ)
  have hU_dom_open : IsOpen U_dom := isOpen_exteriorBall3 (1 / 2 : ℝ)
  let F_int : Fin 2 → ℝ × Vec3 → ℝ := fun a p =>
    ∑ b : Fin 2, rotMat2 (-(m : ℝ) * p.1) a b *
      bilinForm3 (S.sphereMetric3 u₀) (e_frame b)
        (tangProj3 u₀ (S.sphereFlow3 p.1 (radialProj3 p.2)))
  let Ψ_B : Vec3 → Vec3 := fun w =>
    ![(1 / 2 : ℝ) * (euclidNormSq3 w - 1),
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, w),
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w)]
  have hflow_rad_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 (radialProj3 p.2))
      ((Set.univ : Set ℝ) ×ˢ U_dom) := by
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, radialProj3 p.2))
        ((Set.univ : Set ℝ) ×ˢ U_dom) :=
      contDiffOn_fst.prodMk (contDiffOn_radialProj3.comp contDiffOn_snd fun _ hp => hp.2)
    have hm : MapsTo (fun p : ℝ × Vec3 => (p.1, radialProj3 p.2))
        ((Set.univ : Set ℝ) ×ˢ U_dom) ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
      fun p hp => ⟨trivial, S.unitSphere3_sub_sphereShell3
        (radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hp.2))⟩
    exact S.contDiffOn_sphereFlow3.comp hin hm
  have hF_int_cd : ∀ a : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (F_int a) ((Set.univ : Set ℝ) ×ˢ U_dom) := by
    intro a
    refine ContDiffOn.sum fun b _ => ?_
    have hrot_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => rotMat2 (-(m : ℝ) * p.1) a b) := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => -(m : ℝ) * p.1) :=
        contDiff_const.mul contDiff_fst
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, rotMat2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact Real.contDiff_cos.comp harg
      · exact (Real.contDiff_sin.comp harg).neg
      · exact Real.contDiff_sin.comp harg
      · exact Real.contDiff_cos.comp harg
    have htp_flow : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => tangProj3 u₀ (S.sphereFlow3 p.1 (radialProj3 p.2)))
        ((Set.univ : Set ℝ) ×ˢ U_dom) := by
      rw [contDiffOn_pi]
      intro k
      unfold tangProj3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hfk : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 (radialProj3 p.2) k)
          ((Set.univ : Set ℝ) ×ˢ U_dom) :=
        (coordCLM3 k).contDiff.comp_contDiffOn hflow_rad_cd
      have hdot : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec3 => ∑ i : Fin 3, u₀ i * S.sphereFlow3 p.1 (radialProj3 p.2) i)
          ((Set.univ : Set ℝ) ×ˢ U_dom) :=
        ContDiffOn.sum fun i _ =>
          contDiffOn_const.mul ((coordCLM3 i).contDiff.comp_contDiffOn hflow_rad_cd)
      exact hfk.sub (hdot.mul contDiffOn_const)
    have hbil_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 =>
          bilinForm3 (S.sphereMetric3 u₀) (e_frame b)
            (tangProj3 u₀ (S.sphereFlow3 p.1 (radialProj3 p.2))))
        ((Set.univ : Set ℝ) ×ˢ U_dom) := by
      unfold bilinForm3
      refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
      exact contDiffOn_const.mul ((coordCLM3 j).contDiff.comp_contDiffOn htp_flow)
    exact hrot_cd.contDiffOn.mul hbil_cd
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_B U_dom := by
    rw [contDiffOn_pi]
    intro k
    fin_cases k
    · dsimp only [Ψ_B, Matrix.cons_val_zero]
      exact contDiffOn_const.mul (contDiff_euclidNormSq3.contDiffOn.sub contDiffOn_const)
    · dsimp only [Ψ_B, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact contDiffOn_const.mul
        (contDiffOn_top_intervalIntegral_fin hU_dom_open (hF_int_cd 0) 0 (2 * Real.pi))
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w)) U_dom
      exact contDiffOn_const.mul
        (contDiffOn_top_intervalIntegral_fin hU_dom_open (hF_int_cd 1) 0 (2 * Real.pi))
  have hΨ_u₀ : Ψ_B u₀ = 0 := by
    have hu₀_1 : euclidNormSq3 u₀ = 1 := hu₀
    have htp0 : tangProj3 u₀ u₀ = 0 := tangProj3_self hu₀
    have hF0 : ∀ (a : Fin 2) (α : ℝ), F_int a (α, u₀) = 0 := by
      intro a α
      dsimp only [F_int]
      rw [radialProj3_eq_self hu₀, hfix3 α, htp0]
      unfold bilinForm3; simp
    ext k
    fin_cases k
    · simp [Ψ_B, hu₀_1]
    · change (2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, u₀)) = 0
      simp_rw [hF0 0]; simp
    · change (2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, u₀)) = 0
      simp_rw [hF0 1]; simp
  -- Equivariance `Ψ_B (sphereFlow3 β w)` for `w ∈ unitSphere3`
  have hΨ_equiv : ∀ (β : ℝ) {w : Vec3}, w ∈ unitSphere3 →
      Ψ_B (S.sphereFlow3 β w) =
        ![0,
          rotMat2 ((m : ℝ) * β) 0 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 0 1 * Ψ_B w 2,
          rotMat2 ((m : ℝ) * β) 1 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 1 1 * Ψ_B w 2] := by
    intro β w hw
    have hw_sh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
    have hw_ext : w ∈ U_dom := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have h1 : euclidNormSq3 w = 1 := hw
      rw [h1]; norm_num
    have hwβ : S.sphereFlow3 β w ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 β hw
    have hper : ∀ a : Fin 2, Function.Periodic (fun α : ℝ => F_int a (α, w)) (2 * Real.pi) := by
      intro a α
      dsimp only [F_int]
      rw [radialProj3_eq_self hw]
      have hfl : S.sphereFlow3 (α + 2 * Real.pi) w = S.sphereFlow3 α w := by
        rw [S.sphereFlow3_add α (2 * Real.pi) hw_sh, S.sphereFlow3_period hw_sh]
      have hrm : rotMat2 (-(m : ℝ) * (α + 2 * Real.pi)) = rotMat2 (-(m : ℝ) * α) := by
        have harg : -(m : ℝ) * (α + 2 * Real.pi) =
            -(m : ℝ) * α + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        have hc_per := Real.cos_add_int_mul_two_pi (-(m : ℝ) * α) (-m)
        have hs_per := Real.sin_add_int_mul_two_pi (-(m : ℝ) * α) (-m)
        rw [harg]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, rotMat2, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hc_per, hs_per]
      rw [hfl, hrm]
    have hcont : ∀ a : Fin 2, Continuous (fun α : ℝ => F_int a (α, w)) := by
      intro a
      have hin : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => (α, w)) :=
        contDiff_id.prodMk contDiff_const
      exact ((hF_int_cd a).continuousOn.comp_continuous hin.continuous
        fun α => ⟨trivial, hw_ext⟩)
    have hid_a : ∀ a : Fin 2,
        (∫ α in (0 : ℝ)..(2 * Real.pi), F_int a (α, S.sphereFlow3 β w)) =
        rotMat2 ((m : ℝ) * β) a 0 * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, w)) +
        rotMat2 ((m : ℝ) * β) a 1 * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w)) := by
      intro a
      have hshift_fn : ∀ α : ℝ,
          F_int a (α, S.sphereFlow3 β w) =
            rotMat2 ((m : ℝ) * β) a 0 * F_int 0 (α + β, w) +
            rotMat2 ((m : ℝ) * β) a 1 * F_int 1 (α + β, w) := by
        intro α
        dsimp only [F_int]
        rw [radialProj3_eq_self hwβ, radialProj3_eq_self hw]
        have hfl : S.sphereFlow3 α (S.sphereFlow3 β w) = S.sphereFlow3 (α + β) w :=
          (S.sphereFlow3_add α β hw_sh).symm
        have hrot_split : rotMat2 (-(m : ℝ) * α) =
            rotMat2 ((m : ℝ) * β) * rotMat2 (-(m : ℝ) * (α + β)) := by
          rw [← rotMat2_add]
          congr 1; ring
        simp_rw [hfl, hrot_split]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      simp_rw [hshift_fn]
      have hint0 : IntervalIntegrable (fun α => F_int 0 (α + β, w)) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((hcont 0).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      have hint1 : IntervalIntegrable (fun α => F_int 1 (α + β, w)) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((hcont 1).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hint0.const_mul _) (hint1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_periodic_add (hcont 0) (hper 0) β,
          intervalIntegral_periodic_add (hcont 1) (hper 1) β]
    ext k
    fin_cases k
    · have hwβ1 : euclidNormSq3 (S.sphereFlow3 β w) = 1 := hwβ
      simp [Ψ_B, hwβ1]
    · change (2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, S.sphereFlow3 β w)) = _
      rw [hid_a 0]
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      change _ = rotMat2 (↑m * β) 0 0 * ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, w)) +
        rotMat2 (↑m * β) 0 1 * ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w))
      ring
    · change (2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, S.sphereFlow3 β w)) =
        rotMat2 (↑m * β) 1 0 * Ψ_B w 1 + rotMat2 (↑m * β) 1 1 * Ψ_B w 2
      rw [hid_a 1]
      change _ = rotMat2 (↑m * β) 1 0 * ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, w)) +
        rotMat2 (↑m * β) 1 1 * ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w))
      ring
  -- Forward and inverse CLMs at `u₀` via `bochnerFrameEquiv3`
  let L_equiv : Vec3 ≃L[ℝ] Vec3 :=
    S.bochnerFrameEquiv3 hu₀ he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos
  let L_fwd : Vec3 →L[ℝ] Vec3 := (L_equiv : Vec3 →L[ℝ] Vec3)
  let L_inv : Vec3 →L[ℝ] Vec3 := (L_equiv.symm : Vec3 →L[ℝ] Vec3)
  have hL_fwd_apply : ∀ v : Vec3,
      L_fwd v =
        ![∑ i : Fin 3, u₀ i * v i,
          bilinForm3 (S.sphereMetric3 u₀) e₁ (tangProj3 u₀ v),
          bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v)] :=
    S.bochnerFrameEquiv3_apply hu₀ he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos
  have hL_inv_apply : ∀ y : Vec3, L_inv y = y 0 • u₀ + y 1 • e₁ + y 2 • e₂ :=
    S.bochnerFrameEquiv3_symm_apply hu₀ he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos
  have hsymm_u₀ : (S.sphereMetric3 u₀).IsSymm := S.sphereMetric3_symm hsh
  have he₂_e₁ : bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ = 0 := by
    have h21 : bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ =
        bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ := by
      unfold bilinForm3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : S.sphereMetric3 u₀ i j = S.sphereMetric3 u₀ j i := by
        have := congr_fun (congr_fun hsymm_u₀ j) i
        simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    rw [h21, he₁_e₂]
  have hΨ_hd : HasFDerivAt Ψ_B (L_equiv : Vec3 →L[ℝ] Vec3) u₀ := by
    change HasFDerivAt Ψ_B L_fwd u₀
    have hk0 : HasFDerivAt (fun w : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 w - 1))
        ((coordCLM3 0).comp L_fwd) u₀ := by
      have hsum : HasFDerivAt euclidNormSq3 (∑ i : Fin 3, (2 * u₀ i) • coordCLM3 i) u₀ := by
        have heq_sq : euclidNormSq3 = fun z : Vec3 => ∑ i : Fin 3, z i * z i := by
          ext z; simp [euclidNormSq3, sq]
        rw [heq_sq]
        refine HasFDerivAt.fun_sum fun i _ => ?_
        have hp := ((coordCLM3 i).hasFDerivAt (x := u₀)).mul
          ((coordCLM3 i).hasFDerivAt (x := u₀))
        have hL : u₀ i • coordCLM3 i + u₀ i • coordCLM3 i = (2 * u₀ i) • coordCLM3 i := by
          ext z; simp [coordCLM3]; ring
        change HasFDerivAt (fun z : Vec3 => z i * z i) _ u₀ at hp
        rwa [coordCLM3_apply, hL] at hp
      have h1 := (hsum.sub_const 1).const_mul (1 / 2 : ℝ)
      have hL2 : (1 / 2 : ℝ) • (∑ i : Fin 3, (2 * u₀ i) • coordCLM3 i) =
          (coordCLM3 0).comp L_fwd := by
        ext z
        rw [ContinuousLinearMap.comp_apply, coordCLM3_apply, hL_fwd_apply]
        simp only [Fin.sum_univ_three, _root_.add_apply, FunLike.coe_smul,
          Pi.smul_apply, coordCLM3_apply, smul_eq_mul, Matrix.cons_val_zero]
        ring
      change HasFDerivAt (fun w : Vec3 => (1 / 2 : ℝ) * (euclidNormSq3 w - 1)) _ u₀ at h1
      rwa [hL2] at h1
    have hka : ∀ a : Fin 2,
        HasFDerivAt
          (fun w : Vec3 => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int a (α, w))
          ((coordCLM3 a.succ).comp L_fwd) u₀ := by
      intro a
      have hint := (hasFDerivAt_intervalIntegral_fin hU_dom_open
        ((hF_int_cd a).of_le (by simp)) 0 (2 * Real.pi) hu₀_ext).const_mul (2 * Real.pi)⁻¹
      refine hint.congr_fderiv ?_
      ext v
      have hF_α_fderiv :
          (∑ i : Fin 3,
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              fderiv ℝ (F_int a) (t, u₀) (0, basisVecFin 3 i)) •
              coordCLMFin 3 i) v =
          ∫ t in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (F_int a) (t, u₀) (0, v) := by
        simp only [FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, coordCLMFin, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
        have hcont_i : ∀ i : Fin 3,
            IntervalIntegrable
              (fun t => fderiv ℝ (F_int a) (t, u₀) (0, basisVecFin 3 i) * v i)
              MeasureTheory.volume 0 (2 * Real.pi) := by
          intro i
          have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (F_int a))
              ((Set.univ : Set ℝ) ×ˢ U_dom) :=
            (hF_int_cd a).fderiv_of_isOpen (isOpen_univ.prod hU_dom_open) (by simp)
          have hpath : Continuous (fun t : ℝ => (t, u₀)) :=
            continuous_id.prodMk continuous_const
          have hc1 : Continuous (fun t : ℝ =>
              fderiv ℝ (F_int a) (t, u₀) (0, basisVecFin 3 i)) :=
            ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin 3 i)).continuous.comp_continuousOn
              hdf_cd.continuousOn).comp_continuous hpath fun t => ⟨trivial, hu₀_ext⟩
          exact (hc1.mul continuous_const).intervalIntegrable _ _
        have hmul_int : ∀ i : Fin 3,
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              fderiv ℝ (F_int a) (t, u₀) (0, basisVecFin 3 i)) * v i =
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              fderiv ℝ (F_int a) (t, u₀) (0, basisVecFin 3 i) * v i :=
          fun i => (intervalIntegral.integral_mul_const _ _).symm
        simp_rw [hmul_int]
        rw [← intervalIntegral.integral_finsetSum fun i _ => hcont_i i]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hlin_v : ((0 : ℝ), v) = ∑ i : Fin 3, v i • ((0 : ℝ), basisVecFin 3 i) := by
          rw [Fin.sum_univ_three]
          ext
          · dsimp; ring
          · rename_i j
            have hv_sum := congr_fun (vecFin_eq_sum_basisVecFin v) j
            rw [Fin.sum_univ_three] at hv_sum
            exact hv_sum
        rw [hlin_v, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hF_α_fderiv]
      have hintegrand_const : ∀ t : ℝ,
          fderiv ℝ (F_int a) (t, u₀) (0, v) = (L_fwd v) a.succ := by
        intro t
        have hFt_at : DifferentiableAt ℝ (F_int a) (t, u₀) :=
          (((hF_int_cd a).contDiffAt
            ((isOpen_univ.prod hU_dom_open).mem_nhds ⟨trivial, hu₀_ext⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin_w : HasFDerivAt (fun w : Vec3 => (t, w))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) u₀ :=
          (hasFDerivAt_const t u₀).prodMk (hasFDerivAt_id u₀)
        have hc_part : HasFDerivAt (fun w : Vec3 => F_int a (t, w))
            ((fderiv ℝ (F_int a) (t, u₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) u₀ :=
          hFt_at.hasFDerivAt.comp u₀ hin_w
        have hrad_d : DifferentiableAt ℝ radialProj3 u₀ :=
          ((contDiffOn_radialProj3.contDiffAt (hU_dom_open.mem_nhds hu₀_ext)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hfl_d : DifferentiableAt ℝ (S.sphereFlow3 t) u₀ :=
          ((S.contDiffAt_sphereFlow3_fixed_angle t hsh).of_le
            (by simp)).differentiableAt one_ne_zero
        have hat_fl : HasFDerivAt (S.sphereFlow3 t) (fderiv ℝ (S.sphereFlow3 t) u₀)
            (radialProj3 u₀) := by
          rw [radialProj3_eq_self hu₀]; exact hfl_d.hasFDerivAt
        have htp_fl_hd : HasFDerivAt (fun w : Vec3 => tangProj3 u₀ (S.sphereFlow3 t (radialProj3 w)))
            ((tangProjCLM3 u₀).comp ((fderiv ℝ (S.sphereFlow3 t) u₀).comp (fderiv ℝ radialProj3 u₀))) u₀ := by
          simp_rw [← tangProjCLM3_apply]
          exact (tangProjCLM3 u₀).hasFDerivAt.comp u₀ (hat_fl.comp u₀ hrad_d.hasFDerivAt)
        have hdir_hd : HasFDerivAt (fun w : Vec3 => F_int a (t, w))
            (∑ b : Fin 2, rotMat2 (-(m : ℝ) * t) a b •
              ((bilinLeftCLM3 (S.sphereMetric3 u₀) (e_frame b)).comp
                ((tangProjCLM3 u₀).comp
                  ((fderiv ℝ (S.sphereFlow3 t) u₀).comp (fderiv ℝ radialProj3 u₀))))) u₀ := by
          dsimp only [F_int]
          simp_rw [← bilinLeftCLM3_apply]
          exact HasFDerivAt.fun_sum fun b _ =>
            ((bilinLeftCLM3 (S.sphereMetric3 u₀) (e_frame b)).hasFDerivAt.comp u₀ htp_fl_hd).const_smul
              (rotMat2 (-(m : ℝ) * t) a b)
        have hclm_eq := hc_part.unique hdir_hd
        have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L v) hclm_eq
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at happ
        rw [happ]
        simp only [FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [fderiv_radialProj3_on_unitSphere3 hu₀ v]
        let y := L_fwd v
        have htp_v : tangProj3 u₀ v = y 1 • e₁ + y 2 • e₂ := by
          have hexp := S.tangent_eq_orthonormal_expansion hu₀ he₁_orth he₂_orth
            he₁_unit he₂_unit he₁_e₂ hdet_pos (tangProj3_orth hu₀ v)
          have hy1 : y 1 = bilinForm3 (S.sphereMetric3 u₀) e₁ (tangProj3 u₀ v) := by
            dsimp only [y]; rw [hL_fwd_apply]; rfl
          have hy2 : y 2 = bilinForm3 (S.sphereMetric3 u₀) e₂ (tangProj3 u₀ v) := by
            dsimp only [y]; rw [hL_fwd_apply]; rfl
          rw [hy1, hy2]; exact hexp
        rw [htp_v, map_add, map_smul, map_smul, (hm_fderiv t).1, (hm_fderiv t).2]
        have htp_vec :
            tangProjCLM3 u₀ (y 1 • (rotMat2 ((m : ℝ) * t) 0 0 • e₁ + rotMat2 ((m : ℝ) * t) 1 0 • e₂) +
              y 2 • (rotMat2 ((m : ℝ) * t) 0 1 • e₁ + rotMat2 ((m : ℝ) * t) 1 1 • e₂)) =
            (rotMat2 ((m : ℝ) * t) 0 0 * y 1 + rotMat2 ((m : ℝ) * t) 0 1 * y 2) • e₁ +
            (rotMat2 ((m : ℝ) * t) 1 0 * y 1 + rotMat2 ((m : ℝ) * t) 1 1 * y 2) • e₂ := by
          rw [show y 1 • (rotMat2 ((m : ℝ) * t) 0 0 • e₁ + rotMat2 ((m : ℝ) * t) 1 0 • e₂) +
                y 2 • (rotMat2 ((m : ℝ) * t) 0 1 • e₁ + rotMat2 ((m : ℝ) * t) 1 1 • e₂) =
                (rotMat2 ((m : ℝ) * t) 0 0 * y 1 + rotMat2 ((m : ℝ) * t) 0 1 * y 2) • e₁ +
                (rotMat2 ((m : ℝ) * t) 1 0 * y 1 + rotMat2 ((m : ℝ) * t) 1 1 * y 2) • e₂ by
                ext k; simp [smul_eq_mul]; ring,
              map_add, map_smul, map_smul, tangProjCLM3_apply, tangProjCLM3_apply,
              tangProj3_eq_self_of_orth he₁_orth, tangProj3_eq_self_of_orth he₂_orth]
        simp_rw [htp_vec, bilinLeftCLM3_apply]
        let c1 := rotMat2 ((m : ℝ) * t) 0 0 * y 1 + rotMat2 ((m : ℝ) * t) 0 1 * y 2
        let c2 := rotMat2 ((m : ℝ) * t) 1 0 * y 1 + rotMat2 ((m : ℝ) * t) 1 1 * y 2
        have hb0 : bilinForm3 (S.sphereMetric3 u₀) (e_frame 0) (c1 • e₁ + c2 • e₂) = c1 := by
          dsimp only [e_frame, Matrix.cons_val_zero]
          have hlin : bilinForm3 (S.sphereMetric3 u₀) e₁ (c1 • e₁ + c2 • e₂) =
              c1 * quadForm3 (S.sphereMetric3 u₀) e₁ +
                c2 * bilinForm3 (S.sphereMetric3 u₀) e₁ e₂ := by
            unfold quadForm3 bilinForm3
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          rw [hlin, he₁_unit, he₁_e₂]; ring
        have hb1 : bilinForm3 (S.sphereMetric3 u₀) (e_frame 1) (c1 • e₁ + c2 • e₂) = c2 := by
          dsimp only [e_frame, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hlin : bilinForm3 (S.sphereMetric3 u₀) e₂ (c1 • e₁ + c2 • e₂) =
              c1 * bilinForm3 (S.sphereMetric3 u₀) e₂ e₁ +
                c2 * quadForm3 (S.sphereMetric3 u₀) e₂ := by
            unfold quadForm3 bilinForm3
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          rw [hlin, he₂_e₁, he₂_unit]; ring
        rw [Fin.sum_univ_two, hb0, hb1]
        have hrot_inv := rotMat2_neg_mul ((m : ℝ) * t)
        rw [show -(m : ℝ) * t = -((m : ℝ) * t) by ring]
        have hr00 := congr_fun (congr_fun hrot_inv 0) 0
        have hr01 := congr_fun (congr_fun hrot_inv 0) 1
        have hr10 := congr_fun (congr_fun hrot_inv 1) 0
        have hr11 := congr_fun (congr_fun hrot_inv 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hr00 hr01 hr10 hr11
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, h01, h10] at hr00 hr01 hr10 hr11
        dsimp only [c1, c2, y]
        fin_cases a
        · change _ = (L_fwd v) 1
          dsimp only [Fin.zero_eta]
          linear_combination y 1 * hr00 + y 2 * hr01
        · change _ = (L_fwd v) 2
          dsimp only [Fin.mk_one]
          linear_combination y 1 * hr10 + y 2 * hr11
      simp_rw [hintegrand_const]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (two_ne_zero' ℝ) Real.pi_ne_zero
      rw [ContinuousLinearMap.comp_apply, coordCLM3_apply, ← mul_assoc,
          inv_mul_cancel₀ h2pi_ne, one_mul]
    -- Combine `hk0`, `hka 0`, `hka 1` into `HasFDerivAt Ψ_B L_fwd u₀`
    have hΨ_eq : Ψ_B = fun w =>
        ((1 / 2 : ℝ) * (euclidNormSq3 w - 1)) • basisVec3 0 +
        ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 0 (α, w)) • basisVec3 1 +
        ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int 1 (α, w)) • basisVec3 2 := by
      ext w k
      fin_cases k <;> simp [Ψ_B, basisVec3]
    have hL_eq : L_fwd =
        ((coordCLM3 0).comp L_fwd).smulRight (basisVec3 0) +
        ((coordCLM3 1).comp L_fwd).smulRight (basisVec3 1) +
        ((coordCLM3 2).comp L_fwd).smulRight (basisVec3 2) := by
      ext w k
      fin_cases k <;> simp [basisVec3]
    rw [hΨ_eq, hL_eq]
    exact ((hk0.smul_const (basisVec3 0)).add ((hka 0).smul_const (basisVec3 1))).add
      ((hka 1).smul_const (basisVec3 2))
  -- Apply `ContDiffAt.toOpenPartialHomeomorph` to `Ψ_B` at `u₀`!
  have hΨ_cd_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_B u₀ :=
    hΨ_cd.contDiffAt (hU_dom_open.mem_nhds hu₀_ext)
  let e_chart := hΨ_cd_at.toOpenPartialHomeomorph Ψ_B hΨ_hd (by simp)
  have he_coe : (e_chart : Vec3 → Vec3) = Ψ_B :=
    hΨ_cd_at.toOpenPartialHomeomorph_coe hΨ_hd (by simp)
  have hu₀_src : u₀ ∈ e_chart.source :=
    hΨ_cd_at.mem_toOpenPartialHomeomorph_source hΨ_hd (by simp)
  have h0_tgt : (0 : Vec3) ∈ e_chart.target := by
    rw [← hΨ_u₀]
    exact hΨ_cd_at.image_mem_toOpenPartialHomeomorph_target hΨ_hd (by simp)
  -- Differentiate `β ↦ Ψ_B (sphereFlow3 β w)` at `β = 0` for `w ∈ U_dom ∩ unitSphere3`
  have hfderiv_Ψ_Z : ∀ w ∈ unitSphere3,
      fderiv ℝ Ψ_B w (S.sphereGen3 w) =
        ![0, -(m : ℝ) * Ψ_B w 2, (m : ℝ) * Ψ_B w 1] := by
    intro w hw
    have hw_sh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
    have hw_ext : w ∈ U_dom := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have h1 : euclidNormSq3 w = 1 := hw
      rw [h1]; norm_num
    have hΨ_w_diff : DifferentiableAt ℝ Ψ_B w :=
      ((hΨ_cd.contDiffAt (hU_dom_open.mem_nhds hw_ext)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hgen_w : HasDerivAt (fun β : ℝ => S.sphereFlow3 β w) (S.sphereGen3 w) 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 hw_sh 0
      rwa [← S.sphereGen3_eq_fderiv hw_sh] at h0
    have hlhs : HasDerivAt (fun β : ℝ => Ψ_B (S.sphereFlow3 β w))
        (fderiv ℝ Ψ_B w (S.sphereGen3 w)) 0 := by
      have hat : HasFDerivAt Ψ_B (fderiv ℝ Ψ_B w) (S.sphereFlow3 0 w) := by
        rw [S.sphereFlow3_zero hw_sh]; exact hΨ_w_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := Ψ_B)
        (f := fun β : ℝ => S.sphereFlow3 β w) hat hgen_w
    have hrhs : HasDerivAt
        (fun β : ℝ =>
          (![0,
            rotMat2 ((m : ℝ) * β) 0 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 0 1 * Ψ_B w 2,
            rotMat2 ((m : ℝ) * β) 1 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 1 1 * Ψ_B w 2] : Vec3))
        ![0, -(m : ℝ) * Ψ_B w 2, (m : ℝ) * Ψ_B w 1] 0 := by
      apply hasDerivAt_vec3_of_coords
      intro k
      have hcos0 := hasDerivAt_cos_const_mul_zero (m : ℝ)
      have hsin0 := hasDerivAt_sin_const_mul_zero (m : ℝ)
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, rotMat2, Matrix.of_apply]
        have h1 := (hcos0.mul_const (Ψ_B w 1)).fun_add (hsin0.fun_neg.mul_const (Ψ_B w 2))
        convert h1 using 1; ring
      · change HasDerivAt
          (fun β : ℝ => Real.sin ((m : ℝ) * β) * Ψ_B w 1 + Real.cos ((m : ℝ) * β) * Ψ_B w 2)
          ((m : ℝ) * Ψ_B w 1) 0
        have h2 := (hsin0.mul_const (Ψ_B w 1)).fun_add (hcos0.mul_const (Ψ_B w 2))
        convert h2 using 1; ring
    have heq_fn : (fun β : ℝ => Ψ_B (S.sphereFlow3 β w)) =
        fun β : ℝ =>
          ![0,
            rotMat2 ((m : ℝ) * β) 0 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 0 1 * Ψ_B w 2,
            rotMat2 ((m : ℝ) * β) 1 0 * Ψ_B w 1 + rotMat2 ((m : ℝ) * β) 1 1 * Ψ_B w 2] := by
      ext β k; rw [hΨ_equiv β hw]
    rw [heq_fn] at hlhs
    exact hlhs.unique hrhs
  -- Isolated-zero neighborhood `V₀ := e_chart.source`
  let V₀ : Set Vec3 := e_chart.source
  have hV₀_open : IsOpen V₀ := e_chart.open_source
  have hV₀_iso : ∀ w ∈ V₀ ∩ unitSphere3, S.sphereGen3 w = 0 ↔ w = u₀ := by
    intro w ⟨hw_src, hw_sph⟩
    constructor
    · intro hZw
      have hfd0 := hfderiv_Ψ_Z w hw_sph
      rw [hZw, map_zero] at hfd0
      have hc1 := congr_fun hfd0.symm 1
      have hc2 := congr_fun hfd0.symm 2
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at hc1
      change (m : ℝ) * Ψ_B w 1 = 0 at hc2
      have hΨ1 : Ψ_B w 1 = 0 := (mul_eq_zero.mp hc2).resolve_left hm_ne
      have hΨ2 : Ψ_B w 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_left hm_ne
      have hw1 : euclidNormSq3 w = 1 := hw_sph
      have hΨw0 : Ψ_B w = 0 := by
        ext k
        fin_cases k
        · simp [Ψ_B, hw1]
        · exact hΨ1
        · exact hΨ2
      apply e_chart.injOn hw_src hu₀_src
      rw [he_coe, hΨw0, hΨ_u₀]
    · rintro rfl; exact hzero
  -- Choose `δ₁ > 0` so `Metric.ball 0 (2 * δ₁) ⊆ e_chart.target ∩ Ψ_B '' U_dom`?
  -- Note `Metric.ball 0 r_tgt ⊆ e_chart.target` for some `r_tgt > 0`, and `e_chart.symm` maps
  -- `e_chart.target` into `e_chart.source`! Also shrink so `e_chart.symm y ∈ U_dom`!
  have hsymm_contAt : ContinuousAt e_chart.symm 0 :=
    (e_chart.continuousOn_symm.continuousAt (e_chart.open_target.mem_nhds h0_tgt))
  have hsymm_0 : e_chart.symm 0 = u₀ := by
    have h1 := e_chart.left_inv hu₀_src
    rwa [he_coe, hΨ_u₀] at h1
  have hpre_U : e_chart.symm ⁻¹' U_dom ∈ nhds (0 : Vec3) := by
    apply hsymm_contAt.preimage_mem_nhds
    rw [hsymm_0]; exact hU_dom_open.mem_nhds hu₀_ext
  -- Also `e_chart.symm` is `ContDiffOn ℝ ⊤` on an open ball around `0`!
  -- Wait: `hΨ_cd_at.to_localInverse` is `ContDiffAt` ONLY at `0` unless we use `OpenPartialHomeomorph.contDiffAt_symm` at EVERY `y ∈ T_inv` where `fderiv Ψ_B (e_chart.symm y)` is invertible!
  -- Let's check `OpenPartialHomeomorph.contDiffAt_symm`!
  have hdet_L : ((L_equiv : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3).det ≠ 0 :=
    L_equiv.toLinearEquiv.isUnit_det'.ne_zero
  let T_open : Set Vec3 :=
    {y ∈ e_chart.target |
      e_chart.symm y ∈ U_dom ∧
      ((fderiv ℝ Ψ_B (e_chart.symm y) : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0}
  have hT_open : IsOpen T_open := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hy_tgt, hy_U, hy_det⟩
    have hsc : ContinuousAt e_chart.symm y :=
      e_chart.continuousOn_symm.continuousAt (e_chart.open_target.mem_nhds hy_tgt)
    have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ_B) U_dom :=
      hΨ_cd.fderiv_of_isOpen hU_dom_open (by simp)
    have hcomp_ca : ContinuousAt
        (fun z => (fderiv ℝ Ψ_B (e_chart.symm z) : Vec3 →ₗ[ℝ] Vec3).det) y :=
      (continuous_det_clm3.continuousAt.comp (hfd_cd.continuousOn.continuousAt
        (hU_dom_open.mem_nhds hy_U))).comp hsc
    filter_upwards [e_chart.open_target.mem_nhds hy_tgt,
      hsc.preimage_mem_nhds (hU_dom_open.mem_nhds hy_U),
      hcomp_ca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hy_det)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have h0_T : (0 : Vec3) ∈ T_open := by
    refine ⟨h0_tgt, ?_, ?_⟩
    · rw [hsymm_0]; exact hu₀_ext
    · rw [hsymm_0, hΨ_hd.fderiv]
      exact hdet_L
  have hsymm_cd_T : ContDiffOn ℝ (⊤ : ℕ∞) e_chart.symm T_open := by
    intro y hy
    refine (e_chart.contDiffAt_symm hy.1
      (f₀' := (fderiv ℝ Ψ_B (e_chart.symm y)).toContinuousLinearEquivOfDetNeZero hy.2.2) ?_ ?_).contDiffWithinAt
    · rw [he_coe, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (((hΨ_cd.contDiffAt (hU_dom_open.mem_nhds hy.2.1)).of_le
        (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    · rw [he_coe]
      exact hΨ_cd.contDiffAt (hU_dom_open.mem_nhds hy.2.1)
  obtain ⟨r_T, hr_T_pos, hball_T⟩ := Metric.isOpen_iff.mp hT_open 0 h0_T
  let δ₁ : ℝ := r_T / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hr_T_pos
  -- For `|t| < δ₁` and any `β : ℝ`, `![0, t * cos(m β), t * sin(m β)] ∈ Metric.ball 0 r_T ⊆ T_open`!
  have hrot_in_T : ∀ (t β : ℝ), |t| < δ₁ →
      (![0, t * Real.cos ((m : ℝ) * β), t * Real.sin ((m : ℝ) * β)] : Vec3) ∈ T_open := by
    intro t β ht
    dsimp only [δ₁] at ht
    apply hball_T
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_T_pos]
    intro k
    have hcos_le : |Real.cos ((m : ℝ) * β)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_le : |Real.sin ((m : ℝ) * β)| ≤ 1 := Real.abs_sin_le_one _
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [hr_T_pos]
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |t| * |Real.cos ((m : ℝ) * β)| ≤ |t| * 1 :=
        mul_le_mul_of_nonneg_left hcos_le (abs_nonneg t)
      linarith
    · change ‖t * Real.sin ((m : ℝ) * β)‖ < r_T
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |t| * |Real.sin ((m : ℝ) * β)| ≤ |t| * 1 :=
        mul_le_mul_of_nonneg_left hsin_le (abs_nonneg t)
      linarith
  have ht_in_T : ∀ t : ℝ, |t| < δ₁ → (![0, t, 0] : Vec3) ∈ T_open := by
    intro t ht
    simpa using hrot_in_T t 0 ht
  let γ_pole : ℝ → Vec3 := fun t => e_chart.symm ![0, t, 0]
  let v₂ : ℝ → Vec3 := fun t => fderiv ℝ e_chart.symm ![0, t, 0] (basisVec3 2)
  have hlin_embed_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (![0, t, 0] : Vec3)) := by
    rw [contDiff_pi]
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  have hγ_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ_pole (Metric.ball 0 δ₁) :=
    hsymm_cd_T.comp hlin_embed_cd.contDiffOn fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht_in_T t ht
  have hv₂_cont : ContinuousOn v₂ (Metric.ball 0 δ₁) := by
    have hdf_symm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ e_chart.symm) T_open :=
      hsymm_cd_T.fderiv_of_isOpen hT_open (by simp)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) v₂ (Metric.ball 0 δ₁) :=
      (ContinuousLinearMap.apply ℝ Vec3 (basisVec3 2)).contDiff.comp_contDiffOn
        (hdf_symm.comp hlin_embed_cd.contDiffOn fun t ht => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          exact ht_in_T t ht)
    exact h1.continuousOn
  have hγ_0 : γ_pole 0 = u₀ := by
    dsimp only [γ_pole]
    have h0_vec : (![0, (0 : ℝ), 0] : Vec3) = 0 := by
      ext k; fin_cases k <;> rfl
    rw [h0_vec, hsymm_0]
  -- Derivative of `e_chart.symm` at `0` is `L_equiv.symm = L_inv`
  have hfderiv_symm_0 : fderiv ℝ e_chart.symm 0 = L_inv := by
    have hsymm_diff_0 : DifferentiableAt ℝ e_chart.symm 0 :=
      ((hsymm_cd_T.contDiffAt (hT_open.mem_nhds h0_T)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hat_symm : HasFDerivAt e_chart.symm (fderiv ℝ e_chart.symm 0) (Ψ_B u₀) := by
      rw [hΨ_u₀]; exact hsymm_diff_0.hasFDerivAt
    have hev_id : (fun w : Vec3 => e_chart.symm (Ψ_B w)) =ᶠ[nhds u₀] id := by
      filter_upwards [e_chart.open_source.mem_nhds hu₀_src] with w hw
      have h1 := e_chart.left_inv hw
      rwa [he_coe] at h1
    have hcomp_id : (fderiv ℝ e_chart.symm 0).comp L_fwd = ContinuousLinearMap.id ℝ Vec3 :=
      ((hat_symm.comp u₀ hΨ_hd).congr_of_eventuallyEq hev_id.symm).unique (hasFDerivAt_id u₀)
    ext y k
    have hy : L_fwd (L_inv y) = y := L_equiv.apply_symm_apply y
    have happ := congr_arg (fun T : Vec3 →L[ℝ] Vec3 => T (L_inv y) k) hcomp_id
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
    rwa [hy] at happ
  have hv₂_0 : v₂ 0 = e₂ := by
    dsimp only [v₂]
    have h0_vec : (![0, (0 : ℝ), 0] : Vec3) = 0 := by
      ext k; fin_cases k <;> rfl
    rw [h0_vec, hfderiv_symm_0, hL_inv_apply]
    simp [basisVec3]
  have hγ_deriv_0 : HasDerivAt γ_pole e₁ 0 := by
    have h0_vec : (![0, (0 : ℝ), 0] : Vec3) = 0 := by
      ext k; fin_cases k <;> rfl
    have hsymm_diff_0 : DifferentiableAt ℝ e_chart.symm 0 :=
      ((hsymm_cd_T.contDiffAt (hT_open.mem_nhds h0_T)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin : HasDerivAt (fun t : ℝ => (![0, t, 0] : Vec3)) (basisVec3 1) 0 := by
      apply hasDerivAt_vec3_of_coords
      intro k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [basisVec3] using hasDerivAt_id' (0 : ℝ)
      · have h21 : (2 : Fin 3) ≠ 1 := by decide
        simpa [basisVec3, h21] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hat : HasFDerivAt e_chart.symm (fderiv ℝ e_chart.symm 0) (![0, (0 : ℝ), 0]) := by
      rw [h0_vec]; exact hsymm_diff_0.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 (l := e_chart.symm)
      (f := fun t : ℝ => (![0, t, 0] : Vec3)) hat hin
    rw [hfderiv_symm_0, hL_inv_apply] at hcomp
    have hb1 : (basisVec3 1 0) • u₀ + (basisVec3 1 1) • e₁ + (basisVec3 1 2) • e₂ = e₁ := by
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp [basisVec3, h01, h21]
    rwa [hb1] at hcomp
  have hγ_sph : ∀ t : ℝ, |t| < δ₁ → γ_pole t ∈ unitSphere3 := by
    intro t ht
    have hT := ht_in_T t ht
    have hrinv := e_chart.right_inv hT.1
    rw [he_coe] at hrinv
    have hc0 := congr_fun hrinv 0
    dsimp only [Ψ_B, Matrix.cons_val_zero] at hc0
    change euclidNormSq3 (γ_pole t) = 1
    dsimp only [γ_pole]
    linarith
  have hZ_γ : ∀ t : ℝ, |t| < δ₁ → S.sphereGen3 (γ_pole t) = ((m : ℝ) * t) • v₂ t := by
    intro t ht
    -- For sufficiently small `|β|`, `sphereFlow3 β (γ_pole t) ∈ e_chart.source`, so
    -- `sphereFlow3 β (γ_pole t) = e_chart.symm ![0, t cos(m β), t sin(m β)]`!
    have hγt_src : γ_pole t ∈ e_chart.source := e_chart.map_target (ht_in_T t ht).1
    have hγt_sph : γ_pole t ∈ unitSphere3 := hγ_sph t ht
    have hγt_sh : γ_pole t ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hγt_sph
    have hfl_contAt : ContinuousAt (fun β : ℝ => S.sphereFlow3 β (γ_pole t)) 0 := by
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ S.sphereShell3) :=
        isOpen_univ.prod S.isOpen_sphereShell3
      have hp : ContinuousAt (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (0, γ_pole t) :=
        S.contDiffOn_sphereFlow3.continuousOn.continuousAt (hopen.mem_nhds ⟨trivial, hγt_sh⟩)
      exact ContinuousAt.comp (f := fun β : ℝ => (β, γ_pole t)) hp
        (continuousAt_id.prodMk continuousAt_const)
    have hpre_src : (fun β : ℝ => S.sphereFlow3 β (γ_pole t)) ⁻¹' e_chart.source ∈ nhds (0 : ℝ) := by
      apply hfl_contAt.preimage_mem_nhds
      rw [S.sphereFlow3_zero hγt_sh]
      exact e_chart.open_source.mem_nhds hγt_src
    have hev_flow : (fun β : ℝ => S.sphereFlow3 β (γ_pole t)) =ᶠ[nhds (0 : ℝ)]
        fun β : ℝ => e_chart.symm ![0, t * Real.cos ((m : ℝ) * β), t * Real.sin ((m : ℝ) * β)] := by
      filter_upwards [hpre_src] with β hβ_src
      have hΨ_γt : Ψ_B (γ_pole t) = ![0, t, 0] := by
        have h1 := e_chart.right_inv (ht_in_T t ht).1
        rwa [he_coe] at h1
      have hΨ_fl := hΨ_equiv β hγt_sph
      rw [hΨ_γt] at hΨ_fl
      dsimp only [rotMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hΨ_fl
      have h2_zero : (![0, t, 0] : Vec3) 2 = 0 := rfl
      rw [h2_zero] at hΨ_fl
      have hlin1 : Real.cos ((m : ℝ) * β) * t + -Real.sin ((m : ℝ) * β) * 0 =
          t * Real.cos ((m : ℝ) * β) := by ring
      have hlin2 : Real.sin ((m : ℝ) * β) * t + Real.cos ((m : ℝ) * β) * 0 =
          t * Real.sin ((m : ℝ) * β) := by ring
      rw [hlin1, hlin2] at hΨ_fl
      have hlinv := e_chart.left_inv hβ_src
      rw [he_coe, hΨ_fl] at hlinv
      exact hlinv.symm
    have hlhs : HasDerivAt (fun β : ℝ => S.sphereFlow3 β (γ_pole t))
        (S.sphereGen3 (γ_pole t)) 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 hγt_sh 0
      rwa [← S.sphereGen3_eq_fderiv hγt_sh] at h0
    have hsymm_diff_t : DifferentiableAt ℝ e_chart.symm ![0, t, 0] :=
      ((hsymm_cd_T.contDiffAt (hT_open.mem_nhds (ht_in_T t ht))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin_rot : HasDerivAt
        (fun β : ℝ => (![0, t * Real.cos ((m : ℝ) * β), t * Real.sin ((m : ℝ) * β)] : Vec3))
        (((m : ℝ) * t) • basisVec3 2) 0 := by
      apply hasDerivAt_vec3_of_coords
      intro k
      have hcos0 := hasDerivAt_cos_const_mul_zero (m : ℝ)
      have hsin0 := hasDerivAt_sin_const_mul_zero (m : ℝ)
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simpa [basisVec3, h02] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have h1 := hcos0.const_mul t
        simpa [basisVec3, h12] using h1
      · change HasDerivAt (fun β : ℝ => t * Real.sin ((m : ℝ) * β))
          (((m : ℝ) * t) * basisVec3 2 2) 0
        have h2 := hsin0.const_mul t
        convert h2 using 1
        simp [basisVec3]; ring
    have hat_t : HasFDerivAt e_chart.symm (fderiv ℝ e_chart.symm ![0, t, 0])
        (![0, t * Real.cos ((m : ℝ) * 0), t * Real.sin ((m : ℝ) * 0)]) := by
      have h0_eq : (![0, t * Real.cos ((m : ℝ) * 0), t * Real.sin ((m : ℝ) * 0)] : Vec3) =
          ![0, t, 0] := by
        ext k; fin_cases k <;> simp
      rw [h0_eq]; exact hsymm_diff_t.hasFDerivAt
    have hrhs := HasFDerivAt.comp_hasDerivAt 0 (l := e_chart.symm)
      (f := fun β : ℝ => (![0, t * Real.cos ((m : ℝ) * β), t * Real.sin ((m : ℝ) * β)] : Vec3))
      hat_t hin_rot
    rw [map_smul] at hrhs
    exact (hlhs.congr_of_eventuallyEq hev_flow.symm).unique hrhs
  have hγ_reg : ∀ t : ℝ, 0 < |t| → |t| < δ₁ → γ_pole t ∈ S.regSphere3 := by
    intro t ht_pos ht_lt
    refine ⟨hγ_sph t ht_lt, ?_⟩
    intro hZ0
    have hγt_src : γ_pole t ∈ V₀ := e_chart.map_target (ht_in_T t ht_lt).1
    have heq_u₀ := (hV₀_iso (γ_pole t) ⟨hγt_src, hγ_sph t ht_lt⟩).mp hZ0
    have hrinv := e_chart.right_inv (ht_in_T t ht_lt).1
    rw [he_coe] at hrinv
    change Ψ_B (γ_pole t) = ![0, t, 0] at hrinv
    rw [heq_u₀, hΨ_u₀] at hrinv
    have ht0 : t = 0 := by
      have := congr_fun hrinv.symm 1
      simpa using this
    rw [ht0, abs_zero] at ht_pos
    exact lt_irrefl 0 ht_pos
  exact ⟨e₁, e₂, m, V₀, δ₁, γ_pole, v₂,
    he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂, hvol_one, hm_pm1,
    hV₀_open, hu₀_src, hV₀_iso, hδ₁_pos, hγ_cd, hv₂_cont, hγ_0, hγ_deriv_0, hv₂_0,
    hγ_sph, hZ_γ, hγ_reg⟩

/-- Compactness of the unit 2-sphere `unitSphere3 ⊆ ℝ³`. -/
lemma isCompact_unitSphere3 : IsCompact unitSphere3 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have heq : unitSphere3 = euclidNormSq3 ⁻¹' {(1 : ℝ)} := rfl
    rw [heq]
    exact isClosed_singleton.preimage contDiff_euclidNormSq3.continuous
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun u hu => ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hu1 : euclidNormSq3 u = 1 := hu
    have hle : u i ^ 2 ≤ euclidNormSq3 u := by
      unfold euclidNormSq3
      exact single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
    rw [hu1] at hle
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The axis fixed-point set `{u ∈ unitSphere3 | S.sphereGen3 u = 0}` is finite on `unitSphere3`. -/
lemma finite_sphereGen3_zeros (S : RotatingDegenerateVacuumExterior4) :
    {u ∈ unitSphere3 | S.sphereGen3 u = 0}.Finite := by
  classical
  let Z0 : Set Vec3 := {u ∈ unitSphere3 | S.sphereGen3 u = 0}
  have hZ_cont : ContinuousOn S.sphereGen3 unitSphere3 :=
    S.contDiffOn_sphereGen3.continuousOn.mono S.unitSphere3_sub_sphereShell3
  have hZ0_closed : IsClosed Z0 := by
    have heq : Z0 = unitSphere3 ∩ S.sphereGen3 ⁻¹' {(0 : Vec3)} := rfl
    rw [heq]
    exact hZ_cont.preimage_isClosed_of_isClosed isCompact_unitSphere3.isClosed isClosed_singleton
  have hZ0_comp : IsCompact Z0 :=
    isCompact_unitSphere3.of_isClosed_subset hZ0_closed fun _ hu => hu.1
  have hex_V : ∀ u : Z0, ∃ V : Set Vec3,
      IsOpen V ∧ (u : Vec3) ∈ V ∧ ∀ w ∈ V ∩ unitSphere3, S.sphereGen3 w = 0 ↔ w = (u : Vec3) := by
    intro u
    obtain ⟨_, _, _, V₀, _, _, _, -, -, -, -, -, -, -, hV₀_open, hu_V₀, hV₀_iso, -⟩ :=
      S.bochner_pole_curve u.2.1 u.2.2
    exact ⟨V₀, hV₀_open, hu_V₀, hV₀_iso⟩
  choose V hV_open hu_V hV_iso using hex_V
  obtain ⟨F_sub, hcover⟩ := hZ0_comp.elim_finite_subcover V hV_open fun w hw =>
    mem_iUnion.mpr ⟨⟨w, hw⟩, hu_V ⟨w, hw⟩⟩
  have hsub : Z0 ⊆ ↑(F_sub.image fun x : Z0 => (x : Vec3)) := by
    intro w hw
    obtain ⟨u, hu_F, hw_V⟩ := mem_iUnion₂.mp (hcover hw)
    have hweq : w = (u : Vec3) := (hV_iso u w ⟨hw_V, hw.1⟩).mp hw.2
    rw [hweq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu_F)
  exact (Finset.finite_toSet _).subset hsub

/-- Every point of `unitSphere3` lies in the closure of `S.regSphere3`. -/
lemma unitSphere3_sub_closure_regSphere3 (S : RotatingDegenerateVacuumExterior4) :
    unitSphere3 ⊆ closure S.regSphere3 := by
  intro u hu
  by_cases h0 : S.sphereGen3 u = 0
  · obtain ⟨_, _, _, _, δ₁, γ_pole, _, -, -, -, -, -, -, -, -, -, -,
        hδ₁_pos, hγ_cd, -, hγ_0, -, -, -, -, hγ_reg⟩ :=
      S.bochner_pole_curve hu h0
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont0 : ContinuousAt γ_pole 0 :=
      hγ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont0 ε hε
    let t₀ : ℝ := min δ₁ δ₂ / 2
    have ht₀_pos : 0 < t₀ := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have ht₀_lt1 : |t₀| < δ₁ := by
      rw [abs_of_pos ht₀_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
    have ht₀_lt2 : dist t₀ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    refine ⟨γ_pole t₀, hγ_reg t₀ (by rwa [abs_of_pos ht₀_pos]) ht₀_lt1, ?_⟩
    have hd := hδ₂ ht₀_lt2
    rwa [hγ_0, dist_comm] at hd
  · exact subset_closure ⟨hu, h0⟩

/-- Two distinct non-antipodal points on `unitSphere3 \ F` (with `F` finite) can be joined by a
continuous path inside `unitSphere3 \ F`. -/
lemma joinedIn_unitSphere3_diff_nonantipodal {F : Set Vec3} (hF : F.Finite)
    {u v : Vec3} (hu : u ∈ unitSphere3 \ F) (hv : v ∈ unitSphere3 \ F)
    (hne : u ≠ v) (hnant : v ≠ -u) :
    JoinedIn (unitSphere3 \ F) u v := by
  classical
  let c : ℝ := ∑ i : Fin 3, u i * v i
  let n₁ : Vec3 := cross3 u v
  have hu_sq : euclidNormSq3 u = 1 := hu.1
  have hv_sq : euclidNormSq3 v = 1 := hv.1
  have hc_lt1 : c < 1 := by
    have hdiff_ne : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
    have hpos : 0 < euclidNormSq3 (v - u) := by
      by_contra hle
      push Not at hle
      have h0 : ∀ i : Fin 3, (v - u) i = 0 := by
        intro i
        have hi : (v - u) i ^ 2 ≤ euclidNormSq3 (v - u) := by
          unfold euclidNormSq3
          exact single_le_sum (fun j _ => sq_nonneg ((v - u) j)) (mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hle) (sq_nonneg _))
      exact hdiff_ne (funext h0)
    have hexp : euclidNormSq3 (v - u) = euclidNormSq3 u + euclidNormSq3 v - 2 * c := by
      dsimp only [c]
      unfold euclidNormSq3
      simp only [Pi.sub_apply, Fin.sum_univ_three]
      ring
    rw [hexp, hu_sq, hv_sq] at hpos
    linarith
  have hc_gt_neg1 : -1 < c := by
    have hsum_ne : v + u ≠ 0 := by
      intro h0
      apply hnant
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.neg_apply]; linarith
    have hpos : 0 < euclidNormSq3 (v + u) := by
      by_contra hle
      push Not at hle
      have h0 : ∀ i : Fin 3, (v + u) i = 0 := by
        intro i
        have hi : (v + u) i ^ 2 ≤ euclidNormSq3 (v + u) := by
          unfold euclidNormSq3
          exact single_le_sum (fun j _ => sq_nonneg ((v + u) j)) (mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hle) (sq_nonneg _))
      exact hsum_ne (funext h0)
    have hexp : euclidNormSq3 (v + u) = euclidNormSq3 u + euclidNormSq3 v + 2 * c := by
      dsimp only [c]
      unfold euclidNormSq3
      simp only [Pi.add_apply, Fin.sum_univ_three]
      ring
    rw [hexp, hu_sq, hv_sq] at hpos
    linarith
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hn₁_sq : euclidNormSq3 n₁ = 1 - c ^ 2 := by
    dsimp only [n₁, c]
    rw [euclidNormSq3_cross3, hu_sq, hv_sq, one_mul]
  have hu_n₁ : (∑ i : Fin 3, u i * n₁ i) = 0 := dot_cross3_left u v
  have hv_n₁ : (∑ i : Fin 3, v i * n₁ i) = 0 := dot_cross3_right u v
  let w_raw : ℝ → ℝ → Vec3 := fun s t =>
    (1 - t) • u + t • v + (t * (1 - t) * s) • n₁
  have hw_sq : ∀ s t : ℝ,
      euclidNormSq3 (w_raw s t) =
        (1 + c) / 2 + ((1 - c) / 2) * (1 - 2 * t) ^ 2 +
          (t * (1 - t) * s) ^ 2 * (1 - c ^ 2) := by
    intro s t
    have hexp : euclidNormSq3 (w_raw s t) =
        (1 - t) ^ 2 * euclidNormSq3 u + t ^ 2 * euclidNormSq3 v +
          (t * (1 - t) * s) ^ 2 * euclidNormSq3 n₁ +
          2 * (1 - t) * t * c +
          2 * (1 - t) * (t * (1 - t) * s) * (∑ i : Fin 3, u i * n₁ i) +
          2 * t * (t * (1 - t) * s) * (∑ i : Fin 3, v i * n₁ i) := by
      dsimp only [w_raw, c]
      unfold euclidNormSq3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hexp, hu_sq, hv_sq, hn₁_sq, hu_n₁, hv_n₁]
    ring
  have hw_pos : ∀ s t : ℝ, 0 < euclidNormSq3 (w_raw s t) := by
    intro s t
    rw [hw_sq]
    have h1 : 0 < (1 + c) / 2 := by linarith
    have h2 : 0 ≤ ((1 - c) / 2) * (1 - 2 * t) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (t * (1 - t) * s) ^ 2 * (1 - c ^ 2) :=
      mul_nonneg (sq_nonneg _) (le_of_lt h1mc2_pos)
    linarith
  let γ_arc : ℝ → ℝ → Vec3 := fun s t => radialProj3 (w_raw s t)
  have hγ_sph : ∀ s t : ℝ, γ_arc s t ∈ unitSphere3 :=
    fun s t => radialProj3_mem_unitSphere3 (hw_pos s t)
  have hγ_0 : ∀ s : ℝ, γ_arc s 0 = u := by
    intro s
    have h0 : w_raw s 0 = u := by
      dsimp only [w_raw]; simp
    dsimp only [γ_arc]; rw [h0, radialProj3_eq_self hu.1]
  have hγ_1 : ∀ s : ℝ, γ_arc s 1 = v := by
    intro s
    have h1 : w_raw s 1 = v := by
      dsimp only [w_raw]; simp
    dsimp only [γ_arc]; rw [h1, radialProj3_eq_self hv.1]
  have hγ_cont : ∀ s : ℝ, Continuous (γ_arc s) := by
    intro s
    have hw_c : Continuous (w_raw s) := by
      dsimp only [w_raw]
      continuity
    have hnorm_c : Continuous (fun t : ℝ => (euclidNorm3 (w_raw s t))⁻¹) := by
      refine Continuous.inv₀ ?_ fun t => ne_of_gt (Real.sqrt_pos.mpr (hw_pos s t))
      exact Real.continuous_sqrt.comp (contDiff_euclidNormSq3.continuous.comp hw_c)
    exact hnorm_c.smul hw_c
  -- Disjointness for `t₁, t₂ ∈ (0, 1)`
  have hγ_inj_s : ∀ {s₁ s₂ t₁ t₂ : ℝ},
      t₁ ∈ Set.Ioo (0 : ℝ) 1 → t₂ ∈ Set.Ioo (0 : ℝ) 1 →
      γ_arc s₁ t₁ = γ_arc s₂ t₂ → s₁ = s₂ := by
    intro s₁ s₂ t₁ t₂ ht₁ ht₂ heq
    let r₁ := euclidNorm3 (w_raw s₁ t₁)
    let r₂ := euclidNorm3 (w_raw s₂ t₂)
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (hw_pos s₁ t₁)
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (hw_pos s₂ t₂)
    have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
    have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
    have hu_dot : (∑ i : Fin 3, u i * u i) = 1 := by
      simpa [euclidNormSq3, sq] using hu_sq
    have hv_dot : (∑ i : Fin 3, v i * v i) = 1 := by
      simpa [euclidNormSq3, sq] using hv_sq
    have hn_dot : (∑ i : Fin 3, n₁ i * n₁ i) = 1 - c ^ 2 := by
      simpa [euclidNormSq3, sq] using hn₁_sq
    have hdot_u : ∀ s t : ℝ,
        (∑ i : Fin 3, u i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ * ((1 - t) + c * t) := by
      intro s t
      have hlin : (∑ i : Fin 3, u i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ *
            ((1 - t) * (∑ i : Fin 3, u i * u i) + t * c +
              (t * (1 - t) * s) * (∑ i : Fin 3, u i * n₁ i)) := by
        dsimp only [γ_arc, radialProj3, w_raw, c]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hlin, hu_dot, hu_n₁]; ring
    have hdot_v : ∀ s t : ℝ,
        (∑ i : Fin 3, v i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ * (c * (1 - t) + t) := by
      intro s t
      have hlin : (∑ i : Fin 3, v i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ *
            ((1 - t) * c + t * (∑ i : Fin 3, v i * v i) +
              (t * (1 - t) * s) * (∑ i : Fin 3, v i * n₁ i)) := by
        dsimp only [γ_arc, radialProj3, w_raw, c]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hlin, hv_dot, hv_n₁]; ring
    have hdot_n : ∀ s t : ℝ,
        (∑ i : Fin 3, n₁ i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ * (t * (1 - t) * s * (1 - c ^ 2)) := by
      intro s t
      have hnu : (∑ i : Fin 3, n₁ i * u i) = 0 := by
        simpa only [mul_comm] using hu_n₁
      have hnv : (∑ i : Fin 3, n₁ i * v i) = 0 := by
        simpa only [mul_comm] using hv_n₁
      have hlin : (∑ i : Fin 3, n₁ i * (γ_arc s t) i) =
          (euclidNorm3 (w_raw s t))⁻¹ *
            ((1 - t) * (∑ i : Fin 3, n₁ i * u i) + t * (∑ i : Fin 3, n₁ i * v i) +
              (t * (1 - t) * s) * (∑ i : Fin 3, n₁ i * n₁ i)) := by
        dsimp only [γ_arc, radialProj3, w_raw]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hlin, hnu, hnv, hn_dot]; ring
    have heu : r₁⁻¹ * ((1 - t₁) + c * t₁) = r₂⁻¹ * ((1 - t₂) + c * t₂) := by
      have h1 := hdot_u s₁ t₁
      have h2 := hdot_u s₂ t₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have hev : r₁⁻¹ * (c * (1 - t₁) + t₁) = r₂⁻¹ * (c * (1 - t₂) + t₂) := by
      have h1 := hdot_v s₁ t₁
      have h2 := hdot_v s₂ t₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have hen : r₁⁻¹ * (t₁ * (1 - t₁) * s₁ * (1 - c ^ 2)) =
        r₂⁻¹ * (t₂ * (1 - t₂) * s₂ * (1 - c ^ 2)) := by
      have h1 := hdot_n s₁ t₁
      have h2 := hdot_n s₂ t₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have hr_inv_eq : (1 - c ^ 2) * (r₁⁻¹ - r₂⁻¹) = 0 := by
      linear_combination (1 - c) * heu + (1 - c) * hev
    have hr_eq : r₁⁻¹ = r₂⁻¹ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hr_inv_eq).resolve_left (ne_of_gt h1mc2_pos))
    rw [hr_eq] at heu hev hen
    have ht_eq0 : (1 - c ^ 2) * r₂⁻¹ * (t₁ - t₂) = 0 := by
      linear_combination hev - c * heu
    have hcoeff_ne : (1 - c ^ 2) * r₂⁻¹ ≠ 0 :=
      mul_ne_zero (ne_of_gt h1mc2_pos) (inv_ne_zero hr₂_ne)
    have ht_eq : t₁ = t₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp ht_eq0).resolve_left hcoeff_ne)
    rw [ht_eq] at hen
    have hs_eq0 : (r₂⁻¹ * (t₂ * (1 - t₂) * (1 - c ^ 2))) * (s₁ - s₂) = 0 := by
      linear_combination hen
    have ht₂_ne : t₂ ≠ 0 := ne_of_gt ht₂.1
    have h1mt₂_ne : 1 - t₂ ≠ 0 := ne_of_gt (sub_pos.mpr ht₂.2)
    have hscoeff_ne : r₂⁻¹ * (t₂ * (1 - t₂) * (1 - c ^ 2)) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hr₂_ne)
        (mul_ne_zero (mul_ne_zero ht₂_ne h1mt₂_ne) (ne_of_gt h1mc2_pos))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs_eq0).resolve_left hscoeff_ne)
  -- Pigeonhole over `s ∈ ℝ`: at most `|F|` values of `s` hit `F` on `(0, 1)`
  let B : Set ℝ := {s : ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, γ_arc s t ∈ F}
  have hB_fin : B.Finite := by
    have hex_t : ∀ s : B, ∃ t ∈ Set.Ioo (0 : ℝ) 1, γ_arc (s : ℝ) t ∈ F := fun s => s.2
    choose t_hit ht_Ioo ht_F using hex_t
    have : Finite F := hF.to_subtype
    have hinj : Function.Injective (fun s : B => (⟨γ_arc (s : ℝ) (t_hit s), ht_F s⟩ : F)) := by
      intro s₁ s₂ hval
      have heq_pt : γ_arc (s₁ : ℝ) (t_hit s₁) = γ_arc (s₂ : ℝ) (t_hit s₂) :=
        congr_arg Subtype.val hval
      exact Subtype.ext (hγ_inj_s (ht_Ioo s₁) (ht_Ioo s₂) heq_pt)
    have : Finite B := Finite.of_injective _ hinj
    exact Set.toFinite B
  have huniv_inf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨s₀, -, hs₀_notB⟩ := (huniv_inf.sdiff hB_fin).nonempty
  refine ⟨{ toFun := fun t : unitInterval => γ_arc s₀ (t : ℝ)
            continuous_toFun := (hγ_cont s₀).comp continuous_subtype_val
            source' := hγ_0 s₀
            target' := hγ_1 s₀ }, ?_⟩
  intro t
  refine ⟨hγ_sph s₀ (t : ℝ), ?_⟩
  intro hmemF
  change γ_arc s₀ (t : ℝ) ∈ F at hmemF
  rcases eq_or_lt_of_le t.2.1 with h0 | hgt0
  · have ht0 : (t : ℝ) = 0 := h0.symm
    rw [ht0, hγ_0 s₀] at hmemF
    exact hu.2 hmemF
  · rcases eq_or_lt_of_le t.2.2 with h1 | hlt1
    · rw [h1, hγ_1 s₀] at hmemF
      exact hv.2 hmemF
    · exact hs₀_notB ⟨(t : ℝ), ⟨hgt0, hlt1⟩, hmemF⟩

/-- Every finite subset `G ⊆ ℝ³` omits at least one point of `unitSphere3`. -/
lemma nonempty_unitSphere3_diff_finite {G : Set Vec3} (hG : G.Finite) :
    (unitSphere3 \ G).Nonempty := by
  let σ_circ : ℝ → Vec3 := fun q =>
    ![(1 - q ^ 2) / (1 + q ^ 2), 2 * q / (1 + q ^ 2), 0]
  have hden_pos : ∀ q : ℝ, 0 < 1 + q ^ 2 := fun q => by nlinarith [sq_nonneg q]
  have hσ_sph : ∀ q : ℝ, σ_circ q ∈ unitSphere3 := by
    intro q
    change euclidNormSq3 (σ_circ q) = 1
    have hne : 1 + q ^ 2 ≠ 0 := ne_of_gt (hden_pos q)
    unfold euclidNormSq3
    simp only [σ_circ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![(1 - q ^ 2) / (1 + q ^ 2), 2 * q / (1 + q ^ 2), 0] : Vec3) 2 = 0 := rfl
    rw [h2]
    field_simp [hne]; ring
  have hσ_inj : Function.Injective σ_circ := by
    intro q₁ q₂ heq
    have hx := congr_fun heq 0
    have hy := congr_fun heq 1
    dsimp only [σ_circ, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    have h1x : ∀ q : ℝ, 1 + (1 - q ^ 2) / (1 + q ^ 2) = 2 / (1 + q ^ 2) := by
      intro q
      have hne : 1 + q ^ 2 ≠ 0 := ne_of_gt (hden_pos q)
      field_simp [hne]; ring
    have hrec : ∀ q : ℝ, (2 * q / (1 + q ^ 2)) / (1 + (1 - q ^ 2) / (1 + q ^ 2)) = q := by
      intro q
      rw [h1x q]
      have hne : 1 + q ^ 2 ≠ 0 := ne_of_gt (hden_pos q)
      field_simp [hne]
    have hq_eq : (2 * q₁ / (1 + q₁ ^ 2)) / (1 + (1 - q₁ ^ 2) / (1 + q₁ ^ 2)) =
        (2 * q₂ / (1 + q₂ ^ 2)) / (1 + (1 - q₂ ^ 2) / (1 + q₂ ^ 2)) := by
      rw [hx, hy]
    rwa [hrec q₁, hrec q₂] at hq_eq
  have himg_inf : (Set.range σ_circ).Infinite :=
    Set.infinite_range_of_injective hσ_inj
  obtain ⟨w, ⟨q, rfl⟩, hw_notG⟩ := (himg_inf.sdiff hG).nonempty
  exact ⟨σ_circ q, hσ_sph q, hw_notG⟩

/-- Complement of any finite set `F` in `unitSphere3` is path-connected. -/
lemma isPathConnected_unitSphere3_diff_finite {F : Set Vec3} (hF : F.Finite) :
    IsPathConnected (unitSphere3 \ F) := by
  classical
  obtain ⟨u₀, hu₀⟩ := nonempty_unitSphere3_diff_finite hF
  refine ⟨u₀, hu₀, ?_⟩
  intro v hv
  by_cases huv : u₀ = v
  · subst huv; exact JoinedIn.refl hu₀
  · by_cases hant : v = -u₀
    · have hG_fin : (F ∪ {u₀, -u₀}).Finite :=
        hF.union ((Set.finite_singleton (-u₀)).insert u₀)
      obtain ⟨w, hw_sph, hw_notG⟩ := nonempty_unitSphere3_diff_finite hG_fin
      have hw_diff : w ∈ unitSphere3 \ F := ⟨hw_sph, fun h => hw_notG (Or.inl h)⟩
      have hw_ne_u₀ : u₀ ≠ w := fun h => hw_notG (Or.inr (by simp [h]))
      have hw_ne_negu₀ : w ≠ -u₀ := fun h => hw_notG (Or.inr (by simp [h]))
      have hj1 : JoinedIn (unitSphere3 \ F) u₀ w :=
        joinedIn_unitSphere3_diff_nonantipodal hF hu₀ hw_diff hw_ne_u₀ hw_ne_negu₀
      have hw_ne_v : w ≠ v := by rw [hant]; exact hw_ne_negu₀
      have hv_ne_negw : v ≠ -w := by
        intro h
        apply hw_ne_u₀
        rw [hant] at h
        ext i
        have hi := congr_fun h i
        simp only [Pi.neg_apply] at hi
        linarith
      have hj2 : JoinedIn (unitSphere3 \ F) w v :=
        joinedIn_unitSphere3_diff_nonantipodal hF hw_diff hv hw_ne_v hv_ne_negw
      exact hj1.trans hj2
    · exact joinedIn_unitSphere3_diff_nonantipodal hF hu₀ hv huv hant

/-- The regular horizon sphere locus `S.regSphere3 = {u ∈ S² | Ẑ(u) ≠ 0}` is path-connected. -/
lemma isPathConnected_regSphere3 (S : RotatingDegenerateVacuumExterior4) :
    IsPathConnected S.regSphere3 := by
  have heq : S.regSphere3 = unitSphere3 \ {u ∈ unitSphere3 | S.sphereGen3 u = 0} := by
    ext u
    change (u ∈ unitSphere3 ∧ S.sphereGen3 u ≠ 0) ↔
      (u ∈ unitSphere3 ∧ ¬(u ∈ unitSphere3 ∧ S.sphereGen3 u = 0))
    tauto
  rw [heq]
  exact isPathConnected_unitSphere3_diff_finite S.finite_sphereGen3_zeros

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
