module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereCharts

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### `SO(3)` Killing Vector Fields `L₁, L₂, L₃` and Casimir Algebra -/

/-- `X`-component of the `j`-th `SO(3)` Killing vector field `L_j` (`j ∈ Fin 3`) in chart `b`. -/
def killVecX (b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  match j with
  | 0 => -(poleSign b) * p.1 * p.2
  | 1 => poleSign b * (p.1 ^ 2 - p.2 ^ 2 + 1) / 2
  | 2 => -p.2

/-- `Y`-component of the `j`-th `SO(3)` Killing vector field `L_j` (`j ∈ Fin 3`) in chart `b`. -/
def killVecY (b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  match j with
  | 0 => poleSign b * (p.1 ^ 2 - p.2 ^ 2 - 1) / 2
  | 1 => poleSign b * p.1 * p.2
  | 2 => p.1

lemma contDiff_killVecX (b : Bool) (j : Fin 3) : ContDiff ℝ smoothOrder (killVecX b j) := by
  fin_cases j
  · exact (contDiff_const.mul contDiff_fst).mul contDiff_snd
  · exact (contDiff_const.mul (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).add contDiff_const)).div_const 2
  · exact contDiff_snd.neg

lemma contDiff_killVecY (b : Bool) (j : Fin 3) : ContDiff ℝ smoothOrder (killVecY b j) := by
  fin_cases j
  · exact (contDiff_const.mul (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).sub contDiff_const)).div_const 2
  · exact (contDiff_const.mul contDiff_fst).mul contDiff_snd
  · exact contDiff_fst

/-- Exact pushforward invariance `(Dτ_p)(L_{j, true}(p)) = L_{j, false}(τ(p))` on `Pt2 \ {0}`. -/
lemma stereoTransition2CLM_killVec (j : Fin 3) {p : Pt2} (hp : normSq2 p ≠ 0) :
    stereoTransition2CLM p (killVecX true j p, killVecY true j p) =
      (killVecX false j (stereoTransition2 p), killVecY false j (stereoTransition2 p)) := by
  have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  fin_cases j <;>
    (ext <;>
      (simp [stereoTransition2CLM, stereoTransition2, mat2CLM, killVecX, killVecY, poleSign]
       apply eq_of_sub_eq_zero
       field_simp [hp, hp2]
       unfold normSq2; ring))

lemma pderiv_killVec (b : Bool) (p : Pt2) :
    pderivX (killVecX b 0) p = -(poleSign b) * p.2 ∧
    pderivY (killVecX b 0) p = -(poleSign b) * p.1 ∧
    pderivX (killVecY b 0) p = poleSign b * p.1 ∧
    pderivY (killVecY b 0) p = -(poleSign b) * p.2 ∧
    pderivX (killVecX b 1) p = poleSign b * p.1 ∧
    pderivY (killVecX b 1) p = -(poleSign b) * p.2 ∧
    pderivX (killVecY b 1) p = poleSign b * p.2 ∧
    pderivY (killVecY b 1) p = poleSign b * p.1 ∧
    pderivX (killVecX b 2) p = 0 ∧
    pderivY (killVecX b 2) p = -1 ∧
    pderivX (killVecY b 2) p = 1 ∧
    pderivY (killVecY b 2) p = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecX, mul_assoc] using
        ((hasDerivAt_id p.1).const_mul (-(poleSign b))).mul_const p.2)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecX] using (hasDerivAt_id p.2).const_mul (-(poleSign b) * p.1))
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (t ^ 2 - p.2 ^ 2 - 1) / 2)
            (poleSign b * p.1) p.1 := by
          convert (((((hasDerivAt_pow 2 p.1).sub (hasDerivAt_const p.1 (p.2 ^ 2))).sub
            (hasDerivAt_const p.1 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 0).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (p.1 ^ 2 - t ^ 2 - 1) / 2)
            (-(poleSign b) * p.2) p.2 := by
          convert (((((hasDerivAt_const p.2 (p.1 ^ 2)).sub (hasDerivAt_pow 2 p.2)).sub
            (hasDerivAt_const p.2 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (t ^ 2 - p.2 ^ 2 + 1) / 2)
            (poleSign b * p.1) p.1 := by
          convert (((((hasDerivAt_pow 2 p.1).sub (hasDerivAt_const p.1 (p.2 ^ 2))).add
            (hasDerivAt_const p.1 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by
        have h1 : HasDerivAt (fun t : ℝ => poleSign b * (p.1 ^ 2 - t ^ 2 + 1) / 2)
            (-(poleSign b) * p.2) p.2 := by
          convert (((((hasDerivAt_const p.2 (p.1 ^ 2)).sub (hasDerivAt_pow 2 p.2)).add
            (hasDerivAt_const p.2 (1 : ℝ))).const_mul (poleSign b)).div_const 2) using 1
          ring
        exact h1)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecY, mul_assoc] using
        ((hasDerivAt_id p.1).const_mul (poleSign b)).mul_const p.2)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 1).differentiable (by simp [smoothOrder]) p)).unique
      (by simpa [killVecY] using (hasDerivAt_id p.2).const_mul (poleSign b * p.1))
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecX b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_const p.1 (-p.2))
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecX b 2).differentiable (by simp [smoothOrder]) p)).unique
      ((hasDerivAt_id' p.2).neg)
  · exact (hasDerivAt_pderivX (x := p.1) (y := p.2)
      ((contDiff_killVecY b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_id' p.1)
  · exact (hasDerivAt_pderivY (x := p.1) (y := p.2)
      ((contDiff_killVecY b 2).differentiable (by simp [smoothOrder]) p)).unique
      (hasDerivAt_const p.2 p.1)

/-- Exact divergence-free identity `∂_X((4 / p²) L_j^X) + ∂_Y((4 / p²) L_j^Y) = 0` for the round
`S²` area density `4 / (1 + X² + Y²)²`. -/
lemma div_roundWeight_killVec_eq_zero (b : Bool) (j : Fin 3) (p : Pt2) :
    pderivX (fun q => (4 / (1 + normSq2 q) ^ 2) * killVecX b j q) p +
      pderivY (fun q => (4 / (1 + normSq2 q) ^ 2) * killVecY b j q) p = 0 := by
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hd4 : ((1 + normSq2 p) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hd)
  have h1_diff : DifferentiableAt ℝ (fun q : Pt2 => 1 + normSq2 q) p :=
    (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 p)
  have hden_diff : DifferentiableAt ℝ (fun q : Pt2 => (1 + normSq2 q) ^ 2) p :=
    h1_diff.pow 2
  have hw_diff : DifferentiableAt ℝ (fun q : Pt2 => 4 / (1 + normSq2 q) ^ 2) p :=
    differentiableAt_div_pt2 (differentiableAt_const (4 : ℝ)) hden_diff (pow_ne_zero 2 hd)
  have hwX : pderivX (fun q => 4 / (1 + normSq2 q) ^ 2) p =
      (-16 * p.1 * (1 + normSq2 p)) / ((1 + normSq2 p) ^ 2) ^ 2 := by
    rw [pderivX_div (differentiableAt_const _) hden_diff (pow_ne_zero 2 hd)]
    have hsqX : pderivX (fun q => (1 + normSq2 q) ^ 2) p = 2 * (1 + normSq2 p) * (2 * p.1) := by
      have hrew : (fun q : Pt2 => (1 + normSq2 q) ^ 2) =
          fun q => (1 + normSq2 q) * (1 + normSq2 q) := by ext q; ring
      rw [hrew, pderivX_mul h1_diff h1_diff,
        pderivX_add (differentiableAt_const _) (differentiable_normSq2 p)]
      simp; ring
    rw [hsqX, pderivX_const]; ring
  have hwY : pderivY (fun q => 4 / (1 + normSq2 q) ^ 2) p =
      (-16 * p.2 * (1 + normSq2 p)) / ((1 + normSq2 p) ^ 2) ^ 2 := by
    rw [pderivY_div (differentiableAt_const _) hden_diff (pow_ne_zero 2 hd)]
    have hsqY : pderivY (fun q => (1 + normSq2 q) ^ 2) p = 2 * (1 + normSq2 p) * (2 * p.2) := by
      have hrew : (fun q : Pt2 => (1 + normSq2 q) ^ 2) =
          fun q => (1 + normSq2 q) * (1 + normSq2 q) := by ext q; ring
      rw [hrew, pderivY_mul h1_diff h1_diff,
        pderivY_add (differentiableAt_const _) (differentiable_normSq2 p)]
      simp; ring
    rw [hsqY, pderivY_const]; ring
  rw [pderivX_mul hw_diff ((contDiff_killVecX b j).differentiable (by simp [smoothOrder]) p),
      pderivY_mul hw_diff ((contDiff_killVecY b j).differentiable (by simp [smoothOrder]) p),
      hwX, hwY]
  obtain ⟨d0xx, _, _, d0yy, d1xx, _, _, d1yy, d2xx, _, _, d2yy⟩ := pderiv_killVec b p
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · rw [d0xx, d0yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring
  · rw [d1xx, d1yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring
  · rw [d2xx, d2yy]
    dsimp [killVecX, killVecY]
    apply eq_of_sub_eq_zero; field_simp [hd, hd4]; unfold normSq2; ring

/-- Chart-level action `(L_{j, b} g)(p) = L_{j, b}^X(p) ∂_X g(p) + L_{j, b}^Y(p) ∂_Y g(p)`. -/
def killChart (b : Bool) (j : Fin 3) (g : Pt2 → ℝ) (p : Pt2) : ℝ :=
  killVecX b j p * pderivX g p + killVecY b j p * pderivY g p

lemma killChart_eq_fderiv (b : Bool) (j : Fin 3) (g : Pt2 → ℝ) (p : Pt2) :
    killChart b j g p = fderiv ℝ g p (killVecX b j p, killVecY b j p) := by
  rw [fderiv_pt2_apply, killChart]

/-- Global `SO(3)` Killing derivation `L_j : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn` (`j ∈ Fin 3`). -/
def killL (j : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun f :=
    { chart := fun b => killChart b j (f.chart b)
      smooth := fun b =>
        ((contDiff_killVecX b j).mul (contDiff_smooth_pderivX (f.smooth b))).add
          ((contDiff_killVecY b j).mul (contDiff_smooth_pderivY (f.smooth b)))
      transition := fun p hp => by
        rw [killChart_eq_fderiv, killChart_eq_fderiv]
        have hopen : IsOpen {q : Pt2 | normSq2 q ≠ 0} :=
          isOpen_compl_singleton.preimage differentiable_normSq2.continuous
        have hev : f.chart true =ᶠ[𝓝 p] (fun q => f.chart false (stereoTransition2 q)) := by
          filter_upwards [hopen.mem_nhds hp] with q hq
          exact (f.transition q hq).symm
        have hfd : fderiv ℝ (f.chart true) p =
            fderiv ℝ (fun q => f.chart false (stereoTransition2 q)) p :=
          Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
        rw [hfd]
        have hcomp :
            HasFDerivAt (fun q => f.chart false (stereoTransition2 q))
              ((fderiv ℝ (f.chart false) (stereoTransition2 p)).comp
                (stereoTransition2CLM p)) p :=
          ((f.differentiable_chart false (stereoTransition2 p)).hasFDerivAt).comp p
            (hasFDerivAt_stereoTransition2 hp)
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, stereoTransition2CLM_killVec j hp] }
  map_add' f g := by
    ext b p
    dsimp [killChart]
    have hadd_eq : (f + g).chart b = fun q => f.chart b q + g.chart b q := rfl
    rw [hadd_eq, pderivX_add (f.differentiable_chart b p) (g.differentiable_chart b p),
        pderivY_add (f.differentiable_chart b p) (g.differentiable_chart b p)]
    ring
  map_smul' c f := by
    ext b p
    dsimp [killChart]
    have hsmul_eq : (c • f).chart b = fun q => (fun _ => c) q * f.chart b q := rfl
    rw [hsmul_eq, pderivX_mul (differentiableAt_const c) (f.differentiable_chart b p),
        pderivY_mul (differentiableAt_const c) (f.differentiable_chart b p),
        pderivX_const, pderivY_const]
    ring

@[simp] lemma killL_chart (j : Fin 3) (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (killL j f).chart b p = killChart b j (f.chart b) p := rfl

lemma killL_mul (j : Fin 3) (f g : SmoothSphereFn) :
    killL j (f * g) = (killL j f) * g + f * (killL j g) := by
  ext b p
  simp only [killL_chart, SmoothSphereFn.add_chart, SmoothSphereFn.mul_chart, killChart]
  have hmul_eq : (f * g).chart b = fun q => f.chart b q * g.chart b q := rfl
  rw [hmul_eq, pderivX_mul (f.differentiable_chart b p) (g.differentiable_chart b p),
      pderivY_mul (f.differentiable_chart b p) (g.differentiable_chart b p)]
  ring

@[simp] lemma killL_one (j : Fin 3) : killL j (1 : SmoothSphereFn) = 0 := by
  ext b p
  have hone : (1 : SmoothSphereFn).chart b = fun _ => (1 : ℝ) := rfl
  simp [killChart, hone]

@[simp] lemma killL_const (j : Fin 3) (c : ℝ) : killL j (SmoothSphereFn.const c) = 0 := by
  simp [SmoothSphereFn.const, map_smul]

/-- Inversion of planar partial derivatives `(∂_X, ∂_Y)` in terms of `L₁, L₂, L₃`:
`∑_j L_{j, b}^X (L_j f)_b = (1 + X² + Y²)² / 4 * ∂_X f_b` and
`∑_j L_{j, b}^Y (L_j f)_b = (1 + X² + Y²)² / 4 * ∂_Y f_b`. -/
lemma sum_killVec_mul_killL (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (∑ j : Fin 3, killVecX b j p * (killL j f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivX (f.chart b) p) ∧
    (∑ j : Fin 3, killVecY b j p * (killL j f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivY (f.chart b) p) := by
  cases b <;>
    (simp only [Fin.sum_univ_three, killL_chart]
     dsimp [killChart, killVecX, killVecY, poleSign, normSq2]
     constructor <;> ring)

/-- Round-sphere Casimir Laplacian `Δ_γ = L₁² + L₂² + L₃²` on `SmoothSphereFn`. -/
def sphereLap : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  ∑ j : Fin 3, (killL j).comp (killL j)

@[simp] lemma sphereLap_apply (f : SmoothSphereFn) :
    sphereLap f = ∑ j : Fin 3, killL j (killL j f) := by
  simp [sphereLap]

lemma pderivX_pderivY_comm {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) (p : Pt2) :
    pderivX (pderivY g) p = pderivY (pderivX g) p := by
  have hg2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g p :=
    (hg.of_le (by simp [smoothOrder])).contDiffAt
  have hf1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp [smoothOrder])).differentiable
      (by simp [smoothOrder]) p).hasFDerivAt
  have hX : pderivX (pderivY g) p = (fderiv ℝ (fderiv ℝ g) p (1, 0)) (0, 1) := by
    have hpy : pderivY g = fun q => fderiv ℝ g q (0, 1) := rfl
    rw [hpy]; unfold pderivX
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  have hY : pderivY (pderivX g) p = (fderiv ℝ (fderiv ℝ g) p (0, 1)) (1, 0) := by
    have hpx : pderivX g = fun q => fderiv ℝ g q (1, 0) := rfl
    rw [hpx]; unfold pderivY
    have happ : HasFDerivAt (fun q => fderiv ℝ g q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf1
    rw [happ.fderiv]; rfl
  rw [hX, hY]
  exact hg2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

/-- Exact `𝔰𝔬(3)` commutation relations `[L₀, L₁] = -L₂`, `[L₁, L₂] = -L₀`, `[L₂, L₀] = -L₁`
and conformal stereographic Laplacian identity `Δ_γ f = ((1 + X² + Y²)² / 4) (∂_X² f + ∂_Y² f)`. -/
lemma killL_comm_and_sphereLap_chart (f : SmoothSphereFn) (b : Bool) (p : Pt2) :
    (killL 0 (killL 1 f) - killL 1 (killL 0 f) = -killL 2 f) ∧
    (killL 1 (killL 2 f) - killL 2 (killL 1 f) = -killL 0 f) ∧
    (killL 2 (killL 0 f) - killL 0 (killL 2 f) = -killL 1 f) ∧
    (sphereLap f).chart b p =
      ((1 + normSq2 p) ^ 2 / 4) *
        (pderivX (pderivX (f.chart b)) p + pderivY (pderivY (f.chart b)) p) := by
  have dp_kill : ∀ (c : Bool) (j : Fin 3) (h : Pt2 → ℝ),
      ContDiff ℝ smoothOrder h →
      ∀ q : Pt2,
        pderivX (killChart c j h) q =
          pderivX (killVecX c j) q * pderivX h q + killVecX c j q * pderivX (pderivX h) q +
          pderivX (killVecY c j) q * pderivY h q + killVecY c j q * pderivX (pderivY h) q ∧
        pderivY (killChart c j h) q =
          pderivY (killVecX c j) q * pderivX h q + killVecX c j q * pderivY (pderivX h) q +
          pderivY (killVecY c j) q * pderivY h q + killVecY c j q * pderivY (pderivY h) q := by
    intro c j h hh q
    have hdx : Differentiable ℝ (pderivX h) :=
      (contDiff_smooth_pderivX hh).differentiable (by simp [smoothOrder])
    have hdy : Differentiable ℝ (pderivY h) :=
      (contDiff_smooth_pderivY hh).differentiable (by simp [smoothOrder])
    have hLX : Differentiable ℝ (killVecX c j) :=
      (contDiff_killVecX c j).differentiable (by simp [smoothOrder])
    have hLY : Differentiable ℝ (killVecY c j) :=
      (contDiff_killVecY c j).differentiable (by simp [smoothOrder])
    have hrew : killChart c j h =
        fun r => killVecX c j r * pderivX h r + killVecY c j r * pderivY h r := rfl
    constructor
    · rw [hrew, pderivX_add ((hLX q).fun_mul (hdx q)) ((hLY q).fun_mul (hdy q)),
          pderivX_mul (hLX q) (hdx q), pderivX_mul (hLY q) (hdy q)]
      ring
    · rw [hrew, pderivY_add ((hLX q).fun_mul (hdx q)) ((hLY q).fun_mul (hdy q)),
          pderivY_mul (hLX q) (hdx q), pderivY_mul (hLY q) (hdy q)]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c q
    obtain ⟨h1x, h1y⟩ := dp_kill c 1 (f.chart c) (f.smooth c) q
    obtain ⟨h0x, h0y⟩ := dp_kill c 0 (f.chart c) (f.smooth c) q
    obtain ⟨d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, _, _, _, _⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc1 : ((killL 1) f).chart c = killChart c 1 (f.chart c) := rfl
    have hc0 : ((killL 0) f).chart c = killChart c 0 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc1, hc0, h1x, h1y, h0x, h0y, d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · ext c q
    obtain ⟨h2x, h2y⟩ := dp_kill c 2 (f.chart c) (f.smooth c) q
    obtain ⟨h1x, h1y⟩ := dp_kill c 1 (f.chart c) (f.smooth c) q
    obtain ⟨_, _, _, _, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc2 : ((killL 2) f).chart c = killChart c 2 (f.chart c) := rfl
    have hc1 : ((killL 1) f).chart c = killChart c 1 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc2, hc1, h2x, h2y, h1x, h1y, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · ext c q
    obtain ⟨h0x, h0y⟩ := dp_kill c 0 (f.chart c) (f.smooth c) q
    obtain ⟨h2x, h2y⟩ := dp_kill c 2 (f.chart c) (f.smooth c) q
    obtain ⟨d0xx, d0xy, d0yx, d0yy, _, _, _, _, d2xx, d2xy, d2yx, d2yy⟩ := pderiv_killVec c q
    have hsym := pderivX_pderivY_comm (f.smooth c) q
    have hc0 : ((killL 0) f).chart c = killChart c 0 (f.chart c) := rfl
    have hc2 : ((killL 2) f).chart c = killChart c 2 (f.chart c) := rfl
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart, killL_chart, killChart]
    rw [hc0, hc2, h0x, h0y, h2x, h2y, d0xx, d0xy, d0yx, d0yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases c <;> (dsimp [killVecX, killVecY, poleSign]; ring)
  · obtain ⟨h0x, h0y⟩ := dp_kill b 0 (f.chart b) (f.smooth b) p
    obtain ⟨h1x, h1y⟩ := dp_kill b 1 (f.chart b) (f.smooth b) p
    obtain ⟨h2x, h2y⟩ := dp_kill b 2 (f.chart b) (f.smooth b) p
    obtain ⟨d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy⟩ :=
      pderiv_killVec b p
    have hsym := pderivX_pderivY_comm (f.smooth b) p
    have hc0 : ((killL 0) f).chart b = killChart b 0 (f.chart b) := rfl
    have hc1 : ((killL 1) f).chart b = killChart b 1 (f.chart b) := rfl
    have hc2 : ((killL 2) f).chart b = killChart b 2 (f.chart b) := rfl
    simp only [sphereLap_apply, Fin.sum_univ_three, SmoothSphereFn.add_chart,
      killL_chart, killChart]
    rw [hc0, hc1, hc2, h0x, h0y, h1x, h1y, h2x, h2y,
        d0xx, d0xy, d0yx, d0yy, d1xx, d1xy, d1yx, d1yy, d2xx, d2xy, d2yx, d2yy, hsym]
    cases b <;> (dsimp [killVecX, killVecY, poleSign, normSq2]; ring)

lemma killL_comm_01 (f : SmoothSphereFn) :
    killL 0 (killL 1 f) - killL 1 (killL 0 f) = -killL 2 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).1

lemma killL_comm_12 (f : SmoothSphereFn) :
    killL 1 (killL 2 f) - killL 2 (killL 1 f) = -killL 0 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).2.1

lemma killL_comm_20 (f : SmoothSphereFn) :
    killL 2 (killL 0 f) - killL 0 (killL 2 f) = -killL 1 f :=
  (killL_comm_and_sphereLap_chart f true (0, 0)).2.2.1

/-- **Casimir Commutation Identity `[L_i, Δ_γ] = 0`**:
Every `SO(3)` generator `killL i` commutes identically with `sphereLap = L₀² + L₁² + L₂²`. -/
theorem killL_sphereLap_comm (i : Fin 3) (f : SmoothSphereFn) :
    killL i (sphereLap f) = sphereLap (killL i f) := by
  simp only [sphereLap_apply, Fin.sum_univ_three, map_add]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have c1 : killL 0 (killL 1 (killL 1 f)) =
        killL 1 (killL 1 (killL 0 f)) - killL 2 (killL 1 f) - killL 1 (killL 2 f) := by
      have h1 := killL_comm_01 (killL 1 f)
      have h2 := congrArg (killL 1) (killL_comm_01 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c2 : killL 0 (killL 2 (killL 2 f)) =
        killL 2 (killL 2 (killL 0 f)) + killL 1 (killL 2 f) + killL 2 (killL 1 f) := by
      have h1 := killL_comm_20 (killL 2 f)
      have h2 := congrArg (killL 2) (killL_comm_20 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c1, c2]; abel
  · have c0 : killL 1 (killL 0 (killL 0 f)) =
        killL 0 (killL 0 (killL 1 f)) + killL 2 (killL 0 f) + killL 0 (killL 2 f) := by
      have h1 := killL_comm_01 (killL 0 f)
      have h2 := congrArg (killL 0) (killL_comm_01 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c2 : killL 1 (killL 2 (killL 2 f)) =
        killL 2 (killL 2 (killL 1 f)) - killL 0 (killL 2 f) - killL 2 (killL 0 f) := by
      have h1 := killL_comm_12 (killL 2 f)
      have h2 := congrArg (killL 2) (killL_comm_12 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c0, c2]; abel
  · have c0 : killL 2 (killL 0 (killL 0 f)) =
        killL 0 (killL 0 (killL 2 f)) - killL 1 (killL 0 f) - killL 0 (killL 1 f) := by
      have h1 := killL_comm_20 (killL 0 f)
      have h2 := congrArg (killL 0) (killL_comm_20 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    have c1 : killL 2 (killL 1 (killL 1 f)) =
        killL 1 (killL 1 (killL 2 f)) + killL 0 (killL 1 f) + killL 1 (killL 0 f) := by
      have h1 := killL_comm_12 (killL 1 f)
      have h2 := congrArg (killL 1) (killL_comm_12 f)
      rw [map_sub, map_neg] at h2
      ext b p; have e1 := congrArg (fun g => g.chart b p) h1
      have e2 := congrArg (fun g => g.chart b p) h2
      simp at e1 e2 ⊢; linarith
    rw [c0, c1]; abel

/-- Action of `L₀, L₁, L₂` on the Cartesian harmonics `ω₀, ω₁, ω₂` on `S² ⊂ ℝ³`. -/
lemma killL_sphereOmega :
    killL 0 (SmoothSphereFn.sphereOmega 0) = 0 ∧
    killL 0 (SmoothSphereFn.sphereOmega 1) = -SmoothSphereFn.sphereOmega 2 ∧
    killL 0 (SmoothSphereFn.sphereOmega 2) = SmoothSphereFn.sphereOmega 1 ∧
    killL 1 (SmoothSphereFn.sphereOmega 0) = SmoothSphereFn.sphereOmega 2 ∧
    killL 1 (SmoothSphereFn.sphereOmega 1) = 0 ∧
    killL 1 (SmoothSphereFn.sphereOmega 2) = -SmoothSphereFn.sphereOmega 0 ∧
    killL 2 (SmoothSphereFn.sphereOmega 0) = -SmoothSphereFn.sphereOmega 1 ∧
    killL 2 (SmoothSphereFn.sphereOmega 1) = SmoothSphereFn.sphereOmega 0 ∧
    killL 2 (SmoothSphereFn.sphereOmega 2) = 0 := by
  have hd_omega : ∀ (b : Bool) (p : Pt2),
      pderivX ((SmoothSphereFn.sphereOmega 0).chart b) p =
        (2 * (1 - p.1 ^ 2 + p.2 ^ 2)) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 0).chart b) p =
        (-4 * p.1 * p.2) / (1 + normSq2 p) ^ 2 ∧
      pderivX ((SmoothSphereFn.sphereOmega 1).chart b) p =
        (-4 * p.1 * p.2) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 1).chart b) p =
        (2 * (1 + p.1 ^ 2 - p.2 ^ 2)) / (1 + normSq2 p) ^ 2 ∧
      pderivX ((SmoothSphereFn.sphereOmega 2).chart b) p =
        (-4 * poleSign b * p.1) / (1 + normSq2 p) ^ 2 ∧
      pderivY ((SmoothSphereFn.sphereOmega 2).chart b) p =
        (-4 * poleSign b * p.2) / (1 + normSq2 p) ^ 2 := by
    intro b p
    have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have hden_diff : DifferentiableAt ℝ (fun q : Pt2 => 1 + normSq2 q) p :=
      (differentiableAt_const (1 : ℝ)).fun_add (differentiable_normSq2 p)
    have hdenX : pderivX (fun q : Pt2 => 1 + normSq2 q) p = 2 * p.1 := by
      rw [pderivX_add (differentiableAt_const 1) (differentiable_normSq2 p)]; simp
    have hdenY : pderivY (fun q : Pt2 => 1 + normSq2 q) p = 2 * p.2 := by
      rw [pderivY_add (differentiableAt_const 1) (differentiable_normSq2 p)]; simp
    have hc0 : (SmoothSphereFn.sphereOmega 0).chart b =
        fun q : Pt2 => (2 * q.1) / (1 + normSq2 q) := rfl
    have hc1 : (SmoothSphereFn.sphereOmega 1).chart b =
        fun q : Pt2 => (2 * q.2) / (1 + normSq2 q) := rfl
    have hc2 : (SmoothSphereFn.sphereOmega 2).chart b =
        fun q : Pt2 => (poleSign b * (1 - normSq2 q)) / (1 + normSq2 q) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc0, pderivX_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst) hden_diff hd,
          pderivX_mul (differentiableAt_const 2) differentiableAt_fst, hdenX]
      simp [normSq2]; ring
    · rw [hc0, pderivY_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst) hden_diff hd,
          pderivY_mul (differentiableAt_const 2) differentiableAt_fst, hdenY]
      simp [normSq2]; ring
    · rw [hc1, pderivX_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_snd) hden_diff hd,
          pderivX_mul (differentiableAt_const 2) differentiableAt_snd, hdenX]
      simp [normSq2]; ring
    · rw [hc1, pderivY_div ((differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_snd) hden_diff hd,
          pderivY_mul (differentiableAt_const 2) differentiableAt_snd, hdenY]
      simp [normSq2]; ring
    · rw [hc2, pderivX_div ((differentiableAt_const _).fun_mul
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p))) hden_diff hd,
          pderivX_mul (differentiableAt_const _)
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p)),
          pderivX_sub (differentiableAt_const 1) (differentiable_normSq2 p), hdenX]
      simp [normSq2]; ring
    · rw [hc2, pderivY_div ((differentiableAt_const _).fun_mul
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p))) hden_diff hd,
          pderivY_mul (differentiableAt_const _)
            ((differentiableAt_const (1 : ℝ)).fun_sub (differentiable_normSq2 p)),
          pderivY_sub (differentiableAt_const 1) (differentiable_normSq2 p), hdenY]
      simp [normSq2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext b p
     obtain ⟨d0x, d0y, d1x, d1y, d2x, d2y⟩ := hd_omega b p
     have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
     have hd2 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hd
     simp only [killL_chart, killChart, SmoothSphereFn.zero_chart, SmoothSphereFn.neg_chart,
       d0x, d0y, d1x, d1y, d2x, d2y]
     cases b <;>
       (dsimp [killVecX, killVecY, SmoothSphereFn.sphereOmega, poleSign]
        apply eq_of_sub_eq_zero; field_simp [hd, hd2]; unfold normSq2; ring))

/-! #### Global Round-`S²` Area Integral `sphereIntegral` and `L²(S²)` Skew-Symmetry of `L_j` -/

/-- Round-`S²` area weight `4 / (1 + X² + Y²)²`. -/
def roundAreaWeight2 (p : Pt2) : ℝ :=
  4 / (1 + normSq2 p) ^ 2

lemma contDiff_roundAreaWeight2 : ContDiff ℝ smoothOrder roundAreaWeight2 := by
  unfold roundAreaWeight2
  have hnorm : ContDiff ℝ smoothOrder normSq2 :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact contDiff_const.div ((contDiff_const.add hnorm).pow 2)
    (fun p => pow_ne_zero 2 (one_add_normSq2_ne_zero p))

lemma roundAreaWeight2_pos (p : Pt2) : 0 < roundAreaWeight2 p := by
  unfold roundAreaWeight2
  have h := one_add_normSq2_pos p
  positivity

/-- Two-chart global round-`S²` area integral `∫_{S²} f dμ_γ`. -/
def sphereIntegral (f : SmoothSphereFn) : ℝ :=
  ∑ b : Bool, ∫ p : Pt2, psiStereo2 p * f.chart b p * roundAreaWeight2 p

lemma integrable_psiStereo2_chart (f : SmoothSphereFn) (b : Bool) :
    Integrable (fun p : Pt2 => psiStereo2 p * f.chart b p * roundAreaWeight2 p) := by
  have hcont : Continuous (fun p : Pt2 => psiStereo2 p * f.chart b p * roundAreaWeight2 p) :=
    (contDiff_psiStereo2.continuous.mul (f.continuous_chart b)).mul
      contDiff_roundAreaWeight2.continuous
  refine hcont.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish_ge_two fun p hp => ?_)
  rw [psiStereo2_eq_zero_of_ge hp]; ring

/-- Linear functional `∫_{S²} (·) dμ_γ : SmoothSphereFn →ₗ[ℝ] ℝ`. -/
def sphereIntegralLM : SmoothSphereFn →ₗ[ℝ] ℝ where
  toFun := sphereIntegral
  map_add' f g := by
    unfold sphereIntegral
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrew : ∀ p : Pt2,
        psiStereo2 p * (f + g).chart b p * roundAreaWeight2 p =
        (psiStereo2 p * f.chart b p * roundAreaWeight2 p) +
        (psiStereo2 p * g.chart b p * roundAreaWeight2 p) := by
      intro p; simp [SmoothSphereFn.add_chart]; ring
    simp_rw [hrew]
    exact MeasureTheory.integral_add (integrable_psiStereo2_chart f b)
      (integrable_psiStereo2_chart g b)
  map_smul' c f := by
    unfold sphereIntegral
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrew : ∀ p : Pt2,
        psiStereo2 p * (c • f).chart b p * roundAreaWeight2 p =
        c * (psiStereo2 p * f.chart b p * roundAreaWeight2 p) := by
      intro p; simp [SmoothSphereFn.smul_chart]; ring
    simp_rw [hrew]
    exact MeasureTheory.integral_const_mul c _

@[simp] lemma sphereIntegralLM_apply (f : SmoothSphereFn) :
    sphereIntegralLM f = sphereIntegral f := rfl

lemma sphereIntegral_nonneg {f : SmoothSphereFn}
    (hf : ∀ (b : Bool) (p : Pt2), 0 ≤ f.chart b p) :
    0 ≤ sphereIntegral f := by
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (hf b p))
    (le_of_lt (roundAreaWeight2_pos p))

lemma sphereIntegral_mono {f g : SmoothSphereFn}
    (hfg : ∀ (b : Bool) (p : Pt2), f.chart b p ≤ g.chart b p) :
    sphereIntegral f ≤ sphereIntegral g := by
  have h := sphereIntegral_nonneg (f := g - f) (fun b p => sub_nonneg.mpr (hfg b p))
  have hlin : sphereIntegral (g - f) = sphereIntegral g - sphereIntegral f :=
    map_sub sphereIntegralLM g f
  linarith

lemma sphereIntegral_one_pos : 0 < sphereIntegral 1 := by
  unfold sphereIntegral
  have htrue :
      0 < ∫ p : Pt2, psiStereo2 p * (1 : SmoothSphereFn).chart true p * roundAreaWeight2 p := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((contDiff_psiStereo2.continuous.mul continuous_const).mul
        contDiff_roundAreaWeight2.continuous)
      (hasCompactSupport_of_vanish_ge_two fun p hp => by
        rw [psiStereo2_eq_zero_of_ge hp]; ring)
      (fun p => mul_nonneg (mul_nonneg (psiStereo2_nonneg p) zero_le_one)
        (le_of_lt (roundAreaWeight2_pos p)))
      (x := (0, 0)) ?_
    have hpsi0 : psiStereo2 (0, 0) = 1 :=
      psiStereo2_eq_one_of_le (by simp [normSq2])
    have hw0 : 0 < roundAreaWeight2 (0, 0) := roundAreaWeight2_pos (0, 0)
    simp [hpsi0, ne_of_gt hw0]
  have hfalse :
      0 ≤ ∫ p : Pt2, psiStereo2 p * (1 : SmoothSphereFn).chart false p * roundAreaWeight2 p :=
    MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (by simp))
        (le_of_lt (roundAreaWeight2_pos p))
  simp only [Fintype.sum_bool]
  linarith

lemma sphereIntegral_mul_self_eq_zero_iff (f : SmoothSphereFn) :
    sphereIntegral (f * f) = 0 ↔ f = 0 := by
  constructor
  · intro hzero
    unfold sphereIntegral at hzero
    simp only [Fintype.sum_bool] at hzero
    have hnn : ∀ b : Bool,
        0 ≤ ∫ p : Pt2, psiStereo2 p * (f * f).chart b p * roundAreaWeight2 p := fun b =>
      MeasureTheory.integral_nonneg fun p =>
        mul_nonneg (mul_nonneg (psiStereo2_nonneg p)
          (by simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _))
          (le_of_lt (roundAreaWeight2_pos p))
    have h_zero_b : ∀ b : Bool,
        (∫ p : Pt2, psiStereo2 p * (f * f).chart b p * roundAreaWeight2 p) = 0 := by
      intro b; cases b <;> linarith [hnn true, hnn false]
    have h_disk : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 → f.chart b p = 0 := by
      intro b p hp
      by_contra hne
      have hpos :
          0 < ∫ q : Pt2, psiStereo2 q * (f * f).chart b q * roundAreaWeight2 q := by
        refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
          ((contDiff_psiStereo2.continuous.mul ((f * f).continuous_chart b)).mul
            contDiff_roundAreaWeight2.continuous)
          (hasCompactSupport_of_vanish_ge_two fun q hq => by
            rw [psiStereo2_eq_zero_of_ge hq]; ring)
          (fun q => mul_nonneg (mul_nonneg (psiStereo2_nonneg q)
            (by simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _))
            (le_of_lt (roundAreaWeight2_pos q)))
          (x := p) ?_
        have hpsi : 0 < psiStereo2 p := psiStereo2_pos_of_lt hp
        have hsq : 0 < (f * f).chart b p := by
          simp only [SmoothSphereFn.mul_chart]; exact mul_self_pos.mpr hne
        exact ne_of_gt (mul_pos (mul_pos hpsi hsq) (roundAreaWeight2_pos p))
      linarith [h_zero_b b]
    ext b p
    by_cases hp : normSq2 p < 2
    · exact h_disk b p hp
    · have hge : 2 ≤ normSq2 p := not_lt.mp hp
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      rw [← f.transition_bool b hne]
      refine h_disk (!b) (stereoTransition2 p) ?_
      rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
  · rintro rfl
    have h0 : (0 : SmoothSphereFn) * 0 = 0 := mul_zero 0
    rw [h0]
    exact map_zero sphereIntegralLM

/-- 2D Divergence Lemma on `Pt2 = ℝ × ℝ`: for `C^∞` functions `H₁, H₂ : Pt2 → ℝ` vanishing on
`{X² + Y² ≥ 2}`, `∫ p : Pt2, (∂_X H₁(p) + ∂_Y H₂(p)) = 0`. -/
lemma integral_pderivX_add_pderivY_eq_zero {H₁ H₂ : Pt2 → ℝ}
    (hH₁_smooth : ContDiff ℝ smoothOrder H₁)
    (hH₂_smooth : ContDiff ℝ smoothOrder H₂)
    (hH₁_supp : ∀ p : Pt2, 2 ≤ normSq2 p → H₁ p = 0)
    (hH₂_supp : ∀ p : Pt2, 2 ≤ normSq2 p → H₂ p = 0) :
    (∫ p : Pt2, (pderivX H₁ p + pderivY H₂ p)) = 0 := by
  have hdX_supp : ∀ p : Pt2, 2 < normSq2 p → pderivX H₁ p = 0 := by
    intro p hp
    have hopen : IsOpen {q : Pt2 | 2 < normSq2 q} :=
      isOpen_lt continuous_const differentiable_normSq2.continuous
    have hev : H₁ =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hH₁_supp q (le_of_lt hq)
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hdY_supp : ∀ p : Pt2, 2 < normSq2 p → pderivY H₂ p = 0 := by
    intro p hp
    have hopen : IsOpen {q : Pt2 | 2 < normSq2 q} :=
      isOpen_lt continuous_const differentiable_normSq2.continuous
    have hev : H₂ =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hH₂_supp q (le_of_lt hq)
    unfold pderivY
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hbox_cpt : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  have hint1 : Integrable (pderivX H₁) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (contDiff_smooth_pderivX hH₁_smooth).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox_cpt fun p hp => ?_)
    rw [Function.mem_support] at hp
    have hle : normSq2 p ≤ 2 := by
      by_contra hgt; exact hp (hdX_supp p (not_le.mp hgt))
    unfold normSq2 at hle
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  have hint2 : Integrable (pderivY H₂) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (contDiff_smooth_pderivY hH₂_smooth).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox_cpt fun p hp => ?_)
    rw [Function.mem_support] at hp
    have hle : normSq2 p ≤ 2 := by
      by_contra hgt; exact hp (hdY_supp p (not_le.mp hgt))
    unfold normSq2 at hle
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
  change (∫ p : Pt2, pderivX H₁ p + pderivY H₂ p ∂(volume.prod volume)) = 0
  rw [MeasureTheory.integral_add hint1 hint2]
  have hzero1 : (∫ p : Pt2, pderivX H₁ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0 := by
    rw [MeasureTheory.integral_prod (pderivX H₁) hint1,
        MeasureTheory.integral_integral_swap (f := fun x y => pderivX H₁ (x, y)) hint1]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.zero_apply]
    have hcompl : ∀ x ∉ Ioc (-2 : ℝ) 2, pderivX H₁ (x, y) = 0 := by
      intro x hx
      apply hdX_supp (x, y)
      unfold normSq2; dsimp
      by_cases h1 : x ≤ -2
      · nlinarith [sq_nonneg y]
      · have h2 : 2 < x := not_le.mp fun hle => hx ⟨not_le.mp h1, hle⟩
        nlinarith [sq_nonneg y]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hdiff1 : Differentiable ℝ H₁ := hH₁_smooth.differentiable (by simp [smoothOrder])
    have hcont1 : Continuous (fun x : ℝ => pderivX H₁ (x, y)) :=
      (contDiff_smooth_pderivX hH₁_smooth).continuous.comp
        (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_pderivX (hdiff1 (x, y)))
      (hcont1.intervalIntegrable _ _)]
    rw [hH₁_supp (2, y) (by unfold normSq2; dsimp; nlinarith [sq_nonneg y]),
        hH₁_supp (-2, y) (by unfold normSq2; dsimp; nlinarith [sq_nonneg y]),
        sub_self]
  have hzero2 : (∫ p : Pt2, pderivY H₂ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0 := by
    rw [MeasureTheory.integral_prod (pderivY H₂) hint2]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.zero_apply]
    have hcompl : ∀ y ∉ Ioc (-2 : ℝ) 2, pderivY H₂ (x, y) = 0 := by
      intro y hy
      apply hdY_supp (x, y)
      unfold normSq2; dsimp
      by_cases h1 : y ≤ -2
      · nlinarith [sq_nonneg x]
      · have h2 : 2 < y := not_le.mp fun hle => hy ⟨not_le.mp h1, hle⟩
        nlinarith [sq_nonneg x]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hdiff2 : Differentiable ℝ H₂ := hH₂_smooth.differentiable (by simp [smoothOrder])
    have hcont2 : Continuous (fun y : ℝ => pderivY H₂ (x, y)) :=
      (contDiff_smooth_pderivY hH₂_smooth).continuous.comp
        (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_pderivY (hdiff2 (x, y)))
      (hcont2.intervalIntegrable _ _)]
    rw [hH₂_supp (x, 2) (by unfold normSq2; dsimp; nlinarith [sq_nonneg x]),
        hH₂_supp (x, -2) (by unfold normSq2; dsimp; nlinarith [sq_nonneg x]),
        sub_self]
  rw [hzero1, hzero2, add_zero]

/-- **Total-Derivative Vanishing Identity `∫_{S²} (L_j h) dμ_γ = 0`** and
**`L²(S², dμ_γ)` Skew-Symmetry `∫_{S²} (L_j f) g dμ_γ = - ∫_{S²} f (L_j g) dμ_γ`**. -/
theorem sphereIntegral_killL_eq_zero (j : Fin 3) (h : SmoothSphereFn) :
    sphereIntegral (killL j h) = 0 := by
  have hopen_ann : IsOpen annulusPt2 :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hkill_psi_supp : ∀ (b : Bool), ∀ p ∉ annulusPt2, killChart b j psiStereo2 p = 0 := by
    intro b p hp_not
    by_cases hlow : normSq2 p < 1 / 2
    · have hopen_low : IsOpen (stereoDisk2 (1 / 2)) :=
        isOpen_lt differentiable_normSq2.continuous continuous_const
      have hev : psiStereo2 =ᶠ[𝓝 p] fun _ : Pt2 => (1 : ℝ) := by
        filter_upwards [hopen_low.mem_nhds hlow] with q hq
        exact psiStereo2_eq_one_of_le (le_of_lt hq)
      rw [killChart_eq_fderiv, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
    · have hge_half : (1 / 2 : ℝ) ≤ normSq2 p := not_lt.mp hlow
      have hgt13 : (1 / 3 : ℝ) < normSq2 p := by linarith
      have hge3 : 3 ≤ normSq2 p := not_lt.mp fun hlt3 => hp_not ⟨hgt13, hlt3⟩
      have hopen_hi : IsOpen {q : Pt2 | 2 < normSq2 q} :=
        isOpen_lt continuous_const differentiable_normSq2.continuous
      have hev : psiStereo2 =ᶠ[𝓝 p] fun _ : Pt2 => (0 : ℝ) := by
        filter_upwards [hopen_hi.mem_nhds (by linarith : 2 < normSq2 p)] with q hq
        exact psiStereo2_eq_zero_of_ge (le_of_lt hq)
      rw [killChart_eq_fderiv, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hchart_ibp : ∀ b : Bool,
      (∫ p : Pt2, psiStereo2 p * (killL j h).chart b p * roundAreaWeight2 p) =
      -(∫ p in annulusPt2,
          killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p) := by
    intro b
    let H₁ : Pt2 → ℝ := fun p => psiStereo2 p * h.chart b p * (roundAreaWeight2 p * killVecX b j p)
    let H₂ : Pt2 → ℝ := fun p => psiStereo2 p * h.chart b p * (roundAreaWeight2 p * killVecY b j p)
    have hH₁_sm : ContDiff ℝ smoothOrder H₁ :=
      (contDiff_psiStereo2.mul (h.smooth b)).mul
        (contDiff_roundAreaWeight2.mul (contDiff_killVecX b j))
    have hH₂_sm : ContDiff ℝ smoothOrder H₂ :=
      (contDiff_psiStereo2.mul (h.smooth b)).mul
        (contDiff_roundAreaWeight2.mul (contDiff_killVecY b j))
    have hdiv0 : (∫ p : Pt2, (pderivX H₁ p + pderivY H₂ p)) = 0 :=
      integral_pderivX_add_pderivY_eq_zero hH₁_sm hH₂_sm
        (fun p hp => by simp [H₁, psiStereo2_eq_zero_of_ge hp])
        (fun p hp => by simp [H₂, psiStereo2_eq_zero_of_ge hp])
    have hp_ident : ∀ p : Pt2,
        pderivX H₁ p + pderivY H₂ p =
          psiStereo2 p * (killL j h).chart b p * roundAreaWeight2 p +
          killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p := by
      intro p
      have hd_psi := contDiff_psiStereo2.differentiable (by simp [smoothOrder]) p
      have hd_h := h.differentiable_chart b p
      have hd_wX := (contDiff_roundAreaWeight2.mul (contDiff_killVecX b j)).differentiable
        (by simp [smoothOrder]) p
      have hd_wY := (contDiff_roundAreaWeight2.mul (contDiff_killVecY b j)).differentiable
        (by simp [smoothOrder]) p
      dsimp [H₁, H₂]
      rw [pderivX_mul (hd_psi.fun_mul hd_h) hd_wX, pderivX_mul hd_psi hd_h,
          pderivY_mul (hd_psi.fun_mul hd_h) hd_wY, pderivY_mul hd_psi hd_h]
      have hdiv_w := div_roundWeight_killVec_eq_zero b j p
      unfold roundAreaWeight2 at hdiv_w ⊢
      simp only [killL_chart, killChart]
      linear_combination (psiStereo2 p * h.chart b p) * hdiv_w
    simp_rw [hp_ident] at hdiv0
    have hint_kpsi :
        Integrable (fun p : Pt2 => killChart b j psiStereo2 p * h.chart b p * roundAreaWeight2 p) := by
      have hsm : ContDiff ℝ smoothOrder (fun p : Pt2 => killChart b j psiStereo2 p) :=
        ((contDiff_killVecX b j).mul (contDiff_smooth_pderivX contDiff_psiStereo2)).add
          ((contDiff_killVecY b j).mul (contDiff_smooth_pderivY contDiff_psiStereo2))
      refine ((hsm.continuous.mul (h.continuous_chart b)).mul
        contDiff_roundAreaWeight2.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2))
          fun p hp => ?_)
      rw [Function.mem_support] at hp
      have hmem : p ∈ annulusPt2 := by
        by_contra hnot
        dsimp only [Pi.mul_apply] at hp
        exact hp (by rw [hkill_psi_supp b p hnot]; ring)
      have hlt3 : normSq2 p < 3 := hmem.2
      unfold normSq2 at hlt3
      exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
             ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
    rw [MeasureTheory.integral_add (integrable_psiStereo2_chart (killL j h) b) hint_kpsi] at hdiv0
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hkill_psi_supp b p hp]; ring)]
    linarith
  unfold sphereIntegral
  simp only [Fintype.sum_bool, hchart_ibp true, hchart_ibp false]
  have hann_img : stereoTransition2 '' annulusPt2 = annulusPt2 := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.1]
    · intro hq
      have hne : normSq2 q ≠ 0 := ne_of_gt (by linarith [hq.1])
      refine ⟨stereoTransition2 q, ?_, stereoTransition2_involutive hne⟩
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.1]
  have hann_inj : Set.InjOn stereoTransition2 annulusPt2 := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hne₁ : normSq2 p₁ ≠ 0 := ne_of_gt (by linarith [hp₁.1])
    have hne₂ : normSq2 p₂ ≠ 0 := ne_of_gt (by linarith [hp₂.1])
    rw [← stereoTransition2_involutive hne₁, heq, stereoTransition2_involutive hne₂]
  have : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    hopen_ann.measurableSet
    (f := stereoTransition2)
    (f' := fun p => stereoTransition2CLM p)
    (fun p hp => (hasFDerivAt_stereoTransition2 (ne_of_gt (by linarith [hp.1]))).hasFDerivWithinAt)
    hann_inj
    (fun q => killChart false j psiStereo2 q * h.chart false q * roundAreaWeight2 q)
  rw [hann_img] at hjac
  change -∫ (p : Pt2) in annulusPt2,
      killChart true j psiStereo2 p * h.chart true p * roundAreaWeight2 p ∂(volume.prod volume) +
    -∫ (p : Pt2) in annulusPt2,
      killChart false j psiStereo2 p * h.chart false p * roundAreaWeight2 p ∂(volume.prod volume) = 0
  rw [hjac]
  have hcancel :
      ∀ p ∈ annulusPt2,
        |LinearMap.det (stereoTransition2CLM p).toLinearMap| •
          (killChart false j psiStereo2 (stereoTransition2 p) *
            h.chart false (stereoTransition2 p) * roundAreaWeight2 (stereoTransition2 p)) =
        -(killChart true j psiStereo2 p * h.chart true p * roundAreaWeight2 p) := by
    intro p hp
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
    rw [abs_det_stereoTransition2CLM hne, h.transition p hne, smul_eq_mul]
    have hw_trans :
        (1 / (normSq2 p) ^ 2) * roundAreaWeight2 (stereoTransition2 p) = roundAreaWeight2 p := by
      unfold roundAreaWeight2
      rw [normSq2_stereoTransition2 hne]
      have hd1 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_normSq2_ne_zero p)
      have hd2 : (1 + 1 / normSq2 p) ^ 2 ≠ 0 := by
        have hp_pos : 0 < normSq2 p := by linarith [hp.1]
        positivity
      have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp2 hd2) hd1]
      field_simp [hne]; ring
    have hpsi_anti :
        killChart false j psiStereo2 (stereoTransition2 p) = -killChart true j psiStereo2 p := by
      have hev : (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) =ᶠ[𝓝 p]
          fun _ : Pt2 => (1 : ℝ) := by
        filter_upwards [hopen_ann.mem_nhds hp] with q hq
        exact psiStereo2_partition (ne_of_gt (by linarith [hq.1]))
      have hd1 := (contDiff_psiStereo2.differentiable (by simp [smoothOrder]) p).hasFDerivAt
      have hd2 := ((contDiff_psiStereo2.differentiable (by simp [smoothOrder])
        (stereoTransition2 p)).hasFDerivAt).comp p (hasFDerivAt_stereoTransition2 hne)
      have hsum0 :
          fderiv ℝ (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) p
            (killVecX true j p, killVecY true j p) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
      have hfderiv :
          fderiv ℝ (fun q => psiStereo2 q + psiStereo2 (stereoTransition2 q)) p =
            fderiv ℝ psiStereo2 p + (fderiv ℝ psiStereo2 (stereoTransition2 p)).comp (stereoTransition2CLM p) :=
        (hd1.fun_add hd2).fderiv
      rw [hfderiv, _root_.add_apply, ContinuousLinearMap.comp_apply,
          stereoTransition2CLM_killVec j hne, ← killChart_eq_fderiv, ← killChart_eq_fderiv]
          at hsum0
      linarith
    rw [hpsi_anti]
    linear_combination -(killChart true j psiStereo2 p * h.chart true p) * hw_trans
  rw [MeasureTheory.setIntegral_congr_fun hopen_ann.measurableSet hcancel,
      MeasureTheory.integral_neg]
  ring

/-- **`L²(S², dμ_γ)` Skew-Symmetry of `SO(3)` Killing Derivations**:
`∫_{S²} (L_j f) * g dμ_γ = - ∫_{S²} f * (L_j g) dμ_γ`. -/
theorem sphereIntegral_killL_mul (j : Fin 3) (f g : SmoothSphereFn) :
    sphereIntegral ((killL j f) * g) = -sphereIntegral (f * (killL j g)) := by
  have h := sphereIntegral_killL_eq_zero j (f * g)
  rw [killL_mul] at h
  have hadd : sphereIntegral ((killL j f) * g + f * (killL j g)) =
      sphereIntegral ((killL j f) * g) + sphereIntegral (f * (killL j g)) :=
    map_add sphereIntegralLM _ _
  linarith

lemma sphereIntegral_sphereLap_symm (f g : SmoothSphereFn) :
    sphereIntegral ((sphereLap f) * g) = sphereIntegral (f * (sphereLap g)) := by
  have h1 : (sphereLap f) * g = ∑ j : Fin 3, (killL j (killL j f)) * g := by
    ext b p; simp [sphereLap_apply, Fin.sum_univ_three]; ring
  have h2 : f * (sphereLap g) = ∑ j : Fin 3, f * (killL j (killL j g)) := by
    ext b p; simp [sphereLap_apply, Fin.sum_univ_three]; ring
  rw [h1, h2]
  change sphereIntegralLM (∑ j : Fin 3, (killL j (killL j f)) * g) =
    sphereIntegralLM (∑ j : Fin 3, f * (killL j (killL j g)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sphereIntegralLM_apply]
  rw [sphereIntegral_killL_mul j (killL j f) g,
      sphereIntegral_killL_mul j f (killL j g), neg_neg]

/-! #### `R_π` Half-Turn Symmetry of `sphereIntegral` and `killL` -/

/-- Sign `(-1, -1, +1)` acquired by `killL j` under conjugation by `R_π(X, Y) = (-X, -Y)`. -/
def halfTurnKillSign : Fin 3 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => 1

lemma halfTurnKillSign_sq (j : Fin 3) : (halfTurnKillSign j) ^ 2 = 1 := by
  fin_cases j <;> norm_num [halfTurnKillSign]

lemma halfTurnLinear_killL (j : Fin 3) (f : SmoothSphereFn) :
    killL j (SmoothSphereFn.halfTurnLinear f) =
      halfTurnKillSign j • SmoothSphereFn.halfTurnLinear (killL j f) := by
  ext b p
  have hd : DifferentiableAt ℝ (f.chart b) (halfTurn2 p) := f.differentiable_chart b (halfTurn2 p)
  have hneg : HasFDerivAt halfTurn2 (-ContinuousLinearMap.id ℝ Pt2) p := by
    have h1 : HasFDerivAt (fun q : Pt2 => -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun q : Pt2 => -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    exact (h1.prodMk h2).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
      ext <;> simp
  have hcomp : HasFDerivAt ((SmoothSphereFn.halfTurnLinear f).chart b)
      ((fderiv ℝ (f.chart b) (halfTurn2 p)).comp (-ContinuousLinearMap.id ℝ Pt2)) p :=
    hd.hasFDerivAt.comp p hneg
  have hpX : pderivX ((SmoothSphereFn.halfTurnLinear f).chart b) p =
      -pderivX (f.chart b) (halfTurn2 p) := by
    unfold pderivX; rw [hcomp.fderiv]; simp
  have hpY : pderivY ((SmoothSphereFn.halfTurnLinear f).chart b) p =
      -pderivY (f.chart b) (halfTurn2 p) := by
    unfold pderivY; rw [hcomp.fderiv]; simp
  simp only [killL_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.halfTurnLinear_chart,
    killChart, hpX, hpY]
  fin_cases j <;>
    (dsimp [killVecX, killVecY, halfTurn2, halfTurnKillSign]; ring)

lemma halfTurnLinear_sphereLap (f : SmoothSphereFn) :
    sphereLap (SmoothSphereFn.halfTurnLinear f) = SmoothSphereFn.halfTurnLinear (sphereLap f) := by
  simp only [sphereLap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [halfTurnLinear_killL j f, map_smul, halfTurnLinear_killL j (killL j f),
      smul_smul, ← sq, halfTurnKillSign_sq, one_smul]

lemma sphereIntegral_halfTurnLinear (f : SmoothSphereFn) :
    sphereIntegral (SmoothSphereFn.halfTurnLinear f) = sphereIntegral f := by
  unfold sphereIntegral
  refine Finset.sum_congr rfl fun b _ => ?_
  let G : Pt2 → ℝ := fun p => psiStereo2 p * f.chart b p * roundAreaWeight2 p
  have hnorm_neg : ∀ p : Pt2, normSq2 (halfTurn2 p) = normSq2 p := by
    intro ⟨x, y⟩; unfold normSq2 halfTurn2; dsimp; ring
  have hpsi_neg : ∀ p : Pt2, psiStereo2 (halfTurn2 p) = psiStereo2 p := by
    intro p; unfold psiStereo2; rw [hnorm_neg]
  have hw_neg : ∀ p : Pt2, roundAreaWeight2 (halfTurn2 p) = roundAreaWeight2 p := by
    intro p; unfold roundAreaWeight2; rw [hnorm_neg]
  have himg : halfTurn2 '' (Set.univ : Set Pt2) = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(-x, -y), by simp [halfTurn2]⟩
  have hinj : Set.InjOn halfTurn2 Set.univ := by
    intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [halfTurn2, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  have hfderiv : ∀ p ∈ (Set.univ : Set Pt2),
      HasFDerivWithinAt halfTurn2 (-ContinuousLinearMap.id ℝ Pt2) Set.univ p := by
    intro p _
    have h1 : HasFDerivAt (fun q : Pt2 => -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
    have h2 : HasFDerivAt (fun q : Pt2 => -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
    exact ((h1.prodMk h2).congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun ⟨dx, dy⟩ => by
      ext <;> simp).hasFDerivWithinAt
  have : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    MeasurableSet.univ (f := halfTurn2) (f' := fun _ => -ContinuousLinearMap.id ℝ Pt2)
    hfderiv hinj G
  rw [himg] at hjac
  have hdet : |LinearMap.det (-ContinuousLinearMap.id ℝ Pt2).toLinearMap| = 1 := by
    have hmat : (-ContinuousLinearMap.id ℝ Pt2) = mat2CLM (-1) 0 0 (-1) := by
      ext <;> simp [mat2CLM]
    rw [hmat, det_mat2CLM]; norm_num
  simp only [hdet, one_smul, MeasureTheory.Measure.restrict_univ] at hjac
  change (∫ p : Pt2, psiStereo2 p * (SmoothSphereFn.halfTurnLinear f).chart b p * roundAreaWeight2 p
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
    ∫ p : Pt2, G p ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
  rw [hjac]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp [G]
  rw [hpsi_neg p, hw_neg p]

/-! #### Recursive `SO(3)`-Invariant Sobolev Inner Products on `SmoothSphereFn` -/

/-- Recursive `SO(3)`-invariant Sobolev inner product on `SmoothSphereFn`:
`⟨f, g⟩_0 = ∫_{S²} f g dμ_γ` and `⟨f, g⟩_{s+1} = ⟨f, g⟩_s + ∑_{j=0}^2 ⟨L_j f, L_j g⟩_s`. -/
def sphereSobolevInner : ℕ → SmoothSphereFn → SmoothSphereFn → ℝ
  | 0, f, g => sphereIntegral (f * g)
  | s + 1, f, g =>
      sphereSobolevInner s f g + ∑ j : Fin 3, sphereSobolevInner s (killL j f) (killL j g)

lemma sphereSobolevInner_comm (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f g = sphereSobolevInner s g f := by
  induction s generalizing f g with
  | zero => simp [sphereSobolevInner, mul_comm]
  | succ s ih =>
    simp only [sphereSobolevInner, ih f g]
    congr 1; refine Finset.sum_congr rfl fun j _ => ih _ _

lemma sphereSobolevInner_add_left (s : ℕ) (f₁ f₂ g : SmoothSphereFn) :
    sphereSobolevInner s (f₁ + f₂) g =
      sphereSobolevInner s f₁ g + sphereSobolevInner s f₂ g := by
  induction s generalizing f₁ f₂ g with
  | zero =>
    simp only [sphereSobolevInner, add_mul]
    exact map_add sphereIntegralLM (f₁ * g) (f₂ * g)
  | succ s ih =>
    simp only [sphereSobolevInner, map_add, ih, Finset.sum_add_distrib]
    ring

lemma sphereSobolevInner_add_right (s : ℕ) (f g₁ g₂ : SmoothSphereFn) :
    sphereSobolevInner s f (g₁ + g₂) =
      sphereSobolevInner s f g₁ + sphereSobolevInner s f g₂ := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_add_left,
      sphereSobolevInner_comm s g₁ f, sphereSobolevInner_comm s g₂ f]

lemma sphereSobolevInner_smul_left (s : ℕ) (c : ℝ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (c • f) g = c * sphereSobolevInner s f g := by
  induction s generalizing f g with
  | zero =>
    have hsmul : (c • f) * g = c • (f * g) := by ext b p; simp [mul_assoc]
    simp only [sphereSobolevInner, hsmul]
    have hlin := sphereIntegralLM.map_smul c (f * g)
    simpa only [sphereIntegralLM_apply, smul_eq_mul] using hlin
  | succ s ih =>
    simp only [sphereSobolevInner, map_smul, ih, ← Finset.mul_sum]
    ring

lemma sphereSobolevInner_smul_right (s : ℕ) (c : ℝ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f (c • g) = c * sphereSobolevInner s f g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_smul_left, sphereSobolevInner_comm]

@[simp] lemma sphereSobolevInner_zero_left (s : ℕ) (g : SmoothSphereFn) :
    sphereSobolevInner s 0 g = 0 := by
  have h := sphereSobolevInner_smul_left s 0 0 g
  simpa using h

@[simp] lemma sphereSobolevInner_zero_right (s : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s f 0 = 0 := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_zero_left]

lemma sphereSobolevInner_neg_left (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (-f) g = -sphereSobolevInner s f g := by
  have h := sphereSobolevInner_smul_left s (-1) f g
  simpa using h

lemma sphereSobolevInner_neg_right (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s f (-g) = -sphereSobolevInner s f g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_neg_left, sphereSobolevInner_comm]

lemma sphereSobolevInner_sub_left (s : ℕ) (f₁ f₂ g : SmoothSphereFn) :
    sphereSobolevInner s (f₁ - f₂) g =
      sphereSobolevInner s f₁ g - sphereSobolevInner s f₂ g := by
  rw [sub_eq_add_neg, sphereSobolevInner_add_left, sphereSobolevInner_neg_left, sub_eq_add_neg]

lemma sphereSobolevInner_sub_right (s : ℕ) (f g₁ g₂ : SmoothSphereFn) :
    sphereSobolevInner s f (g₁ - g₂) =
      sphereSobolevInner s f g₁ - sphereSobolevInner s f g₂ := by
  rw [sub_eq_add_neg, sphereSobolevInner_add_right, sphereSobolevInner_neg_right, sub_eq_add_neg]

lemma sphereSobolevInner_self_nonneg (s : ℕ) (f : SmoothSphereFn) :
    0 ≤ sphereSobolevInner s f f := by
  induction s generalizing f with
  | zero =>
    exact sphereIntegral_nonneg fun b p => by
      simp only [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
  | succ s ih =>
    simp only [sphereSobolevInner]
    exact add_nonneg (ih f) (Finset.sum_nonneg fun j _ => ih (killL j f))

lemma sphereSobolevInner_mono {r s : ℕ} (hrs : r ≤ s) (f : SmoothSphereFn) :
    sphereSobolevInner r f f ≤ sphereSobolevInner s f f := by
  induction hrs with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [sphereSobolevInner, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun j _ => sphereSobolevInner_self_nonneg m (killL j f)

lemma sphereSobolevInner_killL_le_succ (s : ℕ) (j : Fin 3) (f : SmoothSphereFn) :
    sphereSobolevInner s (killL j f) (killL j f) ≤ sphereSobolevInner (s + 1) f f := by
  simp only [sphereSobolevInner]
  have h1 : sphereSobolevInner s (killL j f) (killL j f) ≤
      ∑ i : Fin 3, sphereSobolevInner s (killL i f) (killL i f) :=
    Finset.single_le_sum (fun i _ => sphereSobolevInner_self_nonneg s (killL i f))
      (Finset.mem_univ j)
  linarith [sphereSobolevInner_self_nonneg s f]

lemma sphereSobolevInner_self_eq_zero_iff (s : ℕ) (f : SmoothSphereFn) :
    sphereSobolevInner s f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hle := sphereSobolevInner_mono (Nat.zero_le s) f
    have hge := sphereSobolevInner_self_nonneg 0 f
    have hz : sphereIntegral (f * f) = 0 := by
      change sphereSobolevInner 0 f f = 0; linarith
    exact (sphereIntegral_mul_self_eq_zero_iff f).mp hz
  · rintro rfl
    exact sphereSobolevInner_zero_left s 0

lemma sphereSobolevInner_cauchy_schwarz (s : ℕ) (f g : SmoothSphereFn) :
    (sphereSobolevInner s f g) ^ 2 ≤
      sphereSobolevInner s f f * sphereSobolevInner s g g := by
  by_cases hg : sphereSobolevInner s g g = 0
  · have hg0 : g = 0 := (sphereSobolevInner_self_eq_zero_iff s g).mp hg
    subst hg0; simp
  · have hg_pos : 0 < sphereSobolevInner s g g :=
      lt_of_le_of_ne (sphereSobolevInner_self_nonneg s g) (Ne.symm hg)
    let t : ℝ := -(sphereSobolevInner s f g / sphereSobolevInner s g g)
    have hnn := sphereSobolevInner_self_nonneg s (f + t • g)
    rw [sphereSobolevInner_add_left, sphereSobolevInner_add_right, sphereSobolevInner_add_right,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        sphereSobolevInner_comm s g f] at hnn
    have hmul : 0 ≤ (sphereSobolevInner s g g) *
        (sphereSobolevInner s f f + t * sphereSobolevInner s f g +
         (t * sphereSobolevInner s f g + t * (t * sphereSobolevInner s g g))) :=
      mul_nonneg (le_of_lt hg_pos) hnn
    dsimp [t] at hmul
    have hrew :
        sphereSobolevInner s g g *
          (sphereSobolevInner s f f +
            -(sphereSobolevInner s f g / sphereSobolevInner s g g) * sphereSobolevInner s f g +
            (-(sphereSobolevInner s f g / sphereSobolevInner s g g) * sphereSobolevInner s f g +
              -(sphereSobolevInner s f g / sphereSobolevInner s g g) *
                (-(sphereSobolevInner s f g / sphereSobolevInner s g g) *
                  sphereSobolevInner s g g))) =
        sphereSobolevInner s f f * sphereSobolevInner s g g - (sphereSobolevInner s f g) ^ 2 := by
      field_simp [hg]; ring
    linarith

lemma sphereSobolevInner_halfTurnLinear (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (SmoothSphereFn.halfTurnLinear f) (SmoothSphereFn.halfTurnLinear g) =
      sphereSobolevInner s f g := by
  induction s generalizing f g with
  | zero =>
    change sphereIntegral ((SmoothSphereFn.halfTurnLinear f) * (SmoothSphereFn.halfTurnLinear g)) =
      sphereIntegral (f * g)
    have hmul : (SmoothSphereFn.halfTurnLinear f) * (SmoothSphereFn.halfTurnLinear g) =
        SmoothSphereFn.halfTurnLinear (f * g) := by
      ext b p; rfl
    rw [hmul, sphereIntegral_halfTurnLinear]
  | succ s ih =>
    simp only [sphereSobolevInner, ih f g]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [halfTurnLinear_killL j f, halfTurnLinear_killL j g,
        sphereSobolevInner_smul_left, sphereSobolevInner_smul_right,
        ih (killL j f) (killL j g), ← mul_assoc, ← sq, halfTurnKillSign_sq, one_mul]

/-- **All-Order `SO(3)` Skew-Symmetry**: Because `∑_{j=0}^2 L_j ⊗ L_j` is `SO(3)`-adjoint-invariant,
`⟨L_k f, g⟩_s = -⟨f, L_k g⟩_s` holds for every Sobolev order `s ∈ ℕ` and every `k ∈ Fin 3`. -/
theorem sphereSobolevInner_killL_skew (s : ℕ) (k : Fin 3) (f g : SmoothSphereFn) :
    sphereSobolevInner s (killL k f) g = -sphereSobolevInner s f (killL k g) := by
  induction s generalizing k f g with
  | zero => exact sphereIntegral_killL_mul k f g
  | succ s ih =>
    suffices hsum : sphereSobolevInner (s + 1) (killL k f) g +
        sphereSobolevInner (s + 1) f (killL k g) = 0 by linarith
    simp only [sphereSobolevInner, Fin.sum_univ_three]
    have hbase : sphereSobolevInner s (killL k f) g + sphereSobolevInner s f (killL k g) = 0 := by
      rw [ih k f g]; ring
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have c10f : killL 1 (killL 0 f) = killL 0 (killL 1 f) + killL 2 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 f); simp at e' ⊢; linarith
      have c10g : killL 1 (killL 0 g) = killL 0 (killL 1 g) + killL 2 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 g); simp at e' ⊢; linarith
      have c20f : killL 2 (killL 0 f) = killL 0 (killL 2 f) - killL 1 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 f); simp at e' ⊢; linarith
      have c20g : killL 2 (killL 0 g) = killL 0 (killL 2 g) - killL 1 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 g); simp at e' ⊢; linarith
      rw [c10f, c10g, c20f, c20g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 0 (killL 0 f) (killL 0 g),
        ih 0 (killL 1 f) (killL 1 g),
        ih 0 (killL 2 f) (killL 2 g)]
    · have c01f : killL 0 (killL 1 f) = killL 1 (killL 0 f) - killL 2 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 f); simp at e' ⊢; linarith
      have c01g : killL 0 (killL 1 g) = killL 1 (killL 0 g) - killL 2 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_01 g); simp at e' ⊢; linarith
      have c21f : killL 2 (killL 1 f) = killL 1 (killL 2 f) + killL 0 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 f); simp at e' ⊢; linarith
      have c21g : killL 2 (killL 1 g) = killL 1 (killL 2 g) + killL 0 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 g); simp at e' ⊢; linarith
      rw [c01f, c01g, c21f, c21g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 1 (killL 0 f) (killL 0 g),
        ih 1 (killL 1 f) (killL 1 g),
        ih 1 (killL 2 f) (killL 2 g)]
    · have c02f : killL 0 (killL 2 f) = killL 2 (killL 0 f) + killL 1 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 f); simp at e' ⊢; linarith
      have c02g : killL 0 (killL 2 g) = killL 2 (killL 0 g) + killL 1 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_20 g); simp at e' ⊢; linarith
      have c12f : killL 1 (killL 2 f) = killL 2 (killL 1 f) - killL 0 f := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 f); simp at e' ⊢; linarith
      have c12g : killL 1 (killL 2 g) = killL 2 (killL 1 g) - killL 0 g := by
        ext b p; have e' := congrArg (fun u => u.chart b p) (killL_comm_12 g); simp at e' ⊢; linarith
      rw [c02f, c02g, c12f, c12g]
      simp only [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_sub_left, sphereSobolevInner_sub_right]
      linarith [hbase,
        ih 2 (killL 0 f) (killL 0 g),
        ih 2 (killL 1 f) (killL 1 g),
        ih 2 (killL 2 f) (killL 2 g)]

/-- **Exact Sobolev Shift Identity `⟨f, g⟩_{s+1} = ⟨f, (1 - Δ_γ) g⟩_s = ⟨(1 - Δ_γ) f, g⟩_s`**. -/
lemma sphereSobolevInner_succ_eq_right (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner (s + 1) f g = sphereSobolevInner s f (g - sphereLap g) := by
  simp only [sphereSobolevInner, sphereSobolevInner_sub_right, sphereLap_apply,
    Fin.sum_univ_three, sphereSobolevInner_add_right]
  rw [sphereSobolevInner_killL_skew s 0 f (killL 0 g),
      sphereSobolevInner_killL_skew s 1 f (killL 1 g),
      sphereSobolevInner_killL_skew s 2 f (killL 2 g)]
  ring

lemma sphereSobolevInner_succ_eq_left (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner (s + 1) f g = sphereSobolevInner s (f - sphereLap f) g := by
  rw [sphereSobolevInner_comm, sphereSobolevInner_succ_eq_right, sphereSobolevInner_comm]

/-- **Exact Elliptic Shift Isometry**:
`⟨(1 - Δ_γ) f, (1 - Δ_γ) g⟩_s = ⟨f, g⟩_{s+2}` for every `s ∈ ℕ` and all `f, g ∈ SmoothSphereFn`. -/
theorem sphereSobolevInner_oneSubLap_isometry (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (f - sphereLap f) (g - sphereLap g) =
      sphereSobolevInner (s + 2) f g := by
  rw [← sphereSobolevInner_succ_eq_left s f (g - sphereLap g),
      ← sphereSobolevInner_succ_eq_right (s + 1) f g]

/-- **Log-Convex Sobolev Interpolation Inequality**:
`⟨f, f⟩_{s+1}² ≤ ⟨f, f⟩_s * ⟨f, f⟩_{s+2}` for every `s ∈ ℕ` and `f ∈ SmoothSphereFn`. -/
theorem sphereSobolevInner_interp (s : ℕ) (f : SmoothSphereFn) :
    (sphereSobolevInner (s + 1) f f) ^ 2 ≤
      sphereSobolevInner s f f * sphereSobolevInner (s + 2) f f := by
  rw [sphereSobolevInner_succ_eq_right s f f,
      ← sphereSobolevInner_oneSubLap_isometry s f f]
  exact sphereSobolevInner_cauchy_schwarz s f (f - sphereLap f)

end TruthMines.SubextremalKerrHorizonGluing
