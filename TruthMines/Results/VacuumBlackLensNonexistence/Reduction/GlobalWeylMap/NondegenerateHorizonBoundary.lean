module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.NondegenerateHorizonSetup
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.AxisBoundary
public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Nondegenerate Horizon Boundary Package (`0 < S.κ`)

Constructs the raw Weyl boundary data along a nondegenerate Killing horizon (`0 < S.κ`):
1. Smooth collar section `σ_ρ(ρ, s) = S.sliceCollar.map (hcMk ρ (γ s))` and folded section
   `σ_col(r, s) = σ_ρ(r², s)` with horizon-orthogonality `g(K_H, ∂_s σ_ρ)(0, s) = 0` via
   `S.horizon.tangent_iff_normal`, smooth pullback metric entries, and `π`-rotation parity.
2. Local open-horizon chart around every `s₀ ∈ (0, L_H)`: Hadamard factorization in `ρ = r²`,
   smooth `IsPosDef2` Schur metric `q_H` with `q_H(0, s) = diag(2 μ(γ s) / κ, 1)`, smooth
   harmonic conjugate `x_ext` with `∂_s x_ext(0, s) = 2 τ κ √(det λ(0, s)) ≠ 0`, and
   `WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] (x_ext (0, s))`.
3. Unified nondegenerate horizon-pole chart (`s = 0` with `c1.vL_hor`, `u = L_H - s = 0` with
   `c1.vR_hor`): double Hadamard factorization in `(r, u)`, 2-reflection Schur metric `q_pole`
   with `q_pole(0, 0) = diag(2 μ / κ, 1)`, `quadrant_hodgeStar_extend` and `quadrant_halfDisk_surj`
   yielding `gramRaw raw (0, x_pole) = S.killingGram (S.horizonEmb (γ_p 0))`, opposite axis-germ
   signs along the horizon vs axis boundary, and non-corner adjacent axis points.
4. Global patching across `[0, L_H]` via `xH s := limUnder (𝓝[>] 0) (fun r => (orbitMapRaw raw (σ_col (r, s))).2)`
   producing `nondegenerate_horizon_boundary_data`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Matrix Topology
open Set Filter Topology Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Bridges
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

noncomputable section

private lemma contMDiff_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, Vec3) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℝ × Vec3) ∞ (fun x => hcMk (f x) (g x)) := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma contMDiffAt_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H} {x : X}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt I 𝓘(ℝ, Vec3) ∞ g x) :
    ContMDiffAt I 𝓘(ℝ, ℝ × Vec3) ∞ (fun y => hcMk (f y) (g y)) x := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma contMDiffOn_hcMk {S : SmoothVacuumBlackHoleExterior}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {I : ModelWithCorners ℝ E E} {f : X → ℝ} {g : X → S.H} {s : Set X}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f s) (hg : ContMDiffOn I 𝓘(ℝ, Vec3) ∞ g s) :
    ContMDiffOn I 𝓘(ℝ, ℝ × Vec3) ∞ (fun y => hcMk (f y) (g y)) s := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma mdifferentiableAt_hcMk {S : SmoothVacuumBlackHoleExterior}
    {f : ℝ → ℝ} {g : ℝ → S.H} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s => hcMk (f s) (g s)) t := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private lemma mfderiv_hcMk {S : SmoothVacuumBlackHoleExterior}
    {f : ℝ → ℝ} {g : ℝ → S.H} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t) (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s => hcMk (f s) (g s)) t v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) g t v) := by
  have h := DFunLike.congr_fun
    (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Vec3)) hf hg) v
  rw [modelWithCornersSelf_prod]
  exact h

private lemma hasDerivAt_pair_left (t c : ℝ) :
    HasDerivAt (fun u : ℝ => (u, c)) (planeBasis 0) t :=
  ((hasFDerivAt_id t).prodMk (hasFDerivAt_const c t)).hasDerivAt.congr_deriv
    (by ext <;> simp [planeBasis])

private lemma hasDerivAt_pair_right (c t : ℝ) :
    HasDerivAt (fun u : ℝ => (c, u)) (planeBasis 1) t :=
  ((hasFDerivAt_const c t).prodMk (hasFDerivAt_id t)).hasDerivAt.congr_deriv
    (by ext <;> simp [planeBasis])

private lemma continuousAt_pair_left (t c : ℝ) :
    ContinuousAt (fun r : ℝ => (r, c)) t :=
  continuousAt_id.prodMk continuousAt_const

private lemma continuousAt_pair_right (c t : ℝ) :
    ContinuousAt (fun s : ℝ => (c, s)) t :=
  continuousAt_const.prodMk continuousAt_id

private lemma contDiffAt_pair_left (t c : ℝ) :
    ContDiffAt ℝ ∞ (fun r : ℝ => (r, c)) t :=
  (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma contDiffAt_pair_right (c t : ℝ) :
    ContDiffAt ℝ ∞ (fun s : ℝ => (c, s)) t :=
  (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma fin2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin32_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma vec2_0 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private lemma diag_mul_mul_diag_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (d : m → ℝ) (A : Matrix m n ℝ) (e : n → ℝ) (i : m) (j : n) :
    (Matrix.diagonal d * A * Matrix.diagonal e) i j = d i * A i j * e j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma diag_fin3_sq_one {d : Fin 3 → ℝ}
    (h0 : d 0 * d 0 = 1) (h1 : d 1 * d 1 = 1) (h2 : d 2 * d 2 = 1) :
    Matrix.diagonal d * Matrix.diagonal d = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

private lemma contDiffOn_adjugate_fin3 {A : Plane → Mat} {S : Set Plane}
    (hA : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => A u i j) S) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun u => Matrix.adjugate (A u) i j) S := by
  match i, j with
  | 0, 0 =>
    have hfn : (fun u => Matrix.adjugate (A u) 0 0) = fun u => A u 1 1 * A u 2 2 - A u 1 2 * A u 2 1 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 1 1).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 1))
  | 0, 1 =>
    have hfn : (fun u => Matrix.adjugate (A u) 0 1) = fun u => -(A u 0 1 * A u 2 2) + A u 0 2 * A u 2 1 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact (((hA 0 1).mul (hA 2 2)).neg).add ((hA 0 2).mul (hA 2 1))
  | 0, 2 =>
    have hfn : (fun u => Matrix.adjugate (A u) 0 2) = fun u => A u 0 1 * A u 1 2 - A u 0 2 * A u 1 1 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 0 1).mul (hA 1 2)).sub ((hA 0 2).mul (hA 1 1))
  | 1, 0 =>
    have hfn : (fun u => Matrix.adjugate (A u) 1 0) = fun u => -(A u 1 0 * A u 2 2) + A u 1 2 * A u 2 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact (((hA 1 0).mul (hA 2 2)).neg).add ((hA 1 2).mul (hA 2 0))
  | 1, 1 =>
    have hfn : (fun u => Matrix.adjugate (A u) 1 1) = fun u => A u 0 0 * A u 2 2 - A u 0 2 * A u 2 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 0 0).mul (hA 2 2)).sub ((hA 0 2).mul (hA 2 0))
  | 1, 2 =>
    have hfn : (fun u => Matrix.adjugate (A u) 1 2) = fun u => -(A u 0 0 * A u 1 2) + A u 0 2 * A u 1 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact (((hA 0 0).mul (hA 1 2)).neg).add ((hA 0 2).mul (hA 1 0))
  | 2, 0 =>
    have hfn : (fun u => Matrix.adjugate (A u) 2 0) = fun u => A u 1 0 * A u 2 1 - A u 1 1 * A u 2 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 1 0).mul (hA 2 1)).sub ((hA 1 1).mul (hA 2 0))
  | 2, 1 =>
    have hfn : (fun u => Matrix.adjugate (A u) 2 1) = fun u => -(A u 0 0 * A u 2 1) + A u 0 1 * A u 2 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact (((hA 0 0).mul (hA 2 1)).neg).add ((hA 0 1).mul (hA 2 0))
  | 2, 2 =>
    have hfn : (fun u => Matrix.adjugate (A u) 2 2) = fun u => A u 0 0 * A u 1 1 - A u 0 1 * A u 1 0 := by
      funext u; simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

/-- Full-box `C^∞` Hadamard division in `p.1` on `Ioo (-δ) δ ×ˢ Ioo a b` without halving the box. -/
private lemma hadamard_div_fst_full {H : Plane → ℝ} {δ a b : ℝ} (hδ : 0 < δ)
    (hH : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo a b))
    (h0 : ∀ z ∈ Ioo a b, H (0, z) = 0) :
    ∃ G : Plane → ℝ, ContDiffOn ℝ ∞ G (Ioo (-δ) δ ×ˢ Ioo a b) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo a b, H p = p.1 * G p) := by
  let Q : Set Plane := Ioo (-δ) δ ×ˢ Ioo a b
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  let G : Plane → ℝ := fun p => ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 H (t * p.1, p.2)
  have hP0_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 0 H) Q := fun p hp =>
    (((hH.contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hG_eq : ∀ p ∈ Q, H p = p.1 * G p := by
    intro p hp
    have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t * p.1, p.2) ∈ Q := fun t ht => by
      refine ⟨?_, hp.2⟩
      have habs : |t * p.1| < δ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg p.1) ht.2) (abs_lt.mpr hp.1)
      exact abs_lt.mp habs
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => H (s * p.1, p.2)) (p.1 * WeylMap.partialP 0 H (t * p.1, p.2)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hHd : HasFDerivAt H (fderiv ℝ H (t * p.1, p.2)) (t * p.1, p.2) :=
        ((hH.contDiffAt (hQ_open.mem_nhds (hline_mem t ht))).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s * p.1, p.2)) (p.1 • planeBasis 0) t :=
        ((((hasDerivAt_id t).mul_const p.1).hasFDerivAt).prodMk
          (hasFDerivAt_const p.2 t)).hasDerivAt.congr_deriv
          (by ext <;> simp [planeBasis, smul_eq_mul])
      have hcomp := hHd.comp_hasDerivAt t hline
      rw [map_smul, smul_eq_mul] at hcomp
      exact hcomp
    have hcont : ContinuousOn (fun t => p.1 * WeylMap.partialP 0 H (t * p.1, p.2)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hP0_sm.continuousOn.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn hline_mem)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul] at hint
    have h0z : H (0, p.2) = 0 := h0 p.2 hp.2
    simp only [one_mul, zero_mul, h0z, sub_zero] at hint
    exact hint.symm
  refine ⟨G, fun p hp => ?_, hG_eq⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hp1 : p.1 = 0
  · let r : ℝ := min δ (min (p.2 - a) (b - p.2))
    have hr : 0 < r := lt_min hδ (lt_min (sub_pos.mpr hp.2.1) (sub_pos.mpr hp.2.2))
    have hsub : Ioo (-r) r ×ˢ Ioo (p.2 - r) (p.2 + r) ⊆ Q := fun q hq =>
      ⟨⟨by linarith [hq.1.1, min_le_left δ (min (p.2 - a) (b - p.2))],
        by linarith [hq.1.2, min_le_left δ (min (p.2 - a) (b - p.2))]⟩,
       ⟨by linarith [hq.2.1, (min_le_right δ _).trans (min_le_left (p.2 - a) (b - p.2))],
        by linarith [hq.2.2, (min_le_right δ _).trans (min_le_right (p.2 - a) (b - p.2))]⟩⟩
    have hsm := (hadamard_div_fst_smooth hr (z₀ := p.2) (hH.mono hsub)
      (fun z hz => h0 z (hsub (show ((0 : ℝ), z) ∈ Ioo (-r) r ×ˢ Ioo (p.2 - r) (p.2 + r) from
        ⟨⟨by linarith, hr⟩, hz⟩)).2)).1
    have hp_mem : p ∈ Ioo (-(r / 2)) (r / 2) ×ˢ Ioo (p.2 - r / 2) (p.2 + r / 2) := by
      refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      rw [hp1]; exact ⟨by linarith, half_pos hr⟩
    exact hsm.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_mem)
  · have hopen : IsOpen (Q ∩ {w : Plane | w.1 ≠ 0}) :=
      hQ_open.inter (isOpen_ne.preimage continuous_fst)
    have hdiv : ContDiffAt ℝ ∞ (fun w : Plane => H w / w.1) p :=
      (hH.contDiffAt (hQ_open.mem_nhds hp)).div contDiffAt_fst hp1
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hp, hp1⟩] with w hw
    rw [hG_eq w hw.1, mul_div_cancel_left₀ _ hw.2]

/-- Full-box `C^∞` Hadamard division in `p.2` on `Ioo a b ×ˢ Ioo (-δ) δ` without halving the box. -/
private lemma hadamard_div_snd_full {H : Plane → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (hH : ContDiffOn ℝ ∞ H (Ioo a b ×ˢ Ioo (-δ) δ))
    (h0 : ∀ r ∈ Ioo a b, H (r, 0) = 0) :
    ∃ G : Plane → ℝ, ContDiffOn ℝ ∞ G (Ioo a b ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ Ioo a b ×ˢ Ioo (-δ) δ, H p = p.2 * G p) := by
  let sw : Plane → Plane := fun p => (p.2, p.1)
  have hsw_sm : ContDiff ℝ ∞ sw := contDiff_snd.prodMk contDiff_fst
  have hmaps1 : MapsTo sw (Ioo (-δ) δ ×ˢ Ioo a b) (Ioo a b ×ˢ Ioo (-δ) δ) := fun p hp => ⟨hp.2, hp.1⟩
  have hmaps2 : MapsTo sw (Ioo a b ×ˢ Ioo (-δ) δ) (Ioo (-δ) δ ×ˢ Ioo a b) := fun p hp => ⟨hp.2, hp.1⟩
  obtain ⟨G₁, hG₁_sm, hG₁_eq⟩ := hadamard_div_fst_full hδ (hH.comp hsw_sm.contDiffOn hmaps1)
    (fun z hz => h0 z hz)
  refine ⟨G₁ ∘ sw, hG₁_sm.comp hsw_sm.contDiffOn hmaps2, fun p hp => ?_⟩
  simpa [sw] using hG₁_eq (sw p) (hmaps2 hp)

/-! ## 1. Matrix Parity, Schur Cancellation, and Double-Hadamard Helpers -/

private lemma matrix_inv_conj_involution {n : Type*} [Fintype n] [DecidableEq n]
    {A D : Matrix n n ℝ} (hD : D * D = 1) (hA : A.det ≠ 0) :
    (D * A * D)⁻¹ = D * A⁻¹ * D := by
  have hD_det : D.det ≠ 0 := by
    intro h0
    have h1 : (D * D).det = 1 := by rw [hD, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hprod : (D * A * D) * (D * A⁻¹ * D) = 1 := by
    calc (D * A * D) * (D * A⁻¹ * D)
        = D * A * (D * D) * A⁻¹ * D := by simp only [Matrix.mul_assoc]
      _ = D * (A * A⁻¹) * D := by rw [hD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D * D := by rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
      _ = 1 := hD
  exact Matrix.inv_eq_right_inv hprod

private lemma schur_cancel_diag {Gt : Mat} {Pt : Matrix (Fin 3) (Fin 2) ℝ} {D : Mat}
    (hGt : Gt.det ≠ 0) (hD_sym : Dᵀ = D) (hD_det : D.det ≠ 0) :
    (D * Pt)ᵀ * (D * Gt * D)⁻¹ * (D * Pt) = Ptᵀ * Gt⁻¹ * Pt := by
  have hinv : (D * Gt * D)⁻¹ = D⁻¹ * Gt⁻¹ * D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (D * Gt * D) * (D⁻¹ * Gt⁻¹ * D⁻¹)
        = D * Gt * (D * D⁻¹) * Gt⁻¹ * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D * (Gt * Gt⁻¹) * D⁻¹ := by
          rw [Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = D * D⁻¹ := by
          rw [Matrix.mul_nonsing_inv Gt (isUnit_iff_ne_zero.mpr hGt), Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
  rw [Matrix.transpose_mul, hD_sym, hinv]
  calc Ptᵀ * D * (D⁻¹ * Gt⁻¹ * D⁻¹) * (D * Pt)
      = Ptᵀ * (D * D⁻¹) * Gt⁻¹ * (D⁻¹ * D) * Pt := by simp only [Matrix.mul_assoc]
    _ = Ptᵀ * Gt⁻¹ * Pt := by
        rw [Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det),
          Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD_det),
          Matrix.mul_one, Matrix.mul_one]

private lemma schur_basis_change {G : Mat} {P : Matrix (Fin 3) (Fin 2) ℝ} {M : Mat}
    (hG : G.det ≠ 0) (hM : M.det ≠ 0) :
    (Mᵀ * P)ᵀ * (Mᵀ * G * M)⁻¹ * (Mᵀ * P) = Pᵀ * G⁻¹ * P := by
  have hMt_det : (Mᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact hM
  have hinv : (Mᵀ * G * M)⁻¹ = M⁻¹ * G⁻¹ * (Mᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (Mᵀ * G * M) * (M⁻¹ * G⁻¹ * (Mᵀ)⁻¹)
        = Mᵀ * G * (M * M⁻¹) * G⁻¹ * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (G * G⁻¹) * (Mᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Mᵀ * (Mᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Mᵀ (isUnit_iff_ne_zero.mpr hMt_det)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinv]
  calc Pᵀ * M * (M⁻¹ * G⁻¹ * (Mᵀ)⁻¹) * (Mᵀ * P)
      = Pᵀ * (M * M⁻¹) * G⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * P := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * G⁻¹ * P := by
        rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
          Matrix.nonsing_inv_mul Mᵀ (isUnit_iff_ne_zero.mpr hMt_det),
          Matrix.mul_one, Matrix.mul_one]

private lemma killingGram_regular_of_det_neg {S : SmoothVacuumBlackHoleExterior} {p : S.M}
    (hp : p ∈ S.exterior) (hdet : (S.killingGram p).det < 0) :
    p ∈ regularExterior S := by
  refine ⟨hp, fun c hc => ?_⟩
  let v : Vec := ![0, c 0, c 1]
  have hker : S.killingGram p *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_add, Pi.zero_apply, killingGram_apply]
    have h1 : S.g.form p (killingVec S i p) (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) = 0 := by
      rw [hc, map_zero]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    change S.g.form p (killingVec S i p) (S.Φ₁ p) * c 0 +
      S.g.form p (killingVec S i p) (S.Φ₂ p) * c 1 = 0
    linarith
  have hv0 : v = 0 := by
    have h := congrArg ((S.killingGram p)⁻¹ *ᵥ ·) hker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  ext k; fin_cases k
  · exact congrFun hv0 1
  · exact congrFun hv0 2

private lemma hadamard_div_fst_parity_snd {H : Plane → ℝ} {δ σ : ℝ} (hδ : 0 < δ)
    (hH_sm : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo (-δ) δ))
    (hH_zero : ∀ z ∈ Ioo (-δ) δ, H (0, z) = 0)
    (hH_par : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H (p.1, -p.2) = σ * H p) :
    ∃ G : Plane → ℝ, ContDiffOn ℝ ∞ G (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H p = p.1 * G p) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, G (p.1, -p.2) = σ * G p) := by
  obtain ⟨G, hG_sm, hG_eq⟩ := hadamard_div_fst_full hδ hH_sm hH_zero
  refine ⟨G, hG_sm, hG_eq, fun p hp => ?_⟩
  have hQ_open : IsOpen (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) := isOpen_Ioo.prod isOpen_Ioo
  by_cases hr : p.1 = 0
  · -- Extend by continuity from `r ≠ 0` to `r = 0`
    have h1 : Tendsto (fun r : ℝ => G (r, -p.2)) (𝓝[≠] (0 : ℝ)) (𝓝 (G (0, -p.2))) := by
      have hp' : (0, -p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
        ⟨⟨by linarith, hδ⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
      have hc : ContinuousAt (fun r : ℝ => G (r, -p.2)) 0 :=
        ContinuousAt.comp (g := G) (f := fun r : ℝ => (r, -p.2))
          (hG_sm.continuousOn.continuousAt (hQ_open.mem_nhds hp')) (continuousAt_pair_left 0 (-p.2))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => σ * G (r, p.2)) (𝓝[≠] (0 : ℝ)) (𝓝 (σ * G (0, p.2))) := by
      have hp' : (0, p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := ⟨⟨by linarith, hδ⟩, hp.2⟩
      have hc : ContinuousAt (fun r : ℝ => G (r, p.2)) 0 :=
        ContinuousAt.comp (g := G) (f := fun r : ℝ => (r, p.2))
          (hG_sm.continuousOn.continuousAt (hQ_open.mem_nhds hp')) (continuousAt_pair_left 0 p.2)
      exact (hc.tendsto.const_mul σ).mono_left nhdsWithin_le_nhds
    have hev : (fun r : ℝ => G (r, -p.2)) =ᶠ[𝓝[≠] (0 : ℝ)] fun r => σ * G (r, p.2) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩)),
        self_mem_nhdsWithin] with r hr_oo (hr_ne : r ≠ 0)
      have hrm : (r, -p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
        ⟨hr_oo, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
      have hrp : (r, p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := ⟨hr_oo, hp.2⟩
      have hmul : r * G (r, -p.2) = r * (σ * G (r, p.2)) := by
        calc r * G (r, -p.2) = H (r, -p.2) := (hG_eq (r, -p.2) hrm).symm
          _ = σ * H (r, p.2) := hH_par (r, p.2) hrp
          _ = σ * (r * G (r, p.2)) := by rw [hG_eq (r, p.2) hrp]
          _ = r * (σ * G (r, p.2)) := by ring
      exact mul_left_cancel₀ hr_ne hmul
    have hEq := tendsto_nhds_unique h1 (h2.congr' hev.symm)
    rw [show p = (0, p.2) from Prod.ext hr rfl]; exact hEq
  · have hpm : (p.1, -p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
      ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    have hmul : p.1 * G (p.1, -p.2) = p.1 * (σ * G p) := by
      calc p.1 * G (p.1, -p.2) = H (p.1, -p.2) := (hG_eq (p.1, -p.2) hpm).symm
        _ = σ * H p := hH_par p hp
        _ = σ * (p.1 * G p) := by rw [hG_eq p hp]
        _ = p.1 * (σ * G p) := by ring
    exact mul_left_cancel₀ hr hmul

private lemma hadamard_div_snd_parity {H : Plane → ℝ} {δ σ : ℝ} (hδ : 0 < δ)
    (hH_sm : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo (-δ) δ))
    (hH_zero : ∀ r ∈ Ioo (-δ) δ, H (r, 0) = 0)
    (hH_par : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H (p.1, -p.2) = σ * H p) :
    ∃ G : Plane → ℝ, ContDiffOn ℝ ∞ G (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H p = p.2 * G p) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, G (p.1, -p.2) = -σ * G p) := by
  obtain ⟨G, hG_sm, hG_eq⟩ := hadamard_div_snd_full hδ hH_sm hH_zero
  refine ⟨G, hG_sm, hG_eq, fun p hp => ?_⟩
  have hQ_open : IsOpen (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) := isOpen_Ioo.prod isOpen_Ioo
  by_cases hs : p.2 = 0
  · have h1 : Tendsto (fun s : ℝ => G (p.1, -s)) (𝓝[≠] (0 : ℝ)) (𝓝 (G (p.1, 0))) := by
      have hp' : (p.1, 0) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := ⟨hp.1, ⟨by linarith, hδ⟩⟩
      have hneg : ContinuousAt (fun s : ℝ => (p.1, -s)) 0 :=
        continuousAt_const.prodMk continuousAt_id.neg
      have hc : ContinuousAt (fun s : ℝ => G (p.1, -s)) 0 :=
        ContinuousAt.comp (g := G) (f := fun s : ℝ => (p.1, -s))
          (by simpa [neg_zero] using hG_sm.continuousOn.continuousAt (hQ_open.mem_nhds hp')) hneg
      simpa [neg_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => -σ * G (p.1, s)) (𝓝[≠] (0 : ℝ)) (𝓝 (-σ * G (p.1, 0))) := by
      have hp' : (p.1, 0) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := ⟨hp.1, ⟨by linarith, hδ⟩⟩
      have hc : ContinuousAt (fun s : ℝ => G (p.1, s)) 0 :=
        (hG_sm.continuousOn.continuousAt (hQ_open.mem_nhds hp')).comp (continuousAt_pair_right p.1 0)
      exact (hc.tendsto.const_mul (-σ)).mono_left nhdsWithin_le_nhds
    have hev : (fun s : ℝ => G (p.1, -s)) =ᶠ[𝓝[≠] (0 : ℝ)] fun s => -σ * G (p.1, s) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩)),
        self_mem_nhdsWithin] with s hs_oo (hs_ne : s ≠ 0)
      have hsm : (p.1, -s) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
        ⟨hp.1, ⟨by linarith [hs_oo.2], by linarith [hs_oo.1]⟩⟩
      have hsp : (p.1, s) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := ⟨hp.1, hs_oo⟩
      have hmul : (-s) * G (p.1, -s) = (-s) * (-σ * G (p.1, s)) := by
        calc (-s) * G (p.1, -s) = H (p.1, -s) := (hG_eq (p.1, -s) hsm).symm
          _ = σ * H (p.1, s) := hH_par (p.1, s) hsp
          _ = σ * (s * G (p.1, s)) := by rw [hG_eq (p.1, s) hsp]
          _ = (-s) * (-σ * G (p.1, s)) := by ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr hs_ne) hmul
    have hEq := tendsto_nhds_unique h1 (h2.congr' hev.symm)
    rw [show p = (p.1, 0) from Prod.ext rfl hs, neg_zero]; exact hEq
  · have hpm : (p.1, -p.2) ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
      ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    have hmul : (-p.2) * G (p.1, -p.2) = (-p.2) * (-σ * G p) := by
      calc (-p.2) * G (p.1, -p.2) = H (p.1, -p.2) := (hG_eq (p.1, -p.2) hpm).symm
        _ = σ * H p := hH_par p hp
        _ = σ * (p.2 * G p) := by rw [hG_eq p hp]
        _ = (-p.2) * (-σ * G p) := by ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hs) hmul

private lemma hadamard_div_snd_sq_even {H : Plane → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hH_sm : ContDiffOn ℝ ∞ H (Ioo (-δ) δ ×ˢ Ioo (-δ) δ))
    (hH_zero : ∀ r ∈ Ioo (-δ) δ, H (r, 0) = 0)
    (hH_even : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H (p.1, -p.2) = H p) :
    ∃ G : Plane → ℝ, ContDiffOn ℝ ∞ G (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, H p = p.2 ^ 2 * G p) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, G (p.1, -p.2) = G p) := by
  obtain ⟨G₁, hG₁_sm, hG₁_eq, hG₁_odd⟩ := hadamard_div_snd_parity (σ := 1) hδ hH_sm hH_zero
    (fun p hp => by rw [one_mul]; exact hH_even p hp)
  have hG₁_zero : ∀ r ∈ Ioo (-δ) δ, G₁ (r, 0) = 0 := fun r hr => by
    have h := hG₁_odd (r, 0) ⟨hr, ⟨by linarith, hδ⟩⟩
    rw [neg_zero, neg_one_mul] at h; linarith
  obtain ⟨G, hG_sm, hG_eq, hG_even⟩ := hadamard_div_snd_parity (σ := -1) hδ hG₁_sm hG₁_zero
    (fun p hp => by simpa using hG₁_odd p hp)
  refine ⟨G, hG_sm, fun p hp => ?_, fun p hp => by simpa using hG_even p hp⟩
  rw [hG₁_eq p hp, hG_eq p hp]; ring

/-! ## 2. Smooth Collar Section `σ_ρ(ρ, s)` and Folded Section `σ_col(r, s) = σ_ρ(r², s)` -/

/-- Collar section `(ρ, s) ↦ S.sliceCollar.map (hcMk ρ (γ_c s))` along a horizon meridian curve `γ_c`. -/
def collarSecRho (S : SmoothVacuumBlackHoleExterior) (γ_c : ℝ → S.H) : Plane → S.M :=
  fun u => S.sliceCollar.map (hcMk u.1 (γ_c u.2))

/-- Folded collar section `(r, s) ↦ S.sliceCollar.map (hcMk (r ^ 2) (γ_c s))`. -/
def collarSecSq (S : SmoothVacuumBlackHoleExterior) (γ_c : ℝ → S.H) : Plane → S.M :=
  fun u => collarSecRho S γ_c (u.1 ^ 2, u.2)

private lemma collarSecRho_smooth (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {c d : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo c d)) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (collarSecRho S γ_c) (Set.univ ×ˢ Ioo c d) := by
  intro u hu
  have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × Vec3) ∞ (fun v : Plane => hcMk v.1 (γ_c v.2)) u :=
    contMDiffAt_hcMk contDiff_fst.contMDiff.contMDiffAt
      ((hγ.contMDiffAt (isOpen_Ioo.mem_nhds hu.2)).comp u contDiff_snd.contMDiff.contMDiffAt)
  exact ((S.sliceCollar.embedded.contMDiff _).comp u h1).contMDiffWithinAt

private lemma collarSecSq_smooth (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {c d : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo c d)) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (collarSecSq S γ_c) (Set.univ ×ˢ Ioo c d) := by
  have hsq : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun u : Plane => (u.1 ^ 2, u.2)) :=
    ((contDiff_fst.pow 2).prodMk contDiff_snd).contMDiff
  exact (collarSecRho_smooth S hγ).comp hsq.contMDiffOn (fun u hu => ⟨trivial, hu.2⟩)

private lemma collarSecSq_derivs (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {c d : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo c d))
    {r s : ℝ} (hs : s ∈ Ioo c d) :
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecSq S γ_c) (r, s) (planeBasis 0) =
      (2 * r) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (r ^ 2, s) (planeBasis 0) ∧
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecSq S γ_c) (r, s) (planeBasis 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (r ^ 2, s) (planeBasis 1) := by
  let sq : Plane → Plane := fun u => (u.1 ^ 2, u.2)
  have hsq_fd : HasFDerivAt sq
      (((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, s) := by
    have h1 : HasFDerivAt (fun u : Plane => u.1 ^ 2) ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, s) := by
      have hmul : HasFDerivAt (fun u : Plane => u.1 * u.1)
          (r • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, s) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, s))).fun_mul
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, s)))
      have hfn : (fun u : Plane => u.1 ^ 2) = fun u : Plane => u.1 * u.1 := by funext u; ring
      have hlin : r • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        rw [← add_smul, two_mul]
      rw [hfn, ← hlin]; exact hmul
    exact h1.prodMk hasFDerivAt_snd
  have hρ_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (r ^ 2, s) :=
    ((collarSecRho_smooth S hγ).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hs⟩)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (r, s) hρ_diff hsq_fd.differentiableAt.mdifferentiableAt
  have hsq_mf : ∀ w : Plane, mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) sq (r, s) w = (2 * r * w.1, w.2) := fun w => by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ sq (r, s) w = (2 * r * w.1, w.2)
    rw [hsq_fd.fderiv]; simp [smul_eq_mul]
  constructor
  · have h := DFunLike.congr_fun hcomp (planeBasis 0)
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecSq S γ_c) (r, s) (planeBasis 0) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (r ^ 2, s)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) sq (r, s) (planeBasis 0)) at h
    rw [hsq_mf (planeBasis 0)] at h
    have hpb : ((2 * r * (planeBasis 0).1, (planeBasis 0).2) : Plane) = (2 * r) • planeBasis 0 := by
      ext <;> simp [planeBasis]
    rw [hpb, map_smul] at h; exact h
  · have h := DFunLike.congr_fun hcomp (planeBasis 1)
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecSq S γ_c) (r, s) (planeBasis 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (r ^ 2, s)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) sq (r, s) (planeBasis 1)) at h
    rw [hsq_mf (planeBasis 1)] at h
    have hpb : ((2 * r * (planeBasis 1).1, (planeBasis 1).2) : Plane) = planeBasis 1 := by
      ext <;> simp [planeBasis]
    rw [hpb] at h; exact h

private lemma collarSecRho_deriv_at_zero (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {c d : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo c d))
    {s : ℝ} (hs : s ∈ Ioo c d) :
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (0, s) (planeBasis 0) : Coord5) =
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (γ_c s)) (1, 0) : Coord5) ∧
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (0, s) (planeBasis 1) : Coord5) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_c) s (1 : ℝ) : Coord5) := by
  have hρ_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (0, s) :=
    ((collarSecRho_smooth S hγ).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hs⟩)).mdifferentiableAt (by simp)
  constructor
  · let α : ℝ → Plane := fun ρ => (ρ, s)
    have hα_d : HasDerivAt α (planeBasis 0) 0 := hasDerivAt_pair_left 0 s
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) hρ_diff hα_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have hα_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) α 0 (1 : ℝ) = planeBasis 0 := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ α 0 (1 : ℝ) = planeBasis 0
      rw [hα_d.hasFDerivAt.fderiv]; simp
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (collarSecRho S γ_c ∘ α) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (0, s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) α 0 (1 : ℝ)) at hcomp
    rw [hα_mf] at hcomp
    have hpath : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (γ_c s)) 0 :=
      mdifferentiableAt_hcMk mdifferentiableAt_id mdifferentiableAt_const
    have hcomp2 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
      ((S.sliceCollar.embedded.contMDiff (hcMk 0 (γ_c s))).mdifferentiableAt (by simp)) hpath) (1 : ℝ)
    have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (γ_c s)) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) :=
      (mfderiv_hcMk mdifferentiableAt_id mdifferentiableAt_const (1 : ℝ)).trans
        (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ fun ρ => hcMk ρ (γ_c s)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (γ_c s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ => hcMk ρ (γ_c s)) 0 (1 : ℝ)) at hcomp2
    rw [hpd] at hcomp2
    exact hcomp.symm.trans hcomp2
  · let β : ℝ → Plane := fun t => (0, t)
    have hβ_d : HasDerivAt β (planeBasis 1) s := hasDerivAt_pair_right 0 s
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp s hρ_diff hβ_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β s (1 : ℝ) = planeBasis 1 := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ β s (1 : ℝ) = planeBasis 1
      rw [hβ_d.hasFDerivAt.fderiv]; simp
    have hfun : collarSecRho S γ_c ∘ β = S.horizonEmb ∘ γ_c := by
      funext t; exact sliceCollar_hcMk_zero S (γ_c t)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (collarSecRho S γ_c ∘ β) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (collarSecRho S γ_c) (0, s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β s (1 : ℝ)) at hcomp
    rw [hβ_mf] at hcomp
    exact hcomp.symm.trans
      (congrArg (fun (f : ℝ → S.M) => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f s (1 : ℝ) : Coord5)) hfun)

/-- Every horizon curve `S.horizonEmb ∘ γ_c` is tangent to the Killing horizon `S.horizon`,
hence orthogonal to `S.horizon.generator` by `S.horizon.tangent_iff_normal`. -/
private lemma horizon_curve_orth_generator (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {c d : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo c d))
    {s : ℝ} (hs : s ∈ Ioo c d) :
    S.g.form (S.horizonEmb (γ_c s)) (S.horizon.generator (S.horizonEmb (γ_c s)))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_c) s (1 : ℝ)) = 0 := by
  let α : ℝ → HorizonCylinder S.H := fun t => hcMk 0 (γ_c t)
  have hα_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) α s :=
    mdifferentiableAt_hcMk mdifferentiableAt_const
      ((hγ.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))
  have hfun : S.horizon.map ∘ α = S.horizonEmb ∘ γ_c := by
    funext t; change S.horizon.map (0, γ_c t) = S.horizonEmb (γ_c t)
    rw [S.horizon_map_eq, S.station_zero]
  have hcomp := DFunLike.congr_fun
    (mfderiv_comp s ((S.horizon.embedded.contMDiff (hcMk 0 (γ_c s))).mdifferentiableAt (by simp)) hα_diff) (1 : ℝ)
  have hvec : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_c) s (1 : ℝ) : Coord5) =
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (hcMk 0 (γ_c s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) α s (1 : ℝ)) : Coord5) :=
    (congrArg (fun (f : ℝ → S.M) => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f s (1 : ℝ) : Coord5)) hfun.symm).trans hcomp
  have hmem : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (hcMk 0 (γ_c s))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) α s (1 : ℝ)) ∈
      S.horizon.tangent (hcMk 0 (γ_c s)) :=
    ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) α s (1 : ℝ), rfl⟩
  have horth := (S.horizon.tangent_iff_normal (hcMk 0 (γ_c s)) _).mp hmem
  have hhor : S.horizon.map (hcMk 0 (γ_c s)) = S.horizonEmb (γ_c s) := by
    change S.horizon.map (0, γ_c s) = S.horizonEmb (γ_c s)
    rw [S.horizon_map_eq, S.station_zero]
  have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_c s)) (v : Coord5),
      S.g.form p₁ (S.horizon.generator p₁) v =
      S.g.form (S.horizonEmb (γ_c s)) (S.horizon.generator (S.horizonEmb (γ_c s))) v := by
    rintro _ rfl _; rfl
  let w : Coord5 := mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (hcMk 0 (γ_c s))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) α s (1 : ℝ))
  have horth' : S.g.form (S.horizonEmb (γ_c s)) (S.horizon.generator (S.horizonEmb (γ_c s))) w = 0 := by
    rw [← htr (S.horizon.map (hcMk 0 (γ_c s))) hhor w]; exact horth
  rw [hvec]; exact horth'

/-- Generic smoothness of `g(∂_a σ, ∂_b σ)` and `g(killingVec S i, ∂_a σ)` for any `C^∞` map
`σ : Plane → S.M` on an open set `U ⊆ Plane`. -/
private lemma section_metric_smooth (S : SmoothVacuumBlackHoleExterior) {U : Set Plane}
    (hU : IsOpen U) {σ : Plane → S.M} (hσ : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ U) :
    (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u =>
      S.g.form (σ u)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis b))) U) ∧
    (∀ (i : Fin 3) (a : Fin 2), ContDiffOn ℝ ∞ (fun u =>
      S.g.form (σ u) (killingVec S i (σ u))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))) U) := by
  have hloc : ∀ u₀ ∈ U,
      (∀ a b : Fin 2, ContDiffAt ℝ ∞ (fun u =>
        S.g.form (σ u)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis b))) u₀) ∧
      (∀ (i : Fin 3) (a : Fin 2), ContDiffAt ℝ ∞ (fun u =>
        S.g.form (σ u) (killingVec S i (σ u))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))) u₀) := by
    intro u₀ hu₀
    let ch := chartAt Coord5 (σ u₀)
    have hch_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coord5)) (n := ∞) (σ u₀)
    have hσ0_src : σ u₀ ∈ ch.source := mem_chart_source Coord5 (σ u₀)
    have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ u₀ := hσ.contMDiffAt (hU.mem_nhds hu₀)
    let F : Plane → Coord5 := fun u => ch (σ u)
    have hF_at : ContDiffAt ℝ ∞ F u₀ :=
      ((contMDiffAt_of_mem_maximalAtlas hch_atlas hσ0_src).comp u₀ hσ_at).contDiffAt
    have hmet0 : ContDiffAt ℝ ∞ (AtlasChart.metricInChart S.g.toPseudoRiemannianMetric ch) (F u₀) :=
      (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric ch hch_atlas).contDiffAt
        (ch.open_target.mem_nhds (ch.map_source hσ0_src))
    have hmet_at : ContDiffAt ℝ ∞ (fun u =>
        AtlasChart.metricInChart S.g.toPseudoRiemannianMetric ch (F u)) u₀ :=
      hmet0.comp u₀ hF_at
    have hV_at : ∀ a : Fin 2, ContDiffAt ℝ ∞ (fun u => fderiv ℝ F u (planeBasis a)) u₀ := fun a =>
      (hF_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hK_at : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun u =>
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ch (σ u) (killingVec S i (σ u))) u₀ := fun i => by
      have htot : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Coord5)).tangent ∞
          (fun u => Bundle.TotalSpace.mk' Coord5 (σ u) (killingVec S i (σ u))) u₀ :=
        (killingVec_smooth S i (σ u₀)).comp u₀ hσ_at
      have ht : ContMDiffAt (𝓘(ℝ, Coord5)).tangent (𝓘(ℝ, Coord5)).tangent ∞
          (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ch)
          (Bundle.TotalSpace.mk' Coord5 (σ u₀) (killingVec S i (σ u₀))) :=
        (contMDiffAt_of_mem_maximalAtlas hch_atlas hσ0_src).contMDiffAt_tangentMap (m := ∞) (by simp)
      have ho : ContMDiffAt (𝓘(ℝ, Coord5)).tangent 𝓘(ℝ, Coord5) ∞
          (fun x : TangentBundle 𝓘(ℝ, Coord5) Coord5 => x.2)
          (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ch
            (Bundle.TotalSpace.mk' Coord5 (σ u₀) (killingVec S i (σ u₀)))) :=
        contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5) _
      exact (ho.comp u₀ (ht.comp u₀ htot)).contDiffAt
    have hopen : ∀ᶠ u in 𝓝 u₀, u ∈ U ∧ σ u ∈ ch.source :=
      Filter.inter_mem (hU.mem_nhds hu₀) (hσ_at.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hσ0_src))
    have hV_eq : ∀ a : Fin 2, ∀ᶠ u in 𝓝 u₀,
        fderiv ℝ F u (planeBasis a) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ch (σ u) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a)) := by
      intro a
      filter_upwards [hopen] with u ⟨huU, hu_src⟩
      have hm := DFunLike.congr_fun (mfderiv_comp u
        ((contMDiffAt_of_mem_maximalAtlas hch_atlas hu_src).mdifferentiableAt (by simp))
        ((hσ.contMDiffAt (hU.mem_nhds huU)).mdifferentiableAt (by simp))) (planeBasis a)
      rw [mfderiv_eq_fderiv] at hm; exact hm
    constructor
    · intro a b
      refine ((hmet_at.clm_apply (hV_at a)).clm_apply (hV_at b)).congr_of_eventuallyEq ?_
      filter_upwards [hopen, hV_eq a, hV_eq b] with u ⟨_, hu_src⟩ hVa hVb
      rw [hVa, hVb, metricInChart_eval S hch_atlas hu_src]
    · intro i a
      refine ((hmet_at.clm_apply (hK_at i)).clm_apply (hV_at a)).congr_of_eventuallyEq ?_
      filter_upwards [hopen, hV_eq a] with u ⟨_, hu_src⟩ hVa
      rw [hVa, metricInChart_eval S hch_atlas hu_src]
  exact ⟨fun a b u hu => (hloc u hu).1 a b |>.contDiffWithinAt,
    fun i a u hu => (hloc u hu).2 i a |>.contDiffWithinAt⟩

/-- Reflection parity of `collarSecRho S γ_c` under a `π`-rotation `R_v` reflecting `γ_c(t) ↦ γ_c(-t)`. -/
private lemma collarSecRho_reflection_parity (S : SmoothVacuumBlackHoleExterior) {γ_c : ℝ → S.H}
    {δ : ℝ} (_hδ : 0 < δ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_c (Ioo (-δ) δ))
    (v : ℤ × ℤ)
    (hrefl : ∀ t, |t| < δ →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_c t)) =
        S.horizonEmb (γ_c (-t)))
    {ρ t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    let σ := collarSecRho S γ_c
    S.killingGram (σ (ρ, -t)) = S.killingGram (σ (ρ, t)) ∧
    (∀ i : Fin 3,
      S.g.form (σ (ρ, -t)) (killingVec S i (σ (ρ, -t)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 0)) =
      S.g.form (σ (ρ, t)) (killingVec S i (σ (ρ, t)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0))) ∧
    (∀ i : Fin 3,
      S.g.form (σ (ρ, -t)) (killingVec S i (σ (ρ, -t)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 1)) =
      -S.g.form (σ (ρ, t)) (killingVec S i (σ (ρ, t)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1))) ∧
    S.g.form (σ (ρ, -t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 0))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 0)) =
    S.g.form (σ (ρ, t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0)) ∧
    S.g.form (σ (ρ, -t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 0))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 1)) =
    -S.g.form (σ (ρ, t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)) ∧
    S.g.form (σ (ρ, -t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 1))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 1)) =
    S.g.form (σ (ρ, t))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)) := by
  intro σ
  let θ₁ : ℝ := (v.1 : ℝ) * Real.pi
  let θ₂ : ℝ := (v.2 : ℝ) * Real.pi
  let R : S.M → S.M := S.axialFlow θ₁ θ₂
  have hR_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ R :=
    S.axial_smooth.comp
      (((contMDiff_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (c := θ₁)).prodMk
        (contMDiff_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (c := θ₂))).prodMk
        (contMDiff_id (I := 𝓘(ℝ, Coord5))))
  have hR_σ : ∀ u : Plane, u.2 ∈ Ioo (-δ) δ → R (σ u) = σ (u.1, -u.2) := fun u hu =>
    S.sliceCollar_axial θ₁ θ₂ u.1 (γ_c u.2) (γ_c (-u.2)) (hrefl u.2 (abs_lt.mpr hu))
  have htm : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hR_pt : R (σ (ρ, t)) = σ (ρ, -t) := hR_σ (ρ, t) ht
  have hG : S.killingGram (σ (ρ, -t)) = S.killingGram (σ (ρ, t)) := by
    rw [← hR_pt]; exact killingGram_axial S θ₁ θ₂ (σ (ρ, t))
  -- Compute pushforward of `∂_0 σ (ρ, t)` and `∂_1 σ (ρ, t)` under `R` via `EventuallyEq.mfderiv_eq`
  let p_pos : S.M := σ (ρ, t)
  let p_neg : S.M := σ (ρ, -t)
  have hU_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (-δ) δ) := isOpen_univ.prod isOpen_Ioo
  have hσ_pos_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) :=
    ((collarSecRho_smooth S hγ).contMDiffAt (hU_open.mem_nhds ⟨trivial, ht⟩)).mdifferentiableAt (by simp)
  have hσ_neg_diff : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) :=
    ((collarSecRho_smooth S hγ).contMDiffAt (hU_open.mem_nhds ⟨trivial, htm⟩)).mdifferentiableAt (by simp)
  let reflP : Plane → Plane := fun u => (u.1, -u.2)
  have hreflP_fd : HasFDerivAt reflP
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) (ρ, t) :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have hev_M : (fun u : Plane => R (σ u)) =ᶠ[𝓝 (ρ, t)] fun u => σ (reflP u) :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨trivial, ht⟩) fun u hu => hR_σ u hu.2
  have hpush_eq : ∀ w : Plane,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) w) : Coord5) =
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (w.1, -w.2) : Coord5) := by
    intro w
    have hL2 := DFunLike.congr_fun (mfderiv_comp (ρ, t)
      ((hR_sm p_pos).mdifferentiableAt (by simp)) hσ_pos_diff) w
    have hR2 := DFunLike.congr_fun (mfderiv_comp (ρ, t)
      hσ_neg_diff hreflP_fd.differentiableAt.mdifferentiableAt) w
    have hrefl_mf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) reflP (ρ, t) w = (w.1, -w.2) := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ reflP (ρ, t) w = (w.1, -w.2)
      rw [hreflP_fd.fderiv]; simp
    have hmeq : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun u => R (σ u)) (ρ, t) w =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (fun u => σ (reflP u)) (ρ, t) w :=
      DFunLike.congr_fun hev_M.mfderiv_eq w
    change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (R ∘ σ) (ρ, t) w =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (σ ∘ reflP) (ρ, t) w at hmeq
    rw [hL2, hR2] at hmeq
    change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) w) : Coord5) =
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) reflP (ρ, t) w) : Coord5) at hmeq
    rw [hrefl_mf] at hmeq
    exact hmeq
  have hpush0 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0)) : Coord5) =
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 0) : Coord5) := by
    simpa [planeBasis] using hpush_eq (planeBasis 0)
  have hpush1 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)) : Coord5) =
      -(mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, -t) (planeBasis 1) : Coord5) := by
    have h := hpush_eq (planeBasis 1)
    have hp1 : (((planeBasis 1).1, -(planeBasis 1).2) : Plane) = -(planeBasis 1) := by
      ext <;> simp [planeBasis]
    rw [hp1, map_neg] at h; exact h
  have htr_g : ∀ (q : S.M) (_ : q = p_neg) (v₁ v₂ : Coord5),
      S.g.form q v₁ v₂ = S.g.form p_neg v₁ v₂ := by rintro _ rfl _ _; rfl
  have hiso : ∀ v₁ v₂ : Coord5,
      S.g.form p_neg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos v₁)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos v₂) =
      S.g.form p_pos v₁ v₂ := fun v₁ v₂ => by
    rw [← htr_g (R p_pos) hR_pt]
    exact S.axial_isom θ₁ θ₂ p_pos v₁ v₂
  have hpushK : ∀ i : Fin 3,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) R p_pos (killingVec S i p_pos) : Coord5) =
      (killingVec S i p_neg : Coord5) := fun i => by
    have h := mfderiv_axialFlow_killingVec S θ₁ θ₂ p_pos i
    have htrK : ∀ (q : S.M) (_ : q = p_neg), (killingVec S i q : Coord5) = (killingVec S i p_neg : Coord5) := by
      rintro _ rfl; rfl
    exact h.trans (htrK (R p_pos) hR_pt)
  refine ⟨hG, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · let vK : Coord5 := killingVec S i p_pos
    let v0 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0)
    have h := hiso vK v0
    rw [hpushK i, hpush0] at h; exact h
  · let vK : Coord5 := killingVec S i p_pos
    let v1 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)
    have h := hiso vK v1
    rw [hpushK i, hpush1, map_neg] at h; linarith
  · let v0 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0)
    have h := hiso v0 v0
    rw [hpush0] at h; exact h
  · let v0 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 0)
    let v1 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)
    have h := hiso v0 v1
    rw [hpush0, hpush1, map_neg] at h; linarith
  · let v1 : Coord5 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (ρ, t) (planeBasis 1)
    have h := hiso v1 v1
    rw [hpush1, map_neg, S.g.symmetric, map_neg, S.g.symmetric, neg_neg] at h; exact h

/-! ## 3. Local Open-Horizon Chart Around Any `s₀ ∈ (0, L_H)` -/

/-- Helper: positive angular determinant at any open horizon point `s₀ ∈ (0, L_H)`. -/
private lemma open_horizon_angularDet_pos {S : SmoothVacuumBlackHoleExterior} (c1 : OrbitManifoldData S)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 c1.horizonMeridian.L_H) :
    let p := S.horizonEmb (c1.horizonMeridian.γ s₀)
    0 < S.g.form p (S.Φ₁ p) (S.Φ₁ p) * S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
      (S.g.form p (S.Φ₁ p) (S.Φ₂ p)) ^ 2 := by
  intro p
  let hm := c1.horizonMeridian
  let q := hm.γ s₀
  have hsq : hm.s q ∈ Ioo 0 hm.L_H := by rw [hm.s_γ s₀ (Ioo_subset_Icc_self hs₀)]; exact hs₀
  have h11 : 0 < S.g.form p (S.Φ₁ p) (S.Φ₁ p) := by
    have hne : S.Φ₁ (S.sliceCollar.map (0, q)) ≠ 0 := fun h0 => by
      rw [S.sliceCollar_zero] at h0
      have hc := hm.s_open_regular q hsq ![1, 0] (by simp [h0])
      exact one_ne_zero (congrFun hc 0)
    have h := axial_tangent_spacelike_on_sliceCollar S 0 q 1 0 (by simpa using hne)
    rw [S.sliceCollar_zero] at h
    simpa [one_smul, zero_smul, add_zero, p] using h
  let a := -S.g.form p (S.Φ₁ p) (S.Φ₂ p)
  let b := S.g.form p (S.Φ₁ p) (S.Φ₁ p)
  have hV_ne : a • S.Φ₁ (S.sliceCollar.map (0, q)) + b • S.Φ₂ (S.sliceCollar.map (0, q)) ≠ 0 := fun h0 => by
    rw [S.sliceCollar_zero] at h0
    have hc := hm.s_open_regular q hsq ![a, b] (by simpa using h0)
    exact h11.ne' (congrFun hc 1)
  have hpos := axial_tangent_spacelike_on_sliceCollar S 0 q a b hV_ne
  rw [S.sliceCollar_zero] at hpos
  have hlin : ∀ w, S.g.form p (a • S.Φ₁ p + b • S.Φ₂ p) w =
      a * S.g.form p (S.Φ₁ p) w + b * S.g.form p (S.Φ₂ p) w := fun w => by
    rw [S.g.symmetric, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      S.g.symmetric p w (S.Φ₁ p), S.g.symmetric p w (S.Φ₂ p)]
  have hexp : S.g.form p (a • S.Φ₁ p + b • S.Φ₂ p) (a • S.Φ₁ p + b • S.Φ₂ p) =
      b * (S.g.form p (S.Φ₁ p) (S.Φ₁ p) * S.g.form p (S.Φ₂ p) (S.Φ₂ p) -
        (S.g.form p (S.Φ₁ p) (S.Φ₂ p)) ^ 2) := by
    rw [hlin, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, S.g.symmetric p (S.Φ₂ p) (S.Φ₁ p)]
    dsimp only [a, b]; ring
  rw [hexp] at hpos
  exact pos_of_mul_pos_right hpos h11.le

set_option maxHeartbeats 800000 in
/-- Local open-horizon Weyl chart around `s₀ ∈ (0, L_H)`:
produces a symmetric box `(-a, a) × (s₀ - δ, s₀ + δ)` on which `y_ext, x_ext` are smooth,
match `orbitMapRaw raw ∘ collarSecSq S hm.γ` on `r > 0`, satisfy
`∂_s x_ext(0, s) = τ * (2 * S.κ * √(det λ(0, s)))`, and yield
`WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] (x_ext (0, s))` for all
`s ∈ (s₀ - δ, s₀ + δ)`. -/
private theorem nondeg_open_horizon_local {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) (hκ : 0 < S.κ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 c1.horizonMeridian.L_H) :
    let hm := c1.horizonMeridian
    ∃ (a δ τ : ℝ) (y_ext x_ext : Plane → ℝ),
      0 < a ∧ 0 < δ ∧ Ioo (s₀ - δ) (s₀ + δ) ⊆ Ioo 0 hm.L_H ∧ (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ y_ext (Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ)) ∧
      ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ)) ∧
      (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), y_ext (0, s) = 0) ∧
      (∀ p ∈ Ioo 0 a ×ˢ Ioo (s₀ - δ) (s₀ + δ),
        collarSecSq S hm.γ p ∈ regularExterior S ∧
        orbitMapRaw raw (collarSecSq S hm.γ p) = (y_ext p, x_ext p)) ∧
      (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
        0 < τ * WeylMap.partialP 1 x_ext (0, s) ∧
        WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] (x_ext (0, s))) := by
  intro hm
  let σρ := collarSecRho S hm.γ
  let σ := collarSecSq S hm.γ
  let δ₀ : ℝ := min s₀ (hm.L_H - s₀) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
  have hI₀_sub_oo : Ioo (s₀ - δ₀) (s₀ + δ₀) ⊆ Ioo 0 hm.L_H := fun s hs => by
    dsimp only [δ₀] at hs
    exact ⟨by linarith [hs.1, hs₀.1, min_le_left s₀ (hm.L_H - s₀)],
      by linarith [hs.2, hs₀.2, min_le_right s₀ (hm.L_H - s₀)]⟩
  have hI₀_sub_hm : Ioo (s₀ - δ₀) (s₀ + δ₀) ⊆ Ioo (-hm.ε) (hm.L_H + hm.ε) := fun s hs =>
    let h := hI₀_sub_oo hs; ⟨by linarith [h.1, hm.ε_pos], by linarith [h.2, hm.ε_pos]⟩
  let Q₀ : Set Plane := Ioo (-δ₀) δ₀ ×ˢ Ioo (s₀ - δ₀) (s₀ + δ₀)
  have hQ₀_open : IsOpen Q₀ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₀_sub : Q₀ ⊆ Set.univ ×ˢ Ioo (-hm.ε) (hm.L_H + hm.ε) := fun p hp => ⟨trivial, hI₀_sub_hm hp.2⟩
  have hσρ_sm := collarSecRho_smooth S hm.γ_smooth
  obtain ⟨hBρ_sm, hPρ_sm⟩ := section_metric_smooth S (isOpen_univ.prod isOpen_Ioo) hσρ_sm
  -- Corotating Gram matrix `Aρ(ρ, s) = Cᵀ * G(σρ(ρ, s)) * C`
  let C : Mat := WeylMap.corotatingChange S.Ω₁ S.Ω₂
  have hC_det : C.det = 1 := WeylMap.corotatingChange_det S.Ω₁ S.Ω₂
  let Aρ : Plane → Mat := fun u => Cᵀ * S.killingGram (σρ u) * C
  have hAρ_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => Aρ u i j) Q₀ := fun i j => by
    have hG := fun a b => (killingGram_comp_smooth S hσρ_sm a b).mono hQ₀_sub
    have hfn : (fun u => Aρ u i j) = fun u => ∑ a : Fin 3, (∑ b : Fin 3, C b i * S.killingGram (σρ u) b a) * C a j := by
      funext u; simp [Aρ, Matrix.mul_apply]
    rw [hfn]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ => contDiffOn_const.mul (hG b a)).mul contDiffOn_const
  have hAρ_sym : ∀ u : Plane, (Aρ u)ᵀ = Aρ u := fun u => by
    simp [Aρ, Matrix.transpose_mul, Matrix.mul_assoc, killingGram_symm]
  -- At `ρ = 0`, row 0 and col 0 of `Aρ` vanish (horizon kernel!)
  have hAρ_zero0 : ∀ j : Fin 3, ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀), Aρ (0, s) 0 j = 0 := by
    intro j s _
    have hker := killingGram_horizon_kernel S (0, hm.γ s)
    have hhor : S.horizon.map (0, hm.γ s) = σρ (0, s) := by
      rw [S.horizon_map_eq, S.station_zero]; exact (sliceCollar_hcMk_zero S (hm.γ s)).symm
    rw [hhor] at hker
    have hC0 : ∀ k : Fin 3, C k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by
      fin_cases k <;> simp [C, WeylMap.corotatingChange]
    have hcol0 : ∀ i : Fin 3, (S.killingGram (σρ (0, s)) * C) i 0 = 0 := fun i => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hC0] using congrFun hker i
    have hj0 : Aρ (0, s) j 0 = 0 := by
      dsimp only [Aρ]; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, hcol0]
    have hsym := congrFun (congrFun (hAρ_sym (0, s)) 0) j
    rw [Matrix.transpose_apply] at hsym; rw [← hsym]; exact hj0
  -- Hadamard division in `ρ` for `Aρ 0 0, Aρ 0 1, Aρ 0 2`
  obtain ⟨h00, hh00_sm, hh00_eq⟩ := hadamard_div_fst_full hδ₀_pos (hAρ_sm 0 0) (hAρ_zero0 0)
  obtain ⟨h01, hh01_sm, hh01_eq⟩ := hadamard_div_fst_full hδ₀_pos (hAρ_sm 0 1) (hAρ_zero0 1)
  obtain ⟨h02, hh02_sm, hh02_eq⟩ := hadamard_div_fst_full hδ₀_pos (hAρ_sm 0 2) (hAρ_zero0 2)
  -- Evaluate `h00 (0, s) = -2 * S.κ * μ (hm.γ s)` via `S.horizon_surfaceGravity`
  let μ : S.H → ℝ := fun q =>
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, q) (1, 0))
  have hh00_val : ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀), h00 (0, s) = -2 * S.κ * μ (hm.γ s) := by
    intro s hs
    have h0s_Q₀ : (0, s) ∈ Q₀ := ⟨⟨by linarith, hδ₀_pos⟩, hs⟩
    -- Derivative of `ρ ↦ Aρ (ρ, s) 0 0 = ρ * h00 (ρ, s)` at `ρ = 0` is `h00 (0, s)`
    have hd1 : HasDerivAt (fun ρ => Aρ (ρ, s) 0 0) (h00 (0, s)) 0 := by
      have hh_at : ContDiffAt ℝ ∞ (fun ρ => h00 (ρ, s)) 0 :=
        (hh00_sm.contDiffAt (hQ₀_open.mem_nhds h0s_Q₀)).comp (0 : ℝ) (contDiffAt_pair_left 0 s)
      have hm := (hasDerivAt_id' (0 : ℝ)).fun_mul (hh_at.differentiableAt (by simp)).hasDerivAt
      have hval : 1 * h00 (0, s) + 0 * deriv (fun ρ => h00 (ρ, s)) 0 = h00 (0, s) := by ring
      rw [hval] at hm
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ₀) δ₀ from ⟨by linarith, hδ₀_pos⟩)] with ρ hρ
      exact hh00_eq (ρ, s) ⟨hρ, hs⟩
    -- Also `Aρ (ρ, s) 0 0 = g(K_H, K_H)(σρ (ρ, s))`, whose derivative at `0` is `-2 κ μ(hm.γ s)`
    have hA00_eq : ∀ ρ : ℝ, Aρ (ρ, s) 0 0 =
        S.g.form (σρ (ρ, s)) (S.horizon.generator (σρ (ρ, s))) (S.horizon.generator (σρ (ρ, s))) := by
      intro ρ
      have hC0 : ∀ k : Fin 3, C k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by
        fin_cases k <;> simp [C, WeylMap.corotatingChange]
      simp only [Aρ, Matrix.mul_apply, Matrix.transpose_apply, hC0, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, S.horizon_generator_eq]
      have hlin : ∀ u v w : TangentSpace 𝓘(ℝ, Coord5) (σρ (ρ, s)),
          S.g.form (σρ (ρ, s)) (u + v) w = S.g.form (σρ (ρ, s)) u w + S.g.form (σρ (ρ, s)) v w := fun u v w => by
        rw [S.g.symmetric, map_add, S.g.symmetric (σρ (ρ, s)) w u, S.g.symmetric (σρ (ρ, s)) w v]
      have hsm : ∀ (a : ℝ) (u w : TangentSpace 𝓘(ℝ, Coord5) (σρ (ρ, s))),
          S.g.form (σρ (ρ, s)) (a • u) w = a * S.g.form (σρ (ρ, s)) u w := fun a u w => by
        rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric (σρ (ρ, s)) w u]
      rw [hlin, hlin, hsm, hsm]
      simp only [map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hd2 : HasDerivAt (fun ρ => Aρ (ρ, s) 0 0) (-2 * S.κ * μ (hm.γ s)) 0 := by
      let fK : S.M → ℝ := fun y => S.g.form y (S.horizon.generator y) (S.horizon.generator y)
      let γρ : ℝ → S.M := fun ρ => S.sliceCollar.map (hcMk ρ (hm.γ s))
      have hfK_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ fK := fun p => by
        have h : ContMDiffAt 𝓘(ℝ, Coord5) ((𝓘(ℝ, Coord5)).prod 𝓘(ℝ, ℝ)) ∞ (fun q =>
            Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q (fK q)) p :=
          (S.g.smooth_form p).clm_bundle_apply₂ (S.horizon.smooth_generator p) (S.horizon.smooth_generator p)
        exact (Bundle.contMDiffAt_section p).mp h
      have hγρ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γρ :=
        S.sliceCollar.embedded.contMDiff.comp (contMDiff_hcMk contMDiff_id (contMDiff_const (c := hm.γ s)))
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((hfK_sm (γρ 0)).mdifferentiableAt (by simp))
          ((hγρ_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
      have hvel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ) : Coord5) =
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (hm.γ s)) (1, 0) : Coord5) := by
        have hp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (hm.γ s)) 0 :=
          mdifferentiableAt_hcMk mdifferentiableAt_id mdifferentiableAt_const
        have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
          ((S.sliceCollar.embedded.contMDiff (hcMk 0 (hm.γ s))).mdifferentiableAt (by simp)) hp) (1 : ℝ)
        have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (hm.γ s)) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) :=
          (mfderiv_hcMk mdifferentiableAt_id mdifferentiableAt_const (1 : ℝ)).trans
            (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (hm.γ s))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ => hcMk ρ (hm.γ s)) 0 (1 : ℝ)) at hc
        rw [hpd] at hc; exact hc
      have hsg := S.horizon_surfaceGravity (0, hm.γ s)
      have hhor : S.horizon.map (0, hm.γ s) = γρ 0 := by
        rw [S.horizon_map_eq, S.station_zero]; exact (sliceCollar_hcMk_zero S (hm.γ s)).symm
      have htr1 : ∀ (p₁ : S.M) (_ : p₁ = γρ 0) (v : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK p₁ v = -2 * S.κ * S.g.form p₁ (S.horizon.generator p₁) v →
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK (γρ 0) v = -2 * S.κ * S.g.form (γρ 0) (S.horizon.generator (γρ 0)) v := by
        rintro _ rfl _ h; exact h
      have htr2 : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
          S.g.form p₁ (S.horizon.generator p₁) v =
          S.g.form (S.horizonEmb (hm.γ s)) (S.horizon.generator (S.horizonEmb (hm.γ s))) v := by
        rintro _ rfl _; rfl
      have hval : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK (γρ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ)) =
          -2 * S.κ * μ (hm.γ s) := by
        rw [htr1 (S.horizon.map (0, hm.γ s)) hhor _ (hsg _), hvel]
        exact congrArg (-2 * S.κ * ·) (htr2 (γρ 0) (sliceCollar_hcMk_zero S (hm.γ s)) _)
      have hfun : (fun ρ => Aρ (ρ, s) 0 0) = fK ∘ γρ := funext hA00_eq
      rw [hfun]
      have hd_raw : HasDerivAt (fK ∘ γρ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fK ∘ γρ) 0 (1 : ℝ)) 0 := by
        have hdiff : DifferentiableAt ℝ (fK ∘ γρ) 0 :=
          ((hfK_sm.comp hγρ_sm).contDiff.differentiable (by simp)).differentiableAt
        exact hdiff.hasFDerivAt.hasDerivAt.congr_deriv (by rw [mfderiv_eq_fderiv]; rfl)
      exact hd_raw.congr_deriv (hcomp.trans hval)
    exact hd1.unique hd2
  -- Mixed `(0, 1)` entry `g(K_H, ∂_s σρ)` vanishes at `ρ = 0`, so Hadamard-divisible by `ρ`
  let P01_raw : Plane → ℝ := fun u =>
    S.g.form (σρ u) (S.horizon.generator (σρ u))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1))
  have hP01_eq_sum : ∀ u : Plane, P01_raw u =
      S.g.form (σρ u) (killingVec S 0 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) +
      S.Ω₁ * S.g.form (σρ u) (killingVec S 1 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) +
      S.Ω₂ * S.g.form (σρ u) (killingVec S 2 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) := by
    intro u
    dsimp only [P01_raw]; rw [S.horizon_generator_eq]
    have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (σρ u),
        S.g.form (σρ u) (a + b) w = S.g.form (σρ u) a w + S.g.form (σρ u) b w := fun a b w => by
      rw [S.g.symmetric, map_add, S.g.symmetric (σρ u) w a, S.g.symmetric (σρ u) w b]
    have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (σρ u)),
        S.g.form (σρ u) (c • a) w = c * S.g.form (σρ u) a w := fun c a w => by
      rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric (σρ u) w a]
    rw [hlin, hlin, hsm, hsm]; rfl
  have hP01_sm : ContDiffOn ℝ ∞ P01_raw Q₀ := by
    have hfn : P01_raw = fun u =>
        S.g.form (σρ u) (killingVec S 0 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) +
        S.Ω₁ * S.g.form (σρ u) (killingVec S 1 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) +
        S.Ω₂ * S.g.form (σρ u) (killingVec S 2 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 1)) :=
      funext hP01_eq_sum
    rw [hfn]
    exact (((hPρ_sm 0 1).mono hQ₀_sub).add (contDiffOn_const.mul ((hPρ_sm 1 1).mono hQ₀_sub))).add
      (contDiffOn_const.mul ((hPρ_sm 2 1).mono hQ₀_sub))
  have hP01_zero : ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀), P01_raw (0, s) = 0 := fun s hs => by
    dsimp only [P01_raw]
    have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
        S.g.form p₁ (S.horizon.generator p₁) v =
        S.g.form (S.horizonEmb (hm.γ s)) (S.horizon.generator (S.horizonEmb (hm.γ s))) v := by
      rintro _ rfl _; rfl
    rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s)),
      (collarSecRho_deriv_at_zero S hm.γ_smooth (hI₀_sub_hm hs)).2]
    exact horizon_curve_orth_generator S hm.γ_smooth (hI₀_sub_hm hs)
  obtain ⟨p01, hp01_sm, hp01_eq⟩ := hadamard_div_fst_full hδ₀_pos hP01_sm hP01_zero
  -- Define `Gt`, `Pt`, `B_col` on `Q₁ := (-√δ₀, √δ₀) × (s₀ - δ₀, s₀ + δ₀)`
  let r₀ : ℝ := Real.sqrt δ₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hδ₀_pos
  let Q₁ : Set Plane := Ioo (-r₀) r₀ ×ˢ Ioo (s₀ - δ₀) (s₀ + δ₀)
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hsq_maps : MapsTo (fun u : Plane => (u.1 ^ 2, u.2)) Q₁ Q₀ := fun u hu => by
    have habs : |u.1| < r₀ := abs_lt.mpr hu.1
    have hsq_lt : u.1 ^ 2 < δ₀ := by
      calc u.1 ^ 2 = |u.1| ^ 2 := (sq_abs u.1).symm
        _ < r₀ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg u.1]) habs
        _ = δ₀ := Real.sq_sqrt hδ₀_pos.le
    exact ⟨⟨by linarith [sq_nonneg u.1, hδ₀_pos], hsq_lt⟩, hu.2⟩
  have hsq_sm : ContDiffOn ℝ ∞ (fun u : Plane => (u.1 ^ 2, u.2)) Q₁ :=
    ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffOn
  let Gt : Plane → Mat := fun u =>
    !![h00 (u.1 ^ 2, u.2), u.1 * h01 (u.1 ^ 2, u.2), u.1 * h02 (u.1 ^ 2, u.2);
       u.1 * h01 (u.1 ^ 2, u.2), Aρ (u.1 ^ 2, u.2) 1 1, Aρ (u.1 ^ 2, u.2) 1 2;
       u.1 * h02 (u.1 ^ 2, u.2), Aρ (u.1 ^ 2, u.2) 2 1, Aρ (u.1 ^ 2, u.2) 2 2]
  have hGt_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => Gt u i j) Q₁ := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [Gt, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact hh00_sm.comp hsq_sm hsq_maps
    · exact contDiffOn_fst.mul (hh01_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hh02_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hh01_sm.comp hsq_sm hsq_maps)
    · exact (hAρ_sm 1 1).comp hsq_sm hsq_maps
    · exact (hAρ_sm 1 2).comp hsq_sm hsq_maps
    · exact contDiffOn_fst.mul (hh02_sm.comp hsq_sm hsq_maps)
    · exact (hAρ_sm 2 1).comp hsq_sm hsq_maps
    · exact (hAρ_sm 2 2).comp hsq_sm hsq_maps
  have hGt_fac : ∀ u ∈ Q₁,
      Aρ (u.1 ^ 2, u.2) = Matrix.diagonal ![u.1, 1, 1] * Gt u * Matrix.diagonal ![u.1, 1, 1] := by
    intro u hu
    have hu0 := hsq_maps hu
    have hsym := hAρ_sym (u.1 ^ 2, u.2)
    have h10 : Aρ (u.1 ^ 2, u.2) 1 0 = Aρ (u.1 ^ 2, u.2) 0 1 := by
      have h := congrFun (congrFun hsym 1) 0; simpa using h.symm
    have h20 : Aρ (u.1 ^ 2, u.2) 2 0 = Aρ (u.1 ^ 2, u.2) 0 2 := by
      have h := congrFun (congrFun hsym 2) 0; simpa using h.symm
    refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh00_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh01_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh02_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [h10, hh01_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [h20, hh02_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
  -- At `r = 0`, `det Gt (0, s) = (-2 κ μ(hm.γ s)) * angularDet(Aρ (0, s)) < 0`
  have hGt_det0 : ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀),
      (Gt (0, s)).det = (-2 * S.κ * μ (hm.γ s)) *
        (Aρ (0, s) 1 1 * Aρ (0, s) 2 2 - Aρ (0, s) 1 2 * Aρ (0, s) 2 1) := fun s hs => by
    have h0sq : (0 : ℝ) ^ 2 = 0 := by ring
    simp only [Matrix.det_fin_three, Gt, h0sq, hh00_val s hs, zero_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hAρ_ang_eq : ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀),
      Aρ (0, s) 1 1 * Aρ (0, s) 2 2 - Aρ (0, s) 1 2 * Aρ (0, s) 2 1 =
      S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ (S.horizonEmb (hm.γ s))) (S.Φ₁ (S.horizonEmb (hm.γ s))) *
        S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₂ (S.horizonEmb (hm.γ s))) (S.Φ₂ (S.horizonEmb (hm.γ s))) -
      (S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ (S.horizonEmb (hm.γ s))) (S.Φ₂ (S.horizonEmb (hm.γ s)))) ^ 2 := by
    intro s _
    have h11 : Aρ (0, s) 1 1 = S.g.form (σρ (0, s)) (S.Φ₁ (σρ (0, s))) (S.Φ₁ (σρ (0, s))) := by
      simp [Aρ, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
    have h12 : Aρ (0, s) 1 2 = S.g.form (σρ (0, s)) (S.Φ₁ (σρ (0, s))) (S.Φ₂ (σρ (0, s))) := by
      simp [Aρ, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
    have h21 : Aρ (0, s) 2 1 = S.g.form (σρ (0, s)) (S.Φ₂ (σρ (0, s))) (S.Φ₁ (σρ (0, s))) := by
      simp [Aρ, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
    have h22 : Aρ (0, s) 2 2 = S.g.form (σρ (0, s)) (S.Φ₂ (σρ (0, s))) (S.Φ₂ (σρ (0, s))) := by
      simp [Aρ, C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec]
    rw [h11, h12, h21, h22, S.g.symmetric (σρ (0, s)) (S.Φ₂ (σρ (0, s))) (S.Φ₁ (σρ (0, s)))]
    have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)),
        S.g.form p₁ (S.Φ₁ p₁) (S.Φ₁ p₁) * S.g.form p₁ (S.Φ₂ p₁) (S.Φ₂ p₁) -
          S.g.form p₁ (S.Φ₁ p₁) (S.Φ₂ p₁) * S.g.form p₁ (S.Φ₁ p₁) (S.Φ₂ p₁) =
        S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ (S.horizonEmb (hm.γ s))) (S.Φ₁ (S.horizonEmb (hm.γ s))) *
          S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₂ (S.horizonEmb (hm.γ s))) (S.Φ₂ (S.horizonEmb (hm.γ s))) -
          (S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ (S.horizonEmb (hm.γ s))) (S.Φ₂ (S.horizonEmb (hm.γ s)))) ^ 2 := by
      rintro _ rfl; ring
    exact htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s))
  have hGt_det0_neg : (Gt (0, s₀)).det < 0 := by
    have hs₀_I₀ : s₀ ∈ Ioo (s₀ - δ₀) (s₀ + δ₀) := ⟨by linarith, by linarith⟩
    rw [hGt_det0 s₀ hs₀_I₀, hAρ_ang_eq s₀ hs₀_I₀]
    have hμ0 : 0 < μ (hm.γ s₀) := sliceCollar_mu_pos c1 hκ (hm.γ s₀)
    have hang0 := open_horizon_angularDet_pos c1 hs₀
    dsimp only at hang0
    exact mul_neg_of_neg_of_pos (by nlinarith) hang0
  -- Define `Pt` and `B_col` on `Q₁`
  let P00_raw : Plane → ℝ := fun u =>
    S.g.form (σρ u) (S.horizon.generator (σρ u))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 0))
  have hP00_eq_sum : ∀ u : Plane, P00_raw u =
      S.g.form (σρ u) (killingVec S 0 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 0)) +
      S.Ω₁ * S.g.form (σρ u) (killingVec S 1 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 0)) +
      S.Ω₂ * S.g.form (σρ u) (killingVec S 2 (σρ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis 0)) := by
    intro u; dsimp only [P00_raw]; rw [S.horizon_generator_eq]
    have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (σρ u),
        S.g.form (σρ u) (a + b) w = S.g.form (σρ u) a w + S.g.form (σρ u) b w := fun a b w => by
      rw [S.g.symmetric, map_add, S.g.symmetric (σρ u) w a, S.g.symmetric (σρ u) w b]
    have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (σρ u)),
        S.g.form (σρ u) (c • a) w = c * S.g.form (σρ u) a w := fun c a w => by
      rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric (σρ u) w a]
    rw [hlin, hlin, hsm, hsm]; rfl
  have hP00_sm : ContDiffOn ℝ ∞ P00_raw Q₀ := by
    rw [show P00_raw = _ from funext hP00_eq_sum]
    exact (((hPρ_sm 0 0).mono hQ₀_sub).add (contDiffOn_const.mul ((hPρ_sm 1 0).mono hQ₀_sub))).add
      (contDiffOn_const.mul ((hPρ_sm 2 0).mono hQ₀_sub))
  let Pt : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun u =>
    !![2 * P00_raw (u.1 ^ 2, u.2), u.1 * p01 (u.1 ^ 2, u.2);
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S 1 (σρ (u.1 ^ 2, u.2)))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S 1 (σρ (u.1 ^ 2, u.2)))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1));
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S 2 (σρ (u.1 ^ 2, u.2)))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S 2 (σρ (u.1 ^ 2, u.2)))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))]
  have hPt_sm : ∀ (i : Fin 3) (a : Fin 2), ContDiffOn ℝ ∞ (fun u => Pt u i a) Q₁ := fun i a => by
    fin_cases i <;> fin_cases a <;> dsimp only [Pt, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact contDiffOn_const.mul (hP00_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hp01_sm.comp hsq_sm hsq_maps)
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hPρ_sm 1 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact ((hPρ_sm 1 1).mono hQ₀_sub).comp hsq_sm hsq_maps
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hPρ_sm 2 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact ((hPρ_sm 2 1).mono hQ₀_sub).comp hsq_sm hsq_maps
  let B_col : Plane → WeylMap.BaseMat := fun u =>
    !![4 * u.1 ^ 2 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1));
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))]
  have hBcol_sm : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u => B_col u a b) Q₁ := fun a b => by
    fin_cases a <;> fin_cases b <;> dsimp only [B_col, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    · exact (contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (((hBρ_sm 0 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hBρ_sm 0 1).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hBρ_sm 1 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact ((hBρ_sm 1 1).mono hQ₀_sub).comp hsq_sm hsq_maps
  -- Schur metric `q_H := B_col - Ptᵀ * Gt⁻¹ * Pt`
  let q_H : Plane → WeylMap.BaseMat := fun u => B_col u - (Pt u)ᵀ * (Gt u)⁻¹ * Pt u
  -- Evaluate `q_H (0, s) = diag(2 μ(hm.γ s) / κ, 1)`
  have hqH_zero : ∀ s ∈ Ioo (s₀ - δ₀) (s₀ + δ₀),
      q_H (0, s) = !![2 * μ (hm.γ s) / S.κ, 0; 0, 1] := by
    intro s hs
    have hs_hm := hI₀_sub_hm hs
    have hμ_pos : 0 < μ (hm.γ s) := sliceCollar_mu_pos c1 hκ (hm.γ s)
    have h0sq : (0 : ℝ) ^ 2 = 0 := by ring
    have hP00_val : P00_raw (0, s) = μ (hm.γ s) := by
      dsimp only [P00_raw, μ]
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
          S.g.form p₁ (S.horizon.generator p₁) v =
          S.g.form (S.horizonEmb (hm.γ s)) (S.horizon.generator (S.horizonEmb (hm.γ s))) v := by
        rintro _ rfl _; rfl
      rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s)),
        (collarSecRho_deriv_at_zero S hm.γ_smooth hs_hm).1]; rfl
    have hP11_val : S.g.form (σρ (0, s)) (killingVec S 1 (σρ (0, s)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, s) (planeBasis 1)) = 0 := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
          S.g.form p₁ (S.Φ₁ p₁) v = S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₁ (S.horizonEmb (hm.γ s))) v := by
        rintro _ rfl _; rfl
      change S.g.form (σρ (0, s)) (S.Φ₁ (σρ (0, s))) _ = 0
      rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s)),
        (collarSecRho_deriv_at_zero S hm.γ_smooth hs_hm).2, S.g.symmetric]
      exact hm.γ_orth₁ s hs_hm
    have hP21_val : S.g.form (σρ (0, s)) (killingVec S 2 (σρ (0, s)))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, s) (planeBasis 1)) = 0 := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
          S.g.form p₁ (S.Φ₂ p₁) v = S.g.form (S.horizonEmb (hm.γ s)) (S.Φ₂ (S.horizonEmb (hm.γ s))) v := by
        rintro _ rfl _; rfl
      change S.g.form (σρ (0, s)) (S.Φ₂ (σρ (0, s))) _ = 0
      rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s)),
        (collarSecRho_deriv_at_zero S hm.γ_smooth hs_hm).2, S.g.symmetric]
      exact hm.γ_orth₂ s hs_hm
    have hB11_val : S.g.form (σρ (0, s))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, s) (planeBasis 1))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, s) (planeBasis 1)) = 1 := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (hm.γ s)) (v : Coord5),
          S.g.form p₁ v v = S.g.form (S.horizonEmb (hm.γ s)) v v := by rintro _ rfl _; rfl
      rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (hm.γ s)),
        (collarSecRho_deriv_at_zero S hm.γ_smooth hs_hm).2]
      exact hm.γ_unit_speed s hs_hm
    -- Compute `(Gt (0, s))⁻¹ 0 0 = (-2 κ μ(hm.γ s))⁻¹` directly from `Gt (0, s) * (Gt (0, s))⁻¹ = 1`
    have hGdet_ne : (Gt (0, s)).det ≠ 0 := by
      rw [hGt_det0 s hs, hAρ_ang_eq s hs]
      have hang := open_horizon_angularDet_pos c1 (hI₀_sub_oo hs)
      dsimp only at hang
      exact (mul_neg_of_neg_of_pos (by nlinarith) hang).ne
    have hGinv00 : (Gt (0, s))⁻¹ 0 0 = (-2 * S.κ * μ (hm.γ s))⁻¹ := by
      have hmul_id := congrFun (congrFun (Matrix.mul_nonsing_inv (Gt (0, s)) (isUnit_iff_ne_zero.mpr hGdet_ne)) 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at hmul_id
      have hGt00 : Gt (0, s) 0 0 = -2 * S.κ * μ (hm.γ s) := by simp [Gt, h0sq, hh00_val s hs]
      have hGt01 : Gt (0, s) 0 1 = 0 := by simp [Gt]
      have hGt02 : Gt (0, s) 0 2 = 0 := by simp [Gt]
      rw [hGt00, hGt01, hGt02, zero_mul, zero_mul, add_zero, add_zero] at hmul_id
      exact eq_inv_of_mul_eq_one_right hmul_id
    have hPt0 : Pt (0, s) = !![2 * μ (hm.γ s), 0; 0, 0; 0, 0] := by
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_
      · simp [Pt, h0sq, hP00_val]
      · simp [Pt]
      · simp [Pt]
      · change S.g.form (σρ ((0 : ℝ) ^ 2, s)) (killingVec S 1 (σρ ((0 : ℝ) ^ 2, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, s) (planeBasis 1)) = 0
        exact (congrArg (fun x : ℝ => S.g.form (σρ (x, s)) (killingVec S 1 (σρ (x, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, s) (planeBasis 1))) h0sq).trans hP11_val
      · simp [Pt]
      · change S.g.form (σρ ((0 : ℝ) ^ 2, s)) (killingVec S 2 (σρ ((0 : ℝ) ^ 2, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, s) (planeBasis 1)) = 0
        exact (congrArg (fun x : ℝ => S.g.form (σρ (x, s)) (killingVec S 2 (σρ (x, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, s) (planeBasis 1))) h0sq).trans hP21_val
    have hB0 : B_col (0, s) = !![0, 0; 0, 1] := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · simp [B_col]
      · simp [B_col]
      · simp [B_col]
      · change S.g.form (σρ ((0 : ℝ) ^ 2, s))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, s) (planeBasis 1))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, s) (planeBasis 1)) = 1
        exact (congrArg (fun x : ℝ => S.g.form (σρ (x, s))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, s) (planeBasis 1))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, s) (planeBasis 1))) h0sq).trans hB11_val
    refine fin2_ext ?_ ?_ ?_ ?_
    · dsimp only [q_H]; rw [hB0, hPt0]
      simp [Matrix.mul_apply, Fin.sum_univ_three, hGinv00]
      field_simp [hκ.ne', hμ_pos.ne']
    · dsimp only [q_H]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    · dsimp only [q_H]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    · dsimp only [q_H]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  -- Shrink around `(0, s₀)` to `Q = (-a, a) × (s₀ - δ, s₀ + δ) ⊆ Q₁` where `det Gt < 0` and `IsPosDef2 q_H`
  have hGt_det_sm : ContDiffOn ℝ ∞ (fun u => (Gt u).det) Q₁ := by
    have hfn : (fun u => (Gt u).det) = fun u =>
        Gt u 0 0 * (Gt u 1 1 * Gt u 2 2 - Gt u 1 2 * Gt u 2 1) -
        Gt u 0 1 * (Gt u 1 0 * Gt u 2 2 - Gt u 1 2 * Gt u 2 0) +
        Gt u 0 2 * (Gt u 1 0 * Gt u 2 1 - Gt u 1 1 * Gt u 2 0) := by
      funext u; rw [Matrix.det_fin_three]; ring
    rw [hfn]
    exact (((hGt_sm 0 0).mul (((hGt_sm 1 1).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 1)))).sub
      ((hGt_sm 0 1).mul (((hGt_sm 1 0).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 0))))).add
      ((hGt_sm 0 2).mul (((hGt_sm 1 0).mul (hGt_sm 2 1)).sub ((hGt_sm 1 1).mul (hGt_sm 2 0))))
  have h0s₀_Q₁ : (0, s₀) ∈ Q₁ := ⟨⟨by linarith, hr₀_pos⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨a₁, ha₁_pos, ha₁_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₁_open.mem_nhds h0s₀_Q₁)
      ((hGt_det_sm.continuousOn.continuousAt (hQ₁_open.mem_nhds h0s₀_Q₁)).preimage_mem_nhds (Iio_mem_nhds hGt_det0_neg)))
  let Q₂ : Set Plane := Ioo (-a₁) a₁ ×ˢ Ioo (s₀ - a₁) (s₀ + a₁)
  have hQ₂_open : IsOpen Q₂ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₂_sub_ball : Q₂ ⊆ Metric.ball (0, s₀) a₁ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1,
      by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  have hQ₂_sub_Q₁ : Q₂ ⊆ Q₁ := fun u hu => (ha₁_ball (hQ₂_sub_ball hu)).1
  have hGt_det_neg_Q₂ : ∀ u ∈ Q₂, (Gt u).det < 0 := fun u hu => (ha₁_ball (hQ₂_sub_ball hu)).2
  have hqH_sm_Q₂ : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u => q_H u a b) Q₂ := by
    have hGinv_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => (Gt u)⁻¹ i j) Q₂ := fun i j => by
      have hfn : EqOn (fun u => (Gt u)⁻¹ i j) (fun u => ((Gt u).det)⁻¹ * (Matrix.adjugate (Gt u) i j)) Q₂ := by
        intro u _; dsimp only
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact (ContDiffOn.mul ((hGt_det_sm.mono hQ₂_sub_Q₁).inv fun u hu => (hGt_det_neg_Q₂ u hu).ne)
        (contDiffOn_adjugate_fin3 (fun a b => (hGt_sm a b).mono hQ₂_sub_Q₁) i j)).congr hfn
    intro a b
    have hfn : (fun u => q_H u a b) = fun u => B_col u a b -
        ∑ i : Fin 3, (∑ j : Fin 3, Pt u j a * (Gt u)⁻¹ j i) * Pt u i b := by
      funext u; simp [q_H, Matrix.mul_apply]
    rw [hfn]
    exact ((hBcol_sm a b).mono hQ₂_sub_Q₁).sub
      (ContDiffOn.sum fun i _ =>
        (ContDiffOn.sum fun j _ => ((hPt_sm j a).mono hQ₂_sub_Q₁).mul (hGinv_sm j i)).mul
          ((hPt_sm i b).mono hQ₂_sub_Q₁))
  have hqH_sym : ∀ u ∈ Q₂, (q_H u)ᵀ = q_H u := fun u hu => by
    have hGs : (Gt u)ᵀ = Gt u := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Gt]
      · have h := congrFun (congrFun (hAρ_sym (u.1 ^ 2, u.2)) 1) 2; simpa using h
      · have h := congrFun (congrFun (hAρ_sym (u.1 ^ 2, u.2)) 2) 1; simpa using h
    have hBs : (B_col u)ᵀ = B_col u := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [B_col, S.g.symmetric]
    dsimp only [q_H]
    rw [Matrix.transpose_sub, hBs, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hGs, Matrix.mul_assoc]
  -- `q_H (0, s₀)` is `IsPosDef2`, so `q_H` is `IsPosDef2` on a smaller box `Q = (-a, a) × (s₀ - δ, s₀ + δ)`
  have h0s₀_Q₂ : (0, s₀) ∈ Q₂ := ⟨⟨by linarith, ha₁_pos⟩, ⟨by linarith, by linarith⟩⟩
  have hqH00_pos : 0 < q_H (0, s₀) 0 0 := by
    rw [hqH_zero s₀ ⟨by linarith, by linarith⟩]; simp only [Matrix.of_apply, Matrix.cons_val_zero]
    exact div_pos (mul_pos two_pos (sliceCollar_mu_pos c1 hκ (hm.γ s₀))) hκ
  have hqHdet_pos : 0 < (q_H (0, s₀)).det := by
    rw [hqH_zero s₀ ⟨by linarith, by linarith⟩, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := div_pos (mul_pos two_pos (sliceCollar_mu_pos c1 hκ (hm.γ s₀))) hκ; linarith
  have hqHdet_cont : ContinuousAt (fun u => (q_H u).det) (0, s₀) := by
    have hfn : (fun u => (q_H u).det) = fun u => q_H u 0 0 * q_H u 1 1 - q_H u 0 1 * q_H u 1 0 := by
      funext u; exact Matrix.det_fin_two (q_H u)
    rw [hfn]
    exact (((hqH_sm_Q₂ 0 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h0s₀_Q₂)).mul
      ((hqH_sm_Q₂ 1 1).continuousOn.continuousAt (hQ₂_open.mem_nhds h0s₀_Q₂))).sub
      (((hqH_sm_Q₂ 0 1).continuousOn.continuousAt (hQ₂_open.mem_nhds h0s₀_Q₂)).mul
        ((hqH_sm_Q₂ 1 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h0s₀_Q₂)))
  obtain ⟨a, ha_pos, ha_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₂_open.mem_nhds h0s₀_Q₂)
      (inter_mem ((hqH_sm_Q₂ 0 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h0s₀_Q₂) |>.preimage_mem_nhds (Ioi_mem_nhds hqH00_pos))
        (hqHdet_cont.preimage_mem_nhds (Ioi_mem_nhds hqHdet_pos))))
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (s₀ - a) (s₀ + a)
  have hQ_sub_ball : Q ⊆ Metric.ball (0, s₀) a := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1,
      by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  have hQ_sub_Q₂ : Q ⊆ Q₂ := fun u hu => (ha_ball (hQ_sub_ball hu)).1
  have hQ_sub_Q₁ : Q ⊆ Q₁ := fun u hu => hQ₂_sub_Q₁ (hQ_sub_Q₂ hu)
  have hIa_sub_I₀ : Ioo (s₀ - a) (s₀ + a) ⊆ Ioo (s₀ - δ₀) (s₀ + δ₀) := fun s hs =>
    (hQ_sub_Q₁ (show ((0 : ℝ), s) ∈ Q from ⟨⟨by linarith, ha_pos⟩, hs⟩)).2
  have hIa_sub_oo : Ioo (s₀ - a) (s₀ + a) ⊆ Ioo 0 hm.L_H := fun s hs => hI₀_sub_oo (hIa_sub_I₀ hs)
  have hqH_pos : ∀ u ∈ Q, WeylMap.IsPosDef2 (q_H u) := fun u hu =>
    ⟨hqH_sym u (hQ_sub_Q₂ hu), (ha_ball (hQ_sub_ball hu)).2.1, (ha_ball (hQ_sub_ball hu)).2.2⟩
  -- Parity of `q_H` under `r ↦ -r` via `S₃ := diag(1, -1, -1)`, `S₂ := diag(1, -1)`
  have hqH_par : ∀ u ∈ Q, q_H (-u.1, u.2) 0 0 = q_H u 0 0 ∧
      q_H (-u.1, u.2) 1 1 = q_H u 1 1 ∧ q_H (-u.1, u.2) 0 1 = -q_H u 0 1 := by
    intro u hu
    let S₃ : Mat := Matrix.diagonal ![1, -1, -1]
    let S₂ : WeylMap.BaseMat := Matrix.diagonal ![1, -1]
    have hS₃_sq : S₃ * S₃ = 1 := diag_fin3_sq_one (by norm_num) (by norm_num) (by norm_num)
    have hS₃_t : S₃ᵀ = S₃ := Matrix.diagonal_transpose _
    have hS₂_t : S₂ᵀ = S₂ := Matrix.diagonal_transpose _
    have hG_m : Gt (-u.1, u.2) = S₃ * Gt u * S₃ := by
      refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₃]; rw [diag_mul_mul_diag_apply];
         simp only [Gt, Matrix.of_apply, vec3_0, vec3_1, vec3_2, neg_sq]; ring)
    have hP_m : Pt (-u.1, u.2) = S₃ * Pt u * S₂ := by
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply];
         simp only [Pt, Matrix.of_apply, vec3_0, vec3_1, vec3_2, vec2_0, vec2_1];
         rw [neg_sq]; ring)
    have hB_m : B_col (-u.1, u.2) = S₂ * B_col u * S₂ := by
      refine fin2_ext ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₂]; rw [diag_mul_mul_diag_apply];
         simp only [B_col, Matrix.of_apply, vec2_0, vec2_1];
         rw [neg_sq]; ring)
    have hq_m : q_H (-u.1, u.2) = S₂ * q_H u * S₂ := by
      dsimp only [q_H]
      rw [hB_m, hP_m, hG_m, matrix_inv_conj_involution hS₃_sq (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne,
        Matrix.transpose_mul, Matrix.transpose_mul, hS₃_t, hS₂_t]
      have hmid : S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂) =
          S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
        calc S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂)
            = S₂ * (Pt u)ᵀ * (S₃ * S₃) * (Gt u)⁻¹ * (S₃ * S₃) * Pt u * S₂ := by simp only [Matrix.mul_assoc]
          _ = S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
              rw [hS₃_sq, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmid, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hq_m]
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [S₂]; rw [diag_mul_mul_diag_apply];
       simp only [vec2_0, vec2_1]; ring)
  -- Regularity and Schur identity on `V := (0, a) × (s₀ - a, s₀ + a)`
  have hσ_reg : ∀ u ∈ Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a), σ u ∈ regularExterior S := by
    intro u hu
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, hu.2⟩
    have hdet_eq : (S.killingGram (σ u)).det = u.1 ^ 2 * (Gt u).det := by
      have h1 : (Aρ (u.1 ^ 2, u.2)).det = (S.killingGram (σ u)).det := by
        simp [Aρ, σ, σρ, collarSecSq, Matrix.det_mul, Matrix.det_transpose, hC_det]
      rw [← h1, hGt_fac u (hQ_sub_Q₁ huQ), Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      simp [Fin.prod_univ_three]; ring
    exact killingGram_regular_of_det_neg
      (S.sliceCollar_pos_mem_exterior (u.1 ^ 2) (hm.γ u.2) (sq_pos_of_pos hu.1.1))
      (by rw [hdet_eq]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu.1.1) (hGt_det_neg_Q₂ u (hQ_sub_Q₂ huQ)))
  have hqH_schur : ∀ u ∈ Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a),
      q_H u =
        (Matrix.of fun r s =>
          S.g.form (σ u)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis s))) -
        (Matrix.of fun i r =>
          S.g.form (σ u) (killingVec S i (σ u))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r)))ᵀ *
          (S.killingGram (σ u))⁻¹ *
          (Matrix.of fun i r =>
            S.g.form (σ u) (killingVec S i (σ u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r))) := by
    intro u hu
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, hu.2⟩
    have hu0 := hsq_maps (hQ_sub_Q₁ huQ)
    have hs_hm : u.2 ∈ Ioo (-hm.ε) (hm.L_H + hm.ε) := hI₀_sub_hm (hIa_sub_I₀ hu.2)
    obtain ⟨hd0, hd1⟩ := collarSecSq_derivs S hm.γ_smooth hs_hm (r := u.1)
    have hd0' : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 0) =
        (2 * u.1) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0) := by
      simpa only [σ, σρ, Prod.mk.eta] using hd0
    have hd1' : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1) := by
      simpa only [σ, σρ, Prod.mk.eta] using hd1
    have hB_eq : B_col u = Matrix.of fun a b =>
        S.g.form (σ u) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis b)) := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · simp only [B_col, Matrix.of_apply, vec2_0, hd0', map_smul, _root_.smul_apply, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]; ring
      · simp only [B_col, Matrix.of_apply, vec2_0, vec2_1, hd0', hd1', map_smul, _root_.smul_apply, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]
      · simp only [B_col, Matrix.of_apply, vec2_0, vec2_1, hd0', hd1', map_smul, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]
      · simp only [B_col, Matrix.of_apply, vec2_1, hd1']
        dsimp only [σ, σρ, collarSecSq]
    let P_raw : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a =>
      S.g.form (σ u) (killingVec S i (σ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
    have hCP_eq : Cᵀ * P_raw = Matrix.diagonal ![u.1, 1, 1] * Pt u := by
      have hP0 : ∀ k : Fin 3, P_raw k 0 = (2 * u.1) *
          S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S k (σρ (u.1 ^ 2, u.2)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)) := fun k => by
        simp only [P_raw, Matrix.of_apply, hd0', map_smul, smul_eq_mul]; rfl
      have hP1 : ∀ k : Fin 3, P_raw k 1 =
          S.g.form (σρ (u.1 ^ 2, u.2)) (killingVec S k (σρ (u.1 ^ 2, u.2)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1)) := fun k => by
        simp only [P_raw, Matrix.of_apply, hd1']; rfl
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_0, hP0, one_mul]
        rw [hP00_eq_sum (u.1 ^ 2, u.2)]; ring
      · have h01 := hp01_eq (u.1 ^ 2, u.2) hu0
        rw [hP01_eq_sum (u.1 ^ 2, u.2)] at h01
        rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_1, hP1, one_mul]
        calc _ = u.1 ^ 2 * p01 (u.1 ^ 2, u.2) := h01
          _ = u.1 * (u.1 * p01 (u.1 ^ 2, u.2)) := by ring
      · rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_0, hP0,
          zero_mul, one_mul, zero_add, add_zero]
      · rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_1, hP1,
          zero_mul, one_mul, zero_add, add_zero]
      · rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_0, hP0,
          zero_mul, one_mul, zero_add, add_zero]
      · rw [Matrix.diagonal_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          C, WeylMap.corotatingChange, Matrix.of_apply, Pt, vec3_0, vec3_1, vec3_2, vec2_1, hP1,
          zero_mul, one_mul, zero_add, add_zero]
    have hG_det_ne : (S.killingGram (σ u)).det ≠ 0 :=
      (killingGram_det_neg_of_regular S (hσ_reg u hu)).ne
    have hD_det : (Matrix.diagonal (![u.1, 1, 1] : Fin 3 → ℝ)).det ≠ 0 := by
      rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three, hu.1.1.ne']
    dsimp only [q_H]
    rw [hB_eq]
    congr 1
    calc (Pt u)ᵀ * (Gt u)⁻¹ * Pt u
        = (Matrix.diagonal ![u.1, 1, 1] * Pt u)ᵀ *
            (Matrix.diagonal ![u.1, 1, 1] * Gt u * Matrix.diagonal ![u.1, 1, 1])⁻¹ *
            (Matrix.diagonal ![u.1, 1, 1] * Pt u) :=
          (schur_cancel_diag (hGt_det_neg_Q₂ u (hQ_sub_Q₂ huQ)).ne (Matrix.diagonal_transpose _) hD_det).symm
      _ = (Cᵀ * P_raw)ᵀ * (Aρ (u.1 ^ 2, u.2))⁻¹ * (Cᵀ * P_raw) := by
          rw [← hCP_eq, ← hGt_fac u (hQ_sub_Q₁ huQ)]
      _ = P_rawᵀ * (S.killingGram (σ u))⁻¹ * P_raw :=
          schur_basis_change hG_det_ne (by rw [hC_det]; exact one_ne_zero)
  -- Odd smooth area function `y_ext(r, s) := 2 * r * √(-det Gt(r, s))`
  let y_ext : Plane → ℝ := fun u => 2 * u.1 * Real.sqrt (-(Gt u).det)
  have hy_sm : ContDiffOn ℝ ∞ y_ext Q :=
    (contDiffOn_const.mul contDiffOn_fst).mul
      (((hGt_det_sm.mono hQ_sub_Q₁).neg).sqrt fun u hu => neg_ne_zero.mpr (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne)
  have hGt_det_even : ∀ u ∈ Q, (Gt (-u.1, u.2)).det = (Gt u).det := fun u _ => by
    let S₃ : Mat := Matrix.diagonal ![1, -1, -1]
    have hG_m : Gt (-u.1, u.2) = S₃ * Gt u * S₃ := by
      refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₃]; rw [diag_mul_mul_diag_apply];
         simp only [Gt, Matrix.of_apply, vec3_0, vec3_1, vec3_2, neg_sq]; ring)
    rw [hG_m, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hy_odd : ∀ u ∈ Q, y_ext (-u.1, u.2) = -y_ext u := fun u hu => by
    dsimp only [y_ext]; rw [hGt_det_even u hu]; ring
  have hy_eq : ∀ u ∈ Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a), y_ext u = yB S c1 (c1.proj (σ u)) := fun u hu => by
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, hu.2⟩
    have hdet_eq : (S.killingGram (σ u)).det = u.1 ^ 2 * (Gt u).det := by
      have h1 : (Aρ (u.1 ^ 2, u.2)).det = (S.killingGram (σ u)).det := by
        simp [Aρ, σ, σρ, collarSecSq, Matrix.det_mul, Matrix.det_transpose, hC_det]
      rw [← h1, hGt_fac u (hQ_sub_Q₁ huQ), Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      simp [Fin.prod_univ_three]; ring
    rw [← yM_eq_yB S c1 (hσ_reg u hu), yM]
    change 2 * u.1 * Real.sqrt (-(Gt u).det) = 2 * Real.sqrt (-(S.killingGram (σ u)).det)
    rw [hdet_eq, show -(u.1 ^ 2 * (Gt u).det) = u.1 ^ 2 * (-(Gt u).det) by ring,
      Real.sqrt_mul (sq_nonneg u.1), Real.sqrt_sq hu.1.1.le]; ring
  have hσ_sm_V : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a)) :=
    (collarSecSq_smooth S hm.γ_smooth).mono fun u hu => ⟨trivial, hI₀_sub_hm (hIa_sub_I₀ hu.2)⟩
  -- Apply `even_odd_hodgeStar_extend`!
  obtain ⟨τ, x_ext, hτ, hx_sm, hx_even, hx_eq, _, hx_bdy⟩ :=
    even_odd_hodgeStar_extend raw ha_pos (show s₀ - a < s₀ + a by linarith)
      hσ_sm_V hσ_reg
      (fun i j => (hqH_sm_Q₂ i j).mono hQ_sub_Q₂) hqH_pos
      (fun u hu => (hqH_par u hu).1) (fun u hu => (hqH_par u hu).2.1) (fun u hu => (hqH_par u hu).2.2)
      hqH_schur hy_sm hy_odd hy_eq
  -- Compute `∂_0 y_ext (0, s) = 2 * √(-det Gt(0, s)) > 0`
  have hdy0 : ∀ s ∈ Ioo (s₀ - a) (s₀ + a),
      WeylMap.partialP 0 y_ext (0, s) = 2 * Real.sqrt (-(Gt (0, s)).det) := by
    intro s hs
    have h0s_Q : (0, s) ∈ Q := ⟨⟨by linarith, ha_pos⟩, hs⟩
    have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
    have hf_at : ContDiffAt ℝ ∞ (fun r : ℝ => Real.sqrt (-(Gt (r, s)).det)) 0 :=
      ContDiffAt.comp (g := fun u : Plane => Real.sqrt (-(Gt u).det)) (f := fun r : ℝ => (r, s)) 0
        ((((hGt_det_sm.mono hQ_sub_Q₁).neg).sqrt fun u hu => neg_ne_zero.mpr (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne).contDiffAt
          (hQ_open.mem_nhds h0s_Q))
        (contDiffAt_pair_left 0 s)
    have hd : HasDerivAt (fun r : ℝ => y_ext (r, s)) (2 * Real.sqrt (-(Gt (0, s)).det)) 0 := by
      have hm := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_mul (hf_at.differentiableAt (by simp)).hasDerivAt
      exact hm.congr_deriv (by ring)
    have hlin : HasDerivAt (fun r : ℝ => (r, s)) (planeBasis 0) 0 := hasDerivAt_pair_left 0 s
    have hcomp := ((hy_sm.contDiffAt (hQ_open.mem_nhds h0s_Q)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hlin
    exact hcomp.unique hd
  have hdx1_pos : ∀ s ∈ Ioo (s₀ - a) (s₀ + a), 0 < τ * WeylMap.partialP 1 x_ext (0, s) := by
    intro s hs
    have h0s_Q : (0, s) ∈ Q := ⟨⟨by linarith, ha_pos⟩, hs⟩
    rw [(hx_bdy s hs).2, hdy0 s hs]
    have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have hrew : τ * (τ * Real.sqrt (q_H (0, s) 1 1 / q_H (0, s) 0 0) * (2 * Real.sqrt (-(Gt (0, s)).det))) =
        Real.sqrt (q_H (0, s) 1 1 / q_H (0, s) 0 0) * (2 * Real.sqrt (-(Gt (0, s)).det)) := by
      calc _ = (τ * τ) * Real.sqrt (q_H (0, s) 1 1 / q_H (0, s) 0 0) * (2 * Real.sqrt (-(Gt (0, s)).det)) := by ring
        _ = _ := by rw [hτsq, one_mul]
    rw [hrew]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (hqH_pos (0, s) h0s_Q).pos11 (hqH_pos (0, s) h0s_Q).pos00))
      (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr (hGt_det_neg_Q₂ (0, s) (hQ_sub_Q₂ h0s_Q)))))
  -- RodFactorization at every `x_ext (0, s)` via `halfPlane_diffeo_of_even_odd` + `rodFactorization_of_dual_scaled`
  have hrod : ∀ s ∈ Ioo (s₀ - a) (s₀ + a),
      WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] (x_ext (0, s)) := by
    intro s hs
    have h0s_Q : (0, s) ∈ Q := ⟨⟨by linarith, ha_pos⟩, hs⟩
    have hy_pos_V : ∀ p ∈ Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a), 0 < y_ext p := fun p hp =>
      mul_pos (mul_pos two_pos hp.1.1)
        (Real.sqrt_pos.mpr (neg_pos.mpr (hGt_det_neg_Q₂ p (hQ_sub_Q₂ ⟨⟨by linarith [hp.1.1, ha_pos], hp.1.2⟩, hp.2⟩))))
    have hdy0_pos : 0 < WeylMap.partialP 0 y_ext (0, s) := by
      rw [hdy0 s hs]
      exact mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr (hGt_det_neg_Q₂ (0, s) (hQ_sub_Q₂ h0s_Q))))
    have hdx1_ne : WeylMap.partialP 1 x_ext (0, s) ≠ 0 := fun h0 => by
      have hp := hdx1_pos s hs; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
    obtain ⟨a', b', Ψ, α, ha'_pos, hb'_pos, hΨ_sm, hα_sm, hα_pos, hΨ0, hΨ_props, hΨ_pos, _⟩ :=
      halfPlane_diffeo_of_even_odd ha_pos hs hy_sm hx_sm hy_odd hx_even hy_pos_V hdy0_pos (hx_bdy s hs).1 hdx1_ne
    let W : Set Plane := Ioo (-a') a' ×ˢ Ioo (x_ext (0, s) - b') (x_ext (0, s) + b')
    have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
    have h0x_W : (0, x_ext (0, s)) ∈ W := ⟨⟨by linarith, ha'_pos⟩, ⟨by linarith, by linarith⟩⟩
    -- Smooth matrix `M_raw(r, z)` satisfying `Aρ(r², z) = M_raw(r, z) * diag(r², 1, 1)`
    let M_raw : Plane → Mat := fun u =>
      !![h00 (u.1 ^ 2, u.2), u.1 ^ 2 * h01 (u.1 ^ 2, u.2), u.1 ^ 2 * h02 (u.1 ^ 2, u.2);
         h01 (u.1 ^ 2, u.2), Aρ (u.1 ^ 2, u.2) 1 1, Aρ (u.1 ^ 2, u.2) 1 2;
         h02 (u.1 ^ 2, u.2), Aρ (u.1 ^ 2, u.2) 2 1, Aρ (u.1 ^ 2, u.2) 2 2]
    have hMraw_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => M_raw u i j) Q₁ := fun i j => by
      fin_cases i <;> fin_cases j <;> dsimp only [M_raw, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact hh00_sm.comp hsq_sm hsq_maps
      · exact (contDiffOn_fst.pow 2).mul (hh01_sm.comp hsq_sm hsq_maps)
      · exact (contDiffOn_fst.pow 2).mul (hh02_sm.comp hsq_sm hsq_maps)
      · exact hh01_sm.comp hsq_sm hsq_maps
      · exact (hAρ_sm 1 1).comp hsq_sm hsq_maps
      · exact (hAρ_sm 1 2).comp hsq_sm hsq_maps
      · exact hh02_sm.comp hsq_sm hsq_maps
      · exact (hAρ_sm 2 1).comp hsq_sm hsq_maps
      · exact (hAρ_sm 2 2).comp hsq_sm hsq_maps
    have hMraw_det0 : (M_raw (0, s)).det ≠ 0 := by
      have h0sq : (0 : ℝ) ^ 2 = 0 := by ring
      have hdet : (M_raw (0, s)).det = (Gt (0, s)).det := by
        simp only [Matrix.det_fin_three, M_raw, Gt, h0sq, zero_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
      rw [hdet]; exact (hGt_det_neg_Q₂ (0, s) (hQ_sub_Q₂ h0s_Q)).ne
    have hMraw_fac : ∀ u ∈ Q₁, M_raw u * Matrix.diagonal ![u.1 ^ 2, 1, 1] = Aρ (u.1 ^ 2, u.2) := fun u hu => by
      have hu0 := hsq_maps hu
      have hsym := hAρ_sym (u.1 ^ 2, u.2)
      have h10 : Aρ (u.1 ^ 2, u.2) 1 0 = Aρ (u.1 ^ 2, u.2) 0 1 := by
        have h := congrFun (congrFun hsym 1) 0; simpa using h.symm
      have h20 : Aρ (u.1 ^ 2, u.2) 2 0 = Aρ (u.1 ^ 2, u.2) 0 2 := by
        have h := congrFun (congrFun hsym 2) 0; simpa using h.symm
      refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
        rw [hh00_eq (u.1 ^ 2, u.2) hu0]; ring
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
        exact (hh01_eq (u.1 ^ 2, u.2) hu0).symm
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
        exact (hh02_eq (u.1 ^ 2, u.2) hu0).symm
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
        rw [h10, hh01_eq (u.1 ^ 2, u.2) hu0]; ring
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
        rw [h20, hh02_eq (u.1 ^ 2, u.2) hu0]; ring
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, M_raw]
    let Cinv : Mat := C⁻¹
    have hCinv_val : Cinv = !![1, 0, 0; -S.Ω₁, 1, 0; -S.Ω₂, 0, 1] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, WeylMap.corotatingChange, Matrix.mul_apply, Fin.sum_univ_three]
    let B_raw : Plane → Mat := fun q => Cinvᵀ * M_raw (Ψ q) * Cinv
    let G_loc : Plane → Mat := fun q => Cinvᵀ * Aρ ((Ψ q).1 ^ 2, (Ψ q).2) * Cinv
    have hG_loc_eq_gram : ∀ q ∈ W, G_loc q = S.killingGram (σ (Ψ q)) := fun q _ => by
      dsimp only [G_loc, Aρ, σ, collarSecSq, Cinv]
      have hCin : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr (by rw [hC_det]; exact one_ne_zero))
      have hCinT : (C⁻¹)ᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, hCin, Matrix.transpose_one]
      calc (C⁻¹)ᵀ * (Cᵀ * S.killingGram (σρ ((Ψ q).1 ^ 2, (Ψ q).2)) * C) * C⁻¹
          = ((C⁻¹)ᵀ * Cᵀ) * S.killingGram (σρ ((Ψ q).1 ^ 2, (Ψ q).2)) * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S.killingGram (σρ ((Ψ q).1 ^ 2, (Ψ q).2)) := by rw [hCinT, hCin, Matrix.one_mul, Matrix.mul_one]
    have hGloc_cont : ContinuousOn G_loc W := by
      have hfn : ∀ i j : Fin 3, ContinuousOn (fun q => G_loc q i j) W := fun i j => by
        have hcomp : ContDiffOn ℝ ∞ (fun q => Aρ ((Ψ q).1 ^ 2, (Ψ q).2) i j) W :=
          ((hAρ_sm i j).comp hsq_sm hsq_maps).comp hΨ_sm (fun q hq => hQ_sub_Q₁ (hΨ_props q hq).1)
        have hfun : (fun q => G_loc q i j) =
            fun q => ∑ a : Fin 3, (∑ b : Fin 3, Cinv b i * Aρ ((Ψ q).1 ^ 2, (Ψ q).2) b a) * Cinv a j := by
          funext q; simp [G_loc, Matrix.mul_apply]
        rw [hfun]
        refine continuousOn_finsetSum _ fun a _ =>
          (continuousOn_finsetSum _ fun b _ => continuousOn_const.mul
            ((((hAρ_sm b a).comp hsq_sm hsq_maps).comp hΨ_sm
              (fun q hq => hQ_sub_Q₁ (hΨ_props q hq).1)).continuousOn)).mul continuousOn_const
      exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hfn i j
    have hGloc_even : ∀ q ∈ W, G_loc (-q.1, q.2) = G_loc q := fun q hq => by
      dsimp only [G_loc]; rw [(hΨ_props q hq).2.2.2.1]; simp
    have hGloc_pos : ∀ q ∈ Ioo 0 a' ×ˢ Ioo (x_ext (0, s) - b') (x_ext (0, s) + b'),
        G_loc q = c1.gramOnB (raw.weylInv q) := fun q hq => by
      have hqW : q ∈ W := ⟨⟨by linarith [hq.1.1, ha'_pos], hq.1.2⟩, hq.2⟩
      have hΨV : Ψ q ∈ Ioo 0 a ×ˢ Ioo (s₀ - a) (s₀ + a) := ⟨⟨hΨ_pos q hq, (hΨ_props q hqW).1.1.2⟩, (hΨ_props q hqW).1.2⟩
      have hreg := hσ_reg (Ψ q) hΨV
      have hweyl : (weylMapB raw.nhc (c1.proj (σ (Ψ q)))).1 = q :=
        Prod.ext ((hy_eq (Ψ q) hΨV).symm.trans (hΨ_props q hqW).2.1)
          ((hx_eq (Ψ q) hΨV).symm.trans (hΨ_props q hqW).2.2.1)
      have hinv : raw.weylInv q = c1.proj (σ (Ψ q)) := by
        conv_lhs => rw [← hweyl]
        exact raw.weylInv_left (c1.proj (σ (Ψ q)))
      rw [hinv, c1.gramOnB_eq _ hreg, hG_loc_eq_gram q hqW]
    have hgram_eq : EqOn (gramRaw raw) G_loc W :=
      gramRaw_eqOn_of_even raw ha'_pos hGloc_cont hGloc_even hGloc_pos
    have hC_diag : ∀ r : ℝ,
        C * Matrix.diagonal ![r ^ 2, 1, 1] * Cinv =
        1 + (r ^ 2 - 1) • Matrix.vecMulVec ![1, S.Ω₁, S.Ω₂] ![1, 0, 0] := fun r => by
      rw [hCinv_val]
      refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (rw [Matrix.mul_apply];
         simp [Matrix.mul_diagonal, C, WeylMap.corotatingChange, Fin.sum_univ_three]) <;> ring
    have hB_cd : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun q => B_raw q i j) (0, x_ext (0, s)) := fun i j => by
      have hfun : (fun q => B_raw q i j) =
          fun q => ∑ a : Fin 3, (∑ b : Fin 3, Cinv b i * M_raw (Ψ q) b a) * Cinv a j := by
        funext q; simp [B_raw, Matrix.mul_apply]
      rw [hfun]
      have hsm : ContDiffOn ℝ ∞ (fun q => ∑ a : Fin 3, (∑ b : Fin 3, Cinv b i * M_raw (Ψ q) b a) * Cinv a j) W :=
        ContDiffOn.sum fun a _ =>
          (ContDiffOn.sum fun b _ => contDiffOn_const.mul
            ((hMraw_sm b a).comp hΨ_sm (fun q hq => hQ_sub_Q₁ (hΨ_props q hq).1))).mul contDiffOn_const
      exact (hsm.contDiffAt (hW_open.mem_nhds h0x_W)).of_le (by simp)
    have hB_det : (B_raw (0, x_ext (0, s))).det ≠ 0 := by
      dsimp only [B_raw]
      rw [hΨ0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        show Cinv.det = 1 by rw [Matrix.det_nonsing_inv, hC_det, Ring.inverse_one]]
      simpa using hMraw_det0
    refine rodFactorization_of_dual_scaled (B_raw := B_raw) (α := α) (w := ![1, 0, 0])
      (by intro h0; exact one_ne_zero (congrFun h0 0))
      (by simp [dotProduct, Fin.sum_univ_three])
      ?_ hB_cd hB_det ((hα_sm.contDiffAt (hW_open.mem_nhds h0x_W)).of_le (by simp)) hα_pos.ne' ?_
    · filter_upwards [hW_open.mem_nhds h0x_W] with q hq
      rw [hgram_eq hq, hG_loc_eq_gram q hq]; exact killingGram_symm S _
    · filter_upwards [hW_open.mem_nhds h0x_W] with q hq
      rw [hgram_eq hq, ← hC_diag (q.1 * α q), ← (hΨ_props q hq).2.2.2.2]
      dsimp only [G_loc, B_raw]
      have hCin : Cinv * C = 1 :=
        Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr (by rw [hC_det]; exact one_ne_zero))
      calc Cinvᵀ * Aρ ((Ψ q).1 ^ 2, (Ψ q).2) * Cinv
          = Cinvᵀ * (M_raw (Ψ q) * Matrix.diagonal ![(Ψ q).1 ^ 2, 1, 1]) * Cinv := by
              rw [hMraw_fac (Ψ q) (hQ_sub_Q₁ (hΨ_props q hq).1)]
        _ = Cinvᵀ * M_raw (Ψ q) * (Cinv * C) * Matrix.diagonal ![(Ψ q).1 ^ 2, 1, 1] * Cinv := by
              rw [hCin, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Cinvᵀ * M_raw (Ψ q) * Cinv) * (C * Matrix.diagonal ![(Ψ q).1 ^ 2, 1, 1] * Cinv) := by
              simp only [Matrix.mul_assoc]
  refine ⟨a, a, τ, y_ext, x_ext, ha_pos, ha_pos, hIa_sub_oo, hτ, hy_sm, hx_sm, ?_, ?_, ?_⟩
  · intro s hs; dsimp only [y_ext]; ring
  · intro p hp
    refine ⟨hσ_reg p hp, ?_⟩
    rw [orbitMapRaw_eq_on_regular raw (hσ_reg p hp)]
    exact Prod.ext (hy_eq p hp).symm (hx_eq p hp).symm
  · intro s hs; exact ⟨hdx1_pos s hs, hrod s hs⟩

/-! ## 4. Unified Nondegenerate Horizon-Pole Chart (`s = 0` and `u = L_H - s = 0`) -/

set_option maxHeartbeats 1600000 in
/-- Unified pole chart for a nondegenerate horizon (`0 < S.κ`):
given a smooth meridian curve `γ_p : (-δ_p, δ_p) → S.H` with unit speed, axial orthogonality,
`π`-rotation reflection in primitive `v`, and `Φ_v = 0` along `sliceCollar (ρ, γ_p 0)`,
constructs `(a, b, τ, Y₀, x_ext)` on `(-a, a) × (-b, b)` giving:
- `orbitMapRaw raw (collarSecSq S γ_p (r, u)) = (r * u * Y₀ (r, u), x_ext (r, u))` on `(0, a) × [0, b)`,
- `gramRaw raw (0, x_ext (0, 0)) = S.killingGram (S.horizonEmb (γ_p 0))`,
- strict opposite derivative signs along the horizon (`r = 0, u > 0`, sign `+τ`) vs
  the adjacent axis (`u = 0, r > 0`, sign `-τ`),
- non-corner axis points `collarSecSq S γ_p (r, 0)` stabilized by `v`. -/
private theorem nondeg_pole_local {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) (hκ : 0 < S.κ)
    (v : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v) (γ_p : ℝ → S.H)
    {δ_p : ℝ} (hδ_p : 0 < δ_p)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_p (Ioo (-δ_p) δ_p))
    (hγ_orth₁ : ∀ t ∈ Ioo (-δ_p) δ_p,
      S.g.form (S.horizonEmb (γ_p t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_p) t (1 : ℝ))
        (S.Φ₁ (S.horizonEmb (γ_p t))) = 0)
    (hγ_orth₂ : ∀ t ∈ Ioo (-δ_p) δ_p,
      S.g.form (S.horizonEmb (γ_p t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_p) t (1 : ℝ))
        (S.Φ₂ (S.horizonEmb (γ_p t))) = 0)
    (hγ_unit : ∀ t ∈ Ioo (-δ_p) δ_p,
      S.g.form (S.horizonEmb (γ_p t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_p) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_p) t (1 : ℝ)) = 1)
    (hγ_refl : ∀ t, |t| < δ_p →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_p t)) =
        S.horizonEmb (γ_p (-t)))
    (hcol_v : ∀ ρ : ℝ,
      (v.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (hcMk ρ (γ_p 0))) +
      (v.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (hcMk ρ (γ_p 0))) = 0)
    (htrans_pos : ∀ u_c : ℤ × ℤ, v.1 * u_c.2 - v.2 * u_c.1 = 1 →
      0 < S.g.form (S.horizonEmb (γ_p 0))
        ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0)))
        ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0)))) :
    ∃ (a b τ : ℝ) (Y₀ x_ext : Plane → ℝ),
      0 < a ∧ 0 < b ∧ b ≤ δ_p ∧ (τ = 1 ∨ τ = -1) ∧
      ContDiffOn ℝ ∞ Y₀ (Ioo (-a) a ×ˢ Ioo (-b) b) ∧
      ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (-b) b) ∧
      0 < Y₀ (0, 0) ∧
      (∀ p ∈ Ioo 0 a ×ˢ Ioo 0 b, collarSecSq S γ_p p ∈ regularExterior S) ∧
      (∀ r ∈ Ioo 0 a, ∀ u ∈ Ico 0 b,
        orbitMapRaw raw (collarSecSq S γ_p (r, u)) = (r * u * Y₀ (r, u), x_ext (r, u))) ∧
      gramRaw raw (0, x_ext (0, 0)) = S.killingGram (S.horizonEmb (γ_p 0)) ∧
      (∀ u ∈ Ioo 0 b, 0 < τ * WeylMap.partialP 1 x_ext (0, u)) ∧
      (∀ r ∈ Ioo 0 a, τ * WeylMap.partialP 0 x_ext (r, 0) < 0) ∧
      (∀ r ∈ Ioo 0 a,
        collarSecSq S γ_p (r, 0) ∈ S.exterior ∧
        collarSecSq S γ_p (r, 0) ∉ regularExterior S ∧
        ¬(S.Φ₁ (collarSecSq S γ_p (r, 0)) = 0 ∧ S.Φ₂ (collarSecSq S γ_p (r, 0)) = 0) ∧
        (v.1 : ℝ) • S.Φ₁ (collarSecSq S γ_p (r, 0)) + (v.2 : ℝ) • S.Φ₂ (collarSecSq S γ_p (r, 0)) = 0) := by
  obtain ⟨u_c, hu_det⟩ := exists_unimodular_complement hv_prim
  have hu_detR : (v.1 : ℝ) * (u_c.2 : ℝ) - (v.2 : ℝ) * (u_c.1 : ℝ) = 1 := by exact_mod_cast hu_det
  let M : Mat := !![1, 0, 0; S.Ω₁, (v.1 : ℝ), (u_c.1 : ℝ); S.Ω₂, (v.2 : ℝ), (u_c.2 : ℝ)]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_three]; simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  let σρ := collarSecRho S γ_p
  let σ := collarSecSq S γ_p
  let Q₀ : Set Plane := Ioo (-δ_p) δ_p ×ˢ Ioo (-δ_p) δ_p
  have hQ₀_open : IsOpen Q₀ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₀_sub : Q₀ ⊆ Set.univ ×ˢ Ioo (-δ_p) δ_p := fun p hp => ⟨trivial, hp.2⟩
  have hσρ_sm := collarSecRho_smooth S hγ_sm
  obtain ⟨hBρ_sm, hPρ_sm⟩ := section_metric_smooth S (isOpen_univ.prod isOpen_Ioo) hσρ_sm
  -- Basis Killing fields `V₀ = K_H`, `V₁ = Φ_v`, `V₂ = Φ_{u_c}`
  let G_p : Plane → Mat := fun u => Mᵀ * S.killingGram (σρ u) * M
  have hGp_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => G_p u i j) Q₀ := fun i j => by
    have hG := fun a b => (killingGram_comp_smooth S hσρ_sm a b).mono hQ₀_sub
    have hfn : (fun u => G_p u i j) = fun u => ∑ a : Fin 3, (∑ b : Fin 3, M b i * S.killingGram (σρ u) b a) * M a j := by
      funext u; simp [G_p, Matrix.mul_apply]
    rw [hfn]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ => contDiffOn_const.mul (hG b a)).mul contDiffOn_const
  have hGp_sym : ∀ u : Plane, (G_p u)ᵀ = G_p u := fun u => by
    simp [G_p, Matrix.transpose_mul, Matrix.mul_assoc, killingGram_symm]
  have hGp_even_s : ∀ u ∈ Q₀, G_p (u.1, -u.2) = G_p u := fun u hu => by
    dsimp only [G_p]
    rw [(collarSecRho_reflection_parity S hδ_p hγ_sm v hγ_refl hu.2).1]
  -- Vanishing of row/col 0 at `ρ = 0` and row/col 1 at `u = 0`
  have hGp_zero0 : ∀ j : Fin 3, ∀ s ∈ Ioo (-δ_p) δ_p, G_p (0, s) 0 j = 0 := fun j s _ => by
    have hker := killingGram_horizon_kernel S (0, γ_p s)
    have hhor : S.horizon.map (0, γ_p s) = σρ (0, s) := by
      rw [S.horizon_map_eq, S.station_zero]; exact (sliceCollar_hcMk_zero S (γ_p s)).symm
    rw [hhor] at hker
    have hM0 : ∀ k : Fin 3, M k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by
      fin_cases k <;> simp [M]
    have hcol0 : ∀ i : Fin 3, (S.killingGram (σρ (0, s)) * M) i 0 = 0 := fun i => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hM0] using congrFun hker i
    have hj0 : G_p (0, s) j 0 = 0 := by
      dsimp only [G_p]; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, hcol0]
    have hsym := congrFun (congrFun (hGp_sym (0, s)) 0) j
    rw [Matrix.transpose_apply] at hsym; rw [← hsym]; exact hj0
  have hGp_zero1 : ∀ j : Fin 3, ∀ ρ ∈ Ioo (-δ_p) δ_p, G_p (ρ, 0) 1 j = 0 := fun j ρ _ => by
    have hcol1 : ∀ i : Fin 3, (S.killingGram (σρ (ρ, 0)) * M) i 1 = 0 := fun i => by
      have hv0 : (v.1 : ℝ) • S.Φ₁ (σρ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (σρ (ρ, 0)) = 0 := hcol_v ρ
      have h1 : S.g.form (σρ (ρ, 0)) (killingVec S i (σρ (ρ, 0)))
          ((v.1 : ℝ) • S.Φ₁ (σρ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (σρ (ρ, 0))) = 0 := by
        rw [hv0, ContinuousLinearMap.map_zero]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      simp only [Matrix.mul_apply, Fin.sum_univ_three, M, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add]
      change S.g.form (σρ (ρ, 0)) (killingVec S i (σρ (ρ, 0))) (S.Φ₁ (σρ (ρ, 0))) * (v.1 : ℝ) +
        S.g.form (σρ (ρ, 0)) (killingVec S i (σρ (ρ, 0))) (S.Φ₂ (σρ (ρ, 0))) * (v.2 : ℝ) = 0
      linarith
    have hj1 : G_p (ρ, 0) j 1 = 0 := by
      dsimp only [G_p]; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, hcol1]
    have hsym := congrFun (congrFun (hGp_sym (ρ, 0)) 1) j
    rw [Matrix.transpose_apply] at hsym; rw [← hsym]; exact hj1
  -- Hadamard factorizations of `G_p` entries on `Q₀` preserving `u ↦ -u` evenness!
  obtain ⟨h00, hh00_sm, hh00_eq, hh00_even⟩ := hadamard_div_fst_parity_snd (σ := 1) hδ_p (hGp_sm 0 0) (hGp_zero0 0)
    (fun u hu => by rw [one_mul]; exact congrFun (congrFun (hGp_even_s u hu) 0) 0)
  obtain ⟨h01_a, hh01a_sm, hh01a_eq, hh01a_even⟩ := hadamard_div_fst_parity_snd (σ := 1) hδ_p (hGp_sm 0 1) (hGp_zero0 1)
    (fun u hu => by rw [one_mul]; exact congrFun (congrFun (hGp_even_s u hu) 0) 1)
  have hh01a_zero : ∀ ρ ∈ Ioo (-δ_p) δ_p, h01_a (ρ, 0) = 0 := by
    intro ρ hρ
    by_cases hρ0 : ρ = 0
    · have h1 : Tendsto (fun t : ℝ => h01_a (t, 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (h01_a (0, 0))) := by
        have hc : ContinuousAt (fun t : ℝ => h01_a (t, 0)) 0 :=
          ContinuousAt.comp (g := h01_a) (f := fun t : ℝ => (t, (0 : ℝ)))
            (hh01a_sm.continuousOn.continuousAt (hQ₀_open.mem_nhds ⟨⟨by linarith, hδ_p⟩, ⟨by linarith, hδ_p⟩⟩))
            (continuousAt_pair_left 0 0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
      have hev : (fun t : ℝ => h01_a (t, 0)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ_p) δ_p from ⟨by linarith, hδ_p⟩)),
          self_mem_nhdsWithin] with t ht (htne : t ≠ 0)
        have hm : t * h01_a (t, 0) = 0 := by
          rw [← hh01a_eq (t, 0) ⟨ht, ⟨by linarith, hδ_p⟩⟩]
          have h := congrFun (congrFun (hGp_sym (t, 0)) 0) 1
          rw [Matrix.transpose_apply] at h; rw [← h]; exact hGp_zero1 0 t ht
        exact (mul_eq_zero.mp hm).resolve_left htne
      rw [hρ0]; exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
    · have hm : ρ * h01_a (ρ, 0) = 0 := by
        rw [← hh01a_eq (ρ, 0) ⟨hρ, ⟨by linarith, hδ_p⟩⟩]
        have h := congrFun (congrFun (hGp_sym (ρ, 0)) 0) 1
        rw [Matrix.transpose_apply] at h; rw [← h]; exact hGp_zero1 0 ρ hρ
      exact (mul_eq_zero.mp hm).resolve_left hρ0
  obtain ⟨h01, hh01_sm, hh01_eq, hh01_even⟩ := hadamard_div_snd_sq_even hδ_p hh01a_sm hh01a_zero
    (fun u hu => by simpa using hh01a_even u hu)
  obtain ⟨h02, hh02_sm, hh02_eq, hh02_even⟩ := hadamard_div_fst_parity_snd (σ := 1) hδ_p (hGp_sm 0 2) (hGp_zero0 2)
    (fun u hu => by rw [one_mul]; exact congrFun (congrFun (hGp_even_s u hu) 0) 2)
  obtain ⟨h11, hh11_sm, hh11_eq, hh11_even⟩ := hadamard_div_snd_sq_even hδ_p (hGp_sm 1 1) (hGp_zero1 1)
    (fun u hu => congrFun (congrFun (hGp_even_s u hu) 1) 1)
  obtain ⟨h12, hh12_sm, hh12_eq, hh12_even⟩ := hadamard_div_snd_sq_even hδ_p (hGp_sm 1 2) (hGp_zero1 2)
    (fun u hu => congrFun (congrFun (hGp_even_s u hu) 1) 2)
  -- Evaluate the three diagonal entries at `(0, 0)`: `h00 (0, 0) < 0`, `h11 (0, 0) > 0`, `G_p (0, 0) 2 2 > 0`
  let μ0 : ℝ := S.g.form (S.horizonEmb (γ_p 0)) (S.horizon.generator (S.horizonEmb (γ_p 0)))
    (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_p 0) (1, 0))
  have hμ0_pos : 0 < μ0 := sliceCollar_mu_pos c1 hκ (γ_p 0)
  have hh00_00 : h00 (0, 0) = -2 * S.κ * μ0 := by
    have h00_Q₀ : (0, 0) ∈ Q₀ := ⟨⟨by linarith, hδ_p⟩, ⟨by linarith, hδ_p⟩⟩
    have hd1 : HasDerivAt (fun ρ => G_p (ρ, 0) 0 0) (h00 (0, 0)) 0 := by
      have hh_at : ContDiffAt ℝ ∞ (fun ρ => h00 (ρ, 0)) 0 :=
        ContDiffAt.comp (g := h00) (f := fun ρ : ℝ => (ρ, (0 : ℝ))) 0
          (hh00_sm.contDiffAt (hQ₀_open.mem_nhds h00_Q₀)) (contDiffAt_pair_left 0 0)
      have hm := (hasDerivAt_id' (0 : ℝ)).fun_mul (hh_at.differentiableAt (by simp)).hasDerivAt
      have hval : 1 * h00 (0, 0) + 0 * deriv (fun ρ => h00 (ρ, 0)) 0 = h00 (0, 0) := by ring
      rw [hval] at hm
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ_p) δ_p from ⟨by linarith, hδ_p⟩)] with ρ hρ
      exact hh00_eq (ρ, 0) ⟨hρ, ⟨by linarith, hδ_p⟩⟩
    have hG00_eq : ∀ ρ : ℝ, G_p (ρ, 0) 0 0 =
        S.g.form (σρ (ρ, 0)) (S.horizon.generator (σρ (ρ, 0))) (S.horizon.generator (σρ (ρ, 0))) := by
      intro ρ
      have hM0 : ∀ k : Fin 3, M k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by fin_cases k <;> simp [M]
      simp only [G_p, Matrix.mul_apply, Matrix.transpose_apply, hM0, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, S.horizon_generator_eq]
      have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (σρ (ρ, 0)),
          S.g.form (σρ (ρ, 0)) (a + b) w = S.g.form (σρ (ρ, 0)) a w + S.g.form (σρ (ρ, 0)) b w := fun a b w => by
        rw [S.g.symmetric, map_add, S.g.symmetric (σρ (ρ, 0)) w a, S.g.symmetric (σρ (ρ, 0)) w b]
      have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (σρ (ρ, 0))),
          S.g.form (σρ (ρ, 0)) (c • a) w = c * S.g.form (σρ (ρ, 0)) a w := fun c a w => by
        rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric (σρ (ρ, 0)) w a]
      rw [hlin, hlin, hsm, hsm]
      simp only [map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hd2 : HasDerivAt (fun ρ => G_p (ρ, 0) 0 0) (-2 * S.κ * μ0) 0 := by
      let fK : S.M → ℝ := fun y => S.g.form y (S.horizon.generator y) (S.horizon.generator y)
      let γρ : ℝ → S.M := fun ρ => S.sliceCollar.map (hcMk ρ (γ_p 0))
      have hfK_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ fK := fun p => by
        have h : ContMDiffAt 𝓘(ℝ, Coord5) ((𝓘(ℝ, Coord5)).prod 𝓘(ℝ, ℝ)) ∞ (fun q =>
            Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q (fK q)) p :=
          (S.g.smooth_form p).clm_bundle_apply₂ (S.horizon.smooth_generator p) (S.horizon.smooth_generator p)
        exact (Bundle.contMDiffAt_section p).mp h
      have hγρ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γρ :=
        S.sliceCollar.embedded.contMDiff.comp (contMDiff_hcMk contMDiff_id (contMDiff_const (c := γ_p 0)))
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((hfK_sm (γρ 0)).mdifferentiableAt (by simp))
          ((hγρ_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
      have hvel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ) : Coord5) =
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (γ_p 0)) (1, 0) : Coord5) := by
        have hp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (γ_p 0)) 0 :=
          mdifferentiableAt_hcMk mdifferentiableAt_id mdifferentiableAt_const
        have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
          ((S.sliceCollar.embedded.contMDiff (hcMk 0 (γ_p 0))).mdifferentiableAt (by simp)) hp) (1 : ℝ)
        have hpd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ : ℝ => hcMk ρ (γ_p 0)) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) :=
          (mfderiv_hcMk mdifferentiableAt_id mdifferentiableAt_const (1 : ℝ)).trans
            (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (hcMk 0 (γ_p 0))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun ρ => hcMk ρ (γ_p 0)) 0 (1 : ℝ)) at hc
        rw [hpd] at hc; exact hc
      have hsg := S.horizon_surfaceGravity (0, γ_p 0)
      have hhor : S.horizon.map (0, γ_p 0) = γρ 0 := by
        rw [S.horizon_map_eq, S.station_zero]; exact (sliceCollar_hcMk_zero S (γ_p 0)).symm
      have htr1 : ∀ (p₁ : S.M) (_ : p₁ = γρ 0) (w : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK p₁ w = -2 * S.κ * S.g.form p₁ (S.horizon.generator p₁) w →
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK (γρ 0) w = -2 * S.κ * S.g.form (γρ 0) (S.horizon.generator (γρ 0)) w := by
        rintro _ rfl _ h; exact h
      have htr2 : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p 0)) (w : Coord5),
          S.g.form p₁ (S.horizon.generator p₁) w =
          S.g.form (S.horizonEmb (γ_p 0)) (S.horizon.generator (S.horizonEmb (γ_p 0))) w := by
        rintro _ rfl _; rfl
      have hval : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) fK (γρ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γρ 0 (1 : ℝ)) =
          -2 * S.κ * μ0 := by
        rw [htr1 (S.horizon.map (0, γ_p 0)) hhor _ (hsg _), hvel]
        exact congrArg (-2 * S.κ * ·) (htr2 (γρ 0) (sliceCollar_hcMk_zero S (γ_p 0)) _)
      rw [show (fun ρ => G_p (ρ, 0) 0 0) = fK ∘ γρ from funext hG00_eq]
      have hd_raw : HasDerivAt (fK ∘ γρ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fK ∘ γρ) 0 (1 : ℝ)) 0 := by
        have hdiff : DifferentiableAt ℝ (fK ∘ γρ) 0 :=
          ((hfK_sm.comp hγρ_sm).contDiff.differentiable (by simp)).differentiableAt
        exact hdiff.hasFDerivAt.hasDerivAt.congr_deriv (by rw [mfderiv_eq_fderiv]; rfl)
      exact hd_raw.congr_deriv (hcomp.trans hval)
    exact hd1.unique hd2
  have hh11_00_pos : 0 < h11 (0, 0) := by
    have hv0_hor : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0)) = 0 := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p 0)),
          (v.1 : ℝ) • S.Φ₁ p₁ + (v.2 : ℝ) • S.Φ₂ p₁ = 0 →
          (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0)) = 0 := by
        rintro _ rfl h; exact h
      exact htr _ (sliceCollar_hcMk_zero S (γ_p 0)) (hcol_v 0)
    obtain ⟨β₀, hβ₀_pos, hβ₀_tend⟩ := pole_norm_second_order_pos S hδ_p v γ_p hγ_sm
      (hγ_unit 0 ⟨by linarith, hδ_p⟩) hv0_hor hγ_refl
    have hG11_eq : ∀ t : ℝ, G_p (0, t) 1 1 =
        S.g.form (S.horizonEmb (γ_p t))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t)))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t))) := by
      intro t
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p t)),
          G_p (0, t) 1 1 = (Mᵀ * S.killingGram p₁ * M) 1 1 →
          G_p (0, t) 1 1 =
            S.g.form (S.horizonEmb (γ_p t))
              ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t)))
              ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t))) := by
        rintro _ rfl h; rw [h]
        have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_p t)),
            S.g.form (S.horizonEmb (γ_p t)) (a + b) w =
              S.g.form (S.horizonEmb (γ_p t)) a w + S.g.form (S.horizonEmb (γ_p t)) b w := fun a b w => by
          rw [S.g.symmetric, map_add, S.g.symmetric _ w a, S.g.symmetric _ w b]
        have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_p t))),
            S.g.form (S.horizonEmb (γ_p t)) (c • a) w = c * S.g.form (S.horizonEmb (γ_p t)) a w := fun c a w => by
          rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric _ w a]
        rw [hlin, hsm, hsm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec]
        ring
      exact htr (σρ (0, t)) (sliceCollar_hcMk_zero S (γ_p t)) rfl
    have hh11_tend : Tendsto (fun t : ℝ => h11 (0, t)) (𝓝[≠] (0 : ℝ)) (𝓝 (h11 (0, 0))) := by
      have hc : ContinuousAt (fun t : ℝ => h11 (0, t)) 0 :=
        (hh11_sm.continuousOn.continuousAt (hQ₀_open.mem_nhds ⟨⟨by linarith, hδ_p⟩, ⟨by linarith, hδ_p⟩⟩)).comp
          (continuousAt_pair_right 0 0)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun t : ℝ => h11 (0, t)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t => S.g.form (S.horizonEmb (γ_p t))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t)))
          ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p t))) / t ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ_p) δ_p from ⟨by linarith, hδ_p⟩)),
        self_mem_nhdsWithin] with t ht (htne : t ≠ 0)
      rw [← hG11_eq t, hh11_eq (0, t) ⟨⟨by linarith, hδ_p⟩, ht⟩]
      field_simp [htne]
    rw [tendsto_nhds_unique hh11_tend (hβ₀_tend.congr' hev.symm)]; exact hβ₀_pos
  have hG22_00_pos : 0 < G_p (0, 0) 2 2 := by
    have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p 0)),
        (Mᵀ * S.killingGram p₁ * M) 2 2 =
          S.g.form (S.horizonEmb (γ_p 0))
            ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0)))
            ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_p 0)) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_p 0))) := by
      rintro _ rfl
      have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_p 0)),
          S.g.form (S.horizonEmb (γ_p 0)) (a + b) w =
            S.g.form (S.horizonEmb (γ_p 0)) a w + S.g.form (S.horizonEmb (γ_p 0)) b w := fun a b w => by
        rw [S.g.symmetric, map_add, S.g.symmetric _ w a, S.g.symmetric _ w b]
      have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_p 0))),
          S.g.form (S.horizonEmb (γ_p 0)) (c • a) w = c * S.g.form (S.horizonEmb (γ_p 0)) a w := fun c a w => by
        rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric _ w a]
      rw [hlin, hsm, hsm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec]
      ring
    dsimp only [G_p]; rw [htr (σρ (0, 0)) (sliceCollar_hcMk_zero S (γ_p 0))]
    exact htrans_pos u_c hu_det
  -- Mixed `(0, 1)`, `(1, 0)`, `(1, 1)` entries in basis `M`: Hadamard factorizations preserving parity!
  let P_M_raw : Plane → Fin 3 → Fin 2 → ℝ := fun u i a =>
    ∑ k : Fin 3, M k i * S.g.form (σρ u) (killingVec S k (σρ u))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ u (planeBasis a))
  have hPM_sm : ∀ i a, ContDiffOn ℝ ∞ (fun u => P_M_raw u i a) Q₀ := fun i a =>
    ContDiffOn.sum fun k _ => contDiffOn_const.mul ((hPρ_sm k a).mono hQ₀_sub)
  have hPM_par0 : ∀ i, ∀ u ∈ Q₀, P_M_raw (u.1, -u.2) i 0 = P_M_raw u i 0 := fun i u hu => by
    dsimp only [P_M_raw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(collarSecRho_reflection_parity S hδ_p hγ_sm v hγ_refl hu.2).2.1 k]
  have hPM_par1 : ∀ i, ∀ u ∈ Q₀, P_M_raw (u.1, -u.2) i 1 = -P_M_raw u i 1 := fun i u hu => by
    dsimp only [P_M_raw]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(collarSecRho_reflection_parity S hδ_p hγ_sm v hγ_refl hu.2).2.2.1 k]; ring
  -- `P_M_raw (0, s) 0 1 = 0` (horizon-orthogonality)
  have hPM01_zero : ∀ s ∈ Ioo (-δ_p) δ_p, P_M_raw (0, s) 0 1 = 0 := fun s hs => by
    have hM0 : ∀ k : Fin 3, M k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by fin_cases k <;> simp [M]
    have hsum : P_M_raw (0, s) 0 1 =
        S.g.form (σρ (0, s)) (S.horizon.generator (σρ (0, s)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, s) (planeBasis 1)) := by
      dsimp only [P_M_raw]; simp only [Fin.sum_univ_three, hM0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, one_mul, S.horizon_generator_eq]
      have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (σρ (0, s)),
          S.g.form (σρ (0, s)) (a + b) w = S.g.form (σρ (0, s)) a w + S.g.form (σρ (0, s)) b w := fun a b w => by
        rw [S.g.symmetric, map_add, S.g.symmetric _ w a, S.g.symmetric _ w b]
      have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (σρ (0, s))),
          S.g.form (σρ (0, s)) (c • a) w = c * S.g.form (σρ (0, s)) a w := fun c a w => by
        rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric _ w a]
      rw [hlin, hlin, hsm, hsm]; rfl
    rw [hsum]
    have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p s)) (w : Coord5),
        S.g.form p₁ (S.horizon.generator p₁) w =
        S.g.form (S.horizonEmb (γ_p s)) (S.horizon.generator (S.horizonEmb (γ_p s))) w := by
      rintro _ rfl _; rfl
    rw [htr (σρ (0, s)) (sliceCollar_hcMk_zero S (γ_p s)), (collarSecRho_deriv_at_zero S hγ_sm hs).2]
    exact horizon_curve_orth_generator S hγ_sm hs
  obtain ⟨p01, hp01_sm, hp01_eq, hp01_odd⟩ := hadamard_div_fst_parity_snd (σ := -1) hδ_p (hPM_sm 0 1) hPM01_zero
    (fun u hu => by rw [neg_one_mul]; exact hPM_par1 0 u hu)
  -- `P_M_raw (ρ, 0) 1 a = 0` (since `Φ_v(σρ(ρ, 0)) = 0`)
  have hPM1_zero : ∀ a : Fin 2, ∀ ρ ∈ Ioo (-δ_p) δ_p, P_M_raw (ρ, 0) 1 a = 0 := fun a ρ _ => by
    dsimp only [P_M_raw]
    simp only [Fin.sum_univ_three, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    let w : TangentSpace 𝓘(ℝ, Coord5) (σρ (ρ, 0)) :=
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (ρ, 0) (planeBasis a)
    have hlin : (v.1 : ℝ) * S.g.form (σρ (ρ, 0)) (S.Φ₁ (σρ (ρ, 0))) w +
        (v.2 : ℝ) * S.g.form (σρ (ρ, 0)) (S.Φ₂ (σρ (ρ, 0))) w =
        S.g.form (σρ (ρ, 0)) ((v.1 : ℝ) • S.Φ₁ (σρ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (σρ (ρ, 0))) w := by
      conv_rhs => rw [S.g.symmetric]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        S.g.symmetric (σρ (ρ, 0)) w (S.Φ₁ _), S.g.symmetric (σρ (ρ, 0)) w (S.Φ₂ _)]
    change (v.1 : ℝ) * S.g.form (σρ (ρ, 0)) (S.Φ₁ (σρ (ρ, 0))) w +
      (v.2 : ℝ) * S.g.form (σρ (ρ, 0)) (S.Φ₂ (σρ (ρ, 0))) w = 0
    rw [hlin]
    have hv0 : (v.1 : ℝ) • S.Φ₁ (σρ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (σρ (ρ, 0)) = 0 := hcol_v ρ
    rw [hv0, S.g.symmetric, map_zero]
  obtain ⟨p10, hp10_sm, hp10_eq, hp10_even⟩ := hadamard_div_snd_sq_even hδ_p (hPM_sm 1 0) (hPM1_zero 0) (hPM_par0 1)
  obtain ⟨p11, hp11_sm, hp11_eq, hp11_even⟩ := hadamard_div_snd_parity (σ := -1) hδ_p (hPM_sm 1 1) (hPM1_zero 1)
    (fun u hu => by rw [neg_one_mul]; exact hPM_par1 1 u hu)
  -- `p11 (0, 0) = 0` because `P_M_raw (0, u) 1 1 = 0` for all `u` by `hγ_orth₁`, `hγ_orth₂`
  have hp11_00 : p11 (0, 0) = 0 := by
    have ht1 : Tendsto (fun u : ℝ => p11 (0, u)) (𝓝[≠] (0 : ℝ)) (𝓝 (p11 (0, 0))) := by
      have hc : ContinuousAt (fun u : ℝ => p11 (0, u)) 0 :=
        (hp11_sm.continuousOn.continuousAt (hQ₀_open.mem_nhds ⟨⟨by linarith, hδ_p⟩, ⟨by linarith, hδ_p⟩⟩)).comp
          (continuousAt_pair_right 0 0)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun u : ℝ => p11 (0, u)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ_p) δ_p from ⟨by linarith, hδ_p⟩)),
        self_mem_nhdsWithin] with u hu (hune : u ≠ 0)
      have h0 : P_M_raw (0, u) 1 1 = 0 := by
        dsimp only [P_M_raw]
        simp only [Fin.sum_univ_three, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
        have htr1 : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p u)) (w : Coord5),
            S.g.form p₁ (S.Φ₁ p₁) w = S.g.form (S.horizonEmb (γ_p u)) (S.Φ₁ (S.horizonEmb (γ_p u))) w := by
          rintro _ rfl _; rfl
        have htr2 : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p u)) (w : Coord5),
            S.g.form p₁ (S.Φ₂ p₁) w = S.g.form (S.horizonEmb (γ_p u)) (S.Φ₂ (S.horizonEmb (γ_p u))) w := by
          rintro _ rfl _; rfl
        change (v.1 : ℝ) * S.g.form (σρ (0, u)) (S.Φ₁ (σρ (0, u))) _ +
          (v.2 : ℝ) * S.g.form (σρ (0, u)) (S.Φ₂ (σρ (0, u))) _ = 0
        rw [htr1 (σρ (0, u)) (sliceCollar_hcMk_zero S (γ_p u)),
          htr2 (σρ (0, u)) (sliceCollar_hcMk_zero S (γ_p u)),
          (collarSecRho_deriv_at_zero S hγ_sm hu).2, S.g.symmetric _ (S.Φ₁ _), S.g.symmetric _ (S.Φ₂ _),
          hγ_orth₁ u hu, hγ_orth₂ u hu]; ring
      rw [hp11_eq (0, u) ⟨⟨by linarith, hδ_p⟩, hu⟩] at h0
      exact (mul_eq_zero.mp h0).resolve_left hune
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev.symm)
  -- Define `Gt`, `Pt`, `B_col`, `q_L` on `Q₁ := (-√δ_p, √δ_p) × (-δ_p, δ_p)`
  let r₀ : ℝ := Real.sqrt δ_p
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hδ_p
  let Q₁ : Set Plane := Ioo (-r₀) r₀ ×ˢ Ioo (-δ_p) δ_p
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hsq_maps : MapsTo (fun u : Plane => (u.1 ^ 2, u.2)) Q₁ Q₀ := fun u hu => by
    have habs : |u.1| < r₀ := abs_lt.mpr hu.1
    have hsq_lt : u.1 ^ 2 < δ_p := by
      calc u.1 ^ 2 = |u.1| ^ 2 := (sq_abs u.1).symm
        _ < r₀ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg u.1]) habs
        _ = δ_p := Real.sq_sqrt hδ_p.le
    exact ⟨⟨by linarith [sq_nonneg u.1, hδ_p], hsq_lt⟩, hu.2⟩
  have hsq_sm : ContDiffOn ℝ ∞ (fun u : Plane => (u.1 ^ 2, u.2)) Q₁ :=
    ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffOn
  let Gt : Plane → Mat := fun u =>
    !![h00 (u.1 ^ 2, u.2), u.1 * u.2 * h01 (u.1 ^ 2, u.2), u.1 * h02 (u.1 ^ 2, u.2);
       u.1 * u.2 * h01 (u.1 ^ 2, u.2), h11 (u.1 ^ 2, u.2), u.2 * h12 (u.1 ^ 2, u.2);
       u.1 * h02 (u.1 ^ 2, u.2), u.2 * h12 (u.1 ^ 2, u.2), G_p (u.1 ^ 2, u.2) 2 2]
  have hGt_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => Gt u i j) Q₁ := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [Gt, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact hh00_sm.comp hsq_sm hsq_maps
    · exact (contDiffOn_fst.mul contDiffOn_snd).mul (hh01_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hh02_sm.comp hsq_sm hsq_maps)
    · exact (contDiffOn_fst.mul contDiffOn_snd).mul (hh01_sm.comp hsq_sm hsq_maps)
    · exact hh11_sm.comp hsq_sm hsq_maps
    · exact contDiffOn_snd.mul (hh12_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hh02_sm.comp hsq_sm hsq_maps)
    · exact contDiffOn_snd.mul (hh12_sm.comp hsq_sm hsq_maps)
    · exact (hGp_sm 2 2).comp hsq_sm hsq_maps
  have hGt_fac : ∀ u ∈ Q₁,
      G_p (u.1 ^ 2, u.2) = Matrix.diagonal ![u.1, u.2, 1] * Gt u * Matrix.diagonal ![u.1, u.2, 1] := by
    intro u hu
    have hu0 := hsq_maps hu
    have hsym := hGp_sym (u.1 ^ 2, u.2)
    have h10 : G_p (u.1 ^ 2, u.2) 1 0 = G_p (u.1 ^ 2, u.2) 0 1 := by
      have h := congrFun (congrFun hsym 1) 0; simpa using h.symm
    have h20 : G_p (u.1 ^ 2, u.2) 2 0 = G_p (u.1 ^ 2, u.2) 0 2 := by
      have h := congrFun (congrFun hsym 2) 0; simpa using h.symm
    have h21 : G_p (u.1 ^ 2, u.2) 2 1 = G_p (u.1 ^ 2, u.2) 1 2 := by
      have h := congrFun (congrFun hsym 2) 1; simpa using h.symm
    refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh00_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh01a_eq (u.1 ^ 2, u.2) hu0, hh01_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh02_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [h10, hh01a_eq (u.1 ^ 2, u.2) hu0, hh01_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh11_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [hh12_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [h20, hh02_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
      rw [h21, hh12_eq (u.1 ^ 2, u.2) hu0]; ring
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Gt]
  have hGt_det00 : (Gt (0, 0)).det < 0 := by
    have h0sq : (0 : ℝ) ^ 2 = 0 := by ring
    have hdet : (Gt (0, 0)).det = (-2 * S.κ * μ0) * (h11 (0, 0) * G_p (0, 0) 2 2) := by
      simp only [Matrix.det_fin_three, Gt, h0sq, hh00_00, zero_mul, mul_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hdet]
    exact mul_neg_of_neg_of_pos (by nlinarith) (mul_pos hh11_00_pos hG22_00_pos)
  let Pt : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun u =>
    !![2 * P_M_raw (u.1 ^ 2, u.2) 0 0, u.1 * p01 (u.1 ^ 2, u.2);
       2 * u.1 * u.2 * p10 (u.1 ^ 2, u.2), p11 (u.1 ^ 2, u.2);
       2 * u.1 * P_M_raw (u.1 ^ 2, u.2) 2 0, P_M_raw (u.1 ^ 2, u.2) 2 1]
  have hPt_sm : ∀ (i : Fin 3) (a : Fin 2), ContDiffOn ℝ ∞ (fun u => Pt u i a) Q₁ := fun i a => by
    fin_cases i <;> fin_cases a <;> dsimp only [Pt, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact contDiffOn_const.mul ((hPM_sm 0 0).comp hsq_sm hsq_maps)
    · exact contDiffOn_fst.mul (hp01_sm.comp hsq_sm hsq_maps)
    · exact ((contDiffOn_const.mul contDiffOn_fst).mul contDiffOn_snd).mul (hp10_sm.comp hsq_sm hsq_maps)
    · exact hp11_sm.comp hsq_sm hsq_maps
    · exact (contDiffOn_const.mul contDiffOn_fst).mul ((hPM_sm 2 0).comp hsq_sm hsq_maps)
    · exact (hPM_sm 2 1).comp hsq_sm hsq_maps
  let B_col : Plane → WeylMap.BaseMat := fun u =>
    !![4 * u.1 ^ 2 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1));
       2 * u.1 * S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0)),
       S.g.form (σρ (u.1 ^ 2, u.2))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))
         (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1))]
  have hBcol_sm : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u => B_col u a b) Q₁ := fun a b => by
    fin_cases a <;> fin_cases b <;> dsimp only [B_col, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    · exact (contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (((hBρ_sm 0 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hBρ_sm 0 1).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact (contDiffOn_const.mul contDiffOn_fst).mul (((hBρ_sm 1 0).mono hQ₀_sub).comp hsq_sm hsq_maps)
    · exact ((hBρ_sm 1 1).mono hQ₀_sub).comp hsq_sm hsq_maps
  let q_L : Plane → WeylMap.BaseMat := fun u => B_col u - (Pt u)ᵀ * (Gt u)⁻¹ * Pt u
  -- Evaluate `q_L (0, 0) = diag(2 μ0 / κ, 1)`
  have hqL_00 : q_L (0, 0) = !![2 * μ0 / S.κ, 0; 0, 1] := by
    have h0sq : (0 : ℝ) ^ 2 = 0 := by ring
    have hP00_val : P_M_raw (0, 0) 0 0 = μ0 := by
      have hM0 : ∀ k : Fin 3, M k 0 = (![1, S.Ω₁, S.Ω₂] : Fin 3 → ℝ) k := fun k => by fin_cases k <;> simp [M]
      have hsum : P_M_raw (0, 0) 0 0 =
          S.g.form (σρ (0, 0)) (S.horizon.generator (σρ (0, 0)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, 0) (planeBasis 0)) := by
        dsimp only [P_M_raw]; simp only [Fin.sum_univ_three, hM0, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, one_mul, S.horizon_generator_eq]
        have hlin : ∀ a b w : TangentSpace 𝓘(ℝ, Coord5) (σρ (0, 0)),
            S.g.form (σρ (0, 0)) (a + b) w = S.g.form (σρ (0, 0)) a w + S.g.form (σρ (0, 0)) b w := fun a b w => by
          rw [S.g.symmetric, map_add, S.g.symmetric _ w a, S.g.symmetric _ w b]
        have hsm : ∀ (c : ℝ) (a w : TangentSpace 𝓘(ℝ, Coord5) (σρ (0, 0))),
            S.g.form (σρ (0, 0)) (c • a) w = c * S.g.form (σρ (0, 0)) a w := fun c a w => by
          rw [S.g.symmetric, map_smul, smul_eq_mul, S.g.symmetric _ w a]
        rw [hlin, hlin, hsm, hsm]; rfl
      rw [hsum]
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p 0)) (w : Coord5),
          S.g.form p₁ (S.horizon.generator p₁) w =
          S.g.form (S.horizonEmb (γ_p 0)) (S.horizon.generator (S.horizonEmb (γ_p 0))) w := by
        rintro _ rfl _; rfl
      rw [htr (σρ (0, 0)) (sliceCollar_hcMk_zero S (γ_p 0)),
        (collarSecRho_deriv_at_zero S hγ_sm ⟨by linarith, hδ_p⟩).1]; rfl
    have hP21_00 : P_M_raw (0, 0) 2 1 = 0 := by
      have h := hPM_par1 2 (0, 0) ⟨⟨by linarith, hδ_p⟩, ⟨by linarith, hδ_p⟩⟩
      rw [neg_zero] at h; linarith
    have hB11_00 : S.g.form (σρ (0, 0))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, 0) (planeBasis 1))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (0, 0) (planeBasis 1)) = 1 := by
      have htr : ∀ (p₁ : S.M) (_ : p₁ = S.horizonEmb (γ_p 0)) (w : Coord5),
          S.g.form p₁ w w = S.g.form (S.horizonEmb (γ_p 0)) w w := by rintro _ rfl _; rfl
      rw [htr (σρ (0, 0)) (sliceCollar_hcMk_zero S (γ_p 0)),
        (collarSecRho_deriv_at_zero S hγ_sm ⟨by linarith, hδ_p⟩).2]
      exact hγ_unit 0 ⟨by linarith, hδ_p⟩
    have hGinv00 : (Gt (0, 0))⁻¹ 0 0 = (-2 * S.κ * μ0)⁻¹ := by
      have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (Gt (0, 0)) (isUnit_iff_ne_zero.mpr hGt_det00.ne)) 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at hm
      have hGt00 : Gt (0, 0) 0 0 = -2 * S.κ * μ0 := by simp [Gt, h0sq, hh00_00]
      have hGt01 : Gt (0, 0) 0 1 = 0 := by simp [Gt]
      have hGt02 : Gt (0, 0) 0 2 = 0 := by simp [Gt]
      rw [hGt00, hGt01, hGt02, zero_mul, zero_mul, add_zero, add_zero] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hPt0 : Pt (0, 0) = !![2 * μ0, 0; 0, 0; 0, 0] := by
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Pt, h0sq, hP00_val, hp11_00, hP21_00]
    have hB0 : B_col (0, 0) = !![0, 0; 0, 1] := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · simp [B_col]
      · simp [B_col]
      · simp [B_col]
      · change S.g.form (σρ ((0 : ℝ) ^ 2, 0))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, 0) (planeBasis 1))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ ((0 : ℝ) ^ 2, 0) (planeBasis 1)) = 1
        exact (congrArg (fun x : ℝ => S.g.form (σρ (x, 0))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, 0) (planeBasis 1))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (x, 0) (planeBasis 1))) h0sq).trans hB11_00
    refine fin2_ext ?_ ?_ ?_ ?_
    · dsimp only [q_L]; rw [hB0, hPt0]
      simp [Matrix.mul_apply, Fin.sum_univ_three, hGinv00]
      field_simp [hκ.ne', hμ0_pos.ne']
    · dsimp only [q_L]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    · dsimp only [q_L]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    · dsimp only [q_L]; rw [hB0, hPt0]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  -- Shrink to a symmetric square `Q := (-a, a) × (-a, a) ⊆ Q₁` where `det Gt < 0`, `G_p 2 2 > 0`, and `IsPosDef2 q_L`
  have hGt_det_sm : ContDiffOn ℝ ∞ (fun u => (Gt u).det) Q₁ := by
    have hfn : (fun u => (Gt u).det) = fun u =>
        Gt u 0 0 * (Gt u 1 1 * Gt u 2 2 - Gt u 1 2 * Gt u 2 1) -
        Gt u 0 1 * (Gt u 1 0 * Gt u 2 2 - Gt u 1 2 * Gt u 2 0) +
        Gt u 0 2 * (Gt u 1 0 * Gt u 2 1 - Gt u 1 1 * Gt u 2 0) := by
      funext u; rw [Matrix.det_fin_three]; ring
    rw [hfn]
    exact (((hGt_sm 0 0).mul (((hGt_sm 1 1).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 1)))).sub
      ((hGt_sm 0 1).mul (((hGt_sm 1 0).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 0))))).add
      ((hGt_sm 0 2).mul (((hGt_sm 1 0).mul (hGt_sm 2 1)).sub ((hGt_sm 1 1).mul (hGt_sm 2 0))))
  have h00_Q₁ : (0, 0) ∈ Q₁ := ⟨⟨by linarith, hr₀_pos⟩, ⟨by linarith, hδ_p⟩⟩
  obtain ⟨a₁, ha₁_pos, ha₁_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₁_open.mem_nhds h00_Q₁)
      (inter_mem ((hGt_det_sm.continuousOn.continuousAt (hQ₁_open.mem_nhds h00_Q₁)).preimage_mem_nhds (Iio_mem_nhds hGt_det00))
        ((((hGp_sm 2 2).comp hsq_sm hsq_maps).continuousOn.continuousAt (hQ₁_open.mem_nhds h00_Q₁)).preimage_mem_nhds
          (Ioi_mem_nhds (by simpa using hG22_00_pos)))))
  let Q₂ : Set Plane := Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁
  have hQ₂_open : IsOpen Q₂ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₂_sub_ball : Q₂ ⊆ Metric.ball (0, 0) a₁ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1, by simpa [Real.dist_eq] using abs_lt.mpr hu.2⟩
  have hQ₂_sub_Q₁ : Q₂ ⊆ Q₁ := fun u hu => (ha₁_ball (hQ₂_sub_ball hu)).1
  have hGt_det_neg_Q₂ : ∀ u ∈ Q₂, (Gt u).det < 0 := fun u hu => (ha₁_ball (hQ₂_sub_ball hu)).2.1
  have hG22_pos_Q₂ : ∀ u ∈ Q₂, 0 < G_p (u.1 ^ 2, u.2) 2 2 := fun u hu => (ha₁_ball (hQ₂_sub_ball hu)).2.2
  have hqL_sm_Q₂ : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun u => q_L u a b) Q₂ := by
    have hGinv_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun u => (Gt u)⁻¹ i j) Q₂ := fun i j => by
      have hfn : EqOn (fun u => (Gt u)⁻¹ i j) (fun u => ((Gt u).det)⁻¹ * (Matrix.adjugate (Gt u) i j)) Q₂ := by
        intro u _; dsimp only
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact (ContDiffOn.mul ((hGt_det_sm.mono hQ₂_sub_Q₁).inv fun u hu => (hGt_det_neg_Q₂ u hu).ne)
        (contDiffOn_adjugate_fin3 (fun a b => (hGt_sm a b).mono hQ₂_sub_Q₁) i j)).congr hfn
    intro a b
    have hfn : (fun u => q_L u a b) = fun u => B_col u a b -
        ∑ i : Fin 3, (∑ j : Fin 3, Pt u j a * (Gt u)⁻¹ j i) * Pt u i b := by
      funext u; simp [q_L, Matrix.mul_apply]
    rw [hfn]
    exact ((hBcol_sm a b).mono hQ₂_sub_Q₁).sub
      (ContDiffOn.sum fun i _ =>
        (ContDiffOn.sum fun j _ => ((hPt_sm j a).mono hQ₂_sub_Q₁).mul (hGinv_sm j i)).mul
          ((hPt_sm i b).mono hQ₂_sub_Q₁))
  have h00_Q₂ : (0, 0) ∈ Q₂ := ⟨⟨by linarith, ha₁_pos⟩, ⟨by linarith, ha₁_pos⟩⟩
  have hqL00_pos : 0 < q_L (0, 0) 0 0 := by
    rw [hqL_00]; simp only [Matrix.of_apply, Matrix.cons_val_zero]; exact div_pos (mul_pos two_pos hμ0_pos) hκ
  have hqLdet_pos : 0 < (q_L (0, 0)).det := by
    rw [hqL_00, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := div_pos (mul_pos two_pos hμ0_pos) hκ; linarith
  have hqLdet_cont : ContinuousAt (fun u => (q_L u).det) (0, 0) := by
    have hfn : (fun u => (q_L u).det) = fun u => q_L u 0 0 * q_L u 1 1 - q_L u 0 1 * q_L u 1 0 := by
      funext u; exact Matrix.det_fin_two (q_L u)
    rw [hfn]
    exact (((hqL_sm_Q₂ 0 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h00_Q₂)).mul
      ((hqL_sm_Q₂ 1 1).continuousOn.continuousAt (hQ₂_open.mem_nhds h00_Q₂))).sub
      (((hqL_sm_Q₂ 0 1).continuousOn.continuousAt (hQ₂_open.mem_nhds h00_Q₂)).mul
        ((hqL_sm_Q₂ 1 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h00_Q₂)))
  obtain ⟨a, ha_pos, ha_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₂_open.mem_nhds h00_Q₂)
      (inter_mem ((hqL_sm_Q₂ 0 0).continuousOn.continuousAt (hQ₂_open.mem_nhds h00_Q₂) |>.preimage_mem_nhds (Ioi_mem_nhds hqL00_pos))
        (hqLdet_cont.preimage_mem_nhds (Ioi_mem_nhds hqLdet_pos))))
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-a) a
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQ_sub_ball : Q ⊆ Metric.ball (0, 0) a := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1, by simpa [Real.dist_eq] using abs_lt.mpr hu.2⟩
  have hQ_sub_Q₂ : Q ⊆ Q₂ := fun u hu => (ha_ball (hQ_sub_ball hu)).1
  have hQ_sub_Q₁ : Q ⊆ Q₁ := fun u hu => hQ₂_sub_Q₁ (hQ_sub_Q₂ hu)
  have ha_le_δp : a ≤ δ_p := by
    by_contra hlt; push Not at hlt
    have hmem : (0, δ_p) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith, hlt⟩⟩
    exact lt_irrefl δ_p (hQ_sub_Q₁ hmem).2.2
  have hqL_sym : ∀ u ∈ Q, (q_L u)ᵀ = q_L u := fun u _ => by
    have hGs : (Gt u)ᵀ = Gt u := by
      refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Gt, Matrix.transpose_apply, Matrix.of_apply, vec3_0, vec3_1, vec3_2]
    have hBs : (B_col u)ᵀ = B_col u := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · rfl
      · simp only [B_col, Matrix.transpose_apply, Matrix.of_apply, vec2_0, vec2_1]; rw [S.g.symmetric]
      · simp only [B_col, Matrix.transpose_apply, Matrix.of_apply, vec2_0, vec2_1]; rw [S.g.symmetric]
      · rfl
    dsimp only [q_L]
    rw [Matrix.transpose_sub, hBs, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hGs, Matrix.mul_assoc]
  have hqL_pos : ∀ u ∈ Q, WeylMap.IsPosDef2 (q_L u) := fun u hu =>
    ⟨hqL_sym u hu, (ha_ball (hQ_sub_ball hu)).2.1, (ha_ball (hQ_sub_ball hu)).2.2⟩
  -- Both `r ↦ -r` and `u ↦ -u` parities of `Gt`, `q_L`!
  have hGt_par_r : ∀ u ∈ Q, Gt (-u.1, u.2) =
      Matrix.diagonal ![1, -1, -1] * Gt u * Matrix.diagonal ![1, -1, -1] := fun u _ => by
    refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [diag_mul_mul_diag_apply];
       simp only [Gt, Matrix.of_apply, vec3_0, vec3_1, vec3_2, neg_sq]; ring)
  have hGt_par_s : ∀ u ∈ Q, Gt (u.1, -u.2) =
      Matrix.diagonal ![-1, 1, -1] * Gt u * Matrix.diagonal ![-1, 1, -1] := fun u hu => by
    have hu0 := hsq_maps (hQ_sub_Q₁ hu)
    have h00e : h00 (u.1 ^ 2, -u.2) = h00 (u.1 ^ 2, u.2) := by simpa using hh00_even _ hu0
    have h01e : h01 (u.1 ^ 2, -u.2) = h01 (u.1 ^ 2, u.2) := hh01_even _ hu0
    have h02e : h02 (u.1 ^ 2, -u.2) = h02 (u.1 ^ 2, u.2) := by simpa using hh02_even _ hu0
    have h11e : h11 (u.1 ^ 2, -u.2) = h11 (u.1 ^ 2, u.2) := hh11_even _ hu0
    have h12e : h12 (u.1 ^ 2, -u.2) = h12 (u.1 ^ 2, u.2) := hh12_even _ hu0
    have h22e : G_p (u.1 ^ 2, -u.2) 2 2 = G_p (u.1 ^ 2, u.2) 2 2 :=
      congrFun (congrFun (hGp_even_s (u.1 ^ 2, u.2) hu0) 2) 2
    refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_0, h00e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_0, vec3_1, h01e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_0, vec3_2, h02e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_0, vec3_1, h01e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_1, h11e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_1, vec3_2, h12e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_0, vec3_2, h02e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_1, vec3_2, h12e]; ring
    · rw [diag_mul_mul_diag_apply]; simp only [Gt, Matrix.of_apply, vec3_2, h22e]; ring
  have hqL_r : ∀ u ∈ Q, q_L (-u.1, u.2) 0 0 = q_L u 0 0 ∧
      q_L (-u.1, u.2) 1 1 = q_L u 1 1 ∧ q_L (-u.1, u.2) 0 1 = -q_L u 0 1 := by
    intro u hu
    let S₃ : Mat := Matrix.diagonal ![1, -1, -1]
    let S₂ : WeylMap.BaseMat := Matrix.diagonal ![1, -1]
    have hS₃_sq : S₃ * S₃ = 1 := diag_fin3_sq_one (by norm_num) (by norm_num) (by norm_num)
    have hS₃_t : S₃ᵀ = S₃ := Matrix.diagonal_transpose _
    have hS₂_t : S₂ᵀ = S₂ := Matrix.diagonal_transpose _
    have hP_m : Pt (-u.1, u.2) = S₃ * Pt u * S₂ := by
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply];
         simp only [Pt, Matrix.of_apply, vec3_0, vec3_1, vec3_2, vec2_0, vec2_1, neg_sq]; ring)
    have hB_m : B_col (-u.1, u.2) = S₂ * B_col u * S₂ := by
      refine fin2_ext ?_ ?_ ?_ ?_ <;>
        (dsimp only [S₂]; rw [diag_mul_mul_diag_apply];
         simp only [B_col, Matrix.of_apply, vec2_0, vec2_1];
         rw [neg_sq]; ring)
    have hq_m : q_L (-u.1, u.2) = S₂ * q_L u * S₂ := by
      dsimp only [q_L]
      rw [hB_m, hP_m, hGt_par_r u hu, matrix_inv_conj_involution hS₃_sq (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne,
        Matrix.transpose_mul, Matrix.transpose_mul, hS₃_t, hS₂_t]
      have hmid : S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂) =
          S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
        calc S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂)
            = S₂ * (Pt u)ᵀ * (S₃ * S₃) * (Gt u)⁻¹ * (S₃ * S₃) * Pt u * S₂ := by simp only [Matrix.mul_assoc]
          _ = S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
              rw [hS₃_sq, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmid, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hq_m]
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [S₂]; rw [diag_mul_mul_diag_apply];
       simp only [vec2_0, vec2_1]; ring)
  have hqL_s : ∀ u ∈ Q, q_L (u.1, -u.2) 0 0 = q_L u 0 0 ∧
      q_L (u.1, -u.2) 1 1 = q_L u 1 1 ∧ q_L (u.1, -u.2) 0 1 = -q_L u 0 1 := by
    intro u hu
    have hu0 := hsq_maps (hQ_sub_Q₁ hu)
    let S₃ : Mat := Matrix.diagonal ![-1, 1, -1]
    let S₂ : WeylMap.BaseMat := Matrix.diagonal ![-1, 1]
    have hS₃_sq : S₃ * S₃ = 1 := diag_fin3_sq_one (by norm_num) (by norm_num) (by norm_num)
    have hS₃_t : S₃ᵀ = S₃ := Matrix.diagonal_transpose _
    have hS₂_t : S₂ᵀ = S₂ := Matrix.diagonal_transpose _
    have hp01o : p01 (u.1 ^ 2, -u.2) = -p01 (u.1 ^ 2, u.2) := by simpa using hp01_odd _ hu0
    have hp11e : p11 (u.1 ^ 2, -u.2) = p11 (u.1 ^ 2, u.2) := by simpa using hp11_even _ hu0
    have hP00e : P_M_raw (u.1 ^ 2, -u.2) 0 0 = P_M_raw (u.1 ^ 2, u.2) 0 0 := hPM_par0 0 _ hu0
    have hP20e : P_M_raw (u.1 ^ 2, -u.2) 2 0 = P_M_raw (u.1 ^ 2, u.2) 2 0 := hPM_par0 2 _ hu0
    have hP21o : P_M_raw (u.1 ^ 2, -u.2) 2 1 = -P_M_raw (u.1 ^ 2, u.2) 2 1 := hPM_par1 2 _ hu0
    have hp10e : p10 (u.1 ^ 2, -u.2) = p10 (u.1 ^ 2, u.2) := hp10_even _ hu0
    have hP_m : Pt (u.1, -u.2) = S₃ * Pt u * S₂ := by
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_0, vec2_0, hP00e]; ring
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_0, vec2_1, hp01o]; ring
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_1, vec2_0, hp10e]; ring
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_1, vec2_1, hp11e]; ring
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_2, vec2_0, hP20e]; ring
      · dsimp only [S₃, S₂]; rw [diag_mul_mul_diag_apply]; simp only [Pt, Matrix.of_apply, vec3_2, vec2_1, hP21o]; ring
    have hBpar := collarSecRho_reflection_parity S hδ_p hγ_sm v hγ_refl hu0.2 (ρ := u.1 ^ 2)
    have hB_m : B_col (u.1, -u.2) = S₂ * B_col u * S₂ := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · dsimp only [S₂]; rw [diag_mul_mul_diag_apply]; simp only [B_col, Matrix.of_apply, vec2_0]; rw [hBpar.2.2.2.1]; ring
      · dsimp only [S₂]; rw [diag_mul_mul_diag_apply]; simp only [B_col, Matrix.of_apply, vec2_0, vec2_1]; rw [hBpar.2.2.2.2.1]; ring
      · dsimp only [S₂]; rw [diag_mul_mul_diag_apply]
        simp only [B_col, Matrix.of_apply, vec2_0, vec2_1]
        rw [S.g.symmetric (σρ (u.1 ^ 2, -u.2)), S.g.symmetric (σρ (u.1 ^ 2, u.2)), hBpar.2.2.2.2.1]; ring
      · dsimp only [S₂]; rw [diag_mul_mul_diag_apply]; simp only [B_col, Matrix.of_apply, vec2_1]; rw [hBpar.2.2.2.2.2]; ring
    have hq_m : q_L (u.1, -u.2) = S₂ * q_L u * S₂ := by
      dsimp only [q_L]
      rw [hB_m, hP_m, hGt_par_s u hu, matrix_inv_conj_involution hS₃_sq (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne,
        Matrix.transpose_mul, Matrix.transpose_mul, hS₃_t, hS₂_t]
      have hmid : S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂) =
          S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
        calc S₂ * ((Pt u)ᵀ * S₃) * (S₃ * (Gt u)⁻¹ * S₃) * (S₃ * Pt u * S₂)
            = S₂ * (Pt u)ᵀ * (S₃ * S₃) * (Gt u)⁻¹ * (S₃ * S₃) * Pt u * S₂ := by simp only [Matrix.mul_assoc]
          _ = S₂ * ((Pt u)ᵀ * (Gt u)⁻¹ * Pt u) * S₂ := by
              rw [hS₃_sq, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmid, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hq_m]
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [S₂]; rw [diag_mul_mul_diag_apply];
       simp only [vec2_0, vec2_1]; ring)
  -- Regularity and Schur identity on `V := (0, a) × (0, a)`
  have hσ_reg : ∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a, σ u ∈ regularExterior S := by
    intro u hu
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩
    have hdet_eq : (S.killingGram (σ u)).det = (u.1 * u.2) ^ 2 * (Gt u).det := by
      have h1 : (G_p (u.1 ^ 2, u.2)).det = (S.killingGram (σ u)).det := by
        simp [G_p, σ, σρ, collarSecSq, Matrix.det_mul, Matrix.det_transpose, hM_det]
      rw [← h1, hGt_fac u (hQ_sub_Q₁ huQ), Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      simp [Fin.prod_univ_three]; ring
    exact killingGram_regular_of_det_neg
      (S.sliceCollar_pos_mem_exterior (u.1 ^ 2) (γ_p u.2) (sq_pos_of_pos hu.1.1))
      (by
        rw [hdet_eq]
        exact mul_neg_of_pos_of_neg (sq_pos_of_pos (mul_pos hu.1.1 hu.2.1))
          (hGt_det_neg_Q₂ u (hQ_sub_Q₂ huQ)))
  have hqL_schur : ∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a,
      q_L u =
        (Matrix.of fun r s =>
          S.g.form (σ u)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis s))) -
        (Matrix.of fun i r =>
          S.g.form (σ u) (killingVec S i (σ u))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r)))ᵀ *
          (S.killingGram (σ u))⁻¹ *
          (Matrix.of fun i r =>
            S.g.form (σ u) (killingVec S i (σ u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis r))) := by
    intro u hu
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩
    have hu0 := hsq_maps (hQ_sub_Q₁ huQ)
    obtain ⟨hd0, hd1⟩ := collarSecSq_derivs S hγ_sm hu0.2 (r := u.1)
    have hd0' : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 0) =
        (2 * u.1) • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 0) := by
      simpa only [σ, σρ, Prod.mk.eta] using hd0
    have hd1' : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σρ (u.1 ^ 2, u.2) (planeBasis 1) := by
      simpa only [σ, σρ, Prod.mk.eta] using hd1
    have hB_eq : B_col u = Matrix.of fun a b =>
        S.g.form (σ u) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis b)) := by
      refine fin2_ext ?_ ?_ ?_ ?_
      · simp only [B_col, Matrix.of_apply, vec2_0, hd0', map_smul, _root_.smul_apply, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]; ring
      · simp only [B_col, Matrix.of_apply, vec2_0, vec2_1, hd0', hd1', map_smul, _root_.smul_apply, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]
      · simp only [B_col, Matrix.of_apply, vec2_0, vec2_1, hd0', hd1', map_smul, smul_eq_mul]
        dsimp only [σ, σρ, collarSecSq]
      · simp only [B_col, Matrix.of_apply, vec2_1, hd1']
        dsimp only [σ, σρ, collarSecSq]
    let P_raw : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a =>
      S.g.form (σ u) (killingVec S i (σ u)) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis a))
    have hMP_eq : Mᵀ * P_raw = Matrix.diagonal ![u.1, u.2, 1] * Pt u := by
      have hlhs : ∀ (i : Fin 3) (a : Fin 2),
          (Mᵀ * P_raw) i a = (if a = 0 then 2 * u.1 else 1) * P_M_raw (u.1 ^ 2, u.2) i a := by
        intro i a
        match a with
        | 0 =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply, P_raw, P_M_raw, Matrix.of_apply,
            ↓reduceIte, hd0', map_smul, smul_eq_mul, Finset.mul_sum]
          dsimp only [σ, σρ, collarSecSq]
          refine Finset.sum_congr rfl fun k _ => by ring
        | 1 =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply, P_raw, P_M_raw, Matrix.of_apply,
            Fin.reduceEq, ↓reduceIte, one_mul, hd1']
          rfl
      refine fin32_ext ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_0, vec2_0, ↓reduceIte]; ring
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_0, vec2_1, Fin.reduceEq, ↓reduceIte, one_mul]
        rw [hp01_eq (u.1 ^ 2, u.2) hu0]; ring
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_1, vec2_0, ↓reduceIte]
        rw [hp10_eq (u.1 ^ 2, u.2) hu0]; ring
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_1, vec2_1, Fin.reduceEq, ↓reduceIte, one_mul]
        rw [hp11_eq (u.1 ^ 2, u.2) hu0]
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_2, vec2_0, ↓reduceIte, one_mul]
      · rw [hlhs]; simp only [Matrix.diagonal_mul, Pt, Matrix.of_apply, vec3_2, vec2_1, Fin.reduceEq, ↓reduceIte, one_mul]
    have hG_det_ne : (S.killingGram (σ u)).det ≠ 0 :=
      (killingGram_det_neg_of_regular S (hσ_reg u hu)).ne
    have hD_det : (Matrix.diagonal (![u.1, u.2, 1] : Fin 3 → ℝ)).det ≠ 0 := by
      rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three, hu.1.1.ne', hu.2.1.ne']
    dsimp only [q_L]; rw [hB_eq]; congr 1
    calc (Pt u)ᵀ * (Gt u)⁻¹ * Pt u
        = (Matrix.diagonal ![u.1, u.2, 1] * Pt u)ᵀ *
            (Matrix.diagonal ![u.1, u.2, 1] * Gt u * Matrix.diagonal ![u.1, u.2, 1])⁻¹ *
            (Matrix.diagonal ![u.1, u.2, 1] * Pt u) :=
          (schur_cancel_diag (hGt_det_neg_Q₂ u (hQ_sub_Q₂ huQ)).ne (Matrix.diagonal_transpose _) hD_det).symm
      _ = (Mᵀ * P_raw)ᵀ * (G_p (u.1 ^ 2, u.2))⁻¹ * (Mᵀ * P_raw) := by
          rw [← hMP_eq, ← hGt_fac u (hQ_sub_Q₁ huQ)]
      _ = P_rawᵀ * (S.killingGram (σ u))⁻¹ * P_raw :=
          schur_basis_change hG_det_ne (by rw [hM_det]; exact one_ne_zero)
  -- Positive smooth `Y₀(r, u) := 2 * √(-det Gt(r, u))` and `y_ext(r, u) := r * u * Y₀(r, u)`
  let Y₀ : Plane → ℝ := fun u => 2 * Real.sqrt (-(Gt u).det)
  let y_ext : Plane → ℝ := fun u => u.1 * u.2 * Y₀ u
  have hY₀_sm : ContDiffOn ℝ ∞ Y₀ Q :=
    contDiffOn_const.mul
      (((hGt_det_sm.mono hQ_sub_Q₁).neg).sqrt fun u hu => neg_ne_zero.mpr (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu)).ne)
  have hY₀_pos : ∀ u ∈ Q, 0 < Y₀ u := fun u hu =>
    mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr (hGt_det_neg_Q₂ u (hQ_sub_Q₂ hu))))
  have hY₀_even_r : ∀ u ∈ Q, Y₀ (-u.1, u.2) = Y₀ u := fun u hu => by
    dsimp only [Y₀]
    rw [hGt_par_r u hu, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hY₀_even_s : ∀ u ∈ Q, Y₀ (u.1, -u.2) = Y₀ u := fun u hu => by
    dsimp only [Y₀]
    rw [hGt_par_s u hu, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hy_sm : ContDiffOn ℝ ∞ y_ext Q := (contDiffOn_fst.mul contDiffOn_snd).mul hY₀_sm
  have hy_r : ∀ u ∈ Q, y_ext (-u.1, u.2) = -y_ext u := fun u hu => by
    dsimp only [y_ext]; rw [hY₀_even_r u hu]; ring
  have hy_s : ∀ u ∈ Q, y_ext (u.1, -u.2) = -y_ext u := fun u hu => by
    dsimp only [y_ext]; rw [hY₀_even_s u hu]; ring
  have hy_eq : ∀ u ∈ Ioo 0 a ×ˢ Ioo 0 a, y_ext u = yB S c1 (c1.proj (σ u)) := fun u hu => by
    have huQ : u ∈ Q := ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩
    have hdet_eq : (S.killingGram (σ u)).det = (u.1 * u.2) ^ 2 * (Gt u).det := by
      have h1 : (G_p (u.1 ^ 2, u.2)).det = (S.killingGram (σ u)).det := by
        simp [G_p, σ, σρ, collarSecSq, Matrix.det_mul, Matrix.det_transpose, hM_det]
      rw [← h1, hGt_fac u (hQ_sub_Q₁ huQ), Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      simp [Fin.prod_univ_three]; ring
    rw [← yM_eq_yB S c1 (hσ_reg u hu), yM]
    change u.1 * u.2 * (2 * Real.sqrt (-(Gt u).det)) = 2 * Real.sqrt (-(S.killingGram (σ u)).det)
    rw [hdet_eq, show -((u.1 * u.2) ^ 2 * (Gt u).det) = (u.1 * u.2) ^ 2 * (-(Gt u).det) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hu.1.1 hu.2.1).le]; ring
  have hσ_sm_V : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 a ×ˢ Ioo 0 a) :=
    (collarSecSq_smooth S hγ_sm).mono fun u hu =>
      ⟨trivial, (hQ_sub_Q₁ ⟨⟨by linarith [hu.1.1, ha_pos], hu.1.2⟩, ⟨by linarith [hu.2.1, ha_pos], hu.2.2⟩⟩).2⟩
  -- Apply `quadrant_hodgeStar_extend`!
  obtain ⟨τ, x_ext, hτ, hx_sm, hx_even, hx_eq, hx_hodge, hx_r_bdy, hx_s_bdy⟩ :=
    quadrant_hodgeStar_extend raw ha_pos ha_pos hσ_sm_V hσ_reg
      (fun i j => (hqL_sm_Q₂ i j).mono hQ_sub_Q₂) hqL_pos hqL_r hqL_s hqL_schur
      hy_sm hy_r hy_s hy_eq
  -- `orbitMapRaw raw (σ (r, u)) = (r * u * Y₀ (r, u), x_ext (r, u))` on `(0, a) × [0, a)`!
  have horb_eq : ∀ r ∈ Ioo 0 a, ∀ u ∈ Ico 0 a,
      orbitMapRaw raw (σ (r, u)) = (r * u * Y₀ (r, u), x_ext (r, u)) := by
    intro r hr u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · -- Extend from `u > 0` to `u = 0` by continuity of `orbitMapRaw raw` on `S.exterior`!
      have hσ_ext : σ (r, 0) ∈ S.exterior := S.sliceCollar_pos_mem_exterior (r ^ 2) (γ_p 0) (sq_pos_of_pos hr.1)
      have hσ_cont : ContinuousAt (fun t : ℝ => σ (r, t)) 0 :=
        ((collarSecSq_smooth S hγ_sm).contMDiffAt
          (((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo).mem_nhds ⟨trivial, ⟨by linarith, hδ_p⟩⟩)).continuousAt.comp
            (continuousAt_pair_right r 0)
      have h1 : Tendsto (fun t : ℝ => orbitMapRaw raw (σ (r, t))) (𝓝[>] (0 : ℝ)) (𝓝 (orbitMapRaw raw (σ (r, 0)))) :=
        (ContinuousAt.comp (g := orbitMapRaw raw) (f := fun t : ℝ => σ (r, t))
          ((orbitMapRaw_continuousOn raw).continuousAt ((isOpen_exterior S).mem_nhds hσ_ext))
          hσ_cont).tendsto.mono_left nhdsWithin_le_nhds
      have hr0_Q : (r, 0) ∈ Q := ⟨⟨by linarith [hr.1, ha_pos], hr.2⟩, ⟨by linarith, ha_pos⟩⟩
      have h2 : Tendsto (fun t : ℝ => (r * t * Y₀ (r, t), x_ext (r, t))) (𝓝[>] (0 : ℝ))
          (𝓝 (r * 0 * Y₀ (r, 0), x_ext (r, 0))) := by
        have hc := ((hy_sm.prodMk hx_sm).continuousOn.continuousAt (hQ_open.mem_nhds hr0_Q)).comp
          (continuousAt_pair_right r 0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun t : ℝ => orbitMapRaw raw (σ (r, t))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t => (r * t * Y₀ (r, t), x_ext (r, t)) := by
        filter_upwards [Ioo_mem_nhdsGT ha_pos] with t ht
        rw [orbitMapRaw_eq_on_regular raw (hσ_reg (r, t) ⟨hr, ht⟩)]
        exact Prod.ext (hy_eq (r, t) ⟨hr, ht⟩).symm (hx_eq (r, t) ⟨hr, ht⟩).symm
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
    · rw [orbitMapRaw_eq_on_regular raw (hσ_reg (r, u) ⟨hr, ⟨hu_pos, hu.2⟩⟩)]
      exact Prod.ext (hy_eq (r, u) ⟨hr, ⟨hu_pos, hu.2⟩⟩).symm (hx_eq (r, u) ⟨hr, ⟨hu_pos, hu.2⟩⟩).symm
  -- `gramRaw raw (0, x_ext (0, 0)) = S.killingGram (S.horizonEmb (γ_p 0))` via `quadrant_halfDisk_surj`!
  have hgram_pole : gramRaw raw (0, x_ext (0, 0)) = S.killingGram (S.horizonEmb (γ_p 0)) := by
    apply gramRaw_eq_of_tendsto
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hG_cont : ContinuousAt (fun p : Plane => S.killingGram (σ p) i j) (0, 0) :=
      (killingGram_comp_smooth S (collarSecSq_smooth S hγ_sm) i j).continuousOn.continuousAt
        (((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo).mem_nhds ⟨trivial, ⟨by linarith, hδ_p⟩⟩)
    obtain ⟨δ_G, hδG_pos, hδG⟩ := Metric.continuousAt_iff.mp hG_cont η hη
    let ε_q : ℝ := min (a / 2) (δ_G / 2)
    have hεq_pos : 0 < ε_q := lt_min (half_pos ha_pos) (half_pos hδG_pos)
    have hεq_le : ε_q ≤ min a a := by
      rw [min_self]; exact (min_le_left _ _).trans (by linarith)
    obtain ⟨ρ_d, hρd_pos, hsurj⟩ := quadrant_halfDisk_surj ha_pos ha_pos hτ
      (fun i j => (hqL_sm_Q₂ i j).mono hQ_sub_Q₂) hqL_pos hqL_r hqL_s hY₀_sm
      (hY₀_pos (0, 0) ⟨⟨by linarith, ha_pos⟩, ⟨by linarith, ha_pos⟩⟩)
      hx_sm hx_even hx_hodge hεq_pos hεq_le
    refine ⟨ρ_d, hρd_pos, fun w hw_pos hw_dist => ?_⟩
    obtain ⟨p, hp_eps, hp_y, hp_x⟩ := hsurj w hw_pos hw_dist
    have hp_V : p ∈ Ioo 0 a ×ˢ Ioo 0 a :=
      ⟨⟨hp_eps.1.1, hp_eps.1.2.trans_le ((min_le_left _ _).trans (by linarith))⟩,
       ⟨hp_eps.2.1, hp_eps.2.2.trans_le ((min_le_left _ _).trans (by linarith))⟩⟩
    have hreg := hσ_reg p hp_V
    have hweyl : (weylMapB raw.nhc (c1.proj (σ p))).1 = w :=
      Prod.ext ((hy_eq p hp_V).symm.trans hp_y) ((hx_eq p hp_V).symm.trans hp_x)
    have hinv : raw.weylInv w = c1.proj (σ p) := by rw [← hweyl]; exact raw.weylInv_left _
    rw [hinv, c1.gramOnB_eq _ hreg]
    have hp_dist : dist p (0, 0) < δ_G := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : p.1 < δ_G := hp_eps.1.2.trans_le ((min_le_right _ _).trans (by linarith))
      have h2 : p.2 < δ_G := hp_eps.2.2.trans_le ((min_le_right _ _).trans (by linarith))
      exact ⟨by simpa [Real.dist_eq, abs_of_pos hp_eps.1.1] using h1,
             by simpa [Real.dist_eq, abs_of_pos hp_eps.2.1] using h2⟩
    have hσ0 : σ (0, 0) = S.horizonEmb (γ_p 0) := by
      dsimp only [σ, collarSecSq, collarSecRho]; rw [show (0 : ℝ) ^ 2 = 0 by ring, sliceCollar_hcMk_zero]
    simpa only [hσ0] using hδG hp_dist
  -- Derivative signs along `r = 0, u > 0` and `u = 0, r > 0`
  have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hdx_hor : ∀ u ∈ Ioo 0 a, 0 < τ * WeylMap.partialP 1 x_ext (0, u) := by
    intro u hu
    have h0u_Q : (0, u) ∈ Q := ⟨⟨by linarith, ha_pos⟩, ⟨by linarith [hu.1, ha_pos], hu.2⟩⟩
    rw [hx_s_bdy u h0u_Q.2]
    have hdy0 : WeylMap.partialP 0 y_ext (0, u) = u * Y₀ (0, u) := by
      have hf_at : ContDiffAt ℝ ∞ (fun r : ℝ => Y₀ (r, u)) 0 :=
        ContDiffAt.comp (g := Y₀) (f := fun r : ℝ => (r, u)) 0
          (hY₀_sm.contDiffAt (hQ_open.mem_nhds h0u_Q)) (contDiffAt_pair_left 0 u)
      have hd : HasDerivAt (fun r : ℝ => y_ext (r, u)) (u * Y₀ (0, u)) 0 := by
        have hm := ((hasDerivAt_id' (0 : ℝ)).mul_const u).fun_mul (hf_at.differentiableAt (by simp)).hasDerivAt
        exact hm.congr_deriv (by ring)
      have hlin : HasDerivAt (fun r : ℝ => (r, u)) (planeBasis 0) 0 := hasDerivAt_pair_left 0 u
      have hcomp := ((hy_sm.contDiffAt (hQ_open.mem_nhds h0u_Q)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hlin
      exact hcomp.unique hd
    rw [hdy0]
    have hrew : τ * (τ * Real.sqrt (q_L (0, u) 1 1 / q_L (0, u) 0 0) * (u * Y₀ (0, u))) =
        Real.sqrt (q_L (0, u) 1 1 / q_L (0, u) 0 0) * (u * Y₀ (0, u)) := by
      calc _ = (τ * τ) * Real.sqrt (q_L (0, u) 1 1 / q_L (0, u) 0 0) * (u * Y₀ (0, u)) := by ring
        _ = _ := by rw [hτsq, one_mul]
    rw [hrew]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (hqL_pos (0, u) h0u_Q).pos11 (hqL_pos (0, u) h0u_Q).pos00))
      (mul_pos hu.1 (hY₀_pos (0, u) h0u_Q))
  have hdx_ax : ∀ r ∈ Ioo 0 a, τ * WeylMap.partialP 0 x_ext (r, 0) < 0 := by
    intro r hr
    have hr0_Q : (r, 0) ∈ Q := ⟨⟨by linarith [hr.1, ha_pos], hr.2⟩, ⟨by linarith, ha_pos⟩⟩
    rw [hx_r_bdy r hr0_Q.1]
    have hdy1 : WeylMap.partialP 1 y_ext (r, 0) = r * Y₀ (r, 0) := by
      have hf_at : ContDiffAt ℝ ∞ (fun u : ℝ => Y₀ (r, u)) 0 :=
        ContDiffAt.comp (g := Y₀) (f := fun u : ℝ => (r, u)) 0
          (hY₀_sm.contDiffAt (hQ_open.mem_nhds hr0_Q)) (contDiffAt_pair_right r 0)
      have hd : HasDerivAt (fun u : ℝ => y_ext (r, u)) (r * Y₀ (r, 0)) 0 := by
        have hm := ((hasDerivAt_id' (0 : ℝ)).const_mul r).fun_mul (hf_at.differentiableAt (by simp)).hasDerivAt
        exact hm.congr_deriv (by ring)
      have hlin : HasDerivAt (fun u : ℝ => (r, u)) (planeBasis 1) 0 := hasDerivAt_pair_right r 0
      have hcomp := ((hy_sm.contDiffAt (hQ_open.mem_nhds hr0_Q)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hlin
      exact hcomp.unique hd
    rw [hdy1]
    have hrew : τ * (-τ * Real.sqrt (q_L (r, 0) 0 0 / q_L (r, 0) 1 1) * (r * Y₀ (r, 0))) =
        -(Real.sqrt (q_L (r, 0) 0 0 / q_L (r, 0) 1 1) * (r * Y₀ (r, 0))) := by
      calc _ = -((τ * τ) * Real.sqrt (q_L (r, 0) 0 0 / q_L (r, 0) 1 1) * (r * Y₀ (r, 0))) := by ring
        _ = _ := by rw [hτsq, one_mul]
    rw [hrew]
    exact neg_lt_zero.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos (hqL_pos (r, 0) hr0_Q).pos00 (hqL_pos (r, 0) hr0_Q).pos11))
      (mul_pos hr.1 (hY₀_pos (r, 0) hr0_Q)))
  -- Non-corner open-axis properties along `(r, 0)` for `r ∈ (0, a)`
  have hax_props : ∀ r ∈ Ioo 0 a,
      σ (r, 0) ∈ S.exterior ∧ σ (r, 0) ∉ regularExterior S ∧
      ¬(S.Φ₁ (σ (r, 0)) = 0 ∧ S.Φ₂ (σ (r, 0)) = 0) ∧
      (v.1 : ℝ) • S.Φ₁ (σ (r, 0)) + (v.2 : ℝ) • S.Φ₂ (σ (r, 0)) = 0 := by
    intro r hr
    have hr0_Q : (r, 0) ∈ Q := ⟨⟨by linarith [hr.1, ha_pos], hr.2⟩, ⟨by linarith, ha_pos⟩⟩
    have hv0 : (v.1 : ℝ) • S.Φ₁ (σ (r, 0)) + (v.2 : ℝ) • S.Φ₂ (σ (r, 0)) = 0 := hcol_v (r ^ 2)
    have hnotreg : σ (r, 0) ∉ regularExterior S := fun hreg => by
      have hc := hreg.2 ![(v.1 : ℝ), (v.2 : ℝ)] (by simpa using hv0)
      have hv1 : v.1 = 0 := Int.cast_eq_zero.mp (congrFun hc 0)
      have hv2 : v.2 = 0 := Int.cast_eq_zero.mp (congrFun hc 1)
      have hgcd : Int.gcd v.1 v.2 = 1 := hv_prim
      rw [hv1, hv2] at hgcd; norm_num at hgcd
    have hnotc : ¬(S.Φ₁ (σ (r, 0)) = 0 ∧ S.Φ₂ (σ (r, 0)) = 0) := by
      rintro ⟨h1, h2⟩
      have hpos := hG22_pos_Q₂ (r, 0) (hQ_sub_Q₂ hr0_Q)
      have hG22_zero : G_p (r ^ 2, 0) 2 2 = 0 := by
        have h1' : S.Φ₁ (σρ (r ^ 2, 0)) = 0 := h1
        have h2' : S.Φ₂ (σρ (r ^ 2, 0)) = 0 := h2
        simp [G_p, M, Matrix.mul_apply, Fin.sum_univ_three, killingGram_apply, killingVec,
          h1', h2', ContinuousLinearMap.map_zero]
      linarith
    exact ⟨S.sliceCollar_pos_mem_exterior (r ^ 2) (γ_p 0) (sq_pos_of_pos hr.1), hnotreg, hnotc, hv0⟩
  exact ⟨a, a, τ, Y₀, x_ext, ha_pos, ha_pos, ha_le_δp, hτ, hY₀_sm, hx_sm,
    hY₀_pos (0, 0) ⟨⟨by linarith, ha_pos⟩, ⟨by linarith, ha_pos⟩⟩,
    hσ_reg, horb_eq, hgram_pole, hdx_hor, hdx_ax, hax_props⟩

/-! ## 5. Global Patching Along `[0, L_H]` and Main Nondegenerate Package -/

/-- **Nondegenerate horizon (`0 < S.κ`) raw boundary package**:
yields `x_min < x_max` such that:
- every `q : S.H` has a limit `(0, x_H)` with `x_H ∈ [x_min, x_max]` from `S.exterior`,
- every `x ∈ (x_min, x_max)` satisfies `WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] x`,
- and one of the two coupled pole-orientation branches holds (matching `GlobalWeylMapData.horizon_poles`,
  `gram_pullback_horizon_poles`, and adjacent open-axis stabilizers `{c1.vL_hor, c1.vR_hor}`). -/
theorem nondegenerate_horizon_boundary_data {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) (hκ : 0 < S.κ) :
    let hm := c1.horizonMeridian
    ∃ x_min x_max : ℝ,
      x_min < x_max ∧
      (∀ q : S.H, ∃ x_H ∈ Icc x_min x_max,
        Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_H))) ∧
      (∀ x ∈ Ioo x_min x_max, WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] x) ∧
      (((∀ q : S.H, hm.s q = 0 →
          Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_min))) ∧
        (∀ q : S.H, hm.s q = hm.L_H →
          Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_max))) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2)
          (𝓝[>] 0) (End.left.germ x_min) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2)
          (𝓝[>] 0) (End.right.germ x_max) ∧
        gramRaw raw (0, x_min) = S.killingGram (S.horizonEmb (hm.γ 0)) ∧
        gramRaw raw (0, x_max) = S.killingGram (S.horizonEmb (hm.γ hm.L_H)) ∧
        (∀ η > 0, ∃ pL pR : S.M,
          pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
          (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_min - η) x_min ∧
          (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_max (x_max + η) ∧
          pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
          ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
          (c1.vL_hor.1 : ℝ) • S.Φ₁ pL + (c1.vL_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
          (c1.vR_hor.1 : ℝ) • S.Φ₁ pR + (c1.vR_hor.2 : ℝ) • S.Φ₂ pR = 0)) ∨
       ((∀ q : S.H, hm.s q = 0 →
          Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_max))) ∧
        (∀ q : S.H, hm.s q = hm.L_H →
          Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_min))) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2)
          (𝓝[>] 0) (End.right.germ x_max) ∧
        Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2)
          (𝓝[>] 0) (End.left.germ x_min) ∧
        gramRaw raw (0, x_max) = S.killingGram (S.horizonEmb (hm.γ 0)) ∧
        gramRaw raw (0, x_min) = S.killingGram (S.horizonEmb (hm.γ hm.L_H)) ∧
        (∀ η > 0, ∃ pL pR : S.M,
          pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
          (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_min - η) x_min ∧
          (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_max (x_max + η) ∧
          pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
          ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
          (c1.vR_hor.1 : ℝ) • S.Φ₁ pL + (c1.vR_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
          (c1.vL_hor.1 : ℝ) • S.Φ₁ pR + (c1.vL_hor.2 : ℝ) • S.Φ₂ pR = 0))) := by
  intro hm
  let L : ℝ := hm.L_H
  have hL_pos : 0 < L := hm.L_H_pos
  let δ_p : ℝ := min hm.ε L / 2
  have hδp_pos : 0 < δ_p := half_pos (lt_min hm.ε_pos hL_pos)
  have hδp_lt_ε : δ_p < hm.ε := lt_of_lt_of_le (half_lt_self (lt_min hm.ε_pos hL_pos)) (min_le_left _ _)
  have hδp_lt_L : δ_p < L := lt_of_lt_of_le (half_lt_self (lt_min hm.ε_pos hL_pos)) (min_le_right _ _)
  have hpoles := sliceCollar_poles_invariant c1
  -- Left pole chart (`γ_L = hm.γ` on `(-δ_p, δ_p)`)
  have hγL_sub : Ioo (-δ_p) δ_p ⊆ Ioo (-hm.ε) (L + hm.ε) := fun t ht =>
    ⟨by linarith [ht.1, hδp_lt_ε], by linarith [ht.2, hδp_lt_L, hm.ε_pos]⟩
  obtain ⟨aL, bL, τL, Y₀L, xL, haL_pos, hbL_pos, hbL_le, hτL, hY₀L_sm, hxL_sm, _,
      _, horbL, hgramL, hdxL_hor, hdxL_ax, haxL_props⟩ :=
    nondeg_pole_local raw hκ c1.vL_hor c1.vL_hor_prim hm.γ hδp_pos
      (hm.γ_smooth.mono hγL_sub)
      (fun t ht => hm.γ_orth₁ t (hγL_sub ht))
      (fun t ht => hm.γ_orth₂ t (hγL_sub ht))
      (fun t ht => hm.γ_unit_speed t (hγL_sub ht))
      (fun t ht => hm.γ_reflect_left t (ht.trans hδp_lt_ε))
      hpoles.2.1
      (fun u_c hu => (horizon_pole_transverse_pos c1 hu (exists_unimodular_complement c1.vR_hor_prim).choose_spec).1)
  -- Right pole chart (`γ_R u = hm.γ (L - u)` on `(-δ_p, δ_p)`)
  let γR : ℝ → S.H := fun u => hm.γ (L - u)
  have hγR_maps : MapsTo (fun u : ℝ => L - u) (Ioo (-δ_p) δ_p) (Ioo (-hm.ε) (L + hm.ε)) := fun u hu =>
    ⟨by linarith [hu.2, hδp_lt_L, hm.ε_pos], by linarith [hu.1, hδp_lt_ε]⟩
  have hγR_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γR (Ioo (-δ_p) δ_p) :=
    hm.γ_smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hγR_maps
  have hγR_vel : ∀ t ∈ Ioo (-δ_p) δ_p,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γR) t (1 : ℝ) : Coord5) =
      -(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) (L - t) (1 : ℝ) : Coord5) := by
    intro t ht
    have hfun : S.horizonEmb ∘ γR = (S.horizonEmb ∘ hm.γ) ∘ fun u : ℝ => L - u := rfl
    have hhm_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) (L - t) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ hm.γ) (Ioo (-hm.ε) (L + hm.ε)) := by
        have heq : S.horizonEmb ∘ hm.γ = fun s => S.sliceCollar.map (hcMk 0 (hm.γ s)) := by
          funext s; exact (sliceCollar_hcMk_zero S (hm.γ s)).symm
        rw [heq]
        exact S.sliceCollar.embedded.contMDiff.comp_contMDiffOn
          (contMDiffOn_hcMk contMDiffOn_const hm.γ_smooth)
      exact (h1.contMDiffAt (isOpen_Ioo.mem_nhds (hγR_maps ht))).mdifferentiableAt (by simp)
    have hsub_d : HasDerivAt (fun u : ℝ => L - u) (-1 : ℝ) t :=
      ((hasDerivAt_const t L).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp t hhm_diff hsub_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have hsub_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => L - u) t (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]; change fderiv ℝ (fun u : ℝ => L - u) t (1 : ℝ) = -1
      rw [hsub_d.hasFDerivAt.fderiv]; simp
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γR) t (1 : ℝ) : Coord5) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) (L - t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => L - u) t (1 : ℝ)) : Coord5) at hcomp
    rw [hsub_mf, show (-1 : ℝ) = -(1 : ℝ) from rfl, map_neg] at hcomp
    exact hcomp
  obtain ⟨aR, bR, τR, Y₀R, xR, haR_pos, hbR_pos, hbR_le, hτR, hY₀R_sm, hxR_sm, _,
      _, horbR, hgramR, hdxR_hor, hdxR_ax, haxR_props⟩ :=
    nondeg_pole_local raw hκ c1.vR_hor c1.vR_hor_prim γR hδp_pos hγR_sm
      (fun t ht => by
        dsimp only [γR]; rw [hγR_vel t ht, S.g.symmetric, map_neg, S.g.symmetric]
        linarith [hm.γ_orth₁ (L - t) (hγR_maps ht)])
      (fun t ht => by
        dsimp only [γR]; rw [hγR_vel t ht, S.g.symmetric, map_neg, S.g.symmetric]
        linarith [hm.γ_orth₂ (L - t) (hγR_maps ht)])
      (fun t ht => by
        dsimp only [γR]
        rw [hγR_vel t ht, map_neg, S.g.symmetric, map_neg, S.g.symmetric, neg_neg]
        exact hm.γ_unit_speed (L - t) (hγR_maps ht))
      (fun t ht => by
        dsimp only [γR]
        have h := hm.γ_reflect_right (-t) (by rw [abs_neg]; exact ht.trans hδp_lt_ε)
        simpa [sub_eq_add_neg] using h)
      (fun ρ => by
        have htr : ∀ (q : S.H) (_ : q = hm.γ L),
            (c1.vR_hor.1 : ℝ) • S.Φ₁ (S.sliceCollar.map (hcMk ρ q)) +
            (c1.vR_hor.2 : ℝ) • S.Φ₂ (S.sliceCollar.map (hcMk ρ q)) = 0 := by
          rintro _ rfl; exact hpoles.2.2.2 ρ
        exact htr (γR 0) (by simp [γR]))
      (fun u_c hu => by
        have htr : ∀ (q : S.H) (_ : q = hm.γ L),
            0 < S.g.form (S.horizonEmb q)
              ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb q))
              ((u_c.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (u_c.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
          rintro _ rfl
          exact (horizon_pole_transverse_pos c1 (exists_unimodular_complement c1.vL_hor_prim).choose_spec hu).2
        exact htr (γR 0) (by simp [γR]))
  -- Canonical boundary height function `xH s := limUnder (𝓝[>] 0) (fun r => (orbitMapRaw raw (collarSecSq S hm.γ (r, s))).2)`
  let σ := collarSecSq S hm.γ
  let xH : ℝ → ℝ := fun s => limUnder (𝓝[>] (0 : ℝ)) (fun r => (orbitMapRaw raw (σ (r, s))).2)
  have hQ_open_L : IsOpen (Ioo (-aL) aL ×ˢ Ioo (-bL) bL) := isOpen_Ioo.prod isOpen_Ioo
  have hQ_open_R : IsOpen (Ioo (-aR) aR ×ˢ Ioo (-bR) bR) := isOpen_Ioo.prod isOpen_Ioo
  have hxH_left : ∀ s ∈ Ico 0 bL, xH s = xL (0, s) := fun s hs => by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    have h0s : (0, s) ∈ Ioo (-aL) aL ×ˢ Ioo (-bL) bL :=
      ⟨⟨by linarith, haL_pos⟩, ⟨by linarith [hs.1, hbL_pos], hs.2⟩⟩
    have ht : Tendsto (fun r => xL (r, s)) (𝓝[>] (0 : ℝ)) (𝓝 (xL (0, s))) :=
      (ContinuousAt.comp (g := xL) (f := fun r : ℝ => (r, s))
        (hxL_sm.continuousOn.continuousAt (hQ_open_L.mem_nhds h0s))
        (continuousAt_pair_left 0 s)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun r => (orbitMapRaw raw (σ (r, s))).2) =ᶠ[𝓝[>] (0 : ℝ)] fun r => xL (r, s) := by
      filter_upwards [Ioo_mem_nhdsGT haL_pos] with r hr
      exact congrArg Prod.snd (horbL r hr s hs)
    exact (ht.congr' hev.symm).limUnder_eq
  have hxH_right : ∀ u ∈ Ico 0 bR, xH (L - u) = xR (0, u) := fun u hu => by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    have h0u : (0, u) ∈ Ioo (-aR) aR ×ˢ Ioo (-bR) bR :=
      ⟨⟨by linarith, haR_pos⟩, ⟨by linarith [hu.1, hbR_pos], hu.2⟩⟩
    have ht : Tendsto (fun r => xR (r, u)) (𝓝[>] (0 : ℝ)) (𝓝 (xR (0, u))) :=
      (ContinuousAt.comp (g := xR) (f := fun r : ℝ => (r, u))
        (hxR_sm.continuousOn.continuousAt (hQ_open_R.mem_nhds h0u))
        (continuousAt_pair_left 0 u)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun r => (orbitMapRaw raw (σ (r, L - u))).2) =ᶠ[𝓝[>] (0 : ℝ)] fun r => xR (r, u) := by
      filter_upwards [Ioo_mem_nhdsGT haR_pos] with r hr
      exact congrArg Prod.snd (horbR r hr u hu)
    exact (ht.congr' hev.symm).limUnder_eq
  -- Open-horizon local properties of `xH` on `Ioo 0 L`
  have hopen_loc : ∀ s₀ ∈ Ioo 0 L, ∃ δ τ, 0 < δ ∧ Ioo (s₀ - δ) (s₀ + δ) ⊆ Ioo 0 L ∧
      (τ = 1 ∨ τ = -1) ∧
      (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), DifferentiableAt ℝ xH s ∧ 0 < τ * deriv xH s ∧
        WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] (xH s)) ∧
      (∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
        ∀ q : S.H, hm.s q = s →
          Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, xH s))) := by
    intro s₀ hs₀
    obtain ⟨a, δ, τ, y_ext, x_ext, ha_pos, hδ_pos, hI_sub, hτ, hy_sm, hx_sm, hy0, horb_op, hdx_rod⟩ :=
      nondeg_open_horizon_local raw hκ hs₀
    have hQ_op : IsOpen (Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ)) := isOpen_Ioo.prod isOpen_Ioo
    have hxH_op : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), xH s = x_ext (0, s) := fun s hs => by
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      have h0s : (0, s) ∈ Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ) := ⟨⟨by linarith, ha_pos⟩, hs⟩
      have ht : Tendsto (fun r => x_ext (r, s)) (𝓝[>] (0 : ℝ)) (𝓝 (x_ext (0, s))) :=
        (ContinuousAt.comp (g := x_ext) (f := fun r : ℝ => (r, s))
          (hx_sm.continuousOn.continuousAt (hQ_op.mem_nhds h0s))
          (continuousAt_pair_left 0 s)).tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun r => (orbitMapRaw raw (σ (r, s))).2) =ᶠ[𝓝[>] (0 : ℝ)] fun r => x_ext (r, s) := by
        filter_upwards [Ioo_mem_nhdsGT ha_pos] with r hr
        exact congrArg Prod.snd (horb_op (r, s) ⟨hr, hs⟩).2
      exact (ht.congr' hev.symm).limUnder_eq
    refine ⟨δ, τ, hδ_pos, hI_sub, hτ, fun s hs => ?_, fun s hs q hqs => ?_⟩
    · have h0s : (0, s) ∈ Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ) := ⟨⟨by linarith, ha_pos⟩, hs⟩
      have hlin : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (planeBasis 1) s :=
        hasDerivAt_pair_right 0 s
      have hd_ext : HasDerivAt (fun t : ℝ => x_ext (0, t)) (WeylMap.partialP 1 x_ext (0, s)) s :=
        ((hx_sm.contDiffAt (hQ_op.mem_nhds h0s)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin
      have hev : xH =ᶠ[𝓝 s] fun t => x_ext (0, t) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hxH_op t ht
      have hd_xH : HasDerivAt xH (WeylMap.partialP 1 x_ext (0, s)) s := hd_ext.congr_of_eventuallyEq hev
      refine ⟨hd_xH.differentiableAt, ?_, ?_⟩
      · rw [hd_xH.deriv]; exact (hdx_rod s hs).1
      · rw [hxH_op s hs]; exact (hdx_rod s hs).2
    · rw [Metric.tendsto_nhds]
      intro η hη
      have h0s : (0, s) ∈ Ioo (-a) a ×ˢ Ioo (s₀ - δ) (s₀ + δ) := ⟨⟨by linarith, ha_pos⟩, hs⟩
      have hF_cont : ContinuousAt (fun p : Plane => (y_ext p, x_ext p)) (0, s) :=
        (hy_sm.prodMk hx_sm).continuousOn.continuousAt (hQ_op.mem_nhds h0s)
      obtain ⟨r_c, hr_c_pos, hrc⟩ := Metric.continuousAt_iff.mp hF_cont η hη
      let δ_s : ℝ := min (r_c / 2) (min (s - (s₀ - δ)) ((s₀ + δ) - s) / 2)
      let δ_ρ : ℝ := (min (a / 2) (r_c / 2)) ^ 2
      have hδs_pos : 0 < δ_s := lt_min (half_pos hr_c_pos) (half_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2])))
      have hδρ_pos : 0 < δ_ρ := sq_pos_of_pos (lt_min (half_pos ha_pos) (half_pos hr_c_pos))
      obtain ⟨U, hU_open, hqU, hU_cov⟩ := nondeg_collar_nhds c1 hκ q hδρ_pos hδs_pos
      rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun p hpU hp_ext => ?_
      obtain ⟨ρ, hρ, s', _, hs'_dist, t, θ₁, θ₂, hEq⟩ := hU_cov p ⟨hpU, hp_ext⟩
      have hr_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
      have hr_lt_a : Real.sqrt ρ < a := by
        have h1 : Real.sqrt ρ < min (a / 2) (r_c / 2) := by
          rw [← Real.sqrt_sq (lt_min (half_pos ha_pos) (half_pos hr_c_pos)).le]
          exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
        exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (by linarith))
      have hr_lt_rc : Real.sqrt ρ < r_c := by
        have h1 : Real.sqrt ρ < min (a / 2) (r_c / 2) := by
          rw [← Real.sqrt_sq (lt_min (half_pos ha_pos) (half_pos hr_c_pos)).le]
          exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
        exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (by linarith))
      have hs'_I : s' ∈ Ioo (s₀ - δ) (s₀ + δ) := by
        rw [hqs] at hs'_dist
        have h1 : |s' - s| < min (s - (s₀ - δ)) ((s₀ + δ) - s) / 2 :=
          lt_of_lt_of_le hs'_dist (min_le_right _ _)
        have h2 := abs_lt.mp h1
        exact ⟨by linarith [h2.1, min_le_left (s - (s₀ - δ)) ((s₀ + δ) - s), hs.1],
               by linarith [h2.2, min_le_right (s - (s₀ - δ)) ((s₀ + δ) - s), hs.2]⟩
      have hcol_eq : S.sliceCollar.map (ρ, hm.γ s') = σ (Real.sqrt ρ, s') := by
        dsimp only [σ, collarSecSq, collarSecRho]; rw [Real.sq_sqrt hρ.1.le, hcMk_eq]
      have hcol_ext : σ (Real.sqrt ρ, s') ∈ S.exterior := (horb_op (Real.sqrt ρ, s') ⟨⟨hr_pos, hr_lt_a⟩, hs'_I⟩).1.1
      have horb_p : orbitMapRaw raw p = (y_ext (Real.sqrt ρ, s'), x_ext (Real.sqrt ρ, s')) := by
        rw [← hEq, hcol_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
          orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
        exact (horb_op (Real.sqrt ρ, s') ⟨⟨hr_pos, hr_lt_a⟩, hs'_I⟩).2
      have htarget : ((0 : ℝ), xH s) = (y_ext (0, s), x_ext (0, s)) :=
        Prod.ext (hy0 s hs).symm (hxH_op s hs)
      rw [horb_p, htarget]
      refine hrc ?_
      rw [Prod.dist_eq, max_lt_iff]
      rw [hqs] at hs'_dist
      exact ⟨by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_rc,
             by rw [Real.dist_eq]; exact lt_of_lt_of_le hs'_dist ((min_le_left _ _).trans (by linarith))⟩
  -- Global sign `τ_glob ∈ {1, -1}` on connected `(0, L)`: matches `τL` on `(0, bL)` and `-τR` on `(L - bR, L)`!
  have hderiv_pos_or_neg : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ xH s ∧ deriv xH s ≠ 0 := fun s hs => by
    obtain ⟨δ, τ, hδ, _, _, hloc, _⟩ := hopen_loc s hs
    have ⟨hd, hpos, _⟩ := hloc s ⟨by linarith, by linarith⟩
    exact ⟨hd, fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos⟩
  have hτ_const : ∀ s ∈ Ioo 0 L, 0 < τL * deriv xH s := by
    let Upos : Set ℝ := {s ∈ Ioo 0 L | 0 < τL * deriv xH s}
    let Uneg : Set ℝ := {s ∈ Ioo 0 L | τL * deriv xH s < 0}
    have hUpos_open : IsOpen Upos := by
      rw [isOpen_iff_forall_mem_open]
      intro s hs
      obtain ⟨δ, τ, hδ, hI_sub, hτ, hloc, _⟩ := hopen_loc s hs.1
      have hτeq : τ = τL := by
        have h1 := (hloc s ⟨by linarith, by linarith⟩).2.1
        have h2 := hs.2
        rcases hτ with rfl | rfl <;> rcases hτL with hL1 | hLm1 <;>
          (try rw [hL1] at h2 ⊢) <;> (try rw [hLm1] at h2 ⊢) <;> linarith
      exact ⟨Ioo (s - δ) (s + δ), fun t ht => ⟨hI_sub ht, by rw [← hτeq]; exact (hloc t ht).2.1⟩,
        isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    have hUneg_open : IsOpen Uneg := by
      rw [isOpen_iff_forall_mem_open]
      intro s hs
      obtain ⟨δ, τ, hδ, hI_sub, hτ, hloc, _⟩ := hopen_loc s hs.1
      have hτeq : τ = -τL := by
        have h1 := (hloc s ⟨by linarith, by linarith⟩).2.1
        have h2 := hs.2
        rcases hτ with rfl | rfl <;> rcases hτL with hL1 | hLm1 <;>
          (try rw [hL1] at h2 ⊢) <;> (try rw [hLm1] at h2 ⊢) <;> linarith
      exact ⟨Ioo (s - δ) (s + δ), fun t ht => ⟨hI_sub ht, by
        have h2 := (hloc t ht).2.1; rw [hτeq] at h2; linarith⟩,
        isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    -- Nonempty witness `s₁ = bL / 2 ∈ Upos`
    let s₁ : ℝ := bL / 2
    have hs₁_oo : s₁ ∈ Ioo 0 L := ⟨half_pos hbL_pos, lt_of_lt_of_le (half_lt_self hbL_pos) (hbL_le.trans hδp_lt_L.le)⟩
    have hs₁_Upos : s₁ ∈ Upos := by
      refine ⟨hs₁_oo, ?_⟩
      have h0s₁ : (0, s₁) ∈ Ioo (-aL) aL ×ˢ Ioo (-bL) bL :=
        ⟨⟨by linarith, haL_pos⟩, ⟨by dsimp only [s₁]; linarith [hbL_pos], half_lt_self hbL_pos⟩⟩
      have hlin : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (planeBasis 1) s₁ :=
        hasDerivAt_pair_right 0 s₁
      have hd_L : HasDerivAt (fun t => xL (0, t)) (WeylMap.partialP 1 xL (0, s₁)) s₁ :=
        ((hxL_sm.contDiffAt (hQ_open_L.mem_nhds h0s₁)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₁ hlin
      have hev : xH =ᶠ[𝓝 s₁] fun t => xL (0, t) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show s₁ ∈ Ioo 0 bL from ⟨half_pos hbL_pos, half_lt_self hbL_pos⟩))
          fun t ht => hxH_left t ⟨ht.1.le, ht.2⟩
      rw [(hd_L.congr_of_eventuallyEq hev).deriv]
      exact hdxL_hor s₁ ⟨half_pos hbL_pos, half_lt_self hbL_pos⟩
    intro s hs
    by_contra hnot
    have hneg : s ∈ Uneg := ⟨hs, lt_of_le_of_ne (not_lt.mp hnot) (by
      intro h0
      have hτne : τL ≠ 0 := by rcases hτL with rfl | rfl <;> norm_num
      exact (hderiv_pos_or_neg s hs).2 ((mul_eq_zero.mp h0).resolve_left hτne))⟩
    have hcov : Ioo 0 L ⊆ Upos ∪ Uneg := fun t ht => by
      rcases lt_or_gt_of_ne (show τL * deriv xH t ≠ 0 from mul_ne_zero
        (by rcases hτL with rfl | rfl <;> norm_num) (hderiv_pos_or_neg t ht).2) with h | h
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl ⟨ht, h⟩
    have hdisj : Upos ∩ Uneg = ∅ := by
      ext t; constructor
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; linarith
      · exact False.elim
    have hconn := isPreconnected_Ioo (a := (0 : ℝ)) (b := L) Upos Uneg hUpos_open hUneg_open hcov
      ⟨s₁, hs₁_oo, hs₁_Upos⟩ ⟨s, hs, hneg⟩
    obtain ⟨t, _, ht1, ht2⟩ := hconn
    have : t ∈ Upos ∩ Uneg := ⟨ht1, ht2⟩
    rw [hdisj] at this; exact this
  -- Relate `τR = -τL` at `s₂ = L - bR / 2 ∈ (0, L)`
  have hτR_eq : τR = -τL := by
    let u₂ : ℝ := bR / 2
    have hu₂_oo : u₂ ∈ Ioo 0 bR := ⟨half_pos hbR_pos, half_lt_self hbR_pos⟩
    have hs₂_oo : L - u₂ ∈ Ioo 0 L :=
      ⟨by dsimp only [u₂]; linarith [hu₂_oo.2, hbR_le, hδp_lt_L], by linarith [hu₂_oo.1]⟩
    have h0u₂ : (0, u₂) ∈ Ioo (-aR) aR ×ˢ Ioo (-bR) bR :=
      ⟨⟨by linarith, haR_pos⟩, ⟨by dsimp only [u₂]; linarith [hbR_pos], hu₂_oo.2⟩⟩
    have hlin : HasDerivAt (fun u : ℝ => ((0 : ℝ), u)) (planeBasis 1) u₂ :=
      hasDerivAt_pair_right 0 u₂
    have hd_R : HasDerivAt (fun u => xR (0, u)) (WeylMap.partialP 1 xR (0, u₂)) u₂ :=
      ((hxR_sm.contDiffAt (hQ_open_R.mem_nhds h0u₂)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u₂ hlin
    have hsub_d : HasDerivAt (fun u : ℝ => L - u) (-1 : ℝ) u₂ :=
      ((hasDerivAt_const u₂ L).fun_sub (hasDerivAt_id' u₂)).congr_deriv (by ring)
    have hd_xH_comp : HasDerivAt (fun u => xH (L - u)) (-(deriv xH (L - u₂))) u₂ := by
      have hc : HasDerivAt (fun u => xH (L - u)) (deriv xH (L - u₂) * (-1)) u₂ :=
        ((hderiv_pos_or_neg (L - u₂) hs₂_oo).1.hasDerivAt).comp u₂ hsub_d
      exact hc.congr_deriv (by ring)
    have hev : (fun u => xH (L - u)) =ᶠ[𝓝 u₂] fun u => xR (0, u) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₂_oo) fun u hu => hxH_right u ⟨hu.1.le, hu.2⟩
    have hEq : -(deriv xH (L - u₂)) = WeylMap.partialP 1 xR (0, u₂) :=
      hd_xH_comp.unique (hd_R.congr_of_eventuallyEq hev)
    have hposL := hτ_const (L - u₂) hs₂_oo
    have hposR := hdxR_hor u₂ hu₂_oo
    rw [← hEq] at hposR
    rcases hτL with h1 | h1 <;> rcases hτR with h2 | h2 <;>
      (try rw [h1] at hposL ⊢) <;> (try rw [h2] at hposR ⊢) <;> linarith
  -- Continuity of `xH` on `[0, L]` and strict monotonicity of `s ↦ τL * xH s` on `[0, L]`
  have hxH_cont : ContinuousOn xH (Icc 0 L) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hc : ContinuousAt (fun t => xL (0, t)) 0 :=
        (hxL_sm.continuousOn.continuousAt (hQ_open_L.mem_nhds ⟨⟨by linarith, haL_pos⟩, ⟨by linarith, hbL_pos⟩⟩)).comp
          (continuousAt_pair_right 0 0)
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (hxH_left 0 ⟨le_rfl, hbL_pos⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hbL_pos), self_mem_nhdsWithin] with t ht_lt ht_cc
      exact hxH_left t ⟨ht_cc.1, ht_lt⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have hc : ContinuousAt (fun t => xR (0, L - t)) L := by
          have h1 : ContinuousAt (fun u => xR (0, u)) (L - L) := by
            rw [sub_self]
            exact (hxR_sm.continuousOn.continuousAt (hQ_open_R.mem_nhds ⟨⟨by linarith, haR_pos⟩, ⟨by linarith, hbR_pos⟩⟩)).comp
              (continuousAt_pair_right 0 0)
          have hsub_c : ContinuousAt (fun t : ℝ => L - t) L := (continuous_const.sub continuous_id).continuousAt
          exact h1.comp hsub_c
        refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by simpa [sub_self] using hxH_right 0 ⟨le_rfl, hbR_pos⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show L - bR < L by linarith)),
          self_mem_nhdsWithin] with t ht_gt ht_cc
        change L - bR < t at ht_gt
        have hu : L - t ∈ Ico 0 bR := ⟨by linarith [ht_cc.2], by linarith [ht_gt]⟩
        simpa [sub_sub_cancel] using hxH_right (L - t) hu
      · exact (hderiv_pos_or_neg s ⟨hs_pos, hs_lt⟩).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (fun s => τL * xH s) (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 L) (continuousOn_const.mul hxH_cont)
    intro s hs
    rw [interior_Icc] at hs
    have hd : HasDerivAt (fun t => τL * xH t) (τL * deriv xH s) s :=
      ((hderiv_pos_or_neg s hs).1.hasDerivAt).const_mul τL
    change 0 < deriv (fun t => τL * xH t) s
    rw [hd.deriv]; exact hτ_const s hs
  -- Pole limit coverage for `q : S.H` with `hm.s q = 0` or `hm.s q = L`
  have hlim_left_pole : ∀ q : S.H, hm.s q = 0 →
      Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, xH 0)) := by
    intro q hq0
    rw [hxH_left 0 ⟨le_rfl, hbL_pos⟩, Metric.tendsto_nhds]
    intro η hη
    have hF_cont : ContinuousAt (fun p : Plane => (p.1 * p.2 * Y₀L p, xL p)) (0, 0) :=
      (((contDiffOn_fst.mul contDiffOn_snd).mul hY₀L_sm).prodMk hxL_sm).continuousOn.continuousAt
        (hQ_open_L.mem_nhds ⟨⟨by linarith, haL_pos⟩, ⟨by linarith, hbL_pos⟩⟩)
    obtain ⟨r_c, hr_c_pos, hrc⟩ := Metric.continuousAt_iff.mp hF_cont η hη
    let δ_s : ℝ := min (bL / 2) (r_c / 2)
    let δ_ρ : ℝ := (min (aL / 2) (r_c / 2)) ^ 2
    have hδs_pos : 0 < δ_s := lt_min (half_pos hbL_pos) (half_pos hr_c_pos)
    have hδρ_pos : 0 < δ_ρ := sq_pos_of_pos (lt_min (half_pos haL_pos) (half_pos hr_c_pos))
    obtain ⟨U, hU_open, hqU, hU_cov⟩ := nondeg_collar_nhds c1 hκ q hδρ_pos hδs_pos
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun p hpU hp_ext => ?_
    obtain ⟨ρ, hρ, s', hs'_cc, hs'_dist, t, θ₁, θ₂, hEq⟩ := hU_cov p ⟨hpU, hp_ext⟩
    rw [hq0, sub_zero, abs_of_nonneg hs'_cc.1] at hs'_dist
    have hr_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
    have hr_lt_aL : Real.sqrt ρ < aL := by
      have h1 : Real.sqrt ρ < min (aL / 2) (r_c / 2) := by
        rw [← Real.sqrt_sq (lt_min (half_pos haL_pos) (half_pos hr_c_pos)).le]
        exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
      exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (by linarith))
    have hr_lt_rc : Real.sqrt ρ < r_c := by
      have h1 : Real.sqrt ρ < min (aL / 2) (r_c / 2) := by
        rw [← Real.sqrt_sq (lt_min (half_pos haL_pos) (half_pos hr_c_pos)).le]
        exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
      exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (by linarith))
    have hs'_lt_bL : s' < bL := lt_of_lt_of_le hs'_dist ((min_le_left _ _).trans (by linarith))
    have hs'_lt_rc : s' < r_c := lt_of_lt_of_le hs'_dist ((min_le_right _ _).trans (by linarith))
    have hcol_eq : S.sliceCollar.map (ρ, hm.γ s') = σ (Real.sqrt ρ, s') := by
      dsimp only [σ, collarSecSq, collarSecRho]; rw [Real.sq_sqrt hρ.1.le, hcMk_eq]
    have hcol_ext : σ (Real.sqrt ρ, s') ∈ S.exterior := S.sliceCollar_pos_mem_exterior _ (hm.γ s') (sq_pos_of_pos hr_pos)
    have horb_p : orbitMapRaw raw p = (Real.sqrt ρ * s' * Y₀L (Real.sqrt ρ, s'), xL (Real.sqrt ρ, s')) := by
      rw [← hEq, hcol_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
      exact horbL (Real.sqrt ρ) ⟨hr_pos, hr_lt_aL⟩ s' ⟨hs'_cc.1, hs'_lt_bL⟩
    have h00 : ((0 : ℝ), xL (0, 0)) = ((0, 0).1 * (0, 0).2 * Y₀L (0, 0), xL (0, 0)) := by simp
    rw [horb_p, h00]
    exact hrc (x := (Real.sqrt ρ, s')) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_rc,
             by simpa [Real.dist_eq, abs_of_nonneg hs'_cc.1] using hs'_lt_rc⟩)
  have hlim_right_pole : ∀ q : S.H, hm.s q = L →
      Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, xH L)) := by
    intro q hqL
    rw [show xH L = xR (0, 0) by simpa [sub_zero] using hxH_right 0 ⟨le_rfl, hbR_pos⟩,
      Metric.tendsto_nhds]
    intro η hη
    have hF_cont : ContinuousAt (fun p : Plane => (p.1 * p.2 * Y₀R p, xR p)) (0, 0) :=
      (((contDiffOn_fst.mul contDiffOn_snd).mul hY₀R_sm).prodMk hxR_sm).continuousOn.continuousAt
        (hQ_open_R.mem_nhds ⟨⟨by linarith, haR_pos⟩, ⟨by linarith, hbR_pos⟩⟩)
    obtain ⟨r_c, hr_c_pos, hrc⟩ := Metric.continuousAt_iff.mp hF_cont η hη
    let δ_s : ℝ := min (bR / 2) (r_c / 2)
    let δ_ρ : ℝ := (min (aR / 2) (r_c / 2)) ^ 2
    have hδs_pos : 0 < δ_s := lt_min (half_pos hbR_pos) (half_pos hr_c_pos)
    have hδρ_pos : 0 < δ_ρ := sq_pos_of_pos (lt_min (half_pos haR_pos) (half_pos hr_c_pos))
    obtain ⟨U, hU_open, hqU, hU_cov⟩ := nondeg_collar_nhds c1 hκ q hδρ_pos hδs_pos
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_of_mem (hU_open.mem_nhds hqU) fun p hpU hp_ext => ?_
    obtain ⟨ρ, hρ, s', hs'_cc, hs'_dist, t, θ₁, θ₂, hEq⟩ := hU_cov p ⟨hpU, hp_ext⟩
    let u' : ℝ := L - s'
    have hu'_nn : 0 ≤ u' := sub_nonneg.mpr hs'_cc.2
    have hu'_lt : u' < δ_s := by
      rw [hqL] at hs'_dist
      have h1 : |s' - L| = u' := by rw [abs_sub_comm, abs_of_nonneg hu'_nn]
      rwa [h1] at hs'_dist
    have hr_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
    have hr_lt_aR : Real.sqrt ρ < aR := by
      have h1 : Real.sqrt ρ < min (aR / 2) (r_c / 2) := by
        rw [← Real.sqrt_sq (lt_min (half_pos haR_pos) (half_pos hr_c_pos)).le]
        exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
      exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (by linarith))
    have hr_lt_rc : Real.sqrt ρ < r_c := by
      have h1 : Real.sqrt ρ < min (aR / 2) (r_c / 2) := by
        rw [← Real.sqrt_sq (lt_min (half_pos haR_pos) (half_pos hr_c_pos)).le]
        exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
      exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (by linarith))
    have hu'_lt_bR : u' < bR := lt_of_lt_of_le hu'_lt ((min_le_left _ _).trans (by linarith))
    have hu'_lt_rc : u' < r_c := lt_of_lt_of_le hu'_lt ((min_le_right _ _).trans (by linarith))
    have hcol_eq : S.sliceCollar.map (ρ, hm.γ s') = collarSecSq S γR (Real.sqrt ρ, u') := by
      dsimp only [collarSecSq, collarSecRho, γR, u']
      rw [Real.sq_sqrt hρ.1.le, sub_sub_cancel, hcMk_eq]
    have hcol_ext : collarSecSq S γR (Real.sqrt ρ, u') ∈ S.exterior :=
      S.sliceCollar_pos_mem_exterior _ (γR u') (sq_pos_of_pos hr_pos)
    have horb_p : orbitMapRaw raw p = (Real.sqrt ρ * u' * Y₀R (Real.sqrt ρ, u'), xR (Real.sqrt ρ, u')) := by
      rw [← hEq, hcol_eq, orbitMapRaw_station raw t (axialFlow_mem_exterior S θ₁ θ₂ hcol_ext),
        orbitMapRaw_axial raw θ₁ θ₂ hcol_ext]
      exact horbR (Real.sqrt ρ) ⟨hr_pos, hr_lt_aR⟩ u' ⟨hu'_nn, hu'_lt_bR⟩
    have h00 : ((0 : ℝ), xR (0, 0)) = ((0, 0).1 * (0, 0).2 * Y₀R (0, 0), xR (0, 0)) := by simp
    rw [horb_p, h00]
    exact hrc (x := (Real.sqrt ρ, u')) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_rc,
             by simpa [Real.dist_eq, abs_of_nonneg hu'_nn] using hu'_lt_rc⟩)
  -- Axis-germ monotonicity along `(r, 0)` at left and right poles
  have hax_strict_L : ∀ r ∈ Ioo 0 aL, τL * (xL (r, 0) - xL (0, 0)) < 0 := by
    intro r hr
    have hpair : ContinuousOn (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 r) :=
      continuousOn_id.prodMk continuousOn_const
    have hc : ContinuousOn (fun t => τL * xL (t, 0)) (Icc 0 r) :=
      continuousOn_const.mul (hxL_sm.continuousOn.comp hpair
        fun t ht => ⟨⟨by linarith [ht.1, haL_pos], lt_of_le_of_lt ht.2 hr.2⟩, ⟨by linarith, hbL_pos⟩⟩)
    have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun u => τL * xL (u, 0)) (τL * WeylMap.partialP 0 xL (t, 0)) t := by
      intro t ht
      have ht0 : (t, 0) ∈ Ioo (-aL) aL ×ˢ Ioo (-bL) bL :=
        ⟨⟨by linarith [ht.1, haL_pos], ht.2.trans hr.2⟩, ⟨by linarith, hbL_pos⟩⟩
      have hlin : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (planeBasis 0) t :=
        hasDerivAt_pair_left t 0
      exact (((hxL_sm.contDiffAt (hQ_open_L.mem_nhds ht0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin).const_mul τL
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u => τL * xL (u, 0))
      (fun u => τL * WeylMap.partialP 0 xL (u, 0)) hr.1 hc hd
    have hneg := hdxL_ax c ⟨hc_mem.1, hc_mem.2.trans hr.2⟩
    rw [sub_zero] at hc_eq
    rw [hc_eq] at hneg
    have h := (div_lt_iff₀ hr.1).mp hneg
    linarith
  have hax_strict_R : ∀ r ∈ Ioo 0 aR, τR * (xR (r, 0) - xR (0, 0)) < 0 := by
    intro r hr
    have hpair : ContinuousOn (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 r) :=
      continuousOn_id.prodMk continuousOn_const
    have hc : ContinuousOn (fun t => τR * xR (t, 0)) (Icc 0 r) :=
      continuousOn_const.mul (hxR_sm.continuousOn.comp hpair
        fun t ht => ⟨⟨by linarith [ht.1, haR_pos], lt_of_le_of_lt ht.2 hr.2⟩, ⟨by linarith, hbR_pos⟩⟩)
    have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun u => τR * xR (u, 0)) (τR * WeylMap.partialP 0 xR (t, 0)) t := by
      intro t ht
      have ht0 : (t, 0) ∈ Ioo (-aR) aR ×ˢ Ioo (-bR) bR :=
        ⟨⟨by linarith [ht.1, haR_pos], ht.2.trans hr.2⟩, ⟨by linarith, hbR_pos⟩⟩
      have hlin : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (planeBasis 0) t :=
        hasDerivAt_pair_left t 0
      exact (((hxR_sm.contDiffAt (hQ_open_R.mem_nhds ht0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin).const_mul τR
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u => τR * xR (u, 0))
      (fun u => τR * WeylMap.partialP 0 xR (u, 0)) hr.1 hc hd
    have hneg := hdxR_ax c ⟨hc_mem.1, hc_mem.2.trans hr.2⟩
    rw [sub_zero] at hc_eq
    rw [hc_eq] at hneg
    have h := (div_lt_iff₀ hr.1).mp hneg
    linarith
  -- Auxiliary: tendsto of `(orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2` → `xH 0` and for `L` → `xH L`
  have hcol_tend_0 : Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2) (𝓝[>] 0) (𝓝 (xH 0)) := by
    have hmap : Tendsto (fun ρ => S.sliceCollar.map (ρ, hm.γ 0)) (𝓝[>] 0) (nhdsWithin (S.horizonEmb (hm.γ 0)) S.exterior) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hpair : Continuous (fun ρ : ℝ => hcMk ρ (hm.γ 0)) := continuous_id.prodMk continuous_const
        have hc : ContinuousAt (fun ρ => S.sliceCollar.map (ρ, hm.γ 0)) 0 :=
          (S.sliceCollar.embedded.isEmbedding.continuous.comp hpair).continuousAt
        simpa [S.sliceCollar_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact S.sliceCollar_pos_mem_exterior ρ (hm.γ 0) hρ
    exact (continuous_snd.continuousAt.tendsto.comp
      (hlim_left_pole (hm.γ 0) (hm.s_γ 0 ⟨le_rfl, hL_pos.le⟩))).comp hmap
  have hcol_tend_L : Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ L))).2) (𝓝[>] 0) (𝓝 (xH L)) := by
    have hmap : Tendsto (fun ρ => S.sliceCollar.map (ρ, hm.γ L)) (𝓝[>] 0) (nhdsWithin (S.horizonEmb (hm.γ L)) S.exterior) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hpair : Continuous (fun ρ : ℝ => hcMk ρ (hm.γ L)) := continuous_id.prodMk continuous_const
        have hc : ContinuousAt (fun ρ => S.sliceCollar.map (ρ, hm.γ L)) 0 :=
          (S.sliceCollar.embedded.isEmbedding.continuous.comp hpair).continuousAt
        simpa [S.sliceCollar_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact S.sliceCollar_pos_mem_exterior ρ (hm.γ L) hρ
    exact (continuous_snd.continuousAt.tendsto.comp
      (hlim_right_pole (hm.γ L) (hm.s_γ L ⟨hL_pos.le, le_rfl⟩))).comp hmap
  have hxH0_eq : xH 0 = xL (0, 0) := hxH_left 0 ⟨le_rfl, hbL_pos⟩
  have hxHL_eq : xH L = xR (0, 0) := by simpa [sub_zero] using hxH_right 0 ⟨le_rfl, hbR_pos⟩
  -- Split on `τL = 1` (Branch 1: `xH 0 < xH L`) vs `τL = -1` (Branch 2: `xH L < xH 0`)!
  rcases hτL with hτ1 | hτm1
  · -- Branch 1: `x_min = xH 0 < xH L = x_max`
    have hmono1 : StrictMonoOn xH (Icc 0 L) := by simpa [hτ1] using hmono
    have hlt : xH 0 < xH L := hmono1 ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩ hL_pos
    refine ⟨xH 0, xH L, hlt, ?_, ?_, Or.inl ?_⟩
    · intro q
      have hsq := hm.s_mem q
      refine ⟨xH (hm.s q), ⟨hmono1.monotoneOn ⟨le_rfl, hL_pos.le⟩ hsq hsq.1,
        hmono1.monotoneOn hsq ⟨hL_pos.le, le_rfl⟩ hsq.2⟩, ?_⟩
      rcases eq_or_lt_of_le hsq.1 with hs0 | hs_pos
      · rw [← hs0]; exact hlim_left_pole q hs0.symm
      · rcases eq_or_lt_of_le hsq.2 with hsL | hs_lt
        · rw [hsL]; exact hlim_right_pole q hsL
        · obtain ⟨δ, _, hδ, _, _, _, hlim_op⟩ := hopen_loc (hm.s q) ⟨hs_pos, hs_lt⟩
          exact hlim_op (hm.s q) ⟨by linarith, by linarith⟩ q rfl
    · intro x hx
      have hmem : x ∈ xH '' Icc 0 L := intermediate_value_Icc hL_pos.le hxH_cont ⟨hx.1.le, hx.2.le⟩
      obtain ⟨s, hs_cc, rfl⟩ := hmem
      have hs_oo : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hs_cc.1 (fun h0 => hx.1.ne (by rw [← h0])),
        lt_of_le_of_ne hs_cc.2 (fun hL => hx.2.ne (by rw [hL]))⟩
      obtain ⟨δ, _, hδ, _, _, hloc, _⟩ := hopen_loc s hs_oo
      exact (hloc s ⟨by linarith, by linarith⟩).2.2
    · refine ⟨hlim_left_pole, hlim_right_pole, ?_, ?_, ?_, ?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_0 ?_
        filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos haL_pos)] with ρ hρ
        have hr_oo : Real.sqrt ρ ∈ Ioo 0 aL := ⟨Real.sqrt_pos.mpr hρ.1, by
          rw [← Real.sqrt_sq haL_pos.le]; exact Real.sqrt_lt_sqrt hρ.1.le hρ.2⟩
        have hcol : S.sliceCollar.map (ρ, hm.γ 0) = collarSecSq S hm.γ (Real.sqrt ρ, 0) := by
          dsimp only [collarSecSq, collarSecRho]; rw [Real.sq_sqrt hρ.1.le, hcMk_eq]
        rw [hcol, horbL (Real.sqrt ρ) hr_oo 0 ⟨le_rfl, hbL_pos⟩]
        show xL (Real.sqrt ρ, 0) < xH 0
        rw [hxH0_eq]; have h := hax_strict_L (Real.sqrt ρ) hr_oo; rw [hτ1, one_mul] at h; linarith
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_L ?_
        filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos haR_pos)] with ρ hρ
        have hr_oo : Real.sqrt ρ ∈ Ioo 0 aR := ⟨Real.sqrt_pos.mpr hρ.1, by
          rw [← Real.sqrt_sq haR_pos.le]; exact Real.sqrt_lt_sqrt hρ.1.le hρ.2⟩
        have hcol : S.sliceCollar.map (ρ, hm.γ L) = collarSecSq S γR (Real.sqrt ρ, 0) := by
          dsimp only [collarSecSq, collarSecRho, γR]; rw [Real.sq_sqrt hρ.1.le, sub_zero, hcMk_eq]
        rw [hcol, horbR (Real.sqrt ρ) hr_oo 0 ⟨le_rfl, hbR_pos⟩]
        show xH L < xR (Real.sqrt ρ, 0)
        rw [hxHL_eq]; have h := hax_strict_R (Real.sqrt ρ) hr_oo; rw [hτR_eq, hτ1] at h; linarith
      · rw [hxH0_eq]; exact hgramL
      · rw [hxHL_eq, hgramR]; simp [γR, L]
      · intro η hη
        have hcL : ContinuousAt (fun r => xL (r, 0)) 0 :=
          ContinuousAt.comp (g := xL) (f := fun r : ℝ => (r, (0 : ℝ)))
            (hxL_sm.continuousOn.continuousAt (hQ_open_L.mem_nhds ⟨⟨by linarith, haL_pos⟩, ⟨by linarith, hbL_pos⟩⟩))
            (continuousAt_pair_left 0 0)
        have hcR : ContinuousAt (fun r => xR (r, 0)) 0 :=
          ContinuousAt.comp (g := xR) (f := fun r : ℝ => (r, (0 : ℝ)))
            (hxR_sm.continuousOn.continuousAt (hQ_open_R.mem_nhds ⟨⟨by linarith, haR_pos⟩, ⟨by linarith, hbR_pos⟩⟩))
            (continuousAt_pair_left 0 0)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcL η hη
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcR η hη
        let rL := min (aL / 2) (δ₁ / 2)
        let rR := min (aR / 2) (δ₂ / 2)
        have hrL_oo : rL ∈ Ioo 0 aL := ⟨lt_min (half_pos haL_pos) (half_pos hδ₁_pos),
          (min_le_left _ _).trans_lt (half_lt_self haL_pos)⟩
        have hrR_oo : rR ∈ Ioo 0 aR := ⟨lt_min (half_pos haR_pos) (half_pos hδ₂_pos),
          (min_le_left _ _).trans_lt (half_lt_self haR_pos)⟩
        have h1 := hδ₁ (show dist rL 0 < δ₁ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hrL_oo.1]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
        have h2 := hδ₂ (show dist rR 0 < δ₂ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hrR_oo.1]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
        rw [Real.dist_eq] at h1 h2
        have hnegL := hax_strict_L rL hrL_oo; rw [hτ1, one_mul] at hnegL
        have hnegR := hax_strict_R rR hrR_oo; rw [hτR_eq, hτ1] at hnegR
        have hpL := haxL_props rL hrL_oo
        have hpR := haxR_props rR hrR_oo
        refine ⟨collarSecSq S hm.γ (rL, 0), collarSecSq S γR (rR, 0), hpL.1, hpR.1, ?_, ?_, ?_, ?_,
          hpL.2.1, hpR.2.1, hpL.2.2.1, hpR.2.2.1, hpL.2.2.2, hpR.2.2.2⟩
        · rw [horbL rL hrL_oo 0 ⟨le_rfl, hbL_pos⟩]; simp
        · rw [horbL rL hrL_oo 0 ⟨le_rfl, hbL_pos⟩, hxH0_eq]
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith⟩
        · rw [horbR rR hrR_oo 0 ⟨le_rfl, hbR_pos⟩]; simp
        · rw [horbR rR hrR_oo 0 ⟨le_rfl, hbR_pos⟩, hxHL_eq]
          exact ⟨by linarith, by linarith [(abs_lt.mp h2).2]⟩
  · -- Branch 2: `x_min = xH L < xH 0 = x_max`
    have hanti : StrictAntiOn xH (Icc 0 L) := fun a ha b hb hab => by
      have h := hmono ha hb hab; rw [hτm1] at h; linarith
    have hlt : xH L < xH 0 := hanti ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩ hL_pos
    refine ⟨xH L, xH 0, hlt, ?_, ?_, Or.inr ?_⟩
    · intro q
      have hsq := hm.s_mem q
      refine ⟨xH (hm.s q), ⟨hanti.antitoneOn hsq ⟨hL_pos.le, le_rfl⟩ hsq.2,
        hanti.antitoneOn ⟨le_rfl, hL_pos.le⟩ hsq hsq.1⟩, ?_⟩
      rcases eq_or_lt_of_le hsq.1 with hs0 | hs_pos
      · rw [← hs0]; exact hlim_left_pole q hs0.symm
      · rcases eq_or_lt_of_le hsq.2 with hsL | hs_lt
        · rw [hsL]; exact hlim_right_pole q hsL
        · obtain ⟨δ, _, hδ, _, _, _, hlim_op⟩ := hopen_loc (hm.s q) ⟨hs_pos, hs_lt⟩
          exact hlim_op (hm.s q) ⟨by linarith, by linarith⟩ q rfl
    · intro x hx
      have hmem : x ∈ xH '' Icc 0 L := intermediate_value_Icc' hL_pos.le hxH_cont ⟨hx.1.le, hx.2.le⟩
      obtain ⟨s, hs_cc, rfl⟩ := hmem
      have hs_oo : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hs_cc.1 (fun h0 => hx.2.ne (by rw [← h0])),
        lt_of_le_of_ne hs_cc.2 (fun hL => hx.1.ne (by rw [hL]))⟩
      obtain ⟨δ, _, hδ, _, _, hloc, _⟩ := hopen_loc s hs_oo
      exact (hloc s ⟨by linarith, by linarith⟩).2.2
    · refine ⟨hlim_left_pole, hlim_right_pole, ?_, ?_, ?_, ?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_0 ?_
        filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos haL_pos)] with ρ hρ
        have hr_oo : Real.sqrt ρ ∈ Ioo 0 aL := ⟨Real.sqrt_pos.mpr hρ.1, by
          rw [← Real.sqrt_sq haL_pos.le]; exact Real.sqrt_lt_sqrt hρ.1.le hρ.2⟩
        have hcol : S.sliceCollar.map (ρ, hm.γ 0) = collarSecSq S hm.γ (Real.sqrt ρ, 0) := by
          dsimp only [collarSecSq, collarSecRho]; rw [Real.sq_sqrt hρ.1.le, hcMk_eq]
        rw [hcol, horbL (Real.sqrt ρ) hr_oo 0 ⟨le_rfl, hbL_pos⟩]
        show xH 0 < xL (Real.sqrt ρ, 0)
        rw [hxH0_eq]; have h := hax_strict_L (Real.sqrt ρ) hr_oo; rw [hτm1] at h; linarith
      · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcol_tend_L ?_
        filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos haR_pos)] with ρ hρ
        have hr_oo : Real.sqrt ρ ∈ Ioo 0 aR := ⟨Real.sqrt_pos.mpr hρ.1, by
          rw [← Real.sqrt_sq haR_pos.le]; exact Real.sqrt_lt_sqrt hρ.1.le hρ.2⟩
        have hcol : S.sliceCollar.map (ρ, hm.γ L) = collarSecSq S γR (Real.sqrt ρ, 0) := by
          dsimp only [collarSecSq, collarSecRho, γR]; rw [Real.sq_sqrt hρ.1.le, sub_zero, hcMk_eq]
        rw [hcol, horbR (Real.sqrt ρ) hr_oo 0 ⟨le_rfl, hbR_pos⟩]
        show xR (Real.sqrt ρ, 0) < xH L
        rw [hxHL_eq]; have h := hax_strict_R (Real.sqrt ρ) hr_oo; rw [hτR_eq, hτm1] at h; linarith
      · rw [hxH0_eq]; exact hgramL
      · rw [hxHL_eq, hgramR]; simp [γR, L]
      · intro η hη
        have hcL : ContinuousAt (fun r => xL (r, 0)) 0 :=
          ContinuousAt.comp (g := xL) (f := fun r : ℝ => (r, (0 : ℝ)))
            (hxL_sm.continuousOn.continuousAt (hQ_open_L.mem_nhds ⟨⟨by linarith, haL_pos⟩, ⟨by linarith, hbL_pos⟩⟩))
            (continuousAt_pair_left 0 0)
        have hcR : ContinuousAt (fun r => xR (r, 0)) 0 :=
          ContinuousAt.comp (g := xR) (f := fun r : ℝ => (r, (0 : ℝ)))
            (hxR_sm.continuousOn.continuousAt (hQ_open_R.mem_nhds ⟨⟨by linarith, haR_pos⟩, ⟨by linarith, hbR_pos⟩⟩))
            (continuousAt_pair_left 0 0)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcL η hη
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcR η hη
        let rL := min (aL / 2) (δ₁ / 2)
        let rR := min (aR / 2) (δ₂ / 2)
        have hrL_oo : rL ∈ Ioo 0 aL := ⟨lt_min (half_pos haL_pos) (half_pos hδ₁_pos),
          (min_le_left _ _).trans_lt (half_lt_self haL_pos)⟩
        have hrR_oo : rR ∈ Ioo 0 aR := ⟨lt_min (half_pos haR_pos) (half_pos hδ₂_pos),
          (min_le_left _ _).trans_lt (half_lt_self haR_pos)⟩
        have h1 := hδ₁ (show dist rL 0 < δ₁ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hrL_oo.1]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
        have h2 := hδ₂ (show dist rR 0 < δ₂ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hrR_oo.1]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
        rw [Real.dist_eq] at h1 h2
        have hnegL := hax_strict_L rL hrL_oo; rw [hτm1] at hnegL
        have hnegR := hax_strict_R rR hrR_oo; rw [hτR_eq, hτm1] at hnegR
        have hpL := haxL_props rL hrL_oo
        have hpR := haxR_props rR hrR_oo
        refine ⟨collarSecSq S γR (rR, 0), collarSecSq S hm.γ (rL, 0), hpR.1, hpL.1, ?_, ?_, ?_, ?_,
          hpR.2.1, hpL.2.1, hpR.2.2.1, hpL.2.2.1, hpR.2.2.2, hpL.2.2.2⟩
        · rw [horbR rR hrR_oo 0 ⟨le_rfl, hbR_pos⟩]; simp
        · rw [horbR rR hrR_oo 0 ⟨le_rfl, hbR_pos⟩, hxHL_eq]
          exact ⟨by linarith [(abs_lt.mp h2).1], by linarith⟩
        · rw [horbL rL hrL_oo 0 ⟨le_rfl, hbL_pos⟩]; simp
        · rw [horbL rL hrL_oo 0 ⟨le_rfl, hbL_pos⟩, hxH0_eq]
          exact ⟨by linarith, by linarith [(abs_lt.mp h1).2]⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
