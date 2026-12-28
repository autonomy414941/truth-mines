module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stage I Foundations: 4D Bianchi Identities, Quaternion-Adapted Orthonormal Frames, 4D Vacuum Curvature Reconstruction, and Maxwell Stress Calculus

Self-contained `0 sorry` differential-geometric and algebraic foundations for Stages I and II of
`shrinking_vacuum_end_continuation`:

1. **4D Lorentzian calculus and `(0, 4)` Riemann symmetries** (`christoffel4_symm`,
   `pderivE4_g4_eq_christoffel4`, `riemannCov4_skew_right`, `riemannCov4_bianchi_first`,
   `riemannCov4_skew_left`, `riemannCov4_pair_symm`).
2. **General unit-observer Riemannian geometry and quaternion-adapted Lorentzian orthonormal frames**
   (`unitObserverCovec4`, `unitObserverMetric4`, `unitObserverInv4`, `unitObserverMetric4_posDef`,
   `exists_adaptedLorentzianFrame4`), valid simultaneously for the slice normal `T` (Proof I / IIa)
   and the geodesic normal `U` (Proof IIb).
3. **Observer deformation curl identity and 4D Einstein vacuum algebraic curvature reconstruction**
   (`covCurl_observerDeformation_eq_curvProj4`, `riemannCov4_normSq_eq_four_mul_curvProj4`):
   `∇_a B_{bc} - ∇_b B_{ac} = R_{abcd} U^d =: S_{abc}` for `B_{bc} = (∇_b U^♭)_c`, and in 4D vacuum
   (`Ric^{(4)}(g) = 0`), `|Rm|_{G_U}² = 4 |S|_{G_U}²`.
4. **Differential & contracted vacuum Bianchi identities, arbitrary-rank `F_j = ∇^j Rm`, and
   inhomogeneous Maxwell stress divergence & dominant energy / two-observer flux comparison**.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. 4D Lorentzian `C³` calculus and `(0, 4)` Riemann tensor symmetries -/

lemma pderivE4_const (μ : Fin 4) (c : ℝ) (p : SpacetimePt4) :
    pderivE4 μ (fun _ => c) p = 0 := by
  unfold pderivE4
  simp [fderiv_const_apply]

lemma pderivE4_comm {f : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : ContDiffAt ℝ 2 f p) (α β : Fin 4) :
    pderivE4 α (pderivE4 β f) p = pderivE4 β (pderivE4 α f) p := by
  have hsym := hf.isSymmSndFDerivAt (by simp) (basisE4 α) (basisE4 β)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have happ : ∀ c d : Fin 4,
      pderivE4 c (pderivE4 d f) p = fderiv ℝ (fderiv ℝ f) p (basisE4 c) (basisE4 d) := by
    intro c d
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (basisE4 d)).hasFDerivAt.comp p
      hdf.hasFDerivAt).fderiv
    unfold pderivE4
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisE4 d)) ∘ fderiv ℝ f) p (basisE4 c) = _
    rw [hcomp]
    rfl
  rw [happ α β, happ β α, hsym]

lemma contDiffOn_pderivE4 {U : Set SpacetimePt4} (hU : IsOpen U) {n : ℕ}
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (α : Fin 4) :
    ContDiffOn ℝ n (pderivE4 α f) U := by
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (m := n) (by exact_mod_cast le_rfl)
  refine (((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).contDiff.of_le le_top).comp_contDiffOn
    hfd).congr ?_
  intro p hp
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, pderivE4]
  rw [fderivWithin_of_isOpen hU hp]

lemma differentiableAt_of_contDiffOn {U : Set SpacetimePt4} (hU : IsOpen U)
    {n : ℕ} (hn : 1 ≤ n) {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ n f U)
    {p : SpacetimePt4} (hp : p ∈ U) :
    DifferentiableAt ℝ f p := by
  have hle : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  exact ((hf.of_le hle).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero

lemma pderivE4_add {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q + g q) p = pderivE4 α f p + pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

lemma pderivE4_sub {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q - g q) p = pderivE4 α f p - pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

lemma pderivE4_mul {f g : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (α : Fin 4) :
    pderivE4 α (fun q => f q * g q) p = pderivE4 α f p * g p + f p * pderivE4 α g p := by
  unfold pderivE4
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp; ring

lemma pderivE4_const_mul (c : ℝ) (f : SpacetimePt4 → ℝ) (p : SpacetimePt4) (α : Fin 4) :
    pderivE4 α (fun q => c * f q) p = c * pderivE4 α f p := by
  unfold pderivE4
  by_cases hf : DifferentiableAt ℝ f p
  · rw [(hf.hasFDerivAt.const_mul c).fderiv]; rfl
  · by_cases hc : c = 0
    · subst hc; simp [fderiv_const_apply]
    · have hnot : ¬ DifferentiableAt ℝ (fun q => c * f q) p := by
        intro hcf
        have : f = fun q => c⁻¹ * (c * f q) := by ext q; field_simp [hc]
        rw [this] at hf
        exact hf (hcf.const_mul c⁻¹)
      simp [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]

lemma pderivE4_finset_sum {ι : Type*} (s : Finset ι) {f : ι → SpacetimePt4 → ℝ}
    {p : SpacetimePt4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) (α : Fin 4) :
    pderivE4 α (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, pderivE4 α (f i) p := by
  unfold pderivE4
  have hd : HasFDerivAt (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, fderiv ℝ (f i) p) p :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma isUnit_det_of_lorentzian {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    IsUnit (g4 p).det :=
  isUnit_iff_ne_zero.mpr (ne_of_lt (hlor.det_neg p hp))

lemma g4_mul_inv_of_lorentzian {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    g4 p * (g4 p)⁻¹ = 1 ∧ (g4 p)⁻¹ * g4 p = 1 ∧ (g4 p)⁻¹.IsSymm := by
  have hu := isUnit_det_of_lorentzian hlor hp
  refine ⟨Matrix.mul_nonsing_inv (g4 p) hu, Matrix.nonsing_inv_mul (g4 p) hu, ?_⟩
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hlor.symm p hp).eq]

lemma contDiffOn_det4 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => M p α β) U) :
    ContDiffOn ℝ n (fun p => (M p).det) U := by
  have hdet_eq : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M p (σ i) i := by
    ext p
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)),
      ContDiffOn ℝ n (fun p => ∏ i ∈ s, M p (σ i) i) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffOn_inv_matrix4 {U : Set SpacetimePt4} {n : WithTop ℕ∞}
    {M : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => M p α β) U)
    (hdet : ∀ p ∈ U, (M p).det ≠ 0) :
    ∀ α β : Fin 4, ContDiffOn ℝ n (fun p => (M p)⁻¹ α β) U := by
  intro α β
  have hdet_cd : ContDiffOn ℝ n (fun p => (M p).det) U := contDiffOn_det4 hM
  have hadj_cd : ContDiffOn ℝ n (fun p => (M p).adjugate α β) U := by
    have hadj_eq : (fun p => (M p).adjugate α β) =
        fun p => ((M p).updateRow β (Pi.single α 1)).det := by
      ext p
      rw [Matrix.adjugate_apply]
    rw [hadj_eq]
    refine contDiffOn_det4 fun i j => ?_
    by_cases hi : i = β
    · subst hi
      have : (fun p => (M p).updateRow i (Pi.single α 1) i j) =
          fun _ => (Pi.single α (1 : ℝ) : Fin 4 → ℝ) j := by
        ext p; simp [Matrix.updateRow_self]
      rw [this]; exact contDiffOn_const
    · have : (fun p => (M p).updateRow β (Pi.single α 1) i j) = fun p => M p i j := by
        ext p; simp [Matrix.updateRow_ne hi]
      rw [this]; exact hM i j
  refine ((hdet_cd.inv hdet).mul hadj_cd).congr ?_
  intro p _
  have hinv_mat : (M p)⁻¹ = ((M p).det)⁻¹ • (M p).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 := congrFun (congrFun hinv_mat α) β
  simpa [Matrix.smul_apply, smul_eq_mul] using h1

lemma contDiffOn_christoffel4_and_riemann4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    (∀ ρ α β : Fin 4, ContDiffOn ℝ 2 (fun p => christoffel4 g4 p ρ α β) U) ∧
    (∀ ρ σ α β : Fin 4, ContDiffOn ℝ 1 (fun p => riemann4 g4 p ρ σ α β) U) := by
  have hinv3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdg2 : ∀ γ α β : Fin 4, ContDiffOn ℝ 2 (pderivE4 γ (fun q => g4 q α β)) U :=
    fun γ α β => contDiffOn_pderivE4 hU (n := 2) (hg4 α β) γ
  have hΓ2 : ∀ ρ α β : Fin 4, ContDiffOn ℝ 2 (fun p => christoffel4 g4 p ρ α β) U := by
    intro ρ α β
    unfold christoffel4
    refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ => ?_)
    exact ((hinv3 ρ σ).of_le (by norm_num)).mul (((hdg2 α β σ).add (hdg2 β α σ)).sub (hdg2 σ α β))
  refine ⟨hΓ2, fun ρ σ α β => ?_⟩
  unfold riemann4
  refine ((contDiffOn_pderivE4 hU (n := 1) (hΓ2 ρ β σ) α).sub
    (contDiffOn_pderivE4 hU (n := 1) (hΓ2 ρ α σ) β)).add (ContDiffOn.sum fun μ _ => ?_)
  exact (((hΓ2 ρ α μ).of_le (by norm_num)).mul ((hΓ2 μ β σ).of_le (by norm_num))).sub
    (((hΓ2 ρ β μ).of_le (by norm_num)).mul ((hΓ2 μ α σ).of_le (by norm_num)))

lemma christoffel4_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (ρ α β : Fin 4) :
    christoffel4 g4 p ρ α β = christoffel4 g4 p ρ β α := by
  have hsymm_pderiv : ∀ σ : Fin 4,
      pderivE4 σ (fun q => g4 q α β) p = pderivE4 σ (fun q => g4 q β α) p := by
    intro σ
    unfold pderivE4
    have hev : (fun q => g4 q α β) =ᶠ[nhds p] (fun q => g4 q β α) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact congrFun (congrFun (hlor.symm q hq).eq β) α
    rw [hev.fderiv_eq]
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsymm_pderiv σ]
  ring

lemma sum_g4_mul_christoffel4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ α β : Fin 4) :
    ∑ ρ : Fin 4, g4 p τ ρ * christoffel4 g4 p ρ α β =
      (1 / 2 : ℝ) *
        (pderivE4 α (fun q => g4 q β τ) p +
         pderivE4 β (fun q => g4 q α τ) p -
         pderivE4 τ (fun q => g4 q α β) p) := by
  have hmul := (g4_mul_inv_of_lorentzian hlor hp).1
  unfold christoffel4
  have h1 :
      (∑ ρ : Fin 4, g4 p τ ρ *
        ((1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 p)⁻¹ ρ σ *
          (pderivE4 α (fun q => g4 q β σ) p +
           pderivE4 β (fun q => g4 q α σ) p -
           pderivE4 σ (fun q => g4 q α β) p))) =
      (1 / 2 : ℝ) * ∑ σ : Fin 4,
        (∑ ρ : Fin 4, g4 p τ ρ * (g4 p)⁻¹ ρ σ) *
          (pderivE4 α (fun q => g4 q β σ) p +
           pderivE4 β (fun q => g4 q α σ) p -
           pderivE4 σ (fun q => g4 q α β) p) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [h1]
  congr 1
  have hdelta : ∀ σ : Fin 4,
      (∑ ρ : Fin 4, g4 p τ ρ * (g4 p)⁻¹ ρ σ) = if τ = σ then 1 else 0 := by
    intro σ
    have h := congrFun (congrFun hmul τ) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hdelta]
  simp

lemma pderivE4_g4_eq_christoffel4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (γ α β : Fin 4) :
    pderivE4 γ (fun q => g4 q α β) p =
      (∑ ρ : Fin 4, g4 p β ρ * christoffel4 g4 p ρ γ α) +
      (∑ ρ : Fin 4, g4 p α ρ * christoffel4 g4 p ρ γ β) := by
  rw [sum_g4_mul_christoffel4 hlor hp β γ α, sum_g4_mul_christoffel4 hlor hp α γ β]
  have hsym : ∀ (μ ν κ : Fin 4),
      pderivE4 μ (fun q => g4 q ν κ) p = pderivE4 μ (fun q => g4 q κ ν) p := by
    intro μ ν κ
    unfold pderivE4
    have hev : (fun q => g4 q ν κ) =ᶠ[nhds p] (fun q => g4 q κ ν) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact congrFun (congrFun (hlor.symm q hq).eq κ) ν
    rw [hev.fderiv_eq]
  rw [hsym γ β α, hsym α γ β, hsym β γ α]
  ring

lemma riemann4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4) (ρ σ α β : Fin 4) :
    riemann4 g4 p ρ σ α β = - riemann4 g4 p ρ σ β α := by
  unfold riemann4
  simp only [Fin.sum_univ_four]
  ring

lemma riemannCov4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = - riemannCov4 g4 p τ σ β α := by
  unfold riemannCov4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [riemann4_skew_right g4 p ρ σ α β]
  ring

lemma riemann4_bianchi_first {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (ρ σ α β : Fin 4) :
    riemann4 g4 p ρ σ α β + riemann4 g4 p ρ α β σ + riemann4 g4 p ρ β σ α = 0 := by
  have hsym_p : ∀ (μ ν κ : Fin 4),
      pderivE4 μ (fun q => christoffel4 g4 q ρ ν κ) p =
        pderivE4 μ (fun q => christoffel4 g4 q ρ κ ν) p := by
    intro μ ν κ
    unfold pderivE4
    have hev : (fun q => christoffel4 g4 q ρ ν κ) =ᶠ[nhds p]
        (fun q => christoffel4 g4 q ρ κ ν) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact christoffel4_symm hU hlor hq ρ ν κ
    rw [hev.fderiv_eq]
  have hsym : ∀ μ ν κ : Fin 4, christoffel4 g4 p μ ν κ = christoffel4 g4 p μ κ ν :=
    fun μ ν κ => christoffel4_symm hU hlor hp μ ν κ
  unfold riemann4
  rw [hsym_p α β σ, hsym_p β σ α, hsym_p σ α β]
  have hq :
      (∑ μ : Fin 4, (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ)) +
      (∑ μ : Fin 4, (christoffel4 g4 p ρ β μ * christoffel4 g4 p μ σ α -
                     christoffel4 g4 p ρ σ μ * christoffel4 g4 p μ β α)) +
      (∑ μ : Fin 4, (christoffel4 g4 p ρ σ μ * christoffel4 g4 p μ α β -
                     christoffel4 g4 p ρ α μ * christoffel4 g4 p μ σ β)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hsym μ β σ, hsym μ σ α, hsym μ α β]
    ring
  linarith

lemma riemannCov4_bianchi_first {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β + riemannCov4 g4 p τ α β σ + riemannCov4 g4 p τ β σ α = 0 := by
  unfold riemannCov4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have hb := riemann4_bianchi_first hU hlor hp ρ σ α β
  calc g4 p τ ρ * riemann4 g4 p ρ σ α β + g4 p τ ρ * riemann4 g4 p ρ α β σ +
        g4 p τ ρ * riemann4 g4 p ρ β σ α
      = g4 p τ ρ * (riemann4 g4 p ρ σ α β + riemann4 g4 p ρ α β σ + riemann4 g4 p ρ β σ α) := by
        ring
    _ = 0 := by rw [hb, mul_zero]

lemma riemannCov4_skew_left {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = - riemannCov4 g4 p σ τ α β := by
  suffices hsum0 : riemannCov4 g4 p τ σ α β + riemannCov4 g4 p σ τ α β = 0 by linarith
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let g_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν q => g4 q μ ν
  have hdiff_g : ∀ μ ν : Fin 4, DifferentiableAt ℝ (g_fn μ ν) p :=
    fun μ ν => differentiableAt_of_contDiffOn hU (by decide) (hg4 μ ν) hp
  have hdiff_Γ : ∀ ρ μ ν : Fin 4, DifferentiableAt ℝ (fun q => christoffel4 g4 q ρ μ ν) p :=
    fun ρ μ ν => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 ρ μ ν) hp
  let S_fn : Fin 4 → SpacetimePt4 → ℝ := fun γ q =>
    ∑ ρ : Fin 4, (g_fn τ ρ q * christoffel4 g4 q ρ γ σ + g_fn σ ρ q * christoffel4 g4 q ρ γ τ)
  have hS_eq : ∀ γ : Fin 4, S_fn γ =ᶠ[nhds p] pderivE4 γ (g_fn τ σ) := by
    intro γ
    filter_upwards [hU.mem_nhds hp] with q hq
    dsimp [S_fn, g_fn]
    rw [Finset.sum_add_distrib]
    have hmc := pderivE4_g4_eq_christoffel4 hU hlor hq γ τ σ
    linarith
  have hdS_α : pderivE4 α (S_fn β) p = pderivE4 α (pderivE4 β (g_fn τ σ)) p :=
    congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 α)) (hS_eq β).fderiv_eq
  have hdS_β : pderivE4 β (S_fn α) p = pderivE4 β (pderivE4 α (g_fn τ σ)) p :=
    congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 β)) (hS_eq α).fderiv_eq
  have hcomm_g :
      pderivE4 α (pderivE4 β (g_fn τ σ)) p =
        pderivE4 β (pderivE4 α (g_fn τ σ)) p :=
    pderivE4_comm (((hg4 τ σ).of_le (by decide : (2 : WithTop ℕ∞) ≤ (3 : ℕ))).contDiffAt
      (hU.mem_nhds hp)) α β
  have hdS_diff : pderivE4 α (S_fn β) p - pderivE4 β (S_fn α) p = 0 := by
    rw [hdS_α, hdS_β, hcomm_g, sub_self]
  have hdS_expand : ∀ (μ γ : Fin 4),
      pderivE4 μ (S_fn γ) p =
        ∑ ρ : Fin 4,
          ((pderivE4 μ (g_fn τ ρ) p * christoffel4 g4 p ρ γ σ +
            g4 p τ ρ * pderivE4 μ (fun q => christoffel4 g4 q ρ γ σ) p) +
           (pderivE4 μ (g_fn σ ρ) p * christoffel4 g4 p ρ γ τ +
            g4 p σ ρ * pderivE4 μ (fun q => christoffel4 g4 q ρ γ τ) p)) := by
    intro μ γ
    change pderivE4 μ (fun q => ∑ ρ : Fin 4,
      (g_fn τ ρ q * christoffel4 g4 q ρ γ σ + g_fn σ ρ q * christoffel4 g4 q ρ γ τ)) p = _
    rw [pderivE4_finset_sum Finset.univ fun ρ _ =>
      ((hdiff_g τ ρ).fun_mul (hdiff_Γ ρ γ σ)).fun_add ((hdiff_g σ ρ).fun_mul (hdiff_Γ ρ γ τ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderivE4_add ((hdiff_g τ ρ).fun_mul (hdiff_Γ ρ γ σ)) ((hdiff_g σ ρ).fun_mul (hdiff_Γ ρ γ τ)),
      pderivE4_mul (hdiff_g τ ρ) (hdiff_Γ ρ γ σ),
      pderivE4_mul (hdiff_g σ ρ) (hdiff_Γ ρ γ τ)]
  rw [hdS_expand α β, hdS_expand β α] at hdS_diff
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  have hquad_cancel :
      (∑ ρ : Fin 4,
        (pderivE4 α (g_fn τ ρ) p * christoffel4 g4 p ρ β σ +
         pderivE4 α (g_fn σ ρ) p * christoffel4 g4 p ρ β τ -
         pderivE4 β (g_fn τ ρ) p * christoffel4 g4 p ρ α σ -
         pderivE4 β (g_fn σ ρ) p * christoffel4 g4 p ρ α τ)) =
      ∑ ρ : Fin 4, ∑ μ : Fin 4,
        (g4 p τ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ) +
         g4 p σ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ)) := by
    dsimp only [g_fn]
    simp_rw [pderivE4_g4_eq_christoffel4 hU hlor hp α τ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp α σ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp β τ _,
      pderivE4_g4_eq_christoffel4 hU hlor hp β σ _]
    simp only [Fin.sum_univ_four,
      hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
    ring
  unfold riemannCov4 riemann4
  have hgoal :
      (∑ ρ : Fin 4,
        g4 p τ ρ *
          (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
           pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p +
           ∑ μ : Fin 4,
             (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
              christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ))) +
      (∑ ρ : Fin 4,
        g4 p σ ρ *
          (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
           pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p +
           ∑ μ : Fin 4,
             (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
              christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) =
      ((∑ ρ : Fin 4,
          ((pderivE4 α (g_fn τ ρ) p * christoffel4 g4 p ρ β σ +
            g4 p τ ρ * pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p) +
           (pderivE4 α (g_fn σ ρ) p * christoffel4 g4 p ρ β τ +
            g4 p σ ρ * pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p))) -
       (∑ ρ : Fin 4,
          ((pderivE4 β (g_fn τ ρ) p * christoffel4 g4 p ρ α σ +
            g4 p τ ρ * pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
           (pderivE4 β (g_fn σ ρ) p * christoffel4 g4 p ρ α τ +
            g4 p σ ρ * pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p)))) := by
    have h1 :
        (∑ ρ : Fin 4,
          g4 p τ ρ *
            (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
             pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p +
             ∑ μ : Fin 4,
               (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ))) +
        (∑ ρ : Fin 4,
          g4 p σ ρ *
            (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
             pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p +
             ∑ μ : Fin 4,
               (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) =
        (∑ ρ : Fin 4,
          (g4 p τ ρ * (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
                       pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
           g4 p σ ρ * (pderivE4 α (fun q => christoffel4 g4 q ρ β τ) p -
                       pderivE4 β (fun q => christoffel4 g4 q ρ α τ) p))) +
        (∑ ρ : Fin 4, ∑ μ : Fin 4,
          (g4 p τ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
                       christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ) +
           g4 p σ ρ * (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β τ -
                       christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α τ))) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1, ← hquad_cancel]
    simp only [Fin.sum_univ_four]
    ring
  rw [hgoal, hdS_diff]

lemma riemannCov4_pair_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (τ σ α β : Fin 4) :
    riemannCov4 g4 p τ σ α β = riemannCov4 g4 p α β τ σ := by
  have hb1 := riemannCov4_bianchi_first hU hlor hp τ σ α β
  have hb2 := riemannCov4_bianchi_first hU hlor hp σ α β τ
  have hb3 := riemannCov4_bianchi_first hU hlor hp α β τ σ
  have hb4 := riemannCov4_bianchi_first hU hlor hp β τ σ α
  have hs1 := riemannCov4_skew_left hU hg4 hlor hp τ σ α β
  have hs2 := riemannCov4_skew_left hU hg4 hlor hp τ α β σ
  have hs3 := riemannCov4_skew_left hU hg4 hlor hp τ β σ α
  have hs4 := riemannCov4_skew_left hU hg4 hlor hp σ α β τ
  have hs5 := riemannCov4_skew_left hU hg4 hlor hp σ β τ α
  have hs6 := riemannCov4_skew_left hU hg4 hlor hp α β τ σ
  have hr1 := riemannCov4_skew_right g4 p α τ β σ
  have hr2 := riemannCov4_skew_right g4 p β τ σ α
  have hr3 := riemannCov4_skew_right g4 p σ τ α β
  have hr4 := riemannCov4_skew_right g4 p β σ τ α
  have hr5 := riemannCov4_skew_right g4 p τ α β σ
  have hr6 := riemannCov4_skew_right g4 p α σ β τ
  linarith

/-! ### 2. General unit-observer Riemannian geometry and quaternion-adapted orthonormal frames -/

/-- Lowered observer covector `u^♭ = g(p) u` for any tangent vector `u : Fin 4 → ℝ`. -/
def unitObserverCovec4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (g4 p).mulVec u

/-- Positive-definite observer Riemannian metric `G_u = g + 2 u^♭ ⊗ u^♭` associated to any unit
timelike vector `u` (`g(u, u) = -1`). -/
def unitObserverMetric4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => g4 p α β + 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u β

/-- Inverse observer Riemannian metric `G_u⁻¹ = g⁻¹ + 2 u ⊗ u` for `g(u, u) = -1`. -/
def unitObserverInv4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => (g4 p)⁻¹ α β + 2 * u α * u β

lemma unitObserverMetric4_eq_observerRiemannianMetric4 (g4 : Sym2Field4) (p : SpacetimePt4) :
    unitObserverMetric4 g4 p (admObserverVec4 g4 p) = observerRiemannianMetric4 g4 p := rfl

lemma unitObserverInv4_eq_observerRiemannianInv4 (g4 : Sym2Field4) (p : SpacetimePt4) :
    unitObserverInv4 g4 p (admObserverVec4 g4 p) = observerRiemannianInv4 g4 p := rfl

lemma unitObserverMetric4_isSymm {g4 : Sym2Field4} {p : SpacetimePt4}
    (hsym : (g4 p).IsSymm) (u : Fin 4 → ℝ) :
    (unitObserverMetric4 g4 p u).IsSymm := by
  ext α β
  rw [Matrix.transpose_apply, unitObserverMetric4, Matrix.of_apply, Matrix.of_apply]
  have h1 : g4 p β α = g4 p α β := by
    have := congrFun (congrFun hsym.eq α) β
    simpa [Matrix.transpose_apply] using this
  rw [h1]; ring

lemma unitObserverInv4_isSymm {g4 : Sym2Field4} {p : SpacetimePt4}
    (hsym : (g4 p).IsSymm) (u : Fin 4 → ℝ) :
    (unitObserverInv4 g4 p u).IsSymm := by
  have hinv : (g4 p)⁻¹.IsSymm := hsym.inv
  ext α β
  rw [Matrix.transpose_apply, unitObserverInv4, Matrix.of_apply, Matrix.of_apply]
  have h1 : (g4 p)⁻¹ β α = (g4 p)⁻¹ α β := by
    have := congrFun (congrFun hinv.eq α) β
    simpa [Matrix.transpose_apply] using this
  rw [h1]; ring

/-- Exact matrix inverse relations `G_u * G_u⁻¹ = 1` and `G_u⁻¹ * G_u = 1` for any symmetric
nonsingular `g4 p` and unit timelike vector `u` (`u ⬝ᵥ (g4 p *ᵥ u) = -1`). -/
lemma unitObserverMetric4_mul_inv (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (hsym : (g4 p).IsSymm) (hdet : IsUnit (g4 p).det)
    (hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    unitObserverMetric4 g4 p u * unitObserverInv4 g4 p u = 1 ∧
    unitObserverInv4 g4 p u * unitObserverMetric4 g4 p u = 1 := by
  have hginv : g4 p * (g4 p)⁻¹ = 1 := Matrix.mul_nonsing_inv (g4 p) hdet
  have hginv' : (g4 p)⁻¹ * g4 p = 1 := Matrix.nonsing_inv_mul (g4 p) hdet
  have hinv_sym : (g4 p)⁻¹.IsSymm := hsym.inv
  have hmul_right : unitObserverMetric4 g4 p u * unitObserverInv4 g4 p u = 1 := by
    ext α γ
    rw [Matrix.mul_apply]
    have h_lhs :
        (∑ x : Fin 4, unitObserverMetric4 g4 p u α x * unitObserverInv4 g4 p u x γ) =
        (∑ x : Fin 4, g4 p α x * (g4 p)⁻¹ x γ) +
        (∑ x : Fin 4, g4 p α x * (2 * u x * u γ)) +
        (∑ x : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u x * (g4 p)⁻¹ x γ) +
        (∑ x : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u x *
          (2 * u x * u γ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [unitObserverMetric4, unitObserverInv4, Matrix.of_apply, Matrix.of_apply]
      ring
    have h1 : ∑ β : Fin 4, g4 p α β * (g4 p)⁻¹ β γ = (1 : Matrix (Fin 4) (Fin 4) ℝ) α γ := by
      rw [← Matrix.mul_apply, hginv]
    have h2 : ∑ β : Fin 4, g4 p α β * (2 * u β * u γ) =
        2 * unitObserverCovec4 g4 p u α * u γ := by
      calc ∑ β : Fin 4, g4 p α β * (2 * u β * u γ)
          = (∑ β : Fin 4, g4 p α β * u β) * (2 * u γ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
        _ = 2 * unitObserverCovec4 g4 p u α * u γ := by
              change unitObserverCovec4 g4 p u α * (2 * u γ) = _; ring
    have h3 : ∑ β : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u β *
        (g4 p)⁻¹ β γ = 2 * unitObserverCovec4 g4 p u α * u γ := by
      have h3a : ∑ β : Fin 4, unitObserverCovec4 g4 p u β * (g4 p)⁻¹ β γ = u γ := by
        calc ∑ β : Fin 4, unitObserverCovec4 g4 p u β * (g4 p)⁻¹ β γ
            = ∑ β : Fin 4, (∑ μ : Fin 4, g4 p β μ * u μ) * (g4 p)⁻¹ γ β := by
                refine Finset.sum_congr rfl fun β _ => ?_
                have hentry : (g4 p)⁻¹ β γ = (g4 p)⁻¹ γ β := by
                  have := congrFun (congrFun hinv_sym.eq γ) β
                  simpa [Matrix.transpose_apply] using this
                have hcov_def : unitObserverCovec4 g4 p u β = ∑ μ : Fin 4, g4 p β μ * u μ := by
                  unfold unitObserverCovec4 Matrix.mulVec dotProduct; rfl
                rw [hentry, hcov_def]
          _ = ∑ β : Fin 4, ∑ μ : Fin 4, (g4 p β μ * u μ) * (g4 p)⁻¹ γ β :=
                Finset.sum_congr rfl fun β _ => Finset.sum_mul _ _ _
          _ = ∑ μ : Fin 4, ∑ β : Fin 4, ((g4 p)⁻¹ γ β * g4 p β μ) * u μ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ => by ring
          _ = ∑ μ : Fin 4, (∑ β : Fin 4, (g4 p)⁻¹ γ β * g4 p β μ) * u μ :=
                Finset.sum_congr rfl fun μ _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ μ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) γ μ * u μ := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                rw [← Matrix.mul_apply, hginv']
          _ = u γ := congrFun (Matrix.one_mulVec u) γ
      calc ∑ β : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u β *
            (g4 p)⁻¹ β γ
          = 2 * unitObserverCovec4 g4 p u α *
              ∑ β : Fin 4, unitObserverCovec4 g4 p u β * (g4 p)⁻¹ β γ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
        _ = 2 * unitObserverCovec4 g4 p u α * u γ := by rw [h3a]
    have h4 : ∑ β : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u β *
        (2 * u β * u γ) = -4 * unitObserverCovec4 g4 p u α * u γ := by
      have hdot : ∑ β : Fin 4, u β * unitObserverCovec4 g4 p u β = -1 := hunit
      calc ∑ β : Fin 4, 2 * unitObserverCovec4 g4 p u α * unitObserverCovec4 g4 p u β *
            (2 * u β * u γ)
          = (4 * unitObserverCovec4 g4 p u α * u γ) *
              ∑ β : Fin 4, u β * unitObserverCovec4 g4 p u β := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
        _ = -4 * unitObserverCovec4 g4 p u α * u γ := by rw [hdot]; ring
    rw [h_lhs, h1, h2, h3, h4]
    ring
  refine ⟨hmul_right, ?_⟩
  have htr := congrArg Matrix.transpose hmul_right
  rw [Matrix.transpose_mul, (unitObserverMetric4_isSymm hsym u).eq,
      (unitObserverInv4_isSymm hsym u).eq, Matrix.transpose_one] at htr
  exact htr

/-- Strict positive-definiteness of `G_u = g + 2 u^♭ ⊗ u^♭` and `G_u⁻¹ = g⁻¹ + 2 u ⊗ u` for
every unit timelike vector `u` (`g(u, u) = -1`) in a 4D Lorentzian metric of signature
`(-, +, +, +)`, proved by 2D-vs-3D subspace dimension intersection in `ℝ⁴`. -/
lemma unitObserverMetric4_posDef {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    (unitObserverMetric4 g4 p u).PosDef ∧ (unitObserverInv4 g4 p u).PosDef := by
  have hsym : (g4 p).IsSymm := hlor.symm p hp
  have hdet : IsUnit (g4 p).det := isUnit_det_of_lorentzian hlor hp
  obtain ⟨E₀, hE₀_pos⟩ := hlor.spatial_posDef p hp
  have hbilin_symm : ∀ x y : Fin 4 → ℝ,
      dotProduct x ((g4 p).mulVec y) = dotProduct y ((g4 p).mulVec x) := by
    intro x y
    calc dotProduct x ((g4 p).mulVec y)
        = dotProduct (Matrix.vecMul x (g4 p)) y := Matrix.dotProduct_mulVec x (g4 p) y
      _ = dotProduct (Matrix.vecMul x (g4 p)ᵀ) y := by rw [hsym.eq]
      _ = dotProduct ((g4 p).mulVec x) y := by rw [Matrix.vecMul_transpose]
      _ = dotProduct y ((g4 p).mulVec x) := dotProduct_comm _ _
  -- Every nonzero vector `g`-orthogonal to `u` is strictly spacelike (`w ⬝ᵥ g w > 0`).
  have horth_pos : ∀ w : Fin 4 → ℝ, w ≠ 0 →
      dotProduct w ((g4 p).mulVec u) = 0 →
      0 < dotProduct w ((g4 p).mulVec w) := by
    intro w hw_ne hwu
    by_contra hnot
    have hw_le : dotProduct w ((g4 p).mulVec w) ≤ 0 := le_of_not_gt hnot
    let fE : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.mulVecLin E₀
    have hE0_quad : ∀ y : Fin 3 → ℝ,
        dotProduct (star y) ((E₀ᵀ * g4 p * E₀).mulVec y) =
          dotProduct (E₀.mulVec y) ((g4 p).mulVec (E₀.mulVec y)) := by
      intro y
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    have hfE_inj : Function.Injective fE := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      by_contra hy_ne
      have hpos := hE₀_pos.dotProduct_mulVec_pos hy_ne
      have h0 : E₀.mulVec y = 0 := hy
      have hval := hE0_quad y
      rw [h0, zero_dotProduct] at hval
      linarith
    let V3 : Submodule ℝ (Fin 4 → ℝ) := LinearMap.range fE
    have hdim_V3 : Module.finrank ℝ V3 = 3 := by
      rw [LinearMap.finrank_range_of_inj hfE_inj, Module.finrank_fin_fun]
    let f2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun c => c 0 • u + c 1 • w
        map_add' := fun c d => by simp [add_smul]; abel
        map_smul' := fun r c => by simp [smul_add, mul_smul] }
    have hf2_inj : Function.Injective f2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hcomb : c 0 • u + c 1 • w = 0 := hc
      have hdot_u : dotProduct (c 0 • u + c 1 • w) ((g4 p).mulVec u) = 0 := by
        rw [hcomb, zero_dotProduct]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hunit, hwu] at hdot_u
      have hc0 : c 0 = 0 := by simp at hdot_u; linarith
      rw [hc0, zero_smul, zero_add] at hcomb
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right hw_ne
      ext i; fin_cases i <;> assumption
    let V2 : Submodule ℝ (Fin 4 → ℝ) := LinearMap.range f2
    have hdim_V2 : Module.finrank ℝ V2 = 2 := by
      rw [LinearMap.finrank_range_of_inj hf2_inj, Module.finrank_fin_fun]
    have hdim_sup : Module.finrank ℝ ↥(V2 ⊔ V3) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V2 ⊔ V3)
    have hdim_inf : 1 ≤ Module.finrank ℝ ↥(V2 ⊓ V3) := by
      have hrel := Submodule.finrank_sup_add_finrank_inf_eq V2 V3
      omega
    have hne_bot : (V2 ⊓ V3 : Submodule ℝ (Fin 4 → ℝ)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim_inf
      omega
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    rcases hz_mem with ⟨⟨c, rfl⟩, ⟨y, hy_eq⟩⟩
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hz_ne
      rw [← hy_eq, hy0, map_zero]
    -- On `V3 \ {0}`, `z ⬝ᵥ g z > 0`.
    have hz_pos : 0 < dotProduct (f2 c) ((g4 p).mulVec (f2 c)) := by
      rw [← hy_eq]
      have hpos := hE₀_pos.dotProduct_mulVec_pos hy_ne
      have heq := hE0_quad y
      change 0 < dotProduct (E₀.mulVec y) ((g4 p).mulVec (E₀.mulVec y))
      linarith
    -- On `V2`, `z ⬝ᵥ g z = -(c 0)² + (c 1)² (w ⬝ᵥ g w) ≤ 0`.
    have hz_nonpos : dotProduct (f2 c) ((g4 p).mulVec (f2 c)) ≤ 0 := by
      change dotProduct (c 0 • u + c 1 • w) ((g4 p).mulVec (c 0 • u + c 1 • w)) ≤ 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hbilin_symm u w, hwu, hunit]
      nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    linarith
  have hG_pos : (unitObserverMetric4 g4 p u).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hHerm : (unitObserverMetric4 g4 p u).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact unitObserverMetric4_isSymm hsym u
    refine ⟨hHerm, fun v hv => ?_⟩
    simp only [star_trivial]
    let c : ℝ := - dotProduct v ((g4 p).mulVec u)
    let w : Fin 4 → ℝ := v - c • u
    have hwu : dotProduct w ((g4 p).mulVec u) = 0 := by
      dsimp [w, c]
      rw [sub_dotProduct, smul_dotProduct, hunit]
      ring
    have hv_decomp : v = c • u + w := by dsimp [w]; abel
    have hG_eval :
        dotProduct v ((unitObserverMetric4 g4 p u).mulVec v) =
          c ^ 2 + dotProduct w ((g4 p).mulVec w) := by
      have hexp :
          dotProduct v ((unitObserverMetric4 g4 p u).mulVec v) =
            dotProduct v ((g4 p).mulVec v) + 2 * (dotProduct v ((g4 p).mulVec u)) ^ 2 := by
        unfold unitObserverMetric4 unitObserverCovec4 Matrix.mulVec dotProduct
        simp only [Matrix.of_apply, Fin.sum_univ_four]
        ring
      have hgv : dotProduct v ((g4 p).mulVec v) =
          - c ^ 2 + dotProduct w ((g4 p).mulVec w) := by
        conv_lhs => rw [hv_decomp]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [hbilin_symm u w, hwu, hunit]
        ring
      have hvc : dotProduct v ((g4 p).mulVec u) = -c := by dsimp [c]; ring
      rw [hexp, hgv, hvc]
      ring
    rw [hG_eval]
    by_cases hw0 : w = 0
    · have hc_ne : c ≠ 0 := by
        intro hc0
        apply hv
        rw [hv_decomp, hc0, hw0, zero_smul, zero_add]
      have h0 : dotProduct w ((g4 p).mulVec w) = 0 := by rw [hw0, zero_dotProduct]
      rw [h0, add_zero]
      exact sq_pos_of_ne_zero hc_ne
    · have hw_pos := horth_pos w hw0 hwu
      nlinarith [sq_nonneg c]
  refine ⟨hG_pos, ?_⟩
  obtain ⟨hmul1, hmul2⟩ := unitObserverMetric4_mul_inv g4 p u hsym hdet hunit
  have hinv_eq : unitObserverInv4 g4 p u = (unitObserverMetric4 g4 p u)⁻¹ :=
    (Matrix.inv_eq_right_inv hmul1).symm
  rw [hinv_eq]
  exact hG_pos.inv

/-- Left quaternion-multiplication `4 × 4` matrix `Q(q)` whose `0`-th column is `q : Fin 4 → ℝ` and
which satisfies `Q(q)ᵀ * Q(q) = (∑_a q_a²) • 1`. -/
def quatLeftMatrix4 (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => q 0
    | ⟨0, _⟩, ⟨1, _⟩ => -q 1
    | ⟨0, _⟩, ⟨2, _⟩ => -q 2
    | ⟨0, _⟩, ⟨3, _⟩ => -q 3
    | ⟨1, _⟩, ⟨0, _⟩ => q 1
    | ⟨1, _⟩, ⟨1, _⟩ => q 0
    | ⟨1, _⟩, ⟨2, _⟩ => -q 3
    | ⟨1, _⟩, ⟨3, _⟩ => q 2
    | ⟨2, _⟩, ⟨0, _⟩ => q 2
    | ⟨2, _⟩, ⟨1, _⟩ => q 3
    | ⟨2, _⟩, ⟨2, _⟩ => q 0
    | ⟨2, _⟩, ⟨3, _⟩ => -q 1
    | ⟨3, _⟩, ⟨0, _⟩ => q 3
    | ⟨3, _⟩, ⟨1, _⟩ => -q 2
    | ⟨3, _⟩, ⟨2, _⟩ => q 1
    | ⟨3, _⟩, ⟨3, _⟩ => q 0

lemma quatLeftMatrix4_col_zero (q : Fin 4 → ℝ) (a : Fin 4) :
    quatLeftMatrix4 q a 0 = q a := by
  fin_cases a <;> rfl

lemma quatLeftMatrix4_orthogonal {q : Fin 4 → ℝ} (hq : ∑ a : Fin 4, (q a) ^ 2 = 1) :
    (quatLeftMatrix4 q)ᵀ * quatLeftMatrix4 q = 1 ∧
    quatLeftMatrix4 q * (quatLeftMatrix4 q)ᵀ = 1 := by
  rw [Fin.sum_univ_four] at hq
  constructor
  · ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      dsimp [quatLeftMatrix4, Matrix.transpose_apply, Matrix.one_apply] <;>
      nlinarith [hq]
  · ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      dsimp [quatLeftMatrix4, Matrix.transpose_apply, Matrix.one_apply] <;>
      nlinarith [hq]

/-- Symmetric square-root factorization `H = L * Lᵀ` for any positive-definite `4 × 4` real matrix. -/
lemma posDef_exists_mul_transpose_self4 {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.PosDef) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, H = L * Lᵀ ∧ IsUnit L.det := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := (hH.1.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  let Dsqrt : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i : Fin 4 => Real.sqrt (hH.1.eigenvalues i))
  let L : Matrix (Fin 4) (Fin 4) ℝ := U * Dsqrt
  have hD_sq : Dsqrt * Dsqrtᵀ = Matrix.diagonal (hH.1.eigenvalues) := by
    dsimp [Dsqrt]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (le_of_lt (hH.eigenvalues_pos i))]
    · simp [hij]
  have hspec := hH.1.spectral_theorem
  have hspec' : H = U * Matrix.diagonal (hH.1.eigenvalues) * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have hLL : L * Lᵀ = H := by
    dsimp [L]
    rw [Matrix.transpose_mul]
    calc U * Dsqrt * (Dsqrtᵀ * Uᵀ)
        = U * (Dsqrt * Dsqrtᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (hH.1.eigenvalues) * Uᵀ := by rw [hD_sq]
      _ = H := hspec'.symm
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    have hd : H.det = 0 := by
      rw [← hLL, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    exact (ne_of_gt hH.det_pos) hd
  exact ⟨L, hLL.symm, isUnit_iff_ne_zero.mpr hdet_ne⟩

/-- **Quaternion-Adapted Lorentzian Orthonormal Frame Theorem**:
For any 4D Lorentzian metric `g4` (`(-, +, +, +)`) at `p ∈ U` and any unit timelike observer vector
`u` (`g(u, u) = -1`), there exists an invertible frame matrix `E : Matrix (Fin 4) (Fin 4) ℝ` whose
`0`-th column is `u` and which simultaneously diagonalizes `G_u` to `I₄` and `g4 p` to
`η = diag(-1, +1, +1, +1)`. -/
lemma exists_adaptedLorentzianFrame4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    ∃ E : Matrix (Fin 4) (Fin 4) ℝ,
      IsUnit E.det ∧
      (∀ α : Fin 4, E α 0 = u α) ∧
      E * Eᵀ = unitObserverInv4 g4 p u ∧
      Eᵀ * unitObserverMetric4 g4 p u * E = 1 ∧
      Eᵀ * g4 p * E = minkowskiMetric4 p ∧
      (∀ α β : Fin 4,
        (g4 p)⁻¹ α β =
          -(E α 0 * E β 0) + E α 1 * E β 1 + E α 2 * E β 2 + E α 3 * E β 3) := by
  have hsym : (g4 p).IsSymm := hlor.symm p hp
  have hdet : IsUnit (g4 p).det := isUnit_det_of_lorentzian hlor hp
  obtain ⟨hG_pos, hGinv_pos⟩ := unitObserverMetric4_posDef hlor hp hunit
  obtain ⟨hmul1, hmul2⟩ := unitObserverMetric4_mul_inv g4 p u hsym hdet hunit
  obtain ⟨L, hGinv_LL, hL_unit⟩ := posDef_exists_mul_transpose_self4 hGinv_pos
  let Gmat := unitObserverMetric4 g4 p u
  let q : Fin 4 → ℝ := (Lᵀ * Gmat).mulVec u
  have hGu_u : dotProduct u (Gmat.mulVec u) = 1 := by
    have hexp : dotProduct u (Gmat.mulVec u) =
        dotProduct u ((g4 p).mulVec u) + 2 * (dotProduct u ((g4 p).mulVec u)) ^ 2 := by
      dsimp [Gmat]
      unfold unitObserverMetric4 unitObserverCovec4 Matrix.mulVec dotProduct
      simp only [Matrix.of_apply, Fin.sum_univ_four]
      ring
    rw [hexp, hunit]; norm_num
  have hq_unit : ∑ a : Fin 4, (q a) ^ 2 = 1 := by
    have hsq_dot : (∑ a : Fin 4, (q a) ^ 2) = dotProduct q q := by
      simp [dotProduct, sq]
    rw [hsq_dot]
    dsimp [q]
    have hqq : dotProduct ((Lᵀ * Gmat).mulVec u) ((Lᵀ * Gmat).mulVec u) =
        dotProduct u ((Gmatᵀ * (L * Lᵀ) * Gmat).mulVec u) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [hqq, (unitObserverMetric4_isSymm hsym u).eq, ← hGinv_LL]
    change dotProduct u (((Gmat * unitObserverInv4 g4 p u) * Gmat).mulVec u) = 1
    rw [hmul1, Matrix.one_mul]
    exact hGu_u
  let Q := quatLeftMatrix4 q
  obtain ⟨hQtQ, hQQt⟩ := quatLeftMatrix4_orthogonal hq_unit
  let E : Matrix (Fin 4) (Fin 4) ℝ := L * Q
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0
    have : (Qᵀ * Q).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hQtQ, Matrix.det_one] at this
    exact one_ne_zero this
  have hE_unit : IsUnit E.det := by
    dsimp [E]
    rw [Matrix.det_mul]
    exact hL_unit.mul (isUnit_iff_ne_zero.mpr hQ_det_ne)
  have hEEt : E * Eᵀ = unitObserverInv4 g4 p u := by
    dsimp [E]
    rw [Matrix.transpose_mul]
    calc L * Q * (Qᵀ * Lᵀ)
        = L * (Q * Qᵀ) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * Lᵀ := by rw [hQQt]
      _ = L * Lᵀ := by rw [Matrix.mul_one]
      _ = unitObserverInv4 g4 p u := hGinv_LL.symm
  have hE_col0 : ∀ α : Fin 4, E α 0 = u α := by
    have hvec : E.mulVec (fun a => if a = 0 then 1 else 0) = u := by
      have hQ0 : Q.mulVec (fun a => if a = 0 then 1 else 0) = q := by
        ext a
        simp [Q, Matrix.mulVec, dotProduct, quatLeftMatrix4_col_zero]
      dsimp [E]
      rw [← Matrix.mulVec_mulVec, hQ0]
      dsimp [q]
      have hLLG : (L * (Lᵀ * Gmat)) = 1 := by
        rw [← Matrix.mul_assoc, ← hGinv_LL]
        exact hmul2
      calc L.mulVec ((Lᵀ * Gmat).mulVec u)
          = (L * (Lᵀ * Gmat)).mulVec u := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec u := by rw [hLLG]
        _ = u := Matrix.one_mulVec u
    intro α
    have hα := congrFun hvec α
    simpa [Matrix.mulVec, dotProduct] using hα
  have hEtGE : Eᵀ * Gmat * E = 1 := by
    have hinvE : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
    have hEinvE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE_unit
    calc Eᵀ * Gmat * E
        = E⁻¹ * (E * Eᵀ) * Gmat * E := by
            rw [← Matrix.mul_assoc E⁻¹ E Eᵀ, hEinvE, Matrix.one_mul]
      _ = E⁻¹ * (unitObserverInv4 g4 p u * Gmat) * E := by
            rw [hEEt]; simp only [Matrix.mul_assoc]
      _ = E⁻¹ * 1 * E := by rw [hmul2]
      _ = 1 := by rw [Matrix.mul_one, hEinvE]
  have hEt_ucov : ∀ a : Fin 4,
      (Eᵀ.mulVec (unitObserverCovec4 g4 p u)) a = if a = 0 then -1 else 0 := by
    -- Note `G_u u = - u^♭` because `(g + 2 u^♭ ⊗ u^♭) u = u^♭ + 2 (-1) u^♭ = - u^♭`!
    have hGu_eq_neg : Gmat.mulVec u = - unitObserverCovec4 g4 p u := by
      ext α
      have h1 : (Gmat.mulVec u) α =
          unitObserverCovec4 g4 p u α +
            2 * unitObserverCovec4 g4 p u α * dotProduct u ((g4 p).mulVec u) := by
        dsimp [Gmat]
        unfold unitObserverMetric4 unitObserverCovec4 Matrix.mulVec dotProduct
        simp only [Matrix.of_apply, Fin.sum_univ_four]
        ring
      rw [h1, hunit]
      simp; ring
    have hucov_eq : unitObserverCovec4 g4 p u = - (Gmat.mulVec (E.mulVec (fun b => if b = 0 then 1 else 0))) := by
      have hE0 : E.mulVec (fun b => if b = 0 then 1 else 0) = u := by
        ext α; simpa [Matrix.mulVec, dotProduct] using hE_col0 α
      rw [hE0, hGu_eq_neg, neg_neg]
    intro a
    rw [hucov_eq, Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hEtGE, Matrix.one_mulVec]
    split_ifs <;> ring
  have hEtgE : Eᵀ * g4 p * E = minkowskiMetric4 p := by
    ext a b
    have hG_entry : (Eᵀ * Gmat * E) a b = if a = b then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun hEtGE a) b
    have hsplit : (Eᵀ * Gmat * E) a b =
        (Eᵀ * g4 p * E) a b +
          2 * (Eᵀ.mulVec (unitObserverCovec4 g4 p u)) a *
              (Eᵀ.mulVec (unitObserverCovec4 g4 p u)) b := by
      dsimp [Gmat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, unitObserverMetric4, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    rw [hG_entry, hEt_ucov a, hEt_ucov b] at hsplit
    have hmink : minkowskiMetric4 p a b = if a = b then (if a = 0 then -1 else 1) else 0 := by
      simp [minkowskiMetric4, Matrix.diagonal_apply]
    rw [hmink]
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0 <;> simp [ha0] at hsplit ⊢ <;> linarith
    · simp [hab] at hsplit ⊢
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
        simp [ha0, hb0] at hab hsplit ⊢ <;> linarith
  have hginv_E : ∀ α β : Fin 4,
      (g4 p)⁻¹ α β =
        -(E α 0 * E β 0) + E α 1 * E β 1 + E α 2 * E β 2 + E α 3 * E β 3 := by
    intro α β
    have hinv_entry : unitObserverInv4 g4 p u α β = (E * Eᵀ) α β :=
      congrFun (congrFun hEEt.symm α) β
    rw [unitObserverInv4, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four] at hinv_entry
    simp only [Matrix.transpose_apply, hE_col0] at hinv_entry ⊢
    linarith
  exact ⟨E, hE_unit, hE_col0, hEEt, hEtGE, hEtgE, hginv_E⟩

/-! ### 3. Observer deformation curl identity and 4D vacuum algebraic curvature reconstruction -/

/-- Lowered `1`-form field `V^♭_γ(p) = ∑_δ g_{γδ}(p) V^δ(p)` of a spacetime vector field `V`. -/
def loweredVecField4 (g4 : Sym2Field4) (V : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (γ : Fin 4) : ℝ :=
  ∑ δ : Fin 4, g4 p γ δ * V p δ

/-- Spacetime covariant derivative `(∇_β om)_γ = ∂_β om_γ - ∑_ρ Γ^ρ_{βγ} om_ρ` of a `1`-form field `om`. -/
def covDerivCovec4 (g4 : Sym2Field4) (om : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (β γ : Fin 4) : ℝ :=
  pderivE4 β (fun q => om q γ) p - ∑ ρ : Fin 4, christoffel4 g4 p ρ β γ * om p ρ

/-- Spacetime covariant derivative `(∇_α B)_{βγ} = ∂_α B_{βγ} - Γ^μ_{αβ} B_{μγ} - Γ^μ_{αγ} B_{βμ}`
of a covariant `(0, 2)` tensor field `B`. -/
def covDeriv2Tensor4 (g4 : Sym2Field4) (B : SpacetimePt4 → Fin 4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (α β γ : Fin 4) : ℝ :=
  pderivE4 α (fun q => B q β γ) p -
    ∑ μ : Fin 4, (christoffel4 g4 p μ α β * B p μ γ + christoffel4 g4 p μ α γ * B p β μ)

/-- Metric compatibility `(∇_β V^♭)_γ = ∑_δ g_{γδ} (∇_β V)^δ` lowering `covDerivVec4`. -/
lemma covDerivCovec4_lowered_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {V : SpacetimePt4 → Fin 4 → ℝ} (hV : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => V q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U) (β γ : Fin 4) :
    covDerivCovec4 g4 (loweredVecField4 g4 V) p β γ =
      ∑ δ : Fin 4, g4 p γ δ * covDerivVec4 g4 V p β δ := by
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun q => g4 q μ ν) p :=
    fun μ ν => differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 μ ν) hp
  have hV_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => V q μ) p :=
    fun μ => (hV μ p hp).differentiableAt (hU.mem_nhds hp)
  have hpd : pderivE4 β (fun q => loweredVecField4 g4 V q γ) p =
      ∑ δ : Fin 4,
        (pderivE4 β (fun q => g4 q γ δ) p * V p δ +
         g4 p γ δ * pderivE4 β (fun q => V q δ) p) := by
    unfold loweredVecField4
    rw [pderivE4_finset_sum Finset.univ fun δ _ => (hg_diff γ δ).fun_mul (hV_diff δ)]
    refine Finset.sum_congr rfl fun δ _ => pderivE4_mul (hg_diff γ δ) (hV_diff δ) β
  unfold covDerivCovec4 covDerivVec4
  rw [hpd]
  simp_rw [pderivE4_g4_eq_christoffel4 hU hlor hp β γ _]
  unfold loweredVecField4
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  simp only [Fin.sum_univ_four,
    hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
  ring

/-- Equality of `G_u`-norms `|∇V|_{G_u}² = |∇V^♭|_{G_u}²` under index lowering by `g4 p`
(since `g G_u⁻¹ g = G_u`). -/
lemma observerDeformationNormSq_eq_covecNormSq4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {V : SpacetimePt4 → Fin 4 → ℝ} (hV : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => V q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (_hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      unitObserverInv4 g4 p u α β *
        unitObserverMetric4 g4 p u μ ν *
        covDerivVec4 g4 V p α μ *
        covDerivVec4 g4 V p β ν) =
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      unitObserverInv4 g4 p u α β *
        unitObserverInv4 g4 p u γ δ *
        covDerivCovec4 g4 (loweredVecField4 g4 V) p α γ *
        covDerivCovec4 g4 (loweredVecField4 g4 V) p β δ) := by
  have hsym : (g4 p).IsSymm := hlor.symm p hp
  have hgGinvg : g4 p * unitObserverInv4 g4 p u * g4 p = unitObserverMetric4 g4 p u := by
    have hginv : g4 p * (g4 p)⁻¹ = 1 := (g4_mul_inv_of_lorentzian hlor hp).1
    ext μ ν
    have hmul : (g4 p * unitObserverInv4 g4 p u * g4 p) μ ν =
        ((g4 p * (g4 p)⁻¹) * g4 p) μ ν +
          2 * unitObserverCovec4 g4 p u μ * unitObserverCovec4 g4 p u ν := by
      have hgsym_ν : ∀ a : Fin 4, g4 p ν a = g4 p a ν :=
        fun a => congrFun (congrFun hsym.eq a) ν
      simp only [Matrix.mul_apply, unitObserverInv4, Matrix.of_apply, unitObserverCovec4,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp_rw [hgsym_ν]
      ring
    rw [hmul, hginv, Matrix.one_mul, unitObserverMetric4, Matrix.of_apply]
  simp_rw [covDerivCovec4_lowered_eq hU hg4 hlor hV hp]
  have hinner : ∀ α β : Fin 4,
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        unitObserverInv4 g4 p u γ δ *
          (∑ μ : Fin 4, g4 p γ μ * covDerivVec4 g4 V p α μ) *
          (∑ ν : Fin 4, g4 p δ ν * covDerivVec4 g4 V p β ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g4 p * unitObserverInv4 g4 p u * g4 p) μ ν *
          covDerivVec4 g4 V p α μ * covDerivVec4 g4 V p β ν) := by
    intro α β
    have hgsym : ∀ a b : Fin 4, g4 p a b = g4 p b a :=
      fun a b => congrFun (congrFun hsym.eq b) a
    simp only [Matrix.mul_apply, Fin.sum_univ_four,
      hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
    ring
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  calc ∑ γ : Fin 4, ∑ δ : Fin 4,
        unitObserverInv4 g4 p u α β * unitObserverMetric4 g4 p u γ δ *
          covDerivVec4 g4 V p α γ * covDerivVec4 g4 V p β δ
      = unitObserverInv4 g4 p u α β *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (g4 p * unitObserverInv4 g4 p u * g4 p) μ ν *
              covDerivVec4 g4 V p α μ * covDerivVec4 g4 V p β ν) := by
          rw [hgGinvg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
    _ = unitObserverInv4 g4 p u α β *
          (∑ γ : Fin 4, ∑ δ : Fin 4,
            unitObserverInv4 g4 p u γ δ *
              (∑ μ : Fin 4, g4 p γ μ * covDerivVec4 g4 V p α μ) *
              (∑ ν : Fin 4, g4 p δ ν * covDerivVec4 g4 V p β ν)) := by
          rw [hinner α β]
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun δ _ => by ring

/-- Observer-contracted Riemann curvature `3`-tensor
`S_{αβγ}(p) = ∑_δ R_{αβγδ}(p) V^δ`. -/
def observerCurvProj4 (g4 : Sym2Field4) (p : SpacetimePt4) (v : Fin 4 → ℝ)
    (α β γ : Fin 4) : ℝ :=
  ∑ δ : Fin 4, riemannCov4 g4 p α β γ δ * v δ

/-- **Exact Ricci-Commutator Curl Identity for Observer Deformation (`S = curl B`)**:
For any `C³` Lorentzian metric `g4` on open `U` and any `C²` vector field `V` on `U`, setting
`B_{βγ} = (∇_β V^♭)_γ` gives
`(∇_α B)_{βγ} - (∇_β B)_{αγ} = ∑_δ R_{αβγδ} V^δ = observerCurvProj4 g4 p (V p) α β γ`. -/
lemma covCurl_observerDeformation_eq_curvProj4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {V : SpacetimePt4 → Fin 4 → ℝ} (hV : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => V q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U) (α β γ : Fin 4) :
    let B := covDerivCovec4 g4 (loweredVecField4 g4 V)
    covDeriv2Tensor4 g4 B p α β γ - covDeriv2Tensor4 g4 B p β α γ =
      observerCurvProj4 g4 p (V p) α β γ := by
  intro B
  let om := loweredVecField4 g4 V
  have hom_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => om q μ) U := by
    intro μ
    unfold om loweredVecField4
    exact ContDiffOn.sum fun δ _ => ((hg4 μ δ).of_le (by norm_num)).mul (hV δ)
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  have hom_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => om q μ) p :=
    fun μ => differentiableAt_of_contDiffOn hU (by decide) (hom_cd μ) hp
  have hdom_diff : ∀ ν μ : Fin 4, DifferentiableAt ℝ (pderivE4 ν (fun q => om q μ)) p :=
    fun ν μ => differentiableAt_of_contDiffOn hU (by decide)
      (contDiffOn_pderivE4 hU (n := 1) (hom_cd μ) ν) hp
  have hΓ_diff : ∀ ρ μ ν : Fin 4, DifferentiableAt ℝ (fun q => christoffel4 g4 q ρ μ ν) p :=
    fun ρ μ ν => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 ρ μ ν) hp
  have hom_comm : pderivE4 α (pderivE4 β (fun q => om q γ)) p =
      pderivE4 β (pderivE4 α (fun q => om q γ)) p :=
    pderivE4_comm ((hom_cd γ).contDiffAt (hU.mem_nhds hp)) α β
  have hΓ_sym : ∀ ρ μ ν : Fin 4, christoffel4 g4 p ρ μ ν = christoffel4 g4 p ρ ν μ :=
    fun ρ μ ν => christoffel4_symm hU hlor hp ρ μ ν
  have hpdB : ∀ (a b : Fin 4),
      pderivE4 a (fun q => B q b γ) p =
        pderivE4 a (pderivE4 b (fun q => om q γ)) p -
          ∑ ρ : Fin 4,
            (pderivE4 a (fun q => christoffel4 g4 q ρ b γ) p * om p ρ +
             christoffel4 g4 p ρ b γ * pderivE4 a (fun q => om q ρ) p) := by
    intro a b
    change pderivE4 a (fun q => pderivE4 b (fun z => om z γ) q -
      ∑ ρ : Fin 4, christoffel4 g4 q ρ b γ * om q ρ) p = _
    have hsum_diff : DifferentiableAt ℝ (fun q => ∑ ρ : Fin 4, christoffel4 g4 q ρ b γ * om q ρ) p :=
      DifferentiableAt.fun_sum fun ρ _ => (hΓ_diff ρ b γ).fun_mul (hom_diff ρ)
    rw [pderivE4_sub (hdom_diff b γ) hsum_diff a,
        pderivE4_finset_sum Finset.univ fun ρ _ => (hΓ_diff ρ b γ).fun_mul (hom_diff ρ)]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => pderivE4_mul (hΓ_diff ρ b γ) (hom_diff ρ) a
  have hricci_covec :
      covDeriv2Tensor4 g4 B p α β γ - covDeriv2Tensor4 g4 B p β α γ =
        - ∑ ρ : Fin 4, riemann4 g4 p ρ γ α β * om p ρ := by
    unfold covDeriv2Tensor4
    rw [hpdB α β, hpdB β α, hom_comm]
    unfold B covDerivCovec4 riemann4
    have hs_ab : ∀ μ : Fin 4, christoffel4 g4 p μ α β = christoffel4 g4 p μ β α :=
      fun μ => hΓ_sym μ α β
    simp_rw [hs_ab]
    simp only [Fin.sum_univ_four]
    ring
  rw [hricci_covec]
  unfold om loweredVecField4 observerCurvProj4
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  have hlow :
      (- ∑ ρ : Fin 4, riemann4 g4 p ρ γ α β * (∑ δ : Fin 4, g4 p ρ δ * V p δ)) =
      - ∑ δ : Fin 4, riemannCov4 g4 p δ γ α β * V p δ := by
    unfold riemannCov4
    simp only [Fin.sum_univ_four,
      hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
    ring
  rw [hlow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [riemannCov4_skew_left hU hg4 hlor hp δ γ α β,
      riemannCov4_pair_symm hU hg4 hlor hp γ δ α β]
  ring

/-- Squared `G_u`-norm `|Rm|_{G_u}²` of the `(0, 4)` Riemann curvature tensor at `p`. -/
def riemannObserverNormSq4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4,
    ∑ γ : Fin 4, ∑ γ' : Fin 4, ∑ δ : Fin 4, ∑ δ' : Fin 4,
      unitObserverInv4 g4 p u α α' * unitObserverInv4 g4 p u β β' *
        unitObserverInv4 g4 p u γ γ' * unitObserverInv4 g4 p u δ δ' *
        riemannCov4 g4 p α β γ δ * riemannCov4 g4 p α' β' γ' δ'

/-- Squared `G_u`-norm `|S|_{G_u}²` of `S_{αβγ} = ∑_δ R_{αβγδ} u^δ` at `p`. -/
def curvProjObserverNormSq4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
    unitObserverInv4 g4 p u α α' * unitObserverInv4 g4 p u β β' *
      unitObserverInv4 g4 p u γ γ' *
      observerCurvProj4 g4 p u α β γ * observerCurvProj4 g4 p u α' β' γ'

private lemma sum_orth_vec_bilin4 (Em : Fin 4 → Fin 4 → ℝ) (X Y : Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ α' : Fin 4, (∑ a : Fin 4, Em α a * Em α' a) * (X α * Y α')) =
      ∑ a : Fin 4, (∑ α : Fin 4, Em α a * X α) * (∑ α' : Fin 4, Em α' a * Y α') := by
  simp only [Fin.sum_univ_four]
  ring

private lemma sum_orth_bilinear4 {ι : Type*} [Fintype ι]
    (Em : Fin 4 → Fin 4 → ℝ) (K : ι → ι → ℝ) (T : Fin 4 → ι → ℝ) :
    (∑ α : Fin 4, ∑ α' : Fin 4, ∑ i : ι, ∑ i' : ι,
      (∑ a : Fin 4, Em α a * Em α' a) * K i i' * T α i * T α' i') =
    ∑ a : Fin 4, ∑ i : ι, ∑ i' : ι,
      K i i' * (∑ α : Fin 4, Em α a * T α i) * (∑ α' : Fin 4, Em α' a * T α' i') := by
  trans (∑ i : ι, ∑ i' : ι, K i i' *
      (∑ α : Fin 4, ∑ α' : Fin 4, (∑ a : Fin 4, Em α a * Em α' a) * (T α i * T α' i')))
  · trans (∑ α : Fin 4, ∑ i : ι, ∑ i' : ι, ∑ α' : Fin 4,
        (∑ a : Fin 4, Em α a * Em α' a) * K i i' * T α i * T α' i')
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α' _ => by ring
  · simp_rw [sum_orth_vec_bilin4]
    have hmul_a : ∀ i i' : ι,
        K i i' *
          (∑ a : Fin 4, (∑ α : Fin 4, Em α a * T α i) * (∑ α' : Fin 4, Em α' a * T α' i')) =
        ∑ a : Fin 4,
          K i i' * ((∑ α : Fin 4, Em α a * T α i) * (∑ α' : Fin 4, Em α' a * T α' i')) :=
      fun _ _ => Finset.mul_sum _ _ _
    simp_rw [hmul_a]
    trans (∑ i : ι, ∑ a : Fin 4, ∑ i' : ι,
        K i i' * ((∑ α : Fin 4, Em α a * T α i) * (∑ α' : Fin 4, Em α' a * T α' i')))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun i' _ => by ring

private lemma sum_orth_normSq2_4 (Em : Fin 4 → Fin 4 → ℝ) (T2 : Fin 4 → Fin 4 → ℝ) :
    (∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
      (∑ b : Fin 4, Em β b * Em β' b) * (∑ c : Fin 4, Em γ c * Em γ' c) *
        T2 β γ * T2 β' γ') =
    ∑ b : Fin 4, ∑ c : Fin 4,
      (∑ β : Fin 4, ∑ γ : Fin 4, Em β b * Em γ c * T2 β γ) ^ 2 := by
  rw [sum_orth_bilinear4 Em (fun γ γ' => ∑ c : Fin 4, Em γ c * Em γ' c) T2]
  refine Finset.sum_congr rfl fun b _ => ?_
  trans (∑ γ : Fin 4, ∑ γ' : Fin 4,
      (∑ c : Fin 4, Em γ c * Em γ' c) *
        ((∑ β : Fin 4, Em β b * T2 β γ) * (∑ β' : Fin 4, Em β' b * T2 β' γ')))
  · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => by ring
  · rw [sum_orth_vec_bilin4]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpull : (∑ γ : Fin 4, Em γ c * ∑ β : Fin 4, Em β b * T2 β γ) =
        ∑ β : Fin 4, ∑ γ : Fin 4, Em β b * Em γ c * T2 β γ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
    rw [hpull]
    ring

private lemma sum_orth_normSq3_4 (Em : Fin 4 → Fin 4 → ℝ) (T3 : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
      (∑ a : Fin 4, Em α a * Em α' a) * (∑ b : Fin 4, Em β b * Em β' b) *
        (∑ c : Fin 4, Em γ c * Em γ' c) * T3 α β γ * T3 α' β' γ') =
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, Em α a * Em β b * Em γ c * T3 α β γ) ^ 2 := by
  let P2 := Fin 4 × Fin 4
  let K2 : P2 → P2 → ℝ := fun p q =>
    (∑ b : Fin 4, Em p.1 b * Em q.1 b) * (∑ c : Fin 4, Em p.2 c * Em q.2 c)
  trans (∑ α : Fin 4, ∑ α' : Fin 4, ∑ p : P2, ∑ q : P2,
      (∑ a : Fin 4, Em α a * Em α' a) * K2 p q * T3 α p.1 p.2 * T3 α' q.1 q.2)
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4,
        (∑ a : Fin 4, Em α a * Em α' a) * (K2 (β, γ) (β', γ')) *
          T3 α β γ * T3 α' β' γ')
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β' _ =>
        Finset.sum_congr rfl fun γ' _ => by dsimp [K2]; ring
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [Fintype.sum_prod_type]
  · rw [sum_orth_bilinear4 Em K2 (fun α p => T3 α p.1 p.2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans (∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
        (∑ b : Fin 4, Em β b * Em β' b) * (∑ c : Fin 4, Em γ c * Em γ' c) *
          (∑ α : Fin 4, Em α a * T3 α β γ) * (∑ α' : Fin 4, Em α' a * T3 α' β' γ'))
    · rw [Fintype.sum_prod_type]
      trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4,
          K2 (β, γ) (β', γ') *
            (∑ α : Fin 4, Em α a * T3 α β γ) * (∑ α' : Fin 4, Em α' a * T3 α' β' γ'))
      · exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
          Fintype.sum_prod_type _
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
    · rw [sum_orth_normSq2_4 Em (fun β γ => ∑ α : Fin 4, Em α a * T3 α β γ)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hinner_eq :
          (∑ β : Fin 4, ∑ γ : Fin 4, Em β b * Em γ c * (∑ α : Fin 4, Em α a * T3 α β γ)) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, Em α a * Em β b * Em γ c * T3 α β γ) := by
        trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4,
            Em α a * Em β b * Em γ c * T3 α β γ)
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
        · trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
              Em α a * Em β b * Em γ c * T3 α β γ)
          · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
          · exact Finset.sum_comm
      rw [hinner_eq]

private lemma sum_orth_normSq4_4 (Em : Fin 4 → Fin 4 → ℝ)
    (T4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, ∑ α' : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4,
      ∑ γ : Fin 4, ∑ γ' : Fin 4, ∑ δ : Fin 4, ∑ δ' : Fin 4,
        (∑ a : Fin 4, Em α a * Em α' a) * (∑ b : Fin 4, Em β b * Em β' b) *
          (∑ c : Fin 4, Em γ c * Em γ' c) * (∑ d : Fin 4, Em δ d * Em δ' d) *
          T4 α β γ δ * T4 α' β' γ' δ') =
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        Em α a * Em β b * Em γ c * Em δ d * T4 α β γ δ) ^ 2 := by
  let P3 := Fin 4 × (Fin 4 × Fin 4)
  let K3 : P3 → P3 → ℝ := fun p q =>
    (∑ b : Fin 4, Em p.1 b * Em q.1 b) *
      (∑ c : Fin 4, Em p.2.1 c * Em q.2.1 c) *
      (∑ d : Fin 4, Em p.2.2 d * Em q.2.2 d)
  have hpair3 : ∀ f : P3 → P3 → ℝ,
      (∑ p : P3, ∑ q : P3, f p q) =
      ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4, ∑ δ : Fin 4, ∑ δ' : Fin 4,
        f (β, (γ, δ)) (β', (γ', δ')) := by
    intro f
    rw [Fintype.sum_prod_type]
    trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
        f (β, (γ, δ)) (β', (γ', δ')))
    · refine Finset.sum_congr rfl fun β _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun β' _ => Fintype.sum_prod_type _
    · refine Finset.sum_congr rfl fun β _ => ?_
      trans (∑ γ : Fin 4, ∑ β' : Fin 4, ∑ δ : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
          f (β, (γ, δ)) (β', (γ', δ')))
      · exact Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun γ _ => ?_
        exact Finset.sum_comm
  trans (∑ α : Fin 4, ∑ α' : Fin 4, ∑ p : P3, ∑ q : P3,
      (∑ a : Fin 4, Em α a * Em α' a) * K3 p q *
        T4 α p.1 p.2.1 p.2.2 * T4 α' q.1 q.2.1 q.2.2)
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    rw [hpair3]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ =>
        Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => by dsimp [K3]; ring
  · rw [sum_orth_bilinear4 Em K3 (fun α p => T4 α p.1 p.2.1 p.2.2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpair3, sum_orth_normSq3_4 Em (fun β γ δ => ∑ α : Fin 4, Em α a * T4 α β γ δ)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have hinner_eq :
        (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          Em β b * Em γ c * Em δ d * (∑ α : Fin 4, Em α a * T4 α β γ δ)) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          Em α a * Em β b * Em γ c * Em δ d * T4 α β γ δ) := by
      trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4,
          Em α a * Em β b * Em γ c * Em δ d * T4 α β γ δ)
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
          Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      · trans (∑ β : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, ∑ δ : Fin 4,
            Em α a * Em β b * Em γ c * Em δ d * T4 α β γ δ)
        · exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => Finset.sum_comm
        · trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              Em α a * Em β b * Em γ c * Em δ d * T4 α β γ δ)
          · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
          · exact Finset.sum_comm
    rw [hinner_eq]

/-- **Exact 4D Einstein Vacuum Algebraic Curvature Reconstruction Identity**:
In any 4-dimensional Einstein vacuum spacetime (`Ric^{(4)}(g) = 0`, signature `(-, +, +, +)`),
for **every** unit timelike observer vector `u` (`g(u, u) = -1`), the full Riemann curvature norm
`|Rm|_{G_u}²` is algebraically determined by the observer-contracted `3`-tensor
`S_{αβγ} = R_{αβγδ} u^δ` via the exact identity
`|Rm|_{G_u}² = 4 |S|_{G_u}²`. -/
theorem riemannCov4_normSq_eq_four_mul_curvProj4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1) :
    riemannObserverNormSq4 g4 p u = 4 * curvProjObserverNormSq4 g4 p u := by
  have hlor := hvac.lorentzian
  obtain ⟨E, _, hE0, hEEt, _, _, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hGinv_E : ∀ α β : Fin 4,
      unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    have h := congrFun (congrFun hEEt.symm α) β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using h
  -- Frame curvature components `Rt a b c d = R(e_a, e_b, e_c, e_d)` (kept opaque to tactics via `obtain`).
  obtain ⟨Rt, hRt_def⟩ : ∃ Rt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      Rt = fun a b c d =>
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          Em α a * Em β b * Em γ c * Em δ d * riemannCov4 g4 p α β γ δ := ⟨_, rfl⟩
  -- 1. Express `|S|_{G_u}²` in the adapted frame `E`.
  have hS_frame :
      curvProjObserverNormSq4 g4 p u =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (Rt a b c 0) ^ 2 := by
    have hRt0 : ∀ a b c : Fin 4,
        Rt a b c 0 = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          Em α a * Em β b * Em γ c * observerCurvProj4 g4 p u α β γ := by
      intro a b c
      rw [hRt_def]
      dsimp only [Em]
      unfold observerCurvProj4
      simp_rw [hE0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    unfold curvProjObserverNormSq4
    simp_rw [hGinv_E, hRt0]
    exact sum_orth_normSq3_4 Em (observerCurvProj4 g4 p u)
  -- 2. Express `|Rm|_{G_u}²` in the adapted frame `E`.
  have hRm_frame :
      riemannObserverNormSq4 g4 p u =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, (Rt a b c d) ^ 2 := by
    unfold riemannObserverNormSq4
    simp_rw [hGinv_E]
    rw [hRt_def]
    exact sum_orth_normSq4_4 Em (riemannCov4 g4 p)
  -- 3. Algebraic symmetries and vacuum trace equations of `Rt`.
  have hRt_skew_l : ∀ a b c d : Fin 4, Rt a b c d = - Rt b a c d := by
    intro a b c d
    rw [hRt_def]
    dsimp only
    conv_lhs =>
      arg 2; ext α; arg 2; ext β; arg 2; ext γ; arg 2; ext δ
      rw [riemannCov4_skew_left hU hg4 hlor hp α β γ δ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  have hRt_skew_r : ∀ a b c d : Fin 4, Rt a b c d = - Rt a b d c := by
    intro a b c d
    rw [hRt_def]
    dsimp only
    conv_lhs =>
      arg 2; ext α; arg 2; ext β; arg 2; ext γ; arg 2; ext δ
      rw [riemannCov4_skew_right g4 p α β γ δ]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring
  have hRt_pair : ∀ a b c d : Fin 4, Rt a b c d = Rt c d a b := by
    intro a b c d
    rw [hRt_def]
    dsimp only
    conv_lhs =>
      arg 2; ext α; arg 2; ext β; arg 2; ext γ; arg 2; ext δ
      rw [riemannCov4_pair_symm hU hg4 hlor hp α β γ δ]
    let P2 := Fin 4 × Fin 4
    have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
      fun _ => (Fintype.sum_prod_type _).symm
    trans (∑ ab : P2, ∑ gd : P2,
        Em ab.1 a * Em ab.2 b * Em gd.1 c * Em gd.2 d * riemannCov4 g4 p gd.1 gd.2 ab.1 ab.2)
    · rw [← hL2]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        hL2 (fun gd : P2 =>
          Em α a * Em β b * Em gd.1 c * Em gd.2 d * riemannCov4 g4 p gd.1 gd.2 α β)
    · rw [Finset.sum_comm, ← hL2]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
      rw [← hL2]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hRt_diag_l : ∀ a c d : Fin 4, Rt a a c d = 0 :=
    fun a c d => by linarith [hRt_skew_l a a c d]
  have hRt_diag_r : ∀ a b c : Fin 4, Rt a b c c = 0 :=
    fun a b c => by linarith [hRt_skew_r a b c c]
  -- 4. Vacuum trace equations `-Rt 0 b 0 d + Rt 1 b 1 d + Rt 2 b 2 d + Rt 3 b 3 d = 0`.
  have hRic_cov : ∀ β δ : Fin 4,
      ∑ α : Fin 4, ∑ γ : Fin 4, (g4 p)⁻¹ α γ * riemannCov4 g4 p α β γ δ = 0 := by
    intro β δ
    have hId := (g4_mul_inv_of_lorentzian hlor hp).2.1
    have hsym_inv := (g4_mul_inv_of_lorentzian hlor hp).2.2
    have h1 :
        (∑ α : Fin 4, ∑ γ : Fin 4, (g4 p)⁻¹ α γ * riemannCov4 g4 p α β γ δ) =
        ricci4 g4 p β δ := by
      unfold riemannCov4 ricci4
      have hinv_sym : ∀ a c : Fin 4, (g4 p)⁻¹ a c = (g4 p)⁻¹ c a :=
        fun a c => congrFun (congrFun hsym_inv.eq c) a
      have h2 :
          (∑ α : Fin 4, ∑ γ : Fin 4, (g4 p)⁻¹ α γ * ∑ ρ : Fin 4, g4 p α ρ * riemann4 g4 p ρ β γ δ) =
          ∑ γ : Fin 4, ∑ ρ : Fin 4,
            (∑ α : Fin 4, (g4 p)⁻¹ γ α * g4 p α ρ) * riemann4 g4 p ρ β γ δ := by
        simp only [Fin.sum_univ_four,
          hinv_sym 0 1, hinv_sym 0 2, hinv_sym 0 3, hinv_sym 1 2, hinv_sym 1 3, hinv_sym 2 3]
        ring
      rw [h2]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hd : ∀ ρ : Fin 4, (∑ α : Fin 4, (g4 p)⁻¹ γ α * g4 p α ρ) = if γ = ρ then 1 else 0 :=
        fun ρ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId γ) ρ
      simp_rw [hd]; simp
    rw [h1, hvac.ricci_eq_zero p hp β δ]
  have hRic_frame : ∀ b d : Fin 4,
      - Rt 0 b 0 d + Rt 1 b 1 d + Rt 2 b 2 d + Rt 3 b 3 d = 0 := by
    intro b d
    have h0 : ∑ β : Fin 4, ∑ δ : Fin 4, E β b * E δ d *
        (∑ α : Fin 4, ∑ γ : Fin 4, (g4 p)⁻¹ α γ * riemannCov4 g4 p α β γ δ) = 0 := by
      simp_rw [hRic_cov, mul_zero, Finset.sum_const_zero]
    simp_rw [hginv_E] at h0
    have hexp :
        (∑ β : Fin 4, ∑ δ : Fin 4, E β b * E δ d *
          (∑ α : Fin 4, ∑ γ : Fin 4,
            (-(E α 0 * E γ 0) + E α 1 * E γ 1 + E α 2 * E γ 2 + E α 3 * E γ 3) *
              riemannCov4 g4 p α β γ δ)) =
        - Rt 0 b 0 d + Rt 1 b 1 d + Rt 2 b 2 d + Rt 3 b 3 d := by
      rw [hRt_def]; dsimp only
      trans (∑ β : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
          (-(E α 0 * E β b * E γ 0 * E δ d * riemannCov4 g4 p α β γ δ) +
             E α 1 * E β b * E γ 1 * E δ d * riemannCov4 g4 p α β γ δ +
             E α 2 * E β b * E γ 2 * E δ d * riemannCov4 g4 p α β γ δ +
             E α 3 * E β b * E γ 3 * E δ d * riemannCov4 g4 p α β γ δ))
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
      · simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hswap4 : ∀ a : Fin 4,
            (∑ β : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
              E α a * E β b * E γ a * E δ d * riemannCov4 g4 p α β γ δ) =
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              E α a * E β b * E γ a * E δ d * riemannCov4 g4 p α β γ δ) := by
          intro a
          trans (∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              E α a * E β b * E γ a * E δ d * riemannCov4 g4 p α β γ δ)
          · refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap4 0, hswap4 1, hswap4 2, hswap4 3]
    rw [← hexp, h0]
  -- 5. Close `|Rm|_{G_u}² = 4 |S|_{G_u}²` by reducing to the 6 independent pair variables!
  rw [hRm_frame, hS_frame]
  -- Canonicalize every `Rt a b c d` (`a, b, c, d ∈ Fin 4`) to `a < b` and `c < d` with `(a,b) ≤ (c,d)`!
  have hr00 := hRic_frame 0 0
  have hr11 := hRic_frame 1 1
  have hr22 := hRic_frame 2 2
  have hr33 := hRic_frame 3 3
  have hr12 := hRic_frame 1 2
  have hr13 := hRic_frame 1 3
  have hr23 := hRic_frame 2 3
  rw [hRt_diag_l 0 0 0, hRt_skew_l 1 0 1 0, hRt_skew_r 0 1 1 0,
      hRt_skew_l 2 0 2 0, hRt_skew_r 0 2 2 0,
      hRt_skew_l 3 0 3 0, hRt_skew_r 0 3 3 0] at hr00
  rw [hRt_diag_l 1 1 1] at hr11
  rw [hRt_skew_l 2 1 2 1, hRt_skew_r 1 2 2 1, hRt_skew_l 3 1 3 1, hRt_skew_r 1 3 3 1] at hr11
  rw [hRt_diag_l 2 2 2, hRt_skew_l 3 2 3 2, hRt_skew_r 2 3 3 2] at hr22
  rw [hRt_diag_l 3 3 3] at hr33
  rw [hRt_diag_l 1 1 2, hRt_diag_r 2 1 2, hRt_skew_l 3 1 3 2, hRt_skew_r 1 3 3 2] at hr12
  rw [hRt_diag_l 1 1 3, hRt_diag_r 3 1 3, hRt_skew_r 2 1 2 3, hRt_skew_l 2 1 3 2,
      hRt_skew_r 1 2 3 2] at hr13
  rw [hRt_diag_l 2 2 3, hRt_diag_r 3 2 3] at hr23
  have hx12 : Rt 1 2 1 2 = (1 / 2 : ℝ) * (Rt 0 1 0 1 + Rt 0 2 0 2 - Rt 0 3 0 3) := by linarith
  have hx13 : Rt 1 3 1 3 = (1 / 2 : ℝ) * (Rt 0 1 0 1 - Rt 0 2 0 2 + Rt 0 3 0 3) := by linarith
  have hx23 : Rt 2 3 2 3 = (1 / 2 : ℝ) * (- Rt 0 1 0 1 + Rt 0 2 0 2 + Rt 0 3 0 3) := by linarith
  have hy12 : Rt 1 3 2 3 = Rt 0 1 0 2 := by linarith
  have hy13 : Rt 1 2 2 3 = - Rt 0 1 0 3 := by linarith
  have hy23 : Rt 1 2 1 3 = Rt 0 2 0 3 := by linarith
  have htr0 : Rt 0 3 0 3 = - Rt 0 1 0 1 - Rt 0 2 0 2 := by linarith
  -- Evaluate all 256 / 64 terms via pair/skew symmetries!
  have hpair_norm : ∀ a b : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, (Rt a b c d) ^ 2) =
      2 * ((Rt a b 0 1) ^ 2 + (Rt a b 0 2) ^ 2 + (Rt a b 0 3) ^ 2 +
           (Rt a b 1 2) ^ 2 + (Rt a b 1 3) ^ 2 + (Rt a b 2 3) ^ 2) := by
    intro a b
    simp only [Fin.sum_univ_four,
      hRt_diag_r a b 0, hRt_diag_r a b 1, hRt_diag_r a b 2, hRt_diag_r a b 3,
      hRt_skew_r a b 1 0, hRt_skew_r a b 2 0, hRt_skew_r a b 3 0,
      hRt_skew_r a b 2 1, hRt_skew_r a b 3 1, hRt_skew_r a b 3 2]
    ring
  have hS_pair : ∀ a b : Fin 4,
      (∑ c : Fin 4, (Rt a b c 0) ^ 2) =
      (Rt a b 0 1) ^ 2 + (Rt a b 0 2) ^ 2 + (Rt a b 0 3) ^ 2 := by
    intro a b
    simp only [Fin.sum_univ_four,
      hRt_diag_r a b 0, hRt_skew_r a b 1 0, hRt_skew_r a b 2 0, hRt_skew_r a b 3 0]
    ring
  simp_rw [hpair_norm, hS_pair]
  have houter : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∀ a : Fin 4, f a a = 0) →
      (∀ a b : Fin 4, f b a = f a b) →
      (∑ a : Fin 4, ∑ b : Fin 4, f a b) =
      2 * (f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3) := by
    intro f hdiag hsymf
    simp only [Fin.sum_univ_four,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hsymf 1 0, hsymf 2 0, hsymf 3 0, hsymf 2 1, hsymf 3 1, hsymf 3 2]
    ring
  rw [houter _ (fun a => by simp [hRt_diag_l]) (fun a b => by
        simp only [hRt_skew_l b a]; ring),
      houter _ (fun a => by simp [hRt_diag_l]) (fun a b => by
        simp only [hRt_skew_l b a]; ring)]
  rw [hRt_pair 1 2 0 1, hRt_pair 1 2 0 2, hRt_pair 1 2 0 3,
      hRt_pair 1 3 0 1, hRt_pair 1 3 0 2, hRt_pair 1 3 0 3,
      hRt_pair 2 3 0 1, hRt_pair 2 3 0 2, hRt_pair 2 3 0 3,
      hRt_pair 1 3 1 2, hRt_pair 2 3 1 2, hRt_pair 2 3 1 3,
      hRt_pair 0 2 0 1, hRt_pair 0 3 0 1, hRt_pair 0 3 0 2]
  rw [hx12, hx13, hx23, hy12, hy13, hy23, htr0]
  ring

/-! ### 4. Differential & contracted vacuum Bianchi identities, inhomogeneous Maxwell stress divergence, and two-observer causal flux bounds -/

/-- Covariant derivative `(∇_λ R)^ρ_{σαβ}(p)` of the `(1, 3)` Riemann tensor. -/
def covDerivRiemann4 (g4 : Sym2Field4) (p : SpacetimePt4) (lam ρ σ α β : Fin 4) : ℝ :=
  pderivE4 lam (fun q => riemann4 g4 q ρ σ α β) p +
    ∑ μ : Fin 4,
      (christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
       christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β -
       christoffel4 g4 p μ lam α * riemann4 g4 p ρ σ μ β -
       christoffel4 g4 p μ lam β * riemann4 g4 p ρ σ α μ)

/-- Covariant derivative `(∇_λ R_cov)_{τσαβ}(p)` of the `(0, 4)` lowered Riemann tensor. -/
def covDerivRiemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4) (lam τ σ α β : Fin 4) : ℝ :=
  pderivE4 lam (fun q => riemannCov4 g4 q τ σ α β) p -
    ∑ μ : Fin 4,
      (christoffel4 g4 p μ lam τ * riemannCov4 g4 p μ σ α β +
       christoffel4 g4 p μ lam σ * riemannCov4 g4 p τ μ α β +
       christoffel4 g4 p μ lam α * riemannCov4 g4 p τ σ μ β +
       christoffel4 g4 p μ lam β * riemannCov4 g4 p τ σ α μ)

/-- Classical differential second Bianchi identity
`(∇_λ R)^ρ_{σαβ} + (∇_α R)^ρ_{σβλ} + (∇_β R)^ρ_{σλα} = 0`. -/
lemma covDerivRiemann4_second_bianchi {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam ρ σ α β : Fin 4) :
    covDerivRiemann4 g4 p lam ρ σ α β +
      covDerivRiemann4 g4 p α ρ σ β lam +
      covDerivRiemann4 g4 p β ρ σ lam α = 0 := by
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let Γfn : Fin 4 → Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
    fun μ ν κ q => christoffel4 g4 q μ ν κ
  have hΓ_diff : ∀ μ ν κ : Fin 4, DifferentiableAt ℝ (Γfn μ ν κ) p :=
    fun μ ν κ => differentiableAt_of_contDiffOn hU (by decide) (hΓ2 μ ν κ) hp
  have hdΓ_diff : ∀ γ μ ν κ : Fin 4, DifferentiableAt ℝ (pderivE4 γ (Γfn μ ν κ)) p :=
    fun γ μ ν κ => differentiableAt_of_contDiffOn hU (by decide)
      (contDiffOn_pderivE4 hU (n := 1) (hΓ2 μ ν κ) γ) hp
  have hΓ_comm : ∀ γ1 γ2 μ ν κ : Fin 4,
      pderivE4 γ1 (pderivE4 γ2 (Γfn μ ν κ)) p = pderivE4 γ2 (pderivE4 γ1 (Γfn μ ν κ)) p :=
    fun γ1 γ2 μ ν κ =>
      pderivE4_comm ((hΓ2 μ ν κ).contDiffAt (hU.mem_nhds hp)) γ1 γ2
  have hΓ_sym : ∀ μ ν κ : Fin 4, christoffel4 g4 p μ ν κ = christoffel4 g4 p μ κ ν :=
    fun μ ν κ => christoffel4_symm hU hlor hp μ ν κ
  have hpderiv_R : ∀ (γ a b : Fin 4),
      pderivE4 γ (fun q => riemann4 g4 q ρ σ a b) p =
        (pderivE4 γ (pderivE4 a (Γfn ρ b σ)) p -
         pderivE4 γ (pderivE4 b (Γfn ρ a σ)) p) +
        ∑ μ : Fin 4,
          ((pderivE4 γ (Γfn ρ a μ) p * christoffel4 g4 p μ b σ +
            christoffel4 g4 p ρ a μ * pderivE4 γ (Γfn μ b σ) p) -
           (pderivE4 γ (Γfn ρ b μ) p * christoffel4 g4 p μ a σ +
            christoffel4 g4 p ρ b μ * pderivE4 γ (Γfn μ a σ) p)) := by
    intro γ a b
    have h1 : (fun q => riemann4 g4 q ρ σ a b) =
        fun q => (pderivE4 a (Γfn ρ b σ) q - pderivE4 b (Γfn ρ a σ) q) +
          ∑ μ : Fin 4, (Γfn ρ a μ q * Γfn μ b σ q - Γfn ρ b μ q * Γfn μ a σ q) := rfl
    rw [h1]
    have hd1 : DifferentiableAt ℝ
        (fun q => pderivE4 a (Γfn ρ b σ) q - pderivE4 b (Γfn ρ a σ) q) p :=
      (hdΓ_diff a ρ b σ).fun_sub (hdΓ_diff b ρ a σ)
    have hd2 : DifferentiableAt ℝ
        (fun q => ∑ μ : Fin 4, (Γfn ρ a μ q * Γfn μ b σ q - Γfn ρ b μ q * Γfn μ a σ q)) p :=
      DifferentiableAt.fun_sum fun μ _ =>
        ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ)).fun_sub
        ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ))
    rw [pderivE4_add hd1 hd2 γ, pderivE4_sub (hdΓ_diff a ρ b σ) (hdΓ_diff b ρ a σ) γ,
      pderivE4_finset_sum Finset.univ fun μ _ =>
        ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ)).fun_sub
        ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ))]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderivE4_sub ((hΓ_diff ρ a μ).fun_mul (hΓ_diff μ b σ))
      ((hΓ_diff ρ b μ).fun_mul (hΓ_diff μ a σ)) γ,
      pderivE4_mul (hΓ_diff ρ a μ) (hΓ_diff μ b σ) γ,
      pderivE4_mul (hΓ_diff ρ b μ) (hΓ_diff μ a σ) γ]
  unfold covDerivRiemann4
  rw [hpderiv_R lam α β, hpderiv_R α β lam, hpderiv_R β lam α]
  rw [hΓ_comm lam α ρ β σ, hΓ_comm α β ρ lam σ, hΓ_comm β lam ρ α σ]
  have htrail_cancel :
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ lam α * riemann4 g4 p ρ σ μ β -
         christoffel4 g4 p μ lam β * riemann4 g4 p ρ σ α μ)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ α β * riemann4 g4 p ρ σ μ lam -
         christoffel4 g4 p μ α lam * riemann4 g4 p ρ σ β μ)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ β lam * riemann4 g4 p ρ σ μ α -
         christoffel4 g4 p μ β α * riemann4 g4 p ρ σ lam μ)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [hΓ_sym μ α lam, hΓ_sym μ β α, hΓ_sym μ lam β,
      riemann4_skew_right g4 p ρ σ β μ,
      riemann4_skew_right g4 p ρ σ lam μ,
      riemann4_skew_right g4 p ρ σ α μ]
    ring
  have hrem_zero :
      (∑ μ : Fin 4,
        ((pderivE4 lam (Γfn ρ α μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ α μ * pderivE4 lam (Γfn μ β σ) p) -
         (pderivE4 lam (Γfn ρ β μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ β μ * pderivE4 lam (Γfn μ α σ) p) +
         (christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
          christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β))) +
      (∑ μ : Fin 4,
        ((pderivE4 α (Γfn ρ β μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ β μ * pderivE4 α (Γfn μ lam σ) p) -
         (pderivE4 α (Γfn ρ lam μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ lam μ * pderivE4 α (Γfn μ β σ) p) +
         (christoffel4 g4 p ρ α μ * riemann4 g4 p μ σ β lam -
          christoffel4 g4 p μ α σ * riemann4 g4 p ρ μ β lam))) +
      (∑ μ : Fin 4,
        ((pderivE4 β (Γfn ρ lam μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ lam μ * pderivE4 β (Γfn μ α σ) p) -
         (pderivE4 β (Γfn ρ α μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ α μ * pderivE4 β (Γfn μ lam σ) p) +
         (christoffel4 g4 p ρ β μ * riemann4 g4 p μ σ lam α -
          christoffel4 g4 p μ β σ * riemann4 g4 p ρ μ lam α))) = 0 := by
    unfold riemann4
    dsimp only [Γfn]
    simp only [Fin.sum_univ_four]
    ring
  have hsplit : ∀ (a b c : Fin 4),
      (∑ μ : Fin 4,
        (christoffel4 g4 p ρ a μ * riemann4 g4 p μ σ b c -
         christoffel4 g4 p μ a σ * riemann4 g4 p ρ μ b c -
         christoffel4 g4 p μ a b * riemann4 g4 p ρ σ μ c -
         christoffel4 g4 p μ a c * riemann4 g4 p ρ σ b μ)) =
      (∑ μ : Fin 4,
        (christoffel4 g4 p ρ a μ * riemann4 g4 p μ σ b c -
         christoffel4 g4 p μ a σ * riemann4 g4 p ρ μ b c)) +
      (∑ μ : Fin 4,
        (- christoffel4 g4 p μ a b * riemann4 g4 p ρ σ μ c -
         christoffel4 g4 p μ a c * riemann4 g4 p ρ σ b μ)) := by
    intro a b c
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [hsplit lam α β, hsplit α β lam, hsplit β lam α]
  linarith [htrail_cancel, hrem_zero,
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 lam (Γfn ρ α μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ α μ * pderivE4 lam (Γfn μ β σ) p) -
         (pderivE4 lam (Γfn ρ β μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ β μ * pderivE4 lam (Γfn μ α σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ lam μ * riemann4 g4 p μ σ α β -
          christoffel4 g4 p μ lam σ * riemann4 g4 p ρ μ α β),
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 α (Γfn ρ β μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ β μ * pderivE4 α (Γfn μ lam σ) p) -
         (pderivE4 α (Γfn ρ lam μ) p * christoffel4 g4 p μ β σ +
          christoffel4 g4 p ρ lam μ * pderivE4 α (Γfn μ β σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ α μ * riemann4 g4 p μ σ β lam -
          christoffel4 g4 p μ α σ * riemann4 g4 p ρ μ β lam),
    Finset.sum_add_distrib (s := Finset.univ)
      (f := fun μ : Fin 4 =>
        (pderivE4 β (Γfn ρ lam μ) p * christoffel4 g4 p μ α σ +
          christoffel4 g4 p ρ lam μ * pderivE4 β (Γfn μ α σ) p) -
         (pderivE4 β (Γfn ρ α μ) p * christoffel4 g4 p μ lam σ +
          christoffel4 g4 p ρ α μ * pderivE4 β (Γfn μ lam σ) p))
      (g := fun μ : Fin 4 =>
        christoffel4 g4 p ρ β μ * riemann4 g4 p μ σ lam α -
          christoffel4 g4 p μ β σ * riemann4 g4 p ρ μ lam α)]

/-- Metric compatibility `(∇_λ R_cov)_{τσαβ} = ∑_ρ g_{τρ} (∇_λ R)^ρ_{σαβ}`. -/
lemma covDerivRiemannCov4_eq_lowered {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam τ σ α β : Fin 4) :
    covDerivRiemannCov4 g4 p lam τ σ α β =
      ∑ ρ : Fin 4, g4 p τ ρ * covDerivRiemann4 g4 p lam ρ σ α β := by
  have hR1 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).2
  let g_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν q => g4 q μ ν
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (g_fn μ ν) p :=
    fun μ ν => differentiableAt_of_contDiffOn hU (by decide) (hg4 μ ν) hp
  have hR_diff : ∀ ρ' σ' α' β' : Fin 4, DifferentiableAt ℝ (fun q => riemann4 g4 q ρ' σ' α' β') p :=
    fun ρ' σ' α' β' => differentiableAt_of_contDiffOn hU (by decide) (hR1 ρ' σ' α' β') hp
  have hpderiv_cov :
      pderivE4 lam (fun q => riemannCov4 g4 q τ σ α β) p =
        ∑ ρ : Fin 4,
          (pderivE4 lam (g_fn τ ρ) p * riemann4 g4 p ρ σ α β +
           g4 p τ ρ * pderivE4 lam (fun q => riemann4 g4 q ρ σ α β) p) := by
    change pderivE4 lam (fun q => ∑ ρ : Fin 4, g_fn τ ρ q * riemann4 g4 q ρ σ α β) p = _
    rw [pderivE4_finset_sum Finset.univ fun ρ _ => (hg_diff τ ρ).fun_mul (hR_diff ρ σ α β)]
    refine Finset.sum_congr rfl fun ρ _ => pderivE4_mul (hg_diff τ ρ) (hR_diff ρ σ α β) lam
  unfold covDerivRiemannCov4 covDerivRiemann4
  rw [hpderiv_cov]
  dsimp only [g_fn]
  simp_rw [pderivE4_g4_eq_christoffel4 hU hlor hp lam τ _]
  unfold riemannCov4
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun (hlor.symm p hp).eq ν) μ
  simp only [Fin.sum_univ_four,
    hgsym 1 0, hgsym 2 0, hgsym 3 0, hgsym 2 1, hgsym 3 1, hgsym 3 2]
  ring

/-- Second Bianchi identity for `covDerivRiemannCov4` in the last three indices. -/
lemma covDerivRiemannCov4_second_bianchi {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν +
      covDerivRiemannCov4 g4 p μ α β ν lam +
      covDerivRiemannCov4 g4 p ν α β lam μ = 0 := by
  rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp lam α β μ ν,
    covDerivRiemannCov4_eq_lowered hU hg4 hlor hp μ α β ν lam,
    covDerivRiemannCov4_eq_lowered hU hg4 hlor hp ν α β lam μ,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have hb := covDerivRiemann4_second_bianchi hU hg4 hlor hp lam ρ β μ ν
  calc g4 p α ρ * covDerivRiemann4 g4 p lam ρ β μ ν +
        g4 p α ρ * covDerivRiemann4 g4 p μ ρ β ν lam +
        g4 p α ρ * covDerivRiemann4 g4 p ν ρ β lam μ
      = g4 p α ρ * (covDerivRiemann4 g4 p lam ρ β μ ν +
          covDerivRiemann4 g4 p μ ρ β ν lam +
          covDerivRiemann4 g4 p ν ρ β lam μ) := by ring
    _ = 0 := by rw [hb, mul_zero]

lemma covDerivRiemannCov4_pair_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν = covDerivRiemannCov4 g4 p lam μ ν α β := by
  have hpderiv_eq :
      pderivE4 lam (fun q => riemannCov4 g4 q α β μ ν) p =
        pderivE4 lam (fun q => riemannCov4 g4 q μ ν α β) p := by
    have hev : (fun q => riemannCov4 g4 q α β μ ν) =ᶠ[nhds p]
        (fun q => riemannCov4 g4 q μ ν α β) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact riemannCov4_pair_symm hU hg4 hlor hq α β μ ν
    exact congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 lam)) hev.fderiv_eq
  unfold covDerivRiemannCov4
  rw [hpderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [riemannCov4_pair_symm hU hg4 hlor hp κ β μ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α κ μ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α β κ ν,
    riemannCov4_pair_symm hU hg4 hlor hp α β μ κ]
  ring

lemma covDerivRiemannCov4_skew_right (g4 : Sym2Field4) (p : SpacetimePt4)
    (lam α β μ ν : Fin 4) :
    covDerivRiemannCov4 g4 p lam α β μ ν = - covDerivRiemannCov4 g4 p lam α β ν μ := by
  have hpderiv_neg :
      pderivE4 lam (fun q => riemannCov4 g4 q α β μ ν) p =
        - pderivE4 lam (fun q => riemannCov4 g4 q α β ν μ) p := by
    have hfn : (fun q => riemannCov4 g4 q α β μ ν) =
        fun q => (-1 : ℝ) * riemannCov4 g4 q α β ν μ := by
      ext q
      rw [riemannCov4_skew_right g4 q α β μ ν]
      ring
    rw [hfn, pderivE4_const_mul]
    ring
  unfold covDerivRiemannCov4
  rw [hpderiv_neg]
  have hsum :
      (∑ κ : Fin 4,
        (christoffel4 g4 p κ lam α * riemannCov4 g4 p κ β μ ν +
         christoffel4 g4 p κ lam β * riemannCov4 g4 p α κ μ ν +
         christoffel4 g4 p κ lam μ * riemannCov4 g4 p α β κ ν +
         christoffel4 g4 p κ lam ν * riemannCov4 g4 p α β μ κ)) =
      -(∑ κ : Fin 4,
        (christoffel4 g4 p κ lam α * riemannCov4 g4 p κ β ν μ +
         christoffel4 g4 p κ lam β * riemannCov4 g4 p α κ ν μ +
         christoffel4 g4 p κ lam ν * riemannCov4 g4 p α β κ μ +
         christoffel4 g4 p κ lam μ * riemannCov4 g4 p α β ν κ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [riemannCov4_skew_right g4 p κ β μ ν,
      riemannCov4_skew_right g4 p α κ μ ν,
      riemannCov4_skew_right g4 p α β κ ν,
      riemannCov4_skew_right g4 p α β μ κ]
    ring
  rw [hsum]
  ring

/-- **Contracted Vacuum Bianchi Identity**:
If `Ric^{(4)}(g) = 0` on open `U`, then `g^{λμ} (∇_λ R_cov)_{αβμν} = 0` everywhere on `U`. -/
lemma covDerivRiemannCov4_vacuum_div_zero {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (α β ν : Fin 4) :
    ∑ lam : Fin 4, ∑ μ : Fin 4,
      (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam α β μ ν = 0 := by
  have hlor := hvac.lorentzian
  have hId := (g4_mul_inv_of_lorentzian hlor hp).2.1
  have hpair :
      (∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam α β μ ν) =
      ∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam μ ν α β := by
    refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [covDerivRiemannCov4_pair_symm hU hg4 hlor hp lam α β μ ν]
  rw [hpair]
  have hcontract_R :
      (∑ lam : Fin 4, ∑ μ : Fin 4,
        (g4 p)⁻¹ lam μ * covDerivRiemannCov4 g4 p lam μ ν α β) =
      ∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam ν α β := by
    simp_rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp _ _ ν α β]
    have h1 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (g4 p)⁻¹ lam μ * ∑ ρ : Fin 4, g4 p μ ρ * covDerivRiemann4 g4 p lam ρ ν α β) =
        ∑ lam : Fin 4, ∑ ρ : Fin 4,
          (∑ μ : Fin 4, (g4 p)⁻¹ lam μ * g4 p μ ρ) * covDerivRiemann4 g4 p lam ρ ν α β := by
      simp only [Fin.sum_univ_four]
      ring
    rw [h1]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hdelta : ∀ ρ : Fin 4,
        (∑ μ : Fin 4, (g4 p)⁻¹ lam μ * g4 p μ ρ) = if lam = ρ then 1 else 0 :=
      fun ρ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId lam) ρ
    simp_rw [hdelta]
    simp
  rw [hcontract_R]
  have hb_sum :
      (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam ν α β) +
      (∑ lam : Fin 4, covDerivRiemann4 g4 p α lam ν β lam) +
      (∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν lam α) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun lam _ =>
      covDerivRiemann4_second_bianchi hU hg4 hlor hp lam lam ν α β
  have hR1 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).2
  have hR_diff : ∀ ρ' σ' α' β' : Fin 4, DifferentiableAt ℝ (fun q => riemann4 g4 q ρ' σ' α' β') p :=
    fun ρ' σ' α' β' => differentiableAt_of_contDiffOn hU (by decide) (hR1 ρ' σ' α' β') hp
  have hric_cov0 : ∀ (γ δ : Fin 4),
      ∑ lam : Fin 4, covDerivRiemann4 g4 p γ lam ν δ lam = 0 := by
    intro γ δ
    have hpderiv_ric0 : pderivE4 γ (fun q => ∑ lam : Fin 4, riemann4 g4 q lam ν lam δ) p = 0 := by
      have hev : (fun q => ∑ lam : Fin 4, riemann4 g4 q lam ν lam δ) =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact hvac.ricci_eq_zero q hq ν δ
      unfold pderivE4
      rw [hev.fderiv_eq]
      simp [fderiv_const_apply]
    rw [pderivE4_finset_sum Finset.univ fun lam _ => hR_diff lam ν lam δ] at hpderiv_ric0
    have hpderiv_skew :
        (∑ lam : Fin 4, pderivE4 γ (fun q => riemann4 g4 q lam ν δ lam) p) = 0 := by
      have hneg : ∀ lam : Fin 4,
          pderivE4 γ (fun q => riemann4 g4 q lam ν δ lam) p =
            - pderivE4 γ (fun q => riemann4 g4 q lam ν lam δ) p := by
        intro lam
        have hfn : (fun q => riemann4 g4 q lam ν δ lam) =
            fun q => (-1 : ℝ) * riemann4 g4 q lam ν lam δ := by
          ext q; rw [riemann4_skew_right g4 q lam ν δ lam]; ring
        rw [hfn, pderivE4_const_mul]; ring
      simp_rw [hneg, Finset.sum_neg_distrib, hpderiv_ric0, neg_zero]
    unfold covDerivRiemann4
    rw [Finset.sum_add_distrib, hpderiv_skew, zero_add]
    have hric_at_p : ∀ a b : Fin 4, ∑ lam : Fin 4, riemann4 g4 p lam a lam b = 0 :=
      fun a b => hvac.ricci_eq_zero p hp a b
    have hskew : ∀ a b c d : Fin 4, riemann4 g4 p a b c d = - riemann4 g4 p a b d c :=
      fun a b c d => riemann4_skew_right g4 p a b c d
    have hcancel_14 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) = 0 := by
      simp only [Fin.sum_univ_four]
      ring
    have hmid_23 :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have h1 : (∑ lam : Fin 4, riemann4 g4 p lam μ δ lam) = 0 := by
        simp_rw [hskew _ μ δ _, Finset.sum_neg_distrib, hric_at_p μ δ, neg_zero]
      have h2 : (∑ lam : Fin 4, riemann4 g4 p lam ν μ lam) = 0 := by
        simp_rw [hskew _ ν μ _, Finset.sum_neg_distrib, hric_at_p ν μ, neg_zero]
      have hsplit_μ :
          (∑ lam : Fin 4,
            (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
             christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) =
          - christoffel4 g4 p μ γ ν * (∑ lam : Fin 4, riemann4 g4 p lam μ δ lam) -
          christoffel4 g4 p μ γ δ * (∑ lam : Fin 4, riemann4 g4 p lam ν μ lam) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hsplit_μ, h1, h2]
      ring
    have htot :
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) =
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ ν δ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam ν δ μ)) +
        (∑ lam : Fin 4, ∑ μ : Fin 4,
          (- christoffel4 g4 p μ γ ν * riemann4 g4 p lam μ δ lam -
           christoffel4 g4 p μ γ δ * riemann4 g4 p lam ν μ lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [htot, hcancel_14, hmid_23, add_zero]
  have hterm3 :
      (∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν lam α) =
      -(∑ lam : Fin 4, covDerivRiemann4 g4 p β lam ν α lam) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hp_neg :
        pderivE4 β (fun q => riemann4 g4 q lam ν lam α) p =
          - pderivE4 β (fun q => riemann4 g4 q lam ν α lam) p := by
      have hfn : (fun q => riemann4 g4 q lam ν lam α) =
          fun q => (-1 : ℝ) * riemann4 g4 q lam ν α lam := by
        ext q; rw [riemann4_skew_right g4 q lam ν lam α]; ring
      rw [hfn, pderivE4_const_mul]; ring
    unfold covDerivRiemann4
    rw [hp_neg]
    have hs : ∀ μ : Fin 4,
        riemann4 g4 p μ ν lam α = - riemann4 g4 p μ ν α lam ∧
        riemann4 g4 p lam μ lam α = - riemann4 g4 p lam μ α lam ∧
        riemann4 g4 p lam ν μ α = - riemann4 g4 p lam ν α μ ∧
        riemann4 g4 p lam ν lam μ = - riemann4 g4 p lam ν μ lam :=
      fun μ => ⟨riemann4_skew_right g4 p μ ν lam α,
        riemann4_skew_right g4 p lam μ lam α,
        riemann4_skew_right g4 p lam ν μ α,
        riemann4_skew_right g4 p lam ν lam μ⟩
    have hsum_neg :
        (∑ μ : Fin 4,
          (christoffel4 g4 p lam β μ * riemann4 g4 p μ ν lam α -
           christoffel4 g4 p μ β ν * riemann4 g4 p lam μ lam α -
           christoffel4 g4 p μ β lam * riemann4 g4 p lam ν μ α -
           christoffel4 g4 p μ β α * riemann4 g4 p lam ν lam μ)) =
        -(∑ μ : Fin 4,
          (christoffel4 g4 p lam β μ * riemann4 g4 p μ ν α lam -
           christoffel4 g4 p μ β ν * riemann4 g4 p lam μ α lam -
           christoffel4 g4 p μ β α * riemann4 g4 p lam ν μ lam -
           christoffel4 g4 p μ β lam * riemann4 g4 p lam ν α μ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [(hs μ).1, (hs μ).2.1, (hs μ).2.2.1, (hs μ).2.2.2]
      ring
    rw [hsum_neg]
    ring
  rw [hric_cov0 α β, hterm3, hric_cov0 β α, neg_zero, add_zero, add_zero] at hb_sum
  exact hb_sum

/-- Symmetrized bilinear Maxwell stress-energy tensor `T_sym^λ_ρ(F, G)` for two `2`-forms `F, G`. -/
def maxwellStress4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (F G : Fin 4 → Fin 4 → ℝ) (lam ρ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
      (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * G ρ σ + G μ ν * F ρ σ)) -
  (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
      (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * G κ σ)

/-- Universal inhomogeneous principal divergence identity for the bilinear Maxwell stress tensor:
for any symmetric inverse metric `ginv`, antisymmetric `2`-forms `F, G`, and right-antisymmetric
`3`-tensors `DF, DG` (representing `(∇_λ F)_{μν}` and `(∇_λ G)_{μν}`), all derivative terms collapse
algebraically to `div` and cyclic `curl` residuals. -/
lemma maxwellStress4_inhomogeneous_principal_div
    {ginv : Fin 4 → Fin 4 → ℝ} (hginv_sym : ∀ a b : Fin 4, ginv a b = ginv b a)
    {F G : Fin 4 → Fin 4 → ℝ}
    (hF_skew : ∀ μ ν : Fin 4, F μ ν = - F ν μ)
    (hG_skew : ∀ μ ν : Fin 4, G μ ν = - G ν μ)
    {DF DG : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hDF_skew : ∀ lam μ ν : Fin 4, DF lam μ ν = - DF lam ν μ)
    (hDG_skew : ∀ lam μ ν : Fin 4, DG lam μ ν = - DG lam ν μ)
    (ρ : Fin 4) :
    ∑ lam : Fin 4,
      ((1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ *
            (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
             DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) -
       (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ *
            (DF lam μ ν * G κ σ + F μ ν * DG lam κ σ))) =
    (1 / 2 : ℝ) *
      (∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv ν σ * ((∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DF lam μ ν) * G ρ σ +
                    (∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DG lam μ ν) * F ρ σ)) -
    (1 / 4 : ℝ) *
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ *
          (F μ ν * (DG ρ κ σ + DG κ σ ρ + DG σ ρ κ) +
           G μ ν * (DF ρ κ σ + DF κ σ ρ + DF σ ρ κ))) := by
  let P2 := Fin 4 × Fin 4
  have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
    fun _ => (Fintype.sum_prod_type _).symm
  have hdiv_factor : ∀ (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) (H1 : Fin 4 → Fin 4 → ℝ),
      (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (D1 lam μ ν * H1 ρ σ)) =
      ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv ν σ * ((∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * D1 lam μ ν) * H1 ρ σ) := by
    intro D1 H1
    let K : P2 → P2 → ℝ := fun lm ns =>
      (ginv ns.1 ns.2 * H1 ρ ns.2) * (ginv lm.1 lm.2 * D1 lm.1 lm.2 ns.1)
    trans (∑ lm : P2, ∑ ns : P2, K lm ns)
    · rw [← hL2]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [← hL2]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by dsimp [K]; ring
    · rw [Finset.sum_comm, ← hL2]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      dsimp [K]
      rw [← Finset.mul_sum, ← hL2]
      ring
  have hcurl_residual : ∀ (H1 : Fin 4 → Fin 4 → ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν : Fin 4, H1 μ ν = - H1 ν μ) →
      (∀ lam μ ν : Fin 4, D2 lam μ ν = - D2 lam ν μ) →
      (1 / 2 : ℝ) *
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (H1 μ ν * D2 lam ρ σ)) -
      (1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (H1 μ ν * D2 ρ κ σ)) =
      - (1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (H1 μ ν * (D2 ρ κ σ + D2 κ σ ρ + D2 σ ρ κ))) := by
    intro H1 D2 hH1_sk hD2_sk
    let K1 : P2 → P2 → ℝ := fun mk ns =>
      ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 mk.2 ρ ns.2)
    have hrelabel :
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ * (H1 μ ν * D2 lam ρ σ)) =
        ∑ mk : P2, ∑ ns : P2, K1 mk ns := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun μ _ => ?_).trans (hL2 _)
      dsimp [K1]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← hL2]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hginv_sym lam μ]
    have hswap :
        (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 ns.2 mk.2 ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mk _ => Finset.sum_congr rfl fun ns _ => ?_
      dsimp [K1]
      rw [hH1_sk ns.1 mk.1, hD2_sk ns.2 ρ mk.2]
      ring
    have hdouble :
        2 * (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 *
            (H1 mk.1 ns.1 * (D2 ρ mk.2 ns.2 - (D2 ρ mk.2 ns.2 + D2 mk.2 ns.2 ρ + D2 ns.2 ρ mk.2))) := by
      have h2 : 2 * (∑ mk : P2, ∑ ns : P2, K1 mk ns) =
          (∑ mk : P2, ∑ ns : P2, K1 mk ns) + (∑ mk : P2, ∑ ns : P2, K1 mk ns) := by ring
      rw [h2]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mk _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ns _ => ?_
      dsimp [K1]
      have ha := hD2_sk mk.2 ns.2 ρ
      have hb := hD2_sk ns.2 ρ mk.2
      have hbi : D2 mk.2 ρ ns.2 + D2 ns.2 mk.2 ρ =
          D2 ρ mk.2 ns.2 - (D2 ρ mk.2 ns.2 + D2 mk.2 ns.2 ρ + D2 ns.2 ρ mk.2) := by linarith
      rw [← hbi]
      ring
    have hrhs_P2 : ∀ (D3 : Fin 4 → Fin 4 → ℝ),
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          ginv μ κ * ginv ν σ * (H1 μ ν * D3 κ σ)) =
        ∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D3 mk.2 ns.2) := by
      intro D3
      rw [← hL2]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [← hL2]
    rw [hrelabel, hrhs_P2 (fun κ σ => D2 ρ κ σ),
      hrhs_P2 (fun κ σ => D2 ρ κ σ + D2 κ σ ρ + D2 σ ρ κ)]
    have hsplit_P2 :
        (∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 *
            (H1 mk.1 ns.1 * (D2 ρ mk.2 ns.2 - (D2 ρ mk.2 ns.2 + D2 mk.2 ns.2 ρ + D2 ns.2 ρ mk.2)))) =
        (∑ mk : P2, ∑ ns : P2, ginv mk.1 mk.2 * ginv ns.1 ns.2 * (H1 mk.1 ns.1 * D2 ρ mk.2 ns.2)) -
        (∑ mk : P2, ∑ ns : P2,
          ginv mk.1 mk.2 * ginv ns.1 ns.2 *
            (H1 mk.1 ns.1 * (D2 ρ mk.2 ns.2 + D2 mk.2 ns.2 ρ + D2 ns.2 ρ mk.2))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun mk _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ns _ => by ring
    rw [hsplit_P2] at hdouble
    linarith
  have hswap_DF_G :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (G μ ν * DF ρ κ σ)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ)) := by
    let K2 : P2 → P2 → ℝ := fun mn ks =>
      ginv mn.1 ks.1 * ginv mn.2 ks.2 * (G mn.1 mn.2 * DF ρ ks.1 ks.2)
    trans (∑ mn : P2, ∑ ks : P2, K2 mn ks)
    · rw [← hL2]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hL2 (K2 (μ, ν))
    · rw [Finset.sum_comm, ← hL2]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [← hL2]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => ?_
      dsimp [K2]
      rw [hginv_sym κ μ, hginv_sym σ ν]
      ring
  have hdelta : ∀ X : Fin 4 → ℝ,
      (∑ lam : Fin 4, (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * X lam) =
      (1 / 4 : ℝ) * X ρ := by
    intro X
    have h1 : ∀ lam : Fin 4,
        (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * X lam =
          if lam = ρ then (1 / 4 : ℝ) * X ρ else 0 := by
      intro lam; split_ifs with h <;> simp [h]
    simp_rw [h1]; simp
  rw [Finset.sum_sub_distrib, hdelta]
  have h4 :
      (∑ lam : Fin 4, (1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ *
            (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
             DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ))) =
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (DF lam μ ν * G ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (F μ ν * DG lam ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (DG lam μ ν * F ρ σ)) +
      (1 / 2 : ℝ) * (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv lam μ * ginv ν σ * (G μ ν * DF lam ρ σ)) := by
    rw [← Finset.mul_sum]
    have h_in : ∀ lam : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          ginv lam μ * ginv ν σ *
            (DF lam μ ν * G ρ σ + F μ ν * DG lam ρ σ +
             DG lam μ ν * F ρ σ + G μ ν * DF lam ρ σ)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (DF lam μ ν * G ρ σ)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (F μ ν * DG lam ρ σ)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (DG lam μ ν * F ρ σ)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ginv lam μ * ginv ν σ * (G μ ν * DF lam ρ σ)) := by
      intro lam
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [h_in, Finset.sum_add_distrib]
    ring
  have h2_trace :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (DF ρ μ ν * G κ σ + F μ ν * DG ρ κ σ)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (G μ ν * DF ρ κ σ)) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (F μ ν * DG ρ κ σ)) := by
    rw [hswap_DF_G]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hdiv_sum :
      (∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv ν σ * ((∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DF lam μ ν) * G ρ σ +
                    (∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DG lam μ ν) * F ρ σ)) =
      (∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv ν σ * ((∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DF lam μ ν) * G ρ σ)) +
      (∑ ν : Fin 4, ∑ σ : Fin 4,
        ginv ν σ * ((∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * DG lam μ ν) * F ρ σ)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
  have hcurl_sum :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ *
          (F μ ν * (DG ρ κ σ + DG κ σ ρ + DG σ ρ κ) +
           G μ ν * (DF ρ κ σ + DF κ σ ρ + DF σ ρ κ))) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (F μ ν * (DG ρ κ σ + DG κ σ ρ + DG σ ρ κ))) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
        ginv μ κ * ginv ν σ * (G μ ν * (DF ρ κ σ + DF κ σ ρ + DF σ ρ κ))) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h4, h2_trace, hdiv_factor DF G, hdiv_factor DG F, hdiv_sum, hcurl_sum]
  linarith [hcurl_residual F DG hF_skew hDG_skew, hcurl_residual G DF hG_skew hDF_skew]

/-- A tangent vector `J` at `p` is future-directed causal (or zero) relative to a unit timelike
observer `u` (`g(u, u) = -1`) if `g(J, J) ≤ 0` and `g(J, u) ≤ 0` (i.e. `-g(J, u) ≥ 0`). -/
def IsFutureCausalRel4 (g4 : Sym2Field4) (p : SpacetimePt4) (u J : Fin 4 → ℝ) : Prop :=
  dotProduct J ((g4 p).mulVec J) ≤ 0 ∧ dotProduct J ((g4 p).mulVec u) ≤ 0

lemma isFutureCausalRel4_zero (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) :
    IsFutureCausalRel4 g4 p u 0 := by
  simp [IsFutureCausalRel4]

lemma isFutureCausalRel4_smul {g4 : Sym2Field4} {p : SpacetimePt4} {u J : Fin 4 → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hJ : IsFutureCausalRel4 g4 p u J) :
    IsFutureCausalRel4 g4 p u (c • J) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hcc : 0 ≤ c * c := mul_self_nonneg c
    nlinarith [hJ.1]
  · rw [ smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc hJ.2

/-- Convexity of the future causal cone `IsFutureCausalRel4 g4 p u`: the sum of two future-directed
causal vectors is future-directed causal. -/
lemma isFutureCausalRel4_add {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {J₁ J₂ : Fin 4 → ℝ}
    (hJ₁ : IsFutureCausalRel4 g4 p u J₁) (hJ₂ : IsFutureCausalRel4 g4 p u J₂) :
    IsFutureCausalRel4 g4 p u (J₁ + J₂) := by
  obtain ⟨E, hE_unit, hE0, _, _, hEtgE, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  let a : Fin 4 → ℝ := E⁻¹.mulVec J₁
  let b : Fin 4 → ℝ := E⁻¹.mulVec J₂
  have hJa : J₁ = E.mulVec a := by
    dsimp [a]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hJb : J₂ = E.mulVec b := by
    dsimp [b]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hu_frame : u = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hquad : ∀ v : Fin 4 → ℝ,
      dotProduct (E.mulVec v) ((g4 p).mulVec (E.mulVec v)) =
        -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    intro v
    have h1 : dotProduct (E.mulVec v) ((g4 p).mulVec (E.mulVec v)) =
        dotProduct v ((Eᵀ * g4 p * E).mulVec v) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num; ring
  have hpair_u : ∀ v : Fin 4 → ℝ,
      dotProduct (E.mulVec v) ((g4 p).mulVec u) = - v 0 := by
    intro v
    rw [hu_frame]
    have h1 : dotProduct (E.mulVec v) ((g4 p).mulVec (E.mulVec (fun k => if k = 0 then 1 else 0))) =
        dotProduct v ((Eᵀ * g4 p * E).mulVec (fun k => if k = 0 then 1 else 0)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [h1, hEtgE]
    simp [minkowskiMetric4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have ha_q : -(a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 ≤ 0 := by
    simpa [← hquad a, ← hJa] using hJ₁.1
  have hb_q : -(b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2 + (b 3) ^ 2 ≤ 0 := by
    simpa [← hquad b, ← hJb] using hJ₂.1
  have ha0 : 0 ≤ a 0 := by have h := hJ₁.2; rw [hJa, hpair_u] at h; linarith
  have hb0 : 0 ≤ b 0 := by have h := hJ₂.2; rw [hJb, hpair_u] at h; linarith
  refine ⟨?_, ?_⟩
  · have hsum_E : J₁ + J₂ = E.mulVec (a + b) := by rw [hJa, hJb, Matrix.mulVec_add]
    rw [hsum_E, hquad (a + b)]
    simp only [Pi.add_apply]
    have hlag :
        ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((b 1) ^ 2 + (b 2) ^ 2 + (b 3) ^ 2) -
          (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
        (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 1 * b 3 - a 3 * b 1) ^ 2 +
          (a 2 * b 3 - a 3 * b 2) ^ 2 := by ring
    have hcs_sq : (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤ (a 0 * b 0) ^ 2 := by
      have h1 : 0 ≤ (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 1 * b 3 - a 3 * b 1) ^ 2 +
          (a 2 * b 3 - a 3 * b 2) ^ 2 := by positivity
      have h2 : ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) * ((b 1) ^ 2 + (b 2) ^ 2 + (b 3) ^ 2) ≤
          (a 0) ^ 2 * (b 0) ^ 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      linarith
    have hab0 : 0 ≤ a 0 * b 0 := mul_nonneg ha0 hb0
    have hcs : a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤ a 0 * b 0 := by
      nlinarith [sq_nonneg (a 0 * b 0 - (a 1 * b 1 + a 2 * b 2 + a 3 * b 3))]
    nlinarith
  · rw [add_dotProduct]
    exact add_nonpos hJ₁.2 hJ₂.2

lemma isFutureCausalRel4_finset_sum {ι : Type*} (s : Finset ι)
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {J : ι → Fin 4 → ℝ} (hJ : ∀ i ∈ s, IsFutureCausalRel4 g4 p u (J i)) :
    IsFutureCausalRel4 g4 p u (∑ i ∈ s, J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFutureCausalRel4_zero g4 p u
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isFutureCausalRel4_add hlor hp hunit (hJ a (Finset.mem_insert_self a s))
        (ih fun i hi => hJ i (Finset.mem_insert_of_mem hi))

/-- Any nonzero future-directed causal vector `J` has strictly negative time pairing `g(J, u) < 0`,
and pairs nonnegatively with every future-directed causal covector `w`. -/
lemma isFutureCausalRel4_strict_and_covec_nonneg {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {J : Fin 4 → ℝ} (hJ : IsFutureCausalRel4 g4 p u J) :
    (J ≠ 0 → dotProduct J ((g4 p).mulVec u) < 0) ∧
    (∀ w : Fin 4 → ℝ,
      (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β ≤ 0) →
      (0 ≤ ∑ α : Fin 4, u α * w α) →
      0 ≤ ∑ lam : Fin 4, w lam * J lam) := by
  obtain ⟨E, hE_unit, hE0, _, _, hEtgE, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  obtain ⟨a, ha_def⟩ : ∃ a : Fin 4 → ℝ, a = E⁻¹.mulVec J := ⟨_, rfl⟩
  have hJa : J = E.mulVec a := by
    rw [ha_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hu_frame : u = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hbilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    intro x y
    have h1 : dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        dotProduct x ((Eᵀ * g4 p * E).mulVec y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have hquad : -(a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 ≤ 0 := by
    have h2 := hJ.1
    rw [hJa, hbilin a a] at h2
    linarith
  have hpair_u : dotProduct J ((g4 p).mulVec u) = - a 0 := by
    rw [hJa, hu_frame, hbilin]
    simp
  have ha0 : 0 ≤ a 0 := by linarith [hJ.2, hpair_u]
  refine ⟨?_, ?_⟩
  · intro hJne
    rw [hpair_u]
    by_contra hnot
    have ha0_zero : a 0 = 0 := by linarith
    have ha_zero : a = 0 := by
      rw [ha0_zero] at hquad
      have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
      have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
      have h3 : a 3 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
      ext k; fin_cases k <;> assumption
    apply hJne
    rw [hJa, ha_zero, Matrix.mulVec_zero]
  · intro w hw_causal hw_fut
    obtain ⟨wt, hwt_def⟩ : ∃ wt : Fin 4 → ℝ,
        wt = fun k => ∑ lam : Fin 4, E lam k * w lam := ⟨_, rfl⟩
    have hwt0 : 0 ≤ wt 0 := by
      have : wt 0 = ∑ α : Fin 4, u α * w α := by
        rw [hwt_def]; dsimp only; simp_rw [hE0]
      linarith
    have hwt_quad : -(wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 ≤ 0 := by
      have hexp :
          (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β) =
          -(wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 := by
        simp_rw [hginv_E]
        rw [hwt_def]
        simp only [Fin.sum_univ_four]
        ring
      linarith
    have hpair_w : (∑ lam : Fin 4, w lam * J lam) =
        wt 0 * a 0 + wt 1 * a 1 + wt 2 * a 2 + wt 3 * a 3 := by
      rw [hJa, hwt_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    rw [hpair_w]
    have hlag :
        ((wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2) * ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) -
          (wt 1 * a 1 + wt 2 * a 2 + wt 3 * a 3) ^ 2 =
        (wt 1 * a 2 - wt 2 * a 1) ^ 2 + (wt 1 * a 3 - wt 3 * a 1) ^ 2 +
          (wt 2 * a 3 - wt 3 * a 2) ^ 2 := by ring
    have hcs_sq : (wt 1 * a 1 + wt 2 * a 2 + wt 3 * a 3) ^ 2 ≤ (wt 0 * a 0) ^ 2 := by
      have h1 : 0 ≤ (wt 1 * a 2 - wt 2 * a 1) ^ 2 + (wt 1 * a 3 - wt 3 * a 1) ^ 2 +
          (wt 2 * a 3 - wt 3 * a 2) ^ 2 := by positivity
      have h2 : ((wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2) * ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) ≤
          (wt 0) ^ 2 * (a 0) ^ 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      linarith
    have hprod0 : 0 ≤ wt 0 * a 0 := mul_nonneg hwt0 ha0
    nlinarith [sq_nonneg (wt 0 * a 0 + (wt 1 * a 1 + wt 2 * a 2 + wt 3 * a 3))]

/-- **Two-Observer Causal Flux & Riemannian Metric Equivalence Bounds**:
For any two co-oriented unit timelike observers `u, v` (`g(u, u) = g(v, v) = -1`,
`b := -g(u, v) > 0`), one automatically has `1 ≤ b`, every `u`-future-causal vector `J` is
`v`-future-causal with flux density sandwich
`(2 b)⁻¹ (-g(J, u)) ≤ -g(J, v) ≤ 2 b (-g(J, u))`,
and for every covector `w`,
`(4 b²)⁻¹ G_v⁻¹(w, w) ≤ G_u⁻¹(w, w) ≤ 4 b² G_v⁻¹(w, w)`. -/
theorem two_observer_causal_flux_and_metric_bounds4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u v : Fin 4 → ℝ}
    (hu : dotProduct u ((g4 p).mulVec u) = -1)
    (hv : dotProduct v ((g4 p).mulVec v) = -1)
    (huv_pos : 0 < - dotProduct u ((g4 p).mulVec v)) :
    let b : ℝ := - dotProduct u ((g4 p).mulVec v)
    1 ≤ b ∧
    (∀ J : Fin 4 → ℝ, IsFutureCausalRel4 g4 p u J →
      IsFutureCausalRel4 g4 p v J ∧
      (2 * b)⁻¹ * (- dotProduct J ((g4 p).mulVec u)) ≤ - dotProduct J ((g4 p).mulVec v) ∧
      - dotProduct J ((g4 p).mulVec v) ≤ 2 * b * (- dotProduct J ((g4 p).mulVec u))) ∧
    (∀ w : Fin 4 → ℝ,
      (4 * b ^ 2)⁻¹ * (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v α β * w α * w β) ≤
        (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * w α * w β) ∧
      (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * w α * w β) ≤
        4 * b ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v α β * w α * w β)) := by
  intro b
  have hsym := hlor.symm p hp
  obtain ⟨E, hE_unit, hE0, _, _, hEtgE, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hu
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  obtain ⟨c, hc_def⟩ : ∃ c : Fin 4 → ℝ, c = E⁻¹.mulVec v := ⟨_, rfl⟩
  have hvc : v = E.mulVec c := by
    rw [hc_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hu_frame : u = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hbilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    intro x y
    have h1 : dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        dotProduct x ((Eᵀ * g4 p * E).mulVec y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have hc_unit : -(c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 = -1 := by
    have h1 := hv
    rw [hvc, hbilin c c] at h1
    linarith
  have hc0_eq_b : c 0 = b := by
    dsimp [b]
    rw [hu_frame, hvc, hbilin]
    simp
  have hb_ge_one : 1 ≤ b := by
    have hsq : 1 ≤ b ^ 2 := by
      rw [← hc0_eq_b]
      nlinarith [hc_unit, sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
    nlinarith [huv_pos]
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  refine ⟨hb_ge_one, ?_, ?_⟩
  · intro J hJ
    obtain ⟨a, ha_def⟩ : ∃ a : Fin 4 → ℝ, a = E⁻¹.mulVec J := ⟨_, rfl⟩
    have hJa : J = E.mulVec a := by
      rw [ha_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
    have ha_quad : -(a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 ≤ 0 := by
      have h1 := hJ.1; rw [hJa, hbilin a a] at h1; linarith
    have hJu : - dotProduct J ((g4 p).mulVec u) = a 0 := by
      rw [hJa, hu_frame, hbilin]; simp
    have ha0 : 0 ≤ a 0 := by linarith [hJ.2, hJu]
    have hJv : - dotProduct J ((g4 p).mulVec v) =
        b * a 0 - (c 1 * a 1 + c 2 * a 2 + c 3 * a 3) := by
      rw [hJa, hvc, hbilin, hc0_eq_b]; ring
    obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = c 1 * a 1 + c 2 * a 2 + c 3 * a 3 := ⟨_, rfl⟩
    have hS_sq : S ^ 2 ≤ (b ^ 2 - 1) * (a 0) ^ 2 := by
      have hlag :
          ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) * ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) - S ^ 2 =
          (c 1 * a 2 - c 2 * a 1) ^ 2 + (c 1 * a 3 - c 3 * a 1) ^ 2 +
            (c 2 * a 3 - c 3 * a 2) ^ 2 := by rw [hS_def]; ring
      have hc_sp : (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 = b ^ 2 - 1 := by
        rw [← hc0_eq_b]; linarith [hc_unit]
      have hprod : ((c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2) * ((a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2) ≤
          (b ^ 2 - 1) * (a 0) ^ 2 := by
        rw [hc_sp]
        exact mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [hb_ge_one])
      have hpos : 0 ≤ (c 1 * a 2 - c 2 * a 1) ^ 2 + (c 1 * a 3 - c 3 * a 1) ^ 2 +
          (c 2 * a 3 - c 3 * a 2) ^ 2 := by positivity
      linarith
    have hlow_mul : a 0 ≤ 2 * b * (b * a 0 - S) := by
      have hdiff_sq : (2 * b * S) ^ 2 ≤ ((2 * b ^ 2 - 1) * a 0) ^ 2 := by
        calc (2 * b * S) ^ 2
            = 4 * b ^ 2 * S ^ 2 := by ring
          _ ≤ 4 * b ^ 2 * ((b ^ 2 - 1) * (a 0) ^ 2) :=
              mul_le_mul_of_nonneg_left hS_sq (by positivity)
          _ = ((2 * b ^ 2 - 1) * a 0) ^ 2 - (a 0) ^ 2 := by ring
          _ ≤ ((2 * b ^ 2 - 1) * a 0) ^ 2 := by linarith [sq_nonneg (a 0)]
      have hrhs_nonneg : 0 ≤ (2 * b ^ 2 - 1) * a 0 :=
        mul_nonneg (by nlinarith [hb_ge_one]) ha0
      have h2bS : 2 * b * S ≤ (2 * b ^ 2 - 1) * a 0 := by
        nlinarith [sq_nonneg ((2 * b ^ 2 - 1) * a 0 - 2 * b * S)]
      linarith
    have hhigh : b * a 0 - S ≤ 2 * b * a 0 := by
      have hS_le_ba : S ^ 2 ≤ (b * a 0) ^ 2 := by
        calc S ^ 2 ≤ (b ^ 2 - 1) * (a 0) ^ 2 := hS_sq
          _ ≤ b ^ 2 * (a 0) ^ 2 := by nlinarith [sq_nonneg (a 0)]
          _ = (b * a 0) ^ 2 := by ring
      have hba0 : 0 ≤ b * a 0 := mul_nonneg (le_of_lt hb_pos) ha0
      have hnegS : - S ≤ b * a 0 := by
        nlinarith [sq_nonneg (b * a 0 + S)]
      linarith
    have hlow : (2 * b)⁻¹ * a 0 ≤ b * a 0 - S := by
      have h2b_pos : 0 < 2 * b := by linarith
      rw [inv_mul_le_iff₀ h2b_pos]
      exact hlow_mul
    rw [← hS_def] at hJv
    have hv_fut : dotProduct J ((g4 p).mulVec v) ≤ 0 := by
      have h0 : 0 ≤ (2 * b)⁻¹ * a 0 := mul_nonneg (inv_nonneg.mpr (by linarith)) ha0
      change _ ≤ 0
      linarith [hJv, hlow, h0]
    exact ⟨⟨hJ.1, hv_fut⟩, by simpa [hJu, hJv] using hlow, by simpa [hJu, hJv] using hhigh⟩
  · -- Prove the one-sided covector upper bound for arbitrary `(u', v')`, then apply symmetrically!
    have hupper_gen : ∀ (u' v' : Fin 4 → ℝ),
        dotProduct u' ((g4 p).mulVec u') = -1 →
        dotProduct v' ((g4 p).mulVec v') = -1 →
        - dotProduct u' ((g4 p).mulVec v') = b →
        ∀ w : Fin 4 → ℝ,
          (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u' α β * w α * w β) ≤
            4 * b ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v' α β * w α * w β) := by
      intro u' v' hu' hv' huv'_b w
      obtain ⟨Ev, hEv_unit, hEv0, hEvEvt, _, hEvtgEv, hginv_Ev⟩ :=
        exists_adaptedLorentzianFrame4 hlor hp hv'
      have hEvEvinv : Ev * Ev⁻¹ = 1 := Matrix.mul_nonsing_inv Ev hEv_unit
      obtain ⟨cu, hcu_def⟩ : ∃ cu : Fin 4 → ℝ, cu = Ev⁻¹.mulVec u' := ⟨_, rfl⟩
      have hu'c : u' = Ev.mulVec cu := by
        rw [hcu_def, Matrix.mulVec_mulVec, hEvEvinv, Matrix.one_mulVec]
      have hv'_frame : v' = Ev.mulVec (fun k => if k = 0 then 1 else 0) := by
        ext α; simpa [Matrix.mulVec, dotProduct] using (hEv0 α).symm
      have hbilin_v : ∀ x y : Fin 4 → ℝ,
          dotProduct (Ev.mulVec x) ((g4 p).mulVec (Ev.mulVec y)) =
            -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
        intro x y
        have h1 : dotProduct (Ev.mulVec x) ((g4 p).mulVec (Ev.mulVec y)) =
            dotProduct x ((Evᵀ * g4 p * Ev).mulVec y) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_four]; ring
        rw [h1, hEvtgEv]
        simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        norm_num
      have hcu_unit : -(cu 0) ^ 2 + (cu 1) ^ 2 + (cu 2) ^ 2 + (cu 3) ^ 2 = -1 := by
        have h1 := hu'; rw [hu'c, hbilin_v cu cu] at h1; linarith
      have hcu0 : cu 0 = b := by
        have h1 := huv'_b
        rw [hu'c, hv'_frame, hbilin_v] at h1
        simpa using h1
      obtain ⟨wt, hwt_def⟩ : ∃ wt : Fin 4 → ℝ,
          wt = fun k => ∑ α : Fin 4, Ev α k * w α := ⟨_, rfl⟩
      have hGv_w :
          (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v' α β * w α * w β) =
          (wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 := by
        have hGinv_Ev : ∀ α β : Fin 4,
            unitObserverInv4 g4 p v' α β = ∑ k : Fin 4, Ev α k * Ev β k := by
          intro α β
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using
            congrFun (congrFun hEvEvt.symm α) β
        simp_rw [hGinv_Ev]
        rw [hwt_def]
        simp only [Fin.sum_univ_four]; ring
      have hGu_w :
          (∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u' α β * w α * w β) =
          -(wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 +
            2 * (cu 0 * wt 0 + cu 1 * wt 1 + cu 2 * wt 2 + cu 3 * wt 3) ^ 2 := by
        unfold unitObserverInv4
        simp only [Matrix.of_apply]
        have hsplit_u :
            (∑ α : Fin 4, ∑ β : Fin 4, ((g4 p)⁻¹ α β + 2 * u' α * u' β) * w α * w β) =
            (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β) +
              2 * (∑ α : Fin 4, u' α * w α) ^ 2 := by
          simp only [Fin.sum_univ_four]; ring
        rw [hsplit_u]
        have hg_w :
            (∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * w α * w β) =
            -(wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 := by
          simp_rw [hginv_Ev]; rw [hwt_def]; simp only [Fin.sum_univ_four]; ring
        have hu'_w :
            (∑ α : Fin 4, u' α * w α) =
            cu 0 * wt 0 + cu 1 * wt 1 + cu 2 * wt 2 + cu 3 * wt 3 := by
          rw [hu'c, hwt_def]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        rw [hg_w, hu'_w]
      rw [hGu_w, hGv_w]
      have hcs4 :
          ((cu 0) ^ 2 + (cu 1) ^ 2 + (cu 2) ^ 2 + (cu 3) ^ 2) *
            ((wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2) -
          (cu 0 * wt 0 + cu 1 * wt 1 + cu 2 * wt 2 + cu 3 * wt 3) ^ 2 =
          (cu 0 * wt 1 - cu 1 * wt 0) ^ 2 + (cu 0 * wt 2 - cu 2 * wt 0) ^ 2 +
          (cu 0 * wt 3 - cu 3 * wt 0) ^ 2 + (cu 1 * wt 2 - cu 2 * wt 1) ^ 2 +
          (cu 1 * wt 3 - cu 3 * wt 1) ^ 2 + (cu 2 * wt 3 - cu 3 * wt 2) ^ 2 := by ring
      have hcu_sum : (cu 0) ^ 2 + (cu 1) ^ 2 + (cu 2) ^ 2 + (cu 3) ^ 2 = 2 * b ^ 2 - 1 := by
        rw [← hcu0]; linarith [hcu_unit]
      have hpos6 : 0 ≤
          (cu 0 * wt 1 - cu 1 * wt 0) ^ 2 + (cu 0 * wt 2 - cu 2 * wt 0) ^ 2 +
          (cu 0 * wt 3 - cu 3 * wt 0) ^ 2 + (cu 1 * wt 2 - cu 2 * wt 1) ^ 2 +
          (cu 1 * wt 3 - cu 3 * wt 1) ^ 2 + (cu 2 * wt 3 - cu 3 * wt 2) ^ 2 := by positivity
      have hdot_le :
          (cu 0 * wt 0 + cu 1 * wt 1 + cu 2 * wt 2 + cu 3 * wt 3) ^ 2 ≤
          (2 * b ^ 2 - 1) * ((wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2) := by
        rw [← hcu_sum]; linarith
      have hrem_pos : 0 ≤ 3 * (wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 := by positivity
      have halg :
          4 * b ^ 2 * ((wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2) -
            (-(wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 +
              2 * ((2 * b ^ 2 - 1) * ((wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2))) =
          3 * (wt 0) ^ 2 + (wt 1) ^ 2 + (wt 2) ^ 2 + (wt 3) ^ 2 := by ring
      linarith
    intro w
    have hvu_b : - dotProduct v ((g4 p).mulVec u) = b := by
      have hcomm : dotProduct v ((g4 p).mulVec u) = dotProduct u ((g4 p).mulVec v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
      rw [hcomm]
    refine ⟨?_, hupper_gen u v hu hv rfl w⟩
    have hrev := hupper_gen v u hv hu hvu_b w
    have h4b_pos : 0 < 4 * b ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hb_pos)
    rw [inv_mul_le_iff₀ h4b_pos]
    exact hrev

/-- Single-`2`-form Maxwell stress current `J_u^λ(F) = - ∑_ρ u^ρ T_sym^λ_ρ(F, F)` associated with
a unit timelike observer `u`. -/
def maxwellObserverCurrent4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (u : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) (lam : Fin 4) : ℝ :=
  - ∑ ρ : Fin 4, u ρ * maxwellStress4 g4 p F F lam ρ

/-- **Exact Orthonormal Energy & Future-Causal Property of `maxwellObserverCurrent4`**:
For any unit timelike observer `u` (`g(u, u) = -1`) and any antisymmetric `2`-form `F`,
`J = maxwellObserverCurrent4 g4 p u F` lies in the future causal cone `IsFutureCausalRel4 g4 p u`
and satisfies the exact energy identity
`- g(J, u) = (1 / 4) * |F|_{G_u}²`. -/
lemma maxwellObserverCurrent4_energy_and_causal {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {F : Fin 4 → Fin 4 → ℝ} (hF_skew : ∀ μ ν : Fin 4, F μ ν = - F ν μ) :
    IsFutureCausalRel4 g4 p u (maxwellObserverCurrent4 g4 p u F) ∧
    (- dotProduct (maxwellObserverCurrent4 g4 p u F) ((g4 p).mulVec u) =
      (1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
          unitObserverInv4 g4 p u μ μ' * unitObserverInv4 g4 p u ν ν' * F μ ν * F μ' ν')) := by
  obtain ⟨E, _, hE0, hEEt, _, hEtgE, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  obtain ⟨Ft, hFt_def⟩ : ∃ Ft : Fin 4 → Fin 4 → ℝ,
      Ft = fun a b => ∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * F μ ν := ⟨_, rfl⟩
  have hFt_skew : ∀ a b : Fin 4, Ft a b = - Ft b a := by
    intro a b
    rw [hFt_def]; dsimp only
    conv_lhs => arg 2; ext μ; arg 2; ext ν; rw [hF_skew μ ν]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring
  have hFt_diag : ∀ a : Fin 4, Ft a a = 0 := fun a => by linarith [hFt_skew a a]
  have hF_norm :
      (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
        unitObserverInv4 g4 p u μ μ' * unitObserverInv4 g4 p u ν ν' * F μ ν * F μ' ν') =
      2 * ((Ft 0 1) ^ 2 + (Ft 0 2) ^ 2 + (Ft 0 3) ^ 2 +
           (Ft 1 2) ^ 2 + (Ft 1 3) ^ 2 + (Ft 2 3) ^ 2) := by
    have hGinv_E : ∀ α β : Fin 4,
        unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
      intro α β
      simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hEEt.symm α) β
    simp_rw [hGinv_E]
    rw [sum_orth_normSq2_4 Em F]
    have hFt_apply : ∀ a b : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, Em μ a * Em ν b * F μ ν) = Ft a b := by
      intro a b; rw [hFt_def]
    simp_rw [hFt_apply]
    simp only [Fin.sum_univ_four,
      hFt_diag 0, hFt_diag 1, hFt_diag 2, hFt_diag 3,
      hFt_skew 1 0, hFt_skew 2 0, hFt_skew 3 0, hFt_skew 2 1, hFt_skew 3 1, hFt_skew 3 2]
    ring
  let Jt : Fin 4 → ℝ := fun a =>
    match a with
    | 0 => (1 / 2 : ℝ) * ((Ft 0 1) ^ 2 + (Ft 0 2) ^ 2 + (Ft 0 3) ^ 2 +
                          (Ft 1 2) ^ 2 + (Ft 1 3) ^ 2 + (Ft 2 3) ^ 2)
    | 1 => - (Ft 1 2 * Ft 0 2 + Ft 1 3 * Ft 0 3)
    | 2 => Ft 1 2 * Ft 0 1 - Ft 2 3 * Ft 0 3
    | 3 => Ft 1 3 * Ft 0 1 + Ft 2 3 * Ft 0 2
  -- Express `maxwellObserverCurrent4` directly as `E.mulVec Jt`!
  have hJ_frame : maxwellObserverCurrent4 g4 p u F = E.mulVec Jt := by
    let ηf : Fin 4 → ℝ := fun a => if a = 0 then -1 else 1
    have hginv_η : ∀ α β : Fin 4,
        (g4 p)⁻¹ α β = ∑ a : Fin 4, ηf a * Em α a * Em β a := by
      intro α β
      rw [hginv_E α β]
      dsimp [ηf, Em]
      simp only [Fin.sum_univ_four]
      norm_num
    have hFt_pull : ∀ a b : Fin 4,
        (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * F μ ν)) = Ft a b := by
      intro a b
      rw [hFt_def]; dsimp only
      exact Finset.sum_congr rfl fun μ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring
    have hFt0_pull : ∀ b : Fin 4,
        (∑ ρ : Fin 4, u ρ * (∑ σ : Fin 4, Em σ b * F ρ σ)) = Ft 0 b := by
      intro b
      have huE : ∀ ρ : Fin 4, u ρ = Em ρ 0 := fun ρ => (hE0 ρ).symm
      simp_rw [huE]
      exact hFt_pull 0 b
    have htrace_Ft :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ) =
        2 * (- (Ft 0 1) ^ 2 - (Ft 0 2) ^ 2 - (Ft 0 3) ^ 2 +
             (Ft 1 2) ^ 2 + (Ft 1 3) ^ 2 + (Ft 2 3) ^ 2) := by
      simp_rw [hginv_η]
      trans (∑ a : Fin 4, ∑ b : Fin 4, ηf a * ηf b * (Ft a b) ^ 2)
      · trans (∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν *
            (∑ a : Fin 4, ∑ b : Fin 4, ηf a * ηf b * Em μ a * Em ν b * Ft a b))
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          have hκσ :
              (∑ κ : Fin 4, ∑ σ : Fin 4,
                (∑ a : Fin 4, ηf a * Em μ a * Em κ a) *
                  (∑ b : Fin 4, ηf b * Em ν b * Em σ b) * F μ ν * F κ σ) =
              F μ ν * ∑ a : Fin 4, ∑ b : Fin 4,
                (ηf a * ηf b * Em μ a * Em ν b) *
                  (∑ κ : Fin 4, Em κ a * (∑ σ : Fin 4, Em σ b * F κ σ)) := by
            trans (F μ ν * ∑ κ : Fin 4, ∑ a : Fin 4, (ηf a * Em μ a * Em κ a) *
                (∑ b : Fin 4, ηf b * Em ν b * (∑ σ : Fin 4, Em σ b * F κ σ)))
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun κ _ => ?_
              simp only [Fin.sum_univ_four]; ring
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [Fin.sum_univ_four]; ring
          rw [hκσ]
          congr 1
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [hFt_pull a b]
        · trans (∑ a : Fin 4, ∑ b : Fin 4, ηf a * ηf b * Ft a b *
              (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * F μ ν)))
          · trans (∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : Fin 4,
                ηf a * ηf b * Ft a b * (Em μ a * (Em ν b * F μ ν)))
            · refine Finset.sum_congr rfl fun μ _ => ?_
              trans (∑ ν : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                  ηf a * ηf b * Ft a b * (Em μ a * (Em ν b * F μ ν)))
              · refine Finset.sum_congr rfl fun ν _ => ?_
                simp only [Fin.sum_univ_four]; ring
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp_rw [← Finset.mul_sum]
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hFt_pull a b]; ring
      · dsimp [ηf]
        simp only [Fin.sum_univ_four,
          hFt_diag 0, hFt_diag 1, hFt_diag 2, hFt_diag 3,
          hFt_skew 1 0, hFt_skew 2 0, hFt_skew 3 0, hFt_skew 2 1, hFt_skew 3 1, hFt_skew 3 2]
        norm_num; ring
    have hfirst_Ft : ∀ lam : Fin 4,
        (∑ ρ : Fin 4, u ρ * ((1 / 2 : ℝ) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ)))) =
        ∑ a : Fin 4, ∑ b : Fin 4, ηf a * ηf b * Em lam a * Ft a b * Ft 0 b := by
      intro lam
      trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * F μ ν * (∑ ρ : Fin 4, u ρ * F ρ σ))
      · trans (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * F μ ν * (u ρ * F ρ σ))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
        · trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * F μ ν * (u ρ * F ρ σ))
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun μ _ => ?_
            trans (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * F μ ν * (u ρ * F ρ σ))
            · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun σ _ => by
                rw [← Finset.mul_sum]
      · simp_rw [hginv_η]
        have hσ : ∀ ν b : Fin 4,
            (∑ σ : Fin 4, (ηf b * Em ν b * Em σ b) * (∑ ρ : Fin 4, u ρ * F ρ σ)) =
            ηf b * Em ν b * Ft 0 b := by
          intro ν b
          trans ((ηf b * Em ν b) * (∑ ρ : Fin 4, u ρ * (∑ σ : Fin 4, Em σ b * F ρ σ)))
          · simp only [Fin.sum_univ_four]; ring
          · rw [hFt0_pull b]
        trans (∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ a : Fin 4, ηf a * Em lam a * Em μ a) * F μ ν *
              (∑ b : Fin 4, ηf b * Em ν b * Ft 0 b))
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          trans (((∑ a : Fin 4, ηf a * Em lam a * Em μ a) * F μ ν) *
              ∑ b : Fin 4, ∑ σ : Fin 4, (ηf b * Em ν b * Em σ b) * (∑ ρ : Fin 4, u ρ * F ρ σ))
          · simp only [Fin.sum_univ_four]; ring
          · simp_rw [hσ]
        · trans (∑ a : Fin 4, ∑ b : Fin 4,
              (ηf a * ηf b * Em lam a * Ft 0 b) *
                (∑ μ : Fin 4, Em μ a * (∑ ν : Fin 4, Em ν b * F μ ν)))
          · trans (∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : Fin 4,
                (ηf a * ηf b * Em lam a * Ft 0 b) * (Em μ a * (Em ν b * F μ ν)))
            · refine Finset.sum_congr rfl fun μ _ => ?_
              trans (∑ ν : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                  (ηf a * ηf b * Em lam a * Ft 0 b) * (Em μ a * (Em ν b * F μ ν)))
              · refine Finset.sum_congr rfl fun ν _ => ?_
                simp only [Fin.sum_univ_four]; ring
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp_rw [← Finset.mul_sum]
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hFt_pull a b]; ring
    ext lam
    unfold maxwellObserverCurrent4 maxwellStress4
    have hsub :
        - (∑ ρ : Fin 4, u ρ *
          ((1 / 2 : ℝ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ)) -
           (1 / 4 : ℝ) * (if lam = ρ then 1 else 0) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ))) =
        - (∑ ρ : Fin 4, u ρ * ((1 / 2 : ℝ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ * (F μ ν * F ρ σ + F μ ν * F ρ σ)))) +
        (1 / 4 : ℝ) * u lam *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * F μ ν * F κ σ) := by
      have hdelta : ∀ C : ℝ,
          (∑ ρ : Fin 4, u ρ * ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * C)) =
          (1 / 4 : ℝ) * u lam * C := by
        intro C
        have h1 : ∀ ρ : Fin 4,
            u ρ * ((1 / 4 : ℝ) * (if lam = ρ then 1 else 0) * C) =
              if ρ = lam then (1 / 4 : ℝ) * u lam * C else 0 := by
          intro ρ
          by_cases h : lam = ρ
          · subst h; simp; ring
          · have h' : ¬ ρ = lam := fun heq => h heq.symm
            simp [h, h']
        simp_rw [h1]; simp
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hdelta]
      ring
    rw [hsub, hfirst_Ft lam, htrace_Ft, ← hE0 lam]
    dsimp [ηf, Em, Jt]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      hFt_diag 0, hFt_diag 1, hFt_diag 2, hFt_diag 3,
      hFt_skew 1 0, hFt_skew 2 0, hFt_skew 3 0, hFt_skew 2 1, hFt_skew 3 1, hFt_skew 3 2]
    norm_num; ring
  -- Close energy identity and causal cone inequality directly in frame `E`!
  have hu_frame : u = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hbilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    intro x y
    have h1 : dotProduct (E.mulVec x) ((g4 p).mulVec (E.mulVec y)) =
        dotProduct x ((Eᵀ * g4 p * E).mulVec y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have henergy :
      - dotProduct (maxwellObserverCurrent4 g4 p u F) ((g4 p).mulVec u) = Jt 0 := by
    rw [hJ_frame, hu_frame, hbilin]
    simp
  have hJt0_nonneg : 0 ≤ Jt 0 := by dsimp [Jt]; positivity
  have hJt_causal : -(Jt 0) ^ 2 + (Jt 1) ^ 2 + (Jt 2) ^ 2 + (Jt 3) ^ 2 ≤ 0 := by
    have hsos :
        (Jt 0) ^ 2 - ((Jt 1) ^ 2 + (Jt 2) ^ 2 + (Jt 3) ^ 2) =
        (1 / 4 : ℝ) * ((Ft 0 1) ^ 2 + (Ft 0 2) ^ 2 + (Ft 0 3) ^ 2 -
                       (Ft 1 2) ^ 2 - (Ft 1 3) ^ 2 - (Ft 2 3) ^ 2) ^ 2 +
        (Ft 0 1 * Ft 2 3 - Ft 0 2 * Ft 1 3 + Ft 0 3 * Ft 1 2) ^ 2 := by
      dsimp [Jt]; ring
    have hpos : 0 ≤
        (1 / 4 : ℝ) * ((Ft 0 1) ^ 2 + (Ft 0 2) ^ 2 + (Ft 0 3) ^ 2 -
                       (Ft 1 2) ^ 2 - (Ft 1 3) ^ 2 - (Ft 2 3) ^ 2) ^ 2 +
        (Ft 0 1 * Ft 2 3 - Ft 0 2 * Ft 1 3 + Ft 0 3 * Ft 1 2) ^ 2 := by positivity
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hJ_frame, hbilin Jt Jt]
    linarith
  · linarith
  · rw [henergy, hF_norm]
    dsimp [Jt]; ring

end TruthMines.VacuumShrinkingEndContinuation
end
