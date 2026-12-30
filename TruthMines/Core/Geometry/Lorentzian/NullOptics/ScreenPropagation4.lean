module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.ScreenFields4
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Riccati
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic four-dimensional screen Riccati and complex shear propagation

The common proof used by the existing strong cosmic censorship and black
hole Cauchy-horizon packages. The null hyperplane decomposition uses its
actual Lorentzian bilinear form, and the component Riccati equation uses
the intrinsic covariant optical Riccati theorem. The final complex shear
equation includes the moving screen's rotation and arbitrary curve
velocity proportional to the affine null generator.
-/

@[expose] public noncomputable section

open Set Filter Topology Bundle FiberBundle
open scoped Manifold ContDiff BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.NullOptics

open CurvatureOperator

local notation "Vec4" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, Vec4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

lemma nullPerp_decomp4 (g : LorentzianMetric I₄ M) (p : M)
    {k e₁ e₂ v : TangentSpace I₄ p}
    (hk_ne : k ≠ 0)
    (hk_null : g.form p k k = 0)
    (hke₁ : g.form p k e₁ = 0) (hke₂ : g.form p k e₂ = 0)
    (he₁ : g.form p e₁ e₁ = 1) (he₂ : g.form p e₂ e₂ = 1)
    (he₁₂ : g.form p e₁ e₂ = 0)
    (hv : g.form p k v = 0) :
    ∃ c₀ : ℝ, v = c₀ • k + g.form p v e₁ • e₁ + g.form p v e₂ • e₂ := by
  let T_p := TangentSpace I₄ p
  have hfin_T : Module.finrank ℝ T_p = 4 := by
    change Module.finrank ℝ Vec4 = 4
    simp
  let φ : T_p →ₗ[ℝ] ℝ := (g.form p k).toLinearMap
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hzero : g.form p k = 0 := by
      ext w; exact LinearMap.congr_fun h0 w
    have hk0 : g.form p 0 = 0 := map_zero (g.form p)
    exact hk_ne (g.nondegenerate p (hzero.trans hk0.symm))
  have hrange_top : LinearMap.range φ = ⊤ := by
    have hex : ∃ w : T_p, φ w ≠ 0 := by
      by_contra! hall
      exact hφ_ne (LinearMap.ext hall)
    rcases hex with ⟨w, hw⟩
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / φ w) • w, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, hfin_T] at hrn
    omega
  let F : Fin 3 → T_p := ![k, e₁, e₂]
  have hlin : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • k + c 1 • e₁ + c 2 • e₂ = 0 := by
      simpa [Fin.sum_univ_three, F, add_assoc] using hc
    have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
    have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
    have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun z => g.form p e₁ z) hsum
      simp only [map_add, map_smul, map_zero, smul_eq_mul, he1k, he₁, he₁₂] at h1
      linarith
    have hc2 : c 2 = 0 := by
      have h2 := congrArg (fun z => g.form p e₂ z) hsum
      simp only [map_add, map_smul, map_zero, smul_eq_mul, he2k, he21, he₂] at h2
      linarith
    have hc0 : c 0 = 0 := by
      simp only [hc1, hc2, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hk_ne
    intro j; fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  let S : Submodule ℝ T_p := Submodule.span ℝ (Set.range F)
  have hS_le : S ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hk_null
    · exact hke₁
    · exact hke₂
  have hS_dim : Module.finrank ℝ S = 3 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hS_eq : S = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hS_le (hS_dim.trans hker_dim.symm)
  have hv_mem : v ∈ S := by
    rw [hS_eq]; exact hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  rcases hv_mem with ⟨c, hcv⟩
  have hv_decomp : v = c 0 • k + c 1 • e₁ + c 2 • e₂ := by
    simpa [Fin.sum_univ_three, F, add_assoc] using hcv.symm
  have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
  have hc1_eq : c 1 = g.form p v e₁ := by
    have h1 : g.form p e₁ v = g.form p e₁ (c 0 • k + c 1 • e₁ + c 2 • e₂) :=
      congrArg (g.form p e₁) hv_decomp
    have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
    simp only [map_add, map_smul, smul_eq_mul, he1k, he₁, he₁₂] at h1
    linarith [g.symmetric p v e₁]
  have hc2_eq : c 2 = g.form p v e₂ := by
    have h2 : g.form p e₂ v = g.form p e₂ (c 0 • k + c 1 • e₁ + c 2 • e₂) :=
      congrArg (g.form p e₂) hv_decomp
    have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
    simp only [map_add, map_smul, smul_eq_mul, he2k, he21, he₂] at h2
    linarith [g.symmetric p v e₂]
  exact ⟨c 0, by rw [← hc1_eq, ← hc2_eq]; exact hv_decomp⟩

lemma nullPerp_form_eq4 (g : LorentzianMetric I₄ M) (p : M)
    {k e₁ e₂ v w : TangentSpace I₄ p}
    (hk_ne : k ≠ 0) (hk_null : g.form p k k = 0)
    (hke₁ : g.form p k e₁ = 0) (hke₂ : g.form p k e₂ = 0)
    (he₁ : g.form p e₁ e₁ = 1) (he₂ : g.form p e₂ e₂ = 1)
    (he₁₂ : g.form p e₁ e₂ = 0)
    (hv : g.form p k v = 0) (hw : g.form p k w = 0) :
    g.form p v w = g.form p v e₁ * g.form p w e₁ + g.form p v e₂ * g.form p w e₂ := by
  obtain ⟨c₀, hv_eq⟩ := nullPerp_decomp4 g p hk_ne hk_null hke₁ hke₂ he₁ he₂ he₁₂ hv
  obtain ⟨d₀, hw_eq⟩ := nullPerp_decomp4 g p hk_ne hk_null hke₁ hke₂ he₁ he₂ he₁₂ hw
  let a₁ := g.form p v e₁
  let a₂ := g.form p v e₂
  let b₁ := g.form p w e₁
  let b₂ := g.form p w e₂
  change g.form p v w = a₁ * b₁ + a₂ * b₂
  have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
  have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
  have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
  conv_lhs => rw [hv_eq, hw_eq]
  simp only [a₁, a₂, b₁, b₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hk_null, hke₁, hke₂, he1k, he2k, he₁, he₂, he₁₂, he21]
  ring

omit [IsManifold I₄ ∞ M] in
private lemma mfderiv_eventually_const_zero (f : M → ℝ) (c : ℝ) {p : M}
    (hev : f =ᶠ[𝓝 p] fun _ => c) (v : TangentSpace I₄ p) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) f p v : ℝ) = 0 := by
  rw [hev.mfderiv_eq, mfderiv_const]
  rfl

lemma chiScreen4_sub_comm (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0) :
    chiScreen4 g D e₄ E₁ E₂ 0 1 p - chiScreen4 g D e₄ E₁ E₂ 1 0 p =
      -g.form p (e₄ p) (VectorField.mlieBracket I₄ E₁ E₂ p) := by
  have he₄_d : MDiffTangentFieldAt4 e₄ p :=
    (he₄.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₁_d : MDiffTangentFieldAt4 E₁ p :=
    (hE₁.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₂_d : MDiffTangentFieldAt4 E₂ p :=
    (hE₂.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have h1_ev : g.toPseudoRiemannianMetric.pairField e₄ E₂ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horth₂ q hq
  have h2_ev : g.toPseudoRiemannianMetric.pairField e₄ E₁ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horth₁ q hq
  have h1_zero := mfderiv_eventually_const_zero _ 0 h1_ev (E₁ p)
  have h2_zero := mfderiv_eventually_const_zero _ 0 h2_ev (E₂ p)
  have hc1 : (0 : ℝ) = g.form p (D e₄ p (E₁ p)) (E₂ p) + g.form p (D E₂ p (E₁ p)) (e₄ p) := by
    exact h1_zero.symm.trans (hc p e₄ E₂ he₄_d hE₂_d (E₁ p))
  have hc2 : (0 : ℝ) = g.form p (D e₄ p (E₂ p)) (E₁ p) + g.form p (D E₁ p (E₂ p)) (e₄ p) := by
    exact h2_zero.symm.trans (hc p e₄ E₁ he₄_d hE₁_d (E₂ p))
  have htor := D.torsion_eq_zero_iff.mp ht hE₁_d hE₂_d
  have hbr : g.form p (e₄ p) (VectorField.mlieBracket I₄ E₁ E₂ p) =
      g.form p (D E₂ p (E₁ p)) (e₄ p) - g.form p (D E₁ p (E₂ p)) (e₄ p) := by
    rw [← htor, map_sub, g.symmetric p (e₄ p) (D E₂ p (E₁ p)), g.symmetric p (e₄ p) (D E₁ p (E₂ p))]
  change g.form p (D e₄ p (E₁ p)) (E₂ p) - g.form p (D e₄ p (E₂ p)) (E₁ p) = _
  linarith

theorem tidal_riccati_component4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (he₄_ne : e₄ p ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (e₄ q) (e₄ q) = 0)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0)
    (hnorm₁ : ∀ q ∈ U, g.form q (E₁ q) (E₁ q) = 1)
    (hnorm₂ : ∀ q ∈ U, g.form q (E₂ q) (E₂ q) = 1)
    (horth₁₂ : ∀ q ∈ U, g.form q (E₁ q) (E₂ q) = 0)
    (hgeod : ∀ q ∈ U, along D e₄ e₄ q = 0)
    (A B : Fin 2) :
    let Ω_rot : Fin 2 → Fin 2 → ℝ := fun C₁ C₂ =>
      g.form p (along D e₄ (screenField4 E₁ E₂ C₁) p) (screenField4 E₁ E₂ C₂ p)
    scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) +
      (chiScreen4 g D e₄ E₁ E₂ A 0 p * chiScreen4 g D e₄ E₁ E₂ 0 B p +
       chiScreen4 g D e₄ E₁ E₂ A 1 p * chiScreen4 g D e₄ E₁ E₂ 1 B p) -
      (Ω_rot A 0 * chiScreen4 g D e₄ E₁ E₂ 0 B p + Ω_rot A 1 * chiScreen4 g D e₄ E₁ E₂ 1 B p +
       chiScreen4 g D e₄ E₁ E₂ A 0 p * Ω_rot B 0 + chiScreen4 g D e₄ E₁ E₂ A 1 p * Ω_rot B 1) =
    alphaTidal4 g D hs ht e₄ E₁ E₂ A B p := by
  intro Ω_rot
  let EA := screenField4 E₁ E₂ A
  let EB := screenField4 E₁ E₂ B
  have hEA : SmoothTangentFieldOn4 U EA := by fin_cases A <;> assumption
  have hEB : SmoothTangentFieldOn4 U EB := by fin_cases B <;> assumption
  have horthA : ∀ q ∈ U, g.form q (e₄ q) (EA q) = 0 := by fin_cases A <;> assumption
  have horthB : ∀ q ∈ U, g.form q (e₄ q) (EB q) = 0 := by fin_cases B <;> assumption
  have he₄_d : MDiffTangentFieldAt4 e₄ p :=
    (he₄.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hEA_d : MDiffTangentFieldAt4 EA p :=
    (hEA.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hEB_d : MDiffTangentFieldAt4 EB p :=
    (hEB.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hDe₄_md : MDifferentiableAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4))
      (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4)
        (E := fun r : M => TangentSpace I₄ r →L[ℝ] TangentSpace I₄ r) q (D e₄ q)) p :=
    covAction_mdifferentiable D hU (hs U hU) hp e₄ he₄
  have halong_EA_d : MDiffTangentFieldAt4 (along D EA e₄) p := hDe₄_md.clm_bundle_apply hEA_d
  have halong_e₄_d : MDiffTangentFieldAt4 (along D e₄ e₄) p := hDe₄_md.clm_bundle_apply he₄_d
  have hcurv : alphaTidal4 g D hs ht e₄ E₁ E₂ A B p =
      g.form p (curvature D e₄ EA e₄ p) (EB p) := by
    unfold alphaTidal4
    rw [curvatureTensor_apply D hs ht hU hp e₄ EA e₄ he₄ hEA he₄]
  have hh_geod : along D e₄ e₄ + e₄ =ᶠ[𝓝 p] e₄ := by
    filter_upwards [hU.mem_nhds hp] with q hq
    change along D e₄ e₄ q + e₄ q = e₄ q
    rw [hgeod q hq, zero_add]
  have hD_geod : along D EA (along D e₄ e₄) p = 0 := by
    change D (along D e₄ e₄) p (EA p) = 0
    have hcongr : D (along D e₄ e₄ + e₄) p = D e₄ p :=
      D.isCovariantDerivativeOn.congr_of_eventuallyEq
        (mdifferentiableAt_add_section halong_e₄_d he₄_d) he₄_d Filter.univ_mem hh_geod
    rw [D.isCovariantDerivativeOnUniv.add halong_e₄_d he₄_d] at hcongr
    have hD0 : D (along D e₄ e₄) p = 0 := by simpa using congrArg (· - D e₄ p) hcongr
    simp [hD0]
  have hnull_ev : g.toPseudoRiemannianMetric.pairField e₄ e₄ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact hnull q hq
  have horth_De₄ : g.form p (e₄ p) (along D EA e₄ p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 hnull_ev (EA p)
    have hc_null : (0 : ℝ) = g.form p (D e₄ p (EA p)) (e₄ p) + g.form p (D e₄ p (EA p)) (e₄ p) := by
      exact h0.symm.trans (hc p e₄ e₄ he₄_d he₄_d (EA p))
    have hsym := g.symmetric p (e₄ p) (D e₄ p (EA p))
    change g.form p (e₄ p) (D e₄ p (EA p)) = 0
    linarith
  have horthB_ev : g.toPseudoRiemannianMetric.pairField e₄ EB =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horthB q hq
  have horth_DeB : g.form p (e₄ p) (along D e₄ EB p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 horthB_ev (e₄ p)
    have hc_b : (0 : ℝ) = g.form p (D e₄ p (e₄ p)) (EB p) + g.form p (D EB p (e₄ p)) (e₄ p) := by
      exact h0.symm.trans (hc p e₄ EB he₄_d hEB_d (e₄ p))
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hg0, map_zero, zero_apply, zero_add] at hc_b
    change g.form p (e₄ p) (D EB p (e₄ p)) = 0
    rw [g.symmetric p (e₄ p) (D EB p (e₄ p))]
    exact hc_b.symm
  have horthA_ev : g.toPseudoRiemannianMetric.pairField e₄ EA =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horthA q hq
  have horth_DeA : g.form p (e₄ p) (along D e₄ EA p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 horthA_ev (e₄ p)
    have hc_a : (0 : ℝ) = g.form p (D e₄ p (e₄ p)) (EA p) + g.form p (D EA p (e₄ p)) (e₄ p) := by
      exact h0.symm.trans (hc p e₄ EA he₄_d hEA_d (e₄ p))
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hg0, map_zero, zero_apply, zero_add] at hc_a
    change g.form p (e₄ p) (D EA p (e₄ p)) = 0
    rw [g.symmetric p (e₄ p) (D EA p (e₄ p))]
    exact hc_a.symm
  have htor_e4A : VectorField.mlieBracket I₄ e₄ EA p = along D e₄ EA p - along D EA e₄ p :=
    (D.torsion_eq_zero_iff.mp ht he₄_d hEA_d).symm
  have horth_br : g.form p (e₄ p) (VectorField.mlieBracket I₄ e₄ EA p) = 0 := by
    rw [htor_e4A, map_sub, horth_DeA, horth_De₄, sub_self]
  have hinner1 : g.form p (along D EA e₄ p) (along D e₄ EB p) =
      chiScreen4 g D e₄ E₁ E₂ A 0 p * Ω_rot B 0 +
      chiScreen4 g D e₄ E₁ E₂ A 1 p * Ω_rot B 1 := by
    have h := nullPerp_form_eq4 g p he₄_ne (hnull p hp) (horth₁ p hp) (horth₂ p hp)
      (hnorm₁ p hp) (hnorm₂ p hp) (horth₁₂ p hp) horth_De₄ horth_DeB
    simpa [chiScreen4, Ω_rot, EA, EB] using h
  have hinner2 : g.form p (along D (VectorField.mlieBracket I₄ e₄ EA) e₄ p) (EB p) =
      (Ω_rot A 0 - chiScreen4 g D e₄ E₁ E₂ A 0 p) * chiScreen4 g D e₄ E₁ E₂ 0 B p +
      (Ω_rot A 1 - chiScreen4 g D e₄ E₁ E₂ A 1 p) * chiScreen4 g D e₄ E₁ E₂ 1 B p := by
    obtain ⟨c₀, hbr_eq⟩ := nullPerp_decomp4 g p he₄_ne (hnull p hp) (horth₁ p hp) (horth₂ p hp)
      (hnorm₁ p hp) (hnorm₂ p hp) (horth₁₂ p hp) horth_br
    change g.form p (D e₄ p (VectorField.mlieBracket I₄ e₄ EA p)) (EB p) = _
    have hc1 : g.form p (VectorField.mlieBracket I₄ e₄ EA p) (E₁ p) =
        Ω_rot A 0 - chiScreen4 g D e₄ E₁ E₂ A 0 p := by
      rw [htor_e4A]
      simp [Ω_rot, chiScreen4, EA, map_sub, sub_apply]
    have hc2 : g.form p (VectorField.mlieBracket I₄ e₄ EA p) (E₂ p) =
        Ω_rot A 1 - chiScreen4 g D e₄ E₁ E₂ A 1 p := by
      rw [htor_e4A]
      simp [Ω_rot, chiScreen4, EA, map_sub, sub_apply]
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hbr_eq, hc1, hc2]
    simp only [map_add, map_smul, add_apply, smul_apply, hg0, smul_zero, zero_add, smul_eq_mul]
    rfl
  have hderiv_chi : scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) =
      g.form p (along D e₄ (along D EA e₄) p) (EB p) +
      g.form p (along D EA e₄ p) (along D e₄ EB p) := by
    have h := hc p (along D EA e₄) EB halong_EA_d hEB_d (e₄ p)
    change scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) =
      g.form p (along D e₄ (along D EA e₄) p) (EB p) +
      g.form p (along D e₄ EB p) (along D EA e₄ p) at h
    rw [g.symmetric p (along D e₄ EB p) (along D EA e₄ p)] at h
    exact h
  have hgeom := covariant_optical_riccati D ht EA e₄ p hEA_d he₄_d
  have hgeom' : curvature D e₄ EA e₄ p =
      along D e₄ (along D EA e₄) p -
        along D (VectorField.mlieBracket I₄ e₄ EA) e₄ p := by
    rw [curvature_skew D e₄ EA e₄ p]
    change -curvature D EA e₄ e₄ p =
      D (along D EA e₄) p (e₄ p) - D e₄ p (VectorField.mlieBracket I₄ e₄ EA p)
    rw [htor_e4A, map_sub]
    change D (along D EA e₄) p (e₄ p) - D e₄ p (along D e₄ EA p) =
      along D EA (along D e₄ e₄) p - D e₄ p (along D EA e₄ p) -
        curvature D EA e₄ e₄ p at hgeom
    rw [hD_geod, zero_sub] at hgeom
    calc
      -curvature D EA e₄ e₄ p =
          (-D e₄ p (along D EA e₄ p) - curvature D EA e₄ e₄ p) +
            D e₄ p (along D EA e₄ p) := by abel
      _ = _ := by rw [← hgeom]; abel
  rw [hcurv, hgeom']
  simp only [map_sub, sub_apply]
  rw [hderiv_chi, hinner1, hinner2]
  ring

/-- Scaled-velocity `HasDerivAt` form of 4D unpolarized null tidal shear propagation along any
smooth curve `σ : ℝ → M` with `curveVelocity σ v₀ = s_scale • e₄ (σ v₀)`. -/
theorem hasDerivAt_psiChi4_along_scaled_null (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {v₀ s_scale : ℝ} {σ : ℝ → M}
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ v₀)
    (hp : σ v₀ ∈ U) (hvel : curveVelocity (I := I₄) σ v₀ = s_scale • e₄ (σ v₀))
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (he₄_ne : e₄ (σ v₀) ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (e₄ q) (e₄ q) = 0)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0)
    (hnorm₁ : ∀ q ∈ U, g.form q (E₁ q) (E₁ q) = 1)
    (hnorm₂ : ∀ q ∈ U, g.form q (E₂ q) (E₂ q) = 1)
    (horth₁₂ : ∀ q ∈ U, g.form q (E₁ q) (E₂ q) = 0)
    (hgeod : ∀ q ∈ U, along D e₄ e₄ q = 0)
    (hinteg : g.form (σ v₀) (e₄ (σ v₀)) (VectorField.mlieBracket I₄ E₁ E₂ (σ v₀)) = 0) :
    let p := σ v₀
    HasDerivAt (fun v => psiChi4 g D e₄ E₁ E₂ (σ v))
      ((s_scale : ℂ) * psiAlphaTf4 g D hs ht e₄ E₁ E₂ p -
       (s_scale : ℂ) * ((trChi4 g D e₄ E₁ E₂ p : ℂ) +
         2 * Complex.I * (omegaSpin4 g D e₄ E₁ E₂ p : ℂ)) *
         psiChi4 g D e₄ E₁ E₂ p) v₀ := by
  intro p
  have hchi_md : ∀ A B : Fin 2, MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (chiScreen4 g D e₄ E₁ E₂ A B) p := by
    intro A B
    let EA := screenField4 E₁ E₂ A
    let EB := screenField4 E₁ E₂ B
    have hEA : SmoothTangentFieldOn4 U EA := by fin_cases A <;> assumption
    have hEB : SmoothTangentFieldOn4 U EB := by fin_cases B <;> assumption
    have hEA_d : MDiffTangentFieldAt4 EA p :=
      (hEA.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hEB_d : MDiffTangentFieldAt4 EB p :=
      (hEB.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hDe₄_md : MDifferentiableAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4))
        (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4)
          (E := fun r : M => TangentSpace I₄ r →L[ℝ] TangentSpace I₄ r) q (D e₄ q)) p :=
      covAction_mdifferentiable D hU (hs U hU) hp e₄ he₄
    exact g.toPseudoRiemannianMetric.pairField_mdifferentiableAt (along D EA e₄) EB p
      (hDe₄_md.clm_bundle_apply hEA_d) hEB_d
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ v₀ := hσ.mdifferentiableAt (by simp)
  have hchain : ∀ A B : Fin 2,
      HasDerivAt (fun v => chiScreen4 g D e₄ E₁ E₂ A B (σ v))
        (s_scale * scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p)) v₀ := by
    intro A B
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ := (hchi_md A B).comp v₀ hσ_md
    have hdf_map := mfderiv_comp v₀ (hchi_md A B) hσ_md
    let one_s : TangentSpace 𝓘(ℝ, ℝ) v₀ := (1 : ℝ)
    have hdf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ one_s : ℝ) =
        s_scale * scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) := by
      have happ := congrArg (fun L => L one_s) hdf_map
      change _ = mfderiv I₄ 𝓘(ℝ, ℝ) (chiScreen4 g D e₄ E₁ E₂ A B) p
          (curveVelocity (I := I₄) σ v₀) at happ
      rw [hvel, map_smul] at happ
      exact happ
    have hdiff : DifferentiableAt ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hhd := hdiff.hasDerivAt
    have hmf_eq : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ one_s : ℝ) =
        deriv ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ := by
      rw [mfderiv_eq_fderiv]
      have hfd := hhd.hasFDerivAt.fderiv
      change fderiv ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ (1 : ℝ) = _
      rw [hfd]
      simp
    rw [← hmf_eq, hdf] at hhd
    exact hhd
  have hE₁_d : MDiffTangentFieldAt4 E₁ p :=
    (hE₁.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₂_d : MDiffTangentFieldAt4 E₂ p :=
    (hE₂.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hΩ00 : g.form p (along D e₄ E₁ p) (E₁ p) = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField E₁ E₁ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact hnorm₁ q hq
    have h0 := mfderiv_eventually_const_zero _ 1 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₁ p (e₄ p)) (E₁ p) + g.form p (D E₁ p (e₄ p)) (E₁ p) := by
      exact h0.symm.trans (hc p E₁ E₁ hE₁_d hE₁_d (e₄ p))
    change g.form p (D E₁ p (e₄ p)) (E₁ p) = 0
    linarith
  have hΩ11 : g.form p (along D e₄ E₂ p) (E₂ p) = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField E₂ E₂ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact hnorm₂ q hq
    have h0 := mfderiv_eventually_const_zero _ 1 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₂ p (e₄ p)) (E₂ p) + g.form p (D E₂ p (e₄ p)) (E₂ p) := by
      exact h0.symm.trans (hc p E₂ E₂ hE₂_d hE₂_d (e₄ p))
    change g.form p (D E₂ p (e₄ p)) (E₂ p) = 0
    linarith
  have hΩ10 : g.form p (along D e₄ E₂ p) (E₁ p) = -omegaSpin4 g D e₄ E₁ E₂ p := by
    have hev : g.toPseudoRiemannianMetric.pairField E₁ E₂ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact horth₁₂ q hq
    have h0 := mfderiv_eventually_const_zero _ 0 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₁ p (e₄ p)) (E₂ p) + g.form p (D E₂ p (e₄ p)) (E₁ p) := by
      exact h0.symm.trans (hc p E₁ E₂ hE₁_d hE₂_d (e₄ p))
    change g.form p (D E₂ p (e₄ p)) (E₁ p) = -g.form p (D E₁ p (e₄ p)) (E₂ p)
    linarith
  have hchi_symm : chiScreen4 g D e₄ E₁ E₂ 1 0 p = chiScreen4 g D e₄ E₁ E₂ 0 1 p := by
    have hsub := chiScreen4_sub_comm g D hc ht hU hp he₄ hE₁ hE₂ horth₁ horth₂
    rw [hinteg, neg_zero] at hsub
    linarith
  have hR00 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 0
  have hR11 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 1
  have hR01 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 1
  have hR10 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 0
  dsimp only [screenField4] at hR00 hR11 hR01 hR10
  rw [hΩ00] at hR00 hR01 hR10
  rw [hΩ11, hΩ10] at hR11 hR01 hR10
  let d00 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 0) p (e₄ p)
  let d11 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 1) p (e₄ p)
  let d01 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 1) p (e₄ p)
  let d10 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 0) p (e₄ p)
  have hd_re : HasDerivAt (fun v => chiHat11_4 g D e₄ E₁ E₂ (σ v))
      ((1 / 2 : ℝ) * (s_scale * d00 - s_scale * d11)) v₀ := by
    unfold chiHat11_4
    exact ((hchain 0 0).sub (hchain 1 1)).const_mul (1 / 2 : ℝ)
  have hd_im : HasDerivAt (fun v => chiHat12_4 g D e₄ E₁ E₂ (σ v))
      ((1 / 2 : ℝ) * (s_scale * d01 + s_scale * d10)) v₀ := by
    unfold chiHat12_4
    exact ((hchain 0 1).add (hchain 1 0)).const_mul (1 / 2 : ℝ)
  have heq : (fun v => psiChi4 g D e₄ E₁ E₂ (σ v)) =
      fun v => (chiHat11_4 g D e₄ E₁ E₂ (σ v) : ℂ) +
        (chiHat12_4 g D e₄ E₁ E₂ (σ v) : ℂ) * Complex.I := by
    funext v
    apply Complex.ext <;> simp [psiChi4]
  rw [heq]
  refine ((hd_re.ofReal_comp).add (hd_im.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  unfold psiChi4 psiAlphaTf4 trChi4 chiHat11_4 chiHat12_4 omegaSpin4 at *
  dsimp only [p] at *
  change d00 + _ - _ = _ at hR00
  change d11 + _ - _ = _ at hR11
  change d01 + _ - _ = _ at hR01
  change d10 + _ - _ = _ at hR10
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR00 hR11 ⊢
    linear_combination (s_scale / 2) * hR00 - (s_scale / 2) * hR11
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR01 hR10 ⊢
    linear_combination (s_scale / 2) * hR01 + (s_scale / 2) * hR10

end TruthMines.Core.Geometry.Lorentzian.NullOptics
