module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullConstraintSystem
public import TruthMines.BlackHoleUniqueness.TwiceContractedBianchi

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Finite-Regularity `C^r` Smoothness of Curvature and `iteratedFDeriv` 2-Jet Equivalence -/

lemma pderiv4_inv_of_ne {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => (f z)⁻¹) x = - pderiv4 μ f x / (f x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun z => (f z)⁻¹) x := (differentiableAt_inv hne).comp x hf
  have hev : (fun z => f z * (f z)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hf.continuousAt.eventually_ne hne] with z hz
    exact mul_inv_cancel₀ hz
  have h0 : pderiv4 μ (fun z => f z * (f z)⁻¹) x = 0 := by
    rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  rw [pderiv4_mul hf hinv μ] at h0
  apply mul_right_cancel₀ hne
  have h1 : pderiv4 μ (fun z => (f z)⁻¹) x * f x = -pderiv4 μ f x * (f x)⁻¹ := by linarith
  rw [h1]
  field_simp [hne]

lemma pderiv4_div_of_ne {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (hne : f₂ x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z / f₂ z) x =
      (pderiv4 μ f₁ x * f₂ x - f₁ x * pderiv4 μ f₂ x) / (f₂ x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun z => (f₂ z)⁻¹) x := (differentiableAt_inv hne).comp x h₂
  have heq : (fun z => f₁ z / f₂ z) = fun z => f₁ z * (f₂ z)⁻¹ := by
    ext z; exact div_eq_mul_inv _ _
  rw [heq, pderiv4_mul h₁ hinv μ, pderiv4_inv_of_ne h₂ hne μ]
  field_simp [hne]; ring

lemma contDiffOn_pderiv4_of_open (r : ℕ) (μ : Fin 4) {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (pderiv4 μ f) U := by
  intro x hx
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  exact (contDiffAt_pderiv4 (n := (r : ℕ∞)) μ hfx (by norm_cast)).contDiffWithinAt

lemma contDiffOn_matrix_inv_entry4_nat (r : ℕ) {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Vec4}
    (hU : IsOpen U)
    (hM : ∀ a b : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => M z a b) U)
    (hdet : ∀ z ∈ U, (M z).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => (M z)⁻¹ i j) U := by
  intro x hx
  exact (contDiffAt_matrix_inv_entry4
    (fun a b => (hM a b).contDiffAt (hU.mem_nhds hx)) (hdet x hx) i j).contDiffWithinAt

lemma contDiffOn_christoffel4_nat (r : ℕ) {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hh : ∀ a b : Fin 4, ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => h z a b) U)
    (hdet : ∀ z ∈ U, (h z).det ≠ 0) (σ μ ν : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => christoffel4 h z σ μ ν) U := by
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast; omega
  unfold christoffel4
  refine contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => ?_)
  have hinv := contDiffOn_matrix_inv_entry4_nat r hU (fun a b => (hh a b).of_le hle) hdet σ ρ
  have hp1 := contDiffOn_pderiv4_of_open r μ hU (hh ν ρ)
  have hp2 := contDiffOn_pderiv4_of_open r ν hU (hh μ ρ)
  have hp3 := contDiffOn_pderiv4_of_open r ρ hU (hh μ ν)
  exact hinv.mul ((hp1.add hp2).sub hp3)

lemma contDiffOn_ricci4_nat (r : ℕ) {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hh : ∀ a b : Fin 4, ContDiffOn ℝ (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => h z a b) U)
    (hdet : ∀ z ∈ U, (h z).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => ricci4 h z μ ν) U := by
  have hle : (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hle0 : ((r : ℕ∞) : WithTop ℕ∞) ≤ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hΓ : ∀ σ a b : Fin 4,
      ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => christoffel4 h z σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat (r + 1) hU hh hdet σ a b
  unfold ricci4 riemann4
  refine ContDiffOn.sum fun σ _ => ?_
  have hd1 := contDiffOn_pderiv4_of_open r σ hU (hΓ σ ν μ)
  have hd2 := contDiffOn_pderiv4_of_open r ν hU (hΓ σ σ μ)
  have hq : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => ∑ lam : Fin 4,
        (christoffel4 h z σ σ lam * christoffel4 h z lam ν μ -
          christoffel4 h z σ ν lam * christoffel4 h z lam σ μ)) U :=
    ContDiffOn.sum fun lam _ =>
      (((hΓ σ σ lam).of_le hle0).mul ((hΓ lam ν μ).of_le hle0)).sub
        (((hΓ σ ν lam).of_le hle0).mul ((hΓ lam σ μ).of_le hle0))
  exact (hd1.sub hd2).add hq

private def scaleCoordCLM4_jet (μ : Fin 4) : ℝ →L[ℝ] (Vec4 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coordCLM4 μ)

/-- Pointwise 2-jet agreement in coordinate partial derivatives (`f₁ z = f₂ z`, `pderiv4 a`, and
`pderiv4 a (pderiv4 b ·)`) implies equality of `iteratedFDeriv ℝ j` for all `j ≤ 2`. -/
lemma iteratedFDeriv_eq_of_jet2_eq {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hc₁ : ContDiffAt ℝ 2 f₁ z) (hc₂ : ContDiffAt ℝ 2 f₂ z)
    (h0 : f₁ z = f₂ z)
    (h1 : ∀ a : Fin 4, pderiv4 a f₁ z = pderiv4 a f₂ z)
    (h2 : ∀ a b : Fin 4, pderiv4 a (pderiv4 b f₁) z = pderiv4 a (pderiv4 b f₂) z)
    {j : ℕ} (hj : j ≤ 2) :
    iteratedFDeriv ℝ j f₁ z = iteratedFDeriv ℝ j f₂ z := by
  interval_cases j
  · ext m
    simp [h0]
  · ext m
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      fderiv_apply_eq_sum_pderiv4, fderiv_apply_eq_sum_pderiv4]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 a]
  · have hfd_eq : ∀ g : Vec4 → ℝ,
        fderiv ℝ g = ∑ b : Fin 4, (fun w => scaleCoordCLM4_jet b (pderiv4 b g w)) := by
      intro g
      ext w v
      rw [fderiv_apply_eq_sum_pderiv4]
      simp [scaleCoordCLM4_jet, Finset.sum_apply, coordCLM4_apply]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hp₁_diff : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b f₁) z := fun b =>
      (contDiffAt_pderiv4 (n := 1) b hc₁ (by norm_num)).differentiableAt one_ne_zero
    have hp₂_diff : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b f₂) z := fun b =>
      (contDiffAt_pderiv4 (n := 1) b hc₂ (by norm_num)).differentiableAt one_ne_zero
    ext m
    rw [iteratedFDeriv_succ_apply_right (n := 1),
      iteratedFDeriv_succ_apply_right (n := 1),
      iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    have hff : ∀ (g : Vec4 → ℝ),
        (∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b g) z) →
        fderiv ℝ (fderiv ℝ g) z (Fin.init m 0) (m (Fin.last 1)) =
          ∑ b : Fin 4, (m (Fin.last 1) b) *
            ∑ a : Fin 4, (Fin.init m 0 a) * pderiv4 a (pderiv4 b g) z := by
      intro g hpg
      rw [hfd_eq g]
      have hd_sum : HasFDerivAt (∑ b : Fin 4, fun w => scaleCoordCLM4_jet b (pderiv4 b g w))
          (∑ b : Fin 4, (scaleCoordCLM4_jet b).comp (fderiv ℝ (pderiv4 b g) z)) z := by
        have hfn : (∑ b : Fin 4, fun w => scaleCoordCLM4_jet b (pderiv4 b g w)) =
            fun w => ∑ b : Fin 4, scaleCoordCLM4_jet b (pderiv4 b g w) := by
          ext w v; simp
        rw [hfn]
        exact HasFDerivAt.fun_sum fun b _ =>
          (scaleCoordCLM4_jet b).hasFDerivAt.comp z (hpg b).hasFDerivAt
      rw [hd_sum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        scaleCoordCLM4_jet, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        _root_.smul_apply, coordCLM4_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fderiv_apply_eq_sum_pderiv4, mul_comm]
    rw [hff f₁ hp₁_diff, hff f₂ hp₂_diff]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a b]

lemma iteratedFDeriv_eq_of_metricJet2EqAt4 {h₁ h₂ : Sym2Field4} {z : Vec4}
    (hc₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun w => h₁ w p q) z)
    (hc₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun w => h₂ w p q) z)
    (hjet : MetricJet2EqAt4 h₁ h₂ z)
    {j : ℕ} (hj : j ≤ 2) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => h₁ w μ ν) z =
      iteratedFDeriv ℝ j (fun w => h₂ w μ ν) z :=
  iteratedFDeriv_eq_of_jet2_eq (hc₁ μ ν) (hc₂ μ ν)
    (congr_fun (congr_fun hjet.1 μ) ν)
    (fun a => hjet.2.1 a μ ν)
    (fun a b => hjet.2.2 a b μ ν) hj

/-! ### 2. Tangential Jet Propagation and Order-`u²` / Order-`u³` Ricci Difference Tables -/

/-- If two differentiable functions on an open set `U` agree along `{w ∈ U | w 0 = 0}`, then all
tangential partial derivatives `pderiv4 a` (`a ≠ 0`) agree at every `z ∈ U` with `z 0 = 0`. -/
lemma pderiv4_eq_on_H_of_eq_on_H {f₁ f₂ : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U)
    (heq : ∀ w ∈ U, w 0 = 0 → f₁ w = f₂ w)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hd₁ : DifferentiableAt ℝ f₁ z) (hd₂ : DifferentiableAt ℝ f₂ z)
    {a : Fin 4} (ha : a ≠ 0) :
    pderiv4 a f₁ z = pderiv4 a f₂ z := by
  have hline : HasDerivAt (fun t : ℝ => z + t • basisVec4 a) (basisVec4 a) 0 :=
    hasDerivAt_shift_basisVec4 z a 0
  have h0 : z + (0 : ℝ) • basisVec4 a = z := by simp
  have hd₁_t : HasDerivAt (fun t : ℝ => f₁ (z + t • basisVec4 a)) (pderiv4 a f₁ z) 0 := by
    have hf' : HasFDerivAt f₁ (fderiv ℝ f₁ z) (z + (0 : ℝ) • basisVec4 a) := by
      rw [h0]; exact hd₁.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  have hev : (fun t : ℝ => f₁ (z + t • basisVec4 a)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => f₂ (z + t • basisVec4 a) := by
    have hcont : ContinuousAt (fun t : ℝ => z + t • basisVec4 a) 0 := hline.continuousAt
    have hmem : z + (0 : ℝ) • basisVec4 a ∈ U := by simpa using hz
    filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds hmem)] with t ht
    apply heq _ ht
    have hb0 : basisVec4 a 0 = 0 := by fin_cases a <;> simp_all [basisVec4_apply]
    simp [hz0, hb0]
  exact (pderiv4_eq_of_hasDerivAt hd₂ (hd₁_t.congr_of_eventuallyEq hev.symm)).symm

/-- Core algebraic evaluation of the double-null inverse contraction appearing in both the
order-`u²` Ricci perturbation table and the order-`u³` `∂_u` Ricci perturbation table. -/
lemma doubleNull_jet_perturbation_eval
    {Ω₀ g22 g23 g33 : ℝ} (hΩ₀ : Ω₀ ≠ 0)
    (H : Matrix (Fin 4) (Fin 4) ℝ) (hH_sym : H.IsSymm) (μ ν : Fin 4) :
    let ginv := doubleNullInvMat4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) 0
    let ΔΓ0 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun σ a b =>
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv σ ρ *
        ((if a = 0 then H b ρ else 0) + (if b = 0 then H a ρ else 0) -
          (if ρ = 0 then H a b else 0))
    ΔΓ0 0 ν μ - (if ν = 0 then ∑ σ : Fin 4, ΔΓ0 σ σ μ else 0) =
      (if μ = 0 ∧ ν = 0 then
        (-H 2 2 * g33 / 2 + H 2 3 * g23 - H 3 3 * g22 / 2) / (g22 * g33 - g23 ^ 2)
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then
        -H 1 1 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        -H 1 2 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        -H 1 3 / (4 * Ω₀ ^ 2)
       else 0) := by
  have hΩ2 : Ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hΩ₀
  have h12 : H 2 1 = H 1 2 := congr_fun (congr_fun hH_sym 1) 2
  have h13 : H 3 1 = H 1 3 := congr_fun (congr_fun hH_sym 1) 3
  have h23 : H 3 2 = H 2 3 := congr_fun (congr_fun hH_sym 2) 3
  have h01 : H 1 0 = H 0 1 := congr_fun (congr_fun hH_sym 0) 1
  have h02 : H 2 0 = H 0 2 := congr_fun (congr_fun hH_sym 0) 2
  have h03 : H 3 0 = H 0 3 := congr_fun (congr_fun hH_sym 0) 3
  intro ginv ΔΓ0
  fin_cases μ <;> fin_cases ν <;>
    simp only [ΔΓ0, ginv, doubleNullInvMat4, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      h12, h13, h23, h01, h02, h03] <;>
    (apply sub_eq_zero.mp; field_simp [hΩ2]; ring)

/-- **Difference Lemma II (Order-`u²` Ricci Perturbation Table along `{u = 0}`)**:
If two `C^2` symmetric metrics `h₁, h₂` on an open set `U` agree in 0-jet and 1-jet at every
`w ∈ U` with `w 0 = 0`, and `h₂ z = doubleNullMetric4 Ω₀ 0 0 g22 g23 g33 z` at `z ∈ U` (`z 0 = 0`),
then `ricci4 h₁ z μ ν - ricci4 h₂ z μ ν` depends purely algebraically on
`H p q := pderiv4 0 (pderiv4 0 (fun w => h₁ w p q)) z - pderiv4 0 (pderiv4 0 (fun w => h₂ w p q)) z`. -/
theorem ricci4_sub_of_jet1_eq_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U)
    (hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm)
    (hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w)
    (h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    {Ω₀ g22 g23 g33 : ℝ} (hΩ₀ : Ω₀ ≠ 0) (hdet0 : g22 * g33 - g23 ^ 2 ≠ 0)
    (hh₂_z : h₂ z = doubleNullMetric4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) z)
    (μ ν : Fin 4) :
    let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q =>
      pderiv4 0 (pderiv4 0 (fun w => h₁ w p q)) z -
        pderiv4 0 (pderiv4 0 (fun w => h₂ w p q)) z
    ricci4 h₁ z μ ν - ricci4 h₂ z μ ν =
      (if μ = 0 ∧ ν = 0 then
        (-H 2 2 * g33 / 2 + H 2 3 * g23 - H 3 3 * g22 / 2) / (g22 * g33 - g23 ^ 2)
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then
        -H 1 1 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        -H 1 2 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        -H 1 3 / (4 * Ω₀ ^ 2)
       else 0) := by
  intro H
  have hH_sym : H.IsSymm := by
    ext p q
    simp only [H, Matrix.transpose_apply, Matrix.of_apply]
    have hev₁ : (fun w => h₁ w q p) =ᶠ[𝓝 z] fun w => h₁ w p q := by
      filter_upwards [hU.mem_nhds hz] with w hw using congr_fun (congr_fun (hsym₁ w hw) p) q
    have hev₂ : (fun w => h₂ w q p) =ᶠ[𝓝 z] fun w => h₂ w p q := by
      filter_upwards [hU.mem_nhds hz] with w hw using congr_fun (congr_fun (hsym₂ w hw) p) q
    have hp₁ : pderiv4 0 (fun w => h₁ w q p) =ᶠ[𝓝 z] pderiv4 0 (fun w => h₁ w p q) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hw] with u hu using congr_fun (congr_fun (hsym₁ u hu) p) q
    have hp₂ : pderiv4 0 (fun w => h₂ w q p) =ᶠ[𝓝 z] pderiv4 0 (fun w => h₂ w p q) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hw] with u hu using congr_fun (congr_fun (hsym₂ u hu) p) q
    rw [pderiv4_eq_of_eventuallyEq hp₁ 0, pderiv4_eq_of_eventuallyEq hp₂ 0]
  -- Step 1: Christoffel symbols agree everywhere on `{w ∈ U | w 0 = 0}`
  have hΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b := by
    intro w hw hw0 σ a b
    unfold christoffel4
    rw [h0_eq w hw hw0]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [h1_eq w hw hw0 a b ρ, h1_eq w hw hw0 b a ρ, h1_eq w hw hw0 ρ a b]
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₂ hdet₂ σ a b
  -- Step 2: Tangential derivatives of Christoffel symbols agree at `z`
  have hpΓ_tan : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 c (fun w => christoffel4 h₁ w σ a b) z =
        pderiv4 c (fun w => christoffel4 h₂ w σ a b) z := by
    intro c hc σ a b
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hΓ_on_H w hw hw0 σ a b) hz hz0
      (((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) hc
  -- Step 3: Second partial derivatives of `h₁ - h₂` vanish except `(0, 0)`
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun w => h₁ w p q) z :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hz)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun w => h₂ w p q) z :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hz)
  have h2_diff : ∀ α β p q : Fin 4,
      pderiv4 α (pderiv4 β (fun w => h₁ w p q)) z -
        pderiv4 α (pderiv4 β (fun w => h₂ w p q)) z =
      if α = 0 ∧ β = 0 then H p q else 0 := by
    intro α β p q
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · subst hα; subst hβ; simp [H]
      · subst hα
        simp only [hβ, and_false, ↓reduceIte]
        rw [pderiv4_comm 0 β (hca₁ p q), pderiv4_comm 0 β (hca₂ p q)]
        have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => h1_eq w hw hw0 0 p q) hz hz0
          ((contDiffAt_pderiv4 (n := 1) 0 (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero)
          ((contDiffAt_pderiv4 (n := 1) 0 (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero) hβ
        linarith
    · simp only [hα, false_and, ↓reduceIte]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => h1_eq w hw hw0 β p q) hz hz0
        ((contDiffAt_pderiv4 (n := 1) β (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) β (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero) hα
      linarith
  -- Step 4: Evaluate `pderiv4 0 (christoffel4 h₁) z - pderiv4 0 (christoffel4 h₂) z`
  let ginv := doubleNullInvMat4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
    (fun _ => g22) (fun _ => g23) (fun _ => g33) 0
  have hinv_z : (h₂ z)⁻¹ = ginv := by
    rw [hh₂_z, inv_doubleNullMetric4 hΩ₀ hdet0]
    rfl
  let ΔΓ0 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun σ a b =>
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv σ ρ *
      ((if a = 0 then H b ρ else 0) + (if b = 0 then H a ρ else 0) -
        (if ρ = 0 then H a b else 0))
  have hpΓ_zero : ∀ σ a b : Fin 4,
      pderiv4 0 (fun w => christoffel4 h₁ w σ a b) z -
        pderiv4 0 (fun w => christoffel4 h₂ w σ a b) z = ΔΓ0 σ a b := by
    intro σ a b
    have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => h₁ w p q) z :=
      fun p q => (hca₁ p q).differentiableAt (by norm_num)
    have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => h₂ w p q) z :=
      fun p q => (hca₂ p q).differentiableAt (by norm_num)
    have hu₁ : IsUnit (h₁ z).det := isUnit_iff_ne_zero.mpr (hdet₁ z hz)
    have hu₂ : IsUnit (h₂ z).det := isUnit_iff_ne_zero.mpr (hdet₂ z hz)
    have hpd₁ : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun w => h₁ w p q)) z :=
      fun u p q => (contDiffAt_pderiv4 (n := 1) u (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
    have hpd₂ : ∀ u p q : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun w => h₂ w p q)) z :=
      fun u p q => (contDiffAt_pderiv4 (n := 1) u (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
    have hpinv_eq : ∀ ρ : Fin 4,
        pderiv4 0 (fun w => (h₁ w)⁻¹ σ ρ) z = pderiv4 0 (fun w => (h₂ w)⁻¹ σ ρ) z := by
      intro ρ
      rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ 0 σ ρ, pderiv4_matrix_inv_entry4 hu₂ hd₂ 0 σ ρ]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [h0_eq z hz hz0, h1_eq z hz hz0 0 p q]
    unfold christoffel4
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
          (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) (1 / 2 : ℝ) 0,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
          (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) (1 / 2 : ℝ) 0,
      pderiv4_sum Finset.univ (fun ρ _ =>
        (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
          (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) 0,
      pderiv4_sum Finset.univ (fun ρ _ =>
        (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
          (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) 0,
      ← mul_sub, ← Finset.sum_sub_distrib]
    dsimp only [ΔΓ0]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ)
        (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b)) 0,
      pderiv4_mul (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ)
        (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b)) 0,
      pderiv4_sub ((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)) (hpd₁ ρ a b) 0,
      pderiv4_sub ((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)) (hpd₂ ρ a b) 0,
      pderiv4_add (hpd₁ a b ρ) (hpd₁ b a ρ) 0,
      pderiv4_add (hpd₂ a b ρ) (hpd₂ b a ρ) 0,
      hpinv_eq ρ, h0_eq z hz hz0, hinv_z,
      h1_eq z hz hz0 a b ρ, h1_eq z hz hz0 b a ρ, h1_eq z hz hz0 ρ a b]
    have hd_ab := h2_diff 0 a b ρ
    have hd_ba := h2_diff 0 b a ρ
    have hd_ρ := h2_diff 0 ρ a b
    simp only [true_and] at hd_ab hd_ba hd_ρ
    have hd_comb :
        (pderiv4 0 (pderiv4 a (fun w => h₁ w b ρ)) z +
          pderiv4 0 (pderiv4 b (fun w => h₁ w a ρ)) z -
          pderiv4 0 (pderiv4 ρ (fun w => h₁ w a b)) z) -
        (pderiv4 0 (pderiv4 a (fun w => h₂ w b ρ)) z +
          pderiv4 0 (pderiv4 b (fun w => h₂ w a ρ)) z -
          pderiv4 0 (pderiv4 ρ (fun w => h₂ w a b)) z) =
        (if a = 0 then H b ρ else 0) + (if b = 0 then H a ρ else 0) -
          (if ρ = 0 then H a b else 0) := by linarith
    linarith [congr_arg (fun t => ginv σ ρ * t) hd_comb]
  -- Step 5: Assemble `ricci4 h₁ z μ ν - ricci4 h₂ z μ ν`
  have hric_sub : ricci4 h₁ z μ ν - ricci4 h₂ z μ ν =
      ΔΓ0 0 ν μ - (if ν = 0 then ∑ σ : Fin 4, ΔΓ0 σ σ μ else 0) := by
    unfold ricci4 riemann4
    rw [← Finset.sum_sub_distrib]
    have hquad_eq : ∀ σ : Fin 4,
        (∑ lam : Fin 4,
          (christoffel4 h₁ z σ σ lam * christoffel4 h₁ z lam ν μ -
            christoffel4 h₁ z σ ν lam * christoffel4 h₁ z lam σ μ)) =
        (∑ lam : Fin 4,
          (christoffel4 h₂ z σ σ lam * christoffel4 h₂ z lam ν μ -
            christoffel4 h₂ z σ ν lam * christoffel4 h₂ z lam σ μ)) := fun σ => by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hΓ_on_H z hz hz0 σ σ lam, hΓ_on_H z hz hz0 lam ν μ,
        hΓ_on_H z hz hz0 σ ν lam, hΓ_on_H z hz hz0 lam σ μ]
    have hsum1 : (∑ σ : Fin 4,
          ((pderiv4 σ (fun w => christoffel4 h₁ w σ ν μ) z -
              pderiv4 ν (fun w => christoffel4 h₁ w σ σ μ) z +
            ∑ lam : Fin 4,
              (christoffel4 h₁ z σ σ lam * christoffel4 h₁ z lam ν μ -
                christoffel4 h₁ z σ ν lam * christoffel4 h₁ z lam σ μ)) -
           (pderiv4 σ (fun w => christoffel4 h₂ w σ ν μ) z -
              pderiv4 ν (fun w => christoffel4 h₂ w σ σ μ) z +
            ∑ lam : Fin 4,
              (christoffel4 h₂ z σ σ lam * christoffel4 h₂ z lam ν μ -
                christoffel4 h₂ z σ ν lam * christoffel4 h₂ z lam σ μ)))) =
        (∑ σ : Fin 4,
          (pderiv4 σ (fun w => christoffel4 h₁ w σ ν μ) z -
            pderiv4 σ (fun w => christoffel4 h₂ w σ ν μ) z)) -
        (∑ σ : Fin 4,
          (pderiv4 ν (fun w => christoffel4 h₁ w σ σ μ) z -
            pderiv4 ν (fun w => christoffel4 h₂ w σ σ μ) z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hquad_eq σ]; ring
    rw [hsum1]
    have hfirst : (∑ σ : Fin 4,
        (pderiv4 σ (fun w => christoffel4 h₁ w σ ν μ) z -
          pderiv4 σ (fun w => christoffel4 h₂ w σ ν μ) z)) = ΔΓ0 0 ν μ := by
      rw [Fin.sum_univ_four, hpΓ_zero 0 ν μ,
        hpΓ_tan (c := 1) (by decide) 1 ν μ, hpΓ_tan (c := 2) (by decide) 2 ν μ,
        hpΓ_tan (c := 3) (by decide) 3 ν μ]
      ring
    have hsecond : (∑ σ : Fin 4,
        (pderiv4 ν (fun w => christoffel4 h₁ w σ σ μ) z -
          pderiv4 ν (fun w => christoffel4 h₂ w σ σ μ) z)) =
        (if ν = 0 then ∑ σ : Fin 4, ΔΓ0 σ σ μ else 0) := by
      by_cases hν : ν = 0
      · subst hν
        simp only [↓reduceIte]
        exact Finset.sum_congr rfl fun σ _ => hpΓ_zero σ σ μ
      · simp only [hν, ↓reduceIte]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [hpΓ_tan hν σ σ μ, sub_self]
    rw [hfirst, hsecond]
  rw [hric_sub]
  exact doubleNull_jet_perturbation_eval hΩ₀ H hH_sym μ ν

/-- **Difference Lemma I (Order-`u³` `∂_u` Ricci Perturbation Table along `{u = 0}`)**:
If two `C^3` symmetric metrics `h₁, h₂` on an open set `U` satisfy `MetricJet2EqAt4 h₁ h₂ w` at
every `w ∈ U` with `w 0 = 0`, and `h₂ z = doubleNullMetric4 Ω₀ 0 0 g22 g23 g33 z` at `z ∈ U`
(`z 0 = 0`), then `pderiv4 0 (fun w => ricci4 h₁ w μ ν) z - pderiv4 0 (fun w => ricci4 h₂ w μ ν) z`
depends purely algebraically on
`E p q := pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w p q))) z - pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w p q))) z`,
and in particular **vanishes identically** for all `μ, ν ∈ {1, 2, 3}`! -/
theorem pderiv4_zero_ricci4_sub_of_jet2_eq_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U)
    (hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm)
    (hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (hjet2 : ∀ w ∈ U, w 0 = 0 → MetricJet2EqAt4 h₁ h₂ w)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    {Ω₀ g22 g23 g33 : ℝ} (hΩ₀ : Ω₀ ≠ 0) (hdet0 : g22 * g33 - g23 ^ 2 ≠ 0)
    (hh₂_z : h₂ z = doubleNullMetric4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) z)
    (μ ν : Fin 4) :
    let E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q =>
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w p q))) z -
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w p q))) z
    pderiv4 0 (fun w => ricci4 h₁ w μ ν) z - pderiv4 0 (fun w => ricci4 h₂ w μ ν) z =
      (if μ = 0 ∧ ν = 0 then
        (-E 2 2 * g33 / 2 + E 2 3 * g23 - E 3 3 * g22 / 2) / (g22 * g33 - g23 ^ 2)
       else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then
        -E 1 1 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        -E 1 2 / (4 * Ω₀ ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        -E 1 3 / (4 * Ω₀ ^ 2)
       else 0) := by
  intro E
  have hE_sym : E.IsSymm := by
    ext p q
    simp only [E, Matrix.transpose_apply, Matrix.of_apply]
    have hp₂_1 : pderiv4 0 (pderiv4 0 (fun w => h₁ w q p)) =ᶠ[𝓝 z]
        pderiv4 0 (pderiv4 0 (fun w => h₁ w p q)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hw] with u hu
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hu] with y hy using congr_fun (congr_fun (hsym₁ y hy) p) q
    have hp₂_2 : pderiv4 0 (pderiv4 0 (fun w => h₂ w q p)) =ᶠ[𝓝 z]
        pderiv4 0 (pderiv4 0 (fun w => h₂ w p q)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hw] with u hu
      refine pderiv4_eq_of_eventuallyEq ?_ 0
      filter_upwards [hU.mem_nhds hu] with y hy using congr_fun (congr_fun (hsym₂ y hy) p) q
    rw [pderiv4_eq_of_eventuallyEq hp₂_1 0, pderiv4_eq_of_eventuallyEq hp₂_2 0]
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₂ hdet₂ σ a b
  have hΓ_eq_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b :=
    fun w hw hw0 σ a b => christoffel4_eq_of_jet2_eq (hjet2 w hw hw0) σ a b
  have hpΓ_eq_H : ∀ w ∈ U, w 0 = 0 → ∀ α σ a b : Fin 4,
      pderiv4 α (fun u => christoffel4 h₁ u σ a b) w =
        pderiv4 α (fun u => christoffel4 h₂ u σ a b) w := by
    intro w hw hw0 α σ a b
    exact pderiv4_christoffel4_eq_of_jet2_eq
      (fun p q => ((hc₁ p q).contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))
      (fun p q => ((hc₂ p q).contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))
      (hdet₁ w hw) (hjet2 w hw hw0) α σ a b
  -- Tangential derivatives of `pderiv4 0 christoffel4` agree at `z`, hence `pderiv4 0 (pderiv4 c Γ)` agree for `c ≠ 0`
  have hp2Γ_tan : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 0 (pderiv4 c (fun w => christoffel4 h₁ w σ a b)) z =
        pderiv4 0 (pderiv4 c (fun w => christoffel4 h₂ w σ a b)) z := by
    intro c hc σ a b
    rw [pderiv4_comm 0 c ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)),
      pderiv4_comm 0 c ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz))]
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hpΓ_eq_H w hw hw0 0 σ a b) hz hz0
      ((contDiffAt_pderiv4 (n := 1) 0 ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_pderiv4 (n := 1) 0 ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero) hc
  -- Third partial derivatives `pderiv4 0 (pderiv4 0 (pderiv4 c h))` vanish on `h₁ - h₂` for `c ≠ 0`
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₁ w p q) z :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hz)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₂ w p q) z :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hz)
  have h3_diff : ∀ c p q : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 c (fun w => h₁ w p q))) z -
        pderiv4 0 (pderiv4 0 (pderiv4 c (fun w => h₂ w p q))) z =
      if c = 0 then E p q else 0 := by
    intro c p q
    by_cases hc : c = 0
    · subst hc; simp [E]
    · simp only [hc, ↓reduceIte]
      have hev1 : pderiv4 0 (pderiv4 c (fun w => h₁ w p q)) =ᶠ[𝓝 z]
          pderiv4 c (pderiv4 0 (fun w => h₁ w p q)) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact pderiv4_comm 0 c (((hc₁ p q).contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))
      have hev2 : pderiv4 0 (pderiv4 c (fun w => h₂ w p q)) =ᶠ[𝓝 z]
          pderiv4 c (pderiv4 0 (fun w => h₂ w p q)) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact pderiv4_comm 0 c (((hc₂ p q).contDiffAt (hU.mem_nhds hw)).of_le (by norm_num))
      rw [pderiv4_eq_of_eventuallyEq hev1 0, pderiv4_eq_of_eventuallyEq hev2 0]
      have hp0_1 : ContDiffAt ℝ 2 (pderiv4 0 (fun w => h₁ w p q)) z :=
        contDiffAt_pderiv4 (n := 2) 0 (hca₁ p q) (by norm_num)
      have hp0_2 : ContDiffAt ℝ 2 (pderiv4 0 (fun w => h₂ w p q)) z :=
        contDiffAt_pderiv4 (n := 2) 0 (hca₂ p q) (by norm_num)
      rw [pderiv4_comm 0 c hp0_1, pderiv4_comm 0 c hp0_2]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun w hw hw0 => (hjet2 w hw hw0).2.2 0 0 p q) hz hz0
        ((contDiffAt_pderiv4 (n := 1) 0 hp0_1 (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0 hp0_2 (by norm_num)).differentiableAt one_ne_zero) hc
      linarith
  -- Evaluate `pderiv4 0 (pderiv4 0 christoffel4)` difference at `z`
  let ginv := doubleNullInvMat4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
    (fun _ => g22) (fun _ => g23) (fun _ => g33) 0
  have hinv_z : (h₂ z)⁻¹ = ginv := by
    rw [hh₂_z, inv_doubleNullMetric4 hΩ₀ hdet0]; rfl
  let ΔΓ0 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun σ a b =>
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv σ ρ *
      ((if a = 0 then E b ρ else 0) + (if b = 0 then E a ρ else 0) -
        (if ρ = 0 then E a b else 0))
  have hp2Γ_zero : ∀ σ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w σ a b)) z -
        pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₂ w σ a b)) z = ΔΓ0 σ a b := by
    intro σ a b
    let C₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₁ u b ρ) w + pderiv4 b (fun u => h₁ u a ρ) w -
        pderiv4 ρ (fun u => h₁ u a b) w
    let C₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₂ u b ρ) w + pderiv4 b (fun u => h₂ u a ρ) w -
        pderiv4 ρ (fun u => h₂ u a b) w
    let DC₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 0 (pderiv4 a (fun u => h₁ u b ρ)) w +
        pderiv4 0 (pderiv4 b (fun u => h₁ u a ρ)) w -
        pderiv4 0 (pderiv4 ρ (fun u => h₁ u a b)) w
    let DC₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 0 (pderiv4 a (fun u => h₂ u b ρ)) w +
        pderiv4 0 (pderiv4 b (fun u => h₂ u a ρ)) w -
        pderiv4 0 (pderiv4 ρ (fun u => h₂ u a b)) w
    have hev₁ : pderiv4 0 (fun w => christoffel4 h₁ w σ a b) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ) w * C₁ ρ w + (h₁ w)⁻¹ σ ρ * DC₁ ρ w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hcw : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun u => h₁ u p q) w :=
        fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hw)
      have hdw : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        fun p q => (hcw p q).differentiableAt (by norm_num)
      have huw : IsUnit (h₁ w).det := isUnit_iff_ne_zero.mpr (hdet₁ w hw)
      have dinvw : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ σ ρ) w :=
        fun ρ => differentiableAt_matrix_inv_entry4 hdw huw σ ρ
      have d1w : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) w :=
        fun m p q => (contDiffAt_pderiv4 (n := 1) m (hcw p q) (by norm_num)).differentiableAt one_ne_zero
      unfold christoffel4
      rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b))) (1 / 2 : ℝ) 0]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b))) 0]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b)) 0,
        pderiv4_sub ((d1w a b ρ).fun_add (d1w b a ρ)) (d1w ρ a b) 0,
        pderiv4_add (d1w a b ρ) (d1w b a ρ) 0]
    have hev₂ : pderiv4 0 (fun w => christoffel4 h₂ w σ a b) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ) w * C₂ ρ w + (h₂ w)⁻¹ σ ρ * DC₂ ρ w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hcw : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun u => h₂ u p q) w :=
        fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hw)
      have hdw : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        fun p q => (hcw p q).differentiableAt (by norm_num)
      have huw : IsUnit (h₂ w).det := isUnit_iff_ne_zero.mpr (hdet₂ w hw)
      have dinvw : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ σ ρ) w :=
        fun ρ => differentiableAt_matrix_inv_entry4 hdw huw σ ρ
      have d1w : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) w :=
        fun m p q => (contDiffAt_pderiv4 (n := 1) m (hcw p q) (by norm_num)).differentiableAt one_ne_zero
      unfold christoffel4
      rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b))) (1 / 2 : ℝ) 0]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b))) 0]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a b ρ).fun_add (d1w b a ρ)).fun_sub (d1w ρ a b)) 0,
        pderiv4_sub ((d1w a b ρ).fun_add (d1w b a ρ)) (d1w ρ a b) 0,
        pderiv4_add (d1w a b ρ) (d1w b a ρ) 0]
    have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) z :=
      fun p q => (hca₁ p q).differentiableAt (by norm_num)
    have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) z :=
      fun p q => (hca₂ p q).differentiableAt (by norm_num)
    have hu₁ : IsUnit (h₁ z).det := isUnit_iff_ne_zero.mpr (hdet₁ z hz)
    have hu₂ : IsUnit (h₂ z).det := isUnit_iff_ne_zero.mpr (hdet₂ z hz)
    have dinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ σ ρ) z :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ
    have dinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ σ ρ) z :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ
    have dpinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ)) z :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) 0
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₁ p q).of_le (by norm_num)) (hdet₁ z hz) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have dpinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ)) z :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) 0
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₂ p q).of_le (by norm_num)) (hdet₂ z hz) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have d1_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) z :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
    have d1_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) z :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
    have d2_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 0 (pderiv4 m (fun u => h₁ u p q))) z :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) 0
        (contDiffAt_pderiv4 (n := 2) m (hca₁ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have d2_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 0 (pderiv4 m (fun u => h₂ u p q))) z :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) 0
        (contDiffAt_pderiv4 (n := 2) m (hca₂ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have dC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₁ ρ) z :=
      fun ρ => ((d1_1 a b ρ).fun_add (d1_1 b a ρ)).fun_sub (d1_1 ρ a b)
    have dC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₂ ρ) z :=
      fun ρ => ((d1_2 a b ρ).fun_add (d1_2 b a ρ)).fun_sub (d1_2 ρ a b)
    have dDC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₁ ρ) z :=
      fun ρ => ((d2_1 a b ρ).fun_add (d2_1 b a ρ)).fun_sub (d2_1 ρ a b)
    have dDC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₂ ρ) z :=
      fun ρ => ((d2_2 a b ρ).fun_add (d2_2 b a ρ)).fun_sub (d2_2 ρ a b)
    rw [pderiv4_eq_of_eventuallyEq hev₁ 0, pderiv4_eq_of_eventuallyEq hev₂ 0,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) (1 / 2 : ℝ) 0,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) (1 / 2 : ℝ) 0,
      pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) 0,
      pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) 0,
      ← mul_sub, ← Finset.sum_sub_distrib]
    dsimp only [ΔΓ0]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((dpinv₁ ρ).fun_mul (dC₁ ρ)) ((dinv₁ ρ).fun_mul (dDC₁ ρ)) 0,
      pderiv4_add ((dpinv₂ ρ).fun_mul (dC₂ ρ)) ((dinv₂ ρ).fun_mul (dDC₂ ρ)) 0,
      pderiv4_mul (dpinv₁ ρ) (dC₁ ρ) 0, pderiv4_mul (dpinv₂ ρ) (dC₂ ρ) 0,
      pderiv4_mul (dinv₁ ρ) (dDC₁ ρ) 0, pderiv4_mul (dinv₂ ρ) (dDC₂ ρ) 0]
    have hjz := hjet2 z hz hz0
    have hpinv0 : pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ) z = pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ) z := by
      rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ 0 σ ρ, pderiv4_matrix_inv_entry4 hu₂ hd₂ 0 σ ρ]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hjz.1, hjz.2.1 0 p q]
    have hp2inv0 : pderiv4 0 (pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ)) z =
        pderiv4 0 (pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ)) z := by
      -- Follow directly from differentiating `pderiv4 0 (h⁻¹)` using `MetricJet2EqAt4` at `z`:
      have hevi₁ : pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ) =ᶠ[𝓝 z]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₁ u)⁻¹ σ p * pderiv4 0 (fun y => h₁ y p q) u * (h₁ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₁ u hu))
          (fun p q => (((hc₁ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) 0 σ ρ
      have hevi₂ : pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ) =ᶠ[𝓝 z]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₂ u)⁻¹ σ p * pderiv4 0 (fun y => h₂ y p q) u * (h₂ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hz] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₂ u hu))
          (fun p q => (((hc₂ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) 0 σ ρ
      rw [pderiv4_eq_of_eventuallyEq hevi₁ 0, pderiv4_eq_of_eventuallyEq hevi₂ 0,
        pderiv4_neg, pderiv4_neg]
      congr 1
      have di₁ : ∀ x y : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ x y) z :=
        fun x y => differentiableAt_matrix_inv_entry4 hd₁ hu₁ x y
      have di₂ : ∀ x y : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ x y) z :=
        fun x y => differentiableAt_matrix_inv_entry4 hd₂ hu₂ x y
      rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₁ σ p).fun_mul (d1_1 0 p q)).fun_mul (di₁ q ρ)) 0,
        pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₂ σ p).fun_mul (d1_2 0 p q)).fun_mul (di₂ q ρ)) 0]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pderiv4_sum Finset.univ (fun q _ => ((di₁ σ p).fun_mul (d1_1 0 p q)).fun_mul (di₁ q ρ)) 0,
        pderiv4_sum Finset.univ (fun q _ => ((di₂ σ p).fun_mul (d1_2 0 p q)).fun_mul (di₂ q ρ)) 0]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hpi_a : ∀ x y : Fin 4,
          pderiv4 0 (fun u => (h₁ u)⁻¹ x y) z = pderiv4 0 (fun u => (h₂ u)⁻¹ x y) z := fun x y => by
        rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ 0 x y, pderiv4_matrix_inv_entry4 hu₂ hd₂ 0 x y]
        congr 1
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hjz.1, hjz.2.1 0 r s]
      rw [pderiv4_mul ((di₁ σ p).fun_mul (d1_1 0 p q)) (di₁ q ρ) 0,
        pderiv4_mul ((di₂ σ p).fun_mul (d1_2 0 p q)) (di₂ q ρ) 0,
        pderiv4_mul (di₁ σ p) (d1_1 0 p q) 0, pderiv4_mul (di₂ σ p) (d1_2 0 p q) 0,
        hpi_a σ p, hpi_a q ρ, hjz.1, hjz.2.1 0 p q, hjz.2.2 0 0 p q]
    have hC_eq : C₁ ρ z = C₂ ρ z := by
      dsimp [C₁, C₂]; rw [hjz.2.1 a b ρ, hjz.2.1 b a ρ, hjz.2.1 ρ a b]
    have hDC_eq : DC₁ ρ z = DC₂ ρ z := by
      dsimp [DC₁, DC₂]; rw [hjz.2.2 0 a b ρ, hjz.2.2 0 b a ρ, hjz.2.2 0 ρ a b]
    have hpC_eq : pderiv4 0 (C₁ ρ) z = pderiv4 0 (C₂ ρ) z := by
      dsimp [C₁, C₂]
      rw [pderiv4_sub ((d1_1 a b ρ).fun_add (d1_1 b a ρ)) (d1_1 ρ a b) 0,
        pderiv4_sub ((d1_2 a b ρ).fun_add (d1_2 b a ρ)) (d1_2 ρ a b) 0,
        pderiv4_add (d1_1 a b ρ) (d1_1 b a ρ) 0, pderiv4_add (d1_2 a b ρ) (d1_2 b a ρ) 0,
        hjz.2.2 0 a b ρ, hjz.2.2 0 b a ρ, hjz.2.2 0 ρ a b]
    have hpDC_diff : pderiv4 0 (DC₁ ρ) z - pderiv4 0 (DC₂ ρ) z =
        (if a = 0 then E b ρ else 0) + (if b = 0 then E a ρ else 0) -
          (if ρ = 0 then E a b else 0) := by
      dsimp [DC₁, DC₂]
      rw [pderiv4_sub ((d2_1 a b ρ).fun_add (d2_1 b a ρ)) (d2_1 ρ a b) 0,
        pderiv4_sub ((d2_2 a b ρ).fun_add (d2_2 b a ρ)) (d2_2 ρ a b) 0,
        pderiv4_add (d2_1 a b ρ) (d2_1 b a ρ) 0, pderiv4_add (d2_2 a b ρ) (d2_2 b a ρ) 0]
      have h_a := h3_diff a b ρ
      have h_b := h3_diff b a ρ
      have h_r := h3_diff ρ a b
      linarith
    rw [hp2inv0, hC_eq, hpinv0, hpC_eq, hDC_eq, hjz.1, hinv_z]
    linarith [congr_arg (fun t => ginv σ ρ * t) hpDC_diff]
  -- Assemble `pderiv4 0 (ricci4 h₁) z - pderiv4 0 (ricci4 h₂) z`
  have hdΓ₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hdΓ₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hdpΓ₁ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₁ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  have hdpΓ₂ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₂ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  have hd_ric_sub :
      pderiv4 0 (fun w => ricci4 h₁ w μ ν) z - pderiv4 0 (fun w => ricci4 h₂ w μ ν) z =
        ΔΓ0 0 ν μ - (if ν = 0 then ∑ σ : Fin 4, ΔΓ0 σ σ μ else 0) := by
    unfold ricci4 riemann4
    have dq₁ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ)).fun_sub
          ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)))
    have dq₂ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ)).fun_sub
          ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)))
    rw [pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₁ σ σ ν μ).fun_sub (hdpΓ₁ ν σ σ μ)).fun_add (dq₁ σ))) 0,
      pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₂ σ σ ν μ).fun_sub (hdpΓ₂ ν σ σ μ)).fun_add (dq₂ σ))) 0,
      ← Finset.sum_sub_distrib]
    have hq_eq : ∀ σ : Fin 4,
        pderiv4 0 (fun w => ∑ lam : Fin 4,
          (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z =
        pderiv4 0 (fun w => ∑ lam : Fin 4,
          (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z := fun σ => by
      rw [pderiv4_sum Finset.univ (fun lam _ =>
          (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ)).fun_sub
            ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)))) 0,
        pderiv4_sum Finset.univ (fun lam _ =>
          (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ)).fun_sub
            ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)))) 0]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [pderiv4_sub ((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ))
          ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)) 0,
        pderiv4_sub ((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ))
          ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)) 0,
        pderiv4_mul (hdΓ₁ σ σ lam) (hdΓ₁ lam ν μ) 0,
        pderiv4_mul (hdΓ₂ σ σ lam) (hdΓ₂ lam ν μ) 0,
        pderiv4_mul (hdΓ₁ σ ν lam) (hdΓ₁ lam σ μ) 0,
        pderiv4_mul (hdΓ₂ σ ν lam) (hdΓ₂ lam σ μ) 0,
        hΓ_eq_H z hz hz0 σ σ lam, hΓ_eq_H z hz hz0 lam ν μ,
        hΓ_eq_H z hz hz0 σ ν lam, hΓ_eq_H z hz hz0 lam σ μ,
        hpΓ_eq_H z hz hz0 0 σ σ lam, hpΓ_eq_H z hz hz0 0 lam ν μ,
        hpΓ_eq_H z hz hz0 0 σ ν lam, hpΓ_eq_H z hz hz0 0 lam σ μ]
    have hsum1 : (∑ σ : Fin 4,
          (pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ) w -
              pderiv4 ν (fun u => christoffel4 h₁ u σ σ μ) w +
              ∑ lam : Fin 4,
                (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
                  christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z -
           pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ) w -
              pderiv4 ν (fun u => christoffel4 h₂ u σ σ μ) w +
              ∑ lam : Fin 4,
                (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
                  christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z)) =
        (∑ σ : Fin 4,
          (pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ)) z -
            pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ)) z)) -
        (∑ σ : Fin 4,
          (pderiv4 0 (pderiv4 ν (fun u => christoffel4 h₁ u σ σ μ)) z -
            pderiv4 0 (pderiv4 ν (fun u => christoffel4 h₂ u σ σ μ)) z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderiv4_add ((hdpΓ₁ σ σ ν μ).fun_sub (hdpΓ₁ ν σ σ μ)) (dq₁ σ) 0,
        pderiv4_add ((hdpΓ₂ σ σ ν μ).fun_sub (hdpΓ₂ ν σ σ μ)) (dq₂ σ) 0,
        pderiv4_sub (hdpΓ₁ σ σ ν μ) (hdpΓ₁ ν σ σ μ) 0,
        pderiv4_sub (hdpΓ₂ σ σ ν μ) (hdpΓ₂ ν σ σ μ) 0,
        hq_eq σ]
      ring
    rw [hsum1]
    have hfirst : (∑ σ : Fin 4,
        (pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ)) z -
          pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ)) z)) = ΔΓ0 0 ν μ := by
      rw [Fin.sum_univ_four, hp2Γ_zero 0 ν μ,
        hp2Γ_tan (c := 1) (by decide) 1 ν μ, hp2Γ_tan (c := 2) (by decide) 2 ν μ,
        hp2Γ_tan (c := 3) (by decide) 3 ν μ]
      ring
    have hsecond : (∑ σ : Fin 4,
        (pderiv4 0 (pderiv4 ν (fun u => christoffel4 h₁ u σ σ μ)) z -
          pderiv4 0 (pderiv4 ν (fun u => christoffel4 h₂ u σ σ μ)) z)) =
        (if ν = 0 then ∑ σ : Fin 4, ΔΓ0 σ σ μ else 0) := by
      by_cases hν : ν = 0
      · subst hν
        simp only [↓reduceIte]
        exact Finset.sum_congr rfl fun σ _ => hp2Γ_zero σ σ μ
      · simp only [hν, ↓reduceIte]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [hp2Γ_tan hν σ σ μ, sub_self]
    rw [hfirst, hsecond]
  rw [hd_ric_sub]
  exact doubleNull_jet_perturbation_eval hΩ₀ E hE_sym μ ν

end TruthMines.SubextremalKerrHorizonGluing
