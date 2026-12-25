module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullConstraintSystem
public import TruthMines.BlackHoleUniqueness.TwiceContractedBianchi

/-!
# Double-Null Characteristic Vacuum 3-Jet Solver and Two-Jet Uniqueness

Constructs the finite-regularity (`C^k`) 4D double-null Lorentzian metric `u`-jet completion along
`{u = 0} ∩ cylH4 v_lo v_hi` from tangential sphere data `(Ω₀, g22, g23, g33)` satisfying the
Raychaudhuri equation `Ric_{11}(0) = 0` plus single-sphere initial data at `v = v₀`:

1. **Pointwise `iteratedFDeriv` equivalence with `MetricJet2EqAt4`** (`iteratedFDeriv_eq_of_jet2_eq`,
   `iteratedFDeriv_eq_of_metricJet2EqAt4`).
2. **General `u`-jet perturbation difference formulas along `{u = 0}`**:
   * `ricci4_sub_of_jet1_eq_on_H` (order-`u²` perturbation table for `ricci4`),
   * `pderiv4_zero_ricci4_sub_of_jet2_eq_on_H` (order-`u³` perturbation table for `∂_u ricci4`,
     proving in particular that `∂_u Ric_{AB}|_{u=0}` for `A, B ∈ {2, 3}` depends purely on the
     metric 2-jet along `{u = 0}`).
3. **Stage-by-stage double-null vacuum hierarchy (`Stage 0` through `Stage 8`)**:
   Raychaudhuri (`Ric_{11}`), torsion (`b₁`, exact integrating-factor `v`-integral), incoming
   expansion/shear (`k₁`, `n = 3` zero-loss `solveLinearVODE`), incoming non-affinity (`w₁`,
   `v`-integral), `b₂` (algebraic), `τ₂` (algebraic), tracefree `h₂` (`q₁, q₂`, `n = 2` zero-loss
   `solveLinearVODE`), `w₂` (`v`-integral), `b₃` (algebraic), and `τ₃` (algebraic), yielding all 10
   components of `ricci4 g = 0` and all 40 components of `covDerivRicci4 g = 0` along `{u = 0}`,
   together with 2-jet uniqueness against arbitrary vacuum double-null ends.
-/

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

/-! ### 3. Parameterized 3-Jet Double-Null Metric and Stage-by-Stage Perturbation Identities -/

/-- Tangential background 0-jet data `(Ω₀, g22, g23, g33)` and transverse `u`-jet coefficients
`(b₁, k₁, w₁, b₂, h₂, w₂, b₃, τ₃)` for a 4D double-null metric along `{u = 0}`.
Every field is automatically composed with `projH4` inside `jetDoubleNullMetric4`, so its
`u`-independence is definitional. -/
structure DoubleNullJetData4 where
  Ω₀   : Vec4 → ℝ
  g22  : Vec4 → ℝ
  g23  : Vec4 → ℝ
  g33  : Vec4 → ℝ
  b12  : Vec4 → ℝ := fun _ => 0
  b13  : Vec4 → ℝ := fun _ => 0
  k22  : Vec4 → ℝ := fun _ => 0
  k23  : Vec4 → ℝ := fun _ => 0
  k33  : Vec4 → ℝ := fun _ => 0
  w1   : Vec4 → ℝ := fun _ => 0
  b22  : Vec4 → ℝ := fun _ => 0
  b23  : Vec4 → ℝ := fun _ => 0
  h22  : Vec4 → ℝ := fun _ => 0
  h23  : Vec4 → ℝ := fun _ => 0
  h33  : Vec4 → ℝ := fun _ => 0
  w2   : Vec4 → ℝ := fun _ => 0
  b32  : Vec4 → ℝ := fun _ => 0
  b33  : Vec4 → ℝ := fun _ => 0
  tau3 : Vec4 → ℝ := fun _ => 0

def jetOmega4 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.Ω₀ p * Real.exp (u * J.w1 p + (1 / 2 : ℝ) * u ^ 2 * J.w2 p)

def jetBeta2 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  u * J.b12 p + (1 / 2 : ℝ) * u ^ 2 * J.b22 p + (1 / 6 : ℝ) * u ^ 3 * J.b32 p

def jetBeta3 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  u * J.b13 p + (1 / 2 : ℝ) * u ^ 2 * J.b23 p + (1 / 6 : ℝ) * u ^ 3 * J.b33 p

def jetGamma22 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g22 p + u * J.k22 p + (1 / 2 : ℝ) * u ^ 2 * J.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g22 p

def jetGamma23 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g23 p + u * J.k23 p + (1 / 2 : ℝ) * u ^ 2 * J.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g23 p

def jetGamma33 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g33 p + u * J.k33 p + (1 / 2 : ℝ) * u ^ 2 * J.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g33 p

/-- 4D Lorentzian double-null metric associated to `J : DoubleNullJetData4`. -/
def jetDoubleNullMetric4 (J : DoubleNullJetData4) : Sym2Field4 :=
  doubleNullMetric4 (jetOmega4 J) (jetBeta2 J) (jetBeta3 J)
    (jetGamma22 J) (jetGamma23 J) (jetGamma33 J)

/-- Open 4D neighborhood of `{u = 0} ∩ cylH4 v_lo v_hi` on which the transverse `2 × 2` metric
`jetGamma` remains strictly positive-definite. -/
def jetDoubleNullDomain4 (v_lo v_hi : ℝ) (J : DoubleNullJetData4) : Set Vec4 :=
  {z ∈ cylH4 v_lo v_hi |
    0 < jetGamma22 J z ∧
    0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2}

/-- Bundled `C^r` regularity of all 19 coefficient fields of `J : DoubleNullJetData4` on `cylH4`. -/
structure JetDataContDiffOn4 (r : ℕ) (v_lo v_hi : ℝ) (J : DoubleNullJetData4) : Prop where
  hΩ₀   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.Ω₀ (cylH4 v_lo v_hi)
  hg22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g22 (cylH4 v_lo v_hi)
  hg23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g23 (cylH4 v_lo v_hi)
  hg33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g33 (cylH4 v_lo v_hi)
  hb12  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b12 (cylH4 v_lo v_hi)
  hb13  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b13 (cylH4 v_lo v_hi)
  hk22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k22 (cylH4 v_lo v_hi)
  hk23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k23 (cylH4 v_lo v_hi)
  hk33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k33 (cylH4 v_lo v_hi)
  hw1   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.w1 (cylH4 v_lo v_hi)
  hb22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b22 (cylH4 v_lo v_hi)
  hb23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b23 (cylH4 v_lo v_hi)
  hh22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h22 (cylH4 v_lo v_hi)
  hh23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h23 (cylH4 v_lo v_hi)
  hh33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h33 (cylH4 v_lo v_hi)
  hw2   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.w2 (cylH4 v_lo v_hi)
  hb32  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b32 (cylH4 v_lo v_hi)
  hb33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b33 (cylH4 v_lo v_hi)
  htau3 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.tau3 (cylH4 v_lo v_hi)

lemma JetDataContDiffOn4.of_le {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {v_lo v_hi : ℝ}
    {J : DoubleNullJetData4} (hJ : JetDataContDiffOn4 r₂ v_lo v_hi J) :
    JetDataContDiffOn4 r₁ v_lo v_hi J := by
  have h : ((r₁ : ℕ∞) : WithTop ℕ∞) ≤ ((r₂ : ℕ∞) : WithTop ℕ∞) := by norm_cast
  exact ⟨hJ.hΩ₀.of_le h, hJ.hg22.of_le h, hJ.hg23.of_le h, hJ.hg33.of_le h,
    hJ.hb12.of_le h, hJ.hb13.of_le h, hJ.hk22.of_le h, hJ.hk23.of_le h, hJ.hk33.of_le h,
    hJ.hw1.of_le h, hJ.hb22.of_le h, hJ.hb23.of_le h,
    hJ.hh22.of_le h, hJ.hh23.of_le h, hJ.hh33.of_le h,
    hJ.hw2.of_le h, hJ.hb32.of_le h, hJ.hb33.of_le h, hJ.htau3.of_le h⟩

private lemma contDiffOn_comp_projH4 {r : ℕ} {v_lo v_hi : ℝ} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) f (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => f (projH4 z)) (cylH4 v_lo v_hi) :=
  hf.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz

lemma contDiffOn_jetDoubleNullMetric4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) (μ ν : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => jetDoubleNullMetric4 J z μ ν) (cylH4 v_lo v_hi) := by
  have hu : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z : Vec4 => (z 0 : ℝ)) (cylH4 v_lo v_hi) :=
    contDiffOn_coord4 0 _
  have hΩ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetOmega4 J) (cylH4 v_lo v_hi) := by
    unfold jetOmega4
    exact (contDiffOn_comp_projH4 hJ.hΩ₀).mul
      (((hu.mul (contDiffOn_comp_projH4 hJ.hw1)).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2))).exp)
  have hβ2 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetBeta2 J) (cylH4 v_lo v_hi) := by
    unfold jetBeta2
    exact ((hu.mul (contDiffOn_comp_projH4 hJ.hb12)).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.hb32))
  have hβ3 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetBeta3 J) (cylH4 v_lo v_hi) := by
    unfold jetBeta3
    exact ((hu.mul (contDiffOn_comp_projH4 hJ.hb13)).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.hb33))
  have hγ22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma22 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma22
    exact (((contDiffOn_comp_projH4 hJ.hg22).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg22))
  have hγ23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma23 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma23
    exact (((contDiffOn_comp_projH4 hJ.hg23).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23))
  have hγ33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma33 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma33
    exact (((contDiffOn_comp_projH4 hJ.hg33).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg33))
  exact contDiffOn_doubleNullMetric4 hΩ hβ2 hβ3 hγ22 hγ23 hγ33 μ ν

lemma isOpen_jetDoubleNullDomain4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    IsOpen (jetDoubleNullDomain4 v_lo v_hi J) := by
  have hc22 : ContinuousOn (jetGamma22 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 2 2).continuousOn
  have hc23 : ContinuousOn (jetGamma23 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 2 3).continuousOn
  have hc33 : ContinuousOn (jetGamma33 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 3 3).continuousOn
  have hcdet : ContinuousOn
      (fun z => jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2) (cylH4 v_lo v_hi) :=
    (hc22.mul hc33).sub (hc23.pow 2)
  have h1 : IsOpen {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z} :=
    hc22.isOpen_inter_preimage (isOpen_cylH4 v_lo v_hi) isOpen_Ioi
  have h2 : IsOpen {z ∈ cylH4 v_lo v_hi |
      0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2} :=
    hcdet.isOpen_inter_preimage (isOpen_cylH4 v_lo v_hi) isOpen_Ioi
  have heq : jetDoubleNullDomain4 v_lo v_hi J =
      {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z} ∩
      {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2} := by
    ext z; simp only [jetDoubleNullDomain4, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [heq]
  exact h1.inter h2

lemma mem_jetDoubleNullDomain4_of_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    (hg22 : 0 < J.g22 z) (hdet0 : 0 < J.g22 z * J.g33 z - (J.g23 z) ^ 2) :
    z ∈ jetDoubleNullDomain4 v_lo v_hi J := by
  have hp : projH4 z = z := projH4_eq_self hz0
  refine ⟨hz, ?_, ?_⟩ <;> simp [jetGamma22, jetGamma23, jetGamma33, hz0, hp, hg22, hdet0]

lemma jetDoubleNullMetric4_at_zero (J : DoubleNullJetData4) {z : Vec4} (hz0 : z 0 = 0) :
    jetDoubleNullMetric4 J z =
      doubleNullMetric4 (fun _ => J.Ω₀ z) (fun _ => 0) (fun _ => 0)
        (fun _ => J.g22 z) (fun _ => J.g23 z) (fun _ => J.g33 z) z := by
  have hp : projH4 z = z := projH4_eq_self hz0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4, hz0, hp]

lemma isLorentzian_jetDoubleNullMetric4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hΩ₀ : ∀ z ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ z) :
    IsLorentzianMetric4 (jetDoubleNullMetric4 J) (jetDoubleNullDomain4 v_lo v_hi J) := by
  intro z hz
  have hΩ_pos : 0 < jetOmega4 J z := by
    unfold jetOmega4
    exact mul_pos (hΩ₀ (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _)
  exact isLorentzianMatrix4_doubleNullMetric4 (ne_of_gt hΩ_pos) hz.2.1 hz.2.2

lemma det_jetDoubleNullMetric4_ne_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hΩ₀ : ∀ z ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ z)
    {z : Vec4} (hz : z ∈ jetDoubleNullDomain4 v_lo v_hi J) :
    (jetDoubleNullMetric4 J z).det ≠ 0 := by
  have hΩ_pos : 0 < jetOmega4 J z := by
    unfold jetOmega4
    exact mul_pos (hΩ₀ (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _)
  have hinv := inv_doubleNullMetric4
    (Ω := jetOmega4 J) (β2 := jetBeta2 J) (β3 := jetBeta3 J)
    (γ22 := jetGamma22 J) (γ23 := jetGamma23 J) (γ33 := jetGamma33 J)
    (z := z) (ne_of_gt hΩ_pos) (ne_of_gt hz.2.2)
  change (jetDoubleNullMetric4 J z)⁻¹ = _ at hinv
  intro hdet
  have h0 : (jetDoubleNullMetric4 J z)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _
    (fun hu => (isUnit_iff_ne_zero.mp hu) hdet)
  rw [h0] at hinv
  have h01 := congr_fun (congr_fun hinv 0) 1
  simp only [Matrix.zero_apply, doubleNullInvMat4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue] at h01
  have hpos : 0 < 1 / (2 * jetOmega4 J z ^ 2) := by positivity
  linarith

/-! #### Stage 0: Raychaudhuri identity for `Ric_{11}` of the `u`-independent base metric -/

/-- `u`-independent Stage-0 double-null metric data `(Ω₀, g22, g23, g33)` with all transverse
`u`-jet coefficients equal to zero. -/
def stage0JetData4 (Ω₀ g22 g23 g33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { Ω₀ := Ω₀, g22 := g22, g23 := g23, g33 := g33 }

/-- Shear norm squared `|∂_v m|_m² = tr((m⁻¹ ∂_v m)²)` of a `2 × 2` sphere metric `m`. -/
def sphereMetricVShearSq4 (m22 m23 m33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let detm := m22 z * m33 z - (m23 z) ^ 2
  let dm22 := pderiv4 1 m22 z
  let dm23 := pderiv4 1 m23 z
  let dm33 := pderiv4 1 m33 z
  let A22 := (m33 z * dm22 - m23 z * dm23) / detm
  let A23 := (m33 z * dm23 - m23 z * dm33) / detm
  let A32 := (-m23 z * dm22 + m22 z * dm23) / detm
  let A33 := (-m23 z * dm23 + m22 z * dm33) / detm
  A22 ^ 2 + 2 * A23 * A32 + A33 ^ 2

/-- **Stage-0 Raychaudhuri Identity**:
For `g = jetDoubleNullMetric4 (stage0JetData4 Ω₀ g22 g23 g33)` with conformal decomposition
`g_{AB} = φ² m_{AB}` satisfying `pderiv4 1 (m22 * m33 - m23²) = 0` on `cylH4 v_lo v_hi`,
`ricci4 g z 1 1` at every `z ∈ cylH4 v_lo v_hi` with `z 0 = 0` equals
`-(2 / φ z) * (∂_v² φ z - (2 ∂_v Ω₀ z / Ω₀ z) ∂_v φ z + (1 / 8) |∂_v m|_m² z * φ z)`. -/
theorem ricci4_stage0_one_one {v_lo v_hi : ℝ}
    {Ω₀ φ m22 m23 m33 : Vec4 → ℝ}
    (hΩ₀_cd : ContDiffOn ℝ 2 Ω₀ (cylH4 v_lo v_hi))
    (hφ_cd : ContDiffOn ℝ 2 φ (cylH4 v_lo v_hi))
    (hm22_cd : ContDiffOn ℝ 2 m22 (cylH4 v_lo v_hi))
    (hm23_cd : ContDiffOn ℝ 2 m23 (cylH4 v_lo v_hi))
    (hm33_cd : ContDiffOn ℝ 2 m33 (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < Ω₀ w)
    (hφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < φ w)
    (hm22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2)
    (hdetm_v : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      m33 w * pderiv4 1 m22 w + m22 w * pderiv4 1 m33 w - 2 * m23 w * pderiv4 1 m23 w = 0)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    let g22 := fun w => (φ w) ^ 2 * m22 w
    let g23 := fun w => (φ w) ^ 2 * m23 w
    let g33 := fun w => (φ w) ^ 2 * m33 w
    let g := jetDoubleNullMetric4 (stage0JetData4 Ω₀ g22 g23 g33)
    ricci4 g z 1 1 =
      -(2 / φ z) *
        (pderiv4 1 (pderiv4 1 φ) z -
          (2 * pderiv4 1 Ω₀ z / Ω₀ z) * pderiv4 1 φ z +
          (1 / 8 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z * φ z) := by
  intro g22 g23 g33 g
  let J0 := stage0JetData4 Ω₀ g22 g23 g33
  have hg22_cd : ContDiffOn ℝ 2 g22 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm22_cd
  have hg23_cd : ContDiffOn ℝ 2 g23 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm23_cd
  have hg33_cd : ContDiffOn ℝ 2 g33 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm33_cd
  -- Notice `g` is defined and nondegenerate on the ENTIRE cylinder `cylH4 v_lo v_hi`!
  have hg_eq : ∀ w : Vec4,
      g w = doubleNullMetric4 (fun u => Ω₀ (projH4 u)) (fun _ => 0) (fun _ => 0)
        (fun u => g22 (projH4 u)) (fun u => g23 (projH4 u)) (fun u => g33 (projH4 u)) w := by
    intro w
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, jetDoubleNullMetric4, stage0JetData4, jetOmega4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4]
  have hopen := isOpen_cylH4 v_lo v_hi
  have hinv_all : ∀ w ∈ cylH4 v_lo v_hi,
      (g w)⁻¹ = doubleNullInvMat4 (fun u => Ω₀ (projH4 u)) (fun _ => 0) (fun _ => 0)
        (fun u => g22 (projH4 u)) (fun u => g23 (projH4 u)) (fun u => g33 (projH4 u)) w := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hΩp : Ω₀ (projH4 w) ≠ 0 := ne_of_gt (hΩ₀_pos _ hp)
    have hdetp : g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 ≠ 0 := by
      have h1 : g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 =
          (φ (projH4 w)) ^ 4 * (m22 (projH4 w) * m33 (projH4 w) - (m23 (projH4 w)) ^ 2) := by
        dsimp [g22, g23, g33]; ring
      rw [h1]
      exact ne_of_gt (mul_pos (pow_pos (hφ_pos _ hp) 4) (hdetm_pos _ hp))
    rw [hg_eq w]
    exact inv_doubleNullMetric4 hΩp hdetp
  -- Evaluate the exact Christoffel symbols of `g` needed for `ricci4 g z 1 1` on `cylH4`:
  have hΓ_11 : ∀ (σ : Fin 4), ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w σ 1 1 =
        if σ = 1 then 2 * pderiv4 1 Ω₀ (projH4 w) / Ω₀ (projH4 w) else 0 := by
    intro σ w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hΩ_d : DifferentiableAt ℝ Ω₀ (projH4 w) :=
      (hΩ₀_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hΩ_c_d : DifferentiableAt ℝ (fun u => Ω₀ (projH4 u)) w :=
      hΩ_d.comp w projH4CLM.differentiableAt
    have hΩp_ne : Ω₀ (projH4 w) ≠ 0 := ne_of_gt (hΩ₀_pos _ hp)
    unfold christoffel4
    rw [hinv_all w hw]
    have hg11_0 : ∀ ρ : Fin 4, pderiv4 ρ (fun u => g u 1 1) w = 0 := fun ρ => by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg12_0 : pderiv4 1 (fun u => g u 1 2) w = 0 := by
      have hfn : (fun u => g u 1 2) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg13_0 : pderiv4 1 (fun u => g u 1 3) w = 0 := by
      have hfn : (fun u => g u 1 3) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg10 : pderiv4 1 (fun u => g u 1 0) w = -4 * Ω₀ (projH4 w) * pderiv4 1 Ω₀ (projH4 w) := by
      have hfn : (fun u => g u 1 0) = fun u => (-2 : ℝ) * (Ω₀ (projH4 u) * Ω₀ (projH4 u)) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]; ring
      rw [hfn, pderiv4_const_mul (hΩ_c_d.fun_mul hΩ_c_d) (-2) 1,
        pderiv4_mul hΩ_c_d hΩ_c_d 1, pderiv4_comp_projH4_ne_zero hΩ_d (by decide)]
      ring
    fin_cases σ <;>
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hg11_0, hg12_0, hg13_0, hg10, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    field_simp [hΩp_ne]; ring
  have hΓ_001 : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 0 0 1 = 0 ∧ christoffel4 g w 0 1 0 = 0 := by
    intro w hw
    have hsym_Γ : christoffel4 g w 0 1 0 = christoffel4 g w 0 0 1 := by
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have h01_eq : (fun u => g u 1 0) = fun u => g u 0 1 := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [h01_eq]; ring
    suffices h0 : christoffel4 g w 0 0 1 = 0 by exact ⟨h0, hsym_Γ.trans h0⟩
    unfold christoffel4
    rw [hinv_all w hw]
    have hp0_11 : pderiv4 0 (fun u => g u 1 1) w = 0 := by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg01_eq : pderiv4 1 (fun u => g u 1 0) w = pderiv4 1 (fun u => g u 0 1) w := by
      have hfn : (fun u => g u 1 0) = fun u => g u 0 1 := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]
    simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, hp0_11, hg01_eq, mul_zero, zero_mul, add_zero, zero_add, sub_self]
  -- Evaluate the `2 × 2` shape operator `χ^A_B = christoffel4 g w A 1 B = christoffel4 g w A B 1`
  let χ22 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (g33 p * pderiv4 1 g22 p - g23 p * pderiv4 1 g23 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ23 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (g33 p * pderiv4 1 g23 p - g23 p * pderiv4 1 g33 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ32 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (-g23 p * pderiv4 1 g22 p + g22 p * pderiv4 1 g23 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ33 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (-g23 p * pderiv4 1 g23 p + g22 p * pderiv4 1 g33 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  have hΓ_AB : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 2 1 2 = χ22 w ∧ christoffel4 g w 2 2 1 = χ22 w ∧
      christoffel4 g w 2 1 3 = χ23 w ∧ christoffel4 g w 2 3 1 = χ23 w ∧
      christoffel4 g w 3 1 2 = χ32 w ∧ christoffel4 g w 3 2 1 = χ32 w ∧
      christoffel4 g w 3 1 3 = χ33 w ∧ christoffel4 g w 3 3 1 = χ33 w := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hd22 : DifferentiableAt ℝ g22 (projH4 w) :=
      (hg22_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hd23 : DifferentiableAt ℝ g23 (projH4 w) :=
      (hg23_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hd33 : DifferentiableAt ℝ g33 (projH4 w) :=
      (hg33_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hg1A : ∀ (m : Fin 4) (A : Fin 4), A = 2 ∨ A = 3 →
        pderiv4 m (fun u => g u 1 A) w = 0 ∧ pderiv4 m (fun u => g u A 1) w = 0 := by
      intro m A hA
      rcases hA with rfl | rfl
      · constructor
        · have hfn : (fun u => g u 1 2) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
        · have hfn : (fun u => g u 2 1) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
      · constructor
        · have hfn : (fun u => g u 1 3) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
        · have hfn : (fun u => g u 3 1) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
    have hp22 : pderiv4 1 (fun u => g u 2 2) w = pderiv4 1 g22 (projH4 w) := by
      have hfn : (fun u => g u 2 2) = fun u => g22 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd22 (by decide)
    have hp23 : pderiv4 1 (fun u => g u 2 3) w = pderiv4 1 g23 (projH4 w) := by
      have hfn : (fun u => g u 2 3) = fun u => g23 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd23 (by decide)
    have hp32 : pderiv4 1 (fun u => g u 3 2) w = pderiv4 1 g23 (projH4 w) := by
      have hfn : (fun u => g u 3 2) = fun u => g23 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd23 (by decide)
    have hp33 : pderiv4 1 (fun u => g u 3 3) w = pderiv4 1 g33 (projH4 w) := by
      have hfn : (fun u => g u 3 3) = fun u => g33 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd33 (by decide)
    set detp := g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 with hdetp_def
    have hdetp : detp ≠ 0 := by
      have h1 : detp =
          (φ (projH4 w)) ^ 4 * (m22 (projH4 w) * m33 (projH4 w) - (m23 (projH4 w)) ^ 2) := by
        dsimp [detp, g22, g23, g33]; ring
      rw [h1]
      exact ne_of_gt (mul_pos (pow_pos (hφ_pos _ hp) 4) (hdetm_pos _ hp))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold christoffel4
      rw [hinv_all w hw]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, (hg1A 2 2 (Or.inl rfl)).1, (hg1A 2 2 (Or.inl rfl)).2,
        (hg1A 3 2 (Or.inl rfl)).1, (hg1A 3 2 (Or.inl rfl)).2,
        (hg1A 2 3 (Or.inr rfl)).1, (hg1A 2 3 (Or.inr rfl)).2,
        (hg1A 3 3 (Or.inr rfl)).1, (hg1A 3 3 (Or.inr rfl)).2,
        hp22, hp23, hp32, hp33,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      dsimp only [χ22, χ23, χ32, χ33]
      rw [← hdetp_def]
      apply sub_eq_zero.mp; field_simp [hdetp]; ring
  -- Also `christoffel4 g w 0 1 A = christoffel4 g w 0 A 1 = 0` for `A ∈ {2, 3}`:
  have hΓ_0A : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 0 1 2 = 0 ∧ christoffel4 g w 0 2 1 = 0 ∧
      christoffel4 g w 0 1 3 = 0 ∧ christoffel4 g w 0 3 1 = 0 := by
    intro w hw
    have hg11_0 : ∀ m : Fin 4, pderiv4 m (fun u => g u 1 1) w = 0 := fun m => by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg12_0 : pderiv4 1 (fun u => g u 1 2) w = 0 ∧ pderiv4 1 (fun u => g u 2 1) w = 0 := by
      constructor
      · have hfn : (fun u => g u 1 2) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g u 2 1) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
    have hg13_0 : pderiv4 1 (fun u => g u 1 3) w = 0 ∧ pderiv4 1 (fun u => g u 3 1) w = 0 := by
      constructor
      · have hfn : (fun u => g u 1 3) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g u 3 1) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold christoffel4
      rw [hinv_all w hw]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, hg11_0, hg12_0.1, hg12_0.2, hg13_0.1, hg13_0.2,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  -- Evaluate `tr(χ) = χ22 w + χ33 w = 2 * pderiv4 1 φ (projH4 w) / φ (projH4 w)` on `cylH4`!
  have hdp_g : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      pderiv4 1 g22 w = 2 * φ w * pderiv4 1 φ w * m22 w + (φ w) ^ 2 * pderiv4 1 m22 w ∧
      pderiv4 1 g23 w = 2 * φ w * pderiv4 1 φ w * m23 w + (φ w) ^ 2 * pderiv4 1 m23 w ∧
      pderiv4 1 g33 w = 2 * φ w * pderiv4 1 φ w * m33 w + (φ w) ^ 2 * pderiv4 1 m33 w := by
    intro w hw _
    have hdφ : DifferentiableAt ℝ φ w :=
      (hφ_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm22 : DifferentiableAt ℝ m22 w :=
      (hm22_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm23 : DifferentiableAt ℝ m23 w :=
      (hm23_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm33 : DifferentiableAt ℝ m33 w :=
      (hm33_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdφ2 : DifferentiableAt ℝ (fun u => (φ u) ^ 2) w := by
      simpa [sq] using hdφ.fun_mul hdφ
    have hφ2 : pderiv4 1 (fun u => (φ u) ^ 2) w = 2 * φ w * pderiv4 1 φ w := by
      have hsq : (fun u => (φ u) ^ 2) = fun u => φ u * φ u := by ext u; ring
      rw [hsq, pderiv4_mul hdφ hdφ 1]; ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g22]; rw [pderiv4_mul hdφ2 hdm22 1, hφ2]
    · dsimp only [g23]; rw [pderiv4_mul hdφ2 hdm23 1, hφ2]
    · dsimp only [g33]; rw [pderiv4_mul hdφ2 hdm33 1, hφ2]
  have htr_χ : ∀ w ∈ cylH4 v_lo v_hi,
      χ22 w + χ33 w = 2 * pderiv4 1 φ (projH4 w) / φ (projH4 w) := by
    intro w hw
    let p := projH4 w
    have hp : p ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hw
    have hp0 : p 0 = 0 := projH4_zero w
    obtain ⟨hd22, hd23, hd33⟩ := hdp_g p hp hp0
    have hφ_ne : φ p ≠ 0 := ne_of_gt (hφ_pos p hp)
    have hdetm_ne : m22 p * m33 p - (m23 p) ^ 2 ≠ 0 := ne_of_gt (hdetm_pos p hp)
    have hdet_g : g22 p * g33 p - (g23 p) ^ 2 = (φ p) ^ 4 * (m22 p * m33 p - (m23 p) ^ 2) := by
      dsimp [g22, g23, g33]; ring
    have hdet_g_ne : 2 * ((φ p) ^ 4 * (m22 p * m33 p - (m23 p) ^ 2)) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 4 hφ_ne) hdetm_ne)
    have hdm_tr := hdetm_v p hp hp0
    change χ22 w + χ33 w = 2 * pderiv4 1 φ p / φ p
    dsimp only [χ22, χ33]
    change (g33 p * pderiv4 1 g22 p - g23 p * pderiv4 1 g23 p) / (2 * (g22 p * g33 p - g23 p ^ 2)) +
      (-g23 p * pderiv4 1 g23 p + g22 p * pderiv4 1 g33 p) / (2 * (g22 p * g33 p - g23 p ^ 2)) =
      2 * pderiv4 1 φ p / φ p
    rw [hdet_g, hd22, hd23, hd33, ← add_div, div_eq_div_iff hdet_g_ne hφ_ne]
    dsimp only [g22, g23, g33]
    linear_combination (φ p) ^ 5 * hdm_tr
  -- Evaluate `χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2` at `z` (`z 0 = 0`):
  have hpz_eq : projH4 z = z := projH4_eq_self hz0
  have hsq_χ : χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2 =
      2 * (pderiv4 1 φ z / φ z) ^ 2 + (1 / 4 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z := by
    obtain ⟨hd22, hd23, hd33⟩ := hdp_g z hz hz0
    have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
    have hm22_ne : m22 z ≠ 0 := ne_of_gt (hm22_pos z hz)
    set detm := m22 z * m33 z - (m23 z) ^ 2 with hdetm_def
    have hdetm_ne : detm ≠ 0 := ne_of_gt (hdetm_pos z hz)
    have hdet_g : g22 z * g33 z - (g23 z) ^ 2 = (φ z) ^ 4 * detm := by
      dsimp [g22, g23, g33, detm]; ring
    have hdm33 : pderiv4 1 m33 z =
        (2 * m23 z * pderiv4 1 m23 z - m33 z * pderiv4 1 m22 z) / m22 z := by
      have htr := hdetm_v z hz hz0
      apply eq_div_of_mul_eq hm22_ne
      linarith
    dsimp only [χ22, χ23, χ32, χ33, sphereMetricVShearSq4]
    rw [hpz_eq, hdet_g, ← hdetm_def, hd22, hd23, hd33]
    dsimp only [g22, g23, g33]
    rw [hdm33]
    apply sub_eq_zero.mp
    field_simp [hφ_ne, hm22_ne, hdetm_ne]
    rw [hdetm_def]
    ring
  -- Now evaluate `ricci4 g z 1 1` cleanly term by term (`σ = 0, 1, 2, 3`):
  unfold ricci4 riemann4
  rw [Fin.sum_univ_four]
  -- `σ = 0` term vanishes:
  have hterm0 : pderiv4 0 (fun w => christoffel4 g w 0 1 1) z -
      pderiv4 1 (fun w => christoffel4 g w 0 0 1) z +
      ∑ lam : Fin 4,
        (christoffel4 g z 0 0 lam * christoffel4 g z lam 1 1 -
          christoffel4 g z 0 1 lam * christoffel4 g z lam 0 1) = 0 := by
    have hev00 : (fun w => christoffel4 g w 0 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simpa using hΓ_11 0 w hw
    have hev01 : (fun w => christoffel4 g w 0 0 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (hΓ_001 w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev00 0, pderiv4_eq_of_eventuallyEq hev01 1,
      pderiv4_const, pderiv4_const, sub_self, zero_add]
    rw [Fin.sum_univ_four,
      hΓ_11 0 z hz, hΓ_11 2 z hz, hΓ_11 3 z hz,
      (hΓ_001 z hz).1, (hΓ_001 z hz).2,
      (hΓ_0A z hz).1, (hΓ_0A z hz).2.2.1]
    simp
  -- `σ = 1` term vanishes (`∂_1 Γ^1_{1 1} - ∂_1 Γ^1_{1 1} + Γ^1_{1 1}^2 - Γ^1_{1 1}^2 = 0`):
  have hterm1 : pderiv4 1 (fun w => christoffel4 g w 1 1 1) z -
      pderiv4 1 (fun w => christoffel4 g w 1 1 1) z +
      ∑ lam : Fin 4,
        (christoffel4 g z 1 1 lam * christoffel4 g z lam 1 1 -
          christoffel4 g z 1 1 lam * christoffel4 g z lam 1 1) = 0 := by
    simp
  -- `pderiv4 2 (Γ^2_{1 1}) z = 0` and `pderiv4 3 (Γ^3_{1 1}) z = 0`:
  have hp2_11 : pderiv4 2 (fun w => christoffel4 g w 2 1 1) z = 0 := by
    have hev : (fun w => christoffel4 g w 2 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simpa using hΓ_11 2 w hw
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
  have hp3_11 : pderiv4 3 (fun w => christoffel4 g w 3 1 1) z = 0 := by
    have hev : (fun w => christoffel4 g w 3 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simpa using hΓ_11 3 w hw
    rw [pderiv4_eq_of_eventuallyEq hev 3, pderiv4_const]
  -- Sum of `pderiv4 1 Γ^2_{2 1} + pderiv4 1 Γ^3_{3 1}` equals `pderiv4 1 (2 ∂_v φ / φ) z`:
  have hJ0_cd : JetDataContDiffOn4 2 v_lo v_hi J0 := by
    refine ⟨hΩ₀_cd, hg22_cd, hg23_cd, hg33_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact contDiffOn_const
  have hU0_open := isOpen_jetDoubleNullDomain4 hJ0_cd
  have hz_U0 : z ∈ jetDoubleNullDomain4 v_lo v_hi J0 := by
    refine mem_jetDoubleNullDomain4_of_zero hz hz0
      (mul_pos (pow_pos (hφ_pos z hz) 2) (hm22_pos z hz)) ?_
    dsimp only [J0, stage0JetData4]
    have h1 : g22 z * g33 z - (g23 z) ^ 2 = (φ z) ^ 4 * (m22 z * m33 z - (m23 z) ^ 2) := by
      dsimp [g22, g23, g33]; ring
    rw [h1]; exact mul_pos (pow_pos (hφ_pos z hz) 4) (hdetm_pos z hz)
  have hd_χ22 : DifferentiableAt ℝ (fun w => christoffel4 g w 2 2 1) z := by
    have hΓ_cd := contDiffOn_christoffel4_nat 1 hU0_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ0_cd a b).mono fun _ hw => hw.1)
      (fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) 2 2 1
    exact (hΓ_cd.contDiffAt (hU0_open.mem_nhds hz_U0)).differentiableAt one_ne_zero
  have hd_χ33 : DifferentiableAt ℝ (fun w => christoffel4 g w 3 3 1) z := by
    have hΓ_cd := contDiffOn_christoffel4_nat 1 hU0_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ0_cd a b).mono fun _ hw => hw.1)
      (fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) 3 3 1
    exact (hΓ_cd.contDiffAt (hU0_open.mem_nhds hz_U0)).differentiableAt one_ne_zero
  have hp1_tr : pderiv4 1 (fun w => christoffel4 g w 2 2 1) z +
      pderiv4 1 (fun w => christoffel4 g w 3 3 1) z =
      2 * pderiv4 1 (pderiv4 1 φ) z / φ z - 2 * (pderiv4 1 φ z / φ z) ^ 2 := by
    rw [← pderiv4_add hd_χ22 hd_χ33 1]
    have hev_tr : (fun w => christoffel4 g w 2 2 1 + christoffel4 g w 3 3 1) =ᶠ[𝓝 z]
        fun w => (fun u => (2 * pderiv4 1 φ u) * (φ u)⁻¹) (projH4 w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [(hΓ_AB w hw).2.1, (hΓ_AB w hw).2.2.2.2.2.2.2, htr_χ w hw, div_eq_mul_inv]
    rw [pderiv4_eq_of_eventuallyEq hev_tr 1]
    have hdφ : DifferentiableAt ℝ φ z :=
      (hφ_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
    have hdpφ : DifferentiableAt ℝ (pderiv4 1 φ) z :=
      (contDiffAt_pderiv4 (n := 1) 1 (hφ_cd.contDiffAt (hopen.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
    have hdp2 : DifferentiableAt ℝ (fun u => 2 * pderiv4 1 φ u) z := hdpφ.const_mul 2
    have hinvφ : DifferentiableAt ℝ (fun u => (φ u)⁻¹) z := hdφ.inv hφ_ne
    have hquot_d : DifferentiableAt ℝ (fun u => (2 * pderiv4 1 φ u) * (φ u)⁻¹) (projH4 z) := by
      rw [hpz_eq]; exact hdp2.fun_mul hinvφ
    rw [pderiv4_comp_projH4_ne_zero hquot_d (by decide), hpz_eq,
      pderiv4_mul hdp2 hinvφ 1,
      pderiv4_const_mul hdpφ 2 1, pderiv4_inv_of_ne hdφ hφ_ne 1]
    field_simp [hφ_ne]; ring
  rw [hterm0, hterm1, zero_add, zero_add, hp2_11, hp3_11]
  simp only [Fin.sum_univ_four,
    hΓ_11 0 z hz, hΓ_11 1 z hz, hΓ_11 2 z hz, hΓ_11 3 z hz,
    (hΓ_0A z hz).2.1, (hΓ_0A z hz).2.2.2,
    (hΓ_AB z hz).1, (hΓ_AB z hz).2.1, (hΓ_AB z hz).2.2.1, (hΓ_AB z hz).2.2.2.1,
    (hΓ_AB z hz).2.2.2.2.1, (hΓ_AB z hz).2.2.2.2.2.1,
    (hΓ_AB z hz).2.2.2.2.2.2.1, (hΓ_AB z hz).2.2.2.2.2.2.2,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  have htr_z : χ22 z + χ33 z = 2 * pderiv4 1 φ z / φ z := by
    simpa [hpz_eq] using htr_χ z hz
  have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
  have hΩ_ne : Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  rw [hpz_eq]
  calc
    (0 - pderiv4 1 (fun z => christoffel4 g z 2 2 1) z +
        (χ22 z * (2 * pderiv4 1 Ω₀ z / Ω₀ z) + (0 - χ22 z * χ22 z) + (0 - χ23 z * χ32 z))) +
      (0 - pderiv4 1 (fun z => christoffel4 g z 3 3 1) z +
        (χ33 z * (2 * pderiv4 1 Ω₀ z / Ω₀ z) + (0 - χ32 z * χ23 z) + (0 - χ33 z * χ33 z)))
      = -(pderiv4 1 (fun w => christoffel4 g w 2 2 1) z +
            pderiv4 1 (fun w => christoffel4 g w 3 3 1) z) +
          (2 * pderiv4 1 Ω₀ z / Ω₀ z) * (χ22 z + χ33 z) -
          (χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2) := by ring
    _ = -(2 / φ z) *
          (pderiv4 1 (pderiv4 1 φ) z -
            (2 * pderiv4 1 Ω₀ z / Ω₀ z) * pderiv4 1 φ z +
            (1 / 8 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z * φ z) := by
          rw [hp1_tr, htr_z, hsq_χ]
          field_simp [hφ_ne, hΩ_ne]
          ring

/-! #### `C³` Twice-Contracted Second Bianchi Identity and Null-Hypersurface Transverse Constraints -/

lemma covDerivRicci4_eq_ricciDerivative (h : Sym2Field4) (x : Vec4) (α μ ν : Fin 4) :
    covDerivRicci4 h x α μ ν =
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h x μ α ν := by
  unfold covDerivRicci4 TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative
  rw [Finset.sum_add_distrib]
  ring

private lemma pderiv4_sub_const_coord4 (α m : Fin 4) (x u : Vec4) :
    pderiv4 m (fun w : Vec4 => w α - x α) u = if α = m then 1 else 0 := by
  have hd : HasFDerivAt (fun w : Vec4 => coordCLM4 α w - x α) (coordCLM4 α) u :=
    (coordCLM4 α).hasFDerivAt.sub_const (x α)
  change fderiv ℝ (fun w : Vec4 => coordCLM4 α w - x α) u (basisVec4 m) = _
  rw [hd.fderiv]
  fin_cases α <;> fin_cases m <;> simp [coordCLM4, basisVec4_apply]

/-- Pointwise agreement of 0-, 1-, 2-, and 3-jets at `x` implies equality of `ricciDerivative`
(and `covDerivRicci4`) at `x` for any `C³` metrics nondegenerate near `x`. -/
private lemma ricciDerivative_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    {x : Vec4} (hx : x ∈ U)
    (h0 : h₁ x = h₂ x)
    (h1 : ∀ a p q : Fin 4, pderiv4 a (fun w => h₁ w p q) x = pderiv4 a (fun w => h₂ w p q) x)
    (h2 : ∀ a b p q : Fin 4,
      pderiv4 a (pderiv4 b (fun w => h₁ w p q)) x =
        pderiv4 a (pderiv4 b (fun w => h₂ w p q)) x)
    (h3 : ∀ a b c p q : Fin 4,
      pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₁ w p q))) x =
        pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₂ w p q))) x)
    (b i k : Fin 4) :
    TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h₁ x b i k =
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h₂ x b i k := by
  have hj2 : MetricJet2EqAt4 h₁ h₂ x := ⟨h0, h1, h2⟩
  have hΓ_eq : ∀ σ p q : Fin 4, christoffel4 h₁ x σ p q = christoffel4 h₂ x σ p q :=
    christoffel4_eq_of_jet2_eq hj2
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₁ w p q) x :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hx)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₂ w p q) x :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hx)
  have hric_eq : ∀ p q : Fin 4, ricci4 h₁ x p q = ricci4 h₂ x p q :=
    ricci4_eq_of_jet2_eq
      (fun r s => (hca₁ r s).of_le (by norm_num))
      (fun r s => (hca₂ r s).of_le (by norm_num))
      (hdet₁ x hx) hj2
  have hpΓ_eq : ∀ α σ p q : Fin 4,
      pderiv4 α (fun w => christoffel4 h₁ w σ p q) x =
        pderiv4 α (fun w => christoffel4 h₂ w σ p q) x :=
    fun α σ p q => pderiv4_christoffel4_eq_of_jet2_eq
      (fun r s => (hca₁ r s).of_le (by norm_num))
      (fun r s => (hca₂ r s).of_le (by norm_num))
      (hdet₁ x hx) hj2 α σ p q
  have hΓ₁_cd : ∀ σ p q : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₁ w σ p q) U :=
    fun σ p q => contDiffOn_christoffel4_nat 2 hU hc₁ hdet₁ σ p q
  have hΓ₂_cd : ∀ σ p q : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w σ p q) U :=
    fun σ p q => contDiffOn_christoffel4_nat 2 hU hc₂ hdet₂ σ p q
  have hp2Γ_eq : ∀ α β σ a c : Fin 4,
      pderiv4 α (pderiv4 β (fun w => christoffel4 h₁ w σ a c)) x =
        pderiv4 α (pderiv4 β (fun w => christoffel4 h₂ w σ a c)) x := by
    intro α β σ a c
    let C₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₁ u c ρ) w + pderiv4 c (fun u => h₁ u a ρ) w -
        pderiv4 ρ (fun u => h₁ u a c) w
    let C₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₂ u c ρ) w + pderiv4 c (fun u => h₂ u a ρ) w -
        pderiv4 ρ (fun u => h₂ u a c) w
    let DC₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 β (pderiv4 a (fun u => h₁ u c ρ)) w +
        pderiv4 β (pderiv4 c (fun u => h₁ u a ρ)) w -
        pderiv4 β (pderiv4 ρ (fun u => h₁ u a c)) w
    let DC₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 β (pderiv4 a (fun u => h₂ u c ρ)) w +
        pderiv4 β (pderiv4 c (fun u => h₂ u a ρ)) w -
        pderiv4 β (pderiv4 ρ (fun u => h₂ u a c)) w
    have hev₁ : pderiv4 β (fun w => christoffel4 h₁ w σ a c) =ᶠ[𝓝 x]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ) w * C₁ ρ w + (h₁ w)⁻¹ σ ρ * DC₁ ρ w) := by
      filter_upwards [hU.mem_nhds hx] with w hw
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
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) (1 / 2 : ℝ) β]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) β]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c)) β,
        pderiv4_sub ((d1w a c ρ).fun_add (d1w c a ρ)) (d1w ρ a c) β,
        pderiv4_add (d1w a c ρ) (d1w c a ρ) β]
    have hev₂ : pderiv4 β (fun w => christoffel4 h₂ w σ a c) =ᶠ[𝓝 x]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ) w * C₂ ρ w + (h₂ w)⁻¹ σ ρ * DC₂ ρ w) := by
      filter_upwards [hU.mem_nhds hx] with w hw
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
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) (1 / 2 : ℝ) β]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) β]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c)) β,
        pderiv4_sub ((d1w a c ρ).fun_add (d1w c a ρ)) (d1w ρ a c) β,
        pderiv4_add (d1w a c ρ) (d1w c a ρ) β]
    have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) x :=
      fun p q => (hca₁ p q).differentiableAt (by norm_num)
    have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) x :=
      fun p q => (hca₂ p q).differentiableAt (by norm_num)
    have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr (hdet₁ x hx)
    have hu₂ : IsUnit (h₂ x).det := isUnit_iff_ne_zero.mpr (hdet₂ x hx)
    have dinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ σ ρ) x :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ
    have dinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ σ ρ) x :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ
    have dpinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ)) x :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₁ p q).of_le (by norm_num)) (hdet₁ x hx) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have dpinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ)) x :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₂ p q).of_le (by norm_num)) (hdet₂ x hx) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have d1_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
    have d1_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
    have d2_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 β (pderiv4 m (fun u => h₁ u p q))) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_pderiv4 (n := 2) m (hca₁ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have d2_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 β (pderiv4 m (fun u => h₂ u p q))) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_pderiv4 (n := 2) m (hca₂ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have dC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₁ ρ) x :=
      fun ρ => ((d1_1 a c ρ).fun_add (d1_1 c a ρ)).fun_sub (d1_1 ρ a c)
    have dC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₂ ρ) x :=
      fun ρ => ((d1_2 a c ρ).fun_add (d1_2 c a ρ)).fun_sub (d1_2 ρ a c)
    have dDC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₁ ρ) x :=
      fun ρ => ((d2_1 a c ρ).fun_add (d2_1 c a ρ)).fun_sub (d2_1 ρ a c)
    have dDC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₂ ρ) x :=
      fun ρ => ((d2_2 a c ρ).fun_add (d2_2 c a ρ)).fun_sub (d2_2 ρ a c)
    rw [pderiv4_eq_of_eventuallyEq hev₁ α, pderiv4_eq_of_eventuallyEq hev₂ α,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) (1 / 2 : ℝ) α,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) (1 / 2 : ℝ) α]
    congr 1
    rw [pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) α,
      pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) α]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((dpinv₁ ρ).fun_mul (dC₁ ρ)) ((dinv₁ ρ).fun_mul (dDC₁ ρ)) α,
      pderiv4_add ((dpinv₂ ρ).fun_mul (dC₂ ρ)) ((dinv₂ ρ).fun_mul (dDC₂ ρ)) α,
      pderiv4_mul (dpinv₁ ρ) (dC₁ ρ) α, pderiv4_mul (dpinv₂ ρ) (dC₂ ρ) α,
      pderiv4_mul (dinv₁ ρ) (dDC₁ ρ) α, pderiv4_mul (dinv₂ ρ) (dDC₂ ρ) α]
    have hpi_eq : ∀ m r s : Fin 4,
        pderiv4 m (fun u => (h₁ u)⁻¹ r s) x = pderiv4 m (fun u => (h₂ u)⁻¹ r s) x := fun m r s => by
      rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ m r s, pderiv4_matrix_inv_entry4 hu₂ hd₂ m r s]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [h0, h1 m p q]
    have hp2i_eq : pderiv4 α (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ)) x =
        pderiv4 α (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ)) x := by
      have hevi₁ : pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ) =ᶠ[𝓝 x]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₁ u)⁻¹ σ p * pderiv4 β (fun y => h₁ y p q) u * (h₁ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hx] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₁ u hu))
          (fun p q => (((hc₁ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) β σ ρ
      have hevi₂ : pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ) =ᶠ[𝓝 x]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₂ u)⁻¹ σ p * pderiv4 β (fun y => h₂ y p q) u * (h₂ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hx] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₂ u hu))
          (fun p q => (((hc₂ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) β σ ρ
      rw [pderiv4_eq_of_eventuallyEq hevi₁ α, pderiv4_eq_of_eventuallyEq hevi₂ α,
        pderiv4_neg, pderiv4_neg]
      congr 1
      have di₁ : ∀ r s : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ r s) x :=
        fun r s => differentiableAt_matrix_inv_entry4 hd₁ hu₁ r s
      have di₂ : ∀ r s : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ r s) x :=
        fun r s => differentiableAt_matrix_inv_entry4 hd₂ hu₂ r s
      rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₁ σ p).fun_mul (d1_1 β p q)).fun_mul (di₁ q ρ)) α,
        pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₂ σ p).fun_mul (d1_2 β p q)).fun_mul (di₂ q ρ)) α]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pderiv4_sum Finset.univ (fun q _ => ((di₁ σ p).fun_mul (d1_1 β p q)).fun_mul (di₁ q ρ)) α,
        pderiv4_sum Finset.univ (fun q _ => ((di₂ σ p).fun_mul (d1_2 β p q)).fun_mul (di₂ q ρ)) α]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv4_mul ((di₁ σ p).fun_mul (d1_1 β p q)) (di₁ q ρ) α,
        pderiv4_mul ((di₂ σ p).fun_mul (d1_2 β p q)) (di₂ q ρ) α,
        pderiv4_mul (di₁ σ p) (d1_1 β p q) α, pderiv4_mul (di₂ σ p) (d1_2 β p q) α,
        hpi_eq α σ p, hpi_eq α q ρ, h0, h1 β p q, h2 α β p q]
    have hC_eq : C₁ ρ x = C₂ ρ x := by
      dsimp [C₁, C₂]; rw [h1 a c ρ, h1 c a ρ, h1 ρ a c]
    have hDC_eq : DC₁ ρ x = DC₂ ρ x := by
      dsimp [DC₁, DC₂]; rw [h2 β a c ρ, h2 β c a ρ, h2 β ρ a c]
    have hpC_eq : pderiv4 α (C₁ ρ) x = pderiv4 α (C₂ ρ) x := by
      dsimp [C₁, C₂]
      rw [pderiv4_sub ((d1_1 a c ρ).fun_add (d1_1 c a ρ)) (d1_1 ρ a c) α,
        pderiv4_sub ((d1_2 a c ρ).fun_add (d1_2 c a ρ)) (d1_2 ρ a c) α,
        pderiv4_add (d1_1 a c ρ) (d1_1 c a ρ) α, pderiv4_add (d1_2 a c ρ) (d1_2 c a ρ) α,
        h2 α a c ρ, h2 α c a ρ, h2 α ρ a c]
    have hpDC_eq : pderiv4 α (DC₁ ρ) x = pderiv4 α (DC₂ ρ) x := by
      dsimp [DC₁, DC₂]
      rw [pderiv4_sub ((d2_1 a c ρ).fun_add (d2_1 c a ρ)) (d2_1 ρ a c) α,
        pderiv4_sub ((d2_2 a c ρ).fun_add (d2_2 c a ρ)) (d2_2 ρ a c) α,
        pderiv4_add (d2_1 a c ρ) (d2_1 c a ρ) α, pderiv4_add (d2_2 a c ρ) (d2_2 c a ρ) α,
        h3 α β a c ρ, h3 α β c a ρ, h3 α β ρ a c]
    rw [hp2i_eq, hC_eq, hpi_eq β σ ρ, hpC_eq, hpi_eq α σ ρ, hDC_eq, h0, hpDC_eq]
  have hdΓ₁ : ∀ σ p q : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ p q) x :=
    fun σ p q => ((hΓ₁_cd σ p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hdΓ₂ : ∀ σ p q : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ p q) x :=
    fun σ p q => ((hΓ₂_cd σ p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hdpΓ₁ : ∀ α σ p q : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₁ w σ p q)) x :=
    fun α σ p q => (contDiffAt_pderiv4 (n := 1) α ((hΓ₁_cd σ p q).contDiffAt (hU.mem_nhds hx))
      (by norm_num)).differentiableAt one_ne_zero
  have hdpΓ₂ : ∀ α σ p q : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₂ w σ p q)) x :=
    fun α σ p q => (contDiffAt_pderiv4 (n := 1) α ((hΓ₂_cd σ p q).contDiffAt (hU.mem_nhds hx))
      (by norm_num)).differentiableAt one_ne_zero
  have hpric_eq : pderiv4 i (fun z => ricci4 h₁ z b k) x =
      pderiv4 i (fun z => ricci4 h₂ z b k) x := by
    unfold ricci4 riemann4
    have dq₁ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam k b -
            christoffel4 h₁ w σ k lam * christoffel4 h₁ w lam σ b)) x := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b)).fun_sub
          ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)))
    have dq₂ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam k b -
            christoffel4 h₂ w σ k lam * christoffel4 h₂ w lam σ b)) x := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b)).fun_sub
          ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)))
    rw [pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₁ σ σ k b).fun_sub (hdpΓ₁ k σ σ b)).fun_add (dq₁ σ))) i,
      pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₂ σ σ k b).fun_sub (hdpΓ₂ k σ σ b)).fun_add (dq₂ σ))) i]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_add ((hdpΓ₁ σ σ k b).fun_sub (hdpΓ₁ k σ σ b)) (dq₁ σ) i,
      pderiv4_add ((hdpΓ₂ σ σ k b).fun_sub (hdpΓ₂ k σ σ b)) (dq₂ σ) i,
      pderiv4_sub (hdpΓ₁ σ σ k b) (hdpΓ₁ k σ σ b) i,
      pderiv4_sub (hdpΓ₂ σ σ k b) (hdpΓ₂ k σ σ b) i,
      hp2Γ_eq i σ σ k b, hp2Γ_eq i k σ σ b,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b)).fun_sub
          ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)))) i,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b)).fun_sub
          ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)))) i]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv4_sub ((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b))
        ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)) i,
      pderiv4_sub ((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b))
        ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)) i,
      pderiv4_mul (hdΓ₁ σ σ lam) (hdΓ₁ lam k b) i,
      pderiv4_mul (hdΓ₂ σ σ lam) (hdΓ₂ lam k b) i,
      pderiv4_mul (hdΓ₁ σ k lam) (hdΓ₁ lam σ b) i,
      pderiv4_mul (hdΓ₂ σ k lam) (hdΓ₂ lam σ b) i,
      hΓ_eq σ σ lam, hΓ_eq lam k b, hΓ_eq σ k lam, hΓ_eq lam σ b,
      hpΓ_eq i σ σ lam, hpΓ_eq i lam k b, hpΓ_eq i σ k lam, hpΓ_eq i lam σ b]
  unfold TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative
  rw [hpric_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hΓ_eq s i b, hΓ_eq s i k, hric_eq s k, hric_eq b s]

/-- **`C³` Twice-Contracted Second Bianchi Identity in Coordinates**:
Transfers `HarmonicGauge.twice_contracted_native` from `C^∞` to `C³` symmetric nondegenerate
metrics at any point `x ∈ O` by osculating `h` at `x` with its symmetric degree-3 Taylor
polynomial `h_poly` (which is `C^∞` everywhere and nondegenerate on an open neighborhood of `x`). -/
theorem twice_contracted_native_c3 {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun z => h z a b) O)
    (sy : ∀ z ∈ O, (h z).IsSymm) (det : ∀ z ∈ O, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ O) (j : Fin 4) :
    2 * (∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x i b j) =
      ∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x j b i := by
  let d : Fin 4 → Vec4 → ℝ := fun α w => w α - x α
  have hd_cd : ∀ (r : WithTop ℕ∞) (α : Fin 4), ContDiff ℝ r (d α) :=
    fun r α => (coordCLM4 α).contDiff.sub contDiff_const
  have hd_diff : ∀ (α : Fin 4) (u : Vec4), DifferentiableAt ℝ (d α) u :=
    fun α u => (hd_cd (1 : ℕ) α).differentiable one_ne_zero u
  let c0 : Fin 4 → Fin 4 → ℝ := fun p q => h x p q
  let c1 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α p q => pderiv4 α (fun w => h w p q) x
  let c2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β p q => pderiv4 α (pderiv4 β (fun w => h w p q)) x
  let c3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β γ p q => pderiv4 α (pderiv4 β (pderiv4 γ (fun w => h w p q))) x
  have hca : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h w p q) x :=
    fun p q => (sm p q).contDiffAt (op.mem_nhds hx)
  -- Symmetry of `c0, c1, c2, c3` in `(p, q)` and in derivative slots `(α, β, γ)`:
  have hc0_pq : ∀ p q : Fin 4, c0 q p = c0 p q :=
    fun p q => congr_fun (congr_fun (sy x hx) p) q
  have h_pq_ev : ∀ p q : Fin 4, (fun w => h w q p) =ᶠ[𝓝 x] fun w => h w p q := fun p q => by
    filter_upwards [op.mem_nhds hx] with w hw using congr_fun (congr_fun (sy w hw) p) q
  have hc1_pq : ∀ α p q : Fin 4, c1 α q p = c1 α p q :=
    fun α p q => pderiv4_eq_of_eventuallyEq (h_pq_ev p q) α
  have hc2_pq : ∀ α β p q : Fin 4, c2 α β q p = c2 α β p q := fun α β p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ β
    filter_upwards [op.mem_nhds hw] with u hu using congr_fun (congr_fun (sy u hu) p) q
  have hc3_pq : ∀ α β γ p q : Fin 4, c3 α β γ q p = c3 α β γ p q := fun α β γ p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ β
    filter_upwards [op.mem_nhds hw] with u hu
    refine pderiv4_eq_of_eventuallyEq ?_ γ
    filter_upwards [op.mem_nhds hu] with y hy using congr_fun (congr_fun (sy y hy) p) q
  have hc2_sym : ∀ α β p q : Fin 4, c2 β α p q = c2 α β p q :=
    fun α β p q => pderiv4_comm β α ((hca p q).of_le (by norm_num))
  have hc3_12 : ∀ α β γ p q : Fin 4, c3 β α γ p q = c3 α β γ p q := fun α β γ p q =>
    pderiv4_comm β α (contDiffAt_pderiv4 (n := 2) γ (hca p q) (by norm_num))
  have hc3_23 : ∀ α β γ p q : Fin 4, c3 α γ β p q = c3 α β γ p q := fun α β γ p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    exact pderiv4_comm γ β (((sm p q).contDiffAt (op.mem_nhds hw)).of_le (by norm_num))
  -- Define the degree-3 Taylor polynomial metric `P`:
  let P : Sym2Field4 := fun w => Matrix.of fun p q =>
    c0 p q + (∑ α : Fin 4, c1 α p q * d α w) +
      (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) +
      (1 / 6 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        c3 α β γ p q * (d α w * d β w * d γ w))
  have hP_sym : ∀ w : Vec4, (P w).IsSymm := fun w => by
    ext p q
    simp only [P, Matrix.transpose_apply, Matrix.of_apply, hc0_pq p q]
    have hs1 : (∑ α : Fin 4, c1 α q p * d α w) = ∑ α : Fin 4, c1 α p q * d α w :=
      Finset.sum_congr rfl fun α _ => by rw [hc1_pq α p q]
    have hs2 : (∑ α : Fin 4, ∑ β : Fin 4, c2 α β q p * (d α w * d β w)) =
        ∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hc2_pq α β p q]
    have hs3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ q p * (d α w * d β w * d γ w)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => by rw [hc3_pq α β γ p q]
    rw [hs1, hs2, hs3]
  have hP_smooth : ∀ p q : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun w => P w p q) := fun p q => by
    simp only [P, Matrix.of_apply]
    refine ((contDiff_const.add (ContDiff.sum fun α _ => contDiff_const.mul (hd_cd _ α))).add
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        contDiff_const.mul ((hd_cd _ α).mul (hd_cd _ β))))).add
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        ContDiff.sum fun γ _ =>
          contDiff_const.mul (((hd_cd _ α).mul (hd_cd _ β)).mul (hd_cd _ γ))))
  -- Evaluate 1st, 2nd, and 3rd partial derivatives of `P` globally on `Vec4`:
  have hp1_P : ∀ (m p q : Fin 4) (u : Vec4),
      pderiv4 m (fun w => P w p q) u =
        c1 m p q + (∑ α : Fin 4, c2 m α p q * d α u) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u)) := by
    intro m p q u
    have hfn : (fun w => P w p q) = fun w =>
        c0 p q + (∑ α : Fin 4, c1 α p q * d α w) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) +
          (1 / 6 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            c3 α β γ p q * (d α w * d β w * d γ w)) := rfl
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c1 α p q * d α w) u :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α u).const_mul _
    have ds2 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul _
    have ds3 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          c3 α β γ p q * (d α w * d β w * d γ w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul _
    rw [hfn,
      pderiv4_add (((differentiableAt_const _).fun_add ds1).fun_add (ds2.const_mul _))
        (ds3.const_mul _) m,
      pderiv4_add ((differentiableAt_const _).fun_add ds1) (ds2.const_mul _) m,
      pderiv4_add (differentiableAt_const _) ds1 m,
      pderiv4_const, zero_add,
      pderiv4_const_mul ds2 (1 / 2 : ℝ) m,
      pderiv4_const_mul ds3 (1 / 6 : ℝ) m,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α u).const_mul (c1 α p q)) m,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c2 α β p q)) m,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
    have ht1 : (∑ α : Fin 4, pderiv4 m (fun w => c1 α p q * d α w) u) = c1 m p q := by
      have hcongr : ∀ α : Fin 4,
          pderiv4 m (fun w => c1 α p q * d α w) u = if α = m then c1 m p q else 0 := fun α => by
        rw [pderiv4_const_mul (hd_diff α u) (c1 α p q) m]
        dsimp [d]
        rw [pderiv4_sub_const_coord4 α m x u]
        split_ifs with hα
        · subst hα; ring
        · ring
      simp [hcongr]
    have ht2 : (1 / 2 : ℝ) *
        (∑ α : Fin 4, pderiv4 m (fun w => ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u) =
        ∑ α : Fin 4, c2 m α p q * d α u := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m (fun w => ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u =
            (if α = m then ∑ β : Fin 4, c2 m β p q * d β u else 0) + c2 α m p q * d α u := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ =>
          ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c2 α β p q)) m]
        have hterm : ∀ β : Fin 4,
            pderiv4 m (fun w => c2 α β p q * (d α w * d β w)) u =
              (if α = m then c2 m β p q * d β u else 0) +
                (if β = m then c2 α m p q * d α u else 0) := fun β => by
          rw [pderiv4_const_mul ((hd_diff α u).fun_mul (hd_diff β u)) (c2 α β p q) m,
            pderiv4_mul (hd_diff α u) (hd_diff β u) m]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m x u, pderiv4_sub_const_coord4 β m x u]
          by_cases hα : α = m <;> by_cases hβ : β = m
          · simp [hα, hβ]; ring
          · simp [hα, hβ]
          · simp [hα, hβ]
          · simp [hα, hβ]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hα : α = m <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hsum_r : (∑ α : Fin 4, c2 α m p q * d α u) = ∑ α : Fin 4, c2 m α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc2_sym m α p q]
      simp [hsum_r]
      ring
    have ht3 : (1 / 6 : ℝ) *
        (∑ α : Fin 4, pderiv4 m
          (fun w => ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w)) u) =
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u)) := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m (fun w => ∑ β : Fin 4, ∑ γ : Fin 4,
            c3 α β γ p q * (d α w * d β w * d γ w)) u =
          (if α = m then ∑ β : Fin 4, ∑ γ : Fin 4, c3 m β γ p q * (d β u * d γ u) else 0) +
            (∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u)) +
            (∑ β : Fin 4, c3 α β m p q * (d α u * d β u)) := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ => DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
        have hinner2 : ∀ β : Fin 4,
            pderiv4 m (fun w => ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w)) u =
            (if α = m then ∑ γ : Fin 4, c3 m β γ p q * (d β u * d γ u) else 0) +
              (if β = m then ∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u) else 0) +
              c3 α β m p q * (d α u * d β u) := by
          intro β
          rw [pderiv4_sum Finset.univ (fun γ _ =>
            (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
          have hterm : ∀ γ : Fin 4,
              pderiv4 m (fun w => c3 α β γ p q * (d α w * d β w * d γ w)) u =
              (if α = m then c3 m β γ p q * (d β u * d γ u) else 0) +
                (if β = m then c3 α m γ p q * (d α u * d γ u) else 0) +
                (if γ = m then c3 α β m p q * (d α u * d β u) else 0) := fun γ => by
            rw [pderiv4_const_mul (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u))
                (c3 α β γ p q) m,
              pderiv4_mul ((hd_diff α u).fun_mul (hd_diff β u)) (hd_diff γ u) m,
              pderiv4_mul (hd_diff α u) (hd_diff β u) m]
            dsimp [d]
            rw [pderiv4_sub_const_coord4 α m x u, pderiv4_sub_const_coord4 β m x u,
              pderiv4_sub_const_coord4 γ m x u]
            by_cases hα : α = m <;> by_cases hβ : β = m <;> by_cases hγ : γ = m <;>
              simp [hα, hβ, hγ] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · by_cases hα : α = m <;> simp [hα]
            · by_cases hβ : β = m <;> simp [hβ]
          · simp
        simp_rw [hinner2, Finset.sum_add_distrib]
        congr 1
        congr 1
        · by_cases hα : α = m <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hs_mid : (∑ α : Fin 4, ∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u)) =
          ∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hc3_12 m α β p q]
      have hs_last : (∑ α : Fin 4, ∑ β : Fin 4, c3 α β m p q * (d α u * d β u)) =
          ∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          rw [hc3_23 α m β p q, hc3_12 m α β p q]
      simp [hs_mid, hs_last]
      ring
    rw [ht1, ht2, ht3]
  have hp2_P : ∀ (m₁ m₂ p q : Fin 4) (u : Vec4),
      pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q)) u =
        c2 m₁ m₂ p q + ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u := by
    intro m₁ m₂ p q u
    have hfn : pderiv4 m₂ (fun w => P w p q) = fun w =>
        c1 m₂ p q + (∑ α : Fin 4, c2 m₂ α p q * d α w) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) := by
      ext w; exact hp1_P m₂ p q w
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c2 m₂ α p q * d α w) u :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α u).const_mul _
    have ds2 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul _
    rw [hfn,
      pderiv4_add ((differentiableAt_const _).fun_add ds1) (ds2.const_mul _) m₁,
      pderiv4_add (differentiableAt_const _) ds1 m₁,
      pderiv4_const, zero_add,
      pderiv4_const_mul ds2 (1 / 2 : ℝ) m₁,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α u).const_mul (c2 m₂ α p q)) m₁,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c3 m₂ α β p q)) m₁]
    have ht1 : (∑ α : Fin 4, pderiv4 m₁ (fun w => c2 m₂ α p q * d α w) u) = c2 m₁ m₂ p q := by
      have hcongr : ∀ α : Fin 4,
          pderiv4 m₁ (fun w => c2 m₂ α p q * d α w) u = if α = m₁ then c2 m₂ m₁ p q else 0 :=
        fun α => by
          rw [pderiv4_const_mul (hd_diff α u) (c2 m₂ α p q) m₁]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m₁ x u]
          split_ifs with hα
          · subst hα; ring
          · ring
      simp [hcongr, hc2_sym m₁ m₂ p q]
    have ht2 : (1 / 2 : ℝ) *
        (∑ α : Fin 4, pderiv4 m₁ (fun w => ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u) =
        ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m₁ (fun w => ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u =
            (if α = m₁ then ∑ β : Fin 4, c3 m₂ m₁ β p q * d β u else 0) +
              c3 m₂ α m₁ p q * d α u := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ =>
          ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c3 m₂ α β p q)) m₁]
        have hterm : ∀ β : Fin 4,
            pderiv4 m₁ (fun w => c3 m₂ α β p q * (d α w * d β w)) u =
              (if α = m₁ then c3 m₂ m₁ β p q * d β u else 0) +
                (if β = m₁ then c3 m₂ α m₁ p q * d α u else 0) := fun β => by
          rw [pderiv4_const_mul ((hd_diff α u).fun_mul (hd_diff β u)) (c3 m₂ α β p q) m₁,
            pderiv4_mul (hd_diff α u) (hd_diff β u) m₁]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m₁ x u, pderiv4_sub_const_coord4 β m₁ x u]
          by_cases hα : α = m₁ <;> by_cases hβ : β = m₁
          · simp [hα, hβ]; ring
          · simp [hα, hβ]
          · simp [hα, hβ]
          · simp [hα, hβ]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hα : α = m₁ <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hs1 : (∑ β : Fin 4, c3 m₂ m₁ β p q * d β u) =
          ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc3_12 m₁ m₂ α p q]
      have hs2 : (∑ α : Fin 4, c3 m₂ α m₁ p q * d α u) =
          ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc3_23 m₂ m₁ α p q, hc3_12 m₁ m₂ α p q]
      simp [hs1, hs2]
      ring
    rw [ht1, ht2]
  have hp3_P : ∀ (m₀ m₁ m₂ p q : Fin 4),
      pderiv4 m₀ (pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q))) x = c3 m₀ m₁ m₂ p q := by
    intro m₀ m₁ m₂ p q
    have hfn : pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q)) = fun w =>
        c2 m₁ m₂ p q + ∑ α : Fin 4, c3 m₁ m₂ α p q * d α w := by
      ext w; exact hp2_P m₁ m₂ p q w
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c3 m₁ m₂ α p q * d α w) x :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α x).const_mul _
    rw [hfn, pderiv4_add (differentiableAt_const _) ds1 m₀, pderiv4_const, zero_add,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α x).const_mul (c3 m₁ m₂ α p q)) m₀]
    have hcongr : ∀ α : Fin 4,
        pderiv4 m₀ (fun w => c3 m₁ m₂ α p q * d α w) x =
          if α = m₀ then c3 m₁ m₂ m₀ p q else 0 := fun α => by
      rw [pderiv4_const_mul (hd_diff α x) (c3 m₁ m₂ α p q) m₀]
      dsimp [d]
      rw [pderiv4_sub_const_coord4 α m₀ x x]
      split_ifs with hα
      · subst hα; ring
      · ring
    simp [hcongr, hc3_23 m₁ m₀ m₂ p q, hc3_12 m₀ m₁ m₂ p q]
  -- Check `P x = h x` and open nondegenerate intersection neighborhood `O' = O ∩ {w | (P w).det ≠ 0}`:
  have hdx : ∀ α : Fin 4, d α x = 0 := fun α => sub_self (x α)
  have hPx : P x = h x := by
    ext p q
    simp [P, c0, hdx]
  have hP_cont : Continuous (fun w : Vec4 => (P w).det) := by
    have hmat_cont : Continuous P :=
      continuous_matrix fun p q => (hP_smooth p q).continuous
    exact hmat_cont.matrix_det
  let O_P : Set Vec4 := {w : Vec4 | (P w).det ≠ 0}
  have hOP_open : IsOpen O_P := isOpen_ne.preimage hP_cont
  have hx_OP : x ∈ O_P := by
    change (P x).det ≠ 0
    rw [hPx]; exact det x hx
  -- Apply `HarmonicGauge.twice_contracted_native` to `P` on `O_P` at `x`:
  have hbianchi_P :=
    TruthMines.BlackHoleUniqueness.HarmonicGauge.twice_contracted_native hOP_open
      (fun a b => (hP_smooth a b).contDiffOn)
      (fun w _ => hP_sym w)
      (fun w hw => hw)
      hx_OP j
  -- Transfer from `P` to `h` on `O ∩ O_P` at `x` using `ricciDerivative_eq_of_jet3_eq`:
  have hO'_open : IsOpen (O ∩ O_P) := op.inter hOP_open
  have hx_O' : x ∈ O ∩ O_P := ⟨hx, hx_OP⟩
  have hdr_eq : ∀ b i k : Fin 4,
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h x b i k =
        TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative P x b i k := by
    intro b i k
    exact ricciDerivative_eq_of_jet3_eq hO'_open
      (fun p q => (sm p q).mono inter_subset_left)
      (fun p q => ((hP_smooth p q).of_le (by simp)).contDiffOn)
      (fun w hw => det w hw.1)
      (fun w hw => hw.2)
      hx_O'
      hPx.symm
      (fun a p q => by simp [hp1_P a p q x, hdx, c1])
      (fun a c p q => by simp [hp2_P a c p q x, hdx, c2])
      (fun a c e p q => (hp3_P a c e p q).symm)
      b i k
  simp_rw [covDerivRicci4_eq_ricciDerivative, hdr_eq, ← hPx]
  exact hbianchi_P

/-- **Null-Hypersurface Transverse Bianchi Constraints**:
If a `C³` symmetric nondegenerate metric `h` on an open set `U` satisfies `ricci4 h w μ ν = 0` at
all points `w ∈ U` with `w 0 = 0`, and `h z = doubleNullMetric4 Ω₀ 0 0 g22 g23 g33 z` at `z ∈ U`
(`z 0 = 0`) with `Ω₀ ≠ 0` and `g22 * g33 - g23² ≠ 0`, then at `z`:
1. `covDerivRicci4 h z α μ ν = (if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0)`,
2. `pderiv4 0 (fun w => ricci4 h w 1 1) z = 0`,
3. `pderiv4 0 (fun w => ricci4 h w 1 2) z = 0` and `pderiv4 0 (fun w => ricci4 h w 1 3) z = 0`,
4. `g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z - 2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z + g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0`. -/
theorem pderiv4_zero_ricci4_bianchi_on_H {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h w p q) U)
    (hsym : ∀ w ∈ U, (h w).IsSymm)
    (hdet : ∀ w ∈ U, (h w).det ≠ 0)
    (hric0 : ∀ w ∈ U, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 h w μ ν = 0)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    {Ω₀ g22 g23 g33 : ℝ} (hΩ₀ : Ω₀ ≠ 0) (hdet0 : g22 * g33 - g23 ^ 2 ≠ 0)
    (hh_z : h z = doubleNullMetric4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) z) :
    (∀ α μ ν : Fin 4,
      covDerivRicci4 h z α μ ν =
        if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0) ∧
    pderiv4 0 (fun w => ricci4 h w 1 1) z = 0 ∧
    pderiv4 0 (fun w => ricci4 h w 1 2) z = 0 ∧
    pderiv4 0 (fun w => ricci4 h w 1 3) z = 0 ∧
    g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
      2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
      g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0 := by
  have hric_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun w => ricci4 h w μ ν) U :=
    fun μ ν => contDiffOn_ricci4_nat 1 hU hc hdet μ ν
  have hcov : ∀ α μ ν : Fin 4,
      covDerivRicci4 h z α μ ν =
        if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0 := by
    intro α μ ν
    unfold covDerivRicci4
    simp only [hric0 z hz hz0, mul_zero, Finset.sum_const_zero, sub_zero]
    by_cases hα : α = 0
    · subst hα; simp
    · simp only [hα, ↓reduceIte]
      have hd : DifferentiableAt ℝ (fun w => ricci4 h w μ ν) z :=
        ((hric_cd μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun w hw hw0 => hric0 w hw hw0 μ ν) hz hz0 hd (differentiableAt_const 0) hα
      rwa [pderiv4_const] at heq
  have hinv_z : (h z)⁻¹ = doubleNullInvMat4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) 0 := by
    rw [hh_z, inv_doubleNullMetric4 hΩ₀ hdet0]; rfl
  have hdR_sym : ∀ μ ν : Fin 4,
      pderiv4 0 (fun w => ricci4 h w ν μ) z = pderiv4 0 (fun w => ricci4 h w μ ν) z := by
    intro μ ν
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ricci4_symm_on hU (fun p q => (hc p q).of_le (by norm_num)) hsym hdet hw ν μ
  have hB0 := twice_contracted_native_c3 hU hc hsym hdet hz 0
  have hB1 := twice_contracted_native_c3 hU hc hsym hdet hz 1
  have hB2 := twice_contracted_native_c3 hU hc hsym hdet hz 2
  have hB3 := twice_contracted_native_c3 hU hc hsym hdet hz 3
  simp only [hcov, hinv_z, Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    at hB0 hB1 hB2 hB3
  rw [hdR_sym 0 1, hdR_sym 2 3] at hB0
  have h11 : pderiv4 0 (fun w => ricci4 h w 1 1) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB1
    field_simp [hΩ₀] at hmul
    linarith
  have h12 : pderiv4 0 (fun w => ricci4 h w 1 2) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB2
    field_simp [hΩ₀] at hmul
    linarith
  have h13 : pderiv4 0 (fun w => ricci4 h w 1 3) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB3
    field_simp [hΩ₀] at hmul
    linarith
  have htr : g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
      2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
      g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0 := by
    have hmul := congr_arg (fun t => (g22 * g33 - g23 ^ 2) * Ω₀ ^ 2 * t) hB0
    field_simp [hΩ₀, hdet0] at hmul
    have hlin : Ω₀ ^ 2 *
        (g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
          2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
          g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero 2 hΩ₀)
  exact ⟨hcov, h11, h12, h13, htr⟩

/-! #### Stage Truncations and Algebraic Higher-Jet Perturbations (Stages 4, 5a, 7, 8) -/

def DoubleNullJetData4.toStage0 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33 }

def DoubleNullJetData4.toStage1 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13 }

def DoubleNullJetData4.toStage2 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33 }

def DoubleNullJetData4.toStage3 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1 }

def DoubleNullJetData4.toStage4 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23 }

def DoubleNullJetData4.toStage5 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23,
    h22 := J.h22, h23 := J.h23, h33 := J.h33 }

def DoubleNullJetData4.toStage6 (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33, b12 := J.b12, b13 := J.b13,
    k22 := J.k22, k23 := J.k23, k33 := J.k33, w1 := J.w1, b22 := J.b22, b23 := J.b23,
    h22 := J.h22, h23 := J.h23, h33 := J.h33, w2 := J.w2 }

lemma JetDataContDiffOn4.toStage0 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage0 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage1 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage1 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage2 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage2 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage3 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage3 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage4 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage5 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage5 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma JetDataContDiffOn4.toStage6 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi J.toStage6 :=
  ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33, hJ.hw1,
    hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33, hJ.hw2,
    contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

private lemma projH4_add_smul_basis0 (w : Vec4) (t : ℝ) :
    projH4 (w + t • basisVec4 0) = projH4 w := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, basisVec4_apply]

private lemma pderiv4_coord0 (m : Fin 4) (u : Vec4) :
    pderiv4 m (fun w : Vec4 => (w 0 : ℝ)) u = if m = 0 then 1 else 0 := by
  have h := pderiv4_sub_const_coord4 0 m 0 u
  simpa [eq_comm] using h

/-- General `u²`-factor vanishing and second `u`-derivative identity along `{u = 0}`. -/
private lemma jet_of_u_sq_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) :
    let g : Vec4 → ℝ := fun w => (w 0) ^ 2 * f w
    (∀ w ∈ U, w 0 = 0 → g w = 0 ∧ ∀ a : Fin 4, pderiv4 a g w = 0) ∧
    (∀ z ∈ U, z 0 = 0 → pderiv4 0 (pderiv4 0 g) z = 2 * f z) := by
  intro g
  have hu_diff : ∀ u : Vec4, DifferentiableAt ℝ (fun w : Vec4 => (w 0 : ℝ)) u :=
    fun u => (coordCLM4 0).differentiableAt
  have hu2_diff : ∀ u : Vec4, DifferentiableAt ℝ (fun w : Vec4 => (w 0 : ℝ) ^ 2) u := fun u => by
    have hsq : (fun w : Vec4 => (w 0 : ℝ) ^ 2) = fun w => (w 0 : ℝ) * (w 0 : ℝ) := by
      ext w; ring
    rw [hsq]; exact (hu_diff u).fun_mul (hu_diff u)
  have hpu2 : ∀ (a : Fin 4) (u : Vec4),
      pderiv4 a (fun w : Vec4 => (w 0 : ℝ) ^ 2) u = if a = 0 then 2 * u 0 else 0 := by
    intro a u
    have hsq : (fun w : Vec4 => (w 0 : ℝ) ^ 2) = fun w => (w 0 : ℝ) * (w 0 : ℝ) := by
      ext w; ring
    rw [hsq, pderiv4_mul (hu_diff u) (hu_diff u) a, pderiv4_coord0 a u]
    by_cases ha : a = 0
    · simp [ha]; ring
    · simp [ha]
  have hpg : ∀ (a : Fin 4), ∀ u ∈ U,
      pderiv4 a g u = (if a = 0 then 2 * u 0 * f u else 0) + (u 0) ^ 2 * pderiv4 a f u := by
    intro a u hu
    have hdf : DifferentiableAt ℝ f u :=
      ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
    dsimp [g]
    rw [pderiv4_mul (hu2_diff u) hdf a, hpu2 a u]
    by_cases ha : a = 0 <;> simp [ha]
  refine ⟨fun w hw hw0 => ⟨by simp [g, hw0], fun a => by simp [hpg a w hw, hw0]⟩, ?_⟩
  intro z hz hz0
  have hev : pderiv4 0 g =ᶠ[𝓝 z] fun u => 2 * (u 0 : ℝ) * f u + (u 0 : ℝ) ^ 2 * pderiv4 0 f u := by
    filter_upwards [hU.mem_nhds hz] with u hu
    simpa using hpg 0 u hu
  rw [pderiv4_eq_of_eventuallyEq hev 0]
  have hdf : DifferentiableAt ℝ f z :=
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
  have hdpf : DifferentiableAt ℝ (pderiv4 0 f) z :=
    (contDiffAt_pderiv4 (n := 1) 0 (hf.contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  have hd2u : DifferentiableAt ℝ (fun u : Vec4 => 2 * (u 0 : ℝ)) z :=
    (hu_diff z).const_mul 2
  rw [pderiv4_add (hd2u.fun_mul hdf) ((hu2_diff z).fun_mul hdpf) 0,
    pderiv4_mul hd2u hdf 0, pderiv4_mul (hu2_diff z) hdpf 0,
    pderiv4_const_mul (hu_diff z) 2 0, pderiv4_coord0 0 z, hpu2 0 z, hz0]
  simp

/-- General `u³`-factor 2-jet vanishing and third `u`-derivative identity along `{u = 0}`. -/
private lemma jet_of_u_cubed_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 3 f U) :
    let g : Vec4 → ℝ := fun w => (w 0) ^ 3 * f w
    (∀ w ∈ U, w 0 = 0 →
      g w = 0 ∧
      (∀ a : Fin 4, pderiv4 a g w = 0) ∧
      (∀ a b : Fin 4, pderiv4 a (pderiv4 b g) w = 0)) ∧
    (∀ z ∈ U, z 0 = 0 → pderiv4 0 (pderiv4 0 (pderiv4 0 g)) z = 6 * f z) := by
  intro g
  have hg_cd : ContDiffOn ℝ 3 g U := ((contDiffOn_coord4 0 U).pow 3).mul hf
  let f1 : Vec4 → ℝ := fun w => (w 0 : ℝ) * f w
  have hf1_cd : ContDiffOn ℝ 2 f1 U :=
    (contDiffOn_coord4 0 U).mul (hf.of_le (by norm_num))
  have hg_eq : g = fun w => (w 0) ^ 2 * f1 w := by ext w; dsimp [g, f1]; ring
  obtain ⟨h01, h20⟩ := jet_of_u_sq_mul hU hf1_cd
  rw [← hg_eq] at h01 h20
  have h2_all : ∀ w ∈ U, w 0 = 0 → ∀ a b : Fin 4, pderiv4 a (pderiv4 b g) w = 0 := by
    intro w hw hw0 a b
    have hgw2 : ContDiffAt ℝ 2 g w := (hg_cd.contDiffAt (hU.mem_nhds hw)).of_le (by norm_num)
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        rw [h20 w hw hw0]; simp [f1, hw0]
      · have hd : DifferentiableAt ℝ (pderiv4 0 g) w :=
          (contDiffAt_pderiv4 (n := 1) 0 hgw2 (by norm_num)).differentiableAt one_ne_zero
        have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun u hu hu0 => (h01 u hu hu0).2 0)
          hw hw0 hd (differentiableAt_const 0) ha
        rwa [pderiv4_const] at heq
    · rw [pderiv4_comm a b hgw2]
      have hd : DifferentiableAt ℝ (pderiv4 a g) w :=
        (contDiffAt_pderiv4 (n := 1) a hgw2 (by norm_num)).differentiableAt one_ne_zero
      have heq := pderiv4_eq_on_H_of_eq_on_H hU (fun u hu hu0 => (h01 u hu hu0).2 a)
        hw hw0 hd (differentiableAt_const 0) hb
      rwa [pderiv4_const] at heq
  refine ⟨fun w hw hw0 => ⟨(h01 w hw hw0).1, (h01 w hw hw0).2, h2_all w hw hw0⟩, ?_⟩
  intro z hz hz0
  let f2 : Vec4 → ℝ := fun w => 3 * f w + (w 0 : ℝ) * pderiv4 0 f w
  have hf2_cd : ContDiffOn ℝ 2 f2 U :=
    (contDiffOn_const.mul (hf.of_le (by norm_num))).add
      ((contDiffOn_coord4 0 U).mul (contDiffOn_pderiv4_of_open 2 0 hU hf))
  have hp0_ev : pderiv4 0 g =ᶠ[𝓝 z] fun w => (w 0) ^ 2 * f2 w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hu_diff : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ)) w :=
      (coordCLM4 0).differentiableAt
    have hu3_diff : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ 3) w := by
      have hcb : (fun u : Vec4 => (u 0 : ℝ) ^ 3) = fun u => (u 0 : ℝ) * ((u 0 : ℝ) * (u 0 : ℝ)) := by
        ext u; ring
      rw [hcb]; exact hu_diff.fun_mul (hu_diff.fun_mul hu_diff)
    have hpu3 : pderiv4 0 (fun u : Vec4 => (u 0 : ℝ) ^ 3) w = 3 * (w 0) ^ 2 := by
      have hcb : (fun u : Vec4 => (u 0 : ℝ) ^ 3) = fun u => (u 0 : ℝ) * ((u 0 : ℝ) * (u 0 : ℝ)) := by
        ext u; ring
      rw [hcb, pderiv4_mul hu_diff (hu_diff.fun_mul hu_diff) 0,
        pderiv4_mul hu_diff hu_diff 0, pderiv4_coord0 0 w]
      simp; ring
    have hdf : DifferentiableAt ℝ f w :=
      ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
    dsimp [g, f2]
    rw [pderiv4_mul hu3_diff hdf 0, hpu3]
    ring
  have hp2_ev : pderiv4 0 (pderiv4 0 g) =ᶠ[𝓝 z] pderiv4 0 (fun w => (w 0) ^ 2 * f2 w) := by
    obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hp0_ev
    filter_upwards [hVo.mem_nhds hzV] with w hw
    exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw) hVeq) 0
  rw [pderiv4_eq_of_eventuallyEq hp2_ev 0, (jet_of_u_sq_mul hU hf2_cd).2 z hz hz0]
  dsimp [f2]
  rw [hz0]; ring

/-- **Chain Step A (`J` vs `J.toStage3` along `{u = 0}`)**:
All `O(u²)` and `O(u³)` coefficients `(b22, b23, h22, h23, h33, w2, b32, b33, tau3)` leave
`Ric_{11}`, `Ric_{1A}`, `Ric_{AB}`, and `Ric_{01}` invariant at `{u = 0}`, while shifting
`Ric_{0A}` algebraically by `(g_{A2} b22 + g_{A3} b23) / (4 Ω₀²)` (Stage 4) and `Ric_{00}`
algebraically by `(-h22 * g33 / 2 + h23 * g23 - h33 * g22 / 2) / (g22 * g33 - g23²)` (Stage 5a). -/
theorem ricci4_jet_sub_toStage3 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    ricci4 (jetDoubleNullMetric4 J) z μ ν -
      ricci4 (jetDoubleNullMetric4 J.toStage3) z μ ν =
      (if μ = 0 ∧ ν = 0 then
        (-J.h22 z * J.g33 z / 2 + J.h23 z * J.g23 z - J.h33 z * J.g22 z / 2) /
          (J.g22 z * J.g33 z - (J.g23 z) ^ 2)
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        (J.g22 z * J.b22 z + J.g23 z * J.b23 z) / (4 * (J.Ω₀ z) ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        (J.g23 z * J.b22 z + J.g33 z * J.b23 z) / (4 * (J.Ω₀ z) ^ 2)
       else 0) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage3
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage3)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage3
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos w hw.1).isSymm
  have hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 (J := J.toStage3) hΩ₀_pos w hw.2).isSymm
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage3) hΩ₀_pos hw.2
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J hw0, jetDoubleNullMetric4_at_zero J.toStage3 hw0]
    rfl
  -- Factor `h₁ w p q - h₂ w p q` as `(w 0)² * f_{p q} w` for all `(p, q) ∉ {(0, 1), (1, 0)}`:
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have h_diff_22 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h22 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh22)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg22)))
  have heq_22 : (fun w => h₁ w 2 2 - h₂ w 2 2) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h22 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma22]
    ring
  have h_diff_23 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h23 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg23)))
  have heq_23 : (fun w => h₁ w 2 3 - h₂ w 2 3) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h23 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma23]
    ring
  have h_diff_33 := jet_of_u_sq_mul hopen_cyl
    (f := fun w => (1 / 2 : ℝ) * J.h33 (projH4 w) +
      (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w))
    ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh33)).add
      (((contDiffOn_const.mul (contDiffOn_coord4 0 _)).mul
        (contDiffOn_comp_projH4 hJ.htau3)).mul (contDiffOn_comp_projH4 hJ.hg33)))
  have heq_33 : (fun w => h₁ w 3 3 - h₂ w 3 3) = fun w => (w 0) ^ 2 *
      ((1 / 2 : ℝ) * J.h33 (projH4 w) +
        (1 / 12 : ℝ) * (w 0 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w)) := by
    ext w
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
      DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4, jetGamma33]
    ring
  let f12 : Vec4 → ℝ := fun w =>
    let p := projH4 w; let u : ℝ := w 0;
    -(1 / 2 : ℝ) * (J.g22 p * J.b22 p + J.g23 p * J.b23 p) -
      u * ((1 / 6 : ℝ) * (J.g22 p * J.b32 p + J.g23 p * J.b33 p) +
        (1 / 2 : ℝ) * (J.k22 p * J.b22 p + J.k23 p * J.b23 p) +
        (1 / 2 : ℝ) * (J.h22 p * J.b12 p + J.h23 p * J.b13 p)) -
      u ^ 2 * ((1 / 6 : ℝ) * (J.k22 p * J.b32 p + J.k23 p * J.b33 p) +
        (1 / 4 : ℝ) * (J.h22 p * J.b22 p + J.h23 p * J.b23 p) +
        (1 / 12 : ℝ) * J.tau3 p * (J.g22 p * J.b12 p + J.g23 p * J.b13 p)) -
      u ^ 3 * ((1 / 12 : ℝ) * (J.h22 p * J.b32 p + J.h23 p * J.b33 p) +
        (1 / 24 : ℝ) * J.tau3 p * (J.g22 p * J.b22 p + J.g23 p * J.b23 p)) -
      u ^ 4 * ((1 / 72 : ℝ) * J.tau3 p * (J.g22 p * J.b32 p + J.g23 p * J.b33 p))
  have hf12_cd : ContDiffOn ℝ 2 f12 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    dsimp [f12]
    refine (((((contDiffOn_const.mul
        (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
          ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23)))).sub
      (hu.mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 2).mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 3).mul ((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
      ((hu.pow 4).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
          ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33))))))
  have heq_12 : (fun w => h₁ w 1 2 - h₂ w 1 2) = fun w => (w 0) ^ 2 * f12 w := by
    ext w
    simp [h₁, h₂, f12, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetGamma22, jetGamma23, jetBeta2, jetBeta3]
    ring
  have h_diff_12 := jet_of_u_sq_mul hopen_cyl hf12_cd
  let f13 : Vec4 → ℝ := fun w =>
    let p := projH4 w; let u : ℝ := w 0;
    -(1 / 2 : ℝ) * (J.g23 p * J.b22 p + J.g33 p * J.b23 p) -
      u * ((1 / 6 : ℝ) * (J.g23 p * J.b32 p + J.g33 p * J.b33 p) +
        (1 / 2 : ℝ) * (J.k23 p * J.b22 p + J.k33 p * J.b23 p) +
        (1 / 2 : ℝ) * (J.h23 p * J.b12 p + J.h33 p * J.b13 p)) -
      u ^ 2 * ((1 / 6 : ℝ) * (J.k23 p * J.b32 p + J.k33 p * J.b33 p) +
        (1 / 4 : ℝ) * (J.h23 p * J.b22 p + J.h33 p * J.b23 p) +
        (1 / 12 : ℝ) * J.tau3 p * (J.g23 p * J.b12 p + J.g33 p * J.b13 p)) -
      u ^ 3 * ((1 / 12 : ℝ) * (J.h23 p * J.b32 p + J.h33 p * J.b33 p) +
        (1 / 24 : ℝ) * J.tau3 p * (J.g23 p * J.b22 p + J.g33 p * J.b23 p)) -
      u ^ 4 * ((1 / 72 : ℝ) * J.tau3 p * (J.g23 p * J.b32 p + J.g33 p * J.b33 p))
  have hf13_cd : ContDiffOn ℝ 2 f13 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    dsimp [f13]
    refine (((((contDiffOn_const.mul
        (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
          ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23)))).sub
      (hu.mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 2).mul (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        (contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb23))))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
      ((hu.pow 3).mul ((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
        ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
      ((hu.pow 4).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
          ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33))))))
  have heq_13 : (fun w => h₁ w 1 3 - h₂ w 1 3) = fun w => (w 0) ^ 2 * f13 w := by
    ext w
    simp [h₁, h₂, f13, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetGamma23, jetGamma33, jetBeta2, jetBeta3]
    ring
  have h_diff_13 := jet_of_u_sq_mul hopen_cyl hf13_cd
  -- And for `(1, 1)`: write `β_J = u * B2_J`, `β_{J3} = u * B2_{J3}` so `h₁ 1 1 - h₂ 1 1 = u² * f11`
  -- with `f11 = 0` on `{u = 0}`!
  let B2 : Vec4 → ℝ := fun w =>
    J.b12 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b22 (projH4 w) +
      (1 / 6 : ℝ) * (w 0 : ℝ) ^ 2 * J.b32 (projH4 w)
  let B3 : Vec4 → ℝ := fun w =>
    J.b13 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b23 (projH4 w) +
      (1 / 6 : ℝ) * (w 0 : ℝ) ^ 2 * J.b33 (projH4 w)
  let f11 : Vec4 → ℝ := fun w =>
    (jetGamma22 J w * (B2 w) ^ 2 + 2 * jetGamma23 J w * B2 w * B3 w + jetGamma33 J w * (B3 w) ^ 2) -
      (jetGamma22 J.toStage3 w * (J.b12 (projH4 w)) ^ 2 +
        2 * jetGamma23 J.toStage3 w * J.b12 (projH4 w) * J.b13 (projH4 w) +
        jetGamma33 J.toStage3 w * (J.b13 (projH4 w)) ^ 2)
  have hf11_cd : ContDiffOn ℝ 2 f11 (cylH4 v_lo v_hi) := by
    have hu := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    have hB2_cd : ContDiffOn ℝ 2 B2 (cylH4 v_lo v_hi) :=
      ((contDiffOn_comp_projH4 hJ.hb12).add
        ((contDiffOn_const.mul hu).mul (contDiffOn_comp_projH4 hJ.hb22))).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb32))
    have hB3_cd : ContDiffOn ℝ 2 B3 (cylH4 v_lo v_hi) :=
      ((contDiffOn_comp_projH4 hJ.hb13).add
        ((contDiffOn_const.mul hu).mul (contDiffOn_comp_projH4 hJ.hb23))).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb33))
    have hg22_1 := contDiffOn_jetDoubleNullMetric4 hJ 2 2
    have hg23_1 := contDiffOn_jetDoubleNullMetric4 hJ 2 3
    have hg33_1 := contDiffOn_jetDoubleNullMetric4 hJ 3 3
    have hg22_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 2 2
    have hg23_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 2 3
    have hg33_2 := contDiffOn_jetDoubleNullMetric4 hJ.toStage3 3 3
    change ContDiffOn ℝ 2
      (fun w => (h₁ w 2 2 * (B2 w) ^ 2 + 2 * h₁ w 2 3 * B2 w * B3 w + h₁ w 3 3 * (B3 w) ^ 2) -
        (h₂ w 2 2 * (J.b12 (projH4 w)) ^ 2 +
          2 * h₂ w 2 3 * J.b12 (projH4 w) * J.b13 (projH4 w) +
          h₂ w 3 3 * (J.b13 (projH4 w)) ^ 2)) (cylH4 v_lo v_hi)
    exact (((hg22_1.mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul hg23_1).mul hB2_cd).mul hB3_cd)).add
        (hg33_1.mul (hB3_cd.pow 2))).sub
      (((hg22_2.mul ((contDiffOn_comp_projH4 hJ.hb12).pow 2)).add
        (((contDiffOn_const.mul hg23_2).mul (contDiffOn_comp_projH4 hJ.hb12)).mul
          (contDiffOn_comp_projH4 hJ.hb13))).add
        (hg33_2.mul ((contDiffOn_comp_projH4 hJ.hb13).pow 2)))
  have heq_11 : (fun w => h₁ w 1 1 - h₂ w 1 1) = fun w => (w 0) ^ 2 * f11 w := by
    ext w
    simp [h₁, h₂, f11, B2, B3, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      doubleNullMetric4, jetBeta2, jetBeta3]
    ring
  have h_diff_11 := jet_of_u_sq_mul hopen_cyl hf11_cd
  -- Verify `h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q, pderiv4 a (h₁ · p q) w = pderiv4 a (h₂ · p q) w`:
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    by_cases ha : a = 0
    · subst ha
      have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      suffices hsub : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w = 0 by
        rw [pderiv4_sub hd1 hd2 0] at hsub; linarith
      have hsym_sub : ∀ r s : Fin 4,
          pderiv4 0 (fun u => h₁ u s r - h₂ u s r) w =
            pderiv4 0 (fun u => h₁ u r s - h₂ u r s) w := fun r s => by
        refine pderiv4_eq_of_eventuallyEq ?_ 0
        filter_upwards [hU_open.mem_nhds hw] with u hu
        rw [(hsym₁ u hu).apply s r, (hsym₂ u hu).apply s r]
      have h01_sub : pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1) w = 0 := by
        have hp_w : projH4 w = w := projH4_eq_self hw0
        have hline : (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) =
            fun t : ℝ => -2 * (J.Ω₀ w) ^ 2 *
              (Real.exp (2 * t * J.w1 w + t ^ 2 * J.w2 w) - Real.exp (2 * t * J.w1 w)) := by
          have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
            rw [sq, ← Real.exp_add]; ring_nf
          ext t
          simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
            DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
            doubleNullMetric4, jetOmega4, projH4_add_smul_basis0, hp_w, basisVec4_apply, hw0,
            mul_pow, hsq_exp]
          ring_nf
        have hexp1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w + t ^ 2 * J.w2 w))
            (2 * J.w1 w) 0 := by
          have ha1 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w + t ^ 2 * J.w2 w)
              (2 * J.w1 w) 0 := by
            have h_t1 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
            have h_t2 : HasDerivAt (fun t : ℝ => t ^ 2 * J.w2 w) 0 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (J.w2 w)
            simpa using h_t1.fun_add h_t2
          convert ha1.exp using 1
          simp
        have hexp2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w))
            (2 * J.w1 w) 0 := by
          have ha2 : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
          convert ha2.exp using 1
          simp
        have hderiv : HasDerivAt
            (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) 0 0 := by
          rw [hline]
          have hsub_d := (hexp1.sub hexp2).const_mul (-2 * (J.Ω₀ w) ^ 2)
          convert hsub_d using 1
          simp
        have hdiff_01 : DifferentiableAt ℝ (fun u => h₁ u 0 1 - h₂ u 0 1) w :=
          (((hc₁ 0 1).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)).sub
            (((hc₂ 0 1).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        exact pderiv4_eq_of_hasDerivAt hdiff_01 hderiv
      have hw_cyl : w ∈ cylH4 v_lo v_hi := hU_sub hw
      fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h0 : (fun u => h₁ u 0 0 - h₂ u 0 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · exact h01_sub
      · have h0 : (fun u => h₁ u 0 2 - h₂ u 0 2) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · have h0 : (fun u => h₁ u 0 3 - h₂ u 0 3) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 0 1]; exact h01_sub
      · rw [heq_11]; exact (h_diff_11.1 w hw_cyl hw0).2 0
      · rw [heq_12]; exact (h_diff_12.1 w hw_cyl hw0).2 0
      · rw [heq_13]; exact (h_diff_13.1 w hw_cyl hw0).2 0
      · have h0 : (fun u => h₁ u 2 0 - h₂ u 2 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 1 2, heq_12]; exact (h_diff_12.1 w hw_cyl hw0).2 0
      · rw [heq_22]; exact (h_diff_22.1 w hw_cyl hw0).2 0
      · rw [heq_23]; exact (h_diff_23.1 w hw_cyl hw0).2 0
      · have h0 : (fun u => h₁ u 3 0 - h₂ u 3 0) = fun _ => 0 := by
          ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
        rw [h0, pderiv4_const]
      · rw [hsym_sub 1 3, heq_13]; exact (h_diff_13.1 w hw_cyl hw0).2 0
      · rw [hsym_sub 2 3, heq_23]; exact (h_diff_23.1 w hw_cyl hw0).2 0
      · rw [heq_33]; exact (h_diff_33.1 w hw_cyl hw0).2 0
    · exact pderiv4_eq_on_H_of_eq_on_H hU_open
        (fun u hu hu0 => congr_fun (congr_fun (h0_eq u hu hu0) p) q) hw hw0
        (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) ha
  -- Apply `ricci4_sub_of_jet1_eq_on_H` at `z`:
  have htable := ricci4_sub_of_jet1_eq_on_H hU_open hc₁ hc₂ hsym₁ hsym₂ hdet₁ hdet₂
    h0_eq h1_eq hz_U hz0
    (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
    (jetDoubleNullMetric4_at_zero J.toStage3 hz0) μ ν
  dsimp only at htable
  -- Evaluate the 6 relevant entries `H 1 1, H 1 2, H 1 3, H 2 2, H 2 3, H 3 3`:
  have hp_sub : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h₁ w p q)) z -
        pderiv4 0 (pderiv4 0 (fun w => h₂ w p q)) z =
      pderiv4 0 (pderiv4 0 (fun w => h₁ w p q - h₂ w p q)) z := fun p q => by
    have hev : (fun w => pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w) =ᶠ[𝓝 z]
        fun w => pderiv4 0 (fun u => h₁ u p q) w - pderiv4 0 (fun u => h₂ u p q) w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      exact pderiv4_sub
        (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) 0
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hz_U))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hz_U))
          (by norm_num)).differentiableAt one_ne_zero) 0]
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hH11 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 1)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 1)) z = 0 := by
    rw [hp_sub 1 1, heq_11, h_diff_11.2 z hz hz0]
    simp [f11, B2, B3, jetGamma22, jetGamma23, jetGamma33, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
      hz0, hpz]
  have hH12 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 2)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 2)) z = -(J.g22 z * J.b22 z + J.g23 z * J.b23 z) := by
    rw [hp_sub 1 2, heq_12, h_diff_12.2 z hz hz0]
    simp [f12, hz0, hpz]
  have hH13 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 3)) z = -(J.g23 z * J.b22 z + J.g33 z * J.b23 z) := by
    rw [hp_sub 1 3, heq_13, h_diff_13.2 z hz hz0]
    simp [f13, hz0, hpz]
  have hH22 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 2 2)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 2 2)) z = J.h22 z := by
    rw [hp_sub 2 2, heq_22, h_diff_22.2 z hz hz0]
    simp [hz0, hpz]
  have hH23 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 2 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 2 3)) z = J.h23 z := by
    rw [hp_sub 2 3, heq_23, h_diff_23.2 z hz hz0]
    simp [hz0, hpz]
  have hH33 : pderiv4 0 (pderiv4 0 (fun w => h₁ w 3 3)) z -
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 3 3)) z = J.h33 z := by
    rw [hp_sub 3 3, heq_33, h_diff_33.2 z hz hz0]
    simp [hz0, hpz]
  rw [htable]
  simp only [Matrix.of_apply, hH11, hH12, hH13, hH22, hH23, hH33,
    DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
    DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
  have hΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (hΩ₀_pos z hz)))
  by_cases h00 : μ = 0 ∧ ν = 0
  · simp [h00]
  · simp only [h00, ↓reduceIte]
    by_cases h01 : (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)
    · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [h01, ↓reduceIte]
      by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
      · simp only [h02, ↓reduceIte]; ring
      · simp only [h02, ↓reduceIte]
        by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
        · simp only [h03, ↓reduceIte]; ring
        · simp [h03]

/-- **Chain Step B (`J` vs `J.toStage6` for `∂_u ricci4` along `{u = 0}`)**:
The `O(u³)` coefficients `(b32, b33, tau3)` leave `∂_u Ric_{AB}` (`A, B ∈ {2, 3}`), `∂_u Ric_{11}`,
`∂_u Ric_{1A}`, and `∂_u Ric_{01}` completely invariant at `{u = 0}`, while shifting `∂_u Ric_{0A}`
algebraically by `(g_{A2} b32 + g_{A3} b33) / (4 Ω₀²)` (Stage 7) and `∂_u Ric_{00}` algebraically
by `-(1 / 2) * tau3` (Stage 8). -/
theorem pderiv4_zero_ricci4_jet_sub_toStage6 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w μ ν) z =
      (if μ = 0 ∧ ν = 0 then
        -(1 / 2 : ℝ) * J.tau3 z
       else if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
        (J.g22 z * J.b32 z + J.g23 z * J.b33 z) / (4 * (J.Ω₀ z) ^ 2)
       else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        (J.g23 z * J.b32 z + J.g33 z * J.b33 z) / (4 * (J.Ω₀ z) ^ 2)
       else 0) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage6
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage6)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage6
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub
  have hsym₁ : ∀ w ∈ U, (h₁ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 hΩ₀_pos w hw.1).isSymm
  have hsym₂ : ∀ w ∈ U, (h₂ w).IsSymm :=
    fun w hw => (isLorentzian_jetDoubleNullMetric4 (J := J.toStage6) hΩ₀_pos w hw.2).isSymm
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.2
  -- Every entry `h₁ w p q - h₂ w p q` is `(w 0)³ * f_{p q} w` for a `C³` function `f_{p q}` on `cylH4`!
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hu3 := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  let F : Fin 4 → Fin 4 → Vec4 → ℝ := fun p q w =>
    let x := projH4 w; let u := (w 0 : ℝ)
    if (p = 2 ∧ q = 2) then (1 / 12 : ℝ) * J.tau3 x * J.g22 x
    else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then (1 / 12 : ℝ) * J.tau3 x * J.g23 x
    else if (p = 3 ∧ q = 3) then (1 / 12 : ℝ) * J.tau3 x * J.g33 x
    else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then
      -(1 / 6 : ℝ) * (J.g22 x * J.b32 x + J.g23 x * J.b33 x) -
        u * ((1 / 6 : ℝ) * (J.k22 x * J.b32 x + J.k23 x * J.b33 x) +
          (1 / 12 : ℝ) * J.tau3 x * (J.g22 x * J.b12 x + J.g23 x * J.b13 x)) -
        u ^ 2 * ((1 / 12 : ℝ) * (J.h22 x * J.b32 x + J.h23 x * J.b33 x) +
          (1 / 24 : ℝ) * J.tau3 x * (J.g22 x * J.b22 x + J.g23 x * J.b23 x)) -
        u ^ 3 * ((1 / 72 : ℝ) * J.tau3 x * (J.g22 x * J.b32 x + J.g23 x * J.b33 x))
    else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then
      -(1 / 6 : ℝ) * (J.g23 x * J.b32 x + J.g33 x * J.b33 x) -
        u * ((1 / 6 : ℝ) * (J.k23 x * J.b32 x + J.k33 x * J.b33 x) +
          (1 / 12 : ℝ) * J.tau3 x * (J.g23 x * J.b12 x + J.g33 x * J.b13 x)) -
        u ^ 2 * ((1 / 12 : ℝ) * (J.h23 x * J.b32 x + J.h33 x * J.b33 x) +
          (1 / 24 : ℝ) * J.tau3 x * (J.g23 x * J.b22 x + J.g33 x * J.b23 x)) -
        u ^ 3 * ((1 / 72 : ℝ) * J.tau3 x * (J.g23 x * J.b32 x + J.g33 x * J.b33 x))
    else if (p = 1 ∧ q = 1) then
      let B2_6 := J.b12 x + (1 / 2 : ℝ) * u * J.b22 x
      let B3_6 := J.b13 x + (1 / 2 : ℝ) * u * J.b23 x
      u * ((1 / 3 : ℝ) * (jetGamma22 J w * B2_6 * J.b32 x +
            jetGamma23 J w * (B2_6 * J.b33 x + B3_6 * J.b32 x) +
            jetGamma33 J w * B3_6 * J.b33 x) +
          (1 / 36 : ℝ) * u ^ 2 * (jetGamma22 J w * (J.b32 x) ^ 2 +
            2 * jetGamma23 J w * J.b32 x * J.b33 x +
            jetGamma33 J w * (J.b33 x) ^ 2) +
          (1 / 12 : ℝ) * u * J.tau3 x *
            (J.g22 x * B2_6 ^ 2 + 2 * J.g23 x * B2_6 * B3_6 + J.g33 x * B3_6 ^ 2))
    else 0
  have hF_eq : ∀ p q : Fin 4,
      (fun w => h₁ w p q - h₂ w p q) = fun w => (w 0) ^ 3 * F p q w := by
    intro p q
    ext w
    fin_cases p <;> fin_cases q <;>
      simp [h₁, h₂, F, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33] <;>
      ring
  have hF_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (F p q) (cylH4 v_lo v_hi) := by
    intro p q
    have hg22_J := contDiffOn_jetDoubleNullMetric4 hJ 2 2
    have hg23_J := contDiffOn_jetDoubleNullMetric4 hJ 2 3
    have hg33_J := contDiffOn_jetDoubleNullMetric4 hJ 3 3
    change ContDiffOn ℝ 3 (F p q) (cylH4 v_lo v_hi)
    fin_cases p <;> fin_cases q <;>
      dsimp only [F] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        and_self, and_true, true_and, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · have hB26 : ContDiffOn ℝ 3 (fun w => J.b12 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b22 (projH4 w))
          (cylH4 v_lo v_hi) :=
        (contDiffOn_comp_projH4 hJ.hb12).add
          ((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.hb22))
      have hB36 : ContDiffOn ℝ 3 (fun w => J.b13 (projH4 w) + (1 / 2 : ℝ) * (w 0 : ℝ) * J.b23 (projH4 w))
          (cylH4 v_lo v_hi) :=
        (contDiffOn_comp_projH4 hJ.hb13).add
          ((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.hb23))
      exact hu3.mul
        (((contDiffOn_const.mul
            ((((hg22_J.mul hB26).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              (hg23_J.mul ((hB26.mul (contDiffOn_comp_projH4 hJ.hb33)).add
                (hB36.mul (contDiffOn_comp_projH4 hJ.hb32))))).add
              ((hg33_J.mul hB36).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (hu3.pow 2)).mul
            (((hg22_J.mul ((contDiffOn_comp_projH4 hJ.hb32).pow 2)).add
              (((contDiffOn_const.mul hg23_J).mul (contDiffOn_comp_projH4 hJ.hb32)).mul
                (contDiffOn_comp_projH4 hJ.hb33))).add
              (hg33_J.mul ((contDiffOn_comp_projH4 hJ.hb33).pow 2))))).add
          (((contDiffOn_const.mul hu3).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            ((((contDiffOn_comp_projH4 hJ.hg22).mul (hB26.pow 2)).add
              (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hg23)).mul hB26).mul hB36)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (hB36.pow 2)))))
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact contDiffOn_const
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg22)
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23)
    · exact contDiffOn_const
    · exact (((contDiffOn_const.mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))).sub
        (hu3.mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hk23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hk33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))))))).sub
        ((hu3.pow 2).mul ((contDiffOn_const.mul
            (((contDiffOn_comp_projH4 hJ.hh23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
              ((contDiffOn_comp_projH4 hJ.hh33).mul (contDiffOn_comp_projH4 hJ.hb33)))).add
          ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
            (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb22)).add
              ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb23))))))).sub
        ((hu3.pow 3).mul ((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
          (((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb32)).add
            ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb33)))))
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23)
    · exact (contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg33)
  have hjet2 : ∀ w ∈ U, w 0 = 0 → MetricJet2EqAt4 h₁ h₂ w := by
    intro w hw hw0
    have hwc : w ∈ cylH4 v_lo v_hi := hU_sub hw
    refine ⟨?_, ?_, ?_⟩
    · ext p q
      have h0 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).1
      rw [← hF_eq p q] at h0
      exact sub_eq_zero.mp h0
    · intro a p q
      have h1 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).2.1 a
      rw [← hF_eq p q,
        pderiv4_sub (((hc₁ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)) a] at h1
      exact sub_eq_zero.mp h1
    · intro a b p q
      have h2 := ((jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).1 w hwc hw0).2.2 a b
      rw [← hF_eq p q] at h2
      have hev : pderiv4 b (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 b (fun y => h₁ y p q) u - pderiv4 b (fun y => h₂ y p q) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) b
      rw [pderiv4_eq_of_eventuallyEq hev a,
        pderiv4_sub
          ((contDiffAt_pderiv4 (n := 1) b ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw))
            (by norm_num)).differentiableAt one_ne_zero)
          ((contDiffAt_pderiv4 (n := 1) b ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw))
            (by norm_num)).differentiableAt one_ne_zero) a] at h2
      exact sub_eq_zero.mp h2
  have htable := pderiv4_zero_ricci4_sub_of_jet2_eq_on_H hU_open hc₁ hc₂ hsym₁ hsym₂ hdet₁ hdet₂
    hjet2 hz_U hz0
    (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
    (jetDoubleNullMetric4_at_zero J.toStage6 hz0) μ ν
  dsimp only at htable
  have hp3_sub : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w p q))) z -
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w p q))) z = 6 * F p q z := by
    intro p q
    have h3 := (jet_of_u_cubed_mul hopen_cyl (hF_cd p q)).2 z hz hz0
    rw [← hF_eq p q] at h3
    have hev2 : pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) =ᶠ[𝓝 z]
        fun u => pderiv4 0 (pderiv4 0 (fun y => h₁ y p q)) u -
          pderiv4 0 (pderiv4 0 (fun y => h₂ y p q)) u := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hev1 : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 0 (fun y => h₁ y p q) u - pderiv4 0 (fun y => h₂ y p q) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0]
      exact pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero) 0
    rw [pderiv4_eq_of_eventuallyEq hev2 0,
      pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) 0
          (contDiffAt_pderiv4 (n := 2) 0 ((hc₁ p q).contDiffAt (hU_open.mem_nhds hz_U)) (by norm_num))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) 0
          (contDiffAt_pderiv4 (n := 2) 0 ((hc₂ p q).contDiffAt (hU_open.mem_nhds hz_U)) (by norm_num))
          (by norm_num)).differentiableAt one_ne_zero) 0] at h3
    exact h3
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  rw [htable]
  by_cases h00 : μ = 0 ∧ ν = 0
  · rcases h00 with ⟨rfl, rfl⟩
    simp [Matrix.of_apply, hp3_sub, F, hz0, hpz,
      DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
      DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      DoubleNullJetData4.toStage0]
    field_simp [hdet_ne]; ring
  · simp only [Matrix.of_apply, hp3_sub, F, Fin.isValue, Fin.reduceEq,
      and_self, and_true, true_and, and_false, false_and,
      or_self, true_or, or_true, or_false, false_or, ↓reduceIte, hz0, hpz,
      DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
      DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      DoubleNullJetData4.toStage0, h00]
    by_cases h01 : (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)
    · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [h01, ↓reduceIte]
      by_cases h02 : (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)
      · simp only [h02, ↓reduceIte]; ring
      · simp only [h02, ↓reduceIte]
        by_cases h03 : (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)
        · simp only [h03, ↓reduceIte]; ring
        · simp [h03]

/-! #### Unified order-`u` and order-`u²` Christoffel / Ricci difference engines (`ν ≠ 0`) -/

/-- General `u`-factor 0-jet vanishing and first derivative identity along `{u = 0}`. -/
private lemma pderiv4_of_u_mul {f : Vec4 → ℝ} {U : Set Vec4} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    let g : Vec4 → ℝ := fun w => (w 0 : ℝ) * f w
    ∀ w ∈ U, w 0 = 0 →
      g w = 0 ∧ (∀ a : Fin 4, pderiv4 a g w = if a = 0 then f w else 0) := by
  intro g w hw hw0
  refine ⟨by simp [g, hw0], fun a => ?_⟩
  have hu : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ)) w := (coordCLM4 0).differentiableAt
  have hdf : DifferentiableAt ℝ f w :=
    (hf.contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
  dsimp [g]
  rw [pderiv4_mul hu hdf a, pderiv4_coord0 a w, hw0]
  by_cases ha : a = 0 <;> simp [ha]

/-- Pointwise Christoffel difference along `{u = 0}` when `h₁ = h₂` on `{u = 0}`. -/
private lemma christoffel4_sub_on_H_of_jet0_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => h₂ w p q) U)
    (h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w)
    {w : Vec4} (hw : w ∈ U) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    let d0 : Fin 4 → Fin 4 → ℝ := fun p q => pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w
    christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (h₂ w)⁻¹ σ ρ *
        ((if a = 0 then d0 b ρ else 0) + (if b = 0 then d0 a ρ else 0) -
          (if ρ = 0 then d0 a b else 0)) := by
  intro d0
  have hp_diff : ∀ m p q : Fin 4,
      pderiv4 m (fun u => h₁ u p q) w - pderiv4 m (fun u => h₂ u p q) w =
        if m = 0 then d0 p q else 0 := by
    intro m p q
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
      ((hc₁ p q).contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
      ((hc₂ p q).contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, d0]
      rw [pderiv4_sub hd1 hd2 0]
    · simp only [hm, ↓reduceIte]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun u hu hu0 => congr_fun (congr_fun (h0_eq u hu hu0) p) q) hw hw0 hd1 hd2 hm
      linarith
  unfold christoffel4
  rw [h0_eq w hw hw0, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 := hp_diff a b ρ
  have h2 := hp_diff b a ρ
  have h3 := hp_diff ρ a b
  linarith [congr_arg (fun t => (h₂ w)⁻¹ σ ρ * t)
    (show (pderiv4 a (fun u => h₁ u b ρ) w + pderiv4 b (fun u => h₁ u a ρ) w -
        pderiv4 ρ (fun u => h₁ u a b) w) -
      (pderiv4 a (fun u => h₂ u b ρ) w + pderiv4 b (fun u => h₂ u a ρ) w -
        pderiv4 ρ (fun u => h₂ u a b) w) =
      (if a = 0 then d0 b ρ else 0) + (if b = 0 then d0 a ρ else 0) -
        (if ρ = 0 then d0 a b else 0) by linarith)]

/-- Master order-`u` Ricci difference decomposition at `z ∈ U` (`z 0 = 0`) for any `ν ≠ 0` in terms
of `ΔΓ0` on `{u = 0}` and the single transverse derivative
`pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ) z`. -/
private lemma ricci4_sub_of_deltaGamma_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    {ΔΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = ΔΓ0 w σ a b)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => ΔΓ0 w σ a b) z)
    (μ : Fin 4) {ν : Fin 4} (hν : ν ≠ 0) :
    ricci4 h₁ z μ ν - ricci4 h₂ z μ ν =
      pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z +
      ((pderiv4 1 (fun w => ΔΓ0 w 1 ν μ) z +
          pderiv4 2 (fun w => ΔΓ0 w 2 ν μ) z +
          pderiv4 3 (fun w => ΔΓ0 w 3 ν μ) z) -
        ∑ σ : Fin 4, pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z) +
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((ΔΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * ΔΓ0 z lam ν μ +
            ΔΓ0 z σ σ lam * ΔΓ0 z lam ν μ) -
         (ΔΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * ΔΓ0 z lam σ μ +
            ΔΓ0 z σ ν lam * ΔΓ0 z lam σ μ)) := by
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 1 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 1 hU hc₂ hdet₂ σ a b
  have hdΓ₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => ((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdΓ₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => ((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have htan : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 c (fun w => christoffel4 h₁ w σ a b) z -
        pderiv4 c (fun w => christoffel4 h₂ w σ a b) z =
      pderiv4 c (fun w => ΔΓ0 w σ a b) z := by
    intro c hc σ a b
    rw [← pderiv4_sub (hdΓ₁ σ a b) (hdΓ₂ σ a b) c]
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hΔΓ_on_H w hw hw0 σ a b) hz hz0
      ((hdΓ₁ σ a b).fun_sub (hdΓ₂ σ a b)) (hΔΓ_diff σ a b) hc
  have h0_1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ) z =
      pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ) z +
        pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z := by
    linarith [pderiv4_sub (hdΓ₁ 0 ν μ) (hdΓ₂ 0 ν μ) 0]
  have hΓ₁_z : ∀ σ a b : Fin 4,
      christoffel4 h₁ z σ a b = christoffel4 h₂ z σ a b + ΔΓ0 z σ a b := fun σ a b => by
    linarith [hΔΓ_on_H z hz hz0 σ a b]
  unfold ricci4 riemann4
  rw [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_four, h0_1, hΓ₁_z,
    show ∀ σ : Fin 4, pderiv4 ν (fun w => christoffel4 h₁ w σ σ μ) z =
      pderiv4 ν (fun w => christoffel4 h₂ w σ σ μ) z + pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z from
      fun σ => by linarith [htan hν σ σ μ],
    show pderiv4 1 (fun w => christoffel4 h₁ w 1 ν μ) z =
      pderiv4 1 (fun w => christoffel4 h₂ w 1 ν μ) z + pderiv4 1 (fun w => ΔΓ0 w 1 ν μ) z by
      linarith [htan (by decide : (1 : Fin 4) ≠ 0) 1 ν μ],
    show pderiv4 2 (fun w => christoffel4 h₁ w 2 ν μ) z =
      pderiv4 2 (fun w => christoffel4 h₂ w 2 ν μ) z + pderiv4 2 (fun w => ΔΓ0 w 2 ν μ) z by
      linarith [htan (by decide : (2 : Fin 4) ≠ 0) 2 ν μ],
    show pderiv4 3 (fun w => christoffel4 h₁ w 3 ν μ) z =
      pderiv4 3 (fun w => christoffel4 h₂ w 3 ν μ) z + pderiv4 3 (fun w => ΔΓ0 w 3 ν μ) z by
      linarith [htan (by decide : (3 : Fin 4) ≠ 0) 3 ν μ]]
  ring

/-- Pointwise `∂_u` Christoffel difference along `{u = 0}` when `h₁` and `h₂` agree in 0-jet and
1-jet on `{u = 0}`. -/
private lemma pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w)
    (h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w)
    {w : Vec4} (hw : w ∈ U) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    let d2 : Fin 4 → Fin 4 → ℝ := fun p q =>
      pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w
    christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
    pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (h₂ w)⁻¹ σ ρ *
        ((if a = 0 then d2 b ρ else 0) + (if b = 0 then d2 a ρ else 0) -
          (if ρ = 0 then d2 a b else 0)) := by
  intro d2
  have hΓ_eq : christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b := by
    unfold christoffel4
    rw [h0_eq w hw hw0]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [h1_eq w hw hw0 a b ρ, h1_eq w hw hw0 b a ρ, h1_eq w hw hw0 ρ a b]
  refine ⟨hΓ_eq, ?_⟩
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun u => h₁ u p q) w :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hw)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun u => h₂ u p q) w :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hw)
  have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) w :=
    fun p q => (hca₁ p q).differentiableAt (by norm_num)
  have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) w :=
    fun p q => (hca₂ p q).differentiableAt (by norm_num)
  have hu₁ : IsUnit (h₁ w).det := isUnit_iff_ne_zero.mpr (hdet₁ w hw)
  have hu₂ : IsUnit (h₂ w).det := isUnit_iff_ne_zero.mpr (hdet₂ w hw)
  have hpd₁ : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) w :=
    fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
  have hpd₂ : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) w :=
    fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
  have h2_diff : ∀ m p q : Fin 4,
      pderiv4 0 (pderiv4 m (fun u => h₁ u p q)) w -
        pderiv4 0 (pderiv4 m (fun u => h₂ u p q)) w =
      if m = 0 then d2 p q else 0 := by
    intro m p q
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, d2]
      have hev : pderiv4 0 (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 0 (fun y => h₁ y p q) u - pderiv4 0 (fun y => h₂ y p q) u := by
        filter_upwards [hU.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hpd₁ 0 p q) (hpd₂ 0 p q) 0]
    · simp only [hm, ↓reduceIte]
      rw [pderiv4_comm 0 m (hca₁ p q), pderiv4_comm 0 m (hca₂ p q)]
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun u hu hu0 => h1_eq u hu hu0 0 p q) hw hw0 (hpd₁ 0 p q) (hpd₂ 0 p q) hm
      linarith
  have hpinv_eq : ∀ ρ : Fin 4,
      pderiv4 0 (fun u => (h₁ u)⁻¹ σ ρ) w = pderiv4 0 (fun u => (h₂ u)⁻¹ σ ρ) w := by
    intro ρ
    rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ 0 σ ρ, pderiv4_matrix_inv_entry4 hu₂ hd₂ 0 σ ρ]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [h0_eq w hw hw0, h1_eq w hw hw0 0 p q]
  have hdΓ₁ : DifferentiableAt ℝ (fun u => christoffel4 h₁ u σ a b) w :=
    ((contDiffOn_christoffel4_nat 1 hU hc₁ hdet₁ σ a b).contDiffAt
      (hU.mem_nhds hw)).differentiableAt one_ne_zero
  have hdΓ₂ : DifferentiableAt ℝ (fun u => christoffel4 h₂ u σ a b) w :=
    ((contDiffOn_christoffel4_nat 1 hU hc₂ hdet₂ σ a b).contDiffAt
      (hU.mem_nhds hw)).differentiableAt one_ne_zero
  rw [pderiv4_sub hdΓ₁ hdΓ₂ 0]
  unfold christoffel4
  rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) (1 / 2 : ℝ) 0,
    pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) (1 / 2 : ℝ) 0,
    ← mul_sub,
    pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ).fun_mul
        (((hpd₁ a b ρ).fun_add (hpd₁ b a ρ)).fun_sub (hpd₁ ρ a b))) 0,
    pderiv4_sum Finset.univ (fun ρ _ =>
      (differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ).fun_mul
        (((hpd₂ a b ρ).fun_add (hpd₂ b a ρ)).fun_sub (hpd₂ ρ a b))) 0,
    ← Finset.sum_sub_distrib]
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
    hpinv_eq ρ, h0_eq w hw hw0,
    h1_eq w hw hw0 a b ρ, h1_eq w hw hw0 b a ρ, h1_eq w hw hw0 ρ a b]
  have h_a := h2_diff a b ρ
  have h_b := h2_diff b a ρ
  have h_r := h2_diff ρ a b
  linarith [congr_arg (fun t => (h₂ w)⁻¹ σ ρ * t)
    (show (pderiv4 0 (pderiv4 a (fun u => h₁ u b ρ)) w +
          pderiv4 0 (pderiv4 b (fun u => h₁ u a ρ)) w -
          pderiv4 0 (pderiv4 ρ (fun u => h₁ u a b)) w) -
        (pderiv4 0 (pderiv4 a (fun u => h₂ u b ρ)) w +
          pderiv4 0 (pderiv4 b (fun u => h₂ u a ρ)) w -
          pderiv4 0 (pderiv4 ρ (fun u => h₂ u a b)) w) =
        (if a = 0 then d2 b ρ else 0) + (if b = 0 then d2 a ρ else 0) -
          (if ρ = 0 then d2 a b else 0) by linarith)]

/-- Master order-`u²` `∂_u` Ricci difference decomposition at `z ∈ U` (`z 0 = 0`) for any `ν ≠ 0`
when `christoffel4 h₁ = christoffel4 h₂` on `{u = 0}`. -/
private lemma pderiv4_zero_ricci4_sub_of_dGamma_on_H {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    (hΓ_eq_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b)
    {DΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hDΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w = DΓ0 w σ a b)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    (hDΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => DΓ0 w σ a b) z)
    (μ : Fin 4) {ν : Fin 4} (hν : ν ≠ 0) :
    pderiv4 0 (fun w => ricci4 h₁ w μ ν) z - pderiv4 0 (fun w => ricci4 h₂ w μ ν) z =
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z +
      ((pderiv4 1 (fun w => DΓ0 w 1 ν μ) z +
          pderiv4 2 (fun w => DΓ0 w 2 ν μ) z +
          pderiv4 3 (fun w => DΓ0 w 3 ν μ) z) -
        ∑ σ : Fin 4, pderiv4 ν (fun w => DΓ0 w σ σ μ) z) +
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
         (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
  have hΓ₁_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₁ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₁ hdet₁ σ a b
  have hΓ₂_cd : ∀ σ a b : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w σ a b) U :=
    fun σ a b => contDiffOn_christoffel4_nat 2 hU hc₂ hdet₂ σ a b
  have hΓ₁_at : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => (hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hz)
  have hΓ₂_at : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => (hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hz)
  have hdΓ₁ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ a b) z :=
    fun σ a b => (hΓ₁_at σ a b).differentiableAt (by norm_num)
  have hdΓ₂ : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ a b) z :=
    fun σ a b => (hΓ₂_at σ a b).differentiableAt (by norm_num)
  have hdpΓ₁ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₁ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α (hΓ₁_at σ a b)
      (by norm_num)).differentiableAt one_ne_zero
  have hdpΓ₂ : ∀ α σ a b : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₂ w σ a b)) z :=
    fun α σ a b => (contDiffAt_pderiv4 (n := 1) α (hΓ₂_at σ a b)
      (by norm_num)).differentiableAt one_ne_zero
  have hDΓ_z : ∀ σ a b : Fin 4,
      pderiv4 0 (fun w => christoffel4 h₁ w σ a b) z =
        pderiv4 0 (fun w => christoffel4 h₂ w σ a b) z + DΓ0 z σ a b := fun σ a b => by
    have h := hDΓ_on_H z hz hz0 σ a b
    rw [pderiv4_sub (hdΓ₁ σ a b) (hdΓ₂ σ a b) 0] at h
    linarith
  have htan2 : ∀ {c : Fin 4}, c ≠ 0 → ∀ σ a b : Fin 4,
      pderiv4 0 (pderiv4 c (fun w => christoffel4 h₁ w σ a b)) z -
        pderiv4 0 (pderiv4 c (fun w => christoffel4 h₂ w σ a b)) z =
      pderiv4 c (fun w => DΓ0 w σ a b) z := by
    intro c hc σ a b
    rw [pderiv4_comm 0 c (hΓ₁_at σ a b), pderiv4_comm 0 c (hΓ₂_at σ a b),
      ← pderiv4_sub (hdpΓ₁ 0 σ a b) (hdpΓ₂ 0 σ a b) c]
    have hev : (fun w => pderiv4 0 (fun u => christoffel4 h₁ u σ a b) w -
          pderiv4 0 (fun u => christoffel4 h₂ u σ a b) w) =ᶠ[𝓝 z]
        pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (pderiv4_sub
        (((hΓ₁_cd σ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
        (((hΓ₂_cd σ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0).symm
    rw [pderiv4_eq_of_eventuallyEq hev c]
    exact pderiv4_eq_on_H_of_eq_on_H hU (fun w hw hw0 => hDΓ_on_H w hw hw0 σ a b) hz hz0
      (contDiffAt_pderiv4 (n := 1) 0 ((hΓ₁_at σ a b).sub (hΓ₂_at σ a b))
        (by norm_num) |>.differentiableAt one_ne_zero)
      (hDΓ_diff σ a b) hc
  have h00_sub :
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ)) z -
        pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ)) z =
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z := by
    have hev : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => pderiv4 0 (fun u => christoffel4 h₁ u 0 ν μ) w -
          pderiv4 0 (fun u => christoffel4 h₂ u 0 ν μ) w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact pderiv4_sub
        (((hΓ₁_cd 0 ν μ).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
        (((hΓ₂_cd 0 ν μ).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hdpΓ₁ 0 0 ν μ) (hdpΓ₂ 0 0 ν μ) 0]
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
  have hterm : ∀ σ : Fin 4,
      pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ) w -
          pderiv4 ν (fun u => christoffel4 h₁ u σ σ μ) w +
          ∑ lam : Fin 4,
            (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
              christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ)) z -
      pderiv4 0 (fun w => pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ) w -
          pderiv4 ν (fun u => christoffel4 h₂ u σ σ μ) w +
          ∑ lam : Fin 4,
            (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
              christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ)) z =
      (pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₁ u σ ν μ)) z -
        pderiv4 0 (pderiv4 σ (fun u => christoffel4 h₂ u σ ν μ)) z) -
      pderiv4 ν (fun w => DΓ0 w σ σ μ) z +
      ∑ lam : Fin 4,
        ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
         (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
    intro σ
    rw [pderiv4_add ((hdpΓ₁ σ σ ν μ).fun_sub (hdpΓ₁ ν σ σ μ)) (dq₁ σ) 0,
      pderiv4_add ((hdpΓ₂ σ σ ν μ).fun_sub (hdpΓ₂ ν σ σ μ)) (dq₂ σ) 0,
      pderiv4_sub (hdpΓ₁ σ σ ν μ) (hdpΓ₁ ν σ σ μ) 0,
      pderiv4_sub (hdpΓ₂ σ σ ν μ) (hdpΓ₂ ν σ σ μ) 0,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam ν μ)).fun_sub
          ((hdΓ₁ σ ν lam).fun_mul (hdΓ₁ lam σ μ)))) 0,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam ν μ)).fun_sub
          ((hdΓ₂ σ ν lam).fun_mul (hdΓ₂ lam σ μ)))) 0]
    have hq_lam : ∀ lam : Fin 4,
        pderiv4 0 (fun w => christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ) z -
        pderiv4 0 (fun w => christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ) z =
        (DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
        (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ) := fun lam => by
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
        hDΓ_z σ σ lam, hDΓ_z lam ν μ, hDΓ_z σ ν lam, hDΓ_z lam σ μ]
      ring
    have hq_sum : (∑ lam : Fin 4,
          pderiv4 0 (fun w => christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam ν μ -
            christoffel4 h₁ w σ ν lam * christoffel4 h₁ w lam σ μ) z) -
        (∑ lam : Fin 4,
          pderiv4 0 (fun w => christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam ν μ -
            christoffel4 h₂ w σ ν lam * christoffel4 h₂ w lam σ μ) z) =
        ∑ lam : Fin 4,
          ((DΓ0 z σ σ lam * christoffel4 h₂ z lam ν μ +
              christoffel4 h₂ z σ σ lam * DΓ0 z lam ν μ) -
           (DΓ0 z σ ν lam * christoffel4 h₂ z lam σ μ +
              christoffel4 h₂ z σ ν lam * DΓ0 z lam σ μ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun lam _ => hq_lam lam
    have hν_σ := htan2 hν σ σ μ
    linarith
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  simp only [Fin.sum_univ_four, h00_sub,
    htan2 (by decide : (1 : Fin 4) ≠ 0) 1 ν μ,
    htan2 (by decide : (2 : Fin 4) ≠ 0) 2 ν μ,
    htan2 (by decide : (3 : Fin 4) ≠ 0) 3 ν μ]
  ring

/-- Closed-form derivative table of `jetDoubleNullMetric4 J.toStage0` along `{u = 0}`. -/
private def stage0MetricDeriv4 (J : DoubleNullJetData4) (z : Vec4) (m p q : Fin 4) : ℝ :=
  if m = 0 then 0
  else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * J.Ω₀ z * pderiv4 m J.Ω₀ z
  else if p = 2 ∧ q = 2 then pderiv4 m J.g22 z
  else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then pderiv4 m J.g23 z
  else if p = 3 ∧ q = 3 then pderiv4 m J.g33 z
  else 0

/-- Closed-form Christoffel table of `jetDoubleNullMetric4 J.toStage0` along `{u = 0}`. -/
private def stage0Gamma4 (J : DoubleNullJetData4) (z : Vec4) (σ a b : Fin 4) : ℝ :=
  let ginv := doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv σ ρ *
    (stage0MetricDeriv4 J z a b ρ + stage0MetricDeriv4 J z b a ρ -
      stage0MetricDeriv4 J z ρ a b)

private lemma christoffel4_toStage0_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage0) z σ a b = stage0Gamma4 J z σ a b := by
  let g0 := jetDoubleNullMetric4 J.toStage0
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hopen := isOpen_cylH4 v_lo v_hi
  have hg0_eq : ∀ u : Vec4,
      g0 u = doubleNullMetric4 (fun y => J.Ω₀ (projH4 y)) (fun _ => 0) (fun _ => 0)
        (fun y => J.g22 (projH4 y)) (fun y => J.g23 (projH4 y)) (fun y => J.g33 (projH4 y)) u := by
    intro u
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [g0, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, jetOmega4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4]
  have hinv_z : (g0 z)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z := by
    dsimp only [g0]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hz0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
  have hp_g0 : ∀ m p q : Fin 4,
      pderiv4 m (fun u => g0 u p q) z = stage0MetricDeriv4 J z m p q := by
    intro m p q
    by_cases hm : m = 0
    · subst hm
      have hcomp : (fun u => g0 u p q) = fun u => (fun w => g0 w p q) (projH4 u) := by
        ext u
        have h1 := congr_fun (congr_fun (hg0_eq u) p) q
        have h2 := congr_fun (congr_fun (hg0_eq (projH4 u)) p) q
        dsimp only at h1 h2 ⊢
        rw [h1, h2]
        fin_cases p <;> fin_cases q <;> simp [doubleNullMetric4]
      rw [hcomp, pderiv4_comp_projH4_zero (fun w => g0 w p q) z]
      simp [stage0MetricDeriv4]
    · have hΩ_d : DifferentiableAt ℝ J.Ω₀ (projH4 z) := by
        rw [hpz]; exact (hJ.hΩ₀.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have hΩ_c_d : DifferentiableAt ℝ (fun u => J.Ω₀ (projH4 u)) z :=
        hΩ_d.comp z projH4CLM.differentiableAt
      have h22_d : DifferentiableAt ℝ J.g22 (projH4 z) := by
        rw [hpz]; exact (hJ.hg22.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h23_d : DifferentiableAt ℝ J.g23 (projH4 z) := by
        rw [hpz]; exact (hJ.hg23.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h33_d : DifferentiableAt ℝ J.g33 (projH4 z) := by
        rw [hpz]; exact (hJ.hg33.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
      have h01 : pderiv4 m (fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2) z =
          -4 * J.Ω₀ z * pderiv4 m J.Ω₀ z := by
        have hfn : (fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2) =
            fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u) * J.Ω₀ (projH4 u)) := by ext u; ring
        rw [hfn, pderiv4_const_mul (hΩ_c_d.fun_mul hΩ_c_d) (-2) m,
          pderiv4_mul hΩ_c_d hΩ_c_d m, pderiv4_comp_projH4_ne_zero hΩ_d hm, hpz]
        ring
      fin_cases p <;> fin_cases q <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stage0MetricDeriv4, hm,
          Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
      · have hfn : (fun u => g0 u 0 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 0 1) = fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2 := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, h01]
      · have hfn : (fun u => g0 u 0 2) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 0 3) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 0) = fun u => (-2 : ℝ) * (J.Ω₀ (projH4 u)) ^ 2 := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, h01]
      · have hfn : (fun u => g0 u 1 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 2) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 1 3) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 2 2) = fun u => J.g22 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h22_d hm, hpz]
      · have hfn : (fun u => g0 u 2 3) = fun u => J.g23 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h23_d hm, hpz]
      · have hfn : (fun u => g0 u 3 0) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 3 1) = fun _ => 0 := by ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g0 u 3 2) = fun u => J.g23 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h23_d hm, hpz]
      · have hfn : (fun u => g0 u 3 3) = fun u => J.g33 (projH4 u) := by
          ext u; rw [hg0_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_comp_projH4_ne_zero h33_d hm, hpz]
  change christoffel4 g0 z σ a b = stage0Gamma4 J z σ a b
  unfold christoffel4 stage0Gamma4
  rw [hinv_z]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hp_g0 a b ρ, hp_g0 b a ρ, hp_g0 ρ a b]

private lemma pderiv4_zero_two_mul_vanish {A B : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U)
    {z : Vec4} (hz : z ∈ U)
    (hA0 : A z = 0) (hA1 : pderiv4 0 A z = 0) (hB0 : B z = 0) :
    pderiv4 0 (pderiv4 0 (fun w => A w * B w)) z = 0 := by
  have hev : pderiv4 0 (fun w => A w * B w) =ᶠ[𝓝 z]
      fun w => pderiv4 0 A w * B w + A w * pderiv4 0 B w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact pderiv4_mul
      ((hA.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num))
      ((hB.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)) 0
  have hAz := hA.contDiffAt (hU.mem_nhds hz)
  have hBz := hB.contDiffAt (hU.mem_nhds hz)
  have hdA : DifferentiableAt ℝ A z := hAz.differentiableAt (by norm_num)
  have hdB : DifferentiableAt ℝ B z := hBz.differentiableAt (by norm_num)
  have hdpA : DifferentiableAt ℝ (pderiv4 0 A) z :=
    (contDiffAt_pderiv4 (n := 1) 0 hAz (by norm_num)).differentiableAt one_ne_zero
  have hdpB : DifferentiableAt ℝ (pderiv4 0 B) z :=
    (contDiffAt_pderiv4 (n := 1) 0 hBz (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_eq_of_eventuallyEq hev 0,
    pderiv4_add (hdpA.fun_mul hdB) (hdA.fun_mul hdpB) 0,
    pderiv4_mul hdpA hdB 0, pderiv4_mul hdA hdpB 0, hA0, hA1, hB0]
  ring

/-! #### Chain Step C1 (`J.toStage3` vs `J.toStage2`, solving Stage 3 `w1`) -/

private lemma christoffel4_toStage3_sub_toStage2_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage3) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage2) w σ a b =
      if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w1 w else 0 := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage3 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage2
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage3).inter (isOpen_jetDoubleNullDomain4 hJ.toStage2)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage3
  let h₂ := jetDoubleNullMetric4 J.toStage2
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage3 hu0, jetDoubleNullMetric4_at_zero J.toStage2 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd0_01 : pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1) w = -4 * (J.Ω₀ w) ^ 2 * J.w1 w := by
    have hline : (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0)) =
        fun t : ℝ => -2 * (J.Ω₀ w) ^ 2 * (Real.exp (2 * t * J.w1 w) - 1) := by
      have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
        rw [sq, ← Real.exp_add]; ring_nf
      ext t
      simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, projH4_add_smul_basis0, hpw, basisVec4_apply, hw0,
        mul_pow, hsq_exp]
      ring_nf
    have hderiv : HasDerivAt
        (fun t : ℝ => (fun u => h₁ u 0 1 - h₂ u 0 1) (w + t • basisVec4 0))
        (-4 * (J.Ω₀ w) ^ 2 * J.w1 w) 0 := by
      rw [hline]
      have ha : HasDerivAt (fun t : ℝ => 2 * t * J.w1 w) (2 * J.w1 w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const (J.w1 w)
      have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t * J.w1 w) - 1) (2 * J.w1 w) 0 := by
        convert ha.exp.sub_const 1 using 1; simp
      convert he.const_mul (-2 * (J.Ω₀ w) ^ 2) using 1
      ring
    have hdiff : DifferentiableAt ℝ (fun u => h₁ u 0 1 - h₂ u 0 1) w :=
      (((hc₁ 0 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero).sub
        (((hc₂ 0 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero)
    exact pderiv4_eq_of_hasDerivAt hdiff hderiv
  have hd0_10 : pderiv4 0 (fun u => h₁ u 1 0 - h₂ u 1 0) w = -4 * (J.Ω₀ w) ^ 2 * J.w1 w := by
    have hfn : (fun u => h₁ u 1 0 - h₂ u 1 0) = fun u => h₁ u 0 1 - h₂ u 0 1 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_01]
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * (J.Ω₀ w) ^ 2 * J.w1 w else 0 := by
    intro p q
    by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hd0_01]
      · simp [hd0_10]
    · simp only [hpq, ↓reduceIte]
      have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
        ext u
        fin_cases p <;> fin_cases q <;>
          (try exact False.elim (hpq (by decide))) <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂, jetDoubleNullMetric4,
            doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.isValue, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
            DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, sub_self]
      rw [hfn, pderiv4_const]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage2 hw0]
    dsimp only [DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  rw [hsub, hinv_w]
  simp only [hd0_all]
  by_cases h000 : σ = 0 ∧ a = 0 ∧ b = 0
  · rcases h000 with ⟨rfl, rfl, rfl⟩
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    field_simp [hΩ_ne]; ring
  · simp only [h000, ↓reduceIte]
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      (try exact False.elim (h000 ⟨rfl, rfl, rfl⟩)) <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
        doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]

/-- **Chain Step C1 (`J.toStage3` vs `J.toStage2` along `{u = 0}`)**:
Introducing `w1` (`Ω ↦ Ω₀ exp(u w1)`) leaves `Ric_{μ ν}` unchanged (`0`) for all `μ ≠ 0, ν ≠ 0`,
and shifts `Ric_{0 1}` (and `Ric_{1 0}`) by `-2 * pderiv4 1 J.w1 z`. -/
theorem ricci4_jet_toStage3_sub_toStage2 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
      ricci4 (jetDoubleNullMetric4 J.toStage3) z μ ν -
        ricci4 (jetDoubleNullMetric4 J.toStage2) z μ ν = 0) ∧
    ricci4 (jetDoubleNullMetric4 J.toStage3) z 0 1 -
      ricci4 (jetDoubleNullMetric4 J.toStage2) z 0 1 = -2 * pderiv4 1 J.w1 z := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage3 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage2
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage3).inter (isOpen_jetDoubleNullDomain4 hJ.toStage2)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage3
  let h₂ := jetDoubleNullMetric4 J.toStage2
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage3 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage3) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage2) hΩ₀_pos hw.2
  let ΔΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w σ a b =>
    if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w1 w else 0
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = ΔΓ0 w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage3_sub_toStage2_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hw1_diff_z : DifferentiableAt ℝ J.w1 z :=
    (hJ.hw1.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => ΔΓ0 w σ a b) z := by
    intro σ a b
    dsimp only [ΔΓ0]
    by_cases h0 : σ = 0 ∧ a = 0 ∧ b = 0
    · simp only [h0, ↓reduceIte]; exact hw1_diff_z.const_mul 2
    · simp only [h0, ↓reduceIte]; exact differentiableAt_const 0
  -- Key row-0 inverse scaling identity on `U`: `(h₁ w)⁻¹ 0 ρ = exp(-2 u w1) * (h₂ w)⁻¹ 0 ρ`
  have hinv_row0 : ∀ w ∈ U, ∀ ρ : Fin 4,
      (h₁ w)⁻¹ 0 ρ = Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) * (h₂ w)⁻¹ 0 ρ := by
    intro w hw ρ
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ1 : jetOmega4 J.toStage3 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage3) (β2 := jetBeta2 J.toStage3)
      (β3 := jetBeta3 J.toStage3) (γ22 := jetGamma22 J.toStage3) (γ23 := jetGamma23 J.toStage3)
      (γ33 := jetGamma33 J.toStage3) (z := w) hΩ1 (ne_of_gt hw.1.2.2)
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
      (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
      (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₁ w)⁻¹ = _ at hinv1
    change (h₂ w)⁻¹ = _ at hinv2
    rw [hinv1, hinv2]
    have hΩ0_ne : (J.Ω₀ (projH4 w)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hΩ₀_pos _ hp))
    have hexp_ne : Real.exp (2 * (w 0 : ℝ) * J.w1 (projH4 w)) ≠ 0 := Real.exp_ne_zero _
    fin_cases ρ <;>
      simp only [doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        mul_pow, hsq_exp, Real.exp_zero, mul_one, mul_zero, zero_mul, add_zero]
    all_goals
      rw [show -2 * (w 0 : ℝ) * J.w1 (projH4 w) = -(2 * (w 0 : ℝ) * J.w1 (projH4 w)) by ring,
        Real.exp_neg]
      field_simp [hΩ0_ne, hexp_ne]
  have hpz : projH4 z = z := projH4_eq_self hz0
  refine ⟨?_, ?_⟩
  · intro μ ν hμ hν
    rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff μ hν]
    -- Every entry `(a, b)` with `a ≠ 0 ∧ b ≠ 0` is identical in `h₁` and `h₂`:
    have hentry_eq : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → (fun u => h₁ u a b) = fun u => h₂ u a b := by
      intro a b ha hb
      ext u
      fin_cases a <;> fin_cases b <;> (try contradiction) <;>
        simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
    have hΓ0_ev : (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => (w 0 : ℝ) * (-2 * J.w1 (projH4 w) *
          (if w 0 = 0 then 1 else
            (Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) /
              (-2 * (w 0 : ℝ) * J.w1 (projH4 w)))) * 0 +
          (Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) * christoffel4 h₂ w 0 ν μ := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      simp only [mul_zero, zero_add]
      unfold christoffel4
      have h00 : (h₁ w)⁻¹ 0 0 = 0 ∧ (h₂ w)⁻¹ 0 0 = 0 := by
        have h := hinv_row0 w hw 0
        have hp := projH4_mem_cylH4.mpr (hU_sub hw)
        have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
          ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
        have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
          (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
          (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
        change (h₂ w)⁻¹ = _ at hinv2
        have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
        exact ⟨by rw [h, h20, mul_zero], h20⟩
      simp only [Fin.sum_univ_four, h00.1, h00.2, zero_mul, zero_add,
        hinv_row0 w hw 1, hinv_row0 w hw 2, hinv_row0 w hw 3,
        hentry_eq hμ (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν hμ]
      ring
    have hexp_cd : ContDiffOn ℝ 1 (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) U :=
      ((((contDiffOn_const.mul (contDiffOn_coord4 0 U)).mul
        ((contDiffOn_comp_projH4 hJ.hw1).of_le (by norm_num) |>.mono hU_sub)).exp).sub contDiffOn_const)
    have hexp_d : DifferentiableAt ℝ (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) z :=
      (hexp_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
    have hΓ2_d : DifferentiableAt ℝ (fun w => christoffel4 h₂ w 0 ν μ) z :=
      ((contDiffOn_christoffel4_nat 1 hU_open hc₂ hdet₂ 0 ν μ).contDiffAt
        (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
    have hp_exp : pderiv4 0 (fun w : Vec4 => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1) z =
        -2 * J.w1 z := by
      refine pderiv4_eq_of_hasDerivAt hexp_d ?_
      have hline : (fun t : ℝ => Real.exp (-2 * ((z + t • basisVec4 0) 0 : ℝ) *
            J.w1 (projH4 (z + t • basisVec4 0))) - 1) =
          fun t : ℝ => Real.exp (-2 * t * J.w1 z) - 1 := by
        ext t; simp [projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
      rw [hline]
      have ha : HasDerivAt (fun t : ℝ => -2 * t * J.w1 z) (-2 * J.w1 z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).mul_const (J.w1 z)
      convert ha.exp.sub_const 1 using 1; simp
    have hp0_Γ : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z =
        -2 * J.w1 z * christoffel4 h₂ z 0 ν μ := by
      rw [pderiv4_eq_of_eventuallyEq hΓ0_ev 0]
      simp only [mul_zero, zero_add]
      rw [pderiv4_mul hexp_d hΓ2_d 0, hp_exp]
      simp [hz0]
    have hΔ_zero : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => ΔΓ0 w c ν μ) z = 0 := by
      intro c hc
      have hfn : (fun w => ΔΓ0 w c ν μ) = fun _ => 0 := by ext w; simp [ΔΓ0, hc]
      rw [hfn, pderiv4_const]
    have hΔ_tr : ∀ σ : Fin 4, pderiv4 ν (fun w => ΔΓ0 w σ σ μ) z = 0 := by
      intro σ
      have hfn : (fun w => ΔΓ0 w σ σ μ) = fun _ => 0 := by ext w; simp [ΔΓ0, hμ]
      rw [hfn, pderiv4_const]
    rw [hp0_Γ, hΔ_zero 1 (by decide), hΔ_zero 2 (by decide), hΔ_zero 3 (by decide),
      Fin.sum_univ_four, hΔ_tr 0, hΔ_tr 1, hΔ_tr 2, hΔ_tr 3]
    simp only [Fin.sum_univ_four, ΔΓ0, Fin.isValue, Fin.reduceEq,
      hμ, hν, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      0 (by decide : (1 : Fin 4) ≠ 0)]
    -- Show `pderiv4 0 (christoffel4 h₁ · 0 1 0 - christoffel4 h₂ · 0 1 0) z = 0`
    let E1 : Vec4 → ℝ := fun w => Real.exp (-2 * (w 0 : ℝ) * J.w1 (projH4 w)) - 1
    let c0_2 : Vec4 → ℝ := fun w => -(1 / (2 * (J.Ω₀ (projH4 w)) ^ 2))
    let Φ : Vec4 → ℝ := fun w =>
      (1 / 2 : ℝ) * J.b12 (projH4 w) *
        ((h₁ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 2) w - pderiv4 2 (fun u => h₁ u 1 0) w) -
         (h₂ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 2) w - pderiv4 2 (fun u => h₂ u 1 0) w)) +
      (1 / 2 : ℝ) * J.b13 (projH4 w) *
        ((h₁ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 3) w - pderiv4 3 (fun u => h₁ u 1 0) w) -
         (h₂ w)⁻¹ 0 1 * (pderiv4 0 (fun u => h₂ u 1 3) w - pderiv4 3 (fun u => h₂ u 1 0) w))
    have hΓ010_ev : (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
        fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) * pderiv4 0 (fun u => h₂ u 1 1) w +
          (w 0 : ℝ) * Φ w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage2 w ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
        (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
        (γ33 := jetGamma33 J.toStage2) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      have h2A : (h₂ w)⁻¹ 0 2 = (w 0 : ℝ) * J.b12 (projH4 w) * (h₂ w)⁻¹ 0 1 ∧
          (h₂ w)⁻¹ 0 3 = (w 0 : ℝ) * J.b13 (projH4 w) * (h₂ w)⁻¹ 0 1 := by
        rw [hinv2]
        simp [doubleNullInvMat4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage2,
          DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
        constructor <;> ring
      have h1A : (h₁ w)⁻¹ 0 2 = (w 0 : ℝ) * J.b12 (projH4 w) * (h₁ w)⁻¹ 0 1 ∧
          (h₁ w)⁻¹ 0 3 = (w 0 : ℝ) * J.b13 (projH4 w) * (h₁ w)⁻¹ 0 1 := by
        rw [hinv_row0 w hw 2, hinv_row0 w hw 3, hinv_row0 w hw 1, h2A.1, h2A.2]
        constructor <;> ring
      have h11_eq : (fun u => h₁ u 1 1) = fun u => h₂ u 1 1 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h12_eq : (fun u => h₁ u 1 2) = fun u => h₂ u 1 2 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h13_eq : (fun u => h₁ u 1 3) = fun u => h₂ u 1 3 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage3,
          DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
          doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
      have h0A_0 : ∀ (h : Sym2Field4), (∀ u, h u 0 2 = 0 ∧ h u 0 3 = 0 ∧ h u 0 1 = h u 1 0) →
          pderiv4 1 (fun u => h u 0 2) w = 0 ∧ pderiv4 1 (fun u => h u 0 3) w = 0 ∧
          pderiv4 1 (fun u => h u 0 1) w = pderiv4 1 (fun u => h u 1 0) w := by
        intro h hh
        have h2 : (fun u => h u 0 2) = fun _ => 0 := by ext u; exact (hh u).1
        have h3 : (fun u => h u 0 3) = fun _ => 0 := by ext u; exact (hh u).2.1
        have h01 : (fun u => h u 0 1) = fun u => h u 1 0 := by ext u; exact (hh u).2.2
        rw [h2, h3, h01]
        exact ⟨pderiv4_const 1 0 w, pderiv4_const 1 0 w, rfl⟩
      obtain ⟨h1_02, h1_03, h1_01⟩ := h0A_0 h₁ (fun u => by
        simp [h₁, jetDoubleNullMetric4, doubleNullMetric4])
      obtain ⟨h2_02, h2_03, h2_01⟩ := h0A_0 h₂ (fun u => by
        simp [h₂, jetDoubleNullMetric4, doubleNullMetric4])
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        h1_01, h2_01, h1_02, h2_02, h1_03, h2_03,
        h11_eq, h12_eq, h13_eq, h1A.1, h1A.2, h2A.1, h2A.2]
      dsimp only [Φ, E1]
      rw [hinv_row0 w hw 1]
      ring
    -- Evaluate `pderiv4 0` of both pieces at `z`:
    have hE1_cd : ContDiffOn ℝ 1 E1 U :=
      ((((contDiffOn_const.mul (contDiffOn_coord4 0 U)).mul
        ((contDiffOn_comp_projH4 hJ.hw1).of_le (by norm_num) |>.mono hU_sub)).exp).sub contDiffOn_const)
    have hinv1_cd : ContDiffOn ℝ 1 (fun w => (h₁ w)⁻¹ 0 1) U :=
      contDiffOn_matrix_inv_entry4_nat 1 hU_open
        (fun a b => (hc₁ a b).of_le (by norm_num)) hdet₁ 0 1
    have hinv2_cd : ContDiffOn ℝ 1 (fun w => (h₂ w)⁻¹ 0 1) U :=
      contDiffOn_matrix_inv_entry4_nat 1 hU_open
        (fun a b => (hc₂ a b).of_le (by norm_num)) hdet₂ 0 1
    have hp11_cd : ContDiffOn ℝ 1 (pderiv4 0 (fun u => h₂ u 1 1)) U :=
      contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 1)
    have hp11_z : pderiv4 0 (fun u => h₂ u 1 1) z = 0 := by
      let g11_f : Vec4 → ℝ := fun u =>
        jetGamma22 J.toStage2 u * (J.b12 (projH4 u)) ^ 2 +
          2 * jetGamma23 J.toStage2 u * J.b12 (projH4 u) * J.b13 (projH4 u) +
          jetGamma33 J.toStage2 u * (J.b13 (projH4 u)) ^ 2
      have hg11_cd : ContDiffOn ℝ 2 g11_f (cylH4 v_lo v_hi) :=
        (((contDiffOn_jetDoubleNullMetric4 hJ.toStage2 2 2).mul ((contDiffOn_comp_projH4 hJ.hb12).pow 2)).add
          (((contDiffOn_const.mul (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 2 3)).mul
            (contDiffOn_comp_projH4 hJ.hb12)).mul (contDiffOn_comp_projH4 hJ.hb13))).add
          ((contDiffOn_jetDoubleNullMetric4 hJ.toStage2 3 3).mul ((contDiffOn_comp_projH4 hJ.hb13).pow 2))
      have heq : (fun u => h₂ u 1 1) = fun u => (u 0) ^ 2 * g11_f u := by
        ext u; simp [h₂, g11_f, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
          DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
      rw [heq]
      exact ((jet_of_u_sq_mul hopen_cyl hg11_cd).1 z hz hz0).2 0
    have hΦ_cd : ContDiffOn ℝ 1 Φ U := by
      have hb12_u : ContDiffOn ℝ 1 (fun w => J.b12 (projH4 w)) U :=
        ((contDiffOn_comp_projH4 hJ.hb12).of_le (by norm_num)).mono hU_sub
      have hb13_u : ContDiffOn ℝ 1 (fun w => J.b13 (projH4 w)) U :=
        ((contDiffOn_comp_projH4 hJ.hb13).of_le (by norm_num)).mono hU_sub
      have hp12 := contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 2)
      have hp13 := contDiffOn_pderiv4_of_open 1 0 hU_open (hc₂ 1 3)
      have hp2_1 := contDiffOn_pderiv4_of_open 1 2 hU_open (hc₁ 1 0)
      have hp2_2 := contDiffOn_pderiv4_of_open 1 2 hU_open (hc₂ 1 0)
      have hp3_1 := contDiffOn_pderiv4_of_open 1 3 hU_open (hc₁ 1 0)
      have hp3_2 := contDiffOn_pderiv4_of_open 1 3 hU_open (hc₂ 1 0)
      exact ((contDiffOn_const.mul hb12_u).mul
          ((hinv1_cd.mul (hp12.sub hp2_1)).sub (hinv2_cd.mul (hp12.sub hp2_2)))).add
        ((contDiffOn_const.mul hb13_u).mul
          ((hinv1_cd.mul (hp13.sub hp3_1)).sub (hinv2_cd.mul (hp13.sub hp3_2))))
    have hΦ_z : Φ z = 0 := by
      have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u 1 0 = h₂ u 1 0 := fun u _ hu0 => by
        dsimp only [h₁, h₂]
        rw [jetDoubleNullMetric4_at_zero J.toStage3 hu0, jetDoubleNullMetric4_at_zero J.toStage2 hu0]
        rfl
      have hp2_eq : pderiv4 2 (fun u => h₁ u 1 0) z = pderiv4 2 (fun u => h₂ u 1 0) z :=
        pderiv4_eq_on_H_of_eq_on_H hU_open h0_eq hz_U hz0
          (((hc₁ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (by decide)
      have hp3_eq : pderiv4 3 (fun u => h₁ u 1 0) z = pderiv4 3 (fun u => h₂ u 1 0) z :=
        pderiv4_eq_on_H_of_eq_on_H hU_open h0_eq hz_U hz0
          (((hc₁ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt (by norm_num))
          (by decide)
      have hinv_z_eq : (h₁ z)⁻¹ 0 1 = (h₂ z)⁻¹ 0 1 := by
        rw [hinv_row0 z hz_U 1]; simp [hz0]
      dsimp only [Φ]
      rw [hinv_z_eq, hp2_eq, hp3_eq]
      ring
    have hp_term1 : pderiv4 0 (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) *
        pderiv4 0 (fun u => h₂ u 1 1) w) z = 0 := by
      have hd_left : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1)) z :=
        (((hE1_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).fun_mul
          ((hinv2_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)).const_mul _
      have hd_right : DifferentiableAt ℝ (pderiv4 0 (fun u => h₂ u 1 1)) z :=
        (hp11_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero
      rw [pderiv4_mul hd_left hd_right 0, hp11_z]
      have hE1_z : E1 z = 0 := by simp [E1, hz0]
      simp [hE1_z]
    have hp_term2 : pderiv4 0 (fun w => (w 0 : ℝ) * Φ w) z = 0 := by
      rw [(pderiv4_of_u_mul hU_open hΦ_cd z hz_U hz0).2 0]
      simp [hΦ_z]
    have hp010 : pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) z = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hΓ010_ev 0]
      have hd1 : DifferentiableAt ℝ (fun w => (1 / 2 : ℝ) * (E1 w * (h₂ w)⁻¹ 0 1) *
          pderiv4 0 (fun u => h₂ u 1 1) w) z :=
        ((((hE1_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).fun_mul
          ((hinv2_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)).const_mul _).fun_mul
          ((hp11_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
      have hd2 : DifferentiableAt ℝ (fun w => (w 0 : ℝ) * Φ w) z :=
        (coordCLM4 0).differentiableAt.fun_mul
          ((hΦ_cd.contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
      rw [pderiv4_add hd1 hd2 0, hp_term1, hp_term2, add_zero]
    have hΔ_c : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => ΔΓ0 w c 1 0) z = 0 := by
      intro c hc
      have hfn : (fun w => ΔΓ0 w c 1 0) = fun _ => 0 := by ext w; simp [ΔΓ0, hc]
      rw [hfn, pderiv4_const]
    have hΔ_tr0 : pderiv4 1 (fun w => ΔΓ0 w 0 0 0) z = 2 * pderiv4 1 J.w1 z := by
      have hfn : (fun w => ΔΓ0 w 0 0 0) = fun w => 2 * J.w1 w := by ext w; simp [ΔΓ0]
      rw [hfn, pderiv4_const_mul hw1_diff_z 2 1]
    have hΔ_tr_ne : ∀ σ : Fin 4, σ ≠ 0 → pderiv4 1 (fun w => ΔΓ0 w σ σ 0) z = 0 := by
      intro σ hσ
      have hfn : (fun w => ΔΓ0 w σ σ 0) = fun _ => 0 := by ext w; simp [ΔΓ0, hσ]
      rw [hfn, pderiv4_const]
    have hsym_Γ2 : christoffel4 h₂ z 0 1 0 = christoffel4 h₂ z 0 0 1 := by
      have h10_01 : (fun u => h₂ u 1 0) = fun u => h₂ u 0 1 := by
        ext u; simp [h₂, jetDoubleNullMetric4, doubleNullMetric4]
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [h10_01]; ring
    rw [hp010, hΔ_c 1 (by decide), hΔ_c 2 (by decide), hΔ_c 3 (by decide),
      Fin.sum_univ_four, hΔ_tr0,
      hΔ_tr_ne 1 (by decide), hΔ_tr_ne 2 (by decide), hΔ_tr_ne 3 (by decide)]
    simp only [Fin.sum_univ_four, ΔΓ0, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, hsym_Γ2]
    ring

/-! #### Chain Step C2 (`J.toStage6` vs `J.toStage5` for `∂_u ricci4`, solving Stage 6 `w2`) -/

private lemma pderiv4_zero_jet_one_one {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    pderiv4 0 (fun u => jetDoubleNullMetric4 J u 1 1) z = 0 := by
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hd : DifferentiableAt ℝ (fun u => jetDoubleNullMetric4 J u 1 1) z :=
    ((contDiffOn_jetDoubleNullMetric4 hJ 1 1).contDiffAt
      ((isOpen_cylH4 v_lo v_hi).mem_nhds hz)).differentiableAt one_ne_zero
  let q : ℝ → ℝ := fun t =>
    let γ22 := J.g22 z + t * J.k22 z + (1 / 2 : ℝ) * t ^ 2 * J.h22 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g22 z
    let γ23 := J.g23 z + t * J.k23 z + (1 / 2 : ℝ) * t ^ 2 * J.h23 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g23 z
    let γ33 := J.g33 z + t * J.k33 z + (1 / 2 : ℝ) * t ^ 2 * J.h33 z +
      (1 / 12 : ℝ) * t ^ 3 * J.tau3 z * J.g33 z
    let b2 := J.b12 z + (1 / 2 : ℝ) * t * J.b22 z + (1 / 6 : ℝ) * t ^ 2 * J.b32 z
    let b3 := J.b13 z + (1 / 2 : ℝ) * t * J.b23 z + (1 / 6 : ℝ) * t ^ 2 * J.b33 z
    γ22 * b2 ^ 2 + 2 * γ23 * b2 * b3 + γ33 * b3 ^ 2
  have hline : (fun t : ℝ => jetDoubleNullMetric4 J (z + t • basisVec4 0) 1 1) =
      fun t : ℝ => t ^ 2 * q t := by
    ext t
    simp [q, jetDoubleNullMetric4, doubleNullMetric4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
    ring
  have hq_diff : DifferentiableAt ℝ q 0 := by
    dsimp only [q]; fun_prop
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hderiv : HasDerivAt (fun t : ℝ => jetDoubleNullMetric4 J (z + t • basisVec4 0) 1 1) 0 0 := by
    rw [hline]
    convert ht2.mul hq_diff.hasDerivAt using 1; simp
  exact pderiv4_eq_of_hasDerivAt hd hderiv
private lemma stage6_exp_aux {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J) (c : ℝ) :
    let Ec : Vec4 → ℝ := fun w => Real.exp (c * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) - 1
    ContDiffOn ℝ 3 Ec (cylH4 v_lo v_hi) ∧
    (∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      Ec w = 0 ∧ (∀ a : Fin 4, pderiv4 a Ec w = 0) ∧
      pderiv4 0 (pderiv4 0 Ec) w = 2 * c * J.w2 w) := by
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  intro Ec
  have hu := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hEc_cd : ContDiffOn ℝ 3 Ec (cylH4 v_lo v_hi) :=
    ((((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2)).exp).sub
      contDiffOn_const)
  refine ⟨hEc_cd, ?_⟩
  intro w hw hw0
  have hEc0 : ∀ u ∈ cylH4 v_lo v_hi, u 0 = 0 → Ec u = 0 := fun u _ hu0 => by simp [Ec, hu0]
  have hp0_all : ∀ u ∈ cylH4 v_lo v_hi,
      pderiv4 0 Ec u = (u 0 : ℝ) * (2 * c * J.w2 (projH4 u) *
        Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) := by
    intro u hu_c
    refine pderiv4_eq_of_hasDerivAt
      ((hEc_cd.contDiffAt (hopen_cyl.mem_nhds hu_c)).differentiableAt (by norm_num)) ?_
    have hline : (fun t : ℝ => Ec (u + t • basisVec4 0)) =
        fun t : ℝ => Real.exp (c * (u 0 + t) ^ 2 * J.w2 (projH4 u)) - 1 := by
      ext t; simp [Ec, projH4_add_smul_basis0, basisVec4_apply]
    rw [hline]
    have h1 : HasDerivAt (fun t : ℝ => u 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (u 0)
    have h2 : HasDerivAt (fun t : ℝ => c * (u 0 + t) ^ 2 * J.w2 (projH4 u))
        (c * (2 * (u 0 + 0) ^ (2 - 1) * 1) * J.w2 (projH4 u)) 0 :=
      ((h1.pow 2).const_mul c).mul_const (J.w2 (projH4 u))
    convert h2.exp.sub_const 1 using 1
    simp; ring
  have hg_cd : ContDiffOn ℝ 2 (fun u => 2 * c * J.w2 (projH4 u) *
      Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) (cylH4 v_lo v_hi) := by
    have hu2 := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
    have hw2_2 : ContDiffOn ℝ 2 (fun u => J.w2 (projH4 u)) (cylH4 v_lo v_hi) :=
      (contDiffOn_comp_projH4 hJ.hw2).of_le (by norm_num)
    exact (contDiffOn_const.mul hw2_2).mul
      (((contDiffOn_const.mul (hu2.pow 2)).mul hw2_2).exp)
  have hp1 : ∀ a : Fin 4, pderiv4 a Ec w = 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha; rw [hp0_all w hw, hw0]; ring
    · have heq := pderiv4_eq_on_H_of_eq_on_H hopen_cyl hEc0 hw hw0
        ((hEc_cd.contDiffAt (hopen_cyl.mem_nhds hw)).differentiableAt (by norm_num))
        (differentiableAt_const 0) ha
      rwa [pderiv4_const] at heq
  have hp2 : pderiv4 0 (pderiv4 0 Ec) w = 2 * c * J.w2 w := by
    have hev : pderiv4 0 Ec =ᶠ[𝓝 w] fun u => (u 0 : ℝ) * (2 * c * J.w2 (projH4 u) *
        Real.exp (c * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) := by
      filter_upwards [hopen_cyl.mem_nhds hw] with u hu_c using hp0_all u hu_c
    rw [pderiv4_eq_of_eventuallyEq hev 0,
      (pderiv4_of_u_mul hopen_cyl (hg_cd.of_le (by norm_num)) w hw hw0).2 0]
    simp [hw0, projH4_eq_self hw0]
  exact ⟨hEc0 w hw hw0, hp1, hp2⟩

private lemma dGamma_jet_toStage6_sub_toStage5 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let U := jetDoubleNullDomain4 v_lo v_hi J.toStage6 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage5
    let h₁ := jetDoubleNullMetric4 J.toStage6
    let h₂ := jetDoubleNullMetric4 J.toStage5
    let Em : Vec4 → ℝ := fun u => Real.exp ((-1 : ℝ) * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
    (∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
      (fun u => h₁ u p q) = fun u => h₂ u p q) ∧
    (∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0) ∧
    (∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ) := by
  intro U h₁ h₂ Em
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage6).inter (isOpen_jetDoubleNullDomain4 hJ.toStage5)
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  have hc₁_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub).of_le (by norm_num)
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hentry_other : ∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
      (fun u => h₁ u p q) = fun u => h₂ u p q := by
    intro p q hpq
    ext u
    fin_cases p <;> fin_cases q <;>
      (try exact False.elim (hpq (by decide))) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂, jetDoubleNullMetric4,
        doubleNullMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
        DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0]
  let Ep : Vec4 → ℝ := fun u => Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  obtain ⟨hEp_cd, hEp_H⟩ := stage6_exp_aux hJ 1
  change ContDiffOn ℝ 3 Ep (cylH4 v_lo v_hi) at hEp_cd
  change ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
    Ep w = 0 ∧ (∀ a : Fin 4, pderiv4 a Ep w = 0) ∧
    pderiv4 0 (pderiv4 0 Ep) w = 2 * (1 : ℝ) * J.w2 w at hEp_H
  have h01_scale : ∀ u : Vec4, h₁ u 0 1 = (Ep u + 1) * h₂ u 0 1 ∧
      h₁ u 1 0 = (Ep u + 1) * h₂ u 1 0 := by
    intro u
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_split : Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u) +
          1 / 2 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) =
        Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) *
          Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u))) := by
      rw [← Real.exp_add]; congr 1; ring
    constructor <;>
    · simp only [h₁, h₂, Ep, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, mul_pow, hsq_exp, mul_zero, add_zero]
      rw [hexp_split]; ring
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage6 hw0, jetDoubleNullMetric4_at_zero J.toStage5 hw0]
    rfl
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · have hw_c := hU_sub hw
      have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        ((hc₁_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        ((hc₂_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
      suffices hsub : pderiv4 a (fun u => h₁ u p q - h₂ u p q) w = 0 by
        rw [pderiv4_sub hd1 hd2 a] at hsub; linarith
      have hfn : (fun u => h₁ u p q - h₂ u p q) = fun u => Ep u * h₂ u p q := by
        ext u
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [(h01_scale u).1]; ring
        · rw [(h01_scale u).2]; ring
      rw [hfn, pderiv4_mul
        ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds hw_c)).differentiableAt (by norm_num)) hd2 a,
        (hEp_H w hw_c hw0).1, (hEp_H w hw_c hw0).2.1 a]
      ring
    · rw [hentry_other hpq]
  have hΓ_DΓ : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0 := by
    intro w hw hw0 σ a b
    have hw_c := hU_sub hw
    obtain ⟨hΓe, hdΓe⟩ := pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq hU_open hc₁_2 hc₂_2
      hdet₁ hdet₂ h0_eq h1_eq hw hw0 σ a b
    refine ⟨hΓe, ?_⟩
    dsimp only at hdΓe
    have hd2_01 : pderiv4 0 (pderiv4 0 (fun u => h₁ u 0 1 - h₂ u 0 1)) w =
        -4 * (J.Ω₀ w) ^ 2 * J.w2 w := by
      have hfn : (fun u => h₁ u 0 1 - h₂ u 0 1) = fun u => Ep u * h₂ u 0 1 := by
        ext u; rw [(h01_scale u).1]; ring
      have hev : pderiv4 0 (fun u => Ep u * h₂ u 0 1) =ᶠ[𝓝 w]
          fun u => pderiv4 0 Ep u * h₂ u 0 1 + Ep u * pderiv4 0 (fun y => h₂ y 0 1) u := by
        filter_upwards [hU_open.mem_nhds hw] with u hu
        exact pderiv4_mul
          ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hu))).differentiableAt (by norm_num))
          (((hc₂_2 0 1).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)) 0
      have hEp_at := hEp_cd.contDiffAt (hopen_cyl.mem_nhds hw_c)
      have hh2_at := (hc₂_2 0 1).contDiffAt (hU_open.mem_nhds hw)
      have hdEp : DifferentiableAt ℝ Ep w := hEp_at.differentiableAt (by norm_num)
      have hdh2 : DifferentiableAt ℝ (fun u => h₂ u 0 1) w := hh2_at.differentiableAt (by norm_num)
      have hdpEp : DifferentiableAt ℝ (pderiv4 0 Ep) w :=
        (contDiffAt_pderiv4 (n := 1) 0 hEp_at (by norm_num)).differentiableAt one_ne_zero
      have hdph2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h₂ u 0 1)) w :=
        (contDiffAt_pderiv4 (n := 1) 0 hh2_at (by norm_num)).differentiableAt one_ne_zero
      rw [hfn, pderiv4_eq_of_eventuallyEq hev 0,
        pderiv4_add (hdpEp.fun_mul hdh2) (hdEp.fun_mul hdph2) 0,
        pderiv4_mul hdpEp hdh2 0, pderiv4_mul hdEp hdph2 0,
        (hEp_H w hw_c hw0).1, (hEp_H w hw_c hw0).2.1 0, (hEp_H w hw_c hw0).2.2]
      have hh2_w : h₂ w 0 1 = -2 * (J.Ω₀ w) ^ 2 := by
        dsimp only [h₂]
        rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0]
        simp [doubleNullMetric4, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
          DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
          DoubleNullJetData4.toStage0]
      rw [hh2_w]; ring
    have hd2_10 : pderiv4 0 (pderiv4 0 (fun u => h₁ u 1 0 - h₂ u 1 0)) w =
        -4 * (J.Ω₀ w) ^ 2 * J.w2 w := by
      have hfn : (fun u => h₁ u 1 0 - h₂ u 1 0) = fun u => h₁ u 0 1 - h₂ u 0 1 := by
        ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
      rw [hfn, hd2_01]
    have hd2_all : ∀ p q : Fin 4,
        pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w =
          if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then -4 * (J.Ω₀ w) ^ 2 * J.w2 w else 0 := by
      intro p q
      by_cases hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hd2_01]
        · simp [hd2_10]
      · simp only [hpq, ↓reduceIte]
        have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
          ext u; simp [congr_fun (hentry_other hpq) u]
        rw [hfn, show pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 from by
          ext u; exact pderiv4_const 0 0 u, pderiv4_const]
    have hinv_w : (h₂ w)⁻¹ =
        doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
      dsimp only [h₂]
      rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0]
      dsimp only [DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
      exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw_c)) (ne_of_gt (hdet0_pos w hw_c))
    have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw_c)
    rw [hdΓe, hinv_w]
    simp only [hd2_all]
    by_cases h000 : σ = 0 ∧ a = 0 ∧ b = 0
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, or_false, false_or, ↓reduceIte,
        doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      field_simp [hΩ_ne]; ring
    · simp only [h000, ↓reduceIte]
      fin_cases σ <;> fin_cases a <;> fin_cases b <;>
        (try exact False.elim (h000 ⟨rfl, rfl, rfl⟩)) <;>
        simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
          doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  have hinv_row0 : ∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ := by
    intro w hw ρ
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ1 : jetOmega4 J.toStage6 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage6) (β2 := jetBeta2 J.toStage6)
      (β3 := jetBeta3 J.toStage6) (γ22 := jetGamma22 J.toStage6) (γ23 := jetGamma23 J.toStage6)
      (γ33 := jetGamma33 J.toStage6) (z := w) hΩ1 (ne_of_gt hw.1.2.2)
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
      (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
      (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₁ w)⁻¹ = _ at hinv1
    change (h₂ w)⁻¹ = _ at hinv2
    rw [hinv1, hinv2]
    have hΩ0_ne : (J.Ω₀ (projH4 w)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hΩ₀_pos _ hp))
    have hexp1_ne : Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w))) ≠ 0 := Real.exp_ne_zero _
    have hexp2_ne : Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) ≠ 0 := Real.exp_ne_zero _
    have hexp_split : Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w) +
          1 / 2 * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w))) =
        Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) *
          Real.exp (2 * ((w 0 : ℝ) * J.w1 (projH4 w))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp ((-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) =
        (Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)))⁻¹ := by
      rw [show (-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w) =
        -((w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) by ring, Real.exp_neg]
    fin_cases ρ <;>
      simp only [Em, doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, jetOmega4, jetBeta2, jetBeta3,
        DoubleNullJetData4.toStage6, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        DoubleNullJetData4.toStage3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, mul_pow, hsq_exp, mul_zero, zero_mul, add_zero]
    all_goals
      rw [hexp_split, hexp_neg]
      field_simp [hΩ0_ne, hexp1_ne, hexp2_ne]
      ring
  exact ⟨hentry_other, hΓ_DΓ, hinv_row0⟩

/-- **Chain Step C2 (`J.toStage6` vs `J.toStage5` for `∂_u ricci4` along `{u = 0}`)**:
Introducing `w2` (`Ω ↦ Ω exp((1/2) u² w2)`) leaves `∂_u Ric_{μ ν}` unchanged (`0`) for all
`μ ≠ 0, ν ≠ 0`, and shifts `∂_u Ric_{0 1}` by `-2 * pderiv4 1 J.w2 z`. -/
theorem pderiv4_zero_ricci4_jet_toStage6_sub_toStage5 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    (∀ {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w μ ν) z -
        pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w μ ν) z = 0) ∧
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage6) w 0 1) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w 0 1) z =
      -2 * pderiv4 1 J.w2 z := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage6 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage5
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage6).inter (isOpen_jetDoubleNullDomain4 hJ.toStage5)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage6
  let h₂ := jetDoubleNullMetric4 J.toStage5
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage6 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (hc₂ p q).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage6) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let Ep : Vec4 → ℝ := fun u => Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  let Em : Vec4 → ℝ := fun u => Real.exp ((-1 : ℝ) * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) - 1
  obtain ⟨hEp_cd, _⟩ := stage6_exp_aux hJ 1
  change ContDiffOn ℝ 3 Ep (cylH4 v_lo v_hi) at hEp_cd
  obtain ⟨hEm_cd, hEm_H⟩ := stage6_exp_aux hJ (-1)
  change ContDiffOn ℝ 3 Em (cylH4 v_lo v_hi) at hEm_cd
  change ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
    Em w = 0 ∧ (∀ a : Fin 4, pderiv4 a Em w = 0) ∧
    pderiv4 0 (pderiv4 0 Em) w = 2 * (-1 : ℝ) * J.w2 w at hEm_H
  have h01_scale : ∀ u : Vec4, h₁ u 0 1 = (Ep u + 1) * h₂ u 0 1 ∧
      h₁ u 1 0 = (Ep u + 1) * h₂ u 1 0 := by
    intro u
    have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp_split : Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u) +
          1 / 2 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u))) =
        Real.exp (1 * (u 0 : ℝ) ^ 2 * J.w2 (projH4 u)) *
          Real.exp (2 * ((u 0 : ℝ) * J.w1 (projH4 u))) := by
      rw [← Real.exp_add]; congr 1; ring
    constructor <;>
    · simp only [h₁, h₂, Ep, jetDoubleNullMetric4, DoubleNullJetData4.toStage6,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0,
        doubleNullMetric4, jetOmega4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, mul_pow, hsq_exp, mul_zero, add_zero]
      rw [hexp_split]; ring
  let DΓ0 : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w σ a b =>
    if σ = 0 ∧ a = 0 ∧ b = 0 then 2 * J.w2 w else 0
  obtain ⟨hentry_other, hΓ_DΓ, hinv_row0⟩ := dGamma_jet_toStage6_sub_toStage5 hJ hΩ₀_pos hdet0_pos
  change ∀ {p q : Fin 4}, ¬((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
    (fun u => h₁ u p q) = fun u => h₂ u p q at hentry_other
  change ∀ w ∈ U, ∀ ρ : Fin 4, (h₁ w)⁻¹ 0 ρ = (Em w + 1) * (h₂ w)⁻¹ 0 ρ at hinv_row0
  have hw2_diff_z : DifferentiableAt ℝ J.w2 z :=
    (hJ.hw2.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hDΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => DΓ0 w σ a b) z := by
    intro σ a b
    dsimp only [DΓ0]
    by_cases h0 : σ = 0 ∧ a = 0 ∧ b = 0
    · simp only [h0, ↓reduceIte]; exact hw2_diff_z.const_mul 2
    · simp only [h0, ↓reduceIte]; exact differentiableAt_const 0
  refine ⟨?_, ?_⟩
  · intro μ ν hμ hν
    rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff μ hν]
    have hentry_eq : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → (fun u => h₁ u a b) = fun u => h₂ u a b := by
      intro a b ha hb
      apply hentry_other
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    have hΓ0_ev : (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
        fun w => Em w * christoffel4 h₂ w 0 ν μ := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        hinv_row0 w hw 1, hinv_row0 w hw 2, hinv_row0 w hw 3,
        hentry_eq hμ (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (1 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (2 : Fin 4) ≠ 0),
        hentry_eq hμ (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν (by decide : (3 : Fin 4) ≠ 0),
        hentry_eq hν hμ]
      ring
    have hΓ2_cd : ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w 0 ν μ) U :=
      contDiffOn_christoffel4_nat 2 hU_open hc₂ hdet₂ 0 ν μ
    have hp2_Γ : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        -2 * J.w2 z * christoffel4 h₂ z 0 ν μ := by
      obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hΓ0_ev
      have hev1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) =ᶠ[𝓝 z]
          fun w => pderiv4 0 Em w * christoffel4 h₂ w 0 ν μ +
            Em w * pderiv4 0 (fun u => christoffel4 h₂ u 0 ν μ) w := by
        filter_upwards [(hVo.inter hU_open).mem_nhds ⟨hzV, hz_U⟩] with w hw
        rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw.1) hVeq) 0]
        exact pderiv4_mul
          ((hEm_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hw.2))).differentiableAt (by norm_num))
          ((hΓ2_cd.contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num)) 0
      have hEm_at := hEm_cd.contDiffAt (hopen_cyl.mem_nhds hz)
      have hΓ2_at := hΓ2_cd.contDiffAt (hU_open.mem_nhds hz_U)
      have hdEm : DifferentiableAt ℝ Em z := hEm_at.differentiableAt (by norm_num)
      have hdΓ2 : DifferentiableAt ℝ (fun w => christoffel4 h₂ w 0 ν μ) z :=
        hΓ2_at.differentiableAt (by norm_num)
      have hdpEm : DifferentiableAt ℝ (pderiv4 0 Em) z :=
        (contDiffAt_pderiv4 (n := 1) 0 hEm_at (by norm_num)).differentiableAt one_ne_zero
      have hdpΓ2 : DifferentiableAt ℝ (pderiv4 0 (fun w => christoffel4 h₂ w 0 ν μ)) z :=
        (contDiffAt_pderiv4 (n := 1) 0 hΓ2_at (by norm_num)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_add (hdpEm.fun_mul hdΓ2) (hdEm.fun_mul hdpΓ2) 0,
        pderiv4_mul hdpEm hdΓ2 0, pderiv4_mul hdEm hdpΓ2 0,
        (hEm_H z hz hz0).1, (hEm_H z hz hz0).2.1 0, (hEm_H z hz hz0).2.2]
      ring
    have hD_zero : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => DΓ0 w c ν μ) z = 0 := by
      intro c hc
      have hfn : (fun w => DΓ0 w c ν μ) = fun _ => 0 := by ext w; simp [DΓ0, hc]
      rw [hfn, pderiv4_const]
    have hD_tr : ∀ σ : Fin 4, pderiv4 ν (fun w => DΓ0 w σ σ μ) z = 0 := by
      intro σ
      have hfn : (fun w => DΓ0 w σ σ μ) = fun _ => 0 := by ext w; simp [DΓ0, hμ]
      rw [hfn, pderiv4_const]
    rw [hp2_Γ, hD_zero 1 (by decide), hD_zero 2 (by decide), hD_zero 3 (by decide),
      Fin.sum_univ_four, hD_tr 0, hD_tr 1, hD_tr 2, hD_tr 3]
    simp only [Fin.sum_univ_four, DΓ0, Fin.isValue, Fin.reduceEq,
      hμ, hν, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  · rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
      (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff
      0 (by decide : (1 : Fin 4) ≠ 0)]
    -- Decompose `christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0` on `U` into two `O(u²) * O(u)` terms!
    let A_em : Vec4 → ℝ := Em
    let B_em : Vec4 → ℝ := fun w =>
      (1 / 2 : ℝ) * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w +
      (1 / 2 : ℝ) * jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w +
      (1 / 2 : ℝ) * jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w
    let A_u2 : Vec4 → ℝ := fun w => (w 0 : ℝ) ^ 2
    let B_u1 : Vec4 → ℝ := fun w =>
      -(1 / 2 : ℝ) * (jetBeta2 J.toStage5 w * pderiv4 2 J.w2 (projH4 w) +
        jetBeta3 J.toStage5 w * pderiv4 3 J.w2 (projH4 w))
    have hΓ010_ev : (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
        fun w => A_em w * B_em w + A_u2 w * B_u1 w := by
      filter_upwards [hU_open.mem_nhds hz_U] with w hw
      have hp := projH4_mem_cylH4.mpr (hU_sub hw)
      have hΩ2 : jetOmega4 J.toStage5 w ≠ 0 := ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
      change (h₂ w)⁻¹ = _ at hinv2
      have h20 : (h₂ w)⁻¹ 0 0 = 0 := by rw [hinv2]; simp [doubleNullInvMat4]
      have h10 : (h₁ w)⁻¹ 0 0 = 0 := by rw [hinv_row0 w hw 0, h20, mul_zero]
      have h2A : (h₂ w)⁻¹ 0 2 = jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 ∧
          (h₂ w)⁻¹ 0 3 = jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 := by
        rw [hinv2]; simp [doubleNullInvMat4]; constructor <;> ring
      have h1A : (h₁ w)⁻¹ 0 2 = jetBeta2 J.toStage5 w * (h₁ w)⁻¹ 0 1 ∧
          (h₁ w)⁻¹ 0 3 = jetBeta3 J.toStage5 w * (h₁ w)⁻¹ 0 1 := by
        rw [hinv_row0 w hw 2, hinv_row0 w hw 3, hinv_row0 w hw 1, h2A.1, h2A.2]
        constructor <;> ring
      have h01_cancel : (h₂ w)⁻¹ 0 1 * h₂ w 1 0 = 1 := by
        rw [hinv2]
        have hΩ2_sq : (jetOmega4 J.toStage5 w) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ2
        simp only [h₂, jetDoubleNullMetric4, doubleNullMetric4, doubleNullInvMat4,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        field_simp [hΩ2_sq]
      have hexp_cancel : (Em w + 1) * (Ep w + 1) = 1 := by
        have hmul : Real.exp ((-1 : ℝ) * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) *
            Real.exp (1 * (w 0 : ℝ) ^ 2 * J.w2 (projH4 w)) = 1 := by
          rw [← Real.exp_add]
          convert Real.exp_zero using 2
          ring
        dsimp only [Em, Ep]
        linear_combination hmul
      -- Compute `pderiv4 A (h₁ · 1 0) w` for `A ∈ {2, 3}`:
      have hpA_10 : ∀ {A : Fin 4}, A ≠ 0 →
          (h₁ w)⁻¹ 0 1 * pderiv4 A (fun u => h₁ u 1 0) w -
            (h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w =
          (w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w) := by
        intro A hA
        have hfn10 : (fun u => h₁ u 1 0) = fun u => (Ep u + 1) * h₂ u 1 0 := by
          ext u; exact (h01_scale u).2
        have hd_Ep1 : DifferentiableAt ℝ (fun u => Ep u + 1) w :=
          ((hEp_cd.contDiffAt (hopen_cyl.mem_nhds (hU_sub hw))).differentiableAt
            (by norm_num)).add_const 1
        have hd_h2 : DifferentiableAt ℝ (fun u => h₂ u 1 0) w :=
          ((hc₂ 1 0).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
        have hpA_Ep : pderiv4 A (fun u => Ep u + 1) w =
            (Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) := by
          have hw2_d : DifferentiableAt ℝ J.w2 (projH4 w) :=
            (hJ.hw2.contDiffAt (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
          have hline : (fun t : ℝ => Ep (w + t • basisVec4 A) + 1) =
              fun t : ℝ => Real.exp ((w 0 : ℝ) ^ 2 * J.w2 (projH4 w + t • basisVec4 A)) := by
            ext t
            have hb0 : basisVec4 A 0 = 0 := by fin_cases A <;> (try contradiction) <;> simp [basisVec4_apply]
            have hpr : projH4 (w + t • basisVec4 A) = projH4 w + t • basisVec4 A := by
              change projH4CLM (w + t • basisVec4 A) = _
              rw [map_add, map_smul, projH4CLM_basisVec4_ne_zero hA]
              rfl
            simp [Ep, hb0, hpr]
          have hd_t : HasDerivAt (fun t : ℝ => J.w2 (projH4 w + t • basisVec4 A))
              (pderiv4 A J.w2 (projH4 w)) 0 := by
            have hsh := hasDerivAt_shift_basisVec4 (projH4 w) A 0
            have h0s : projH4 w + (0 : ℝ) • basisVec4 A = projH4 w := by simp
            have hf' : HasFDerivAt J.w2 (fderiv ℝ J.w2 (projH4 w))
                (projH4 w + (0 : ℝ) • basisVec4 A) := by
              rw [h0s]; exact hw2_d.hasFDerivAt
            exact hf'.comp_hasDerivAt 0 hsh
          have hd_exp : HasDerivAt (fun t : ℝ => Ep (w + t • basisVec4 A) + 1)
              ((Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w))) 0 := by
            rw [hline]
            convert (hd_t.const_mul ((w 0 : ℝ) ^ 2)).exp using 1
            simp [Ep]
          exact pderiv4_eq_of_hasDerivAt hd_Ep1 hd_exp
        rw [hfn10, pderiv4_mul hd_Ep1 hd_h2 A, hpA_Ep, hinv_row0 w hw 1]
        calc
          (Em w + 1) * (h₂ w)⁻¹ 0 1 *
              ((Ep w + 1) * ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) * h₂ w 1 0 +
                (Ep w + 1) * pderiv4 A (fun u => h₂ u 1 0) w) -
              (h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w
            = ((Em w + 1) * (Ep w + 1)) * ((h₂ w)⁻¹ 0 1 * h₂ w 1 0) *
                ((w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w)) +
              (((Em w + 1) * (Ep w + 1)) - 1) * ((h₂ w)⁻¹ 0 1 * pderiv4 A (fun u => h₂ u 1 0) w) := by
              ring
          _ = (w 0 : ℝ) ^ 2 * pderiv4 A J.w2 (projH4 w) := by
              rw [hexp_cancel, h01_cancel]; ring
      have h0A_0 : ∀ (h : Sym2Field4), (∀ u, h u 0 2 = 0 ∧ h u 0 3 = 0 ∧ h u 0 1 = h u 1 0) →
          pderiv4 1 (fun u => h u 0 2) w = 0 ∧ pderiv4 1 (fun u => h u 0 3) w = 0 ∧
          pderiv4 1 (fun u => h u 0 1) w = pderiv4 1 (fun u => h u 1 0) w := by
        intro h hh
        have h2 : (fun u => h u 0 2) = fun _ => 0 := by ext u; exact (hh u).1
        have h3 : (fun u => h u 0 3) = fun _ => 0 := by ext u; exact (hh u).2.1
        have h01 : (fun u => h u 0 1) = fun u => h u 1 0 := by ext u; exact (hh u).2.2
        rw [h2, h3, h01]
        exact ⟨pderiv4_const 1 0 w, pderiv4_const 1 0 w, rfl⟩
      obtain ⟨h1_02, h1_03, h1_01⟩ := h0A_0 h₁ (fun u => by
        simp [h₁, jetDoubleNullMetric4, doubleNullMetric4])
      obtain ⟨h2_02, h2_03, h2_01⟩ := h0A_0 h₂ (fun u => by
        simp [h₂, jetDoubleNullMetric4, doubleNullMetric4])
      unfold christoffel4
      simp only [Fin.sum_univ_four, h10, h20, zero_mul, zero_add,
        h1_01, h2_01, h1_02, h2_02, h1_03, h2_03,
        @hentry_other 1 1 (by decide),
        @hentry_other 1 2 (by decide),
        @hentry_other 1 3 (by decide),
        h1A.1, h1A.2, h2A.1, h2A.2]
      have hp2 := hpA_10 (by decide : (2 : Fin 4) ≠ 0)
      have hp3 := hpA_10 (by decide : (3 : Fin 4) ≠ 0)
      dsimp only [A_em, B_em, A_u2, B_u1]
      have hrw1 : (h₁ w)⁻¹ 0 1 = (Em w + 1) * (h₂ w)⁻¹ 0 1 := hinv_row0 w hw 1
      linarith [congr_arg (fun t => -(1 / 2 : ℝ) * jetBeta2 J.toStage5 w * t) hp2,
        congr_arg (fun t => -(1 / 2 : ℝ) * jetBeta3 J.toStage5 w * t) hp3,
        show (1 / 2 : ℝ) * ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w -
              (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w) +
            (1 / 2 : ℝ) * jetBeta2 J.toStage5 w *
              ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w -
                (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w) +
            (1 / 2 : ℝ) * jetBeta3 J.toStage5 w *
              ((h₁ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w -
                (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w) =
            Em w * ((1 / 2 : ℝ) * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 1) w +
              (1 / 2 : ℝ) * jetBeta2 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 2) w +
              (1 / 2 : ℝ) * jetBeta3 J.toStage5 w * (h₂ w)⁻¹ 0 1 * pderiv4 0 (fun u => h₂ u 1 3) w) by
          rw [hrw1]; ring]
    -- Both `A_em * B_em` and `A_u2 * B_u1` have vanishing second `u`-derivative at `z`!
    have hAem_cd : ContDiffOn ℝ 2 A_em U := (hEm_cd.of_le (by norm_num)).mono hU_sub
    have hJ5_2 : JetDataContDiffOn4 2 v_lo v_hi J.toStage5 := (hJ.of_le (by norm_num)).toStage5
    have hu2_U := contDiffOn_coord4 (n := (2 : WithTop ℕ∞)) 0 U
    have hβ2_cd : ContDiffOn ℝ 2 (jetBeta2 J.toStage5) U := by
      unfold jetBeta2
      exact (((hu2_U.mul ((contDiffOn_comp_projH4 hJ5_2.hb12).mono hU_sub)).add
        ((contDiffOn_const.mul (hu2_U.pow 2)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb22).mono hU_sub))).add
        ((contDiffOn_const.mul (hu2_U.pow 3)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb32).mono hU_sub)))
    have hβ3_cd : ContDiffOn ℝ 2 (jetBeta3 J.toStage5) U := by
      unfold jetBeta3
      exact (((hu2_U.mul ((contDiffOn_comp_projH4 hJ5_2.hb13).mono hU_sub)).add
        ((contDiffOn_const.mul (hu2_U.pow 2)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb23).mono hU_sub))).add
        ((contDiffOn_const.mul (hu2_U.pow 3)).mul
          ((contDiffOn_comp_projH4 hJ5_2.hb33).mono hU_sub)))
    have hBem_cd : ContDiffOn ℝ 2 B_em U := by
      have hinv2_cd := contDiffOn_matrix_inv_entry4_nat 2 hU_open hc₂_2 hdet₂ 0 1
      have hp11 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 1)
      have hp12 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 2)
      have hp13 := contDiffOn_pderiv4_of_open 2 0 hU_open (hc₂ 1 3)
      exact (((contDiffOn_const.mul hinv2_cd).mul hp11).add
        (((contDiffOn_const.mul hβ2_cd).mul hinv2_cd).mul hp12)).add
        (((contDiffOn_const.mul hβ3_cd).mul hinv2_cd).mul hp13)
    have hAu2_cd : ContDiffOn ℝ 2 A_u2 U := hu2_U.pow 2
    have hBu1_cd : ContDiffOn ℝ 2 B_u1 U := by
      have hpw2_2 := (contDiffOn_comp_projH4 (contDiffOn_pderiv4_of_open 2 2 hopen_cyl hJ.hw2)).mono hU_sub
      have hpw2_3 := (contDiffOn_comp_projH4 (contDiffOn_pderiv4_of_open 2 3 hopen_cyl hJ.hw2)).mono hU_sub
      exact contDiffOn_const.mul ((hβ2_cd.mul hpw2_2).add (hβ3_cd.mul hpw2_3))
    have hp11_z : pderiv4 0 (fun u => h₂ u 1 1) z = 0 :=
      pderiv4_zero_jet_one_one (hJ.of_le (by norm_num)).toStage5 hz hz0
    have hBem_z : B_em z = 0 := by
      simp [B_em, hp11_z, jetBeta2, jetBeta3, hz0]
    have hBu1_z : B_u1 z = 0 := by
      simp [B_u1, jetBeta2, jetBeta3, hz0]
    have hAu2_1 : pderiv4 0 A_u2 z = 0 := by
      have heq : A_u2 = fun w => (w 0) ^ 2 * (1 : ℝ) := by ext w; simp [A_u2]
      rw [heq]
      exact ((jet_of_u_sq_mul hU_open contDiffOn_const).1 z hz_U hz0).2 0
    have hp2_010 : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0)) z = 0 := by
      obtain ⟨V, hVeq, hVo, hzV⟩ := eventually_nhds_iff.mp hΓ010_ev
      have hev1 : pderiv4 0 (fun w => christoffel4 h₁ w 0 1 0 - christoffel4 h₂ w 0 1 0) =ᶠ[𝓝 z]
          fun w => pderiv4 0 (fun u => A_em u * B_em u) w +
            pderiv4 0 (fun u => A_u2 u * B_u1 u) w := by
        filter_upwards [(hVo.inter hU_open).mem_nhds ⟨hzV, hz_U⟩] with w hw
        rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hw.1) hVeq) 0]
        exact pderiv4_add
          (((hAem_cd.mul hBem_cd).contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num))
          (((hAu2_cd.mul hBu1_cd).contDiffAt (hU_open.mem_nhds hw.2)).differentiableAt (by norm_num)) 0
      rw [pderiv4_eq_of_eventuallyEq hev1 0,
        pderiv4_add
          ((contDiffAt_pderiv4 (n := 1) 0 ((hAem_cd.mul hBem_cd).contDiffAt (hU_open.mem_nhds hz_U))
            (by norm_num)).differentiableAt one_ne_zero)
          ((contDiffAt_pderiv4 (n := 1) 0 ((hAu2_cd.mul hBu1_cd).contDiffAt (hU_open.mem_nhds hz_U))
            (by norm_num)).differentiableAt one_ne_zero) 0,
        pderiv4_zero_two_mul_vanish hU_open hAem_cd hBem_cd hz_U
          (hEm_H z hz hz0).1 ((hEm_H z hz hz0).2.1 0) hBem_z,
        pderiv4_zero_two_mul_vanish hU_open hAu2_cd hBu1_cd hz_U
          (by simp [A_u2, hz0]) hAu2_1 hBu1_z,
        add_zero]
    have hD_c : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => DΓ0 w c 1 0) z = 0 := by
      intro c hc
      have hfn : (fun w => DΓ0 w c 1 0) = fun _ => 0 := by ext w; simp [DΓ0, hc]
      rw [hfn, pderiv4_const]
    have hD_tr0 : pderiv4 1 (fun w => DΓ0 w 0 0 0) z = 2 * pderiv4 1 J.w2 z := by
      have hfn : (fun w => DΓ0 w 0 0 0) = fun w => 2 * J.w2 w := by ext w; simp [DΓ0]
      rw [hfn, pderiv4_const_mul hw2_diff_z 2 1]
    have hD_tr_ne : ∀ σ : Fin 4, σ ≠ 0 → pderiv4 1 (fun w => DΓ0 w σ σ 0) z = 0 := by
      intro σ hσ
      have hfn : (fun w => DΓ0 w σ σ 0) = fun _ => 0 := by ext w; simp [DΓ0, hσ]
      rw [hfn, pderiv4_const]
    have hsym_Γ2 : christoffel4 h₂ z 0 1 0 = christoffel4 h₂ z 0 0 1 := by
      have h10_01 : (fun u => h₂ u 1 0) = fun u => h₂ u 0 1 := by
        ext u; simp [h₂, jetDoubleNullMetric4, doubleNullMetric4]
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [h10_01]; ring
    rw [hp2_010, hD_c 1 (by decide), hD_c 2 (by decide), hD_c 3 (by decide),
      Fin.sum_univ_four, hD_tr0,
      hD_tr_ne 1 (by decide), hD_tr_ne 2 (by decide), hD_tr_ne 3 (by decide)]
    simp only [Fin.sum_univ_four, DΓ0, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, hsym_Γ2]
    ring

/-! #### 1D `u`-Ray Derivative Helpers and Tangential Stage-0 Christoffel Invariance -/

private lemma pderiv4_ne_zero_u_pow_mul_projH4 (k : ℕ) {c : Vec4 → ℝ} {z : Vec4}
    (hz0 : z 0 = 0) (hc : DifferentiableAt ℝ c z) {m : Fin 4} (hm : m ≠ 0) (t : ℝ) :
    pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k * c (projH4 u)) (z + t • basisVec4 0) =
      t ^ k * pderiv4 m c z := by
  have hp_wt : projH4 (z + t • basisVec4 0) = z := by
    rw [projH4_add_smul_basis0, projH4_eq_self hz0]
  have hc_wt : DifferentiableAt ℝ c (projH4 (z + t • basisVec4 0)) := by rwa [hp_wt]
  have hdf : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ k * c (projH4 u))
      (z + t • basisVec4 0) :=
    ((coordCLM4 0).differentiableAt.pow k).fun_mul (hc_wt.comp _ projH4CLM.differentiableAt)
  refine pderiv4_eq_of_hasDerivAt hdf ?_
  have hbm0 : basisVec4 m 0 = 0 := by
    fin_cases m <;> (try contradiction) <;> simp [basisVec4_apply]
  have hline : (fun s : ℝ =>
      (((z + t • basisVec4 0) + s • basisVec4 m) 0 : ℝ) ^ k *
        c (projH4 ((z + t • basisVec4 0) + s • basisVec4 m))) =
      fun s : ℝ => t ^ k * c (z + s • basisVec4 m) := by
    ext s
    have h0 : ((z + t • basisVec4 0) + s • basisVec4 m) 0 = t := by
      simp [hz0, hbm0, basisVec4_apply]
    have hpr : projH4 ((z + t • basisVec4 0) + s • basisVec4 m) = z + s • basisVec4 m := by
      change projH4CLM ((z + t • basisVec4 0) + s • basisVec4 m) = _
      rw [map_add, map_smul, projH4CLM_basisVec4_ne_zero hm]
      change projH4 (z + t • basisVec4 0) + s • basisVec4 m = _
      rw [hp_wt]
    rw [h0, hpr]
  rw [hline]
  have hsh := hasDerivAt_shift_basisVec4 z m 0
  have h0s : z + (0 : ℝ) • basisVec4 m = z := by simp
  have hc' : HasFDerivAt c (fderiv ℝ c z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hc.hasFDerivAt
  exact (hc'.comp_hasDerivAt 0 hsh).const_mul (t ^ k)

private lemma pderiv4_zero_eq_of_line {F : Vec4 → ℝ} {z : Vec4}
    (hF : DifferentiableAt ℝ F z) {c₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ 0)
    (hfg : (fun t : ℝ => F (z + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => c₁ * t + t ^ 2 * φ t) :
    pderiv4 0 F z = c₁ := by
  refine pderiv4_eq_of_hasDerivAt hF ?_
  have hd1 : HasDerivAt (fun t : ℝ => c₁ * t) c₁ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c₁
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 * φ t) 0 0 := by
    convert ht2.mul hφ.hasDerivAt using 1; simp
  have hd : HasDerivAt (fun t : ℝ => c₁ * t + t ^ 2 * φ t) c₁ 0 := by
    convert hd1.add hd2 using 1; ring
  exact hd.congr_of_eventuallyEq hfg

private lemma pderiv4_zero_two_eq_of_line {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {z : Vec4} (hz : z ∈ U)
    {c₂ α : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hfg : (fun t : ℝ => F (z + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => c₂ * t ^ 2 * Real.exp (α * t) + t ^ 3 * ψ t) :
    pderiv4 0 (pderiv4 0 F) z = 2 * c₂ := by
  let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hz_γ : γ 0 ∈ U := by simpa [γ] using hz
  have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hz_γ)
  let ψ' : ℝ → ℝ := fun t => fderiv ℝ ψ t 1
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
    fun t => (hψ.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt
  have hψ'_cd : ContDiff ℝ 1 ψ' :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hψ.fderiv_right (m := 1) (by norm_num))
  have hψ'_diff0 : DifferentiableAt ℝ ψ' 0 := hψ'_cd.differentiable one_ne_zero 0
  let p : ℝ → ℝ := fun t => c₂ * t ^ 2 * Real.exp (α * t) + t ^ 3 * ψ t
  let p' : ℝ → ℝ := fun t =>
    (2 * c₂ * t) * Real.exp (α * t) +
      t ^ 2 * (c₂ * α * Real.exp (α * t) + 3 * ψ t + t * ψ' t)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c₂ * s ^ 2) (c₂ * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul c₂
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (α * s)) (Real.exp (α * t) * (α * 1)) t :=
      ((hasDerivAt_id' t).const_mul α).exp
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t :=
      hasDerivAt_pow 3 t
    convert (h1.mul h2).add (h3.mul (hψ_d t)) using 1
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    dsimp only [p']
    ring
  have hF_d : ∀ t : ℝ, γ t ∈ U → HasDerivAt (fun s : ℝ => F (γ s)) (pderiv4 0 F (γ t)) t := by
    intro t htU
    have hdf : DifferentiableAt ℝ F (γ t) :=
      ((hF.contDiffAt (hU.mem_nhds htU)).differentiableAt (by norm_num))
    exact hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift_basisVec4 z 0 t)
  obtain ⟨W, hW_eq, hW_open, h0_W⟩ := eventually_nhds_iff.mp hfg
  have hev' : (fun t : ℝ => pderiv4 0 F (γ t)) =ᶠ[𝓝 (0 : ℝ)] p' := by
    filter_upwards [hW_open.mem_nhds h0_W, hγ_U] with t htW htU
    have hloc : (fun s : ℝ => F (γ s)) =ᶠ[𝓝 t] p :=
      Filter.eventually_of_mem (hW_open.mem_nhds htW) hW_eq
    exact (hF_d t htU).unique ((hp_deriv t).congr_of_eventuallyEq hloc)
  have hdpF : DifferentiableAt ℝ (pderiv4 0 F) z :=
    (contDiffAt_pderiv4 (n := 1) 0 (hF.contDiffAt (hU.mem_nhds hz))
      (by norm_num)).differentiableAt one_ne_zero
  refine pderiv4_eq_of_hasDerivAt hdpF ?_
  let φ₂ : ℝ → ℝ := fun t => c₂ * α * Real.exp (α * t) + 3 * ψ t + t * ψ' t
  have hφ₂_d : DifferentiableAt ℝ φ₂ 0 :=
    (((differentiableAt_id.const_mul α).exp.const_mul (c₂ * α)).add
      ((hψ.differentiable (by norm_num) 0).const_mul 3)).add
      (differentiableAt_id.fun_mul hψ'_diff0)
  have ha1 : HasDerivAt (fun t : ℝ => 2 * c₂ * t) (2 * c₂) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * c₂)
  have ha2 : HasDerivAt (fun t : ℝ => Real.exp (α * t)) α 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul α).exp
  have hd_a : HasDerivAt (fun t : ℝ => (2 * c₂ * t) * Real.exp (α * t)) (2 * c₂) 0 := by
    convert ha1.mul ha2 using 1; simp
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd_b : HasDerivAt (fun t : ℝ => t ^ 2 * φ₂ t) 0 0 := by
    convert ht2.mul hφ₂_d.hasDerivAt using 1; simp
  have hd_p' : HasDerivAt p' (2 * c₂) 0 := by
    convert hd_a.add hd_b using 1; ring
  exact hd_p'.congr_of_eventuallyEq hev'

/-- Tangential Christoffel invariance on `{u = 0}`: for any `J : DoubleNullJetData4`, every
Christoffel component on `{u = 0}` whose inverse-metric row `σ` and indices `(a, b)` do not probe
non-vanishing transverse `u`-derivatives agrees with `stage0Gamma4 J z σ a b`. -/
private lemma christoffel4_jet_tangential_eq_stage0 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) {σ a b : Fin 4}
    (hidx : (σ = 0 ∧ a ≠ 0 ∧ b ≠ 0) ∨
            (σ = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
            (σ = 1 ∧ a = 1 ∧ b = 1) ∨
            ((σ = 2 ∨ σ = 3) ∧ a ≠ 0 ∧ b ≠ 0)) :
    christoffel4 (jetDoubleNullMetric4 J) z σ a b = stage0Gamma4 J z σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J hu0, jetDoubleNullMetric4_at_zero J.toStage0 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hz_U hz0 σ a b
  dsimp only at hsub
  have hinv_z : (h₂ z)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 z := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hz0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos z hz)) (ne_of_gt (hdet0_pos z hz))
  have hd11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) z = 0 := by
    have hh2_0 : (fun u => h₂ u 1 1) = fun _ => 0 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    have hfn : (fun u => h₁ u 1 1 - h₂ u 1 1) = fun u => h₁ u 1 1 := by
      ext u; rw [congr_fun hh2_0 u, sub_zero]
    rw [hfn]
    exact pderiv4_zero_jet_one_one hJ hz hz0
  have h0_diff : christoffel4 h₁ z σ a b - christoffel4 h₂ z σ a b = 0 := by
    rw [hsub, hinv_z]
    rcases hidx with ⟨rfl, ha, hb⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨(rfl | rfl), ha, hb⟩
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, hd11]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
    · simp [Fin.sum_univ_four, doubleNullInvMat4, ha, hb]
  rw [sub_eq_zero.mp h0_diff]
  exact christoffel4_toStage0_on_H hJ hΩ₀_pos hdet0_pos hz hz0 σ a b

private lemma diffAt_div4 {f g : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) :
    DifferentiableAt ℝ (fun w => f w / g w) z := by
  have hginv : DifferentiableAt ℝ (fun w => (g w)⁻¹) z :=
    (HasFDerivAt.comp z (hasDerivAt_inv hne).hasFDerivAt hg.hasFDerivAt).differentiableAt
  simpa only [div_eq_mul_inv] using hf.fun_mul hginv

private lemma pderiv4_div_four_sq {P Ω : Vec4 → ℝ} {z : Vec4}
    (hP : DifferentiableAt ℝ P z) (hΩ : DifferentiableAt ℝ Ω z)
    (hΩ_ne : Ω z ≠ 0) (m : Fin 4) :
    pderiv4 m (fun w => P w / (4 * (Ω w) ^ 2)) z =
      (Ω z * pderiv4 m P z - 2 * P z * pderiv4 m Ω z) / (4 * (Ω z) ^ 3) := by
  have hden_d : DifferentiableAt ℝ (fun w => 4 * (Ω w) ^ 2) z :=
    (hΩ.pow 2).const_mul 4
  have hden_ne : 4 * (Ω z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  refine pderiv4_eq_of_hasDerivAt (diffAt_div4 hP hden_d hden_ne) ?_
  have hsh := hasDerivAt_shift_basisVec4 z m 0
  have h0s : z + (0 : ℝ) • basisVec4 m = z := by simp
  have hP' : HasFDerivAt P (fderiv ℝ P z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hP.hasFDerivAt
  have hΩ' : HasFDerivAt Ω (fderiv ℝ Ω z) (z + (0 : ℝ) • basisVec4 m) := by
    rw [h0s]; exact hΩ.hasFDerivAt
  have hdP : HasDerivAt (fun t : ℝ => P (z + t • basisVec4 m)) (pderiv4 m P z) 0 :=
    hP'.comp_hasDerivAt 0 hsh
  have hdΩ : HasDerivAt (fun t : ℝ => Ω (z + t • basisVec4 m)) (pderiv4 m Ω z) 0 :=
    hΩ'.comp_hasDerivAt 0 hsh
  have hdDen : HasDerivAt (fun t : ℝ => 4 * (Ω (z + t • basisVec4 m)) ^ 2)
      (8 * Ω z * pderiv4 m Ω z) 0 := by
    convert (hdΩ.pow 2).const_mul 4 using 1
    simp [h0s]; ring
  have hdiv := hdP.div hdDen (by simpa [h0s] using hden_ne)
  simp only [h0s] at hdiv
  convert hdiv using 1
  field_simp [hΩ_ne]
  ring

/-! #### Chain Step E (`J.toStage1` vs `J.toStage0`, solving Stage 1 `b1` via `P_A = -(g_{AB} b1^B)`) -/

/-- Lowered Stage-1 torsion covector component `P_2 = -(g22 b12 + g23 b13)`. -/
def stage1P2 (J : DoubleNullJetData4) (w : Vec4) : ℝ :=
  -(J.g22 w * J.b12 w + J.g23 w * J.b13 w)

/-- Lowered Stage-1 torsion covector component `P_3 = -(g23 b12 + g33 b13)`. -/
def stage1P3 (J : DoubleNullJetData4) (w : Vec4) : ℝ :=
  -(J.g23 w * J.b12 w + J.g33 w * J.b13 w)

private def stage1DeltaGamma4 (J : DoubleNullJetData4) (w : Vec4) (σ a b : Fin 4) : ℝ :=
  if σ = 0 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    -stage1P2 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 0 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    -stage1P3 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then
    stage1P2 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) then
    stage1P3 J w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 2 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then
    -J.b12 w / 2
  else if σ = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then
    -J.b13 w / 2
  else 0

private lemma christoffel4_toStage1_sub_toStage0_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage1) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w σ a b =
      stage1DeltaGamma4 J w σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage1 hu0, jetDoubleNullMetric4_at_zero J.toStage0 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hP2_c : ContDiffOn ℝ 1 (fun u => stage1P2 J (projH4 u)) (cylH4 v_lo v_hi) :=
    ((contDiffOn_comp_projH4 hJ.hg22).mul (contDiffOn_comp_projH4 hJ.hb12) |>.add
      ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb13))).neg
  have hP3_c : ContDiffOn ℝ 1 (fun u => stage1P3 J (projH4 u)) (cylH4 v_lo v_hi) :=
    ((contDiffOn_comp_projH4 hJ.hg23).mul (contDiffOn_comp_projH4 hJ.hb12) |>.add
      ((contDiffOn_comp_projH4 hJ.hg33).mul (contDiffOn_comp_projH4 hJ.hb13))).neg
  have hd0_12 : pderiv4 0 (fun u => h₁ u 1 2 - h₂ u 1 2) w = stage1P2 J w := by
    have hfn : (fun u => h₁ u 1 2 - h₂ u 1 2) = fun u => (u 0 : ℝ) * stage1P2 J (projH4 u) := by
      ext u
      simp [h₁, h₂, stage1P2, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, doubleNullMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
      ring
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl hP2_c w hw hw0).2 0
  have hd0_21 : pderiv4 0 (fun u => h₁ u 2 1 - h₂ u 2 1) w = stage1P2 J w := by
    have hfn : (fun u => h₁ u 2 1 - h₂ u 2 1) = fun u => h₁ u 1 2 - h₂ u 1 2 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_12]
  have hd0_13 : pderiv4 0 (fun u => h₁ u 1 3 - h₂ u 1 3) w = stage1P3 J w := by
    have hfn : (fun u => h₁ u 1 3 - h₂ u 1 3) = fun u => (u 0 : ℝ) * stage1P3 J (projH4 u) := by
      ext u
      simp [h₁, h₂, stage1P3, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
        DoubleNullJetData4.toStage0, doubleNullMetric4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33]
      ring
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl hP3_c w hw hw0).2 0
  have hd0_31 : pderiv4 0 (fun u => h₁ u 3 1 - h₂ u 3 1) w = stage1P3 J w := by
    have hfn : (fun u => h₁ u 3 1 - h₂ u 3 1) = fun u => h₁ u 1 3 - h₂ u 1 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_13]
  have hd0_11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) w = 0 := by
    have hfn : (fun u => h₁ u 1 1 - h₂ u 1 1) = fun u => h₁ u 1 1 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    rw [hfn]
    exact pderiv4_zero_jet_one_one hJ.toStage1 hw hw0
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then stage1P2 J w
        else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then stage1P3 J w
        else 0 := by
    intro p q
    by_cases h12 : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)
    · rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hd0_12, hd0_21]
    · simp only [h12, ↓reduceIte]
      by_cases h13 : (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)
      · rcases h13 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hd0_13, hd0_31]
      · simp only [h13, ↓reduceIte]
        by_cases h11 : p = 1 ∧ q = 1
        · rcases h11 with ⟨rfl, rfl⟩; exact hd0_11
        · have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
            ext u
            fin_cases p <;> fin_cases q <;>
              (try exact False.elim (h12 (by decide))) <;>
              (try exact False.elim (h13 (by decide))) <;>
              (try exact False.elim (h11 (by decide))) <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h₁, h₂,
                jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
                jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
                DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0, sub_self]
          rw [hfn, pderiv4_const]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage0 hw0]
    dsimp only [DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hsub, hinv_w]
  simp only [hd0_all]
  unfold stage1DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring

private lemma pderiv4_zero_christoffel4_toStage1_sub_toStage0_row0
    {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 1 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 1 1) z = 0 ∧
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 2 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 2 1) z =
      -(J.b12 z * pderiv4 1 J.g22 z + J.b13 z * pderiv4 1 J.g23 z) / (4 * (J.Ω₀ z) ^ 2) ∧
    pderiv4 0 (fun w => christoffel4 (jetDoubleNullMetric4 J.toStage1) w 0 3 1 -
      christoffel4 (jetDoubleNullMetric4 J.toStage0) w 0 3 1) z =
      -(J.b12 z * pderiv4 1 J.g23 z + J.b13 z * pderiv4 1 J.g33 z) / (4 * (J.Ω₀ z) ^ 2) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage0) hΩ₀_pos hw.2
  have hF_diff : ∀ ν : Fin 4,
      DifferentiableAt ℝ (fun w => christoffel4 h₁ w 0 ν 1 - christoffel4 h₂ w 0 ν 1) z :=
    fun ν =>
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₁ p q).of_le (by norm_num)) hdet₁
          0 ν 1).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).sub
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₂ p q).of_le (by norm_num)) hdet₂
          0 ν 1).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let Q1 : Vec4 → ℝ := fun y =>
    J.g22 y * (J.b12 y) ^ 2 + 2 * J.g23 y * J.b12 y * J.b13 y + J.g33 y * (J.b13 y) ^ 2
  have hQ1_d : DifferentiableAt ℝ Q1 z := by
    have hc : ContDiffOn ℝ 2 Q1 (cylH4 v_lo v_hi) :=
      ((hJ.hg22.mul (hJ.hb12.pow 2)).add
        (((contDiffOn_const.mul hJ.hg23).mul hJ.hb12).mul hJ.hb13)).add
        (hJ.hg33.mul (hJ.hb13.pow 2))
    exact (hc.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP2_d : DifferentiableAt ℝ (stage1P2 J) z :=
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP3_d : DifferentiableAt ℝ (stage1P3 J) z :=
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  -- Monomial representation of `h₁ u p q` for `p, q ∈ {1, 2, 3}`:
  have hh1_11 : (fun u => h₁ u 1 1) = fun u => (u 0 : ℝ) ^ 2 * Q1 (projH4 u) := by
    ext u; simp [h₁, Q1, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hh1_12 : (fun u => h₁ u 1 2) = fun u => (u 0 : ℝ) ^ 1 * stage1P2 J (projH4 u) := by
    ext u; simp [h₁, stage1P2, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hh1_21 : (fun u => h₁ u 2 1) = fun u => (u 0 : ℝ) ^ 1 * stage1P2 J (projH4 u) := by
    ext u; rw [← congr_fun hh1_12 u]; simp [h₁, jetDoubleNullMetric4, doubleNullMetric4]
  have hh1_13 : (fun u => h₁ u 1 3) = fun u => (u 0 : ℝ) ^ 1 * stage1P3 J (projH4 u) := by
    ext u; simp [h₁, stage1P3, jetDoubleNullMetric4, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hh1_31 : (fun u => h₁ u 3 1) = fun u => (u 0 : ℝ) ^ 1 * stage1P3 J (projH4 u) := by
    ext u; rw [← congr_fun hh1_13 u]; simp [h₁, jetDoubleNullMetric4, doubleNullMetric4]
  have hh1_22 : (fun u => h₁ u 2 2) = fun u => (u 0 : ℝ) ^ 0 * J.g22 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma22]
  have hh1_23 : (fun u => h₁ u 2 3) = fun u => (u 0 : ℝ) ^ 0 * J.g23 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma23]
  have hh1_32 : (fun u => h₁ u 3 2) = fun u => (u 0 : ℝ) ^ 0 * J.g23 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma23]
  have hh1_33 : (fun u => h₁ u 3 3) = fun u => (u 0 : ℝ) ^ 0 * J.g33 (projH4 u) := by
    ext u; simp [h₁, jetDoubleNullMetric4, DoubleNullJetData4.toStage1, doubleNullMetric4,
      jetGamma33]
  -- `christoffel4 h₂ w 0 ν 1 = 0` on `U` for all `ν ≠ 0`:
  have hΓ2_0 : ∀ {w : Vec4}, w ∈ U → ∀ {ν : Fin 4}, ν ≠ 0 → christoffel4 h₂ w 0 ν 1 = 0 := by
    intro w hw ν hν
    have hp := projH4_mem_cylH4.mpr (hU_sub hw)
    have hΩ2 : jetOmega4 J.toStage0 w ≠ 0 :=
      ne_of_gt (mul_pos (hΩ₀_pos _ hp) (Real.exp_pos _))
    have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage0) (β2 := jetBeta2 J.toStage0)
      (β3 := jetBeta3 J.toStage0) (γ22 := jetGamma22 J.toStage0) (γ23 := jetGamma23 J.toStage0)
      (γ33 := jetGamma33 J.toStage0) (z := w) hΩ2 (ne_of_gt hw.2.2.2)
    change (h₂ w)⁻¹ = _ at hinv2
    have hh2_11 : (fun u => h₂ u 1 1) = fun _ => 0 := by
      ext u; simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
        jetBeta2, jetBeta3]
    have hh2_ν1 : (fun u => h₂ u ν 1) = fun _ => 0 := by
      ext u; fin_cases ν <;> (try contradiction) <;>
        simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3]
    have hh2_1ν : (fun u => h₂ u 1 ν) = fun _ => 0 := by
      ext u; fin_cases ν <;> (try contradiction) <;>
        simp [h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage0, doubleNullMetric4,
          jetBeta2, jetBeta3]
    unfold christoffel4
    rw [hinv2]
    simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, jetBeta2, jetBeta3,
      DoubleNullJetData4.toStage0, mul_zero, zero_mul, add_zero, zero_add,
      hh2_11, hh2_ν1, hh2_1ν, pderiv4_const, sub_self]
  -- Row 0 of `(h₁ (z + t • basisVec4 0))⁻¹` for `z + t • basisVec4 0 ∈ U`:
  let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
  have hpz : projH4 z = z := projH4_eq_self hz0
  have hinv1_line : ∀ {t : ℝ}, γ t ∈ U →
      (h₁ (γ t))⁻¹ 0 0 = 0 ∧
      (h₁ (γ t))⁻¹ 0 1 = -(1 / (2 * (J.Ω₀ z) ^ 2)) ∧
      (h₁ (γ t))⁻¹ 0 2 = -(1 / (2 * (J.Ω₀ z) ^ 2)) * (t * J.b12 z) ∧
      (h₁ (γ t))⁻¹ 0 3 = -(1 / (2 * (J.Ω₀ z) ^ 2)) * (t * J.b13 z) := by
    intro t htU
    have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
    have hΩ1 : jetOmega4 J.toStage1 (γ t) ≠ 0 := by
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      exact ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
    have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage1) (β2 := jetBeta2 J.toStage1)
      (β3 := jetBeta3 J.toStage1) (γ22 := jetGamma22 J.toStage1) (γ23 := jetGamma23 J.toStage1)
      (γ33 := jetGamma33 J.toStage1) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
    change (h₁ (γ t))⁻¹ = _ at hinv1
    rw [hinv1]
    simp [γ, doubleNullInvMat4, jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage1,
      projH4_add_smul_basis0, hpz, basisVec4_apply, hz0]
  refine ⟨?_, ?_, ?_⟩
  · refine pderiv4_zero_eq_of_line (hF_diff 1)
      (φ := fun t => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 Q1 z + J.b12 z * (2 * pderiv4 1 (stage1P2 J) z - t * pderiv4 2 Q1 z) +
          J.b13 z * (2 * pderiv4 1 (stage1P3 J) z - t * pderiv4 3 Q1 z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (1 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_13]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring
  · refine pderiv4_zero_eq_of_line (hF_diff 2)
      (φ := fun _ => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 2 Q1 z + J.b13 z * (pderiv4 2 (stage1P3 J) z - pderiv4 3 (stage1P2 J) z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (2 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_21, hh1_13, hh1_22, hh1_23]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg22_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg23_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring
  · refine pderiv4_zero_eq_of_line (hF_diff 3)
      (φ := fun _ => -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 3 Q1 z + J.b12 z * (pderiv4 3 (stage1P2 J) z - pderiv4 2 (stage1P3 J) z)))
      (by fun_prop) ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ2_0 htU (by decide : (3 : Fin 4) ≠ 0), sub_zero]
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hinv1_line htU
    unfold christoffel4
    simp only [Fin.sum_univ_four]
    change (1 / 2 : ℝ) * _ = _
    rw [hi0, hi1, hi2, hi3, hh1_11, hh1_12, hh1_13, hh1_31, hh1_32, hh1_33]
    rw [pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hQ1_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (2 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP3_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hP2_d (by decide : (3 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg23_d (by decide : (1 : Fin 4) ≠ 0) t,
      pderiv4_ne_zero_u_pow_mul_projH4 0 hz0 hg33_d (by decide : (1 : Fin 4) ≠ 0) t]
    ring

/-- **Chain Step E (`J.toStage1` vs `J.toStage0` along `{u = 0}`)**:
Introducing Stage-1 torsion `(b12, b13)` leaves `Ric_{1 1}` invariant (`0`) and shifts `Ric_{1 2}`
and `Ric_{1 3}` by two completely decoupled scalar linear `v`-transport operators in
`stage1P2 J = -(g22 b12 + g23 b13)` and `stage1P3 J = -(g23 b12 + g33 b13)`. -/
theorem ricci4_jet_toStage1_sub_toStage0 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 1 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 = 0 ∧
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 2 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 2 =
      (1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P2 J) z +
          (-2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z +
            (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
              2 * J.g23 z * pderiv4 1 J.g23 z) /
            (2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2))) * stage1P2 J z) ∧
    ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 3 -
      ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 3 =
      (1 / (4 * (J.Ω₀ z) ^ 2)) *
        (pderiv4 1 (stage1P3 J) z +
          (-2 * pderiv4 1 J.Ω₀ z / J.Ω₀ z +
            (J.g33 z * pderiv4 1 J.g22 z + J.g22 z * pderiv4 1 J.g33 z -
              2 * J.g23 z * pderiv4 1 J.g23 z) /
            (2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2))) * stage1P3 J z) := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage1 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage0
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage1).inter (isOpen_jetDoubleNullDomain4 hJ.toStage0)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage1
  let h₂ := jetDoubleNullMetric4 J.toStage0
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage0 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage0) hΩ₀_pos hw.2
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b = stage1DeltaGamma4 J w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage1_sub_toStage0_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP2_d : DifferentiableAt ℝ (stage1P2 J) z :=
    (((hJ.hg22.mul hJ.hb12).add (hJ.hg23.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hP3_d : DifferentiableAt ℝ (stage1P3 J) z :=
    (((hJ.hg23.mul hJ.hb12).add (hJ.hg33.mul hJ.hb13)).neg.contDiffAt
      (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb12_d : DifferentiableAt ℝ J.b12 z :=
    (hJ.hb12.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb13_d : DifferentiableAt ℝ J.b13 z :=
    (hJ.hb13.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdet_ne' : J.g33 z * J.g22 z - (J.g23 z) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 z)]; exact hdet_ne
  have hden_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hden_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hΔΓ_diff : ∀ σ a b : Fin 4, DifferentiableAt ℝ (fun w => stage1DeltaGamma4 J w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage1DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hP2_d.neg hden_d hden_ne
      | exact diffAt_div4 hP3_d.neg hden_d hden_ne
      | exact diffAt_div4 hP2_d hden_d hden_ne
      | exact diffAt_div4 hP3_d hden_d hden_ne
      | exact diffAt_div4 hb12_d.neg (differentiableAt_const 2) two_ne_zero
      | exact diffAt_div4 hb13_d.neg (differentiableAt_const 2) two_ne_zero
  obtain ⟨hp0_11, hp0_21, hp0_31⟩ :=
    pderiv4_zero_christoffel4_toStage1_sub_toStage0_row0 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0
  have hΓ2_eq : ∀ σ a b : Fin 4, christoffel4 h₂ z σ a b = stage0Gamma4 J z σ a b :=
    fun σ a b => christoffel4_toStage0_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hdet0_pos hz hz0 σ a b
  have hΔ_tr1 : ∀ (ν σ : Fin 4), pderiv4 ν (fun w => stage1DeltaGamma4 J w σ σ 1) z = 0 := by
    intro ν σ
    have hfn : (fun w => stage1DeltaGamma4 J w σ σ 1) = fun _ => 0 := by
      ext w; fin_cases σ <;> simp [stage1DeltaGamma4]
    rw [hfn, pderiv4_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (1 : Fin 4) ≠ 0)]
    have hc_0 : ∀ c : Fin 4, c ≠ 0 → pderiv4 c (fun w => stage1DeltaGamma4 J w c 1 1) z = 0 := by
      intro c hc
      have hfn : (fun w => stage1DeltaGamma4 J w c 1 1) = fun _ => 0 := by
        ext w; fin_cases c <;> (try contradiction) <;> simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_11, hc_0 1 (by decide), hc_0 2 (by decide), hc_0 3 (by decide),
      Fin.sum_univ_four, hΔ_tr1 1 0, hΔ_tr1 1 1, hΔ_tr1 1 2, hΔ_tr1 1 3]
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (2 : Fin 4) ≠ 0)]
    have hc_1 : pderiv4 1 (fun w => stage1DeltaGamma4 J w 1 2 1) z =
        (J.Ω₀ z * pderiv4 1 (stage1P2 J) z - 2 * stage1P2 J z * pderiv4 1 J.Ω₀ z) /
          (4 * (J.Ω₀ z) ^ 3) := by
      have hfn : (fun w => stage1DeltaGamma4 J w 1 2 1) =
          fun w => stage1P2 J w / (4 * (J.Ω₀ w) ^ 2) := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_div_four_sq hP2_d hΩ_d hΩ_ne 1]
    have hc_2 : pderiv4 2 (fun w => stage1DeltaGamma4 J w 2 2 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 2 2 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    have hc_3 : pderiv4 3 (fun w => stage1DeltaGamma4 J w 3 2 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 3 2 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_21, hc_1, hc_2, hc_3,
      Fin.sum_univ_four, hΔ_tr1 2 0, hΔ_tr1 2 1, hΔ_tr1 2 2, hΔ_tr1 2 3]
    set dP2 := pderiv4 1 (stage1P2 J) z
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
    ring
  · rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff
      1 (by decide : (3 : Fin 4) ≠ 0)]
    have hc_1 : pderiv4 1 (fun w => stage1DeltaGamma4 J w 1 3 1) z =
        (J.Ω₀ z * pderiv4 1 (stage1P3 J) z - 2 * stage1P3 J z * pderiv4 1 J.Ω₀ z) /
          (4 * (J.Ω₀ z) ^ 3) := by
      have hfn : (fun w => stage1DeltaGamma4 J w 1 3 1) =
          fun w => stage1P3 J w / (4 * (J.Ω₀ w) ^ 2) := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_div_four_sq hP3_d hΩ_d hΩ_ne 1]
    have hc_2 : pderiv4 2 (fun w => stage1DeltaGamma4 J w 2 3 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 2 3 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    have hc_3 : pderiv4 3 (fun w => stage1DeltaGamma4 J w 3 3 1) z = 0 := by
      have hfn : (fun w => stage1DeltaGamma4 J w 3 3 1) = fun _ => 0 := by
        ext w; simp [stage1DeltaGamma4]
      rw [hfn, pderiv4_const]
    rw [hp0_31, hc_1, hc_2, hc_3,
      Fin.sum_univ_four, hΔ_tr1 3 0, hΔ_tr1 3 1, hΔ_tr1 3 2, hΔ_tr1 3 3]
    set dP3 := pderiv4 1 (stage1P3 J) z
    simp only [Fin.sum_univ_four, hΓ2_eq, stage1DeltaGamma4, stage0Gamma4, stage0MetricDeriv4,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
    try unfold stage1P2 stage1P3
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
    ring

/-! #### Shared Stage-2 / Stage-5b Transverse Shear Algebra and Chain Steps D1 & D2 -/

private lemma pderiv4_ne_zero_u_pow_mul_general (k : ℕ) {G : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) {z : Vec4} (hz0 : z 0 = 0)
    {m : Fin 4} (hm : m ≠ 0) {t : ℝ} (ht : z + t • basisVec4 0 ∈ U) :
    pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k * G u) (z + t • basisVec4 0) =
      t ^ k * pderiv4 m G (z + t • basisVec4 0) := by
  have hdG : DifferentiableAt ℝ G (z + t • basisVec4 0) :=
    (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  have hdu : DifferentiableAt ℝ (fun u : Vec4 => (u 0 : ℝ) ^ k) (z + t • basisVec4 0) :=
    (coordCLM4 0).differentiableAt.pow k
  have hpu : pderiv4 m (fun u : Vec4 => (u 0 : ℝ) ^ k) (z + t • basisVec4 0) = 0 := by
    refine pderiv4_eq_of_hasDerivAt hdu ?_
    have hbm0 : basisVec4 m 0 = 0 := by
      fin_cases m <;> (try contradiction) <;> simp [basisVec4_apply]
    have hconst : (fun s : ℝ => (((z + t • basisVec4 0) + s • basisVec4 m) 0 : ℝ) ^ k) =
        fun _ => t ^ k := by
      ext s; simp [hz0, hbm0, basisVec4_apply]
    rw [hconst]; exact hasDerivAt_const 0 (t ^ k)
  rw [pderiv4_mul hdu hdG m, hpu]
  simp [hz0, basisVec4_apply]

/-- Closed-form Christoffel shift tensor on `{u = 0}` produced by shifting `γ_{AB}` by `u m_{AB}`
(at order `u⁰` in `Γ`) or by `(1/2) u² m_{AB}` (at order `u¹` in `∂_u Γ`). -/
private def stage2DeltaGamma4 (J : DoubleNullJetData4) (m22 m23 m33 : Vec4 → ℝ)
    (w : Vec4) (σ a b : Fin 4) : ℝ :=
  let Δ₀ := J.g22 w * J.g33 w - (J.g23 w) ^ 2
  if σ = 1 ∧ a = 2 ∧ b = 2 then m22 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) then m23 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 1 ∧ a = 3 ∧ b = 3 then m33 w / (4 * (J.Ω₀ w) ^ 2)
  else if σ = 2 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    (J.g33 w * m22 w - J.g23 w * m23 w) / (2 * Δ₀)
  else if σ = 2 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    (J.g33 w * m23 w - J.g23 w * m33 w) / (2 * Δ₀)
  else if σ = 3 ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
    (-J.g23 w * m22 w + J.g22 w * m23 w) / (2 * Δ₀)
  else if σ = 3 ∧ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) then
    (-J.g23 w * m23 w + J.g22 w * m33 w) / (2 * Δ₀)
  else 0

/-- Linear first-order `v`-transport operator governing both Stage-2 incoming shear `k_{AB}` in
`Ric_{AB}(0)` and Stage-5b second-order transverse metric `h_{AB}` in `∂_u Ric_{AB}(0)`. -/
def stage2RicOp (J : DoubleNullJetData4) (m22 m23 m33 : Vec4 → ℝ)
    (z : Vec4) (μ ν : Fin 4) : ℝ :=
  let Δ₀ := J.g22 z * J.g33 z - (J.g23 z) ^ 2
  if μ = 2 ∧ ν = 2 then
    (4 * Δ₀ * pderiv4 1 m22 z +
      J.g22 z * m22 z * pderiv4 1 J.g33 z -
      4 * J.g22 z * m23 z * pderiv4 1 J.g23 z +
      J.g22 z * m33 z * pderiv4 1 J.g22 z +
      2 * J.g23 z * m22 z * pderiv4 1 J.g23 z +
      2 * J.g23 z * m23 z * pderiv4 1 J.g22 z -
      2 * J.g33 z * m22 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then
    (4 * Δ₀ * pderiv4 1 m23 z -
      J.g22 z * m23 z * pderiv4 1 J.g33 z -
      J.g22 z * m33 z * pderiv4 1 J.g23 z +
      2 * J.g23 z * m22 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m33 z * pderiv4 1 J.g22 z -
      J.g33 z * m22 z * pderiv4 1 J.g23 z -
      J.g33 z * m23 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else if μ = 3 ∧ ν = 3 then
    (4 * Δ₀ * pderiv4 1 m33 z -
      2 * J.g22 z * m33 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m23 z * pderiv4 1 J.g33 z +
      2 * J.g23 z * m33 z * pderiv4 1 J.g23 z +
      J.g33 z * m22 z * pderiv4 1 J.g33 z -
      4 * J.g33 z * m23 z * pderiv4 1 J.g23 z +
      J.g33 z * m33 z * pderiv4 1 J.g22 z) / (8 * Δ₀ * (J.Ω₀ z) ^ 2)
  else 0
private lemma stage2DeltaGamma4_ricci_algebra {J : DoubleNullJetData4}
    {m22 m23 m33 : Vec4 → ℝ} {z : Vec4}
    (hΩ_d : DifferentiableAt ℝ J.Ω₀ z)
    (hm22_d : DifferentiableAt ℝ m22 z)
    (hm23_d : DifferentiableAt ℝ m23 z)
    (hm33_d : DifferentiableAt ℝ m33 z)
    (hΩ_ne : J.Ω₀ z ≠ 0)
    (hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0)
    {Γ_bg : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hΓ_bg : ∀ {σ a b : Fin 4},
      ((σ = 0 ∧ a ≠ 0 ∧ b ≠ 0) ∨
       (σ = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
       (σ = 1 ∧ a = 1 ∧ b = 1) ∨
       ((σ = 2 ∨ σ = 3) ∧ a ≠ 0 ∧ b ≠ 0)) →
      Γ_bg σ a b = stage0Gamma4 J z σ a b)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    (if μ = 2 ∧ ν = 2 then pderiv4 1 m22 z / (4 * (J.Ω₀ z) ^ 2)
     else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 m23 z / (4 * (J.Ω₀ z) ^ 2)
     else if μ = 3 ∧ ν = 3 then pderiv4 1 m33 z / (4 * (J.Ω₀ z) ^ 2)
     else 0) +
    pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 ν μ) z +
    pderiv4 2 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) z +
    pderiv4 3 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) z -
    (∑ σ : Fin 4, pderiv4 ν (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) z) +
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      ((stage2DeltaGamma4 J m22 m23 m33 z σ σ lam * Γ_bg lam ν μ +
          Γ_bg σ σ lam * stage2DeltaGamma4 J m22 m23 m33 z lam ν μ) -
       (stage2DeltaGamma4 J m22 m23 m33 z σ ν lam * Γ_bg lam σ μ +
          Γ_bg σ ν lam * stage2DeltaGamma4 J m22 m23 m33 z lam σ μ)) =
    stage2RicOp J m22 m23 m33 z μ ν := by
  have hp2 : pderiv4 2 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) z = 0 := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 2 ν μ) = fun _ => 0 := by
      ext w; simp [stage2DeltaGamma4, hμ, hν]
    rw [hfn, pderiv4_const]
  have hp3 : pderiv4 3 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) z = 0 := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 3 ν μ) = fun _ => 0 := by
      ext w; simp [stage2DeltaGamma4, hμ, hν]
    rw [hfn, pderiv4_const]
  have htr : ∀ σ : Fin 4, pderiv4 ν (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) z = 0 := by
    intro σ
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w σ σ μ) = fun _ => 0 := by
      ext w; fin_cases σ <;> simp [stage2DeltaGamma4, hμ]
    rw [hfn, pderiv4_const]
  rw [hp2, hp3, Fin.sum_univ_four, htr 0, htr 1, htr 2, htr 3]
  have hp1_22 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 2) z =
      (J.Ω₀ z * pderiv4 1 m22 z - 2 * m22 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 2) =
        fun w => m22 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm22_d hΩ_d hΩ_ne 1]
  have hp1_23 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 3) z =
      (J.Ω₀ z * pderiv4 1 m23 z - 2 * m23 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 2 3) =
        fun w => m23 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm23_d hΩ_d hΩ_ne 1]
  have hp1_32 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 2) z =
      (J.Ω₀ z * pderiv4 1 m23 z - 2 * m23 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 2) =
        fun w => m23 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm23_d hΩ_d hΩ_ne 1]
  have hp1_33 : pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 3) z =
      (J.Ω₀ z * pderiv4 1 m33 z - 2 * m33 z * pderiv4 1 J.Ω₀ z) / (4 * (J.Ω₀ z) ^ 3) := by
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 3 3) =
        fun w => m33 w / (4 * (J.Ω₀ w) ^ 2) := by ext w; simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_div_four_sq hm33_d hΩ_d hΩ_ne 1]
  have hp1_1 : ∀ a b : Fin 4, a = 1 ∨ b = 1 →
      pderiv4 1 (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 a b) z = 0 := by
    intro a b hab
    have hfn : (fun w => stage2DeltaGamma4 J m22 m23 m33 w 1 a b) = fun _ => 0 := by
      ext w
      rcases hab with rfl | rfl
      · fin_cases b <;> simp [stage2DeltaGamma4]
      · fin_cases a <;> simp [stage2DeltaGamma4]
    rw [hfn, pderiv4_const]
  -- Pre-rewrite all needed `Γ_bg` entries to `stage0Gamma4`:
  have hdet_ne' : J.g33 z * J.g22 z - (J.g23 z) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 z)]; exact hdet_ne
  have hbg_001 : Γ_bg 0 0 1 = stage0Gamma4 J z 0 0 1 := hΓ_bg (by decide)
  have hbg_111 : Γ_bg 1 1 1 = stage0Gamma4 J z 1 1 1 := hΓ_bg (by decide)
  have hbg_0 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 0 a b = stage0Gamma4 J z 0 a b :=
    fun a b ha hb => hΓ_bg (Or.inl ⟨rfl, ha, hb⟩)
  have hbg_2 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 2 a b = stage0Gamma4 J z 2 a b :=
    fun a b ha hb => hΓ_bg (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, ha, hb⟩)))
  have hbg_3 : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → Γ_bg 3 a b = stage0Gamma4 J z 3 a b :=
    fun a b ha hb => hΓ_bg (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, ha, hb⟩)))
  fin_cases μ <;> fin_cases ν <;> (try contradiction)
  · -- (1, 1)
    simp only [Fin.mk_one]
    rw [hp1_1 1 1 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 1 (by decide) (by decide), hbg_0 2 1 (by decide) (by decide),
      hbg_0 3 1 (by decide) (by decide), hbg_0 1 2 (by decide) (by decide),
      hbg_0 1 3 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (1, 2)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 2 1 (Or.inr rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 2 1 (by decide) (by decide), hbg_0 3 1 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (1, 3)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 3 1 (Or.inr rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 2 1 (by decide) (by decide), hbg_0 3 1 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (2, 1)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 1 2 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 2 (by decide) (by decide), hbg_0 1 3 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (2, 2)
    simp only [Fin.reduceFinMk]
    rw [hp1_22]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (2, 3)
    simp only [Fin.reduceFinMk]
    rw [hp1_32]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (3, 1)
    simp only [Fin.mk_one, Fin.reduceFinMk]
    rw [hp1_1 1 3 (Or.inl rfl)]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_0 1 2 (by decide) (by decide), hbg_0 1 3 (by decide) (by decide),
      hbg_2 1 1 (by decide) (by decide), hbg_3 1 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · -- (3, 2)
    simp only [Fin.reduceFinMk]
    rw [hp1_23]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 2 (by decide) (by decide), hbg_3 1 2 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring
  · -- (3, 3)
    simp only [Fin.reduceFinMk]
    rw [hp1_33]
    simp only [Fin.sum_univ_four, stage2DeltaGamma4, stage2RicOp,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      hbg_001, hbg_111,
      hbg_0 2 2 (by decide) (by decide), hbg_0 2 3 (by decide) (by decide),
      hbg_0 3 2 (by decide) (by decide), hbg_0 3 3 (by decide) (by decide),
      hbg_2 2 1 (by decide) (by decide), hbg_3 3 1 (by decide) (by decide),
      hbg_2 1 3 (by decide) (by decide), hbg_3 1 3 (by decide) (by decide),
      hbg_2 3 1 (by decide) (by decide), hbg_3 2 1 (by decide) (by decide),
      stage0Gamma4, stage0MetricDeriv4, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, inv_eq_one_div]
    field_simp [hΩ_ne, hdet_ne, hdet_ne']; ring

/-! #### Chain Step D1 (`J.toStage2` vs `J.toStage1`, solving Stage 2 `k1`) -/

private lemma christoffel4_toStage2_sub_toStage1_on_H {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 1 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (hw0 : w 0 = 0) (σ a b : Fin 4) :
    christoffel4 (jetDoubleNullMetric4 J.toStage2) w σ a b -
      christoffel4 (jetDoubleNullMetric4 J.toStage1) w σ a b =
      stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage2 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage1
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage2).inter (isOpen_jetDoubleNullDomain4 hJ.toStage1)
  have hw_U : w ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw),
     mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22_pos w hw) (hdet0_pos w hw)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hu => hu.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage2
  let h₂ := jetDoubleNullMetric4 J.toStage1
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₁ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun u => h₂ u p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have h0_eq : ∀ u ∈ U, u 0 = 0 → h₁ u = h₂ u := by
    intro u _ hu0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage2 hu0, jetDoubleNullMetric4_at_zero J.toStage1 hu0]
    rfl
  have hsub := christoffel4_sub_on_H_of_jet0_eq hU_open hc₁ hc₂ h0_eq hw_U hw0 σ a b
  dsimp only at hsub
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd0_22 : pderiv4 0 (fun u => h₁ u 2 2 - h₂ u 2 2) w = J.k22 w := by
    have hfn : (fun u => h₁ u 2 2 - h₂ u 2 2) = fun u => (u 0 : ℝ) * J.k22 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma22]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk22) w hw hw0).2 0
  have hd0_23 : pderiv4 0 (fun u => h₁ u 2 3 - h₂ u 2 3) w = J.k23 w := by
    have hfn : (fun u => h₁ u 2 3 - h₂ u 2 3) = fun u => (u 0 : ℝ) * J.k23 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk23) w hw hw0).2 0
  have hd0_32 : pderiv4 0 (fun u => h₁ u 3 2 - h₂ u 3 2) w = J.k23 w := by
    have hfn : (fun u => h₁ u 3 2 - h₂ u 3 2) = fun u => h₁ u 2 3 - h₂ u 2 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_23]
  have hd0_33 : pderiv4 0 (fun u => h₁ u 3 3 - h₂ u 3 3) w = J.k33 w := by
    have hfn : (fun u => h₁ u 3 3 - h₂ u 3 3) = fun u => (u 0 : ℝ) * J.k33 (projH4 u) := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
        DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma33]
    rw [hfn]
    simpa [hpw] using (pderiv4_of_u_mul hopen_cyl (contDiffOn_comp_projH4 hJ.hk33) w hw hw0).2 0
  have hd0_11 : pderiv4 0 (fun u => h₁ u 1 1 - h₂ u 1 1) w = 0 := by
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u 1 1) w :=
      ((hc₁ 1 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u 1 1) w :=
      ((hc₂ 1 1).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    rw [pderiv4_sub hd1 hd2 0, pderiv4_zero_jet_one_one hJ.toStage2 hw hw0,
      pderiv4_zero_jet_one_one hJ.toStage1 hw hw0, sub_self]
  have hd0_12 : pderiv4 0 (fun u => h₁ u 1 2 - h₂ u 1 2) w = 0 := by
    have hd : DifferentiableAt ℝ (fun u => h₁ u 1 2 - h₂ u 1 2) w :=
      (((hc₁ 1 2).sub (hc₂ 1 2)).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    refine pderiv4_zero_eq_of_line (c₁ := 0)
      (φ := fun _ => -(J.k22 w * J.b12 w + J.k23 w * J.b13 w)) hd (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23,
      projH4_add_smul_basis0, hpw, basisVec4_apply, hw0]
    ring
  have hd0_21 : pderiv4 0 (fun u => h₁ u 2 1 - h₂ u 2 1) w = 0 := by
    have hfn : (fun u => h₁ u 2 1 - h₂ u 2 1) = fun u => h₁ u 1 2 - h₂ u 1 2 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_12]
  have hd0_13 : pderiv4 0 (fun u => h₁ u 1 3 - h₂ u 1 3) w = 0 := by
    have hd : DifferentiableAt ℝ (fun u => h₁ u 1 3 - h₂ u 1 3) w :=
      (((hc₁ 1 3).sub (hc₂ 1 3)).contDiffAt (hU_open.mem_nhds hw_U)).differentiableAt one_ne_zero
    refine pderiv4_zero_eq_of_line (c₁ := 0)
      (φ := fun _ => -(J.k23 w * J.b12 w + J.k33 w * J.b13 w)) hd (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
      doubleNullMetric4, jetBeta2, jetBeta3, jetGamma23, jetGamma33,
      projH4_add_smul_basis0, hpw, basisVec4_apply, hw0]
    ring
  have hd0_31 : pderiv4 0 (fun u => h₁ u 3 1 - h₂ u 3 1) w = 0 := by
    have hfn : (fun u => h₁ u 3 1 - h₂ u 3 1) = fun u => h₁ u 1 3 - h₂ u 1 3 := by
      ext u; simp [h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
    rw [hfn, hd0_13]
  have hd0_all : ∀ p q : Fin 4,
      pderiv4 0 (fun u => h₁ u p q - h₂ u p q) w =
        if p = 2 ∧ q = 2 then J.k22 w
        else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then J.k23 w
        else if p = 3 ∧ q = 3 then J.k33 w
        else 0 := by
    intro p q
    by_cases hpq0 : p = 0 ∨ q = 0
    · have hfn : (fun u => h₁ u p q - h₂ u p q) = fun _ => 0 := by
        ext u
        rcases hpq0 with rfl | rfl
        · fin_cases q <;> simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetOmega4]
        · fin_cases p <;> simp [h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetOmega4]
      rcases hpq0 with rfl | rfl <;>
        simp [hfn, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction) <;>
        simp [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          hd0_11, hd0_12, hd0_21, hd0_13, hd0_31, hd0_22, hd0_23, hd0_32, hd0_33]
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage1 hw0]
    dsimp only [DoubleNullJetData4.toStage1]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw)) (ne_of_gt (hdet0_pos w hw))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hsub, hinv_w]
  simp only [hd0_all]
  unfold stage2DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring
/-- **Chain Step D1 (`J.toStage2` vs `J.toStage1` along `{u = 0}`)**:
Introducing Stage-2 incoming shear `(k22, k23, k33)` leaves `Ric_{1 1}`, `Ric_{1 2}`, `Ric_{1 3}`
(and `Ric_{2 1}`, `Ric_{3 1}`) invariant (`0`), and shifts `Ric_{A B}` (`A, B ∈ {2, 3}`) by the
first-order `v`-transport operator `stage2RicOp J J.k22 J.k23 J.k33 z A B`. -/
theorem ricci4_jet_toStage2_sub_toStage1 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage2) z μ ν -
      ricci4 (jetDoubleNullMetric4 J.toStage1) z μ ν =
      stage2RicOp J J.k22 J.k23 J.k33 z μ ν := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage2 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage1
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage2).inter (isOpen_jetDoubleNullDomain4 hJ.toStage1)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage2
  let h₂ := jetDoubleNullMetric4 J.toStage1
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage2 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage1 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage2) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage1) hΩ₀_pos hw.2
  have hΔΓ_on_H : ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b - christoffel4 h₂ w σ a b =
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b :=
    fun w hw hw0 σ a b =>
      christoffel4_toStage2_sub_toStage1_on_H (hJ.of_le (by norm_num)) hΩ₀_pos hg22_pos hdet0_pos
        (hU_sub hw) hw0 σ a b
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk22_d : DifferentiableAt ℝ J.k22 z :=
    (hJ.hk22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk23_d : DifferentiableAt ℝ J.k23 z :=
    (hJ.hk23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hk33_d : DifferentiableAt ℝ J.k33 z :=
    (hJ.hk33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb12_d : DifferentiableAt ℝ J.b12 z :=
    (hJ.hb12.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hb13_d : DifferentiableAt ℝ J.b13 z :=
    (hJ.hb13.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdenΩ_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hdenΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hdenΔ_d : DifferentiableAt ℝ (fun w => 2 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2)) z :=
    ((hg22_d.fun_mul hg33_d).sub (hg23_d.pow 2)).const_mul 2
  have hdenΔ_ne : 2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdet_ne
  have hΔΓ_diff : ∀ σ a b : Fin 4,
      DifferentiableAt ℝ (fun w => stage2DeltaGamma4 J J.k22 J.k23 J.k33 w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage2DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hk22_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hk23_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hk33_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hk22_d).sub (hg23_d.fun_mul hk23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hk23_d).sub (hg23_d.fun_mul hk33_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hk22_d).add (hg22_d.fun_mul hk23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hk23_d).add (hg22_d.fun_mul hk33_d)) hdenΔ_d hdenΔ_ne
  -- Compute `pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ) z`:
  have hp0_row0 : pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z =
      if μ = 2 ∧ ν = 2 then pderiv4 1 J.k22 z / (4 * (J.Ω₀ z) ^ 2)
      else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.k23 z / (4 * (J.Ω₀ z) ^ 2)
      else if μ = 3 ∧ ν = 3 then pderiv4 1 J.k33 z / (4 * (J.Ω₀ z) ^ 2)
      else 0 := by
    have hF_d : DifferentiableAt ℝ (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) z :=
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₁ p q).of_le (by norm_num)) hdet₁
          0 ν μ).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero).sub
      (((contDiffOn_christoffel4_nat 1 hU_open (fun p q => (hc₂ p q).of_le (by norm_num)) hdet₂
          0 ν μ).contDiffAt (hU_open.mem_nhds hz_U)).differentiableAt one_ne_zero)
    let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
    let K11 : Vec4 → ℝ := fun y =>
      J.k22 y * (J.b12 y) ^ 2 + 2 * J.k23 y * J.b12 y * J.b13 y + J.k33 y * (J.b13 y) ^ 2
    let K12 : Vec4 → ℝ := fun y => -(J.k22 y * J.b12 y + J.k23 y * J.b13 y)
    let K13 : Vec4 → ℝ := fun y => -(J.k23 y * J.b12 y + J.k33 y * J.b13 y)
    have hK11_d : DifferentiableAt ℝ K11 z :=
      (((hk22_d.fun_mul (hb12_d.pow 2)).add
        (((hk23_d.const_mul 2).fun_mul hb12_d).fun_mul hb13_d)).add
        (hk33_d.fun_mul (hb13_d.pow 2)))
    have hK12_d : DifferentiableAt ℝ K12 z :=
      ((hk22_d.fun_mul hb12_d).add (hk23_d.fun_mul hb13_d)).neg
    have hK13_d : DifferentiableAt ℝ K13 z :=
      ((hk23_d.fun_mul hb12_d).add (hk33_d.fun_mul hb13_d)).neg
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hδ_line : ∀ (t : ℝ) (m p q : Fin 4), m ≠ 0 → p ≠ 0 → q ≠ 0 →
        pderiv4 m (fun u => δh u p q) (γ t) =
          if p = 1 ∧ q = 1 then t ^ 3 * pderiv4 m K11 z
          else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t ^ 2 * pderiv4 m K12 z
          else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t ^ 2 * pderiv4 m K13 z
          else if p = 2 ∧ q = 2 then t * pderiv4 m J.k22 z
          else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then t * pderiv4 m J.k23 z
          else t * pderiv4 m J.k33 z := by
      intro t m p q hm hp hq
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · have hfn : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * K11 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K11, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.isValue, and_self, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 3 hz0 hK11_d hm t]
      · have hfn : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 2 * K12 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K12, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, true_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK12_d hm t]
      · have hfn : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 2 * K13 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K13, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, or_false, true_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK13_d hm t]
      · have hfn : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 2 * K12 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K12, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma22, jetGamma23]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and,
          and_self, or_true, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK12_d hm t]
      · have hfn : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 1 * J.k22 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma22]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk22_d hm t, pow_one]
      · have hfn : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 1 * J.k23 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk23_d hm t, pow_one]
      · have hfn : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 2 * K13 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, K13, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetBeta2, jetBeta3,
            jetGamma23, jetGamma33]; ring
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 hK13_d hm t]
      · have hfn : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 1 * J.k23 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma23]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk23_d hm t, pow_one]
      · have hfn : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 1 * J.k33 (projH4 u) := by
          ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage2,
            DoubleNullJetData4.toStage1, doubleNullMetric4, jetGamma33]
        simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hfn, pderiv4_ne_zero_u_pow_mul_projH4 1 hz0 hk33_d hm t, pow_one]
    have hΓ_line : ∀ {t : ℝ}, γ t ∈ U →
        christoffel4 h₁ (γ t) 0 ν μ - christoffel4 h₂ (γ t) 0 ν μ =
          -(1 / (4 * (J.Ω₀ z) ^ 2)) *
            ((pderiv4 ν (fun u => δh u μ 1) (γ t) + pderiv4 μ (fun u => δh u ν 1) (γ t) -
                pderiv4 1 (fun u => δh u ν μ) (γ t)) +
             (t * J.b12 z) *
               (pderiv4 ν (fun u => δh u μ 2) (γ t) + pderiv4 μ (fun u => δh u ν 2) (γ t) -
                 pderiv4 2 (fun u => δh u ν μ) (γ t)) +
             (t * J.b13 z) *
               (pderiv4 ν (fun u => δh u μ 3) (γ t) + pderiv4 μ (fun u => δh u ν 3) (γ t) -
                 pderiv4 3 (fun u => δh u ν μ) (γ t))) := by
      intro t htU
      have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
      have hγ0 : (γ t) 0 = t := by simp [γ, basisVec4_apply, hz0]
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      have hΩ1 : jetOmega4 J.toStage2 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hΩ2 : jetOmega4 J.toStage1 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage2) (β2 := jetBeta2 J.toStage2)
        (β3 := jetBeta3 J.toStage2) (γ22 := jetGamma22 J.toStage2) (γ23 := jetGamma23 J.toStage2)
        (γ33 := jetGamma33 J.toStage2) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage1) (β2 := jetBeta2 J.toStage1)
        (β3 := jetBeta3 J.toStage1) (γ22 := jetGamma22 J.toStage1) (γ23 := jetGamma23 J.toStage1)
        (γ33 := jetGamma33 J.toStage1) (z := γ t) hΩ2 (ne_of_gt htU.2.2.2)
      change (h₁ (γ t))⁻¹ = _ at hinv1
      change (h₂ (γ t))⁻¹ = _ at hinv2
      have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) (γ t) :=
        fun p q => ((hc₁ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hd2 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) (γ t) :=
        fun p q => ((hc₂ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hpsub : ∀ m p q : Fin 4,
          pderiv4 m (fun u => δh u p q) (γ t) =
            pderiv4 m (fun u => h₁ u p q) (γ t) - pderiv4 m (fun u => h₂ u p q) (γ t) :=
        fun m p q => pderiv4_sub (hd1 p q) (hd2 p q) m
      unfold christoffel4
      rw [hinv1, hinv2]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1,
        hp, hγ0, mul_one, mul_zero, add_zero, Real.exp_zero, hpsub]
      ring
    let d1_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t * pderiv4 m K11 z
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then pderiv4 m K12 z
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then pderiv4 m K13 z
      else 0
    let d0_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t ^ 2 * pderiv4 m K11 z
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t * pderiv4 m K12 z
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t * pderiv4 m K13 z
      else if p = 2 ∧ q = 2 then pderiv4 m J.k22 z
      else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then pderiv4 m J.k23 z
      else pderiv4 m J.k33 z
    let R_rem : Fin 4 → Fin 4 → ℝ → ℝ := fun a b t =>
      -(1 / (4 * (J.Ω₀ z) ^ 2)) *
        ((d1_rem t b a 1 + d1_rem t a b 1 - d1_rem t 1 b a) +
          J.b12 z * (d0_rem t b a 2 + d0_rem t a b 2 - d0_rem t 2 b a) +
          J.b13 z * (d0_rem t b a 3 + d0_rem t a b 3 - d0_rem t 3 b a))
    have hR_diff : DifferentiableAt ℝ (R_rem μ ν) 0 := by
      fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
        (dsimp only [R_rem, d1_rem, d0_rem];
         simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
           ↓reduceIte];
         fun_prop)
    refine pderiv4_zero_eq_of_line hF_d hR_diff ?_
    filter_upwards [hγ_U] with t htU
    rw [hΓ_line htU,
      hδ_line t ν μ 1 hν hμ (by decide), hδ_line t μ ν 1 hμ hν (by decide),
      hδ_line t 1 ν μ (by decide) hν hμ,
      hδ_line t ν μ 2 hν hμ (by decide), hδ_line t μ ν 2 hμ hν (by decide),
      hδ_line t 2 ν μ (by decide) hν hμ,
      hδ_line t ν μ 3 hν hμ (by decide), hδ_line t μ ν 3 hμ hν (by decide),
      hδ_line t 3 ν μ (by decide) hν hμ]
    fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
      (dsimp only [R_rem, d1_rem, d0_rem];
       simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte];
       ring)
  rw [ricci4_sub_of_deltaGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂ hΔΓ_on_H hz_U hz0 hΔΓ_diff μ hν,
    hp0_row0]
  have hquad_eq :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        ((stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ +
            stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam *
              stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ) -
         (stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ +
            stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam *
              stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ))) =
      ∑ σ : Fin 4, ∑ lam : Fin 4,
        ((stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam * christoffel4 h₂ z lam ν μ +
            christoffel4 h₂ z σ σ lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ) -
         (stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam * christoffel4 h₂ z lam σ μ +
            christoffel4 h₂ z σ ν lam * stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ)) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    have hq1 : stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ σ lam *
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam ν μ = 0 := by
      fin_cases σ <;> fin_cases lam <;>
        simp [stage2DeltaGamma4, hμ, hν]
    have hq2 : stage2DeltaGamma4 J J.k22 J.k23 J.k33 z σ ν lam *
        stage2DeltaGamma4 J J.k22 J.k23 J.k33 z lam σ μ = 0 := by
      fin_cases σ <;> fin_cases lam <;>
        simp [stage2DeltaGamma4, hμ, hν]
    rw [hq1, hq2]; ring
  rw [hquad_eq, ← add_sub_assoc, ← add_assoc, ← add_assoc]
  exact stage2DeltaGamma4_ricci_algebra hΩ_d hk22_d hk23_d hk33_d hΩ_ne hdet_ne
    (fun hidx => christoffel4_jet_tangential_eq_stage0
      (hJ.of_le (by norm_num)).toStage1 hΩ₀_pos hg22_pos hdet0_pos hz hz0 hidx)
    hμ hν

/-! #### Chain Step D2 (`J.toStage5` vs `J.toStage4` for `∂_u ricci4`, solving Stage 5b `h2`) -/

private lemma dGamma_jet_toStage5_sub_toStage4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let U := jetDoubleNullDomain4 v_lo v_hi J.toStage5 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage4
    let h₁ := jetDoubleNullMetric4 J.toStage5
    let h₂ := jetDoubleNullMetric4 J.toStage4
    ∀ w ∈ U, w 0 = 0 → ∀ σ a b : Fin 4,
      christoffel4 h₁ w σ a b = christoffel4 h₂ w σ a b ∧
      pderiv4 0 (fun u => christoffel4 h₁ u σ a b - christoffel4 h₂ u σ a b) w =
        stage2DeltaGamma4 J J.h22 J.h23 J.h33 w σ a b := by
  intro U h₁ h₂
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage5).inter (isOpen_jetDoubleNullDomain4 hJ.toStage4)
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  have hc₁_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub).of_le (by norm_num)
  have hc₂_2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w p q) U :=
    fun p q => ((contDiffOn_jetDoubleNullMetric4 hJ.toStage4 p q).mono hU_sub).of_le (by norm_num)
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage4) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let B2_4 : Vec4 → ℝ := fun u => J.b12 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b22 (projH4 u)
  let B3_4 : Vec4 → ℝ := fun u => J.b13 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b23 (projH4 u)
  let G12 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h22 (projH4 u) * B2_4 u + J.h23 (projH4 u) * B3_4 u)
  let G13 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h23 (projH4 u) * B2_4 u + J.h33 (projH4 u) * B3_4 u)
  let G11 : Vec4 → ℝ := fun u =>
    (1 / 2 : ℝ) * (u 0 : ℝ) *
      (J.h22 (projH4 u) * (B2_4 u) ^ 2 +
        2 * J.h23 (projH4 u) * B2_4 u * B3_4 u +
        J.h33 (projH4 u) * (B3_4 u) ^ 2)
  have hu3_c := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hB2_cd : ContDiffOn ℝ 3 B2_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb12).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb22))
  have hB3_cd : ContDiffOn ℝ 3 B3_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb13).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb23))
  have hG12_cd : ContDiffOn ℝ 3 G12 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh22).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh23).mul hB3_cd))
  have hG13_cd : ContDiffOn ℝ 3 G13 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh23).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul hB3_cd))
  have hG11_cd : ContDiffOn ℝ 3 G11 (cylH4 v_lo v_hi) :=
    (contDiffOn_const.mul hu3_c).mul
      ((((contDiffOn_comp_projH4 hJ.hh22).mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).mul hB2_cd).mul hB3_cd)).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul (hB3_cd.pow 2)))
  let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
  have hδ_11 : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * G11 u := by
    ext u; simp [δh, h₁, h₂, G11, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hδ_12 : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; simp [δh, h₁, h₂, G12, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hδ_21 : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; rw [← congr_fun hδ_12 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_13 : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; simp [δh, h₁, h₂, G13, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hδ_31 : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; rw [← congr_fun hδ_13 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_22 : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h22 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma22]; ring
  have hδ_23 : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma23]; ring
  have hδ_32 : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; rw [← congr_fun hδ_23 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_33 : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h33 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma33]; ring
  have hδ_0 : ∀ p q : Fin 4, p = 0 ∨ q = 0 → (fun u => δh u p q) = fun _ => 0 := by
    intro p q hpq
    ext u
    rcases hpq with rfl | rfl
    · fin_cases q <;> simp [δh, h₁, h₂, jetDoubleNullMetric4,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4, jetOmega4]
    · fin_cases p <;> simp [δh, h₁, h₂, jetDoubleNullMetric4,
        DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4, jetOmega4]
  have h0_eq : ∀ w ∈ U, w 0 = 0 → h₁ w = h₂ w := by
    intro w _ hw0
    dsimp only [h₁, h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage5 hw0, jetDoubleNullMetric4_at_zero J.toStage4 hw0]
    rfl
  have hjet_11 := jet_of_u_cubed_mul hopen_cyl hG11_cd
  have hjet_12 := jet_of_u_cubed_mul hopen_cyl hG12_cd
  have hjet_13 := jet_of_u_cubed_mul hopen_cyl hG13_cd
  have hjet_22 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh22).of_le (by norm_num)))
  have hjet_23 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh23).of_le (by norm_num)))
  have hjet_33 := jet_of_u_sq_mul hopen_cyl
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiffOn_comp_projH4 hJ.hh33).of_le (by norm_num)))
  have h1_eq : ∀ w ∈ U, w 0 = 0 → ∀ a p q : Fin 4,
      pderiv4 a (fun u => h₁ u p q) w = pderiv4 a (fun u => h₂ u p q) w := by
    intro w hw hw0 a p q
    have hw_c := hU_sub hw
    have hd1 : DifferentiableAt ℝ (fun u => h₁ u p q) w :=
      ((hc₁_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun u => h₂ u p q) w :=
      ((hc₂_2 p q).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
    suffices h0s : pderiv4 a (fun u => δh u p q) w = 0 by
      dsimp only [δh] at h0s; rw [pderiv4_sub hd1 hd2 a] at h0s; linarith
    by_cases hpq0 : p = 0 ∨ q = 0
    · rw [hδ_0 p q hpq0, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_11]; exact (hjet_11.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_12]; exact (hjet_12.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_13]; exact (hjet_13.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_21]; exact (hjet_12.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_22]; exact (hjet_22.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_23]; exact (hjet_23.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_31]; exact (hjet_13.1 w hw_c hw0).2.1 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_32]; exact (hjet_23.1 w hw_c hw0).2 a
      · simp only [Fin.mk_one, Fin.reduceFinMk]; rw [hδ_33]; exact (hjet_33.1 w hw_c hw0).2 a
  intro w hw hw0 σ a b
  have hw_c := hU_sub hw
  obtain ⟨hΓe, hdΓe⟩ := pderiv4_zero_christoffel4_sub_on_H_of_jet1_eq hU_open hc₁_2 hc₂_2
    hdet₁ hdet₂ h0_eq h1_eq hw hw0 σ a b
  refine ⟨hΓe, ?_⟩
  dsimp only at hdΓe
  have hpw : projH4 w = w := projH4_eq_self hw0
  have hd2_all : ∀ p q : Fin 4,
      pderiv4 0 (pderiv4 0 (fun u => h₁ u p q - h₂ u p q)) w =
        if p = 2 ∧ q = 2 then J.h22 w
        else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then J.h23 w
        else if p = 3 ∧ q = 3 then J.h33 w
        else 0 := by
    intro p q
    change pderiv4 0 (pderiv4 0 (fun u => δh u p q)) w = _
    by_cases hpq0 : p = 0 ∨ q = 0
    · rcases hpq0 with rfl | rfl <;>
      · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, or_self, ↓reduceIte]
        rw [hδ_0 _ _ (by simp), show pderiv4 0 (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 from by
          ext u; exact pderiv4_const 0 0 u, pderiv4_const]
    · rw [not_or] at hpq0
      rcases hpq0 with ⟨hp, hq⟩
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_11]; exact (hjet_11.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_12]; exact (hjet_12.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_13]; exact (hjet_13.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_21]; exact (hjet_12.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_22, hjet_22.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_23, hjet_23.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, ↓reduceIte]
        rw [hδ_31]; exact (hjet_13.1 w hw_c hw0).2.2 0 0
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_32, hjet_23.2 w hw_c hw0, hpw]; ring
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
        rw [hδ_33, hjet_33.2 w hw_c hw0, hpw]; ring
  have hinv_w : (h₂ w)⁻¹ =
      doubleNullInvMat4 J.Ω₀ (fun _ => 0) (fun _ => 0) J.g22 J.g23 J.g33 w := by
    dsimp only [h₂]
    rw [jetDoubleNullMetric4_at_zero J.toStage4 hw0]
    dsimp only [DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
      DoubleNullJetData4.toStage2, DoubleNullJetData4.toStage1, DoubleNullJetData4.toStage0]
    exact inv_doubleNullMetric4 (ne_of_gt (hΩ₀_pos w hw_c)) (ne_of_gt (hdet0_pos w hw_c))
  have hΩ_ne : J.Ω₀ w ≠ 0 := ne_of_gt (hΩ₀_pos w hw_c)
  have hdet_ne : J.g22 w * J.g33 w - (J.g23 w) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos w hw_c)
  have hdet_ne' : J.g33 w * J.g22 w - (J.g23 w) ^ 2 ≠ 0 := by
    rw [mul_comm (J.g33 w)]; exact hdet_ne
  rw [hdΓe, hinv_w]
  simp only [hd2_all]
  unfold stage2DeltaGamma4
  fin_cases σ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      doubleNullInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    field_simp [hΩ_ne, hdet_ne, hdet_ne']
  all_goals ring

/-- **Chain Step D2 (`J.toStage5` vs `J.toStage4` for `∂_u ricci4` along `{u = 0}`)**:
Introducing Stage-5 second-order transverse metric `(h22, h23, h33)` leaves `∂_u Ric_{1 1}`,
`∂_u Ric_{1 2}`, `∂_u Ric_{1 3}` (and `∂_u Ric_{2 1}`, `∂_u Ric_{3 1}`) invariant (`0`), and shifts
`∂_u Ric_{A B}` (`A, B ∈ {2, 3}`) by `stage2RicOp J J.h22 J.h23 J.h33 z A B`. -/
theorem pderiv4_zero_ricci4_jet_toStage5_sub_toStage4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage5) w μ ν) z -
      pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 J.toStage4) w μ ν) z =
      stage2RicOp J J.h22 J.h23 J.h33 z μ ν := by
  let U := jetDoubleNullDomain4 v_lo v_hi J.toStage5 ∩ jetDoubleNullDomain4 v_lo v_hi J.toStage4
  have hU_open : IsOpen U :=
    (isOpen_jetDoubleNullDomain4 hJ.toStage5).inter (isOpen_jetDoubleNullDomain4 hJ.toStage4)
  have hz_U : z ∈ U :=
    ⟨mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz),
     mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet0_pos z hz)⟩
  have hU_sub : U ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1.1
  let h₁ := jetDoubleNullMetric4 J.toStage5
  let h₂ := jetDoubleNullMetric4 J.toStage4
  have hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage5 p q).mono hU_sub
  have hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U :=
    fun p q => (contDiffOn_jetDoubleNullMetric4 hJ.toStage4 p q).mono hU_sub
  have hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage5) hΩ₀_pos hw.1
  have hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0 :=
    fun w hw => det_jetDoubleNullMetric4_ne_zero (J := J.toStage4) hΩ₀_pos hw.2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  let B2_4 : Vec4 → ℝ := fun u => J.b12 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b22 (projH4 u)
  let B3_4 : Vec4 → ℝ := fun u => J.b13 (projH4 u) + (1 / 2 : ℝ) * (u 0 : ℝ) * J.b23 (projH4 u)
  let G12 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h22 (projH4 u) * B2_4 u + J.h23 (projH4 u) * B3_4 u)
  let G13 : Vec4 → ℝ := fun u =>
    -(1 / 2 : ℝ) * (J.h23 (projH4 u) * B2_4 u + J.h33 (projH4 u) * B3_4 u)
  let G11 : Vec4 → ℝ := fun u =>
    (1 / 2 : ℝ) * (u 0 : ℝ) *
      (J.h22 (projH4 u) * (B2_4 u) ^ 2 +
        2 * J.h23 (projH4 u) * B2_4 u * B3_4 u +
        J.h33 (projH4 u) * (B3_4 u) ^ 2)
  have hu3_c := contDiffOn_coord4 (n := (3 : WithTop ℕ∞)) 0 (cylH4 v_lo v_hi)
  have hB2_cd : ContDiffOn ℝ 3 B2_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb12).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb22))
  have hB3_cd : ContDiffOn ℝ 3 B3_4 (cylH4 v_lo v_hi) :=
    (contDiffOn_comp_projH4 hJ.hb13).add
      ((contDiffOn_const.mul hu3_c).mul (contDiffOn_comp_projH4 hJ.hb23))
  have hG12_cd : ContDiffOn ℝ 3 G12 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh22).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh23).mul hB3_cd))
  have hG13_cd : ContDiffOn ℝ 3 G13 (cylH4 v_lo v_hi) :=
    contDiffOn_const.mul
      (((contDiffOn_comp_projH4 hJ.hh23).mul hB2_cd).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul hB3_cd))
  have hG11_cd : ContDiffOn ℝ 3 G11 (cylH4 v_lo v_hi) :=
    (contDiffOn_const.mul hu3_c).mul
      ((((contDiffOn_comp_projH4 hJ.hh22).mul (hB2_cd.pow 2)).add
        (((contDiffOn_const.mul (contDiffOn_comp_projH4 hJ.hh23)).mul hB2_cd).mul hB3_cd)).add
        ((contDiffOn_comp_projH4 hJ.hh33).mul (hB3_cd.pow 2)))
  let δh : Vec4 → Fin 4 → Fin 4 → ℝ := fun u p q => h₁ u p q - h₂ u p q
  have hδ_11 : (fun u => δh u 1 1) = fun u => (u 0 : ℝ) ^ 3 * G11 u := by
    ext u; simp [δh, h₁, h₂, G11, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]; ring
  have hδ_12 : (fun u => δh u 1 2) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; simp [δh, h₁, h₂, G12, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma22, jetGamma23]; ring
  have hδ_21 : (fun u => δh u 2 1) = fun u => (u 0 : ℝ) ^ 3 * G12 u := by
    ext u; rw [← congr_fun hδ_12 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_13 : (fun u => δh u 1 3) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; simp [δh, h₁, h₂, G13, B2_4, B3_4, jetDoubleNullMetric4,
      DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4, doubleNullMetric4,
      jetBeta2, jetBeta3, jetGamma23, jetGamma33]; ring
  have hδ_31 : (fun u => δh u 3 1) = fun u => (u 0 : ℝ) ^ 3 * G13 u := by
    ext u; rw [← congr_fun hδ_13 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_22 : (fun u => δh u 2 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h22 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma22]; ring
  have hδ_23 : (fun u => δh u 2 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma23]; ring
  have hδ_32 : (fun u => δh u 3 2) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h23 (projH4 u)) := by
    ext u; rw [← congr_fun hδ_23 u]; simp [δh, h₁, h₂, jetDoubleNullMetric4, doubleNullMetric4]
  have hδ_33 : (fun u => δh u 3 3) = fun u => (u 0 : ℝ) ^ 2 * ((1 / 2 : ℝ) * J.h33 (projH4 u)) := by
    ext u; simp [δh, h₁, h₂, jetDoubleNullMetric4, DoubleNullJetData4.toStage5,
      DoubleNullJetData4.toStage4, doubleNullMetric4, jetGamma33]; ring
  have hΓ_DΓ := dGamma_jet_toStage5_sub_toStage4 hJ hΩ₀_pos hdet0_pos
  have hΩ_d : DifferentiableAt ℝ J.Ω₀ z :=
    (hJ.hΩ₀.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg22_d : DifferentiableAt ℝ J.g22 z :=
    (hJ.hg22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg23_d : DifferentiableAt ℝ J.g23 z :=
    (hJ.hg23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hg33_d : DifferentiableAt ℝ J.g33 z :=
    (hJ.hg33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh22_d : DifferentiableAt ℝ J.h22 z :=
    (hJ.hh22.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh23_d : DifferentiableAt ℝ J.h23 z :=
    (hJ.hh23.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hh33_d : DifferentiableAt ℝ J.h33 z :=
    (hJ.hh33.contDiffAt (hopen_cyl.mem_nhds hz)).differentiableAt (by norm_num)
  have hΩ_ne : J.Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  have hdet_ne : J.g22 z * J.g33 z - (J.g23 z) ^ 2 ≠ 0 := ne_of_gt (hdet0_pos z hz)
  have hdenΩ_d : DifferentiableAt ℝ (fun w => 4 * (J.Ω₀ w) ^ 2) z := (hΩ_d.pow 2).const_mul 4
  have hdenΩ_ne : 4 * (J.Ω₀ z) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
  have hdenΔ_d : DifferentiableAt ℝ (fun w => 2 * (J.g22 w * J.g33 w - (J.g23 w) ^ 2)) z :=
    ((hg22_d.fun_mul hg33_d).sub (hg23_d.pow 2)).const_mul 2
  have hdenΔ_ne : 2 * (J.g22 z * J.g33 z - (J.g23 z) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdet_ne
  have hDΓ_diff : ∀ σ a b : Fin 4,
      DifferentiableAt ℝ (fun w => stage2DeltaGamma4 J J.h22 J.h23 J.h33 w σ a b) z := by
    intro σ a b
    fin_cases σ <;> fin_cases a <;> fin_cases b <;>
      simp only [stage2DeltaGamma4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
    all_goals
      first
      | exact differentiableAt_const 0
      | exact diffAt_div4 hh22_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hh23_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 hh33_d hdenΩ_d hdenΩ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hh22_d).sub (hg23_d.fun_mul hh23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg33_d.fun_mul hh23_d).sub (hg23_d.fun_mul hh33_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hh22_d).add (hg22_d.fun_mul hh23_d)) hdenΔ_d hdenΔ_ne
      | exact diffAt_div4 ((hg23_d.neg.fun_mul hh23_d).add (hg22_d.fun_mul hh33_d)) hdenΔ_d hdenΔ_ne
  -- Compute `pderiv4 0 (pderiv4 0 (christoffel4 h₁ · 0 ν μ - christoffel4 h₂ · 0 ν μ)) z`:
  have hp2_row0 :
      pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        if μ = 2 ∧ ν = 2 then pderiv4 1 J.h22 z / (4 * (J.Ω₀ z) ^ 2)
        else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.h23 z / (4 * (J.Ω₀ z) ^ 2)
        else if μ = 3 ∧ ν = 3 then pderiv4 1 J.h33 z / (4 * (J.Ω₀ z) ^ 2)
        else 0 := by
    have hF_cd : ContDiffOn ℝ 2
        (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ) U :=
      (contDiffOn_christoffel4_nat 2 hU_open hc₁ hdet₁ 0 ν μ).sub
        (contDiffOn_christoffel4_nat 2 hU_open hc₂ hdet₂ 0 ν μ)
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 0
    have hγ_cd : ContDiff ℝ 2 γ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hpz : projH4 z = z := projH4_eq_self hz0
    have hγ_cyl : ∀ t : ℝ, γ t ∈ cylH4 v_lo v_hi := fun t => by
      rw [← projH4_mem_cylH4]; simp [γ, projH4_add_smul_basis0, hpz, hz]
    have hγ_U : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_cd.continuous.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa [γ] using hz_U))
    have hG11_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G11 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG11_cd).comp_contDiff hγ_cd hγ_cyl
    have hG12_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G12 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG12_cd).comp_contDiff hγ_cd hγ_cyl
    have hG13_line : ∀ m : Fin 4, ContDiff ℝ 2 (fun t : ℝ => pderiv4 m G13 (γ t)) :=
      fun m => (contDiffOn_pderiv4_of_open 2 m hopen_cyl hG13_cd).comp_contDiff hγ_cd hγ_cyl
    have hδ_line : ∀ (t : ℝ) (m p q : Fin 4), m ≠ 0 → p ≠ 0 → q ≠ 0 →
        pderiv4 m (fun u => δh u p q) (γ t) =
          if p = 1 ∧ q = 1 then t ^ 3 * pderiv4 m G11 (γ t)
          else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t ^ 3 * pderiv4 m G12 (γ t)
          else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t ^ 3 * pderiv4 m G13 (γ t)
          else if p = 2 ∧ q = 2 then t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h22 z)
          else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h23 z)
          else t ^ 2 * ((1 / 2 : ℝ) * pderiv4 m J.h33 z) := by
      intro t m p q hm hp hq
      have ht_c := hγ_cyl t
      fin_cases p <;> fin_cases q <;> (try contradiction)
      · simp only [Fin.mk_one, Fin.isValue, and_self, ↓reduceIte]
        rw [hδ_11, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG11_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, true_or, ↓reduceIte]
        rw [hδ_12, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG12_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_false,
          and_self, or_false, true_or, ↓reduceIte]
        rw [hδ_13, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG13_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and,
          and_self, or_true, ↓reduceIte]
        rw [hδ_21, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG12_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_22, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh22_d.const_mul _) hm t,
          pderiv4_const_mul hh22_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_23, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh23_d.const_mul _) hm t,
          pderiv4_const_mul hh23_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_31, pderiv4_ne_zero_u_pow_mul_general 3 hopen_cyl (hG13_cd.of_le (by norm_num))
          hz0 hm ht_c]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_32, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh23_d.const_mul _) hm t,
          pderiv4_const_mul hh23_d (1 / 2) m]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte]
        rw [hδ_33, pderiv4_ne_zero_u_pow_mul_projH4 2 hz0 (hh33_d.const_mul _) hm t,
          pderiv4_const_mul hh33_d (1 / 2) m]
    have hΓ_line : ∀ {t : ℝ}, γ t ∈ U →
        christoffel4 h₁ (γ t) 0 ν μ - christoffel4 h₂ (γ t) 0 ν μ =
          -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) *
            ((pderiv4 ν (fun u => δh u μ 1) (γ t) + pderiv4 μ (fun u => δh u ν 1) (γ t) -
                pderiv4 1 (fun u => δh u ν μ) (γ t)) +
             (t * J.b12 z + (1 / 2 : ℝ) * t ^ 2 * J.b22 z) *
               (pderiv4 ν (fun u => δh u μ 2) (γ t) + pderiv4 μ (fun u => δh u ν 2) (γ t) -
                 pderiv4 2 (fun u => δh u ν μ) (γ t)) +
             (t * J.b13 z + (1 / 2 : ℝ) * t ^ 2 * J.b23 z) *
               (pderiv4 ν (fun u => δh u μ 3) (γ t) + pderiv4 μ (fun u => δh u ν 3) (γ t) -
                 pderiv4 3 (fun u => δh u ν μ) (γ t))) := by
      intro t htU
      have hp : projH4 (γ t) = z := by simp [γ, projH4_add_smul_basis0, hpz]
      have hγ0 : (γ t) 0 = t := by simp [γ, basisVec4_apply, hz0]
      have hmem : projH4 (γ t) ∈ cylH4 v_lo v_hi := by rw [hp]; exact hz
      have hΩ1 : jetOmega4 J.toStage5 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hΩ2 : jetOmega4 J.toStage4 (γ t) ≠ 0 :=
        ne_of_gt (mul_pos (hΩ₀_pos _ hmem) (Real.exp_pos _))
      have hinv1 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage5) (β2 := jetBeta2 J.toStage5)
        (β3 := jetBeta3 J.toStage5) (γ22 := jetGamma22 J.toStage5) (γ23 := jetGamma23 J.toStage5)
        (γ33 := jetGamma33 J.toStage5) (z := γ t) hΩ1 (ne_of_gt htU.1.2.2)
      have hinv2 := inv_doubleNullMetric4 (Ω := jetOmega4 J.toStage4) (β2 := jetBeta2 J.toStage4)
        (β3 := jetBeta3 J.toStage4) (γ22 := jetGamma22 J.toStage4) (γ23 := jetGamma23 J.toStage4)
        (γ33 := jetGamma33 J.toStage4) (z := γ t) hΩ2 (ne_of_gt htU.2.2.2)
      change (h₁ (γ t))⁻¹ = _ at hinv1
      change (h₂ (γ t))⁻¹ = _ at hinv2
      have hd1 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) (γ t) :=
        fun p q => ((hc₁ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hd2 : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) (γ t) :=
        fun p q => ((hc₂ p q).contDiffAt (hU_open.mem_nhds htU)).differentiableAt (by norm_num)
      have hpsub : ∀ m p q : Fin 4,
          pderiv4 m (fun u => δh u p q) (γ t) =
            pderiv4 m (fun u => h₁ u p q) (γ t) - pderiv4 m (fun u => h₂ u p q) (γ t) :=
        fun m p q => pderiv4_sub (hd1 p q) (hd2 p q) m
      have hsq_exp : ∀ A : ℝ, (Real.exp A) ^ 2 = Real.exp (2 * A) := fun A => by
        rw [sq, ← Real.exp_add]; ring_nf
      have hexp_inv : (2 * ((J.Ω₀ z) ^ 2 * Real.exp (2 * (t * J.w1 z))))⁻¹ =
          (1 / (2 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) := by
        have h1 : Real.exp (-2 * t * J.w1 z) = (Real.exp (2 * (t * J.w1 z)))⁻¹ := by
          rw [show -2 * t * J.w1 z = -(2 * (t * J.w1 z)) by ring, Real.exp_neg]
        have h2 : Real.exp (2 * (t * J.w1 z)) ≠ 0 := Real.exp_ne_zero _
        rw [h1]; field_simp [hΩ_ne, h2]
      unfold christoffel4
      rw [hinv1, hinv2]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        jetOmega4, jetBeta2, jetBeta3, DoubleNullJetData4.toStage5, DoubleNullJetData4.toStage4,
        hp, hγ0, mul_one, mul_zero, add_zero,
        mul_pow, hsq_exp, one_div, hexp_inv, hpsub]
      ring
    let c₂_val : ℝ :=
      if μ = 2 ∧ ν = 2 then pderiv4 1 J.h22 z / (8 * (J.Ω₀ z) ^ 2)
      else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then pderiv4 1 J.h23 z / (8 * (J.Ω₀ z) ^ 2)
      else if μ = 3 ∧ ν = 3 then pderiv4 1 J.h33 z / (8 * (J.Ω₀ z) ^ 2)
      else 0
    let d3_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then pderiv4 m G11 (γ t)
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then pderiv4 m G12 (γ t)
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then pderiv4 m G13 (γ t)
      else 0
    let d2_rem : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t m p q =>
      if p = 1 ∧ q = 1 then t * pderiv4 m G11 (γ t)
      else if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then t * pderiv4 m G12 (γ t)
      else if (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then t * pderiv4 m G13 (γ t)
      else if p = 2 ∧ q = 2 then (1 / 2 : ℝ) * pderiv4 m J.h22 z
      else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then (1 / 2 : ℝ) * pderiv4 m J.h23 z
      else (1 / 2 : ℝ) * pderiv4 m J.h33 z
    let ψ_rem : Fin 4 → Fin 4 → ℝ → ℝ := fun a b t =>
      -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z) *
        ((d3_rem t b a 1 + d3_rem t a b 1 - d3_rem t 1 b a) +
          (J.b12 z + (1 / 2 : ℝ) * t * J.b22 z) *
            (d2_rem t b a 2 + d2_rem t a b 2 - d2_rem t 2 b a) +
          (J.b13 z + (1 / 2 : ℝ) * t * J.b23 z) *
            (d2_rem t b a 3 + d2_rem t a b 3 - d2_rem t 3 b a))
    have hψ_cd : ContDiff ℝ 2 (ψ_rem μ ν) := by
      have hexp_c : ContDiff ℝ 2 (fun t : ℝ =>
          -(1 / (4 * (J.Ω₀ z) ^ 2)) * Real.exp (-2 * t * J.w1 z)) := by fun_prop
      have hb2_c : ContDiff ℝ 2 (fun t : ℝ => J.b12 z + (1 / 2 : ℝ) * t * J.b22 z) := by fun_prop
      have hb3_c : ContDiff ℝ 2 (fun t : ℝ => J.b13 z + (1 / 2 : ℝ) * t * J.b23 z) := by fun_prop
      have hd3_c : ∀ m p q : Fin 4, ContDiff ℝ 2 (fun t : ℝ => d3_rem t m p q) := by
        intro m p q
        dsimp only [d3_rem]
        fin_cases p <;> fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
            ↓reduceIte] <;>
          first
          | exact contDiff_const
          | exact hG11_line m
          | exact hG12_line m
          | exact hG13_line m
      have hd2_c : ∀ m p q : Fin 4, ContDiff ℝ 2 (fun t : ℝ => d2_rem t m p q) := by
        intro m p q
        dsimp only [d2_rem]
        fin_cases p <;> fin_cases q <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
            ↓reduceIte] <;>
          first
          | exact contDiff_const
          | exact contDiff_id.mul (hG11_line m)
          | exact contDiff_id.mul (hG12_line m)
          | exact contDiff_id.mul (hG13_line m)
      dsimp only [ψ_rem]
      exact hexp_c.mul
        ((((hd3_c ν μ 1).add (hd3_c μ ν 1)).sub (hd3_c 1 ν μ)).add
          (hb2_c.mul (((hd2_c ν μ 2).add (hd2_c μ ν 2)).sub (hd2_c 2 ν μ))) |>.add
          (hb3_c.mul (((hd2_c ν μ 3).add (hd2_c μ ν 3)).sub (hd2_c 3 ν μ))))
    have h2c : pderiv4 0 (pderiv4 0 (fun w => christoffel4 h₁ w 0 ν μ - christoffel4 h₂ w 0 ν μ)) z =
        2 * c₂_val := by
      refine pderiv4_zero_two_eq_of_line hU_open hF_cd hz_U (α := -2 * J.w1 z) hψ_cd ?_
      filter_upwards [hγ_U] with t htU
      rw [hΓ_line htU,
        hδ_line t ν μ 1 hν hμ (by decide), hδ_line t μ ν 1 hμ hν (by decide),
        hδ_line t 1 ν μ (by decide) hν hμ,
        hδ_line t ν μ 2 hν hμ (by decide), hδ_line t μ ν 2 hμ hν (by decide),
        hδ_line t 2 ν μ (by decide) hν hμ,
        hδ_line t ν μ 3 hν hμ (by decide), hδ_line t μ ν 3 hμ hν (by decide),
        hδ_line t 3 ν μ (by decide) hν hμ]
      rw [show (-2 * J.w1 z) * t = -2 * t * J.w1 z by ring]
      fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
        (dsimp only [c₂_val, ψ_rem, d3_rem, d2_rem];
         generalize pderiv4 1 G11 (γ t) = g11_1, pderiv4 2 G11 (γ t) = g11_2,
           pderiv4 3 G11 (γ t) = g11_3, pderiv4 1 G12 (γ t) = g12_1,
           pderiv4 2 G12 (γ t) = g12_2, pderiv4 3 G12 (γ t) = g12_3,
           pderiv4 1 G13 (γ t) = g13_1, pderiv4 2 G13 (γ t) = g13_2,
           pderiv4 3 G13 (γ t) = g13_3, Real.exp (-2 * t * J.w1 z) = eexp;
         simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
           and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
           ↓reduceIte];
         ring)
    rw [h2c]
    dsimp only [c₂_val]
    split_ifs <;> ring
  rw [pderiv4_zero_ricci4_sub_of_dGamma_on_H hU_open hc₁ hc₂ hdet₁ hdet₂
    (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).1)
    (fun w hw hw0 σ a b => (hΓ_DΓ w hw hw0 σ a b).2) hz_U hz0 hDΓ_diff μ hν,
    hp2_row0, ← add_sub_assoc, ← add_assoc, ← add_assoc]
  exact stage2DeltaGamma4_ricci_algebra hΩ_d hh22_d hh23_d hh33_d hΩ_ne hdet_ne
    (fun hidx => christoffel4_jet_tangential_eq_stage0
      (hJ.of_le (by norm_num)).toStage4 hΩ₀_pos hg22_pos hdet0_pos hz hz0 hidx)
    hμ hν

end TruthMines.SubextremalKerrHorizonGluing
