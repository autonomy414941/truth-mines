module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RicciCovariance

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 4C-2b. Pointwise Linearized Stage 1–5 Cascade, Jet-Locality, and Global Operators -/

/-- Zero `DoubleNullJetData4`. -/
def zeroJetData4 : DoubleNullJetData4 where
  Ω₀   _ := 0
  g22  _ := 0
  g23  _ := 0
  g33  _ := 0
  b12  _ := 0
  b13  _ := 0
  k22  _ := 0
  k23  _ := 0
  k33  _ := 0
  w1   _ := 0
  b22  _ := 0
  b23  _ := 0
  h22  _ := 0
  h23  _ := 0
  h33  _ := 0
  w2   _ := 0
  b32  _ := 0
  b33  _ := 0
  tau3 _ := 0

lemma linJetMetric4_add (J₀ δJ₁ δJ₂ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ (addJetData4 δJ₁ δJ₂) z =
      linJetMetric4 J₀ δJ₁ z + linJetMetric4 J₀ δJ₂ z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, addJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)

lemma linJetMetric4_smul (J₀ : DoubleNullJetData4) (c : ℝ) (δJ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ (smulJetData4 c δJ) z = c • linJetMetric4 J₀ δJ z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, smulJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring)

lemma linJetMetric4_zero (J₀ : DoubleNullJetData4) (z : Vec4) :
    linJetMetric4 J₀ zeroJetData4 z = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [linJetMetric4, zeroJetData4, jetBeta2, jetBeta3,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; try ring)

/-- Linearity of `linRicci4 g₀ ·` and `pderiv4 α (linRicci4 g₀ ·)` on an open domain `U`. -/
lemma linRicci4_and_pderiv4_linear_on {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ g₂ : Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a b) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a b) U)
    (hg₂ : ∀ a b : Fin 4, ContDiffOn ℝ 4 (fun z => g₂ z a b) U) :
    (∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => g₁ w + g₂ w) z μ ν =
        linRicci4 g₀ g₁ z μ ν + linRicci4 g₀ g₂ z μ ν) ∧
    (∀ (c : ℝ), ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => c • g₁ w) z μ ν = c * linRicci4 g₀ g₁ z μ ν) ∧
    (∀ z ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun w => linRicci4 g₀ (fun y => g₁ y + g₂ y) w μ ν) z =
        pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z +
        pderiv4 α (fun w => linRicci4 g₀ g₂ w μ ν) z) ∧
    (∀ (c : ℝ), ∀ z ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun w => linRicci4 g₀ (fun y => c • g₁ y) w μ ν) z =
        c * pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => M w i j) U) →
      ContDiffOn ℝ 4 (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have h4 : (4 : WithTop ℕ∞) = (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have h3 : (3 : WithTop ℕ∞) = (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := rfl
  have hB₀ : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_pderiv4_of_open 3 r hU (h4 ▸ hg₀ s ρ)).add
        (contDiffOn_pderiv4_of_open 3 s hU (h4 ▸ hg₀ r ρ))).sub
        (contDiffOn_pderiv4_of_open 3 ρ hU (h4 ▸ hg₀ r s))
  have hGam₀ : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffel4 g₀ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (((hinv₀ σ ρ).of_le (by norm_num)).mul (hB₀ ρ r s)))
  have hlin_cd : ∀ {h : Sym2Field4},
      (∀ i j : Fin 4, ContDiffOn ℝ 4 (fun w => h w i j) U) →
      (∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 g₀ h w σ r s) U) ∧
      (∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => linRicci4 g₀ h w p q) U) := by
    intro h hh
    have hBh : ∀ ρ r s : Fin 4, ContDiffOn ℝ 3 (fun w => christoffelB4 h w ρ r s) U :=
      fun ρ r s =>
        ((contDiffOn_pderiv4_of_open 3 r hU (h4 ▸ hh s ρ)).add
          (contDiffOn_pderiv4_of_open 3 s hU (h4 ▸ hh r ρ))).sub
          (contDiffOn_pderiv4_of_open 3 ρ hU (h4 ▸ hh r s))
    have hlinInvh : ∀ σ ρ : Fin 4, ContDiffOn ℝ 3 (fun w => linInv4 g₀ h w σ ρ) U := by
      intro σ ρ
      have hexp : (fun w => linInv4 g₀ h w σ ρ) =
          fun w => -∑ k : Fin 4, (∑ i : Fin 4, (g₀ w)⁻¹ σ i * h w i k) * (g₀ w)⁻¹ k ρ := by
        ext w; simp [linInv4, Matrix.mul_apply]
      rw [hexp]
      exact ((ContDiffOn.sum fun k _ =>
        (ContDiffOn.sum fun i _ => (hinv₀ σ i).mul (hh i k)).mul (hinv₀ k ρ)).neg).of_le
        (by norm_num)
    have hlinGamh : ∀ σ r s : Fin 4, ContDiffOn ℝ 3 (fun w => linChristoffel4 g₀ h w σ r s) U :=
      fun σ r s =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
          ((((hinv₀ σ ρ).of_le (by norm_num)).mul (hBh ρ r s)).add
            ((hlinInvh σ ρ).mul (hB₀ ρ r s))))
    refine ⟨hlinGamh, fun p q => ?_⟩
    unfold linRicci4 linRiemann4
    exact ContDiffOn.sum fun σ _ =>
      ((contDiffOn_pderiv4_of_open 2 σ hU (h3 ▸ hlinGamh σ q p)).sub
        (contDiffOn_pderiv4_of_open 2 q hU (h3 ▸ hlinGamh σ σ p))).add
        (ContDiffOn.sum fun lam _ =>
          ((((((hlinGamh σ σ lam).of_le (by norm_num)).mul ((hGam₀ lam q p).of_le (by norm_num))).add
            (((hGam₀ σ σ lam).of_le (by norm_num)).mul ((hlinGamh lam q p).of_le (by norm_num)))).sub
            (((hlinGamh σ q lam).of_le (by norm_num)).mul ((hGam₀ lam σ p).of_le (by norm_num)))).sub
            (((hGam₀ σ q lam).of_le (by norm_num)).mul ((hlinGamh lam σ p).of_le (by norm_num)))))
  obtain ⟨hGam₁, hRic₁⟩ := hlin_cd hg₁
  obtain ⟨hGam₂, hRic₂⟩ := hlin_cd hg₂
  have hGam_add : ∀ w ∈ U, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ r s =
        linChristoffel4 g₀ g₁ w σ r s + linChristoffel4 g₀ g₂ w σ r s := by
    intro w hw σ r s
    have hd1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₁ y a b) w :=
      fun a b => ((hg₁ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hd2 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₂ y a b) w :=
      fun a b => ((hg₂ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hB_add : ∀ ρ : Fin 4,
        christoffelB4 (fun y => g₁ y + g₂ y) w ρ r s =
          christoffelB4 g₁ w ρ r s + christoffelB4 g₂ w ρ r s := by
      intro ρ
      unfold christoffelB4
      change pderiv4 r (fun y => g₁ y s ρ + g₂ y s ρ) w +
          pderiv4 s (fun y => g₁ y r ρ + g₂ y r ρ) w -
          pderiv4 ρ (fun y => g₁ y r s + g₂ y r s) w = _
      rw [pderiv4_add (hd1 s ρ) (hd2 s ρ) r,
          pderiv4_add (hd1 r ρ) (hd2 r ρ) s,
          pderiv4_add (hd1 r s) (hd2 r s) ρ]
      ring
    have hI_add : ∀ ρ : Fin 4,
        linInv4 g₀ (fun y => g₁ y + g₂ y) w σ ρ =
          linInv4 g₀ g₁ w σ ρ + linInv4 g₀ g₂ w σ ρ := by
      intro ρ
      simp only [linInv4, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    unfold linChristoffel4
    simp_rw [hB_add, hI_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hGam_smul : ∀ (c : ℝ), ∀ w ∈ U, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ (fun y => c • g₁ y) w σ r s =
        c * linChristoffel4 g₀ g₁ w σ r s := by
    intro c w hw σ r s
    have hd1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g₁ y a b) w :=
      fun a b => ((hg₁ a b).contDiffAt (hU.mem_nhds hw)).differentiableAt (by decide)
    have hB_sm : ∀ ρ : Fin 4,
        christoffelB4 (fun y => c • g₁ y) w ρ r s = c * christoffelB4 g₁ w ρ r s := by
      intro ρ
      unfold christoffelB4
      change pderiv4 r (fun y => c * g₁ y s ρ) w +
          pderiv4 s (fun y => c * g₁ y r ρ) w -
          pderiv4 ρ (fun y => c * g₁ y r s) w = _
      rw [pderiv4_const_mul (hd1 s ρ) c r,
          pderiv4_const_mul (hd1 r ρ) c s,
          pderiv4_const_mul (hd1 r s) c ρ]
      ring
    have hI_sm : ∀ ρ : Fin 4,
        linInv4 g₀ (fun y => c • g₁ y) w σ ρ = c * linInv4 g₀ g₁ w σ ρ := by
      intro ρ
      simp only [linInv4, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    unfold linChristoffel4
    simp_rw [hB_sm, hI_sm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hRic_add : ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => g₁ w + g₂ w) z μ ν =
        linRicci4 g₀ g₁ z μ ν + linRicci4 g₀ g₂ z μ ν := by
    intro z hz μ ν
    unfold linRicci4 linRiemann4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hev1 : (fun w => linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ ν μ) =ᶠ[𝓝 z]
        fun w => linChristoffel4 g₀ g₁ w σ ν μ + linChristoffel4 g₀ g₂ w σ ν μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_add w hw σ ν μ
    have hev2 : (fun w => linChristoffel4 g₀ (fun y => g₁ y + g₂ y) w σ σ μ) =ᶠ[𝓝 z]
        fun w => linChristoffel4 g₀ g₁ w σ σ μ + linChristoffel4 g₀ g₂ w σ σ μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_add w hw σ σ μ
    rw [pderiv4_eq_of_eventuallyEq hev1 σ, pderiv4_eq_of_eventuallyEq hev2 ν,
        pderiv4_add (((hGam₁ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hGam₂ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) σ,
        pderiv4_add (((hGam₁ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hGam₂ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) ν]
    simp_rw [hGam_add z hz]
    have hq :
        (∑ lam : Fin 4,
          ((linChristoffel4 g₀ g₁ z σ σ lam + linChristoffel4 g₀ g₂ z σ σ lam) * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * (linChristoffel4 g₀ g₁ z lam ν μ + linChristoffel4 g₀ g₂ z lam ν μ) -
           (linChristoffel4 g₀ g₁ z σ ν lam + linChristoffel4 g₀ g₂ z σ ν lam) * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * (linChristoffel4 g₀ g₁ z lam σ μ + linChristoffel4 g₀ g₂ z lam σ μ))) =
        (∑ lam : Fin 4,
          (linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
           linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ)) +
        (∑ lam : Fin 4,
          (linChristoffel4 g₀ g₂ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₂ z lam ν μ -
           linChristoffel4 g₀ g₂ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₂ z lam σ μ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [hq]; ring
  have hRic_smul : ∀ (c : ℝ), ∀ z ∈ U, ∀ μ ν : Fin 4,
      linRicci4 g₀ (fun w => c • g₁ w) z μ ν = c * linRicci4 g₀ g₁ z μ ν := by
    intro c z hz μ ν
    unfold linRicci4 linRiemann4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hev1 : (fun w => linChristoffel4 g₀ (fun y => c • g₁ y) w σ ν μ) =ᶠ[𝓝 z]
        fun w => c * linChristoffel4 g₀ g₁ w σ ν μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_smul c w hw σ ν μ
    have hev2 : (fun w => linChristoffel4 g₀ (fun y => c • g₁ y) w σ σ μ) =ᶠ[𝓝 z]
        fun w => c * linChristoffel4 g₀ g₁ w σ σ μ := by
      filter_upwards [hU.mem_nhds hz] with w hw using hGam_smul c w hw σ σ μ
    rw [pderiv4_eq_of_eventuallyEq hev1 σ, pderiv4_eq_of_eventuallyEq hev2 ν,
        pderiv4_const_mul (((hGam₁ σ ν μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c σ,
        pderiv4_const_mul (((hGam₁ σ σ μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c ν]
    simp_rw [hGam_smul c z hz]
    have hq :
        (∑ lam : Fin 4,
          (c * linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * (c * linChristoffel4 g₀ g₁ z lam ν μ) -
           c * linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * (c * linChristoffel4 g₀ g₁ z lam σ μ))) =
        c * ∑ lam : Fin 4,
          (linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
           christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
           linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
           christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [hq]; ring
  refine ⟨hRic_add, hRic_smul, ?_, ?_⟩
  · intro z hz α μ ν
    have hev : (fun w => linRicci4 g₀ (fun y => g₁ y + g₂ y) w μ ν) =ᶠ[𝓝 z]
        fun w => linRicci4 g₀ g₁ w μ ν + linRicci4 g₀ g₂ w μ ν := by
      filter_upwards [hU.mem_nhds hz] with w hw using hRic_add w hw μ ν
    rw [pderiv4_eq_of_eventuallyEq hev α,
        pderiv4_add (((hRic₁ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide))
          (((hRic₂ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) α]
  · intro c z hz α μ ν
    have hev : (fun w => linRicci4 g₀ (fun y => c • g₁ y) w μ ν) =ᶠ[𝓝 z]
        fun w => c * linRicci4 g₀ g₁ w μ ν := by
      filter_upwards [hU.mem_nhds hz] with w hw using hRic_smul c w hw μ ν
    rw [pderiv4_eq_of_eventuallyEq hev α,
        pderiv4_const_mul (((hRic₁ μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)) c α]

/-- `C^∞` smoothness of all 19 fields of `unitKerrVacJet b hb c` on `cylH4 0 2`. -/
lemma contDiffOn_unitKerrVacJet_fields (b : ℝ) (hb : |b| < 1) (c : Bool) :
    let J := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder J.Ω₀ (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.g33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b12 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b13 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.k33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.w1 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.b23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.h33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder J.w2 (cylH4 0 2) := by
  have hm := unitKerrVacJet_forall_nat_cd b hb c
  have hle : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ (((m + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    fun m => by norm_cast; omega
  exact ⟨contDiffOn_smooth_of_forall_nat fun m => (hm m).hΩ₀.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hg33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb12.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb13.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hk33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hw1.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hb23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh22.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh23.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hh33.of_le (hle m),
    contDiffOn_smooth_of_forall_nat fun m => (hm m).hw2.of_le (hle m)⟩

/-- Domain openness, horizon inclusion, `C^∞` metric smoothness, and Lorentzian nondegeneracy for
any stage truncation `J` of `unitKerrVacJet b hb c` sharing its Stage-0 fields and `JetDataContDiffOn4`. -/
lemma unitKerrStage_domain_and_smooth (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0) :
    IsOpen (jetDoubleNullDomain4 0 2 J) ∧
    (∀ z ∈ cylH4 0 2, z 0 = 0 → z ∈ jetDoubleNullDomain4 0 2 J) ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun z => jetDoubleNullMetric4 J z μ ν) (cylH4 0 2)) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J, (jetDoubleNullMetric4 J z).det ≠ 0) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J, (jetDoubleNullMetric4 J z).IsSymm) := by
  have hΩ_eq : J.Ω₀ = (unitKerrVacJet b hb c).Ω₀ := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.Ω₀ hJ_st0
  have hg22_eq : J.g22 = (unitKerrVacJet b hb c).g22 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
  have hg23_eq : J.g23 = (unitKerrVacJet b hb c).g23 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g23 hJ_st0
  have hg33_eq : J.g33 = (unitKerrVacJet b hb c).g33 := by
    simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g33 hJ_st0
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J.Ω₀ w := fun w _ => by
    rw [hΩ_eq]; exact collarOmega0_pos _ _ _
  have hg_eq : ∀ w : Vec4,
      J.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w => by
    rw [hg22_eq, hg23_eq, hg33_eq]
    exact unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  refine ⟨isOpen_jetDoubleNullDomain4 (hJ_m 0), ?_, ?_,
    fun _ hdom => det_jetDoubleNullMetric4_ne_zero hΩ hdom,
    fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩ z hz).isSymm⟩
  · intro z hz hz0
    obtain ⟨h22, h23, h33⟩ := hg_eq (projH4 z)
    refine ⟨hz, ?_, ?_⟩
    · simp only [jetGamma22, hz0, zero_mul, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, h22]
      exact unitKerrHorG22_pos b _
    · simp only [jetGamma22, jetGamma23, jetGamma33, hz0, zero_mul,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
        h22, h23, h33, unitKerrHor_det_eq]
      exact unitKerrHorDet_pos b _
  · exact fun μ ν => contDiffOn_smooth_of_forall_nat fun m =>
      (contDiffOn_jetDoubleNullMetric4 (hJ_m m) μ ν).of_le (by norm_cast; omega)

/-- Slice embedding `p = (X, Y) ↦ (0, 1, X, Y)` onto `{u = 0, v = 1}`. -/
def slicePt4 (p : Pt2) : Vec4 :=
  mkVec4 0 1 p.1 p.2

@[simp] lemma slicePt4_zero (p : Pt2) : slicePt4 p 0 = 0 := by simp [slicePt4]
@[simp] lemma slicePt4_one (p : Pt2) : slicePt4 p 1 = 1 := by simp [slicePt4]
@[simp] lemma slicePt4_two (p : Pt2) : slicePt4 p 2 = p.1 := by simp [slicePt4]
@[simp] lemma slicePt4_three (p : Pt2) : slicePt4 p 3 = p.2 := by simp [slicePt4]

@[simp] lemma projH4_slicePt4 (p : Pt2) : projH4 (slicePt4 p) = slicePt4 p :=
  projH4_eq_self (slicePt4_zero p)

lemma contDiff_slicePt4 : ContDiff ℝ smoothOrder slicePt4 := by
  have hfn : slicePt4 = fun p : Pt2 =>
      mkVec4 0 1 0 0 + p.1 • basisVec4 2 + p.2 • basisVec4 3 := by
    ext p i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
  rw [hfn]
  exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    (contDiff_snd.smul contDiff_const)

lemma slicePt4_mem_cylH4_of_disk4 {p : Pt2} (hp : p ∈ stereoDisk2 4) :
    slicePt4 p ∈ cylH4 0 2 ∧ slicePt4 p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) := by
  have hρ : (slicePt4 p 2) ^ 2 + (slicePt4 p 3) ^ 2 < 4 := by
    simpa [slicePt4, stereoDisk2, normSq2] using hp
  exact ⟨⟨⟨by simp [slicePt4], by simp [slicePt4]⟩, hρ⟩,
    ⟨⟨by simp [slicePt4]; norm_num, by simp [slicePt4]; norm_num⟩, hρ⟩⟩

/-- Exponential `v`-eigenmode weight `exp(α * κ_ℋ(b) * (z₁ - 1))`. -/
def kerrExpWeight (b α : ℝ) (z : Vec4) : ℝ :=
  Real.exp (α * unitKerrKappa b * (z 1 - 1))

@[simp] lemma kerrExpWeight_projH4 (b α : ℝ) (z : Vec4) :
    kerrExpWeight b α (projH4 z) = kerrExpWeight b α z := by
  simp [kerrExpWeight]

@[simp] lemma kerrExpWeight_slicePt4 (b α : ℝ) (p : Pt2) :
    kerrExpWeight b α (slicePt4 p) = 1 := by
  simp [kerrExpWeight, slicePt4]

lemma contDiff_kerrExpWeight (b α : ℝ) : ContDiff ℝ smoothOrder (kerrExpWeight b α) :=
  Real.contDiff_exp.comp (contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const))

lemma pderiv4_one_kerrExpWeight (b α : ℝ) (z : Vec4) :
    pderiv4 1 (kerrExpWeight b α) z = (α * unitKerrKappa b) * kerrExpWeight b α z := by
  have hline : HasDerivAt (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 1))
      ((α * unitKerrKappa b) * kerrExpWeight b α z) 0 := by
    have hfn : (fun s : ℝ => kerrExpWeight b α (z + s • basisVec4 1)) =
        fun s : ℝ => Real.exp (α * unitKerrKappa b * ((z 1 + id s) - 1)) := by
      ext s; simp [kerrExpWeight, basisVec4_apply, id]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => α * unitKerrKappa b * ((z 1 + id s) - 1))
        (α * unitKerrKappa b) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => (z 1 + id s) - 1) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).sub_const 1).congr_deriv (by ring)
      exact (h2.const_mul (α * unitKerrKappa b)).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by simp [kerrExpWeight, id]; ring)
  exact pderiv4_eq_of_hasDerivAt
    ((contDiff_kerrExpWeight b α).differentiable (by simp [smoothOrder]) z) hline

/-- Linearized `stage2ODE_Mat4` (and symmetric `stage5` drift matrix) evaluated on background 2-metric
`(g22, g23, g33)` and metric `v`-derivative perturbation `(dg22, dg23, dg33)`. -/
def linStage2MatEntry (g22 g23 g33 dg22 dg23 dg33 : ℝ) (i j : Fin 3) : ℝ :=
  let Δ₀ := g22 * g33 - g23 ^ 2
  match i.val, j.val with
  | 0, 0 => -(g22 * dg33 + 2 * g23 * dg23 - 2 * g33 * dg22) / (4 * Δ₀)
  | 0, 1 => -(-4 * g22 * dg23 + 2 * g23 * dg22) / (4 * Δ₀)
  | 0, 2 => -(g22 * dg22) / (4 * Δ₀)
  | 1, 0 => -(2 * g23 * dg33 - g33 * dg23) / (4 * Δ₀)
  | 1, 1 => -(-g22 * dg33 - g33 * dg22) / (4 * Δ₀)
  | 1, 2 => -(-g22 * dg23 + 2 * g23 * dg22) / (4 * Δ₀)
  | 2, 0 => -(g33 * dg33) / (4 * Δ₀)
  | 2, 1 => -(2 * g23 * dg33 - 4 * g33 * dg23) / (4 * Δ₀)
  | 2, 2 => -(-2 * g22 * dg33 + 2 * g23 * dg23 + g33 * dg22) / (4 * Δ₀)
  | _, _ => 0

def linStage2Mat4 (g22 g23 g33 δg22 δg23 δg33 : Vec4 → ℝ) (i j : Fin 3) (z : Vec4) : ℝ :=
  let p := projH4 z
  linStage2MatEntry (g22 p) (g23 p) (g33 p)
    (pderiv4 1 δg22 p) (pderiv4 1 δg23 p) (pderiv4 1 δg33 p) i j

/-- Tangential index pair `(2,2), (2,3), (3,3)` indexed by `i : Fin 3`. -/
def tanPairA : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 2
  | 2 => 3

def tanPairB : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 3

/-- Pointwise linearized Stage-1 solver around `J_bg = unitKerrVacJet b hb c` with exponential
eigenmode divisor `μ_div` (`-κ` for weight `E^0`, `-2 κ` for weight `E⁻¹`). -/
def linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₀ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₀ := J_bg.toStage0
  let P2_bg := fun z : Vec4 => -(J_bg.g22 z * J_bg.b12 z + J_bg.g23 z * J_bg.b13 z)
  let P3_bg := fun z : Vec4 => -(J_bg.g23 z * J_bg.b12 z + J_bg.g33 z * J_bg.b13 z)
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let δdrift := fun z : Vec4 =>
    let p := projH4 z
    pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
      (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
        2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) / (2 * Δ₀ p)
  let δP2 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P2_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 2 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 2) / μ_div
  let δP3 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P3_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 3 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 3) / μ_div
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    δP2 z + δJ₀.g22 p * J_bg.b12 p + δJ₀.g23 p * J_bg.b13 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    δP3 z + δJ₀.g23 p * J_bg.b12 p + δJ₀.g33 p * J_bg.b13 p
  { Ω₀   := δJ₀.Ω₀
    g22  := δJ₀.g22
    g23  := δJ₀.g23
    g33  := δJ₀.g33
    b12  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b13  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    k22  := fun _ => 0
    k23  := fun _ => 0
    k33  := fun _ => 0
    w1   := fun _ => 0
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Pointwise linearized Stage-2 RHS around `J_bg = unitKerrVacJet b hb c`. -/
def linStage2RHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let J₁ := J_bg.toStage1
  let p := projH4 z
  let k_bg : Fin 3 → ℝ := ![J_bg.k22 p, J_bg.k23 p, J_bg.k33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j p * k_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) p (tanPairA i) (tanPairB i) -
    4 * J_bg.Ω₀ p * δJ₁.Ω₀ p *
      ricci4 (jetDoubleNullMetric4 J₁) p (tanPairA i) (tanPairB i)

/-- Pointwise linearized Stage-2 solver (weight `E⁻¹`, divisor `-κ_ℋ(b)`). -/
def linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₁ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := δJ₁.Ω₀
  g22  := δJ₁.g22
  g23  := δJ₁.g23
  g33  := δJ₁.g33
  b12  := δJ₁.b12
  b13  := δJ₁.b13
  k22  := fun z => linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b)
  k23  := fun z => linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b)
  k33  := fun z => linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b)
  w1   := fun _ => 0
  b22  := fun _ => 0
  b23  := fun _ => 0
  h22  := fun _ => 0
  h23  := fun _ => 0
  h33  := fun _ => 0
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

/-- Pointwise linearized Stage-3 solver (weight `E⁻¹`, divisor `-κ_ℋ(b)`). -/
def linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₂ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₂ := J_bg.toStage2
  { Ω₀   := δJ₂.Ω₀
    g22  := δJ₂.g22
    g23  := δJ₂.g23
    g33  := δJ₂.g33
    b12  := δJ₂.b12
    b13  := δJ₂.b13
    k22  := δJ₂.k22
    k23  := δJ₂.k23
    k33  := δJ₂.k33
    w1   := fun z =>
      ((1 / 2 : ℝ) *
        linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₂) (projH4 z) 0 1 -
        0 * δJ₂.Ω₀ (projH4 z)) / (-unitKerrKappa b)
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Pointwise algebraic linearized Stage-4 solver (`δΩ₀ = 0`). -/
def linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₃ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J_bg := unitKerrVacJet b hb c
  let J₃ := J_bg.toStage3
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 2 +
      δJ₃.g22 p * J_bg.b22 p + δJ₃.g23 p * J_bg.b23 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 3 +
      δJ₃.g23 p * J_bg.b22 p + δJ₃.g33 p * J_bg.b23 p
  { Ω₀   := δJ₃.Ω₀
    g22  := δJ₃.g22
    g23  := δJ₃.g23
    g33  := δJ₃.g33
    b12  := δJ₃.b12
    b13  := δJ₃.b13
    k22  := δJ₃.k22
    k23  := δJ₃.k23
    k33  := δJ₃.k33
    w1   := δJ₃.w1
    b22  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b23  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

/-- Symmetric covariant linearized Stage-5 RHS (`i ∈ {0, 1, 2}` for `(2,2), (2,3), (3,3)`). -/
def linStage5SymRHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_bg := unitKerrVacJet b hb c
  let J₄ := J_bg.toStage4
  let p := projH4 z
  let h_bg : Fin 3 → ℝ := ![J_bg.h22 p, J_bg.h23 p, J_bg.h33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j p * h_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      pderiv4 0
        (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
          (tanPairA i) (tanPairB i)) p

/-- Stage-0 eigenmode jet perturbation `δg_{AB}(z) = E(z)⁻¹ H_{AB}(z₂, z₃)` (`δΩ₀ = 0`) for `𝒬_shear`. -/
def qShearSym2InitJet (b : ℝ) (H22 H23 H33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => kerrExpWeight b (-1) z * H22 (z 2, z 3)
    g23 := fun z => kerrExpWeight b (-1) z * H23 (z 2, z 3)
    g33 := fun z => kerrExpWeight b (-1) z * H33 (z 2, z 3) }

/-- Stage-0 eigenmode lapse perturbation `δΩ₀(z) = (1/2) E(z)^{-1/2} ω_in(z₂, z₃)` (`δg = 0`) for `𝒬_shear`. -/
def qShearOmegaInitJet (b : ℝ) (ω_in : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    Ω₀ := fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z * ω_in (z 2, z 3) }

/-- Stage-0 eigenmode shear perturbation `δg_{AB}(z) = κ_ℋ(b) E(z)⁻² H_{AB}(z₂, z₃)` (`δΩ₀ = 0`) for `𝒫_sub`. -/
def pSubInitJet (b : ℝ) (H22 H23 H33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H22 (z 2, z 3)
    g23 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H23 (z 2, z 3)
    g33 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * H33 (z 2, z 3) }

/-- Stage-3 pure-`K` eigenmode perturbation `δk_{AB}(z) = E(z)⁻¹ K_{AB}(z₂, z₃)` (`δg = δb₁ = δw₁ = 0`). -/
def pSubKOnlyJet3 (b : ℝ) (K22 K23 K33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    k22 := fun z => kerrExpWeight b (-1) z * K22 (z 2, z 3)
    k23 := fun z => kerrExpWeight b (-1) z * K23 (z 2, z 3)
    k33 := fun z => kerrExpWeight b (-1) z * K33 (z 2, z 3) }

/-- Stage-3 pure-`W₁` eigenmode perturbation `δw₁(z) = E(z)⁻¹ W₁(z₂, z₃)` (`δg = δb₁ = δk = 0`). -/
def pSubW1OnlyJet3 (b : ℝ) (W1 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    w1 := fun z => kerrExpWeight b (-1) z * W1 (z 2, z 3) }

/-- Pointwise single-slice (`v = 1`) symmetric-tensor block of `𝒬_shear` (order `≤ 2`). -/
def kerrF2Sym2Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage2RHS b hb c
    (linStage1Step (-unitKerrKappa b) b hb c (qShearSym2InitJet b H22 H23 H33))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) lapse-scalar block of `𝒬_shear` (order `≤ 2`). -/
def kerrF2OmegaPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (ω_in : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage2RHS b hb c
    (linStage1Step (-unitKerrKappa b) b hb c (qShearOmegaInitJet b ω_in))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) Stage-2 `K` extractor of `𝒫_sub` (order `≤ 2`). -/
def kerrKFullPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  let δJ₂ := linStage2Step b hb c
    (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33))
  match i with
  | 0 => δJ₂.k22 (slicePt4 p)
  | 1 => δJ₂.k23 (slicePt4 p)
  | 2 => δJ₂.k33 (slicePt4 p)

/-- Pointwise single-slice (`v = 1`) Stage-3 `W₁` extractor of `𝒫_sub` (order `≤ 2`). -/
def kerrW1RawPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (p : Pt2) : ℝ :=
  let δJ₃ := linStage3Step b hb c
    (linStage2Step b hb c
      (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))
  δJ₃.w1 (slicePt4 p)

/-- Pointwise single-slice (`v = 1`) Stage 4–5 pure-`K` sub-operator of `𝒫_sub` (order `≤ 2`). -/
def kerrBSubKOnlyPointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (K22 K23 K33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c (pSubKOnlyJet3 b K22 K23 K33))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) Stage 4–5 pure-`W₁` sub-operator of `𝒫_sub` (order `≤ 2`, top symbol `0`). -/
def kerrBSubW1Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (W1 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c (pSubW1OnlyJet3 b W1))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) full Stage 1–5 cascade of `𝒫_sub` (order `≤ 4`). -/
def kerrF5Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  linStage5SymRHS b hb c
    (linStage4Step b hb c
      (linStage3Step b hb c
        (linStage2Step b hb c
          (linStage1Step (-2 * unitKerrKappa b) b hb c (pSubInitJet b H22 H23 H33)))))
    (slicePt4 p) i

/-- Pointwise single-slice (`v = 1`) lower-order remainder of `𝒫_sub` (genuinely order `≤ 3`!). -/
def kerrRSub3Pointwise (b : ℝ) (hb : |b| < 1) (c : Bool)
    (H22 H23 H33 : Pt2 → ℝ) (i : Fin 3) (p : Pt2) : ℝ :=
  kerrF5Pointwise b hb c H22 H23 H33 i p -
    kerrBSubKOnlyPointwise b hb c
      (kerrKFullPointwise b hb c H22 H23 H33 0)
      (kerrKFullPointwise b hb c H22 H23 H33 1)
      (kerrKFullPointwise b hb c H22 H23 H33 2) i p -
    kerrBSubW1Pointwise b hb c (kerrW1RawPointwise b hb c H22 H23 H33) i p

/-- Joint `C^∞` smoothness on `Set.univ ×ˢ cylH4 0 2` of a `Pt2`-parameterized `DoubleNullJetData4`
family `δJ : Pt2 → DoubleNullJetData4`. -/
structure JetFamilySmoothOn4 (δJ : Pt2 → DoubleNullJetData4) : Prop where
  hΩ₀   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).Ω₀ q.2) (Set.univ ×ˢ cylH4 0 2)
  hg22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hg23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hg33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).g33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb12  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b12 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb13  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b13 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hk33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).k33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hw1   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).w1 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh22  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h22 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh23  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h23 q.2) (Set.univ ×ˢ cylH4 0 2)
  hh33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).h33 q.2) (Set.univ ×ˢ cylH4 0 2)
  hw2   : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).w2 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb32  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b32 q.2) (Set.univ ×ˢ cylH4 0 2)
  hb33  : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).b33 q.2) (Set.univ ×ˢ cylH4 0 2)
  htau3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (δJ q.1).tau3 q.2) (Set.univ ×ˢ cylH4 0 2)

lemma JetFamilySmoothOn4.add {δJ₁ δJ₂ : Pt2 → DoubleNullJetData4}
    (h₁ : JetFamilySmoothOn4 δJ₁) (h₂ : JetFamilySmoothOn4 δJ₂) :
    JetFamilySmoothOn4 (fun p => addJetData4 (δJ₁ p) (δJ₂ p)) :=
  ⟨h₁.hΩ₀.add h₂.hΩ₀, h₁.hg22.add h₂.hg22, h₁.hg23.add h₂.hg23, h₁.hg33.add h₂.hg33,
   h₁.hb12.add h₂.hb12, h₁.hb13.add h₂.hb13, h₁.hk22.add h₂.hk22, h₁.hk23.add h₂.hk23,
   h₁.hk33.add h₂.hk33, h₁.hw1.add h₂.hw1, h₁.hb22.add h₂.hb22, h₁.hb23.add h₂.hb23,
   h₁.hh22.add h₂.hh22, h₁.hh23.add h₂.hh23, h₁.hh33.add h₂.hh33, h₁.hw2.add h₂.hw2,
   h₁.hb32.add h₂.hb32, h₁.hb33.add h₂.hb33, h₁.htau3.add h₂.htau3⟩

lemma JetFamilySmoothOn4.smul (c : ℝ) {δJ : Pt2 → DoubleNullJetData4}
    (h : JetFamilySmoothOn4 δJ) :
    JetFamilySmoothOn4 (fun p => smulJetData4 c (δJ p)) :=
  ⟨contDiffOn_const.mul h.hΩ₀, contDiffOn_const.mul h.hg22, contDiffOn_const.mul h.hg23,
   contDiffOn_const.mul h.hg33, contDiffOn_const.mul h.hb12, contDiffOn_const.mul h.hb13,
   contDiffOn_const.mul h.hk22, contDiffOn_const.mul h.hk23, contDiffOn_const.mul h.hk33,
   contDiffOn_const.mul h.hw1, contDiffOn_const.mul h.hb22, contDiffOn_const.mul h.hb23,
   contDiffOn_const.mul h.hh22, contDiffOn_const.mul h.hh23, contDiffOn_const.mul h.hh33,
   contDiffOn_const.mul h.hw2, contDiffOn_const.mul h.hb32, contDiffOn_const.mul h.hb33,
   contDiffOn_const.mul h.htau3⟩

private lemma contDiff_prodProjH4 :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, projH4 q.2)) :=
  contDiff_fst.prodMk (contDiff_projH4.comp contDiff_snd)

private lemma mapsTo_prodProjH4 :
    MapsTo (fun q : Pt2 × Vec4 => (q.1, projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) (Set.univ ×ˢ cylH4 0 2) :=
  fun _ hq => ⟨trivial, projH4_mem_cylH4.mpr hq.2⟩

private lemma contDiff_pt2PairOfProd :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, (q.2 2, q.2 3))) :=
  contDiff_fst.prodMk
    (((coordCLM4 2).contDiff.comp contDiff_snd).prodMk
      ((coordCLM4 3).contDiff.comp contDiff_snd))

lemma contDiff_uncurry_shiftedMon2D (c : ℝ) (m n : ℕ) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => shiftedMon2D c m n q.1 q.2) := by
  unfold shiftedMon2D
  exact (contDiff_const.mul
    (((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp contDiff_fst)).pow m)).mul
    (((contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst)).pow n)

lemma contDiff_uncurry_taylorMon2 (i : Fin 6) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => taylorMon2 i q.1 q.2) := by
  fin_cases i <;> exact contDiff_uncurry_shiftedMon2D _ _ _

lemma contDiff_uncurry_taylorMon3 (i : Fin 10) :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => taylorMon3 i q.1 q.2) := by
  fin_cases i <;> exact contDiff_uncurry_shiftedMon2D _ _ _

lemma jetFamilySmoothOn4_qShearSym2 (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => qShearSym2InitJet b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_qShearOmega (b : ℝ) {Fω : Pt2 → Pt2 → ℝ}
    (hω : ContDiff ℝ smoothOrder (Function.uncurry Fω)) :
    JetFamilySmoothOn4 (fun p => qShearOmegaInitJet b (Fω p)) := by
  have hw : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) q.2)
      (Set.univ ×ˢ cylH4 0 2) :=
    contDiffOn_const.mul ((contDiff_kerrExpWeight b (-1 / 2)).comp contDiff_snd).contDiffOn
  exact ⟨hw.mul (hω.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSub (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => pSubInitJet b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => unitKerrKappa b * kerrExpWeight b (-2) q.2)
      (Set.univ ×ˢ cylH4 0 2) :=
    contDiffOn_const.mul ((contDiff_kerrExpWeight b (-2)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubKOnly (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiff ℝ smoothOrder (Function.uncurry F22))
    (h23 : ContDiff ℝ smoothOrder (Function.uncurry F23))
    (h33 : ContDiff ℝ smoothOrder (Function.uncurry F33)) :
    JetFamilySmoothOn4 (fun p => pSubKOnlyJet3 b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h23.comp contDiff_pt2PairOfProd).contDiffOn,
    hw.mul (h33.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubW1Only (b : ℝ) {FW : Pt2 → Pt2 → ℝ}
    (hW : ContDiff ℝ smoothOrder (Function.uncurry FW)) :
    JetFamilySmoothOn4 (fun p => pSubW1OnlyJet3 b (FW p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    hw.mul (hW.comp contDiff_pt2PairOfProd).contDiffOn,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linJetMetric4
    {J₀ : DoubleNullJetData4}
    (hJ₀ : JetFamilySmoothOn4 (fun _ => J₀))
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1) q.2 a d)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hu : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => q.2 0) W :=
    ((coordCLM4 0).contDiff.comp contDiff_snd).contDiffOn
  have hew : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) W :=
    Real.contDiff_exp.comp_contDiffOn
      ((hu.mul (hp hJ₀.hw1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hw2)))
  have hΩ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) W :=
    (hp hJ₀.hΩ₀).mul hew
  have hdΩ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2)) +
        (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
          (q.2 0 * (δJ q.1).w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).w2 (projH4 q.2))) W :=
    ((hp hδJ.hΩ₀).mul hew).add
      (hΩ.mul ((hu.mul (hp hδJ.hw1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hw2))))
  have hdom : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        -4 * (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
        ((δJ q.1).Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2)) +
        (J₀.Ω₀ (projH4 q.2) *
          Real.exp (q.2 0 * J₀.w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * J₀.w2 (projH4 q.2))) *
          (q.2 0 * (δJ q.1).w1 (projH4 q.2) + (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).w2 (projH4 q.2)))) W :=
    (contDiffOn_const.mul hΩ).mul hdΩ
  have hb2 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta2 J₀ q.2) W :=
    ((hu.mul (hp hJ₀.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.hb32))
  have hb3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta3 J₀ q.2) W :=
    ((hu.mul (hp hJ₀.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.hb33))
  have hdb2 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta2 (δJ q.1) q.2) W :=
    ((hu.mul (hp hδJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hδJ.hb32))
  have hdb3 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetBeta3 (δJ q.1) q.2) W :=
    ((hu.mul (hp hδJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hδJ.hb33))
  have hg22 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma22 J₀ q.2) W :=
    (((hp hJ₀.hg22).add (hu.mul (hp hJ₀.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg22))
  have hg23 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma23 J₀ q.2) W :=
    (((hp hJ₀.hg23).add (hu.mul (hp hJ₀.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg23))
  have hg33 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetGamma33 J₀ q.2) W :=
    (((hp hJ₀.hg33).add (hu.mul (hp hJ₀.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ₀.hh33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ₀.htau3)).mul (hp hJ₀.hg33))
  have hdg22 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g22 (projH4 q.2) + q.2 0 * (δJ q.1).k22 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h22 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g22 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g22 (projH4 q.2))) W :=
    (((hp hδJ.hg22).add (hu.mul (hp hδJ.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg22)).add ((hp hJ₀.htau3).mul (hp hδJ.hg22))))
  have hdg23 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g23 (projH4 q.2) + q.2 0 * (δJ q.1).k23 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h23 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g23 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g23 (projH4 q.2))) W :=
    (((hp hδJ.hg23).add (hu.mul (hp hδJ.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg23)).add ((hp hJ₀.htau3).mul (hp hδJ.hg23))))
  have hdg33 : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (δJ q.1).g33 (projH4 q.2) + q.2 0 * (δJ q.1).k33 (projH4 q.2) +
        (1 / 2 : ℝ) * (q.2 0) ^ 2 * (δJ q.1).h33 (projH4 q.2) +
        (1 / 12 : ℝ) * (q.2 0) ^ 3 *
          ((δJ q.1).tau3 (projH4 q.2) * J₀.g33 (projH4 q.2) +
           J₀.tau3 (projH4 q.2) * (δJ q.1).g33 (projH4 q.2))) W :=
    (((hp hδJ.hg33).add (hu.mul (hp hδJ.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδJ.hh33))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul
        (((hp hδJ.htau3).mul (hp hJ₀.hg33)).add ((hp hJ₀.htau3).mul (hp hδJ.hg33))))
  have hds2 := ((((hdg22.mul hb2).add (hg22.mul hdb2)).add (hdg23.mul hb3)).add (hg23.mul hdb3)).neg
  have hds3 := ((((hdg23.mul hb2).add (hg23.mul hdb2)).add (hdg33.mul hb3)).add (hg33.mul hdb3)).neg
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (2 : ℝ)) W := contDiffOn_const
  have hdg11 :=
    ((((((hdg22.mul (hb2.pow 2)).add (((hc2.mul hg22).mul hb2).mul hdb2)).add
      (((hc2.mul hdg23).mul hb2).mul hb3)).add
      (((hc2.mul hg23).mul hdb2).mul hb3)).add
      (((hc2.mul hg23).mul hb2).mul hdb3)).add
      (hdg33.mul (hb3.pow 2))).add
      (((hc2.mul hg33).mul hb3).mul hdb3)
  fin_cases a <;> fin_cases d <;>
    simp only [linJetMetric4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact contDiffOn_const
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hdg22
    | exact hdg23
    | exact hdg33

lemma jetFamilySmoothOn4_unitKerrVacJet (b : ℝ) (hb : |b| < 1) (c : Bool) :
    JetFamilySmoothOn4 (fun _ => unitKerrVacJet b hb c) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage0) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage1) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage2) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage3) ∧
    JetFamilySmoothOn4 (fun _ => (unitKerrVacJet b hb c).toStage4) := by
  obtain ⟨hΩ, h22, h23, h33, hb12, hb13, hk22, hk23, hk33, hw1, hb22, hb23, hh22, hh23, hh33, hw2⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  have lift : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f q.2) (Set.univ ×ˢ cylH4 0 2) :=
    fun hf => hf.comp contDiff_snd.contDiffOn fun _ hq => hq.2
  refine ⟨⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1, lift hb22, lift hb23,
      lift hh22, lift hh23, lift hh33, lift hw2,
      contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    ⟨lift hΩ, lift h22, lift h23, lift h33, lift hb12, lift hb13,
      lift hk22, lift hk23, lift hk33, lift hw1, lift hb22, lift hb23,
      contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩⟩

private lemma contDiffOn_uncurry_stage_linRicci_projH4
    (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_fam : JetFamilySmoothOn4 (fun _ => J))
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 =>
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (δJ q.1)) (projH4 q.2) μ ν)
        (Set.univ ×ˢ cylH4 0 2)) ∧
    (∀ α μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 =>
          pderiv4 α
            (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (δJ q.1)) w μ ν)
            (projH4 q.2))
        (Set.univ ×ˢ cylH4 0 2)) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => ricci4 (jetDoubleNullMetric4 J) (projH4 q.2) μ ν)
        (Set.univ ×ˢ cylH4 0 2)) := by
  obtain ⟨hU_open, hH_mem, hM_cd, hM_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_st0
  let W_dom : Set (Pt2 × Vec4) := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J
  have hW_open : IsOpen W_dom := isOpen_univ.prod hU_open
  have hW_sub : W_dom ⊆ Set.univ ×ˢ cylH4 0 2 := fun _ hq => ⟨trivial, hq.2.1⟩
  have hg₀_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => jetDoubleNullMetric4 J q.2 r s) W_dom :=
    fun r s => (hM_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1
  have hdet₀_W : ∀ q ∈ W_dom, (jetDoubleNullMetric4 J q.2).det ≠ 0 :=
    fun _ hq => hM_det _ hq.2
  have hg₁_W : ∀ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linJetMetric4 J (δJ q.1) q.2 r s) W_dom :=
    fun r s => (contDiffOn_uncurry_linJetMetric4 hJ_fam hδJ r s).mono hW_sub
  obtain ⟨hlin, hplin⟩ :=
    contDiffOn_uncurry_linRicci4 (g₁ := fun p => linJetMetric4 J (δJ p))
      hW_open hg₀_W hdet₀_W hg₁_W
  have hmaps_dom : MapsTo (fun q : Pt2 × Vec4 => (q.1, projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) W_dom :=
    fun q hq => ⟨trivial, hH_mem (projH4 q.2) (projH4_mem_cylH4.mpr hq.2) (projH4_zero q.2)⟩
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J.Ω₀ w := fun w _ => by
    have hΩ_eq : J.Ω₀ = (unitKerrVacJet b hb c).Ω₀ := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.Ω₀ hJ_st0
    rw [hΩ_eq]; exact collarOmega0_pos _ _ _
  have hg22 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w := fun w _ => by
    have hg_eq : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    rw [hg_eq]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [(unitKerrSlice_collarG_eq b (le_of_lt hb) c w).1]
    exact unitKerrHorG22_pos b _
  have hdet0 : ∀ w ∈ cylH4 0 2, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 := fun w _ => by
    have h22 : J.g22 = (unitKerrVacJet b hb c).g22 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g22 hJ_st0
    have h23 : J.g23 = (unitKerrVacJet b hb c).g23 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g23 hJ_st0
    have h33 : J.g33 = (unitKerrVacJet b hb c).g33 := by
      simpa [DoubleNullJetData4.toStage0] using congrArg DoubleNullJetData4.g33 hJ_st0
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
    rw [h22, h23, h33]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact unitKerrHorDet_pos b _
  refine ⟨fun μ ν => (hlin μ ν).comp contDiff_prodProjH4.contDiffOn hmaps_dom,
    fun α μ ν => (hplin α μ ν).comp contDiff_prodProjH4.contDiffOn hmaps_dom,
    fun μ ν => ?_⟩
  have hric_cyl : ContDiffOn ℝ smoothOrder
      (fun z => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν) (cylH4 0 2) :=
    contDiffOn_smooth_of_forall_nat fun m =>
      contDiffOn_ricci4_jet_projH4 m ((hJ_m m).of_le (by omega)) hΩ hg22 hdet0 μ ν
  exact hric_cyl.comp contDiff_snd.contDiffOn fun _ hq => hq.2

lemma jetFamilySmoothOn4_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₀ : Pt2 → DoubleNullJetData4} (hδJ₀ : JetFamilySmoothOn4 δJ₀) :
    JetFamilySmoothOn4 (fun p => linStage1Step μ_div b hb c (δJ₀ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hW_open : IsOpen W := isOpen_univ.prod (isOpen_cylH4 0 2)
  obtain ⟨hbg, hst0, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0 hδJ₀
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hΩ_ne : ∀ q ∈ W, J_bg.Ω₀ q.2 ≠ 0 :=
    fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => J_bg.g22 q.2 * J_bg.g33 q.2 - (J_bg.g23 q.2) ^ 2) W :=
    (hbg.hg22.mul hbg.hg33).sub (hbg.hg23.pow 2)
  have hΔ_ne : ∀ q ∈ W, J_bg.g22 q.2 * J_bg.g33 q.2 - (J_bg.g23 q.2) ^ 2 ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c q.2
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hΔp_cd := hp hΔ_cd
  have hΔp_ne : ∀ q ∈ W,
      J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2 ≠ 0 :=
    fun q hq => hΔ_ne (q.1, projH4 q.2) (mapsTo_prodProjH4 hq)
  have hquot_Ω : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => 2 * (δJ₀ q.1).Ω₀ q.2 / J_bg.Ω₀ q.2) W :=
    (contDiffOn_const.mul hδJ₀.hΩ₀).div hbg.hΩ₀ hΩ_ne
  have hd_Ω := hp (contDiffOn_uncurry_pderiv4 1 hW_open hquot_Ω)
  have hdg22 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg22)
  have hdg23 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg23)
  have hdg33 := hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ₀.hg33)
  have hdrift : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        let p := projH4 q.2
        pderiv4 1 (fun w => 2 * (δJ₀ q.1).Ω₀ w / J_bg.Ω₀ w) p -
          (J_bg.g33 p * pderiv4 1 (δJ₀ q.1).g22 p + J_bg.g22 p * pderiv4 1 (δJ₀ q.1).g33 p -
            2 * J_bg.g23 p * pderiv4 1 (δJ₀ q.1).g23 p) /
          (2 * (J_bg.g22 p * J_bg.g33 p - (J_bg.g23 p) ^ 2))) W :=
    hd_Ω.sub
      (((((hp hbg.hg33).mul hdg22).add ((hp hbg.hg22).mul hdg33)).sub
        ((contDiffOn_const.mul (hp hbg.hg23)).mul hdg23)).div
        (contDiffOn_const.mul hΔp_cd) fun q hq => mul_ne_zero two_ne_zero (hΔp_ne q hq))
  have hP2_bg := (((hp hbg.hg22).mul (hp hbg.hb12)).add ((hp hbg.hg23).mul (hp hbg.hb13))).neg
  have hP3_bg := (((hp hbg.hg23).mul (hp hbg.hb12)).add ((hp hbg.hg33).mul (hp hbg.hb13))).neg
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (4 : ℝ)) W := contDiffOn_const
  have hc8 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (8 : ℝ)) W := contDiffOn_const
  have hδP2 :=
    ((((hdrift.mul hP2_bg).sub
      ((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 1 2))).sub
      (((hc8.mul (hp hbg.hΩ₀)).mul (hp hδJ₀.hΩ₀)).mul (hric 1 2)))).div_const μ_div
  have hδP3 :=
    ((((hdrift.mul hP3_bg).sub
      ((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 1 3))).sub
      (((hc8.mul (hp hbg.hΩ₀)).mul (hp hδJ₀.hΩ₀)).mul (hric 1 3)))).div_const μ_div
  have hq2 := (hδP2.add ((hp hδJ₀.hg22).mul (hp hbg.hb12))).add ((hp hδJ₀.hg23).mul (hp hbg.hb13))
  have hq3 := (hδP3.add ((hp hδJ₀.hg23).mul (hp hbg.hb12))).add ((hp hδJ₀.hg33).mul (hp hbg.hb13))
  have hb12 := ((((hp hbg.hg33).mul hq2).sub ((hp hbg.hg23).mul hq3)).neg).div hΔp_cd hΔp_ne
  have hb13 := (((((hp hbg.hg23).neg).mul hq2).add ((hp hbg.hg22).mul hq3)).neg).div hΔp_cd hΔp_ne
  exact ⟨hδJ₀.hΩ₀, hδJ₀.hg22, hδJ₀.hg23, hδJ₀.hg33, hb12, hb13,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linStage2Mat4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : Pt2 → DoubleNullJetData4} (hδJ : JetFamilySmoothOn4 δJ) (i j : Fin 3) :
    let J_bg := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ q.1).g22 (δJ q.1).g23 (δJ q.1).g33 i j
          (projH4 q.2))
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  have hW_open : IsOpen W := isOpen_univ.prod (isOpen_cylH4 0 2)
  obtain ⟨hbg, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hg22 := hp (hp hbg.hg22)
  have hg23 := hp (hp hbg.hg23)
  have hg33 := hp (hp hbg.hg33)
  have hdg22 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg22))
  have hdg23 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg23))
  have hdg33 := hp (hp (contDiffOn_uncurry_pderiv4 1 hW_open hδJ.hg33))
  have h4Δ : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        4 * (J_bg.g22 (projH4 (projH4 q.2)) * J_bg.g33 (projH4 (projH4 q.2)) -
          (J_bg.g23 (projH4 (projH4 q.2))) ^ 2)) W :=
    contDiffOn_const.mul ((hg22.mul hg33).sub (hg23.pow 2))
  have h4Δ_ne : ∀ q ∈ W,
      4 * (J_bg.g22 (projH4 (projH4 q.2)) * J_bg.g33 (projH4 (projH4 q.2)) -
        (J_bg.g23 (projH4 (projH4 q.2))) ^ 2) ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 (projH4 q.2))
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact mul_ne_zero (by norm_num) (ne_of_gt (unitKerrHorDet_pos b _))
  fin_cases i <;> fin_cases j <;>
    dsimp only [linStage2Mat4, linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one]
  · exact ((((hg22.mul hdg33).add ((contDiffOn_const.mul hg23).mul hdg23)).sub
      ((contDiffOn_const.mul hg33).mul hdg22)).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg22).mul hdg23).add
      ((contDiffOn_const.mul hg23).mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((hg22.mul hdg22).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg23).mul hdg33).sub
      (hg33.mul hdg23)).neg)).div h4Δ h4Δ_ne
  · exact ((((hg22.neg.mul hdg33).sub (hg33.mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((((hg22.neg.mul hdg23).add
      ((contDiffOn_const.mul hg23).mul hdg22)).neg)).div h4Δ h4Δ_ne
  · exact ((hg33.mul hdg33).neg).div h4Δ h4Δ_ne
  · exact (((((contDiffOn_const.mul hg23).mul hdg33).sub
      ((contDiffOn_const.mul hg33).mul hdg23)).neg)).div h4Δ h4Δ_ne
  · exact ((((((contDiffOn_const.mul hg22).mul hdg33).add
      ((contDiffOn_const.mul hg23).mul hdg23)).add (hg33.mul hdg22)).neg)).div h4Δ h4Δ_ne

lemma contDiffOn_uncurry_linStage2RHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : Pt2 → DoubleNullJetData4} (hδJ₁ : JetFamilySmoothOn4 δJ₁) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linStage2RHS b hb c (δJ₁ q.1) q.2 i)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, hst1, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1 hδJ₁
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hk_bg : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (![(unitKerrVacJet b hb c).k22 (projH4 q.2),
           (unitKerrVacJet b hb c).k23 (projH4 q.2),
           (unitKerrVacJet b hb c).k33 (projH4 q.2)] : Fin 3 → ℝ) j) W := by
    intro j
    fin_cases j
    · exact hp hbg.hk22
    · exact hp hbg.hk23
    · exact hp hbg.hk33
  unfold linStage2RHS
  exact ((ContDiffOn.sum fun j _ =>
      (contDiffOn_uncurry_linStage2Mat4 b hb c hδJ₁ i j).mul (hk_bg j)).sub
      ((contDiffOn_const.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin (tanPairA i) (tanPairB i)))).sub
      (((contDiffOn_const.mul (hp hbg.hΩ₀)).mul (hp hδJ₁.hΩ₀)).mul
        (hric (tanPairA i) (tanPairB i)))

lemma jetFamilySmoothOn4_linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : Pt2 → DoubleNullJetData4} (hδJ₁ : JetFamilySmoothOn4 δJ₁) :
    JetFamilySmoothOn4 (fun p => linStage2Step b hb c (δJ₁ p)) :=
  ⟨hδJ₁.hΩ₀, hδJ₁.hg22, hδJ₁.hg23, hδJ₁.hg33, hδJ₁.hb12, hδJ₁.hb13,
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 0).div_const (-unitKerrKappa b),
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 1).div_const (-unitKerrKappa b),
   (contDiffOn_uncurry_linStage2RHS b hb c hδJ₁ 2).div_const (-unitKerrKappa b),
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
   contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₂ : Pt2 → DoubleNullJetData4} (hδJ₂ : JetFamilySmoothOn4 δJ₂) :
    JetFamilySmoothOn4 (fun p => linStage3Step b hb c (δJ₂ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨_, _, _, hst2, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2 hδJ₂
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  exact ⟨hδJ₂.hΩ₀, hδJ₂.hg22, hδJ₂.hg23, hδJ₂.hg33, hδJ₂.hb12, hδJ₂.hb13,
    hδJ₂.hk22, hδJ₂.hk23, hδJ₂.hk33,
    (((contDiffOn_const.mul (hlin 0 1)).sub
      (contDiffOn_const.mul (hp hδJ₂.hΩ₀)))).div_const (-unitKerrKappa b),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₃ : Pt2 → DoubleNullJetData4} (hδJ₃ : JetFamilySmoothOn4 δJ₃) :
    JetFamilySmoothOn4 (fun p => linStage4Step b hb c (δJ₃ p)) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, _, _, hst3, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hlin, _, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3 hδJ₃
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  let J_bg := unitKerrVacJet b hb c
  have hΔp_cd : ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2) W :=
    ((hp hbg.hg22).mul (hp hbg.hg33)).sub ((hp hbg.hg23).pow 2)
  have hΔp_ne : ∀ q ∈ W,
      J_bg.g22 (projH4 q.2) * J_bg.g33 (projH4 q.2) - (J_bg.g23 (projH4 q.2)) ^ 2 ≠ 0 := by
    intro q _
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (projH4 q.2)
    dsimp [J_bg, unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Pt2 × Vec4 => (4 : ℝ)) W := contDiffOn_const
  have hq2 := (((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 0 2)).add
    ((hp hδJ₃.hg22).mul (hp hbg.hb22))).add ((hp hδJ₃.hg23).mul (hp hbg.hb23))
  have hq3 := (((hc4.mul ((hp hbg.hΩ₀).pow 2)).mul (hlin 0 3)).add
    ((hp hδJ₃.hg23).mul (hp hbg.hb22))).add ((hp hδJ₃.hg33).mul (hp hbg.hb23))
  have hb22 := ((((hp hbg.hg33).mul hq2).sub ((hp hbg.hg23).mul hq3)).neg).div hΔp_cd hΔp_ne
  have hb23 := (((((hp hbg.hg23).neg).mul hq2).add ((hp hbg.hg22).mul hq3)).neg).div hΔp_cd hΔp_ne
  exact ⟨hδJ₃.hΩ₀, hδJ₃.hg22, hδJ₃.hg23, hδJ₃.hg33, hδJ₃.hb12, hδJ₃.hb13,
    hδJ₃.hk22, hδJ₃.hk23, hδJ₃.hk33, hδJ₃.hw1, hb22, hb23,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma contDiffOn_uncurry_linStage5SymRHS (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₄ : Pt2 → DoubleNullJetData4} (hδJ₄ : JetFamilySmoothOn4 δJ₄) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 => linStage5SymRHS b hb c (δJ₄ q.1) q.2 i)
      (Set.univ ×ˢ cylH4 0 2) := by
  let W : Set (Pt2 × Vec4) := Set.univ ×ˢ cylH4 0 2
  obtain ⟨hbg, _, _, _, _, hst4⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨_, hplin, _⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c
    (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4 hδJ₄
  have hp : ∀ {f : Pt2 × Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f (q.1, projH4 q.2)) W :=
    fun hf => hf.comp contDiff_prodProjH4.contDiffOn mapsTo_prodProjH4
  have hh_bg : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder
      (fun q : Pt2 × Vec4 =>
        (![(unitKerrVacJet b hb c).h22 (projH4 q.2),
           (unitKerrVacJet b hb c).h23 (projH4 q.2),
           (unitKerrVacJet b hb c).h33 (projH4 q.2)] : Fin 3 → ℝ) j) W := by
    intro j
    fin_cases j
    · exact hp hbg.hh22
    · exact hp hbg.hh23
    · exact hp hbg.hh33
  unfold linStage5SymRHS
  exact (ContDiffOn.sum fun j _ =>
      (contDiffOn_uncurry_linStage2Mat4 b hb c hδJ₄ i j).mul (hh_bg j)).sub
      ((contDiffOn_const.mul ((hp hbg.hΩ₀).pow 2)).mul (hplin 0 (tanPairA i) (tanPairB i)))

/-- Single-jet `C^∞` smoothness on `cylH4 0 2` (as a constant `Pt2`-family). -/
abbrev JetSmoothOn4 (δJ : DoubleNullJetData4) : Prop :=
  JetFamilySmoothOn4 (fun _ => δJ)

private lemma mapsTo_pt2PairOfProd :
    MapsTo (fun q : Pt2 × Vec4 => (q.1, (q.2 2, q.2 3)))
      (Set.univ ×ˢ cylH4 0 2) (Set.univ ×ˢ stereoDisk2 4) :=
  fun _ hq => ⟨trivial, by simpa [stereoDisk2, normSq2] using hq.2.2⟩

private lemma contDiff_prodSlicePt4 :
    ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => (q.1, slicePt4 q.2)) :=
  contDiff_fst.prodMk (contDiff_slicePt4.comp contDiff_snd)

private lemma mapsTo_prodSlicePt4 :
    MapsTo (fun q : Pt2 × Pt2 => (q.1, slicePt4 q.2))
      (Set.univ ×ˢ stereoDisk2 4) (Set.univ ×ˢ cylH4 0 2) :=
  fun _ hq => ⟨trivial, (slicePt4_mem_cylH4_of_disk4 hq.2).1⟩

lemma contDiffOn_uncurry_slicePt4_eval {F : Pt2 × Vec4 → ℝ}
    (hF : ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ cylH4 0 2)) :
    ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F (q.1, slicePt4 q.2))
      (Set.univ ×ˢ stereoDisk2 4) ∧
    ContDiffOn ℝ smoothOrder (fun p : Pt2 => F (p, slicePt4 p)) (stereoDisk2 4) :=
  ⟨hF.comp contDiff_prodSlicePt4.contDiffOn mapsTo_prodSlicePt4,
   hF.comp (contDiff_id.prodMk contDiff_slicePt4).contDiffOn
     fun _ hp => ⟨trivial, (slicePt4_mem_cylH4_of_disk4 hp).1⟩⟩

lemma jetFamilySmoothOn4_pSubKOnly_on (b : ℝ) {F22 F23 F33 : Pt2 → Pt2 → ℝ}
    (h22 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F22 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4))
    (h23 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F23 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4))
    (h33 : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F33 q.1 q.2) (Set.univ ×ˢ stereoDisk2 4)) :
    JetFamilySmoothOn4 (fun p => pSubKOnlyJet3 b (F22 p) (F23 p) (F33 p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const,
    hw.mul (h22.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    hw.mul (h23.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    hw.mul (h33.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩

lemma jetFamilySmoothOn4_pSubW1Only_on (b : ℝ) {FW : Pt2 → Pt2 → ℝ}
    (hW : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => FW q.1 q.2) (Set.univ ×ˢ stereoDisk2 4)) :
    JetFamilySmoothOn4 (fun p => pSubW1OnlyJet3 b (FW p)) := by
  have hw : ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2)
      (Set.univ ×ˢ cylH4 0 2) := ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn
  exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    hw.mul (hW.comp contDiff_pt2PairOfProd.contDiffOn mapsTo_pt2PairOfProd),
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
lemma contDiffOn_cylH4_of_jetSmoothOn4 {δJ : DoubleNullJetData4} (h : JetSmoothOn4 δJ) :
    ContDiffOn ℝ smoothOrder δJ.Ω₀ (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.g33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b12 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b13 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.k33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.w1 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h22 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h23 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.h33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.w2 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b32 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.b33 (cylH4 0 2) ∧
    ContDiffOn ℝ smoothOrder δJ.tau3 (cylH4 0 2) := by
  have pull : ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => f q.2) (Set.univ ×ˢ cylH4 0 2) →
      ContDiffOn ℝ smoothOrder f (cylH4 0 2) := fun hf =>
    hf.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
      fun _ hz => ⟨trivial, hz⟩
  exact ⟨pull h.hΩ₀, pull h.hg22, pull h.hg23, pull h.hg33, pull h.hb12, pull h.hb13,
    pull h.hk22, pull h.hk23, pull h.hk33, pull h.hw1, pull h.hb22, pull h.hb23,
    pull h.hh22, pull h.hh23, pull h.hh33, pull h.hw2, pull h.hb32, pull h.hb33, pull h.htau3⟩

lemma contDiffOn_pull_pt2_zero_on {U : Set Vec4} {F : Pt2 × Vec4 → ℝ}
    (hF : ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ U)) :
    ContDiffOn ℝ smoothOrder (fun z : Vec4 => F ((0, 0), z)) U :=
  hF.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
    fun _ hz => ⟨trivial, hz⟩

lemma contDiffOn_linJetMetric4_of_jetSmoothOn4
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOn4 J₀) (hδJ : JetSmoothOn4 δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun z => linJetMetric4 J₀ δJ z a d) (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linJetMetric4 (J₀ := J₀) (δJ := fun _ => δJ) hJ₀ hδJ a d)

lemma JetSmoothOn4.add {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetSmoothOn4 (addJetData4 δJ₁ δJ₂) :=
  JetFamilySmoothOn4.add (δJ₁ := fun _ => δJ₁) (δJ₂ := fun _ => δJ₂) h₁ h₂

lemma JetSmoothOn4.smul (a : ℝ) {δJ : DoubleNullJetData4}
    (h : JetSmoothOn4 δJ) :
    JetSmoothOn4 (smulJetData4 a δJ) :=
  JetFamilySmoothOn4.smul a (δJ := fun _ => δJ) h

lemma jetSmoothOn4_linStage1Step (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₀ : DoubleNullJetData4} (hδJ₀ : JetSmoothOn4 δJ₀) :
    JetSmoothOn4 (linStage1Step μ_div b hb c δJ₀) :=
  jetFamilySmoothOn4_linStage1Step μ_div b hb c (δJ₀ := fun _ => δJ₀) hδJ₀

lemma jetSmoothOn4_linStage2Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (hδJ₁ : JetSmoothOn4 δJ₁) :
    JetSmoothOn4 (linStage2Step b hb c δJ₁) :=
  jetFamilySmoothOn4_linStage2Step b hb c (δJ₁ := fun _ => δJ₁) hδJ₁

lemma jetSmoothOn4_linStage3Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₂ : DoubleNullJetData4} (hδJ₂ : JetSmoothOn4 δJ₂) :
    JetSmoothOn4 (linStage3Step b hb c δJ₂) :=
  jetFamilySmoothOn4_linStage3Step b hb c (δJ₂ := fun _ => δJ₂) hδJ₂

lemma jetSmoothOn4_linStage4Step (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₃ : DoubleNullJetData4} (hδJ₃ : JetSmoothOn4 δJ₃) :
    JetSmoothOn4 (linStage4Step b hb c δJ₃) :=
  jetFamilySmoothOn4_linStage4Step b hb c (δJ₃ := fun _ => δJ₃) hδJ₃

lemma contDiffOn_linStage2Mat4_of_jetSmoothOn4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ) (i j : Fin 3) :
    let J_bg := unitKerrVacJet b hb c
    ContDiffOn ℝ smoothOrder
      (fun z : Vec4 =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ.g22 δJ.g23 δJ.g33 i j (projH4 z))
      (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linStage2Mat4 b hb c (δJ := fun _ => δJ) hδJ i j)

lemma contDiffOn_linStage2RHS_of_jetSmoothOn4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (hδJ₁ : JetSmoothOn4 δJ₁) (i : Fin 3) :
    ContDiffOn ℝ smoothOrder (fun z : Vec4 => linStage2RHS b hb c δJ₁ z i) (cylH4 0 2) :=
  contDiffOn_pull_pt2_zero_on
    (contDiffOn_uncurry_linStage2RHS b hb c (δJ₁ := fun _ => δJ₁) hδJ₁ i)

lemma contDiffOn_stage_linRicci_projH4_of_jetSmoothOn4
    (b : ℝ) (hb : |b| < 1) (c : Bool)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_fam : JetSmoothOn4 J)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 =>
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (projH4 z) μ ν)
        (cylH4 0 2)) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun z : Vec4 => ricci4 (jetDoubleNullMetric4 J) (projH4 z) μ ν)
        (cylH4 0 2)) := by
  obtain ⟨hlin, _, hric⟩ := contDiffOn_uncurry_stage_linRicci_projH4 b hb c J hJ_m hJ_st0 hJ_fam
    (δJ := fun _ => δJ) hδJ
  have pull : ∀ {F : Pt2 × Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder F (Set.univ ×ˢ cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z : Vec4 => F ((0, 0), z)) (cylH4 0 2) := fun hF =>
    hF.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
      fun _ hz => ⟨trivial, hz⟩
  exact ⟨fun μ ν => pull (hlin μ ν), fun μ ν => pull (hric μ ν)⟩

/-- Joint `C^∞` smoothness on `Set.univ ×ˢ stereoDisk2 4` (and diagonal `stereoDisk2 4` smoothness)
of all 8 pointwise planar operators on smooth `Pt2`-parameterized input families. -/
lemma contDiffOn_uncurry_kerrPlanarOps (b : ℝ) (hb : |b| < 1) (c : Bool) :
    (∀ {F22 F23 F33 : Pt2 → Pt2 → ℝ},
      ContDiff ℝ smoothOrder (Function.uncurry F22) →
      ContDiff ℝ smoothOrder (Function.uncurry F23) →
      ContDiff ℝ smoothOrder (Function.uncurry F33) →
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrF2Sym2Pointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrF2Sym2Pointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrKFullPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Pt2 => kerrW1RawPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) q.2)
        (Set.univ ×ˢ stereoDisk2 4) ∧
       ContDiffOn ℝ smoothOrder
        (fun p : Pt2 => kerrW1RawPointwise b hb c (F22 p) (F23 p) (F33 p) p)
        (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrBSubKOnlyPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrBSubKOnlyPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrRSub3Pointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrRSub3Pointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4))) ∧
    (∀ {Fω : Pt2 → Pt2 → ℝ},
      ContDiff ℝ smoothOrder (Function.uncurry Fω) →
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrF2OmegaPointwise b hb c (Fω q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrF2OmegaPointwise b hb c (Fω p) i p)
          (stereoDisk2 4)) ∧
      (∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrBSubW1Pointwise b hb c (Fω q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrBSubW1Pointwise b hb c (Fω p) i p)
          (stereoDisk2 4))) := by
  refine ⟨fun {F22 F23 F33} h22 h23 h33 => ?_, fun {Fω} hω => ?_⟩
  · have hJ1_q := jetFamilySmoothOn4_linStage1Step (-unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_qShearSym2 b h22 h23 h33)
    have hJ1_p := jetFamilySmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_pSub b h22 h23 h33)
    have hJ2_p := jetFamilySmoothOn4_linStage2Step b hb c hJ1_p
    have hJ3_p := jetFamilySmoothOn4_linStage3Step b hb c hJ2_p
    have hJ4_p := jetFamilySmoothOn4_linStage4Step b hb c hJ3_p
    have hK : ∀ i : Fin 3,
        ContDiffOn ℝ smoothOrder
          (fun q : Pt2 × Pt2 => kerrKFullPointwise b hb c (F22 q.1) (F23 q.1) (F33 q.1) i q.2)
          (Set.univ ×ˢ stereoDisk2 4) ∧
        ContDiffOn ℝ smoothOrder
          (fun p : Pt2 => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) i p)
          (stereoDisk2 4) := by
      intro i
      fin_cases i
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk22
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk23
      · exact contDiffOn_uncurry_slicePt4_eval hJ2_p.hk33
    have hW := contDiffOn_uncurry_slicePt4_eval hJ3_p.hw1
    have hJ4_Konly := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubKOnly b h22 h23 h33)
    have hJ4_Kcomp := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubKOnly_on b
        (F22 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 0 q)
        (F23 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 1 q)
        (F33 := fun p q => kerrKFullPointwise b hb c (F22 p) (F23 p) (F33 p) 2 q)
        (hK 0).1 (hK 1).1 (hK 2).1)
    have hJ4_Wcomp := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubW1Only_on b
        (FW := fun p q => kerrW1RawPointwise b hb c (F22 p) (F23 p) (F33 p) q) hW.1)
    refine ⟨fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage2RHS b hb c hJ1_q i),
      hK, hW,
      fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Konly i),
      fun i => ?_⟩
    obtain ⟨h5_u, h5_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_p i)
    obtain ⟨hBK_u, hBK_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Kcomp i)
    obtain ⟨hBW_u, hBW_d⟩ := contDiffOn_uncurry_slicePt4_eval
      (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_Wcomp i)
    exact ⟨(h5_u.sub hBK_u).sub hBW_u, (h5_d.sub hBK_d).sub hBW_d⟩
  · have hJ1_ω := jetFamilySmoothOn4_linStage1Step (-unitKerrKappa b) b hb c
      (jetFamilySmoothOn4_qShearOmega b hω)
    have hJ4_W := jetFamilySmoothOn4_linStage4Step b hb c
      (jetFamilySmoothOn4_pSubW1Only b hω)
    exact ⟨fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage2RHS b hb c hJ1_ω i),
      fun i => contDiffOn_uncurry_slicePt4_eval (contDiffOn_uncurry_linStage5SymRHS b hb c hJ4_W i)⟩

/-- Explicit inverse matrix of `jetDoubleNullMetric4 J z` whenever `z 0 = 0` (or `J.toStage0 = J`). -/
def invStage0Mat4 (J : DoubleNullJetData4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := projH4 z
  let c01 := -(2 * (J.Ω₀ p) ^ 2)⁻¹
  let Δ := J.g22 p * J.g33 p - (J.g23 p) ^ 2
  !![0,   c01, 0,             0;
     c01, 0,   0,             0;
     0,   0,   J.g33 p / Δ,  -J.g23 p / Δ;
     0,   0,  -J.g23 p / Δ,   J.g22 p / Δ]

lemma inv_jetDoubleNullMetric4_eq_invStage0Mat4 (J : DoubleNullJetData4) (z : Vec4)
    (hΩ : J.Ω₀ (projH4 z) ≠ 0)
    (hΔ : J.g22 (projH4 z) * J.g33 (projH4 z) - (J.g23 (projH4 z)) ^ 2 ≠ 0)
    (h0 : z 0 = 0 ∨ J.toStage0 = J) :
    (jetDoubleNullMetric4 J z)⁻¹ = invStage0Mat4 J z := by
  have hmat : jetDoubleNullMetric4 J z =
      let p := projH4 z
      !![0, -2 * (J.Ω₀ p) ^ 2, 0, 0;
         -2 * (J.Ω₀ p) ^ 2, 0, 0, 0;
         0, 0, J.g22 p, J.g23 p;
         0, 0, J.g23 p, J.g33 p] := by
    rcases h0 with hz0 | hst0
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
          jetGamma22, jetGamma23, jetGamma33, hz0]
    · rw [← hst0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [DoubleNullJetData4.toStage0, jetDoubleNullMetric4, doubleNullMetric4,
          jetOmega4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33]
  apply Matrix.inv_eq_right_inv
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [invStage0Mat4, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
     field_simp [hΩ, hΔ]; try ring)

/-- Open-neighborhood congruence for `linRicci4` and `pderiv4 α (linRicci4)`. -/
lemma linRicci4_congr_of_open {V : Set Vec4} (hV : IsOpen V) {g₀ g₁ g₂ : Sym2Field4}
    (heq : ∀ w ∈ V, g₁ w = g₂ w) :
    (∀ w ∈ V, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν) ∧
    (∀ w ∈ V, ∀ α μ ν : Fin 4,
      pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) w =
        pderiv4 α (fun z => linRicci4 g₀ g₂ z μ ν) w) := by
  have hGam : ∀ w ∈ V, ∀ σ r s : Fin 4,
      linChristoffel4 g₀ g₁ w σ r s = linChristoffel4 g₀ g₂ w σ r s := by
    intro w hw σ r s
    have hp : ∀ k a d : Fin 4,
        pderiv4 k (fun z => g₁ z a d) w = pderiv4 k (fun z => g₂ z a d) w := fun k a d =>
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => by rw [heq z hz]) k
    have hB : ∀ ρ : Fin 4, christoffelB4 g₁ w ρ r s = christoffelB4 g₂ w ρ r s := fun ρ => by
      unfold christoffelB4; rw [hp r s ρ, hp s r ρ, hp ρ r s]
    have hI : ∀ ρ : Fin 4, linInv4 g₀ g₁ w σ ρ = linInv4 g₀ g₂ w σ ρ := fun ρ => by
      unfold linInv4; rw [heq w hw]
    unfold linChristoffel4; simp_rw [hB, hI]
  have hRic : ∀ w ∈ V, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν := by
    intro w hw μ ν
    unfold linRicci4 linRiemann4
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp1 : pderiv4 σ (fun z => linChristoffel4 g₀ g₁ z σ ν μ) w =
        pderiv4 σ (fun z => linChristoffel4 g₀ g₂ z σ ν μ) w :=
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hGam z hz σ ν μ) σ
    have hp2 : pderiv4 ν (fun z => linChristoffel4 g₀ g₁ z σ σ μ) w =
        pderiv4 ν (fun z => linChristoffel4 g₀ g₂ z σ σ μ) w :=
      pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hGam z hz σ σ μ) ν
    rw [hp1, hp2]; simp_rw [hGam w hw]
  exact ⟨hRic, fun w hw α μ ν =>
    pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => hRic z hz μ ν) α⟩

lemma linJetMetric4_eq_on_of_jetDataEqOn4 {V : Set Vec4}
    (hV_proj : ∀ w ∈ V, projH4 w ∈ V)
    (J₀ : DoubleNullJetData4) {δJ₁ δJ₂ : DoubleNullJetData4}
    (heq : JetDataEqOn4 V δJ₁ δJ₂) :
    ∀ w ∈ V, linJetMetric4 J₀ δJ₁ w = linJetMetric4 J₀ δJ₂ w := by
  intro w hw
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
    heq (projH4 w) (hV_proj w hw)
  ext a d
  unfold linJetMetric4 jetBeta2 jetBeta3
  dsimp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]

/-- Open-domain congruence across `linStage1Step..linStage5SymRHS` whenever `δJ₁` and `δJ₂` agree on
an open `projH4`-invariant set `V`. -/
lemma linStages_congr_on {V : Set Vec4} (hV : IsOpen V) (hV_proj : ∀ w ∈ V, projH4 w ∈ V)
    (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4} (heq : JetDataEqOn4 V δJ₁ δJ₂) :
    JetDataEqOn4 V (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂) ∧
    (∀ z ∈ V, ∀ i : Fin 3, linStage2RHS b hb c δJ₁ z i = linStage2RHS b hb c δJ₂ z i) ∧
    JetDataEqOn4 V (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂) ∧
    JetDataEqOn4 V (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂) ∧
    JetDataEqOn4 V (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂) ∧
    (∀ z ∈ V, ∀ i : Fin 3, linStage5SymRHS b hb c δJ₁ z i = linStage5SymRHS b hb c δJ₂ z i) := by
  have hp_eq : ∀ (f₁ f₂ : Vec4 → ℝ), (∀ w ∈ V, f₁ w = f₂ w) →
      ∀ z ∈ V, pderiv4 1 f₁ (projH4 z) = pderiv4 1 f₂ (projH4 z) := fun f₁ f₂ hf z hz =>
    pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds (hV_proj z hz)) hf) 1
  have hmat_eq : ∀ z ∈ V, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) =
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₂.g22 δJ₂.g23 δJ₂.g33 i j (projH4 z) := by
    intro z hz i j
    have hpz : projH4 (projH4 z) = projH4 z := projH4_idem z
    unfold linStage2Mat4
    dsimp only
    rw [hpz, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
        hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
        hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz]
  have hric_J : ∀ (J : DoubleNullJetData4) (z : Vec4), z ∈ V →
      (∀ μ ν : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν =
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) (projH4 z) μ ν) ∧
      (∀ α μ ν : Fin 4,
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) w μ ν) (projH4 z) =
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) w μ ν) (projH4 z)) := by
    intro J z hz
    have hc := linRicci4_congr_of_open hV (g₀ := jetDoubleNullMetric4 J)
      (linJetMetric4_eq_on_of_jetDataEqOn4 hV_proj J heq)
    exact ⟨hc.1 (projH4 z) (hV_proj z hz), hc.2 (projH4 z) (hV_proj z hz)⟩
  have hst1 : JetDataEqOn4 V (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, _⟩ := heq z hz
    obtain ⟨ep1, ep2, ep3, ep4, _⟩ := heq (projH4 z) (hV_proj z hz)
    have hr := (hric_J (unitKerrVacJet b hb c).toStage0 z hz).1
    have hdΩ : pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        pderiv4 1 (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) :=
      hp_eq _ _ (fun w hw => by rw [(heq w hw).1]) z hz
    refine ⟨e1, e2, e3, e4, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold linStage1Step; dsimp only
      rw [hdΩ, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz,
          hr 1 2, hr 1 3, ep1, ep2, ep3, ep4]
    · unfold linStage1Step; dsimp only
      rw [hdΩ, hp_eq _ _ (fun w hw => (heq w hw).2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.1) z hz,
          hp_eq _ _ (fun w hw => (heq w hw).2.2.2.1) z hz,
          hr 1 2, hr 1 3, ep1, ep2, ep3, ep4]
  have hrhs2 : ∀ z ∈ V, ∀ i : Fin 3, linStage2RHS b hb c δJ₁ z i = linStage2RHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage2RHS; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage1 z hz).1 (tanPairA i) (tanPairB i),
        (heq (projH4 z) (hV_proj z hz)).1]
    congr 2; refine Finset.sum_congr rfl fun j _ => by rw [hmat_eq z hz i j]
  have hst2 : JetDataEqOn4 V (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := heq z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by dsimp [linStage2Step]; rw [hrhs2 z hz 0],
      by dsimp [linStage2Step]; rw [hrhs2 z hz 1],
      by dsimp [linStage2Step]; rw [hrhs2 z hz 2],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst3 : JetDataEqOn4 V (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := heq z hz
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold linStage3Step; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage2 z hz).1 0 1,
        (heq (projH4 z) (hV_proj z hz)).1]
  have hst4 : JetDataEqOn4 V (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂) := by
    intro z hz
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := heq z hz
    obtain ⟨_, ep2, ep3, ep4, _⟩ := heq (projH4 z) (hV_proj z hz)
    have hr := (hric_J (unitKerrVacJet b hb c).toStage3 z hz).1
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      (unfold linStage4Step; dsimp only; rw [hr 0 2, hr 0 3, ep2, ep3, ep4])
  have hrhs5 : ∀ z ∈ V, ∀ i : Fin 3,
      linStage5SymRHS b hb c δJ₁ z i = linStage5SymRHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage5SymRHS; dsimp only
    rw [(hric_J (unitKerrVacJet b hb c).toStage4 z hz).2 0 (tanPairA i) (tanPairB i)]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hmat_eq z hz i j]
  exact ⟨hst1, hrhs2, hst2, hst3, hst4, hrhs5⟩
private lemma linStage_ric_linear_on_cylH4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂)
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_st0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_sm : JetSmoothOn4 J) :
    ∀ z ∈ cylH4 0 2,
      (∀ μ ν : Fin 4,
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (addJetData4 δJ₁ δJ₂)) (projH4 z) μ ν =
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν +
          linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) (projH4 z) μ ν) ∧
      (∀ (a : ℝ) (μ ν : Fin 4),
        linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J (smulJetData4 a δJ₁)) (projH4 z) μ ν =
          a * linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) (projH4 z) μ ν) ∧
      (∀ α μ ν : Fin 4,
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
          (linJetMetric4 J (addJetData4 δJ₁ δJ₂)) w μ ν) (projH4 z) =
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₁) w μ ν) (projH4 z) +
          pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ₂) w μ ν) (projH4 z)) ∧
      (∀ (a : ℝ) (α μ ν : Fin 4),
        pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
          (linJetMetric4 J (smulJetData4 a δJ₁)) w μ ν) (projH4 z) =
          a * pderiv4 α (fun w => linRicci4 (jetDoubleNullMetric4 J)
            (linJetMetric4 J δJ₁) w μ ν) (projH4 z)) := by
  intro z hz
  obtain ⟨hU_open, hH_mem, hM_cd, hM_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_st0
  have hsub : jetDoubleNullDomain4 0 2 J ⊆ cylH4 0 2 := fun _ hw => hw.1
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hlin := linRicci4_and_pderiv4_linear_on hU_open
    (fun r s => ((hM_cd r s).of_le h4le).mono hsub)
    hM_det
    (fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm h₁ r s).of_le h4le).mono hsub)
    (fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm h₂ r s).of_le h4le).mono hsub)
  have hp_dom : projH4 z ∈ jetDoubleNullDomain4 0 2 J :=
    hH_mem (projH4 z) (projH4_mem_cylH4.mpr hz) (projH4_zero z)
  have hadd_fn : linJetMetric4 J (addJetData4 δJ₁ δJ₂) =
      fun w => linJetMetric4 J δJ₁ w + linJetMetric4 J δJ₂ w := by
    ext w r s; exact congrFun (congrFun (linJetMetric4_add J δJ₁ δJ₂ w) r) s
  have hsm_fn : ∀ a : ℝ, linJetMetric4 J (smulJetData4 a δJ₁) =
      fun w => a • linJetMetric4 J δJ₁ w := fun a => by
    ext w r s; exact congrFun (congrFun (linJetMetric4_smul J a δJ₁ w) r) s
  refine ⟨fun μ ν => by rw [hadd_fn]; exact hlin.1 (projH4 z) hp_dom μ ν,
    fun a μ ν => by rw [hsm_fn a]; exact hlin.2.1 a (projH4 z) hp_dom μ ν,
    fun α μ ν => by rw [hadd_fn]; exact hlin.2.2.1 (projH4 z) hp_dom α μ ν,
    fun a α μ ν => by rw [hsm_fn a]; exact hlin.2.2.2 a (projH4 z) hp_dom α μ ν⟩

private lemma linStage2Mat4_linear_on_cylH4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    (∀ z ∈ cylH4 0 2, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33
        (addJetData4 δJ₁ δJ₂).g22 (addJetData4 δJ₁ δJ₂).g23 (addJetData4 δJ₁ δJ₂).g33
        i j (projH4 z) =
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z) +
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₂.g22 δJ₂.g23 δJ₂.g33 i j (projH4 z)) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i j : Fin 3,
      linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33
        (smulJetData4 a δJ₁).g22 (smulJetData4 a δJ₁).g23 (smulJetData4 a δJ₁).g33
        i j (projH4 z) =
      a * linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨_, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨_, h2_22, h2_23, h2_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₂
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  refine ⟨fun z hz i j => ?_, fun a z hz i j => ?_⟩
  · unfold linStage2Mat4
    dsimp only [addJetData4]
    rw [projH4_idem,
        pderiv4_add (hdiff_at h1_22 z hz) (hdiff_at h2_22 z hz) 1,
        pderiv4_add (hdiff_at h1_23 z hz) (hdiff_at h2_23 z hz) 1,
        pderiv4_add (hdiff_at h1_33 z hz) (hdiff_at h2_33 z hz) 1]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)
  · unfold linStage2Mat4
    dsimp only [smulJetData4]
    rw [projH4_idem,
        pderiv4_const_mul (hdiff_at h1_22 z hz) a 1,
        pderiv4_const_mul (hdiff_at h1_23 z hz) a 1,
        pderiv4_const_mul (hdiff_at h1_33 z hz) a 1]
    fin_cases i <;> fin_cases j <;>
      (simp only [linStage2MatEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one]; ring)

private lemma linStages_add_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨h2_Ω, h2_22, h2_23, h2_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₂
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, hst0_f, hst1_f, hst2_f, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  have hmat_lin := (linStage2Mat4_linear_on_cylH4 b hb c h₁ h₂).1
  have hΩ1_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h1_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hΩ2_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h2_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hr0 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0_f
  have hr1 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1_f
  have hr2 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2_f
  have hr3 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3_f
  have hr4 := linStage_ric_linear_on_cylH4 b hb c h₁ h₂ (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4_f
  have hst1_add : JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) := by
    intro z hz
    have hdΩ : pderiv4 1 (fun w => 2 * (δJ₁.Ω₀ w + δJ₂.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) +
        pderiv4 1 (fun w => 2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) := by
      have hfn : (fun w => 2 * (δJ₁.Ω₀ w + δJ₂.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) =
          fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w +
            2 * δJ₂.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w := by ext w; ring
      rw [hfn, pderiv4_add (hdiff_at hΩ1_cd z hz) (hdiff_at hΩ2_cd z hz) 1]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring, by dsimp only [linStage1Step, addJetData4]; ring,
      by dsimp only [linStage1Step, addJetData4]; ring⟩ <;>
    · unfold linStage1Step; dsimp only
      rw [(hr0 z hz).1 1 2, (hr0 z hz).1 1 3]
      dsimp only [addJetData4]
      rw [hdΩ,
          pderiv4_add (hdiff_at h1_22 z hz) (hdiff_at h2_22 z hz) 1,
          pderiv4_add (hdiff_at h1_23 z hz) (hdiff_at h2_23 z hz) 1,
          pderiv4_add (hdiff_at h1_33 z hz) (hdiff_at h2_33 z hz) 1]
      ring
  have hrhs2_add : ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage2RHS; simp_rw [hmat_lin z hz i]
    rw [(hr1 z hz).1 (tanPairA i) (tanPairB i)]
    dsimp [addJetData4]; simp only [Fin.sum_univ_three]; ring
  have hst2_add : JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) := by
    intro z hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 0 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 0 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 0]; ring,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 1 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 1 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 1]; ring,
      by change linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z 2 / (-unitKerrKappa b) =
           linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b) + linStage2RHS b hb c δJ₂ z 2 / (-unitKerrKappa b)
         rw [hrhs2_add z hz 2]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring,
      by dsimp only [linStage2Step, addJetData4]; ring, by dsimp only [linStage2Step, addJetData4]; ring⟩
  have hst3_add : JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) := by
    intro z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring, by dsimp only [linStage3Step, addJetData4]; ring,
      by dsimp only [linStage3Step, addJetData4]; ring⟩
    unfold linStage3Step; dsimp only; rw [(hr2 z hz).1 0 1]; dsimp only [addJetData4]; ring
  have hst4_add : JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) := by
    intro z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring, by dsimp only [linStage4Step, addJetData4]; ring,
      by dsimp only [linStage4Step, addJetData4]; ring⟩ <;>
    · unfold linStage4Step; dsimp only
      rw [(hr3 z hz).1 0 2, (hr3 z hz).1 0 3]; dsimp only [addJetData4]; ring
  have hrhs5_add : ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i := by
    intro z hz i
    unfold linStage5SymRHS; simp_rw [hmat_lin z hz i]
    rw [(hr4 z hz).2.2.1 0 (tanPairA i) (tanPairB i)]
    simp only [Fin.sum_univ_three]; ring
  exact ⟨hst1_add, hrhs2_add, hst2_add, hst3_add, hst4_add, hrhs5_add⟩

private lemma linStages_smul_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ : DoubleNullJetData4} (h₁ : JetSmoothOn4 δJ₁) :
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁))) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁))) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁))) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁))) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i) := by
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  obtain ⟨h1_Ω, h1_22, h1_23, h1_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 h₁
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨_, hst0_f, hst1_f, hst2_f, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hdiff_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ z ∈ cylH4 0 2, DifferentiableAt ℝ f (projH4 z) := fun hf z hz =>
    (hf.contDiffAt (hopen_cyl.mem_nhds (projH4_mem_cylH4.mpr hz))).differentiableAt
      (by simp [smoothOrder])
  have hmat_sm := (linStage2Mat4_linear_on_cylH4 b hb c h₁ h₁).2
  have hΩ1_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylH4 0 2) :=
    (contDiffOn_const.mul h1_Ω).div hbg_Ω fun _ _ => ne_of_gt (collarOmega0_pos _ _ _)
  have hr0 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage0
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hst0_f
  have hr1 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage1
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hst1_f
  have hr2 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage2
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hst2_f
  have hr3 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage3
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hst3_f
  have hr4 := linStage_ric_linear_on_cylH4 b hb c h₁ h₁ (unitKerrVacJet b hb c).toStage4
    (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hst4_f
  have hst1_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁)) := by
    intro a z hz
    have hdΩ : pderiv4 1 (fun w => 2 * (a * δJ₁.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) =
        a * pderiv4 1 (fun w => 2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (projH4 z) := by
      have hfn : (fun w => 2 * (a * δJ₁.Ω₀ w) / (unitKerrVacJet b hb c).Ω₀ w) =
          fun w => a * (2 * δJ₁.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) := by ext w; ring
      rw [hfn, pderiv4_const_mul (hdiff_at hΩ1_cd z hz) a 1]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring, by dsimp only [linStage1Step, smulJetData4]; ring,
      by dsimp only [linStage1Step, smulJetData4]; ring⟩ <;>
    · unfold linStage1Step; dsimp only
      rw [(hr0 z hz).2.1 a 1 2, (hr0 z hz).2.1 a 1 3]
      dsimp only [smulJetData4]
      rw [hdΩ,
          pderiv4_const_mul (hdiff_at h1_22 z hz) a 1,
          pderiv4_const_mul (hdiff_at h1_23 z hz) a 1,
          pderiv4_const_mul (hdiff_at h1_33 z hz) a 1]
      ring
  have hrhs2_sm : ∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i := by
    intro a z hz i
    unfold linStage2RHS; simp_rw [hmat_sm a z hz i]
    rw [(hr1 z hz).2.1 a (tanPairA i) (tanPairB i)]
    dsimp [smulJetData4]; simp only [Fin.sum_univ_three]; ring
  have hst2_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁)) := by
    intro a z hz
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 0 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 0 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 0]; ring,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 1 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 1 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 1]; ring,
      by change linStage2RHS b hb c (smulJetData4 a δJ₁) z 2 / (-unitKerrKappa b) =
           a * (linStage2RHS b hb c δJ₁ z 2 / (-unitKerrKappa b))
         rw [hrhs2_sm a z hz 2]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring,
      by dsimp only [linStage2Step, smulJetData4]; ring, by dsimp only [linStage2Step, smulJetData4]; ring⟩
  have hst3_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁)) := by
    intro a z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring, by dsimp only [linStage3Step, smulJetData4]; ring,
      by dsimp only [linStage3Step, smulJetData4]; ring⟩
    unfold linStage3Step; dsimp only; rw [(hr2 z hz).2.1 a 0 1]; dsimp only [smulJetData4]; ring
  have hst4_sm : ∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁)) := by
    intro a z hz
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring, by dsimp only [linStage4Step, smulJetData4]; ring,
      by dsimp only [linStage4Step, smulJetData4]; ring⟩ <;>
    · unfold linStage4Step; dsimp only
      rw [(hr3 z hz).2.1 a 0 2, (hr3 z hz).2.1 a 0 3]; dsimp only [smulJetData4]; ring
  have hrhs5_sm : ∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i := by
    intro a z hz i
    unfold linStage5SymRHS; simp_rw [hmat_sm a z hz i]
    rw [(hr4 z hz).2.2.2 a 0 (tanPairA i) (tanPairB i)]
    simp only [Fin.sum_univ_three]; ring
  exact ⟨hst1_sm, hrhs2_sm, hst2_sm, hst3_sm, hst4_sm, hrhs5_sm⟩

/-- Exact `ℝ`-linearity on `cylH4 0 2` of `linStage1Step..linStage5SymRHS` for `C^∞` jet perturbations. -/
lemma linStages_linear_on_cylH4 (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ₁ δJ₂ : DoubleNullJetData4}
    (h₁ : JetSmoothOn4 δJ₁) (h₂ : JetSmoothOn4 δJ₂) :
    JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage1Step μ_div b hb c δJ₁) (linStage1Step μ_div b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage1Step μ_div b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage1Step μ_div b hb c δJ₁))) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage2RHS b hb c δJ₁ z i + linStage2RHS b hb c δJ₂ z i) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage2RHS b hb c (smulJetData4 a δJ₁) z i = a * linStage2RHS b hb c δJ₁ z i) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage2Step b hb c δJ₁) (linStage2Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage2Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage2Step b hb c δJ₁))) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage3Step b hb c δJ₁) (linStage3Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage3Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage3Step b hb c δJ₁))) ∧
    JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (addJetData4 δJ₁ δJ₂))
      (addJetData4 (linStage4Step b hb c δJ₁) (linStage4Step b hb c δJ₂)) ∧
    (∀ a : ℝ, JetDataEqOn4 (cylH4 0 2)
      (linStage4Step b hb c (smulJetData4 a δJ₁))
      (smulJetData4 a (linStage4Step b hb c δJ₁))) ∧
    (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (addJetData4 δJ₁ δJ₂) z i =
        linStage5SymRHS b hb c δJ₁ z i + linStage5SymRHS b hb c δJ₂ z i) ∧
    (∀ (a : ℝ), ∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
      linStage5SymRHS b hb c (smulJetData4 a δJ₁) z i = a * linStage5SymRHS b hb c δJ₁ z i) := by
  obtain ⟨a1, a2r, a2, a3, a4, a5r⟩ := linStages_add_on_cylH4 μ_div b hb c h₁ h₂
  obtain ⟨s1, s2r, s2, s3, s4, s5r⟩ := linStages_smul_on_cylH4 μ_div b hb c h₁
  exact ⟨a1, s1, a2r, s2r, a2, s2, a3, s3, a4, s4, a5r, s5r⟩

lemma contDiffOn_smooth_pderiv4 {U : Set Vec4} (hU : IsOpen U) (μ : Fin 4)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ smoothOrder f U) :
    ContDiffOn ℝ smoothOrder (pderiv4 μ f) U :=
  contDiffOn_smooth_of_forall_nat fun m =>
    contDiffOn_pderiv4_of_open m μ hU (hf.of_le (WithTop.coe_le_coe.mpr le_top))

lemma mkVec4_zero_mem_cylH4 {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2) :
    mkVec4 0 v p₀.1 p₀.2 ∈ cylH4 0 2 :=
  ⟨⟨by simpa using hv.1, by simpa using hv.2⟩,
   by simpa [stereoDisk2, normSq2] using hp₀⟩

end TruthMines.SubextremalKerrHorizonGluing
