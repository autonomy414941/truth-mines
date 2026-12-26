module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingTensors
public import TruthMines.Results.SubextremalKerrHorizonGluing.HorizonCollar

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 4B. Algebraic Linearized Ricci Calculus (`linRicci4`) and Parametric `C^∞` Smoothness -/

/-- Joint `C^∞` (`smoothOrder = ⊤`) smoothness of `(p, z) ↦ pderiv4 μ (fun w => f (p, w)) z` on an
open set `W ⊆ Pt2 × Vec4` whenever `f` is `C^∞` on `W`. -/
lemma contDiffOn_uncurry_pderiv4 (μ : Fin 4) {W : Set (Pt2 × Vec4)} (hW : IsOpen W)
    {f : Pt2 × Vec4 → ℝ} (hf : ContDiffOn ℝ smoothOrder f W) :
    ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => pderiv4 μ (fun w => f (q.1, w)) q.2) W := by
  let dir : Pt2 × Vec4 := (((0 : ℝ), (0 : ℝ)), basisVec4 μ)
  have heq : EqOn (fun q : Pt2 × Vec4 => pderiv4 μ (fun w => f (q.1, w)) q.2)
      (⇑(ContinuousLinearMap.apply ℝ ℝ dir) ∘ fderiv ℝ f) W := by
    rintro ⟨p, z⟩ hpz
    have hd : DifferentiableAt ℝ f (p, z) :=
      (hf.contDiffAt (hW.mem_nhds hpz)).differentiableAt (by simp [smoothOrder])
    have hemb : HasFDerivAt (fun w : Vec4 => (p, w))
        ((0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)) z :=
      (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
    have hcomp : HasFDerivAt (fun w : Vec4 => f (p, w))
        ((fderiv ℝ f (p, z)).comp
          ((0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4))) z :=
      hd.hasFDerivAt.comp z hemb
    change fderiv ℝ (fun w : Vec4 => f (p, w)) z (basisVec4 μ) = fderiv ℝ f (p, z) dir
    rw [hcomp.fderiv]
    rfl
  refine ContDiffOn.congr ?_ heq
  intro q hq
  have htop : smoothOrder = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  have hca : ContDiffAt ℝ (⊤ : ℕ∞) f q := by
    rw [htop] at hf; exact hf.contDiffAt (hW.mem_nhds hq)
  have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) q := hca.fderiv_right (by simp)
  rw [htop]
  exact (((ContinuousLinearMap.apply ℝ ℝ dir).contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp q hdf).contDiffWithinAt

/-- Covariant Christoffel bracket `∂_μ g_{ν ρ} + ∂_ν g_{μ ρ} - ∂_ρ g_{μ ν}` (linear in `g`). -/
def christoffelB4 (g : Sym2Field4) (x : Vec4) (ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => g z ν ρ) x +
    pderiv4 ν (fun z => g z μ ρ) x -
    pderiv4 ρ (fun z => g z μ ν) x

lemma christoffel4_eq_sum_christoffelB4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) :
    christoffel4 g x σ μ ν =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ * christoffelB4 g x ρ μ ν := rfl

/-- Linearized inverse metric `-(g₀⁻¹ g₁ g₀⁻¹)` at `x`. -/
def linInv4 (g₀ g₁ : Sym2Field4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  -((g₀ x)⁻¹ * g₁ x * (g₀ x)⁻¹)

/-- Algebraic linearized Christoffel symbol `d/dt|_{t=0} christoffel4 (g₀ + t • g₁) x σ μ ν`. -/
def linChristoffel4 (g₀ g₁ : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    ((g₀ x)⁻¹ σ ρ * christoffelB4 g₁ x ρ μ ν +
     linInv4 g₀ g₁ x σ ρ * christoffelB4 g₀ x ρ μ ν)

/-- Algebraic linearized Riemann tensor `d/dt|_{t=0} riemann4 (g₀ + t • g₁) x σ ρ μ ν`. -/
def linRiemann4 (g₀ g₁ : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => linChristoffel4 g₀ g₁ z σ ν ρ) x -
  pderiv4 ν (fun z => linChristoffel4 g₀ g₁ z σ μ ρ) x +
  ∑ lam : Fin 4,
    (linChristoffel4 g₀ g₁ x σ μ lam * christoffel4 g₀ x lam ν ρ +
     christoffel4 g₀ x σ μ lam * linChristoffel4 g₀ g₁ x lam ν ρ -
     linChristoffel4 g₀ g₁ x σ ν lam * christoffel4 g₀ x lam μ ρ -
     christoffel4 g₀ x σ ν lam * linChristoffel4 g₀ g₁ x lam μ ρ)

/-- Algebraic linearized Ricci tensor `d/dt|_{t=0} ricci4 (g₀ + t • g₁) x μ ν`. -/
def linRicci4 (g₀ g₁ : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, linRiemann4 g₀ g₁ x σ μ σ ν

lemma contDiffOn_uncurry_linRicci4 {W : Set (Pt2 × Vec4)} (hW : IsOpen W)
    {g₀ : Sym2Field4} {g₁ : Pt2 → Sym2Field4}
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => g₀ q.2 a b) W)
    (hdet₀ : ∀ q ∈ W, (g₀ q.2).det ≠ 0)
    (hg₁ : ∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => g₁ q.1 q.2 a b) W) :
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linRicci4 g₀ (g₁ q.1) q.2 μ ν) W) ∧
    (∀ α μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => pderiv4 α (fun w => linRicci4 g₀ (g₁ q.1) w μ ν) q.2) W) := by
  have hinv₀ : ∀ i j : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => (g₀ q.2)⁻¹ i j) W := by
    intro i j
    have heq : (fun r : Pt2 × Vec4 => (g₀ r.2)⁻¹ i j) =
        fun r => ((g₀ r.2).det)⁻¹ * ((g₀ r.2).updateRow j (Pi.single i 1)).det := by
      ext r; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    have hdet_cd : ∀ M : Pt2 × Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ a b : Fin 4, ContDiffOn ℝ smoothOrder (fun r => M r a b) W) →
        ContDiffOn ℝ smoothOrder (fun r => (M r).det) W := by
      intro M hM
      have hdet_eq : (fun r => (M r).det) =
          fun r => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (M r (σ 0) 0 * M r (σ 1) 1 * M r (σ 2) 2 * M r (σ 3) 3) := by
        ext r; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hdet_eq]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
    have hd1 := hdet_cd (fun r => g₀ r.2) hg₀
    have hd2 : ContDiffOn ℝ smoothOrder
        (fun r : Pt2 × Vec4 => ((g₀ r.2).updateRow j (Pi.single i 1)).det) W := by
      refine hdet_cd _ fun a b => ?_
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne ha]; exact hg₀ a b
    exact (hd1.inv hdet₀).mul hd2
  have hB₀ : ∀ ρ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffelB4 g₀ q.2 ρ μ ν) W :=
    fun ρ μ ν =>
      ((contDiffOn_uncurry_pderiv4 μ hW (hg₀ ν ρ)).add
        (contDiffOn_uncurry_pderiv4 ν hW (hg₀ μ ρ))).sub
        (contDiffOn_uncurry_pderiv4 ρ hW (hg₀ μ ν))
  have hB₁ : ∀ ρ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffelB4 (g₁ q.1) q.2 ρ μ ν) W :=
    fun ρ μ ν =>
      ((contDiffOn_uncurry_pderiv4 μ hW (hg₁ ν ρ)).add
        (contDiffOn_uncurry_pderiv4 ν hW (hg₁ μ ρ))).sub
        (contDiffOn_uncurry_pderiv4 ρ hW (hg₁ μ ν))
  have hGam₀ : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => christoffel4 g₀ q.2 σ μ ν) W :=
    fun σ μ ν =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀ ρ μ ν))
  have hlinInv : ∀ σ ρ : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linInv4 g₀ (g₁ q.1) q.2 σ ρ) W := by
    intro σ ρ
    have hexp : (fun q : Pt2 × Vec4 => linInv4 g₀ (g₁ q.1) q.2 σ ρ) =
        fun q : Pt2 × Vec4 => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ q.2)⁻¹ σ i * g₁ q.1 q.2 i k) * (g₀ q.2)⁻¹ k ρ := by
      ext q; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact (ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun i _ => (hinv₀ σ i).mul (hg₁ i k)).mul (hinv₀ k ρ)).neg
  have hlinGam : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder
        (fun q : Pt2 × Vec4 => linChristoffel4 g₀ (g₁ q.1) q.2 σ μ ν) W :=
    fun σ μ ν =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁ ρ μ ν)).add ((hlinInv σ ρ).mul (hB₀ ρ μ ν)))
  have hlinRic : ∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linRicci4 g₀ (g₁ q.1) q.2 μ ν) W := by
    intro μ ν
    unfold linRicci4 linRiemann4
    exact ContDiffOn.sum fun σ _ =>
      ((contDiffOn_uncurry_pderiv4 σ hW (hlinGam σ ν μ)).sub
        (contDiffOn_uncurry_pderiv4 ν hW (hlinGam σ σ μ))).add
        (ContDiffOn.sum fun lam _ =>
          ((((hlinGam σ σ lam).mul (hGam₀ lam ν μ)).add
            ((hGam₀ σ σ lam).mul (hlinGam lam ν μ))).sub
            ((hlinGam σ ν lam).mul (hGam₀ lam σ μ))).sub
            ((hGam₀ σ ν lam).mul (hlinGam lam σ μ)))
  exact ⟨hlinRic, fun α μ ν => contDiffOn_uncurry_pderiv4 α hW (hlinRic μ ν)⟩

/-- **Principal-Symbol Collapse of `linRicci4`**: whenever `g₁` and all its first partial derivatives
vanish at `x`, all background Christoffel connection terms drop out of `linRicci4 g₀ g₁ x μ ν`. -/
theorem linRicci4_of_jet1_zero {g₀ g₁ : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x)
    (hdet₀ : IsUnit (g₀ x).det)
    (hg₁ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₁ z a b) x)
    (hz0 : ∀ a b : Fin 4, g₁ x a b = 0)
    (hz1 : ∀ k a b : Fin 4, pderiv4 k (fun z => g₁ z a b) x = 0)
    (μ ν : Fin 4) :
    linRicci4 g₀ g₁ x μ ν =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ *
        (pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ) x -
         pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ) x) := by
  have hd_g0 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).differentiableAt (by decide)
  have hd_g1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₁ z a b) x :=
    fun a b => (hg₁ a b).differentiableAt (by decide)
  have hd_inv0 : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => differentiableAt_matrix_inv_entry4 hd_g0 hdet₀ i j
  have hB1_zero : ∀ ρ a b : Fin 4, christoffelB4 g₁ x ρ a b = 0 := by
    intro ρ a b; unfold christoffelB4; simp [hz1]
  have hlinInv_zero : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ x σ ρ = 0 := by
    intro σ ρ; simp [linInv4, Matrix.mul_apply, hz0]
  have hlinGam_zero : ∀ σ a b : Fin 4, linChristoffel4 g₀ g₁ x σ a b = 0 := by
    intro σ a b; unfold linChristoffel4; simp [hB1_zero, hlinInv_zero]
  have hd_pderiv : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := by
    intro f hf k
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide)
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x hdf
  have hd_B0 : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffelB4 g₀ z ρ a b) x :=
    fun ρ a b =>
      ((hd_pderiv (hg₀ b ρ) a).fun_add (hd_pderiv (hg₀ a ρ) b)).fun_sub (hd_pderiv (hg₀ a b) ρ)
  have hd_B1 : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffelB4 g₁ z ρ a b) x :=
    fun ρ a b =>
      ((hd_pderiv (hg₁ b ρ) a).fun_add (hd_pderiv (hg₁ a ρ) b)).fun_sub (hd_pderiv (hg₁ a b) ρ)
  have hd_linInv : ∀ σ ρ : Fin 4,
      DifferentiableAt ℝ (fun z => linInv4 g₀ g₁ z σ ρ) x ∧
      ∀ c : Fin 4, pderiv4 c (fun z => linInv4 g₀ g₁ z σ ρ) x = 0 := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) * (g₀ z)⁻¹ k ρ := by
      ext z; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    have hinner : ∀ k : Fin 4,
        DifferentiableAt ℝ (fun z => ∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) x :=
      fun k => DifferentiableAt.fun_sum fun i _ => (hd_inv0 σ i).fun_mul (hd_g1 i k)
    refine ⟨(DifferentiableAt.fun_sum fun k _ => (hinner k).fun_mul (hd_inv0 k ρ)).fun_neg,
      fun c => ?_⟩
    rw [pderiv4_neg c, pderiv4_sum Finset.univ (fun k _ => (hinner k).fun_mul (hd_inv0 k ρ)) c,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pderiv4_mul (hinner k) (hd_inv0 k ρ) c,
        pderiv4_sum Finset.univ (fun i _ => (hd_inv0 σ i).fun_mul (hd_g1 i k)) c]
    have h0_in : (∑ i : Fin 4, (g₀ x)⁻¹ σ i * g₁ x i k) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hz0]
    have hp_in : (∑ i : Fin 4, pderiv4 c (fun z => (g₀ z)⁻¹ σ i * g₁ z i k) x) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [pderiv4_mul (hd_inv0 σ i) (hd_g1 i k) c]; simp [hz0, hz1]
    rw [h0_in, hp_in]; ring
  have hp_linGam : ∀ c σ a b : Fin 4,
      pderiv4 c (fun z => linChristoffel4 g₀ g₁ z σ a b) x =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ * pderiv4 c (fun z => christoffelB4 g₁ z ρ a b) x := by
    intro c σ a b
    unfold linChristoffel4
    have hterm : ∀ ρ : Fin 4,
        DifferentiableAt ℝ
          (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
            linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x :=
      fun ρ => ((hd_inv0 σ ρ).fun_mul (hd_B1 ρ a b)).fun_add
        (((hd_linInv σ ρ).1).fun_mul (hd_B0 ρ a b))
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => hterm ρ) (1 / 2 : ℝ) c,
        pderiv4_sum Finset.univ (fun ρ _ => hterm ρ) c]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((hd_inv0 σ ρ).fun_mul (hd_B1 ρ a b))
          (((hd_linInv σ ρ).1).fun_mul (hd_B0 ρ a b)) c,
        pderiv4_mul (hd_inv0 σ ρ) (hd_B1 ρ a b) c,
        pderiv4_mul ((hd_linInv σ ρ).1) (hd_B0 ρ a b) c,
        hB1_zero, hlinInv_zero, (hd_linInv σ ρ).2 c]
    ring
  unfold linRicci4 linRiemann4
  simp only [hlinGam_zero, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero,
    hp_linGam, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

private lemma pderiv4_two_mul_of_jet1_zero {A B : Vec4 → ℝ} {x : Vec4}
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hB0 : B x = 0) (hB1 : ∀ k : Fin 4, pderiv4 k B x = 0)
    (l m : Fin 4) :
    pderiv4 l (pderiv4 m (fun z => A z * B z)) x = A x * pderiv4 l (pderiv4 m B) x := by
  have hd1 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := fun hf k =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x
      ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide))
  have hev : pderiv4 m (fun z => A z * B z) =ᶠ[𝓝 x]
      fun z => pderiv4 m A z * B z + A z * pderiv4 m B z := by
    have hevA : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A z :=
      (hA.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
    have hevB : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ B z :=
      (hB.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
    filter_upwards [hevA, hevB] with z hzA hzB using pderiv4_mul hzA hzB m
  rw [pderiv4_eq_of_eventuallyEq hev l,
      pderiv4_add ((hd1 hA m).fun_mul (hB.differentiableAt (by decide)))
        ((hA.differentiableAt (by decide)).fun_mul (hd1 hB m)) l,
      pderiv4_mul (hd1 hA m) (hB.differentiableAt (by decide)) l,
      pderiv4_mul (hA.differentiableAt (by decide)) (hd1 hB m) l,
      hB0, hB1 l, hB1 m]
  ring

/-- **Third-Derivative Principal-Symbol Collapse of `pderiv4 c (linRicci4 g₀ g₁)`**: whenever `g₁`
and all its partial derivatives of order `≤ 2` vanish at `x`, all background Christoffel connection
terms drop out of `pderiv4 c (fun z => linRicci4 g₀ g₁ z μ ν) x`. -/
theorem pderiv4_linRicci4_of_jet2_zero {g₀ g₁ : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 3 (fun z => g₀ z a b) x)
    (hdet₀ : IsUnit (g₀ x).det)
    (hg₁ : ∀ a b : Fin 4, ContDiffAt ℝ 3 (fun z => g₁ z a b) x)
    (hz0 : ∀ a b : Fin 4, g₁ x a b = 0)
    (hz1 : ∀ k a b : Fin 4, pderiv4 k (fun z => g₁ z a b) x = 0)
    (hz2 : ∀ l k a b : Fin 4, pderiv4 l (pderiv4 k (fun z => g₁ z a b)) x = 0)
    (c μ ν : Fin 4) :
    pderiv4 c (fun z => linRicci4 g₀ g₁ z μ ν) x =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ *
        (pderiv4 c (pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ)) x -
         pderiv4 c (pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ)) x) := by
  have h2_le_3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hcd2_g0 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).of_le h2_le_3
  have hcd2_g1 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₁ z a b) x :=
    fun a b => (hg₁ a b).of_le h2_le_3
  have hcd2_inv0 : ∀ i j : Fin 4, ContDiffAt ℝ 2 (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => contDiffAt_matrix_inv_entry4 hcd2_g0 (isUnit_iff_ne_zero.mp hdet₀) i j
  have hcd_p2 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 3 f x → ∀ k : Fin 4,
      ContDiffAt ℝ 2 (pderiv4 k f) x := fun hf k =>
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).contDiff (n := (2 : ℕ))).contDiffAt.comp x
      (hf.fderiv_right (m := (2 : ℕ)) (by norm_num))
  have hd_p1 : ∀ {f : Vec4 → ℝ}, ContDiffAt ℝ 2 f x → ∀ k : Fin 4,
      DifferentiableAt ℝ (pderiv4 k f) x := fun hf k =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec4 k)).differentiableAt.comp x
      ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by decide))
  have hcd2_B0 : ∀ ρ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffelB4 g₀ z ρ a b) x :=
    fun ρ a b =>
      ((hcd_p2 (hg₀ b ρ) a).add (hcd_p2 (hg₀ a ρ) b)).sub (hcd_p2 (hg₀ a b) ρ)
  have hcd2_B1 : ∀ ρ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffelB4 g₁ z ρ a b) x :=
    fun ρ a b =>
      ((hcd_p2 (hg₁ b ρ) a).add (hcd_p2 (hg₁ a ρ) b)).sub (hcd_p2 (hg₁ a b) ρ)
  have hB1_z0 : ∀ ρ a b : Fin 4, christoffelB4 g₁ x ρ a b = 0 := by
    intro ρ a b; unfold christoffelB4; simp [hz1]
  have hB1_z1 : ∀ k ρ a b : Fin 4, pderiv4 k (fun z => christoffelB4 g₁ z ρ a b) x = 0 := by
    intro k ρ a b
    unfold christoffelB4
    have hd_ba := (hcd_p2 (hg₁ b ρ) a).differentiableAt (by decide)
    have hd_ab := (hcd_p2 (hg₁ a ρ) b).differentiableAt (by decide)
    have hd_r  := (hcd_p2 (hg₁ a b) ρ).differentiableAt (by decide)
    rw [pderiv4_sub (hd_ba.fun_add hd_ab) hd_r k, pderiv4_add hd_ba hd_ab k]
    simp [hz2]
  have hcd2_Gam0 : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => christoffel4 g₀ z σ a b) x :=
    fun σ a b =>
      contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => (hcd2_inv0 σ ρ).mul (hcd2_B0 ρ a b))
  have hcd2_linInv : ∀ σ ρ : Fin 4, ContDiffAt ℝ 2 (fun z => linInv4 g₀ g₁ z σ ρ) x := by
    intro σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ k : Fin 4, (∑ i : Fin 4, (g₀ z)⁻¹ σ i * g₁ z i k) * (g₀ z)⁻¹ k ρ := by
      ext z; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact (ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (hcd2_inv0 σ i).mul (hcd2_g1 i k)).mul (hcd2_inv0 k ρ)).neg
  have hlinInv_z0 : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ x σ ρ = 0 := by
    intro σ ρ; simp [linInv4, Matrix.mul_apply, hz0]
  have hlinInv_z1 : ∀ k σ ρ : Fin 4, pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ) x = 0 := by
    intro k σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ j : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ j ρ) * g₁ z i j := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext j; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, pderiv4_neg k,
      pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ =>
        (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide)).fun_mul
          ((hcd2_g1 i j).differentiableAt (by decide))) k,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv4_sum Finset.univ (fun i _ =>
      (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide)).fun_mul
        ((hcd2_g1 i j).differentiableAt (by decide))) k]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv4_mul (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).differentiableAt (by decide))
      ((hcd2_g1 i j).differentiableAt (by decide)) k]
    simp [hz0, hz1]
  have hlinInv_z2 : ∀ l k σ ρ : Fin 4,
      pderiv4 l (pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ)) x = 0 := by
    intro l k σ ρ
    have hexp : (fun z => linInv4 g₀ g₁ z σ ρ) =
        fun z => -∑ j : Fin 4, ∑ i : Fin 4, ((g₀ z)⁻¹ σ i * (g₀ z)⁻¹ j ρ) * g₁ z i j := by
      ext z; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext j; refine Finset.sum_congr rfl fun i _ => by ring
    have hev : pderiv4 k (fun z => linInv4 g₀ g₁ z σ ρ) =ᶠ[𝓝 x]
        fun z => -∑ j : Fin 4, ∑ i : Fin 4,
          pderiv4 k (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z := by
      have hterm_cd : ∀ i j : Fin 4,
          ContDiffAt ℝ 2 (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) x :=
        fun i j => ((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)
      have hev_all : ∀ i j : Fin 4, ∀ᶠ z in 𝓝 x,
          DifferentiableAt ℝ (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z :=
        fun i j => ((hterm_cd i j).eventually (by simp)).mono fun _ hz =>
          hz.differentiableAt (by decide)
      have hev_fin : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
          DifferentiableAt ℝ (fun w => ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ j ρ) * g₁ w i j) z := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hev_all i
      filter_upwards [hev_fin] with z hz
      rw [hexp, pderiv4_neg k,
          pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ => hz i j) k]
      congr 1; refine Finset.sum_congr rfl fun j _ =>
        pderiv4_sum Finset.univ (fun i _ => hz i j) k
    rw [pderiv4_eq_of_eventuallyEq hev l, pderiv4_neg l, neg_eq_zero,
      pderiv4_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun i _ =>
        hd_p1 (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)) k) l]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv4_sum Finset.univ (fun i _ =>
      hd_p1 (((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)).mul (hcd2_g1 i j)) k) l]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv4_two_mul_of_jet1_zero ((hcd2_inv0 σ i).mul (hcd2_inv0 j ρ)) (hcd2_g1 i j)
      (hz0 i j) (fun m => hz1 m i j) l k, hz2 l k i j, mul_zero]
  have hcd2_linGam : ∀ σ a b : Fin 4, ContDiffAt ℝ 2 (fun z => linChristoffel4 g₀ g₁ z σ a b) x :=
    fun σ a b =>
      contDiffAt_const.mul (ContDiffAt.sum fun ρ _ =>
        ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).add ((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b)))
  have hlinGam_z0 : ∀ σ a b : Fin 4, linChristoffel4 g₀ g₁ x σ a b = 0 := by
    intro σ a b; unfold linChristoffel4; simp [hB1_z0, hlinInv_z0]
  have hlinGam_z1 : ∀ k σ a b : Fin 4, pderiv4 k (fun z => linChristoffel4 g₀ g₁ z σ a b) x = 0 := by
    intro k σ a b
    unfold linChristoffel4
    have hterm : ∀ ρ : Fin 4, DifferentiableAt ℝ
        (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
          linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x := fun ρ =>
      (((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).add ((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b))).differentiableAt (by decide)
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => hterm ρ) (1 / 2 : ℝ) k,
        pderiv4_sum Finset.univ (fun ρ _ => hterm ρ) k]
    suffices h0 : (∑ ρ : Fin 4, pderiv4 k
        (fun z => (g₀ z)⁻¹ σ ρ * christoffelB4 g₁ z ρ a b +
          linInv4 g₀ g₁ z σ ρ * christoffelB4 g₀ z ρ a b) x) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [pderiv4_add (((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)).differentiableAt (by decide))
          (((hcd2_linInv σ ρ).mul (hcd2_B0 ρ a b)).differentiableAt (by decide)) k,
        pderiv4_mul ((hcd2_inv0 σ ρ).differentiableAt (by decide))
          ((hcd2_B1 ρ a b).differentiableAt (by decide)) k,
        pderiv4_mul ((hcd2_linInv σ ρ).differentiableAt (by decide))
          ((hcd2_B0 ρ a b).differentiableAt (by decide)) k]
    simp [hB1_z0, hB1_z1, hlinInv_z0, hlinInv_z1]
  have hlinGam_p2 : ∀ l m σ a b : Fin 4,
      pderiv4 l (pderiv4 m (fun z => linChristoffel4 g₀ g₁ z σ a b)) x =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (g₀ x)⁻¹ σ ρ * pderiv4 l (pderiv4 m (fun z => christoffelB4 g₁ z ρ a b)) x := by
    intro l m σ a b
    have hev : pderiv4 m (fun z => linChristoffel4 g₀ g₁ z σ a b) =ᶠ[𝓝 x]
        fun z => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 m (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) z +
           pderiv4 m (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) z) := by
      have ht1 : ∀ ρ : Fin 4, ContDiffAt ℝ 2 (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) x :=
        fun ρ => (hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)
      have ht2 : ∀ ρ : Fin 4, ContDiffAt ℝ 2 (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) x :=
        fun ρ => (hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)
      have hev1 : ∀ᶠ z in 𝓝 x, ∀ ρ : Fin 4,
          DifferentiableAt ℝ (fun w => (g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b) z := by
        rw [Filter.eventually_all]; exact fun ρ =>
          ((ht1 ρ).eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
      have hev2 : ∀ᶠ z in 𝓝 x, ∀ ρ : Fin 4,
          DifferentiableAt ℝ (fun w => christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) z := by
        rw [Filter.eventually_all]; exact fun ρ =>
          ((ht2 ρ).eventually (by simp)).mono fun _ hz => hz.differentiableAt (by decide)
      filter_upwards [hev1, hev2] with z hz1' hz2'
      have hrew : (fun w => linChristoffel4 g₀ g₁ w σ a b) =
          fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
            ((g₀ w)⁻¹ σ ρ * christoffelB4 g₁ w ρ a b +
             christoffelB4 g₀ w ρ a b * linInv4 g₀ g₁ w σ ρ) := by
        ext w; unfold linChristoffel4; congr 1; refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [hrew, pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ => (hz1' ρ).fun_add (hz2' ρ)) (1 / 2 : ℝ) m,
          pderiv4_sum Finset.univ (fun ρ _ => (hz1' ρ).fun_add (hz2' ρ)) m]
      congr 1; refine Finset.sum_congr rfl fun ρ _ => pderiv4_add (hz1' ρ) (hz2' ρ) m
    rw [pderiv4_eq_of_eventuallyEq hev l,
        pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m).fun_add
            (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m)) (1 / 2 : ℝ) l,
        pderiv4_sum Finset.univ (fun ρ _ =>
          (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m).fun_add
            (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m)) l]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add (hd_p1 ((hcd2_inv0 σ ρ).mul (hcd2_B1 ρ a b)) m)
          (hd_p1 ((hcd2_B0 ρ a b).mul (hcd2_linInv σ ρ)) m) l,
        pderiv4_two_mul_of_jet1_zero (hcd2_inv0 σ ρ) (hcd2_B1 ρ a b)
          (hB1_z0 ρ a b) (fun k => hB1_z1 k ρ a b) l m,
        pderiv4_two_mul_of_jet1_zero (hcd2_B0 ρ a b) (hcd2_linInv σ ρ)
          (hlinInv_z0 σ ρ) (fun k => hlinInv_z1 k σ ρ) l m,
        hlinInv_z2 l m σ ρ, mul_zero, add_zero]
  unfold linRicci4 linRiemann4
  have hd_quad : ∀ σ lam : Fin 4, DifferentiableAt ℝ
      (fun z => linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
        christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
        linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
        christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) x := fun σ lam =>
    (((((hcd2_linGam σ σ lam).mul (hcd2_Gam0 lam ν μ)).add
      ((hcd2_Gam0 σ σ lam).mul (hcd2_linGam lam ν μ))).sub
      ((hcd2_linGam σ ν lam).mul (hcd2_Gam0 lam σ μ))).sub
      ((hcd2_Gam0 σ ν lam).mul (hcd2_linGam lam σ μ))).differentiableAt (by decide)
  have hquad_zero : ∀ σ lam : Fin 4,
      pderiv4 c (fun z => linChristoffel4 g₀ g₁ z σ σ lam * christoffel4 g₀ z lam ν μ +
        christoffel4 g₀ z σ σ lam * linChristoffel4 g₀ g₁ z lam ν μ -
        linChristoffel4 g₀ g₁ z σ ν lam * christoffel4 g₀ z lam σ μ -
        christoffel4 g₀ z σ ν lam * linChristoffel4 g₀ g₁ z lam σ μ) x = 0 := by
    intro σ lam
    have d1 := ((hcd2_linGam σ σ lam).mul (hcd2_Gam0 lam ν μ)).differentiableAt (by decide)
    have d2 := ((hcd2_Gam0 σ σ lam).mul (hcd2_linGam lam ν μ)).differentiableAt (by decide)
    have d3 := ((hcd2_linGam σ ν lam).mul (hcd2_Gam0 lam σ μ)).differentiableAt (by decide)
    have d4 := ((hcd2_Gam0 σ ν lam).mul (hcd2_linGam lam σ μ)).differentiableAt (by decide)
    rw [pderiv4_sub ((d1.fun_add d2).fun_sub d3) d4 c,
        pderiv4_sub (d1.fun_add d2) d3 c,
        pderiv4_add d1 d2 c,
        pderiv4_mul ((hcd2_linGam σ σ lam).differentiableAt (by decide))
          ((hcd2_Gam0 lam ν μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_Gam0 σ σ lam).differentiableAt (by decide))
          ((hcd2_linGam lam ν μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_linGam σ ν lam).differentiableAt (by decide))
          ((hcd2_Gam0 lam σ μ).differentiableAt (by decide)) c,
        pderiv4_mul ((hcd2_Gam0 σ ν lam).differentiableAt (by decide))
          ((hcd2_linGam lam σ μ).differentiableAt (by decide)) c]
    simp [hlinGam_z0, hlinGam_z1]
  rw [pderiv4_sum Finset.univ (fun σ _ =>
      ((hd_p1 (hcd2_linGam σ ν μ) σ).fun_sub (hd_p1 (hcd2_linGam σ σ μ) ν)).fun_add
        (DifferentiableAt.fun_sum fun lam _ => hd_quad σ lam)) c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_add ((hd_p1 (hcd2_linGam σ ν μ) σ).fun_sub (hd_p1 (hcd2_linGam σ σ μ) ν))
        (DifferentiableAt.fun_sum fun lam _ => hd_quad σ lam) c,
      pderiv4_sub (hd_p1 (hcd2_linGam σ ν μ) σ) (hd_p1 (hcd2_linGam σ σ μ) ν) c,
      pderiv4_sum Finset.univ (fun lam _ => hd_quad σ lam) c]
  simp only [hquad_zero, Finset.sum_const_zero, add_zero, hlinGam_p2,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

/-! ### 4C-1. `SO(3)` Second-Order Chart Reduction, `C^∞` Unit-Mass Kerr Horizon Jet, and Taylor Monomials -/

lemma ofDiskSmooth_chart_eq (g : SmoothSphereFn) :
    SmoothSphereFn.ofDiskSmooth g.chart (fun c => (g.smooth c).contDiffOn)
      (fun p h1 _ => g.transition p (ne_of_gt (by linarith))) = g := by
  ext c p
  change psiStereo2 p * g.chart c p +
    (1 - psiStereo2 p) * (if normSq2 p = 0 then 0 else g.chart (!c) (stereoTransition2 p)) =
    g.chart c p
  by_cases hp : normSq2 p = 0
  · have hpsi : psiStereo2 p = 1 := psiStereo2_eq_one_of_le (by linarith)
    simp [hp, hpsi]
  · simp only [hp, ↓reduceIte, g.transition_bool c hp]
    ring

/-- General second-order global `SO(3)` differential operator
`∑_{j, l} A_{j, l} ∘ L_j ∘ L_l : SphereH (s + 2) →L[ℝ] SphereH s`. -/
def so3SecondOrderCLM (A : Fin 3 → Fin 3 → SmoothSphereFn) (s : ℕ) :
    SphereH (s + 2) →L[ℝ] SphereH s :=
  ∑ j : Fin 3, ∑ l : Fin 3,
    (mulSmoothCLM (A j l) s).comp ((killLH j s).comp (killLH l (s + 1)))

/-- Planar `dirs2` (`1, ∂_X, ∂_Y, ∂_X², ∂_X ∂_Y, ∂_Y²`) coefficients of `so3SecondOrderCLM A`. -/
def so3SecondOrderCoeff (A : Fin 3 → Fin 3 → SmoothSphereFn) (c : Bool) (i : Fin 6) (p : Pt2) : ℝ :=
  match i with
  | 0 => 0
  | 1 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * pderivX (killVecX c l) p + killVecY c j p * pderivY (killVecX c l) p)
  | 2 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * pderivX (killVecY c l) p + killVecY c j p * pderivY (killVecY c l) p)
  | 3 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p * (killVecX c j p * killVecX c l p)
  | 4 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p *
      (killVecX c j p * killVecY c l p + killVecY c j p * killVecX c l p)
  | 5 => ∑ j : Fin 3, ∑ l : Fin 3, (A j l).chart c p * (killVecY c j p * killVecY c l p)

lemma contDiff_so3SecondOrderCoeff (A : Fin 3 → Fin 3 → SmoothSphereFn) (c : Bool) (i : Fin 6) :
    ContDiff ℝ smoothOrder (so3SecondOrderCoeff A c i) := by
  fin_cases i
  · exact contDiff_const
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_smooth_pderivX (contDiff_killVecX c l))).add
         ((contDiff_killVecY c j).mul (contDiff_smooth_pderivY (contDiff_killVecX c l))))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_smooth_pderivX (contDiff_killVecY c l))).add
         ((contDiff_killVecY c j).mul (contDiff_smooth_pderivY (contDiff_killVecY c l))))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul ((contDiff_killVecX c j).mul (contDiff_killVecX c l))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul
        (((contDiff_killVecX c j).mul (contDiff_killVecY c l)).add
         ((contDiff_killVecY c j).mul (contDiff_killVecX c l)))
  · exact ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      ((A j l).smooth c).mul ((contDiff_killVecY c j).mul (contDiff_killVecY c l))

/-- Exact representation of `so3SecondOrderCLM A s` as `extendChartDiffOpCLM 2 6 s` on `dirs2`. -/
theorem so3SecondOrderCLM_eq_extendChartDiffOpCLM (A : Fin 3 → Fin 3 → SmoothSphereFn) (s : ℕ) :
    so3SecondOrderCLM A s =
      extendChartDiffOpCLM 2 6 s (so3SecondOrderCoeff A)
        (fun c i => (contDiff_so3SecondOrderCoeff A c i).contDiffOn) dirs2 dirs2_length_le := by
  apply clm_eq_of_smoothToSphereH_eq
  intro f
  let g : SmoothSphereFn := ∑ j : Fin 3, ∑ l : Fin 3, A j l * killL j (killL l f)
  have hpoint : ∀ (c : Bool) (p : Pt2),
      (∑ i : Fin 6, so3SecondOrderCoeff A c i p * iterPDeriv (dirs2 i) (f.chart c) p) =
      g.chart c p := by
    intro c p
    have hsm : ContDiff ℝ smoothOrder (f.chart c) := f.smooth c
    have hd_f : Differentiable ℝ (f.chart c) := hsm.differentiable (by simp [smoothOrder])
    have hd_fx : Differentiable ℝ (pderivX (f.chart c)) :=
      (contDiff_smooth_pderivX hsm).differentiable (by simp [smoothOrder])
    have hd_fy : Differentiable ℝ (pderivY (f.chart c)) :=
      (contDiff_smooth_pderivY hsm).differentiable (by simp [smoothOrder])
    have hkx : ∀ m : Fin 3, Differentiable ℝ (killVecX c m) :=
      fun m => (contDiff_killVecX c m).differentiable (by simp [smoothOrder])
    have hky : ∀ m : Fin 3, Differentiable ℝ (killVecY c m) :=
      fun m => (contDiff_killVecY c m).differentiable (by simp [smoothOrder])
    have hcomm : pderivY (pderivX (f.chart c)) p = pderivX (pderivY (f.chart c)) p :=
      (pderivX_pderivY_comm hsm p).symm
    have hkl : ∀ j l : Fin 3,
        (killL j (killL l f)).chart c p =
          (killVecX c j p * pderivX (killVecX c l) p + killVecY c j p * pderivY (killVecX c l) p) *
            pderivX (f.chart c) p +
          (killVecX c j p * pderivX (killVecY c l) p + killVecY c j p * pderivY (killVecY c l) p) *
            pderivY (f.chart c) p +
          (killVecX c j p * killVecX c l p) * pderivX (pderivX (f.chart c)) p +
          (killVecX c j p * killVecY c l p + killVecY c j p * killVecX c l p) *
            pderivX (pderivY (f.chart c)) p +
          (killVecY c j p * killVecY c l p) * pderivY (pderivY (f.chart c)) p := by
      intro j l
      have hchart_l : (killL l f).chart c =
          fun q => killVecX c l q * pderivX (f.chart c) q + killVecY c l q * pderivY (f.chart c) q := rfl
      change killVecX c j p * pderivX ((killL l f).chart c) p +
        killVecY c j p * pderivY ((killL l f).chart c) p = _
      rw [hchart_l,
          pderivX_add ((hkx l p).fun_mul (hd_fx p)) ((hky l p).fun_mul (hd_fy p)),
          pderivX_mul (hkx l p) (hd_fx p), pderivX_mul (hky l p) (hd_fy p),
          pderivY_add ((hkx l p).fun_mul (hd_fx p)) ((hky l p).fun_mul (hd_fy p)),
          pderivY_mul (hkx l p) (hd_fx p), pderivY_mul (hky l p) (hd_fy p),
          hcomm]
      ring
    dsimp only [g]
    rw [SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hkl]
    simp only [Fin.sum_univ_six, Fin.isValue, so3SecondOrderCoeff, dirs2, iterPDeriv, pderivDir,
      ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, Finset.sum_mul]
    simp only [Fin.sum_univ_three]
    ring
  have htrans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      (∑ i : Fin 6, so3SecondOrderCoeff A false i (stereoTransition2 p) *
        iterPDeriv (dirs2 i) (f.chart false) (stereoTransition2 p)) =
      (∑ i : Fin 6, so3SecondOrderCoeff A true i p *
        iterPDeriv (dirs2 i) (f.chart true) p) := by
    intro p h1 _
    rw [hpoint false (stereoTransition2 p), hpoint true p]
    exact g.transition p (ne_of_gt (by linarith))
  have hrhs := extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 s (so3SecondOrderCoeff A)
    (fun c i => (contDiff_so3SecondOrderCoeff A c i).contDiffOn) dirs2 dirs2_length_le f htrans
  dsimp only at hrhs
  have hof : SmoothSphereFn.ofDiskSmooth
      (fun c p => ∑ i : Fin 6, so3SecondOrderCoeff A c i p * iterPDeriv (dirs2 i) (f.chart c) p)
      (fun c => ContDiffOn.sum fun i _ =>
        (contDiff_so3SecondOrderCoeff A c i).contDiffOn.mul
          (contDiff_smooth_iterPDeriv (dirs2 i) (f.smooth c)).contDiffOn)
      htrans = g := by
    have hfun : (fun c p => ∑ i : Fin 6, so3SecondOrderCoeff A c i p *
        iterPDeriv (dirs2 i) (f.chart c) p) = g.chart := by
      ext c p; exact hpoint c p
    convert ofDiskSmooth_chart_eq g using 1
    ext c p
    change psiStereo2 p * _ + (1 - psiStereo2 p) * _ = psiStereo2 p * _ + (1 - psiStereo2 p) * _
    rw [hfun]
  rw [hrhs, hof]
  unfold so3SecondOrderCLM
  change _ = smoothToSphereHLM s g
  dsimp only [g]
  simp only [_root_.sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    killLH_smooth, mulSmoothCLM_smooth]
  rfl

/-- Conjugation of `L_m ∘ L_n` by `Θ_b` on `SphereH`:
`Ψ · Θ_b^* ∘ L_m ∘ L_n ∘ Θ_{b,*} - so3SecondOrderCLM (fun j l => Ψ * N_{b, m, j} * N_{b, n, l}) s`
is a compact operator `SphereH (s + 2) →L[ℝ] SphereH s`. -/
lemma isCompactOperator_thetaConj_kill2_sub (b : ℝ) (hb : |b| < 1)
    (Ψ : SmoothSphereFn) (m n : Fin 3) (s : ℕ) :
    IsCompactOperator
      ((mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
       so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s) := by
  have hpush_pull : ∀ r : ℕ,
      (thetaPushforwardCLM b hb r).comp (thetaPullbackCLM b hb r) =
      ContinuousLinearMap.id ℝ (SphereH r) := fun r => by
    ext u; exact (thetaPullbackSphereEquiv b hb r).symm_apply_apply u
  have hcomm_mul : ∀ (j : Fin 3) (a : SmoothSphereFn),
      (killLH j s).comp (mulSmoothCLM a (s + 1)) - (mulSmoothCLM a s).comp (killLH j s) =
      (mulSmoothCLM (killL j a) s).comp (sphereIncl (s + 1) s (by omega)) := by
    intro j a
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth,
      killLH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub, killL_mul]
    congr 1; ext c p; simp [SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart]
  have heq :
      (mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
      so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s =
      ∑ j : Fin 3, ∑ l : Fin 3,
        ((mulSmoothCLM (Ψ * thetaPushMatSmooth b m j) s).comp
          ((mulSmoothCLM (killL j (thetaPushMatSmooth b n l)) s).comp
            ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))))) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    have h1 := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb n (s + 1)))
      (smoothToSphereH (s + 2) f)
    have h2 : (killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)) =
        thetaPushforwardCLM b hb (s + 1)
          (thetaPullbackCLM b hb (s + 1)
            ((killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)))) := by
      have hid := congrFun (congrArg DFunLike.coe (hpush_pull (s + 1)))
        ((killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)))
      exact hid.symm
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply] at h1
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
    rw [h2, h1, map_sum, map_sum, map_sum, map_sum]
    have h3 : ∀ l : Fin 3,
        thetaPullbackCLM b hb s
          (killLH m s
            (thetaPushforwardCLM b hb (s + 1)
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f))))) =
        ∑ j : Fin 3,
          mulSmoothCLM (thetaPushMatSmooth b m j) s
            (killLH j s
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f)))) := by
      intro l
      have hh := congrFun (congrArg DFunLike.coe
        (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb m s))
        (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
          (killLH l (s + 1) (smoothToSphereH (s + 2) f)))
      simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply] using hh
    simp_rw [h3, map_sum]
    rw [Finset.sum_comm]
    unfold so3SecondOrderCLM
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hc := congrFun (congrArg DFunLike.coe (hcomm_mul j (thetaPushMatSmooth b n l)))
      (killLH l (s + 1) (smoothToSphereH (s + 2) f))
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply] at hc
    have hmul_assoc : ∀ (a₁ a₂ : SmoothSphereFn) (u : SphereH s),
        mulSmoothCLM (a₁ * a₂) s u = mulSmoothCLM a₁ s (mulSmoothCLM a₂ s u) := fun a₁ a₂ u =>
      congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
        (L₁ := mulSmoothCLM (a₁ * a₂) s)
        (L₂ := (mulSmoothCLM a₁ s).comp (mulSmoothCLM a₂ s)) fun g => by
          simp [mul_assoc])) u
    rw [hmul_assoc (Ψ * thetaPushMatSmooth b m j) (thetaPushMatSmooth b n l),
        hmul_assoc Ψ (thetaPushMatSmooth b m j), ← map_sub, ← map_sub, hc,
        ← hmul_assoc Ψ (thetaPushMatSmooth b m j)]
  rw [heq]
  refine isCompactOperator_clm_sum Finset.univ _ fun j _ =>
    isCompactOperator_clm_sum Finset.univ _ fun l _ => ?_
  have hcpt : IsCompactOperator ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))) :=
    (isCompactOperator_sphereIncl (by omega : s < s + 1)).comp_clm (killLH l (s + 1))
  exact (hcpt.clm_comp _).clm_comp _

lemma sum_thetaPushMat_killVec (b : ℝ) (a : Fin 3) (c : Bool) (p : Pt2) :
    (∑ d : Fin 3, thetaPushMatChart b a d c p * killVecX c d p) =
      dThetaFwdInv11 b p * killVecX c a (thetaFwd b p) +
        dThetaFwdInv12 b p * killVecY c a (thetaFwd b p) ∧
    (∑ d : Fin 3, thetaPushMatChart b a d c p * killVecY c d p) =
      dThetaFwdInv12 b p * killVecX c a (thetaFwd b p) +
        dThetaFwdInv22 b p * killVecY c a (thetaFwd b p) := by
  obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c p
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  unfold thetaPushMatChart
  dsimp only
  simp only [Fin.sum_univ_three] at hXX hXY hYY ⊢
  set wx := dThetaFwdInv11 b p * killVecX c a (thetaFwd b p) +
    dThetaFwdInv12 b p * killVecY c a (thetaFwd b p)
  set wy := dThetaFwdInv12 b p * killVecX c a (thetaFwd b p) +
    dThetaFwdInv22 b p * killVecY c a (thetaFwd b p)
  constructor
  · have hsum :
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 0 p * wx + killVecY c 0 p * wy) * killVecX c 0 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 1 p * wx + killVecY c 1 p * wy) * killVecX c 1 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 2 p * wx + killVecY c 2 p * wy) * killVecX c 2 p =
        (4 / (1 + normSq2 p) ^ 2) *
          (wx * ((killVecX c 0 p) ^ 2 + (killVecX c 1 p) ^ 2 + (killVecX c 2 p) ^ 2) +
           wy * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p +
             killVecX c 2 p * killVecY c 2 p)) := by ring
    rw [hsum, hXX, hXY]; field_simp [h1p]; ring
  · have hsum :
        (4 / (1 + normSq2 p) ^ 2) * (killVecX c 0 p * wx + killVecY c 0 p * wy) * killVecY c 0 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 1 p * wx + killVecY c 1 p * wy) * killVecY c 1 p +
          (4 / (1 + normSq2 p) ^ 2) * (killVecX c 2 p * wx + killVecY c 2 p * wy) * killVecY c 2 p =
        (4 / (1 + normSq2 p) ^ 2) *
          (wx * (killVecX c 0 p * killVecY c 0 p + killVecX c 1 p * killVecY c 1 p +
             killVecX c 2 p * killVecY c 2 p) +
           wy * ((killVecY c 0 p) ^ 2 + (killVecY c 1 p) ^ 2 + (killVecY c 2 p) ^ 2)) := by ring
    rw [hsum, hXY, hYY]; field_simp [h1p]; ring

/-- Unit-mass subextremal Kerr event-horizon slice data on `cylH4 0 2` (`v₃ = 1`, `M_f = 1`,
`a_f = unitKerrSpin b`). -/
theorem unitKerrSliceData (b : ℝ) (hb : |b| < 1) (c : Bool) :
    OutgoingNullSliceData4 0 2 1 (kerrSurfaceGravity 1 (unitKerrSpin b))
      kerrPositiveRadiusDomain4 (kerrIngoingPolarMetric4 c 1 (unitKerrSpin b))
      (horizonSlicePhi0 1 (unitKerrSpin b) 1) :=
  horizonOutgoingSliceData4 (by norm_num) zero_lt_one (le_of_lt (abs_unitKerrSpin_lt_one hb)) c

/-- Exact stationarity and chart-invariance of the induced Kerr horizon 2-sphere metric:
`collarG22, collarG23, collarG33` on `horizonSlicePhi0 1 (unitKerrSpin b) 1` coincide identically
with `unitKerrHorG22 b (u 2, u 3)`, `unitKerrHorG23 b (u 2, u 3)`, `unitKerrHorG33 b (u 2, u 3)`. -/
lemma unitKerrSlice_collarG_eq (b : ℝ) (hb : |b| ≤ 1) (c : Bool) (u : Vec4) :
    let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
    let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
    collarG22 g_K Φ₀ u = unitKerrHorG22 b (u 2, u 3) ∧
    collarG23 g_K Φ₀ u = unitKerrHorG23 b (u 2, u 3) ∧
    collarG33 g_K Φ₀ u = unitKerrHorG33 b (u 2, u 3) := by
  intro g_K Φ₀
  have hp1_eq : (projH4 u) 1 = u 1 := projH4_one u
  have hp2_eq : (projH4 u) 2 = u 2 := projH4_two u
  have hp3_eq : (projH4 u) 3 = u 3 := projH4_three u
  obtain ⟨_, hv2p, hv3p⟩ := sliceTangentVec4_horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 u)
  dsimp only at hv2p hv3p
  rw [hp1_eq] at hv2p hv3p
  let p : Pt2 := (u 2, u 3)
  let θ := kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (u 1 - 1)
  change sliceTangentVec4 Φ₀ 2 (projH4 u) = mkVec4 0 0 (Real.cos θ) (Real.sin θ) at hv2p
  change sliceTangentVec4 Φ₀ 3 (projH4 u) = mkVec4 0 0 (-Real.sin θ) (Real.cos θ) at hv3p
  have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrP : kerrOuterHorizonRadius 1 (unitKerrSpin b) = unitKerrRPlus b :=
    kerrOuterHorizonRadius_unit_eq hb
  have h1p : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  have hρ_rot : (Φ₀ (projH4 u) 2) ^ 2 + (Φ₀ (projH4 u) 3) ^ 2 = normSq2 p := by
    rw [horizonSlicePhi0_sq_sum, hp2_eq, hp3_eq]; rfl
  have hy_sq : (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) ^ 2 =
      ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2 := by
    unfold stereoY
    rw [hρ_rot]
    cases c <;> (simp [poleSign]; try ring)
  have h1_add_y :
      (if c then 1 + stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)
       else 1 - stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) = 2 / (1 + normSq2 p) := by
    unfold stereoY; rw [hρ_rot]
    cases c <;> (simp only [↓reduceIte, Bool.false_eq_true, poleSign]; field_simp [h1p]; ring)
  have hSig : kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
      (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) =
      4 * unitKerrW b p / (1 + b ^ 2) ^ 2 := by
    unfold kerrSigma unitKerrRPlus unitKerrSpin unitKerrW
    rw [hy_sq]; field_simp [hb2]; ring
  have hDel : kerrDelta 1 (unitKerrSpin b) (unitKerrRPlus b) = 0 := by
    rw [← hrP]; exact kerrDelta_outerHorizonRadius (by
      unfold unitKerrSpin
      have hd : 0 < 1 + b ^ 2 := by positivity
      rw [abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (1 - |b|), sq_abs b])
  have hrotX : Φ₀ (projH4 u) 2 * Real.cos θ + Φ₀ (projH4 u) 3 * Real.sin θ = u 2 := by
    dsimp [Φ₀, horizonSlicePhi0]
    simp only [mkVec4_two, mkVec4_three, hp1_eq, hp2_eq, hp3_eq]
    change (u 2 * Real.cos θ - u 3 * Real.sin θ) * Real.cos θ +
      (u 2 * Real.sin θ + u 3 * Real.cos θ) * Real.sin θ = u 2
    linear_combination (u 2) * hcs
  have hrotY : -(Φ₀ (projH4 u) 2 * Real.sin θ) + Φ₀ (projH4 u) 3 * Real.cos θ = u 3 := by
    dsimp [Φ₀, horizonSlicePhi0]
    simp only [mkVec4_two, mkVec4_three, hp1_eq, hp2_eq, hp3_eq]
    change -((u 2 * Real.cos θ - u 3 * Real.sin θ) * Real.sin θ) +
      (u 2 * Real.sin θ + u 3 * Real.cos θ) * Real.cos θ = u 3
    linear_combination (u 3) * hcs
  have hQ : (if c then (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qpos
        (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))
      else (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qneg
        (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))) =
      -(1 + normSq2 p) ^ 3 * unitKerrHorB0 b p / 8 := by
    have hΦ1 : Φ₀ (projH4 u) 1 = unitKerrRPlus b := by
      dsimp [Φ₀, horizonSlicePhi0]; simp [hrP]
    have hfac :
        (if c then (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qpos
            (unitKerrRPlus b) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))
          else (kerrIngoingPolarData4 1 (unitKerrSpin b)).Qneg
            (unitKerrRPlus b) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3))) =
        -((if c then 1 + stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)
           else 1 - stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) *
          (unitKerrSpin b) ^ 2 *
          (kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
            (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) + 2 * 1 * unitKerrRPlus b)) /
          kerrSigma (unitKerrSpin b) (unitKerrRPlus b)
            (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) := by
      cases c <;> rfl
    rw [hΦ1, hfac, h1_add_y, hSig]
    unfold unitKerrHorB0 unitKerrSpin unitKerrRPlus
    unfold unitKerrW at hw ⊢
    apply eq_of_sub_eq_zero; field_simp [h1p, hb2, hw]; ring
  have hH33 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H33
      (Φ₀ (projH4 u) 1) (stereoY c (Φ₀ (projH4 u) 2) (Φ₀ (projH4 u) 3)) =
      (1 + normSq2 p) ^ 2 * unitKerrHorA0 b p / 4 := by
    have hΦ1 : Φ₀ (projH4 u) 1 = unitKerrRPlus b := by
      dsimp [Φ₀, horizonSlicePhi0]; simp [hrP]
    dsimp [kerrIngoingPolarData4]
    rw [hΦ1, hDel, hSig]
    unfold unitKerrHorA0 unitKerrRPlus unitKerrSpin
    apply eq_of_sub_eq_zero; field_simp [h1p, hb2, hw]; ring
  let z := Φ₀ (projH4 u)
  have hgK22 : g_K z 2 2 = unitKerrHorA0 b p - unitKerrHorB0 b p * (z 2) ^ 2 := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 2 2 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, add_zero]
    dsimp [z] at hρ_rot hQ hH33 ⊢
    rw [hρ_rot, hQ, hH33]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK23 : g_K z 2 3 = -unitKerrHorB0 b p * (z 2) * (z 3) := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 2 3 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ ⊢
    rw [hρ_rot, hQ]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK32 : g_K z 3 2 = -unitKerrHorB0 b p * (z 2) * (z 3) := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 3 2 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ ⊢
    rw [hρ_rot, hQ]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  have hgK33 : g_K z 3 3 = unitKerrHorA0 b p - unitKerrHorB0 b p * (z 3) ^ 2 := by
    change stereoSym2OfPolarData4 c (kerrIngoingPolarData4 1 (unitKerrSpin b)) z 3 3 = _
    dsimp only [stereoSym2OfPolarData4]
    have hH23 : (kerrIngoingPolarData4 1 (unitKerrSpin b)).H23 (z 1) (stereoY c (z 2) (z 3)) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, hH23, mul_zero, sub_zero]
    dsimp [z] at hρ_rot hQ hH33 ⊢
    rw [hρ_rot, hQ, hH33]
    apply eq_of_sub_eq_zero; field_simp [h1p]; ring
  unfold collarG22 collarG23 collarG33
  dsimp only
  rw [hv2p, hv3p]
  unfold slicePair4 bilinForm4
  rw [projH4_idem]
  dsimp only [z] at hgK22 hgK23 hgK32 hgK33
  simp only [Fin.sum_univ_four, Fin.isValue, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
    zero_mul, mul_zero, zero_add, hgK22, hgK23, hgK32, hgK33]
  unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
  dsimp [z, p] at hrotX hrotY ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination unitKerrHorA0 b (u 2, u 3) * hcs -
      unitKerrHorB0 b (u 2, u 3) * (z 2 * Real.cos θ + z 3 * Real.sin θ + u 2) * hrotX
  · linear_combination -unitKerrHorB0 b (u 2, u 3) *
      ((-(z 2 * Real.sin θ) + z 3 * Real.cos θ) * hrotX + u 2 * hrotY)
  · linear_combination unitKerrHorA0 b (u 2, u 3) * hcs -
      unitKerrHorB0 b (u 2, u 3) * (-(z 2 * Real.sin θ) + z 3 * Real.cos θ + u 3) * hrotY

/-- `w1_init = 0, w2_init = 0` cubic collar jet on `cylH4 0 2` (whose `.toStage2` is independent of
`w1_init` and `C^∞` on `cylH4 0 2`). -/
def unitKerrZeroWJet (b : ℝ) (hb : |b| < 1) (c : Bool) : DoubleNullJetData4 :=
  doubleNullCubicCollarJet4 (r := 0) (unitKerrSliceData b hb c)
    (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)

lemma contDiffOn_smooth_of_forall_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Vec4} {f : Vec4 → E}
    (hf : ∀ m : ℕ, ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ smoothOrder f U :=
  contDiffOn_infty.mpr hf

lemma contDiffOn_unitKerrZeroWJet_toStage2 (b : ℝ) (hb : |b| < 1) (c : Bool) :
    let J₀ := (unitKerrZeroWJet b hb c).toStage2
    IsOpen (jetDoubleNullDomain4 0 2 J₀) ∧
    (∀ z ∈ cylH4 0 2, z 0 = 0 → z ∈ jetDoubleNullDomain4 0 2 J₀) ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun z => jetDoubleNullMetric4 J₀ z μ ν) (cylH4 0 2)) ∧
    (∀ z ∈ jetDoubleNullDomain4 0 2 J₀, (jetDoubleNullMetric4 J₀ z).det ≠ 0) := by
  intro J₀
  have hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J₀ := fun m =>
    ((contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
      (w1_init := fun _ => 0) contDiffOn_const (w2_init := fun _ => 0) contDiffOn_const).2.1).toStage2
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
  have hg_eq : ∀ w : Vec4,
      J₀.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J₀.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J₀.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w =>
    unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  refine ⟨isOpen_jetDoubleNullDomain4 (hJ_m 0), ?_, ?_, fun _ hdom => det_jetDoubleNullMetric4_ne_zero hΩ hdom⟩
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

/-- Stationary `w1` calibration `R_{01}(J_{zero}.toStage2)|_{u=0, v=1} / (2 κ_ℋ)` on `cylH4 0 2`. -/
def unitKerrStatW1Init (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) : ℝ :=
  ricci4 (jetDoubleNullMetric4 (unitKerrZeroWJet b hb c).toStage2) (collarInitSlice4 1 z) 0 1 /
    (2 * unitKerrKappa b)

lemma contDiffOn_unitKerrStatW1Init (b : ℝ) (hb : |b| < 1) (c : Bool) :
    ContDiffOn ℝ smoothOrder (unitKerrStatW1Init b hb c) (cylH4 0 2) := by
  let J₀ := (unitKerrZeroWJet b hb c).toStage2
  have hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J₀ := fun m =>
    ((contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
      (w1_init := fun _ => 0) contDiffOn_const (w2_init := fun _ => 0) contDiffOn_const).2.1).toStage2
  have hg_eq : ∀ w : Vec4,
      J₀.g22 w = unitKerrHorG22 b (w 2, w 3) ∧
      J₀.g23 w = unitKerrHorG23 b (w 2, w 3) ∧
      J₀.g33 w = unitKerrHorG33 b (w 2, w 3) := fun w =>
    unitKerrSlice_collarG_eq b (le_of_lt hb) c w
  have hΩ : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
  have hg22 : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w := fun w _ => by
    rw [(hg_eq w).1]; exact unitKerrHorG22_pos b _
  have hdet0 : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 := fun w _ => by
    obtain ⟨h22, h23, h33⟩ := hg_eq w
    rw [h22, h23, h33, unitKerrHor_det_eq]; exact unitKerrHorDet_pos b _
  refine contDiffOn_smooth_of_forall_nat fun m => ?_
  have hric_m : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun w => ricci4 (jetDoubleNullMetric4 J₀) (projH4 w) 0 1) (cylH4 0 2) :=
    contDiffOn_ricci4_jet_projH4 m ((hJ_m m).of_le (by omega)) hΩ hg22 hdet0 0 1
  have hcomp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun z => ricci4 (jetDoubleNullMetric4 J₀) (projH4 (collarInitSlice4 1 z)) 0 1) (cylH4 0 2) :=
    hric_m.comp (contDiff_collarInitSlice4 1).contDiffOn
      (mapsTo_collarInitSlice4 (by norm_num : (1 : ℝ) ∈ Ioo (0 : ℝ) 2))
  have hproj_init : ∀ z : Vec4, projH4 (collarInitSlice4 1 z) = collarInitSlice4 1 z := fun z =>
    projH4_eq_self (by simp [collarInitSlice4])
  simp_rw [hproj_init] at hcomp
  exact hcomp.div_const (2 * unitKerrKappa b)

/-- Stationary `C^∞` unit-mass subextremal Kerr event-horizon vacuum double-null jet on `cylH4 0 2`. -/
def unitKerrVacJet (b : ℝ) (hb : |b| < 1) (c : Bool) : DoubleNullJetData4 :=
  doubleNullCubicCollarJet4 (r := 0) (unitKerrSliceData b hb c)
    (w1_init := unitKerrStatW1Init b hb c)
    ((contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)) (fun _ => 0)

lemma unitKerrVacJet_forall_nat_cd (b : ℝ) (hb : |b| < 1) (c : Bool) (m : ℕ) :
    JetDataContDiffOn4 (m + 4) 0 2 (unitKerrVacJet b hb c) := by
  have hw1_m : ContDiffOn ℝ (((m + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiffOn_doubleNullCubicCollar4 (r := m) (unitKerrSliceData b hb c)
    hw1_m (w2_init := fun _ => 0) contDiffOn_const).2.1

/-- Linearized double-null jet metric `d/dt|_{t=0} jetDoubleNullMetric4 (J₀ + t • δJ)` on `Vec4`. -/
def linJetMetric4 (J₀ δJ : DoubleNullJetData4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := projH4 z
  let u := z 0
  let e_w := Real.exp (u * J₀.w1 p + (1 / 2 : ℝ) * u ^ 2 * J₀.w2 p)
  let Ω := J₀.Ω₀ p * e_w
  let dΩ := δJ.Ω₀ p * e_w + Ω * (u * δJ.w1 p + (1 / 2 : ℝ) * u ^ 2 * δJ.w2 p)
  let dom := -4 * Ω * dΩ
  let b2 := jetBeta2 J₀ z
  let db2 := jetBeta2 δJ z
  let b3 := jetBeta3 J₀ z
  let db3 := jetBeta3 δJ z
  let g22 := jetGamma22 J₀ z
  let g23 := jetGamma23 J₀ z
  let g33 := jetGamma33 J₀ z
  let dg22 := δJ.g22 p + u * δJ.k22 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g22 p + J₀.tau3 p * δJ.g22 p)
  let dg23 := δJ.g23 p + u * δJ.k23 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g23 p + J₀.tau3 p * δJ.g23 p)
  let dg33 := δJ.g33 p + u * δJ.k33 p + (1 / 2 : ℝ) * u ^ 2 * δJ.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * (δJ.tau3 p * J₀.g33 p + J₀.tau3 p * δJ.g33 p)
  let ds2 := -(dg22 * b2 + g22 * db2 + dg23 * b3 + g23 * db3)
  let ds3 := -(dg23 * b2 + g23 * db2 + dg33 * b3 + g33 * db3)
  let dg11 := dg22 * b2 ^ 2 + 2 * g22 * b2 * db2 +
    2 * dg23 * b2 * b3 + 2 * g23 * db2 * b3 + 2 * g23 * b2 * db3 +
    dg33 * b3 ^ 2 + 2 * g33 * b3 * db3
  !![0,   dom,  0,    0;
     dom, dg11, ds2,  ds3;
     0,   ds2,  dg22, dg23;
     0,   ds3,  dg23, dg33]

/-- Shifted planar monomial `c * (q.1 - p₀.1)^m * (q.2 - p₀.2)^n`. -/
def shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ q : Pt2) : ℝ :=
  c * (q.1 - p₀.1) ^ m * (q.2 - p₀.2) ^ n

lemma pderivX_shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ : Pt2) :
    pderivX (shiftedMon2D c m n p₀) =
      if m = 0 then fun _ => 0 else shiftedMon2D (c * m) (m - 1) n p₀ := by
  ext q
  have hdiff : DifferentiableAt ℝ (shiftedMon2D c m n p₀) q := by
    unfold shiftedMon2D
    exact ((differentiableAt_const c).mul ((differentiableAt_fst.sub_const p₀.1).pow m)).mul
      ((differentiableAt_snd.sub_const p₀.2).pow n)
  rcases m with _ | m
  · simp only [↓reduceIte]
    have hconst : (fun t : ℝ => shiftedMon2D c 0 n p₀ (t, q.2)) =
        fun _ => c * (q.2 - p₀.2) ^ n := by ext t; simp [shiftedMon2D]
    have hd := hasDerivAt_pderivX (x := q.1) (y := q.2) hdiff
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const q.1 _)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hline : HasDerivAt (fun t : ℝ => shiftedMon2D c (m + 1) n p₀ (t, q.2))
        (shiftedMon2D (c * ↑(m + 1)) m n p₀ q) q.1 := by
      unfold shiftedMon2D
      have h1 : HasDerivAt (fun t : ℝ => (t - p₀.1) ^ (m + 1))
          ((↑(m + 1) : ℝ) * (q.1 - p₀.1) ^ m * 1) q.1 :=
        ((hasDerivAt_id' q.1).sub_const p₀.1).pow (m + 1)
      exact ((h1.const_mul c).mul_const ((q.2 - p₀.2) ^ n)).congr_deriv (by ring)
    exact (hasDerivAt_pderivX (x := q.1) (y := q.2) hdiff).unique hline

lemma pderivY_shiftedMon2D (c : ℝ) (m n : ℕ) (p₀ : Pt2) :
    pderivY (shiftedMon2D c m n p₀) =
      if n = 0 then fun _ => 0 else shiftedMon2D (c * n) m (n - 1) p₀ := by
  ext q
  have hdiff : DifferentiableAt ℝ (shiftedMon2D c m n p₀) q := by
    unfold shiftedMon2D
    exact ((differentiableAt_const c).mul ((differentiableAt_fst.sub_const p₀.1).pow m)).mul
      ((differentiableAt_snd.sub_const p₀.2).pow n)
  rcases n with _ | n
  · simp only [↓reduceIte]
    have hconst : (fun t : ℝ => shiftedMon2D c m 0 p₀ (q.1, t)) =
        fun _ => c * (q.1 - p₀.1) ^ m := by ext t; simp [shiftedMon2D]
    have hd := hasDerivAt_pderivY (x := q.1) (y := q.2) hdiff
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const q.2 _)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hline : HasDerivAt (fun t : ℝ => shiftedMon2D c m (n + 1) p₀ (q.1, t))
        (shiftedMon2D (c * ↑(n + 1)) m n p₀ q) q.2 := by
      unfold shiftedMon2D
      have h1 : HasDerivAt (fun t : ℝ => (t - p₀.2) ^ (n + 1))
          ((↑(n + 1) : ℝ) * (q.2 - p₀.2) ^ n * 1) q.2 :=
        ((hasDerivAt_id' q.2).sub_const p₀.2).pow (n + 1)
      exact ((h1.const_mul (c * (q.1 - p₀.1) ^ m))).congr_deriv (by ring)
    exact (hasDerivAt_pderivY (x := q.1) (y := q.2) hdiff).unique hline

/-- Shifted planar Taylor basis polynomials of degree `≤ 2` dual to `dirs2` at `p₀`. -/
def taylorMon2 (i : Fin 6) (p₀ : Pt2) : Pt2 → ℝ :=
  match i with
  | 0 => shiftedMon2D 1 0 0 p₀
  | 1 => shiftedMon2D 1 1 0 p₀
  | 2 => shiftedMon2D 1 0 1 p₀
  | 3 => shiftedMon2D (1 / 2) 2 0 p₀
  | 4 => shiftedMon2D 1 1 1 p₀
  | 5 => shiftedMon2D (1 / 2) 0 2 p₀

/-- Shifted planar Taylor basis polynomials of degree `≤ 3` dual to `dirs3` at `p₀`. -/
def taylorMon3 (i : Fin 10) (p₀ : Pt2) : Pt2 → ℝ :=
  match i with
  | 0 => shiftedMon2D 1 0 0 p₀
  | 1 => shiftedMon2D 1 1 0 p₀
  | 2 => shiftedMon2D 1 0 1 p₀
  | 3 => shiftedMon2D (1 / 2) 2 0 p₀
  | 4 => shiftedMon2D 1 1 1 p₀
  | 5 => shiftedMon2D (1 / 2) 0 2 p₀
  | 6 => shiftedMon2D (1 / 6) 3 0 p₀
  | 7 => shiftedMon2D (1 / 2) 2 1 p₀
  | 8 => shiftedMon2D (1 / 2) 1 2 p₀
  | 9 => shiftedMon2D (1 / 6) 0 3 p₀

private lemma pderivX_const_fn (c : ℝ) : pderivX (fun _ : Pt2 => c) = fun _ => 0 := by
  ext q; exact pderivX_const c q

private lemma pderivY_const_fn (c : ℝ) : pderivY (fun _ : Pt2 => c) = fun _ => 0 := by
  ext q; exact pderivY_const c q

lemma iterPDeriv_taylorMon2 (i j : Fin 6) (p₀ : Pt2) :
    iterPDeriv (dirs2 j) (taylorMon2 i p₀) p₀ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp only [taylorMon2, dirs2, iterPDeriv, pderivDir, ↓reduceIte, Bool.false_eq_true,
      pderivX_shiftedMon2D, pderivY_shiftedMon2D, pderivX_const_fn, pderivY_const_fn,
      Nat.reduceEqDiff, Nat.add_sub_cancel]
     simp [shiftedMon2D])

lemma iterPDeriv_taylorMon3 (i j : Fin 10) (p₀ : Pt2) :
    iterPDeriv (dirs3 j) (taylorMon3 i p₀) p₀ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp [taylorMon3, dirs3, iterPDeriv, pderivDir, pderivX_shiftedMon2D, pderivY_shiftedMon2D,
      pderivX_const_fn, pderivY_const_fn, shiftedMon2D]; try norm_num)

end TruthMines.SubextremalKerrHorizonGluing
