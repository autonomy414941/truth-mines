module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingFlow4

/-!
# Covariant tensor calculus for the Killing wave system

Ricci commutation and the vacuum Bianchi and curvature wave identities.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix Metric Set
open scoped ContDiff NNReal Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

open KillingTransport

/-! ### 2B. Tensorial `(0, k)` calculus, Lemma 2.2, Bianchi/wave identities, and closed wave–transport system -/

/-- Covariant `(0, k)` tensor field on `ℝ⁴` in global Cartesian coordinates. -/
abbrev Tensor04 (k : ℕ) : Type := Vec4 → (Fin k → Fin 4) → ℝ

/-- Covariant derivative `D V : Tensor04 (k + 1)` of a `(0, k)` tensor field `V`, with derivative
index in slot `0` and the `k` tensor indices in slots `1, …, k`. -/
def covDeriv04 (g : Sym2Field4) (k : ℕ) (V : Tensor04 k) : Tensor04 (k + 1) :=
  fun x idx =>
    let β := idx 0
    let α : Fin k → Fin 4 := fun j => idx j.succ
    pderiv4 β (fun y => V y α) x -
      ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) * V x (Function.update α j τ)

@[simp] lemma covDeriv04_cons (g : Sym2Field4) (k : ℕ) (V : Tensor04 k)
    (x : Vec4) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k V x (Fin.cons β α) =
      pderiv4 β (fun y => V y α) x -
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) * V x (Function.update α j τ) := by
  unfold covDeriv04
  dsimp only
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Lie derivative `ℒ_X V : Tensor04 k` of a `(0, k)` tensor field `V` along `X`. -/
def lieDeriv04 (X : VecField4) (k : ℕ) (V : Tensor04 k) : Tensor04 k :=
  fun x α =>
    (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => V y α) x) +
    (∑ j : Fin k, ∑ ρ : Fin 4,
      pderiv4 (α j) (fun y => X y ρ) x * V x (Function.update α j ρ))

/-- Scalar covariant wave operator `□_g φ(x) = ∑_{μ, ν} g^{μν}(x) (∂_μ ∂_ν φ(x) - ∑_σ Γ^σ_{μν}(x) ∂_σ φ(x))`. -/
def waveOp4 (g : Sym2Field4) (φ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (g x)⁻¹ μ ν *
      (pderiv4 μ (pderiv4 ν φ) x - ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ φ x)

/-- Lowered deformation-connection tensor
`Γ^{(X)}_{αβμ} = ½ (D_α π^{(X)}_{βμ} + D_β π^{(X)}_{αμ} - D_μ π^{(X)}_{αβ})`
of Ionescu–Klainerman (`J. Amer. Math. Soc.` 26 (2013), §2.1, Lemma 2.2), where
`π^{(X)} = ℒ_X g`. -/
def deformConnLow4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β μ : Fin 4) : ℝ :=
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  (1 / 2 : ℝ) *
    (covDeriv04 g 2 π0 x (Fin.cons α ![β, μ]) +
     covDeriv04 g 2 π0 x (Fin.cons β ![α, μ]) -
     covDeriv04 g 2 π0 x (Fin.cons μ ![α, β]))

/-- Raised deformation-connection tensor `Γ^{(X) ρ}_{αβ} = ∑_μ g^{ρμ} Γ^{(X)}_{αβμ}`. -/
def deformConnUp4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α β ρ : Fin 4) : ℝ :=
  ∑ μ : Fin 4, (g x)⁻¹ ρ μ * deformConnLow4 g X x α β μ

lemma contDiffOn_covDeriv04 {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hU : IsOpen U)
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x a b) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V x α) U)
    (idx : Fin (k + 1) → Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDeriv04 g k V x idx) U := by
  unfold covDeriv04
  refine (contDiffOn_pderiv4_top (idx 0) hU (hV (fun j => idx j.succ))).sub ?_
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun τ _ =>
    (contDiffOn_christoffel4 hU hg hdet τ (idx 0) (idx j.succ)).mul
      (hV (Function.update (fun i => idx i.succ) j τ))

lemma contDiffOn_lieDeriv04 {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hU : IsOpen U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V x α) U)
    (α : Fin k → Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDeriv04 X k V x α) U := by
  unfold lieDeriv04
  refine (ContDiffOn.sum fun σ _ => (hX σ).mul (contDiffOn_pderiv4_top σ hU (hV α))).add ?_
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
    (contDiffOn_pderiv4_top (α j) hU (hX ρ)).mul (hV (Function.update α j ρ))

/-- General Kostant second-covariant-derivative identity (`IK 2013` eq. `(2.15)`):
for any `C²` vector field `X` on `(U, g)`,
`D_a D_b X_c = ∑_d R_{cbad} X^d + Γ^{(X)}_{abc}`. -/
lemma general_kostant_second_covDeriv4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    {x : Vec4} (hx : x ∈ U) (a b c : Fin 4) :
    covDeriv2Covec4 g X x a b c =
      (∑ d : Fin 4, riemannLow4 g x c b a d * X x d) + deformConnLow4 g X x a b c := by
  have hXb_cd2 : ∀ q : Fin 4, ContDiffOn ℝ 2 (fun y => covectorLower4 g X y q) U := by
    intro q; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => ((hg.smooth q μ).of_le (by simp)).mul (hX μ)
  have hF_cd1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => covDerivCovec4 g X y p q) U := by
    intro p q; unfold covDerivCovec4
    have hd1 : ContDiffOn ℝ 1 (pderiv4 p (fun y => covectorLower4 g X y q)) U := by
      intro z hz
      exact (contDiffAt_pderiv4 (n := 1) p
        ((hXb_cd2 q).contDiffAt (hg.open_domain.mem_nhds hz)) (by norm_num)).contDiffWithinAt
    refine hd1.sub (ContDiffOn.sum fun σ _ => ?_)
    have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
    exact ((contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ p q).of_le (by simp)).mul
      ((hXb_cd2 σ).of_le one_le_two)
  have hric : ∀ m p q : Fin 4,
      covDeriv2Covec4 g X x m p q - covDeriv2Covec4 g X x p m q =
        -∑ s : Fin 4, riemannLow4 g x s q m p * X x s := by
    intro m p q
    have hc := covDeriv_comm_covec4 hg hXb_cd2 hx m p q
    change covDeriv2Covec4 g X x m p q - covDeriv2Covec4 g X x p m q = _ at hc
    rw [hc]
    unfold riemannLow4 covectorLower4
    have hgs : ∀ j k : Fin 4, g x j k = g x k j := fun j k => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm k) j
      simpa [Matrix.transpose_apply] using this
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  have hDπ_eq : ∀ u p q : Fin 4,
      covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) =
        covDeriv2Covec4 g X x u p q + covDeriv2Covec4 g X x u q p := by
    intro u p q
    rw [covDeriv04_cons]
    have hev : (fun y => π0 y ![p, q]) =ᶠ[nhds x]
        (fun y => covDerivCovec4 g X y p q + covDerivCovec4 g X y q p) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun μ => (hX μ).of_le one_le_two) hy p q).symm
    have hF_diff : ∀ r s : Fin 4, DifferentiableAt ℝ (fun y => covDerivCovec4 g X y r s) x :=
      fun r s => ((hF_cd1 r s).contDiffAt (hg.open_domain.mem_nhds hx)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_add (hF_diff p q) (hF_diff q p) u]
    have hπ_at : ∀ r s : Fin 4, π0 x ![r, s] =
        covDerivCovec4 g X x r s + covDerivCovec4 g X x s r :=
      fun r s => (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun μ => (hX μ).of_le one_le_two) hx r s).symm
    rw [Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update ![p, q] 0 τ = ![τ, q] := by
      intro τ; ext j; fin_cases j <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update ![p, q] 1 τ = ![p, τ] := by
      intro τ; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hπ_at]
    unfold covDeriv2Covec4
    simp only [Fin.sum_univ_four]; ring
  have h1 := hric a b c
  have h2 := hric b c a
  have h3 := hric c a b
  have hp_abc := hDπ_eq a b c
  have hp_bac := hDπ_eq b a c
  have hp_cab := hDπ_eq c a b
  have hpt : ∀ d : Fin 4,
      -riemannLow4 g x d c a b + riemannLow4 g x d a b c - riemannLow4 g x d b c a =
        2 * riemannLow4 g x c b a d := by
    intro d
    have hb := riemannLow4_bianchi1 hg hx d c a b
    have hp := riemannLow4_pair_symm hg hx d a b c
    have hs1 := riemannLow4_skew12 hg hx b c d a
    have hs2 := riemannLow4_skew34 g x c b d a
    linarith
  have hsum_R :
      (-∑ d : Fin 4, riemannLow4 g x d c a b * X x d) -
      (-∑ d : Fin 4, riemannLow4 g x d a b c * X x d) +
      (-∑ d : Fin 4, riemannLow4 g x d b c a * X x d) =
      2 * ∑ d : Fin 4, riemannLow4 g x c b a d * X x d := by
    calc
      (-∑ d : Fin 4, riemannLow4 g x d c a b * X x d) -
          (-∑ d : Fin 4, riemannLow4 g x d a b c * X x d) +
          (-∑ d : Fin 4, riemannLow4 g x d b c a * X x d)
        = ∑ d : Fin 4, (-riemannLow4 g x d c a b + riemannLow4 g x d a b c -
            riemannLow4 g x d b c a) * X x d := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ d : Fin 4, (2 * riemannLow4 g x c b a d) * X x d :=
            Finset.sum_congr rfl fun d _ => by rw [hpt d]
      _ = 2 * ∑ d : Fin 4, riemannLow4 g x c b a d * X x d := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  unfold deformConnLow4
  dsimp only
  linarith

/-- Coordinate Lie variation `(ℒ_X Γ)^ρ_{β a}` of the Christoffel symbols along `X`. -/
private def deltaChristoffel4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (ρ β a : Fin 4) : ℝ :=
  pderiv4 β (pderiv4 a (fun y => X y ρ)) x +
  ∑ σ : Fin 4,
    (X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β a) x -
     pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β a +
     pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ a +
     pderiv4 a (fun y => X y σ) x * christoffel4 g x ρ β σ)

/-- Double-sum `i ≠ j` cancellation helper for `(0, k)` tensor commutators. -/
private lemma sum_off_diag_antisymm_zero {k : ℕ}
    (F : Fin k → Fin k → ℝ)
    (hskew : ∀ j i : Fin k, i ≠ j → F j i + F i j = 0) :
    ∑ j : Fin k, ∑ i ∈ univ.erase j, F j i = 0 := by
  have her : ∀ (a : Fin k) (G : Fin k → ℝ),
      ∑ b ∈ univ.erase a, G b = ∑ b : Fin k, if b = a then 0 else G b := by
    intro a G
    rw [← Finset.add_sum_erase univ (fun b => if b = a then 0 else G b) (Finset.mem_univ a)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a := Finset.ne_of_mem_erase hb
    simp [hne]
  have h1 : ∑ j : Fin k, ∑ i ∈ univ.erase j, F j i =
      ∑ i : Fin k, ∑ j ∈ univ.erase i, F j i := by
    simp_rw [her]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h']
  have h2 : (∑ j : Fin k, ∑ i ∈ univ.erase j, F j i) +
      (∑ j : Fin k, ∑ i ∈ univ.erase j, F j i) = 0 := by
    conv_lhs => enter [2]; rw [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact hskew j i (Finset.ne_of_mem_erase hi)
  linarith

/-- Pure coordinate commutator `(D_β (ℒ_X V) - ℒ_X (D_β V))(x, α)` for any `C²` `(0, k)` tensor `V`. -/
private lemma covDeriv04_lieDeriv04_sub_eq_deltaChristoffel
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (lieDeriv04 X k V) x (Fin.cons β α) -
      lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      ∑ j : Fin k, ∑ ρ : Fin 4,
        deltaChristoffel4 g X x ρ β (α j) * V x (Function.update α j ρ) := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hX2 : ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun z => X z μ) x :=
    fun μ => (hX μ).contDiffAt (hU.mem_nhds hx)
  have hX1 : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => X z μ) x :=
    fun μ => ((hX2 μ).of_le one_le_two).differentiableAt one_ne_zero
  have hdX1 : ∀ a μ : Fin 4, DifferentiableAt ℝ (pderiv4 a (fun z => X z μ)) x :=
    fun a μ => (contDiffAt_pderiv4 (n := 1) a (hX2 μ) (by norm_num)).differentiableAt one_ne_zero
  have hV2 : ∀ γ : Fin k → Fin 4, ContDiffAt ℝ 2 (fun z => V z γ) x :=
    fun γ => (hV γ).contDiffAt (hU.mem_nhds hx)
  have hV1 : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => V z γ) x :=
    fun γ => ((hV2 γ).of_le one_le_two).differentiableAt one_ne_zero
  have hdV1 : ∀ a : Fin 4, ∀ γ : Fin k → Fin 4,
      DifferentiableAt ℝ (pderiv4 a (fun z => V z γ)) x :=
    fun a γ => (contDiffAt_pderiv4 (n := 1) a (hV2 γ) (by norm_num)).differentiableAt one_ne_zero
  have hc_diff : ∀ τ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z τ a b) x :=
    fun τ a b => (((contDiffOn_christoffel4 hU hg.smooth hdet τ a b).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hd_LV : pderiv4 β (fun y => lieDeriv04 X k V y α) x =
      (∑ σ : Fin 4, (pderiv4 β (fun y => X y σ) x * pderiv4 σ (fun y => V y α) x +
        X x σ * pderiv4 β (pderiv4 σ (fun y => V y α)) x)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x * V x (Function.update α j ρ) +
         pderiv4 (α j) (fun y => X y ρ) x *
           pderiv4 β (fun y => V y (Function.update α j ρ)) x)) := by
    unfold lieDeriv04
    have hd1 : DifferentiableAt ℝ
        (fun y => ∑ σ : Fin 4, X y σ * pderiv4 σ (fun z => V z α) y) x :=
      DifferentiableAt.fun_sum fun σ _ => (hX1 σ).mul (hdV1 σ α)
    have hd2 : DifferentiableAt ℝ
        (fun y => ∑ j : Fin k, ∑ ρ : Fin 4,
          pderiv4 (α j) (fun z => X z ρ) y * V y (Function.update α j ρ)) x :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun ρ _ =>
        (hdX1 (α j) ρ).mul (hV1 _)
    rw [pderiv4_add hd1 hd2 β,
        pderiv4_sum univ (fun σ _ => (hX1 σ).fun_mul (hdV1 σ α)) β,
        pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun ρ _ =>
          (hdX1 (α j) ρ).fun_mul (hV1 _)) β]
    congr 1
    · exact Finset.sum_congr rfl fun σ _ => pderiv4_mul (hX1 σ) (hdV1 σ α) β
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_sum univ (fun ρ _ => (hdX1 (α j) ρ).fun_mul (hV1 _)) β]
      exact Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hdX1 (α j) ρ) (hV1 _) β
  have hd_DV : ∀ σ : Fin 4,
      pderiv4 σ (fun y => covDeriv04 g k V y (Fin.cons β α)) x =
        pderiv4 σ (pderiv4 β (fun y => V y α)) x -
        ∑ j : Fin k, ∑ τ : Fin 4,
          (pderiv4 σ (fun y => christoffel4 g y τ β (α j)) x * V x (Function.update α j τ) +
           christoffel4 g x τ β (α j) *
             pderiv4 σ (fun y => V y (Function.update α j τ)) x) := by
    intro σ
    simp only [covDeriv04_cons]
    have hd2 : DifferentiableAt ℝ
        (fun y => ∑ j : Fin k, ∑ τ : Fin 4,
          christoffel4 g y τ β (α j) * V y (Function.update α j τ)) x :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun τ _ =>
        (hc_diff τ β (α j)).mul (hV1 _)
    rw [pderiv4_sub (hdV1 β α) hd2 σ,
        pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun τ _ =>
          (hc_diff τ β (α j)).fun_mul (hV1 _)) σ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv4_sum univ (fun τ _ => (hc_diff τ β (α j)).fun_mul (hV1 _)) σ]
    exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hc_diff τ β (α j)) (hV1 _) σ
  have hL_DV : lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g k V y (Fin.cons β α)) x) +
      (∑ ρ : Fin 4, pderiv4 β (fun y => X y ρ) x * covDeriv04 g k V x (Fin.cons ρ α)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        pderiv4 (α j) (fun y => X y ρ) x *
          covDeriv04 g k V x (Fin.cons β (Function.update α j ρ))) := by
    unfold lieDeriv04
    conv_lhs => arg 2; rw [Fin.sum_univ_succ]
    have hu0 : ∀ ρ : Fin 4, Function.update (Fin.cons β α) 0 ρ = (Fin.cons ρ α : Fin (k + 1) → Fin 4) := by
      intro ρ; ext m; refine Fin.cases ?_ ?_ m <;> simp
    have hus : ∀ (j : Fin k) (ρ : Fin 4),
        Function.update (Fin.cons β α : Fin (k + 1) → Fin 4) j.succ ρ =
          (Fin.cons β (Function.update α j ρ) : Fin (k + 1) → Fin 4) := by
      intro j ρ; ext m; refine Fin.cases ?_ ?_ m
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
      · intro i; by_cases hij : i = j
        · subst hij; simp
        · have hs : i.succ ≠ j.succ := (Fin.succ_inj.not.mpr hij)
          simp [hij, hs]
    simp_rw [Fin.cons_zero, Fin.cons_succ, hu0, hus]
    ring
  rw [covDeriv04_cons, hL_DV, hd_LV]
  simp_rw [hd_DV, covDeriv04_cons]
  unfold lieDeriv04
  have hcomm_V : ∀ σ : Fin 4,
      pderiv4 β (pderiv4 σ (fun y => V y α)) x = pderiv4 σ (pderiv4 β (fun y => V y α)) x :=
    fun σ => pderiv4_comm β σ (hV2 α)
  simp_rw [hcomm_V]
  let D_ij : Fin k → Fin k → ℝ := fun j i =>
    (∑ ρ : Fin 4, ∑ τ : Fin 4,
      pderiv4 (α j) (fun y => X y ρ) x *
        christoffel4 g x τ β (Function.update α j ρ i) *
        V x (Function.update (Function.update α j ρ) i τ)) -
    (∑ τ : Fin 4, ∑ ρ : Fin 4,
      christoffel4 g x τ β (α j) *
        pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
        V x (Function.update (Function.update α j τ) i ρ))
  have hsplit_ij :
      (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
          V x (Function.update (Function.update α j ρ) i τ))) -
      (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
        (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
          V x (Function.update (Function.update α j τ) i ρ))) =
      ∑ j : Fin k, D_ij j j := by
    have hsum_D :
        (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
            V x (Function.update (Function.update α j ρ) i τ))) -
        (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
            V x (Function.update (Function.update α j τ) i ρ))) =
        ∑ j : Fin k, ∑ i : Fin k, D_ij j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [D_ij]; rw [Finset.sum_sub_distrib]
      congr 1 <;> (simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm])
    rw [hsum_D]
    have hdiag_split : ∑ j : Fin k, ∑ i : Fin k, D_ij j i =
        (∑ j : Fin k, D_ij j j) + ∑ j : Fin k, ∑ i ∈ univ.erase j, D_ij j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hdiag_split]
    have hoff : ∑ j : Fin k, ∑ i ∈ univ.erase j, D_ij j i = 0 := by
      refine sum_off_diag_antisymm_zero D_ij fun j i hij => ?_
      have hji : j ≠ i := Ne.symm hij
      dsimp [D_ij]
      simp_rw [Function.update_of_ne hij, Function.update_of_ne hji]
      have hswap1 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
          pderiv4 (α j) (fun y => X y ρ) x * christoffel4 g x τ β (α i) *
            V x (Function.update (Function.update α j ρ) i τ)) =
          ∑ τ : Fin 4, ∑ ρ : Fin 4,
            christoffel4 g x τ β (α i) * pderiv4 (α j) (fun y => X y ρ) x *
              V x (Function.update (Function.update α i τ) j ρ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [Function.update_comm hji ρ τ α]; ring
      have hswap2 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
          pderiv4 (α i) (fun y => X y ρ) x * christoffel4 g x τ β (α j) *
            V x (Function.update (Function.update α i ρ) j τ)) =
          ∑ τ : Fin 4, ∑ ρ : Fin 4,
            christoffel4 g x τ β (α j) * pderiv4 (α i) (fun y => X y ρ) x *
              V x (Function.update (Function.update α j τ) i ρ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [Function.update_comm hij ρ τ α]; ring
      rw [hswap1, hswap2]; ring
    rw [hoff, add_zero]
  have hD_diag : ∀ j : Fin k, D_ij j j =
      ∑ ρ : Fin 4,
        (∑ σ : Fin 4, (pderiv4 (α j) (fun y => X y σ) x * christoffel4 g x ρ β σ -
          pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β (α j))) *
        V x (Function.update α j ρ) := by
    intro j; dsimp [D_ij]
    simp_rw [Function.update_self, Function.update_idem]
    have h1 : (∑ ρ : Fin 4, ∑ τ : Fin 4,
        pderiv4 (α j) (fun y => X y ρ) x * christoffel4 g x τ β ρ *
          V x (Function.update α j τ)) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 (α j) (fun y => X y σ) x * christoffel4 g x ρ β σ) *
            V x (Function.update α j ρ) := Finset.sum_comm
    rw [h1]
    have h2 : (∑ τ : Fin 4, ∑ ρ : Fin 4,
        christoffel4 g x τ β (α j) * pderiv4 τ (fun y => X y ρ) x *
          V x (Function.update α j ρ)) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (pderiv4 σ (fun y => X y ρ) x * christoffel4 g x σ β (α j)) *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (sub_mul _ _ _).symm
  have hcancel_V :
      ((∑ σ : Fin 4, (pderiv4 β (fun y => X y σ) x * pderiv4 σ (fun y => V y α) x +
          X x σ * pderiv4 σ (pderiv4 β (fun y => V y α)) x)) +
        (∑ j : Fin k, ∑ ρ : Fin 4,
          (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x * V x (Function.update α j ρ) +
           pderiv4 (α j) (fun y => X y ρ) x *
             pderiv4 β (fun y => V y (Function.update α j ρ)) x)) -
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          ((∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => V y (Function.update α j τ)) x) +
           (∑ i : Fin k, ∑ ρ : Fin 4,
             pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
               V x (Function.update (Function.update α j τ) i ρ)))) -
      ((∑ σ : Fin 4, X x σ *
          (pderiv4 σ (pderiv4 β (fun y => V y α)) x -
           ∑ j : Fin k, ∑ τ : Fin 4,
             (pderiv4 σ (fun y => christoffel4 g y τ β (α j)) x * V x (Function.update α j τ) +
              christoffel4 g x τ β (α j) *
                pderiv4 σ (fun y => V y (Function.update α j τ)) x))) +
        (∑ ρ : Fin 4, pderiv4 β (fun y => X y ρ) x *
          (pderiv4 ρ (fun y => V y α) x -
           ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ ρ (α j) * V x (Function.update α j τ))) +
        (∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (pderiv4 β (fun y => V y (Function.update α j ρ)) x -
           ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
             V x (Function.update (Function.update α j ρ) i τ)))) =
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (pderiv4 β (pderiv4 (α j) (fun y => X y ρ)) x +
         ∑ σ : Fin 4,
           (X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x +
            pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ (α j))) *
        V x (Function.update α j ρ)) +
      ((∑ j : Fin k, ∑ ρ : Fin 4, pderiv4 (α j) (fun y => X y ρ) x *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (Function.update α j ρ i) *
            V x (Function.update (Function.update α j ρ) i τ))) -
       (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ β (α j) *
          (∑ i : Fin k, ∑ ρ : Fin 4, pderiv4 (Function.update α j τ i) (fun y => X y ρ) x *
            V x (Function.update (Function.update α j τ) i ρ)))) := by
    simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hXΓ : (∑ j : Fin k, ∑ τ : Fin 4, ∑ σ : Fin 4,
        christoffel4 g x τ β (α j) *
          (X x σ * pderiv4 σ (fun y => V y (Function.update α j τ)) x)) =
        ∑ σ : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
          X x σ * (christoffel4 g x τ β (α j) *
            pderiv4 σ (fun y => V y (Function.update α j τ)) x) := by
      trans (∑ j : Fin k, ∑ σ : Fin 4, ∑ τ : Fin 4,
        X x σ * (christoffel4 g x τ β (α j) *
          pderiv4 σ (fun y => V y (Function.update α j τ)) x))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      · exact Finset.sum_comm
    have hXdΓ : (∑ σ : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        X x σ * (pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x *
          V x (Function.update α j ρ))) =
        ∑ j : Fin k, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          X x σ * pderiv4 σ (fun y => christoffel4 g y ρ β (α j)) x *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    have hdXΓ : (∑ σ : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        pderiv4 β (fun y => X y σ) x *
          (christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ))) =
        ∑ j : Fin k, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          pderiv4 β (fun y => X y σ) x * christoffel4 g x ρ σ (α j) *
            V x (Function.update α j ρ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [mul_add, Finset.mul_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hXΓ, hXdΓ, hdXΓ]; ring
  rw [hcancel_V, hsplit_ij]
  simp_rw [hD_diag]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold deltaChristoffel4
  simp only [Fin.sum_univ_four]; ring

/-- Identification `deltaChristoffel4 g X x ρ β a = deformConnUp4 g X x a β ρ` by evaluating
`covDeriv04_lieDeriv04_sub_eq_deltaChristoffel` on `V = g` (`k = 2`, `D g = 0`). -/
private lemma deltaChristoffel4_eq_deformConnUp4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    {x : Vec4} (hx : x ∈ U) (ρ β a : Fin 4) :
    deltaChristoffel4 g X x ρ β a = deformConnUp4 g X x a β ρ := by
  let G2 : Tensor04 2 := fun y idx => g y (idx 0) (idx 1)
  have hG2_cd : ∀ α : Fin 2 → Fin 4, ContDiffOn ℝ 2 (fun y => G2 y α) U :=
    fun α => (hg.smooth (α 0) (α 1)).of_le (by simp)
  have hDG2_zero : ∀ y ∈ U, ∀ idx : Fin 3 → Fin 4, covDeriv04 g 2 G2 y idx = 0 := by
    intro y hy idx
    have hcons : idx = Fin.cons (idx 0) ![idx 1, idx 2] := by ext i; fin_cases i <;> rfl
    rw [hcons, covDeriv04_cons]
    have hg_fn : (fun z => G2 z ![idx 1, idx 2]) = (fun z => g z (idx 1) (idx 2)) := rfl
    rw [hg_fn, pderiv4_metric_eq_christoffel_sum hg hy (idx 0) (idx 1) (idx 2), Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, G2 y (Function.update ![idx 1, idx 2] 0 τ) = g y τ (idx 2) := by
      intro τ; dsimp [G2]; simp
    have hu1 : ∀ τ : Fin 4, G2 y (Function.update ![idx 1, idx 2] 1 τ) = g y (idx 1) τ := by
      intro τ; dsimp [G2]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]; rw [Finset.sum_add_distrib]; ring
  have hLG2_eq : ∀ y : Vec4, ∀ p q : Fin 4,
      lieDeriv04 X 2 G2 y ![p, q] = lieDerivMetric4 X g y p q := by
    intro y p q
    unfold lieDeriv04 lieDerivMetric4 G2
    rw [Fin.sum_univ_two]
    have hu0 : ∀ r : Fin 4, Function.update ![p, q] 0 r = ![r, q] := by
      intro r; ext j; fin_cases j <;> simp
    have hu1 : ∀ r : Fin 4, Function.update ![p, q] 1 r = ![p, r] := by
      intro r; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_four]; ring
  let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
  have hDπ_delta : ∀ u p q : Fin 4,
      covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) =
        ∑ σ : Fin 4, (deltaChristoffel4 g X x σ u p * g x σ q +
          deltaChristoffel4 g X x σ u q * g x p σ) := by
    intro u p q
    have hid := covDeriv04_lieDeriv04_sub_eq_deltaChristoffel hg hX hG2_cd hx u ![p, q]
    have hL0 : lieDeriv04 X 3 (covDeriv04 g 2 G2) x (Fin.cons u ![p, q]) = 0 := by
      unfold lieDeriv04
      have hp0 : ∀ σ : Fin 4,
          pderiv4 σ (fun y => covDeriv04 g 2 G2 y (Fin.cons u ![p, q])) x = 0 := by
        intro σ
        have hev : (fun y => covDeriv04 g 2 G2 y (Fin.cons u ![p, q])) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [hg.open_domain.mem_nhds hx] with y hy
          exact hDG2_zero y hy _
        rw [pderiv4_eq_of_eventuallyEq hev σ, pderiv4_const]
      simp_rw [hp0, hDG2_zero x hx]; simp
    have hD_eq : covDeriv04 g 2 (lieDeriv04 X 2 G2) x (Fin.cons u ![p, q]) =
        covDeriv04 g 2 π0 x (Fin.cons u ![p, q]) := by
      rw [covDeriv04_cons, covDeriv04_cons]
      have hfn : (fun y => lieDeriv04 X 2 G2 y ![p, q]) = (fun y => π0 y ![p, q]) :=
        funext fun y => hLG2_eq y p q
      rw [hfn]; congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
      dsimp [π0]
      have h2eq : Function.update ![p, q] j τ =
          ![Function.update ![p, q] j τ 0, Function.update ![p, q] j τ 1] := by
        ext i; fin_cases i <;> rfl
      conv_lhs => rw [h2eq]
      rw [hLG2_eq]
    rw [hL0, sub_zero, hD_eq] at hid
    rw [hid, Fin.sum_univ_two]
    have hu0 : ∀ σ : Fin 4, Function.update ![p, q] 0 σ = ![σ, q] := by
      intro σ; ext j; fin_cases j <;> simp
    have hu1 : ∀ σ : Fin 4, Function.update ![p, q] 1 σ = ![p, σ] := by
      intro σ; ext j; fin_cases j <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    dsimp [G2]; rw [← Finset.sum_add_distrib]
  have hdelta_symm : ∀ σ u v : Fin 4,
      deltaChristoffel4 g X x σ u v = deltaChristoffel4 g X x σ v u := by
    intro σ u v; unfold deltaChristoffel4
    have hX2_at : ContDiffAt ℝ 2 (fun y => X y σ) x :=
      (hX σ).contDiffAt (hg.open_domain.mem_nhds hx)
    rw [pderiv4_comm u v hX2_at]; congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hev_c : (fun y => christoffel4 g y σ u v) =ᶠ[nhds x]
        (fun y => christoffel4 g y σ v u) := by
      filter_upwards [hg.open_domain.mem_nhds hx] with y hy
      exact christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hy σ u v
    rw [pderiv4_eq_of_eventuallyEq hev_c τ,
        christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx τ u v]
    have hc1 : christoffel4 g x σ τ v = christoffel4 g x σ v τ :=
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ τ v
    have hc2 : christoffel4 g x σ u τ = christoffel4 g x σ τ u :=
      christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ u τ
    rw [hc1, hc2]; ring
  have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
    simpa [Matrix.transpose_apply] using this
  have hlow_eq : ∀ μ : Fin 4,
      deformConnLow4 g X x a β μ = ∑ σ : Fin 4, deltaChristoffel4 g X x σ β a * g x σ μ := by
    intro μ; unfold deformConnLow4; dsimp only
    rw [hDπ_delta a β μ, hDπ_delta β a μ, hDπ_delta μ a β]
    have hcomb :
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ a β * g x σ μ +
          deltaChristoffel4 g X x σ a μ * g x β σ)) +
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ β a * g x σ μ +
          deltaChristoffel4 g X x σ β μ * g x a σ)) -
        (∑ σ : Fin 4, (deltaChristoffel4 g X x σ μ a * g x σ β +
          deltaChristoffel4 g X x σ μ β * g x a σ)) =
        ∑ σ : Fin 4, 2 * (deltaChristoffel4 g X x σ β a * g x σ μ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hdelta_symm σ a β, hdelta_symm σ a μ, hdelta_symm σ β μ, hgs β σ]
      ring
    rw [hcomb, ← Finset.mul_sum]; ring
  unfold deformConnUp4
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hGinv : ∀ σ : Fin 4, (∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ) = if ρ = σ then 1 else 0 := by
    intro σ
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) σ) ρ
    have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
      have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    calc
      ∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ
        = ∑ μ : Fin 4, g x σ μ * (g x)⁻¹ μ ρ :=
            Finset.sum_congr rfl fun μ _ => by rw [his ρ μ, mul_comm]
      _ = if σ = ρ then 1 else 0 := hmul
      _ = if ρ = σ then 1 else 0 := by
          by_cases h : ρ = σ
          · subst h; simp
          · have h' : σ ≠ ρ := Ne.symm h; simp [h, h']
  symm
  calc
    ∑ μ : Fin 4, (g x)⁻¹ ρ μ * deformConnLow4 g X x a β μ
      = ∑ μ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ ρ μ * (deltaChristoffel4 g X x σ β a * g x σ μ) :=
          Finset.sum_congr rfl fun μ _ => by rw [hlow_eq μ, Finset.mul_sum]
    _ = ∑ σ : Fin 4, deltaChristoffel4 g X x σ β a *
          (∑ μ : Fin 4, (g x)⁻¹ ρ μ * g x σ μ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
    _ = deltaChristoffel4 g X x ρ β a := by simp_rw [hGinv]; simp

/-- **Ionescu–Klainerman Lemma 2.2** (`J. Amer. Math. Soc.` 26 (2013), eq. `(2.5)`):
for any `C²` covariant `(0, k)` tensor field `V` and `C²` vector field `X` on `(U, g)`,
`D_β (ℒ_X V)_{α_1 … α_k} - ℒ_X (D_β V)_{α_1 … α_k} = ∑_{j=1}^k ∑_ρ Γ^{(X) ρ}_{α_j β} V_{α[j ↦ ρ]}`. -/
theorem covDeriv04_lieDeriv04_comm
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hX : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => X x μ) U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (β : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (lieDeriv04 X k V) x (Fin.cons β α) -
      lieDeriv04 X (k + 1) (covDeriv04 g k V) x (Fin.cons β α) =
      ∑ j : Fin k, ∑ ρ : Fin 4,
        deformConnUp4 g X x (α j) β ρ * V x (Function.update α j ρ) := by
  rw [covDeriv04_lieDeriv04_sub_eq_deltaChristoffel hg hX hV hx β α]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => by
    rw [deltaChristoffel4_eq_deformConnUp4 hg hX hx ρ β (α j)]

/-- General `(0, k)` Ricci commutator:
`(D_m D_n - D_n D_m) V_{α_1 … α_k} = - ∑_{j=1}^k ∑_τ R^τ_{α_j m n} V_{α[j ↦ τ]}`. -/
theorem covDeriv04_comm
    {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {V : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hV : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 2 (fun x => V x α) U)
    {x : Vec4} (hx : x ∈ U) (m n : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons m (Fin.cons n α)) -
      covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons n (Fin.cons m α)) =
      -∑ j : Fin k, ∑ τ : Fin 4,
        riemann4 g x τ (α j) m n * V x (Function.update α j τ) := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hV2 : ∀ γ : Fin k → Fin 4, ContDiffAt ℝ 2 (fun z => V z γ) x :=
    fun γ => (hV γ).contDiffAt (hU.mem_nhds hx)
  have hV1 : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => V z γ) x :=
    fun γ => ((hV2 γ).of_le one_le_two).differentiableAt one_ne_zero
  have hdV1 : ∀ a : Fin 4, ∀ γ : Fin k → Fin 4,
      DifferentiableAt ℝ (pderiv4 a (fun z => V z γ)) x :=
    fun a γ => (contDiffAt_pderiv4 (n := 1) a (hV2 γ) (by norm_num)).differentiableAt one_ne_zero
  have hc_diff : ∀ τ a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z τ a b) x :=
    fun τ a b => (((contDiffOn_christoffel4 hU hg.smooth hdet τ a b).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hexp_DD : ∀ u v : Fin 4,
      covDeriv04 g (k + 1) (covDeriv04 g k V) x (Fin.cons u (Fin.cons v α)) =
        pderiv4 u (pderiv4 v (fun y => V y α)) x -
        (∑ j : Fin k, ∑ τ : Fin 4,
          (pderiv4 u (fun y => christoffel4 g y τ v (α j)) x * V x (Function.update α j τ) +
           christoffel4 g x τ v (α j) * pderiv4 u (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ u v * covDeriv04 g k V x (Fin.cons τ α)) -
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ u (α j) *
          (pderiv4 v (fun y => V y (Function.update α j σ)) x -
           ∑ i : Fin k, ∑ τ : Fin 4,
             christoffel4 g x τ v (Function.update α j σ i) *
               V x (Function.update (Function.update α j σ) i τ))) := by
    intro u v
    rw [covDeriv04_cons, Fin.sum_univ_succ]
    have hu0 : ∀ τ : Fin 4, Function.update (Fin.cons v α) 0 τ = (Fin.cons τ α : Fin (k + 1) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hus : ∀ (j : Fin k) (σ : Fin 4),
        Function.update (Fin.cons v α : Fin (k + 1) → Fin 4) j.succ σ =
          (Fin.cons v (Function.update α j σ) : Fin (k + 1) → Fin 4) := by
      intro j σ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
      · intro i; by_cases hij : i = j
        · subst hij; simp
        · have hs : i.succ ≠ j.succ := (Fin.succ_inj.not.mpr hij)
          simp [hij, hs]
    simp_rw [Fin.cons_zero, Fin.cons_succ, hu0, hus]
    have hd_inner :
        pderiv4 u (fun y => covDeriv04 g k V y (Fin.cons v α)) x =
          pderiv4 u (pderiv4 v (fun y => V y α)) x -
          ∑ j : Fin k, ∑ τ : Fin 4,
            (pderiv4 u (fun y => christoffel4 g y τ v (α j)) x * V x (Function.update α j τ) +
             christoffel4 g x τ v (α j) * pderiv4 u (fun y => V y (Function.update α j τ)) x) := by
      simp only [covDeriv04_cons]
      have hd2 : DifferentiableAt ℝ
          (fun y => ∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g y τ v (α j) * V y (Function.update α j τ)) x :=
        DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun τ _ =>
          (hc_diff τ v (α j)).mul (hV1 _)
      rw [pderiv4_sub (hdV1 v α) hd2 u,
          pderiv4_sum univ (fun j _ => DifferentiableAt.fun_sum fun τ _ =>
            (hc_diff τ v (α j)).fun_mul (hV1 _)) u]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv4_sum univ (fun τ _ => (hc_diff τ v (α j)).fun_mul (hV1 _)) u]
      exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hc_diff τ v (α j)) (hV1 _) u
    rw [hd_inner]; simp_rw [covDeriv04_cons]; ring
  rw [hexp_DD m n, hexp_DD n m, pderiv4_comm m n (hV2 α)]
  have hcs_mn : ∀ τ : Fin 4, christoffel4 g x τ n m = christoffel4 g x τ m n := fun τ =>
    christoffel4_symm_on hU (fun z hz => (hg.lorentzian z hz).symm) hx τ n m
  simp_rw [hcs_mn]
  let Q_ij : Fin k → Fin k → ℝ := fun j i =>
    (∑ σ : Fin 4, ∑ τ : Fin 4,
      christoffel4 g x σ m (α j) * christoffel4 g x τ n (Function.update α j σ i) *
        V x (Function.update (Function.update α j σ) i τ)) -
    (∑ σ : Fin 4, ∑ τ : Fin 4,
      christoffel4 g x σ n (α j) * christoffel4 g x τ m (Function.update α j σ i) *
        V x (Function.update (Function.update α j σ) i τ))
  have hQ_off :
      (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
          V x (Function.update (Function.update α j σ) i τ))) -
      (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
        (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
          V x (Function.update (Function.update α j σ) i τ))) =
      ∑ j : Fin k, Q_ij j j := by
    have h1 :
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) -
        (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
          (∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) =
        ∑ j : Fin k, ∑ i : Fin k, Q_ij j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [Q_ij]; rw [Finset.sum_sub_distrib]
      congr 1 <;> (simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm])
    rw [h1]
    have hdiag : ∑ j : Fin k, ∑ i : Fin k, Q_ij j i =
        (∑ j : Fin k, Q_ij j j) + ∑ j : Fin k, ∑ i ∈ univ.erase j, Q_ij j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hdiag]
    have hoff : ∑ j : Fin k, ∑ i ∈ univ.erase j, Q_ij j i = 0 := by
      refine sum_off_diag_antisymm_zero Q_ij fun j i hij => ?_
      have hji : j ≠ i := Ne.symm hij
      dsimp [Q_ij]
      simp_rw [Function.update_of_ne hij, Function.update_of_ne hji]
      have hswap1 : (∑ σ : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x σ m (α j) * christoffel4 g x τ n (α i) *
            V x (Function.update (Function.update α j σ) i τ)) =
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x σ n (α i) * christoffel4 g x τ m (α j) *
              V x (Function.update (Function.update α i σ) j τ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
          rw [Function.update_comm hji τ σ α]; ring
      have hswap2 : (∑ σ : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x σ n (α j) * christoffel4 g x τ m (α i) *
            V x (Function.update (Function.update α j σ) i τ)) =
          ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x σ m (α i) * christoffel4 g x τ n (α j) *
              V x (Function.update (Function.update α i σ) j τ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
          rw [Function.update_comm hji τ σ α]; ring
      rw [hswap1, hswap2]; ring
    rw [hoff, add_zero]
  have hQ_diag : ∀ j : Fin k, Q_ij j j =
      ∑ τ : Fin 4,
        (∑ σ : Fin 4,
          (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ -
           christoffel4 g x σ n (α j) * christoffel4 g x τ m σ)) *
        V x (Function.update α j τ) := by
    intro j; dsimp [Q_ij]
    simp_rw [Function.update_self, Function.update_idem]
    have h1 : (∑ σ : Fin 4, ∑ τ : Fin 4,
        christoffel4 g x σ m (α j) * christoffel4 g x τ n σ * V x (Function.update α j τ)) =
        ∑ τ : Fin 4, ∑ σ : Fin 4,
          (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ) * V x (Function.update α j τ) :=
      Finset.sum_comm
    have h2 : (∑ σ : Fin 4, ∑ τ : Fin 4,
        christoffel4 g x σ n (α j) * christoffel4 g x τ m σ * V x (Function.update α j τ)) =
        ∑ τ : Fin 4, ∑ σ : Fin 4,
          (christoffel4 g x σ n (α j) * christoffel4 g x τ m σ) * V x (Function.update α j τ) :=
      Finset.sum_comm
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (sub_mul _ _ _).symm
  simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have halg :
      (pderiv4 n (pderiv4 m (fun y => V y α)) x -
        ((∑ j : Fin k, ∑ τ : Fin 4,
            pderiv4 m (fun y => christoffel4 g y τ n (α j)) x * V x (Function.update α j τ)) +
         (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ n (α j) * pderiv4 m (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ m n * covDeriv04 g k V x (Fin.cons τ α)) -
        ((∑ j : Fin k, ∑ σ : Fin 4,
            christoffel4 g x σ m (α j) * pderiv4 n (fun y => V y (Function.update α j σ)) x) -
         (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
            ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
              V x (Function.update (Function.update α j σ) i τ)))) -
      (pderiv4 n (pderiv4 m (fun y => V y α)) x -
        ((∑ j : Fin k, ∑ τ : Fin 4,
            pderiv4 n (fun y => christoffel4 g y τ m (α j)) x * V x (Function.update α j τ)) +
         (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ m (α j) * pderiv4 n (fun y => V y (Function.update α j τ)) x)) -
        (∑ τ : Fin 4, christoffel4 g x τ m n * covDeriv04 g k V x (Fin.cons τ α)) -
        ((∑ j : Fin k, ∑ σ : Fin 4,
            christoffel4 g x σ n (α j) * pderiv4 m (fun y => V y (Function.update α j σ)) x) -
         (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
            ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
              V x (Function.update (Function.update α j σ) i τ)))) =
      ((∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ m (α j) *
          ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ n (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ)) -
       (∑ j : Fin k, ∑ σ : Fin 4, christoffel4 g x σ n (α j) *
          ∑ i : Fin k, ∑ τ : Fin 4, christoffel4 g x τ m (Function.update α j σ i) *
            V x (Function.update (Function.update α j σ) i τ))) -
      (∑ j : Fin k, ∑ τ : Fin 4,
        (pderiv4 m (fun y => christoffel4 g y τ n (α j)) x -
         pderiv4 n (fun y => christoffel4 g y τ m (α j)) x) *
        V x (Function.update α j τ)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  rw [halg, hQ_off]
  simp_rw [hQ_diag]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold riemann4
  have hcs_sum :
      (∑ σ : Fin 4, (christoffel4 g x τ m σ * christoffel4 g x σ n (α j) -
        christoffel4 g x τ n σ * christoffel4 g x σ m (α j))) =
      -(∑ σ : Fin 4, (christoffel4 g x σ m (α j) * christoffel4 g x τ n σ -
        christoffel4 g x σ n (α j) * christoffel4 g x τ m σ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hcs_sum]; ring

/-- Lowered Riemann tensor viewed as a `(0, 4)` tensor field `riemannTensor04 g : Tensor04 4`. -/
def riemannTensor04 (g : Sym2Field4) : Tensor04 4 :=
  fun x idx => riemannLow4 g x (idx 0) (idx 1) (idx 2) (idx 3)

/-- Vanishing Lie derivative `ℒ_X R = 0` of the lowered Riemann tensor along any Killing field `X`. -/
lemma lieDeriv04_riemannLow4_eq_zero_of_killing
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    lieDeriv04 X 4 (riemannTensor04 g) x ![a, b, c, d] = 0 := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hΓX_zero : ∀ z ∈ U, ∀ p q r : Fin 4, deformConnUp4 g X z p q r = 0 := by
    intro z hz p q r
    let π0 : Tensor04 2 := fun y idx => lieDerivMetric4 X g y (idx 0) (idx 1)
    have hπ0_zero : ∀ u m n : Fin 4, covDeriv04 g 2 π0 z (Fin.cons u ![m, n]) = 0 := by
      intro u m n
      rw [covDeriv04_cons]
      have hev : (fun y => π0 y ![m, n]) =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact hX.killing y hy m n
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      have hterm0 : ∀ (j : Fin 2) (τ : Fin 4), π0 z (Function.update ![m, n] j τ) = 0 :=
        fun j τ => hX.killing z hz _ _
      simp [hterm0]
    unfold deformConnUp4
    refine Finset.sum_eq_zero fun μ _ => ?_
    unfold deformConnLow4; dsimp only
    rw [hπ0_zero, hπ0_zero, hπ0_zero]; ring
  have hR_up : ∀ s : Fin 4,
      (∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) -
        (∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x) +
        (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d) +
        (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
        (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ) = 0 := by
    intro s
    let Es : Tensor04 1 := fun _ idx => if idx 0 = s then 1 else 0
    have hEs_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Es y γ) U :=
      fun _ => contDiffOn_const
    have hDEs_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Es y γ) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hEs_cd
    have hLEs_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 X 1 Es y γ) U :=
      contDiffOn_lieDeriv04 hU hX.smooth hEs_cd
    have hcomm1 : ∀ z ∈ U, ∀ u v : Fin 4,
        covDeriv04 g 1 (lieDeriv04 X 1 Es) z ![u, v] =
          lieDeriv04 X 2 (covDeriv04 g 1 Es) z ![u, v] := by
      intro z hz u v
      have hc := covDeriv04_lieDeriv04_comm hg (fun μ => (hX.smooth μ).of_le (by simp))
        (fun γ => (hEs_cd γ).of_le (by simp)) hz u ![v]
      simp_rw [hΓX_zero z hz] at hc
      have hcons : Fin.cons u ![v] = ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hcons] at hc; simp at hc; linarith
    have hcomm2 : ∀ u v : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![u, v, b] =
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![u, v, b] := by
      intro u v
      have hc2 := covDeriv04_lieDeriv04_comm hg (fun μ => (hX.smooth μ).of_le (by simp))
        (fun γ => (hDEs_cd γ).of_le (by simp)) hx u ![v, b]
      simp_rw [hΓX_zero x hx] at hc2
      have hcons2 : Fin.cons u ![v, b] = ![u, v, b] := by ext i; fin_cases i <;> rfl
      rw [hcons2] at hc2; simp at hc2
      have hD_congr : covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![u, v, b] =
          covDeriv04 g 2 (lieDeriv04 X 2 (covDeriv04 g 1 Es)) x ![u, v, b] := by
        rw [← hcons2, covDeriv04_cons, covDeriv04_cons]
        have hev : (fun y => covDeriv04 g 1 (lieDeriv04 X 1 Es) y ![v, b]) =ᶠ[nhds x]
            (fun y => lieDeriv04 X 2 (covDeriv04 g 1 Es) y ![v, b]) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact hcomm1 y hy v b
        rw [pderiv4_eq_of_eventuallyEq hev u]; congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
        congr 1
        have h2eq : ∀ γ : Fin 2 → Fin 4, γ = ![γ 0, γ 1] := by
          intro γ; ext i; fin_cases i <;> rfl
        rw [h2eq (Function.update ![v, b] j τ)]
        exact hcomm1 x hx _ _
      linarith
    have hric_Es : ∀ z ∈ U, ∀ p q r : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Es) z ![p, q, r] -
          covDeriv04 g 2 (covDeriv04 g 1 Es) z ![q, p, r] =
        -riemann4 g z s r p q := by
      intro z hz p q r
      have hr := covDeriv04_comm hg (fun γ => (hEs_cd γ).of_le (by simp)) hz p q ![r]
      have hc1 : Fin.cons p (Fin.cons q ![r]) = ![p, q, r] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons q (Fin.cons p ![r]) = ![q, p, r] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hupd : ∀ τ : Fin 4, Es z (Function.update ![r] 0 τ) = if τ = s then 1 else 0 := by
        intro τ; dsimp [Es]; simp
      simp_rw [Matrix.cons_val_zero, hupd] at hr
      simpa using hr
    have hric_LEs :
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![c, d, b] -
          covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![d, c, b] =
        -∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x := by
      have hr := covDeriv04_comm hg (fun γ => (hLEs_cd γ).of_le (by simp)) hx c d ![b]
      have hc1 : Fin.cons c (Fin.cons d ![b]) = ![c, d, b] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons d (Fin.cons c ![b]) = ![d, c, b] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hLEs_val : ∀ r : Fin 4,
          lieDeriv04 X 1 Es x (Function.update ![b] 0 r) = pderiv4 r (fun y => X y s) x := by
        intro r; unfold lieDeriv04 Es; rw [Fin.sum_univ_one]; simp [pderiv4_const]
      simp_rw [Matrix.cons_val_zero, hLEs_val] at hr
      exact hr
    have hsub_L :
        lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![c, d, b] -
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![d, c, b] =
        -((∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) +
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ) +
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d)) := by
      unfold lieDeriv04
      have hDD_diff : ∀ γ : Fin 3 → Fin 4,
          DifferentiableAt ℝ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y γ) x := fun γ =>
        (((contDiffOn_covDeriv04 hU hg.smooth hdet hDEs_cd γ).contDiffAt
          (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hp_sub : ∀ ρ : Fin 4,
          pderiv4 ρ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b]) x -
            pderiv4 ρ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) x =
          -pderiv4 ρ (fun y => riemann4 g y s b c d) x := by
        intro ρ
        rw [← pderiv4_sub (hDD_diff ![c, d, b]) (hDD_diff ![d, c, b]) ρ]
        have hev : (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b] -
            covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) =ᶠ[nhds x]
            (fun y => -riemann4 g y s b c d) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact hric_Es y hy c d b
        rw [pderiv4_eq_of_eventuallyEq hev ρ, pderiv4_neg ρ]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hu0a : ∀ ρ : Fin 4, Function.update ![c, d, b] 0 ρ = ![ρ, d, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu1a : ∀ ρ : Fin 4, Function.update ![c, d, b] 1 ρ = ![c, ρ, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu2a : ∀ ρ : Fin 4, Function.update ![c, d, b] 2 ρ = ![c, d, ρ] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu0b : ∀ ρ : Fin 4, Function.update ![d, c, b] 0 ρ = ![ρ, c, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu1b : ∀ ρ : Fin 4, Function.update ![d, c, b] 1 ρ = ![d, ρ, b] := by
        intro ρ; ext i; fin_cases i <;> simp
      have hu2b : ∀ ρ : Fin 4, Function.update ![d, c, b] 2 ρ = ![d, c, ρ] := by
        intro ρ; ext i; fin_cases i <;> simp
      dsimp
      simp_rw [hu0a, hu1a, hu2a, hu0b, hu1b, hu2b]
      have hcomb_p :
          (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![c, d, b]) x) -
          (∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => covDeriv04 g 2 (covDeriv04 g 1 Es) y ![d, c, b]) x) =
          -∑ σ : Fin 4, X x σ * pderiv4 σ (fun y => riemann4 g y s b c d) x := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ _ => by rw [← mul_sub, hp_sub σ, mul_neg]
      have hc_sum :
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![ρ, d, b]) -
          (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![d, ρ, b]) =
          -∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx ρ d b, mul_neg]
      have hd_sum :
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![c, ρ, b]) -
          (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![ρ, c, b]) =
          -∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx c ρ b, mul_neg]
      have hb_sum :
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![c, d, ρ]) -
          (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * covDeriv04 g 2 (covDeriv04 g 1 Es) x ![d, c, ρ]) =
          -∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_sub, hric_Es x hx c d ρ, mul_neg]
      linarith
    have heq :
        covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![c, d, b] -
          covDeriv04 g 2 (covDeriv04 g 1 (lieDeriv04 X 1 Es)) x ![d, c, b] =
        lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![c, d, b] -
          lieDeriv04 X 3 (covDeriv04 g 2 (covDeriv04 g 1 Es)) x ![d, c, b] := by
      rw [hcomm2 c d, hcomm2 d c]
    linarith
  unfold lieDeriv04 riemannTensor04
  conv_lhs => arg 2; rw [Fin.sum_univ_four]
  have hu0 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 0 ρ = ![ρ, b, c, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu1 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 1 ρ = ![a, ρ, c, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu2 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 2 ρ = ![a, b, ρ, d] := by
    intro ρ; ext i; fin_cases i <;> simp
  have hu3 : ∀ ρ : Fin 4, Function.update ![a, b, c, d] 3 ρ = ![a, b, c, ρ] := by
    intro ρ; ext i; fin_cases i <;> simp
  simp_rw [hu0, hu1, hu2, hu3]
  dsimp
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hr_diff : ∀ s : Fin 4, DifferentiableAt ℝ (fun y => riemann4 g y s b c d) x := fun s =>
    (((contDiffOn_riemann4 hU hg.smooth hdet s b c d).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hd_Rlow : ∀ ρ : Fin 4,
      pderiv4 ρ (fun y => riemannLow4 g y a b c d) x =
        ∑ s : Fin 4, (pderiv4 ρ (fun y => g y a s) x * riemann4 g x s b c d +
          g x a s * pderiv4 ρ (fun y => riemann4 g y s b c d) x) := by
    intro ρ; unfold riemannLow4
    rw [pderiv4_sum univ (fun s _ => (hg_diff a s).fun_mul (hr_diff s)) ρ]
    exact Finset.sum_congr rfl fun s _ => pderiv4_mul (hg_diff a s) (hr_diff s) ρ
  simp_rw [hd_Rlow]
  unfold riemannLow4
  have hk_sum : ∑ s : Fin 4, lieDerivMetric4 X g x a s * riemann4 g x s b c d = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hX.killing x hx a s, zero_mul]
  have hup_sum : ∑ s : Fin 4, g x a s *
      ((∑ ρ : Fin 4, X x ρ * pderiv4 ρ (fun y => riemann4 g y s b c d) x) -
        (∑ r : Fin 4, riemann4 g x r b c d * pderiv4 r (fun y => X y s) x) +
        (∑ ρ : Fin 4, pderiv4 b (fun y => X y ρ) x * riemann4 g x s ρ c d) +
        (∑ ρ : Fin 4, pderiv4 c (fun y => X y ρ) x * riemann4 g x s b ρ d) +
        (∑ ρ : Fin 4, pderiv4 d (fun y => X y ρ) x * riemann4 g x s b c ρ)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hR_up s, mul_zero]
  unfold lieDerivMetric4 at hk_sum
  have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
    simpa [Matrix.transpose_apply] using this
  simp only [Fin.sum_univ_four] at hk_sum hup_sum ⊢
  simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3] at hk_sum hup_sum ⊢
  linarith

/-- **Second Bianchi Identity** for the lowered Riemann tensor `R_{abcd}`:
`(D_e R)_{abcd} + (D_c R)_{abde} + (D_d R)_{abec} = 0`. -/
theorem riemannLow4_bianchi2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (e a b c d : Fin 4) :
    covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] +
    covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, e] +
    covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, c] = 0 := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  let U_vec : VecField4 := fun y r =>
    basisVec4 a r - ∑ m : Fin 4, (y m - x m) * christoffel4 g x r m a
  have hU_vec_x : ∀ r : Fin 4, U_vec x r = basisVec4 a r := by
    intro r; dsimp [U_vec]; simp
  have hU_vec_cd : ∀ r : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun y => U_vec y r) := by
    intro r; dsimp [U_vec]
    refine contDiff_const.sub (ContDiff.sum fun m _ => ?_)
    exact ((contDiff_coord4 m).sub contDiff_const).mul contDiff_const
  have hdU_vec_x : ∀ u r : Fin 4, pderiv4 u (fun y => U_vec y r) x = -christoffel4 g x r u a := by
    intro u r; dsimp [U_vec]
    have hdiff_m : ∀ m : Fin 4,
        DifferentiableAt ℝ (fun y : Vec4 => (y m - x m) * christoffel4 g x r m a) x :=
      fun m => ((differentiableAt_coord4 m x).fun_sub (differentiableAt_const _)).fun_mul
        (differentiableAt_const _)
    rw [pderiv4_sub (differentiableAt_const _) (DifferentiableAt.fun_sum fun m _ => hdiff_m m) u,
        pderiv4_const, zero_sub, pderiv4_sum univ (fun m _ => hdiff_m m) u]
    congr 1
    have hterm : ∀ m : Fin 4,
        pderiv4 u (fun y : Vec4 => (y m - x m) * christoffel4 g x r m a) x =
          (if m = u then 1 else 0) * christoffel4 g x r m a := by
      intro m
      rw [pderiv4_mul ((differentiableAt_coord4 m x).fun_sub (differentiableAt_const _))
            (differentiableAt_const _) u,
          pderiv4_sub (differentiableAt_coord4 m x) (differentiableAt_const _) u,
          pderiv4_coord u m, pderiv4_const, pderiv4_const, sub_zero, mul_zero, add_zero]
    simp_rw [hterm]; simp
  have hcovU_x : ∀ u r : Fin 4,
      pderiv4 u (fun y => U_vec y r) x + ∑ τ : Fin 4, christoffel4 g x r u τ * U_vec x τ = 0 := by
    intro u r; rw [hdU_vec_x u r]; simp_rw [hU_vec_x, basisVec4_apply]; simp
  let V : Tensor04 1 := fun y idx => ∑ r : Fin 4, g y (idx 0) r * U_vec y r
  have hV_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V y γ) U := by
    intro γ; dsimp [V]
    exact ContDiffOn.sum fun r _ => (hg.smooth (γ 0) r).mul (hU_vec_cd r).contDiffOn
  have hDV_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 V y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hV_cd
  have hDV_x : ∀ idx : Fin 2 → Fin 4, covDeriv04 g 1 V x idx = 0 := by
    intro idx
    have hcons : idx = Fin.cons (idx 0) ![idx 1] := by ext i; fin_cases i <;> rfl
    rw [hcons, covDeriv04_cons, Fin.sum_univ_one]
    have hg_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => g y (idx 1) r) x := fun r =>
      (((hg.smooth (idx 1) r).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hU_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => U_vec y r) x := fun r =>
      ((hU_vec_cd r).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hdV : pderiv4 (idx 0) (fun y => V y ![idx 1]) x =
        ∑ r : Fin 4, (pderiv4 (idx 0) (fun y => g y (idx 1) r) x * U_vec x r +
          g x (idx 1) r * pderiv4 (idx 0) (fun y => U_vec y r) x) := by
      dsimp [V]
      rw [pderiv4_sum univ (fun r _ => (hg_diff r).fun_mul (hU_diff r)) (idx 0)]
      exact Finset.sum_congr rfl fun r _ => pderiv4_mul (hg_diff r) (hU_diff r) (idx 0)
    rw [hdV]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx (idx 0) (idx 1), Matrix.cons_val_zero]
    have hupd : ∀ τ : Fin 4, V x (Function.update ![idx 1] 0 τ) = ∑ r : Fin 4, g x τ r * U_vec x r := by
      intro τ; dsimp [V]; simp
    simp_rw [hupd]
    have hsum_cu : ∑ r : Fin 4, g x (idx 1) r *
        (pderiv4 (idx 0) (fun y => U_vec y r) x +
          ∑ τ : Fin 4, christoffel4 g x r (idx 0) τ * U_vec x τ) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hcovU_x (idx 0) r, mul_zero]
    simp only [Fin.sum_univ_four] at hsum_cu ⊢; linarith
  have hD_comm : ∀ u p q : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, p, q, b] -
        covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, q, p, b] =
      -covDeriv04 g 4 (riemannTensor04 g) x ![u, a, b, p, q] := by
    intro u p q
    have hric_V : ∀ y ∈ U, ∀ m n k : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 V) y ![m, n, k] -
          covDeriv04 g 2 (covDeriv04 g 1 V) y ![n, m, k] =
        -∑ r : Fin 4, riemannLow4 g y r k m n * U_vec y r := by
      intro y hy m n k
      have hr := covDeriv04_comm hg (fun γ => (hV_cd γ).of_le (by simp)) hy m n ![k]
      have hc1 : Fin.cons m (Fin.cons n ![k]) = ![m, n, k] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons n (Fin.cons m ![k]) = ![n, m, k] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hupd : ∀ τ : Fin 4, V y (Function.update ![k] 0 τ) = ∑ r : Fin 4, g y τ r * U_vec y r := by
        intro τ; dsimp [V]; simp
      simp_rw [Matrix.cons_val_zero, hupd] at hr
      rw [hr]; unfold riemannLow4
      have hgy : ∀ s r : Fin 4, g y s r = g y r s := fun s r => by
        have := congr_fun (congr_fun (hg.lorentzian y hy).symm r) s
        simpa [Matrix.transpose_apply] using this
      simp only [Fin.sum_univ_four]
      simp_rw [hgy 0 1, hgy 0 2, hgy 0 3, hgy 1 2, hgy 1 3, hgy 2 3]; ring
    have hc1 : (![u, p, q, b] : Fin 4 → Fin 4) = Fin.cons u ![p, q, b] := by
      ext i; fin_cases i <;> rfl
    have hc2 : (![u, q, p, b] : Fin 4 → Fin 4) = Fin.cons u ![q, p, b] := by
      ext i; fin_cases i <;> rfl
    have hcR : (![u, a, b, p, q] : Fin 5 → Fin 4) = Fin.cons u ![a, b, p, q] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, hcR, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hDD_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b]) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hDV_cd ![p, q, b]
    have hDD_cd' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) U :=
      contDiffOn_covDeriv04 hU hg.smooth hdet hDV_cd ![q, p, b]
    have hd_sub :
        pderiv4 u (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b]) x -
          pderiv4 u (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) x =
        -pderiv4 u (fun y => riemannLow4 g y a b p q) x +
          ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a := by
      rw [← pderiv4_sub
        (((hDD_cd.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
        (((hDD_cd'.contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero) u]
      have hev : (fun y => covDeriv04 g 2 (covDeriv04 g 1 V) y ![p, q, b] -
          covDeriv04 g 2 (covDeriv04 g 1 V) y ![q, p, b]) =ᶠ[nhds x]
          (fun y => -∑ r : Fin 4, riemannLow4 g y r b p q * U_vec y r) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hric_V y hy p q b
      have hR_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y r b p q) x :=
        fun r => (((contDiffOn_riemannLow4 hU hg.smooth hdet r b p q).contDiffAt
          (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hU_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => U_vec y r) x :=
        fun r => ((hU_vec_cd r).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_neg u,
          pderiv4_sum univ (fun r _ => (hR_diff r).fun_mul (hU_diff r)) u]
      have hexp : ∑ r : Fin 4, pderiv4 u (fun y => riemannLow4 g y r b p q * U_vec y r) x =
          pderiv4 u (fun y => riemannLow4 g y a b p q) x -
            ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a := by
        have hs : ∀ r : Fin 4, pderiv4 u (fun y => riemannLow4 g y r b p q * U_vec y r) x =
            pderiv4 u (fun y => riemannLow4 g y r b p q) x * basisVec4 a r +
              riemannLow4 g x r b p q * (-christoffel4 g x r u a) := by
          intro r
          rw [pderiv4_mul (hR_diff r) (hU_diff r) u, hU_vec_x r, hdU_vec_x u r]
        simp_rw [hs, Finset.sum_add_distrib, basisVec4_apply]; simp; ring
      rw [hexp]; ring
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    conv_rhs => rw [Fin.sum_univ_four]
    have hu3_0 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 0 τ = ![τ, n, b] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu3_1 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 1 τ = ![m, τ, b] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu3_2 : ∀ (m n : Fin 4) (τ : Fin 4), Function.update ![m, n, b] 2 τ = ![m, n, τ] := by
      intro m n τ; ext i; fin_cases i <;> simp
    have hu4_0 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 0 τ = ![τ, b, p, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_1 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 1 τ = ![a, τ, p, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_2 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 2 τ = ![a, b, τ, q] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu4_3 : ∀ τ : Fin 4, Function.update ![a, b, p, q] 3 τ = ![a, b, p, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    have hr4 : ∀ (z : Vec4) (m1 m2 m3 m4 : Fin 4), riemannTensor04 g z ![m1, m2, m3, m4] = riemannLow4 g z m1 m2 m3 m4 := fun _ _ _ _ _ => rfl
    simp_rw [hu3_0, hu3_1, hu3_2, hu4_0, hu4_1, hu4_2, hu4_3, hr4]
    dsimp
    have hric_x : ∀ m n k : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 V) x ![m, n, k] -
          covDeriv04 g 2 (covDeriv04 g 1 V) x ![n, m, k] =
        -riemannLow4 g x a k m n := by
      intro m n k; rw [hric_V x hx m n k]; simp_rw [hU_vec_x, basisVec4_apply]; simp
    have hs_p :
        (∑ τ : Fin 4, christoffel4 g x τ u p * covDeriv04 g 2 (covDeriv04 g 1 V) x ![τ, q, b]) -
        (∑ τ : Fin 4, christoffel4 g x τ u p * covDeriv04 g 2 (covDeriv04 g 1 V) x ![q, τ, b]) =
        -∑ τ : Fin 4, christoffel4 g x τ u p * riemannLow4 g x a b τ q := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x τ q b, mul_neg]
    have hs_q :
        (∑ τ : Fin 4, christoffel4 g x τ u q * covDeriv04 g 2 (covDeriv04 g 1 V) x ![p, τ, b]) -
        (∑ τ : Fin 4, christoffel4 g x τ u q * covDeriv04 g 2 (covDeriv04 g 1 V) x ![τ, p, b]) =
        -∑ τ : Fin 4, christoffel4 g x τ u q * riemannLow4 g x a b p τ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x p τ b, mul_neg]
    have hs_b :
        (∑ τ : Fin 4, christoffel4 g x τ u b * covDeriv04 g 2 (covDeriv04 g 1 V) x ![p, q, τ]) -
        (∑ τ : Fin 4, christoffel4 g x τ u b * covDeriv04 g 2 (covDeriv04 g 1 V) x ![q, p, τ]) =
        -∑ τ : Fin 4, christoffel4 g x τ u b * riemannLow4 g x a τ p q := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ => by rw [← mul_sub, hric_x p q τ, mul_neg]
    have hs_a :
        ∑ r : Fin 4, riemannLow4 g x r b p q * christoffel4 g x r u a =
          ∑ τ : Fin 4, christoffel4 g x τ u a * riemannLow4 g x τ b p q :=
      Finset.sum_congr rfl fun τ _ => mul_comm _ _
    linarith
  have hcomm_DV_zero : ∀ u v w : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![u, v, w, b] -
        covDeriv04 g 3 (covDeriv04 g 2 (covDeriv04 g 1 V)) x ![v, u, w, b] = 0 := by
    intro u v w
    have hr := covDeriv04_comm hg (fun γ => (hDV_cd γ).of_le (by simp)) hx u v ![w, b]
    have hc1 : Fin.cons u (Fin.cons v ![w, b]) = ![u, v, w, b] := by ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons v (Fin.cons u ![w, b]) = ![v, u, w, b] := by ext i; fin_cases i <;> rfl
    rw [hc1, hc2] at hr; simp_rw [hDV_x] at hr; simpa using hr
  have h1 := hD_comm e c d
  have h2 := hD_comm c d e
  have h3 := hD_comm d e c
  have hz1 := hcomm_DV_zero e c d
  have hz2 := hcomm_DV_zero c d e
  have hz3 := hcomm_DV_zero d e c
  linarith

/-- Metric-compatibility of the inverse metric `g⁻¹`:
`∂_u g^{ab} = - ∑_τ (Γ^a_{uτ} g^{τb} + Γ^b_{uτ} g^{aτ})`. -/
lemma pderiv4_inv_metric_eq_christoffel_sum {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    pderiv4 u (fun z => (g z)⁻¹ a b) x =
      -∑ τ : Fin 4, (christoffel4 g x a u τ * (g x)⁻¹ τ b + christoffel4 g x b u τ * (g x)⁻¹ a τ) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  rw [pderiv4_matrix_inv_entry4 hu hg_diff u a b]
  simp_rw [pderiv4_metric_eq_christoffel_sum hg hx u]
  have hGinv_left : ∀ τ : Fin 4,
      (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) = if a = τ then 1 else 0 := by
    intro τ
    have hgs : ∀ r s : Fin 4, g x r s = g x s r := fun r s => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm s) r
      simpa [Matrix.transpose_apply] using this
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) a) τ
    rw [Matrix.mul_apply, Matrix.one_apply] at hm
    rw [← hm]
    exact Finset.sum_congr rfl fun p _ => by rw [hgs τ p]
  have hGinv_right : ∀ τ : Fin 4,
      (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b) = if τ = b then 1 else 0 := by
    intro τ
    have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) τ) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hexp1 :
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ a p *
        (∑ τ : Fin 4, (christoffel4 g x τ u p * g x τ q + christoffel4 g x τ u q * g x p τ)) *
        (g x)⁻¹ q b) =
      (∑ p : Fin 4, ∑ τ : Fin 4, (g x)⁻¹ a p * christoffel4 g x τ u p *
        (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b)) +
      (∑ q : Fin 4, ∑ τ : Fin 4, (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) *
        christoffel4 g x τ u q * (g x)⁻¹ q b) := by
    trans (∑ p : Fin 4, ∑ q : Fin 4, ∑ τ : Fin 4,
      ((g x)⁻¹ a p * christoffel4 g x τ u p * (g x τ q * (g x)⁻¹ q b) +
       ((g x)⁻¹ a p * g x p τ) * christoffel4 g x τ u q * (g x)⁻¹ q b))
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => by ring
    · have hgs : ∀ r s : Fin 4, g x r s = g x s r := fun r s => by
        have := congr_fun (congr_fun (hg.lorentzian x hx).symm s) r
        simpa [Matrix.transpose_apply] using this
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [hgs p τ]
  rw [hexp1]
  have hL1 : (∑ p : Fin 4, ∑ τ : Fin 4,
      (g x)⁻¹ a p * christoffel4 g x τ u p * (∑ q : Fin 4, g x τ q * (g x)⁻¹ q b)) =
      ∑ τ : Fin 4, christoffel4 g x b u τ * (g x)⁻¹ a τ := by
    simp_rw [hGinv_right]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  have hL2 : (∑ q : Fin 4, ∑ τ : Fin 4,
      (∑ p : Fin 4, (g x)⁻¹ a p * g x τ p) * christoffel4 g x τ u q * (g x)⁻¹ q b) =
      ∑ τ : Fin 4, christoffel4 g x a u τ * (g x)⁻¹ τ b := by
    simp_rw [hGinv_left]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => add_comm _ _

/-- Metric compatibility of covariant differentiation with `g^{ea}` contraction on any two distinct
slots `(j₁, j₂)` of a `C¹` `(0, k)` tensor `T`: if the `(j₁, j₂)`-trace vanishes identically on `U`,
then the `(j₁, j₂)`-trace of `D_w T` also vanishes at every `x ∈ U`. -/
private lemma covDeriv04_trace_zero_of_trace_zero
    {g : Sym2Field4} {U : Set Vec4} {k : ℕ} {T : Tensor04 k}
    (hg : IsSmoothLorentzianMetric4 g U)
    (hT : ∀ α : Fin k → Fin 4, ContDiffOn ℝ 1 (fun y => T y α) U)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂)
    (htrace : ∀ y ∈ U, ∀ β : Fin k → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update β j₁ e) j₂ a) = 0)
    {x : Vec4} (hx : x ∈ U) (w : Fin 4) (α : Fin k → Fin 4) :
    ∑ e : Fin 4, ∑ a : Fin 4,
      (g x)⁻¹ e a *
        covDeriv04 g k T x (Fin.cons w (Function.update (Function.update α j₁ e) j₂ a)) = 0 := by
  have hU := hg.open_domain
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hgi_diff : ∀ e a : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ e a) x :=
    fun e a => differentiableAt_matrix_inv_entry4 hg_diff hu e a
  have hT_diff : ∀ γ : Fin k → Fin 4, DifferentiableAt ℝ (fun z => T z γ) x :=
    fun γ => ((hT γ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd_zero :
      pderiv4 w (fun y => ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) x = 0 := by
    have hev : (fun y => ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) =ᶠ[nhds x]
        fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact htrace y hy α
    rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_const]
  rw [pderiv4_sum univ (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      (hgi_diff e a).fun_mul (hT_diff _)) w] at hd_zero
  have hexp_d :
      (∑ e : Fin 4, pderiv4 w (fun y => ∑ a : Fin 4,
        (g y)⁻¹ e a * T y (Function.update (Function.update α j₁ e) j₂ a)) x) =
      (∑ e : Fin 4, ∑ a : Fin 4,
        pderiv4 w (fun y => (g y)⁻¹ e a) x *
          T x (Function.update (Function.update α j₁ e) j₂ a)) +
      (∑ e : Fin 4, ∑ a : Fin 4,
        (g x)⁻¹ e a *
          pderiv4 w (fun y => T y (Function.update (Function.update α j₁ e) j₂ a)) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pderiv4_sum univ (fun a _ => (hgi_diff e a).fun_mul (hT_diff _)) w,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => pderiv4_mul (hgi_diff e a) (hT_diff _) w
  rw [hexp_d] at hd_zero
  simp_rw [pderiv4_inv_metric_eq_christoffel_sum hg hx w] at hd_zero
  simp_rw [covDeriv04_cons, mul_sub, Finset.sum_sub_distrib]
  -- Show the Christoffel sum over `j : Fin k` equals the `-∂_w g^{ea}` sum (slots `j = j₁, j₂` match, `j ∉ {j₁, j₂}` vanish by `htrace`)
  have hconn_eq :
      (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
        ∑ j : Fin k, ∑ τ : Fin 4,
          christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
            T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
      ∑ e : Fin 4, ∑ a : Fin 4,
        (∑ τ : Fin 4, (christoffel4 g x e w τ * (g x)⁻¹ τ a +
          christoffel4 g x a w τ * (g x)⁻¹ e τ)) *
          T x (Function.update (Function.update α j₁ e) j₂ a) := by
    have hpull2 :
        (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
          ∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
        ∑ j : Fin k, ∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ) := by
      trans (∑ e : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4, ∑ a : Fin 4,
        (g x)⁻¹ e a *
          christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
            T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ))
      · refine Finset.sum_congr rfl fun e _ => ?_
        trans (∑ a : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hpull2]
    have hj_term : ∀ j : Fin k,
        (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ e a *
            christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
              T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
        (if j = j₁ then
          ∑ e : Fin 4, ∑ a : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x e w τ * (g x)⁻¹ τ a *
              T x (Function.update (Function.update α j₁ e) j₂ a) else 0) +
        (if j = j₂ then
          ∑ e : Fin 4, ∑ a : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x a w τ * (g x)⁻¹ e τ *
              T x (Function.update (Function.update α j₁ e) j₂ a) else 0) := by
      intro j
      by_cases h1 : j = j₁
      · subst h1
        simp only [↓reduceIte, hj, add_zero]
        have hupd1 : ∀ e a τ : Fin 4,
            Function.update (Function.update α j e) j₂ a j = e ∧
            Function.update (Function.update (Function.update α j e) j₂ a) j τ =
              Function.update (Function.update α j τ) j₂ a := by
          intro e a τ
          refine ⟨by rw [Function.update_of_ne hj, Function.update_self], ?_⟩
          ext m
          by_cases hm2 : m = j₂
          · subst hm2; simp [Ne.symm hj]
          · by_cases hm1 : m = j
            · subst hm1; simp [hm2]
            · simp [hm1, hm2]
        have hrew1 :
            (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
              (g x)⁻¹ e a *
                christoffel4 g x τ w (Function.update (Function.update α j e) j₂ a j) *
                  T x (Function.update (Function.update (Function.update α j e) j₂ a) j τ)) =
            ∑ e : Fin 4, ∑ τ : Fin 4, ∑ a : Fin 4,
              christoffel4 g x e w τ * (g x)⁻¹ τ a *
                T x (Function.update (Function.update α j e) j₂ a) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun a _ => by
              rw [(hupd1 τ a e).1, (hupd1 τ a e).2]; ring
        rw [hrew1]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      · by_cases h2 : j = j₂
        · subst h2
          simp only [h1, ↓reduceIte, zero_add]
          have hupd2 : ∀ e a τ : Fin 4,
              Function.update (Function.update α j₁ e) j a j = a ∧
              Function.update (Function.update (Function.update α j₁ e) j a) j τ =
                Function.update (Function.update α j₁ e) j τ := by
            intro e a τ
            exact ⟨by simp, by simp⟩
          have hrew2 :
              (∑ τ : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a *
                  christoffel4 g x τ w (Function.update (Function.update α j₁ e) j a j) *
                    T x (Function.update (Function.update (Function.update α j₁ e) j a) j τ)) =
              ∑ a : Fin 4, ∑ e : Fin 4, ∑ τ : Fin 4,
                christoffel4 g x a w τ * (g x)⁻¹ e τ *
                  T x (Function.update (Function.update α j₁ e) j a) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
              Finset.sum_congr rfl fun τ _ => by
                rw [(hupd2 e τ a).1, (hupd2 e τ a).2]; ring
          rw [hrew2, Finset.sum_comm]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hupd3 : ∀ e a : Fin 4,
              Function.update (Function.update α j₁ e) j₂ a j = α j ∧
              Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ =
                Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a := by
            intro e a
            refine ⟨by rw [Function.update_of_ne h2, Function.update_of_ne h1], ?_⟩
            ext m
            by_cases hmj : m = j
            · subst hmj; simp [h1, h2]
            · by_cases hm2 : m = j₂
              · subst hm2; simp [hmj]
              · by_cases hm1 : m = j₁
                · subst hm1; simp [hmj, hm2]
                · simp [hmj, hm2, hm1]
          have hrew3 :
              (∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a *
                  christoffel4 g x τ w (Function.update (Function.update α j₁ e) j₂ a j) *
                    T x (Function.update (Function.update (Function.update α j₁ e) j₂ a) j τ)) =
              ∑ e : Fin 4, ∑ a : Fin 4,
                (g x)⁻¹ e a * christoffel4 g x τ w (α j) *
                  T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a) :=
            Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by
              rw [(hupd3 e a).1, (hupd3 e a).2]
          rw [hrew3]
          have hpull_c :
              (∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a * christoffel4 g x τ w (α j) *
                T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a)) =
              christoffel4 g x τ w (α j) *
                ∑ e : Fin 4, ∑ a : Fin 4, (g x)⁻¹ e a *
                  T x (Function.update (Function.update (Function.update α j τ) j₁ e) j₂ a) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
          rw [hpull_c, htrace x hx (Function.update α j τ), mul_zero]
    simp_rw [hj_term, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [← Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  rw [hconn_eq]
  simp_rw [neg_mul, Finset.sum_neg_distrib] at hd_zero
  linarith

/-- Vanishing divergence `D^a R_{abcd} = 0` of the Riemann curvature tensor on any 4D Einstein
pure-vacuum spacetime (`Ric(g) = 0`). -/
theorem vacuum_div_riemannLow4_zero
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    {x : Vec4} (hx : x ∈ U) (b c d : Fin 4) :
    ∑ e : Fin 4, ∑ a : Fin 4,
      (g x)⁻¹ e a * covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] = 0 := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd1 : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ 1 (fun y => riemannTensor04 g y γ) U :=
    fun γ => (contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)).of_le (by simp)
  -- Helper: `(2, 0)`-trace of `R` is `Ric = 0` on `U`
  have htrace_20 : ∀ y ∈ U, ∀ β : Fin 4 → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * riemannTensor04 g y (Function.update (Function.update β 2 e) 0 a) = 0 := by
    intro y hy β
    have hu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (hdet y hy)
    have hGinv : ∀ s e : Fin 4,
        (∑ a : Fin 4, (g y)⁻¹ e a * g y a s) = if e = s then 1 else 0 := by
      intro s e
      have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g y) hu) e) s
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    have hupd : ∀ e a : Fin 4,
        riemannTensor04 g y (Function.update (Function.update β 2 e) 0 a) =
          riemannLow4 g y a (β 1) e (β 3) := by
      intro e a; unfold riemannTensor04; simp
    simp_rw [hupd]
    unfold riemannLow4
    have hrew :
        (∑ e : Fin 4, ∑ a : Fin 4, (g y)⁻¹ e a *
          ∑ σ : Fin 4, g y a σ * riemann4 g y σ (β 1) e (β 3)) =
        ∑ e : Fin 4, ∑ σ : Fin 4,
          (∑ a : Fin 4, (g y)⁻¹ e a * g y a σ) * riemann4 g y σ (β 1) e (β 3) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]; simp_rw [hGinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hg_vac.ricci_zero y hy (β 1) (β 3)
  -- Helper: `(3, 0)`-trace of `R` is `-Ric = 0` on `U`
  have htrace_30 : ∀ y ∈ U, ∀ β : Fin 4 → Fin 4,
      ∑ e : Fin 4, ∑ a : Fin 4,
        (g y)⁻¹ e a * riemannTensor04 g y (Function.update (Function.update β 3 e) 0 a) = 0 := by
    intro y hy β
    have h30_eq : ∀ e a : Fin 4,
        riemannTensor04 g y (Function.update (Function.update β 3 e) 0 a) =
          -riemannTensor04 g y (Function.update (Function.update ![0, β 1, 0, β 2] 2 e) 0 a) := by
      intro e a
      unfold riemannTensor04
      have hL : Function.update (Function.update β 3 e) 0 a = ![a, β 1, β 2, e] := by
        ext i; fin_cases i <;> simp
      have hR : Function.update (Function.update ![0, β 1, 0, β 2] 2 e) 0 a = ![a, β 1, e, β 2] := by
        ext i; fin_cases i <;> simp
      rw [hL, hR]
      exact riemannLow4_skew34 g y a (β 1) e (β 2)
    simp_rw [h30_eq, mul_neg, Finset.sum_neg_distrib]
    rw [htrace_20 y hy ![0, β 1, 0, β 2], neg_zero]
  -- Contract 2nd Bianchi `(D_e R)_{abcd} + (D_c R)_{abde} + (D_d R)_{abec} = 0` with `g^{ea}`
  have hB2 : ∀ e a : Fin 4,
      covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, d] =
        -covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, e] -
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, c] := by
    intro e a
    have h := riemannLow4_bianchi2 hg hx e a b c d
    linarith
  simp_rw [hB2, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have ht1 := covDeriv04_trace_zero_of_trace_zero hg hR_cd1 (by decide : (3 : Fin 4) ≠ 0)
    htrace_30 hx c ![0, b, d, 0]
  have ht2 := covDeriv04_trace_zero_of_trace_zero hg hR_cd1 (by decide : (2 : Fin 4) ≠ 0)
    htrace_20 hx d ![0, b, 0, c]
  have h1_eq : ∀ e a : Fin 4,
      Fin.cons c (Function.update (Function.update ![0, b, d, 0] 3 e) 0 a) = ![c, a, b, d, e] := by
    intro e a; ext i; fin_cases i <;> simp
  have h2_eq : ∀ e a : Fin 4,
      Fin.cons d (Function.update (Function.update ![0, b, 0, c] 2 e) 0 a) = ![d, a, b, e, c] := by
    intro e a; ext i; fin_cases i <;> simp
  simp_rw [h1_eq] at ht1
  simp_rw [h2_eq] at ht2
  rw [ht1, ht2]; ring

/-- Covariant wave equation `g^{fe} (D_f D_e R)_{abcd} = Q(R, R)_{abcd}` for the lowered Riemann
curvature tensor on any 4D Einstein pure-vacuum spacetime (`IK 2013` eq. `(2.19)`). -/
theorem vacuum_wave_riemannLow4
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    {x : Vec4} (hx : x ∈ U) (a b c d : Fin 4) :
    ∑ f : Fin 4, ∑ e : Fin 4,
      (g x)⁻¹ f e * covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, e, a, b, c, d] =
    ∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
      (∑ τ : Fin 4,
        (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
         riemann4 g x τ b f c * riemannLow4 g x a τ d e +
         riemann4 g x τ d f c * riemannLow4 g x a b τ e +
         riemann4 g x τ e f c * riemannLow4 g x a b d τ +
         riemann4 g x τ a f d * riemannLow4 g x τ b e c +
         riemann4 g x τ b f d * riemannLow4 g x a τ e c +
         riemann4 g x τ e f d * riemannLow4 g x a b τ c +
         riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y γ) U :=
    fun γ => contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)
  have hDR_cd : ∀ γ : Fin 5 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 4 (riemannTensor04 g) y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hR_cd
  -- Divergence of `R` on the 4th slot (`(D^e R)_{u v w e} = 0`) from `pair_symm` + `skew12` + `vacuum_div_riemannLow4_zero`
  have hdiv_slot4 : ∀ y ∈ U, ∀ β : Fin 5 → Fin 4,
      ∑ f : Fin 4, ∑ e : Fin 4,
        (g y)⁻¹ f e *
          covDeriv04 g 4 (riemannTensor04 g) y
            (Function.update (Function.update β 0 f) 4 e) = 0 := by
    intro y hy β
    -- Show `(D_f R)_{p q r e} = - (D_f R)_{e r p q}` on `U`
    have hDR_sym : ∀ f e : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update β 0 f) 4 e) =
        -covDeriv04 g 4 (riemannTensor04 g) y ![f, e, β 3, β 1, β 2] := by
      intro f e
      have hL : Function.update (Function.update β 0 f) 4 e = Fin.cons f ![β 1, β 2, β 3, e] := by
        ext i; fin_cases i <;> simp
      have hR : (![f, e, β 3, β 1, β 2] : Fin 5 → Fin 4) = Fin.cons f ![e, β 3, β 1, β 2] := by
        ext i; fin_cases i <;> rfl
      rw [hL, hR, covDeriv04_cons, covDeriv04_cons]
      have hsym_pt : ∀ z ∈ U, ∀ p q r s : Fin 4,
          riemannLow4 g z p q r s = -riemannLow4 g z s r p q := by
        intro z hz p q r s
        have hp := riemannLow4_pair_symm hg hz p q r s
        have hs := riemannLow4_skew12 hg hz s r p q
        linarith
      have hev : (fun z => riemannTensor04 g z ![β 1, β 2, β 3, e]) =ᶠ[nhds y]
          (fun z => -riemannTensor04 g z ![e, β 3, β 1, β 2]) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact hsym_pt z hz (β 1) (β 2) (β 3) e
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_neg f, Fin.sum_univ_four, Fin.sum_univ_four]
      have hu0 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 0 τ = ![τ, q, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 1 τ = ![p, τ, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu2 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 2 τ = ![p, q, τ, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu3 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 3 τ = ![p, q, r, τ] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      simp only [Fin.sum_univ_four]
      dsimp
      have hr4 : ∀ z (p q r t : Fin 4), riemannTensor04 g z ![p, q, r, t] = riemannLow4 g z p q r t := fun _ _ _ _ _ => rfl
      simp_rw [hu0, hu1, hu2, hu3, hr4]
      have hs0 : ∀ τ : Fin 4, riemannLow4 g y τ (β 2) (β 3) e = -riemannLow4 g y e (β 3) τ (β 2) :=
        fun τ => hsym_pt y hy τ (β 2) (β 3) e
      have hs1 : ∀ τ : Fin 4, riemannLow4 g y (β 1) τ (β 3) e = -riemannLow4 g y e (β 3) (β 1) τ :=
        fun τ => hsym_pt y hy (β 1) τ (β 3) e
      have hs2 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) τ e = -riemannLow4 g y e τ (β 1) (β 2) :=
        fun τ => hsym_pt y hy (β 1) (β 2) τ e
      have hs3 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) (β 3) τ = -riemannLow4 g y τ (β 3) (β 1) (β 2) :=
        fun τ => hsym_pt y hy (β 1) (β 2) (β 3) τ
      simp_rw [hs0, hs1, hs2, hs3]
      ring
    simp_rw [hDR_sym, mul_neg, Finset.sum_neg_distrib]
    rw [vacuum_div_riemannLow4_zero hg_vac hy (β 3) (β 1) (β 2), neg_zero]
  -- Divergence of `R` on the 3rd slot (`(D^e R)_{u v e w} = 0`) from `skew34`
  have hdiv_slot3 : ∀ y ∈ U, ∀ β : Fin 5 → Fin 4,
      ∑ f : Fin 4, ∑ e : Fin 4,
        (g y)⁻¹ f e *
          covDeriv04 g 4 (riemannTensor04 g) y
            (Function.update (Function.update β 0 f) 3 e) = 0 := by
    intro y hy β
    have hDR_34 : ∀ f e : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update β 0 f) 3 e) =
        -covDeriv04 g 4 (riemannTensor04 g) y
          (Function.update (Function.update ![0, β 1, β 2, β 4, 0] 0 f) 4 e) := by
      intro f e
      have hL : Function.update (Function.update β 0 f) 3 e = Fin.cons f ![β 1, β 2, e, β 4] := by
        ext i; fin_cases i <;> simp
      have hR : Function.update (Function.update ![0, β 1, β 2, β 4, 0] 0 f) 4 e =
          Fin.cons f ![β 1, β 2, β 4, e] := by
        ext i; fin_cases i <;> simp
      rw [hL, hR, covDeriv04_cons, covDeriv04_cons]
      have hev : (fun z => riemannTensor04 g z ![β 1, β 2, e, β 4]) =ᶠ[nhds y]
          (fun z => -riemannTensor04 g z ![β 1, β 2, β 4, e]) := by
        filter_upwards [hU.mem_nhds hy] with z _
        exact riemannLow4_skew34 g z (β 1) (β 2) (β 4) e
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_neg f, Fin.sum_univ_four, Fin.sum_univ_four]
      have hu0 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 0 τ = ![τ, q, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 1 τ = ![p, τ, r, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu2 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 2 τ = ![p, q, τ, s] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      have hu3 : ∀ (p q r s τ : Fin 4), Function.update ![p, q, r, s] 3 τ = ![p, q, r, τ] := by
        intro p q r s τ; ext i; fin_cases i <;> simp
      simp only [Fin.sum_univ_four]
      dsimp
      have hr4 : ∀ z (p q r t : Fin 4), riemannTensor04 g z ![p, q, r, t] = riemannLow4 g z p q r t := fun _ _ _ _ _ => rfl
      simp_rw [hu0, hu1, hu2, hu3, hr4]
      have hs0 : ∀ τ : Fin 4, riemannLow4 g y τ (β 2) e (β 4) = -riemannLow4 g y τ (β 2) (β 4) e :=
        fun τ => riemannLow4_skew34 g y τ (β 2) (β 4) e
      have hs1 : ∀ τ : Fin 4, riemannLow4 g y (β 1) τ e (β 4) = -riemannLow4 g y (β 1) τ (β 4) e :=
        fun τ => riemannLow4_skew34 g y (β 1) τ (β 4) e
      have hs2 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) τ (β 4) = -riemannLow4 g y (β 1) (β 2) (β 4) τ :=
        fun τ => riemannLow4_skew34 g y (β 1) (β 2) (β 4) τ
      have hs3 : ∀ τ : Fin 4, riemannLow4 g y (β 1) (β 2) e τ = -riemannLow4 g y (β 1) (β 2) τ e :=
        fun τ => riemannLow4_skew34 g y (β 1) (β 2) τ e
      simp_rw [hs0, hs1, hs2, hs3]
      ring
    simp_rw [hDR_34, mul_neg, Finset.sum_neg_distrib]
    rw [hdiv_slot4 y hy ![0, β 1, β 2, β 4, 0], neg_zero]
  -- Apply `D_f` to 2nd Bianchi `(D_e R)_{abcd} = - (D_c R)_{abde} - (D_d R)_{abec}` at `x`
  have hDD_B2 : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, e, a, b, c, d] =
        -covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, c, a, b, d, e] -
         covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, d, a, b, e, c] := by
    intro f e
    have hc1 : (![f, e, a, b, c, d] : Fin 6 → Fin 4) = Fin.cons f ![e, a, b, c, d] := by
      ext i; fin_cases i <;> rfl
    have hc2 : (![f, c, a, b, d, e] : Fin 6 → Fin 4) = Fin.cons f ![c, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    have hc3 : (![f, d, a, b, e, c] : Fin 6 → Fin 4) = Fin.cons f ![d, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, hc3, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hd_b2 :
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d]) x +
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e]) x +
        pderiv4 f (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) x = 0 := by
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d]) x :=
        (((hDR_cd ![e, a, b, c, d]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e]) x :=
        (((hDR_cd ![c, a, b, d, e]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd3 : DifferentiableAt ℝ (fun y => covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) x :=
        (((hDR_cd ![d, a, b, e, c]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [← pderiv4_add hd1 hd2 f, ← pderiv4_add (hd1.fun_add hd2) hd3 f]
      have hev : (fun y =>
          covDeriv04 g 4 (riemannTensor04 g) y ![e, a, b, c, d] +
          covDeriv04 g 4 (riemannTensor04 g) y ![c, a, b, d, e] +
          covDeriv04 g 4 (riemannTensor04 g) y ![d, a, b, e, c]) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact riemannLow4_bianchi2 hg hy e a b c d
      rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_const]
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    have hu0 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 0 τ = ![τ, q, r, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 1 τ = ![p, τ, r, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu2 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 2 τ = ![p, q, τ, s, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu3 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 3 τ = ![p, q, r, τ, t] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hu4 : ∀ (p q r s t τ : Fin 4), Function.update ![p, q, r, s, t] 4 τ = ![p, q, r, s, τ] := by
      intro p q r s t τ; ext i; fin_cases i <;> simp
    have hidx0 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 0 = p := fun _ _ _ _ _ => rfl
    have hidx1 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 1 = q := fun _ _ _ _ _ => rfl
    have hidx2 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 2 = r := fun _ _ _ _ _ => rfl
    have hidx3 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 3 = s := fun _ _ _ _ _ => rfl
    have hidx4 : ∀ p q r s t : Fin 4, (![p, q, r, s, t] : Fin 5 → Fin 4) 4 = t := fun _ _ _ _ _ => rfl
    simp_rw [hidx0, hidx1, hidx2, hidx3, hidx4, hu0, hu1, hu2, hu3, hu4]
    have hb_0 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, τ] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, τ, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx τ a b c d
    have hb_1 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, τ, b, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, τ, b, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, τ, b, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e τ b c d
    have hb_2 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, τ, c, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, τ, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, τ, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a τ c d
    have hb_3 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, τ, d] +
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, d, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, τ] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a b τ d
    have hb_4 : ∀ τ : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, τ] +
        covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, τ, e] +
        covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, e, c] = 0 :=
      fun τ => riemannLow4_bianchi2 hg hx e a b c τ
    have hs0 : ∑ τ : Fin 4, christoffel4 g x τ f e *
        (covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, d, τ] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, τ, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_0 τ, mul_zero]
    have hs1 : ∑ τ : Fin 4, christoffel4 g x τ f a *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, τ, b, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, τ, b, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, τ, b, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_1 τ, mul_zero]
    have hs2 : ∑ τ : Fin 4, christoffel4 g x τ f b *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, τ, c, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, τ, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, τ, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_2 τ, mul_zero]
    have hs3 : ∑ τ : Fin 4, christoffel4 g x τ f c *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, τ, d] +
         covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, d, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![d, a, b, e, τ]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_3 τ, mul_zero]
    have hs4 : ∑ τ : Fin 4, christoffel4 g x τ f d *
        (covDeriv04 g 4 (riemannTensor04 g) x ![e, a, b, c, τ] +
         covDeriv04 g 4 (riemannTensor04 g) x ![c, a, b, τ, e] +
         covDeriv04 g 4 (riemannTensor04 g) x ![τ, a, b, e, c]) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [hb_4 τ, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib] at hs0 hs1 hs2 hs3 hs4
    linarith
  -- Commute `(D_f D_c)` and `(D_f D_d)` on `R` via `covDeriv04_comm` (`k = 4`)
  have hcomm_c : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, c, a, b, d, e] =
        covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e] -
        ∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ) := by
    intro f e
    have hr := covDeriv04_comm hg (fun γ => (hR_cd γ).of_le (by simp)) hx f c ![a, b, d, e]
    have hc1 : Fin.cons f (Fin.cons c ![a, b, d, e]) = ![f, c, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons c (Fin.cons f ![a, b, d, e]) = ![c, f, a, b, d, e] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_four] at hr
    have hu0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 0 τ) =
        riemannLow4 g x τ b d e := fun _ => rfl
    have hu1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 1 τ) =
        riemannLow4 g x a τ d e := fun _ => rfl
    have hu2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 2 τ) =
        riemannLow4 g x a b τ e := fun _ => rfl
    have hu3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, d, e] 3 τ) =
        riemannLow4 g x a b d τ := fun _ => rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hr
    simp_rw [hu0, hu1, hu2, hu3] at hr
    dsimp at hr
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hr
    rw [Fin.sum_univ_four]; linarith
  have hcomm_d : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![f, d, a, b, e, c] =
        covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c] -
        ∑ τ : Fin 4,
          (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ) := by
    intro f e
    have hr := covDeriv04_comm hg (fun γ => (hR_cd γ).of_le (by simp)) hx f d ![a, b, e, c]
    have hc1 : Fin.cons f (Fin.cons d ![a, b, e, c]) = ![f, d, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons d (Fin.cons f ![a, b, e, c]) = ![d, f, a, b, e, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_four] at hr
    have hu0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 0 τ) =
        riemannLow4 g x τ b e c := fun _ => rfl
    have hu1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 1 τ) =
        riemannLow4 g x a τ e c := fun _ => rfl
    have hu2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 2 τ) =
        riemannLow4 g x a b τ c := fun _ => rfl
    have hu3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![a, b, e, c] 3 τ) =
        riemannLow4 g x a b e τ := fun _ => rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hr
    simp_rw [hu0, hu1, hu2, hu3] at hr
    dsimp at hr
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hr
    rw [Fin.sum_univ_four]; linarith
  -- Vanishing of `∑_{f, e} g^{fe} (D_c D_f R)_{abde}` and `∑_{f, e} g^{fe} (D_d D_f R)_{abec}`
  have htr_c := covDeriv04_trace_zero_of_trace_zero hg
    (fun γ => (hDR_cd γ).of_le (by simp)) (by decide : (0 : Fin 5) ≠ 4)
    hdiv_slot4 hx c ![0, a, b, d, 0]
  have htr_d := covDeriv04_trace_zero_of_trace_zero hg
    (fun γ => (hDR_cd γ).of_le (by simp)) (by decide : (0 : Fin 5) ≠ 3)
    hdiv_slot3 hx d ![0, a, b, 0, c]
  have hc_idx : ∀ f e : Fin 4,
      Fin.cons c (Function.update (Function.update ![0, a, b, d, 0] 0 f) 4 e) =
        ![c, f, a, b, d, e] := by
    intro f e; ext i; fin_cases i <;> simp
  have hd_idx : ∀ f e : Fin 4,
      Fin.cons d (Function.update (Function.update ![0, a, b, 0, c] 0 f) 3 e) =
        ![d, f, a, b, e, c] := by
    intro f e; ext i; fin_cases i <;> simp
  simp_rw [hc_idx] at htr_c
  simp_rw [hd_idx] at htr_d
  simp_rw [hDD_B2, hcomm_c, hcomm_d]
  have hsplit_sum :
      (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
        (-(covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e] -
            ∑ τ : Fin 4,
              (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
               riemann4 g x τ b f c * riemannLow4 g x a τ d e +
               riemann4 g x τ d f c * riemannLow4 g x a b τ e +
               riemann4 g x τ e f c * riemannLow4 g x a b d τ)) -
         (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c] -
            ∑ τ : Fin 4,
              (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
               riemann4 g x τ b f d * riemannLow4 g x a τ e c +
               riemann4 g x τ e f d * riemannLow4 g x a b τ c +
               riemann4 g x τ c f d * riemannLow4 g x a b e τ)))) =
      -(∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![c, f, a, b, d, e]) -
       (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x ![d, f, a, b, e, c]) +
       (∑ f : Fin 4, ∑ e : Fin 4, (g x)⁻¹ f e *
          ∑ τ : Fin 4,
            (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
             riemann4 g x τ b f c * riemannLow4 g x a τ d e +
             riemann4 g x τ d f c * riemannLow4 g x a b τ e +
             riemann4 g x τ e f c * riemannLow4 g x a b d τ +
             riemann4 g x τ a f d * riemannLow4 g x τ b e c +
             riemann4 g x τ b f d * riemannLow4 g x a τ e c +
             riemann4 g x τ e f d * riemannLow4 g x a b τ c +
             riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsum_add :
        (∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ +
           riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ)) =
        (∑ τ : Fin 4,
          (riemann4 g x τ a f c * riemannLow4 g x τ b d e +
           riemann4 g x τ b f c * riemannLow4 g x a τ d e +
           riemann4 g x τ d f c * riemannLow4 g x a b τ e +
           riemann4 g x τ e f c * riemannLow4 g x a b d τ)) +
        (∑ τ : Fin 4,
          (riemann4 g x τ a f d * riemannLow4 g x τ b e c +
           riemann4 g x τ b f d * riemannLow4 g x a τ e c +
           riemann4 g x τ e f d * riemannLow4 g x a b τ c +
           riemann4 g x τ c f d * riemannLow4 g x a b e τ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hsum_add]; ring
  rw [hsplit_sum, htr_c, htr_d]
  ring

end TruthMines.DegenerateErgoregionKillingExtension
