module

public import TruthMines.VacuumShrinkingEndContinuation.BianchiStress

/-!
# Arbitrary-Rank Covariant Curvature Tensors, Scalar Norm Calculus, Commuted Vacuum Bianchi Identities, and Ranked Maxwell Stress Divergence

Self-contained `0 sorry` arbitrary-rank tensor and commuted Bianchi–Maxwell module for Stages I and II
of `shrinking_vacuum_end_continuation`:

1. **General-rank covariant tensor fields `GenTensorField4 r` and covariant differentiation
   `covDerivGen4`**, together with `G_u`-inner products, frame orthonormalization, Cauchy–Schwarz,
   triangle inequality, and two-observer norm comparison `|A|_{G_u}² ≤ (4 b²)^r |A|_{G_v}²`.
2. **Christoffel-free scalar norm differentiation** (`directional_pderiv_genObserverNormSq4_le`):
   covariant cancellation of all coordinate Christoffel symbols in `∂_λ (|A|_{G_u}²)`, yielding
   `|∑_λ v^λ ∂_λ (|A|_{G_u}²)| ≤ 2 |v|_{G_u} |∇A|_{G_u} |A|_{G_u} + 4 r |v|_{G_u} |∇u|_{G_u} |A|_{G_u}²`
   for every rank `r` and observer `u ∈ {T, U}`.
3. **Iterated covariant Riemann tensors `F_j = ∇^j Rm` (`iteratedCovRiemannGen4 g4 j`), general-rank
   Ricci commutator, commuted vacuum Bianchi `curl`/`div` bilinear bounds, and ranked Maxwell stress
   current divergence** at arbitrary rank `j ∈ ℕ`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. General-rank covariant tensors, `covDerivGen4`, and `G_u`-orthonormal frame norms -/

/-- Pointwise covariant `(0, r)` tensor value `(Fin r → Fin 4) → ℝ`. -/
abbrev GenTensorVal4 (r : ℕ) : Type := (Fin r → Fin 4) → ℝ

/-- Spacetime covariant `(0, r)` tensor field `SpacetimePt4 → (Fin r → Fin 4) → ℝ`. -/
abbrev GenTensorField4 (r : ℕ) : Type := SpacetimePt4 → GenTensorVal4 r

/-- Covariant derivative `∇A : GenTensorField4 (r + 1)` of a `(0, r)` tensor field `A`, placing the
differentiation slot at head index `0` (`(∇A)(p)(λ :: J) = (∇_λ A)(p)(J)`). -/
def covDerivGen4 (g4 : Sym2Field4) {r : ℕ} (A : GenTensorField4 r) :
    GenTensorField4 (r + 1) :=
  fun p I =>
    pderivE4 (I 0) (fun q => A q (Fin.tail I)) p -
      ∑ k : Fin r, ∑ κ : Fin 4,
        christoffel4 g4 p κ (I 0) (I k.succ) * A p (Function.update (Fin.tail I) k κ)

lemma covDerivGen4_cons (g4 : Sym2Field4) {r : ℕ} (A : GenTensorField4 r)
    (p : SpacetimePt4) (lam : Fin 4) (J : Fin r → Fin 4) :
    covDerivGen4 g4 A p (Fin.cons lam J) =
      pderivE4 lam (fun q => A q J) p -
        ∑ k : Fin r, ∑ κ : Fin 4,
          christoffel4 g4 p κ lam (J k) * A p (Function.update J k κ) := by
  simp [covDerivGen4]

/-- Smoothness of `christoffel4` at arbitrary finite regularity `C^{m+1} → C^m`. -/
lemma contDiffOn_christoffel4_nat {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) {m : ℕ}
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (m + 1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) :
    ∀ ρ α β : Fin 4, ContDiffOn ℝ m (fun p => christoffel4 g4 p ρ α β) U := by
  have hinv : ∀ α β : Fin 4, ContDiffOn ℝ (m + 1 : ℕ) (fun p => (g4 p)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun p hp => ne_of_lt (hlor.det_neg p hp)
  have hdg : ∀ γ α β : Fin 4, ContDiffOn ℝ m (pderivE4 γ (fun q => g4 q α β)) U :=
    fun γ α β => contDiffOn_pderivE4 hU (n := m) (hg4 α β) γ
  intro ρ α β
  unfold christoffel4
  refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ => ?_)
  have hle : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  exact ((hinv ρ σ).of_le hle).mul (((hdg α β σ).add (hdg β α σ)).sub (hdg σ α β))

/-- Smoothness of `covDerivGen4 g4 A` (`A ∈ C^{m+1}`, `g4 ∈ C^{m+1}` on open `U` gives `∇A ∈ C^m`). -/
lemma contDiffOn_covDerivGen4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) {m r : ℕ}
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (m + 1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {A : GenTensorField4 r}
    (hA : ∀ J : Fin r → Fin 4, ContDiffOn ℝ (m + 1 : ℕ) (fun p => A p J) U) :
    ∀ I : Fin (r + 1) → Fin 4, ContDiffOn ℝ m (fun p => covDerivGen4 g4 A p I) U := by
  have hΓ := contDiffOn_christoffel4_nat hU hg4 hlor
  have hle : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  intro I
  unfold covDerivGen4
  refine (contDiffOn_pderivE4 hU (n := m) (hA (Fin.tail I)) (I 0)).sub ?_
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun κ _ => ?_
  exact (hΓ κ (I 0) (I k.succ)).mul ((hA (Function.update (Fin.tail I) k κ)).of_le hle)

/-- Nonnegativity of the quadratic form `z^T G_u z` for any unit timelike `u`. -/
lemma unitObserverMetric4_quad_nonneg {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    (z : Fin 4 → ℝ) :
    0 ≤ dotProduct z ((unitObserverMetric4 g4 p u).mulVec z) := by
  obtain ⟨E, hE_unit, _, _, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  let zt : Fin 4 → ℝ := E⁻¹.mulVec z
  have hzE : z = E.mulVec zt := by
    dsimp [zt]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  rw [hzE]
  have h1 : dotProduct (E.mulVec zt) ((unitObserverMetric4 g4 p u).mulVec (E.mulVec zt)) =
      dotProduct zt ((Eᵀ * unitObserverMetric4 g4 p u * E).mulVec zt) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four]; ring
  rw [h1, hEtGE, Matrix.one_mulVec]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg (zt a)

/-- Recursive multi-slot contraction of two `(0, r)` tensors by a `4 × 4` matrix `H`. -/
def genMatrixInner4 (H : Fin 4 → Fin 4 → ℝ) :
    {r : ℕ} → GenTensorVal4 r → GenTensorVal4 r → ℝ
  | 0, A, B => A Fin.elim0 * B Fin.elim0
  | _ + 1, A, B =>
      ∑ α : Fin 4, ∑ α' : Fin 4,
        H α α' * genMatrixInner4 H (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))

/-- Pointwise `G_u`-inner product `⟨A, B⟩_{G_u}` on `(0, r)` tensors. -/
def genObserverInner4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A B : GenTensorVal4 r) : ℝ :=
  genMatrixInner4 (fun α β => unitObserverInv4 g4 p u α β) A B

lemma genObserverInner4_zero (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (A B : GenTensorVal4 0) :
    genObserverInner4 g4 p u A B = A Fin.elim0 * B Fin.elim0 := rfl

lemma genObserverInner4_succ (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A B : GenTensorVal4 (r + 1)) :
    genObserverInner4 g4 p u A B =
      ∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 p u α α' *
          genObserverInner4 g4 p u (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) := rfl

/-- Squared `G_u`-norm `|A|_{G_u}²` on `(0, r)` tensors. -/
def genObserverNormSq4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A : GenTensorVal4 r) : ℝ :=
  genObserverInner4 g4 p u A A

/-- Nonnegative `G_u`-norm `|A|_{G_u} = √(|A|_{G_u}²)` on `(0, r)` tensors. -/
def genObserverNorm4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A : GenTensorVal4 r) : ℝ :=
  Real.sqrt (genObserverNormSq4 g4 p u A)

/-- Multilinear frame evaluation `A_frame(K) = ∑_{I} (∏_s E_{I_s, K_s}) A(I)`. -/
def genFrameTransform4 (Em : Fin 4 → Fin 4 → ℝ) :
    {r : ℕ} → GenTensorVal4 r → GenTensorVal4 r
  | 0, A => fun _ => A Fin.elim0
  | _ + 1, A => fun K =>
      ∑ α : Fin 4, Em α (K 0) *
        genFrameTransform4 Em (fun J => A (Fin.cons α J)) (Fin.tail K)

lemma genFrameTransform4_cons (Em : Fin 4 → Fin 4 → ℝ) {r : ℕ}
    (A : GenTensorVal4 (r + 1)) (a : Fin 4) (J : Fin r → Fin 4) :
    genFrameTransform4 Em A (Fin.cons a J) =
      ∑ α : Fin 4, Em α a * genFrameTransform4 Em (fun J' => A (Fin.cons α J')) J := by
  simp [genFrameTransform4]

lemma sum_fin_fun_succ4 {r : ℕ} (f : (Fin (r + 1) → Fin 4) → ℝ) :
    (∑ I : Fin (r + 1) → Fin 4, f I) =
      ∑ a : Fin 4, ∑ J : Fin r → Fin 4, f (Fin.cons a J) := by
  let e : (Fin 4 × (Fin r → Fin 4)) ≃ (Fin (r + 1) → Fin 4) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun I => (I 0, Fin.tail I)
      left_inv := fun ⟨a, J⟩ => by simp
      right_inv := fun I => Fin.cons_self_tail I }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- Exact orthonormal frame diagonalization of `genMatrixInner4` at arbitrary rank `r : ℕ`. -/
lemma genMatrixInner4_eq_frame_sum (H : Fin 4 → Fin 4 → ℝ) (Em : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ α β : Fin 4, H α β = ∑ a : Fin 4, Em α a * Em β a) :
    ∀ {r : ℕ} (A B : GenTensorVal4 r),
      genMatrixInner4 H A B =
        ∑ K : Fin r → Fin 4, genFrameTransform4 Em A K * genFrameTransform4 Em B K
  | 0, A, B => by
      rw [Fintype.sum_unique]
      rfl
  | r + 1, A, B => by
      simp only [genMatrixInner4]
      simp_rw [hH, genMatrixInner4_eq_frame_sum H Em hH]
      rw [sum_fin_fun_succ4]
      simp_rw [genFrameTransform4_cons]
      trans (∑ J : Fin r → Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4,
          (∑ a : Fin 4, Em α a * Em α' a) *
            (genFrameTransform4 Em (fun J' => A (Fin.cons α J')) J *
             genFrameTransform4 Em (fun J' => B (Fin.cons α' J')) J))
      · trans (∑ α : Fin 4, ∑ J : Fin r → Fin 4, ∑ α' : Fin 4,
            (∑ a : Fin 4, Em α a * Em α' a) *
              (genFrameTransform4 Em (fun J' => A (Fin.cons α J')) J *
               genFrameTransform4 Em (fun J' => B (Fin.cons α' J')) J))
        · refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        · exact Finset.sum_comm
      · have h1d : ∀ J : Fin r → Fin 4,
            (∑ α : Fin 4, ∑ α' : Fin 4,
              (∑ a : Fin 4, Em α a * Em α' a) *
                (genFrameTransform4 Em (fun J' => A (Fin.cons α J')) J *
                 genFrameTransform4 Em (fun J' => B (Fin.cons α' J')) J)) =
            ∑ a : Fin 4,
              (∑ α : Fin 4, Em α a * genFrameTransform4 Em (fun J' => A (Fin.cons α J')) J) *
              (∑ α' : Fin 4, Em α' a * genFrameTransform4 Em (fun J' => B (Fin.cons α' J')) J) := by
          intro J
          simp only [Fin.sum_univ_four]
          ring
        simp_rw [h1d]
        exact Finset.sum_comm

lemma genMatrixInner4_symm {H : Fin 4 → Fin 4 → ℝ} (hH : ∀ α β : Fin 4, H α β = H β α) :
    ∀ {r : ℕ} (A B : GenTensorVal4 r), genMatrixInner4 H A B = genMatrixInner4 H B A
  | 0, A, B => mul_comm _ _
  | _ + 1, A, B => by
      simp only [genMatrixInner4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun α _ => ?_
      rw [hH α α', genMatrixInner4_symm hH]

lemma genMatrixInner4_add_left (H : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (A₁ A₂ B : GenTensorVal4 r),
      genMatrixInner4 H (fun I => A₁ I + A₂ I) B =
        genMatrixInner4 H A₁ B + genMatrixInner4 H A₂ B
  | 0, A₁, A₂, B => by simp [genMatrixInner4, add_mul]
  | _ + 1, A₁, A₂, B => by
      simp only [genMatrixInner4]
      simp_rw [genMatrixInner4_add_left H, mul_add, Finset.sum_add_distrib]

lemma genMatrixInner4_smul_left (H : Fin 4 → Fin 4 → ℝ) (c : ℝ) :
    ∀ {r : ℕ} (A B : GenTensorVal4 r),
      genMatrixInner4 H (fun I => c * A I) B = c * genMatrixInner4 H A B
  | 0, A, B => by simp [genMatrixInner4, mul_assoc]
  | _ + 1, A, B => by
      simp only [genMatrixInner4]
      simp_rw [genMatrixInner4_smul_left H c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α' _ => by ring

lemma genObserverInner4_symm {g4 : Sym2Field4} {p : SpacetimePt4}
    (hsym : (g4 p).IsSymm) {u : Fin 4 → ℝ} {r : ℕ} (A B : GenTensorVal4 r) :
    genObserverInner4 g4 p u A B = genObserverInner4 g4 p u B A :=
  genMatrixInner4_symm
    (fun α β => congrFun (congrFun (unitObserverInv4_isSymm hsym u).eq β) α) A B

lemma genObserverInner4_add_left (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A₁ A₂ B : GenTensorVal4 r) :
    genObserverInner4 g4 p u (fun I => A₁ I + A₂ I) B =
      genObserverInner4 g4 p u A₁ B + genObserverInner4 g4 p u A₂ B :=
  genMatrixInner4_add_left _ A₁ A₂ B

lemma genObserverInner4_add_right {g4 : Sym2Field4} {p : SpacetimePt4}
    (hsym : (g4 p).IsSymm) (u : Fin 4 → ℝ) {r : ℕ} (A B₁ B₂ : GenTensorVal4 r) :
    genObserverInner4 g4 p u A (fun I => B₁ I + B₂ I) =
      genObserverInner4 g4 p u A B₁ + genObserverInner4 g4 p u A B₂ := by
  rw [genObserverInner4_symm hsym, genObserverInner4_add_left,
      genObserverInner4_symm hsym B₁ A, genObserverInner4_symm hsym B₂ A]

lemma genObserverInner4_smul_left (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (c : ℝ) {r : ℕ} (A B : GenTensorVal4 r) :
    genObserverInner4 g4 p u (fun I => c * A I) B = c * genObserverInner4 g4 p u A B :=
  genMatrixInner4_smul_left _ c A B

lemma genObserverInner4_smul_right {g4 : Sym2Field4} {p : SpacetimePt4}
    (hsym : (g4 p).IsSymm) (u : Fin 4 → ℝ) (c : ℝ) {r : ℕ} (A B : GenTensorVal4 r) :
    genObserverInner4 g4 p u A (fun I => c * B I) = c * genObserverInner4 g4 p u A B := by
  rw [genObserverInner4_symm hsym, genObserverInner4_smul_left, genObserverInner4_symm hsym B A]

lemma genObserverInner4_zero_left (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (B : GenTensorVal4 r) :
    genObserverInner4 g4 p u (fun _ => 0) B = 0 := by
  have h := genObserverInner4_smul_left g4 p u 0 (fun _ => 0) B
  simpa using h

lemma genObserverInner4_finset_sum_left {ι : Type*} (s : Finset ι)
    (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (f : ι → GenTensorVal4 r) (B : GenTensorVal4 r) :
    genObserverInner4 g4 p u (fun I => ∑ i ∈ s, f i I) B =
      ∑ i ∈ s, genObserverInner4 g4 p u (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using genObserverInner4_zero_left g4 p u B
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [genObserverInner4_add_left, ih]

lemma genObserverInner4_finset_sum_right {ι : Type*} (s : Finset ι)
    {g4 : Sym2Field4} {p : SpacetimePt4} (hsym : (g4 p).IsSymm) (u : Fin 4 → ℝ)
    {r : ℕ} (A : GenTensorVal4 r) (f : ι → GenTensorVal4 r) :
    genObserverInner4 g4 p u A (fun I => ∑ i ∈ s, f i I) =
      ∑ i ∈ s, genObserverInner4 g4 p u A (f i) := by
  rw [genObserverInner4_symm hsym, genObserverInner4_finset_sum_left]
  exact Finset.sum_congr rfl fun i _ => genObserverInner4_symm hsym (f i) A

lemma genObserverNormSq4_nonneg {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (A : GenTensorVal4 r) :
    0 ≤ genObserverNormSq4 g4 p u A := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, E α a * E β a := by
    intro α β
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  unfold genObserverNormSq4 genObserverInner4
  rw [genMatrixInner4_eq_frame_sum _ (fun α a => E α a) hH]
  exact Finset.sum_nonneg fun K _ => mul_self_nonneg _

lemma genObserverNorm4_nonneg (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A : GenTensorVal4 r) :
    0 ≤ genObserverNorm4 g4 p u A :=
  Real.sqrt_nonneg _

lemma genObserverNorm4_sq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (A : GenTensorVal4 r) :
    (genObserverNorm4 g4 p u A) ^ 2 = genObserverNormSq4 g4 p u A :=
  Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit A)

/-- Cauchy–Schwarz inequality `|⟨A, B⟩_{G_u}| ≤ |A|_{G_u} |B|_{G_u}` for arbitrary-rank `(0, r)`
tensors. -/
lemma abs_genObserverInner4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (A B : GenTensorVal4 r) :
    |genObserverInner4 g4 p u A B| ≤
      genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  unfold genObserverNorm4 genObserverNormSq4 genObserverInner4
  rw [genMatrixInner4_eq_frame_sum _ Em hH A B,
      genMatrixInner4_eq_frame_sum _ Em hH A A,
      genMatrixInner4_eq_frame_sum _ Em hH B B]
  simp_rw [← sq]
  calc |∑ K : Fin r → Fin 4, genFrameTransform4 Em A K * genFrameTransform4 Em B K|
      ≤ ∑ K : Fin r → Fin 4, |genFrameTransform4 Em A K * genFrameTransform4 Em B K| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ K : Fin r → Fin 4, |genFrameTransform4 Em A K| * |genFrameTransform4 Em B K| := by
        refine Finset.sum_congr rfl fun K _ => abs_mul _ _
    _ ≤ Real.sqrt (∑ K : Fin r → Fin 4, |genFrameTransform4 Em A K| ^ 2) *
          Real.sqrt (∑ K : Fin r → Fin 4, |genFrameTransform4 Em B K| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun K => |genFrameTransform4 Em A K|) (fun K => |genFrameTransform4 Em B K|)
    _ = _ := by simp_rw [sq_abs]

/-- Triangle inequality `|A + B|_{G_u} ≤ |A|_{G_u} + |B|_{G_u}` at arbitrary rank `r : ℕ`. -/
lemma genObserverNorm4_add_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (A B : GenTensorVal4 r) :
    genObserverNorm4 g4 p u (fun I => A I + B I) ≤
      genObserverNorm4 g4 p u A + genObserverNorm4 g4 p u B := by
  have hsym := hlor.symm p hp
  have hexp :
      genObserverNormSq4 g4 p u (fun I => A I + B I) =
        genObserverNormSq4 g4 p u A + 2 * genObserverInner4 g4 p u A B +
          genObserverNormSq4 g4 p u B := by
    unfold genObserverNormSq4
    rw [genObserverInner4_add_left, genObserverInner4_add_right hsym,
        genObserverInner4_add_right hsym, genObserverInner4_symm hsym B A]
    ring
  have hcs := le_trans (le_abs_self _) (abs_genObserverInner4_le hlor hp hunit A B)
  have hsq_le :
      genObserverNormSq4 g4 p u (fun I => A I + B I) ≤
        (genObserverNorm4 g4 p u A + genObserverNorm4 g4 p u B) ^ 2 := by
    rw [hexp, add_sq, genObserverNorm4_sq hlor hp hunit A, genObserverNorm4_sq hlor hp hunit B]
    linarith
  have hrhs_nn : 0 ≤ genObserverNorm4 g4 p u A + genObserverNorm4 g4 p u B :=
    add_nonneg (genObserverNorm4_nonneg g4 p u A) (genObserverNorm4_nonneg g4 p u B)
  unfold genObserverNorm4
  calc Real.sqrt (genObserverNormSq4 g4 p u (fun I => A I + B I))
      ≤ Real.sqrt ((genObserverNorm4 g4 p u A + genObserverNorm4 g4 p u B) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = genObserverNorm4 g4 p u A + genObserverNorm4 g4 p u B :=
        Real.sqrt_sq hrhs_nn

lemma genObserverNorm4_smul {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (_hunit : dotProduct u ((g4 p).mulVec u) = -1)
    (c : ℝ) {r : ℕ} (A : GenTensorVal4 r) :
    genObserverNorm4 g4 p u (fun I => c * A I) = |c| * genObserverNorm4 g4 p u A := by
  have hsym := hlor.symm p hp
  have hsq :
      genObserverNormSq4 g4 p u (fun I => c * A I) = c ^ 2 * genObserverNormSq4 g4 p u A := by
    unfold genObserverNormSq4
    rw [genObserverInner4_smul_left, genObserverInner4_smul_right hsym]
    ring
  unfold genObserverNorm4
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma genFrameTransform4_add (Em : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (A B : GenTensorVal4 r) (K : Fin r → Fin 4),
      genFrameTransform4 Em (fun I => A I + B I) K =
        genFrameTransform4 Em A K + genFrameTransform4 Em B K
  | 0, _, _, _ => rfl
  | _ + 1, A, B, K => by
      simp only [genFrameTransform4]
      simp_rw [genFrameTransform4_add Em, mul_add, Finset.sum_add_distrib]

lemma genFrameTransform4_smul (Em : Fin 4 → Fin 4 → ℝ) (c : ℝ) :
    ∀ {r : ℕ} (A : GenTensorVal4 r) (K : Fin r → Fin 4),
      genFrameTransform4 Em (fun I => c * A I) K = c * genFrameTransform4 Em A K
  | 0, _, _ => rfl
  | _ + 1, A, K => by
      simp only [genFrameTransform4]
      simp_rw [genFrameTransform4_smul Em c]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring

lemma genFrameTransform4_zero (Em : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (K : Fin r → Fin 4), genFrameTransform4 Em (fun _ => 0) K = 0
  | 0, _ => rfl
  | _ + 1, K => by
      simp only [genFrameTransform4]
      simp_rw [genFrameTransform4_zero Em (Fin.tail K), mul_zero, Finset.sum_const_zero]

lemma genFrameTransform4_finset_sum {ι : Type*} (s : Finset ι) (Em : Fin 4 → Fin 4 → ℝ)
    {r : ℕ} (f : ι → GenTensorVal4 r) (K : Fin r → Fin 4) :
    genFrameTransform4 Em (fun I => ∑ i ∈ s, f i I) K =
      ∑ i ∈ s, genFrameTransform4 Em (f i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact genFrameTransform4_zero Em K
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [genFrameTransform4_add, ih]

/-- Contracting the head slot of an `(r + 1)`-tensor with a contravariant vector `w`:
`contractHead4 w A(J) = ∑_α w^α A(α :: J)` satisfies `|contractHead4 w A|_{G_u}² ≤ (w^T G_u w) |A|_{G_u}²`. -/
lemma genObserverNormSq4_contractHead_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    (w : Fin 4 → ℝ) {r : ℕ} (A : GenTensorVal4 (r + 1)) :
    genObserverNormSq4 g4 p u (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J)) ≤
      dotProduct w ((unitObserverMetric4 g4 p u).mulVec w) *
        genObserverNormSq4 g4 p u A := by
  obtain ⟨E, hE_unit, _, hEEt, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  obtain ⟨wt, hwt_def⟩ : ∃ wt : Fin 4 → ℝ, wt = E⁻¹.mulVec w := ⟨_, rfl⟩
  have hwE : w = E.mulVec wt := by
    rw [hwt_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hw_norm :
      dotProduct w ((unitObserverMetric4 g4 p u).mulVec w) = ∑ a : Fin 4, (wt a) ^ 2 := by
    rw [hwE]
    have h1 : dotProduct (E.mulVec wt) ((unitObserverMetric4 g4 p u).mulVec (E.mulVec wt)) =
        dotProduct wt ((Eᵀ * unitObserverMetric4 g4 p u * E).mulVec wt) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtGE, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  unfold genObserverNormSq4 genObserverInner4
  rw [genMatrixInner4_eq_frame_sum _ Em hH (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J)),
      genMatrixInner4_eq_frame_sum _ Em hH A A,
      sum_fin_fun_succ4, hw_norm]
  have hframe_w : ∀ K : Fin r → Fin 4,
      genFrameTransform4 Em (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J)) K =
        ∑ a : Fin 4, wt a * genFrameTransform4 Em A (Fin.cons a K) := by
    intro K
    rw [genFrameTransform4_finset_sum]
    simp_rw [genFrameTransform4_smul, genFrameTransform4_cons]
    have hw_α : ∀ α : Fin 4, w α = ∑ a : Fin 4, Em α a * wt a := by
      intro α
      have h := congrFun hwE α
      simpa [Em, Matrix.mulVec, dotProduct] using h
    simp_rw [hw_α, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  simp_rw [hframe_w, ← sq]
  have hrhs_swap :
      (∑ a : Fin 4, (wt a) ^ 2) *
        (∑ a : Fin 4, ∑ K : Fin r → Fin 4, (genFrameTransform4 Em A (Fin.cons a K)) ^ 2) =
      ∑ K : Fin r → Fin 4,
        (∑ a : Fin 4, (wt a) ^ 2) * (∑ a : Fin 4, (genFrameTransform4 Em A (Fin.cons a K)) ^ 2) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a (K : Fin r → Fin 4) => (genFrameTransform4 Em A (Fin.cons a K)) ^ 2),
      Finset.mul_sum]
  rw [hrhs_swap]
  refine Finset.sum_le_sum fun K _ => ?_
  let x : Fin 4 → ℝ := fun a => genFrameTransform4 Em A (Fin.cons a K)
  change (∑ a : Fin 4, wt a * x a) ^ 2 ≤ (∑ a : Fin 4, (wt a) ^ 2) * (∑ a : Fin 4, (x a) ^ 2)
  have hcs4 :
      (∑ a : Fin 4, (wt a) ^ 2) * (∑ a : Fin 4, (x a) ^ 2) - (∑ a : Fin 4, wt a * x a) ^ 2 =
      (wt 0 * x 1 - wt 1 * x 0) ^ 2 + (wt 0 * x 2 - wt 2 * x 0) ^ 2 +
      (wt 0 * x 3 - wt 3 * x 0) ^ 2 + (wt 1 * x 2 - wt 2 * x 1) ^ 2 +
      (wt 1 * x 3 - wt 3 * x 1) ^ 2 + (wt 2 * x 3 - wt 3 * x 2) ^ 2 := by
    simp only [Fin.sum_univ_four]; ring
  have hpos : 0 ≤
      (wt 0 * x 1 - wt 1 * x 0) ^ 2 + (wt 0 * x 2 - wt 2 * x 0) ^ 2 +
      (wt 0 * x 3 - wt 3 * x 0) ^ 2 + (wt 1 * x 2 - wt 2 * x 1) ^ 2 +
      (wt 1 * x 3 - wt 3 * x 1) ^ 2 + (wt 2 * x 3 - wt 3 * x 2) ^ 2 := by positivity
  linarith

/-- **Two-Observer Arbitrary-Rank Tensor Norm Comparison**:
If `u, v` are co-oriented unit timelike vectors with `b = -g(u, v) > 0`, then for every rank `r : ℕ`
and every `(0, r)` tensor `A`,
`|A|_{G_u}² ≤ (4 b²)^r |A|_{G_v}²` and `|A|_{G_u} ≤ (2 b)^r |A|_{G_v}`. -/
lemma two_observer_genObserverNormSq4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u v : Fin 4 → ℝ}
    (hu : dotProduct u ((g4 p).mulVec u) = -1)
    (hv : dotProduct v ((g4 p).mulVec v) = -1)
    (huv_pos : 0 < - dotProduct u ((g4 p).mulVec v))
    {r : ℕ} (A : GenTensorVal4 r) :
    let b : ℝ := - dotProduct u ((g4 p).mulVec v)
    genObserverNormSq4 g4 p u A ≤ (4 * b ^ 2) ^ r * genObserverNormSq4 g4 p v A ∧
    genObserverNorm4 g4 p u A ≤ (2 * b) ^ r * genObserverNorm4 g4 p v A := by
  intro b
  obtain ⟨hb_ge, _, hcov_cmp⟩ :=
    two_observer_causal_flux_and_metric_bounds4 hlor hp hu hv huv_pos
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge
  obtain ⟨Eu, _, _, hEuEut, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hu
  obtain ⟨Ev, _, _, hEvEvt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hv
  let Eum : Fin 4 → Fin 4 → ℝ := fun α a => Eu α a
  let Evm : Fin 4 → Fin 4 → ℝ := fun α a => Ev α a
  let Hu : Fin 4 → Fin 4 → ℝ := fun α β => unitObserverInv4 g4 p u α β
  let Hv : Fin 4 → Fin 4 → ℝ := fun α β => unitObserverInv4 g4 p v α β
  have hHu : ∀ α β : Fin 4, Hu α β = ∑ a : Fin 4, Eum α a * Eum β a := by
    intro α β
    simpa [Hu, Eum, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hEuEut.symm α) β
  have hHv : ∀ α β : Fin 4, Hv α β = ∑ a : Fin 4, Evm α a * Evm β a := by
    intro α β
    simpa [Hv, Evm, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hEvEvt.symm α) β
  have hind : ∀ (k : ℕ) (T : GenTensorVal4 k),
      genMatrixInner4 Hu T T ≤ (4 * b ^ 2) ^ k * genMatrixInner4 Hv T T := by
    intro k
    induction k with
    | zero =>
        intro T; simp [genMatrixInner4]
    | succ k ih =>
        intro T
        have houter_u :
            genMatrixInner4 Hu T T =
              ∑ a : Fin 4,
                genMatrixInner4 Hu
                  (fun J => ∑ α : Fin 4, Eum α a * T (Fin.cons α J))
                  (fun J => ∑ α' : Fin 4, Eum α' a * T (Fin.cons α' J)) := by
          rw [genMatrixInner4_eq_frame_sum Hu Eum hHu T T, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [genMatrixInner4_eq_frame_sum Hu Eum hHu]
          refine Finset.sum_congr rfl fun J _ => ?_
          have hlin :
              genFrameTransform4 Eum (fun J' => ∑ α : Fin 4, Eum α a * T (Fin.cons α J')) J =
                genFrameTransform4 Eum T (Fin.cons a J) := by
            rw [genFrameTransform4_finset_sum]
            simp_rw [genFrameTransform4_smul]
            rw [genFrameTransform4_cons]
          rw [hlin]
        have hstep1 :
            genMatrixInner4 Hu T T ≤
              (4 * b ^ 2) ^ k *
                ∑ a : Fin 4,
                  genMatrixInner4 Hv
                    (fun J => ∑ α : Fin 4, Eum α a * T (Fin.cons α J))
                    (fun J => ∑ α : Fin 4, Eum α a * T (Fin.cons α J)) := by
          rw [houter_u, Finset.mul_sum]
          exact Finset.sum_le_sum fun a _ => ih _
        have hstep2 :
            (∑ a : Fin 4,
              genMatrixInner4 Hv
                (fun J => ∑ α : Fin 4, Eum α a * T (Fin.cons α J))
                (fun J => ∑ α : Fin 4, Eum α a * T (Fin.cons α J))) ≤
              (4 * b ^ 2) * genMatrixInner4 Hv T T := by
          simp_rw [genMatrixInner4_eq_frame_sum Hv Evm hHv]
          rw [sum_fin_fun_succ4]
          rw [Finset.sum_comm]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun c (J : Fin k → Fin 4) =>
              genFrameTransform4 Evm T (Fin.cons c J) * genFrameTransform4 Evm T (Fin.cons c J))]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun J _ => ?_
          let wJ : Fin 4 → ℝ := fun α => genFrameTransform4 Evm (fun J' => T (Fin.cons α J')) J
          have hlhs :
              (∑ a : Fin 4,
                genFrameTransform4 Evm (fun J' => ∑ α : Fin 4, Eum α a * T (Fin.cons α J')) J *
                  genFrameTransform4 Evm (fun J' => ∑ α : Fin 4, Eum α a * T (Fin.cons α J')) J) =
              ∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p u α β * wJ α * wJ β := by
            have hlinJ : ∀ a : Fin 4,
                genFrameTransform4 Evm (fun J' => ∑ α : Fin 4, Eum α a * T (Fin.cons α J')) J =
                  ∑ α : Fin 4, Eum α a * wJ α := by
              intro a
              rw [genFrameTransform4_finset_sum]
              simp_rw [genFrameTransform4_smul]
              rfl
            simp_rw [hlinJ]
            change _ = ∑ α : Fin 4, ∑ β : Fin 4, Hu α β * wJ α * wJ β
            simp_rw [hHu]
            simp only [Fin.sum_univ_four]; ring
          have hrhs :
              (∑ c : Fin 4,
                genFrameTransform4 Evm T (Fin.cons c J) * genFrameTransform4 Evm T (Fin.cons c J)) =
              ∑ α : Fin 4, ∑ β : Fin 4, unitObserverInv4 g4 p v α β * wJ α * wJ β := by
            simp_rw [genFrameTransform4_cons]
            change (∑ c : Fin 4, (∑ α : Fin 4, Evm α c * wJ α) * (∑ β : Fin 4, Evm β c * wJ β)) =
              ∑ α : Fin 4, ∑ β : Fin 4, Hv α β * wJ α * wJ β
            simp_rw [hHv]
            simp only [Fin.sum_univ_four]; ring
          rw [hlhs, hrhs]
          exact (hcov_cmp wJ).2
        have h4b_nn : 0 ≤ (4 * b ^ 2) ^ k := pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) k
        calc genMatrixInner4 Hu T T
            ≤ (4 * b ^ 2) ^ k * _ := hstep1
          _ ≤ (4 * b ^ 2) ^ k * ((4 * b ^ 2) * genMatrixInner4 Hv T T) :=
              mul_le_mul_of_nonneg_left hstep2 h4b_nn
          _ = (4 * b ^ 2) ^ (k + 1) * genMatrixInner4 Hv T T := by rw [pow_succ']; ring
  have hsq : genObserverNormSq4 g4 p u A ≤ (4 * b ^ 2) ^ r * genObserverNormSq4 g4 p v A :=
    hind r A
  refine ⟨hsq, ?_⟩
  unfold genObserverNorm4
  have hpow_eq : (4 * b ^ 2) ^ r = ((2 * b) ^ r) ^ 2 := by
    have h4 : 4 * b ^ 2 = (2 * b) ^ 2 := by ring
    rw [h4, ← pow_mul, mul_comm 2 r, pow_mul]
  have h2b_nn : 0 ≤ (2 * b) ^ r := pow_nonneg (by linarith) r
  calc Real.sqrt (genObserverNormSq4 g4 p u A)
      ≤ Real.sqrt ((4 * b ^ 2) ^ r * genObserverNormSq4 g4 p v A) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (((2 * b) ^ r) ^ 2) * Real.sqrt (genObserverNormSq4 g4 p v A) := by
          rw [hpow_eq, Real.sqrt_mul (sq_nonneg _)]
    _ = (2 * b) ^ r * Real.sqrt (genObserverNormSq4 g4 p v A) := by rw [Real.sqrt_sq h2b_nn]

/-! ### 2. Christoffel-free scalar norm differentiation at arbitrary rank `r : ℕ` -/

/-- Exact coordinate derivative of the inverse metric `∂_λ (g^{αβ})` in terms of Christoffel symbols
(`∇_λ g^{-1} = 0`). -/
lemma pderivE4_g4_inv_eq_christoffel4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (lam α β : Fin 4) :
    pderivE4 lam (fun q => (g4 q)⁻¹ α β) p =
      - (∑ μ : Fin 4, (g4 p)⁻¹ α μ * christoffel4 g4 p β lam μ) -
        (∑ ν : Fin 4, (g4 p)⁻¹ ν β * christoffel4 g4 p α lam ν) := by
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => g4 q a b) p :=
    fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 a b) hp
  have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
    fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp
  have hprod_const : ∀ ν : Fin 4,
      pderivE4 lam (fun q => ∑ μ : Fin 4, (g4 q)⁻¹ α μ * g4 q μ ν) p = 0 := by
    intro ν
    have hev : (fun q => ∑ μ : Fin 4, (g4 q)⁻¹ α μ * g4 q μ ν) =ᶠ[nhds p]
        fun _ => (if α = ν then (1 : ℝ) else 0) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hId := (g4_mul_inv_of_lorentzian hlor hq).2.1
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId α) ν
    unfold pderivE4
    rw [hev.fderiv_eq]
    simp [fderiv_const_apply]
  have hleib : ∀ ν : Fin 4,
      (∑ μ : Fin 4, pderivE4 lam (fun q => (g4 q)⁻¹ α μ) p * g4 p μ ν) =
        - (∑ μ : Fin 4, (g4 p)⁻¹ α μ * pderivE4 lam (fun q => g4 q μ ν) p) := by
    intro ν
    have h0 := hprod_const ν
    rw [pderivE4_finset_sum Finset.univ fun μ _ => (hinv_diff α μ).fun_mul (hg_diff μ ν)] at h0
    have h1 : (∑ μ : Fin 4, pderivE4 lam (fun q => (g4 q)⁻¹ α μ * g4 q μ ν) p) =
        (∑ μ : Fin 4, pderivE4 lam (fun q => (g4 q)⁻¹ α μ) p * g4 p μ ν) +
        (∑ μ : Fin 4, (g4 p)⁻¹ α μ * pderivE4 lam (fun q => g4 q μ ν) p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => pderivE4_mul (hinv_diff α μ) (hg_diff μ ν) lam
    linarith
  have hId1 := (g4_mul_inv_of_lorentzian hlor hp).1
  have hId2 := (g4_mul_inv_of_lorentzian hlor hp).2.1
  have hinv_sym := (g4_mul_inv_of_lorentzian hlor hp).2.2
  have hlhs :
      pderivE4 lam (fun q => (g4 q)⁻¹ α β) p =
        ∑ ν : Fin 4, (∑ μ : Fin 4, pderivE4 lam (fun q => (g4 q)⁻¹ α μ) p * g4 p μ ν) * (g4 p)⁻¹ ν β := by
    trans (∑ μ : Fin 4, pderivE4 lam (fun q => (g4 q)⁻¹ α μ) p *
        (∑ ν : Fin 4, g4 p μ ν * (g4 p)⁻¹ ν β))
    · have hd : ∀ μ : Fin 4, (∑ ν : Fin 4, g4 p μ ν * (g4 p)⁻¹ ν β) = if μ = β then 1 else 0 :=
        fun μ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId1 μ) β
      simp_rw [hd]; simp
    · simp only [Fin.sum_univ_four]; ring
  rw [hlhs]
  simp_rw [hleib, pderivE4_g4_eq_christoffel4 hU hlor hp lam]
  have hdelta1 : ∀ ρ : Fin 4, (∑ ν : Fin 4, g4 p ν ρ * (g4 p)⁻¹ ν β) = if β = ρ then 1 else 0 := by
    intro ρ
    have hsym_ν : ∀ ν : Fin 4, (g4 p)⁻¹ ν β = (g4 p)⁻¹ β ν :=
      fun ν => congrFun (congrFun hinv_sym.eq β) ν
    have : (∑ ν : Fin 4, g4 p ν ρ * (g4 p)⁻¹ ν β) = ∑ ν : Fin 4, (g4 p)⁻¹ β ν * g4 p ν ρ := by
      refine Finset.sum_congr rfl fun ν _ => by rw [hsym_ν ν]; ring
    rw [this]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId2 β) ρ
  have hdelta2 : ∀ ρ : Fin 4, (∑ μ : Fin 4, (g4 p)⁻¹ α μ * g4 p μ ρ) = if α = ρ then 1 else 0 :=
    fun ρ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId2 α) ρ
  trans (- ∑ μ : Fin 4, ∑ ρ : Fin 4,
        (g4 p)⁻¹ α μ * christoffel4 g4 p ρ lam μ * (∑ ν : Fin 4, g4 p ν ρ * (g4 p)⁻¹ ν β) -
      ∑ ν : Fin 4, ∑ ρ : Fin 4,
        (g4 p)⁻¹ ν β * christoffel4 g4 p ρ lam ν * (∑ μ : Fin 4, (g4 p)⁻¹ α μ * g4 p μ ρ))
  · simp only [Fin.sum_univ_four]; ring
  · simp_rw [hdelta1, hdelta2]
    simp

/-- Coordinate derivative of `unitObserverInv4 g4 q (u q) α β` split into its tensorial deformation
`2 (∇_λ u)^α u^β + 2 u^α (∇_λ u)^β` and the exact contravariant connection terms. -/
lemma pderivE4_unitObserverInv4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    (lam α β : Fin 4) :
    pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α β) p =
      (2 * covDerivVec4 g4 u p lam α * u p β + 2 * u p α * covDerivVec4 g4 u p lam β) -
        (∑ μ : Fin 4, unitObserverInv4 g4 p (u p) α μ * christoffel4 g4 p β lam μ) -
        (∑ ν : Fin 4, unitObserverInv4 g4 p (u p) ν β * christoffel4 g4 p α lam ν) := by
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
    fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp
  change pderivE4 lam (fun q => (g4 q)⁻¹ α β + 2 * u q α * u q β) p = _
  have hu2_diff : DifferentiableAt ℝ (fun q => 2 * u q α * u q β) p :=
    ((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff α)).fun_mul (hu_diff β)
  rw [pderivE4_add (hinv_diff α β) hu2_diff lam,
      pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam α β]
  have hdu2 : pderivE4 lam (fun q => 2 * u q α * u q β) p =
      2 * pderivE4 lam (fun q => u q α) p * u p β + 2 * u p α * pderivE4 lam (fun q => u q β) p := by
    have hfn : (fun q => 2 * u q α * u q β) = fun q => (2 : ℝ) * (u q α * u q β) := by
      ext q; ring
    rw [hfn, pderivE4_const_mul, pderivE4_mul (hu_diff α) (hu_diff β) lam]
    ring
  rw [hdu2]
  unfold covDerivVec4 unitObserverInv4
  simp only [Matrix.of_apply, Fin.sum_univ_four]
  ring

/-- Recursive Christoffel-free observer-metric drift term in `∂_λ ⟨A, B⟩_{G_u}`. -/
def observerInnerDrift4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam : Fin 4) :
    {r : ℕ} → GenTensorVal4 r → GenTensorVal4 r → ℝ
  | 0, _, _ => 0
  | _ + 1, A, B =>
      (∑ α : Fin 4, ∑ α' : Fin 4,
        (2 * covDerivVec4 g4 u p lam α * u p α' + 2 * u p α * covDerivVec4 g4 u p lam α') *
          genObserverInner4 g4 p (u p) (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))) +
      (∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 p (u p) α α' *
          observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')))

lemma observerInnerDrift4_succ (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam : Fin 4) {r : ℕ} (A B : GenTensorVal4 (r + 1)) :
    observerInnerDrift4 g4 u p lam A B =
      (∑ α : Fin 4, ∑ α' : Fin 4,
        (2 * covDerivVec4 g4 u p lam α * u p α' + 2 * u p α * covDerivVec4 g4 u p lam α') *
          genObserverInner4 g4 p (u p) (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))) +
      (∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 p (u p) α α' *
          observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J))
            (fun J' => B (Fin.cons α' J'))) := rfl

lemma differentiableAt_genObserverInner4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p) :
    ∀ {r : ℕ} {A B : GenTensorField4 r},
      (∀ I : Fin r → Fin 4, DifferentiableAt ℝ (fun q => A q I) p) →
      (∀ I : Fin r → Fin 4, DifferentiableAt ℝ (fun q => B q I) p) →
      DifferentiableAt ℝ (fun q => genObserverInner4 g4 q (u q) (A q) (B q)) p
  | 0, _, _, hA, hB => (hA Fin.elim0).fun_mul (hB Fin.elim0)
  | _ + 1, A, B, hA, hB => by
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hG_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) a b) p := by
        intro a b
        change DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b + 2 * u q a * u q b) p
        exact (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp).fun_add
          (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff a)).fun_mul (hu_diff b))
      change DifferentiableAt ℝ (fun q => ∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 q (u q) α α' *
          genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
            (fun J' => B q (Fin.cons α' J'))) p
      refine DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun α' _ => ?_
      exact (hG_diff α α').fun_mul
        (differentiableAt_genObserverInner4 hU hg4 hlor hp hu_diff
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J')))

/-- **Exact Christoffel-Free Covariant Leibniz Rule for `⟨A, B⟩_{G_u}` at Arbitrary Rank `r : ℕ`**:
All coordinate Christoffel symbols cancel identically between `∂_λ (G_u^{-1})` and `∇_λ A, ∇_λ B`. -/
theorem pderivE4_genObserverInner4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    (lam : Fin 4) :
    ∀ {r : ℕ} {A B : GenTensorField4 r},
      (∀ I : Fin r → Fin 4, DifferentiableAt ℝ (fun q => A q I) p) →
      (∀ I : Fin r → Fin 4, DifferentiableAt ℝ (fun q => B q I) p) →
      pderivE4 lam (fun q => genObserverInner4 g4 q (u q) (A q) (B q)) p =
        genObserverInner4 g4 p (u p) (fun I => covDerivGen4 g4 A p (Fin.cons lam I)) (B p) +
        genObserverInner4 g4 p (u p) (A p) (fun I => covDerivGen4 g4 B p (Fin.cons lam I)) +
        observerInnerDrift4 g4 u p lam (A p) (B p)
  | 0, A, B, hA, hB => by
      change pderivE4 lam (fun q => A q Fin.elim0 * B q Fin.elim0) p = _
      rw [pderivE4_mul (hA Fin.elim0) (hB Fin.elim0) lam]
      simp [genObserverInner4, genMatrixInner4, covDerivGen4, observerInnerDrift4]
  | r + 1, A, B, hA, hB => by
      have hsym := hlor.symm p hp
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hG_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) a b) p := by
        intro a b
        change DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b + 2 * u q a * u q b) p
        exact (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp).fun_add
          (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff a)).fun_mul (hu_diff b))
      have hIn_diff : ∀ α α' : Fin 4,
          DifferentiableAt ℝ (fun q =>
            genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
              (fun J' => B q (Fin.cons α' J'))) p :=
        fun α α' => differentiableAt_genObserverInner4 hU hg4 hlor hp hu_diff
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J'))
      change pderivE4 lam (fun q => ∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 q (u q) α α' *
          genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
            (fun J' => B q (Fin.cons α' J'))) p = _
      rw [pderivE4_finset_sum Finset.univ fun α _ =>
        DifferentiableAt.fun_sum fun α' _ => (hG_diff α α').fun_mul (hIn_diff α α')]
      have hrow : ∀ α : Fin 4,
          pderivE4 lam (fun q => ∑ α' : Fin 4,
            unitObserverInv4 g4 q (u q) α α' *
              genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
                (fun J' => B q (Fin.cons α' J'))) p =
          ∑ α' : Fin 4,
            (pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α α') p *
               genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
                 (fun J' => B p (Fin.cons α' J')) +
             unitObserverInv4 g4 p (u p) α α' *
               pderivE4 lam (fun q =>
                 genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
                   (fun J' => B q (Fin.cons α' J'))) p) := by
        intro α
        rw [pderivE4_finset_sum Finset.univ fun α' _ => (hG_diff α α').fun_mul (hIn_diff α α')]
        exact Finset.sum_congr rfl fun α' _ => pderivE4_mul (hG_diff α α') (hIn_diff α α') lam
      have hpIn : ∀ α α' : Fin 4,
          pderivE4 lam (fun q =>
            genObserverInner4 g4 q (u q) (fun J => A q (Fin.cons α J))
              (fun J' => B q (Fin.cons α' J'))) p =
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J))
            (fun J' => B p (Fin.cons α' J')) +
          genObserverInner4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J')) +
          observerInnerDrift4 g4 u p lam
            (fun J => A p (Fin.cons α J))
            (fun J' => B p (Fin.cons α' J')) :=
        fun α α' =>
          pderivE4_genObserverInner4_eq hU hg4 hlor hp hu_diff lam
            (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J'))
      simp_rw [hrow, pderivE4_unitObserverInv4_eq hU hg4 hlor hp hu_diff lam, hpIn]
      have hslice_cov : ∀ (T : GenTensorField4 (r + 1)) (α : Fin 4) (J : Fin r → Fin 4),
          covDerivGen4 g4 (fun q J' => T q (Fin.cons α J')) p (Fin.cons lam J) =
            covDerivGen4 g4 T p (Fin.cons lam (Fin.cons α J)) +
              ∑ κ : Fin 4, christoffel4 g4 p κ lam α * T p (Fin.cons κ J) := by
        intro T α J
        rw [covDerivGen4_cons, covDerivGen4_cons, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hupd0 : ∀ κ : Fin 4,
            Function.update (Fin.cons α J : Fin (r + 1) → Fin 4) (0 : Fin (r + 1)) κ =
              (Fin.cons κ J : Fin (r + 1) → Fin 4) := by
          intro κ; ext m; cases m using Fin.cases <;> simp
        have hupds : ∀ (m : Fin r) (κ : Fin 4),
            Function.update (Fin.cons α J : Fin (r + 1) → Fin 4) m.succ κ =
              (Fin.cons α (Function.update J m κ) : Fin (r + 1) → Fin 4) := by
          intro m κ; ext s; cases s using Fin.cases with
          | zero => simp [Function.update_of_ne (Fin.succ_ne_zero m).symm]
          | succ s' =>
              by_cases hms : s' = m
              · subst hms; simp
              · have hne : s'.succ ≠ m.succ := fun h => hms (Fin.succ_inj.mp h)
                simp [Function.update_of_ne hne, Function.update_of_ne hms]
        simp_rw [hupd0, hupds]
        ring
      have hA_slice : ∀ α α' : Fin 4,
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J))
            (fun J' => B p (Fin.cons α' J')) =
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
            (fun J' => B p (Fin.cons α' J')) +
          ∑ κ : Fin 4, christoffel4 g4 p κ lam α *
            genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons κ J))
              (fun J' => B p (Fin.cons α' J')) := by
        intro α α'
        have hscA :
            (fun J : Fin r → Fin 4 =>
              covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J)) =
            (fun J : Fin r → Fin 4 =>
              covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)) +
                ∑ κ : Fin 4, christoffel4 g4 p κ lam α * A p (Fin.cons κ J)) :=
          funext (hslice_cov A α)
        rw [hscA, genObserverInner4_add_left, genObserverInner4_finset_sum_left]
        congr 1
        exact Finset.sum_congr rfl fun κ _ => genObserverInner4_smul_left _ _ _ _ _ _
      have hB_slice : ∀ α α' : Fin 4,
          genObserverInner4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J')) =
          genObserverInner4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) +
          ∑ κ : Fin 4, christoffel4 g4 p κ lam α' *
            genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
              (fun J' => B p (Fin.cons κ J')) := by
        intro α α'
        have hscB :
            (fun J' : Fin r → Fin 4 =>
              covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J')) =
            (fun J' : Fin r → Fin 4 =>
              covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J')) +
                ∑ κ : Fin 4, christoffel4 g4 p κ lam α' * B p (Fin.cons κ J')) :=
          funext (hslice_cov B α')
        rw [hscB, genObserverInner4_add_right hsym, genObserverInner4_finset_sum_right _ hsym]
        congr 1
        exact Finset.sum_congr rfl fun κ _ => genObserverInner4_smul_right hsym _ _ _ _
      simp_rw [hA_slice, hB_slice]
      rw [genObserverInner4_succ g4 p (u p) (fun I => covDerivGen4 g4 A p (Fin.cons lam I)) (B p),
          genObserverInner4_succ g4 p (u p) (A p) (fun I => covDerivGen4 g4 B p (Fin.cons lam I)),
          observerInnerDrift4_succ g4 u p lam (A p) (B p)]
      -- Keep rank-`r` `genObserverInner4` and `observerInnerDrift4` completely opaque via `let` / functions!
      obtain ⟨IAB, hIAB⟩ : ∃ IAB : Fin 4 → Fin 4 → ℝ,
          IAB = fun α α' =>
            genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
              (fun J' => B p (Fin.cons α' J')) := ⟨_, rfl⟩
      obtain ⟨DAB, hDAB⟩ : ∃ DAB : Fin 4 → Fin 4 → ℝ,
          DAB = fun α α' =>
            observerInnerDrift4 g4 u p lam (fun J => A p (Fin.cons α J))
              (fun J' => B p (Fin.cons α' J')) := ⟨_, rfl⟩
      obtain ⟨IA, hIA⟩ : ∃ IA : Fin 4 → Fin 4 → ℝ,
          IA = fun α α' =>
            genObserverInner4 g4 p (u p)
              (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
              (fun J' => B p (Fin.cons α' J')) := ⟨_, rfl⟩
      obtain ⟨IB, hIB⟩ : ∃ IB : Fin 4 → Fin 4 → ℝ,
          IB = fun α α' =>
            genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
              (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) := ⟨_, rfl⟩
      have hIAB_ap : ∀ α α', genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
          (fun J' => B p (Fin.cons α' J')) = IAB α α' := fun α α' => congrFun (congrFun hIAB.symm α) α'
      have hDAB_ap : ∀ α α', observerInnerDrift4 g4 u p lam (fun J => A p (Fin.cons α J))
          (fun J' => B p (Fin.cons α' J')) = DAB α α' := fun α α' => congrFun (congrFun hDAB.symm α) α'
      have hIA_ap : ∀ α α', genObserverInner4 g4 p (u p)
          (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
          (fun J' => B p (Fin.cons α' J')) = IA α α' := fun α α' => congrFun (congrFun hIA.symm α) α'
      have hIB_ap : ∀ α α', genObserverInner4 g4 p (u p) (fun J => A p (Fin.cons α J))
          (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) = IB α α' :=
        fun α α' => congrFun (congrFun hIB.symm α) α'
      simp_rw [hIAB_ap, hDAB_ap, hIA_ap, hIB_ap]
      -- Now only 3 `Fin 4` sums (`α, α', μ/ν/κ` = 64 terms!) over opaque `IAB, DAB, IA, IB`!
      simp only [Fin.sum_univ_four]
      ring

/-- Directional contraction bound on `observerInnerDrift4`:
`|∑_λ v^λ observerInnerDrift4 g4 u p λ A B| ≤ 4 r √(w^T G_u w) |A|_{G_u} |B|_{G_u}`. -/
lemma abs_directional_observerInnerDrift4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ}
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1)
    (v : Fin 4 → ℝ) :
    let w : Fin 4 → ℝ := fun α => ∑ lam : Fin 4, v lam * covDerivVec4 g4 u p lam α
    let w_norm : ℝ := Real.sqrt (dotProduct w ((unitObserverMetric4 g4 p (u p)).mulVec w))
    ∀ {r : ℕ} (A B : GenTensorVal4 r),
      |∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam A B| ≤
        (4 * (r : ℝ)) * w_norm *
          genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
  intro w w_norm r
  have hsym := hlor.symm p hp
  have hu_Gnorm :
      Real.sqrt (dotProduct (u p) ((unitObserverMetric4 g4 p (u p)).mulVec (u p))) = 1 := by
    have h1 : dotProduct (u p) ((unitObserverMetric4 g4 p (u p)).mulVec (u p)) =
        dotProduct (u p) ((g4 p).mulVec (u p)) + 2 * (dotProduct (u p) ((g4 p).mulVec (u p))) ^ 2 := by
      unfold unitObserverMetric4 unitObserverCovec4 Matrix.mulVec dotProduct
      simp only [Matrix.of_apply, Fin.sum_univ_four]; ring
    rw [h1, hunit]; norm_num
  have hcontract_norm : ∀ (z : Fin 4 → ℝ) {k : ℕ} (T : GenTensorVal4 (k + 1)),
      genObserverNorm4 g4 p (u p) (fun J => ∑ α : Fin 4, z α * T (Fin.cons α J)) ≤
        Real.sqrt (dotProduct z ((unitObserverMetric4 g4 p (u p)).mulVec z)) *
          genObserverNorm4 g4 p (u p) T := by
    intro z k T
    have hsq := genObserverNormSq4_contractHead_le hlor hp hunit z T
    have hz_nn := unitObserverMetric4_quad_nonneg hlor hp hunit z
    unfold genObserverNorm4
    rw [← Real.sqrt_mul hz_nn]
    exact Real.sqrt_le_sqrt hsq
  induction r with
  | zero =>
      intro A B
      simp [observerInnerDrift4]
  | succ k ih =>
      intro A B
      have hbilin_sum : ∀ {m : ℕ} (x y : Fin 4 → ℝ) (X Y : Fin 4 → GenTensorVal4 m),
          genObserverInner4 g4 p (u p)
            (fun J => ∑ α : Fin 4, x α * X α J)
            (fun J' => ∑ α' : Fin 4, y α' * Y α' J') =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (x α * y α') * genObserverInner4 g4 p (u p) (X α) (Y α') := by
        intro m x y X Y
        rw [genObserverInner4_finset_sum_left]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [genObserverInner4_smul_left, genObserverInner4_finset_sum_right _ hsym, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [genObserverInner4_smul_right hsym]
        ring
      have hsplit :
          (∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam A B) =
          2 * genObserverInner4 g4 p (u p)
                (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J))
                (fun J' => ∑ α' : Fin 4, u p α' * B (Fin.cons α' J')) +
          2 * genObserverInner4 g4 p (u p)
                (fun J => ∑ α : Fin 4, u p α * A (Fin.cons α J))
                (fun J' => ∑ α' : Fin 4, w α' * B (Fin.cons α' J')) +
          ∑ α : Fin 4, ∑ α' : Fin 4,
            unitObserverInv4 g4 p (u p) α α' *
              (∑ lam : Fin 4, v lam *
                observerInnerDrift4 g4 u p lam
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))) := by
        rw [hbilin_sum w (u p) (fun α J => A (Fin.cons α J)) (fun α' J' => B (Fin.cons α' J')),
            hbilin_sum (u p) w (fun α J => A (Fin.cons α J)) (fun α' J' => B (Fin.cons α' J'))]
        simp_rw [observerInnerDrift4_succ g4 u p _ A B]
        obtain ⟨IAB, hIAB⟩ : ∃ IAB : Fin 4 → Fin 4 → ℝ,
            IAB = fun α α' =>
              genObserverInner4 g4 p (u p) (fun J => A (Fin.cons α J))
                (fun J' => B (Fin.cons α' J')) := ⟨_, rfl⟩
        obtain ⟨DAB, hDAB⟩ : ∃ DAB : Fin 4 → Fin 4 → Fin 4 → ℝ,
            DAB = fun lam α α' =>
              observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J))
                (fun J' => B (Fin.cons α' J')) := ⟨_, rfl⟩
        have hI : ∀ α α', genObserverInner4 g4 p (u p) (fun J => A (Fin.cons α J))
            (fun J' => B (Fin.cons α' J')) = IAB α α' :=
          fun α α' => congrFun (congrFun hIAB.symm α) α'
        have hD : ∀ lam α α', observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J))
            (fun J' => B (Fin.cons α' J')) = DAB lam α α' :=
          fun lam α α' => congrFun (congrFun (congrFun hDAB.symm lam) α) α'
        simp_rw [hI, hD]
        dsimp only [w]
        simp only [Fin.sum_univ_four]
        ring
      have hterm1 :
          |genObserverInner4 g4 p (u p)
            (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J))
            (fun J' => ∑ α' : Fin 4, u p α' * B (Fin.cons α' J'))| ≤
          w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        calc |genObserverInner4 g4 p (u p) _ _|
            ≤ genObserverNorm4 g4 p (u p) (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J)) *
                genObserverNorm4 g4 p (u p) (fun J' => ∑ α' : Fin 4, u p α' * B (Fin.cons α' J')) :=
              abs_genObserverInner4_le hlor hp hunit _ _
          _ ≤ (w_norm * genObserverNorm4 g4 p (u p) A) *
                (1 * genObserverNorm4 g4 p (u p) B) := by
              refine mul_le_mul (hcontract_norm w A) ?_
                (genObserverNorm4_nonneg _ _ _ _)
                (mul_nonneg (Real.sqrt_nonneg _) (genObserverNorm4_nonneg _ _ _ _))
              simpa [hu_Gnorm] using hcontract_norm (u p) B
          _ = w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by ring
      have hterm2 :
          |genObserverInner4 g4 p (u p)
            (fun J => ∑ α : Fin 4, u p α * A (Fin.cons α J))
            (fun J' => ∑ α' : Fin 4, w α' * B (Fin.cons α' J'))| ≤
          w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        calc |genObserverInner4 g4 p (u p) _ _|
            ≤ genObserverNorm4 g4 p (u p) (fun J => ∑ α : Fin 4, u p α * A (Fin.cons α J)) *
                genObserverNorm4 g4 p (u p) (fun J' => ∑ α' : Fin 4, w α' * B (Fin.cons α' J')) :=
              abs_genObserverInner4_le hlor hp hunit _ _
          _ ≤ (1 * genObserverNorm4 g4 p (u p) A) *
                (w_norm * genObserverNorm4 g4 p (u p) B) := by
              refine mul_le_mul ?_ (hcontract_norm w B)
                (genObserverNorm4_nonneg _ _ _ _)
                (mul_nonneg zero_le_one (genObserverNorm4_nonneg _ _ _ _))
              simpa [hu_Gnorm] using hcontract_norm (u p) A
          _ = w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by ring
      have hterm3 :
          |∑ α : Fin 4, ∑ α' : Fin 4,
            unitObserverInv4 g4 p (u p) α α' *
              (∑ lam : Fin 4, v lam *
                observerInnerDrift4 g4 u p lam
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')))| ≤
          (4 * (k : ℝ)) * w_norm *
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
        obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
        let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
        have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
          intro α β
          simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using
            congrFun (congrFun hEEt.symm α) β
        have hdrift_bilin : ∀ (a : Fin 4) (lam : Fin 4),
            (∑ α : Fin 4, ∑ α' : Fin 4,
              Em α a * Em α' a *
                observerInnerDrift4 g4 u p lam
                  (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J'))) =
            observerInnerDrift4 g4 u p lam
              (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J))
              (fun J' => ∑ α' : Fin 4, Em α' a * B (Fin.cons α' J')) := by
          intro a lam
          clear hsplit hterm1 hterm2 ih
          have hgen : ∀ {m : ℕ} (X Y : Fin 4 → GenTensorVal4 m),
              (∑ α : Fin 4, ∑ α' : Fin 4,
                Em α a * Em α' a * observerInnerDrift4 g4 u p lam (X α) (Y α')) =
              observerInnerDrift4 g4 u p lam
                (fun J => ∑ α : Fin 4, Em α a * X α J)
                (fun J' => ∑ α' : Fin 4, Em α' a * Y α' J') := by
            intro m
            induction m with
            | zero =>
                intro X Y; simp [observerInnerDrift4]
            | succ m' ihm =>
                intro X Y
                simp_rw [observerInnerDrift4_succ g4 u p lam]
                have hpart1 : ∀ β β' : Fin 4,
                    genObserverInner4 g4 p (u p)
                      (fun J => ∑ α : Fin 4, Em α a * X α (Fin.cons β J))
                      (fun J' => ∑ α' : Fin 4, Em α' a * Y α' (Fin.cons β' J')) =
                    ∑ α : Fin 4, ∑ α' : Fin 4,
                      (Em α a * Em α' a) *
                        genObserverInner4 g4 p (u p)
                          (fun J => X α (Fin.cons β J))
                          (fun J' => Y α' (Fin.cons β' J')) :=
                  fun β β' => hbilin_sum (fun α => Em α a) (fun α' => Em α' a)
                    (fun α J => X α (Fin.cons β J)) (fun α' J' => Y α' (Fin.cons β' J'))
                have hpart2 : ∀ β β' : Fin 4,
                    observerInnerDrift4 g4 u p lam
                      (fun J => ∑ α : Fin 4, Em α a * X α (Fin.cons β J))
                      (fun J' => ∑ α' : Fin 4, Em α' a * Y α' (Fin.cons β' J')) =
                    ∑ α : Fin 4, ∑ α' : Fin 4,
                      Em α a * Em α' a *
                        observerInnerDrift4 g4 u p lam
                          (fun J => X α (Fin.cons β J))
                          (fun J' => Y α' (Fin.cons β' J')) :=
                  fun β β' => (ihm (fun α J => X α (Fin.cons β J))
                    (fun α' J' => Y α' (Fin.cons β' J'))).symm
                simp_rw [hpart1, hpart2]
                obtain ⟨IXY, hIXY⟩ : ∃ IXY : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
                    IXY = fun α α' β β' =>
                      genObserverInner4 g4 p (u p) (fun J => X α (Fin.cons β J))
                        (fun J' => Y α' (Fin.cons β' J')) := ⟨_, rfl⟩
                obtain ⟨DXY, hDXY⟩ : ∃ DXY : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
                    DXY = fun α α' β β' =>
                      observerInnerDrift4 g4 u p lam (fun J => X α (Fin.cons β J))
                        (fun J' => Y α' (Fin.cons β' J')) := ⟨_, rfl⟩
                have hI_ap : ∀ α α' β β',
                    genObserverInner4 g4 p (u p) (fun J => X α (Fin.cons β J))
                      (fun J' => Y α' (Fin.cons β' J')) = IXY α α' β β' :=
                  fun α α' β β' => congrFun (congrFun (congrFun (congrFun hIXY.symm α) α') β) β'
                have hD_ap : ∀ α α' β β',
                    observerInnerDrift4 g4 u p lam (fun J => X α (Fin.cons β J))
                      (fun J' => Y α' (Fin.cons β' J')) = DXY α α' β β' :=
                  fun α α' β β' => congrFun (congrFun (congrFun (congrFun hDXY.symm α) α') β) β'
                simp_rw [hI_ap, hD_ap]
                -- Swap `(α, α')` with `(β, β')` via `Finset.sum_comm` (zero `Fin.sum_univ_four`!)
                have hswap4 : ∀ (C : Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
                    (∑ α : Fin 4, ∑ α' : Fin 4,
                      Em α a * Em α' a * (∑ β : Fin 4, ∑ β' : Fin 4, C β β' * F α α' β β')) =
                    ∑ β : Fin 4, ∑ β' : Fin 4,
                      C β β' * (∑ α : Fin 4, ∑ α' : Fin 4, Em α a * Em α' a * F α α' β β') := by
                  intro C F
                  trans (∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4,
                      Em α a * Em α' a * (C β β' * F α α' β β'))
                  · refine Finset.sum_congr rfl fun α _ => ?_
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun β _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun β' _ => ?_
                    simp_rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun α _ =>
                      Finset.sum_congr rfl fun α' _ => by ring
                simp_rw [mul_add, Finset.sum_add_distrib]
                congr 1
                · exact hswap4 _ IXY
                · exact hswap4 _ DXY
          exact hgen (fun α J => A (Fin.cons α J)) (fun α' J' => B (Fin.cons α' J'))
        have hdiag_a :
            (∑ α : Fin 4, ∑ α' : Fin 4,
              unitObserverInv4 g4 p (u p) α α' *
                (∑ lam : Fin 4, v lam *
                  observerInnerDrift4 g4 u p lam
                    (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')))) =
            ∑ a : Fin 4, ∑ lam : Fin 4, v lam *
              observerInnerDrift4 g4 u p lam
                (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J))
                (fun J' => ∑ α' : Fin 4, Em α' a * B (Fin.cons α' J')) := by
          simp_rw [hH]
          obtain ⟨DAB, hDAB⟩ : ∃ DAB : Fin 4 → Fin 4 → Fin 4 → ℝ,
              DAB = fun lam α α' =>
                observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J))
                  (fun J' => B (Fin.cons α' J')) := ⟨_, rfl⟩
          have hD_ap : ∀ lam α α', observerInnerDrift4 g4 u p lam (fun J => A (Fin.cons α J))
              (fun J' => B (Fin.cons α' J')) = DAB lam α α' :=
            fun lam α α' => congrFun (congrFun (congrFun hDAB.symm lam) α) α'
          trans (∑ a : Fin 4, ∑ lam : Fin 4, v lam *
              (∑ α : Fin 4, ∑ α' : Fin 4,
                Em α a * Em α' a * DAB lam α α'))
          · simp_rw [hD_ap]
            simp only [Fin.sum_univ_four]; ring
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun lam _ => ?_
            simp_rw [← hD_ap]
            rw [hdrift_bilin a lam]
        rw [hdiag_a]
        let Aa : Fin 4 → GenTensorVal4 k := fun a J => ∑ α : Fin 4, Em α a * A (Fin.cons α J)
        let Ba : Fin 4 → GenTensorVal4 k := fun a J' => ∑ α' : Fin 4, Em α' a * B (Fin.cons α' J')
        have hsum_A : (∑ a : Fin 4, (genObserverNorm4 g4 p (u p) (Aa a)) ^ 2) =
            (genObserverNorm4 g4 p (u p) A) ^ 2 := by
          simp_rw [genObserverNorm4_sq hlor hp hunit]
          unfold genObserverNormSq4 genObserverInner4
          rw [genMatrixInner4_eq_frame_sum _ Em hH A A, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [genMatrixInner4_eq_frame_sum _ Em hH (Aa a) (Aa a)]
          refine Finset.sum_congr rfl fun J _ => ?_
          have hlin : genFrameTransform4 Em (Aa a) J = genFrameTransform4 Em A (Fin.cons a J) := by
            dsimp [Aa]
            rw [genFrameTransform4_finset_sum]
            simp_rw [genFrameTransform4_smul]
            rw [genFrameTransform4_cons]
          rw [hlin]
        have hsum_B : (∑ a : Fin 4, (genObserverNorm4 g4 p (u p) (Ba a)) ^ 2) =
            (genObserverNorm4 g4 p (u p) B) ^ 2 := by
          simp_rw [genObserverNorm4_sq hlor hp hunit]
          unfold genObserverNormSq4 genObserverInner4
          rw [genMatrixInner4_eq_frame_sum _ Em hH B B, sum_fin_fun_succ4]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [genMatrixInner4_eq_frame_sum _ Em hH (Ba a) (Ba a)]
          refine Finset.sum_congr rfl fun J _ => ?_
          have hlin : genFrameTransform4 Em (Ba a) J = genFrameTransform4 Em B (Fin.cons a J) := by
            dsimp [Ba]
            rw [genFrameTransform4_finset_sum]
            simp_rw [genFrameTransform4_smul]
            rw [genFrameTransform4_cons]
          rw [hlin]
        have hcs_a :
            (∑ a : Fin 4, genObserverNorm4 g4 p (u p) (Aa a) * genObserverNorm4 g4 p (u p) (Ba a)) ≤
            genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
          calc ∑ a : Fin 4, genObserverNorm4 g4 p (u p) (Aa a) * genObserverNorm4 g4 p (u p) (Ba a)
              ≤ Real.sqrt (∑ a : Fin 4, (genObserverNorm4 g4 p (u p) (Aa a)) ^ 2) *
                  Real.sqrt (∑ a : Fin 4, (genObserverNorm4 g4 p (u p) (Ba a)) ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
            _ = genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
                rw [hsum_A, hsum_B,
                    Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _),
                    Real.sqrt_sq (genObserverNorm4_nonneg _ _ _ _)]
        calc |∑ a : Fin 4, ∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (Aa a) (Ba a)|
            ≤ ∑ a : Fin 4, |∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (Aa a) (Ba a)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin 4, ((4 * (k : ℝ)) * w_norm *
                genObserverNorm4 g4 p (u p) (Aa a) * genObserverNorm4 g4 p (u p) (Ba a)) :=
              Finset.sum_le_sum fun a _ => ih (Aa a) (Ba a)
          _ = ((4 * (k : ℝ)) * w_norm) *
                ∑ a : Fin 4, genObserverNorm4 g4 p (u p) (Aa a) * genObserverNorm4 g4 p (u p) (Ba a) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ((4 * (k : ℝ)) * w_norm) *
                (genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) :=
              mul_le_mul_of_nonneg_left hcs_a (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          _ = (4 * (k : ℝ)) * w_norm *
                genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by ring
      rw [hsplit]
      have habs_add : ∀ x y z : ℝ, |2 * x + 2 * y + z| ≤ 2 * |x| + 2 * |y| + |z| := by
        intro x y z
        calc |2 * x + 2 * y + z|
            ≤ |2 * x + 2 * y| + |z| := abs_add_le _ _
          _ ≤ |2 * x| + |2 * y| + |z| := by linarith [abs_add_le (2 * x) (2 * y)]
          _ = 2 * |x| + 2 * |y| + |z| := by simp [abs_mul]
      calc |2 * genObserverInner4 g4 p (u p) _ _ + 2 * genObserverInner4 g4 p (u p) _ _ + _|
          ≤ 2 * |genObserverInner4 g4 p (u p)
                (fun J => ∑ α : Fin 4, w α * A (Fin.cons α J))
                (fun J' => ∑ α' : Fin 4, u p α' * B (Fin.cons α' J'))| +
            2 * |genObserverInner4 g4 p (u p)
                (fun J => ∑ α : Fin 4, u p α * A (Fin.cons α J))
                (fun J' => ∑ α' : Fin 4, w α' * B (Fin.cons α' J'))| +
            |∑ α : Fin 4, ∑ α' : Fin 4, _ * _| := habs_add _ _ _
        _ ≤ 2 * (w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) +
            2 * (w_norm * genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B) +
            (4 * (k : ℝ)) * w_norm *
              genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
            linarith [hterm1, hterm2, hterm3]
        _ = (4 * ((k + 1 : ℕ) : ℝ)) * w_norm *
              genObserverNorm4 g4 p (u p) A * genObserverNorm4 g4 p (u p) B := by
            push_cast; ring

/-- General unit-observer deformation norm
`|∇u|_{G_u} = √(∑_{α,β,μ,ν} G_u^{αβ} (G_u)_{μν} (∇_α u)^μ (∇_β u)^ν)`. -/
def unitObserverDeformationNorm4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) : ℝ :=
  Real.sqrt
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      unitObserverInv4 g4 p (u p) α β *
        unitObserverMetric4 g4 p (u p) μ ν *
        covDerivVec4 g4 u p α μ *
        covDerivVec4 g4 u p β ν)

lemma unitObserverDeformationNorm4_eq_observerDeformationNorm4
    (g4 : Sym2Field4) (p : SpacetimePt4) :
    unitObserverDeformationNorm4 g4 (admObserverVec4 g4) p = observerDeformationNorm4 g4 p := by
  unfold unitObserverDeformationNorm4 observerDeformationNorm4 observerDeformationNormSq4
  rw [unitObserverInv4_eq_observerRiemannianInv4, unitObserverMetric4_eq_observerRiemannianMetric4]

/-- **Christoffel-Free Directional Derivative Bound for Arbitrary-Rank Scalar Norms `|A|_{G_u}²`**:
For any `C¹` Lorentzian metric `g4` on open `U`, any differentiable unit timelike field `u` at
`p ∈ U`, any differentiable `(0, r)` tensor field `A`, and any direction vector `v : Fin 4 → ℝ`,
`|∑_λ v^λ ∂_λ (|A|_{G_u}²)(p)| ≤
   2 √(v^T G_u v) |∇A(p)|_{G_u} |A(p)|_{G_u} + 4 r √(v^T G_u v) |∇u(p)|_{G_u} |A(p)|_{G_u}²`. -/
theorem directional_pderiv_genObserverNormSq4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1)
    {r : ℕ} {A : GenTensorField4 r}
    (hA_diff : ∀ I : Fin r → Fin 4, DifferentiableAt ℝ (fun q => A q I) p)
    (v : Fin 4 → ℝ) :
    |∑ lam : Fin 4, v lam * pderivE4 lam (fun q => genObserverNormSq4 g4 q (u q) (A q)) p| ≤
      2 * Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
        genObserverNorm4 g4 p (u p) (covDerivGen4 g4 A p) *
        genObserverNorm4 g4 p (u p) (A p) +
      (4 * (r : ℝ)) * Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
        unitObserverDeformationNorm4 g4 u p *
        (genObserverNorm4 g4 p (u p) (A p)) ^ 2 := by
  have hsym := hlor.symm p hp
  have hpt : ∀ lam : Fin 4,
      pderivE4 lam (fun q => genObserverNormSq4 g4 q (u q) (A q)) p =
        2 * genObserverInner4 g4 p (u p) (fun I => covDerivGen4 g4 A p (Fin.cons lam I)) (A p) +
          observerInnerDrift4 g4 u p lam (A p) (A p) := by
    intro lam
    have h1 := pderivE4_genObserverInner4_eq hU hg4 hlor hp hu_diff lam hA_diff hA_diff
    change pderivE4 lam (fun q => genObserverInner4 g4 q (u q) (A q) (A q)) p = _
    rw [h1, genObserverInner4_symm hsym (A p) (fun I => covDerivGen4 g4 A p (Fin.cons lam I))]
    ring
  simp_rw [hpt, mul_add, Finset.sum_add_distrib]
  have hsum_cov :
      (∑ lam : Fin 4, v lam *
        (2 * genObserverInner4 g4 p (u p) (fun I => covDerivGen4 g4 A p (Fin.cons lam I)) (A p))) =
      2 * genObserverInner4 g4 p (u p)
        (fun I => ∑ lam : Fin 4, v lam * covDerivGen4 g4 A p (Fin.cons lam I)) (A p) := by
    rw [genObserverInner4_finset_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [genObserverInner4_smul_left]
    ring
  have hv_nn := unitObserverMetric4_quad_nonneg hlor hp hunit v
  have hvA_norm :
      genObserverNorm4 g4 p (u p)
        (fun I => ∑ lam : Fin 4, v lam * covDerivGen4 g4 A p (Fin.cons lam I)) ≤
      Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
        genObserverNorm4 g4 p (u p) (covDerivGen4 g4 A p) := by
    have hsq := genObserverNormSq4_contractHead_le hlor hp hunit v (covDerivGen4 g4 A p)
    unfold genObserverNorm4
    rw [← Real.sqrt_mul hv_nn]
    exact Real.sqrt_le_sqrt hsq
  have hbound1 :
      |2 * genObserverInner4 g4 p (u p)
        (fun I => ∑ lam : Fin 4, v lam * covDerivGen4 g4 A p (Fin.cons lam I)) (A p)| ≤
      2 * Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
        genObserverNorm4 g4 p (u p) (covDerivGen4 g4 A p) *
        genObserverNorm4 g4 p (u p) (A p) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |genObserverInner4 g4 p (u p) _ (A p)|
        ≤ 2 * (genObserverNorm4 g4 p (u p)
            (fun I => ∑ lam : Fin 4, v lam * covDerivGen4 g4 A p (Fin.cons lam I)) *
            genObserverNorm4 g4 p (u p) (A p)) :=
          mul_le_mul_of_nonneg_left (abs_genObserverInner4_le hlor hp hunit _ _) (by norm_num)
      _ ≤ 2 * ((Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
            genObserverNorm4 g4 p (u p) (covDerivGen4 g4 A p)) *
            genObserverNorm4 g4 p (u p) (A p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hvA_norm (genObserverNorm4_nonneg _ _ _ _)) (by norm_num)
      _ = _ := by ring
  let w : Fin 4 → ℝ := fun α => ∑ lam : Fin 4, v lam * covDerivVec4 g4 u p lam α
  have hw_le :
      Real.sqrt (dotProduct w ((unitObserverMetric4 g4 p (u p)).mulVec w)) ≤
        Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
          unitObserverDeformationNorm4 g4 u p := by
    obtain ⟨E, hE_unit, _, hEEt, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
    have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
    have hGu_Einv : unitObserverMetric4 g4 p (u p) = (E⁻¹)ᵀ * E⁻¹ := by
      have hEt_inv : (E⁻¹)ᵀ * Eᵀ = 1 := by
        rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
      calc unitObserverMetric4 g4 p (u p)
          = 1 * unitObserverMetric4 g4 p (u p) * 1 := by simp
        _ = ((E⁻¹)ᵀ * Eᵀ) * unitObserverMetric4 g4 p (u p) * (E * E⁻¹) := by
            rw [hEt_inv, hEEinv]
        _ = (E⁻¹)ᵀ * (Eᵀ * unitObserverMetric4 g4 p (u p) * E) * E⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (E⁻¹)ᵀ * 1 * E⁻¹ := by rw [hEtGE]
        _ = (E⁻¹)ᵀ * E⁻¹ := by rw [Matrix.mul_one]
    have hGnorm_vec : ∀ z : Fin 4 → ℝ,
        dotProduct z ((unitObserverMetric4 g4 p (u p)).mulVec z) =
          ∑ b : Fin 4, ((E⁻¹.mulVec z) b) ^ 2 := by
      intro z
      rw [hGu_Einv]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    obtain ⟨vt, hvt_def⟩ : ∃ vt : Fin 4 → ℝ, vt = E⁻¹.mulVec v := ⟨_, rfl⟩
    have hvE : v = E.mulVec vt := by
      rw [hvt_def, Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
    obtain ⟨M, hM_def⟩ : ∃ M : Fin 4 → Fin 4 → ℝ,
        M = fun a b =>
          ∑ lam : Fin 4, ∑ μ : Fin 4, E lam a * (E⁻¹ b μ) * covDerivVec4 g4 u p lam μ := ⟨_, rfl⟩
    have hw_frame : ∀ b : Fin 4, (E⁻¹.mulVec w) b = ∑ a : Fin 4, vt a * M a b := by
      intro b
      dsimp [w]
      rw [hvE, hM_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hdef_sq :
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          unitObserverInv4 g4 p (u p) α β *
            unitObserverMetric4 g4 p (u p) μ ν *
            covDerivVec4 g4 u p α μ *
            covDerivVec4 g4 u p β ν) =
        ∑ a : Fin 4, ∑ b : Fin 4, (M a b) ^ 2 := by
      let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
      let Finv : Fin 4 → Fin 4 → ℝ := fun μ b => E⁻¹ b μ
      have hGinv_E : ∀ α β : Fin 4,
          unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
        intro α β
        simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using
          congrFun (congrFun hEEt.symm α) β
      have hGu_entry : ∀ μ ν : Fin 4,
          unitObserverMetric4 g4 p (u p) μ ν = ∑ b : Fin 4, Finv μ b * Finv ν b := by
        intro μ ν
        have h := congrFun (congrFun hGu_Einv μ) ν
        simpa [Finv, Matrix.mul_apply, Matrix.transpose_apply] using h
      -- First peel `(α, β)` with `unitObserverMetric4` kept intact as an atom!
      simp_rw [hGinv_E]
      trans (∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          unitObserverMetric4 g4 p (u p) μ ν *
            (∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ) *
            (∑ β : Fin 4, Em β a * covDerivVec4 g4 u p β ν))
      · trans (∑ μ : Fin 4, ∑ ν : Fin 4,
            unitObserverMetric4 g4 p (u p) μ ν *
              (∑ α : Fin 4, ∑ β : Fin 4,
                (∑ a : Fin 4, Em α a * Em β a) *
                  (covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν)))
        · trans (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
              (∑ a : Fin 4, Em α a * Em β a) *
                unitObserverMetric4 g4 p (u p) μ ν *
                covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν)
          · refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => by ring
        · have h64_1 : ∀ μ ν : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4,
                (∑ a : Fin 4, Em α a * Em β a) *
                  (covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν)) =
              ∑ a : Fin 4,
                (∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ) *
                (∑ β : Fin 4, Em β a * covDerivVec4 g4 u p β ν) := by
            intro μ ν
            simp only [Fin.sum_univ_four]; ring
          simp_rw [h64_1]
          have hmul_a : ∀ μ ν : Fin 4,
              unitObserverMetric4 g4 p (u p) μ ν *
                (∑ a : Fin 4,
                  (∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ) *
                  (∑ β : Fin 4, Em β a * covDerivVec4 g4 u p β ν)) =
              ∑ a : Fin 4,
                unitObserverMetric4 g4 p (u p) μ ν *
                  ((∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ) *
                   (∑ β : Fin 4, Em β a * covDerivVec4 g4 u p β ν)) :=
            fun _ _ => Finset.mul_sum _ _ _
          simp_rw [hmul_a]
          trans (∑ μ : Fin 4, ∑ a : Fin 4, ∑ ν : Fin 4,
              unitObserverMetric4 g4 p (u p) μ ν *
                ((∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ) *
                 (∑ β : Fin 4, Em β a * covDerivVec4 g4 u p β ν)))
          · exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun ν _ => by ring
      · simp_rw [hGu_entry]
        refine Finset.sum_congr rfl fun a _ => ?_
        let Xa : Fin 4 → ℝ := fun μ => ∑ α : Fin 4, Em α a * covDerivVec4 g4 u p α μ
        have h64_2 : (∑ μ : Fin 4, ∑ ν : Fin 4,
              (∑ b : Fin 4, Finv μ b * Finv ν b) * Xa μ * Xa ν) =
            ∑ b : Fin 4, (∑ μ : Fin 4, Finv μ b * Xa μ) ^ 2 := by
          simp only [Fin.sum_univ_four]; ring
        rw [h64_2]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hMb : (∑ μ : Fin 4, Finv μ b * Xa μ) = M a b := by
          rw [hM_def]; dsimp [Xa, Em, Finv]
          trans (∑ μ : Fin 4, ∑ α : Fin 4, E α a * E⁻¹ b μ * covDerivVec4 g4 u p α μ)
          · refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
          · exact Finset.sum_comm
        rw [hMb]
    have hw_sq_le :
        dotProduct w ((unitObserverMetric4 g4 p (u p)).mulVec w) ≤
          dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v) *
            (∑ a : Fin 4, ∑ b : Fin 4, (M a b) ^ 2) := by
      rw [hGnorm_vec w, hGnorm_vec v, ← hvt_def]
      simp_rw [hw_frame]
      have hrhs_M :
          (∑ b : Fin 4, (vt b) ^ 2) * (∑ a : Fin 4, ∑ b : Fin 4, (M a b) ^ 2) =
          ∑ b : Fin 4, (∑ a : Fin 4, (vt a) ^ 2) * (∑ a : Fin 4, (M a b) ^ 2) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun a b => (M a b) ^ 2), Finset.mul_sum]
      rw [hrhs_M]
      refine Finset.sum_le_sum fun b _ => ?_
      have hcs4 :
          (∑ a : Fin 4, (vt a) ^ 2) * (∑ a : Fin 4, (M a b) ^ 2) -
            (∑ a : Fin 4, vt a * M a b) ^ 2 =
          (vt 0 * M 1 b - vt 1 * M 0 b) ^ 2 + (vt 0 * M 2 b - vt 2 * M 0 b) ^ 2 +
          (vt 0 * M 3 b - vt 3 * M 0 b) ^ 2 + (vt 1 * M 2 b - vt 2 * M 1 b) ^ 2 +
          (vt 1 * M 3 b - vt 3 * M 1 b) ^ 2 + (vt 2 * M 3 b - vt 3 * M 2 b) ^ 2 := by
        simp only [Fin.sum_univ_four]; ring
      have hpos : 0 ≤
          (vt 0 * M 1 b - vt 1 * M 0 b) ^ 2 + (vt 0 * M 2 b - vt 2 * M 0 b) ^ 2 +
          (vt 0 * M 3 b - vt 3 * M 0 b) ^ 2 + (vt 1 * M 2 b - vt 2 * M 1 b) ^ 2 +
          (vt 1 * M 3 b - vt 3 * M 1 b) ^ 2 + (vt 2 * M 3 b - vt 3 * M 2 b) ^ 2 := by positivity
      linarith
    unfold unitObserverDeformationNorm4
    rw [hdef_sq, ← Real.sqrt_mul hv_nn]
    exact Real.sqrt_le_sqrt hw_sq_le
  have hbound2 :
      |∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (A p) (A p)| ≤
        (4 * (r : ℝ)) * Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
          unitObserverDeformationNorm4 g4 u p *
          (genObserverNorm4 g4 p (u p) (A p)) ^ 2 := by
    have hdr := abs_directional_observerInnerDrift4_le hlor hp hunit v (A p) (A p)
    calc |∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (A p) (A p)|
        ≤ (4 * (r : ℝ)) * Real.sqrt (dotProduct w ((unitObserverMetric4 g4 p (u p)).mulVec w)) *
            genObserverNorm4 g4 p (u p) (A p) * genObserverNorm4 g4 p (u p) (A p) := hdr
      _ ≤ (4 * (r : ℝ)) *
            (Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
              unitObserverDeformationNorm4 g4 u p) *
            genObserverNorm4 g4 p (u p) (A p) * genObserverNorm4 g4 p (u p) (A p) := by
          have hA2_nn : 0 ≤ genObserverNorm4 g4 p (u p) (A p) :=
            genObserverNorm4_nonneg _ _ _ _
          have h1 : (4 * (r : ℝ)) *
                Real.sqrt (dotProduct w ((unitObserverMetric4 g4 p (u p)).mulVec w)) ≤
              (4 * (r : ℝ)) *
                (Real.sqrt (dotProduct v ((unitObserverMetric4 g4 p (u p)).mulVec v)) *
                  unitObserverDeformationNorm4 g4 u p) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA2_nn) hA2_nn
      _ = _ := by ring
  rw [hsum_cov]
  calc |2 * genObserverInner4 g4 p (u p) _ (A p) + ∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (A p) (A p)|
      ≤ |2 * genObserverInner4 g4 p (u p) _ (A p)| +
          |∑ lam : Fin 4, v lam * observerInnerDrift4 g4 u p lam (A p) (A p)| := abs_add_le _ _
    _ ≤ _ := add_le_add hbound1 hbound2

/-! ### 3. Tensor combinators, iterated covariant Riemann tensors, commuted vacuum Bianchi bounds, and ranked Maxwell stress divergence -/

/-- Explicit multilinear product expansion of `genFrameTransform4`. -/
lemma genFrameTransform4_eq_sum_prod (Em : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (A : GenTensorVal4 r) (K : Fin r → Fin 4),
      genFrameTransform4 Em A K =
        ∑ I : Fin r → Fin 4, (∏ m : Fin r, Em (I m) (K m)) * A I
  | 0, A, _ => by
      rw [Fintype.sum_unique]
      simp only [genFrameTransform4, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg A (Subsingleton.elim _ _)
  | r + 1, A, K => by
      simp only [genFrameTransform4]
      rw [sum_fin_fun_succ4]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [genFrameTransform4_eq_sum_prod Em (fun J => A (Fin.cons α J)) (Fin.tail K),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring

/-- Slot reindexing / permutation of a pointwise `(0, r₁)` tensor along `σ : Fin r₁ ≃ Fin r₂`. -/
def reindexVal4 {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorVal4 r₁) :
    GenTensorVal4 r₂ :=
  fun I => A (I ∘ σ)

/-- Slot reindexing / permutation of a `(0, r₁)` tensor field along `σ : Fin r₁ ≃ Fin r₂`. -/
def reindexGen4 {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorField4 r₁) :
    GenTensorField4 r₂ :=
  fun p => reindexVal4 σ (A p)

lemma genFrameTransform4_reindexVal4 (Em : Fin 4 → Fin 4 → ℝ)
    {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorVal4 r₁) (K : Fin r₂ → Fin 4) :
    genFrameTransform4 Em (reindexVal4 σ A) K = genFrameTransform4 Em A (K ∘ σ) := by
  rw [genFrameTransform4_eq_sum_prod, genFrameTransform4_eq_sum_prod]
  let eI : (Fin r₂ → Fin 4) ≃ (Fin r₁ → Fin 4) :=
    { toFun := fun I => I ∘ σ
      invFun := fun J => J ∘ σ.symm
      left_inv := fun I => by ext k; simp
      right_inv := fun J => by ext k; simp }
  rw [← Equiv.sum_comp eI]
  refine Finset.sum_congr rfl fun I _ => ?_
  dsimp [eI, reindexVal4]
  congr 1
  rw [← Equiv.prod_comp σ]

lemma genObserverNormSq4_reindexVal4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorVal4 r₁) :
    genObserverNormSq4 g4 p u (reindexVal4 σ A) = genObserverNormSq4 g4 p u A := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  unfold genObserverNormSq4 genObserverInner4
  rw [genMatrixInner4_eq_frame_sum _ Em hH (reindexVal4 σ A) (reindexVal4 σ A),
      genMatrixInner4_eq_frame_sum _ Em hH A A]
  simp_rw [genFrameTransform4_reindexVal4]
  let eK : (Fin r₂ → Fin 4) ≃ (Fin r₁ → Fin 4) :=
    { toFun := fun K => K ∘ σ
      invFun := fun J => J ∘ σ.symm
      left_inv := fun K => by ext k; simp
      right_inv := fun J => by ext k; simp }
  rw [← Equiv.sum_comp eK]
  rfl

lemma genObserverNorm4_reindexVal4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorVal4 r₁) :
    genObserverNorm4 g4 p u (reindexVal4 σ A) = genObserverNorm4 g4 p u A := by
  unfold genObserverNorm4
  rw [genObserverNormSq4_reindexVal4 hlor hp hunit σ A]

/-- Lift an index equivalence `σ : Fin r₁ ≃ Fin r₂` across a prepended differentiation slot `0`. -/
def liftHeadEquiv4 {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) :
    Fin (r₁ + 1) ≃ Fin (r₂ + 1) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv := fun m => by cases m using Fin.cases <;> simp
  right_inv := fun m => by cases m using Fin.cases <;> simp

lemma covDerivGen4_reindexGen4 (g4 : Sym2Field4)
    {r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) (A : GenTensorField4 r₁) (p : SpacetimePt4) :
    covDerivGen4 g4 (reindexGen4 σ A) p =
      reindexVal4 (liftHeadEquiv4 σ) (covDerivGen4 g4 A p) := by
  ext I
  have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
  rw [hI]
  set lam := I 0
  set J := Fin.tail I
  have hcomp : ((Fin.cons lam J : Fin (r₂ + 1) → Fin 4) ∘ liftHeadEquiv4 σ) =
      (Fin.cons lam (J ∘ σ) : Fin (r₁ + 1) → Fin 4) := by
    ext m; cases m using Fin.cases <;> rfl
  change covDerivGen4 g4 (reindexGen4 σ A) p (Fin.cons lam J) =
    covDerivGen4 g4 A p ((Fin.cons lam J : Fin (r₂ + 1) → Fin 4) ∘ liftHeadEquiv4 σ)
  rw [hcomp, covDerivGen4_cons, covDerivGen4_cons]
  dsimp [reindexGen4, reindexVal4]
  congr 1
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hupd : (Function.update J (σ k₁) κ ∘ σ) = Function.update (J ∘ σ) k₁ κ := by
    ext m
    by_cases hm : m = k₁
    · subst hm; simp
    · have hne : σ m ≠ σ k₁ := σ.injective.ne hm
      simp [Function.update_of_ne hm, Function.update_of_ne hne]
  rw [hupd]

/-- Tensor product `(A ⊗ B) : GenTensorVal4 (r₁ + r₂)` of two pointwise covariant tensors. -/
def tensorProdVal4 {r₁ r₂ : ℕ} (A : GenTensorVal4 r₁) (B : GenTensorVal4 r₂) :
    GenTensorVal4 (r₁ + r₂) :=
  fun I => A (fun i₁ => I (Fin.castAdd r₂ i₁)) * B (fun i₂ => I (Fin.natAdd r₁ i₂))

/-- Tensor product `(A ⊗ B) : GenTensorField4 (r₁ + r₂)` of two covariant tensor fields. -/
def tensorProdGen4 {r₁ r₂ : ℕ} (A : GenTensorField4 r₁) (B : GenTensorField4 r₂) :
    GenTensorField4 (r₁ + r₂) :=
  fun p => tensorProdVal4 (A p) (B p)

/-- Canonical split equivalence `((Fin r₁ → α) × (Fin r₂ → α)) ≃ (Fin (r₁ + r₂) → α)`. -/
def splitFinFunEquiv4 (r₁ r₂ : ℕ) (α : Type*) :
    ((Fin r₁ → α) × (Fin r₂ → α)) ≃ (Fin (r₁ + r₂) → α) where
  toFun := fun p => @Fin.addCases r₁ r₂ (fun _ => α) p.1 p.2
  invFun := fun I => (fun i₁ => I (Fin.castAdd r₂ i₁), fun i₂ => I (Fin.natAdd r₁ i₂))
  left_inv := fun ⟨I₁, I₂⟩ => by
    ext i₁
    · dsimp; exact Fin.addCases_left i₁
    · dsimp; exact Fin.addCases_right i₁
  right_inv := fun I => by
    ext m
    refine @Fin.addCases r₁ r₂ (fun m => @Fin.addCases r₁ r₂ (fun _ => α)
      (fun i₁ => I (Fin.castAdd r₂ i₁)) (fun i₂ => I (Fin.natAdd r₁ i₂)) m = I m)
      (fun i₁ => ?_) (fun i₂ => ?_) m <;> simp

lemma genFrameTransform4_tensorProdVal4 (Em : Fin 4 → Fin 4 → ℝ)
    {r₁ r₂ : ℕ} (A : GenTensorVal4 r₁) (B : GenTensorVal4 r₂)
    (K : Fin (r₁ + r₂) → Fin 4) :
    genFrameTransform4 Em (tensorProdVal4 A B) K =
      genFrameTransform4 Em A (fun i₁ => K (Fin.castAdd r₂ i₁)) *
        genFrameTransform4 Em B (fun i₂ => K (Fin.natAdd r₁ i₂)) := by
  rw [genFrameTransform4_eq_sum_prod, genFrameTransform4_eq_sum_prod,
      genFrameTransform4_eq_sum_prod, Finset.sum_mul_sum,
      ← Equiv.sum_comp (splitFinFunEquiv4 r₁ r₂ (Fin 4)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I₁ _ => Finset.sum_congr rfl fun I₂ _ => ?_
  rw [Fin.prod_univ_add]
  dsimp [splitFinFunEquiv4, tensorProdVal4]
  simp only [Fin.addCases_left, Fin.addCases_right]
  ring

lemma genObserverNormSq4_tensorProdVal4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r₁ r₂ : ℕ} (A : GenTensorVal4 r₁) (B : GenTensorVal4 r₂) :
    genObserverNormSq4 g4 p u (tensorProdVal4 A B) =
      genObserverNormSq4 g4 p u A * genObserverNormSq4 g4 p u B := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  unfold genObserverNormSq4 genObserverInner4
  rw [genMatrixInner4_eq_frame_sum _ Em hH (tensorProdVal4 A B) (tensorProdVal4 A B),
      genMatrixInner4_eq_frame_sum _ Em hH A A,
      genMatrixInner4_eq_frame_sum _ Em hH B B,
      Finset.sum_mul_sum,
      ← Equiv.sum_comp (splitFinFunEquiv4 r₁ r₂ (Fin 4)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun K₂ _ => ?_
  rw [genFrameTransform4_tensorProdVal4]
  dsimp [splitFinFunEquiv4]
  simp only [Fin.addCases_left, Fin.addCases_right]
  ring

lemma genObserverNorm4_tensorProdVal4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r₁ r₂ : ℕ} (A : GenTensorVal4 r₁) (B : GenTensorVal4 r₂) :
    genObserverNorm4 g4 p u (tensorProdVal4 A B) =
      genObserverNorm4 g4 p u A * genObserverNorm4 g4 p u B := by
  unfold genObserverNorm4
  rw [genObserverNormSq4_tensorProdVal4 hlor hp hunit A B,
      Real.sqrt_mul (genObserverNormSq4_nonneg hlor hp hunit A)]

/-- Index equivalence moving the differentiation slot `0` of the left factor in `(∇A) ⊗ B` to the
outer head slot `0` of `∇(A ⊗ B)`. -/
def tensorDerivLeftEquiv4 (r₁ r₂ : ℕ) :
    Fin ((r₁ + 1) + r₂) ≃ Fin ((r₁ + r₂) + 1) :=
  finCongr (by omega)

/-- Index equivalence moving the differentiation slot `0` of the right factor in `A ⊗ (∇B)` to the
outer head slot `0` of `∇(A ⊗ B)`. -/
def tensorDerivRightEquiv4 (r₁ r₂ : ℕ) :
    Fin (r₁ + (r₂ + 1)) ≃ Fin ((r₁ + r₂) + 1) where
  toFun := @Fin.addCases r₁ (r₂ + 1) (fun _ => Fin ((r₁ + r₂) + 1))
    (fun j₁ => (Fin.castAdd r₂ j₁).succ)
    (Fin.cases 0 (fun i₂ => (Fin.natAdd r₁ i₂).succ))
  invFun := Fin.cases (Fin.natAdd r₁ 0)
    (@Fin.addCases r₁ r₂ (fun _ => Fin (r₁ + (r₂ + 1)))
      (fun j₁ => Fin.castAdd (r₂ + 1) j₁)
      (fun i₂ => Fin.natAdd r₁ i₂.succ))
  left_inv := fun m => by
    refine @Fin.addCases r₁ (r₂ + 1)
      (fun m => Fin.cases (Fin.natAdd r₁ 0)
        (@Fin.addCases r₁ r₂ (fun _ => Fin (r₁ + (r₂ + 1)))
          (fun j₁ => Fin.castAdd (r₂ + 1) j₁)
          (fun i₂ => Fin.natAdd r₁ i₂.succ))
        (@Fin.addCases r₁ (r₂ + 1) (fun _ => Fin ((r₁ + r₂) + 1))
          (fun j₁ => (Fin.castAdd r₂ j₁).succ)
          (Fin.cases 0 (fun i₂ => (Fin.natAdd r₁ i₂).succ)) m) = m)
      (fun j₁ => by simp)
      (fun k => by cases k using Fin.cases <;> simp) m
  right_inv := fun n => by
    cases n using Fin.cases with
    | zero => simp
    | succ m =>
        refine @Fin.addCases r₁ r₂
          (fun m => @Fin.addCases r₁ (r₂ + 1) (fun _ => Fin ((r₁ + r₂) + 1))
            (fun j₁ => (Fin.castAdd r₂ j₁).succ)
            (Fin.cases 0 (fun i₂ => (Fin.natAdd r₁ i₂).succ))
            (@Fin.addCases r₁ r₂ (fun _ => Fin (r₁ + (r₂ + 1)))
              (fun j₁ => Fin.castAdd (r₂ + 1) j₁)
              (fun i₂ => Fin.natAdd r₁ i₂.succ) m) = m.succ)
          (fun j₁ => by simp)
          (fun i₂ => by simp) m

/-- Exact covariant Leibniz rule for the tensor product `∇(A ⊗ B) = (∇A) ⊗ B + perm(A ⊗ ∇B)`. -/
lemma covDerivGen4_tensorProdGen4 (g4 : Sym2Field4)
    {r₁ r₂ : ℕ} {A : GenTensorField4 r₁} {B : GenTensorField4 r₂}
    {p : SpacetimePt4}
    (hA : ∀ I₁ : Fin r₁ → Fin 4, DifferentiableAt ℝ (fun q => A q I₁) p)
    (hB : ∀ I₂ : Fin r₂ → Fin 4, DifferentiableAt ℝ (fun q => B q I₂) p) :
    covDerivGen4 g4 (tensorProdGen4 A B) p =
      fun I =>
        reindexVal4 (tensorDerivLeftEquiv4 r₁ r₂)
          (tensorProdGen4 (covDerivGen4 g4 A) B p) I +
        reindexVal4 (tensorDerivRightEquiv4 r₁ r₂)
          (tensorProdGen4 A (covDerivGen4 g4 B) p) I := by
  ext I
  have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
  rw [hI]
  set lam := I 0
  set J := Fin.tail I
  let J₁ : Fin r₁ → Fin 4 := fun i₁ => J (Fin.castAdd r₂ i₁)
  let J₂ : Fin r₂ → Fin 4 := fun i₂ => J (Fin.natAdd r₁ i₂)
  rw [covDerivGen4_cons]
  change pderivE4 lam (fun q => A q J₁ * B q J₂) p -
      ∑ k : Fin (r₁ + r₂), ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J k) *
          (A p (fun i₁ => Function.update J k κ (Fin.castAdd r₂ i₁)) *
           B p (fun i₂ => Function.update J k κ (Fin.natAdd r₁ i₂))) = _
  rw [pderivE4_mul (hA J₁) (hB J₂) lam, Fin.sum_univ_add]
  have hsum1 :
      (∑ j₁ : Fin r₁, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J (Fin.castAdd r₂ j₁)) *
          (A p (fun i₁ => Function.update J (Fin.castAdd r₂ j₁) κ (Fin.castAdd r₂ i₁)) *
           B p (fun i₂ => Function.update J (Fin.castAdd r₂ j₁) κ (Fin.natAdd r₁ i₂)))) =
      (∑ j₁ : Fin r₁, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J₁ j₁) * A p (Function.update J₁ j₁ κ)) * B p J₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hu1 : (fun i₁ => Function.update J (Fin.castAdd r₂ j₁) κ (Fin.castAdd r₂ i₁)) =
        Function.update J₁ j₁ κ := by
      ext i₁
      by_cases h : i₁ = j₁
      · subst h; simp
      · have hne : Fin.castAdd r₂ i₁ ≠ Fin.castAdd r₂ j₁ := fun heq =>
          h (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [J₁, Function.update_of_ne h, Function.update_of_ne hne]
    have hu2 : (fun i₂ => Function.update J (Fin.castAdd r₂ j₁) κ (Fin.natAdd r₁ i₂)) = J₂ := by
      ext i₂
      have hne : Fin.natAdd r₁ i₂ ≠ Fin.castAdd r₂ j₁ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [J₂, Function.update_of_ne hne]
    rw [hu1, hu2]
    dsimp [J₁]
    ring
  have hsum2 :
      (∑ j₂ : Fin r₂, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J (Fin.natAdd r₁ j₂)) *
          (A p (fun i₁ => Function.update J (Fin.natAdd r₁ j₂) κ (Fin.castAdd r₂ i₁)) *
           B p (fun i₂ => Function.update J (Fin.natAdd r₁ j₂) κ (Fin.natAdd r₁ i₂)))) =
      A p J₁ * (∑ j₂ : Fin r₂, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J₂ j₂) * B p (Function.update J₂ j₂ κ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hu1 : (fun i₁ => Function.update J (Fin.natAdd r₁ j₂) κ (Fin.castAdd r₂ i₁)) = J₁ := by
      ext i₁
      have hne : Fin.castAdd r₂ i₁ ≠ Fin.natAdd r₁ j₂ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [J₁, Function.update_of_ne hne]
    have hu2 : (fun i₂ => Function.update J (Fin.natAdd r₁ j₂) κ (Fin.natAdd r₁ i₂)) =
        Function.update J₂ j₂ κ := by
      ext i₂
      by_cases h : i₂ = j₂
      · subst h; simp
      · have hne : Fin.natAdd r₁ i₂ ≠ Fin.natAdd r₁ j₂ := fun heq =>
          h (Fin.ext (by simpa using congrArg Fin.val heq))
        simp [J₂, Function.update_of_ne h, Function.update_of_ne hne]
    rw [hu1, hu2]
    dsimp [J₂]
    ring
  rw [hsum1, hsum2]
  have hL1 : (fun i₁ : Fin (r₁ + 1) =>
      (Fin.cons lam J : Fin ((r₁ + r₂) + 1) → Fin 4)
        (tensorDerivLeftEquiv4 r₁ r₂ (Fin.castAdd r₂ i₁))) =
      (Fin.cons lam J₁ : Fin (r₁ + 1) → Fin 4) := by
    ext i₁
    cases i₁ using Fin.cases with
    | zero => rfl
    | succ j₁ =>
        have hidx : tensorDerivLeftEquiv4 r₁ r₂ (Fin.castAdd r₂ j₁.succ) =
            (Fin.castAdd r₂ j₁).succ := by
          ext; simp [tensorDerivLeftEquiv4]
        rw [hidx]; rfl
  have hL2 : (fun i₂ : Fin r₂ =>
      (Fin.cons lam J : Fin ((r₁ + r₂) + 1) → Fin 4)
        (tensorDerivLeftEquiv4 r₁ r₂ (Fin.natAdd (r₁ + 1) i₂))) = J₂ := by
    ext i₂
    have hidx : tensorDerivLeftEquiv4 r₁ r₂ (Fin.natAdd (r₁ + 1) i₂) =
        (Fin.natAdd r₁ i₂).succ := by
      ext; simp [tensorDerivLeftEquiv4]; omega
    rw [hidx]; rfl
  have hR1 : (fun j₁ : Fin r₁ =>
      (Fin.cons lam J : Fin ((r₁ + r₂) + 1) → Fin 4)
        (tensorDerivRightEquiv4 r₁ r₂ (Fin.castAdd (r₂ + 1) j₁))) = J₁ := by
    ext j₁
    simp [tensorDerivRightEquiv4, J₁]
  have hR2 : (fun k : Fin (r₂ + 1) =>
      (Fin.cons lam J : Fin ((r₁ + r₂) + 1) → Fin 4)
        (tensorDerivRightEquiv4 r₁ r₂ (Fin.natAdd r₁ k))) =
      (Fin.cons lam J₂ : Fin (r₂ + 1) → Fin 4) := by
    ext k
    cases k using Fin.cases <;> simp [tensorDerivRightEquiv4, J₂]
  dsimp [reindexVal4, tensorProdGen4, tensorProdVal4, Function.comp]
  rw [hL1, hL2, hR1, hR2, covDerivGen4_cons, covDerivGen4_cons]
  ring

/-- Metric trace contraction `∑_{α, β} ginv^{αβ} T(α :: β :: K)` of the first two slots of a
`(0, r + 2)` tensor. -/
def traceHead2Val4 (ginv : Fin 4 → Fin 4 → ℝ) {r : ℕ} (T : GenTensorVal4 (r + 2)) :
    GenTensorVal4 r :=
  fun K => ∑ α : Fin 4, ∑ β : Fin 4, ginv α β * T (Fin.cons α (Fin.cons β K))

/-- Spacetime metric trace contraction `∑_{α, β} g^{αβ} T(α :: β :: K)` on `(0, r + 2)` fields. -/
def traceHead2Gen4 (g4 : Sym2Field4) {r : ℕ} (T : GenTensorField4 (r + 2)) :
    GenTensorField4 r :=
  fun p => traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) (T p)

/-- Norm bound `|traceHead2 (g^{-1}) T|_{G_u} ≤ 2 |T|_{G_u}` for any Lorentzian metric contraction. -/
lemma genObserverNorm4_traceHead2Val4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (T : GenTensorVal4 (r + 2)) :
    genObserverNorm4 g4 p u (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) T) ≤
      2 * genObserverNorm4 g4 p u T := by
  obtain ⟨E, _, _, hEEt, _, _, hginv_E⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  let ηf : Fin 4 → ℝ := fun a => if a = 0 then -1 else 1
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hginv_η : ∀ α β : Fin 4, (g4 p)⁻¹ α β = ∑ a : Fin 4, ηf a * Em α a * Em β a := by
    intro α β
    rw [hginv_E α β]
    dsimp [ηf, Em]
    simp only [Fin.sum_univ_four]; norm_num
  have hframe_tr : ∀ K : Fin r → Fin 4,
      genFrameTransform4 Em (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) T) K =
        ∑ a : Fin 4, ηf a * genFrameTransform4 Em T (Fin.cons a (Fin.cons a K)) := by
    intro K
    unfold traceHead2Val4
    rw [genFrameTransform4_finset_sum]
    simp_rw [genFrameTransform4_finset_sum, genFrameTransform4_smul, hginv_η]
    trans (∑ a : Fin 4, ηf a *
        (∑ α : Fin 4, Em α a *
          (∑ β : Fin 4, Em β a *
            genFrameTransform4 Em (fun J => T (Fin.cons α (Fin.cons β J))) K)))
    · simp only [Fin.sum_univ_four]; ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [genFrameTransform4_cons]
      rfl
  have hsq_le :
      genObserverNormSq4 g4 p u (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) T) ≤
        4 * genObserverNormSq4 g4 p u T := by
    unfold genObserverNormSq4 genObserverInner4
    rw [genMatrixInner4_eq_frame_sum _ Em hH (traceHead2Val4 _ T) (traceHead2Val4 _ T),
        genMatrixInner4_eq_frame_sum _ Em hH T T]
    have hrhs_split :
        (∑ K' : Fin (r + 2) → Fin 4,
          genFrameTransform4 Em T K' * genFrameTransform4 Em T K') =
        ∑ K : Fin r → Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) *
            genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) := by
      rw [sum_fin_fun_succ4]
      have h1 : ∀ a : Fin 4,
          (∑ J : Fin (r + 1) → Fin 4,
            genFrameTransform4 Em T (Fin.cons a J) * genFrameTransform4 Em T (Fin.cons a J)) =
          ∑ K : Fin r → Fin 4, ∑ b : Fin 4,
            genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) *
              genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) := by
        intro a
        rw [sum_fin_fun_succ4, Finset.sum_comm]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrhs_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    rw [hframe_tr K]
    let M : Fin 4 → Fin 4 → ℝ := fun a b => genFrameTransform4 Em T (Fin.cons a (Fin.cons b K))
    have hdiag_le :
        (∑ a : Fin 4, ηf a * M a a) ^ 2 ≤ 4 * ∑ a : Fin 4, (M a a) ^ 2 := by
      have h1 : 4 * (∑ a : Fin 4, (M a a) ^ 2) - (∑ a : Fin 4, ηf a * M a a) ^ 2 =
          (- M 0 0 - M 1 1) ^ 2 + (- M 0 0 - M 2 2) ^ 2 + (- M 0 0 - M 3 3) ^ 2 +
          (M 1 1 - M 2 2) ^ 2 + (M 1 1 - M 3 3) ^ 2 + (M 2 2 - M 3 3) ^ 2 := by
        dsimp [ηf]; simp only [Fin.sum_univ_four]; norm_num; ring
      have h2 : 0 ≤ (- M 0 0 - M 1 1) ^ 2 + (- M 0 0 - M 2 2) ^ 2 + (- M 0 0 - M 3 3) ^ 2 +
          (M 1 1 - M 2 2) ^ 2 + (M 1 1 - M 3 3) ^ 2 + (M 2 2 - M 3 3) ^ 2 := by positivity
      linarith
    have hoff_le : (∑ a : Fin 4, (M a a) ^ 2) ≤ ∑ a : Fin 4, ∑ b : Fin 4, M a b * M a b := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [sq]
      exact Finset.single_le_sum (fun b _ => mul_self_nonneg (M a b)) (Finset.mem_univ a)
    calc (∑ a : Fin 4, ηf a * M a a) * (∑ a : Fin 4, ηf a * M a a)
        = (∑ a : Fin 4, ηf a * M a a) ^ 2 := (sq _).symm
      _ ≤ 4 * ∑ a : Fin 4, (M a a) ^ 2 := hdiag_le
      _ ≤ 4 * ∑ a : Fin 4, ∑ b : Fin 4, M a b * M a b :=
          mul_le_mul_of_nonneg_left hoff_le (by norm_num)
  unfold genObserverNorm4
  calc Real.sqrt (genObserverNormSq4 g4 p u (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) T))
      ≤ Real.sqrt (4 * genObserverNormSq4 g4 p u T) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt 4 * Real.sqrt (genObserverNormSq4 g4 p u T) :=
          Real.sqrt_mul (by norm_num) _
    _ = 2 * Real.sqrt (genObserverNormSq4 g4 p u T) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Cyclic permutation `(0, 1, 2) ↦ (2, 0, 1)` on the first three slots of `Fin (r + 3)`. -/
def swap012Equiv4 (r : ℕ) : Fin (r + 3) ≃ Fin (r + 3) where
  toFun := Fin.cases 2 (Fin.cases 0 (Fin.cases 1 (fun k => k.succ.succ.succ)))
  invFun := Fin.cases 1 (Fin.cases 2 (Fin.cases 0 (fun k => k.succ.succ.succ)))
  left_inv := fun m => by
    cases m using Fin.cases with
    | zero => rfl
    | succ m₁ =>
        cases m₁ using Fin.cases with
        | zero => rfl
        | succ m₂ =>
            cases m₂ using Fin.cases with
            | zero => rfl
            | succ k => rfl
  right_inv := fun m => by
    cases m using Fin.cases with
    | zero => rfl
    | succ m₁ =>
        cases m₁ using Fin.cases with
        | zero => rfl
        | succ m₂ =>
            cases m₂ using Fin.cases with
            | zero => rfl
            | succ k => rfl

/-- Metric compatibility of `traceHead2Gen4`: `∇(traceHead2 g^{-1} T) = traceHead2 g^{-1} (perm(∇T))`. -/
lemma covDerivGen4_traceHead2Gen4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {r : ℕ} {T : GenTensorField4 (r + 2)}
    (hT : ∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => T q I) p) :
    covDerivGen4 g4 (traceHead2Gen4 g4 T) p =
      traceHead2Val4 (fun α β => (g4 p)⁻¹ α β)
        (reindexVal4 (swap012Equiv4 r) (covDerivGen4 g4 T p)) := by
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
    fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp
  ext I
  have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
  rw [hI]
  set lam := I 0
  set K := Fin.tail I
  rw [covDerivGen4_cons]
  unfold traceHead2Gen4 traceHead2Val4
  rw [pderivE4_finset_sum Finset.univ fun α _ =>
    DifferentiableAt.fun_sum fun β _ => (hinv_diff α β).fun_mul (hT (Fin.cons α (Fin.cons β K)))]
  have hp_inner : ∀ α : Fin 4,
      pderivE4 lam (fun q => ∑ β : Fin 4, (g4 q)⁻¹ α β * T q (Fin.cons α (Fin.cons β K))) p =
        ∑ β : Fin 4,
          (pderivE4 lam (fun q => (g4 q)⁻¹ α β) p * T p (Fin.cons α (Fin.cons β K)) +
           (g4 p)⁻¹ α β * pderivE4 lam (fun q => T q (Fin.cons α (Fin.cons β K))) p) := by
    intro α
    rw [pderivE4_finset_sum Finset.univ fun β _ =>
      (hinv_diff α β).fun_mul (hT (Fin.cons α (Fin.cons β K)))]
    exact Finset.sum_congr rfl fun β _ =>
      pderivE4_mul (hinv_diff α β) (hT (Fin.cons α (Fin.cons β K))) lam
  simp_rw [hp_inner, pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam]
  have hrhs_entry : ∀ α β : Fin 4,
      reindexVal4 (swap012Equiv4 r) (covDerivGen4 g4 T p)
        (Fin.cons α (Fin.cons β (Fin.cons lam K))) =
      pderivE4 lam (fun q => T q (Fin.cons α (Fin.cons β K))) p -
        (∑ κ : Fin 4, christoffel4 g4 p κ lam α * T p (Fin.cons κ (Fin.cons β K))) -
        (∑ κ : Fin 4, christoffel4 g4 p κ lam β * T p (Fin.cons α (Fin.cons κ K))) -
        (∑ k : Fin r, ∑ κ : Fin 4,
          christoffel4 g4 p κ lam (K k) * T p (Fin.cons α (Fin.cons β (Function.update K k κ)))) := by
    intro α β
    have hcomp :
        ((Fin.cons α (Fin.cons β (Fin.cons lam K)) : Fin (r + 3) → Fin 4) ∘ swap012Equiv4 r) =
        (Fin.cons lam (Fin.cons α (Fin.cons β K)) : Fin (r + 3) → Fin 4) := by
      ext m
      cases m using Fin.cases with
      | zero => rfl
      | succ m₁ =>
          cases m₁ using Fin.cases with
          | zero => rfl
          | succ m₂ =>
              cases m₂ using Fin.cases with
              | zero => rfl
              | succ k => rfl
    change covDerivGen4 g4 T p (_ ∘ swap012Equiv4 r) = _
    rw [hcomp, covDerivGen4_cons, Fin.sum_univ_succ (n := r + 1), Fin.sum_univ_succ (n := r)]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hupd_z : ∀ {n : ℕ} (a : Fin 4) (J : Fin n → Fin 4) (κ : Fin 4),
        Function.update (Fin.cons a J : Fin (n + 1) → Fin 4) 0 κ =
          (Fin.cons κ J : Fin (n + 1) → Fin 4) := by
      intro n a J κ; ext m; cases m using Fin.cases <;> simp
    have hupd_s : ∀ {n : ℕ} (a : Fin 4) (J : Fin n → Fin 4) (m : Fin n) (κ : Fin 4),
        Function.update (Fin.cons a J : Fin (n + 1) → Fin 4) m.succ κ =
          (Fin.cons a (Function.update J m κ) : Fin (n + 1) → Fin 4) := by
      intro n a J m κ; ext s; cases s using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero m).symm]
      | succ s' =>
          by_cases hms : s' = m
          · subst hms; simp
          · have hne : s'.succ ≠ m.succ := fun h => hms (Fin.succ_inj.mp h)
            simp [Function.update_of_ne hne, Function.update_of_ne hms]
    simp_rw [hupd_s, hupd_z]
    ring
  simp_rw [hrhs_entry]
  -- Pull `∑ k : Fin r` term into `∑ α, ∑ β` so only `α, β, μ/ν/κ` (`64` terms!) remain!
  have hpull_k :
      (∑ k : Fin r, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (K k) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            (g4 p)⁻¹ α β * T p (Fin.cons α (Fin.cons β (Function.update K k κ))))) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g4 p)⁻¹ α β *
          (∑ k : Fin r, ∑ κ : Fin 4,
            christoffel4 g4 p κ lam (K k) *
              T p (Fin.cons α (Fin.cons β (Function.update K k κ)))) := by
    trans (∑ k : Fin r, ∑ α : Fin 4, ∑ β : Fin 4, ∑ κ : Fin 4,
        (g4 p)⁻¹ α β *
          (christoffel4 g4 p κ lam (K k) *
            T p (Fin.cons α (Fin.cons β (Function.update K k κ)))))
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [← Finset.mul_sum]
  rw [hpull_k]
  obtain ⟨Sk, hSk⟩ : ∃ Sk : Fin 4 → Fin 4 → ℝ,
      Sk = fun α β => ∑ k : Fin r, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (K k) *
          T p (Fin.cons α (Fin.cons β (Function.update K k κ))) := ⟨_, rfl⟩
  have hSk_ap : ∀ α β : Fin 4,
      (∑ k : Fin r, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (K k) *
          T p (Fin.cons α (Fin.cons β (Function.update K k κ)))) = Sk α β :=
    fun α β => congrFun (congrFun hSk.symm α) β
  simp_rw [hSk_ap]
  simp only [Fin.sum_univ_four]
  ring

/-- Base `(0, 4)` covariant Riemann tensor field `F_0 = Rm`. -/
def riemannGen4 (g4 : Sym2Field4) : GenTensorField4 4 :=
  fun p I => riemannCov4 g4 p (I 0) (I 1) (I 2) (I 3)

/-- Iterated covariant Riemann tensor fields `F_j = ∇^j Rm : GenTensorField4 (j + 4)` for `j : ℕ`. -/
def iteratedCovRiemannGen4 (g4 : Sym2Field4) : (j : ℕ) → GenTensorField4 (j + 4)
  | 0 => riemannGen4 g4
  | j + 1 => covDerivGen4 g4 (iteratedCovRiemannGen4 g4 j)

lemma iteratedCovRiemannGen4_zero (g4 : Sym2Field4) :
    iteratedCovRiemannGen4 g4 0 = riemannGen4 g4 := rfl

lemma iteratedCovRiemannGen4_succ (g4 : Sym2Field4) (j : ℕ) :
    iteratedCovRiemannGen4 g4 (j + 1) = covDerivGen4 g4 (iteratedCovRiemannGen4 g4 j) := rfl

/-- Smoothness of `iteratedCovRiemannGen4 g4 j` (`g4 ∈ C^{m + j + 2}` gives `F_j ∈ C^m`). -/
lemma contDiffOn_iteratedCovRiemannGen4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U) :
    ∀ (j m : ℕ),
      (∀ α β : Fin 4, ContDiffOn ℝ ((m + j + 2 : ℕ)) (fun p => g4 p α β) U) →
      ∀ I : Fin (j + 4) → Fin 4,
        ContDiffOn ℝ m (fun p => iteratedCovRiemannGen4 g4 j p I) U
  | 0, m, hg4, I => by
      have hg4' : ∀ α β : Fin 4, ContDiffOn ℝ ((m + 2 : ℕ)) (fun p => g4 p α β) U := by
        simpa using hg4
      have hΓ1 : ∀ ρ α β : Fin 4, ContDiffOn ℝ ((m + 1 : ℕ)) (fun p => christoffel4 g4 p ρ α β) U :=
        contDiffOn_christoffel4_nat hU hg4' hlor
      have hle1 : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ m
      have hle2 : (m : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_add_right m 2
      have hR : ∀ ρ σ α β : Fin 4, ContDiffOn ℝ m (fun p => riemann4 g4 p ρ σ α β) U := by
        intro ρ σ α β
        unfold riemann4
        refine ((contDiffOn_pderivE4 hU (n := m) (hΓ1 ρ β σ) α).sub
          (contDiffOn_pderivE4 hU (n := m) (hΓ1 ρ α σ) β)).add
          (ContDiffOn.sum fun μ _ => ?_)
        exact (((hΓ1 ρ α μ).of_le hle1).mul ((hΓ1 μ β σ).of_le hle1)).sub
          (((hΓ1 ρ β μ).of_le hle1).mul ((hΓ1 μ α σ).of_le hle1))
      unfold iteratedCovRiemannGen4 riemannGen4 riemannCov4
      exact ContDiffOn.sum fun ρ _ => ((hg4' (I 0) ρ).of_le hle2).mul (hR ρ (I 1) (I 2) (I 3))
  | j + 1, m, hg4, I => by
      have hg4_sub : ∀ α β : Fin 4, ContDiffOn ℝ (((m + 1) + j + 2 : ℕ)) (fun p => g4 p α β) U := by
        have heq : (m + 1) + j + 2 = m + (j + 1) + 2 := by omega
        simpa [heq] using hg4
      have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ ((m + 1 : ℕ)) (fun p => g4 p α β) U := by
        intro α β
        refine (hg4 α β).of_le ?_
        exact_mod_cast (by omega : m + 1 ≤ m + (j + 1) + 2)
      exact contDiffOn_covDerivGen4 hU hg4_1 hlor
        (contDiffOn_iteratedCovRiemannGen4 hU hlor j (m + 1) hg4_sub) I

/-- Agreement of `genObserverNormSq4` on `F_0 = iteratedCovRiemannGen4 g4 0` with
`riemannObserverNormSq4` from `BianchiStress.lean`. -/
lemma iteratedCovRiemannGen4_zero_normSq_eq (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) :
    genObserverNormSq4 g4 p u (iteratedCovRiemannGen4 g4 0 p) =
      riemannObserverNormSq4 g4 p u := by
  unfold genObserverNormSq4 genObserverInner4 riemannObserverNormSq4
    iteratedCovRiemannGen4 riemannGen4
  dsimp only [genMatrixInner4, Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ' _ => ?_
  have hc0 : ∀ a b c d : Fin 4,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 4) 0 = a :=
    fun _ _ _ _ => rfl
  have hc1 : ∀ a b c d : Fin 4,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 4) 1 = b :=
    fun _ _ _ _ => rfl
  have hc2 : ∀ a b c d : Fin 4,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 4) 2 = c :=
    fun _ _ _ _ => rfl
  have hc3 : ∀ a b c d : Fin 4,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 4) 3 = d :=
    fun _ _ _ _ => rfl
  rw [hc0, hc1, hc2, hc3, hc0, hc1, hc2, hc3]
  ring

/-- Agreement of `F_1 = iteratedCovRiemannGen4 g4 1` with `covDerivRiemannCov4` from
`BianchiStress.lean`. -/
lemma iteratedCovRiemannGen4_one_eq_covDerivRiemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (lam α β μ ν : Fin 4) :
    iteratedCovRiemannGen4 g4 1 p (Fin.cons lam ![α, β, μ, ν]) =
      covDerivRiemannCov4 g4 p lam α β μ ν := by
  change covDerivGen4 g4 (riemannGen4 g4) p (Fin.cons lam ![α, β, μ, ν]) = _
  rw [covDerivGen4_cons]
  unfold riemannGen4 covDerivRiemannCov4
  simp only [Fin.sum_univ_four]
  have hu0 : ∀ κ : Fin 4, Function.update (![α, β, μ, ν] : Fin 4 → Fin 4) 0 κ = ![κ, β, μ, ν] := by
    intro κ; ext m; fin_cases m <;> rfl
  have hu1 : ∀ κ : Fin 4, Function.update (![α, β, μ, ν] : Fin 4 → Fin 4) 1 κ = ![α, κ, μ, ν] := by
    intro κ; ext m; fin_cases m <;> rfl
  have hu2 : ∀ κ : Fin 4, Function.update (![α, β, μ, ν] : Fin 4 → Fin 4) 2 κ = ![α, β, κ, ν] := by
    intro κ; ext m; fin_cases m <;> rfl
  have hu3 : ∀ κ : Fin 4, Function.update (![α, β, μ, ν] : Fin 4 → Fin 4) 3 κ = ![α, β, μ, κ] := by
    intro κ; ext m; fin_cases m <;> rfl
  simp_rw [hu0, hu1, hu2, hu3]
  have hv0 : ∀ a b c d : Fin 4, (![a, b, c, d] : Fin 4 → Fin 4) 0 = a := fun _ _ _ _ => rfl
  have hv1 : ∀ a b c d : Fin 4, (![a, b, c, d] : Fin 4 → Fin 4) 1 = b := fun _ _ _ _ => rfl
  have hv2 : ∀ a b c d : Fin 4, (![a, b, c, d] : Fin 4 → Fin 4) 2 = c := fun _ _ _ _ => rfl
  have hv3 : ∀ a b c d : Fin 4, (![a, b, c, d] : Fin 4 → Fin 4) 3 = d := fun _ _ _ _ => rfl
  simp_rw [hv0, hv1, hv2, hv3]
  ring

/-! ### 3A. Covariant derivative linearity, general-rank Ricci commutator, and `CurvBilinExpr` -/

lemma covDerivGen4_zero (g4 : Sym2Field4) (r : ℕ) (p : SpacetimePt4) :
    covDerivGen4 g4 (fun (_ : SpacetimePt4) (_ : Fin r → Fin 4) => (0 : ℝ)) p = fun _ => 0 := by
  ext I
  unfold covDerivGen4
  simp [pderivE4_const]

lemma covDerivGen4_add (g4 : Sym2Field4) {r : ℕ} {A B : GenTensorField4 r} {p : SpacetimePt4}
    (hA : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => A q J) p)
    (hB : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => B q J) p) :
    covDerivGen4 g4 (fun q J => A q J + B q J) p =
      fun I => covDerivGen4 g4 A p I + covDerivGen4 g4 B p I := by
  ext I
  unfold covDerivGen4
  rw [pderivE4_add (hA (Fin.tail I)) (hB (Fin.tail I)) (I 0)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

lemma covDerivGen4_sub (g4 : Sym2Field4) {r : ℕ} {A B : GenTensorField4 r} {p : SpacetimePt4}
    (hA : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => A q J) p)
    (hB : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => B q J) p) :
    covDerivGen4 g4 (fun q J => A q J - B q J) p =
      fun I => covDerivGen4 g4 A p I - covDerivGen4 g4 B p I := by
  ext I
  unfold covDerivGen4
  rw [pderivE4_sub (hA (Fin.tail I)) (hB (Fin.tail I)) (I 0)]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

lemma covDerivGen4_smul (g4 : Sym2Field4) (c : ℝ) {r : ℕ} (A : GenTensorField4 r)
    (p : SpacetimePt4) :
    covDerivGen4 g4 (fun q J => c * A q J) p =
      fun I => c * covDerivGen4 g4 A p I := by
  ext I
  unfold covDerivGen4
  dsimp only
  rw [pderivE4_const_mul, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x_1 _ => by ring

lemma covDerivGen4_finset_sum {ι : Type*} (s : Finset ι) (g4 : Sym2Field4)
    {r : ℕ} {f : ι → GenTensorField4 r} {p : SpacetimePt4}
    (hf : ∀ i ∈ s, ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => f i q J) p) :
    covDerivGen4 g4 (fun q J => ∑ i ∈ s, f i q J) p =
      fun I => ∑ i ∈ s, covDerivGen4 g4 (f i) p I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact covDerivGen4_zero g4 r p
  | @insert a s ha ih =>
      have hfa : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => f a q J) p :=
        hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => f i q J) p :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_diff : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => ∑ i ∈ s, f i q J) p :=
        fun J => DifferentiableAt.fun_sum fun i hi => hfs i hi J
      simp_rw [Finset.sum_insert ha]
      rw [covDerivGen4_add g4 hfa hsum_diff, ih hfs]

lemma covDerivGen4_mul_scalar (g4 : Sym2Field4) {f : SpacetimePt4 → ℝ}
    {r : ℕ} {B : GenTensorField4 r} {p : SpacetimePt4}
    (hf : DifferentiableAt ℝ f p)
    (hB : ∀ J : Fin r → Fin 4, DifferentiableAt ℝ (fun q => B q J) p)
    (lam : Fin 4) (J : Fin r → Fin 4) :
    covDerivGen4 g4 (fun q J' => f q * B q J') p (Fin.cons lam J) =
      pderivE4 lam f p * B p J + f p * covDerivGen4 g4 B p (Fin.cons lam J) := by
  rw [covDerivGen4_cons, covDerivGen4_cons, pderivE4_mul hf (hB J) lam, mul_sub,
      Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have h1 :
      (∑ k : Fin r, ∑ κ : Fin 4,
        christoffel4 g4 p κ lam (J k) * (f p * B p (Function.update J k κ))) =
      ∑ k : Fin r, ∑ κ : Fin 4,
        f p * (christoffel4 g4 p κ lam (J k) * B p (Function.update J k κ)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun κ _ => by ring
  rw [h1]
  ring

/-- Peeling the first tensor slot `α` out of `covDerivGen4`. -/
lemma covDerivGen4_slice (g4 : Sym2Field4) {r : ℕ} (T : GenTensorField4 (r + 1))
    (p : SpacetimePt4) (lam α : Fin 4) (J : Fin r → Fin 4) :
    covDerivGen4 g4 T p (Fin.cons lam (Fin.cons α J)) =
      covDerivGen4 g4 (fun q J' => T q (Fin.cons α J')) p (Fin.cons lam J) -
        ∑ κ : Fin 4, christoffel4 g4 p κ lam α * T p (Fin.cons κ J) := by
  rw [covDerivGen4_cons, covDerivGen4_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hupd0 : ∀ κ : Fin 4,
      Function.update (Fin.cons α J : Fin (r + 1) → Fin 4) (0 : Fin (r + 1)) κ =
        (Fin.cons κ J : Fin (r + 1) → Fin 4) := by
    intro κ; ext m; cases m using Fin.cases <;> simp
  have hupds : ∀ (m : Fin r) (κ : Fin 4),
      Function.update (Fin.cons α J : Fin (r + 1) → Fin 4) m.succ κ =
        (Fin.cons α (Function.update J m κ) : Fin (r + 1) → Fin 4) := by
    intro m κ; ext s; cases s using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero m).symm]
    | succ s' =>
        by_cases hms : s' = m
        · subst hms; simp
        · have hne : s'.succ ≠ m.succ := fun h => hms (Fin.succ_inj.mp h)
          simp [Function.update_of_ne hne, Function.update_of_ne hms]
  simp_rw [hupd0, hupds]
  ring

/-- **General-Rank Ricci Commutator Identity** `(∇_α ∇_β A - ∇_β ∇_α A)(J)`:
For any `C²` Lorentzian metric `g4` on open `U` and any `C²` `(0, r)` tensor field `A` on `U`,
`(∇_α (∇A))(β :: J) - (∇_β (∇A))(α :: J) = - ∑_{k : Fin r} ∑_ρ R^ρ_{(J k) α β} A(update J k ρ)`. -/
theorem covDerivGen4_comm_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (α β : Fin 4) :
    ∀ {r : ℕ} {A : GenTensorField4 r},
      (∀ I : Fin r → Fin 4, ContDiffOn ℝ 2 (fun q => A q I) U) →
      ∀ J : Fin r → Fin 4,
        covDerivGen4 g4 (covDerivGen4 g4 A) p (Fin.cons α (Fin.cons β J)) -
          covDerivGen4 g4 (covDerivGen4 g4 A) p (Fin.cons β (Fin.cons α J)) =
        - ∑ k : Fin r, ∑ ρ : Fin 4,
            riemann4 g4 p ρ (J k) α β * A p (Function.update J k ρ)
  | 0, A, hA, J => by
      have hJ : J = Fin.elim0 := Subsingleton.elim _ _
      rw [hJ]
      rw [covDerivGen4_cons, covDerivGen4_cons]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
      have hfn : ∀ b : Fin 4,
          (fun q => covDerivGen4 g4 A q (Fin.cons b Fin.elim0)) =
            pderivE4 b (fun q => A q Fin.elim0) := by
        intro b; ext q; simp [covDerivGen4_cons]
      rw [hfn β, hfn α]
      have hcomm := pderivE4_comm ((hA Fin.elim0).contDiffAt (hU.mem_nhds hp)) α β
      have hΓ : ∀ κ : Fin 4, christoffel4 g4 p κ β α = christoffel4 g4 p κ α β :=
        fun κ => christoffel4_symm hU hlor hp κ β α
      have hupd1 : ∀ (b κ : Fin 4),
          Function.update (Fin.cons b Fin.elim0 : Fin 1 → Fin 4) 0 κ =
            (Fin.cons κ Fin.elim0 : Fin 1 → Fin 4) := by
        intro b κ; ext m; fin_cases m; rfl
      simp only [Fin.sum_univ_succ (n := 0), Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Fin.cons_zero]
      simp_rw [hupd1, hΓ, hcomm]
      ring
  | r + 1, A, hA, J_full => by
      have hJf : J_full = Fin.cons (J_full 0) (Fin.tail J_full) :=
        (Fin.cons_self_tail J_full).symm
      rw [hJf]
      set γ := J_full 0
      set J := Fin.tail J_full
      let As : Fin 4 → GenTensorField4 r := fun σ q J' => A q (Fin.cons σ J')
      have hAs_cd2 : ∀ (σ : Fin 4) (J' : Fin r → Fin 4),
          ContDiffOn ℝ 2 (fun q => As σ q J') U :=
        fun σ J' => hA (Fin.cons σ J')
      have hAs_cd1 : ∀ (σ : Fin 4) (J' : Fin r → Fin 4),
          ContDiffOn ℝ ((1 + 1 : ℕ)) (fun q => As σ q J') U := hAs_cd2
      have hg4_11 : ∀ a b : Fin 4, ContDiffOn ℝ ((1 + 1 : ℕ)) (fun q => g4 q a b) U := hg4
      have hΓ_cd1 : ∀ ρ a b : Fin 4, ContDiffOn ℝ 1 (fun q => christoffel4 g4 q ρ a b) U :=
        contDiffOn_christoffel4_nat hU hg4_11 hlor
      have hΓ_diff : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun q => christoffel4 g4 q ρ a b) p :=
        fun ρ a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hΓ_cd1 ρ a b) hp
      have hAs_diff : ∀ (σ : Fin 4) (J' : Fin r → Fin 4),
          DifferentiableAt ℝ (fun q => As σ q J') p :=
        fun σ J' => differentiableAt_of_contDiffOn hU (by norm_num) (hAs_cd2 σ J') hp
      have hdAs_cd1 : ∀ (σ : Fin 4) (I' : Fin (r + 1) → Fin 4),
          ContDiffOn ℝ 1 (fun q => covDerivGen4 g4 (As σ) q I') U :=
        fun σ => contDiffOn_covDerivGen4 hU hg4_11 hlor (hAs_cd1 σ)
      have hdAs_diff : ∀ (σ : Fin 4) (b : Fin 4) (J' : Fin r → Fin 4),
          DifferentiableAt ℝ (fun q => covDerivGen4 g4 (As σ) q (Fin.cons b J')) p :=
        fun σ b J' => differentiableAt_of_contDiffOn hU (le_refl 1)
          (hdAs_cd1 σ (Fin.cons b J')) hp
      have hexpand : ∀ a b : Fin 4,
          covDerivGen4 g4 (covDerivGen4 g4 A) p (Fin.cons a (Fin.cons b (Fin.cons γ J))) =
            covDerivGen4 g4 (covDerivGen4 g4 (As γ)) p (Fin.cons a (Fin.cons b J)) +
            (∑ κ : Fin 4, christoffel4 g4 p κ a b *
              (covDerivGen4 g4 (As γ) p (Fin.cons κ J) -
               covDerivGen4 g4 A p (Fin.cons κ (Fin.cons γ J)))) -
            (∑ ρ : Fin 4,
              (pderivE4 a (fun q => christoffel4 g4 q ρ b γ) p * As ρ p J +
               christoffel4 g4 p ρ b γ * covDerivGen4 g4 (As ρ) p (Fin.cons a J))) -
            (∑ μ : Fin 4, christoffel4 g4 p μ a γ *
              (covDerivGen4 g4 (As μ) p (Fin.cons b J) -
               ∑ ρ : Fin 4, christoffel4 g4 p ρ b μ * As ρ p J)) := by
        intro a b
        rw [covDerivGen4_slice g4 (covDerivGen4 g4 A) p a b (Fin.cons γ J),
            covDerivGen4_slice g4 (fun q J1 => covDerivGen4 g4 A q (Fin.cons b J1)) p a γ J]
        have hfn_bγ :
            (fun q (J' : Fin r → Fin 4) => covDerivGen4 g4 A q (Fin.cons b (Fin.cons γ J'))) =
            (fun q (J' : Fin r → Fin 4) =>
              covDerivGen4 g4 (As γ) q (Fin.cons b J') -
                ∑ ρ : Fin 4, christoffel4 g4 q ρ b γ * As ρ q J') := by
          ext q J'
          exact covDerivGen4_slice g4 A q b γ J'
        have hsum_diff : ∀ J' : Fin r → Fin 4,
            DifferentiableAt ℝ (fun q => ∑ ρ : Fin 4, christoffel4 g4 q ρ b γ * As ρ q J') p :=
          fun J' => DifferentiableAt.fun_sum fun ρ _ => (hΓ_diff ρ b γ).fun_mul (hAs_diff ρ J')
        have hterm_sub :
            covDerivGen4 g4
              (fun q (J' : Fin r → Fin 4) => covDerivGen4 g4 A q (Fin.cons b (Fin.cons γ J')))
              p (Fin.cons a J) =
            covDerivGen4 g4 (fun q J' => covDerivGen4 g4 (As γ) q (Fin.cons b J'))
              p (Fin.cons a J) -
            ∑ ρ : Fin 4,
              (pderivE4 a (fun q => christoffel4 g4 q ρ b γ) p * As ρ p J +
               christoffel4 g4 p ρ b γ * covDerivGen4 g4 (As ρ) p (Fin.cons a J)) := by
          rw [hfn_bγ]
          have h1 := congrFun
            (covDerivGen4_sub g4 (fun J' => hdAs_diff γ b J') hsum_diff) (Fin.cons a J)
          rw [h1]
          congr 1
          have h2 := congrFun
            (covDerivGen4_finset_sum Finset.univ g4
              (f := fun ρ q J' => christoffel4 g4 q ρ b γ * As ρ q J')
              (fun ρ _ J' => (hΓ_diff ρ b γ).fun_mul (hAs_diff ρ J')))
            (Fin.cons a J)
          rw [h2]
          exact Finset.sum_congr rfl fun ρ _ =>
            covDerivGen4_mul_scalar g4 (hΓ_diff ρ b γ) (hAs_diff ρ) a J
        rw [hterm_sub]
        have hrev_b :
            covDerivGen4 g4 (fun q J' => covDerivGen4 g4 (As γ) q (Fin.cons b J'))
              p (Fin.cons a J) =
            covDerivGen4 g4 (covDerivGen4 g4 (As γ)) p (Fin.cons a (Fin.cons b J)) +
              ∑ κ : Fin 4, christoffel4 g4 p κ a b *
                covDerivGen4 g4 (As γ) p (Fin.cons κ J) := by
          linarith [covDerivGen4_slice g4 (covDerivGen4 g4 (As γ)) p a b J]
        rw [hrev_b]
        simp_rw [covDerivGen4_slice g4 A p b _ J]
        dsimp only [As]
        simp only [Fin.sum_univ_four]
        ring
      rw [hexpand α β, hexpand β α]
      have hΓ_sym : ∀ κ : Fin 4, christoffel4 g4 p κ β α = christoffel4 g4 p κ α β :=
        fun κ => christoffel4_symm hU hlor hp κ β α
      have hih := covDerivGen4_comm_eq hU hg4 hlor hp α β (hAs_cd2 γ) J
      rw [Fin.sum_univ_succ (n := r)]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hupd0 : ∀ ρ : Fin 4,
          Function.update (Fin.cons γ J : Fin (r + 1) → Fin 4) 0 ρ =
            (Fin.cons ρ J : Fin (r + 1) → Fin 4) := by
        intro ρ; ext m; cases m using Fin.cases <;> simp
      have hupds : ∀ (k : Fin r) (ρ : Fin 4),
          Function.update (Fin.cons γ J : Fin (r + 1) → Fin 4) k.succ ρ =
            (Fin.cons γ (Function.update J k ρ) : Fin (r + 1) → Fin 4) := by
        intro k ρ; ext s; cases s using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        | succ s' =>
            by_cases hms : s' = k
            · subst hms; simp
            · have hne : s'.succ ≠ k.succ := fun h => hms (Fin.succ_inj.mp h)
              simp [Function.update_of_ne hne, Function.update_of_ne hms]
      simp_rw [hupd0, hupds, hΓ_sym]
      have hdiff_cancel :
          (covDerivGen4 g4 (covDerivGen4 g4 (As γ)) p (Fin.cons α (Fin.cons β J)) -
           covDerivGen4 g4 (covDerivGen4 g4 (As γ)) p (Fin.cons β (Fin.cons α J))) =
          - ∑ k : Fin r, ∑ ρ : Fin 4,
              riemann4 g4 p ρ (J k) α β * A p (Fin.cons γ (Function.update J k ρ)) := hih
      have hhead_R :
          - (∑ ρ : Fin 4,
              (pderivE4 α (fun q => christoffel4 g4 q ρ β γ) p * As ρ p J +
               christoffel4 g4 p ρ β γ * covDerivGen4 g4 (As ρ) p (Fin.cons α J))) -
          (∑ μ : Fin 4, christoffel4 g4 p μ α γ *
              (covDerivGen4 g4 (As μ) p (Fin.cons β J) -
               ∑ ρ : Fin 4, christoffel4 g4 p ρ β μ * As ρ p J)) +
          (∑ ρ : Fin 4,
              (pderivE4 β (fun q => christoffel4 g4 q ρ α γ) p * As ρ p J +
               christoffel4 g4 p ρ α γ * covDerivGen4 g4 (As ρ) p (Fin.cons β J))) +
          (∑ μ : Fin 4, christoffel4 g4 p μ β γ *
              (covDerivGen4 g4 (As μ) p (Fin.cons α J) -
               ∑ ρ : Fin 4, christoffel4 g4 p ρ α μ * As ρ p J)) =
          - ∑ ρ : Fin 4, riemann4 g4 p ρ γ α β * A p (Fin.cons ρ J) := by
        unfold riemann4
        dsimp only [As]
        simp only [Fin.sum_univ_four]
        ring
      linarith

/-- Raising the first index of `riemannCov4` back to `riemann4`:
`R^ρ_{σαβ} = ∑_τ g^{ρτ} R_{τσαβ}`. -/
lemma riemann4_eq_ginv_riemannCov4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (ρ σ α β : Fin 4) :
    riemann4 g4 p ρ σ α β = ∑ τ : Fin 4, (g4 p)⁻¹ ρ τ * riemannCov4 g4 p τ σ α β := by
  have hId := (g4_mul_inv_of_lorentzian hlor hp).2.1
  unfold riemannCov4
  trans (∑ μ : Fin 4, (∑ τ : Fin 4, (g4 p)⁻¹ ρ τ * g4 p τ μ) * riemann4 g4 p μ σ α β)
  · have hd : ∀ μ : Fin 4, (∑ τ : Fin 4, (g4 p)⁻¹ ρ τ * g4 p τ μ) = if ρ = μ then 1 else 0 :=
      fun μ => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId ρ) μ
    simp_rw [hd]; simp
  · simp only [Fin.sum_univ_four]; ring

/-- Inductive AST for homogeneous degree-`d` bilinear `g^{-1}`-contractions of iterated covariant
Riemann tensors `F_{i₁} ⊗ F_{i₂}` (`i₁ + i₂ = d`) producing a `(0, r)` tensor field. -/
inductive CurvBilinExpr : ℕ → ℕ → Type
  | zero {d r : ℕ} : CurvBilinExpr d r
  | add {d r : ℕ} : CurvBilinExpr d r → CurvBilinExpr d r → CurvBilinExpr d r
  | smul {d r : ℕ} (c : ℝ) : CurvBilinExpr d r → CurvBilinExpr d r
  | reindex {d r₁ r₂ : ℕ} (σ : Fin r₁ ≃ Fin r₂) :
      CurvBilinExpr d r₁ → CurvBilinExpr d r₂
  | trace2 {d r : ℕ} : CurvBilinExpr d (r + 2) → CurvBilinExpr d r
  | prod {d : ℕ} (i₁ i₂ : ℕ) (hdeg : i₁ + i₂ = d) :
      CurvBilinExpr d ((i₁ + 4) + (i₂ + 4))

/-- Finite `Fin n` sum inside `CurvBilinExpr`. -/
def finSumCurvBilinExpr : {n d r : ℕ} → (Fin n → CurvBilinExpr d r) → CurvBilinExpr d r
  | 0, _, _, _ => .zero
  | _ + 1, _, _, f => .add (f 0) (finSumCurvBilinExpr (fun k => f k.succ))

/-- Concrete tensor-field evaluation of a `CurvBilinExpr d r`. -/
def CurvBilinExpr.eval (g4 : Sym2Field4) : {d r : ℕ} → CurvBilinExpr d r → GenTensorField4 r
  | _, _, .zero => fun _ _ => 0
  | _, _, .add e₁ e₂ => fun p I => e₁.eval g4 p I + e₂.eval g4 p I
  | _, _, .smul c e => fun p I => c * e.eval g4 p I
  | _, _, .reindex σ e => reindexGen4 σ (e.eval g4)
  | _, _, .trace2 e => traceHead2Gen4 g4 (e.eval g4)
  | _, _, .prod i₁ i₂ _ =>
      tensorProdGen4 (iteratedCovRiemannGen4 g4 i₁) (iteratedCovRiemannGen4 g4 i₂)

lemma finSumCurvBilinExpr_eval (g4 : Sym2Field4) :
    ∀ {n d r : ℕ} (f : Fin n → CurvBilinExpr d r) (p : SpacetimePt4) (I : Fin r → Fin 4),
      (finSumCurvBilinExpr f).eval g4 p I = ∑ k : Fin n, (f k).eval g4 p I
  | 0, _, _, _, _, _ => by simp [finSumCurvBilinExpr, CurvBilinExpr.eval]
  | _ + 1, _, _, f, p, I => by
      rw [Fin.sum_univ_succ]
      simp only [finSumCurvBilinExpr, CurvBilinExpr.eval]
      rw [finSumCurvBilinExpr_eval g4 (fun k => f k.succ) p I]

/-- Smoothness of `e.eval g4` (`g4 ∈ C^{m + d + 2}` gives `e.eval g4 ∈ C^m`). -/
lemma CurvBilinExpr.contDiffOn_eval {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U) :
    ∀ {d r : ℕ} (e : CurvBilinExpr d r) {m : ℕ},
      (∀ α β : Fin 4, ContDiffOn ℝ ((m + d + 2 : ℕ)) (fun p => g4 p α β) U) →
      ∀ I : Fin r → Fin 4, ContDiffOn ℝ m (fun p => e.eval g4 p I) U
  | _, _, .zero, _, _, _ => by
      simp only [CurvBilinExpr.eval]; exact contDiffOn_const
  | _, _, .add e₁ e₂, _, hg4, I => by
      simp only [CurvBilinExpr.eval]
      exact (e₁.contDiffOn_eval hU hlor hg4 I).add (e₂.contDiffOn_eval hU hlor hg4 I)
  | _, _, .smul _ e, _, hg4, I => by
      simp only [CurvBilinExpr.eval]
      exact contDiffOn_const.mul (e.contDiffOn_eval hU hlor hg4 I)
  | _, _, .reindex σ e, _, hg4, I => by
      simp only [CurvBilinExpr.eval, reindexGen4, reindexVal4]
      exact e.contDiffOn_eval hU hlor hg4 (I ∘ σ)
  | d, _, .trace2 e, m, hg4, K => by
      simp only [CurvBilinExpr.eval, traceHead2Gen4, traceHead2Val4]
      have hg4_m : ∀ α β : Fin 4, ContDiffOn ℝ m (fun p => g4 p α β) U := fun α β =>
        (hg4 α β).of_le (by exact_mod_cast (by omega : m ≤ m + d + 2))
      have hinv : ∀ α β : Fin 4, ContDiffOn ℝ m (fun p => (g4 p)⁻¹ α β) U :=
        contDiffOn_inv_matrix4 hg4_m fun p hp => ne_of_lt (hlor.det_neg p hp)
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        (hinv α β).mul (e.contDiffOn_eval hU hlor hg4 (Fin.cons α (Fin.cons β K)))
  | d, _, .prod i₁ i₂ hdeg, m, hg4, I => by
      simp only [CurvBilinExpr.eval, tensorProdGen4, tensorProdVal4]
      have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ ((m + i₁ + 2 : ℕ)) (fun p => g4 p α β) U :=
        fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : m + i₁ + 2 ≤ m + d + 2))
      have hg4_2 : ∀ α β : Fin 4, ContDiffOn ℝ ((m + i₂ + 2 : ℕ)) (fun p => g4 p α β) U :=
        fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : m + i₂ + 2 ≤ m + d + 2))
      exact (contDiffOn_iteratedCovRiemannGen4 hU hlor i₁ m hg4_1 _).mul
        (contDiffOn_iteratedCovRiemannGen4 hU hlor i₂ m hg4_2 _)

/-- Symbolic covariant differentiation `∇ : CurvBilinExpr d r → CurvBilinExpr (d + 1) (r + 1)`. -/
def CurvBilinExpr.deriv : {d r : ℕ} → CurvBilinExpr d r → CurvBilinExpr (d + 1) (r + 1)
  | _, _, .zero => .zero
  | _, _, .add e₁ e₂ => .add e₁.deriv e₂.deriv
  | _, _, .smul c e => .smul c e.deriv
  | _, _, .reindex σ e => .reindex (liftHeadEquiv4 σ) e.deriv
  | _, r, .trace2 e => .trace2 (.reindex (swap012Equiv4 r) e.deriv)
  | d, _, .prod i₁ i₂ hdeg =>
      .add
        (.reindex (tensorDerivLeftEquiv4 (i₁ + 4) (i₂ + 4))
          (.prod (i₁ + 1) i₂ (by omega : (i₁ + 1) + i₂ = d + 1)))
        (.reindex (tensorDerivRightEquiv4 (i₁ + 4) (i₂ + 4))
          (.prod i₁ (i₂ + 1) (by omega : i₁ + (i₂ + 1) = d + 1)))

/-- Soundness of symbolic covariant differentiation:
`covDerivGen4 g4 (e.eval g4) p = (e.deriv).eval g4 p` for every `e : CurvBilinExpr d r`. -/
lemma CurvBilinExpr.covDeriv_eval {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    ∀ {d r : ℕ} (e : CurvBilinExpr d r),
      (∀ α β : Fin 4, ContDiffOn ℝ ((d + 3 : ℕ)) (fun q => g4 q α β) U) →
      covDerivGen4 g4 (e.eval g4) p = (e.deriv).eval g4 p
  | _, r, .zero, _ => by
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      exact covDerivGen4_zero g4 r p
  | d, _, .add e₁ e₂, hg4 => by
      have hg4' : ∀ α β : Fin 4, ContDiffOn ℝ ((1 + d + 2 : ℕ)) (fun q => g4 q α β) U := by
        have heq : 1 + d + 2 = d + 3 := by omega
        simpa [heq] using hg4
      have hd1 : ∀ I, DifferentiableAt ℝ (fun q => e₁.eval g4 q I) p := fun I =>
        differentiableAt_of_contDiffOn hU (le_refl 1) (e₁.contDiffOn_eval hU hlor hg4' I) hp
      have hd2 : ∀ I, DifferentiableAt ℝ (fun q => e₂.eval g4 q I) p := fun I =>
        differentiableAt_of_contDiffOn hU (le_refl 1) (e₂.contDiffOn_eval hU hlor hg4' I) hp
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      rw [covDerivGen4_add g4 hd1 hd2,
          e₁.covDeriv_eval hU hlor hp hg4, e₂.covDeriv_eval hU hlor hp hg4]
  | _, _, .smul c e, hg4 => by
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      rw [covDerivGen4_smul g4 c (e.eval g4) p, e.covDeriv_eval hU hlor hp hg4]
  | _, _, .reindex σ e, hg4 => by
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      rw [covDerivGen4_reindexGen4 g4 σ (e.eval g4) p, e.covDeriv_eval hU hlor hp hg4]
      rfl
  | d, r, .trace2 e, hg4 => by
      have hg4' : ∀ α β : Fin 4, ContDiffOn ℝ ((1 + d + 2 : ℕ)) (fun q => g4 q α β) U := by
        have heq : 1 + d + 2 = d + 3 := by omega
        simpa [heq] using hg4
      have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U := fun α β =>
        (hg4 α β).of_le (by exact_mod_cast (by omega : 1 ≤ d + 3))
      have hd : ∀ I, DifferentiableAt ℝ (fun q => e.eval g4 q I) p := fun I =>
        differentiableAt_of_contDiffOn hU (le_refl 1) (e.contDiffOn_eval hU hlor hg4' I) hp
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      rw [covDerivGen4_traceHead2Gen4 hU hg4_1 hlor hp hd, e.covDeriv_eval hU hlor hp hg4]
      rfl
  | d, _, .prod i₁ i₂ hdeg, hg4 => by
      have hd1 : ∀ I₁, DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 i₁ q I₁) p := by
        intro I₁
        have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ ((1 + i₁ + 2 : ℕ)) (fun q => g4 q α β) U :=
          fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : 1 + i₁ + 2 ≤ d + 3))
        exact differentiableAt_of_contDiffOn hU (le_refl 1)
          (contDiffOn_iteratedCovRiemannGen4 hU hlor i₁ 1 hg4_1 I₁) hp
      have hd2 : ∀ I₂, DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 i₂ q I₂) p := by
        intro I₂
        have hg4_2 : ∀ α β : Fin 4, ContDiffOn ℝ ((1 + i₂ + 2 : ℕ)) (fun q => g4 q α β) U :=
          fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : 1 + i₂ + 2 ≤ d + 3))
        exact differentiableAt_of_contDiffOn hU (le_refl 1)
          (contDiffOn_iteratedCovRiemannGen4 hU hlor i₂ 1 hg4_2 I₂) hp
      simp only [CurvBilinExpr.deriv, CurvBilinExpr.eval]
      rw [covDerivGen4_tensorProdGen4 g4 hd1 hd2]
      rfl

/-- Universal rank-only norm bound constant for `e : CurvBilinExpr d r`. -/
def CurvBilinExpr.normConst : {d r : ℕ} → CurvBilinExpr d r → ℝ
  | _, _, .zero => 0
  | _, _, .add e₁ e₂ => e₁.normConst + e₂.normConst
  | _, _, .smul c e => |c| * e.normConst
  | _, _, .reindex _ e => e.normConst
  | _, _, .trace2 e => 2 * e.normConst
  | _, _, .prod _ _ _ => 1

lemma CurvBilinExpr.normConst_nonneg :
    ∀ {d r : ℕ} (e : CurvBilinExpr d r), 0 ≤ e.normConst
  | _, _, .zero => by simp only [CurvBilinExpr.normConst]; exact le_refl 0
  | _, _, .add e₁ e₂ => by
      simp only [CurvBilinExpr.normConst]
      exact add_nonneg e₁.normConst_nonneg e₂.normConst_nonneg
  | _, _, .smul c e => by
      simp only [CurvBilinExpr.normConst]
      exact mul_nonneg (abs_nonneg c) e.normConst_nonneg
  | _, _, .reindex _ e => by
      simp only [CurvBilinExpr.normConst]; exact e.normConst_nonneg
  | _, _, .trace2 e => by
      simp only [CurvBilinExpr.normConst]
      exact mul_nonneg (by norm_num) e.normConst_nonneg
  | _, _, .prod _ _ _ => by
      simp only [CurvBilinExpr.normConst]; exact zero_le_one

/-- Universal `G_u`-norm bound for any `e : CurvBilinExpr d r` and any unit timelike observer `u`. -/
lemma CurvBilinExpr.norm_eval_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {d r : ℕ} (e : CurvBilinExpr d r) :
    genObserverNorm4 g4 p u (e.eval g4 p) ≤
      e.normConst *
        ∑ i ∈ Finset.range (d + 1),
          genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 i p) *
            genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 (d - i) p) := by
  induction e with
  | @zero r =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst, zero_mul]
      have h0 : genObserverNorm4 g4 p u (fun (_ : Fin r → Fin 4) => (0 : ℝ)) = 0 := by
        simpa using genObserverNorm4_smul hlor hp hunit 0 (fun (_ : Fin r → Fin 4) => (0 : ℝ))
      rw [h0]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst]
      calc genObserverNorm4 g4 p u (fun I => e₁.eval g4 p I + e₂.eval g4 p I)
          ≤ genObserverNorm4 g4 p u (e₁.eval g4 p) +
              genObserverNorm4 g4 p u (e₂.eval g4 p) :=
            genObserverNorm4_add_le hlor hp hunit _ _
        _ ≤ e₁.normConst * _ + e₂.normConst * _ := add_le_add ih₁ ih₂
        _ = (e₁.normConst + e₂.normConst) * _ := (add_mul _ _ _).symm
  | smul c e ih =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst]
      rw [genObserverNorm4_smul hlor hp hunit c (e.eval g4 p), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)
  | reindex σ e ih =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst, reindexGen4]
      rw [genObserverNorm4_reindexVal4 hlor hp hunit σ (e.eval g4 p)]
      exact ih
  | trace2 e ih =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst, traceHead2Gen4]
      calc genObserverNorm4 g4 p u (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β) (e.eval g4 p))
          ≤ 2 * genObserverNorm4 g4 p u (e.eval g4 p) :=
            genObserverNorm4_traceHead2Val4_le hlor hp hunit (e.eval g4 p)
        _ ≤ 2 * (e.normConst * _) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 * e.normConst) * _ := (mul_assoc _ _ _).symm
  | prod i₁ i₂ hdeg =>
      simp only [CurvBilinExpr.eval, CurvBilinExpr.normConst, tensorProdGen4, one_mul]
      rw [genObserverNorm4_tensorProdVal4 hlor hp hunit]
      have hi₁_mem : i₁ ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hsub : i₂ = d - i₁ := by omega
      have hf2 :
          genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 i₂ p) =
            genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 (d - i₁) p) :=
        congrArg (fun k => genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 k p)) hsub
      rw [hf2]
      exact Finset.single_le_sum
        (f := fun i =>
          genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 i p) *
            genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 (d - i) p))
        (fun i _ => mul_nonneg (genObserverNorm4_nonneg _ _ _ _)
          (genObserverNorm4_nonneg _ _ _ _))
        hi₁_mem

/-- Slot bijection for the `k`-th summand of the Ricci commutator `[∇_a, ∇_b] F_m`, mapping
`F_0 ⊗ F_m` slots to `(ρ, τ, a, b, J_0, ..., J_{m+3})`. -/
def ricciCommTermEquiv4 (m : ℕ) (k : Fin (m + 4)) :
    Fin ((0 + 4) + (m + 4)) ≃ Fin (((m + 4) + 2) + 2) :=
  let i0 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 0
  let i1 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 1
  let ik : Fin ((0 + 4) + (m + 4)) := Fin.natAdd 4 k
  ((Equiv.swap i0 i1).trans (Equiv.swap i0 ik)).trans (finCongr (by omega))

/-- Symbolic `CurvBilinExpr` representing `([∇_a, ∇_b] F_m)(J)` at `Fin.cons a (Fin.cons b J)`. -/
def ricciCommExpr (m : ℕ) : CurvBilinExpr m ((m + 4) + 2) :=
  .smul (-1)
    (finSumCurvBilinExpr fun k : Fin (m + 4) =>
      .trace2 (.reindex (ricciCommTermEquiv4 m k) (.prod 0 m (Nat.zero_add m))))

/-- Exact evaluation identity of `ricciCommExpr m`:
`(ricciCommExpr m).eval g4 p (Fin.cons a (Fin.cons b J)) =
 (∇_a (∇ F_m))(b :: J) - (∇_b (∇ F_m))(a :: J)`. -/
lemma ricciCommExpr_eval_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) {m : ℕ}
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ ((m + 4 : ℕ)) (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (a b : Fin 4) (J : Fin (m + 4) → Fin 4) :
    (ricciCommExpr m).eval g4 p (Fin.cons a (Fin.cons b J)) =
      covDerivGen4 g4 (iteratedCovRiemannGen4 g4 (m + 1)) p (Fin.cons a (Fin.cons b J)) -
        covDerivGen4 g4 (iteratedCovRiemannGen4 g4 (m + 1)) p (Fin.cons b (Fin.cons a J)) := by
  have hg4_2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun q => g4 q α β) U := fun α β =>
    (hg4 α β).of_le (by exact_mod_cast (by omega : 2 ≤ m + 4))
  have hFm_cd2 : ∀ I : Fin (m + 4) → Fin 4,
      ContDiffOn ℝ 2 (fun q => iteratedCovRiemannGen4 g4 m q I) U := by
    have heq : 2 + m + 2 = m + 4 := by omega
    exact contDiffOn_iteratedCovRiemannGen4 hU hlor m 2 (by simpa [heq] using hg4)
  rw [iteratedCovRiemannGen4_succ,
      covDerivGen4_comm_eq hU hg4_2 hlor hp a b hFm_cd2 J]
  simp only [ricciCommExpr, CurvBilinExpr.eval, finSumCurvBilinExpr_eval]
  have hneg : ∀ x : ℝ, (-1 : ℝ) * x = - x := fun x => by ring
  rw [hneg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [riemann4_eq_ginv_riemannCov4 hlor hp _ (J k) a b, Finset.sum_mul]
  unfold traceHead2Gen4 traceHead2Val4 reindexGen4 reindexVal4
    tensorProdGen4 tensorProdVal4
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
  let M : Fin (((m + 4) + 2) + 2) → Fin 4 := Fin.cons ρ (Fin.cons τ (Fin.cons a (Fin.cons b J)))
  let e_sz : Fin ((0 + 4) + (m + 4)) ≃ Fin (((m + 4) + 2) + 2) := finCongr (by omega)
  let i0 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 0
  let i1 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 1
  let i2 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 2
  let i3 : Fin ((0 + 4) + (m + 4)) := Fin.castAdd (m + 4) 3
  let ik : Fin ((0 + 4) + (m + 4)) := Fin.natAdd 4 k
  have hM0 : M (e_sz i0) = ρ := by
    have h : e_sz i0 = 0 := Fin.ext (by simp [e_sz, i0])
    rw [h]; rfl
  have hM1 : M (e_sz i1) = τ := by
    have h : e_sz i1 = (0 : Fin ((m + 4) + 2 + 1)).succ := Fin.ext (by simp [e_sz, i1])
    rw [h]; rfl
  have hM2 : M (e_sz i2) = a := by
    have h : e_sz i2 = (0 : Fin ((m + 4) + 2)).succ.succ :=
      Fin.ext (by simp [e_sz, i2, Nat.mod_eq_of_lt (by omega : 2 < m + 4 + 2 + 2)])
    rw [h]; rfl
  have hM3 : M (e_sz i3) = b := by
    have h : e_sz i3 = (0 : Fin ((m + 4) + 1)).succ.succ.succ :=
      Fin.ext (by simp [e_sz, i3])
    rw [h]; rfl
  have hMs : ∀ s : Fin (m + 4), M (e_sz (Fin.natAdd 4 s)) = J s := by
    intro s
    have h : e_sz (Fin.natAdd 4 s) = s.succ.succ.succ.succ :=
      Fin.ext (by simp [e_sz, Fin.val_succ])
    rw [h]; rfl
  have hi01 : i0 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hi1k : i1 ≠ ik := fun h => by have hv := congrArg Fin.val h; simp [i1, ik] at hv; omega
  have h20 : i2 ≠ i0 := fun h => absurd (congrArg Fin.val h) (by simp [i2, i0])
  have h21 : i2 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by simp [i2, i1])
  have h2k : i2 ≠ ik := fun h => by have hv := congrArg Fin.val h; simp [i2, ik] at hv; omega
  have h30 : i3 ≠ i0 := fun h => absurd (congrArg Fin.val h) (by simp [i3, i0])
  have h31 : i3 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by simp [i3, i1])
  have h3k : i3 ≠ ik := fun h => by have hv := congrArg Fin.val h; simp [i3, ik] at hv; omega
  have hF0_idx :
      (fun i₁ : Fin 4 => M (ricciCommTermEquiv4 m k (Fin.castAdd (m + 4) i₁))) =
      (Fin.cons τ (Fin.cons (J k) (Fin.cons a (Fin.cons b Fin.elim0))) : Fin 4 → Fin 4) := by
    funext i₁
    fin_cases i₁
    · change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 i0))) = τ
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi01.symm hi1k, hM1]
    · change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 i1))) = J k
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left, hMs k]
    · change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 i2))) = a
      rw [Equiv.swap_apply_of_ne_of_ne h20 h21, Equiv.swap_apply_of_ne_of_ne h20 h2k, hM2]
    · change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 i3))) = b
      rw [Equiv.swap_apply_of_ne_of_ne h30 h31, Equiv.swap_apply_of_ne_of_ne h30 h3k, hM3]
  have hFm_idx :
      (fun s : Fin (m + 4) => M (ricciCommTermEquiv4 m k (Fin.natAdd 4 s))) =
      Function.update J k ρ := by
    funext s
    let is : Fin ((0 + 4) + (m + 4)) := Fin.natAdd 4 s
    have hs0 : is ≠ i0 := fun h => by have hv := congrArg Fin.val h; simp [is, i0] at hv
    have hs1 : is ≠ i1 := fun h => by have hv := congrArg Fin.val h; simp [is, i1] at hv; omega
    by_cases hsk : s = k
    · subst hsk
      change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 ik))) = Function.update J s ρ s
      rw [Equiv.swap_apply_of_ne_of_ne hs0 hs1, Equiv.swap_apply_right,
          Function.update_self, hM0]
    · have hne : is ≠ ik := fun h => hsk (Fin.ext (by simpa [is, ik] using congrArg Fin.val h))
      change M (e_sz (Equiv.swap i0 ik (Equiv.swap i0 i1 is))) = Function.update J k ρ s
      rw [Equiv.swap_apply_of_ne_of_ne hs0 hs1, Equiv.swap_apply_of_ne_of_ne hs0 hne,
          Function.update_of_ne hsk, hMs s]
  dsimp [Function.comp]
  change (g4 p)⁻¹ ρ τ *
      (iteratedCovRiemannGen4 g4 0 p
        (fun i₁ => M (ricciCommTermEquiv4 m k (Fin.castAdd (m + 4) i₁))) *
       iteratedCovRiemannGen4 g4 m p
        (fun i₂ => M (ricciCommTermEquiv4 m k (Fin.natAdd 4 i₂)))) = _
  rw [hF0_idx, hFm_idx]
  have hF0_eval :
      iteratedCovRiemannGen4 g4 0 p
        (Fin.cons τ (Fin.cons (J k) (Fin.cons a (Fin.cons b Fin.elim0)))) =
      riemannCov4 g4 p τ (J k) a b := rfl
  rw [hF0_eval]
  ring

/-! ### 3B. Right-skewness, `curlLastGen4` / `divLastGen4`, and commuted vacuum Bianchi bounds -/

/-- Recursive skew-symmetry in the last two `2`-form slots of a `(0, r + 2)` tensor value. -/
def IsRightSkewGen4 : {r : ℕ} → GenTensorVal4 (r + 2) → Prop
  | 0, A => ∀ μ ν : Fin 4, A ![μ, ν] = - A ![ν, μ]
  | _ + 1, A => ∀ α : Fin 4, IsRightSkewGen4 (fun J => A (Fin.cons α J))

lemma isRightSkewGen4_zero_val :
    ∀ {r : ℕ}, IsRightSkewGen4 (r := r) (fun _ => 0)
  | 0 => fun _ _ => by simp
  | _ + 1 => fun _ => isRightSkewGen4_zero_val

lemma isRightSkewGen4_add :
    ∀ {r : ℕ} {A B : GenTensorVal4 (r + 2)},
      IsRightSkewGen4 A → IsRightSkewGen4 B → IsRightSkewGen4 (fun I => A I + B I)
  | 0, _, _, hA, hB => fun μ ν => by dsimp only; rw [hA μ ν, hB μ ν]; ring
  | _ + 1, _, _, hA, hB => fun α => isRightSkewGen4_add (hA α) (hB α)

lemma isRightSkewGen4_sub :
    ∀ {r : ℕ} {A B : GenTensorVal4 (r + 2)},
      IsRightSkewGen4 A → IsRightSkewGen4 B → IsRightSkewGen4 (fun I => A I - B I)
  | 0, _, _, hA, hB => fun μ ν => by dsimp only; rw [hA μ ν, hB μ ν]; ring
  | _ + 1, _, _, hA, hB => fun α => isRightSkewGen4_sub (hA α) (hB α)

lemma isRightSkewGen4_smul (c : ℝ) :
    ∀ {r : ℕ} {A : GenTensorVal4 (r + 2)},
      IsRightSkewGen4 A → IsRightSkewGen4 (fun I => c * A I)
  | 0, _, hA => fun μ ν => by dsimp only; rw [hA μ ν]; ring
  | _ + 1, _, hA => fun α => isRightSkewGen4_smul c (hA α)

lemma isRightSkewGen4_finset_sum {ι : Type*} (s : Finset ι) {r : ℕ}
    {f : ι → GenTensorVal4 (r + 2)} (hf : ∀ i ∈ s, IsRightSkewGen4 (f i)) :
    IsRightSkewGen4 (fun I => ∑ i ∈ s, f i I) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact isRightSkewGen4_zero_val
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact isRightSkewGen4_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Covariant differentiation preserves skew-symmetry in the trailing `2`-form pair. -/
lemma isRightSkewGen4_covDerivGen4 (g4 : Sym2Field4) (p : SpacetimePt4) :
    ∀ {r : ℕ} {A : GenTensorField4 (r + 2)},
      (∀ q : SpacetimePt4, IsRightSkewGen4 (A q)) →
      IsRightSkewGen4 (r := r + 1) (covDerivGen4 g4 A p)
  | 0, A, hA => by
      intro lam μ ν
      dsimp only
      rw [covDerivGen4_cons, covDerivGen4_cons]
      have hp_neg :
          pderivE4 lam (fun q => A q ![μ, ν]) p =
            - pderivE4 lam (fun q => A q ![ν, μ]) p := by
        have hfn : (fun q => A q ![μ, ν]) = fun q => (-1 : ℝ) * A q ![ν, μ] := by
          ext q; rw [hA q μ ν]; ring
        rw [hfn, pderivE4_const_mul]; ring
      rw [hp_neg, Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : ∀ (a b κ : Fin 4),
          Function.update (![a, b] : Fin 2 → Fin 4) 0 κ = ![κ, b] := by
        intro a b κ; ext m; fin_cases m <;> rfl
      have hu1 : ∀ (a b κ : Fin 4),
          Function.update (![a, b] : Fin 2 → Fin 4) 1 κ = ![a, κ] := by
        intro a b κ; ext m; fin_cases m <;> rfl
      have hv0 : ∀ a b : Fin 4, (![a, b] : Fin 2 → Fin 4) 0 = a := fun _ _ => rfl
      have hv1 : ∀ a b : Fin 4, (![a, b] : Fin 2 → Fin 4) 1 = b := fun _ _ => rfl
      simp_rw [hu0, hu1, hv0, hv1]
      have hsk1 : ∀ κ : Fin 4, A p ![κ, ν] = - A p ![ν, κ] := fun κ => hA p κ ν
      have hsk2 : ∀ κ : Fin 4, A p ![μ, κ] = - A p ![κ, μ] := fun κ => hA p μ κ
      simp_rw [hsk1, hsk2]
      simp only [Fin.sum_univ_four]
      ring
  | _ + 1, A, hA => by
      intro lam α
      have hfn :
          (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J))) =
          (fun J =>
            covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J) -
              ∑ κ : Fin 4, christoffel4 g4 p κ lam α * A p (Fin.cons κ J)) := by
        ext J; exact covDerivGen4_slice g4 A p lam α J
      rw [hfn]
      refine isRightSkewGen4_sub
        (isRightSkewGen4_covDerivGen4 g4 p (fun q => hA q α) lam) ?_
      exact isRightSkewGen4_finset_sum Finset.univ fun κ _ =>
        isRightSkewGen4_smul _ (hA p κ)

/-- Every iterated covariant Riemann tensor `F_j = ∇^j Rm` is right-skew in its last two slots. -/
lemma isRightSkewGen4_iteratedCovRiemannGen4 (g4 : Sym2Field4) :
    ∀ (j : ℕ) (p : SpacetimePt4),
      IsRightSkewGen4 (r := j + 2) (iteratedCovRiemannGen4 g4 j p)
  | 0, p => by
      intro α β μ ν
      change riemannCov4 g4 p α β μ ν = - riemannCov4 g4 p α β ν μ
      exact riemannCov4_skew_right g4 p α β μ ν
  | j + 1, p =>
      isRightSkewGen4_covDerivGen4 g4 p (isRightSkewGen4_iteratedCovRiemannGen4 g4 j)

/-- Cyclic 3-form curl on the outer slot `lam` and the last two `2`-form slots of
`D : Fin 4 → GenTensorVal4 (r + 2)`, keeping the `r` spectator slots in order. -/
def curlLastGen4 : {r : ℕ} → (Fin 4 → GenTensorVal4 (r + 2)) → GenTensorVal4 (r + 3)
  | 0, D => fun I => D (I 0) ![I 1, I 2] + D (I 1) ![I 2, I 0] + D (I 2) ![I 0, I 1]
  | _ + 1, D => fun I => curlLastGen4 (fun lam J => D lam (Fin.cons (I 0) J)) (Fin.tail I)

/-- Metric divergence contraction `∑_{λ, μ} ginv^{λμ} D_λ(..., μ, ν)` on the outer slot `lam` and
the penultimate slot `μ`, keeping the `r` spectator slots and final slot `ν`. -/
def divLastGen4 (ginv : Fin 4 → Fin 4 → ℝ) :
    {r : ℕ} → (Fin 4 → GenTensorVal4 (r + 2)) → GenTensorVal4 (r + 1)
  | 0, D => fun I => ∑ lam : Fin 4, ∑ μ : Fin 4, ginv lam μ * D lam ![μ, I 0]
  | _ + 1, D => fun I => divLastGen4 ginv (fun lam J => D lam (Fin.cons (I 0) J)) (Fin.tail I)

lemma curlLastGen4_sub :
    ∀ {r : ℕ} (D₁ D₂ : Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 3) → Fin 4),
      curlLastGen4 (fun lam J => D₁ lam J - D₂ lam J) I =
        curlLastGen4 D₁ I - curlLastGen4 D₂ I
  | 0, D₁, D₂, I => by simp only [curlLastGen4]; ring
  | _ + 1, D₁, D₂, I => curlLastGen4_sub _ _ (Fin.tail I)

lemma curlLastGen4_smul (c : ℝ) :
    ∀ {r : ℕ} (D : Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 3) → Fin 4),
      curlLastGen4 (fun lam J => c * D lam J) I = c * curlLastGen4 D I
  | 0, D, I => by simp only [curlLastGen4]; ring
  | _ + 1, D, I => curlLastGen4_smul c _ (Fin.tail I)

lemma curlLastGen4_finset_sum {ι : Type*} (s : Finset ι) :
    ∀ {r : ℕ} (f : ι → Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 3) → Fin 4),
      curlLastGen4 (fun lam J => ∑ i ∈ s, f i lam J) I =
        ∑ i ∈ s, curlLastGen4 (f i) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro r f I
      induction r with
      | zero => simp [curlLastGen4]
      | succ r ih => exact ih _ (Fin.tail I)
  | @insert a s ha ih =>
      intro r f I
      have hadd : ∀ {r' : ℕ} (D₁ D₂ : Fin 4 → GenTensorVal4 (r' + 2)) (I' : Fin (r' + 3) → Fin 4),
          curlLastGen4 (fun lam J => D₁ lam J + D₂ lam J) I' =
            curlLastGen4 D₁ I' + curlLastGen4 D₂ I' := by
        intro r'
        induction r' with
        | zero => intro D₁ D₂ I'; simp only [curlLastGen4]; ring
        | succ r' ihr => intro D₁ D₂ I'; exact ihr _ _ (Fin.tail I')
      simp_rw [Finset.sum_insert ha]
      rw [hadd, ih]

lemma divLastGen4_sub (ginv : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (D₁ D₂ : Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 1) → Fin 4),
      divLastGen4 ginv (fun lam J => D₁ lam J - D₂ lam J) I =
        divLastGen4 ginv D₁ I - divLastGen4 ginv D₂ I
  | 0, D₁, D₂, I => by
      simp only [divLastGen4, mul_sub, Finset.sum_sub_distrib]
  | _ + 1, D₁, D₂, I => divLastGen4_sub ginv _ _ (Fin.tail I)

lemma divLastGen4_smul (ginv : Fin 4 → Fin 4 → ℝ) (c : ℝ) :
    ∀ {r : ℕ} (D : Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 1) → Fin 4),
      divLastGen4 ginv (fun lam J => c * D lam J) I = c * divLastGen4 ginv D I
  | 0, D, I => by
      simp only [divLastGen4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ =>
        Finset.sum_congr rfl fun μ _ => by ring
  | _ + 1, D, I => divLastGen4_smul ginv c _ (Fin.tail I)

lemma divLastGen4_finset_sum {ι : Type*} (s : Finset ι) (ginv : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (f : ι → Fin 4 → GenTensorVal4 (r + 2)) (I : Fin (r + 1) → Fin 4),
      divLastGen4 ginv (fun lam J => ∑ i ∈ s, f i lam J) I =
        ∑ i ∈ s, divLastGen4 ginv (f i) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro r f I
      induction r with
      | zero => simp [divLastGen4]
      | succ r ih => exact ih _ (Fin.tail I)
  | @insert a s ha ih =>
      intro r f I
      have hadd : ∀ {r' : ℕ} (D₁ D₂ : Fin 4 → GenTensorVal4 (r' + 2)) (I' : Fin (r' + 1) → Fin 4),
          divLastGen4 ginv (fun lam J => D₁ lam J + D₂ lam J) I' =
            divLastGen4 ginv D₁ I' + divLastGen4 ginv D₂ I' := by
        intro r'
        induction r' with
        | zero => intro D₁ D₂ I'; simp only [divLastGen4, mul_add, Finset.sum_add_distrib]
        | succ r' ihr => intro D₁ D₂ I'; exact ihr _ _ (Fin.tail I')
      simp_rw [Finset.sum_insert ha]
      rw [hadd, ih]

/-- Slot permutation moving the third-from-last slot of `Fin (r + 3)` to slot `0`. -/
def curlBasePermEquiv4 : (r : ℕ) → Fin (r + 3) ≃ Fin (r + 3)
  | 0 => Equiv.refl (Fin 3)
  | r + 1 => (Equiv.swap 0 1).trans (liftHeadEquiv4 (curlBasePermEquiv4 r))

/-- Cyclic permutation `(0, 1, 2) ↦ (1, 2, 0)` on the last three slots of `Fin (r + 3)`. -/
def cycleLast3Equiv4 : (r : ℕ) → Fin (r + 3) ≃ Fin (r + 3)
  | 0 => (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)
  | r + 1 => liftHeadEquiv4 (cycleLast3Equiv4 r)

/-- Exact representation of `curlLastGen4` as a sum of three slot permutations. -/
lemma curlLastGen4_eq_reindex_sum :
    ∀ {r : ℕ} (A : GenTensorVal4 (r + 3)) (I : Fin (r + 3) → Fin 4),
      curlLastGen4 (fun lam J => A (Fin.cons lam J)) I =
        reindexVal4 (curlBasePermEquiv4 r) A I +
        reindexVal4 ((curlBasePermEquiv4 r).trans (cycleLast3Equiv4 r)) A I +
        reindexVal4 ((curlBasePermEquiv4 r).trans
          ((cycleLast3Equiv4 r).trans (cycleLast3Equiv4 r))) A I
  | 0, A, I => by
      dsimp [curlLastGen4, reindexVal4, curlBasePermEquiv4, cycleLast3Equiv4]
      have h0 : (Fin.cons (I 0) ![I 1, I 2] : Fin 3 → Fin 4) = I := by
        ext m; fin_cases m <;> rfl
      have h1 : (Fin.cons (I 1) ![I 2, I 0] : Fin 3 → Fin 4) =
          (I ∘ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2))) := by
        ext m; fin_cases m <;> rfl
      have h2 : (Fin.cons (I 2) ![I 0, I 1] : Fin 3 → Fin 4) =
          (I ∘ (((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)).trans
            ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)))) := by
        ext m; fin_cases m <;> rfl
      rw [h0, h1, h2]
      rfl
  | r + 1, A, I => by
      have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
      rw [hI]
      set α := I 0
      set K := Fin.tail I
      have hcons :
          curlLastGen4 (r := r + 1) (fun lam J => A (Fin.cons lam J)) (Fin.cons α K) =
            curlLastGen4 (r := r) (fun lam J => A (Fin.cons lam (Fin.cons α J))) K := rfl
      have hsw :
          (fun lam (J : Fin (r + 2) → Fin 4) => A (Fin.cons lam (Fin.cons α J))) =
          (fun lam (J : Fin (r + 2) → Fin 4) =>
            (fun I' : Fin (r + 3) → Fin 4 => A ((Fin.cons α I' : Fin (r + 4) → Fin 4) ∘
              Equiv.swap 0 1)) (Fin.cons lam J)) := by
        ext lam J
        congr 1
        ext m
        cases m using Fin.cases with
        | zero => rfl
        | succ m' => cases m' using Fin.cases <;> rfl
      rw [hcons, hsw,
          curlLastGen4_eq_reindex_sum (fun I' : Fin (r + 3) → Fin 4 =>
            A ((Fin.cons α I' : Fin (r + 4) → Fin 4) ∘ Equiv.swap 0 1)) K]
      have hstep : ∀ σ : Fin (r + 3) ≃ Fin (r + 3),
          reindexVal4 σ (fun I' : Fin (r + 3) → Fin 4 =>
            A ((Fin.cons α I' : Fin (r + 4) → Fin 4) ∘ Equiv.swap 0 1)) K =
          A ((Fin.cons α K : Fin (r + 4) → Fin 4) ∘
            ((Equiv.swap 0 1).trans (liftHeadEquiv4 σ))) := by
        intro σ
        dsimp [reindexVal4]
        congr 1
        ext m
        cases m using Fin.cases with
        | zero => rfl
        | succ m' => cases m' using Fin.cases <;> rfl
      rw [hstep (curlBasePermEquiv4 r),
          hstep ((curlBasePermEquiv4 r).trans (cycleLast3Equiv4 r)),
          hstep ((curlBasePermEquiv4 r).trans ((cycleLast3Equiv4 r).trans (cycleLast3Equiv4 r)))]
      dsimp [reindexVal4, curlBasePermEquiv4, cycleLast3Equiv4]
      congr 2
      · congr 1; funext m
        cases m using Fin.cases with
        | zero => rfl
        | succ m₁ => cases m₁ using Fin.cases <;> rfl
      · funext m
        cases m using Fin.cases with
        | zero => rfl
        | succ m₁ => cases m₁ using Fin.cases <;> rfl

/-- Slot permutation bringing `(lam, S_0, ..., S_{r-1}, μ, ν)` to `(lam, μ, S_0, ..., S_{r-1}, ν)`
for `traceHead2Val4`. -/
def divPermEquiv4 : (r : ℕ) → Fin (r + 3) ≃ Fin (r + 3)
  | 0 => Equiv.refl (Fin 3)
  | r + 1 =>
      (Equiv.swap 0 1).trans
        ((liftHeadEquiv4 (divPermEquiv4 r)).trans
          ((Equiv.swap 0 1).trans (Equiv.swap 1 2)))

/-- Exact representation of `divLastGen4` as `traceHead2Val4` composed with `divPermEquiv4`. -/
lemma divLastGen4_eq_traceHead2_reindex (ginv : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} (A : GenTensorVal4 (r + 3)) (K : Fin (r + 1) → Fin 4),
      divLastGen4 ginv (fun lam J => A (Fin.cons lam J)) K =
        traceHead2Val4 ginv (reindexVal4 (divPermEquiv4 r) A) K
  | 0, A, K => by
      dsimp [divLastGen4, traceHead2Val4, reindexVal4, divPermEquiv4]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
      have h : (Fin.cons lam ![μ, K 0] : Fin 3 → Fin 4) =
          (Fin.cons lam (Fin.cons μ K) : Fin 3 → Fin 4) := by
        ext m; fin_cases m <;> rfl
      rw [h]
  | r + 1, A, K_full => by
      have hKf : K_full = Fin.cons (K_full 0) (Fin.tail K_full) :=
        (Fin.cons_self_tail K_full).symm
      rw [hKf]
      set α := K_full 0
      set K := Fin.tail K_full
      have hcons :
          divLastGen4 ginv (r := r + 1) (fun lam J => A (Fin.cons lam J)) (Fin.cons α K) =
            divLastGen4 ginv (r := r) (fun lam J => A (Fin.cons lam (Fin.cons α J))) K := rfl
      have hsw :
          (fun lam (J : Fin (r + 2) → Fin 4) => A (Fin.cons lam (Fin.cons α J))) =
          (fun lam (J : Fin (r + 2) → Fin 4) =>
            (fun I' : Fin (r + 3) → Fin 4 =>
              A ((Fin.cons α I' : Fin (r + 4) → Fin 4) ∘ Equiv.swap 0 1)) (Fin.cons lam J)) := by
        ext lam J
        congr 1
        ext m
        cases m using Fin.cases with
        | zero => rfl
        | succ m' => cases m' using Fin.cases <;> rfl
      rw [hcons, hsw,
          divLastGen4_eq_traceHead2_reindex ginv
            (fun I' : Fin (r + 3) → Fin 4 =>
              A ((Fin.cons α I' : Fin (r + 4) → Fin 4) ∘ Equiv.swap 0 1)) K]
      unfold traceHead2Val4 reindexVal4
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
      refine congrArg (fun x => ginv lam μ * A x) (funext fun m => ?_)
      have hMN : ∀ x : Fin (r + 3),
          (Fin.cons lam (Fin.cons μ (Fin.cons α K)) : Fin (r + 4) → Fin 4)
            (Equiv.swap 1 2 (Equiv.swap 0 1 x.succ)) =
          (Fin.cons lam (Fin.cons μ K) : Fin (r + 3) → Fin 4) x := by
        intro x
        cases x using Fin.cases with
        | zero => rfl
        | succ x₁ => cases x₁ using Fin.cases <;> rfl
      cases m using Fin.cases with
      | zero => exact (hMN (divPermEquiv4 r 0)).symm
      | succ m₁ =>
          cases m₁ using Fin.cases with
          | zero => rfl
          | succ i => exact (hMN (divPermEquiv4 r i.succ)).symm

/-- Covariant differentiation commutes with `curlLastGen4`. -/
lemma covDerivGen4_curlLastGen4 (g4 : Sym2Field4)
    {r : ℕ} {T : GenTensorField4 (r + 3)} {p : SpacetimePt4}
    (hT : ∀ I : Fin (r + 3) → Fin 4, DifferentiableAt ℝ (fun q => T q I) p)
    (ω : Fin 4) (K : Fin (r + 3) → Fin 4) :
    covDerivGen4 g4 (fun q => curlLastGen4 (fun lam J => T q (Fin.cons lam J))) p
      (Fin.cons ω K) =
    curlLastGen4 (fun lam J => covDerivGen4 g4 T p (Fin.cons ω (Fin.cons lam J))) K := by
  let σ₀ := curlBasePermEquiv4 r
  let σ₁ := (curlBasePermEquiv4 r).trans (cycleLast3Equiv4 r)
  let σ₂ := (curlBasePermEquiv4 r).trans ((cycleLast3Equiv4 r).trans (cycleLast3Equiv4 r))
  have hfn :
      (fun q => curlLastGen4 (fun lam J => T q (Fin.cons lam J))) =
      (fun q I =>
        (reindexGen4 σ₀ T q I + reindexGen4 σ₁ T q I) + reindexGen4 σ₂ T q I) := by
    ext q I
    exact curlLastGen4_eq_reindex_sum (T q) I
  have hd0 : ∀ I, DifferentiableAt ℝ (fun q => reindexGen4 σ₀ T q I) p :=
    fun I => hT (I ∘ σ₀)
  have hd1 : ∀ I, DifferentiableAt ℝ (fun q => reindexGen4 σ₁ T q I) p :=
    fun I => hT (I ∘ σ₁)
  have hd2 : ∀ I, DifferentiableAt ℝ (fun q => reindexGen4 σ₂ T q I) p :=
    fun I => hT (I ∘ σ₂)
  rw [hfn]
  have hadd1 := congrFun (covDerivGen4_add g4 (fun I => (hd0 I).fun_add (hd1 I)) hd2) (Fin.cons ω K)
  have hadd0 := congrFun (covDerivGen4_add g4 hd0 hd1) (Fin.cons ω K)
  rw [hadd1, hadd0,
      covDerivGen4_reindexGen4 g4 σ₀ T p,
      covDerivGen4_reindexGen4 g4 σ₁ T p,
      covDerivGen4_reindexGen4 g4 σ₂ T p,
      curlLastGen4_eq_reindex_sum (fun I => covDerivGen4 g4 T p (Fin.cons ω I)) K]
  have hlift : ∀ σ : Fin (r + 3) ≃ Fin (r + 3),
      reindexVal4 (liftHeadEquiv4 σ) (covDerivGen4 g4 T p) (Fin.cons ω K) =
        reindexVal4 σ (fun I => covDerivGen4 g4 T p (Fin.cons ω I)) K := by
    intro σ
    dsimp [reindexVal4]
    congr 1
    ext m; cases m using Fin.cases <;> rfl
  rw [hlift σ₀, hlift σ₁, hlift σ₂]

/-- Covariant differentiation commutes with `divLastGen4 (g4 ·)⁻¹`. -/
lemma covDerivGen4_divLastGen4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {r : ℕ} {T : GenTensorField4 (r + 3)}
    (hT : ∀ I : Fin (r + 3) → Fin 4, DifferentiableAt ℝ (fun q => T q I) p)
    (ω : Fin 4) (K : Fin (r + 1) → Fin 4) :
    covDerivGen4 g4
      (fun q => divLastGen4 (fun α β => (g4 q)⁻¹ α β) (fun lam J => T q (Fin.cons lam J)))
      p (Fin.cons ω K) =
    divLastGen4 (fun α β => (g4 p)⁻¹ α β)
      (fun lam J => covDerivGen4 g4 T p (Fin.cons ω (Fin.cons lam J))) K := by
  have hfn :
      (fun q => divLastGen4 (fun α β => (g4 q)⁻¹ α β) (fun lam J => T q (Fin.cons lam J))) =
      traceHead2Gen4 g4 (reindexGen4 (divPermEquiv4 r) T) := by
    ext q K'
    exact divLastGen4_eq_traceHead2_reindex (fun α β => (g4 q)⁻¹ α β) (T q) K'
  have hd_re : ∀ I, DifferentiableAt ℝ (fun q => reindexGen4 (divPermEquiv4 r) T q I) p :=
    fun I => hT (I ∘ divPermEquiv4 r)
  rw [hfn,
      congrFun (covDerivGen4_traceHead2Gen4 hU hg4 hlor hp hd_re) (Fin.cons ω K),
      covDerivGen4_reindexGen4 g4 (divPermEquiv4 r) T p,
      divLastGen4_eq_traceHead2_reindex (fun α β => (g4 p)⁻¹ α β)
        (fun I => covDerivGen4 g4 T p (Fin.cons ω I)) K]
  unfold traceHead2Val4 reindexVal4
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  congr 1
  funext m
  cases m using Fin.cases with
  | zero => rfl
  | succ m₁ =>
      change (Fin.cons lam (Fin.cons μ (Fin.cons ω K)) : Fin (r + 4) → Fin 4)
          (swap012Equiv4 (r + 1) (divPermEquiv4 r m₁).succ) =
        (Fin.cons lam (Fin.cons μ K) : Fin (r + 3) → Fin 4) (divPermEquiv4 r m₁)
      generalize divPermEquiv4 r m₁ = x
      cases x using Fin.cases with
      | zero => rfl
      | succ x₁ => cases x₁ using Fin.cases <;> rfl

/-- Ranked Bianchi curl field `Curl_j(p) = curlLast(∇ F_j)(p) : GenTensorVal4 (j + 5)`. -/
def bianchiCurlField4 (g4 : Sym2Field4) (j : ℕ) : GenTensorField4 (j + 5) :=
  fun p => curlLastGen4 (r := j + 2)
    (fun lam J => iteratedCovRiemannGen4 g4 (j + 1) p (Fin.cons lam J))

/-- Ranked Bianchi divergence field `Div_j(p) = divLast(∇ F_j)(p) : GenTensorVal4 (j + 3)`. -/
def bianchiDivField4 (g4 : Sym2Field4) (j : ℕ) : GenTensorField4 (j + 3) :=
  fun p => divLastGen4 (fun α β => (g4 p)⁻¹ α β) (r := j + 2)
    (fun lam J => iteratedCovRiemannGen4 g4 (j + 1) p (Fin.cons lam J))

/-- Base rank `j = 0`: `bianchiCurlField4 g4 0` vanishes identically by the second Bianchi identity. -/
lemma bianchiCurlField4_zero {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    bianchiCurlField4 g4 0 p = fun _ => 0 := by
  ext I
  dsimp [bianchiCurlField4, curlLastGen4, Fin.tail]
  have htuple : ∀ a b : Fin 4,
      (Fin.cons (I 0) (Fin.cons (I 1) ![a, b]) : Fin 4 → Fin 4) = ![I 0, I 1, a, b] := by
    intro a b; ext m; fin_cases m <;> rfl
  rw [htuple, htuple, htuple,
      iteratedCovRiemannGen4_one_eq_covDerivRiemannCov4,
      iteratedCovRiemannGen4_one_eq_covDerivRiemannCov4,
      iteratedCovRiemannGen4_one_eq_covDerivRiemannCov4]
  exact covDerivRiemannCov4_second_bianchi hU hg4 hlor hp (I 2) (I 0) (I 1) (I 3) (I 4)

/-- Base rank `j = 0`: `bianchiDivField4 g4 0` vanishes identically in 4D Einstein vacuum. -/
lemma bianchiDivField4_zero {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) :
    bianchiDivField4 g4 0 p = fun _ => 0 := by
  ext K
  dsimp [bianchiDivField4, divLastGen4, Fin.tail]
  have htuple : ∀ μ : Fin 4,
      (Fin.cons (K 0) (Fin.cons (K 1) ![μ, K 2]) : Fin 4 → Fin 4) = ![K 0, K 1, μ, K 2] := by
    intro μ; ext m; fin_cases m <;> rfl
  simp_rw [htuple, iteratedCovRiemannGen4_one_eq_covDerivRiemannCov4]
  exact covDerivRiemannCov4_vacuum_div_zero hU hg4 hvac hp (K 0) (K 1) (K 2)

/-- Symbolic `curlLast` operator inside `CurvBilinExpr`. -/
def curlLastCurvBilinExpr {d r : ℕ} (e : CurvBilinExpr d (r + 3)) :
    CurvBilinExpr d (r + 3) :=
  .add
    (.add (.reindex (curlBasePermEquiv4 r) e)
      (.reindex ((curlBasePermEquiv4 r).trans (cycleLast3Equiv4 r)) e))
    (.reindex ((curlBasePermEquiv4 r).trans
      ((cycleLast3Equiv4 r).trans (cycleLast3Equiv4 r))) e)

/-- Symbolic `divLast` operator inside `CurvBilinExpr`. -/
def divLastCurvBilinExpr {d r : ℕ} (e : CurvBilinExpr d (r + 3)) :
    CurvBilinExpr d (r + 1) :=
  .trace2 (.reindex (divPermEquiv4 r) e)

/-- Commuted Bianchi curl source expression at step `m → m + 1`. -/
def commCurlExpr (m : ℕ) : CurvBilinExpr m (m + 6) :=
  curlLastCurvBilinExpr (r := m + 3) (ricciCommExpr m)

/-- Commuted Bianchi divergence source expression at step `m → m + 1`. -/
def commDivExpr (m : ℕ) : CurvBilinExpr m (m + 4) :=
  divLastCurvBilinExpr (r := m + 3) (ricciCommExpr m)

/-- Iterated symbolic expression for `bianchiCurlField4 g4 (d + 1)`. -/
def bianchiCurlExpr : (d : ℕ) → CurvBilinExpr d (d + 6)
  | 0 => commCurlExpr 0
  | d + 1 => .add (bianchiCurlExpr d).deriv (commCurlExpr (d + 1))

/-- Iterated symbolic expression for `bianchiDivField4 g4 (d + 1)`. -/
def bianchiDivExpr : (d : ℕ) → CurvBilinExpr d (d + 4)
  | 0 => commDivExpr 0
  | d + 1 => .add (bianchiDivExpr d).deriv (commDivExpr (d + 1))

/-- Exact evaluation theorem: for every `d : ℕ` on an Einstein vacuum domain `(U, g4)`,
`bianchiCurlField4 g4 (d + 1)` and `bianchiDivField4 g4 (d + 1)` coincide identically with
`(bianchiCurlExpr d).eval g4` and `(bianchiDivExpr d).eval g4`. -/
lemma bianchiCurlAndDiv_eq_eval (d : ℕ) :
    ∀ {g4 : Sym2Field4} {U : Set SpacetimePt4},
      IsOpen U →
      (∀ α β : Fin 4, ContDiffOn ℝ ((d + 4 : ℕ)) (fun q => g4 q α β) U) →
      SatisfiesEinsteinVacuum4 g4 U →
      ∀ {p : SpacetimePt4}, p ∈ U →
        bianchiCurlField4 g4 (d + 1) p = (bianchiCurlExpr d).eval g4 p ∧
        bianchiDivField4 g4 (d + 1) p = (bianchiDivExpr d).eval g4 p := by
  have hstep : ∀ (m : ℕ) {g4 : Sym2Field4} {U : Set SpacetimePt4}
      (hU : IsOpen U)
      (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ ((m + 4 : ℕ)) (fun q => g4 q α β) U)
      (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U),
      bianchiCurlField4 g4 (m + 1) p =
        (fun I => covDerivGen4 g4 (bianchiCurlField4 g4 m) p I +
          (commCurlExpr m).eval g4 p I) ∧
      bianchiDivField4 g4 (m + 1) p =
        (fun I => covDerivGen4 g4 (bianchiDivField4 g4 m) p I +
          (commDivExpr m).eval g4 p I) := by
    intro m g4 U hU hg4 hlor p hp
    have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U := fun α β =>
      (hg4 α β).of_le (by exact_mod_cast (by omega : 1 ≤ m + 4))
    have hF1_diff : ∀ I : Fin ((m + 2) + 3) → Fin 4,
        DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 (m + 1) q I) p := by
      intro I
      have heq : 1 + (m + 1) + 2 = m + 4 := by omega
      exact differentiableAt_of_contDiffOn hU (le_refl 1)
        (contDiffOn_iteratedCovRiemannGen4 hU hlor (m + 1) 1 (by simpa [heq] using hg4) I) hp
    refine ⟨?_, ?_⟩
    · ext I
      have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
      rw [hI]
      set ω := I 0
      set K := Fin.tail I
      change bianchiCurlField4 g4 (m + 1) p (Fin.cons ω K) =
        covDerivGen4 g4 (bianchiCurlField4 g4 m) p (Fin.cons ω K) +
          (commCurlExpr m).eval g4 p (Fin.cons ω K)
      rw [show covDerivGen4 g4 (bianchiCurlField4 g4 m) p (Fin.cons ω K) =
            curlLastGen4 (fun lam J =>
              covDerivGen4 g4 (iteratedCovRiemannGen4 g4 (m + 1)) p
                (Fin.cons ω (Fin.cons lam J))) K from
          covDerivGen4_curlLastGen4 g4 hF1_diff ω K]
      have hcomm_eval :
          (commCurlExpr m).eval g4 p (Fin.cons ω K) =
            curlLastGen4 (r := m + 2)
              (fun lam J =>
                iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J)) -
                iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) K := by
        simp only [commCurlExpr, curlLastCurvBilinExpr, CurvBilinExpr.eval, reindexGen4]
        rw [← curlLastGen4_eq_reindex_sum ((ricciCommExpr m).eval g4 p) (Fin.cons ω K)]
        change curlLastGen4 (r := m + 2)
            (fun lam J => (ricciCommExpr m).eval g4 p (Fin.cons lam (Fin.cons ω J))) K = _
        have hpt :
            (fun lam J => (ricciCommExpr m).eval g4 p (Fin.cons lam (Fin.cons ω J))) =
            (fun lam J =>
              iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J)) -
              iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) := by
          ext lam J
          exact ricciCommExpr_eval_eq hU hg4 hlor hp lam ω J
        rw [hpt]
      rw [hcomm_eval, curlLastGen4_sub]
      change curlLastGen4 (r := m + 2)
          (fun lam J => iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J))) K = _
      change _ =
        curlLastGen4 (r := m + 2)
          (fun lam J => iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) K + _
      ring
    · ext I
      have hI : I = Fin.cons (I 0) (Fin.tail I) := (Fin.cons_self_tail I).symm
      rw [hI]
      set ω := I 0
      set K := Fin.tail I
      change bianchiDivField4 g4 (m + 1) p (Fin.cons ω K) =
        covDerivGen4 g4 (bianchiDivField4 g4 m) p (Fin.cons ω K) +
          (commDivExpr m).eval g4 p (Fin.cons ω K)
      rw [show covDerivGen4 g4 (bianchiDivField4 g4 m) p (Fin.cons ω K) =
            divLastGen4 (fun α β => (g4 p)⁻¹ α β)
              (fun lam J =>
                covDerivGen4 g4 (iteratedCovRiemannGen4 g4 (m + 1)) p
                  (Fin.cons ω (Fin.cons lam J))) K from
          covDerivGen4_divLastGen4 hU hg4_1 hlor hp hF1_diff ω K]
      have hcomm_eval :
          (commDivExpr m).eval g4 p (Fin.cons ω K) =
            divLastGen4 (fun α β => (g4 p)⁻¹ α β) (r := m + 2)
              (fun lam J =>
                iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J)) -
                iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) K := by
        simp only [commDivExpr, divLastCurvBilinExpr, CurvBilinExpr.eval,
          traceHead2Gen4, reindexGen4]
        rw [← divLastGen4_eq_traceHead2_reindex (fun α β => (g4 p)⁻¹ α β)
          ((ricciCommExpr m).eval g4 p) (Fin.cons ω K)]
        change divLastGen4 (fun α β => (g4 p)⁻¹ α β) (r := m + 2)
            (fun lam J => (ricciCommExpr m).eval g4 p (Fin.cons lam (Fin.cons ω J))) K = _
        have hpt :
            (fun lam J => (ricciCommExpr m).eval g4 p (Fin.cons lam (Fin.cons ω J))) =
            (fun lam J =>
              iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J)) -
              iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) := by
          ext lam J
          exact ricciCommExpr_eval_eq hU hg4 hlor hp lam ω J
        rw [hpt]
      rw [hcomm_eval, divLastGen4_sub]
      change divLastGen4 (fun α β => (g4 p)⁻¹ α β) (r := m + 2)
          (fun lam J => iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons lam (Fin.cons ω J))) K = _
      change _ =
        divLastGen4 (fun α β => (g4 p)⁻¹ α β) (r := m + 2)
          (fun lam J => iteratedCovRiemannGen4 g4 (m + 2) p (Fin.cons ω (Fin.cons lam J))) K + _
      ring
  induction d with
  | zero =>
      intro g4 U hU hg4 hvac p hp
      have hg4_3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U := fun α β =>
        (hg4 α β).of_le (by exact_mod_cast (by omega : 3 ≤ 0 + 4))
      obtain ⟨hC, hD⟩ := hstep 0 hU hg4 hvac.lorentzian hp
      have hC0_ev : bianchiCurlField4 g4 0 =ᶠ[nhds p] fun _ _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact bianchiCurlField4_zero hU hg4_3 hvac.lorentzian hq
      have hD0_ev : bianchiDivField4 g4 0 =ᶠ[nhds p] fun _ _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact bianchiDivField4_zero hU hg4_3 hvac hq
      have hcov_zero_ev : ∀ {r' : ℕ} {F : GenTensorField4 r'},
          (F =ᶠ[nhds p] fun _ _ => 0) → covDerivGen4 g4 F p = fun _ => 0 := by
        intro r' F hF
        have hFp : F p = fun _ => 0 := hF.self_of_nhds
        ext I
        unfold covDerivGen4
        have hpJ : (fun q => F q (Fin.tail I)) =ᶠ[nhds p] fun _ => 0 :=
          hF.mono fun q hq => congrFun hq (Fin.tail I)
        have hpd : pderivE4 (I 0) (fun q => F q (Fin.tail I)) p = 0 := by
          unfold pderivE4
          rw [hpJ.fderiv_eq]
          simp [fderiv_const_apply]
        rw [hpd, hFp]
        simp
      rw [hC, hD, hcov_zero_ev hC0_ev, hcov_zero_ev hD0_ev]
      simp [bianchiCurlExpr, bianchiDivExpr]
  | succ d ih =>
      intro g4 U hU hg4 hvac p hp
      have hg4_sub : ∀ α β : Fin 4, ContDiffOn ℝ ((d + 4 : ℕ)) (fun q => g4 q α β) U :=
        fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : d + 4 ≤ (d + 1) + 4))
      have hg4_d3 : ∀ α β : Fin 4, ContDiffOn ℝ ((d + 3 : ℕ)) (fun q => g4 q α β) U :=
        fun α β => (hg4 α β).of_le (by exact_mod_cast (by omega : d + 3 ≤ (d + 1) + 4))
      obtain ⟨hC, hD⟩ := hstep (d + 1) hU hg4 hvac.lorentzian hp
      have hC_ev : bianchiCurlField4 g4 (d + 1) =ᶠ[nhds p] (bianchiCurlExpr d).eval g4 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact (ih hU hg4_sub hvac hq).1
      have hD_ev : bianchiDivField4 g4 (d + 1) =ᶠ[nhds p] (bianchiDivExpr d).eval g4 := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact (ih hU hg4_sub hvac hq).2
      have hcov_congr : ∀ {r' : ℕ} {F₁ F₂ : GenTensorField4 r'},
          (F₁ =ᶠ[nhds p] F₂) → covDerivGen4 g4 F₁ p = covDerivGen4 g4 F₂ p := by
        intro r' F₁ F₂ hF
        have hFp : F₁ p = F₂ p := hF.self_of_nhds
        ext I
        unfold covDerivGen4
        have hpJ : (fun q => F₁ q (Fin.tail I)) =ᶠ[nhds p] (fun q => F₂ q (Fin.tail I)) :=
          hF.mono fun q hq => congrFun hq (Fin.tail I)
        have hpd : pderivE4 (I 0) (fun q => F₁ q (Fin.tail I)) p =
            pderivE4 (I 0) (fun q => F₂ q (Fin.tail I)) p := by
          unfold pderivE4; rw [hpJ.fderiv_eq]
        rw [hpd, hFp]
      rw [hC, hD, hcov_congr hC_ev, hcov_congr hD_ev,
          (bianchiCurlExpr d).covDeriv_eval hU hvac.lorentzian hp hg4_d3,
          (bianchiDivExpr d).covDeriv_eval hU hvac.lorentzian hp hg4_d3]
      simp [bianchiCurlExpr, bianchiDivExpr, CurvBilinExpr.eval]

/-- **All-Order Commuted 4D Vacuum Bianchi Curl & Divergence Estimate**:
For every derivative order `j : ℕ`, there exists a universal rank-only constant `C_j ≥ 0` such that
on any `C^{j+3}` 4D Einstein vacuum domain `(U, g4)`, at every `p ∈ U` and for every unit timelike
observer `u`,
`|curlLast(∇ F_j)(p)|_{G_u} + |divLast(∇ F_j)(p)|_{G_u} ≤ C_j ∑_{i < j} |F_i(p)|_{G_u} |F_{j-1-i}(p)|_{G_u}`. -/
theorem iteratedCovRiemannGen4_curl_and_div_le (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {g4 : Sym2Field4} {U : Set SpacetimePt4},
        IsOpen U →
        (∀ α β : Fin 4, ContDiffOn ℝ ((j + 3 : ℕ)) (fun q => g4 q α β) U) →
        SatisfiesEinsteinVacuum4 g4 U →
        ∀ {p : SpacetimePt4}, p ∈ U →
        ∀ {u : Fin 4 → ℝ}, dotProduct u ((g4 p).mulVec u) = -1 →
          genObserverNorm4 g4 p u (bianchiCurlField4 g4 j p) +
            genObserverNorm4 g4 p u (bianchiDivField4 g4 j p) ≤
          C_j * ∑ i ∈ Finset.range j,
            genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 i p) *
              genObserverNorm4 g4 p u (iteratedCovRiemannGen4 g4 (j - 1 - i) p) := by
  cases j with
  | zero =>
      refine ⟨0, le_refl 0, ?_⟩
      intro g4 U hU hg4 hvac p hp u hunit
      rw [bianchiCurlField4_zero hU hg4 hvac.lorentzian hp,
          bianchiDivField4_zero hU hg4 hvac hp]
      have h0_5 : genObserverNorm4 g4 p u (fun (_ : Fin 5 → Fin 4) => (0 : ℝ)) = 0 := by
        simpa using genObserverNorm4_smul hvac.lorentzian hp hunit 0
          (fun (_ : Fin 5 → Fin 4) => (0 : ℝ))
      have h0_3 : genObserverNorm4 g4 p u (fun (_ : Fin 3 → Fin 4) => (0 : ℝ)) = 0 := by
        simpa using genObserverNorm4_smul hvac.lorentzian hp hunit 0
          (fun (_ : Fin 3 → Fin 4) => (0 : ℝ))
      simp [h0_5, h0_3]
  | succ d =>
      refine ⟨(bianchiCurlExpr d).normConst + (bianchiDivExpr d).normConst,
        add_nonneg (bianchiCurlExpr d).normConst_nonneg (bianchiDivExpr d).normConst_nonneg, ?_⟩
      intro g4 U hU hg4 hvac p hp u hunit
      have hg4' : ∀ α β : Fin 4, ContDiffOn ℝ ((d + 4 : ℕ)) (fun q => g4 q α β) U := hg4
      obtain ⟨hC, hD⟩ := bianchiCurlAndDiv_eq_eval d hU hg4' hvac hp
      rw [hC, hD]
      have h1 := (bianchiCurlExpr d).norm_eval_le hvac.lorentzian hp hunit
      have h2 := (bianchiDivExpr d).norm_eval_le hvac.lorentzian hp hunit
      simpa [Nat.add_sub_cancel, add_mul] using add_le_add h1 h2

/-! ### 3C. Jacobi determinant identity, ranked Maxwell stress current, causality, and divergence -/

/-- Jacobi determinant derivative formula for a `C¹` Lorentzian metric `g4` on open `U`:
`∂_λ (det g4)(p) = 2 (det g4(p)) ∑_κ Γ^κ_{λκ}(p)`. -/
lemma pderivE4_det_g4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (lam : Fin 4) :
    pderivE4 lam (fun q => (g4 q).det) p =
      2 * (g4 p).det * ∑ κ : Fin 4, christoffel4 g4 p κ lam κ := by
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => g4 q a b) p :=
    fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 a b) hp
  obtain ⟨hId1, hId2, hinv_sym⟩ := g4_mul_inv_of_lorentzian hlor hp
  let A : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ := fun q => (g4 p)⁻¹ * g4 q
  have hAp : A p = 1 := hId2
  have hA_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => A q a b) p := by
    intro a b
    change DifferentiableAt ℝ (fun q => ∑ c : Fin 4, (g4 p)⁻¹ a c * g4 q c b) p
    exact DifferentiableAt.fun_sum fun c _ =>
      (differentiableAt_const ((g4 p)⁻¹ a c)).fun_mul (hg_diff c b)
  have hdet_fac : ∀ q : SpacetimePt4, (g4 q).det = (g4 p).det * (A q).det := by
    intro q
    have hmul : g4 p * A q = g4 q := by
      dsimp [A]; rw [← Matrix.mul_assoc, hId1, Matrix.one_mul]
    rw [← hmul, Matrix.det_mul]
  have hfn_det : (fun q => (g4 q).det) = fun q => (g4 p).det * (A q).det := funext hdet_fac
  rw [hfn_det, pderivE4_const_mul]
  -- Compute `pderivE4 lam (fun q => (A q).det) p` at `A p = 1` via `Matrix.det_apply`!
  have hAdet_fn : (fun q => (A q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((A q (σ 0) 0 * A q (σ 1) 1) * (A q (σ 2) 2 * A q (σ 3) 3)) := by
    ext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_four]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  have hprod_diff : ∀ σ : Equiv.Perm (Fin 4),
      DifferentiableAt ℝ
        (fun q => (A q (σ 0) 0 * A q (σ 1) 1) * (A q (σ 2) 2 * A q (σ 3) 3)) p :=
    fun σ => ((hA_diff (σ 0) 0).fun_mul (hA_diff (σ 1) 1)).fun_mul
      ((hA_diff (σ 2) 2).fun_mul (hA_diff (σ 3) 3))
  have hp_Adet :
      pderivE4 lam (fun q => (A q).det) p =
        ∑ β : Fin 4, pderivE4 lam (fun q => A q β β) p := by
    rw [hAdet_fn,
        pderivE4_finset_sum Finset.univ fun σ _ =>
          (differentiableAt_const _).fun_mul (hprod_diff σ)]
    have hterm_σ : ∀ σ : Equiv.Perm (Fin 4),
        pderivE4 lam (fun q =>
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((A q (σ 0) 0 * A q (σ 1) 1) * (A q (σ 2) 2 * A q (σ 3) 3))) p =
        if σ = 1 then ∑ β : Fin 4, pderivE4 lam (fun q => A q β β) p else 0 := by
      intro σ
      rw [pderivE4_const_mul,
          pderivE4_mul ((hA_diff (σ 0) 0).fun_mul (hA_diff (σ 1) 1))
            ((hA_diff (σ 2) 2).fun_mul (hA_diff (σ 3) 3)) lam,
          pderivE4_mul (hA_diff (σ 0) 0) (hA_diff (σ 1) 1) lam,
          pderivE4_mul (hA_diff (σ 2) 2) (hA_diff (σ 3) 3) lam]
      by_cases hσ : σ = 1
      · subst hσ
        have hA1 : ∀ i : Fin 4, A p i i = 1 := fun i => by
          simpa [Matrix.one_apply] using congrFun (congrFun hAp i) i
        simp only [ite_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
          Equiv.Perm.coe_one, id_eq, hA1 0, hA1 1, hA1 2, hA1 3, Fin.sum_univ_four]
        ring
      · simp only [hσ, ite_false]
        -- If `σ ≠ 1`, at least two entries of `{0, 1, 2, 3}` are moved by `σ`, so every 3-fold
        -- product of `A p (σ i) i` vanishes!
        have hA_entry : ∀ i : Fin 4, A p (σ i) i = if σ i = i then 1 else 0 := fun i => by
          simpa [Matrix.one_apply] using congrFun (congrFun hAp (σ i)) i
        have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
          intro x; fin_cases x <;> simp
        have hnot3_0 : ¬ (σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) := by
          rintro ⟨h1, h2, h3⟩
          apply hσ; refine Equiv.Perm.ext fun i => ?_; fin_cases i
          · have h01 : σ 0 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
            have h02 : σ 0 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
            have h03 : σ 0 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
            rcases hfin4 (σ 0) with h | h | h | h
            · exact h
            · exact absurd h h01
            · exact absurd h h02
            · exact absurd h h03
          · exact h1
          · exact h2
          · exact h3
        have hnot3_1 : ¬ (σ 0 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3) := by
          rintro ⟨h0, h2, h3⟩
          apply hσ; refine Equiv.Perm.ext fun i => ?_; fin_cases i
          · exact h0
          · have h10 : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
            have h12 : σ 1 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
            have h13 : σ 1 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
            rcases hfin4 (σ 1) with h | h | h | h
            · exact absurd h h10
            · exact h
            · exact absurd h h12
            · exact absurd h h13
          · exact h2
          · exact h3
        have hnot3_2 : ¬ (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 3 = 3) := by
          rintro ⟨h0, h1, h3⟩
          apply hσ; refine Equiv.Perm.ext fun i => ?_; fin_cases i
          · exact h0
          · exact h1
          · have h20 : σ 2 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
            have h21 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
            have h23 : σ 2 ≠ 3 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
            rcases hfin4 (σ 2) with h | h | h | h
            · exact absurd h h20
            · exact absurd h h21
            · exact h
            · exact absurd h h23
          · exact h3
        have hnot3_3 : ¬ (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) := by
          rintro ⟨h0, h1, h2⟩
          apply hσ; refine Equiv.Perm.ext fun i => ?_; fin_cases i
          · exact h0
          · exact h1
          · exact h2
          · have h30 : σ 3 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
            have h31 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
            have h32 : σ 3 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
            rcases hfin4 (σ 3) with h | h | h | h
            · exact absurd h h30
            · exact absurd h h31
            · exact absurd h h32
            · exact h
        rw [hA_entry 0, hA_entry 1, hA_entry 2, hA_entry 3]
        by_cases c0 : σ 0 = 0 <;> by_cases c1 : σ 1 = 1 <;>
          by_cases c2 : σ 2 = 2 <;> by_cases c3 : σ 3 = 3
        · exact absurd ⟨c1, c2, c3⟩ hnot3_0
        · exact absurd ⟨c0, c1, c2⟩ hnot3_3
        · exact absurd ⟨c0, c1, c3⟩ hnot3_2
        · simp [c2, c3]
        · exact absurd ⟨c0, c2, c3⟩ hnot3_1
        · simp [c1, c3]
        · simp [c1, c2]
        · simp [c1, c2, c3]
        · exact absurd ⟨c1, c2, c3⟩ hnot3_0
        · simp [c0, c3]
        · simp [c0, c2]
        · simp [c0, c2, c3]
        · simp [c0, c1]
        · simp [c0, c1, c3]
        · simp [c0, c1, c2]
        · simp [c0, c1, c2, c3]
    simp_rw [hterm_σ]
    simp
  rw [hp_Adet]
  have hp_Adiag : ∀ β : Fin 4,
      pderivE4 lam (fun q => A q β β) p =
        ∑ α : Fin 4, (g4 p)⁻¹ β α * pderivE4 lam (fun q => g4 q α β) p := by
    intro β
    change pderivE4 lam (fun q => ∑ α : Fin 4, (g4 p)⁻¹ β α * g4 q α β) p = _
    rw [pderivE4_finset_sum Finset.univ fun α _ =>
      (differentiableAt_const _).fun_mul (hg_diff α β)]
    exact Finset.sum_congr rfl fun α _ => pderivE4_const_mul _ _ _ _
  simp_rw [hp_Adiag, pderivE4_g4_eq_christoffel4 hU hlor hp lam]
  have htr1 : ∀ (ρ α : Fin 4),
      (∑ β : Fin 4, (g4 p)⁻¹ β α * g4 p β ρ) = if α = ρ then 1 else 0 := by
    intro ρ α
    have hsym_inv : ∀ β : Fin 4, (g4 p)⁻¹ β α = (g4 p)⁻¹ α β :=
      fun β => congrFun (congrFun hinv_sym.eq α) β
    simp_rw [hsym_inv]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId2 α) ρ
  have htr2 : ∀ (ρ β : Fin 4),
      (∑ α : Fin 4, (g4 p)⁻¹ β α * g4 p α ρ) = if β = ρ then 1 else 0 :=
    fun ρ β => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId2 β) ρ
  have htrace_eq :
      (∑ β : Fin 4, ∑ α : Fin 4,
        (g4 p)⁻¹ β α *
          ((∑ ρ : Fin 4, g4 p β ρ * christoffel4 g4 p ρ lam α) +
           (∑ ρ : Fin 4, g4 p α ρ * christoffel4 g4 p ρ lam β))) =
      2 * ∑ κ : Fin 4, christoffel4 g4 p κ lam κ := by
    trans (∑ α : Fin 4, ∑ ρ : Fin 4,
          (∑ β : Fin 4, (g4 p)⁻¹ β α * g4 p β ρ) * christoffel4 g4 p ρ lam α +
        ∑ β : Fin 4, ∑ ρ : Fin 4,
          (∑ α : Fin 4, (g4 p)⁻¹ β α * g4 p α ρ) * christoffel4 g4 p ρ lam β)
    · simp only [Fin.sum_univ_four]; ring
    · simp_rw [htr1, htr2]
      simp only [Fin.sum_univ_four, ite_true]
      norm_num; ring
  rw [htrace_eq]
  ring

/-- Derivative of the Lorentzian volume density `√(-det g4)`:
`∂_λ (√(-det g4))(p) = √(-det g4(p)) ∑_κ Γ^κ_{λκ}(p)`. -/
lemma pderivE4_sqrt_neg_det_g4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (lam : Fin 4) :
    pderivE4 lam (fun q => Real.sqrt (- (g4 q).det)) p =
      Real.sqrt (- (g4 p).det) * ∑ κ : Fin 4, christoffel4 g4 p κ lam κ ∧
    DifferentiableAt ℝ (fun q => Real.sqrt (- (g4 q).det)) p := by
  have hdet_cd : ContDiffOn ℝ 1 (fun q => (g4 q).det) U := contDiffOn_det4 hg4
  have hdet_diff : DifferentiableAt ℝ (fun q => (g4 q).det) p :=
    differentiableAt_of_contDiffOn hU (le_refl 1) hdet_cd hp
  have hneg_diff : DifferentiableAt ℝ (fun q => - (g4 q).det) p := hdet_diff.neg
  have hpos : 0 < - (g4 p).det := neg_pos.mpr (hlor.det_neg p hp)
  let s : ℝ := Real.sqrt (- (g4 p).det)
  have hsqrt_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hfderiv :
      HasFDerivAt (fun q => Real.sqrt (- (g4 q).det))
        ((1 / (2 * s)) • fderiv ℝ (fun q => - (g4 q).det) p) p :=
    (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp_hasFDerivAt p hneg_diff.hasFDerivAt
  refine ⟨?_, hfderiv.differentiableAt⟩
  unfold pderivE4
  rw [hfderiv.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hp_neg : fderiv ℝ (fun q => - (g4 q).det) p (basisE4 lam) =
      - pderivE4 lam (fun q => (g4 q).det) p := by
    have hfn : (fun q => - (g4 q).det) = fun q => (-1 : ℝ) * (g4 q).det := by ext q; ring
    change pderivE4 lam (fun q => - (g4 q).det) p = _
    rw [hfn, pderivE4_const_mul]; ring
  rw [hp_neg, pderivE4_det_g4_eq hU hg4 hlor hp lam]
  have hsq : (g4 p).det = - (s ^ 2) := by
    have h1 : s ^ 2 = - (g4 p).det := Real.sq_sqrt (le_of_lt hpos)
    linarith
  have hne : s ≠ 0 := ne_of_gt hsqrt_pos
  change 1 / (2 * s) * (- (2 * (g4 p).det * ∑ κ : Fin 4, christoffel4 g4 p κ lam κ)) =
    s * ∑ κ : Fin 4, christoffel4 g4 p κ lam κ
  rw [hsq]
  field_simp [hne]

/-- Coordinate divergence of any densitized vector field `√(-det g4) J^λ` equals `√(-det g4)` times
the covariant divergence `∑_λ (∇_λ J)^λ`. -/
lemma pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ : ∀ lam : Fin 4, DifferentiableAt ℝ (fun q => J q lam) p) :
    (∑ lam : Fin 4, pderivE4 lam (fun q => Real.sqrt (- (g4 q).det) * J q lam) p) =
      Real.sqrt (- (g4 p).det) * ∑ lam : Fin 4, covDerivVec4 g4 J p lam lam := by
  have hsq_diff : DifferentiableAt ℝ (fun q => Real.sqrt (- (g4 q).det)) p :=
    (pderivE4_sqrt_neg_det_g4_eq hU hg4 hlor hp 0).2
  have hpt : ∀ lam : Fin 4,
      pderivE4 lam (fun q => Real.sqrt (- (g4 q).det) * J q lam) p =
        Real.sqrt (- (g4 p).det) *
          ((∑ κ : Fin 4, christoffel4 g4 p κ lam κ) * J p lam +
           pderivE4 lam (fun q => J q lam) p) := by
    intro lam
    rw [pderivE4_mul hsq_diff (hJ lam) lam,
        (pderivE4_sqrt_neg_det_g4_eq hU hg4 hlor hp lam).1]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  congr 1
  unfold covDerivVec4
  have hsum_κ : ∀ lam : Fin 4,
      (∑ κ : Fin 4, christoffel4 g4 p κ lam κ) =
        ∑ κ : Fin 4, christoffel4 g4 p κ κ lam :=
    fun lam => Finset.sum_congr rfl fun κ _ => christoffel4_symm hU hlor hp κ lam κ
  simp_rw [hsum_κ]
  simp only [Fin.sum_univ_four]
  ring

/-- Ranked Maxwell stress-energy tensor `T_r^λ_ρ(A, B)` for two `(0, r + 2)` tensors `A, B`,
contracting the `r` spectator slots with `G_u^{-1}` and applying the symmetrized `2`-form Maxwell
stress to the trailing pair. -/
def rankedMaxwellStress4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) :
    {r : ℕ} → GenTensorVal4 (r + 2) → GenTensorVal4 (r + 2) → Fin 4 → Fin 4 → ℝ
  | 0, A, B, lam, ρ =>
      maxwellStress4 g4 p (fun μ ν => A ![μ, ν]) (fun μ ν => B ![μ, ν]) lam ρ
  | _ + 1, A, B, lam, ρ =>
      ∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 p u α α' *
          rankedMaxwellStress4 g4 p u
            (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) lam ρ

/-- Ranked Maxwell observer energy-flux vector `J_u^λ(A) = - ∑_ρ u^ρ T_r^λ_ρ(A, A)`. -/
def rankedMaxwellCurrent4 (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    {r : ℕ} (A : GenTensorVal4 (r + 2)) (lam : Fin 4) : ℝ :=
  - ∑ ρ : Fin 4, u ρ * rankedMaxwellStress4 g4 p u A A lam ρ

/-- Orthonormal-frame evaluation of the `r` spectator slots of a `(0, r + 2)` tensor `A`, leaving a
coordinate `2`-form `sliceFrame2Form4 Em A K : Fin 4 → Fin 4 → ℝ` for each frame spectator tuple
`K : Fin r → Fin 4`. -/
def sliceFrame2Form4 (Em : Fin 4 → Fin 4 → ℝ) :
    {r : ℕ} → GenTensorVal4 (r + 2) → (Fin r → Fin 4) → (Fin 4 → Fin 4 → ℝ)
  | 0, A, _, μ, ν => A ![μ, ν]
  | _ + 1, A, K, μ, ν =>
      ∑ α : Fin 4, Em α (K 0) *
        sliceFrame2Form4 Em (fun J => A (Fin.cons α J)) (Fin.tail K) μ ν

lemma sliceFrame2Form4_skew (Em : Fin 4 → Fin 4 → ℝ) :
    ∀ {r : ℕ} {A : GenTensorVal4 (r + 2)},
      IsRightSkewGen4 A →
      ∀ (K : Fin r → Fin 4) (μ ν : Fin 4),
        sliceFrame2Form4 Em A K μ ν = - sliceFrame2Form4 Em A K ν μ
  | 0, _, hA, _, μ, ν => hA μ ν
  | _ + 1, A, hA, K, μ, ν => by
      simp only [sliceFrame2Form4]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [sliceFrame2Form4_skew Em (hA α) (Fin.tail K) μ ν]
      ring

/-- Orthonormal-frame spectator diagonalization of `rankedMaxwellStress4`. -/
lemma rankedMaxwellStress4_eq_frame_sum {g4 : Sym2Field4} {p : SpacetimePt4} {u : Fin 4 → ℝ}
    (Em : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a)
    (lam ρ : Fin 4) :
    ∀ {r : ℕ} (A B : GenTensorVal4 (r + 2)),
      rankedMaxwellStress4 g4 p u A B lam ρ =
        ∑ K : Fin r → Fin 4,
          maxwellStress4 g4 p (sliceFrame2Form4 Em A K) (sliceFrame2Form4 Em B K) lam ρ
  | 0, A, B => by
      rw [Fintype.sum_unique]
      rfl
  | r + 1, A, B => by
      have hmax_bilin : ∀ (a : Fin 4) (X Y : Fin 4 → Fin 4 → Fin 4 → ℝ),
          maxwellStress4 g4 p
            (fun μ ν => ∑ α : Fin 4, Em α a * X α μ ν)
            (fun μ ν => ∑ α' : Fin 4, Em α' a * Y α' μ ν) lam ρ =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (Em α a * Em α' a) * maxwellStress4 g4 p (X α) (Y α') lam ρ := by
        intro a X Y
        unfold maxwellStress4
        -- Keep inner contractions over `(μ, ν, σ)` and `(μ, ν, κ, σ)` factored cleanly!
        have hpart1 :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                ((∑ α : Fin 4, Em α a * X α μ ν) * (∑ α' : Fin 4, Em α' a * Y α' ρ σ) +
                 (∑ α' : Fin 4, Em α' a * Y α' μ ν) * (∑ α : Fin 4, Em α a * X α ρ σ))) =
            ∑ α : Fin 4, ∑ α' : Fin 4, (Em α a * Em α' a) *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                  (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)) := by
          trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              ∑ α : Fin 4, ∑ α' : Fin 4,
                (Em α a * Em α' a) *
                  ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                    (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)))
          · refine Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
            simp only [Fin.sum_univ_four]; ring
          · trans (∑ α : Fin 4, ∑ α' : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                (Em α a * Em α' a) *
                  ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                    (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)))
            · trans (∑ μ : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                  (Em α a * Em α' a) *
                    ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                      (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)))
              · refine Finset.sum_congr rfl fun μ _ => ?_
                trans (∑ ν : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, ∑ σ : Fin 4,
                    (Em α a * Em α' a) *
                      ((g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                        (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)))
                · exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm.trans
                    (Finset.sum_congr rfl fun α _ => Finset.sum_comm)
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
            · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => by
                simp_rw [← Finset.mul_sum]
        have hpart2 :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
                (∑ α : Fin 4, Em α a * X α μ ν) * (∑ α' : Fin 4, Em α' a * Y α' κ σ)) =
            ∑ α : Fin 4, ∑ α' : Fin 4, (Em α a * Em α' a) *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ) := by
          trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              ∑ α : Fin 4, ∑ α' : Fin 4,
                (Em α a * Em α' a) *
                  ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ))
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => ?_
            simp only [Fin.sum_univ_four]; ring
          · trans (∑ α : Fin 4, ∑ α' : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (Em α a * Em α' a) *
                  ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ))
            · trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                  (Em α a * Em α' a) *
                    ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ))
              · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
                trans (∑ κ : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, ∑ σ : Fin 4,
                    (Em α a * Em α' a) *
                      ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ))
                · exact Finset.sum_congr rfl fun κ _ => Finset.sum_comm.trans
                    (Finset.sum_congr rfl fun α _ => Finset.sum_comm)
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
              · trans (∑ μ : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                    (Em α a * Em α' a) *
                      ((g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ))
                · refine Finset.sum_congr rfl fun μ _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
            · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => by
                simp_rw [← Finset.mul_sum]
        rw [hpart1, hpart2]
        obtain ⟨P1, hP1⟩ : ∃ P1 : Fin 4 → Fin 4 → ℝ,
            P1 = fun α α' => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ) := ⟨_, rfl⟩
        obtain ⟨P2, hP2⟩ : ∃ P2 : Fin 4 → Fin 4 → ℝ,
            P2 = fun α α' => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ := ⟨_, rfl⟩
        have hP1_ap : ∀ α α' : Fin 4,
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
                (X α μ ν * Y α' ρ σ + Y α' μ ν * X α ρ σ)) = P1 α α' :=
          fun α α' => congrFun (congrFun hP1.symm α) α'
        have hP2_ap : ∀ α α' : Fin 4,
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * X α μ ν * Y α' κ σ) = P2 α α' :=
          fun α α' => congrFun (congrFun hP2.symm α) α'
        simp_rw [hP1_ap, hP2_ap]
        simp only [Fin.sum_univ_four]; ring
      simp only [rankedMaxwellStress4]
      simp_rw [hH, rankedMaxwellStress4_eq_frame_sum Em hH lam ρ]
      rw [sum_fin_fun_succ4,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun a (J : Fin r → Fin 4) =>
              maxwellStress4 g4 p (sliceFrame2Form4 Em A (Fin.cons a J))
                (sliceFrame2Form4 Em B (Fin.cons a J)) lam ρ)]
      have hcons_s : ∀ (a : Fin 4) (J : Fin r → Fin 4),
          maxwellStress4 g4 p
            (sliceFrame2Form4 Em A (Fin.cons a J))
            (sliceFrame2Form4 Em B (Fin.cons a J)) lam ρ =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (Em α a * Em α' a) *
              maxwellStress4 g4 p
                (sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
                (sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J) lam ρ :=
        fun a J => hmax_bilin a
          (fun α => sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
          (fun α' => sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J)
      simp_rw [hcons_s]
      trans (∑ J : Fin r → Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4,
          (∑ a : Fin 4, Em α a * Em α' a) *
            maxwellStress4 g4 p
              (sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
              (sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J) lam ρ)
      · trans (∑ α : Fin 4, ∑ J : Fin r → Fin 4, ∑ α' : Fin 4,
            (∑ a : Fin 4, Em α a * Em α' a) *
              maxwellStress4 g4 p
                (sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
                (sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J) lam ρ)
        · refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun J _ => ?_
        obtain ⟨M_J, hMJ⟩ : ∃ M_J : Fin 4 → Fin 4 → ℝ,
            M_J = fun α α' =>
              maxwellStress4 g4 p
                (sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
                (sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J) lam ρ := ⟨_, rfl⟩
        have hMJ_ap : ∀ α α' : Fin 4,
            maxwellStress4 g4 p
              (sliceFrame2Form4 Em (fun J' => A (Fin.cons α J')) J)
              (sliceFrame2Form4 Em (fun J' => B (Fin.cons α' J')) J) lam ρ = M_J α α' :=
          fun α α' => congrFun (congrFun hMJ.symm α) α'
        simp_rw [hMJ_ap]
        simp only [Fin.sum_univ_four]; ring

lemma genObserverNormSq4_eq_sliceFrame2Form4_sum
    {g4 : Sym2Field4} {p : SpacetimePt4} {u : Fin 4 → ℝ}
    (Em : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a) :
    ∀ {r : ℕ} (A : GenTensorVal4 (r + 2)),
      genObserverNormSq4 g4 p u A =
        ∑ K : Fin r → Fin 4,
          ∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
            unitObserverInv4 g4 p u μ μ' * unitObserverInv4 g4 p u ν ν' *
              sliceFrame2Form4 Em A K μ ν * sliceFrame2Form4 Em A K μ' ν'
  | 0, A => by
      rw [Fintype.sum_unique]
      unfold genObserverNormSq4 genObserverInner4 sliceFrame2Form4
      dsimp only [genMatrixInner4]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      have htuple : ∀ a b : Fin 4,
          (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → Fin 4) = ![a, b] := by
        intro a b; ext m; fin_cases m <;> rfl
      rw [htuple, htuple]
      ring
  | r + 1, A => by
      -- Express both sides via `genFrameTransform4`!
      unfold genObserverNormSq4 genObserverInner4
      rw [genMatrixInner4_eq_frame_sum _ Em hH A A]
      have hlhs :
          (∑ K' : Fin ((r + 1) + 2) → Fin 4,
            genFrameTransform4 Em A K' * genFrameTransform4 Em A K') =
          ∑ a : Fin 4,
            genObserverNormSq4 g4 p u (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J)) := by
        rw [sum_fin_fun_succ4]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold genObserverNormSq4 genObserverInner4
        rw [genMatrixInner4_eq_frame_sum _ Em hH]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hlin : genFrameTransform4 Em (fun J' => ∑ α : Fin 4, Em α a * A (Fin.cons α J')) J =
            genFrameTransform4 Em A (Fin.cons a J) := by
          rw [genFrameTransform4_finset_sum]
          simp_rw [genFrameTransform4_smul]
          rw [genFrameTransform4_cons]
        rw [hlin]
      rw [hlhs, sum_fin_fun_succ4]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [genObserverNormSq4_eq_sliceFrame2Form4_sum Em hH
        (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J))]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hsl_lin : ∀ (m : ℕ) (B : Fin 4 → GenTensorVal4 (m + 2))
          (K' : Fin m → Fin 4) (μ ν : Fin 4),
          sliceFrame2Form4 Em (fun J => ∑ α : Fin 4, Em α a * B α J) K' μ ν =
            ∑ α : Fin 4, Em α a * sliceFrame2Form4 Em (B α) K' μ ν := by
        intro m
        induction m with
        | zero => intro B K' μ ν; rfl
        | succ m' ihm =>
            intro B K' μ ν
            dsimp only [sliceFrame2Form4]
            simp_rw [ihm (fun α J => B α (Fin.cons _ J)) (Fin.tail K') μ ν, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => by ring
      have heq_sl : ∀ μ ν : Fin 4,
          sliceFrame2Form4 Em (fun J => ∑ α : Fin 4, Em α a * A (Fin.cons α J)) K μ ν =
            sliceFrame2Form4 Em A (Fin.cons a K) μ ν :=
        fun μ ν => hsl_lin r (fun α J => A (Fin.cons α J)) K μ ν
      simp_rw [heq_sl]

/-- **Future-Causality and Exact `(1 / 4) |A|_{G_u}²` Energy Identity for `rankedMaxwellCurrent4`**:
For any right-skew `(0, r + 2)` tensor `A` and unit timelike observer `u` at `p ∈ U`,
`rankedMaxwellCurrent4 g4 p u A` is future-causal relative to `u` and satisfies
`- g(J_u(A), u) = (1 / 4) |A|_{G_u}²`. -/
theorem rankedMaxwellCurrent4_energy_and_causal {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} {A : GenTensorVal4 (r + 2)} (hskew : IsRightSkewGen4 A) :
    IsFutureCausalRel4 g4 p u (rankedMaxwellCurrent4 g4 p u A) ∧
    - dotProduct (rankedMaxwellCurrent4 g4 p u A) ((g4 p).mulVec u) =
      (1 / 4 : ℝ) * genObserverNormSq4 g4 p u A := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hJ_sum :
      rankedMaxwellCurrent4 g4 p u A =
        ∑ K : Fin r → Fin 4,
          maxwellObserverCurrent4 g4 p u (sliceFrame2Form4 Em A K) := by
    ext lam
    rw [Finset.sum_apply]
    unfold rankedMaxwellCurrent4 maxwellObserverCurrent4
    simp_rw [rankedMaxwellStress4_eq_frame_sum Em hH lam _ A A, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  have hpt : ∀ K : Fin r → Fin 4,
      IsFutureCausalRel4 g4 p u (maxwellObserverCurrent4 g4 p u (sliceFrame2Form4 Em A K)) ∧
      - dotProduct (maxwellObserverCurrent4 g4 p u (sliceFrame2Form4 Em A K)) ((g4 p).mulVec u) =
        (1 / 4 : ℝ) *
          (∑ μ : Fin 4, ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ ν' : Fin 4,
            unitObserverInv4 g4 p u μ μ' * unitObserverInv4 g4 p u ν ν' *
              sliceFrame2Form4 Em A K μ ν * sliceFrame2Form4 Em A K μ' ν') :=
    fun K => maxwellObserverCurrent4_energy_and_causal hlor hp hunit
      (sliceFrame2Form4_skew Em hskew K)
  rw [hJ_sum]
  refine ⟨isFutureCausalRel4_finset_sum Finset.univ hlor hp hunit (fun K _ => (hpt K).1), ?_⟩
  rw [genObserverNormSq4_eq_sliceFrame2Form4_sum Em hH A, Finset.mul_sum]
  have hdot_sum :
      - dotProduct
          (∑ K : Fin r → Fin 4,
            maxwellObserverCurrent4 g4 p u (sliceFrame2Form4 Em A K))
          ((g4 p).mulVec u) =
      ∑ K : Fin r → Fin 4,
        (- dotProduct (maxwellObserverCurrent4 g4 p u (sliceFrame2Form4 Em A K))
            ((g4 p).mulVec u)) := by
    simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [hdot_sum]
  exact Finset.sum_congr rfl fun K _ => (hpt K).2

/-- **Rank-Independent One-Slot Two-Observer Flux Sandwich for `rankedMaxwellCurrent4`**:
For any co-oriented unit timelike vectors `u, v` at `p ∈ U` with `b = - g(u, v) > 0` and any
right-skew `(0, r + 2)` tensor `A`,
`(8 b)⁻¹ |A|_{G_u}² ≤ - g(J_u(A), v) ≤ (b / 2) |A|_{G_u}²` independently of rank `r : ℕ`. -/
lemma rankedMaxwellCurrent4_two_observer_flux_bounds {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u v : Fin 4 → ℝ}
    (hu : dotProduct u ((g4 p).mulVec u) = -1)
    (hv : dotProduct v ((g4 p).mulVec v) = -1)
    (huv_pos : 0 < - dotProduct u ((g4 p).mulVec v))
    {r : ℕ} {A : GenTensorVal4 (r + 2)} (hskew : IsRightSkewGen4 A) :
    let b : ℝ := - dotProduct u ((g4 p).mulVec v)
    ((8 * b)⁻¹) * genObserverNormSq4 g4 p u A ≤
      - dotProduct (rankedMaxwellCurrent4 g4 p u A) ((g4 p).mulVec v) ∧
    - dotProduct (rankedMaxwellCurrent4 g4 p u A) ((g4 p).mulVec v) ≤
      (b / 2) * genObserverNormSq4 g4 p u A := by
  intro b
  obtain ⟨hcausal, henergy⟩ := rankedMaxwellCurrent4_energy_and_causal hlor hp hu hskew
  obtain ⟨hb_ge, hflux, _⟩ :=
    two_observer_causal_flux_and_metric_bounds4 hlor hp hu hv huv_pos
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge
  obtain ⟨_, hlo, hhi⟩ := hflux _ hcausal
  rw [henergy] at hlo hhi
  refine ⟨?_, ?_⟩
  · have h1 : (2 * b)⁻¹ * ((1 / 4 : ℝ) * genObserverNormSq4 g4 p u A) =
        (8 * b)⁻¹ * genObserverNormSq4 g4 p u A := by
      field_simp [ne_of_gt hb_pos]; ring
    linarith
  · linarith

/-! ### 3D. Christoffel-free `(1, 1)` covariant Leibniz rule and ranked Maxwell divergence bound -/

lemma maxwellStress4_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (F G : Fin 4 → Fin 4 → ℝ) (lam ρ : Fin 4) :
    maxwellStress4 g4 p F G lam ρ = maxwellStress4 g4 p G F lam ρ := by
  have hinv_sym := (g4_mul_inv_of_lorentzian hlor hp).2.2
  have hsym : ∀ a b : Fin 4, (g4 p)⁻¹ a b = (g4 p)⁻¹ b a :=
    fun a b => congrFun (congrFun hinv_sym.eq b) a
  unfold maxwellStress4
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    -- Swap `(μ, ν) ↔ (κ, σ)` using symmetry of `(g4 p)⁻¹`
    trans (∑ κ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (g4 p)⁻¹ κ μ * (g4 p)⁻¹ σ ν * G κ σ * F μ ν)
    · trans (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          (g4 p)⁻¹ κ μ * (g4 p)⁻¹ σ ν * G κ σ * F μ ν)
      · refine Finset.sum_congr rfl fun μ _ => ?_
        trans (∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ κ μ * (g4 p)⁻¹ σ ν * G κ σ * F μ ν)
        · refine Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by
              rw [hsym μ κ, hsym ν σ]; ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun κ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun κ _ => Finset.sum_comm
    · rfl

lemma rankedMaxwellStress4_symm {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (u : Fin 4 → ℝ)
    (lam ρ : Fin 4) :
    ∀ {r : ℕ} (A B : GenTensorVal4 (r + 2)),
      rankedMaxwellStress4 g4 p u A B lam ρ = rankedMaxwellStress4 g4 p u B A lam ρ
  | 0, A, B => maxwellStress4_symm hlor hp _ _ lam ρ
  | _ + 1, A, B => by
      have hG_sym : ∀ α α' : Fin 4, unitObserverInv4 g4 p u α α' = unitObserverInv4 g4 p u α' α :=
        fun α α' => congrFun (congrFun (unitObserverInv4_isSymm (hlor.symm p hp) u).eq α') α
      simp only [rankedMaxwellStress4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun α _ => ?_
      rw [hG_sym α α', rankedMaxwellStress4_symm hlor hp u lam ρ]

lemma rankedMaxwellStress4_add_left (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (lam ρ : Fin 4) :
    ∀ {r : ℕ} (A₁ A₂ B : GenTensorVal4 (r + 2)),
      rankedMaxwellStress4 g4 p u (fun I => A₁ I + A₂ I) B lam ρ =
        rankedMaxwellStress4 g4 p u A₁ B lam ρ + rankedMaxwellStress4 g4 p u A₂ B lam ρ
  | 0, A₁, A₂, B => by
      unfold rankedMaxwellStress4 maxwellStress4
      dsimp only
      have hp1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              ((A₁ ![μ, ν] + A₂ ![μ, ν]) * B ![ρ, σ] + B ![μ, ν] * (A₁ ![ρ, σ] + A₂ ![ρ, σ]))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (A₁ ![μ, ν] * B ![ρ, σ] + B ![μ, ν] * A₁ ![ρ, σ])) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (A₂ ![μ, ν] * B ![ρ, σ] + B ![μ, ν] * A₂ ![ρ, σ])) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun σ _ => by ring
      have hp2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (A₁ ![μ, ν] + A₂ ![μ, ν]) * B ![κ, σ]) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * A₁ ![μ, ν] * B ![κ, σ]) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * A₂ ![μ, ν] * B ![κ, σ]) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hp1, hp2]; ring
  | _ + 1, A₁, A₂, B => by
      simp only [rankedMaxwellStress4]
      simp_rw [rankedMaxwellStress4_add_left g4 p u lam ρ, mul_add, Finset.sum_add_distrib]

lemma rankedMaxwellStress4_smul_left (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ)
    (c : ℝ) (lam ρ : Fin 4) :
    ∀ {r : ℕ} (A B : GenTensorVal4 (r + 2)),
      rankedMaxwellStress4 g4 p u (fun I => c * A I) B lam ρ =
        c * rankedMaxwellStress4 g4 p u A B lam ρ
  | 0, A, B => by
      unfold rankedMaxwellStress4 maxwellStress4
      dsimp only
      have hp1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              ((c * A ![μ, ν]) * B ![ρ, σ] + B ![μ, ν] * (c * A ![ρ, σ]))) =
          c * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ lam μ * (g4 p)⁻¹ ν σ *
              (A ![μ, ν] * B ![ρ, σ] + B ![μ, ν] * A ![ρ, σ])) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun σ _ => by ring
      have hp2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * (c * A ![μ, ν]) * B ![κ, σ]) =
          c * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ * A ![μ, ν] * B ![κ, σ]) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hp1, hp2]; ring
  | _ + 1, A, B => by
      simp only [rankedMaxwellStress4]
      simp_rw [rankedMaxwellStress4_smul_left g4 p u c lam ρ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun α' _ => by ring

lemma rankedMaxwellStress4_finset_sum_left {ι : Type*} (s : Finset ι)
    (g4 : Sym2Field4) (p : SpacetimePt4) (u : Fin 4 → ℝ) (lam ρ : Fin 4)
    {r : ℕ} (f : ι → GenTensorVal4 (r + 2)) (B : GenTensorVal4 (r + 2)) :
    rankedMaxwellStress4 g4 p u (fun I => ∑ i ∈ s, f i I) B lam ρ =
      ∑ i ∈ s, rankedMaxwellStress4 g4 p u (f i) B lam ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 := rankedMaxwellStress4_smul_left g4 p u 0 lam ρ (fun _ => 0) B
      simpa using h0
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [rankedMaxwellStress4_add_left, ih]

lemma differentiableAt_rankedMaxwellStress4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    (lam ρ : Fin 4) :
    ∀ {r : ℕ} {A B : GenTensorField4 (r + 2)},
      (∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => A q I) p) →
      (∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => B q I) p) →
      DifferentiableAt ℝ (fun q => rankedMaxwellStress4 g4 q (u q) (A q) (B q) lam ρ) p
  | 0, A, B, hA, hB => by
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
        fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp
      unfold rankedMaxwellStress4 maxwellStress4
      refine ((differentiableAt_const _).fun_mul
        (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            ((hinv_diff lam μ).fun_mul (hinv_diff ν σ)).fun_mul
              (((hA ![μ, ν]).fun_mul (hB ![ρ, σ])).fun_add
               ((hB ![μ, ν]).fun_mul (hA ![ρ, σ]))))).fun_sub
        (((differentiableAt_const _).fun_mul (differentiableAt_const _)).fun_mul
          (DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
            DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun σ _ =>
              (((hinv_diff μ κ).fun_mul (hinv_diff ν σ)).fun_mul (hA ![μ, ν])).fun_mul
                (hB ![κ, σ])))
  | _ + 1, A, B, hA, hB => by
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hG_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) a b) p := by
        intro a b
        change DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b + 2 * u q a * u q b) p
        exact (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp).fun_add
          (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff a)).fun_mul (hu_diff b))
      simp only [rankedMaxwellStress4]
      exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun α' _ =>
        (hG_diff α α').fun_mul
          (differentiableAt_rankedMaxwellStress4 hU hg4 hlor hp hu_diff lam ρ
            (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J')))

/-- Mixed `(1, 1)` covariant derivative `(∇_λ S)^{α_up}_{ρ_dn}` of a `(1, 1)` tensor field `S`. -/
def covDeriv11Tensor4 (g4 : Sym2Field4) (S : SpacetimePt4 → Fin 4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam α_up ρ_dn : Fin 4) : ℝ :=
  pderivE4 lam (fun q => S q α_up ρ_dn) p +
    ∑ κ : Fin 4, christoffel4 g4 p α_up lam κ * S p κ ρ_dn -
    ∑ κ : Fin 4, christoffel4 g4 p κ lam ρ_dn * S p α_up κ

/-- Covariant divergence `∑_λ (∇_λ S)^λ_ρ` of a `(1, 1)` tensor field `S`. -/
def covDiv11Tensor4 (g4 : Sym2Field4) (S : SpacetimePt4 → Fin 4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (ρ : Fin 4) : ℝ :=
  ∑ lam : Fin 4, covDeriv11Tensor4 g4 S p lam lam ρ

lemma covDiv_neg_observer_contract11_eq (g4 : Sym2Field4)
    {u : SpacetimePt4 → Fin 4 → ℝ} {S : SpacetimePt4 → Fin 4 → Fin 4 → ℝ}
    {p : SpacetimePt4}
    (hu : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun q => u q ρ) p)
    (hS : ∀ lam ρ : Fin 4, DifferentiableAt ℝ (fun q => S q lam ρ) p) :
    (∑ lam : Fin 4,
      covDerivVec4 g4 (fun q lam' => - ∑ ρ : Fin 4, u q ρ * S q lam' ρ) p lam lam) =
    - (∑ lam : Fin 4, ∑ ρ : Fin 4, covDerivVec4 g4 u p lam ρ * S p lam ρ) -
      (∑ ρ : Fin 4, u p ρ * covDiv11Tensor4 g4 S p ρ) := by
  have hpJ : ∀ lam : Fin 4,
      pderivE4 lam (fun q => - ∑ ρ : Fin 4, u q ρ * S q lam ρ) p =
        - ∑ ρ : Fin 4,
            (pderivE4 lam (fun q => u q ρ) p * S p lam ρ +
             u p ρ * pderivE4 lam (fun q => S q lam ρ) p) := by
    intro lam
    have hfn : (fun q => - ∑ ρ : Fin 4, u q ρ * S q lam ρ) =
        fun q => (-1 : ℝ) * ∑ ρ : Fin 4, u q ρ * S q lam ρ := by ext q; ring
    rw [hfn, pderivE4_const_mul,
        pderivE4_finset_sum Finset.univ fun ρ _ => (hu ρ).fun_mul (hS lam ρ)]
    have h1 : (∑ ρ : Fin 4, pderivE4 lam (fun q => u q ρ * S q lam ρ) p) =
        ∑ ρ : Fin 4,
          (pderivE4 lam (fun q => u q ρ) p * S p lam ρ +
           u p ρ * pderivE4 lam (fun q => S q lam ρ) p) :=
      Finset.sum_congr rfl fun ρ _ => pderivE4_mul (hu ρ) (hS lam ρ) lam
    rw [h1]; ring
  unfold covDerivVec4 covDiv11Tensor4 covDeriv11Tensor4
  simp_rw [hpJ]
  simp only [Fin.sum_univ_four]
  ring

/-- Recursive Christoffel-free observer-metric drift in `(∇_λ T_r(A, B))^{α_up}_{ρ_dn}`. -/
def stressSlotDrift4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam α_up ρ_dn : Fin 4) :
    {r : ℕ} → GenTensorVal4 (r + 2) → GenTensorVal4 (r + 2) → ℝ
  | 0, _, _ => 0
  | _ + 1, A, B =>
      (∑ α : Fin 4, ∑ α' : Fin 4,
        (2 * covDerivVec4 g4 u p lam α * u p α' + 2 * u p α * covDerivVec4 g4 u p lam α') *
          rankedMaxwellStress4 g4 p (u p)
            (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')) α_up ρ_dn) +
      (∑ α : Fin 4, ∑ α' : Fin 4,
        unitObserverInv4 g4 p (u p) α α' *
          stressSlotDrift4 g4 u p lam α_up ρ_dn
            (fun J => A (Fin.cons α J)) (fun J' => B (Fin.cons α' J')))

/-- **Exact Christoffel-Free `(1, 1)` Covariant Leibniz Rule for `rankedMaxwellStress4`**:
At any fixed `(lam, α_up, ρ_dn)` and arbitrary spectator rank `r : ℕ`, all coordinate Christoffel
symbols cancel identically between `(∇_λ^{(1,1)} T_r)`, `∂_λ (G_u^{-1})`, and `∇_λ A, ∇_λ B`. -/
theorem covDeriv11Tensor4_rankedMaxwellStress4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} {p : SpacetimePt4} (hp : p ∈ U)
    (hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p)
    (lam α_up ρ_dn : Fin 4) :
    ∀ {r : ℕ} {A B : GenTensorField4 (r + 2)},
      (∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => A q I) p) →
      (∀ I : Fin (r + 2) → Fin 4, DifferentiableAt ℝ (fun q => B q I) p) →
      covDeriv11Tensor4 g4
        (fun q a d => rankedMaxwellStress4 g4 q (u q) (A q) (B q) a d) p lam α_up ρ_dn =
      rankedMaxwellStress4 g4 p (u p)
        (fun I => covDerivGen4 g4 A p (Fin.cons lam I)) (B p) α_up ρ_dn +
      rankedMaxwellStress4 g4 p (u p)
        (A p) (fun I => covDerivGen4 g4 B p (Fin.cons lam I)) α_up ρ_dn +
      stressSlotDrift4 g4 u p lam α_up ρ_dn (A p) (B p)
  | 0, A, B, hA, hB => by
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hinv_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b) p :=
        fun a b => differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp
      let F : SpacetimePt4 → Fin 4 → Fin 4 → ℝ := fun q μ ν => A q ![μ, ν]
      let G : SpacetimePt4 → Fin 4 → Fin 4 → ℝ := fun q μ ν => B q ![μ, ν]
      let DF : Fin 4 → Fin 4 → ℝ := fun μ ν => covDerivGen4 g4 A p (Fin.cons lam ![μ, ν])
      let DG : Fin 4 → Fin 4 → ℝ := fun μ ν => covDerivGen4 g4 B p (Fin.cons lam ![μ, ν])
      have hpF : ∀ μ ν : Fin 4,
          pderivE4 lam (fun q => F q μ ν) p =
            DF μ ν +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam μ * F p τ ν) +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam ν * F p μ τ) := by
        intro μ ν
        dsimp [DF, F]
        rw [covDerivGen4_cons, Fin.sum_univ_two]
        have hu0 : ∀ τ : Fin 4, Function.update (![μ, ν] : Fin 2 → Fin 4) 0 τ = ![τ, ν] := by
          intro τ; ext m; fin_cases m <;> rfl
        have hu1 : ∀ τ : Fin 4, Function.update (![μ, ν] : Fin 2 → Fin 4) 1 τ = ![μ, τ] := by
          intro τ; ext m; fin_cases m <;> rfl
        have hv0 : (![μ, ν] : Fin 2 → Fin 4) 0 = μ := rfl
        have hv1 : (![μ, ν] : Fin 2 → Fin 4) 1 = ν := rfl
        simp_rw [hu0, hu1, hv0, hv1]
        ring
      have hpG : ∀ μ ν : Fin 4,
          pderivE4 lam (fun q => G q μ ν) p =
            DG μ ν +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam μ * G p τ ν) +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam ν * G p μ τ) := by
        intro μ ν
        dsimp [DG, G]
        rw [covDerivGen4_cons, Fin.sum_univ_two]
        have hu0 : ∀ τ : Fin 4, Function.update (![μ, ν] : Fin 2 → Fin 4) 0 τ = ![τ, ν] := by
          intro τ; ext m; fin_cases m <;> rfl
        have hu1 : ∀ τ : Fin 4, Function.update (![μ, ν] : Fin 2 → Fin 4) 1 τ = ![μ, τ] := by
          intro τ; ext m; fin_cases m <;> rfl
        have hv0 : (![μ, ν] : Fin 2 → Fin 4) 0 = μ := rfl
        have hv1 : (![μ, ν] : Fin 2 → Fin 4) 1 = ν := rfl
        simp_rw [hu0, hu1, hv0, hv1]
        ring
      have hF_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun q => F q μ ν) p :=
        fun μ ν => hA ![μ, ν]
      have hG_diff_base : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun q => G q μ ν) p :=
        fun μ ν => hB ![μ, ν]
      let Θ : SpacetimePt4 → Fin 4 → Fin 4 → ℝ := fun q μ ρ =>
        ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q ρ σ + G q μ ν * F q ρ σ)
      let DΘ : Fin 4 → Fin 4 → ℝ := fun μ ρ =>
        ∑ ν : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ ν σ *
            (DF μ ν * G p ρ σ + F p μ ν * DG ρ σ + DG μ ν * F p ρ σ + G p μ ν * DF ρ σ)
      have hΘ_diff : ∀ μ ρ : Fin 4, DifferentiableAt ℝ (fun q => Θ q μ ρ) p :=
        fun μ ρ => DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun σ _ =>
          (hinv_diff ν σ).fun_mul
            (((hF_diff μ ν).fun_mul (hG_diff_base ρ σ)).fun_add
             ((hG_diff_base μ ν).fun_mul (hF_diff ρ σ)))
      have hΘ_def : ∀ q μ ρ, Θ q μ ρ =
          ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q ρ σ + G q μ ν * F q ρ σ) :=
        fun _ _ _ => rfl
      have hDΘ_def : ∀ μ ρ, DΘ μ ρ =
          ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ ν σ *
              (DF μ ν * G p ρ σ + F p μ ν * DG ρ σ + DG μ ν * F p ρ σ + G p μ ν * DF ρ σ) :=
        fun _ _ => rfl
      have hpΘ : ∀ μ : Fin 4,
          pderivE4 lam (fun q => Θ q μ ρ_dn) p =
            DΘ μ ρ_dn +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam μ * Θ p τ ρ_dn) +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam ρ_dn * Θ p μ τ) := by
        intro μ
        have hlhs : (fun q => Θ q μ ρ_dn) =
            (fun q => ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 q)⁻¹ ν σ * (F q μ ν * G q ρ_dn σ + G q μ ν * F q ρ_dn σ)) := rfl
        rw [hlhs, pderivE4_finset_sum Finset.univ fun ν _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            (hinv_diff ν σ).fun_mul
              (((hF_diff μ ν).fun_mul (hG_diff_base ρ_dn σ)).fun_add
               ((hG_diff_base μ ν).fun_mul (hF_diff ρ_dn σ)))]
        have hrow : ∀ ν : Fin 4,
            pderivE4 lam (fun q => ∑ σ : Fin 4,
              (g4 q)⁻¹ ν σ * (F q μ ν * G q ρ_dn σ + G q μ ν * F q ρ_dn σ)) p =
            ∑ σ : Fin 4,
              (pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p *
                (F p μ ν * G p ρ_dn σ + G p μ ν * F p ρ_dn σ) +
               (g4 p)⁻¹ ν σ *
                (pderivE4 lam (fun q => F q μ ν) p * G p ρ_dn σ +
                 F p μ ν * pderivE4 lam (fun q => G q ρ_dn σ) p +
                 pderivE4 lam (fun q => G q μ ν) p * F p ρ_dn σ +
                 G p μ ν * pderivE4 lam (fun q => F q ρ_dn σ) p)) := by
          intro ν
          rw [pderivE4_finset_sum Finset.univ fun σ _ =>
            (hinv_diff ν σ).fun_mul
              (((hF_diff μ ν).fun_mul (hG_diff_base ρ_dn σ)).fun_add
               ((hG_diff_base μ ν).fun_mul (hF_diff ρ_dn σ)))]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [pderivE4_mul (hinv_diff ν σ)
              (((hF_diff μ ν).fun_mul (hG_diff_base ρ_dn σ)).fun_add
               ((hG_diff_base μ ν).fun_mul (hF_diff ρ_dn σ))) lam,
              pderivE4_add ((hF_diff μ ν).fun_mul (hG_diff_base ρ_dn σ))
                ((hG_diff_base μ ν).fun_mul (hF_diff ρ_dn σ)) lam,
              pderivE4_mul (hF_diff μ ν) (hG_diff_base ρ_dn σ) lam,
              pderivE4_mul (hG_diff_base μ ν) (hF_diff ρ_dn σ) lam]
          ring
        simp_rw [hrow, pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam, hpF, hpG,
          hDΘ_def, hΘ_def]
        simp only [Fin.sum_univ_four]; ring
      let Ψ : SpacetimePt4 → Fin 4 → Fin 4 → ℝ := fun q μ κ =>
        ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q κ σ)
      let DΨ : Fin 4 → Fin 4 → ℝ := fun μ κ =>
        ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ ν σ * (DF μ ν * G p κ σ + F p μ ν * DG κ σ)
      have hΨ_diff : ∀ μ κ : Fin 4, DifferentiableAt ℝ (fun q => Ψ q μ κ) p :=
        fun μ κ => DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun σ _ =>
          (hinv_diff ν σ).fun_mul ((hF_diff μ ν).fun_mul (hG_diff_base κ σ))
      have hΨ_def : ∀ q μ κ, Ψ q μ κ =
          ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q κ σ) := fun _ _ _ => rfl
      have hDΨ_def : ∀ μ κ, DΨ μ κ =
          ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ ν σ * (DF μ ν * G p κ σ + F p μ ν * DG κ σ) :=
        fun _ _ => rfl
      have hpΨ : ∀ μ κ : Fin 4,
          pderivE4 lam (fun q => Ψ q μ κ) p =
            DΨ μ κ +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam μ * Ψ p τ κ) +
              (∑ τ : Fin 4, christoffel4 g4 p τ lam κ * Ψ p μ τ) := by
        intro μ κ
        have hlhs : (fun q => Ψ q μ κ) =
            (fun q => ∑ ν : Fin 4, ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q κ σ)) := rfl
        rw [hlhs, pderivE4_finset_sum Finset.univ fun ν _ =>
          DifferentiableAt.fun_sum fun σ _ =>
            (hinv_diff ν σ).fun_mul ((hF_diff μ ν).fun_mul (hG_diff_base κ σ))]
        have hrow : ∀ ν : Fin 4,
            pderivE4 lam (fun q => ∑ σ : Fin 4, (g4 q)⁻¹ ν σ * (F q μ ν * G q κ σ)) p =
            ∑ σ : Fin 4,
              (pderivE4 lam (fun q => (g4 q)⁻¹ ν σ) p * (F p μ ν * G p κ σ) +
               (g4 p)⁻¹ ν σ *
                (pderivE4 lam (fun q => F q μ ν) p * G p κ σ +
                 F p μ ν * pderivE4 lam (fun q => G q κ σ) p)) := by
          intro ν
          rw [pderivE4_finset_sum Finset.univ fun σ _ =>
            (hinv_diff ν σ).fun_mul ((hF_diff μ ν).fun_mul (hG_diff_base κ σ))]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [pderivE4_mul (hinv_diff ν σ) ((hF_diff μ ν).fun_mul (hG_diff_base κ σ)) lam,
              pderivE4_mul (hF_diff μ ν) (hG_diff_base κ σ) lam]
        simp_rw [hrow, pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam, hpF, hpG,
          hDΨ_def, hΨ_def]
        simp only [Fin.sum_univ_four]; ring
      let Φ : SpacetimePt4 → ℝ := fun q => ∑ μ : Fin 4, ∑ κ : Fin 4, (g4 q)⁻¹ μ κ * Ψ q μ κ
      have hΦ_def : ∀ q, Φ q = ∑ μ : Fin 4, ∑ κ : Fin 4, (g4 q)⁻¹ μ κ * Ψ q μ κ := fun _ => rfl
      have hΦ_diff : DifferentiableAt ℝ Φ p :=
        DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun κ _ =>
          (hinv_diff μ κ).fun_mul (hΨ_diff μ κ)
      have hpΦ : pderivE4 lam Φ p = ∑ μ : Fin 4, ∑ κ : Fin 4, (g4 p)⁻¹ μ κ * DΨ μ κ := by
        have hlhs : Φ = (fun q => ∑ μ : Fin 4, ∑ κ : Fin 4, (g4 q)⁻¹ μ κ * Ψ q μ κ) := rfl
        rw [hlhs, pderivE4_finset_sum Finset.univ fun μ _ =>
          DifferentiableAt.fun_sum fun κ _ => (hinv_diff μ κ).fun_mul (hΨ_diff μ κ)]
        have hrow : ∀ μ : Fin 4,
            pderivE4 lam (fun q => ∑ κ : Fin 4, (g4 q)⁻¹ μ κ * Ψ q μ κ) p =
            ∑ κ : Fin 4,
              (pderivE4 lam (fun q => (g4 q)⁻¹ μ κ) p * Ψ p μ κ +
               (g4 p)⁻¹ μ κ * pderivE4 lam (fun q => Ψ q μ κ) p) := by
          intro μ
          rw [pderivE4_finset_sum Finset.univ fun κ _ => (hinv_diff μ κ).fun_mul (hΨ_diff μ κ)]
          exact Finset.sum_congr rfl fun κ _ => pderivE4_mul (hinv_diff μ κ) (hΨ_diff μ κ) lam
        simp_rw [hrow, pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam, hpΨ]
        obtain ⟨Ψp, hΨp⟩ : ∃ Ψp : Fin 4 → Fin 4 → ℝ, Ψp = Ψ p := ⟨_, rfl⟩
        obtain ⟨DΨp, hDΨp⟩ : ∃ DΨp : Fin 4 → Fin 4 → ℝ, DΨp = DΨ := ⟨_, rfl⟩
        have h1 : ∀ a b, Ψ p a b = Ψp a b := fun a b => congrFun (congrFun hΨp.symm a) b
        have h2 : ∀ a b, DΨ a b = DΨp a b := fun a b => congrFun (congrFun hDΨp.symm a) b
        simp_rw [h1, h2]
        simp only [Fin.sum_univ_four]; ring
      have hF_def : ∀ q μ ν, F q μ ν = A q ![μ, ν] := fun _ _ _ => rfl
      have hG_def : ∀ q μ ν, G q μ ν = B q ![μ, ν] := fun _ _ _ => rfl
      have hDF_def : ∀ μ ν, DF μ ν = covDerivGen4 g4 A p (Fin.cons lam ![μ, ν]) := fun _ _ => rfl
      have hDG_def : ∀ μ ν, DG μ ν = covDerivGen4 g4 B p (Fin.cons lam ![μ, ν]) := fun _ _ => rfl
      have hS_rewrite : ∀ (q : SpacetimePt4) (a d : Fin 4),
          rankedMaxwellStress4 g4 q (u q) (A q) (B q) a d =
            (1 / 2 : ℝ) * (∑ μ : Fin 4, (g4 q)⁻¹ a μ * Θ q μ d) -
              ((1 / 4 : ℝ) * (if a = d then 1 else 0)) * Φ q := by
        intro q a d
        unfold rankedMaxwellStress4 maxwellStress4
        simp_rw [hΘ_def, hΦ_def, hΨ_def, hF_def, hG_def]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun μ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun σ _ => by ring
        · refine congrArg (((1 / 4 : ℝ) * if a = d then 1 else 0) * ·) ?_
          trans (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 q)⁻¹ μ κ * ((g4 q)⁻¹ ν σ * (A q ![μ, ν] * B q ![κ, σ])))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            trans (∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
                (g4 q)⁻¹ μ κ * ((g4 q)⁻¹ ν σ * (A q ![μ, ν] * B q ![κ, σ])))
            · exact Finset.sum_congr rfl fun ν _ =>
                Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun σ _ => by ring
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => (Finset.mul_sum _ _ _).symm
      unfold covDeriv11Tensor4
      simp_rw [hS_rewrite]
      have hP1_diff : DifferentiableAt ℝ
          (fun q => (1 / 2 : ℝ) * ∑ μ : Fin 4, (g4 q)⁻¹ α_up μ * Θ q μ ρ_dn) p :=
        (differentiableAt_const _).fun_mul
          (DifferentiableAt.fun_sum fun μ _ => (hinv_diff α_up μ).fun_mul (hΘ_diff μ ρ_dn))
      have hP2_diff : DifferentiableAt ℝ
          (fun q => ((1 / 4 : ℝ) * (if α_up = ρ_dn then 1 else 0)) * Φ q) p :=
        (differentiableAt_const _).fun_mul hΦ_diff
      rw [pderivE4_sub hP1_diff hP2_diff lam,
          pderivE4_const_mul, pderivE4_const_mul, hpΦ,
          pderivE4_finset_sum Finset.univ fun μ _ => (hinv_diff α_up μ).fun_mul (hΘ_diff μ ρ_dn)]
      have hP1_terms : ∀ μ : Fin 4,
          pderivE4 lam (fun q => (g4 q)⁻¹ α_up μ * Θ q μ ρ_dn) p =
            pderivE4 lam (fun q => (g4 q)⁻¹ α_up μ) p * Θ p μ ρ_dn +
              (g4 p)⁻¹ α_up μ * pderivE4 lam (fun q => Θ q μ ρ_dn) p :=
        fun μ => pderivE4_mul (hinv_diff α_up μ) (hΘ_diff μ ρ_dn) lam
      simp_rw [hP1_terms, pderivE4_g4_inv_eq_christoffel4 hU hg4 hlor hp lam, hpΘ]
      have hlhs_collapse :
          (1 / 2 : ℝ) *
            (∑ μ : Fin 4,
              ((- ∑ x : Fin 4, (g4 p)⁻¹ α_up x * christoffel4 g4 p μ lam x -
                 ∑ x : Fin 4, (g4 p)⁻¹ x μ * christoffel4 g4 p α_up lam x) * Θ p μ ρ_dn +
               (g4 p)⁻¹ α_up μ *
                (DΘ μ ρ_dn +
                  (∑ τ : Fin 4, christoffel4 g4 p τ lam μ * Θ p τ ρ_dn) +
                  (∑ τ : Fin 4, christoffel4 g4 p τ lam ρ_dn * Θ p μ τ)))) -
          ((1 / 4 : ℝ) * (if α_up = ρ_dn then 1 else 0)) *
            (∑ μ : Fin 4, ∑ κ : Fin 4, (g4 p)⁻¹ μ κ * DΨ μ κ) +
          (∑ κ : Fin 4,
            christoffel4 g4 p α_up lam κ *
              ((1 / 2 : ℝ) * (∑ μ : Fin 4, (g4 p)⁻¹ κ μ * Θ p μ ρ_dn) -
               ((1 / 4 : ℝ) * (if κ = ρ_dn then 1 else 0)) * Φ p)) -
          (∑ κ : Fin 4,
            christoffel4 g4 p κ lam ρ_dn *
              ((1 / 2 : ℝ) * (∑ μ : Fin 4, (g4 p)⁻¹ α_up μ * Θ p μ κ) -
               ((1 / 4 : ℝ) * (if α_up = κ then 1 else 0)) * Φ p)) =
          (1 / 2 : ℝ) * (∑ μ : Fin 4, (g4 p)⁻¹ α_up μ * DΘ μ ρ_dn) -
            ((1 / 4 : ℝ) * (if α_up = ρ_dn then 1 else 0)) *
              (∑ μ : Fin 4, ∑ κ : Fin 4, (g4 p)⁻¹ μ κ * DΨ μ κ) := by
        obtain ⟨Θp, hΘp⟩ : ∃ Θp : Fin 4 → Fin 4 → ℝ, Θp = Θ p := ⟨_, rfl⟩
        obtain ⟨DΘp, hDΘp⟩ : ∃ DΘp : Fin 4 → Fin 4 → ℝ, DΘp = DΘ := ⟨_, rfl⟩
        obtain ⟨DΨs, hDΨs⟩ : ∃ DΨs : ℝ,
            DΨs = ∑ μ : Fin 4, ∑ κ : Fin 4, (g4 p)⁻¹ μ κ * DΨ μ κ := ⟨_, rfl⟩
        obtain ⟨Φp, hΦp⟩ : ∃ Φp : ℝ, Φp = Φ p := ⟨_, rfl⟩
        have h1 : ∀ a b, Θ p a b = Θp a b := fun a b => congrFun (congrFun hΘp.symm a) b
        have h2 : ∀ a b, DΘ a b = DΘp a b := fun a b => congrFun (congrFun hDΘp.symm a) b
        simp_rw [h1, h2, ← hDΨs, ← hΦp]
        have hdelta1 : (∑ κ : Fin 4,
            christoffel4 g4 p α_up lam κ * ((1 / 4 : ℝ) * (if κ = ρ_dn then 1 else 0) * Φp)) =
            (1 / 4 : ℝ) * christoffel4 g4 p α_up lam ρ_dn * Φp := by
          simp only [Fin.sum_univ_four]
          fin_cases ρ_dn <;> simp <;> ring
        have hdelta2 : (∑ κ : Fin 4,
            christoffel4 g4 p κ lam ρ_dn * ((1 / 4 : ℝ) * (if α_up = κ then 1 else 0) * Φp)) =
            (1 / 4 : ℝ) * christoffel4 g4 p α_up lam ρ_dn * Φp := by
          simp only [Fin.sum_univ_four]
          fin_cases α_up <;> simp <;> ring
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hdelta1, hdelta2]
        simp only [Fin.sum_univ_four]; ring
      rw [hlhs_collapse]
      -- Match RHS `T_0(DF, G) + T_0(F, DG) + 0`!
      have hd0 : stressSlotDrift4 (r := 0) g4 u p lam α_up ρ_dn (A p) (B p) = 0 := rfl
      rw [hd0]
      unfold rankedMaxwellStress4 maxwellStress4
      simp_rw [hDΘ_def, hDΨ_def, hDF_def, hDG_def, hF_def, hG_def]
      have hrhs1 :
          (∑ μ : Fin 4, (g4 p)⁻¹ α_up μ *
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ *
                (covDerivGen4 g4 A p (Fin.cons lam ![μ, ν]) * B p ![ρ_dn, σ] +
                 A p ![μ, ν] * covDerivGen4 g4 B p (Fin.cons lam ![ρ_dn, σ]) +
                 covDerivGen4 g4 B p (Fin.cons lam ![μ, ν]) * A p ![ρ_dn, σ] +
                 B p ![μ, ν] * covDerivGen4 g4 A p (Fin.cons lam ![ρ_dn, σ])))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ α_up μ * (g4 p)⁻¹ ν σ *
              (covDerivGen4 g4 A p (Fin.cons lam ![μ, ν]) * B p ![ρ_dn, σ] +
               B p ![μ, ν] * covDerivGen4 g4 A p (Fin.cons lam ![ρ_dn, σ]))) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ α_up μ * (g4 p)⁻¹ ν σ *
              (A p ![μ, ν] * covDerivGen4 g4 B p (Fin.cons lam ![ρ_dn, σ]) +
               covDerivGen4 g4 B p (Fin.cons lam ![μ, ν]) * A p ![ρ_dn, σ])) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
      have hrhs2 :
          (∑ μ : Fin 4, ∑ κ : Fin 4, (g4 p)⁻¹ μ κ *
            (∑ ν : Fin 4, ∑ σ : Fin 4,
              (g4 p)⁻¹ ν σ *
                (covDerivGen4 g4 A p (Fin.cons lam ![μ, ν]) * B p ![κ, σ] +
                 A p ![μ, ν] * covDerivGen4 g4 B p (Fin.cons lam ![κ, σ])))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              covDerivGen4 g4 A p (Fin.cons lam ![μ, ν]) * B p ![κ, σ]) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4, ∑ σ : Fin 4,
            (g4 p)⁻¹ μ κ * (g4 p)⁻¹ ν σ *
              A p ![μ, ν] * covDerivGen4 g4 B p (Fin.cons lam ![κ, σ])) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
      rw [hrhs1, hrhs2]
      ring
  | r + 1, A, B, hA, hB => by
      have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
        contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
      have hG_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) a b) p := by
        intro a b
        change DifferentiableAt ℝ (fun q => (g4 q)⁻¹ a b + 2 * u q a * u q b) p
        exact (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd a b) hp).fun_add
          (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff a)).fun_mul (hu_diff b))
      have hSr_diff : ∀ (α α' a d : Fin 4),
          DifferentiableAt ℝ (fun q =>
            rankedMaxwellStress4 g4 q (u q)
              (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) a d) p :=
        fun α α' a d => differentiableAt_rankedMaxwellStress4 hU hg4 hlor hp hu_diff a d
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J'))
      have hp_sum :
          pderivE4 lam (fun q =>
            rankedMaxwellStress4 g4 q (u q) (A q) (B q) α_up ρ_dn) p =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α α') p *
              rankedMaxwellStress4 g4 p (u p)
                (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn +
             unitObserverInv4 g4 p (u p) α α' *
              pderivE4 lam (fun q =>
                rankedMaxwellStress4 g4 q (u q)
                  (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) α_up ρ_dn) p) := by
        change pderivE4 lam (fun q => ∑ α : Fin 4, ∑ α' : Fin 4,
          unitObserverInv4 g4 q (u q) α α' *
            rankedMaxwellStress4 g4 q (u q)
              (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) α_up ρ_dn) p = _
        rw [pderivE4_finset_sum Finset.univ fun α _ =>
          DifferentiableAt.fun_sum fun α' _ => (hG_diff α α').fun_mul (hSr_diff α α' α_up ρ_dn)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [pderivE4_finset_sum Finset.univ fun α' _ =>
          (hG_diff α α').fun_mul (hSr_diff α α' α_up ρ_dn)]
        exact Finset.sum_congr rfl fun α' _ =>
          pderivE4_mul (hG_diff α α') (hSr_diff α α' α_up ρ_dn) lam
      have hS_succ_pt : ∀ (a d : Fin 4) (A' B' : GenTensorVal4 ((r + 1) + 2)),
          rankedMaxwellStress4 (r := r + 1) g4 p (u p) A' B' a d =
            ∑ α : Fin 4, ∑ α' : Fin 4,
              unitObserverInv4 g4 p (u p) α α' *
                rankedMaxwellStress4 g4 p (u p)
                  (fun J => A' (Fin.cons α J)) (fun J' => B' (Fin.cons α' J')) a d :=
        fun _ _ _ _ => rfl
      have hcov_split :
          covDeriv11Tensor4 g4
            (fun q a d => rankedMaxwellStress4 g4 q (u q) (A q) (B q) a d) p lam α_up ρ_dn =
          ∑ α : Fin 4, ∑ α' : Fin 4,
            (pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α α') p *
              rankedMaxwellStress4 g4 p (u p)
                (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn +
             unitObserverInv4 g4 p (u p) α α' *
              covDeriv11Tensor4 g4
                (fun q a d => rankedMaxwellStress4 g4 q (u q)
                  (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) a d)
                p lam α_up ρ_dn) := by
        unfold covDeriv11Tensor4
        rw [hp_sum]
        simp_rw [hS_succ_pt]
        obtain ⟨S_up, hSup⟩ : ∃ S_up : Fin 4 → Fin 4 → Fin 4 → ℝ,
            S_up = fun κ α α' =>
              rankedMaxwellStress4 g4 p (u p)
                (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) κ ρ_dn := ⟨_, rfl⟩
        obtain ⟨S_dn, hSdn⟩ : ∃ S_dn : Fin 4 → Fin 4 → Fin 4 → ℝ,
            S_dn = fun κ α α' =>
              rankedMaxwellStress4 g4 p (u p)
                (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up κ := ⟨_, rfl⟩
        obtain ⟨dS, hdS⟩ : ∃ dS : Fin 4 → Fin 4 → ℝ,
            dS = fun α α' =>
              pderivE4 lam (fun q =>
                rankedMaxwellStress4 g4 q (u q)
                  (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) α_up ρ_dn) p :=
          ⟨_, rfl⟩
        obtain ⟨dG, hdG⟩ : ∃ dG : Fin 4 → Fin 4 → ℝ,
            dG = fun α α' =>
              pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α α') p := ⟨_, rfl⟩
        obtain ⟨Gp, hGp⟩ : ∃ Gp : Fin 4 → Fin 4 → ℝ,
            Gp = fun α α' => unitObserverInv4 g4 p (u p) α α' := ⟨_, rfl⟩
        have h1 : ∀ κ α α', rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) κ ρ_dn = S_up κ α α' :=
          fun κ α α' => congrFun (congrFun (congrFun hSup.symm κ) α) α'
        have h2 : ∀ κ α α', rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up κ = S_dn κ α α' :=
          fun κ α α' => congrFun (congrFun (congrFun hSdn.symm κ) α) α'
        have h3 : ∀ α α', pderivE4 lam (fun q =>
            rankedMaxwellStress4 g4 q (u q)
              (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) α_up ρ_dn) p =
            dS α α' := fun α α' => congrFun (congrFun hdS.symm α) α'
        have h5 : ∀ α α', pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) α α') p = dG α α' :=
          fun α α' => congrFun (congrFun hdG.symm α) α'
        have h6 : ∀ α α', unitObserverInv4 g4 p (u p) α α' = Gp α α' :=
          fun α α' => congrFun (congrFun hGp.symm α) α'
        simp_rw [h1, h2, h3, h5, h6]
        simp only [Fin.sum_univ_four]; ring
      rw [hcov_split]
      have hih : ∀ α α' : Fin 4,
          covDeriv11Tensor4 g4
            (fun q a d => rankedMaxwellStress4 g4 q (u q)
              (fun J => A q (Fin.cons α J)) (fun J' => B q (Fin.cons α' J')) a d)
            p lam α_up ρ_dn =
          rankedMaxwellStress4 g4 p (u p)
            (fun J => covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J))
            (fun J' => B p (Fin.cons α' J')) α_up ρ_dn +
          rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J'))
            α_up ρ_dn +
          stressSlotDrift4 g4 u p lam α_up ρ_dn
            (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) :=
        fun α α' => covDeriv11Tensor4_rankedMaxwellStress4_eq hU hg4 hlor hp hu_diff lam α_up ρ_dn
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J'))
      have hA_sl : ∀ α α' : Fin 4,
          rankedMaxwellStress4 g4 p (u p)
            (fun J => covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J))
            (fun J' => B p (Fin.cons α' J')) α_up ρ_dn =
          rankedMaxwellStress4 g4 p (u p)
            (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
            (fun J' => B p (Fin.cons α' J')) α_up ρ_dn +
          ∑ κ : Fin 4, christoffel4 g4 p κ lam α *
            rankedMaxwellStress4 g4 p (u p)
              (fun J => A p (Fin.cons κ J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn := by
        intro α α'
        have hsc :
            (fun J => covDerivGen4 g4 (fun q J' => A q (Fin.cons α J')) p (Fin.cons lam J)) =
            (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)) +
              ∑ κ : Fin 4, christoffel4 g4 p κ lam α * A p (Fin.cons κ J)) := by
          ext J; linarith [covDerivGen4_slice g4 A p lam α J]
        rw [hsc, rankedMaxwellStress4_add_left, rankedMaxwellStress4_finset_sum_left]
        congr 1
        exact Finset.sum_congr rfl fun κ _ => rankedMaxwellStress4_smul_left _ _ _ _ _ _ _ _
      have hB_sl : ∀ α α' : Fin 4,
          rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J'))
            α_up ρ_dn =
          rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) α_up ρ_dn +
          ∑ κ : Fin 4, christoffel4 g4 p κ lam α' *
            rankedMaxwellStress4 g4 p (u p)
              (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons κ J')) α_up ρ_dn := by
        intro α α'
        have hsc :
            (fun J' => covDerivGen4 g4 (fun q J'' => B q (Fin.cons α' J'')) p (Fin.cons lam J')) =
            (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J')) +
              ∑ κ : Fin 4, christoffel4 g4 p κ lam α' * B p (Fin.cons κ J')) := by
          ext J'; linarith [covDerivGen4_slice g4 B p lam α' J']
        rw [rankedMaxwellStress4_symm hlor hp, hsc,
            rankedMaxwellStress4_add_left, rankedMaxwellStress4_finset_sum_left,
            rankedMaxwellStress4_symm hlor hp (u p) α_up ρ_dn
              (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J')))]
        congr 1
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [rankedMaxwellStress4_smul_left, rankedMaxwellStress4_symm hlor hp]
      have hD_succ_pt :
          stressSlotDrift4 (r := r + 1) g4 u p lam α_up ρ_dn (A p) (B p) =
            (∑ α : Fin 4, ∑ α' : Fin 4,
              (2 * covDerivVec4 g4 u p lam α * u p α' + 2 * u p α * covDerivVec4 g4 u p lam α') *
                rankedMaxwellStress4 g4 p (u p)
                  (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn) +
            (∑ α : Fin 4, ∑ α' : Fin 4,
              unitObserverInv4 g4 p (u p) α α' *
                stressSlotDrift4 g4 u p lam α_up ρ_dn
                  (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J'))) := rfl
      simp_rw [pderivE4_unitObserverInv4_eq hU hg4 hlor hp hu_diff lam, hih, hA_sl, hB_sl,
        hD_succ_pt, hS_succ_pt]
      obtain ⟨SAB, hSAB⟩ : ∃ SAB : Fin 4 → Fin 4 → ℝ,
          SAB = fun α α' => rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn := ⟨_, rfl⟩
      obtain ⟨DAB, hDAB⟩ : ∃ DAB : Fin 4 → Fin 4 → ℝ,
          DAB = fun α α' => stressSlotDrift4 g4 u p lam α_up ρ_dn
            (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) := ⟨_, rfl⟩
      obtain ⟨SA, hSA⟩ : ∃ SA : Fin 4 → Fin 4 → ℝ,
          SA = fun α α' => rankedMaxwellStress4 g4 p (u p)
            (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
            (fun J' => B p (Fin.cons α' J')) α_up ρ_dn := ⟨_, rfl⟩
      obtain ⟨SB, hSB⟩ : ∃ SB : Fin 4 → Fin 4 → ℝ,
          SB = fun α α' => rankedMaxwellStress4 g4 p (u p)
            (fun J => A p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) α_up ρ_dn := ⟨_, rfl⟩
      have h1 : ∀ α α', rankedMaxwellStress4 g4 p (u p)
          (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) α_up ρ_dn = SAB α α' :=
        fun α α' => congrFun (congrFun hSAB.symm α) α'
      have h2 : ∀ α α', stressSlotDrift4 g4 u p lam α_up ρ_dn
          (fun J => A p (Fin.cons α J)) (fun J' => B p (Fin.cons α' J')) = DAB α α' :=
        fun α α' => congrFun (congrFun hDAB.symm α) α'
      have h3 : ∀ α α', rankedMaxwellStress4 g4 p (u p)
          (fun J => covDerivGen4 g4 A p (Fin.cons lam (Fin.cons α J)))
          (fun J' => B p (Fin.cons α' J')) α_up ρ_dn = SA α α' :=
        fun α α' => congrFun (congrFun hSA.symm α) α'
      have h4 : ∀ α α', rankedMaxwellStress4 g4 p (u p)
          (fun J => A p (Fin.cons α J))
          (fun J' => covDerivGen4 g4 B p (Fin.cons lam (Fin.cons α' J'))) α_up ρ_dn = SB α α' :=
        fun α α' => congrFun (congrFun hSB.symm α) α'
      simp_rw [h1, h2, h3, h4]
      simp only [Fin.sum_univ_four]
      ring

end TruthMines.VacuumShrinkingEndContinuation
end
