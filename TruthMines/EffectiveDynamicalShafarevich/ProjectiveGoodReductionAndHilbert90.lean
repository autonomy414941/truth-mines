import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import TruthMines.Core.DedekindIdealAndDiscriminantBounds
import TruthMines.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc
import TruthMines.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.BaseChangeAndThueMahlerDiscriminant

/-!
# Projective Linear Good Reduction, Cross-Ratio Descent, and Effective $\mathrm{GL}_{N+1}$ Hilbert 90

This module develops the class-number-free and regulator-free projective-space arithmetic geometry
underpinning effective Dynamical Shafarevich and minimal-resultant bounds over bounded-degree
algebraic number fields:

1. **Projective General Linear Position, Standard $(N + 2)$-Frame Matrices & Plücker Cross-Ratios**:
   Formalizes projective equivalence `ProjEquiv`, general linear position
   `FamilyInGeneralLinearPosition`, the canonical $(N + 2)$-point frame matrix `frameMatrix`
   sending the standard frame $P_0, \dots, P_{N+1}$ to $Q_0, \dots, Q_{N+1}$, its uniqueness up to
   nonzero scalar multiples, and exact four-determinant Plücker cross-ratio identities expressing
   the normalized frame coordinates $u_i = y_i / y_0$ and $1 - u_i = (y_0 - y_i) / y_0$ of any
   additional point $Q_r$ without any PID or ideal-class assumption.
2. **Linear Good Reduction Outside $S$, Galois Field of Definition & Serre Discriminant Bound**:
   Proves that for any Galois-invariant projective point configuration $Q$ in general linear
   position over an arbitrary finite Galois ambient extension $E / K$ having linear good reduction
   outside $S$, the minimal field of definition $L = K(Q) \subseteq E$ has degree $[L : K] \le n!$,
   is unramified at every prime not lying over $S$ (`ramificationIdx = 1` via Galois inertia),
   satisfies Serre's discriminant bound $|\mathrm{discr}(L)| \le m^{m n_L^2} |\mathrm{discr}(K)|^m N_S^{m-1}$,
   and admits normalized frame coordinates in $L$ of polynomial Weil height in $|\mathrm{discr}(K)|$
   and $N_S = \prod_{v \in S} N(v)$ via `linear_discriminant_uniform_abc_eps_subexponential`.
3. **Small-Height Primitive Elements, Effective $\mathrm{GL}_{N+1}$ Hilbert 90 & Minkowski Scaling**:
   Proves that every finite Galois extension $L / K$ of number fields possesses an algebraic integer
   primitive element $\theta \in \mathcal{O}_L$ ($K(\theta) = L$) of logarithmic Weil height
   $O(\log |\mathrm{discr}(L)|)$, establishes effective Poincaré–Speiser Hilbert's Theorem 90 for
   $\mathrm{GL}_{N+1}(L / K)$ with explicit Weil height control, and constructs class-number-free
   $\mathcal{O}_K$-integral projective representatives via Minkowski's convex-body theorem.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

open scoped Classical BigOperators Matrix NumberField NNReal ENNReal
open NumberField MeasureTheory
open IsDedekindDomain
open TruthMines.Core
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Projective Points, General Linear Position & Standard `(N + 2)`-Frame Matrices -/

/-- Projective equivalence of homogeneous coordinate vectors in `R^{N + 1}`: `y = c • x` for a
unit `c : Rˣ`. -/
def ProjEquiv {R : Type*} [CommRing R] {N : ℕ} (x y : Fin (N + 1) → R) : Prop :=
  ∃ c : Rˣ, y = c.1 • x

lemma ProjEquiv.refl {R : Type*} [CommRing R] {N : ℕ} (x : Fin (N + 1) → R) : ProjEquiv x x :=
  ⟨1, by simp⟩

lemma ProjEquiv.symm {R : Type*} [CommRing R] {N : ℕ} {x y : Fin (N + 1) → R}
    (h : ProjEquiv x y) : ProjEquiv y x := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c⁻¹, by ext j; simp⟩

lemma ProjEquiv.trans {R : Type*} [CommRing R] {N : ℕ} {x y z : Fin (N + 1) → R}
    (hxy : ProjEquiv x y) (hyz : ProjEquiv y z) : ProjEquiv x z := by
  rcases hxy with ⟨c₁, rfl⟩
  rcases hyz with ⟨c₂, rfl⟩
  exact ⟨c₂ * c₁, by ext j; simp [Units.val_mul, mul_assoc]⟩

lemma ProjEquiv.mulVec {R : Type*} [CommRing R] {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) {x y : Fin (N + 1) → R}
    (h : ProjEquiv x y) : ProjEquiv (A *ᵥ x) (A *ᵥ y) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, Matrix.mulVec_smul A c.1 x⟩

/-- The standard `(N + 2)`-point projective frame `P_0, ..., P_{N + 1}` in `R^{N + 1}`:
`P_0, ..., P_N` are the standard basis vectors `e_0, ..., e_N`, and `P_{N + 1} = (1, ..., 1)`. -/
def standardFrameVec (R : Type*) [Zero R] [One R] (N : ℕ) (k : Fin (N + 2)) : Fin (N + 1) → R :=
  if hk : k.val < N + 1 then
    Pi.single ⟨k.val, hk⟩ 1
  else
    fun _ => 1

@[simp]
lemma standardFrameVec_castSucc (R : Type*) [Zero R] [One R] (N : ℕ) (i : Fin (N + 1)) :
    standardFrameVec R N i.castSucc = Pi.single i 1 := by
  unfold standardFrameVec
  simp [i.isLt]

@[simp]
lemma standardFrameVec_last (R : Type*) [Zero R] [One R] (N : ℕ) :
    standardFrameVec R N (Fin.last (N + 1)) = fun _ => 1 := by
  unfold standardFrameVec
  simp

/-- The `(N + 1) × (N + 1)` column matrix formed by an `(N + 1)`-tuple of points selected from a
family `Q : ι → Fin (N + 1) → R` via `f : Fin (N + 1) → ι`. -/
def tupleColMatrix {R : Type*} {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 1) → ι) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun j i => Q (f i) j

/-- A family `Q : ι → Fin (N + 1) → R` is in **general linear position** if every `(N + 1)`-element
subtuple has unit determinant (`det ≠ 0` over a field), i.e. no `N + 1` points lie in a hyperplane. -/
def FamilyInGeneralLinearPosition {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) : Prop :=
  ∀ f : Fin (N + 1) ↪ ι, IsUnit (tupleColMatrix Q f).det

private lemma isUnit_finset_prod {R ι : Type*} [CommRing R] (s : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ s, IsUnit (g i)) : IsUnit (∏ i ∈ s, g i) :=
  Finset.prod_induction g IsUnit (fun _ _ => IsUnit.mul) isUnit_one hg

/-- Embedding `Fin (N + 1) ↪ ι` obtained from `f : Fin (N + 2) ↪ ι` by replacing `i.castSucc`
with `Fin.last (N + 1)`. -/
def frameSwapEmb {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1)) :
    Fin (N + 1) ↪ ι where
  toFun j := if j = i then f (Fin.last (N + 1)) else f j.castSucc
  inj' j₁ j₂ h := by
    dsimp only at h
    split_ifs at h with h1 h2
    · exact h1.trans h2.symm
    · exfalso; exact Fin.castSucc_ne_last j₂ (f.injective h.symm)
    · exfalso; exact Fin.castSucc_ne_last j₁ (f.injective h)
    · exact Fin.castSucc_inj.mp (f.injective h)

@[simp]
private lemma frameSwapEmb_apply {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι) (i j : Fin (N + 1)) :
    frameSwapEmb f i j = if j = i then f (Fin.last (N + 1)) else f j.castSucc :=
  rfl

private lemma tupleColMatrix_frameSwapEmb {R : Type*} {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1)) :
    tupleColMatrix Q (frameSwapEmb f i) =
      (tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).updateCol i
        (Q (f (Fin.last (N + 1)))) := by
  ext r c
  simp only [tupleColMatrix, Matrix.of_apply, Matrix.updateCol_apply, frameSwapEmb_apply]
  split_ifs with h <;> simp

/-- Embedding `Fin (N + 1) ↪ ι` obtained from `f : Fin (N + 2) ↪ ι` and `r ∉ Set.range (f ∘ castSucc)`
by replacing `i.castSucc` with `r`. -/
def pointSwapEmb {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1)) (r : ι)
    (hr : ∀ j : Fin (N + 1), j ≠ i → f j.castSucc ≠ r) :
    Fin (N + 1) ↪ ι where
  toFun j := if j = i then r else f j.castSucc
  inj' j₁ j₂ h := by
    dsimp only at h
    split_ifs at h with h1 h2
    · exact h1.trans h2.symm
    · exfalso; exact hr j₂ h2 h.symm
    · exfalso; exact hr j₁ h1 h
    · exact Fin.castSucc_inj.mp (f.injective h)

@[simp]
private lemma pointSwapEmb_apply {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1))
    (r : ι) (hr : ∀ j : Fin (N + 1), j ≠ i → f j.castSucc ≠ r) (j : Fin (N + 1)) :
    pointSwapEmb f i r hr j = if j = i then r else f j.castSucc :=
  rfl

private lemma tupleColMatrix_pointSwapEmb {R : Type*} {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1)) (r : ι)
    (hr : ∀ j : Fin (N + 1), j ≠ i → f j.castSucc ≠ r) :
    tupleColMatrix Q (pointSwapEmb f i r hr) =
      (tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).updateCol i (Q r) := by
  ext row c
  simp only [tupleColMatrix, Matrix.of_apply, Matrix.updateCol_apply, pointSwapEmb_apply]
  split_ifs with h <;> simp

/-- Embedding `Fin (N + 1) ↪ ι` placing `r` in slot `i₀`, `f (Fin.last (N + 1))` in slot `i₁`
(`i₀ ≠ i₁`), and `f j.castSucc` in all remaining slots (`r ∉ Set.range f`). -/
def doubleSwapEmb {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι)
    (i₀ i₁ : Fin (N + 1)) (_hne : i₀ ≠ i₁) (r : ι) (hr : ∀ k : Fin (N + 2), f k ≠ r) :
    Fin (N + 1) ↪ ι where
  toFun j :=
    if j = i₀ then r
    else if j = i₁ then f (Fin.last (N + 1))
    else f j.castSucc
  inj' j₁ j₂ h := by
    dsimp only at h
    split_ifs at h with h1a h2a h2b h1b h2c h2d h2e h2f
    · exact h1a.trans h2a.symm
    · exfalso; exact hr _ h.symm
    · exfalso; exact hr _ h.symm
    · exfalso; exact hr _ h
    · exact h1b.trans h2d.symm
    · exfalso; exact Fin.castSucc_ne_last j₂ (f.injective h.symm)
    · exfalso; exact hr _ h
    · exfalso; exact Fin.castSucc_ne_last j₁ (f.injective h)
    · exact Fin.castSucc_inj.mp (f.injective h)

@[simp]
private lemma doubleSwapEmb_apply {N : ℕ} {ι : Type*} (f : Fin (N + 2) ↪ ι)
    (i₀ i₁ : Fin (N + 1)) (hne : i₀ ≠ i₁) (r : ι) (hr : ∀ k : Fin (N + 2), f k ≠ r)
    (j : Fin (N + 1)) :
    doubleSwapEmb f i₀ i₁ hne r hr j =
      if j = i₀ then r
      else if j = i₁ then f (Fin.last (N + 1))
      else f j.castSucc :=
  rfl

private lemma tupleColMatrix_doubleSwapEmb {R : Type*} {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι)
    (i₀ i₁ : Fin (N + 1)) (hne : i₀ ≠ i₁) (r : ι) (hr : ∀ k : Fin (N + 2), f k ≠ r) :
    tupleColMatrix Q (doubleSwapEmb f i₀ i₁ hne r hr) =
      ((tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).updateCol i₁
        (Q (f (Fin.last (N + 1))))).updateCol i₀ (Q r) := by
  ext row c
  simp only [tupleColMatrix, Matrix.of_apply, Matrix.updateCol_apply, doubleSwapEmb_apply]
  split_ifs with h1 h2 <;> simp

/-- Division-free `(N + 2)`-point projective frame matrix `A = B * diagonal (B.cramer Q_{N + 1})`
sending `standardFrameVec R N k` to a unit multiple of `Q (f k)` for every `k : Fin (N + 2)`. -/
def frameMatrix {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  let B := tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)
  let μ := B.cramer (Q (f (Fin.last (N + 1))))
  B * Matrix.diagonal μ

lemma frameMatrix_det {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) :
    (frameMatrix Q f).det =
      (tupleColMatrix Q (Fin.castSuccEmb.trans f)).det *
        ∏ i : Fin (N + 1), (tupleColMatrix Q (frameSwapEmb f i)).det := by
  unfold frameMatrix
  rw [Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.cramer_apply, ← tupleColMatrix_frameSwapEmb]

lemma isUnit_det_frameMatrix {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    {Q : ι → Fin (N + 1) → R} (hQ : FamilyInGeneralLinearPosition Q)
    (f : Fin (N + 2) ↪ ι) :
    IsUnit (frameMatrix Q f).det := by
  rw [frameMatrix_det]
  exact IsUnit.mul (hQ (Fin.castSuccEmb.trans f))
    (isUnit_finset_prod Finset.univ _ fun i _ => hQ (frameSwapEmb f i))

lemma frameMatrix_mulVec_standardFrameVec_castSucc {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) (i : Fin (N + 1)) :
    frameMatrix Q f *ᵥ standardFrameVec R N i.castSucc =
      (tupleColMatrix Q (frameSwapEmb f i)).det • Q (f i.castSucc) := by
  unfold frameMatrix
  rw [standardFrameVec_castSucc, ← Matrix.mulVec_mulVec]
  have hdiag :
      Matrix.diagonal ((tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).cramer
          (Q (f (Fin.last (N + 1))))) *ᵥ
        (Pi.single i 1 : Fin (N + 1) → R) =
      Pi.single i ((tupleColMatrix Q (frameSwapEmb f i)).det) := by
    ext j
    simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hji
    · subst hji
      rw [Matrix.cramer_apply, tupleColMatrix_frameSwapEmb]
    · rfl
  rw [hdiag]
  ext row
  simp [Matrix.mulVec, dotProduct, tupleColMatrix, Pi.single_apply, mul_comm]

lemma frameMatrix_mulVec_standardFrameVec_last {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    (Q : ι → Fin (N + 1) → R) (f : Fin (N + 2) ↪ ι) :
    frameMatrix Q f *ᵥ standardFrameVec R N (Fin.last (N + 1)) =
      (tupleColMatrix Q (Fin.castSuccEmb.trans f)).det • Q (f (Fin.last (N + 1))) := by
  unfold frameMatrix
  rw [standardFrameVec_last, ← Matrix.mulVec_mulVec]
  have hdiag :
      Matrix.diagonal ((tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).cramer
          (Q (f (Fin.last (N + 1))))) *ᵥ
        (fun _ : Fin (N + 1) => (1 : R)) =
      (tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)).cramer
        (Q (f (Fin.last (N + 1)))) := by
    ext j
    simp [Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_cramer]
  rfl

lemma projEquiv_frameMatrix_mulVec_standardFrameVec {R : Type*} [CommRing R] {N : ℕ} {ι : Type*}
    {Q : ι → Fin (N + 1) → R} (hQ : FamilyInGeneralLinearPosition Q)
    (f : Fin (N + 2) ↪ ι) (k : Fin (N + 2)) :
    ProjEquiv (Q (f k)) (frameMatrix Q f *ᵥ standardFrameVec R N k) := by
  refine Fin.lastCases ?_ ?_ k
  · obtain ⟨u, hu⟩ := hQ (Fin.castSuccEmb.trans f)
    exact ⟨u, by rw [frameMatrix_mulVec_standardFrameVec_last, ← hu]⟩
  · intro i
    obtain ⟨u, hu⟩ := hQ (frameSwapEmb f i)
    exact ⟨u, by rw [frameMatrix_mulVec_standardFrameVec_castSucc, ← hu]⟩

/-- Uniqueness of `(N + 2)`-frame projective transformations up to nonzero scalars:
if two invertible matrices `A, M` agree projectively on all `N + 2` standard frame vectors,
then `M = c • A` for a unit `c : Fˣ`. -/
lemma eq_smul_of_mulVec_standardFrameVec_projEquiv {F : Type*} [Field F] {N : ℕ}
    {A M : Matrix (Fin (N + 1)) (Fin (N + 1)) F} (hA : IsUnit A.det)
    (h_eq : ∀ k : Fin (N + 2),
      ProjEquiv (A *ᵥ standardFrameVec F N k) (M *ᵥ standardFrameVec F N k)) :
    ∃ c : Fˣ, M = c.1 • A := by
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) F := A⁻¹ * M
  have hD_basis : ∀ i : Fin (N + 1), ∃ c : Fˣ, D *ᵥ Pi.single i 1 = c.1 • Pi.single i 1 := by
    intro i
    obtain ⟨c, hc⟩ := h_eq i.castSucc
    rw [standardFrameVec_castSucc] at hc
    refine ⟨c, ?_⟩
    calc
      D *ᵥ Pi.single i 1
        = A⁻¹ *ᵥ (M *ᵥ Pi.single i 1) := (Matrix.mulVec_mulVec (Pi.single i 1) A⁻¹ M).symm
      _ = A⁻¹ *ᵥ (c.1 • (A *ᵥ Pi.single i 1)) := by rw [hc]
      _ = c.1 • ((A⁻¹ * A) *ᵥ Pi.single i 1) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = c.1 • Pi.single i 1 := by
          rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  choose c hc using hD_basis
  obtain ⟨c_last, hc_last⟩ := h_eq (Fin.last (N + 1))
  rw [standardFrameVec_last] at hc_last
  have hD_ones : D *ᵥ (fun _ => (1 : F)) = c_last.1 • (fun _ => (1 : F)) := by
    calc
      D *ᵥ (fun _ => (1 : F))
        = A⁻¹ *ᵥ (M *ᵥ (fun _ => (1 : F))) := (Matrix.mulVec_mulVec (fun _ => (1 : F)) A⁻¹ M).symm
      _ = A⁻¹ *ᵥ (c_last.1 • (A *ᵥ (fun _ => (1 : F)))) := by rw [hc_last]
      _ = c_last.1 • ((A⁻¹ * A) *ᵥ (fun _ => (1 : F))) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = c_last.1 • (fun _ => (1 : F)) := by
          rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  have hones_decomp : (fun _ : Fin (N + 1) => (1 : F)) = ∑ i : Fin (N + 1), Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hD_sum : D *ᵥ (fun _ => (1 : F)) = fun i => (c i).1 := by
    conv_lhs => rw [hones_decomp]
    have hmap :
        D *ᵥ (∑ i : Fin (N + 1), Pi.single i (1 : F)) =
          ∑ i : Fin (N + 1), D *ᵥ Pi.single i (1 : F) :=
      map_sum (Matrix.mulVecLin D) (fun i : Fin (N + 1) => Pi.single i (1 : F)) Finset.univ
    rw [hmap]
    ext j
    simp only [Finset.sum_apply]
    have hterm : ∀ i : Fin (N + 1), (D *ᵥ Pi.single i (1 : F)) j =
        (c i).1 * (Pi.single i (1 : F) : Fin (N + 1) → F) j := by
      intro i; rw [hc i]; rfl
    simp_rw [hterm, Pi.single_apply]
    simp
  have hc_eq : ∀ i : Fin (N + 1), (c i).1 = c_last.1 := by
    intro i
    have h1 := congrFun (hD_sum.symm.trans hD_ones) i
    simpa using h1
  have hD_eq : D = c_last.1 • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) F) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [hc i, hc_eq i, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨c_last, ?_⟩
  calc
    M = (A * A⁻¹) * M := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
    _ = A * D := Matrix.mul_assoc _ _ _
    _ = A * (c_last.1 • 1) := by rw [hD_eq]
    _ = c_last.1 • A := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- Exact Cramer–Plücker determinant formula for `y = (frameMatrix Q f)⁻¹ *ᵥ (Q r)`:
`(B.det * μ_i) * y_i = det (tupleColMatrix Q (pointSwapEmb f i r _))`. -/
lemma frameMatrix_inv_mulVec_coord_mul {F : Type*} [Field F] {N : ℕ} {ι : Type*}
    {Q : ι → Fin (N + 1) → F} (hQ : FamilyInGeneralLinearPosition Q)
    (f : Fin (N + 2) ↪ ι) {r : ι} (hr : ∀ k : Fin (N + 2), f k ≠ r)
    (i : Fin (N + 1)) :
    (tupleColMatrix Q (Fin.castSuccEmb.trans f)).det *
      (tupleColMatrix Q (frameSwapEmb f i)).det *
      (((frameMatrix Q f)⁻¹ *ᵥ (Q r)) i) =
    (tupleColMatrix Q (pointSwapEmb f i r (fun j _ => hr j.castSucc))).det := by
  let B := tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)
  let μ := B.cramer (Q (f (Fin.last (N + 1))))
  let A := frameMatrix Q f
  have hA : IsUnit A.det := isUnit_det_frameMatrix hQ f
  let y : Fin (N + 1) → F := A⁻¹ *ᵥ Q r
  have hAy : A *ᵥ y = Q r := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have hBμy : B *ᵥ (fun k => μ k * y k) = Q r := by
    have hdiag : Matrix.diagonal μ *ᵥ y = fun k => μ k * y k := by
      ext k; simp [Matrix.mulVec_diagonal]
    have h1 : (B * Matrix.diagonal μ) *ᵥ y = Q r := hAy
    rwa [← Matrix.mulVec_mulVec, hdiag] at h1
  have hadj := congrArg (fun v => (B.adjugate *ᵥ v) i) hBμy
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← Matrix.cramer_eq_adjugate_mulVec] at hadj
  have hlhs : ((B.det • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) F)) *ᵥ (fun k => μ k * y k)) i =
      B.det * (μ i * y i) := by
    simp [Matrix.smul_mulVec]
  rw [hlhs] at hadj
  have hμ_eq : μ i = (tupleColMatrix Q (frameSwapEmb f i)).det := by
    dsimp only [μ]
    rw [Matrix.cramer_apply, ← tupleColMatrix_frameSwapEmb]
  have hrhs_eq : (B.cramer (Q r)) i =
      (tupleColMatrix Q (pointSwapEmb f i r (fun j _ => hr j.castSucc))).det := by
    rw [Matrix.cramer_apply, ← tupleColMatrix_pointSwapEmb]
  have hB_eq : B.det = (tupleColMatrix Q (Fin.castSuccEmb.trans f)).det := rfl
  rw [hμ_eq, hrhs_eq, hB_eq, ← mul_assoc] at hadj
  exact hadj

/-- Exact 3-term Plücker determinant identity for coordinate differences of
`y = (frameMatrix Q f)⁻¹ *ᵥ (Q r)`:
`μ_{i₁} * μ_{i₀} * (y_{i₀} - y_{i₁}) = det (tupleColMatrix Q (doubleSwapEmb f i₀ i₁ hne r hr))`. -/
lemma frameMatrix_inv_mulVec_sub_mul {F : Type*} [Field F] {N : ℕ} {ι : Type*}
    {Q : ι → Fin (N + 1) → F} (hQ : FamilyInGeneralLinearPosition Q)
    (f : Fin (N + 2) ↪ ι) {r : ι} (hr : ∀ k : Fin (N + 2), f k ≠ r)
    (i₀ i₁ : Fin (N + 1)) (hne : i₀ ≠ i₁) :
    (tupleColMatrix Q (frameSwapEmb f i₁)).det *
      (tupleColMatrix Q (frameSwapEmb f i₀)).det *
      ((((frameMatrix Q f)⁻¹ *ᵥ (Q r)) i₀) - (((frameMatrix Q f)⁻¹ *ᵥ (Q r)) i₁)) =
    (tupleColMatrix Q (doubleSwapEmb f i₀ i₁ hne r hr)).det := by
  let B := tupleColMatrix Q (fun j : Fin (N + 1) => f j.castSucc)
  let Q_last := Q (f (Fin.last (N + 1)))
  let μ := B.cramer Q_last
  let A := frameMatrix Q f
  have hA : IsUnit A.det := isUnit_det_frameMatrix hQ f
  let y : Fin (N + 1) → F := A⁻¹ *ᵥ Q r
  have hAy : A *ᵥ y = Q r := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have hBμy : B *ᵥ (fun k => μ k * y k) = Q r := by
    have hdiag : Matrix.diagonal μ *ᵥ y = fun k => μ k * y k := by
      ext k; simp [Matrix.mulVec_diagonal]
    have h1 : (B * Matrix.diagonal μ) *ᵥ y = Q r := hAy
    rwa [← Matrix.mulVec_mulVec, hdiag] at h1
  have hBμ : B *ᵥ μ = B.det • Q_last := Matrix.mulVec_cramer B Q_last
  let B₁ := B.updateCol i₁ Q_last
  let z : Fin (N + 1) → F := fun k =>
    if k = i₁ then B.det * y i₁ else μ k * (y k - y i₁)
  have hB₁z : B₁ *ᵥ z = Q r := by
    ext row
    have hr1 := congrFun hBμy row
    have hr2 := congrFun hBμ row
    simp only [Matrix.mulVec, dotProduct, B₁, z, Matrix.updateCol_apply, Pi.smul_apply,
      smul_eq_mul] at hr1 hr2 ⊢
    have hsplit :
        (∑ x : Fin (N + 1),
          (if x = i₁ then Q_last row else B row x) *
            (if x = i₁ then B.det * y i₁ else μ x * (y x - y i₁))) =
        Q_last row * (B.det * y i₁) +
          ∑ x ∈ Finset.univ.erase i₁, B row x * (μ x * (y x - y i₁)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxne : x ≠ i₁ := Finset.ne_of_mem_erase hx
        simp [hxne]
    have hsplit_y :
        (∑ x : Fin (N + 1), B row x * (μ x * y x)) =
          B row i₁ * (μ i₁ * y i₁) +
            ∑ x ∈ Finset.univ.erase i₁, B row x * (μ x * y x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have hsplit_m :
        (∑ x : Fin (N + 1), B row x * μ x) =
          B row i₁ * μ i₁ +
            ∑ x ∈ Finset.univ.erase i₁, B row x * μ x :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have hsub_sum :
        (∑ x ∈ Finset.univ.erase i₁, B row x * (μ x * (y x - y i₁))) =
          (∑ x ∈ Finset.univ.erase i₁, B row x * (μ x * y x)) -
            y i₁ * (∑ x ∈ Finset.univ.erase i₁, B row x * μ x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hsub_sum]
    rw [hsplit_y] at hr1
    rw [hsplit_m] at hr2
    linear_combination hr1 - y i₁ * hr2
  have hadj := congrArg (fun v => (B₁.adjugate *ᵥ v) i₀) hB₁z
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← Matrix.cramer_eq_adjugate_mulVec] at hadj
  have hlhs : ((B₁.det • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) F)) *ᵥ z) i₀ =
      B₁.det * (μ i₀ * (y i₀ - y i₁)) := by
    simp [Matrix.smul_mulVec, z, hne]
  rw [hlhs] at hadj
  have hB₁_det : B₁.det = (tupleColMatrix Q (frameSwapEmb f i₁)).det := by
    dsimp only [B₁, B, Q_last]
    rw [← tupleColMatrix_frameSwapEmb]
  have hμ₀_eq : μ i₀ = (tupleColMatrix Q (frameSwapEmb f i₀)).det := by
    dsimp only [μ, Q_last, B]
    rw [Matrix.cramer_apply, ← tupleColMatrix_frameSwapEmb]
  have hrhs_eq : (B₁.cramer (Q r)) i₀ =
      (tupleColMatrix Q (doubleSwapEmb f i₀ i₁ hne r hr)).det := by
    rw [Matrix.cramer_apply]
    dsimp only [B₁, B, Q_last]
    rw [← tupleColMatrix_doubleSwapEmb]
  rw [hB₁_det, hμ₀_eq, hrhs_eq, ← mul_assoc] at hadj
  exact hadj

lemma ne_zero_of_generalLinearPosition {F : Type*} [Field F] {N n : ℕ}
    (hn : N + 1 ≤ n) {Q : Fin n → Fin (N + 1) → F}
    (hQ : FamilyInGeneralLinearPosition Q) (k : Fin n) :
    Q k ≠ 0 := by
  intro hk0
  let f₀ : Fin (N + 1) ↪ Fin n := Fin.castLEEmb hn
  by_cases hmem : ∃ i : Fin (N + 1), f₀ i = k
  · rcases hmem with ⟨i, hi⟩
    have hd0 : (tupleColMatrix Q f₀).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero i
      intro row
      simp [tupleColMatrix, hi, hk0]
    exact (hQ f₀).ne_zero hd0
  · push Not at hmem
    let f₁ : Fin (N + 1) ↪ Fin n :=
      { toFun := fun j => if j = 0 then k else f₀ j
        inj' := fun j₁ j₂ h => by
          dsimp only at h
          split_ifs at h with h1 h2
          · exact h1.trans h2.symm
          · exfalso; exact hmem j₂ h.symm
          · exfalso; exact hmem j₁ h
          · exact f₀.injective h }
    have hf10 : f₁ 0 = k := rfl
    have hd0 : (tupleColMatrix Q f₁).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro row
      simp [tupleColMatrix, hf10, hk0]
    exact (hQ f₁).ne_zero hd0

lemma not_projEquiv_of_generalLinearPosition {F : Type*} [Field F] {N n : ℕ}
    (hN : 1 ≤ N) (hn : N + 1 ≤ n) {Q : Fin n → Fin (N + 1) → F}
    (hQ : FamilyInGeneralLinearPosition Q) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    ¬ ProjEquiv (Q k₁) (Q k₂) := by
  rintro ⟨c, hc⟩
  let S_rem : Finset (Fin n) := (Finset.univ.erase k₁).erase k₂
  have hcard_rem : N - 1 ≤ S_rem.card := by
    have h1 : (Finset.univ.erase k₁ : Finset (Fin n)).card = n - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k₁)]
    have hk₂_in : k₂ ∈ (Finset.univ.erase k₁ : Finset (Fin n)) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
    have h2 : S_rem.card = n - 2 := by
      dsimp only [S_rem]
      rw [Finset.card_erase_of_mem hk₂_in, h1]
      omega
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_rem
  let eT : Fin (N - 1) ≃ T :=
    (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let g : Fin (N + 1) → Fin n := fun j =>
    if hj0 : j.val = 0 then k₁
    else if hj1 : j.val = 1 then k₂
    else (eT ⟨j.val - 2, by omega⟩).1
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ h
    have h_not_k₁ : ∀ x : T, x.1 ≠ k₁ := fun x =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub x.2))).1
    have h_not_k₂ : ∀ x : T, x.1 ≠ k₂ := fun x =>
      (Finset.mem_erase.mp (hT_sub x.2)).1
    dsimp only [g] at h
    split_ifs at h with h1a h2a h2b h1b h2c h2d h2e h2f
    · exact Fin.ext (h1a.trans h2a.symm)
    · exfalso; exact hne h
    · exfalso; exact h_not_k₁ _ h.symm
    · exfalso; exact hne.symm h
    · exact Fin.ext (h1b.trans h2d.symm)
    · exfalso; exact h_not_k₂ _ h.symm
    · exfalso; exact h_not_k₁ _ h
    · exfalso; exact h_not_k₂ _ h
    · have heq : (⟨j₁.val - 2, by omega⟩ : Fin (N - 1)) = ⟨j₂.val - 2, by omega⟩ :=
        eT.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
  let f : Fin (N + 1) ↪ Fin n := ⟨g, hg_inj⟩
  let i0 : Fin (N + 1) := ⟨0, by omega⟩
  let i1 : Fin (N + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i0, i1])
  let B := tupleColMatrix Q f
  let v : Fin (N + 1) → F := c.1 • Pi.single i0 1 - Pi.single i1 1
  have hBv : B *ᵥ v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single, Matrix.mulVec_single]
    simp only [MulOpposite.op_one, one_smul]
    ext row
    have hfi0 : f i0 = k₁ := by simp [f, g, i0]
    have hfi1 : f i1 = k₂ := by simp [f, g, i1]
    simp [B, tupleColMatrix, Matrix.col, hfi0, hfi1, hc]
  have hvi1 : v i1 ∈ nonZeroDivisors F := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    simp [v, hi01.symm]
  have hdet0 : B.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hBv hvi1
  exact (hQ f).ne_zero hdet0

/-! ## Section 2: Projective Linear Good Reduction, Galois Field of Definition & Cross-Ratio Bounds -/

/-- Maximum finite-place valuation `max_j w(x_j)` of a projective coordinate vector `x`. -/
noncomputable def vecPlaceSup {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : FinitePlace F) (x : Fin (N + 1) → F) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => w (x j)

private lemma le_vecPlaceSup {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : FinitePlace F) (x : Fin (N + 1) → F) (j : Fin (N + 1)) :
    w (x j) ≤ vecPlaceSup w x :=
  Finset.le_sup' (fun k => w (x k)) (Finset.mem_univ j)

private lemma exists_eq_vecPlaceSup {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : FinitePlace F) (x : Fin (N + 1) → F) :
    ∃ j₀ : Fin (N + 1), w (x j₀) = vecPlaceSup w x := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => w (x k))
  exact ⟨j₀, hj₀.symm⟩

private lemma vecPlaceSup_pos {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : FinitePlace F) {x : Fin (N + 1) → F} (hx : x ≠ 0) :
    0 < vecPlaceSup w x := by
  have hex : ∃ j : Fin (N + 1), x j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨j, hj⟩
  exact (FinitePlace.pos_iff.mpr hj).trans_le (le_vecPlaceSup w x j)

private lemma vecPlaceSup_smul {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : FinitePlace F) (c : F) (x : Fin (N + 1) → F) :
    vecPlaceSup w (c • x) = w c * vecPlaceSup w x := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_vecPlaceSup w x j) (apply_nonneg w c)
  · obtain ⟨j₀, hj₀⟩ := exists_eq_vecPlaceSup w x
    rw [← hj₀, ← map_mul]
    exact le_vecPlaceSup w (c • x) j₀

/-- Homogeneity-invariant **linear good reduction** of a projective family `Q` at a finite place
`w`: after local projective scaling so each point has `max_j w(Q_k j) = 1`, every `(N + 1)`-tuple
has unit determinant (`w(det) = 1`), i.e. the reductions modulo `w` lie in general linear position
in `ℙ^N(κ(w))`. -/
def HasLinearGoodReductionAtPlace {E : Type*} [Field E] [NumberField E] {N : ℕ} {ι : Type*}
    (w : FinitePlace E) (Q : ι → Fin (N + 1) → E) : Prop :=
  ∀ f : Fin (N + 1) ↪ ι,
    w (tupleColMatrix Q f).det = ∏ i : Fin (N + 1), vecPlaceSup w (Q (f i))

/-- A projective point family `Q` over `E / K` has **linear good reduction outside `S`** if it has
linear good reduction at every finite place `w` of `E` not lying over `S`. -/
def HasLinearGoodReductionOutside (K : Type*) {E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {N : ℕ} {ι : Type*}
    (S : Finset (FinitePlace K)) (Q : ι → Fin (N + 1) → E) : Prop :=
  ∀ w : FinitePlace E, restrictFinitePlace K w ∉ S → HasLinearGoodReductionAtPlace w Q

lemma HasLinearGoodReductionAtPlace.of_projEquiv {E : Type*} [Field E] [NumberField E]
    {N : ℕ} {ι : Type*} {w : FinitePlace E} {Q Q' : ι → Fin (N + 1) → E}
    (hgood : HasLinearGoodReductionAtPlace w Q)
    (heq : ∀ k : ι, ProjEquiv (Q k) (Q' k)) :
    HasLinearGoodReductionAtPlace w Q' := by
  choose c hc using heq
  intro f
  have hmat :
      tupleColMatrix Q' f =
        tupleColMatrix Q f * Matrix.diagonal (fun i : Fin (N + 1) => (c (f i)).1) := by
    ext row col
    simp [tupleColMatrix, Matrix.mul_diagonal, hc (f col), mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, hgood f,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hc (f i), vecPlaceSup_smul, mul_comm]

/-- A finite projective family `Q : Fin n → Fin (N + 1) → E` is **Galois-invariant over `K`**
if every `σ ∈ Gal(E / K)` permutes the points of `Q` up to projective equivalence. -/
def IsGaloisInvariantProjectiveFamily (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
    {N n : ℕ} (Q : Fin n → Fin (N + 1) → E) : Prop :=
  ∀ σ : Gal(E/K), ∃ π : Equiv.Perm (Fin n),
    ∀ k : Fin n, ProjEquiv (fun j => σ (Q k j)) (Q (π k))

private lemma projEquiv_map_ringHom {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    {N : ℕ} {x y : Fin (N + 1) → F₁} (h : ProjEquiv x y) :
    ProjEquiv (fun j => φ (x j)) (fun j => φ (y j)) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨Units.map φ.toMonoidHom c, by ext j; simp⟩

/-- Canonical Galois permutation homomorphism `Gal(E / K) →* Equiv.Perm (Fin n)` attached to a
Galois-invariant projective family `Q` in general linear position (`N ≥ 1`, `n ≥ N + 1`). -/
noncomputable def galPermHom {K E : Type*} [Field K] [Field E] [Algebra K E] {N n : ℕ}
    (hN : 1 ≤ N) (hn : N + 1 ≤ n) {Q : Fin n → Fin (N + 1) → E}
    (hQ : FamilyInGeneralLinearPosition Q)
    (hgal : IsGaloisInvariantProjectiveFamily K Q) :
    Gal(E/K) →* Equiv.Perm (Fin n) where
  toFun σ := (hgal σ).choose
  map_one' := by
    refine Equiv.ext fun k => ?_
    have h1 := (hgal 1).choose_spec k
    have h2 : (fun j => (1 : Gal(E/K)) (Q k j)) = Q k := rfl
    rw [h2] at h1
    by_contra hne
    exact not_projEquiv_of_generalLinearPosition hN hn hQ (Ne.symm hne) h1
  map_mul' σ τ := by
    refine Equiv.ext fun k => ?_
    have hστ := (hgal (σ * τ)).choose_spec k
    have hτ := (hgal τ).choose_spec k
    have hσ := (hgal σ).choose_spec ((hgal τ).choose k)
    have hcomp :
        ProjEquiv (fun j => (σ * τ) (Q k j)) (Q (((hgal σ).choose * (hgal τ).choose) k)) := by
      have hmap : ProjEquiv (fun j => σ (τ (Q k j))) (fun j => σ (Q ((hgal τ).choose k) j)) :=
        projEquiv_map_ringHom σ.toRingHom hτ
      exact hmap.trans hσ
    have hboth :
        ProjEquiv (Q ((hgal (σ * τ)).choose k))
          (Q (((hgal σ).choose * (hgal τ).choose) k)) :=
      hστ.symm.trans hcomp
    by_contra hne
    exact not_projEquiv_of_generalLinearPosition hN hn hQ hne hboth

lemma galPermHom_spec {K E : Type*} [Field K] [Field E] [Algebra K E] {N n : ℕ}
    (hN : 1 ≤ N) (hn : N + 1 ≤ n) {Q : Fin n → Fin (N + 1) → E}
    (hQ : FamilyInGeneralLinearPosition Q)
    (hgal : IsGaloisInvariantProjectiveFamily K Q) (σ : Gal(E/K)) (k : Fin n) :
    ProjEquiv (fun j => σ (Q k j)) (Q (galPermHom hN hn hQ hgal σ k)) :=
  (hgal σ).choose_spec k

private lemma isSUnit_crossRatio_at_good_places {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {N n : ℕ} (hn : N + 2 ≤ n)
    {S : Finset (FinitePlace K)} {Q : Fin n → Fin (N + 1) → E}
    (hQ : FamilyInGeneralLinearPosition Q)
    (hgood : HasLinearGoodReductionOutside K S Q)
    {r : Fin n} (hr : ∀ k : Fin (N + 2), (Fin.castLEEmb hn) k ≠ r)
    {i : Fin (N + 1)} (hi : i ≠ 0) :
    let f₀ : Fin (N + 2) ↪ Fin n := Fin.castLEEmb hn
    let y : Fin (N + 1) → E := (frameMatrix Q f₀)⁻¹ *ᵥ (Q r)
    let u : E := y i / y 0
    u ≠ 0 ∧ u ≠ 1 ∧
      IsSUnit (liftFinitePlaceSet E S) u ∧
      IsSUnit (liftFinitePlaceSet E S) (1 - u) := by
  intro f₀ y u
  have hdet_base : (tupleColMatrix Q (Fin.castSuccEmb.trans f₀)).det ≠ 0 :=
    (hQ (Fin.castSuccEmb.trans f₀)).ne_zero
  have hdet_sw0 : (tupleColMatrix Q (frameSwapEmb f₀ 0)).det ≠ 0 :=
    (hQ (frameSwapEmb f₀ 0)).ne_zero
  have hdet_swi : (tupleColMatrix Q (frameSwapEmb f₀ i)).det ≠ 0 :=
    (hQ (frameSwapEmb f₀ i)).ne_zero
  have hdet_pt0 : (tupleColMatrix Q (pointSwapEmb f₀ 0 r (fun j _ => hr j.castSucc))).det ≠ 0 :=
    (hQ _).ne_zero
  have hdet_pti : (tupleColMatrix Q (pointSwapEmb f₀ i r (fun j _ => hr j.castSucc))).det ≠ 0 :=
    (hQ _).ne_zero
  have hdet_dbl : (tupleColMatrix Q (doubleSwapEmb f₀ 0 i hi.symm r hr)).det ≠ 0 :=
    (hQ _).ne_zero
  have hy0_eq := frameMatrix_inv_mulVec_coord_mul hQ f₀ hr 0
  have hyi_eq := frameMatrix_inv_mulVec_coord_mul hQ f₀ hr i
  have hsub_eq := frameMatrix_inv_mulVec_sub_mul hQ f₀ hr 0 i hi.symm
  change (tupleColMatrix Q (Fin.castSuccEmb.trans f₀)).det *
      (tupleColMatrix Q (frameSwapEmb f₀ 0)).det * y 0 = _ at hy0_eq
  change (tupleColMatrix Q (Fin.castSuccEmb.trans f₀)).det *
      (tupleColMatrix Q (frameSwapEmb f₀ i)).det * y i = _ at hyi_eq
  change (tupleColMatrix Q (frameSwapEmb f₀ i)).det *
      (tupleColMatrix Q (frameSwapEmb f₀ 0)).det * (y 0 - y i) = _ at hsub_eq
  have hy0_ne : y 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hy0_eq; exact hdet_pt0 hy0_eq.symm
  have hyi_ne : y i ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hyi_eq; exact hdet_pti hyi_eq.symm
  have hsub_ne : y 0 - y i ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsub_eq; exact hdet_dbl hsub_eq.symm
  have hu0 : u ≠ 0 := div_ne_zero hyi_ne hy0_ne
  have hu1 : u ≠ 1 := by
    intro h1
    have heq : y i = y 0 := (div_eq_one_iff_eq hy0_ne).mp h1
    exact hsub_ne (sub_eq_zero.mpr heq.symm)
  have hu_cross :
      u * ((tupleColMatrix Q (pointSwapEmb f₀ 0 r (fun j _ => hr j.castSucc))).det *
        (tupleColMatrix Q (frameSwapEmb f₀ i)).det) =
      (tupleColMatrix Q (pointSwapEmb f₀ i r (fun j _ => hr j.castSucc))).det *
        (tupleColMatrix Q (frameSwapEmb f₀ 0)).det := by
    dsimp only [u]
    rw [← hy0_eq, ← hyi_eq]
    field_simp [hy0_ne]
  have h1u_cross :
      (1 - u) * ((tupleColMatrix Q (pointSwapEmb f₀ 0 r (fun j _ => hr j.castSucc))).det *
        (tupleColMatrix Q (frameSwapEmb f₀ i)).det) =
      (tupleColMatrix Q (doubleSwapEmb f₀ 0 i hi.symm r hr)).det *
        (tupleColMatrix Q (Fin.castSuccEmb.trans f₀)).det := by
    have h1u_eq : 1 - u = (y 0 - y i) / y 0 := by
      dsimp only [u]; field_simp [hy0_ne]
    rw [h1u_eq, ← hy0_eq, ← hsub_eq]
    field_simp [hy0_ne]
  refine ⟨hu0, hu1, ⟨hu0, fun w hw => ?_⟩, ⟨sub_ne_zero.mpr hu1.symm, fun w hw => ?_⟩⟩
  · have hw_not_S : restrictFinitePlace K w ∉ S :=
      fun h => hw ((mem_liftFinitePlaceSet_iff S w).mpr h)
    have hgw := hgood w hw_not_S
    have hval := congrArg w hu_cross
    rw [map_mul, map_mul, map_mul, hgw _, hgw _, hgw _, hgw _] at hval
    have hprod_pos :
        0 < (∏ j : Fin (N + 1),
              vecPlaceSup w (Q (pointSwapEmb f₀ 0 r (fun l _ => hr l.castSucc) j))) *
            (∏ j : Fin (N + 1), vecPlaceSup w (Q (frameSwapEmb f₀ i j))) := by
      rw [← hgw _, ← hgw _, ← map_mul]
      exact FinitePlace.pos_iff.mpr (mul_ne_zero hdet_pt0 hdet_swi)
    have hprod_eq :
        (∏ j : Fin (N + 1),
          vecPlaceSup w (Q (pointSwapEmb f₀ i r (fun l _ => hr l.castSucc) j))) *
        (∏ j : Fin (N + 1), vecPlaceSup w (Q (frameSwapEmb f₀ 0 j))) =
        (∏ j : Fin (N + 1),
          vecPlaceSup w (Q (pointSwapEmb f₀ 0 r (fun l _ => hr l.castSucc) j))) *
        (∏ j : Fin (N + 1), vecPlaceSup w (Q (frameSwapEmb f₀ i j))) := by
      have split_prod (g : Fin (N + 1) → ℝ) :
          (∏ j : Fin (N + 1), g j) =
            g 0 * g i * ∏ j ∈ (Finset.univ.erase 0).erase i, g j := by
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ 0)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase 0) g
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
        ring
      rw [split_prod, split_prod, split_prod, split_prod]
      have hrest1 :
          (∏ j ∈ (Finset.univ.erase 0).erase i,
            vecPlaceSup w (Q (pointSwapEmb f₀ i r (fun l _ => hr l.castSucc) j))) =
          ∏ j ∈ (Finset.univ.erase 0).erase i,
            vecPlaceSup w (Q (pointSwapEmb f₀ 0 r (fun l _ => hr l.castSucc) j)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hj0, hji]
      have hrest2 :
          (∏ j ∈ (Finset.univ.erase 0).erase i,
            vecPlaceSup w (Q (frameSwapEmb f₀ 0 j))) =
          ∏ j ∈ (Finset.univ.erase 0).erase i,
            vecPlaceSup w (Q (frameSwapEmb f₀ i j)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hj0, hji]
      rw [hrest1, hrest2]
      simp [hi, hi.symm]
      ring
    rw [hprod_eq] at hval
    nlinarith [hval, hprod_pos]
  · have hw_not_S : restrictFinitePlace K w ∉ S :=
      fun h => hw ((mem_liftFinitePlaceSet_iff S w).mpr h)
    have hgw := hgood w hw_not_S
    have hval := congrArg w h1u_cross
    rw [map_mul, map_mul, map_mul, hgw _, hgw _, hgw _, hgw _] at hval
    have hprod_pos :
        0 < (∏ j : Fin (N + 1),
              vecPlaceSup w (Q (pointSwapEmb f₀ 0 r (fun l _ => hr l.castSucc) j))) *
            (∏ j : Fin (N + 1), vecPlaceSup w (Q (frameSwapEmb f₀ i j))) := by
      rw [← hgw _, ← hgw _, ← map_mul]
      exact FinitePlace.pos_iff.mpr (mul_ne_zero hdet_pt0 hdet_swi)
    have hprod_eq :
        (∏ j : Fin (N + 1), vecPlaceSup w (Q (doubleSwapEmb f₀ 0 i hi.symm r hr j))) *
        (∏ j : Fin (N + 1), vecPlaceSup w (Q ((Fin.castSuccEmb.trans f₀) j))) =
        (∏ j : Fin (N + 1),
          vecPlaceSup w (Q (pointSwapEmb f₀ 0 r (fun l _ => hr l.castSucc) j))) *
        (∏ j : Fin (N + 1), vecPlaceSup w (Q (frameSwapEmb f₀ i j))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj0 : j = 0
      · subst hj0; simp [hi.symm]
      · by_cases hji : j = i
        · subst hji; simp [hi, mul_comm]
        · simp [hj0, hji]
    rw [hprod_eq] at hval
    nlinarith [hval, hprod_pos]

private lemma finitePlace_mk_coe_le_one {F : Type*} [Field F] [NumberField F]
    (𝔓 : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    (FinitePlace.mk 𝔓) (a : F) ≤ 1 := by
  rw [← heightOne_valuation_le_one_iff_finitePlace_le_one (FinitePlace.mk 𝔓) (a : F)]
  have hmax : (FinitePlace.mk 𝔓).maximalIdeal = 𝔓 :=
    FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
  rw [hmax, 𝔓.valuation_of_algebraMap]
  exact 𝔓.intValuation_le_one a

private lemma finitePlace_mk_coe_eq_one_iff {F : Type*} [Field F] [NumberField F]
    (𝔓 : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    (FinitePlace.mk 𝔓) (a : F) = 1 ↔ a ∉ 𝔓.asIdeal := by
  rw [← heightOneSpectrum_valuation_eq_one_iff 𝔓 (a : F), 𝔓.valuation_of_algebraMap]
  have hle : 𝔓.intValuation a ≤ 1 := 𝔓.intValuation_le_one a
  have hiff : 𝔓.intValuation a < 1 ↔ a ∈ 𝔓.asIdeal :=
    (𝔓.intValuation_lt_one_iff_dvd a).trans Ideal.dvd_span_singleton
  constructor
  · intro heq hmem
    exact (hiff.mpr hmem).ne heq
  · intro hnot
    exact le_antisymm hle (not_lt.mp (hnot ∘ hiff.mp))

private lemma exists_local_primitive_ringOfIntegers_rep {E : Type*} [Field E] [NumberField E]
    {N : ℕ} (𝔓 : HeightOneSpectrum (𝓞 E)) {x : Fin (N + 1) → E} (hx : x ≠ 0) :
    ∃ (z : Fin (N + 1) → 𝓞 E) (j₀ : Fin (N + 1)),
      ProjEquiv x (fun j => (z j : E)) ∧
      z j₀ ∉ 𝔓.asIdeal ∧
      vecPlaceSup (FinitePlace.mk 𝔓) (fun j => (z j : E)) = 1 := by
  let w : FinitePlace E := FinitePlace.mk 𝔓
  have hw_max : w.maximalIdeal = 𝔓 :=
    FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
  obtain ⟨j₀, hj₀_eq⟩ := exists_eq_vecPlaceSup w x
  have hsup_pos : 0 < vecPlaceSup w x := vecPlaceSup_pos w hx
  have hxj0_pos : 0 < w (x j₀) := hj₀_eq.symm ▸ hsup_pos
  have hxj0_ne : x j₀ ≠ 0 := FinitePlace.pos_iff.mp hxj0_pos
  have hfrac :
      ∀ j : Fin (N + 1),
        ∃ (a : 𝓞 E) (s : 𝔓.asIdeal.primeCompl), (s.1 : E) * (x j / x j₀) = (a : E) := by
    intro j
    have hle1 : w (x j / x j₀) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one hxj0_pos).mpr (hj₀_eq ▸ le_vecPlaceSup w x j)
    have hval1 : 𝔓.valuation E (x j / x j₀) ≤ 1 := by
      rw [← hw_max]
      exact (heightOne_valuation_le_one_iff_finitePlace_le_one w (x j / x j₀)).mpr hle1
    obtain ⟨a, s, hmul⟩ := 𝔓.exists_primeCompl_mul_eq_of_integer (x j / x j₀) hval1
    exact ⟨a, s, by linear_combination hmul⟩
  choose a s hmul_eq using hfrac
  let s_sub : 𝔓.asIdeal.primeCompl := ∏ j : Fin (N + 1), s j
  let s_tot : 𝓞 E := s_sub.1
  have hs_tot_not : s_tot ∉ 𝔓.asIdeal := s_sub.2
  have hs_tot_ne : (s_tot : E) ≠ 0 := by
    intro h0
    have hz : s_tot = 0 := RingOfIntegers.coe_eq_zero_iff.mp h0
    exact hs_tot_not (hz ▸ 𝔓.asIdeal.zero_mem)
  let z : Fin (N + 1) → 𝓞 E := fun j => a j * ∏ k ∈ Finset.univ.erase j, (s k).1
  have hz_eq : ∀ j : Fin (N + 1), (z j : E) = ((s_tot : E) / x j₀) * x j := by
    intro j
    have hprod_s : ((s j).1 : E) * (∏ k ∈ Finset.univ.erase j, ((s k).1 : E)) = (s_tot : E) := by
      have hs_coe : s_tot = ∏ k : Fin (N + 1), (s k).1 := by
        dsimp only [s_tot, s_sub]
        exact Submonoid.coe_finsetProd _ _ _
      rw [hs_coe]
      push_cast
      exact Finset.mul_prod_erase Finset.univ (fun k => ((s k).1 : E)) (Finset.mem_univ j)
    have hzj_coe : (z j : E) = (a j : E) * ∏ k ∈ Finset.univ.erase j, ((s k).1 : E) := by
      dsimp only [z]; push_cast; rfl
    rw [hzj_coe, ← hmul_eq j]
    calc
      (((s j).1 : E) * (x j / x j₀)) * (∏ k ∈ Finset.univ.erase j, ((s k).1 : E))
        = (x j / x j₀) * (((s j).1 : E) * (∏ k ∈ Finset.univ.erase j, ((s k).1 : E))) := by ring
      _ = (x j / x j₀) * (s_tot : E) := by rw [hprod_s]
      _ = ((s_tot : E) / x j₀) * x j := by ring
  have hzj0 : z j₀ = s_tot := by
    apply RingOfIntegers.coe_injective
    change (z j₀ : E) = (s_tot : E)
    rw [hz_eq j₀, div_mul_cancel₀ _ hxj0_ne]
  refine ⟨z, j₀, ⟨Units.mk0 ((s_tot : E) / x j₀) (div_ne_zero hs_tot_ne hxj0_ne), ?_⟩,
    hzj0.symm ▸ hs_tot_not, ?_⟩
  · ext j; exact hz_eq j
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => finitePlace_mk_coe_le_one 𝔓 (z j)
    · have hw1 : w (z j₀ : E) = 1 :=
        (finitePlace_mk_coe_eq_one_iff 𝔓 (z j₀)).mpr (hzj0.symm ▸ hs_tot_not)
      rw [← hw1]
      exact le_vecPlaceSup w (fun j => (z j : E)) j₀

private lemma inertia_le_galPermHom_ker {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    {N n : ℕ} (hN : 1 ≤ N) (hn : N + 1 ≤ n)
    {S : Finset (FinitePlace K)} {Q : Fin n → Fin (N + 1) → E}
    (hQ : FamilyInGeneralLinearPosition Q)
    (hgal : IsGaloisInvariantProjectiveFamily K Q)
    (hgood : HasLinearGoodReductionOutside K S Q)
    (𝔓 : HeightOneSpectrum (𝓞 E))
    (h_not_S : restrictFinitePlace K (FinitePlace.mk 𝔓) ∉ S) :
    𝔓.asIdeal.inertia Gal(E/K) ≤ (galPermHom hN hn hQ hgal).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  by_contra hne_one
  have hex : ∃ k₁ : Fin n, galPermHom hN hn hQ hgal σ k₁ ≠ k₁ := by
    by_contra hall
    push Not at hall
    exact hne_one (Equiv.ext hall)
  rcases hex with ⟨k₁, hk₁⟩
  let k₂ : Fin n := galPermHom hN hn hQ hgal σ k₁
  have hk12 : k₁ ≠ k₂ := Ne.symm hk₁
  let w : FinitePlace E := FinitePlace.mk 𝔓
  obtain ⟨z₁, j₀, hz₁_proj, hz₁_not, hz₁_sup⟩ :=
    exists_local_primitive_ringOfIntegers_rep 𝔓 (ne_zero_of_generalLinearPosition hn hQ k₁)
  -- `σ • z₁` is projectively equivalent to `Q k₂` and also has `vecPlaceSup w = 1`
  have hσz₁_coe : ∀ j : Fin (N + 1), ((σ • z₁ j : 𝓞 E) : E) = σ (z₁ j : E) := fun _ => rfl
  have hσz₁_proj : ProjEquiv (Q k₂) (fun j => ((σ • z₁ j : 𝓞 E) : E)) := by
    have h1 : ProjEquiv (fun j => σ (Q k₁ j)) (fun j => σ (z₁ j : E)) :=
      projEquiv_map_ringHom σ.toRingHom hz₁_proj
    have h2 : ProjEquiv (Q k₂) (fun j => σ (Q k₁ j)) :=
      (galPermHom_spec hN hn hQ hgal σ k₁).symm
    exact h2.trans h1
  have hσz₁_not : σ • z₁ j₀ ∉ 𝔓.asIdeal := by
    intro hmem
    have hdiff : σ • z₁ j₀ - z₁ j₀ ∈ 𝔓.asIdeal := (Ideal.mem_inertia.mp hσ) (z₁ j₀)
    have hz_in : z₁ j₀ ∈ 𝔓.asIdeal := by
      have hsub := 𝔓.asIdeal.sub_mem hmem hdiff
      simpa using hsub
    exact hz₁_not hz_in
  have hσz₁_sup : vecPlaceSup w (fun j => ((σ • z₁ j : 𝓞 E) : E)) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ =>
        finitePlace_mk_coe_le_one 𝔓 (σ • z₁ j)
    · have hw1 : w ((σ • z₁ j₀ : 𝓞 E) : E) = 1 :=
        (finitePlace_mk_coe_eq_one_iff 𝔓 (σ • z₁ j₀)).mpr hσz₁_not
      rw [← hw1]
      exact le_vecPlaceSup w (fun j => ((σ • z₁ j : 𝓞 E) : E)) j₀
  -- Select `N - 1` remaining indices from `(Finset.univ.erase k₁).erase k₂`
  let S_rem : Finset (Fin n) := (Finset.univ.erase k₁).erase k₂
  have hcard_rem : N - 1 ≤ S_rem.card := by
    have h1 : (Finset.univ.erase k₁ : Finset (Fin n)).card = n - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k₁)]
    have hk₂_in : k₂ ∈ (Finset.univ.erase k₁ : Finset (Fin n)) :=
      Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k₂⟩
    have h2 : S_rem.card = n - 2 := by
      dsimp only [S_rem]
      rw [Finset.card_erase_of_mem hk₂_in, h1]; omega
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_rem
  let eT : Fin (N - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let g : Fin (N + 1) → Fin n := fun j =>
    if hj0 : j.val = 0 then k₁
    else if hj1 : j.val = 1 then k₂
    else (eT ⟨j.val - 2, by omega⟩).1
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ h
    have h_not_k₁ : ∀ x : T, x.1 ≠ k₁ := fun x =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub x.2))).1
    have h_not_k₂ : ∀ x : T, x.1 ≠ k₂ := fun x =>
      (Finset.mem_erase.mp (hT_sub x.2)).1
    dsimp only [g] at h
    split_ifs at h with h1a h2a h2b h1b h2c h2d h2e h2f
    · exact Fin.ext (h1a.trans h2a.symm)
    · exfalso; exact hk12 h
    · exfalso; exact h_not_k₁ _ h.symm
    · exfalso; exact hk12.symm h
    · exact Fin.ext (h1b.trans h2d.symm)
    · exfalso; exact h_not_k₂ _ h.symm
    · exfalso; exact h_not_k₁ _ h
    · exfalso; exact h_not_k₂ _ h
    · have heq : (⟨j₁.val - 2, by omega⟩ : Fin (N - 1)) = ⟨j₂.val - 2, by omega⟩ :=
        eT.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
  let f : Fin (N + 1) ↪ Fin n := ⟨g, hg_inj⟩
  have hrep_all : ∀ k : Fin n,
      ∃ z : Fin (N + 1) → 𝓞 E,
        ProjEquiv (Q k) (fun j => (z j : E)) ∧
        vecPlaceSup w (fun j => (z j : E)) = 1 := by
    intro k
    obtain ⟨z, _, hp, _, hs⟩ :=
      exists_local_primitive_ringOfIntegers_rep 𝔓 (ne_zero_of_generalLinearPosition hn hQ k)
    exact ⟨z, hp, hs⟩
  choose z_def hz_proj hz_sup using hrep_all
  let Z_fam : Fin (N + 1) → Fin (N + 1) → 𝓞 E := fun i =>
    if i.val = 0 then z₁
    else if i.val = 1 then fun j => σ • z₁ j
    else z_def (f i)
  have hZ_proj : ∀ i : Fin (N + 1), ProjEquiv (Q (f i)) (fun j => (Z_fam i j : E)) := by
    intro i
    dsimp only [Z_fam]
    split_ifs with h0 h1
    · have hfi : f i = k₁ := by
        change g i = k₁; dsimp only [g]; rw [dite_eq_left h0]
      rw [hfi]; exact hz₁_proj
    · have hfi : f i = k₂ := by
        change g i = k₂; dsimp only [g]; rw [dite_eq_right h0, dite_eq_left h1]
      rw [hfi]; exact hσz₁_proj
    · exact hz_proj (f i)
  have hZ_sup : ∀ i : Fin (N + 1), vecPlaceSup w (fun j => (Z_fam i j : E)) = 1 := by
    intro i
    dsimp only [Z_fam]
    split_ifs with h0 h1
    · exact hz₁_sup
    · exact hσz₁_sup
    · exact hz_sup (f i)
  -- On the one hand, good reduction at `w` gives `w (det M_E) = 1`
  let M_int : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 E) :=
    tupleColMatrix Z_fam (Function.Embedding.refl _)
  have hgood_Z :
      HasLinearGoodReductionAtPlace w (fun i j => (Z_fam i j : E)) := by
    have hgood_sub : HasLinearGoodReductionAtPlace w (fun i : Fin (N + 1) => Q (f i)) := by
      intro emb
      simpa [tupleColMatrix] using hgood w h_not_S (emb.trans f)
    exact hgood_sub.of_projEquiv hZ_proj
  have hw_det_eq1 : w (M_int.det : E) = 1 := by
    have hmap : ((M_int.det : 𝓞 E) : E) =
        (tupleColMatrix (fun i j => (Z_fam i j : E)) (Function.Embedding.refl _)).det := by
      rw [show ((M_int.det : 𝓞 E) : E) = (algebraMap (𝓞 E) E) M_int.det from rfl,
        RingHom.map_det]
      rfl
    rw [hmap, hgood_Z (Function.Embedding.refl _)]
    simp [hZ_sup]
  -- On the other hand, modulo `𝔓.asIdeal`, columns `0` and `1` of `M_int` coincide
  let i0 : Fin (N + 1) := ⟨0, by omega⟩
  let i1 : Fin (N + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [i0, i1])
  let qmk := Ideal.Quotient.mk 𝔓.asIdeal
  have hquot_det0 : (qmk.mapMatrix M_int).det = 0 := by
    apply Matrix.det_zero_of_column_eq hi01
    intro row
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_int, tupleColMatrix,
      Function.Embedding.refl_apply, Matrix.of_apply, Z_fam, i0, i1]
    norm_num
    exact (Ideal.Quotient.eq.mpr ((Ideal.mem_inertia.mp hσ) (z₁ row))).symm
  rw [← RingHom.map_det, Ideal.Quotient.eq_zero_iff_mem] at hquot_det0
  have hw_det_ne1 : w (M_int.det : E) ≠ 1 :=
    fun h => ((finitePlace_mk_coe_eq_one_iff 𝔓 M_int.det).mp h) hquot_det0
  exact hw_det_ne1 hw_det_eq1

private lemma perfectField_residueField_heightOne {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    PerfectField 𝔭.asIdeal.ResidueField := by
  let _ : Ideal.IsMaximal 𝔭.asIdeal := 𝔭.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff 𝔭.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
  let _ : PerfectField (𝓞 K ⧸ 𝔭.asIdeal) := PerfectField.ofFinite
  let e : (𝓞 K ⧸ 𝔭.asIdeal) ≃+* 𝔭.asIdeal.ResidueField :=
    RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField 𝔭.asIdeal)
  exact PerfectField.of_ringEquiv e

private lemma fixedField_discr_le_of_inertia_le {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (S : Finset (FinitePlace K)) (H : Subgroup Gal(E/K)) [H.Normal]
    (hinertia : ∀ 𝔓 : HeightOneSpectrum (𝓞 E),
      restrictFinitePlace K (FinitePlace.mk 𝔓) ∉ S →
      𝔓.asIdeal.inertia Gal(E/K) ≤ H) :
    let L := IntermediateField.fixedField H
    ((NumberField.discr L).natAbs : ℝ) ≤
      (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
        ((NumberField.discr K).natAbs : ℝ) ^ (Module.finrank K L) *
        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (Module.finrank K L - 1) := by
  intro L
  let _ : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
  let _ : IsGalois L E := IsGalois.tower_top_of_isGalois K L E
  let S_spec : Finset (HeightOneSpectrum (𝓞 K)) :=
    S.map FinitePlace.equivHeightOneSpectrum.toEmbedding
  have hprod_eq :
      (∏ u ∈ S_spec, (Ideal.absNorm u.asIdeal : ℝ)) =
        ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    simp [S_spec, FinitePlace.equivHeightOneSpectrum]
  rw [← hprod_eq]
  apply natAbs_discr_le_of_unramified_outside S_spec
  intro 𝔓_L hdvd_diff _
  by_contra hnot_over_S
  push Not at hnot_over_S
  -- Let `𝔭_K` be the prime of `𝓞 K` below `𝔓_L`
  let p_K : Ideal (𝓞 K) := 𝔓_L.asIdeal.under (𝓞 K)
  have hpK_prime : p_K.IsPrime := Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) 𝔓_L.asIdeal
  have hpK_ne : p_K ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) 𝔓_L.ne_bot
  let 𝔭_K : HeightOneSpectrum (𝓞 K) := ⟨p_K, hpK_prime, hpK_ne⟩
  have h𝔭_not_S : FinitePlace.equivHeightOneSpectrum.symm 𝔭_K ∉ S := by
    intro hmem
    have hmem_spec : 𝔭_K ∈ S_spec := by
      rw [Finset.mem_map]
      exact ⟨FinitePlace.equivHeightOneSpectrum.symm 𝔭_K, hmem,
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔭_K⟩
    exact hnot_over_S 𝔭_K hmem_spec rfl
  -- Choose a prime `𝔓_E` of `𝓞 E` lying over `𝔓_L`
  have _ : 𝔓_L.asIdeal.IsPrime := 𝔓_L.isPrime
  have _ : 𝔓_L.asIdeal.LiesOver 𝔭_K.asIdeal := ⟨rfl⟩
  obtain ⟨⟨P_E, hPE_prime, hPE_over_L⟩⟩ :=
    (inferInstance : Nonempty (Ideal.primesOver 𝔓_L.asIdeal (𝓞 E)))
  have hPE_ne : P_E ≠ ⊥ := by
    intro hbot
    have hc : P_E.under (𝓞 L) = ⊥ := by
      rw [hbot]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 E))
    exact 𝔓_L.ne_bot (hPE_over_L.over.trans hc)
  let 𝔓_E : HeightOneSpectrum (𝓞 E) := ⟨P_E, hPE_prime, hPE_ne⟩
  have _ : P_E.LiesOver 𝔭_K.asIdeal := Ideal.LiesOver.trans P_E 𝔓_L.asIdeal 𝔭_K.asIdeal
  have hrest_E : restrictFinitePlace K (FinitePlace.mk 𝔓_E) =
      FinitePlace.equivHeightOneSpectrum.symm 𝔭_K := by
    unfold restrictFinitePlace
    congr 1
    apply HeightOneSpectrum.ext
    have hmax : (FinitePlace.mk 𝔓_E).maximalIdeal = 𝔓_E :=
      FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓_E
    change Ideal.under (𝓞 K) (FinitePlace.mk 𝔓_E).maximalIdeal.asIdeal = 𝔭_K.asIdeal
    rw [congrArg HeightOneSpectrum.asIdeal hmax]
    exact (Ideal.over_def P_E 𝔭_K.asIdeal).symm
  have h𝔓_E_not_S : restrictFinitePlace K (FinitePlace.mk 𝔓_E) ∉ S := by
    rwa [hrest_E]
  have hin_le_H : P_E.inertia Gal(E/K) ≤ H := hinertia 𝔓_E h𝔓_E_not_S
  -- Compare inertia cardinalities for `Gal(E/L)` and `Gal(E/K)` at `P_E`
  let _ : PerfectField 𝔭_K.asIdeal.ResidueField := perfectField_residueField_heightOne 𝔭_K
  let _ : PerfectField 𝔓_L.asIdeal.ResidueField := perfectField_residueField_heightOne 𝔓_L
  have hcard_in_eq :
      Nat.card (P_E.inertia Gal(E/L)) = Nat.card (P_E.inertia Gal(E/K)) := by
    let toKE : P_E.inertia Gal(E/L) → P_E.inertia Gal(E/K) := fun τ =>
      ⟨AlgEquiv.restrictScalars K τ.1, by
        rw [Ideal.mem_inertia]
        intro x
        exact (Ideal.mem_inertia.mp τ.2) x⟩
    let toLE : P_E.inertia Gal(E/K) → P_E.inertia Gal(E/L) := fun σ =>
      ⟨{ toEquiv := σ.1.toEquiv
         commutes' := fun y : L => y.2 ⟨σ.1, hin_le_H σ.2⟩
         map_mul' := σ.1.map_mul'
         map_add' := σ.1.map_add' }, by
        rw [Ideal.mem_inertia]
        intro x
        exact (Ideal.mem_inertia.mp σ.2) x⟩
    refine Nat.card_congr
      { toFun := toKE
        invFun := toLE
        left_inv := fun τ => by ext x; rfl
        right_inv := fun σ => by ext x; rfl }
  have hram_mul :
      𝔭_K.asIdeal.ramificationIdxIn (𝓞 L) * 𝔓_L.asIdeal.ramificationIdxIn (𝓞 E) =
        𝔭_K.asIdeal.ramificationIdxIn (𝓞 E) :=
    Ideal.ramificationIdxIn_mul_ramificationIdxIn (A := 𝓞 K) (B := 𝓞 L) (p := 𝔭_K.asIdeal)
      𝔓_L.asIdeal Gal(L/K) (𝓞 E) Gal(E/K) Gal(E/L)
  have hram_KE :
      Nat.card (P_E.inertia Gal(E/K)) = 𝔭_K.asIdeal.ramificationIdxIn (𝓞 E) :=
    Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) 𝔭_K.asIdeal P_E
  have hram_LE :
      Nat.card (P_E.inertia Gal(E/L)) = 𝔓_L.asIdeal.ramificationIdxIn (𝓞 E) :=
    Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/L)) 𝔓_L.asIdeal P_E
  have hcard_pos : 0 < Nat.card (P_E.inertia Gal(E/K)) := Nat.card_pos
  have hramIn_eq1 : 𝔭_K.asIdeal.ramificationIdxIn (𝓞 L) = 1 := by
    rw [← hram_KE, ← hram_LE, hcard_in_eq] at hram_mul
    nlinarith [hram_mul, hcard_pos]
  have hram_eq1 : 𝔓_L.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭_K.asIdeal 𝔓_L.asIdeal Gal(L/K), hramIn_eq1]
  have hmap_ne : Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭_K.asIdeal ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).not.mpr 𝔭_K.ne_bot
  have hcnt_eq1 :
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭_K.asIdeal)).count 𝔓_L.asIdeal = 1 := by
    rw [← Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap_ne
      𝔓_L.isPrime 𝔓_L.ne_bot,
      Ideal.ramificationIdx'_eq_ramificationIdx 𝔭_K.asIdeal 𝔓_L.asIdeal 𝔭_K.ne_bot,
      hram_eq1]
  have htame :
      (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 𝔭_K.asIdeal)).count 𝔓_L.asIdeal <
        heightOneCharPrime 𝔓_L := by
    rw [hcnt_eq1]
    exact (heightOneCharPrime_spec 𝔓_L).1.one_lt
  have hnot_dvd :=
    not_pow_ramification_dvd_differentIdeal_of_tame 𝔭_K 𝔓_L rfl htame
  dsimp only at hnot_dvd
  rw [hcnt_eq1, pow_one] at hnot_dvd
  exact hnot_dvd hdvd_diff

private lemma isSUnit_of_baseChange {K L E : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Field E] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (S : Finset (FinitePlace K)) {u : L}
    (hu : IsSUnit (liftFinitePlaceSet E S) (algebraMap L E u)) :
    IsSUnit (liftFinitePlaceSet L S) u := by
  refine ⟨(map_ne_zero (algebraMap L E)).mp hu.1, fun v_L hv_L => ?_⟩
  have hv_not_S : restrictFinitePlace K v_L ∉ S :=
    fun h => hv_L ((mem_liftFinitePlaceSet_iff S v_L).mpr h)
  have _ : v_L.maximalIdeal.asIdeal.IsPrime := v_L.maximalIdeal.isPrime
  obtain ⟨⟨P_E, hPE_prime, hPE_over⟩⟩ :=
    (inferInstance : Nonempty (Ideal.primesOver v_L.maximalIdeal.asIdeal (𝓞 E)))
  have hPE_ne : P_E ≠ ⊥ := by
    intro hbot
    have hc : P_E.under (𝓞 L) = ⊥ := by
      rw [hbot]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 E))
    exact v_L.maximalIdeal.ne_bot (hPE_over.over.trans hc)
  let 𝔓_E : HeightOneSpectrum (𝓞 E) := ⟨P_E, hPE_prime, hPE_ne⟩
  let w_E : FinitePlace E := FinitePlace.mk 𝔓_E
  have hw_max : w_E.maximalIdeal = 𝔓_E :=
    FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓_E
  have hrest_L : restrictFinitePlace L w_E = v_L := by
    unfold restrictFinitePlace
    have hv_eq : FinitePlace.equivHeightOneSpectrum.symm v_L.maximalIdeal = v_L :=
      FinitePlace.equivHeightOneSpectrum.symm_apply_apply v_L
    conv_rhs => rw [← hv_eq]
    congr 1
    apply HeightOneSpectrum.ext
    change Ideal.under (𝓞 L) w_E.maximalIdeal.asIdeal = v_L.maximalIdeal.asIdeal
    rw [congrArg HeightOneSpectrum.asIdeal hw_max]
    exact hPE_over.over.symm
  have hrest_K : restrictFinitePlace K w_E = restrictFinitePlace K v_L := by
    unfold restrictFinitePlace
    congr 1
    apply HeightOneSpectrum.ext
    change Ideal.under (𝓞 K) w_E.maximalIdeal.asIdeal =
      Ideal.under (𝓞 K) v_L.maximalIdeal.asIdeal
    rw [congrArg HeightOneSpectrum.asIdeal hw_max]
    have hcomp : algebraMap (𝓞 K) (𝓞 E) =
        (algebraMap (𝓞 L) (𝓞 E)).comp (algebraMap (𝓞 K) (𝓞 L)) :=
      IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 E)
    change Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) P_E =
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) v_L.maximalIdeal.asIdeal
    have hover : Ideal.comap (algebraMap (𝓞 L) (𝓞 E)) P_E = v_L.maximalIdeal.asIdeal :=
      hPE_over.over.symm
    rw [hcomp, ← Ideal.comap_comap, hover]
  have hw_not_lift : w_E ∉ liftFinitePlaceSet E S := by
    rw [mem_liftFinitePlaceSet_iff, hrest_K]
    exact hv_not_S
  have hw_eq1 : w_E (algebraMap L E u) = 1 := hu.2 w_E hw_not_lift
  rwa [finitePlace_algebraMap_eq_one_iff, hrest_L] at hw_eq1

/-- **Explicit Closed-Form Elementary Constant for Two-Parameter `(1 + ε₁, ε₂)` Field-Uniform
Sub-Exponential `abc`**:
Defined directly from `linearUniformAbcConst d_max ε₁` by
`exp (κ * max 16 (exp ((2 * κ / ε₂)^2 + 1)))` with `κ = linearUniformAbcConst d_max ε₁`, using only
elementary real operations and zero non-constructive choice. -/
noncomputable def explicitSubexpAbcConst (d_max : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  let κ : ℝ := linearUniformAbcConst d_max ε₁
  let W_ε : ℝ := max 16 (Real.exp ((2 * κ / ε₂) ^ 2 + 1))
  Real.exp (κ * W_ε)

lemma explicitSubexpAbcConst_pos (d_max : ℕ) (ε₁ ε₂ : ℝ) :
    0 < explicitSubexpAbcConst d_max ε₁ ε₂ :=
  Real.exp_pos _

/-- **Explicit-Constant Two-Parameter `(1 + ε₁, ε₂)` Field-Uniform Sub-Exponential `abc` Bound**:
Upgrades `linear_discriminant_uniform_abc_bound` by exhibiting the closed-form elementary constant
`explicitSubexpAbcConst d_max ε₁ ε₂` directly in the statement (with no existential quantifier). -/
theorem explicit_linear_discriminant_uniform_abc_eps_subexponential (d_max : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {F : Type*} [Field F] [NumberField F] (hdeg : Module.finrank ℚ F ≤ d_max)
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (Module.finrank ℚ F : ℝ) * absoluteLogHeight x ≤
      explicitSubexpAbcConst d_max ε₁ ε₂ * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
        Real.exp (ε₂ * logarithmicRadical x) := by
  let κ : ℝ := linearUniformAbcConst d_max ε₁
  have hκ_pos : 0 < κ := linearUniformAbcConst_pos d_max hε₁
  let W_ε : ℝ := max 16 (Real.exp ((2 * κ / ε₂) ^ 2 + 1))
  have hWε_ge16 : 16 ≤ W_ε := le_max_left _ _
  let C : ℝ := explicitSubexpAbcConst d_max ε₁ ε₂
  have hC_def : C = Real.exp (κ * W_ε) := rfl
  have hpoly := linear_discriminant_uniform_abc_bound d_max hε₁ hdeg hx0 hx1
  dsimp only at hpoly
  set R_0 : ℝ := max (logarithmicRadical x) 16
  have hrad_nn : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  have hpow_nn : 0 ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) :=
    Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt (logarithmicRadical x) W_ε with hsmall | hlarge
  · have hR0_le : R_0 ≤ W_ε := max_le hsmall hWε_ge16
    have hR0_ge16 : 16 ≤ R_0 := le_max_right _ _
    have hlogR0_ge2 : 2 ≤ Real.log R_0 := by
      have hexp2_le16 : Real.exp 2 ≤ 16 := by
        have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp2_le16.trans hR0_ge16
    have hratio_le1 : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log R_0))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ_le_Wε : R_0 * Real.log (Real.log R_0) / Real.log R_0 ≤ W_ε := by
      rw [mul_div_assoc]
      calc
        R_0 * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ R_0 * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
        _ = R_0 := mul_one R_0
        _ ≤ W_ε := hR0_le
    have hexp_le_C :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤ C := by
      rw [hC_def]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨ_le_Wε hκ_pos.le)
    calc
      (Module.finrank ℚ F : ℝ) * absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) * C :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_C hpow_nn)
      _ = C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) * 1 := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hε₂.le hrad_nn))
            (mul_nonneg (explicitSubexpAbcConst_pos d_max ε₁ ε₂).le hpow_nn)
  · have hR0_eq : R_0 = logarithmicRadical x := max_eq_left (hWε_ge16.trans hlarge.le)
    have hexp_le_rad : Real.exp ((2 * κ / ε₂) ^ 2 + 1) ≤ R_0 := by
      rw [hR0_eq]; exact (le_max_right 16 _).trans hlarge.le
    have hlogR0_ge : (2 * κ / ε₂) ^ 2 + 1 ≤ Real.log R_0 := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_rad
      rwa [Real.log_exp] at h
    have hlogR0_ge1 : 1 ≤ Real.log R_0 := by
      have : 0 ≤ (2 * κ / ε₂) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_log_ge : 2 * κ / ε₂ ≤ Real.sqrt (Real.log R_0) := by
      have h1 : (2 * κ / ε₂) ^ 2 ≤ Real.log R_0 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hloglog_div : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 / Real.sqrt (Real.log R_0) := by
      have hsq := log_le_sqrt_of_one_le hlogR0_ge1
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
      calc
        Real.log (Real.log R_0) * Real.sqrt (Real.log R_0)
          ≤ Real.sqrt (Real.log R_0) * Real.sqrt (Real.log R_0) :=
            mul_le_mul_of_nonneg_right hsq hsr_pos.le
        _ = Real.log R_0 := Real.mul_self_sqrt (by linarith)
    have hκ_ratio_le : κ * (Real.log (Real.log R_0) / Real.log R_0) ≤ ε₂ := by
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 1 / Real.sqrt (Real.log R_0) ≤ ε₂ / (2 * κ) := by
        rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
        have h2 := (div_le_iff₀ hε₂).mp hsqrt_log_ge
        linarith
      calc
        κ * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ κ * (1 / Real.sqrt (Real.log R_0)) := mul_le_mul_of_nonneg_left hloglog_div hκ_pos.le
        _ ≤ κ * (ε₂ / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
        _ = ε₂ / 2 := by field_simp [hκ_pos.ne']
        _ ≤ ε₂ := by linarith
    have hexp_le_ε :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤
          Real.exp (ε₂ * logarithmicRadical x) := by
      apply Real.exp_le_exp.mpr
      have hrw :
          κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0) =
            (κ * (Real.log (Real.log R_0) / Real.log R_0)) * logarithmicRadical x := by
        rw [hR0_eq]; ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hκ_ratio_le hrad_nn
    have hC_ge1 : 1 ≤ C := by
      rw [hC_def]
      exact Real.one_le_exp (mul_nonneg hκ_pos.le (by linarith))
    calc
      (Module.finrank ℚ F : ℝ) * absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_ε hpow_nn)
      _ = 1 * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge1 hpow_nn)
            (Real.exp_pos _).le

/-- **Explicit Closed-Form Elementary Constant for Normalized Projective Frame Coordinates**:
Bounds `absoluteLogHeight (P_norm r i)` over the minimal Galois field of definition `L = K(Q)`
purely in terms of `(n, d_max, ε)`, with zero class-number, regulator, or `|S|` dependence. -/
noncomputable def explicitFrameHeightConst (n d_max : ℕ) (ε : ℝ) : ℝ :=
  let ε₁ : ℝ := ε / (2 * (n.factorial : ℝ))
  let ε₂ : ℝ := ε / 2
  let C_abc : ℝ := explicitSubexpAbcConst (n.factorial * d_max) ε₁ ε₂
  let P_serre : ℝ :=
    ((n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2)) ^ (1 + ε₁)
  C_abc * P_serre + 1

lemma explicitFrameHeightConst_pos (n d_max : ℕ) (ε : ℝ) :
    0 < explicitFrameHeightConst n d_max ε := by
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hC_pos :
      0 < explicitSubexpAbcConst (n.factorial * d_max) (ε / (2 * (n.factorial : ℝ))) (ε / 2) :=
    explicitSubexpAbcConst_pos _ _ _
  have hP_pos :
      0 < (((n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2)) ^
        (1 + ε / (2 * (n.factorial : ℝ)))) :=
    Real.rpow_pos_of_pos (pow_pos hnfac_pos _) _
  dsimp only [explicitFrameHeightConst]
  positivity

/-- **Minimal Galois Field of Definition, Unramifiedness & Explicit-Constant Cross-Ratio Frame Bound**:
Given `N ≥ 1`, `n ≥ N + 2`, `d_max : ℕ`, and `ε > 0`, for every number field `K`
(`[K : ℚ] ≤ d_max`), every finite place set `S`, every finite Galois extension `E / K`, and every
`n`-point projective configuration `Q` over `E` in general linear position that is Galois-invariant
over `K` and has linear good reduction outside `S`, the minimal Galois field of definition
`L = fixedField (ker galPermHom) ⊆ E` satisfies `[L : K] ≤ n!`, Serre's discriminant bound
`|discr L| ≤ m^{m n_L^2} |discr K|^m N_S^{m - 1}`, and admits an `L`-rational invertible frame
matrix `Ψ ∈ GL_{N + 1}(L)` and normalized configuration `P_norm : Fin n → Fin (N + 1) → L`
projectively equivalent to `Q` over `E` with
`h_L(P_norm r i) ≤ explicitFrameHeightConst n d_max ε * |discr K|^{n! + ε} * N_S^{n! - 1 + ε}`. -/
theorem exists_galois_field_of_definition_and_normalized_frame_bound
    {N n : ℕ} (hN : 1 ≤ N) (hn : N + 2 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
      [Algebra K E] [IsGalois K E],
      Module.finrank ℚ K ≤ d_max →
      ∀ (S : Finset (FinitePlace K)) (Q : Fin n → Fin (N + 1) → E)
        (hQ : FamilyInGeneralLinearPosition Q)
        (hgal : IsGaloisInvariantProjectiveFamily K Q),
        HasLinearGoodReductionOutside K S Q →
        let H : Subgroup Gal(E/K) := (galPermHom hN (by omega) hQ hgal).ker
        let L := IntermediateField.fixedField H
        letI : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
        Module.finrank K L ≤ n.factorial ∧
        |(NumberField.discr L : ℝ)| ≤
          (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
            |(NumberField.discr K : ℝ)| ^ (Module.finrank K L) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
              (Module.finrank K L - 1) ∧
        ∃ (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) L)
          (P_norm : Fin n → Fin (N + 1) → L),
          IsUnit Ψ.det ∧
          FamilyInGeneralLinearPosition P_norm ∧
          (∀ k : Fin (N + 2), P_norm (Fin.castLEEmb hn k) = standardFrameVec L N k) ∧
          (∀ r : Fin n,
            ProjEquiv (Q r) (fun j => algebraMap L E ((Ψ *ᵥ P_norm r) j))) ∧
          (∀ σ : Gal(L/K), ∃ σ_E : Gal(E/K),
            IsGalois.normalAutEquivQuotient H (QuotientGroup.mk σ_E) = σ ∧
            ∀ r : Fin n,
              ProjEquiv (fun j => σ ((Ψ *ᵥ P_norm r) j))
                (Ψ *ᵥ P_norm (galPermHom hN (by omega) hQ hgal σ_E r))) ∧
          (∀ (r : Fin n) (i : Fin (N + 1)),
            absoluteLogHeight (P_norm r i) ≤
              explicitFrameHeightConst n d_max ε *
                |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  have hnfac_pos : 1 ≤ n.factorial := Nat.factorial_pos n
  let ε₁ : ℝ := ε / (2 * (n.factorial : ℝ))
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  let ε₂ : ℝ := ε / 2
  have hε₂_pos : 0 < ε₂ := half_pos hε
  let C_abc : ℝ := explicitSubexpAbcConst (n.factorial * d_max) ε₁ ε₂
  have hC_abc_pos : 0 < C_abc := explicitSubexpAbcConst_pos _ _ _
  let P_serre : ℝ :=
    ((n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2)) ^ (1 + ε₁)
  have hP_serre_pos : 0 < P_serre := Real.rpow_pos_of_pos (by positivity) _
  let C_frame : ℝ := explicitFrameHeightConst n d_max ε
  have hC_frame_pos : 0 < explicitFrameHeightConst n d_max ε :=
    explicitFrameHeightConst_pos n d_max ε
  have hC_frame_def : C_frame = C_abc * P_serre + 1 := rfl
  intro K E _ _ _ _ _ _ hdeg_K S Q hQ hgal hgood H L
  let _ : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
  have hn1 : N + 1 ≤ n := by omega
  let φ_perm := galPermHom hN hn1 hQ hgal
  -- 1. Degree bound `[L : K] ≤ n!`
  have hdeg_KL : Module.finrank K L ≤ n.factorial := by
    have hcard_KL : Module.finrank K L = Nat.card Gal(L/K) :=
      (IsGalois.card_aut_eq_finrank K L).symm
    have hequiv1 : Gal(E/K) ⧸ H ≃* Gal(L/K) := IsGalois.normalAutEquivQuotient H
    have hequiv2 : Gal(E/K) ⧸ H ≃* φ_perm.range := QuotientGroup.quotientKerEquivRange φ_perm
    rw [hcard_KL, ← Nat.card_congr hequiv1.toEquiv, Nat.card_congr hequiv2.toEquiv]
    have hle_perm : Nat.card φ_perm.range ≤ Nat.card (Equiv.Perm (Fin n)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hperm_card : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    omega
  -- 2. Serre discriminant bound on `L`
  have hdiscr_L_nat :
      ((NumberField.discr L).natAbs : ℝ) ≤
        (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
          ((NumberField.discr K).natAbs : ℝ) ^ (Module.finrank K L) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (Module.finrank K L - 1) :=
    fixedField_discr_le_of_inertia_le S H (inertia_le_galPermHom_ker hN hn1 hQ hgal hgood)
  have habs_nat : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs]
  have hdiscr_L :
      |(NumberField.discr L : ℝ)| ≤
        (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
          |(NumberField.discr K : ℝ)| ^ (Module.finrank K L) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (Module.finrank K L - 1) := by
    simpa only [habs_nat] using hdiscr_L_nat
  -- 3. Descent of `frameMatrix Q f₀` and normalized coordinates `P_norm` from `E` to `L`
  let f₀ : Fin (N + 2) ↪ Fin n := Fin.castLEEmb hn
  let A_E : Matrix (Fin (N + 1)) (Fin (N + 1)) E := frameMatrix Q f₀
  have hAE_unit : IsUnit A_E.det := isUnit_det_frameMatrix hQ f₀
  -- Every `σ ∈ H` scales `A_E` by a scalar `λ_σ : Eˣ`
  have hAE_H_smul : ∀ σ ∈ H, ∃ c : Eˣ, σ.toRingHom.mapMatrix A_E = c.1 • A_E := by
    intro σ hσ
    have hσ_ker : φ_perm σ = 1 := hσ
    apply eq_smul_of_mulVec_standardFrameVec_projEquiv hAE_unit
    intro k
    have hstd_fix :
        (fun j => σ (standardFrameVec E N k j)) = standardFrameVec E N k := by
      ext j
      unfold standardFrameVec
      split_ifs with hk
      · simp [Pi.single_apply, apply_ite σ]
      · simp
    have hmul_map :
        (σ.toRingHom.mapMatrix A_E) *ᵥ standardFrameVec E N k =
          fun j => σ ((A_E *ᵥ standardFrameVec E N k) j) := by
      conv_lhs => rw [← hstd_fix]
      ext j
      simp [Matrix.mulVec, dotProduct]
    rw [hmul_map]
    have hp1 := projEquiv_frameMatrix_mulVec_standardFrameVec hQ f₀ k
    have hp2 : ProjEquiv (fun j => σ (Q (f₀ k) j))
        (fun j => σ ((A_E *ᵥ standardFrameVec E N k) j)) :=
      projEquiv_map_ringHom σ.toRingHom hp1
    have hp3 : ProjEquiv (fun j => σ (Q (f₀ k) j)) (Q (f₀ k)) := by
      have hsp := galPermHom_spec hN hn1 hQ hgal σ (f₀ k)
      change ProjEquiv _ (Q (φ_perm σ (f₀ k))) at hsp
      rwa [hσ_ker, Equiv.Perm.one_apply] at hsp
    exact hp1.symm.trans (hp3.symm.trans hp2)
  -- Pick a nonzero entry `A_E row₀ 0 ≠ 0` so `(A_E row₀ 0)⁻¹ • A_E` is pointwise `H`-fixed
  have hex_row0 : ∃ row₀ : Fin (N + 1), A_E row₀ 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAE_unit.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hall)
  rcases hex_row0 with ⟨row₀, hrow₀_ne⟩
  let A_tilde : Matrix (Fin (N + 1)) (Fin (N + 1)) E := (A_E row₀ 0)⁻¹ • A_E
  have hA_tilde_mem_L : ∀ r c : Fin (N + 1), A_tilde r c ∈ L := by
    intro r c ⟨σ, hσ⟩
    obtain ⟨lam, hlam⟩ := hAE_H_smul σ hσ
    have hrc := congrFun (congrFun hlam r) c
    have hr0 := congrFun (congrFun hlam row₀) 0
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hrc hr0
    change σ (A_E r c) = lam.1 * A_E r c at hrc
    change σ (A_E row₀ 0) = lam.1 * A_E row₀ 0 at hr0
    change σ (A_tilde r c) = A_tilde r c
    dsimp only [A_tilde]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [hr0, hrc]
    have hlam_ne : lam.1 ≠ 0 := lam.ne_zero
    field_simp [hrow₀_ne, hlam_ne]
  let Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) L :=
    Matrix.of fun r c => ⟨A_tilde r c, hA_tilde_mem_L r c⟩
  have hΨ_map : (algebraMap L E).mapMatrix Ψ = A_tilde := by
    ext r c; rfl
  have hA_tilde_det : IsUnit A_tilde.det := by
    dsimp only [A_tilde]
    rw [Matrix.det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hrow₀_ne))) hAE_unit
  have hΨ_unit : IsUnit Ψ.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hm : (algebraMap L E) Ψ.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det, hΨ_map] at hm
    exact hA_tilde_det.ne_zero hm
  -- Construct `P_norm : Fin n → Fin (N + 1) → L`
  have hcoord_mem_L :
      ∀ (r : Fin n), (∀ k : Fin (N + 2), f₀ k ≠ r) →
        ∀ i : Fin (N + 1), (((A_E⁻¹ *ᵥ Q r) i) / ((A_E⁻¹ *ᵥ Q r) 0)) ∈ L := by
    intro r hr i ⟨σ, hσ⟩
    obtain ⟨lam, hlam⟩ := hAE_H_smul σ hσ
    have hσ_ker : φ_perm σ = 1 := hσ
    have hQr_σ : ∃ c_r : Eˣ, (fun j => σ (Q r j)) = c_r.1 • Q r := by
      have hsp := galPermHom_spec hN hn1 hQ hgal σ r
      change ProjEquiv _ (Q (φ_perm σ r)) at hsp
      rw [hσ_ker, Equiv.Perm.one_apply] at hsp
      exact hsp.symm
    rcases hQr_σ with ⟨c_r, hc_r⟩
    let y : Fin (N + 1) → E := A_E⁻¹ *ᵥ Q r
    have hy0_eq := frameMatrix_inv_mulVec_coord_mul hQ f₀ hr 0
    have hy0_ne : y 0 ≠ 0 := by
      intro h0
      change _ * _ * y 0 = _ at hy0_eq
      rw [h0, mul_zero] at hy0_eq
      exact (hQ _).ne_zero hy0_eq.symm
    have hAy : A_E *ᵥ y = Q r := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAE_unit, Matrix.one_mulVec]
    have hmap_Ay :
        (σ.toRingHom.mapMatrix A_E) *ᵥ (fun j => σ (y j)) = fun j => σ (Q r j) := by
      rw [← hAy]; ext j; simp [Matrix.mulVec, dotProduct]
    rw [hlam, hc_r, ← hAy, Matrix.smul_mulVec] at hmap_Ay
    have hlin : lam.1 • (fun j => σ (y j)) = c_r.1 • y := by
      have h1 := congrArg (A_E⁻¹ *ᵥ ·) hmap_Ay
      simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAE_unit] using h1
    have hcoord_eq : ∀ j : Fin (N + 1), σ (y j) = (c_r.1 / lam.1) * y j := by
      intro j
      have hj := congrFun hlin j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hlam_ne : lam.1 ≠ 0 := lam.ne_zero
      rw [div_mul_eq_mul_div, eq_div_iff hlam_ne]
      linear_combination hj
    change σ (y i / y 0) = y i / y 0
    rw [map_div₀, hcoord_eq i, hcoord_eq 0]
    have hcr_ne : c_r.1 / lam.1 ≠ 0 := div_ne_zero c_r.ne_zero lam.ne_zero
    field_simp [hy0_ne, hcr_ne]
  let P_norm : Fin n → Fin (N + 1) → L := fun r =>
    if hr_in : ∃ k : Fin (N + 2), f₀ k = r then
      standardFrameVec L N hr_in.choose
    else
      fun i =>
        ⟨((A_E⁻¹ *ᵥ Q r) i) / ((A_E⁻¹ *ᵥ Q r) 0),
          hcoord_mem_L r (fun k hk => hr_in ⟨k, hk⟩) i⟩
  have hP_frame : ∀ k : Fin (N + 2), P_norm (f₀ k) = standardFrameVec L N k := by
    intro k
    have hex : ∃ k' : Fin (N + 2), f₀ k' = f₀ k := ⟨k, rfl⟩
    have hchoose : hex.choose = k := f₀.injective hex.choose_spec
    dsimp only [P_norm]
    rw [dite_eq_left hex, hchoose]
  have hP_proj_E :
      ∀ r : Fin n, ProjEquiv (Q r) (fun j => algebraMap L E ((Ψ *ᵥ P_norm r) j)) := by
    intro r
    have hmap_vec :
        (fun j => algebraMap L E ((Ψ *ᵥ P_norm r) j)) =
          A_tilde *ᵥ (fun j => algebraMap L E (P_norm r j)) := by
      rw [← hΨ_map]; ext j; simp [Matrix.mulVec, dotProduct]
    rw [hmap_vec]
    by_cases hr_in : ∃ k : Fin (N + 2), f₀ k = r
    · rcases hr_in with ⟨k, rfl⟩
      rw [hP_frame k]
      have hstd_map : (fun j => algebraMap L E (standardFrameVec L N k j)) =
          standardFrameVec E N k := by
        ext j
        unfold standardFrameVec
        split_ifs <;> simp [Pi.single_apply, apply_ite (algebraMap L E)]
      rw [hstd_map]
      dsimp only [A_tilde]
      rw [Matrix.smul_mulVec]
      exact (projEquiv_frameMatrix_mulVec_standardFrameVec hQ f₀ k).trans
        ⟨Units.mk0 (A_E row₀ 0)⁻¹ (inv_ne_zero hrow₀_ne), rfl⟩
    · have hr_not : ∀ k : Fin (N + 2), f₀ k ≠ r := fun k hk => hr_in ⟨k, hk⟩
      have hPr : (fun j => algebraMap L E (P_norm r j)) =
          ((A_E⁻¹ *ᵥ Q r) 0)⁻¹ • (A_E⁻¹ *ᵥ Q r) := by
        ext i
        dsimp only [P_norm]
        rw [dite_eq_right hr_in]
        simp [div_eq_inv_mul]
      rw [hPr]
      dsimp only [A_tilde]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hAE_unit, Matrix.one_mulVec]
      have hy0_eq := frameMatrix_inv_mulVec_coord_mul hQ f₀ hr_not 0
      have hy0_ne : (A_E⁻¹ *ᵥ Q r) 0 ≠ 0 := by
        intro h0
        change _ * _ * (A_E⁻¹ *ᵥ Q r) 0 = _ at hy0_eq
        rw [h0, mul_zero] at hy0_eq
        exact (hQ _).ne_zero hy0_eq.symm
      exact ⟨Units.mk0 ((A_E row₀ 0)⁻¹ * ((A_E⁻¹ *ᵥ Q r) 0)⁻¹)
        (mul_ne_zero (inv_ne_zero hrow₀_ne) (inv_ne_zero hy0_ne)), by
        ext j; simp [mul_assoc]⟩
  -- `P_norm` is in general linear position over `L`
  have hP_glp : FamilyInGeneralLinearPosition P_norm := by
    intro emb
    apply isUnit_iff_ne_zero.mpr
    intro hdet0
    have hΨ_col :
        tupleColMatrix (fun r => Ψ *ᵥ P_norm r) emb = Ψ * tupleColMatrix P_norm emb := by
      ext row col; simp [tupleColMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hdet_ΨP : (tupleColMatrix (fun r => Ψ *ᵥ P_norm r) emb).det = 0 := by
      rw [hΨ_col, Matrix.det_mul, hdet0, mul_zero]
    choose c_e hc_e using hP_proj_E
    have hmat_E :
        tupleColMatrix (fun r j => algebraMap L E ((Ψ *ᵥ P_norm r) j)) emb =
          tupleColMatrix Q emb * Matrix.diagonal (fun i => (c_e (emb i)).1) := by
      ext row col
      have h1 := congrFun (hc_e (emb col)) row
      simp only [tupleColMatrix, Matrix.of_apply, Matrix.mul_diagonal]
      rw [h1]
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    have hmap_det0 :
        (tupleColMatrix (fun r j => algebraMap L E ((Ψ *ᵥ P_norm r) j)) emb).det = 0 := by
      have hm : (algebraMap L E) (tupleColMatrix (fun r => Ψ *ᵥ P_norm r) emb).det = 0 := by
        rw [hdet_ΨP, map_zero]
      rwa [RingHom.map_det] at hm
    rw [hmat_E, Matrix.det_mul, Matrix.det_diagonal] at hmap_det0
    have hunit_rhs : IsUnit ((tupleColMatrix Q emb).det * ∏ i, (c_e (emb i)).1) :=
      IsUnit.mul (hQ emb) (isUnit_finset_prod Finset.univ _ fun i _ => (c_e (emb i)).isUnit)
    exact hunit_rhs.ne_zero hmap_det0
  -- `Gal(L / K)` equivariance via lifting to `Gal(E / K)`
  have hP_galL :
      ∀ σ : Gal(L/K), ∃ σ_E : Gal(E/K),
        IsGalois.normalAutEquivQuotient H (QuotientGroup.mk σ_E) = σ ∧
        ∀ r : Fin n,
          ProjEquiv (fun j => σ ((Ψ *ᵥ P_norm r) j))
            (Ψ *ᵥ P_norm (φ_perm σ_E r)) := by
    intro σ
    obtain ⟨q, hq⟩ := (IsGalois.normalAutEquivQuotient H).surjective σ
    obtain ⟨σ_E, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨σ_E, hq, fun r => ?_⟩
    have hσ_compat : ∀ x : L, algebraMap L E (σ x) = σ_E (algebraMap L E x) := by
      intro x
      rw [← hq]
      change ((AlgEquiv.restrictNormalHom L σ_E) x : E) = σ_E (x : E)
      exact AlgEquiv.restrictNormal_commutes σ_E L x
    -- Over `E`, `σ_E (Ψ *ᵥ P_norm r)` is `ProjEquiv` to `Ψ *ᵥ P_norm (φ_perm σ_E r)`
    have hE_eq :
        ProjEquiv (fun j => algebraMap L E (σ ((Ψ *ᵥ P_norm r) j)))
          (fun j => algebraMap L E ((Ψ *ᵥ P_norm (φ_perm σ_E r)) j)) := by
      have h1 : (fun j => algebraMap L E (σ ((Ψ *ᵥ P_norm r) j))) =
          fun j => σ_E (algebraMap L E ((Ψ *ᵥ P_norm r) j)) := by
        ext j; exact hσ_compat _
      rw [h1]
      have h2 := (projEquiv_map_ringHom σ_E.toRingHom (hP_proj_E r)).symm
      have h3 := galPermHom_spec hN hn1 hQ hgal σ_E r
      exact h2.trans (h3.trans (hP_proj_E (φ_perm σ_E r)))
    rcases hE_eq with ⟨c_E, hc_E⟩
    -- Since `Ψ *ᵥ P_norm r ≠ 0`, pick a nonzero coordinate of `σ (Ψ *ᵥ P_norm r)` in `L`
    have hv_ne : Ψ *ᵥ P_norm r ≠ 0 := by
      intro h0
      have hP0 : P_norm r = 0 := by
        have h1 := congrArg (Ψ⁻¹ *ᵥ ·) h0
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ_unit] using h1
      exact ne_zero_of_generalLinearPosition hn1 hP_glp r hP0
    have hex_j : ∃ j₀ : Fin (N + 1), (Ψ *ᵥ P_norm r) j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    have hσ_j₀ : σ ((Ψ *ᵥ P_norm r) j₀) ≠ 0 :=
      (map_ne_zero σ.toRingHom).mpr hj₀
    let w_vec := Ψ *ᵥ P_norm (φ_perm σ_E r)
    let c_L : L := w_vec j₀ / σ ((Ψ *ᵥ P_norm r) j₀)
    have hcL_map : algebraMap L E c_L = c_E.1 := by
      dsimp only [c_L]
      rw [map_div₀]
      have hj := congrFun hc_E j₀
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hmap_ne : algebraMap L E (σ ((Ψ *ᵥ P_norm r) j₀)) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hσ_j₀
      rw [hj, mul_div_cancel_right₀ _ hmap_ne]
    have hcL_ne : c_L ≠ 0 := by
      intro h0
      have hm : algebraMap L E c_L = 0 := by rw [h0, map_zero]
      rw [hcL_map] at hm
      exact c_E.ne_zero hm
    refine ⟨Units.mk0 c_L hcL_ne, ?_⟩
    ext j
    have hj := congrFun hc_E j
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    change algebraMap L E ((Ψ *ᵥ P_norm (φ_perm σ_E r)) j) =
      algebraMap L E c_L * algebraMap L E (σ ((Ψ *ᵥ P_norm r) j))
    rw [hcL_map, ← hj]
  -- 4. Polynomial Weil height bound on `P_norm r i` for all `r, i`
  refine ⟨hdeg_KL, hdiscr_L, Ψ, P_norm, hΨ_unit, hP_glp, hP_frame, hP_proj_E, hP_galL, ?_⟩
  intro r i
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  have hrhs_ge1 :
      1 ≤ D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  -- Trivial coordinates `{0, 1}` have `absoluteLogHeight = 0`
  by_cases h01 : P_norm r i = 0 ∨ P_norm r i = 1
  · rcases h01 with h0 | h1
    · rw [h0, absoluteLogHeight_zero]
      positivity
    · rw [h1, absoluteLogHeight_one]
      positivity
  · push Not at h01
    rcases h01 with ⟨hu0_L, hu1_L⟩
    -- Non-`{0, 1}` coordinate forces `r ∉ range f₀` and `i ≠ 0`
    have hr_not_in : ¬ (∃ k : Fin (N + 2), f₀ k = r) := by
      rintro ⟨k, rfl⟩
      rw [hP_frame k] at hu0_L hu1_L
      unfold standardFrameVec at hu0_L hu1_L
      split_ifs at hu0_L hu1_L with hk
      · by_cases hi_eq : i = ⟨k.val, hk⟩
        · subst hi_eq; simp at hu1_L
        · simp [hi_eq] at hu0_L
      · exact hu1_L rfl
    have hr_not : ∀ k : Fin (N + 2), f₀ k ≠ r := fun k hk => hr_not_in ⟨k, hk⟩
    have hi_ne0 : i ≠ 0 := by
      intro hi0
      subst hi0
      have hy0_eq := frameMatrix_inv_mulVec_coord_mul hQ f₀ hr_not 0
      have hy0_ne : (A_E⁻¹ *ᵥ Q r) 0 ≠ 0 := by
        intro h0
        change _ * _ * (A_E⁻¹ *ᵥ Q r) 0 = _ at hy0_eq
        rw [h0, mul_zero] at hy0_eq
        exact (hQ _).ne_zero hy0_eq.symm
      have hP1 : P_norm r 0 = 1 := by
        apply (algebraMap L E).injective
        rw [map_one]
        dsimp only [P_norm]
        rw [dite_eq_right hr_not_in]
        exact div_self hy0_ne
      exact hu1_L hP1
    -- `P_norm r i` and `1 - P_norm r i` are `liftFinitePlaceSet L S`-units in `L`
    have hmap_u :
        algebraMap L E (P_norm r i) = ((A_E⁻¹ *ᵥ Q r) i) / ((A_E⁻¹ *ᵥ Q r) 0) := by
      dsimp only [P_norm]
      rw [dite_eq_right hr_not_in]
      rfl
    obtain ⟨_, _, hu_E, h1u_E⟩ := isSUnit_crossRatio_at_good_places hn hQ hgood hr_not hi_ne0
    change IsSUnit _ (((A_E⁻¹ *ᵥ Q r) i) / ((A_E⁻¹ *ᵥ Q r) 0)) at hu_E
    change IsSUnit _ (1 - (((A_E⁻¹ *ᵥ Q r) i) / ((A_E⁻¹ *ᵥ Q r) 0))) at h1u_E
    rw [← hmap_u] at hu_E h1u_E
    have hmap_1u : algebraMap L E (1 - P_norm r i) = 1 - algebraMap L E (P_norm r i) := by
      rw [map_sub, map_one]
    rw [← hmap_1u] at h1u_E
    have hu_L : IsSUnit (liftFinitePlaceSet L S) (P_norm r i) :=
      isSUnit_of_baseChange S hu_E
    have h1u_L : IsSUnit (liftFinitePlaceSet L S) (1 - P_norm r i) :=
      isSUnit_of_baseChange S h1u_E
    -- Radical bound in `L`: `logarithmicRadical (P_norm r i) ≤ log N_S`
    have hrad_L : logarithmicRadical (P_norm r i) ≤ Real.log N_S := by
      have h1 : logarithmicRadical (P_norm r i) ≤
          siegelLogConductor (liftFinitePlaceSet L S) :=
        logarithmicRadical_le_siegelLogConductor hu0_L hu1_L hu_L h1u_L
      have h2 : siegelLogConductor (liftFinitePlaceSet L S) ≤
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S :=
        siegelLogConductor_liftFinitePlaceSet_le L S
      have h3 : (Module.finrank ℚ K : ℝ) * siegelLogConductor S = Real.log N_S := by
        unfold siegelLogConductor
        have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
        rw [mul_div_cancel₀ _ hnK_pos.ne']
        dsimp only [N_S]
        rw [Real.log_prod fun v _ => by
          have hv : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
          linarith]
      linarith
    -- Apply `explicit_linear_discriminant_uniform_abc_eps_subexponential` to `L`
    have hdeg_QL : Module.finrank ℚ L ≤ n.factorial * d_max := by
      rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
      exact Nat.mul_le_mul hdeg_KL hdeg_K
    have habc_u :
        (Module.finrank ℚ L : ℝ) * absoluteLogHeight (P_norm r i) ≤
          C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical (P_norm r i)) :=
      explicit_linear_discriminant_uniform_abc_eps_subexponential
        (n.factorial * d_max) hε₁_pos hε₂_pos hdeg_QL hu0_L hu1_L
    have hnL_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
      Nat.one_le_cast.mpr (finrank_rat_pos L)
    have h_u_le :
        absoluteLogHeight (P_norm r i) ≤
          C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical (P_norm r i)) := by
      have hmul : 1 * absoluteLogHeight (P_norm r i) ≤
          (Module.finrank ℚ L : ℝ) * absoluteLogHeight (P_norm r i) :=
        mul_le_mul_of_nonneg_right hnL_ge1 (absoluteLogHeight_nonneg _)
      linarith
    -- Substitute Serre's discriminant bound on `|discr L|` and `rad ≤ log N_S`
    let m : ℕ := Module.finrank K L
    have hm_pos : 1 ≤ m := Module.finrank_pos
    have hm_le : m ≤ n.factorial := hdeg_KL
    have hnL_le_max : Module.finrank ℚ L ≤ n.factorial * max d_max 1 := by
      calc
        Module.finrank ℚ L ≤ n.factorial * d_max := hdeg_QL
        _ ≤ n.factorial * max d_max 1 := Nat.mul_le_mul_left _ (le_max_left _ _)
    have hpref_le :
        (m : ℝ) ^ (m * (Module.finrank ℚ L) ^ 2) ≤
          (n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2) := by
      calc
        (m : ℝ) ^ (m * (Module.finrank ℚ L) ^ 2)
          ≤ (n.factorial : ℝ) ^ (m * (Module.finrank ℚ L) ^ 2) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le) _
        _ ≤ (n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2) :=
            pow_le_pow_right₀ (by exact_mod_cast hnfac_pos)
              (Nat.mul_le_mul hm_le (Nat.pow_le_pow_left hnL_le_max 2))
    have hDL_upper :
        |(NumberField.discr L : ℝ)| ≤
          ((n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2)) *
            D_K ^ n.factorial * N_S ^ (n.factorial - 1) := by
      calc
        |(NumberField.discr L : ℝ)|
          ≤ (m : ℝ) ^ (m * (Module.finrank ℚ L) ^ 2) * D_K ^ m * N_S ^ (m - 1) := hdiscr_L
        _ ≤ ((n.factorial : ℝ) ^ (n.factorial * (n.factorial * max d_max 1) ^ 2)) *
              D_K ^ n.factorial * N_S ^ (n.factorial - 1) := by
            have h1 : D_K ^ m ≤ D_K ^ n.factorial := pow_le_pow_right₀ hDK_ge1 hm_le
            have h2 : N_S ^ (m - 1) ≤ N_S ^ (n.factorial - 1) :=
              pow_le_pow_right₀ hNS_ge1 (Nat.sub_le_sub_right hm_le 1)
            have hp1 : 0 ≤ (m : ℝ) ^ (m * (Module.finrank ℚ L) ^ 2) := by positivity
            have hp2 : 0 ≤ D_K ^ m := by positivity
            have hp3 : 0 ≤ N_S ^ (m - 1) := by positivity
            exact mul_le_mul (mul_le_mul hpref_le h1 hp2 (by positivity)) h2 hp3 (by positivity)
    have hDL_rpow :
        |(NumberField.discr L : ℝ)| ^ (1 + ε₁) ≤
          P_serre * D_K ^ ((n.factorial : ℝ) + ε) *
            N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε / 2) := by
      have hDL_nn : 0 ≤ |(NumberField.discr L : ℝ)| := abs_nonneg _
      have h1 := Real.rpow_le_rpow hDL_nn hDL_upper (by positivity : 0 ≤ 1 + ε₁)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast D_K, ← Real.rpow_mul hDK_pos.le,
        ← Real.rpow_natCast N_S, ← Real.rpow_mul hNS_pos.le] at h1
      have hexp_DK : (n.factorial : ℝ) * (1 + ε₁) ≤ (n.factorial : ℝ) + ε := by
        dsimp only [ε₁]
        have hnf_ne : (n.factorial : ℝ) ≠ 0 := by positivity
        have hcalc : (n.factorial : ℝ) * (1 + ε / (2 * (n.factorial : ℝ))) =
            (n.factorial : ℝ) + ε / 2 := by
          field_simp [hnf_ne]
        linarith
      have hexp_NS :
          ((n.factorial - 1 : ℕ) : ℝ) * (1 + ε₁) ≤ ((n.factorial - 1 : ℕ) : ℝ) + ε / 2 := by
        dsimp only [ε₁]
        have hle_nf : ((n.factorial - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.sub_le n.factorial 1
        have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
        have hfrac : ((n.factorial - 1 : ℕ) : ℝ) * (ε / (2 * (n.factorial : ℝ))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      calc
        |(NumberField.discr L : ℝ)| ^ (1 + ε₁)
          ≤ P_serre * D_K ^ ((n.factorial : ℝ) * (1 + ε₁)) *
              N_S ^ (((n.factorial - 1 : ℕ) : ℝ) * (1 + ε₁)) := h1
        _ ≤ P_serre * D_K ^ ((n.factorial : ℝ) + ε) *
              N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε / 2) := by
            have hd1 := Real.rpow_le_rpow_of_exponent_le hDK_ge1 hexp_DK
            have hd2 := Real.rpow_le_rpow_of_exponent_le hNS_ge1 hexp_NS
            exact mul_le_mul (mul_le_mul_of_nonneg_left hd1 hP_serre_pos.le) hd2
              (by positivity) (by positivity)
    have hexp_rad :
        Real.exp (ε₂ * logarithmicRadical (P_norm r i)) ≤ N_S ^ (ε / 2) := by
      have h1 : ε₂ * logarithmicRadical (P_norm r i) ≤ (ε / 2) * Real.log N_S :=
        mul_le_mul_of_nonneg_left hrad_L hε₂_pos.le
      calc
        Real.exp (ε₂ * logarithmicRadical (P_norm r i))
          ≤ Real.exp ((ε / 2) * Real.log N_S) := Real.exp_le_exp.mpr h1
        _ = N_S ^ (ε / 2) := by
            rw [Real.rpow_def_of_pos hNS_pos, mul_comm]
    calc
      absoluteLogHeight (P_norm r i)
        ≤ C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε₁) *
            Real.exp (ε₂ * logarithmicRadical (P_norm r i)) := h_u_le
      _ ≤ C_abc *
            (P_serre * D_K ^ ((n.factorial : ℝ) + ε) *
              N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε / 2)) *
            N_S ^ (ε / 2) := by
          have hm1 := mul_le_mul_of_nonneg_left hDL_rpow hC_abc_pos.le
          exact mul_le_mul hm1 hexp_rad (Real.exp_nonneg _) (by positivity)
      _ = (C_abc * P_serre) * D_K ^ ((n.factorial : ℝ) + ε) *
            (N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε / 2) * N_S ^ (ε / 2)) := by ring
      _ = (C_abc * P_serre) * D_K ^ ((n.factorial : ℝ) + ε) *
            N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
          rw [← Real.rpow_add hNS_pos]
          ring_nf
      _ ≤ C_frame * D_K ^ ((n.factorial : ℝ) + ε) *
            N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
          rw [hC_frame_def]
          nlinarith [hrhs_ge1]

/-! ## Section 3: Small-Height Primitive Elements, Effective `GL_{N+1}` Hilbert 90 & Minkowski Scaling -/

/-- **Small-Height Primitive Element in a Galois Number Field Extension**:
For any finite Galois extension `L / K` of number fields, there exists an algebraic integer
`θ : 𝓞 L` that is separated by every non-identity `σ : L ≃ₐ[K] L` (`σ ≠ 1 → σ (θ : L) ≠ (θ : L)`)
and satisfies
`absoluteLogHeight (θ : L) ≤ Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) * 6 ^ Module.finrank ℚ L * Real.sqrt |(NumberField.discr L : ℝ)| + 4)`. -/
theorem exists_small_height_primitive_element
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] :
    ∃ θ : 𝓞 L,
      (∀ σ : L ≃ₐ[K] L, σ ≠ 1 → σ (θ : L) ≠ (θ : L)) ∧
      (∀ τ : L ≃ₐ[K] L, absoluteLogHeight (τ (θ : L)) ≤
        Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
          (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4)) := by
  let n_L : ℕ := Module.finrank ℚ L
  have hnL_pos : 0 < n_L := finrank_rat_pos L
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr L : ℝ)| :=
    Real.one_le_sqrt.mpr hdiscr_ge1
  let B_arch : ℝ :=
    4 * ((n_L : ℝ) + 2) * (6 : ℝ) ^ n_L * Real.sqrt |(NumberField.discr L : ℝ)| + 4
  have hB1 : 1 ≤ B_arch := by
    dsimp only [B_arch]
    have h0 : 0 ≤ 4 * ((n_L : ℝ) + 2) * (6 : ℝ) ^ n_L * Real.sqrt |(NumberField.discr L : ℝ)| := by
      positivity
    linarith
  let k : ℕ := n_L / 2
  let M : ℕ := n_L * Nat.ceil (2 * B_arch + 1) ^ k + 1
  have hM1 : 1 ≤ M := by omega
  have h2B_pos : 0 < 2 * B_arch + 1 := by linarith
  have hceil_lt : (Nat.ceil (2 * B_arch + 1) : ℝ) < 2 * B_arch + 2 := by
    linarith [Nat.ceil_lt_add_one h2B_pos.le]
  have h2B2_le : 2 * B_arch + 2 ≤ 3 * B_arch := by
    dsimp only [B_arch]
    have h0 : 0 ≤ 4 * ((n_L : ℝ) + 2) * (6 : ℝ) ^ n_L * Real.sqrt |(NumberField.discr L : ℝ)| := by
      positivity
    linarith
  have hk_le : k ≤ n_L := Nat.div_le_self n_L 2
  have hM_bound :
      ((M + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr L : ℝ)| <
        (B_arch / 2) ^ n_L := by
    have hM_le : ((M + 1 : ℕ) : ℝ) ≤ ((n_L : ℝ) + 2) * (3 * B_arch) ^ k := by
      have hceil_pow : (Nat.ceil (2 * B_arch + 1) : ℝ) ^ k ≤ (3 * B_arch) ^ k :=
        pow_le_pow_left₀ (by positivity) (hceil_lt.le.trans h2B2_le) k
      have h1pow : (1 : ℝ) ≤ (3 * B_arch) ^ k :=
        one_le_pow₀ (by linarith [hB1])
      dsimp only [M]
      push_cast
      nlinarith
    have h3B : 3 * B_arch = 6 * (B_arch / 2) := by ring
    have hpow_split : (B_arch / 2) ^ n_L = (B_arch / 2) ^ (n_L - k) * (B_arch / 2) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hhalf_gt : ((n_L : ℝ) + 2) * (6 : ℝ) ^ k * Real.sqrt |(NumberField.discr L : ℝ)| <
        B_arch / 2 := by
      have h6k_le : (6 : ℝ) ^ k ≤ (6 : ℝ) ^ n_L :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have h1 : ((n_L : ℝ) + 2) * (6 : ℝ) ^ k * Real.sqrt |(NumberField.discr L : ℝ)| ≤
          ((n_L : ℝ) + 2) * (6 : ℝ) ^ n_L * Real.sqrt |(NumberField.discr L : ℝ)| := by
        gcongr
      dsimp only [B_arch]
      linarith
    have hhalf_ge1 : 1 ≤ B_arch / 2 := by linarith [hB1]
    have hnk_pos : 1 ≤ n_L - k := by omega
    have hnk_le : B_arch / 2 ≤ (B_arch / 2) ^ (n_L - k) :=
      le_self_pow₀ hhalf_ge1 (Nat.ne_of_gt hnk_pos)
    calc
      ((M + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr L : ℝ)|
        ≤ (((n_L : ℝ) + 2) * (6 * (B_arch / 2)) ^ k) * Real.sqrt |(NumberField.discr L : ℝ)| := by
          rw [← h3B]
          exact mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _)
      _ = (((n_L : ℝ) + 2) * (6 : ℝ) ^ k * Real.sqrt |(NumberField.discr L : ℝ)|) *
            (B_arch / 2) ^ k := by rw [mul_pow]; ring
      _ < (B_arch / 2) * (B_arch / 2) ^ k := by
          exact mul_lt_mul_of_pos_right hhalf_gt (pow_pos (by linarith [hB1]) k)
      _ ≤ (B_arch / 2) ^ (n_L - k) * (B_arch / 2) ^ k := by
          exact mul_le_mul_of_nonneg_right hnk_le (by positivity)
      _ = (B_arch / 2) ^ n_L := hpow_split.symm
  obtain ⟨B_shell, hB_card, _, hB_arch⟩ :=
    exists_blichfeldt_integer_shell (K := L) hM1 hB1 hM_bound
  -- For each `σ ≠ 1`, bound `|(B_shell.filter (fun α => σ (α : L) = (α : L)))|` by `(2*B_arch + 1)^k`.
  have hfixed_card :
      ∀ σ : L ≃ₐ[K] L, σ ≠ 1 →
        (B_shell.filter fun α : 𝓞 L => σ (α : L) = (α : L)).card ≤
          Nat.ceil (2 * B_arch + 1) ^ k := by
    intro σ hσ
    let F := IntermediateField.fixedField (Subgroup.zpowers σ)
    let _ : IsScalarTower ℚ F L := ⟨fun q a x => by
      simp [Algebra.smul_def, mul_assoc]⟩
    have hF_fin : FiniteDimensional ℚ F :=
      Module.Finite.of_injective (F.val.toLinearMap.restrictScalars ℚ) F.val.injective
    let _ : NumberField F := NumberField.mk
    have hF_dim_le : Module.finrank ℚ F ≤ k := by
      have hcard_z : 2 ≤ Nat.card (Subgroup.zpowers σ) := by
        have h1lt : 1 < Nat.card (Subgroup.zpowers σ) := by
          rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
          refine ⟨⟨σ, Subgroup.mem_zpowers σ⟩, ⟨1, Subgroup.one_mem _⟩, ?_⟩
          intro h
          exact hσ (congrArg Subtype.val h)
        omega
      have hLF : 2 ≤ Module.finrank F L := by
        have hfin : Module.finrank F L = Nat.card (Subgroup.zpowers σ) :=
          IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σ)
        omega
      have hmul : Module.finrank ℚ F * Module.finrank F L = n_L :=
        Module.finrank_mul_finrank ℚ F L
      have h2d : 2 * Module.finrank ℚ F ≤ n_L := by nlinarith
      omega
    let S_σ := B_shell.filter fun α : 𝓞 L => σ (α : L) = (α : L)
    have hmem_F : ∀ α ∈ S_σ, (α : L) ∈ F := by
      intro α hα
      have hfix : σ (α : L) = (α : L) := (Finset.mem_filter.mp hα).2
      rw [IntermediateField.mem_fixedField_iff]
      intro τ hτ
      rw [Subgroup.mem_zpowers_iff] at hτ
      rcases hτ with ⟨m, rfl⟩
      have hz : ∀ m : ℤ, (σ ^ m) (α : L) = (α : L) := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix, ih]
        | pred m ih =>
            rw [zpow_sub, zpow_one, AlgEquiv.mul_apply]
            have hinv : σ⁻¹ (α : L) = (α : L) := by
              apply σ.injective; simp [hfix]
            rw [hinv, ih]
      exact hz m
    let embedF : {α : 𝓞 L // α ∈ S_σ} → F := fun α => ⟨(α.1 : L), hmem_F α.1 α.2⟩
    have hembedF_inj : Function.Injective embedF := by
      intro α₁ α₂ heq
      exact Subtype.ext (Subtype.ext (congrArg (fun x : F => (x : L)) heq))
    have harch_F : ∀ (α : {α : 𝓞 L // α ∈ S_σ}) (u : InfinitePlace F),
        u (embedF α) ≤ B_arch := by
      intro α u
      let φ : F →+* ℂ := u.embedding
      let _ : Algebra F ℂ := φ.toAlgebra
      let ψ : L →ₐ[F] ℂ := IsAlgClosed.lift (R := F) (S := L) (M := ℂ)
      let w : InfinitePlace L := InfinitePlace.mk ψ.toRingHom
      have hu_eq : u (embedF α) = w (α.1 : L) := by
        rw [← InfinitePlace.norm_embedding_eq u (embedF α), InfinitePlace.apply]
        congr 1
        exact (ψ.commutes (embedF α)).symm
      rw [hu_eq]
      exact (hB_arch α.1 (Finset.mem_filter.mp α.2).1 w).2
    have hsep_F : ∀ (α β : {α : 𝓞 L // α ∈ S_σ}), α ≠ β →
        ∃ u : InfinitePlace F, 1 ≤ u (embedF α - embedF β) := by
      intro α β hne
      have hdiff_ne : embedF α - embedF β ≠ 0 :=
        sub_ne_zero.mpr (hembedF_inj.ne hne)
      have hdiff_int : IsIntegral ℤ (embedF α - embedF β) := by
        have hintL : IsIntegral ℤ (algebraMap (𝓞 L) L (α.1 - β.1)) := (α.1 - β.1).2
        have hmap : algebraMap F L (embedF α - embedF β) = algebraMap (𝓞 L) L (α.1 - β.1) := rfl
        rw [← hmap] at hintL
        exact isIntegral_algebraMap_iff.mp hintL
      let d_int : 𝓞 F := ⟨embedF α - embedF β, hdiff_int⟩
      have hd_ne : d_int ≠ 0 := by
        intro h0; exact hdiff_ne (congrArg Subtype.val h0)
      have hprod_ge1 : (1 : ℝ) ≤ ∏ u : InfinitePlace F, u (embedF α - embedF β) ^ u.mult := by
        have hpf := NumberField.prod_abs_eq_one hdiff_ne
        have hsupp : (fun v : FinitePlace F => v (embedF α - embedF β)).mulSupport ⊆
            (sUnitSupport (embedF α - embedF β) hdiff_ne : Set (FinitePlace F)) := by
          intro v hv
          exact Finset.mem_coe.mpr ((mem_sUnitSupport_iff hdiff_ne v).mpr hv)
        have hfin_pos : 0 < ∏ᶠ v : FinitePlace F, v (embedF α - embedF β) := by
          rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
          exact Finset.prod_pos fun v _ => FinitePlace.pos_iff.mpr hdiff_ne
        have hfin_le1 : ∏ᶠ v : FinitePlace F, v (embedF α - embedF β) ≤ 1 := by
          rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
          refine Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) fun v _ => ?_
          change v (d_int : F) ≤ 1
          rw [← heightOne_valuation_le_one_iff_finitePlace_le_one v (d_int : F),
            v.maximalIdeal.valuation_of_algebraMap]
          exact v.maximalIdeal.intValuation_le_one d_int
        have hinf_pos : 0 < ∏ u : InfinitePlace F, u (embedF α - embedF β) ^ u.mult :=
          Finset.prod_pos fun u _ => pow_pos (InfinitePlace.pos_iff.mpr hdiff_ne) _
        nlinarith [hpf, hfin_pos, hfin_le1, hinf_pos]
      by_contra hlt
      push Not at hlt
      have hu_ne : (Finset.univ : Finset (InfinitePlace F)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsum : (∑ u : InfinitePlace F, u.mult) = Module.finrank ℚ F :=
          InfinitePlace.sum_mult_eq
        rw [hemp, Finset.sum_empty] at hsum
        exact (finrank_rat_pos F).ne' hsum.symm
      obtain ⟨u₀, _⟩ := hu_ne
      have hu₀_lt : u₀ (embedF α - embedF β) ^ u₀.mult < 1 :=
        pow_lt_one₀ (apply_nonneg u₀ _) (hlt u₀) (InfinitePlace.mult_pos (w := u₀)).ne'
      have hprod_strict :
          ∏ u : InfinitePlace F, u (embedF α - embedF β) ^ u.mult < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
        have hrest_le :
            ∏ u ∈ Finset.univ.erase u₀, u (embedF α - embedF β) ^ u.mult ≤ 1 :=
          Finset.prod_le_one₀ (fun u _ => pow_nonneg (apply_nonneg u _) _)
            fun u _ => pow_le_one₀ (apply_nonneg u _) (hlt u).le
        have hrest_pos :
            0 < ∏ u ∈ Finset.univ.erase u₀, u (embedF α - embedF β) ^ u.mult :=
          Finset.prod_pos fun u _ => pow_pos (InfinitePlace.pos_iff.mpr hdiff_ne) _
        nlinarith [hu₀_lt, hrest_le, hrest_pos]
      linarith
    -- Volume comparison in `mixedEmbedding.mixedSpace F` with radius `1/2` vs `B_arch + 1/2`
    let r_half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let r_big : ℝ≥0 := ⟨B_arch + 1 / 2, by positivity⟩
    let B_half : Set (mixedEmbedding.mixedSpace F) :=
      mixedEmbedding.convexBodyLT F (fun _ => r_half)
    let B_big : Set (mixedEmbedding.mixedSpace F) :=
      mixedEmbedding.convexBodyLT F (fun _ => r_big)
    have hBhalf_meas : MeasurableSet B_half :=
      (IsOpen.prod (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)
        (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)).measurableSet
    let tileF : {α : 𝓞 L // α ∈ S_σ} → Set (mixedEmbedding.mixedSpace F) :=
      fun α => (fun z => -mixedEmbedding F (embedF α) + z) ⁻¹' B_half
    have htile_meas : ∀ α, MeasurableSet (tileF α) :=
      fun α => (measurable_const_add (-mixedEmbedding F (embedF α))) hBhalf_meas
    have htile_vol : ∀ α, volume (tileF α) = volume B_half :=
      fun α => measure_preimage_add volume _ B_half
    have htile_sub : ∀ α, tileF α ⊆ B_big := by
      intro α z hz
      have hnorm_half : ∀ u : InfinitePlace F,
          mixedEmbedding.normAtPlace u (-mixedEmbedding F (embedF α) + z) < 1 / 2 := by
        intro u
        by_cases hreal : u.IsReal
        · have h1 := hz.1 ⟨u, hreal⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isReal hreal]
        · have hcomp : u.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hreal
          have h1 := hz.2 ⟨u, hcomp⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isComplex hcomp]
      have hnorm_big : ∀ u : InfinitePlace F,
          mixedEmbedding.normAtPlace u z < B_arch + 1 / 2 := by
        intro u
        have hsplit : z = mixedEmbedding F (embedF α) + (-mixedEmbedding F (embedF α) + z) := by
          abel
        calc
          mixedEmbedding.normAtPlace u z
            ≤ mixedEmbedding.normAtPlace u (mixedEmbedding F (embedF α)) +
                mixedEmbedding.normAtPlace u (-mixedEmbedding F (embedF α) + z) := by
              conv_lhs => rw [hsplit]
              exact mixedEmbedding.normAtPlace_add_le u _ _
          _ = u (embedF α) + mixedEmbedding.normAtPlace u (-mixedEmbedding F (embedF α) + z) := by
              rw [mixedEmbedding.normAtPlace_apply]
          _ < B_arch + 1 / 2 := by
              linarith [harch_F α u, hnorm_half u]
      refine ⟨fun ⟨u, hu⟩ _ => ?_, fun ⟨u, hu⟩ _ => ?_⟩
      · rw [Metric.mem_ball, dist_zero_right,
          ← mixedEmbedding.normAtPlace_apply_of_isReal hu]
        exact hnorm_big u
      · rw [Metric.mem_ball, dist_zero_right,
          ← mixedEmbedding.normAtPlace_apply_of_isComplex hu]
        exact hnorm_big u
    have htile_disj : Pairwise (fun α β => Disjoint (tileF α) (tileF β)) := by
      intro α β hne
      rw [Set.disjoint_left]
      intro z hzα hzβ
      obtain ⟨u₀, hu₀⟩ := hsep_F α β hne
      have hnorm_half : ∀ (γ : {α : 𝓞 L // α ∈ S_σ}) (hz : z ∈ tileF γ),
          mixedEmbedding.normAtPlace u₀ (-mixedEmbedding F (embedF γ) + z) < 1 / 2 := by
        intro γ hz
        by_cases hreal : u₀.IsReal
        · have h1 := hz.1 ⟨u₀, hreal⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isReal hreal]
        · have hcomp : u₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hreal
          have h1 := hz.2 ⟨u₀, hcomp⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isComplex hcomp]
      have hdiff_vec :
          mixedEmbedding F (embedF α - embedF β) =
            (-mixedEmbedding F (embedF β) + z) + -(-mixedEmbedding F (embedF α) + z) := by
        rw [map_sub]; abel
      have hlt1 : u₀ (embedF α - embedF β) < 1 := by
        rw [← mixedEmbedding.normAtPlace_apply u₀ (embedF α - embedF β), hdiff_vec]
        calc
          mixedEmbedding.normAtPlace u₀
              ((-mixedEmbedding F (embedF β) + z) + -(-mixedEmbedding F (embedF α) + z))
            ≤ mixedEmbedding.normAtPlace u₀ (-mixedEmbedding F (embedF β) + z) +
                mixedEmbedding.normAtPlace u₀ (-(-mixedEmbedding F (embedF α) + z)) :=
              mixedEmbedding.normAtPlace_add_le u₀ _ _
          _ = mixedEmbedding.normAtPlace u₀ (-mixedEmbedding F (embedF β) + z) +
                mixedEmbedding.normAtPlace u₀ (-mixedEmbedding F (embedF α) + z) := by
              rw [mixedEmbedding.normAtPlace_neg]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hnorm_half β hzβ) (hnorm_half α hzα)
          _ = 1 := by norm_num
      linarith
    have hvol_ineq :
        (S_σ.card : ℝ≥0∞) * volume B_half ≤ volume B_big := by
      have hunion_sub : (⋃ α : {α : 𝓞 L // α ∈ S_σ}, tileF α) ⊆ B_big :=
        Set.iUnion_subset htile_sub
      have hvol_union :
          volume (⋃ α : {α : 𝓞 L // α ∈ S_σ}, tileF α) =
            ∑ α : {α : 𝓞 L // α ∈ S_σ}, volume (tileF α) := by
        rw [measure_iUnion htile_disj htile_meas, tsum_fintype]
      have hsum_eq :
          (∑ _α : {α : 𝓞 L // α ∈ S_σ}, volume B_half) = (S_σ.card : ℝ≥0∞) * volume B_half := by
        simp
      calc
        (S_σ.card : ℝ≥0∞) * volume B_half
          = ∑ α : {α : 𝓞 L // α ∈ S_σ}, volume (tileF α) := by
              rw [← hsum_eq]
              exact Finset.sum_congr rfl fun α _ => (htile_vol α).symm
        _ = volume (⋃ α : {α : 𝓞 L // α ∈ S_σ}, tileF α) := hvol_union.symm
        _ ≤ volume B_big := measure_mono hunion_sub
    dsimp only [B_half, B_big] at hvol_ineq
    rw [mixedEmbedding.convexBodyLT_volume, mixedEmbedding.convexBodyLT_volume] at hvol_ineq
    have hfac_pos : (0 : ℝ≥0∞) < ↑(mixedEmbedding.convexBodyLTFactor F) := by
      exact_mod_cast (zero_lt_one.trans_le (mixedEmbedding.one_le_convexBodyLTFactor F))
    have hfac_ne_top : (↑(mixedEmbedding.convexBodyLTFactor F) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hprod_half :
        ((∏ u : InfinitePlace F, r_half ^ u.mult : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℚ F) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_prod]
      simp only [NNReal.coe_pow]
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      rfl
    have hprod_big :
        ((∏ u : InfinitePlace F, r_big ^ u.mult : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((B_arch + 1 / 2) ^ Module.finrank ℚ F) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_prod]
      simp only [NNReal.coe_pow]
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      rfl
    rw [hprod_half, hprod_big] at hvol_ineq
    have hvol_real :
        (S_σ.card : ℝ) * (1 / 2 : ℝ) ^ Module.finrank ℚ F ≤
          (B_arch + 1 / 2) ^ Module.finrank ℚ F := by
      have h1 :
          ENNReal.ofReal ((S_σ.card : ℝ) * (1 / 2 : ℝ) ^ Module.finrank ℚ F) ≤
            ENNReal.ofReal ((B_arch + 1 / 2) ^ Module.finrank ℚ F) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        have hmul :
            ↑(mixedEmbedding.convexBodyLTFactor F) *
                ((S_σ.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℚ F)) ≤
              ↑(mixedEmbedding.convexBodyLTFactor F) *
                ENNReal.ofReal ((B_arch + 1 / 2) ^ Module.finrank ℚ F) := by
          calc
            ↑(mixedEmbedding.convexBodyLTFactor F) *
                ((S_σ.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℚ F))
              = (S_σ.card : ℝ≥0∞) *
                  (↑(mixedEmbedding.convexBodyLTFactor F) *
                    ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℚ F)) := by ring
            _ ≤ ↑(mixedEmbedding.convexBodyLTFactor F) *
                  ENNReal.ofReal ((B_arch + 1 / 2) ^ Module.finrank ℚ F) := hvol_ineq
        exact (ENNReal.mul_le_mul_iff_right hfac_pos.ne' hfac_ne_top).mp hmul
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hpow_le : (S_σ.card : ℝ) ≤ (2 * B_arch + 1) ^ Module.finrank ℚ F := by
      have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ Module.finrank ℚ F := by positivity
      have hmul :
          (2 * B_arch + 1) ^ Module.finrank ℚ F * (1 / 2 : ℝ) ^ Module.finrank ℚ F =
            (B_arch + 1 / 2) ^ Module.finrank ℚ F := by
        rw [← mul_pow]; congr 1; ring
      nlinarith [hvol_real, hhalf_pos, hmul]
    have hnat_le : S_σ.card ≤ Nat.ceil (2 * B_arch + 1) ^ k := by
      have h1 : (S_σ.card : ℝ) ≤ (Nat.ceil (2 * B_arch + 1) : ℝ) ^ k := by
        calc
          (S_σ.card : ℝ) ≤ (2 * B_arch + 1) ^ Module.finrank ℚ F := hpow_le
          _ ≤ (Nat.ceil (2 * B_arch + 1) : ℝ) ^ Module.finrank ℚ F :=
              pow_le_pow_left₀ h2B_pos.le (Nat.le_ceil _) _
          _ ≤ (Nat.ceil (2 * B_arch + 1) : ℝ) ^ k :=
              pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_ceil_iff.mpr (by linarith [hB1])))
                hF_dim_le
      exact_mod_cast h1
    exact hnat_le
  -- Sum over all `σ ≠ 1` in `L ≃ₐ[K] L`: at most `n_L - 1` automorphisms, each fixing `≤ ceil(...)^k`
  let Bad := (Finset.univ.erase (1 : L ≃ₐ[K] L)).biUnion
    fun σ => B_shell.filter fun α : 𝓞 L => σ (α : L) = (α : L)
  have hBad_card : Bad.card < B_shell.card := by
    have hgal_le : Fintype.card (L ≃ₐ[K] L) ≤ n_L := by
      have h1 := IsGalois.card_aut_eq_finrank K L
      rw [Nat.card_eq_fintype_card] at h1
      have h2 := Module.finrank_mul_finrank ℚ K L
      have h3 : 1 ≤ Module.finrank ℚ K := finrank_rat_pos K
      nlinarith
    have herase_le : (Finset.univ.erase (1 : L ≃ₐ[K] L)).card ≤ n_L - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    have hsum_le :
        Bad.card ≤ (Finset.univ.erase (1 : L ≃ₐ[K] L)).card * Nat.ceil (2 * B_arch + 1) ^ k := by
      calc
        Bad.card
          ≤ ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L),
              (B_shell.filter fun α : 𝓞 L => σ (α : L) = (α : L)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), Nat.ceil (2 * B_arch + 1) ^ k :=
            Finset.sum_le_sum fun σ hσ => hfixed_card σ (Finset.mem_erase.mp hσ).1
        _ = (Finset.univ.erase (1 : L ≃ₐ[K] L)).card * Nat.ceil (2 * B_arch + 1) ^ k := by
            simp
    have hlt_M : Bad.card < M := by
      have h1 : (Finset.univ.erase (1 : L ≃ₐ[K] L)).card * Nat.ceil (2 * B_arch + 1) ^ k ≤
          n_L * Nat.ceil (2 * B_arch + 1) ^ k := by
        gcongr
        omega
      dsimp only [M]
      omega
    linarith [hB_card]
  have hGood_ne : (B_shell \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : B_shell ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨θ, hθ_mem⟩ := hGood_ne
  have hθ_B : θ ∈ B_shell := (Finset.mem_sdiff.mp hθ_mem).1
  have hθ_not_Bad : θ ∉ Bad := (Finset.mem_sdiff.mp hθ_mem).2
  refine ⟨θ, ?_, ?_⟩
  · intro σ hσ heq
    apply hθ_not_Bad
    rw [Finset.mem_biUnion]
    exact ⟨σ, Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ σ⟩,
      Finset.mem_filter.mpr ⟨hθ_B, heq⟩⟩
  · intro τ
    have hτ_int : IsIntegral ℤ (τ (θ : L)) := IsIntegral.map τ.toAlgHom θ.2
    let τθ : 𝓞 L := ⟨τ (θ : L), hτ_int⟩
    have hfin_le1 : ∀ v : FinitePlace L, v (τ (θ : L)) ≤ 1 := by
      intro v
      change v (τθ : L) ≤ 1
      rw [← heightOne_valuation_le_one_iff_finitePlace_le_one v (τθ : L),
        v.maximalIdeal.valuation_of_algebraMap]
      exact v.maximalIdeal.intValuation_le_one τθ
    have hinf_le : ∀ w : InfinitePlace L, w (τ (θ : L)) ≤ B_arch := by
      intro w
      let wτ : InfinitePlace L := InfinitePlace.mk (w.embedding.comp τ.toRingHom)
      have hw_eq : w (τ (θ : L)) = wτ (θ : L) := by
        dsimp only [wτ]
        rw [← InfinitePlace.norm_embedding_eq w (τ (θ : L)), InfinitePlace.apply]
        rfl
      rw [hw_eq]
      exact (hB_arch θ hθ_B wτ).2
    have hB_pos : 0 < B_arch := by linarith [hB1]
    have hle_log := absoluteLogHeight_le_of_forall_finitePlace_le_one (x := τ (θ : L)) hfin_le1
      (B := Real.log B_arch) (Real.log_nonneg hB1) (fun w => by
        rw [Real.exp_log hB_pos]
        exact hinf_le w)
    simpa [B_arch, n_L] using hle_log

/-- **Polynomial Non-Vanishing on `{0, ..., N + 1}^m`**:
If an affine combination `M₀ + ∑ k, t k • A k` has nonzero determinant for some `t : Fin m → L`
over a characteristic-zero field `L`, then there exist small natural-number coefficients
`c : Fin m → ℕ` with `∀ k, c k ≤ N + 1` such that `(M₀ + ∑ k, (c k : L) • A k).det ≠ 0`. -/
lemma exists_nat_combo_det_ne_zero {L : Type*} [Field L] [CharZero L] {N : ℕ} :
    ∀ (m : ℕ) (M₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) L)
      (A : Fin m → Matrix (Fin (N + 1)) (Fin (N + 1)) L),
      (∃ t : Fin m → L, (M₀ + ∑ k : Fin m, t k • A k).det ≠ 0) →
      ∃ c : Fin m → ℕ, (∀ k, c k ≤ N + 1) ∧ (M₀ + ∑ k : Fin m, (c k : L) • A k).det ≠ 0 := by
  intro m
  induction m with
  | zero =>
      intro M₀ A ⟨t, ht⟩
      exact ⟨Fin.elim0, fun k => k.elim0, by simpa using ht⟩
  | succ m ih =>
      intro M₀ A ⟨t, ht⟩
      let M₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) L :=
        M₀ + ∑ k : Fin m, t k.castSucc • A k.castSucc
      let Pmat : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial L) :=
        Matrix.of fun i j => Polynomial.C (M₁ i j) + Polynomial.X * Polynomial.C (A (Fin.last m) i j)
      let p : Polynomial L := Pmat.det
      have hp_eval : ∀ x : L, p.eval x = (M₁ + x • A (Fin.last m)).det := by
        intro x
        dsimp only [p]
        change (Polynomial.evalRingHom x) Pmat.det = _
        rw [RingHom.map_det]
        congr 1
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pmat, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hp_ne : p ≠ 0 := by
        intro h0
        have hev := congrArg (fun q : Polynomial L => q.eval (t (Fin.last m))) h0
        rw [Polynomial.eval_zero, hp_eval] at hev
        have hsum :
            M₁ + t (Fin.last m) • A (Fin.last m) = M₀ + ∑ k : Fin (m + 1), t k • A k := by
          dsimp only [M₁]
          rw [Fin.sum_univ_castSucc, add_assoc]
        rw [hsum] at hev
        exact ht hev
      have hp_deg : p.natDegree ≤ N + 1 := by
        dsimp only [p]
        rw [Matrix.det_apply]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun σ _ => ?_
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc
          ∑ i : Fin (N + 1), (Pmat (σ i) i).natDegree
            ≤ ∑ _i : Fin (N + 1), 1 := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp only [Pmat]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · simp
                · exact (Polynomial.natDegree_mul_le).trans (by simp)
          _ = N + 1 := by simp
      have hex_c : ∃ c_last ∈ Finset.range (N + 2), p.eval (c_last : L) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.range (N + 2)).image (fun k : ℕ => (k : L)) ⊆ p.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
          exact hall k hk
        have hcard_img :
            ((Finset.range (N + 2)).image (fun k : ℕ => (k : L))).card = N + 2 := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        have hcard_roots : p.roots.toFinset.card ≤ p.natDegree :=
          (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨c_last, hc_mem, hc_ne⟩ := hex_c
      have hc_le : c_last ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_mem)
      rw [hp_eval] at hc_ne
      let M₀' : Matrix (Fin (N + 1)) (Fin (N + 1)) L := M₀ + (c_last : L) • A (Fin.last m)
      have ht' : (M₀' + ∑ k : Fin m, t k.castSucc • A k.castSucc).det ≠ 0 := by
        have heq : M₀' + ∑ k : Fin m, t k.castSucc • A k.castSucc =
            M₁ + (c_last : L) • A (Fin.last m) := by
          dsimp only [M₀', M₁]; abel
        rwa [heq]
      obtain ⟨c', hc'_le, hc'_det⟩ :=
        ih M₀' (fun k => A k.castSucc) ⟨fun k => t k.castSucc, ht'⟩
      refine ⟨Fin.snoc (α := fun _ => ℕ) c' c_last, ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa using hc_le
        · simpa using hc'_le j
      · have heq :
            M₀ + ∑ k : Fin (m + 1), ((Fin.snoc (α := fun _ => ℕ) c' c_last k : ℕ) : L) • A k =
              M₀' + ∑ k : Fin m, (c' k : L) • A k.castSucc := by
          rw [Fin.sum_univ_castSucc]
          dsimp only [M₀']
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          abel
        rwa [heq]

/-- **Effective Poincaré–Speiser Hilbert's Theorem 90 for `GL_{N+1}(L/K)`**:
Given a `1`-cocycle `c : (L ≃ₐ[K] L) → Matrix (Fin (N + 1)) (Fin (N + 1)) L` with
`∀ σ, (c σ).det ≠ 0` and `∀ σ τ, c (σ * τ) = c σ * σ.toRingHom.mapMatrix (c τ)`, and
an entrywise height bound `∀ σ i j, absoluteLogHeight (c σ i j) ≤ H_c` (`0 ≤ H_c`),
there exists an invertible matrix `B : Matrix (Fin (N + 1)) (Fin (N + 1)) L` (`B.det ≠ 0`)
such that:
1. `∀ σ : L ≃ₐ[K] L, c σ * (σ.toRingHom.mapMatrix B) = B`, and
2. every entry of `B` satisfies
   `absoluteLogHeight (B i j) ≤ (Module.finrank ℚ L) * (Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) * (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4)) + H_c + Real.log ((Module.finrank ℚ L : ℝ) * ((Module.finrank ℚ L : ℝ) * ((N : ℝ) + 1) + 1) + 1) + 2`. -/
theorem effective_hilbert90_gl
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {N : ℕ}
    (c : (L ≃ₐ[K] L) → Matrix (Fin (N + 1)) (Fin (N + 1)) L)
    (hc_det : ∀ σ, (c σ).det ≠ 0)
    (hc_cocycle : ∀ σ τ, c (σ * τ) = c σ * σ.toRingHom.mapMatrix (c τ))
    {H_c : ℝ} (hHc_nn : 0 ≤ H_c)
    (hc_ht : ∀ σ i j, absoluteLogHeight (c σ i j) ≤ H_c) :
    ∃ B : Matrix (Fin (N + 1)) (Fin (N + 1)) L,
      B.det ≠ 0 ∧
      (∀ σ : L ≃ₐ[K] L, c σ * σ.toRingHom.mapMatrix B = B) ∧
      (∀ i j, absoluteLogHeight (B i j) ≤
        (Module.finrank ℚ L : ℝ) ^ 3 *
          Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (Module.finrank ℚ L : ℝ) * H_c +
          (Module.finrank ℚ L : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
          ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) + 2) := by
  obtain ⟨θ, hθ_sep, hθ_ht⟩ := exists_small_height_primitive_element K L
  let G := L ≃ₐ[K] L
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  let eG : Fin m ≃ G := (Fintype.equivFin G).symm
  let A_poincare : L → Matrix (Fin (N + 1)) (Fin (N + 1)) L :=
    fun y => ∑ τ : G, (τ y) • c τ
  have hA_cocycle : ∀ y : L, ∀ σ : G,
      c σ * σ.toRingHom.mapMatrix (A_poincare y) = A_poincare y := by
    intro y σ
    dsimp only [A_poincare]
    rw [map_sum, Matrix.mul_sum]
    have hterm : ∀ τ : G,
        c σ * σ.toRingHom.mapMatrix ((τ y) • c τ) = ((σ * τ) y) • c (σ * τ) := by
      intro τ
      ext i j
      simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, map_mul, hc_cocycle σ τ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change c σ i x * (σ (τ y) * σ (c τ x j)) = σ (τ y) * (c σ i x * σ (c τ x j))
      ring
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl
  let V : Matrix (Fin m) (Fin m) L := Matrix.vandermonde (fun k : Fin m => (eG k) (θ : L))
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hij : i ≠ j := (Finset.mem_Ioi.mp hi).ne'
    apply sub_ne_zero.mpr
    intro heq
    have h1 : ((eG j)⁻¹ * eG i) (θ : L) = (θ : L) := by
      rw [AlgEquiv.mul_apply, heq]
      change ((eG j)⁻¹ * eG j) (θ : L) = (θ : L)
      rw [inv_mul_cancel, AlgEquiv.one_apply]
    have hne1 : (eG j)⁻¹ * eG i ≠ 1 := by
      intro h1_eq
      apply hij
      apply eG.injective
      calc
        eG i = eG j * ((eG j)⁻¹ * eG i) := by group
        _ = eG j * 1 := by rw [h1_eq]
        _ = eG j := mul_one _
    exact hθ_sep _ hne1 h1
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (Ne.isUnit hV_det)
  -- `c 1 = 1`, and `c 1` is an `L`-linear combination of `A_poincare (θ ^ k)` via `V⁻¹`
  have hc1_eq : c 1 = 1 := by
    have h1 := hc_cocycle 1 1
    simp only [mul_one] at h1
    have hmap1 : (1 : L ≃ₐ[K] L).toRingHom.mapMatrix (c 1) = c 1 := by
      ext i j; simp
    rw [hmap1] at h1
    have hu : IsUnit (c 1) := (Matrix.isUnit_iff_isUnit_det (c 1)).mpr (Ne.isUnit (hc_det 1))
    exact (hu.mul_left_cancel (by rw [← h1, mul_one])).symm
  let t_vec : Fin m → L := fun k => (V⁻¹) k (eG.symm 1)
  have hcombo_one : (∑ k : Fin m, t_vec k • A_poincare ((θ : L) ^ (k : ℕ))) = 1 := by
    have hsum_swap :
        (∑ k : Fin m, t_vec k • A_poincare ((θ : L) ^ (k : ℕ))) =
          ∑ τ : G, (∑ k : Fin m, (τ ((θ : L) ^ (k : ℕ))) * t_vec k) • c τ := by
      dsimp only [A_poincare]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    rw [hsum_swap]
    have hcoeff : ∀ τ : G,
        (∑ k : Fin m, (τ ((θ : L) ^ (k : ℕ))) * t_vec k) = if τ = 1 then 1 else 0 := by
      intro τ
      have hmul_V :
          (∑ k : Fin m, V (eG.symm τ) k * t_vec k) = (V * V⁻¹) (eG.symm τ) (eG.symm 1) := by
        simp [Matrix.mul_apply, t_vec]
      have hV_entry : ∀ k : Fin m, V (eG.symm τ) k = τ ((θ : L) ^ (k : ℕ)) := by
        intro k
        simp [V, Matrix.vandermonde_apply, map_pow]
      simp_rw [← hV_entry]
      rw [hmul_V, Matrix.mul_nonsing_inv _ (Ne.isUnit hV_det)]
      simp only [Matrix.one_apply, eG.symm.apply_eq_iff_eq]
    simp_rw [hcoeff]
    simp [hc1_eq]
  have hdet_exists :
      ∃ t : Fin m → L, ((0 : Matrix (Fin (N + 1)) (Fin (N + 1)) L) +
        ∑ k : Fin m, t k • A_poincare ((θ : L) ^ (k : ℕ))).det ≠ 0 := by
    refine ⟨t_vec, ?_⟩
    rw [zero_add, hcombo_one, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨c_nat, hc_le, hc_det_ne⟩ :=
    exists_nat_combo_det_ne_zero m 0 (fun k : Fin m => A_poincare ((θ : L) ^ (k : ℕ))) hdet_exists
  rw [zero_add] at hc_det_ne
  let y : L := ∑ k : Fin m, (c_nat k : L) * (θ : L) ^ (k : ℕ)
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) L := A_poincare y
  have hB_eq : B = ∑ k : Fin m, (c_nat k : L) • A_poincare ((θ : L) ^ (k : ℕ)) := by
    dsimp only [B, A_poincare, y]
    simp_rw [map_sum, map_mul, map_natCast, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_smul]
  refine ⟨B, ?_, hA_cocycle y, ?_⟩
  · rwa [hB_eq]
  · intro i j
    have hBij : B i j = ∑ τ : G, (τ y) * c τ i j := by
      dsimp only [B, A_poincare]
      simp [Matrix.sum_apply]
    rw [hBij]
    have hm_le : (m : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
      have h1 : m = Module.finrank K L := by
        dsimp only [m]
        rw [← Nat.card_eq_fintype_card]
        exact IsGalois.card_aut_eq_finrank K L
      have h2 := Module.finrank_mul_finrank ℚ K L
      have h3 : 1 ≤ Module.finrank ℚ K := finrank_rat_pos K
      exact_mod_cast (by nlinarith : m ≤ Module.finrank ℚ L)
    have hy_ht : ∀ τ : G,
        absoluteLogHeight (τ y) ≤
          (m : ℝ) ^ 2 *
            Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (m : ℝ) * Real.log ((N : ℝ) + 2) + Real.log (m : ℝ) := by
      intro τ
      have hτy : τ y = ∑ k : Fin m, (c_nat k : L) * (τ (θ : L)) ^ (k : ℕ) := by
        dsimp only [y]
        simp [map_sum, map_mul, map_natCast, map_pow]
      rw [hτy]
      have hsum := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin m))
        (fun k => (c_nat k : L) * (τ (θ : L)) ^ (k : ℕ))
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      have hterm : ∀ k : Fin m,
          absoluteLogHeight ((c_nat k : L) * (τ (θ : L)) ^ (k : ℕ)) ≤
            Real.log ((N : ℝ) + 2) + (m : ℝ) *
              Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
                (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) := by
        intro k
        have h1 := absoluteLogHeight_mul_le (c_nat k : L) ((τ (θ : L)) ^ (k : ℕ))
        have hcn : absoluteLogHeight (c_nat k : L) ≤ Real.log ((N : ℝ) + 2) := by
          by_cases hcz : c_nat k = 0
          · simp [hcz, absoluteLogHeight_zero]
            exact Real.log_nonneg (by linarith)
          · have hcn1 := absoluteLogHeight_natCast_le (K := L) (c_nat k)
            have hle_N : ((c_nat k : ℝ)) ≤ (N : ℝ) + 1 := by exact_mod_cast hc_le k
            exact hcn1.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hcz)
              (by linarith))
        have hpow :
            absoluteLogHeight ((τ (θ : L)) ^ (k : ℕ)) ≤
              (m : ℝ) *
                Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
                  (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) := by
          rw [absoluteLogHeight_pow]
          have hk_le : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast k.isLt.le
          have hlog_nn :
              0 ≤ Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
                (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) :=
            Real.log_nonneg (by
              have h0 : 0 ≤ 4 * ((Module.finrank ℚ L : ℝ) + 2) *
                  (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| := by
                positivity
              linarith)
          exact mul_le_mul hk_le (hθ_ht τ) (absoluteLogHeight_nonneg _) (by positivity)
        linarith
      calc
        absoluteLogHeight (∑ k : Fin m, (c_nat k : L) * (τ (θ : L)) ^ (k : ℕ))
          ≤ Real.log (m : ℝ) +
              ∑ k : Fin m, absoluteLogHeight ((c_nat k : L) * (τ (θ : L)) ^ (k : ℕ)) := hsum
        _ ≤ Real.log (m : ℝ) +
              ∑ _k : Fin m, (Real.log ((N : ℝ) + 2) + (m : ℝ) *
                Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
                  (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4)) := by
            gcongr with k _; exact hterm k
        _ = (m : ℝ) ^ 2 *
              Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
                (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
            (m : ℝ) * Real.log ((N : ℝ) + 2) + Real.log (m : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hB_sum := absoluteLogHeight_finset_sum_le (Finset.univ : Finset G)
      (fun τ => (τ y) * c τ i j)
    simp only [Finset.card_univ] at hB_sum
    have htermB : ∀ τ : G,
        absoluteLogHeight ((τ y) * c τ i j) ≤
          (m : ℝ) ^ 2 *
            Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (m : ℝ) * Real.log ((N : ℝ) + 2) + Real.log (m : ℝ) + H_c := by
      intro τ
      have h1 := absoluteLogHeight_mul_le (τ y) (c τ i j)
      linarith [hy_ht τ, hc_ht τ i j]
    have hlog_B_nn :
        0 ≤ Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
          (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) :=
      Real.log_nonneg (by
        have h0 : 0 ≤ 4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| := by
          positivity
        linarith)
    have hlog_N_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith)
    have hlog_m_nn : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hm_pos)
    have hlog_m_le : Real.log (m : ℝ) ≤ Real.log (Module.finrank ℚ L : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm_pos) hm_le
    have hm_pow3 : (m : ℝ) ^ 3 ≤ (Module.finrank ℚ L : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 3
    have hm_pow2 : (m : ℝ) ^ 2 ≤ (Module.finrank ℚ L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
    have hm_add1_log : ((m : ℝ) + 1) * Real.log (m : ℝ) ≤
        ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) :=
      mul_le_mul (by linarith) hlog_m_le hlog_m_nn (by positivity)
    calc
      absoluteLogHeight (∑ τ : G, (τ y) * c τ i j)
        ≤ Real.log (m : ℝ) + ∑ τ : G, absoluteLogHeight ((τ y) * c τ i j) := hB_sum
      _ ≤ Real.log (m : ℝ) + ∑ _τ : G, ((m : ℝ) ^ 2 *
            Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
            (m : ℝ) * Real.log ((N : ℝ) + 2) + Real.log (m : ℝ) + H_c) := by
          gcongr with τ _; exact htermB τ
      _ = (m : ℝ) ^ 3 *
            Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (m : ℝ) * H_c + (m : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
          ((m : ℝ) + 1) * Real.log (m : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, m]; ring
      _ ≤ (Module.finrank ℚ L : ℝ) ^ 3 *
            Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) +
          (Module.finrank ℚ L : ℝ) * H_c +
          (Module.finrank ℚ L : ℝ) ^ 2 * Real.log ((N : ℝ) + 2) +
          ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) + 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hm_pow3 hlog_B_nn,
            mul_le_mul_of_nonneg_right hm_le hHc_nn,
            mul_le_mul_of_nonneg_right hm_pow2 hlog_N_nn, hm_add1_log]

/-- **Class-Number-Free Minkowski Projective Scaling**:
For any nonempty finite tuple `x : ι → K` over a number field `K`, there exists a nonzero scalar
`λ : K` such that every scaled coordinate `λ * x i` is an algebraic integer (`v (λ * x i) ≤ 1`
at all finite places `v`) and satisfies
`absoluteLogHeight (λ * x i) ≤ Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) + 2 * ∑ j, absoluteLogHeight (x j)`. -/
theorem exists_integral_projective_scale_height_le
    {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (x : ι → K) :
    ∃ lam : K, lam ≠ 0 ∧
      (∀ i : ι, ∀ v : FinitePlace K, v (lam * x i) ≤ 1) ∧
      (∀ i : ι, absoluteLogHeight (lam * x i) ≤
        Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
          2 * ∑ j : ι, absoluteLogHeight (x j)) := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := finrank_rat_pos K
  have hn_rpos : (0 : ℝ) < (n : ℝ) := finrank_rat_cast_pos K
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  let S_x : Finset (FinitePlace K) :=
    Finset.univ.biUnion fun i : ι => if hi : x i ≠ 0 then sUnitSupport (x i) hi else ∅
  let m_exp : FinitePlace K → ℤ := fun v =>
    Finset.univ.sup' Finset.univ_nonempty fun i : ι =>
      if x i = 0 then 0 else max 0 (-ordPlace v (x i))
  have hm_nonneg : ∀ v : FinitePlace K, 0 ≤ m_exp v := by
    intro v
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine le_trans ?_ (Finset.le_sup' (fun i : ι => if x i = 0 then 0 else max 0 (-ordPlace v (x i)))
      (Finset.mem_univ i₀))
    split_ifs <;> simp
  have hm_ge : ∀ v : FinitePlace K, ∀ i : ι, x i ≠ 0 → -ordPlace v (x i) ≤ m_exp v := by
    intro v i hi
    refine le_trans (le_max_right 0 (-ordPlace v (x i))) ?_
    simpa [hi] using Finset.le_sup'
      (fun j : ι => if x j = 0 then 0 else max 0 (-ordPlace v (x j))) (Finset.mem_univ i)
  have hm_zero_outside : ∀ v : FinitePlace K, v ∉ S_x → m_exp v = 0 := by
    intro v hv
    apply le_antisymm _ (hm_nonneg v)
    refine Finset.sup'_le _ _ fun i _ => ?_
    split_ifs with hi
    · exact le_rfl
    · have hnot : v ∉ sUnitSupport (x i) hi := by
        intro hmem
        apply hv
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simpa [hi] using hmem⟩
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hi hnot]
      simp
  let 𝔘 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    ∏ v ∈ S_x, (primeUnitIdeal v) ^ (m_exp v)
  let M_arch : InfinitePlace K → ℝ := fun w =>
    max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : ι => w (x i))
  have hM_ge1 : ∀ w : InfinitePlace K, 1 ≤ M_arch w := fun w => le_max_left _ _
  have hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w := fun w => zero_lt_one.trans_le (hM_ge1 w)
  have hM_ge : ∀ w : InfinitePlace K, ∀ i : ι, w (x i) ≤ M_arch w := fun w i =>
    (Finset.le_sup' (fun j : ι => w (x j)) (Finset.mem_univ i)).trans (le_max_right _ _)
  let L_norm : ℝ :=
    ∑ v ∈ S_x, (m_exp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
  let B_scale : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
      (L_norm + S_M) / (n : ℝ)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  let rad_nn : InfinitePlace K → ℝ≥0 := fun w => ⟨rad_real w, (Real.exp_pos _).le⟩
  have habsNorm_U :
      ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
        Real.exp L_norm :=
    absNorm_prod_primeUnitIdeal_zpow S_x m_exp
  have hrad_prod :
      (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
        (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [rad_real]
      rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (n : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hsum_lin :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
          (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hexp : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) =
            (w.mult : ℝ) * B_scale - (w.mult : ℝ) * Real.log (M_arch w) := fun _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      change (n : ℝ) * B_scale - S_M = _
      dsimp only [B_scale]
      field_simp [hn_rpos.ne']
      ring
    rw [hsum_lin, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((n : ℝ) * Real.log 3) = (3 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
    rw [h3, hD, habsNorm_U]
  have hmink_lt :
      mixedEmbedding.minkowskiBound K 𝔘 < volume (mixedEmbedding.convexBodyLT K rad_nn) := by
    have hId_pos : 0 < ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
      rw [habsNorm_U]; exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K 𝔘 ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = n :=
        mixedEmbedding.finrank K
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [hsq, hpow2]; gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1; ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K rad_nn) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; exact hrad_prod
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)) := by gcongr
    have h2lt3 : (2 : ℝ) ^ n < (3 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hn_pos.ne'
    have hstrict :
        (2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) <
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  obtain ⟨lam, hlam_mem, hlam_ne, hlam_arch⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K 𝔘 hmink_lt
  have hord_lam : ∀ v : FinitePlace K, m_exp v ≤ ordPlace v lam := by
    intro v
    have hle_sp : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) lam ≤
        (𝔘 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hlam_mem
    have hcnt := FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hlam_ne) hle_sp
    rw [count_prod_primeUnitIdeal_zpow] at hcnt
    change (if v ∈ S_x then m_exp v else 0) ≤ ordPlace v lam at hcnt
    by_cases hv : v ∈ S_x
    · simpa [hv] using hcnt
    · simp only [hv, ↓reduceIte] at hcnt
      rw [hm_zero_outside v hv]
      exact hcnt
  have hfin_le1 : ∀ i : ι, ∀ v : FinitePlace K, v (lam * x i) ≤ 1 := by
    intro i v
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hne : lam * x i ≠ 0 := mul_ne_zero hlam_ne hxi
      rw [finitePlace_le_one_iff_ordPlace_nonneg v hne, ordPlace_mul v hlam_ne hxi]
      linarith [hord_lam v, hm_ge v i hxi]
  have hL_le : L_norm / (n : ℝ) ≤ ∑ i : ι, absoluteLogHeight (x i) := by
    have hm_sum : ∀ v ∈ S_x,
        (m_exp v : ℝ) ≤ ∑ i : ι, (if x i = 0 then (0 : ℝ) else max 0 (-ordPlace v (x i) : ℝ)) := by
      intro v _
      have h1 : m_exp v ≤ ∑ i : ι, (if x i = 0 then (0 : ℤ) else max 0 (-ordPlace v (x i))) := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        exact Finset.single_le_sum
          (f := fun j => if x j = 0 then (0 : ℤ) else max 0 (-ordPlace v (x j)))
          (fun j _ => by split_ifs <;> simp) (Finset.mem_univ i)
      exact_mod_cast h1
    have hL_bound :
        L_norm ≤ ∑ i : ι, ∑ v ∈ S_x,
          (if x i = 0 then (0 : ℝ) else max 0 (-ordPlace v (x i) : ℝ)) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [Finset.sum_comm]
      dsimp only [L_norm]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.sum_mul]
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      exact mul_le_mul_of_nonneg_right (hm_sum v hv) hlog_nn
    have hterm_le : ∀ i : ι,
        (∑ v ∈ S_x, (if x i = 0 then (0 : ℝ) else max 0 (-ordPlace v (x i) : ℝ)) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) ≤
            absoluteLogHeight (x i) := by
      intro i
      by_cases hxi : x i = 0
      · simp [hxi, absoluteLogHeight_nonneg]
      · simp only [hxi, ↓reduceIte]
        have hpos_sum :
            (∑ v ∈ S_x, max (0 : ℝ) (-ordPlace v (x i) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              ∑ v ∈ S_x, Real.posLog (v (x i)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hxi]
          have hlog_pos : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
          by_cases hord : ordPlace v (x i) ≤ 0
          · have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v (x i)) := by
              have hbase : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
                exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
              exact one_le_zpow₀ hbase (by omega)
            rw [Real.posLog_eq_log_max_one (by positivity), max_eq_right h1, Real.log_zpow]
            have hmax : max (0 : ℝ) (-ordPlace v (x i) : ℝ) = (-ordPlace v (x i) : ℝ) :=
              max_eq_right (by exact_mod_cast (by omega : 0 ≤ -ordPlace v (x i)))
            rw [hmax]
            push_cast
            exact le_rfl
          · have hmax : max (0 : ℝ) (-ordPlace v (x i) : ℝ) = 0 :=
              max_eq_left (by exact_mod_cast (by omega : -ordPlace v (x i) ≤ 0))
            rw [hmax, zero_mul]
            exact Real.posLog_nonneg
        have hfin_ht : (∑ v ∈ S_x, Real.posLog (v (x i))) ≤
            absoluteLogHeight (x i) * (n : ℝ) := by
          have h1 := sum_posLog_finitePlace_le_logHeight₁ S_x (x i)
          have h2 : absoluteLogHeight (x i) * (n : ℝ) = Height.logHeight₁ (x i) := by
            change Height.logHeight₁ (x i) / (n : ℝ) * (n : ℝ) = Height.logHeight₁ (x i)
            exact div_mul_cancel₀ _ hn_rpos.ne'
          linarith
        rw [div_le_iff₀ hn_rpos]
        exact hpos_sum.trans hfin_ht
    calc
      L_norm / (n : ℝ)
        ≤ (∑ i : ι, ∑ v ∈ S_x,
            (if x i = 0 then (0 : ℝ) else max 0 (-ordPlace v (x i) : ℝ)) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hL_bound hn_rpos.le
      _ = ∑ i : ι, (∑ v ∈ S_x,
            (if x i = 0 then (0 : ℝ) else max 0 (-ordPlace v (x i) : ℝ)) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ i : ι, absoluteLogHeight (x i) := Finset.sum_le_sum fun i _ => hterm_le i
  have hSM_le : S_M / (n : ℝ) ≤ ∑ i : ι, absoluteLogHeight (x i) := by
    have hlogM : ∀ w : InfinitePlace K,
        Real.log (M_arch w) ≤ ∑ i : ι, Real.posLog (w (x i)) := by
      intro w
      dsimp only [M_arch]
      have hsup : ∃ i₀ : ι, max (1 : ℝ) (Finset.univ.sup' Finset.univ_nonempty fun i => w (x i)) =
          max 1 (w (x i₀)) := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => w (x i))
        exact ⟨i₀, by rw [hi₀]⟩
      obtain ⟨i₀, hi₀⟩ := hsup
      rw [hi₀, ← Real.posLog_eq_log_max_one (apply_nonneg w _)]
      exact Finset.single_le_sum (f := fun j => (w (x j)).posLog)
        (fun j _ => Real.posLog_nonneg) (Finset.mem_univ i₀)
    have hSM_bound :
        S_M ≤ ∑ i : ι, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (x i)) := by
      rw [Finset.sum_comm]
      dsimp only [S_M]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hlogM w) (Nat.cast_nonneg _)
    have hinf_le : ∀ i : ι,
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (x i))) / (n : ℝ) ≤
          absoluteLogHeight (x i) := by
      intro i
      rw [div_le_iff₀ hn_rpos]
      have h1 : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (x i))) ≤
          Height.logHeight₁ (x i) := by
        rw [NumberField.logHeight₁_eq]
        have hfin_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (x i)) :=
          finsum_nonneg fun _ => Real.posLog_nonneg
        linarith
      have h2 : absoluteLogHeight (x i) * (n : ℝ) = Height.logHeight₁ (x i) := by
        change Height.logHeight₁ (x i) / (n : ℝ) * (n : ℝ) = Height.logHeight₁ (x i)
        exact div_mul_cancel₀ _ hn_rpos.ne'
      linarith
    calc
      S_M / (n : ℝ)
        ≤ (∑ i : ι, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (x i))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hSM_bound hn_rpos.le
      _ = ∑ i : ι, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (x i))) / (n : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ i : ι, absoluteLogHeight (x i) := Finset.sum_le_sum fun i _ => hinf_le i
  refine ⟨lam, hlam_ne, hfin_le1, fun i => ?_⟩
  have hB_pos : 0 < B_scale := by
    dsimp only [B_scale]
    have h0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hdiscr_ge1
    have h1 : 0 ≤ L_norm := by
      refine Finset.sum_nonneg fun v _ => mul_nonneg (by exact_mod_cast (hm_nonneg v)) ?_
      exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have h2 : 0 ≤ S_M := by
      refine Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hM_ge1 w))
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hht_le : absoluteLogHeight (lam * x i) ≤ B_scale := by
    refine absoluteLogHeight_le_of_forall_finitePlace_le_one (x := lam * x i) (hfin_le1 i)
      (B := B_scale) hB_pos.le fun w => ?_
    have hw_lam : w lam < rad_real w := hlam_arch w
    rw [map_mul]
    calc
      w lam * w (x i) ≤ rad_real w * M_arch w :=
        mul_le_mul hw_lam.le (hM_ge w i) (apply_nonneg w _) (Real.exp_pos _).le
      _ = Real.exp B_scale := by
          dsimp only [rad_real]
          rw [Real.exp_sub, Real.exp_log (hM_pos w)]
          field_simp [(hM_pos w).ne']
  calc
    absoluteLogHeight (lam * x i) ≤ B_scale := hht_le
    _ ≤ Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
          2 * ∑ j : ι, absoluteLogHeight (x j) := by
        dsimp only [B_scale]
        rw [add_div]
        linarith [hL_le, hSM_le]

end TruthMines.EffectiveDynamicalShafarevich
