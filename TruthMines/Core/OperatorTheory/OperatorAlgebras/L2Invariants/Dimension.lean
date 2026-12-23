module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.GroupTrace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.GroupTheory.Index

/-!
# Murray–von Neumann dimension for discrete groups

For a discrete group `Γ` and a natural number `n`, let `ℓ²(Γ)^n` be modeled as
`l2Vec Γ n := PiLp 2 (fun _ : Fin n => lp (fun _ : Γ => ℂ) 2)`. A bounded operator
`T : l2Vec Γ n →L[ℂ] l2Vec Γ m` is `Γ`-equivariant (`IsGammaEquiv T`) when it commutes with the
diagonal right regular representation `diagRight`, equivalently when all of its `m × n` matrix
entries belong to the group von Neumann algebra `L(Γ)`.

For any submodule `V : Submodule ℂ (l2Vec Γ n)`, its Murray–von Neumann dimension is defined as
the unnormalized matrix trace of the orthogonal projection onto its topological closure:
`l2Dim V = ∑ i : Fin n, (groupTrace (entryCLM i i (l2Proj V))).re`.
For closed `Γ`-invariant submodules (`IsL2Module V`), `l2Proj V` equals `V.starProjection` and is
`Γ`-equivariant.

We prove the fundamental properties unconditionally:
* normalization (`l2Dim_bot`, `l2Dim_top`), range bounds (`l2Dim_nonneg`, `l2Dim_le`), and
  faithfulness (`l2Dim_eq_zero_iff`, `l2Dim_eq_nat_iff`);
* monotonicity (`l2Dim_mono`), orthogonal additivity (`l2Dim_add_orthogonal`,
  `l2Dim_add_inf_orthogonal`), and modularity (`l2Dim_sup_add_inf`);
* rank–nullity (`l2Dim_ker_add_range`, `l2Dim_rank_nullity`) via bounded resolvent approximations
  `(T* T + ε)⁻¹ T* T`, yielding weak-isomorphism invariance (`l2Dim_eq_of_weak_iso`) and
  additivity on short exact sequences (`l2Dim_exact`);
* normality under monotone increasing unions and antitone decreasing intersections
  (`tendsto_l2Dim_iSup_of_monotone`, `l2Dim_iSup_of_monotone`,
  `tendsto_l2Dim_iInf_of_antitone`, `l2Dim_iInf_of_antitone`);
* finite-group agreement (`l2Dim_eq_finrank_div_card`);
* finite-index subgroup restriction (`exists_restrictEquiv_l2Dim`).

## References

* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Sections 1.1 & 6.2.
* F. J. Murray, J. von Neumann, *On rings of operators IV*, Ann. of Math. 44 (1943).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants

open TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {Γ : Type*} [Group Γ]

/-- The finite-rank free Hilbert `L(Γ)`-module `ℓ²(Γ)^n`. -/
abbrev l2Vec (Γ : Type*) (n : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin n => lp (fun _ : Γ => ℂ) 2)

/-! ### Coordinates, matrix entries, and `Γ`-equivariance -/

/-- Projection onto the `i`-th `ℓ²(Γ)` summand. -/
def coordProj (n : ℕ) (i : Fin n) : l2Vec Γ n →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  PiLp.proj 2 (fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i

/-- Inclusion of the `i`-th `ℓ²(Γ)` summand. -/
def coordIncl (n : ℕ) (i : Fin n) : lp (fun _ : Γ => ℂ) 2 →L[ℂ] l2Vec Γ n :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i f)
      map_add' := fun f g => by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c f => by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h] }
    1
    (fun f => by
      have hsq : ‖(WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i f) :
          l2Vec Γ n)‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      change ‖(WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i f) :
          l2Vec Γ n)‖ ≤ 1 * ‖f‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single
          (M := fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i f) : l2Vec Γ n), norm_nonneg f])

omit [Group Γ] in
@[simp]
theorem coordProj_apply (n : ℕ) (i : Fin n) (x : l2Vec Γ n) :
    coordProj n i x = x i := rfl

omit [Group Γ] in
@[simp]
theorem coordIncl_apply (n : ℕ) (i j : Fin n) (f : lp (fun _ : Γ => ℂ) 2) :
    coordIncl n i f j = Pi.single (M := fun _ : Fin n => lp (fun _ : Γ => ℂ) 2) i f j := rfl

omit [Group Γ] in
@[simp]
theorem coordProj_comp_coordIncl (n : ℕ) (i j : Fin n) :
    coordProj (Γ := Γ) n i ∘L coordIncl n j = if i = j then 1 else 0 := by
  ext f g
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [Group Γ] in
theorem sum_coordIncl_comp_coordProj (n : ℕ) :
    ∑ i : Fin n, coordIncl (Γ := Γ) n i ∘L coordProj n i = 1 := by
  ext x j g
  simp only [sum_apply, ContinuousLinearMap.comp_apply, coordProj_apply, one_apply_eq_self]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi.symm]
  · simp

omit [Group Γ] in
@[simp]
theorem adjoint_coordIncl (n : ℕ) (i : Fin n) :
    (coordIncl (Γ := Γ) n i).adjoint = coordProj n i := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x f
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [Group Γ] in
@[simp]
theorem adjoint_coordProj (n : ℕ) (i : Fin n) :
    (coordProj (Γ := Γ) n i).adjoint = coordIncl n i := by
  rw [← adjoint_coordIncl, ContinuousLinearMap.adjoint_adjoint]

omit [Group Γ] in
private lemma sum_coordIncl_apply {n : ℕ} (x : l2Vec Γ n) :
    ∑ j : Fin n, coordIncl (Γ := Γ) n j (x j) = x := by
  have := congrArg (fun R : l2Vec Γ n →L[ℂ] l2Vec Γ n => R x)
    (sum_coordIncl_comp_coordProj (Γ := Γ) n)
  simpa using this

/-- The `i`-th standard basis vector `e_i ⊗ δ_1` in `ℓ²(Γ)^n`. -/
def stdBasis (n : ℕ) (i : Fin n) : l2Vec Γ n :=
  coordIncl n i (pointMass (1 : Γ))

/-- The `(i, j)` matrix entry of a bounded operator `ℓ²(Γ)^n → ℓ²(Γ)^m`. -/
def entryCLM {m n : ℕ} (i : Fin m) (j : Fin n)
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  coordProj m i ∘L T ∘L coordIncl n j

omit [Group Γ] in
@[simp]
theorem entryCLM_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) (f : lp (fun _ : Γ => ℂ) 2) :
    entryCLM i j T f = T (coordIncl n j f) i := rfl

theorem inner_stdBasis {n : ℕ} (i : Fin n) (T : l2Vec Γ n →L[ℂ] l2Vec Γ n) :
    ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ = groupTrace (entryCLM i i T) := by
  rw [stdBasis, ← adjoint_coordProj, ContinuousLinearMap.adjoint_inner_left,
    groupTrace_eq_inner, adjoint_coordProj]
  rfl

omit [Group Γ] in
theorem entryCLM_comp {k m n : ℕ} (i : Fin k) (j : Fin n)
    (S : l2Vec Γ m →L[ℂ] l2Vec Γ k) (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    entryCLM i j (S ∘L T) = ∑ r : Fin m, entryCLM i r S * entryCLM r j T := by
  ext f g
  change S (T (coordIncl n j f)) i g = _
  conv_lhs => rw [← sum_coordIncl_apply (T (coordIncl n j f))]
  simp [map_sum, mul_apply_eq_comp]

omit [Group Γ] in
theorem entryCLM_star {m n : ℕ} (i : Fin n) (j : Fin m)
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    entryCLM i j T.adjoint = star (entryCLM j i T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, entryCLM, entryCLM]
  simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

omit [Group Γ] in
theorem entryCLM_eq_zero_iff {m n : ℕ} (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    (∀ i j, entryCLM i j T = 0) ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h i j => by simp [entryCLM, h]⟩
  ext x i g
  change T x i g = 0
  rw [← sum_coordIncl_apply x, map_sum]
  have hsum : (∑ j : Fin n, T (coordIncl n j (x j))) i g =
      ∑ j : Fin n, T (coordIncl n j (x j)) i g := by
    change (WithLp.ofLp (∑ j : Fin n, T (coordIncl n j (x j))) i : Γ → ℂ) g = _
    rw [WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hij := congrArg (fun R => R (x j) g) (h i j)
  simpa [entryCLM_apply] using hij

/-- The diagonal right translation `g ↦ ⊕_{i=1}^n ρ_g` on `ℓ²(Γ)^n`. -/
def diagRight (n : ℕ) (g : Γ) : l2Vec Γ n →L[ℂ] l2Vec Γ n :=
  ∑ i : Fin n, coordIncl n i ∘L rightTranslation g ∘L coordProj n i

@[simp]
theorem diagRight_apply (n : ℕ) (g : Γ) (x : l2Vec Γ n) (j : Fin n) :
    diagRight n g x j = rightTranslation g (x j) := by
  simp only [diagRight, sum_apply, ContinuousLinearMap.comp_apply,
    coordProj_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi.symm]
  · simp

@[simp]
theorem diagRight_one (n : ℕ) : diagRight (Γ := Γ) n 1 = 1 := by
  ext x j g
  simp

theorem diagRight_mul (n : ℕ) (g h : Γ) :
    diagRight (Γ := Γ) n (g * h) = diagRight n g ∘L diagRight n h := by
  ext x j k
  simp [mul_assoc]

@[simp]
theorem adjoint_diagRight (n : ℕ) (g : Γ) :
    (diagRight (Γ := Γ) n g).adjoint = diagRight n g⁻¹ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagRight_apply]
  have h := congrArg (fun R => ⟪x j, R (y j)⟫_ℂ) (star_rightTranslation (Γ := Γ) g⁻¹)
  rw [inv_inv, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
  exact h

theorem diagRight_inner (n : ℕ) (g : Γ) (x y : l2Vec Γ n) :
    ⟪diagRight n g x, diagRight n g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_diagRight,
    ← ContinuousLinearMap.comp_apply, ← diagRight_mul, inv_mul_cancel, diagRight_one,
    one_apply_eq_self]

/-- A bounded operator `ℓ²(Γ)^n → ℓ²(Γ)^m` is `Γ`-equivariant if it commutes with `diagRight`. -/
def IsGammaEquiv {m n : ℕ} (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) : Prop :=
  ∀ g : Γ, diagRight m g ∘L T = T ∘L diagRight n g

/-- `Γ`-equivariance is equivalent to having every matrix entry in `L(Γ)`. -/
theorem isGammaEquiv_iff_entries_mem {m n : ℕ} (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    IsGammaEquiv T ↔ ∀ i j, entryCLM i j T ∈ groupVonNeumann Γ := by
  constructor
  · intro hT i j
    rw [mem_groupVonNeumann_iff]
    intro g
    ext f k
    have hg := congrArg (fun R => R (coordIncl n j f) i k) (hT g)
    have hcomm : diagRight n g (coordIncl n j f) = coordIncl n j (rightTranslation g f) := by
      ext r s
      by_cases hr : r = j
      · subst hr; simp
      · simp [hr]
    simpa [mul_apply_eq_comp, entryCLM_apply, hcomm] using hg
  · intro hmem g
    ext x i k
    simp only [ContinuousLinearMap.comp_apply, diagRight_apply]
    have hdx : (∑ j : Fin n, coordIncl (Γ := Γ) n j (rightTranslation g (x j))) =
        diagRight n g x := by
      ext r s
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    conv_lhs => rw [← sum_coordIncl_apply x]
    rw [← hdx, map_sum, map_sum]
    have hsumL : rightTranslation g ((∑ j : Fin n, T (coordIncl n j (x j))) i) k =
        ∑ j : Fin n, rightTranslation g (T (coordIncl n j (x j)) i) k := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
    have hsumR : (∑ j : Fin n, T (coordIncl n j (rightTranslation g (x j)))) i k =
        ∑ j : Fin n, T (coordIncl n j (rightTranslation g (x j))) i k := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rw [hsumL, hsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := congrArg (fun R => R (x j) k) ((mem_groupVonNeumann_iff Γ _).mp (hmem i j) g)
    simpa [mul_apply_eq_comp, entryCLM_apply] using hj

theorem isGammaEquiv_one {n : ℕ} : IsGammaEquiv (1 : l2Vec Γ n →L[ℂ] l2Vec Γ n) :=
  fun _ => by ext x j g; simp

theorem IsGammaEquiv.add {m n : ℕ} {S T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hS : IsGammaEquiv S) (hT : IsGammaEquiv T) : IsGammaEquiv (S + T) :=
  fun g => by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hS g, hT g]

theorem IsGammaEquiv.smul {m n : ℕ} (c : ℂ) {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hT : IsGammaEquiv T) : IsGammaEquiv (c • T) :=
  fun g => by simp [ContinuousLinearMap.smul_comp, hT g]

theorem IsGammaEquiv.comp {k m n : ℕ} {S : l2Vec Γ m →L[ℂ] l2Vec Γ k}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hS : IsGammaEquiv S) (hT : IsGammaEquiv T) : IsGammaEquiv (S ∘L T) :=
  fun g => by
    rw [← ContinuousLinearMap.comp_assoc, hS g, ContinuousLinearMap.comp_assoc, hT g,
      ← ContinuousLinearMap.comp_assoc]

theorem IsGammaEquiv.adjoint {m n : ℕ} {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hT : IsGammaEquiv T) : IsGammaEquiv T.adjoint := by
  intro g
  have h := congrArg ContinuousLinearMap.adjoint (hT g⁻¹)
  simpa [ContinuousLinearMap.adjoint_comp] using h.symm

/-! ### The unnormalized matrix trace on `M_n(L(Γ))` -/

/-- The real unnormalized trace `∑ i, Re τ(T_{i,i})` on bounded operators on `ℓ²(Γ)^n`. -/
def matrixTrace (n : ℕ) (T : l2Vec Γ n →L[ℂ] l2Vec Γ n) : ℝ :=
  (∑ i : Fin n, groupTrace (entryCLM i i T)).re

theorem matrixTrace_eq_sum_inner (n : ℕ) (T : l2Vec Γ n →L[ℂ] l2Vec Γ n) :
    matrixTrace n T = ∑ i : Fin n, (⟪stdBasis n i, T (stdBasis n i)⟫_ℂ).re := by
  simp [matrixTrace, inner_stdBasis]

@[simp]
theorem matrixTrace_zero (n : ℕ) : matrixTrace (Γ := Γ) n 0 = 0 := by
  simp [matrixTrace, entryCLM]

theorem matrixTrace_one (n : ℕ) : matrixTrace (Γ := Γ) n 1 = n := by
  have hentry : ∀ i : Fin n, entryCLM (Γ := Γ) i i 1 = leftTranslation 1 := by
    intro i
    ext f g
    simp [entryCLM]
  simp only [matrixTrace, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, groupTrace_leftTranslation, ite_true, mul_one, Complex.natCast_re]

theorem matrixTrace_add (n : ℕ) (S T : l2Vec Γ n →L[ℂ] l2Vec Γ n) :
    matrixTrace n (S + T) = matrixTrace n S + matrixTrace n T := by
  rw [matrixTrace_eq_sum_inner, matrixTrace_eq_sum_inner, matrixTrace_eq_sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_apply, inner_add_right, Complex.add_re]

/-- **Trace property (rectangular).** `tr_m(S ∘ T) = tr_n(T ∘ S)` for `Γ`-equivariant operators. -/
theorem matrixTrace_comp_comm {m n : ℕ}
    {S : l2Vec Γ n →L[ℂ] l2Vec Γ m} {T : l2Vec Γ m →L[ℂ] l2Vec Γ n}
    (hS : IsGammaEquiv S) (hT : IsGammaEquiv T) :
    matrixTrace m (S ∘L T) = matrixTrace n (T ∘L S) := by
  have hSm := (isGammaEquiv_iff_entries_mem S).mp hS
  have hTm := (isGammaEquiv_iff_entries_mem T).mp hT
  have hc : (∑ i : Fin m, groupTrace (entryCLM i i (S ∘L T))) =
      ∑ j : Fin n, groupTrace (entryCLM j j (T ∘L S)) := by
    simp only [entryCLM_comp, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact groupTrace_mul_comm (hSm i j) (hTm j i)
  exact congrArg Complex.re hc

theorem matrixTrace_adjoint_comp_self_nonneg {m n : ℕ}
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) :
    0 ≤ matrixTrace n (T.adjoint ∘L T) := by
  rw [matrixTrace_eq_sum_inner]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (T (stdBasis n i))
  change 0 ≤ RCLike.re ⟪T (stdBasis n i), T (stdBasis n i)⟫_ℂ
  rw [this]
  positivity

/-- **Faithfulness** of the matrix trace on `M_n(L(Γ))`. -/
theorem matrixTrace_adjoint_comp_self_eq_zero_iff {m n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m} (hT : IsGammaEquiv T) :
    matrixTrace n (T.adjoint ∘L T) = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hTm := (isGammaEquiv_iff_entries_mem T).mp hT
  rw [matrixTrace_eq_sum_inner] at h
  have hterm : ∀ i : Fin n, (⟪stdBasis n i, (T.adjoint ∘L T) (stdBasis n i)⟫_ℂ).re = 0 := by
    have hnn : ∀ i : Fin n, 0 ≤ (⟪stdBasis n i, (T.adjoint ∘L T) (stdBasis n i)⟫_ℂ).re := by
      intro i
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (T (stdBasis n i))
      change 0 ≤ RCLike.re ⟪T (stdBasis n i), T (stdBasis n i)⟫_ℂ
      rw [this]
      positivity
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h i (Finset.mem_univ i)
  rw [← entryCLM_eq_zero_iff]
  intro j i
  have hsum : (∑ r : Fin m, (groupTrace (star (entryCLM r i T) * entryCLM r i T)).re) = 0 := by
    have hi := hterm i
    rw [inner_stdBasis, entryCLM_comp, map_sum, Complex.re_sum] at hi
    simpa [entryCLM_star] using hi
  have hnn' : ∀ r : Fin m, 0 ≤ (groupTrace (star (entryCLM r i T) * entryCLM r i T)).re :=
    fun r => (RCLike.nonneg_iff.mp (groupTrace_star_mul_self_nonneg (entryCLM r i T))).1
  have hjre : (groupTrace (star (entryCLM j i T) * entryCLM j i T)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnn' r)).mp hsum j (Finset.mem_univ j)
  have hjim : (groupTrace (star (entryCLM j i T) * entryCLM j i T)).im = 0 :=
    (RCLike.nonneg_iff.mp (groupTrace_star_mul_self_nonneg (entryCLM j i T))).2
  exact (groupTrace_star_mul_self_eq_zero_iff (hTm j i)).mp (Complex.ext hjre hjim)

/-! ### Closed `Γ`-invariant submodules and Murray–von Neumann dimension -/

/-- A Hilbert `L(Γ)`-submodule of `ℓ²(Γ)^n`: a closed submodule invariant under `diagRight`. -/
def IsL2Module {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) : Prop :=
  IsClosed (V : Set (l2Vec Γ n)) ∧ ∀ g : Γ, ∀ x ∈ V, diagRight n g x ∈ V

omit [Group Γ] in
private theorem hasOrthogonalProjection_of_isClosed {n : ℕ}
    {V : Submodule ℂ (l2Vec Γ n)} (hV : IsClosed (V : Set (l2Vec Γ n))) :
    V.HasOrthogonalProjection :=
  letI : CompleteSpace V := hV.isComplete.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace V

omit [Group Γ] in
private lemma orthogonal_topologicalClosure {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) :
    V.topologicalClosureᗮ = Vᗮ := by
  refine le_antisymm (Submodule.orthogonal_le V.le_topologicalClosure) ?_
  intro y hy x hx
  have hcl : IsClosed ((fun z => ⟪z, y⟫_ℂ) ⁻¹' {0}) :=
    isClosed_singleton.preimage (continuous_id.inner continuous_const)
  exact closure_minimal (fun z hz => hy z hz) hcl hx

/-- Orthogonal projection onto the topological closure of `V ⊆ ℓ²(Γ)^n`. -/
def l2Proj {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) : l2Vec Γ n →L[ℂ] l2Vec Γ n :=
  letI : CompleteSpace V.topologicalClosure :=
    V.isClosed_topologicalClosure.isComplete.completeSpace_coe
  letI : V.topologicalClosure.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace V.topologicalClosure
  V.topologicalClosure.starProjection

omit [Group Γ] in
theorem l2Proj_eq_starProjection {n : ℕ} (V : Submodule ℂ (l2Vec Γ n))
    (hV : IsClosed (V : Set (l2Vec Γ n))) [V.HasOrthogonalProjection] :
    l2Proj V = V.starProjection := by
  have hcl : V.topologicalClosure = V := hV.submodule_topologicalClosure_eq
  let _ : V.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed V.isClosed_topologicalClosure
  refine ContinuousLinearMap.ext fun x => ?_
  change V.topologicalClosure.starProjection x = V.starProjection x
  have hmem : V.topologicalClosure.starProjection x ∈ V := by
    have hm := V.topologicalClosure.starProjection_apply_mem x
    exact (SetLike.ext_iff.mp hcl _).mp hm
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw =>
    V.topologicalClosure.starProjection_inner_eq_zero x w (by rwa [hcl])).symm

omit [Group Γ] in
theorem l2Proj_topologicalClosure {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) :
    l2Proj V.topologicalClosure = l2Proj V := by
  have hcl : V.topologicalClosure.topologicalClosure = V.topologicalClosure :=
    V.isClosed_topologicalClosure.submodule_topologicalClosure_eq
  let _ : V.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed V.isClosed_topologicalClosure
  let _ : V.topologicalClosure.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed V.topologicalClosure.isClosed_topologicalClosure
  refine ContinuousLinearMap.ext fun x => ?_
  change V.topologicalClosure.topologicalClosure.starProjection x =
    V.topologicalClosure.starProjection x
  have hmem : V.topologicalClosure.topologicalClosure.starProjection x ∈
      V.topologicalClosure := by
    have hm := V.topologicalClosure.topologicalClosure.starProjection_apply_mem x
    exact (SetLike.ext_iff.mp hcl _).mp hm
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw =>
    V.topologicalClosure.topologicalClosure.starProjection_inner_eq_zero x w
      (by rwa [hcl])).symm

omit [Group Γ] in
theorem adjoint_starProjection {n : ℕ} (V : Submodule ℂ (l2Vec Γ n))
    [V.HasOrthogonalProjection] :
    V.starProjection.adjoint = V.starProjection := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact V.inner_starProjection_left_eq_right

theorem starProjection_isGammaEquiv {n : ℕ} {V : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) [V.HasOrthogonalProjection] :
    IsGammaEquiv V.starProjection := by
  have horth : ∀ g : Γ, ∀ y ∈ Vᗮ, diagRight n g y ∈ Vᗮ := by
    intro g y hy x hx
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_diagRight]
    exact hy _ (hV.2 g⁻¹ x hx)
  intro g
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hV.2 g _ (V.starProjection_apply_mem x)) fun w hw => ?_
  have hsub : diagRight n g x - diagRight n g (V.starProjection x) ∈ Vᗮ := by
    rw [← map_sub]
    exact horth g _ (V.sub_starProjection_mem_orthogonal x)
  exact inner_eq_zero_symm.mp (hsub w hw)

theorem isL2Module_bot {n : ℕ} : IsL2Module (⊥ : Submodule ℂ (l2Vec Γ n)) :=
  ⟨isClosed_singleton, fun _ _ hx => by simp_all⟩

theorem isL2Module_top {n : ℕ} : IsL2Module (⊤ : Submodule ℂ (l2Vec Γ n)) :=
  ⟨isClosed_univ, fun _ _ _ => trivial⟩

theorem IsL2Module.orthogonal {n : ℕ} {V : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) : IsL2Module Vᗮ :=
  ⟨V.isClosed_orthogonal, fun g y hy x hx => by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_diagRight]
    exact hy _ (hV.2 g⁻¹ x hx)⟩

theorem IsL2Module.inf {n : ℕ} {V W : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) (hW : IsL2Module W) : IsL2Module (V ⊓ W) :=
  ⟨hV.1.inter hW.1, fun g x hx => ⟨hV.2 g x hx.1, hW.2 g x hx.2⟩⟩

theorem IsL2Module.closure_sup {n : ℕ} {V W : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) (hW : IsL2Module W) : IsL2Module (V ⊔ W).topologicalClosure := by
  refine ⟨(V ⊔ W).isClosed_topologicalClosure, fun g x hx => ?_⟩
  have hsub : ((V ⊔ W : Submodule ℂ (l2Vec Γ n)) : Set (l2Vec Γ n)) ⊆
      (diagRight n g) ⁻¹' (V ⊔ W).topologicalClosure := by
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨v, hv, w, hw, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_sup.mpr ⟨_, hV.2 g v hv, _, hW.2 g w hw, (map_add _ _ _).symm⟩)
  exact closure_minimal hsub
    ((V ⊔ W).isClosed_topologicalClosure.preimage (diagRight n g).continuous) hx

theorem IsL2Module.ker {m n : ℕ} {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hT : IsGammaEquiv T) : IsL2Module T.ker := by
  refine ⟨T.isClosed_ker, fun g x hx => ?_⟩
  change T (diagRight n g x) = 0
  have h := congrArg (fun R => R x) (hT g)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h, (show T x = 0 from hx), map_zero]

theorem IsL2Module.closure_range {m n : ℕ} {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hT : IsGammaEquiv T) : IsL2Module T.range.topologicalClosure := by
  refine ⟨T.range.isClosed_topologicalClosure, fun g x hx => ?_⟩
  have hsub : (T.range : Set (l2Vec Γ m)) ⊆ (diagRight m g) ⁻¹' T.range.topologicalClosure := by
    rintro _ ⟨y, rfl⟩
    apply Submodule.le_topologicalClosure
    have h := congrArg (fun R => R y) (hT g)
    exact ⟨diagRight n g y, by simpa using h.symm⟩
  exact closure_minimal hsub
    (T.range.isClosed_topologicalClosure.preimage (diagRight m g).continuous) hx

theorem IsL2Module.closure_map {m n : ℕ} {T : l2Vec Γ n →L[ℂ] l2Vec Γ m}
    (hT : IsGammaEquiv T) {V : Submodule ℂ (l2Vec Γ n)} (hV : IsL2Module V) :
    IsL2Module (V.map T.toLinearMap).topologicalClosure := by
  refine ⟨(V.map T.toLinearMap).isClosed_topologicalClosure, fun g x hx => ?_⟩
  have hsub : (V.map T.toLinearMap : Set (l2Vec Γ m)) ⊆
      (diagRight m g) ⁻¹' (V.map T.toLinearMap).topologicalClosure := by
    rintro _ ⟨y, hy, rfl⟩
    apply Submodule.le_topologicalClosure
    have h := congrArg (fun R => R y) (hT g)
    exact ⟨diagRight n g y, hV.2 g y hy, by simpa using h.symm⟩
  exact closure_minimal hsub
    ((V.map T.toLinearMap).isClosed_topologicalClosure.preimage (diagRight m g).continuous) hx

theorem IsL2Module.closure_iSup {n : ℕ} {V : ℕ → Submodule ℂ (l2Vec Γ n)}
    (hV : ∀ k, IsL2Module (V k)) : IsL2Module (⨆ k, V k).topologicalClosure := by
  refine ⟨(⨆ k, V k).isClosed_topologicalClosure, fun g x hx => ?_⟩
  have hle : ⨆ k, V k ≤ (⨆ k, V k).comap (diagRight n g).toLinearMap :=
    iSup_le fun k z hz => Submodule.mem_iSup_of_mem k ((hV k).2 g z hz)
  have hsub : ((⨆ k, V k : Submodule ℂ (l2Vec Γ n)) : Set (l2Vec Γ n)) ⊆
      (diagRight n g) ⁻¹' (⨆ k, V k).topologicalClosure := fun y hy =>
    Submodule.le_topologicalClosure _ (hle hy)
  exact closure_minimal hsub
    ((⨆ k, V k).isClosed_topologicalClosure.preimage (diagRight n g).continuous) hx

theorem IsL2Module.iInf {n : ℕ} {V : ℕ → Submodule ℂ (l2Vec Γ n)}
    (hV : ∀ k, IsL2Module (V k)) : IsL2Module (⨅ k, V k) := by
  refine ⟨?_, fun g x hx =>
    (Submodule.mem_iInf _).mpr fun k => (hV k).2 g x ((Submodule.mem_iInf _).mp hx k)⟩
  have : ((⨅ k, V k : Submodule ℂ (l2Vec Γ n)) : Set (l2Vec Γ n)) = ⋂ k, (V k : Set _) := by
    ext x; simp
  rw [this]
  exact isClosed_iInter fun k => (hV k).1

/-- The Murray–von Neumann dimension `dim_{L(Γ)}(V)` of a submodule `V ⊆ ℓ²(Γ)^n`, defined as the
unnormalized matrix trace of the orthogonal projection onto its topological closure. -/
def l2Dim {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) : ℝ :=
  matrixTrace n (l2Proj V)

theorem l2Dim_topologicalClosure {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) :
    l2Dim V.topologicalClosure = l2Dim V := by
  simp [l2Dim, l2Proj_topologicalClosure]

theorem l2Dim_eq_matrixTrace_starProjection {n : ℕ} (V : Submodule ℂ (l2Vec Γ n))
    (hV : IsClosed (V : Set (l2Vec Γ n))) [V.HasOrthogonalProjection] :
    l2Dim V = matrixTrace n V.starProjection := by
  simp [l2Dim, l2Proj_eq_starProjection V hV]

@[simp]
theorem l2Dim_bot {n : ℕ} : l2Dim (⊥ : Submodule ℂ (l2Vec Γ n)) = 0 := by
  rw [l2Dim_eq_matrixTrace_starProjection ⊥ isClosed_singleton, Submodule.starProjection_bot,
    matrixTrace_zero]

@[simp]
theorem l2Dim_top {n : ℕ} : l2Dim (⊤ : Submodule ℂ (l2Vec Γ n)) = n := by
  rw [l2Dim_eq_matrixTrace_starProjection ⊤ isClosed_univ, Submodule.starProjection_top',
    matrixTrace_one]

theorem l2Dim_nonneg {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) : 0 ≤ l2Dim V := by
  let _ : V.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed V.isClosed_topologicalClosure
  rw [← l2Dim_topologicalClosure,
    l2Dim_eq_matrixTrace_starProjection _ V.isClosed_topologicalClosure]
  have hid : V.topologicalClosure.starProjection.adjoint ∘L V.topologicalClosure.starProjection =
      V.topologicalClosure.starProjection := by
    rw [adjoint_starProjection]
    exact V.topologicalClosure.isIdempotentElem_starProjection
  rw [← hid]
  exact matrixTrace_adjoint_comp_self_nonneg _

/-- Orthogonal complement formula: `dim_{L(Γ)}(V) + dim_{L(Γ)}(Vᗮ) = n`. -/
theorem l2Dim_add_orthogonal {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) :
    l2Dim V + l2Dim Vᗮ = n := by
  let _ : V.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed V.isClosed_topologicalClosure
  rw [← l2Dim_topologicalClosure,
    l2Dim_eq_matrixTrace_starProjection _ V.isClosed_topologicalClosure,
    ← orthogonal_topologicalClosure V,
    l2Dim_eq_matrixTrace_starProjection _ V.topologicalClosure.isClosed_orthogonal,
    Submodule.starProjection_orthogonal', ← matrixTrace_add, add_sub_cancel, matrixTrace_one]

theorem l2Dim_le {n : ℕ} (V : Submodule ℂ (l2Vec Γ n)) : l2Dim V ≤ n := by
  linarith [l2Dim_add_orthogonal V, l2Dim_nonneg Vᗮ]

/-- **Faithfulness.** A submodule `V ⊆ ℓ²(Γ)^n` with `IsL2Module V.topologicalClosure` has
dimension `0` if and only if it is trivial. -/
theorem l2Dim_eq_zero_iff {n : ℕ} {V : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V.topologicalClosure) :
    l2Dim V = 0 ↔ V = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  let _ : V.topologicalClosure.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed hV.1
  rw [← l2Dim_topologicalClosure, l2Dim_eq_matrixTrace_starProjection _ hV.1] at h
  have hid : V.topologicalClosure.starProjection.adjoint ∘L V.topologicalClosure.starProjection =
      V.topologicalClosure.starProjection := by
    rw [adjoint_starProjection]
    exact V.topologicalClosure.isIdempotentElem_starProjection
  rw [← hid] at h
  have hP0 : V.topologicalClosure.starProjection = 0 :=
    (matrixTrace_adjoint_comp_self_eq_zero_iff (starProjection_isGammaEquiv hV)).mp h
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ V.topologicalClosure := Submodule.le_topologicalClosure V hx
  have := V.topologicalClosure.starProjection_eq_self_iff.mpr hx'
  rw [hP0, zero_apply] at this
  exact this.symm

theorem l2Dim_eq_nat_iff {n : ℕ} {V : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) :
    l2Dim V = n ↔ V = ⊤ := by
  have hsum := l2Dim_add_orthogonal V
  have hiff : l2Dim V = n ↔ l2Dim Vᗮ = 0 := by constructor <;> intro h <;> linarith
  have hcl : Vᗮ.topologicalClosure = Vᗮ := V.isClosed_orthogonal.submodule_topologicalClosure_eq
  rw [hiff, l2Dim_eq_zero_iff (by rw [hcl]; exact hV.orthogonal)]
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV.1
  constructor
  · intro h
    rw [← Submodule.orthogonal_orthogonal V, h, Submodule.bot_orthogonal_eq_top]
  · intro h
    rw [h, Submodule.top_orthogonal_eq_bot]

/-- Orthogonal additivity for nested closed submodules: `V ≤ W` implies
`dim(V) + dim(W ⊓ Vᗮ) = dim(W)`. -/
theorem l2Dim_add_inf_orthogonal {n : ℕ} {V W : Submodule ℂ (l2Vec Γ n)}
    (hV : IsClosed (V : Set (l2Vec Γ n))) (hW : IsClosed (W : Set (l2Vec Γ n))) (hVW : V ≤ W) :
    l2Dim V + l2Dim (W ⊓ Vᗮ) = l2Dim W := by
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV
  let _ : W.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hW
  let _ : (W ⊓ Vᗮ).HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed (hW.inter V.isClosed_orthogonal)
  have hPeq : W.starProjection = V.starProjection + (W ⊓ Vᗮ).starProjection := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [add_apply]
    have hmem : V.starProjection x + (W ⊓ Vᗮ).starProjection x ∈ W :=
      add_mem (hVW (V.starProjection_apply_mem x)) ((W ⊓ Vᗮ).starProjection_apply_mem x).1
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => ?_
    have hsplit : w = V.starProjection w + Vᗮ.starProjection w :=
      (V.starProjection_add_starProjection_orthogonal w).symm
    have hw1 : V.starProjection w ∈ V := V.starProjection_apply_mem w
    have hw2 : Vᗮ.starProjection w ∈ W ⊓ Vᗮ := by
      refine ⟨?_, Vᗮ.starProjection_apply_mem w⟩
      have : Vᗮ.starProjection w = w - V.starProjection w := by
        rw [Submodule.starProjection_orthogonal']; simp
      rw [this]
      exact sub_mem hw (hVW hw1)
    have h1 : ⟪x - (V.starProjection x + (W ⊓ Vᗮ).starProjection x), V.starProjection w⟫_ℂ = 0 := by
      have hrw : x - (V.starProjection x + (W ⊓ Vᗮ).starProjection x) =
          (x - V.starProjection x) - (W ⊓ Vᗮ).starProjection x := by abel
      rw [hrw, inner_sub_left, V.starProjection_inner_eq_zero x _ hw1, zero_sub, neg_eq_zero]
      exact inner_eq_zero_symm.mp (((W ⊓ Vᗮ).starProjection_apply_mem x).2 _ hw1)
    have h2 : ⟪x - (V.starProjection x + (W ⊓ Vᗮ).starProjection x), Vᗮ.starProjection w⟫_ℂ = 0 := by
      have hrw : x - (V.starProjection x + (W ⊓ Vᗮ).starProjection x) =
          (x - (W ⊓ Vᗮ).starProjection x) - V.starProjection x := by abel
      rw [hrw, inner_sub_left, (W ⊓ Vᗮ).starProjection_inner_eq_zero x _ hw2, zero_sub, neg_eq_zero]
      exact hw2.2 _ (V.starProjection_apply_mem x)
    rw [hsplit, inner_add_right, h1, h2, add_zero]
  rw [l2Dim_eq_matrixTrace_starProjection V hV,
    l2Dim_eq_matrixTrace_starProjection (W ⊓ Vᗮ) (hW.inter V.isClosed_orthogonal),
    l2Dim_eq_matrixTrace_starProjection W hW, hPeq, matrixTrace_add]

theorem l2Dim_mono {n : ℕ} {V W : Submodule ℂ (l2Vec Γ n)} (hVW : V ≤ W) :
    l2Dim V ≤ l2Dim W := by
  have hcl : V.topologicalClosure ≤ W.topologicalClosure :=
    Submodule.topologicalClosure_mono hVW
  have h := l2Dim_add_inf_orthogonal V.isClosed_topologicalClosure W.isClosed_topologicalClosure hcl
  rw [l2Dim_topologicalClosure, l2Dim_topologicalClosure] at h
  linarith [l2Dim_nonneg (W.topologicalClosure ⊓ V.topologicalClosureᗮ)]

/-! ### Rank–nullity via bounded resolvent approximations -/

omit [Group Γ] in
private lemma norm_mul_le_of_coercive {n : ℕ} {T : l2Vec Γ n →L[ℂ] l2Vec Γ n}
    {ε : ℝ} (hcoerc : ∀ x, ε * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) (x : l2Vec Γ n) :
    ε * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hcs : (⟪x, T x⟫_ℂ).re ≤ ‖x‖ * ‖T x‖ :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_norm x (T x))
    nlinarith [hcoerc x]

omit [Group Γ] in
private lemma isUnit_adjoint_comp_self_add_smul {m n : ℕ}
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (T.adjoint ∘L T + (ε : ℂ) • (1 : l2Vec Γ n →L[ℂ] l2Vec Γ n)) := by
  set Aε : l2Vec Γ n →L[ℂ] l2Vec Γ n := T.adjoint ∘L T + (ε : ℂ) • 1
  have hcoerc : ∀ x, ε * ‖x‖ ^ 2 ≤ (⟪x, Aε x⟫_ℂ).re := by
    intro x
    have h1 : ⟪x, Aε x⟫_ℂ = ⟪T x, T x⟫_ℂ + (ε : ℂ) * ⟪x, x⟫_ℂ := by
      change ⟪x, T.adjoint (T x) + (ε : ℂ) • x⟫_ℂ = _
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    rw [h1, Complex.add_re, Complex.re_ofReal_mul]
    have hTsq : (⟪T x, T x⟫_ℂ).re = ‖T x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
    have hxsq : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [hTsq, hxsq]
    nlinarith [sq_nonneg ‖T x‖]
  have hbound : ∀ x, ε * ‖x‖ ≤ ‖Aε x‖ := norm_mul_le_of_coercive hcoerc
  have hinj : Function.Injective Aε := by
    intro x y hxy
    have h := hbound (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hclosed : IsClosed (Aε.range : Set (l2Vec Γ n)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * δ) (mul_pos hε hδ)
      refine ⟨N, fun a ha b hb => ?_⟩
      have hd := hbound (x a - x b)
      have hdist : ‖Aε (x a - x b)‖ < ε * δ := by
        rw [map_sub]
        change ‖(Aε : l2Vec Γ n →ₗ[ℂ] l2Vec Γ n) (x a) -
          (Aε : l2Vec Γ n →ₗ[ℂ] l2Vec Γ n) (x b)‖ < ε * δ
        rw [hx a, hx b, ← dist_eq_norm]
        exact hN a ha b hb
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hAεx0 : Tendsto (fun k => Aε (x k)) atTop (nhds (Aε x0)) :=
      (Aε.continuous.tendsto x0).comp hx0
    have hux : (fun k => Aε (x k)) = u := funext hx
    have heq : Aε x0 = y := tendsto_nhds_unique hAεx0 (hux.symm ▸ hlim)
    exact ⟨x0, heq⟩
  have hself : Aε.adjoint = Aε := by
    have hsmul : ((ε : ℂ) • (1 : l2Vec Γ n →L[ℂ] l2Vec Γ n)).adjoint = (ε : ℂ) • 1 := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one, Complex.star_def,
        Complex.conj_ofReal]
    have hsmulR : (ε • (1 : l2Vec Γ n →L[ℂ] l2Vec Γ n)) = (ε : ℂ) • 1 := by
      ext x j g
      change ε • (x j g) = (ε : ℂ) * (x j g)
      rw [Complex.real_smul]
    rw [show Aε = T.adjoint ∘L T + (ε : ℂ) • 1 from rfl, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hsmul]
  have hsurj : Function.Surjective Aε := by
    change Function.Surjective (Aε : l2Vec Γ n →ₗ[ℂ] l2Vec Γ n)
    rw [← LinearMap.range_eq_top]
    have horth : Aε.rangeᗮ = ⊥ := by
      rw [Aε.orthogonal_range, hself]
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun hx => hinj (by simpa using hx), fun hx => by simp [hx]⟩
    rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      horth, Submodule.bot_orthogonal_eq_top]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

private lemma tendsto_resolvent_trace {m n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m} :
    let A := T.adjoint ∘L T
    let S : ℕ → (l2Vec Γ n →L[ℂ] l2Vec Γ n) := fun k =>
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      let hε : 0 < ε := by positivity
      let u := (isUnit_adjoint_comp_self_add_smul T hε).unit
      ((u⁻¹ : (l2Vec Γ n →L[ℂ] l2Vec Γ n)ˣ) : l2Vec Γ n →L[ℂ] l2Vec Γ n) ∘L A
    Tendsto (fun k => matrixTrace n (S k)) atTop (nhds ((n : ℝ) - l2Dim T.ker)) := by
  intro A S
  have hAself : A.adjoint = A := by
    simp [A, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hkerA : A.ker = T.ker := ContinuousLinearMap.ker_adjoint_comp_self T
  have hclA : A.range.topologicalClosure = T.kerᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, A.orthogonal_range, hAself, hkerA]
  let _ : T.ker.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed T.isClosed_ker
  have hSnorm : ∀ k (x : l2Vec Γ n), ‖S k x‖ ≤ ‖x‖ := by
    intro k x
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set Aε : l2Vec Γ n →L[ℂ] l2Vec Γ n := A + (ε : ℂ) • 1
    set u := (isUnit_adjoint_comp_self_add_smul T hε).unit
    let invAε : l2Vec Γ n →L[ℂ] l2Vec Γ n := u⁻¹.val
    set y := invAε x
    have hL : invAε ∘L Aε = 1 := u.inv_mul
    have hR : Aε ∘L invAε = 1 := u.mul_inv
    have hcomm : A ∘L invAε = invAε ∘L A := by
      have h1 : Aε ∘L A = A ∘L Aε := by
        ext z j g
        simp [Aε]
        congr 1
      have hstep1 : invAε ∘L Aε ∘L A ∘L invAε = A ∘L invAε := by
        rw [← ContinuousLinearMap.comp_assoc invAε Aε, hL]; ext z; simp
      have hstep2 : invAε ∘L A ∘L Aε ∘L invAε = invAε ∘L A := by
        rw [hR]; ext z; simp
      rw [← hstep1, ← hstep2]
      rw [← ContinuousLinearMap.comp_assoc Aε A invAε, h1,
        ContinuousLinearMap.comp_assoc]
    have hSk : S k x = A y := by
      change (invAε ∘L A) x = A (invAε x)
      rw [← hcomm]; rfl
    have hx : x = A y + (ε : ℂ) • y := by
      have := congrArg (fun R => R x) hR
      simpa [Aε, y] using this.symm
    have hre : 0 ≤ (⟪A y, (ε : ℂ) • y⟫_ℂ).re := by
      rw [inner_smul_right, Complex.re_ofReal_mul]
      have hAy : ⟪A y, y⟫_ℂ = ⟪T y, T y⟫_ℂ := by
        change ⟪(T.adjoint ∘L T) y, y⟫_ℂ = _
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      rw [hAy]
      have hTsq : (⟪T y, T y⟫_ℂ).re = ‖T y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T y)
      rw [hTsq]
      positivity
    have hsq : ‖x‖ ^ 2 = ‖A y‖ ^ 2 + 2 * (⟪A y, (ε : ℂ) • y⟫_ℂ).re + ‖(ε : ℂ) • y‖ ^ 2 := by
      rw [hx]
      exact norm_add_sq (𝕜 := ℂ) (A y) ((ε : ℂ) • y)
    rw [hSk]
    nlinarith [norm_nonneg (A y), norm_nonneg x, sq_nonneg ‖(ε : ℂ) • y‖]
  have hSconv : ∀ x : l2Vec Γ n,
      Tendsto (fun k => S k x) atTop (nhds (T.kerᗮ.starProjection x)) := by
    intro x
    set u := T.kerᗮ.starProjection x
    set v := T.ker.starProjection x
    have hxsplit : x = u + v := by
      simp [u, v, add_comm]
    have hvker : v ∈ T.ker := T.ker.starProjection_apply_mem x
    have hSv : ∀ k, S k v = 0 := by
      intro k
      have hAv : A v = 0 := by
        have : v ∈ A.ker := by rw [hkerA]; exact hvker
        exact this
      show (S k) v = 0
      simp only [S, ContinuousLinearMap.comp_apply, hAv, map_zero]
    have hSrange : ∀ k (y : l2Vec Γ n),
        ‖S k (A y) - A y‖ ≤ (1 / ((k : ℝ) + 1)) * ‖y‖ := by
      intro k y
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      set Aε : l2Vec Γ n →L[ℂ] l2Vec Γ n := A + (ε : ℂ) • 1
      set uu := (isUnit_adjoint_comp_self_add_smul T hε).unit
      let invAε : l2Vec Γ n →L[ℂ] l2Vec Γ n := uu⁻¹.val
      have hL : invAε ∘L Aε = 1 := uu.inv_mul
      have hdiff : S k (A y) - A y = -(ε : ℂ) • S k y := by
        have h2 : S k (A y) + (ε : ℂ) • S k y = A y := by
          have hsub : (invAε ∘L Aε ∘L A) y = A y := by
            rw [← ContinuousLinearMap.comp_assoc, hL]; simp
          change invAε (A (A y) + (ε : ℂ) • A y) = A y at hsub
          rw [map_add, map_smul] at hsub
          exact hsub
        have h3 : S k (A y) - A y = S k (A y) - (S k (A y) + (ε : ℂ) • S k y) := by rw [h2]
        rw [h3, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
      rw [hdiff, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (hSnorm k y) hε.le
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have humem : u ∈ closure (A.range : Set (l2Vec Γ n)) := by
      change u ∈ A.range.topologicalClosure
      rw [hclA]; exact T.kerᗮ.starProjection_apply_mem x
    rw [Metric.mem_closure_iff] at humem
    obtain ⟨z, ⟨y, rfl⟩, hy⟩ := humem (δ / 3) (by positivity)
    have hεlim : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * ‖y‖) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖y‖)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hεlim) (δ / 3) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, hxsplit, map_add, hSv k, add_zero]
    have htri : ‖S k u - u‖ ≤ ‖S k (u - A y)‖ + ‖S k (A y) - A y‖ + ‖A y - u‖ := by
      have : S k u - u = S k (u - A y) + (S k (A y) - A y) + (A y - u) := by
        rw [map_sub]; abel
      rw [this]
      have h12 := norm_add_le (S k (u - A y)) (S k (A y) - A y)
      have h123 := norm_add_le (S k (u - A y) + (S k (A y) - A y)) (A y - u)
      linarith
    have h1 : ‖S k (u - A y)‖ < δ / 3 := by
      calc ‖S k (u - A y)‖ ≤ ‖u - A y‖ := hSnorm k _
        _ = dist u (A y) := (dist_eq_norm _ _).symm
        _ < δ / 3 := hy
    have h2 : ‖S k (A y) - A y‖ < δ / 3 := by
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
      exact lt_of_le_of_lt (hSrange k y) hk'
    have h3 : ‖A y - u‖ < δ / 3 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hy
    linarith
  have htr : Tendsto (fun k => matrixTrace n (S k)) atTop
      (nhds (matrixTrace n T.kerᗮ.starProjection)) := by
    simp only [matrixTrace_eq_sum_inner]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_re.tendsto _).comp
      ((continuous_const.inner continuous_id).tendsto _ |>.comp (hSconv (stdBasis n i)))
  have hlimval : matrixTrace n T.kerᗮ.starProjection = (n : ℝ) - l2Dim T.ker := by
    rw [← l2Dim_eq_matrixTrace_starProjection _ T.ker.isClosed_orthogonal]
    linarith [l2Dim_add_orthogonal T.ker]
  rw [hlimval] at htr
  exact htr

/-- **Rank–nullity (ambient form).** For any `Γ`-equivariant bounded operator
`T : ℓ²(Γ)^n → ℓ²(Γ)^m`, `dim_{L(Γ)}(ker T) + dim_{L(Γ)}(im T) = n`. -/
theorem l2Dim_ker_add_range {m n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m} (hT : IsGammaEquiv T) :
    l2Dim T.ker + l2Dim T.range = n := by
  let A := T.adjoint ∘L T
  let B := T ∘L T.adjoint
  let S : ℕ → (l2Vec Γ n →L[ℂ] l2Vec Γ n) := fun k =>
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    let hε : 0 < ε := by positivity
    let u := (isUnit_adjoint_comp_self_add_smul T hε).unit
    ((u⁻¹ : (l2Vec Γ n →L[ℂ] l2Vec Γ n)ˣ) : l2Vec Γ n →L[ℂ] l2Vec Γ n) ∘L A
  let R : ℕ → (l2Vec Γ m →L[ℂ] l2Vec Γ m) := fun k =>
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    let hε : 0 < ε := by positivity
    let v := (isUnit_adjoint_comp_self_add_smul T.adjoint hε).unit
    ((v⁻¹ : (l2Vec Γ m →L[ℂ] l2Vec Γ m)ˣ) : l2Vec Γ m →L[ℂ] l2Vec Γ m) ∘L
      (T.adjoint.adjoint ∘L T.adjoint)
  have hSR : ∀ k, matrixTrace n (S k) = matrixTrace m (R k) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set Aε : l2Vec Γ n →L[ℂ] l2Vec Γ n := A + (ε : ℂ) • 1
    set Bε : l2Vec Γ m →L[ℂ] l2Vec Γ m := B + (ε : ℂ) • 1
    let u := (isUnit_adjoint_comp_self_add_smul T hε).unit
    let v := (isUnit_adjoint_comp_self_add_smul T.adjoint hε).unit
    let invAε : l2Vec Γ n →L[ℂ] l2Vec Γ n := u⁻¹.val
    let invBε : l2Vec Γ m →L[ℂ] l2Vec Γ m := v⁻¹.val
    have hBε_eq : T.adjoint.adjoint ∘L T.adjoint + (ε : ℂ) • 1 = Bε := by
      rw [ContinuousLinearMap.adjoint_adjoint]
    have hvL : invBε ∘L Bε = 1 := by
      rw [← hBε_eq]
      exact v.inv_mul
    have huL : invAε ∘L Aε = 1 := u.inv_mul
    have huR : Aε ∘L invAε = 1 := u.mul_inv
    have hAεeq : IsGammaEquiv Aε := (hT.adjoint.comp hT).add (isGammaEquiv_one.smul _)
    have hinvAeq : IsGammaEquiv invAε := by
      intro g
      have h1 : invAε ∘L Aε ∘L diagRight n g ∘L invAε = diagRight n g ∘L invAε := by
        rw [← ContinuousLinearMap.comp_assoc invAε Aε, huL]
        ext x; simp
      have h2 : invAε ∘L diagRight n g ∘L Aε ∘L invAε = invAε ∘L diagRight n g := by
        rw [huR]; ext x; simp
      rw [← h1, ← h2]
      have hc : Aε ∘L diagRight n g ∘L invAε = diagRight n g ∘L Aε ∘L invAε := by
        rw [← ContinuousLinearMap.comp_assoc Aε (diagRight n g) invAε, ← hAεeq g,
          ContinuousLinearMap.comp_assoc]
      rw [hc]
    have hinter : invBε ∘L T = T ∘L invAε := by
      have hTA : Bε ∘L T = T ∘L Aε := by
        ext x j g
        simp [Aε, Bε, A, B]
      have h1 : invBε ∘L T ∘L Aε ∘L invAε = invBε ∘L T := by
        rw [huR]; ext x; simp
      have h2 : invBε ∘L Bε ∘L T ∘L invAε = T ∘L invAε := by
        rw [← ContinuousLinearMap.comp_assoc invBε Bε, hvL]; ext x; simp
      rw [← h1, ← h2]
      rw [← ContinuousLinearMap.comp_assoc T Aε invAε, ← hTA,
        ContinuousLinearMap.comp_assoc]
    have hSeq : S k = (invAε ∘L T.adjoint) ∘L T := by
      change invAε ∘L (T.adjoint ∘L T) = (invAε ∘L T.adjoint) ∘L T
      rw [ContinuousLinearMap.comp_assoc]
    have hReq : R k = T ∘L (invAε ∘L T.adjoint) := by
      change invBε ∘L (T.adjoint.adjoint ∘L T.adjoint) = T ∘L (invAε ∘L T.adjoint)
      rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc,
        hinter, ContinuousLinearMap.comp_assoc]
    rw [hSeq, hReq]
    exact matrixTrace_comp_comm (hinvAeq.comp hT.adjoint) hT
  have hlimS : Tendsto (fun k => matrixTrace n (S k)) atTop (nhds ((n : ℝ) - l2Dim T.ker)) :=
    tendsto_resolvent_trace
  have hlimR : Tendsto (fun k => matrixTrace m (R k)) atTop (nhds ((m : ℝ) - l2Dim T.adjoint.ker)) :=
    tendsto_resolvent_trace
  have heq := tendsto_nhds_unique hlimS (by simpa [hSR] using hlimR)
  have hrange : (m : ℝ) - l2Dim T.adjoint.ker = l2Dim T.range := by
    rw [← T.orthogonal_range]
    linarith [l2Dim_add_orthogonal T.range]
  linarith

/-- **Rank–nullity on a Hilbert `L(Γ)`-submodule.** For `Γ`-equivariant `T` and `IsL2Module V`,
`dim_{L(Γ)}(V ⊓ ker T) + dim_{L(Γ)}(T '' V) = dim_{L(Γ)}(V)`. -/
theorem l2Dim_rank_nullity {m n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m} (hT : IsGammaEquiv T)
    {V : Submodule ℂ (l2Vec Γ n)} (hV : IsL2Module V) :
    l2Dim (V ⊓ T.ker) + l2Dim (V.map T.toLinearMap) = l2Dim V := by
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV.1
  let T' : l2Vec Γ n →L[ℂ] l2Vec Γ m := T ∘L V.starProjection
  have hT' : IsGammaEquiv T' := hT.comp (starProjection_isGammaEquiv hV)
  have hrn := l2Dim_ker_add_range hT'
  have hrange : T'.range = V.map T.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨V.starProjection x, V.starProjection_apply_mem x, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simp [T', V.starProjection_eq_self_iff.mpr hx]⟩
  have hker : T'.ker = Vᗮ ⊔ (V ⊓ T.ker) := by
    ext x
    constructor
    · intro hx
      have hsplit : x = Vᗮ.starProjection x + V.starProjection x := by
        simp [add_comm]
      rw [hsplit]
      refine Submodule.mem_sup.mpr ⟨Vᗮ.starProjection x, Vᗮ.starProjection_apply_mem x,
        V.starProjection x, ⟨V.starProjection_apply_mem x, hx⟩, rfl⟩
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      change T (V.starProjection (a + b)) = 0
      have ha0 : V.starProjection a = 0 := by
        have : a ∈ V.starProjection.ker := by rw [V.ker_starProjection]; exact ha
        exact this
      rw [map_add, ha0, zero_add, V.starProjection_eq_self_iff.mpr hb.1, show T b = 0 from hb.2]
  have hker_dim : l2Dim T'.ker = l2Dim Vᗮ + l2Dim (V ⊓ T.ker) := by
    have h1 := l2Dim_add_inf_orthogonal V.isClosed_orthogonal T'.isClosed_ker
      (by rw [hker]; exact le_sup_left)
    have hinf : T'.ker ⊓ Vᗮᗮ = V ⊓ T.ker := by
      rw [Submodule.orthogonal_orthogonal]
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        refine ⟨hx2, ?_⟩
        change T (V.starProjection x) = 0 at hx1
        rwa [V.starProjection_eq_self_iff.mpr hx2] at hx1
      · rintro ⟨hx1, hx2⟩
        exact ⟨by change T (V.starProjection x) = 0; rw [V.starProjection_eq_self_iff.mpr hx1, show T x = 0 from hx2],
          hx1⟩
    rw [hinf] at h1
    exact h1.symm
  rw [hrange, hker_dim] at hrn
  linarith [l2Dim_add_orthogonal V]

/-- **Modularity (parallelogram law)** for closed `Γ`-invariant submodules. -/
theorem l2Dim_sup_add_inf {n : ℕ} {V W : Submodule ℂ (l2Vec Γ n)}
    (hV : IsL2Module V) (hW : IsL2Module W) :
    l2Dim (V ⊔ W) + l2Dim (V ⊓ W) = l2Dim V + l2Dim W := by
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV.1
  let _ : Vᗮ.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed V.isClosed_orthogonal
  have hPeq : IsGammaEquiv Vᗮ.starProjection := starProjection_isGammaEquiv hV.orthogonal
  have hrn := l2Dim_rank_nullity hPeq hW
  have hker : W ⊓ Vᗮ.starProjection.ker = V ⊓ W := by
    rw [Vᗮ.ker_starProjection, Submodule.orthogonal_orthogonal, inf_comm]
  have hcl : (W.map Vᗮ.starProjection.toLinearMap).topologicalClosure =
      (V ⊔ W).topologicalClosure ⊓ Vᗮ := by
    apply le_antisymm
    · intro x hx
      refine closure_minimal ?_
        ((V ⊔ W).isClosed_topologicalClosure.inter V.isClosed_orthogonal) hx
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, Vᗮ.starProjection_apply_mem w⟩
      change Vᗮ.starProjection w ∈ (V ⊔ W).topologicalClosure
      have : Vᗮ.starProjection w = w - V.starProjection w := by
        rw [Submodule.starProjection_orthogonal']; simp
      rw [this]
      exact Submodule.le_topologicalClosure _
        (sub_mem (Submodule.mem_sup_right hw)
          (Submodule.mem_sup_left (V.starProjection_apply_mem w)))
    · intro x ⟨hx1, hx2⟩
      have hx' : Vᗮ.starProjection x = x := Vᗮ.starProjection_eq_self_iff.mpr hx2
      have hsub : ((V ⊔ W : Submodule ℂ (l2Vec Γ n)) : Set (l2Vec Γ n)) ⊆
          (Vᗮ.starProjection : l2Vec Γ n → l2Vec Γ n) ⁻¹'
            ((W.map Vᗮ.starProjection.toLinearMap).topologicalClosure : Set (l2Vec Γ n)) := by
        intro y hy
        rcases Submodule.mem_sup.mp hy with ⟨v, hv, w, hw, rfl⟩
        have hv0 : Vᗮ.starProjection v = 0 := by
          rw [Submodule.starProjection_orthogonal']; simp [V.starProjection_eq_self_iff.mpr hv]
        show Vᗮ.starProjection (v + w) ∈ (W.map Vᗮ.starProjection.toLinearMap).topologicalClosure
        rw [map_add, hv0, zero_add]
        exact Submodule.le_topologicalClosure _ ⟨w, hw, rfl⟩
      have hmem : Vᗮ.starProjection x ∈
          (W.map Vᗮ.starProjection.toLinearMap).topologicalClosure :=
        closure_minimal hsub
          ((W.map Vᗮ.starProjection.toLinearMap).isClosed_topologicalClosure.preimage
            Vᗮ.starProjection.continuous) hx1
      rw [hx'] at hmem
      exact hmem
  rw [hker, ← l2Dim_topologicalClosure (W.map Vᗮ.starProjection.toLinearMap), hcl] at hrn
  have hadd := l2Dim_add_inf_orthogonal hV.1 (V ⊔ W).isClosed_topologicalClosure
    (le_trans le_sup_left (Submodule.le_topologicalClosure _))
  rw [l2Dim_topologicalClosure] at hadd
  linarith

/-- **Weak-isomorphism invariance.** A `Γ`-equivariant map injective on `V` with dense image in `W`
preserves Murray–von Neumann dimension. -/
theorem l2Dim_eq_of_weak_iso {m n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ m} (hT : IsGammaEquiv T)
    {V : Submodule ℂ (l2Vec Γ n)} (hV : IsL2Module V)
    {W : Submodule ℂ (l2Vec Γ m)}
    (hinj : V ⊓ T.ker = ⊥) (hdense : (V.map T.toLinearMap).topologicalClosure = W) :
    l2Dim V = l2Dim W := by
  have hrn := l2Dim_rank_nullity hT hV
  rw [hinj, l2Dim_bot, zero_add, ← l2Dim_topologicalClosure, hdense] at hrn
  exact hrn.symm

/-- **Short exact sequence additivity** for weakly exact sequences of Hilbert `L(Γ)`-modules. -/
theorem l2Dim_exact {k m n : ℕ}
    {S : l2Vec Γ n →L[ℂ] l2Vec Γ m} {T : l2Vec Γ m →L[ℂ] l2Vec Γ k}
    (hS : IsGammaEquiv S) (hT : IsGammaEquiv T)
    {U : Submodule ℂ (l2Vec Γ n)} {V : Submodule ℂ (l2Vec Γ m)} {W : Submodule ℂ (l2Vec Γ k)}
    (hU : IsL2Module U) (hV : IsL2Module V)
    (hinj : U ⊓ S.ker = ⊥)
    (hexact : (U.map S.toLinearMap).topologicalClosure = V ⊓ T.ker)
    (hdense : (V.map T.toLinearMap).topologicalClosure = W) :
    l2Dim V = l2Dim U + l2Dim W := by
  have h1 := l2Dim_eq_of_weak_iso hS hU hinj hexact
  have h2 := l2Dim_rank_nullity hT hV
  rw [← l2Dim_topologicalClosure (V.map T.toLinearMap), hdense] at h2

  linarith

/-! ### Normality (continuity under monotone unions and intersections) -/

/-- **Normality (monotone unions).** For an increasing sequence of closed submodules,
`dim_{L(Γ)}(V k) → dim_{L(Γ)}(⨆ k, V k)`. -/
theorem tendsto_l2Dim_iSup_of_monotone {n : ℕ}
    {V : ℕ → Submodule ℂ (l2Vec Γ n)} (hmono : Monotone V)
    (hclosed : ∀ k, IsClosed (V k : Set (l2Vec Γ n))) :
    Tendsto (fun k => l2Dim (V k)) atTop (nhds (l2Dim (⨆ k, V k))) := by
  set U := (⨆ k, V k).topologicalClosure
  let _ : U.HasOrthogonalProjection :=
    hasOrthogonalProjection_of_isClosed (⨆ k, V k).isClosed_topologicalClosure
  let _ : ∀ k, (V k).HasOrthogonalProjection := fun k => hasOrthogonalProjection_of_isClosed (hclosed k)
  have hconv : ∀ x : l2Vec Γ n,
      Tendsto (fun k => (V k).starProjection x) atTop (nhds (U.starProjection x)) := by
    intro x
    have hnorm_mono : Monotone (fun k => ‖(V k).starProjection x‖ ^ 2) := by
      intro a b hab
      have hle : V a ≤ V b := hmono hab
      have hcomp : (V a).starProjection ((V b).starProjection x) = (V a).starProjection x := by
        simpa using congrArg (fun R => R x) (Submodule.starProjection_comp_starProjection_of_le hle)
      have hpyth := (V a).norm_sq_eq_add_norm_sq_starProjection ((V b).starProjection x)
      rw [hcomp] at hpyth
      nlinarith [sq_nonneg ‖(V a)ᗮ.starProjection ((V b).starProjection x)‖]
    have hnorm_bdd : BddAbove (Set.range fun k => ‖(V k).starProjection x‖ ^ 2) :=
      ⟨‖x‖ ^ 2, by
        rintro _ ⟨k, rfl⟩
        exact pow_le_pow_left₀ (norm_nonneg _) ((V k).norm_starProjection_apply_le x) 2⟩
    have hcauchy : CauchySeq (fun k => (V k).starProjection x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim := tendsto_atTop_ciSup hnorm_mono hnorm_bdd
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun a ha b hb => ?_⟩
      wlog hab : a ≤ b generalizing a b
      · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
      have hle : V a ≤ V b := hmono hab
      have hcomp : (V a).starProjection ((V b).starProjection x) = (V a).starProjection x := by
        simpa using congrArg (fun R => R x) (Submodule.starProjection_comp_starProjection_of_le hle)
      have hdiff : (V b).starProjection x - (V a).starProjection x =
          (V a)ᗮ.starProjection ((V b).starProjection x) := by
        rw [Submodule.starProjection_orthogonal']; simp [hcomp]
      have hpyth := (V a).norm_sq_eq_add_norm_sq_starProjection ((V b).starProjection x)
      rw [hcomp, ← hdiff] at hpyth
      have hd : ‖(V b).starProjection x‖ ^ 2 - ‖(V a).starProjection x‖ ^ 2 < ε ^ 2 := by
        have := hN b hb a ha
        rw [Real.dist_eq] at this
        linarith [le_abs_self (‖(V b).starProjection x‖ ^ 2 - ‖(V a).starProjection x‖ ^ 2)]
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [norm_nonneg ((V b).starProjection x - (V a).starProjection x)]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hyU : y ∈ U :=
      (⨆ k, V k).isClosed_topologicalClosure.mem_of_tendsto hy
        (Eventually.of_forall fun k =>
          Submodule.le_topologicalClosure _
            (Submodule.mem_iSup_of_mem k ((V k).starProjection_apply_mem x)))
    have hyeq : U.starProjection x = y := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hyU fun w hw => ?_
      have hle : ⨆ k, V k ≤ (Submodule.span ℂ ({x - y} : Set (l2Vec Γ n)))ᗮ := by
        refine iSup_le fun k v hv => ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have ht : Tendsto (fun j => ⟪x - (V j).starProjection x, v⟫_ℂ) atTop (nhds ⟪x - y, v⟫_ℂ) :=
          ((continuous_const.sub continuous_id).inner continuous_const).tendsto y |>.comp hy
        have hev : (fun j => ⟪x - (V j).starProjection x, v⟫_ℂ) =ᶠ[atTop] fun _ => 0 := by
          refine eventually_atTop.mpr ⟨k, fun j hj => ?_⟩
          exact (V j).starProjection_inner_eq_zero x v (hmono hj hv)
        exact inner_eq_zero_symm.mp (tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm))
      have hcl : ((⨆ k, V k : Submodule ℂ (l2Vec Γ n)) : Set (l2Vec Γ n)) ⊆
          (Submodule.span ℂ ({x - y} : Set (l2Vec Γ n)))ᗮ := hle
      have hw' : w ∈ (Submodule.span ℂ ({x - y} : Set (l2Vec Γ n)))ᗮ :=
        closure_minimal hcl (Submodule.isClosed_orthogonal _) hw
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw')
    simpa [hyeq] using hy
  have htr : Tendsto (fun k => matrixTrace n (V k).starProjection) atTop
      (nhds (matrixTrace n U.starProjection)) := by
    simp only [matrixTrace_eq_sum_inner]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_re.tendsto _).comp
      ((continuous_const.inner continuous_id).tendsto _ |>.comp (hconv (stdBasis n i)))
  have h1 : (fun k => l2Dim (V k)) = fun k => matrixTrace n (V k).starProjection := by
    ext k; exact l2Dim_eq_matrixTrace_starProjection (V k) (hclosed k)
  have h2 : l2Dim (⨆ k, V k) = matrixTrace n U.starProjection := by
    rw [← l2Dim_topologicalClosure,
      l2Dim_eq_matrixTrace_starProjection U (⨆ k, V k).isClosed_topologicalClosure]
  rw [h1, h2]
  exact htr

theorem l2Dim_iSup_of_monotone {n : ℕ}
    {V : ℕ → Submodule ℂ (l2Vec Γ n)} (hmono : Monotone V)
    (hclosed : ∀ k, IsClosed (V k : Set (l2Vec Γ n))) :
    l2Dim (⨆ k, V k) = ⨆ k, l2Dim (V k) := by
  have hdm : Monotone (fun k => l2Dim (V k)) := fun _ _ h => l2Dim_mono (hmono h)
  have hbdd : BddAbove (Set.range fun k => l2Dim (V k)) :=
    ⟨n, by rintro _ ⟨k, rfl⟩; exact l2Dim_le (V k)⟩
  exact tendsto_nhds_unique (tendsto_l2Dim_iSup_of_monotone hmono hclosed)
    (tendsto_atTop_ciSup hdm hbdd)

/-- **Normality (antitone intersections).** For a decreasing sequence of closed submodules,
`dim_{L(Γ)}(V k) → dim_{L(Γ)}(⨅ k, V k)`. -/
theorem tendsto_l2Dim_iInf_of_antitone {n : ℕ}
    {V : ℕ → Submodule ℂ (l2Vec Γ n)} (hanti : Antitone V)
    (hclosed : ∀ k, IsClosed (V k : Set (l2Vec Γ n))) :
    Tendsto (fun k => l2Dim (V k)) atTop (nhds (l2Dim (⨅ k, V k))) := by
  have hmono : Monotone (fun k => (V k)ᗮ) := fun _ _ h => Submodule.orthogonal_le (hanti h)
  have hsup := tendsto_l2Dim_iSup_of_monotone hmono (fun k => (V k).isClosed_orthogonal)
  have hcompl : (⨆ k, (V k)ᗮ)ᗮ = ⨅ k, V k := by
    ext x
    rw [Submodule.mem_iInf]
    constructor
    · intro hx k
      let _ : (V k).HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed (hclosed k)
      rw [← Submodule.orthogonal_orthogonal (V k)]
      intro y hy
      exact hx y (Submodule.mem_iSup_of_mem k hy)
    · intro hx
      have hle : ⨆ k, (V k)ᗮ ≤ (Submodule.span ℂ ({x} : Set (l2Vec Γ n)))ᗮ :=
        iSup_le fun k y hy =>
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (hy x (hx k))
      intro y hy
      exact inner_eq_zero_symm.mp (hle hy x (Submodule.mem_span_singleton_self x))
  have hlim := (tendsto_const_nhds (x := (n : ℝ))).sub hsup
  have hlhs : (fun k => (n : ℝ) - l2Dim (V k)ᗮ) = fun k => l2Dim (V k) := by
    ext k; linarith [l2Dim_add_orthogonal (V k)]
  have hrhs : (n : ℝ) - l2Dim (⨆ k, (V k)ᗮ) = l2Dim (⨅ k, V k) := by
    rw [← hcompl]; linarith [l2Dim_add_orthogonal (⨆ k, (V k)ᗮ)]
  rwa [hlhs, hrhs] at hlim

theorem l2Dim_iInf_of_antitone {n : ℕ}
    {V : ℕ → Submodule ℂ (l2Vec Γ n)} (hanti : Antitone V)
    (hclosed : ∀ k, IsClosed (V k : Set (l2Vec Γ n))) :
    l2Dim (⨅ k, V k) = ⨅ k, l2Dim (V k) := by
  have hda : Antitone (fun k => l2Dim (V k)) := fun _ _ h => l2Dim_mono (hanti h)
  have hbdd : BddBelow (Set.range fun k => l2Dim (V k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact l2Dim_nonneg (V k)⟩
  exact tendsto_nhds_unique (tendsto_l2Dim_iInf_of_antitone hanti hclosed)
    (tendsto_atTop_ciInf hda hbdd)

/-! ### Finite groups and finite-index subgroups -/

private lemma inner_diagRight_pointMass {n : ℕ}
    {T : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hT : IsGammaEquiv T) (i : Fin n) (g : Γ) :
    ⟪coordIncl n i (pointMass g), T (coordIncl n i (pointMass g))⟫_ℂ =
      ⟪stdBasis n i, T (stdBasis n i)⟫_ℂ := by
  have hvec : diagRight n g⁻¹ (stdBasis n i) = coordIncl n i (pointMass g) := by
    ext j k
    by_cases hj : j = i
    · subst hj
      simp [stdBasis, pointMass_apply]
    · simp [stdBasis, hj]
  rw [← hvec]
  have h := congrArg (fun R => R (stdBasis n i)) (hT g⁻¹)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h, diagRight_inner]

/-- **Finite-group agreement.** For a finite group `Γ`,
`dim_{L(Γ)}(V) = dim_ℂ(V) / |Γ|` for every `Γ`-invariant submodule `V ⊆ ℓ²(Γ)^n`. -/
theorem l2Dim_eq_finrank_div_card [Fintype Γ] {n : ℕ}
    {V : Submodule ℂ (l2Vec Γ n)} (hV : IsL2Module V) :
    l2Dim V = (Module.finrank ℂ V : ℝ) / Fintype.card Γ := by
  classical
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV.1
  let e : Fin n × Γ → l2Vec Γ n := fun p => coordIncl n p.1 (pointMass p.2)
  have hON : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, g⟩ ⟨j, h⟩
    simp only [e, PiLp.inner_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [coordIncl_apply, pointMass, lp.inner_single_left, Pi.single_apply]
      · intro k _ hk; simp [hk]
      · simp
    · have : ∀ k : Fin n, ⟪coordIncl n i (pointMass g) k, coordIncl n j (pointMass h) k⟫_ℂ = 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
      rw [Finset.sum_eq_zero fun k _ => this k, ite_eq_right (fun hp => hij (congrArg Prod.fst hp))]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro x _
    have hx : x = ∑ p : Fin n × Γ, (x p.1 p.2) • e p := by
      ext i g
      rw [Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [e, WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum]
        rw [Finset.sum_eq_single g]
        · simp [pointMass_apply]
        · intro h _ hh; simp [pointMass_apply, hh.symm]
        · simp
      · intro j _ hj
        simp [e, hj.symm]
      · simp
    rw [hx]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b : OrthonormalBasis (Fin n × Γ) ℂ (l2Vec Γ n) := OrthonormalBasis.mk hON hspan
  have _ : FiniteDimensional ℂ (l2Vec Γ n) := Module.Finite.of_basis b.toBasis
  have htrace : (∑ p : Fin n × Γ, ⟪b p, V.starProjection (b p)⟫_ℂ) =
      LinearMap.trace ℂ (l2Vec Γ n) V.starProjection.toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, b.repr_apply_apply]
  have hPeq : LinearMap.trace ℂ (l2Vec Γ n) V.starProjection.toLinearMap =
      (Module.finrank ℂ V : ℂ) := by
    let bV := Module.finBasis ℂ V
    let bVo := Module.finBasis ℂ Vᗮ
    let f := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
    have h1 : LinearMap.trace ℂ (l2Vec Γ n) V.starProjection.toLinearMap =
        LinearMap.trace ℂ (V × Vᗮ) (f.symm.conj V.starProjection.toLinearMap) := by
      simp
    rw [h1]
    let g : V × Vᗮ →ₗ[ℂ] V × Vᗮ := LinearMap.prodMap LinearMap.id 0
    have hgeq : f.symm.conj V.starProjection.toLinearMap = g := by
      refine LinearMap.ext fun p => f.injective ?_
      rcases p with ⟨v, w⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      have hw0 : V.starProjection (w : l2Vec Γ n) = 0 := by
        have : (w : l2Vec Γ n) ∈ V.starProjection.ker := by
          rw [V.ker_starProjection]; exact w.2
        exact this
      change V.starProjection ((v : l2Vec Γ n) + (w : l2Vec Γ n)) = (v : l2Vec Γ n) + 0
      rw [map_add, V.starProjection_eq_self_iff.mpr v.2, hw0, add_zero]
    rw [hgeq]
    let bP := bV.prod bVo
    rw [LinearMap.trace_eq_matrix_trace ℂ bP, Matrix.trace, Fintype.sum_sum_type]
    simp [Matrix.diag, LinearMap.toMatrix_apply, bP, g]
  have hsum_eq : (∑ p : Fin n × Γ, ⟪b p, V.starProjection (b p)⟫_ℂ) =
      (Fintype.card Γ : ℂ) * ∑ i : Fin n, ⟪stdBasis n i, V.starProjection (stdBasis n i)⟫_ℂ := by
    rw [Fintype.sum_prod_type]
    have hb : ∀ p : Fin n × Γ, b p = e p := fun p => by
      simp [b, OrthonormalBasis.coe_mk]
    simp_rw [hb, e, inner_diagRight_pointMass (starProjection_isGammaEquiv hV)]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hcard_pos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have hre := congrArg Complex.re (hsum_eq.symm.trans (htrace.trans hPeq))
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum, Complex.natCast_re] at hre
  rw [l2Dim_eq_matrixTrace_starProjection V hV.1, matrixTrace_eq_sum_inner]
  exact (eq_div_iff hcard_pos.ne').mpr (by linarith)

/-- **Finite-index subgroup restriction formula.** If `H ≤ Γ` has finite index `[Γ : H]`, there is
a unitary equivalence `U : ℓ²(Γ)^n ≃ₗᵢ[ℂ] ℓ²(H)^(n · [Γ : H])` intertwining the right `H`-actions
such that for every closed `Γ`-invariant submodule `V ⊆ ℓ²(Γ)^n`, `U(V)` is a closed `H`-invariant
submodule with `dim_{L(H)}(U(V)) = [Γ : H] · dim_{L(Γ)}(V)`. -/
theorem exists_restrictEquiv_l2Dim (H : Subgroup Γ) [Finite (Γ ⧸ H)] (n : ℕ) :
    ∃ U : l2Vec Γ n ≃ₗᵢ[ℂ] l2Vec H (n * H.index),
      (∀ (h : H) (x : l2Vec Γ n), U (diagRight n (h : Γ) x) = diagRight (n * H.index) h (U x)) ∧
      ∀ (V : Submodule ℂ (l2Vec Γ n)), IsL2Module V →
        IsL2Module (V.map U.toLinearMap) ∧
        l2Dim (V.map U.toLinearMap) = (H.index : ℝ) * l2Dim V := by
  classical
  let d := H.index
  let _ : Fintype (Γ ⧸ H) := Fintype.ofFinite (Γ ⧸ H)
  have hd : Fintype.card (Γ ⧸ H) = d := Fintype.card_eq_nat_card
  let eQ : Fin d ≃ Γ ⧸ H := (finCongr hd.symm).trans (Fintype.equivFin (Γ ⧸ H)).symm
  let r : Fin d → Γ := fun j => Quotient.out (eQ j)
  let eG : Fin d × H ≃ Γ :=
    { toFun := fun p => r p.1 * p.2
      invFun := fun g =>
        let j := eQ.symm (QuotientGroup.mk g)
        have hrel : (r j)⁻¹ * g ∈ H := by
          have heq : QuotientGroup.mk (s := H) (r j) = QuotientGroup.mk g := by
            simp [r, j, Quotient.out_eq]
          exact QuotientGroup.eq.mp heq
        (j, ⟨(r j)⁻¹ * g, hrel⟩)
      left_inv := by
        rintro ⟨j, h⟩
        have hmk : QuotientGroup.mk (s := H) (r j * h) = eQ j := by
          have : QuotientGroup.mk (s := H) (r j * h) = QuotientGroup.mk (r j) :=
            QuotientGroup.eq.mpr (by simp [h.2])
          rw [this]
          exact Quotient.out_eq (eQ j)
        ext
        · simp [hmk]
        · simp [hmk]
      right_inv := fun g => by simp }
  let eIdx : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  have hmem_slice : ∀ (f : l2Vec Γ n) (i : Fin n) (j : Fin d),
      Memℓp (fun h : H => f i (r j * h)) 2 := by
    intro f i j
    have hs : Summable (fun g : Γ => ‖f i g‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (by norm_num)).mp (f i).2
    have hinj : Function.Injective (fun h : H => r j * (h : Γ)) :=
      fun _ _ hh => Subtype.ext (mul_left_cancel hh)
    exact (memℓp_gen_iff (by norm_num)).mpr (hs.comp_injective hinj)
  have hmem_inv : ∀ (f : l2Vec H (n * d)) (i : Fin n),
      Memℓp (fun g : Γ => f (eIdx (i, (eG.symm g).1)) (eG.symm g).2) 2 := by
    intro f i
    have hs : ∀ j : Fin d, Summable (fun h : H => ‖f (eIdx (i, j)) h‖ ^ (2 : ENNReal).toReal) :=
      fun j => (memℓp_gen_iff (by norm_num)).mp (f (eIdx (i, j))).2
    have hsP : Summable (fun q : Fin d × H => ‖f (eIdx (i, q.1)) q.2‖ ^ (2 : ENNReal).toReal) :=
      (summable_prod_of_nonneg (fun _ => by positivity)).mpr
        ⟨hs, (hasSum_fintype _).summable⟩
    exact (memℓp_gen_iff (by norm_num)).mpr (eG.symm.summable_iff.mpr hsP)
  let U : l2Vec Γ n ≃ₗᵢ[ℂ] l2Vec H (n * d) :=
    { toFun := fun f => WithLp.toLp 2 fun k =>
        ⟨fun h => f (eIdx.symm k).1 (r (eIdx.symm k).2 * h),
          hmem_slice f (eIdx.symm k).1 (eIdx.symm k).2⟩
      invFun := fun f => WithLp.toLp 2 fun i =>
        ⟨fun g => f (eIdx (i, (eG.symm g).1)) (eG.symm g).2, hmem_inv f i⟩
      left_inv := fun f => by
        ext i g
        have := eG.apply_symm_apply g
        simp [eG]
      right_inv := fun f => by
        ext k h
        have hsym : eG.symm (r (eIdx.symm k).2 * h) = ((eIdx.symm k).2, h) :=
          eG.symm_apply_apply ((eIdx.symm k).2, h)
        simp [hsym]
      map_add' := fun _ _ => by ext k h; rfl
      map_smul' := fun _ _ => by ext k h; rfl
      norm_map' := fun f => by
        have hsq : ‖(WithLp.toLp 2 fun k =>
            (⟨fun h : H => f (eIdx.symm k).1 (r (eIdx.symm k).2 * h),
              hmem_slice f (eIdx.symm k).1 (eIdx.symm k).2⟩ :
                lp (fun _ : H => ℂ) 2) : l2Vec H (n * d))‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← eIdx.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hR : ‖f i‖ ^ 2 = ∑' g : Γ, ‖f i g‖ ^ 2 := by
            simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (f i)
          have hL : ∀ j : Fin d,
              ‖(⟨fun h : H => f i (r j * h), hmem_slice f i j⟩ :
                lp (fun _ : H => ℂ) 2)‖ ^ 2 = ∑' h : H, ‖f i (r j * h)‖ ^ 2 := fun j => by
            simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
              (⟨fun h : H => f i (r j * h), hmem_slice f i j⟩ : lp (fun _ : H => ℂ) 2)
          simp_rw [Equiv.symm_apply_apply, hL, hR]
          have hs : Summable (fun q : Fin d × H => ‖f i (r q.1 * q.2)‖ ^ 2) := by
            have hs0 : Summable (fun g : Γ => ‖f i g‖ ^ 2) := by
              simpa using (memℓp_gen_iff (by norm_num)).mp (f i).2
            exact hs0.comp_injective eG.injective
          rw [← eG.tsum_eq]
          symm
          exact (hs.tsum_prod' fun j => hs.comp_injective (fun _ _ hh => by simpa using hh)).trans
            (tsum_fintype _)
        change ‖(WithLp.toLp 2 fun k =>
            (⟨fun h : H => f (eIdx.symm k).1 (r (eIdx.symm k).2 * h),
              hmem_slice f (eIdx.symm k).1 (eIdx.symm k).2⟩ :
                lp (fun _ : H => ℂ) 2) : l2Vec H (n * d))‖ = ‖f‖
        nlinarith [norm_nonneg f,
          norm_nonneg (WithLp.toLp 2 fun k =>
            (⟨fun h : H => f (eIdx.symm k).1 (r (eIdx.symm k).2 * h),
              hmem_slice f (eIdx.symm k).1 (eIdx.symm k).2⟩ :
                lp (fun _ : H => ℂ) 2) : l2Vec H (n * d))] }
  have hinter : ∀ (h : H) (x : l2Vec Γ n),
      U (diagRight n (h : Γ) x) = diagRight (n * d) h (U x) := by
    intro h x
    ext k h'
    simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, diagRight_apply, rightTranslation_apply]
    exact congrArg (x (eIdx.symm k).1) (mul_assoc _ _ _)
  refine ⟨U, hinter, fun V hV => ?_⟩
  have hclW : IsClosed (V.map U.toLinearMap : Set (l2Vec H (n * d))) :=
    U.toHomeomorph.isClosedMap _ hV.1
  have hW : IsL2Module (V.map U.toLinearMap) := by
    refine ⟨hclW, ?_⟩
    rintro h _ ⟨x, hx, rfl⟩
    exact ⟨diagRight n (h : Γ) x, hV.2 (h : Γ) x hx, hinter h x⟩
  refine ⟨hW, ?_⟩
  let _ : V.HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hV.1
  let _ : (V.map U.toLinearMap).HasOrthogonalProjection := hasOrthogonalProjection_of_isClosed hclW
  have hbasis : ∀ p : Fin n × Fin d,
      U.symm (stdBasis (n * d) (eIdx p)) = coordIncl n p.1 (pointMass (r p.2)) := by
    rintro ⟨i, j⟩
    apply U.injective
    rw [U.apply_symm_apply]
    ext k h
    have hidx : eIdx.symm k = (i, j) ↔ k = eIdx (i, j) := Equiv.symm_apply_eq eIdx
    by_cases hk : k = eIdx (i, j)
    · subst hk
      simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Equiv.symm_apply_apply]
      change stdBasis (n * d) (eIdx (i, j)) (eIdx (i, j)) h =
        coordIncl n i (pointMass (r j)) i (r j * h)
      have : r j * (h : Γ) = r j ↔ h = 1 :=
        ⟨fun hh => Subtype.ext (mul_eq_left.mp hh), fun hh => by simp [hh]⟩
      simp [stdBasis, pointMass_apply, this]
    · have hne : eIdx.symm k ≠ (i, j) := fun heq => hk (hidx.mp heq)
      simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      change stdBasis (n * d) (eIdx (i, j)) k h =
        coordIncl n i (pointMass (r j)) (eIdx.symm k).1 (r (eIdx.symm k).2 * h)
      simp only [stdBasis, coordIncl_apply, Pi.single_eq_of_ne hk, lp.coeFn_zero, Pi.zero_apply]
      by_cases h1 : (eIdx.symm k).1 = i
      · have h2 : (eIdx.symm k).2 ≠ j := fun heq => hne (Prod.ext h1 heq)
        simp only [h1, Pi.single_eq_same, pointMass_apply]
        have hneq : r (eIdx.symm k).2 * (h : Γ) ≠ r j := by
          intro heq
          apply h2
          apply eQ.injective
          have hm1 : QuotientGroup.mk (s := H) (r (eIdx.symm k).2 * h) = eQ (eIdx.symm k).2 := by
            have : QuotientGroup.mk (s := H) (r (eIdx.symm k).2 * h) =
                QuotientGroup.mk (r (eIdx.symm k).2) :=
              QuotientGroup.eq.mpr (by simp [h.2])
            rw [this]
            exact Quotient.out_eq _
          have hm2 : QuotientGroup.mk (s := H) (r j) = eQ j := Quotient.out_eq _
          rw [← hm1, ← hm2, heq]
        simp [hneq]
      · simp [h1]
  rw [l2Dim_eq_matrixTrace_starProjection _ hclW, l2Dim_eq_matrixTrace_starProjection V hV.1,
    matrixTrace_eq_sum_inner, matrixTrace_eq_sum_inner, ← eIdx.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin n, ∀ j : Fin d,
      ⟪stdBasis (n * d) (eIdx (i, j)),
        (V.map U.toLinearMap).starProjection (stdBasis (n * d) (eIdx (i, j)))⟫_ℂ =
      ⟪stdBasis n i, V.starProjection (stdBasis n i)⟫_ℂ := by
    intro i j
    have hmap : (V.map U.toLinearMap).starProjection (stdBasis (n * d) (eIdx (i, j))) =
        U (V.starProjection (U.symm (stdBasis (n * d) (eIdx (i, j))))) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        ⟨_, V.starProjection_apply_mem _, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      change ⟪stdBasis (n * d) (eIdx (i, j)) -
        U (V.starProjection (U.symm (stdBasis (n * d) (eIdx (i, j))))), U v⟫_ℂ = 0
      nth_rw 1 [← U.apply_symm_apply (stdBasis (n * d) (eIdx (i, j)))]
      rw [← map_sub, U.inner_map_map]
      exact V.starProjection_inner_eq_zero _ v hv
    rw [hmap]
    conv_lhs => rw [← U.apply_symm_apply (stdBasis (n * d) (eIdx (i, j)))]
    rw [U.inner_map_map, U.symm_apply_apply, hbasis (i, j)]
    exact inner_diagRight_pointMass (starProjection_isGammaEquiv hV) i (r j)
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
    d]

end TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants
