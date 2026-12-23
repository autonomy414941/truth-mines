module

public import TruthMines.DistributedPEPSGapObstruction.SpectralCollapseAndConservation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete Frustrated Clique Separation: Constant Combinatorial Soundness vs. Exponential Quantum Gap Collapse

Constructs an explicit infinite family of commuting 2-local distributed teleportation-PEPS parent +
output Hamiltonians `H_{K_{m+3}, δ}` on the complete interaction graphs `K_{m+3}` (`d = m + 3 ≥ 3`)
for **all** `m : ℕ` and **all** gray-box deformation parameters `δ > 0` (matching the exact deformed
orthogonal-projector specification `h_v = span(Λ_v (I - Π_{v,0}) Λ_v)` and
`h_e = span(Λ_u Λ_v (I - Π_{e,0}) Λ_u Λ_v)` of Bafna, Nguyen, and Zhang, *Gap Amplification for
Local Hamiltonians with Combinatorial Soundness*, FOCS 2026, `arXiv:2610.04952`, Sections 2.6, 8.2,
and 9), proving **Main Theorem C (`bnz_clique_combinatorial_vs_quantum_gap_collapse`)**:

1. **Exact Orthogonal-Projector Realization and 1- and 2-Local Consistency**: Every vertex check
   `vertexSpinTerm v`, edge check `edgeSpinTerm e`, and output check `outputSpinTerm v` is an exact
   Hermitian idempotent projector (`0 ≤ h ≤ 1`, `h² = h = hᴴ`) on `TruthMines.Core` `SpinOp`, and
   every single vertex and every single edge admits an accepting local preimage annihilated by its
   check;
2. **Uniform Constant Combinatorial Soundness and Strict Quantum Frustration (`ker H = {0}`)**:
   Every nonzero global quantum state `Ψ : SpinWord M.d → ℂ` (`Ψ ≠ 0`, with arbitrary entanglement)
   violates at least `1 / 3` of all `(m + 3)(m + 2) / 2` edge constraints of `K_{m+3}`, yielding
   uniform combinatorial energy `≥ 1 / 6` under the `H_TN` constraint distribution (`≥ 1 / 12`
   under the full normalized `H = H_TN + 𝔼_v h_{out,v}` constraint distribution) and strict quantum
   positivity `0 < ⟨Ψ, H_{K_{m+3}, δ} Ψ⟩`;
3. **Simultaneous Exponential Separable Quantum Spectral Collapse**: On the **exact same**
   Hamiltonian `H_{K_{m+3}, δ}`, the completely unentangled Bell-vacuum product state `Ψ_vac`
   (`‖Ψ_vac‖² = 1`) achieves zero output energy and global quantum Rayleigh energy
   `0 < ⟨Ψ_vac, H_{K_{m+3}, δ} Ψ_vac⟩ ≤ (1 / 2)^(m + 2) · ((3 / 2) δ² + (8 / 9) δ⁴) → 0` as
   `m → ∞`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Classical
open Matrix TruthMines.Core TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.DistributedPEPSGapObstruction

noncomputable section

/-! ## Section 1: Exact Orthogonal-Complement Projector Matrices on Finite Complex Spaces -/

section OrthogonalComplementProjectors

/-- Transport a `ℂ`-submodule of `α → ℂ` to `EuclideanSpace ℂ α` (`WithLp 2 (α → ℂ)`). -/
def euclidSubmodule {α : Type*} [Fintype α] (U : Submodule ℂ (α → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ α) :=
  U.comap (WithLp.linearEquiv 2 ℂ (α → ℂ)).toLinearMap

@[simp]
theorem toLp_mem_euclidSubmodule {α : Type*} [Fintype α]
    (U : Submodule ℂ (α → ℂ)) (x : α → ℂ) :
    WithLp.toLp 2 x ∈ euclidSubmodule U ↔ x ∈ U :=
  Iff.rfl

/-- Orthogonal projector matrix onto `U : Submodule ℂ (α → ℂ)`. -/
def orthProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) : Matrix α α ℂ :=
  (Matrix.toLpLinAlgEquiv 2).symm (euclidSubmodule U).starProjection.toLinearMap

/-- Orthogonal-complement projector matrix `I - Π_U` (`ker = U`). -/
def orthComplProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) : Matrix α α ℂ :=
  1 - orthProjMatrix U

theorem orthProjMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) (x : α → ℂ) :
    orthProjMatrix U *ᵥ x =
      WithLp.ofLp ((euclidSubmodule U).starProjection (WithLp.toLp 2 x)) := by
  have h1 : Matrix.toLpLin 2 2 (orthProjMatrix U) (WithLp.toLp 2 x) =
      (euclidSubmodule U).starProjection (WithLp.toLp 2 x) := by
    have heq : (Matrix.toLpLinAlgEquiv 2 (orthProjMatrix U) :
        Module.End ℂ (EuclideanSpace ℂ α)) =
        (euclidSubmodule U).starProjection.toLinearMap :=
      AlgEquiv.apply_symm_apply _ _
    exact DFunLike.congr_fun heq (WithLp.toLp 2 x)
  rw [Matrix.toLpLin_apply] at h1
  exact congrArg WithLp.ofLp h1

theorem orthProjMatrix_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    orthProjMatrix U * orthProjMatrix U = orthProjMatrix U := by
  unfold orthProjMatrix
  rw [← map_mul]
  congr 1
  exact congrArg ContinuousLinearMap.toLinearMap
    (euclidSubmodule U).isIdempotentElem_starProjection

theorem vecInner_eq_euclid_inner {α : Type*} [Fintype α] (x y : α → ℂ) :
    vecInner x y = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [vecInner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, mul_comm]

theorem vecInner_orthProjMatrix_left {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) (x y : α → ℂ) :
    vecInner (orthProjMatrix U *ᵥ x) y = vecInner x (orthProjMatrix U *ᵥ y) := by
  rw [vecInner_eq_euclid_inner, vecInner_eq_euclid_inner,
    orthProjMatrix_mulVec, orthProjMatrix_mulVec,
    WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  exact (euclidSubmodule U).inner_starProjection_left_eq_right
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem matrix_apply_eq_vecInner_single {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (i j : α) :
    A i j = vecInner (Pi.single i (1 : ℂ)) (A *ᵥ Pi.single j (1 : ℂ)) := by
  rw [vecInner_apply, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, star_one, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem isHermitian_orthProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    (orthProjMatrix U).IsHermitian := by
  ext i j
  rw [matrix_apply_eq_vecInner_single (orthProjMatrix U)ᴴ i j,
    matrix_apply_eq_vecInner_single (orthProjMatrix U) i j,
    ← vecInner_mulVec_conjTranspose,
    vecInner_orthProjMatrix_left]

theorem isHermitian_orthComplProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    (orthComplProjMatrix U).IsHermitian := by
  change (1 - orthProjMatrix U)ᴴ = 1 - orthProjMatrix U
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_orthProjMatrix U).eq]

theorem orthComplProjMatrix_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    orthComplProjMatrix U * orthComplProjMatrix U = orthComplProjMatrix U := by
  unfold orthComplProjMatrix
  rw [sub_mul, one_mul, mul_sub, mul_one, orthProjMatrix_mul_self]
  abel

theorem posSemidef_orthComplProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    (orthComplProjMatrix U).PosSemidef :=
  (posSemidef_and_one_sub_of_isProj (isHermitian_orthProjMatrix U)
    (orthProjMatrix_mul_self U)).2

theorem posSemidef_one_sub_orthComplProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) :
    (1 - orthComplProjMatrix U).PosSemidef := by
  have heq : (1 : Matrix α α ℂ) - orthComplProjMatrix U = orthProjMatrix U := by
    unfold orthComplProjMatrix; abel
  rw [heq]
  exact (posSemidef_and_one_sub_of_isProj (isHermitian_orthProjMatrix U)
    (orthProjMatrix_mul_self U)).1

theorem orthComplProjMatrix_mulVec_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℂ (α → ℂ)) (x : α → ℂ) :
    orthComplProjMatrix U *ᵥ x = 0 ↔ x ∈ U := by
  unfold orthComplProjMatrix
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm, orthProjMatrix_mulVec]
  constructor
  · intro h
    have hLp : (euclidSubmodule U).starProjection (WithLp.toLp 2 x) = WithLp.toLp 2 x :=
      PiLp.ext (congrFun h)
    exact (toLp_mem_euclidSubmodule U x).mp
      ((euclidSubmodule U).starProjection_eq_self_iff.mp hLp)
  · intro hx
    have hLp : (euclidSubmodule U).starProjection (WithLp.toLp 2 x) = WithLp.toLp 2 x :=
      (euclidSubmodule U).starProjection_eq_self_iff.mpr
        ((toLp_mem_euclidSubmodule U x).mpr hx)
    rw [hLp, WithLp.ofLp_toLp]

theorem isHermitian_reindexOp {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) {M : Matrix γ γ ℂ} (hM : M.IsHermitian) :
    (reindexOp e M).IsHermitian := by
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, reindexOp, Matrix.of_apply]
  have h := congrFun (congrFun hM.eq (e a₁)) (e a₂)
  simpa [Matrix.conjTranspose_apply] using h

theorem reindexOp_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (A B : Matrix γ γ ℂ) :
    reindexOp e A * reindexOp e B = reindexOp e (A * B) := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, reindexOp, Matrix.of_apply]
  exact Equiv.sum_comp e (fun g => A (e a₁) g * B g (e a₂))

theorem isHermitian_and_idempotent_spinLift {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (X : Finset V) {A : Kitaev.Op (WordOn d X)}
    (hH : A.IsHermitian) (hP : A * A = A) :
    (spinLift X A).IsHermitian ∧ spinLift X A * spinLift X A = spinLift X A := by
  refine ⟨?_, ?_⟩
  · change (spinLift X A)ᴴ = spinLift X A
    rw [spinLift_adjoint, hH.eq]
  · rw [← spinLift_mul, hP]

theorem vecInner_re_eq_vecNormSq_of_isProj {α : Type*} [Fintype α]
    {P : Matrix α α ℂ} (hH : P.IsHermitian) (hP : P * P = P) (ψ : α → ℂ) :
    (vecInner ψ (P *ᵥ ψ)).re = vecNormSq (P *ᵥ ψ) := by
  have h1 : vecInner ψ (P *ᵥ ψ) = vecInner (P *ᵥ ψ) (P *ᵥ ψ) := by
    rw [vecInner_mulVec_conjTranspose, hH.eq, Matrix.mulVec_mulVec, hP]
  rw [h1, vecInner_self_re]

theorem local_ker_of_spinLift_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (X : Finset V) (h_X : Kitaev.Op (WordOn d X)) (Ψ : SpinWord d → ℂ)
    (hzero : spinLift X h_X *ᵥ Ψ = 0) (y : WordOff d X) :
    h_X *ᵥ (fun x : WordOn d X => Ψ ((splitSpinSites d X).symm (x, y))) = 0 := by
  let e := splitSpinSites d X
  ext x₁
  rw [Pi.zero_apply]
  have hw := congrFun hzero (e.symm (x₁, y))
  rw [Pi.zero_apply] at hw
  simp only [Matrix.mulVec, dotProduct, spinLift] at hw ⊢
  change ∑ w₂ : SpinWord d, Kitaev.inflate e h_X (e.symm (x₁, y)) w₂ * Ψ w₂ = 0 at hw
  simp_rw [Kitaev.inflate_apply] at hw
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type] at hw
  simp only [Equiv.apply_symm_apply] at hw
  have hcomm : (∑ x₂ : WordOn d X, ∑ y₂ : WordOff d X,
        (if y = y₂ then h_X x₁ x₂ else 0) * Ψ (e.symm (x₂, y₂))) =
      ∑ x₂ : WordOn d X, h_X x₁ x₂ * Ψ (e.symm (x₂, y)) := by
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y₂ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ y) h
  rwa [hcomm] at hw

end OrthogonalComplementProjectors

/-! ## Section 2: Complete Graph `K_{m+3}` Combinatorics, Port Wiring, and Coloring Lower Bound -/

section CliqueCombinatoricsAndWiring

/-- Undirected edges `{u, v}` (`u < v`) of the complete interaction graph `K_d` on `Fin d`. -/
abbrev CliqueEdge (d : ℕ) : Type :=
  { p : Fin d × Fin d // p.1 < p.2 }

instance instNonemptyCliqueEdgeSucc3 (m : ℕ) : Nonempty (CliqueEdge (m + 3)) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

theorem two_mul_card_cliqueEdge_add (d : ℕ) :
    2 * Fintype.card (CliqueEdge d) + d = d * d := by
  let S_lt := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1)
  let S_eq := Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)
  have hsub : Fintype.card (CliqueEdge d) = S_lt.card := Fintype.card_subtype _
  have hswap : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Prod.swap_swap p⟩
  have hdiag : S_eq.card = d := by
    have h1 : (Finset.univ : Finset (Fin d)).card = S_eq.card := by
      refine Finset.card_bij (fun v _ => (v, v)) ?_ ?_ ?_
      · intro v _; simp [S_eq]
      · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨u, v⟩ hp
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        subst hp
        exact ⟨u, Finset.mem_univ u, rfl⟩
    simpa using h1.symm
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact ne_of_lt hlt h3.2
    · exact ne_of_gt hgt h3.2
  have huniv : (S_lt ∪ S_gt) ∪ S_eq = (Finset.univ : Finset (Fin d × Fin d)) := by
    ext ⟨u, v⟩
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr hgt)
  have htot : ((S_lt ∪ S_gt) ∪ S_eq).card = d * d := by
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    ← hswap, hdiag, ← hsub] at htot
  omega

/-- **Turán / 2-Coloring Frustration Lower Bound on `K_{m+3}` (`m : ℕ`).**
For every Boolean vertex 2-coloring `col : Fin (m + 3) → Bool` on `K_{m+3}`, at least `1 / 3` of
all `|E(K_{m+3})| = (m + 3)(m + 2) / 2` edges are monochromatic (`col u = col v`). -/
theorem three_mul_monochromatic_edges_ge (m : ℕ) (col : Fin (m + 3) → Bool) :
    Fintype.card (CliqueEdge (m + 3)) ≤
      3 * (Finset.univ.filter (fun e : CliqueEdge (m + 3) => col e.1.1 = col e.1.2)).card := by
  let d := m + 3
  let M_e := Finset.univ.filter (fun e : CliqueEdge d => col e.1.1 = col e.1.2)
  let P_lt := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ col p.1 = col p.2)
  let P_gt := Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1 ∧ col p.1 = col p.2)
  let S_eq := Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)
  let P_all := Finset.univ.filter (fun p : Fin d × Fin d => col p.1 = col p.2)
  have hMe : M_e.card = P_lt.card := by
    refine Finset.card_bij (fun (e : CliqueEdge d) _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [M_e, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨e.2, he⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
  have hswap : P_lt.card = P_gt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [P_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.symm⟩,
        Prod.swap_swap p⟩
  have hdiag : S_eq.card = d := by
    have h1 : (Finset.univ : Finset (Fin d)).card = S_eq.card := by
      refine Finset.card_bij (fun v _ => (v, v)) ?_ ?_ ?_
      · intro v _; simp [S_eq]
      · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨u, v⟩ hp
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        subst hp
        exact ⟨u, Finset.mem_univ u, rfl⟩
    simpa [d] using h1.symm
  have hdisj1 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  have hdisj2 : Disjoint (P_lt ∪ P_gt) S_eq := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    simp only [P_lt, P_gt, S_eq, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, hlt, _⟩ | ⟨_, hgt, _⟩
    · exact ne_of_lt hlt h3.2
    · exact ne_of_gt hgt h3.2
  have hunion : (P_lt ∪ P_gt) ∪ S_eq = P_all := by
    ext ⟨u, v⟩
    simp only [P_lt, P_gt, S_eq, P_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ((⟨_, hc⟩ | ⟨_, hc⟩) | rfl)
      · exact hc
      · exact hc
      · rfl
    · intro hc
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hlt, hc⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hgt, hc⟩)
  let C₀ := Finset.univ.filter (fun v : Fin d => col v = false)
  let C₁ := Finset.univ.filter (fun v : Fin d => col v = true)
  have hC_sum : C₀.card + C₁.card = d := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun v : Fin d => col v = false)
    have hC1_eq : (Finset.univ.filter (fun v : Fin d => ¬(col v = false))) = C₁ := by
      ext v; simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
      cases col v <;> simp
    rw [hC1_eq, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hPall_eq : P_all = (C₀ ×ˢ C₀) ∪ (C₁ ×ˢ C₁) := by
    ext ⟨u, v⟩
    simp only [P_all, C₀, C₁, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases col u <;> cases col v <;> simp
  have hPall_disj : Disjoint (C₀ ×ˢ C₀) (C₁ ×ˢ C₁) := by
    rw [Finset.disjoint_left]
    intro ⟨u, _⟩ h0 h1
    simp only [C₀, C₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0.1] at h1
    exact Bool.false_ne_true h1.1
  have hPall_card : P_all.card = C₀.card * C₀.card + C₁.card * C₁.card := by
    rw [hPall_eq, Finset.card_union_of_disjoint hPall_disj, Finset.card_product,
      Finset.card_product]
  have hmono_eq : 2 * M_e.card + d = C₀.card * C₀.card + C₁.card * C₁.card := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      ← hswap, ← hMe, hdiag, hPall_card] at hc
    omega
  have hedge_eq := two_mul_card_cliqueEdge_add d
  rcases m with _ | m'
  · change C₀.card + C₁.card = 3 at hC_sum
    change 2 * M_e.card + 3 = C₀.card * C₀.card + C₁.card * C₁.card at hmono_eq
    change 2 * Fintype.card (CliqueEdge (0 + 3)) + 3 = 3 * 3 at hedge_eq
    change Fintype.card (CliqueEdge (0 + 3)) ≤ 3 * M_e.card
    rcases (by omega : C₀.card = 0 ∨ C₀.card = 1 ∨ C₀.card = 2 ∨ C₀.card = 3) with
      h0 | h1 | h2 | h3
    · have hc1 : C₁.card = 3 := by omega
      rw [h0, hc1] at hmono_eq; omega
    · have hc1 : C₁.card = 2 := by omega
      rw [h1, hc1] at hmono_eq; omega
    · have hc1 : C₁.card = 1 := by omega
      rw [h2, hc1] at hmono_eq; omega
    · have hc1 : C₁.card = 0 := by omega
      rw [h3, hc1] at hmono_eq; omega
  · have hd4 : 4 ≤ d := by dsimp [d]; omega
    have hZ : (Fintype.card (CliqueEdge d) : ℤ) ≤ 3 * (M_e.card : ℤ) := by
      have heZ : 2 * (Fintype.card (CliqueEdge d) : ℤ) + (d : ℤ) = (d : ℤ) * (d : ℤ) := by
        exact_mod_cast hedge_eq
      have hmZ : 2 * (M_e.card : ℤ) + (d : ℤ) =
          (C₀.card : ℤ) * (C₀.card : ℤ) + (C₁.card : ℤ) * (C₁.card : ℤ) := by
        exact_mod_cast hmono_eq
      have hcZ : (C₀.card : ℤ) + (C₁.card : ℤ) = (d : ℤ) := by
        exact_mod_cast hC_sum
      have hd4Z : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd4
      have hsq : 0 ≤ ((C₀.card : ℤ) - (C₁.card : ℤ)) ^ 2 := sq_nonneg _
      nlinarith
    exact_mod_cast hZ

/-- Map outgoing port `j : Fin (m + 2)` of player `v : Fin (m + 3)` to neighbor `u ≠ v`. -/
def neighborOfPort {m : ℕ} (v : Fin (m + 3)) (j : Fin (m + 2)) : Fin (m + 3) :=
  if j.1 < v.1 then ⟨j.1, by have := j.2; omega⟩ else ⟨j.1 + 1, by have := j.2; omega⟩

/-- Map neighbor `u ≠ v` (`u, v : Fin (m + 3)`) to its port index `j : Fin (m + 2)` at `v`. -/
def portOfNeighbor {m : ℕ} (v u : Fin (m + 3)) (huv : u ≠ v) : Fin (m + 2) :=
  have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  if hlt : u.1 < v.1 then ⟨u.1, by have := v.2; omega⟩
  else ⟨u.1 - 1, by have := u.2; omega⟩

theorem neighborOfPort_ne {m : ℕ} (v : Fin (m + 3)) (j : Fin (m + 2)) :
    neighborOfPort v j ≠ v := by
  have hj := j.2
  have hv := v.2
  dsimp [neighborOfPort]
  split_ifs with hlt <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp only at hval <;> omega

@[simp]
theorem neighborOfPort_portOfNeighbor {m : ℕ} (v u : Fin (m + 3)) (huv : u ≠ v) :
    neighborOfPort v (portOfNeighbor v u huv) = u := by
  have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  have hu := u.2
  have hv := v.2
  ext
  dsimp [neighborOfPort, portOfNeighbor]
  split_ifs <;> dsimp only at * <;> omega

@[simp]
theorem portOfNeighbor_neighborOfPort {m : ℕ} (v : Fin (m + 3)) (j : Fin (m + 2)) :
    portOfNeighbor v (neighborOfPort v j) (neighborOfPort_ne v j) = j := by
  have hj := j.2
  have hv := v.2
  ext
  by_cases hlt : j.1 < v.1
  · simp only [neighborOfPort, portOfNeighbor, hlt, ↓reduceIte, ↓reduceDIte]
  · have hnot : ¬(j.1 + 1 < v.1) := by omega
    simp only [neighborOfPort, portOfNeighbor, hlt, hnot, ↓reduceIte, ↓reduceDIte]
    omega

/-- Equivalence splitting outgoing ports `Fin (m + 2)` into external ports `Fin (m + 1)` and a
distinguished edge port `j₀ : Fin (m + 2)` (`Fin 1`). -/
def splitAtPort {m : ℕ} (j₀ : Fin (m + 2)) :
    Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) where
  toFun
    | Sum.inl i =>
      if i.1 < j₀.1 then ⟨i.1, by have := i.2; omega⟩
      else ⟨i.1 + 1, by have := i.2; omega⟩
    | Sum.inr _ => j₀
  invFun j :=
    if hj : j = j₀ then Sum.inr ⟨0, by omega⟩
    else
      have hne : j.1 ≠ j₀.1 := fun h => hj (Fin.ext h)
      Sum.inl (if hlt : j.1 < j₀.1 then ⟨j.1, by have := j₀.2; omega⟩
        else ⟨j.1 - 1, by have := j.2; omega⟩)
  left_inv x := by
    rcases x with i | r
    · have hi := i.2
      have hj₀ := j₀.2
      by_cases hlt : i.1 < j₀.1
      · have hne : (⟨i.1, by omega⟩ : Fin (m + 2)) ≠ j₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        dsimp only
        simp only [hlt, ↓reduceIte, hne, ↓reduceDIte]
      · have hne : (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) ≠ j₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hnot : ¬(i.1 + 1 < j₀.1) := by omega
        dsimp only
        simp only [hlt, ↓reduceIte, hne, ↓reduceDIte, hnot]
        congr 1
    · dsimp only
      simp only [↓reduceDIte]
      congr 1
      ext
      have := r.2
      omega
  right_inv j := by
    have hj_lt := j.2
    have hj₀ := j₀.2
    dsimp only
    by_cases hj : j = j₀
    · subst hj; simp only [↓reduceDIte]
    · have hne : j.1 ≠ j₀.1 := fun h => hj (Fin.ext h)
      simp only [hj, ↓reduceDIte]
      ext
      split_ifs <;> dsimp only at * <;> omega

@[simp]
theorem splitAtPort_inr {m : ℕ} (j₀ : Fin (m + 2)) (r : Fin 1) :
    splitAtPort j₀ (Sum.inr r) = j₀ := rfl

theorem splitAtPort_inl_ne {m : ℕ} (j₀ : Fin (m + 2)) (i : Fin (m + 1)) :
    splitAtPort j₀ (Sum.inl i) ≠ j₀ := by
  have hi := i.2
  have hj₀ := j₀.2
  dsimp [splitAtPort]
  split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

/-- Bit flip (`NOT` / Pauli `X` on computational basis `Fin 2`). -/
def flipBit (a : Fin 2) : Fin 2 :=
  if a = 0 then 1 else 0

@[simp] theorem flipBit_zero : flipBit 0 = 1 := rfl
@[simp] theorem flipBit_one : flipBit 1 = 0 := rfl

/-- Outgoing channel bitstring prepared by player `v : Fin (m + 3)` in coherent color branch
`a : Fin 2`: on edges `{v, u}` where `v < u`, player `v` transmits `flipBit a`, whereas on edges
`{u, v}` where `u < v`, player `v` prepares `a`, so matching messages across edge `{u, v}`
enforces `a_u ≠ a_v`. -/
def targetBits {m : ℕ} (v : Fin (m + 3)) (a : Fin 2) (j : Fin (m + 2)) : Fin 2 :=
  if v < neighborOfPort v j then flipBit a else a

theorem targetBits_zero_ne_one_at {m : ℕ} (v : Fin (m + 3)) (j : Fin (m + 2)) :
    targetBits v 0 j ≠ targetBits v 1 j := by
  unfold targetBits
  split_ifs <;> decide

theorem targetBits_zero_ne_one {m : ℕ} (v : Fin (m + 3)) :
    targetBits v 0 ≠ targetBits v 1 := by
  intro h
  exact targetBits_zero_ne_one_at v 0 (congrFun h 0)

end CliqueCombinatoricsAndWiring

/-! ## Section 3: Exact `BNZ26` Deformed Orthogonal-Projector Model on `K_{m+3}` -/

section CliqueBNZModelConstruction

/-- Single-vertex register configuration on `K_{m+3}` (`s_int = 0`, `k_out = m + 2`,
`M_meas = 0`, `β = Fin 2`). -/
abbrev CliqueVertexCfg (m : ℕ) : Type :=
  VertexCfg 0 (m + 2) 0 (Fin 2)

/-- Extract the `m + 2` outgoing communication EPR pairs of `c : CliqueVertexCfg m`. -/
def outWires {m : ℕ} (c : CliqueVertexCfg m) : Fin (m + 2) → Fin 2 × Fin 2 :=
  (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) c.1).2

/-- Computational-basis indicator unit vector `|a₀⟩`. -/
def deltaVec {α : Type*} [DecidableEq α] (a₀ : α) : α → ℂ :=
  fun a => if a = a₀ then 1 else 0

theorem vecNormSq_deltaVec {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    vecNormSq (deltaVec a₀) = 1 := by
  unfold vecNormSq deltaVec
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ a₀) h

@[simp]
theorem star_deltaVec {α : Type*} [DecidableEq α] (a₀ a : α) :
    star (deltaVec a₀ a) = deltaVec a₀ a := by
  unfold deltaVec
  split_ifs <;> simp

theorem vecNormSq_acceptDelta {k : ℕ} (t : Fin k → Fin 2) :
    vecNormSq (fun p : ((Fin 0 → Fin 2) × Fin 2) × (Fin k → Fin 2) =>
      (if p.1.1 = 0 ∧ p.1.2 = (0 : Fin 2) then (1 : ℂ) else 0) * deltaVec t p.2) = 1 := by
  unfold vecNormSq deltaVec
  rw [Finset.sum_eq_single (((0 : Fin 0 → Fin 2), (0 : Fin 2)), t)]
  · simp
  · intro p _ hne
    by_cases h1 : p.1.1 = 0 ∧ p.1.2 = (0 : Fin 2)
    · have ht : p.2 ≠ t := by
        intro h2
        apply hne
        rcases p with ⟨⟨m0, b⟩, x⟩
        dsimp at h1 h2
        rw [h1.1, h1.2, h2]
      simp only [h1, and_self, ↓reduceIte, ht, one_mul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · simp only [h1, ↓reduceIte, zero_mul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Valid 1-vertex computational basis configurations of player `v` in the undeformed `BNZ26`
2-coloring code space `S_{v,0}`: output flag `0` (accept) and channel halves matching
`targetBits v a` for `a ∈ {0, 1}`, while partner EPR halves `(outWires c j).2` are arbitrary. -/
def isValidVertexCfg {m : ℕ} (v : Fin (m + 3)) (c : CliqueVertexCfg m) : Prop :=
  c.2 = (0, 0) ∧ ∃ a : Fin 2, (fun j => (outWires c j).1) = targetBits v a

/-- Undeformed 1-vertex subspace `S_{v,0}` (`dim = 2 · 2^{m + 2}`). -/
def undeformedVertexSubspace {m : ℕ} (v : Fin (m + 3)) :
    Submodule ℂ (CliqueVertexCfg m → ℂ) where
  carrier := { ψ | ∀ c, ¬ isValidVertexCfg v c → ψ c = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun h₁ h₂ c hc => by simp [h₁ c hc, h₂ c hc]
  smul_mem' := fun r _ h c hc => by simp [h c hc]

/-- Overwrite the partner EPR half `(outWires c j₀).2` on port `j₀` with `b : Fin 2`. -/
def setPartnerBit {m : ℕ} (j₀ : Fin (m + 2)) (b : Fin 2) (c : CliqueVertexCfg m) :
    CliqueVertexCfg m :=
  let ew := splitFinAdd 0 (m + 2) (Fin 2 × Fin 2)
  let sp := ew c.1
  (ew.symm (sp.1, Function.update sp.2 j₀ ((sp.2 j₀).1, b)), c.2)

theorem outWires_setPartnerBit {m : ℕ} (j₀ : Fin (m + 2)) (b : Fin 2) (c : CliqueVertexCfg m) :
    outWires (setPartnerBit j₀ b c) =
      Function.update (outWires c) j₀ ((outWires c j₀).1, b) := by
  unfold outWires setPartnerBit
  dsimp only
  rw [(splitFinAdd 0 (m + 2) (Fin 2 × Fin 2)).apply_symm_apply]

theorem outWires_fst_setPartnerBit {m : ℕ} (j₀ : Fin (m + 2)) (b : Fin 2) (c : CliqueVertexCfg m) :
    (fun j => (outWires (setPartnerBit j₀ b c) j).1) = (fun j => (outWires c j).1) := by
  funext j
  rw [outWires_setPartnerBit]
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [hj]

/-- Port index of edge `e = {u, v}` (`u < v`) at smaller endpoint `u = e.1.1`. -/
def edgePortU {m : ℕ} (e : CliqueEdge (m + 3)) : Fin (m + 2) :=
  portOfNeighbor e.1.1 e.1.2 (ne_of_lt e.2).symm

/-- Port index of edge `e = {u, v}` (`u < v`) at larger endpoint `v = e.1.2`. -/
def edgePortV {m : ℕ} (e : CliqueEdge (m + 3)) : Fin (m + 2) :=
  portOfNeighbor e.1.2 e.1.1 (ne_of_lt e.2)

/-- Valid 2-vertex computational-basis support of `S_{e,0}` along edge `e = {u, v}` (`u < v`):
both vertices valid, channel messages equal across `e` (enforcing `a_u ≠ a_v`), and partner EPR
halves equal across `e` (`|00⟩` or `|11⟩`). -/
def isValidEdgeSupport {m : ℕ} (e : CliqueEdge (m + 3))
    (p : CliqueVertexCfg m × CliqueVertexCfg m) : Prop :=
  isValidVertexCfg e.1.1 p.1 ∧
    isValidVertexCfg e.1.2 p.2 ∧
    (outWires p.1 (edgePortU e)).1 = (outWires p.2 (edgePortV e)).1 ∧
    (outWires p.1 (edgePortU e)).2 = (outWires p.2 (edgePortV e)).2

/-- Simultaneously set both partner EPR halves across edge `e` to `b : Fin 2`. -/
def setEdgePartnerBits {m : ℕ} (e : CliqueEdge (m + 3)) (b : Fin 2)
    (p : CliqueVertexCfg m × CliqueVertexCfg m) :
    CliqueVertexCfg m × CliqueVertexCfg m :=
  (setPartnerBit (edgePortU e) b p.1, setPartnerBit (edgePortV e) b p.2)

/-- Exact undeformed `BNZ26` 2-vertex edge subspace `S_{e,0}` (`BNZ26` Definition 8.4): supported
on `isValidEdgeSupport e` with equal amplitudes on the `|00⟩` and `|11⟩` partner-half branches
(projecting the contracted communication halves onto `|Φ_I⟩ = (|00⟩ + |11⟩) / √2`). -/
def undeformedEdgeSubspace {m : ℕ} (e : CliqueEdge (m + 3)) :
    Submodule ℂ (CliqueVertexCfg m × CliqueVertexCfg m → ℂ) where
  carrier := { ψ |
    (∀ p, ¬ isValidEdgeSupport e p → ψ p = 0) ∧
      (∀ p, ψ (setEdgePartnerBits e 0 p) = ψ (setEdgePartnerBits e 1 p)) }
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' := fun h₁ h₂ =>
    ⟨fun p hp => by simp [h₁.1 p hp, h₂.1 p hp],
     fun p => by simp [h₁.2 p, h₂.2 p]⟩
  smul_mem' := fun r _ h =>
    ⟨fun p hp => by simp [h.1 p hp],
     fun p => by simp [h.2 p]⟩

/-- Single-vertex `BNZ26` gray-box deformation `D_v` on `CliqueVertexCfg m` (`M_meas = 0`,
`η = 1`). -/
def cliqueDeformOp (m : ℕ) (δ : ℝ) : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ :=
  deformVertexOp (M := 0) (β := Fin 2) (bnzIsotropicLam (0 + (m + 2)) δ) 1

/-- Exact algebraic inverse `D_v⁻¹` of `cliqueDeformOp m δ` for `δ > 0`. -/
def cliqueDeformInvOp (m : ℕ) (δ : ℝ) : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ :=
  bellDiagLift (s := 0 + (m + 2)) (β := (Fin 0 → Fin 2) × Fin 2)
    (fun F => (bnzIsotropicLam (0 + (m + 2)) δ F)⁻¹)

theorem cliqueDeformOp_eq_bellDiagLift (m : ℕ) (δ : ℝ) :
    cliqueDeformOp m δ =
      bellDiagLift (s := 0 + (m + 2)) (β := (Fin 0 → Fin 2) × Fin 2)
        (bnzIsotropicLam (0 + (m + 2)) δ) := by
  unfold cliqueDeformOp deformVertexOp
  have hdiag : (Matrix.diagonal fun x : CliqueVertexCfg m =>
      ((friendlyMeasWeight 1 x.2.1 : ℝ) : ℂ)) = 1 := by
    ext c₁ c₂
    by_cases h : c₁ = c₂
    · subst h; simp [friendlyMeasWeight]
    · simp [Matrix.diagonal, h]
  rw [hdiag, one_mul]

theorem cliqueDeformOp_mul_inv (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    cliqueDeformOp m δ * cliqueDeformInvOp m δ = 1 := by
  rw [cliqueDeformOp_eq_bellDiagLift]
  exact bellDiagLift_mul_inv (fun F => bnzIsotropicLam_ne_zero hδ F)

theorem cliqueDeformInvOp_mul (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    cliqueDeformInvOp m δ * cliqueDeformOp m δ = 1 := by
  rw [cliqueDeformOp_eq_bellDiagLift]
  unfold cliqueDeformInvOp
  rw [bellDiagLift_mul]
  have h1 : (fun F : Fin (0 + (m + 2)) → Fin 4 =>
      (bnzIsotropicLam (0 + (m + 2)) δ F)⁻¹ * bnzIsotropicLam (0 + (m + 2)) δ F) =
      fun _ => (1 : ℂ) := by
    funext F
    exact inv_mul_cancel₀ (bnzIsotropicLam_ne_zero hδ F)
  rw [h1, bellDiagLift_one]

/-- Deformed 1-vertex `BNZ26` subspace `D_v(S_{v,0}) = { x | D_v⁻¹ x ∈ S_{v,0} }`. -/
def deformedVertexSubspace (m : ℕ) (δ : ℝ) (v : Fin (m + 3)) :
    Submodule ℂ (CliqueVertexCfg m → ℂ) :=
  (undeformedVertexSubspace v).comap (Matrix.toLin' (cliqueDeformInvOp m δ))

/-- Deformed 2-vertex `BNZ26` edge subspace `(D_u ⊗ D_v)(S_{e,0})`. -/
def deformedEdgeSubspace (m : ℕ) (δ : ℝ) (e : CliqueEdge (m + 3)) :
    Submodule ℂ (CliqueVertexCfg m × CliqueVertexCfg m → ℂ) :=
  (undeformedEdgeSubspace e).comap
    (Matrix.toLin' (deformPairOp (cliqueDeformInvOp m δ) (cliqueDeformInvOp m δ)))

/-- Exact orthogonal-projector 1-qubit output rejection check `|1⟩⟨1|_{out,v}` on
`CliqueVertexCfg m`. -/
def cliqueOutputProj (m : ℕ) : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ :=
  Matrix.diagonal (fun c : CliqueVertexCfg m => if c.2.2 = (0 : Fin 2) then (0 : ℂ) else 1)

theorem isHermitian_cliqueOutputProj (m : ℕ) :
    (cliqueOutputProj m).IsHermitian := by
  ext c₁ c₂
  by_cases h : c₁ = c₂
  · subst h
    simp only [cliqueOutputProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [cliqueOutputProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

theorem cliqueOutputProj_mul_self (m : ℕ) :
    cliqueOutputProj m * cliqueOutputProj m = cliqueOutputProj m := by
  unfold cliqueOutputProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext c
  split_ifs <;> ring

theorem posSemidef_cliqueOutputProj (m : ℕ) :
    (cliqueOutputProj m).PosSemidef :=
  (posSemidef_and_one_sub_of_isProj (isHermitian_cliqueOutputProj m)
    (cliqueOutputProj_mul_self m)).1

theorem cliqueOutputProj_accept (m : ℕ) :
    cliqueOutputProj m *ᵥ
      (vertexVacVec (s_int := 0) (k_out := m + 2) (M := 0) (0 : Fin 2)) = 0 := by
  ext c
  rw [Pi.zero_apply]
  unfold cliqueOutputProj
  rw [Matrix.mulVec_diagonal]
  unfold vertexVacVec
  rcases c with ⟨w, ⟨m0, b⟩⟩
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb]

/-- Local 1-vertex preimage witness `W_v` (`a_v = 0`) at vertex `v : Fin (m + 3)`. -/
def cliqueVertexPreimage (m : ℕ) (v : Fin (m + 3)) :
    VertexPreimageData 0 (m + 2) 0 (Fin 2) where
  b₀ := 0
  ψ_int := fun _ p =>
    (if p.1.1 = 0 ∧ p.1.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
      deltaVec (targetBits v 0) p.2
  hψ_norm := fun _ => vecNormSq_acceptDelta (targetBits v 0)
  τ_out := deltaVec (targetBits v 0)
  hτ_norm := vecNormSq_deltaVec (targetBits v 0)
  hψ_zero := fun _ _ => rfl

theorem vertexPreimageVec_mem_undeformed (m : ℕ) (v : Fin (m + 3)) :
    vertexPreimageVec (cliqueVertexPreimage m v) ∈ undeformedVertexSubspace v := by
  intro c hc
  rcases c with ⟨w, ⟨m0, b⟩⟩
  unfold vertexPreimageVec cliqueVertexPreimage
  dsimp only
  by_cases hmb : m0 = 0 ∧ b = (0 : Fin 2)
  · have hnot0 : (fun j => (outWires (w, (m0, b)) j).1) ≠ targetBits v 0 := by
      intro h0
      apply hc
      exact ⟨Prod.ext hmb.1 hmb.2, 0, h0⟩
    have hsum0 : (∑ F_int : Fin 0 → Fin 4,
        multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).1 *
          ((if m0 = 0 ∧ b = (0 : Fin 2) then (1 : ℂ) else 0) *
            deltaVec (targetBits v 0)
              (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1))) = 0 := by
      refine Finset.sum_eq_zero fun F_int _ => ?_
      have hd0 : deltaVec (targetBits v 0)
          (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1) = 0 := by
        unfold deltaVec
        change (if (fun j => (outWires (w, (m0, b)) j).1) = targetBits v 0 then (1 : ℂ) else 0) = 0
        simp only [hnot0, ↓reduceIte]
      rw [hd0, mul_zero, mul_zero]
    rw [hsum0, mul_zero, zero_mul]
  · have hsum0 : (∑ F_int : Fin 0 → Fin 4,
        multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).1 *
          ((if m0 = 0 ∧ b = (0 : Fin 2) then (1 : ℂ) else 0) *
            deltaVec (targetBits v 0)
              (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1))) = 0 := by
      refine Finset.sum_eq_zero fun F_int _ => ?_
      simp only [hmb, ↓reduceIte, zero_mul, mul_zero]
    rw [hsum0, mul_zero, zero_mul]

theorem cliqueEdgePreimage_hψ_u_zero (m : ℕ) (e : CliqueEdge (m + 3))
    (mb : (Fin 0 → Fin 2) × Fin 2) (x : Fin (m + 2) → Fin 2) :
    (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
        deltaVec (targetBits e.1.1 0) x =
      (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
        deltaVec ((splitEquivFun (m + 1) 1 (splitAtPort (edgePortU e)) (Fin 2)
          (targetBits e.1.1 0)).1)
          (splitEquivFun (m + 1) 1 (splitAtPort (edgePortU e)) (Fin 2) x).1 *
        star (deltaVec (fun _ : Fin 1 => (1 : Fin 2))
          (splitEquivFun (m + 1) 1 (splitAtPort (edgePortU e)) (Fin 2) x).2) := by
  let σ_u := splitAtPort (edgePortU e)
  let t_ext_u := (splitEquivFun (m + 1) 1 σ_u (Fin 2) (targetBits e.1.1 0)).1
  let one1 : Fin 1 → Fin 2 := fun _ => 1
  rw [star_deltaVec]
  have hbit : (splitEquivFun (m + 1) 1 σ_u (Fin 2) (targetBits e.1.1 0)).2 = one1 := by
    funext r
    change targetBits e.1.1 0 (σ_u (Sum.inr r)) = 1
    dsimp only [σ_u]
    rw [splitAtPort_inr]
    unfold targetBits edgePortU
    rw [neighborOfPort_portOfNeighbor]
    simp only [e.2, ↓reduceIte, flipBit_zero]
  have heq_d : deltaVec (targetBits e.1.1 0) x =
      deltaVec t_ext_u (splitEquivFun (m + 1) 1 σ_u (Fin 2) x).1 *
        deltaVec one1 (splitEquivFun (m + 1) 1 σ_u (Fin 2) x).2 := by
    unfold deltaVec
    by_cases hx : x = targetBits e.1.1 0
    · subst hx; simp [t_ext_u, hbit]
    · have hsp : splitEquivFun (m + 1) 1 σ_u (Fin 2) x ≠
          splitEquivFun (m + 1) 1 σ_u (Fin 2) (targetBits e.1.1 0) :=
        fun h => hx ((splitEquivFun (m + 1) 1 σ_u (Fin 2)).injective h)
      by_cases h1 : (splitEquivFun (m + 1) 1 σ_u (Fin 2) x).1 = t_ext_u
      · have h2 : (splitEquivFun (m + 1) 1 σ_u (Fin 2) x).2 ≠ one1 := by
          intro h2
          apply hsp
          exact Prod.ext h1 (h2.trans hbit.symm)
        simp [hx, h1, h2]
      · simp [hx, h1]
  rw [heq_d]
  ring

theorem cliqueEdgePreimage_hψ_v_zero (m : ℕ) (e : CliqueEdge (m + 3))
    (mb : (Fin 0 → Fin 2) × Fin 2) (x : Fin (m + 2) → Fin 2) :
    (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
        deltaVec (targetBits e.1.2 1) x =
      (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
        deltaVec ((splitEquivFun (m + 1) 1 (splitAtPort (edgePortV e)) (Fin 2)
          (targetBits e.1.2 1)).1)
          (splitEquivFun (m + 1) 1 (splitAtPort (edgePortV e)) (Fin 2) x).1 *
        deltaVec (fun _ : Fin 1 => (1 : Fin 2))
          (splitEquivFun (m + 1) 1 (splitAtPort (edgePortV e)) (Fin 2) x).2 := by
  let σ_v := splitAtPort (edgePortV e)
  let t_ext_v := (splitEquivFun (m + 1) 1 σ_v (Fin 2) (targetBits e.1.2 1)).1
  let one1 : Fin 1 → Fin 2 := fun _ => 1
  have hbit : (splitEquivFun (m + 1) 1 σ_v (Fin 2) (targetBits e.1.2 1)).2 = one1 := by
    funext r
    change targetBits e.1.2 1 (σ_v (Sum.inr r)) = 1
    dsimp only [σ_v]
    rw [splitAtPort_inr]
    unfold targetBits edgePortV
    rw [neighborOfPort_portOfNeighbor]
    have hnot : ¬(e.1.2 < e.1.1) := not_lt_of_gt e.2
    simp only [hnot, ↓reduceIte]
  have heq_d : deltaVec (targetBits e.1.2 1) x =
      deltaVec t_ext_v (splitEquivFun (m + 1) 1 σ_v (Fin 2) x).1 *
        deltaVec one1 (splitEquivFun (m + 1) 1 σ_v (Fin 2) x).2 := by
    unfold deltaVec
    by_cases hx : x = targetBits e.1.2 1
    · subst hx; simp [t_ext_v, hbit]
    · have hsp : splitEquivFun (m + 1) 1 σ_v (Fin 2) x ≠
          splitEquivFun (m + 1) 1 σ_v (Fin 2) (targetBits e.1.2 1) :=
        fun h => hx ((splitEquivFun (m + 1) 1 σ_v (Fin 2)).injective h)
      by_cases h1 : (splitEquivFun (m + 1) 1 σ_v (Fin 2) x).1 = t_ext_v
      · have h2 : (splitEquivFun (m + 1) 1 σ_v (Fin 2) x).2 ≠ one1 := by
          intro h2
          apply hsp
          exact Prod.ext h1 (h2.trans hbit.symm)
        simp [hx, h1, h2]
      · simp [hx, h1]
  rw [heq_d]
  ring

/-- Local 2-vertex preimage witness `W_e` (`(a_u, a_v) = (0, 1)`) on edge `e = {u, v}` (`u < v`). -/
abbrev cliqueEdgePreimage (m : ℕ) (e : CliqueEdge (m + 3)) :
    EdgePreimageData 0 (m + 2) 0 (Fin 2) 0 (m + 2) 0 (Fin 2) where
  b₀_u := 0
  b₀_v := 0
  k_ext_u := m + 1
  k_ext_v := m + 1
  r_e := 1
  σ_u := splitAtPort (edgePortU e)
  σ_v := splitAtPort (edgePortV e)
  ψ_int_u := fun _ p =>
    (if p.1.1 = 0 ∧ p.1.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
      deltaVec (targetBits e.1.1 0) p.2
  hψ_u_norm := fun _ => vecNormSq_acceptDelta (targetBits e.1.1 0)
  ψ_int_v := fun _ p =>
    (if p.1.1 = 0 ∧ p.1.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
      deltaVec (targetBits e.1.2 1) p.2
  hψ_v_norm := fun _ => vecNormSq_acceptDelta (targetBits e.1.2 1)
  τ_ext_u := deltaVec ((splitEquivFun (m + 1) 1 (splitAtPort (edgePortU e)) (Fin 2)
    (targetBits e.1.1 0)).1)
  hτ_ext_u := vecNormSq_deltaVec _
  τ_ext_v := deltaVec ((splitEquivFun (m + 1) 1 (splitAtPort (edgePortV e)) (Fin 2)
    (targetBits e.1.2 1)).1)
  hτ_ext_v := vecNormSq_deltaVec _
  τ_edge := deltaVec (fun _ : Fin 1 => (1 : Fin 2))
  hτ_edge := vecNormSq_deltaVec _
  hψ_u_zero := cliqueEdgePreimage_hψ_u_zero m e
  hψ_v_zero := cliqueEdgePreimage_hψ_v_zero m e

theorem edgePreimageVec_mem_undeformed (m : ℕ) (e : CliqueEdge (m + 3)) :
    edgePreimageVec (cliqueEdgePreimage m e) ∈ undeformedEdgeSubspace e := by
  let E := cliqueEdgePreimage m e
  let j_u := edgePortU e
  let j_v := edgePortV e
  have hbit_u : targetBits e.1.1 0 j_u = 1 := by
    unfold targetBits j_u edgePortU
    rw [neighborOfPort_portOfNeighbor]
    simp only [e.2, ↓reduceIte, flipBit_zero]
  have hbit_v : targetBits e.1.2 1 j_v = 1 := by
    unfold targetBits j_v edgePortV
    rw [neighborOfPort_portOfNeighbor]
    have hnot : ¬(e.1.2 < e.1.1) := not_lt_of_gt e.2
    simp only [hnot, ↓reduceIte]
  have hsliceU_zero : ∀ (z_e : Fin E.r_e → Fin 2) (cu : CliqueVertexCfg m),
      edgeSliceU E z_e cu ≠ 0 →
        cu.2 = (0, 0) ∧
          (fun j => (outWires cu j).1) = targetBits e.1.1 0 ∧
          (outWires cu j_u).2 = z_e 0 := by
    intro z_e cu hne
    rcases cu with ⟨w, mb⟩
    have h1 : mb = (0, 0) ∧ (fun j => (outWires (w, mb) j).1) = targetBits e.1.1 0 := by
      by_contra hbad
      apply hne
      unfold edgeSliceU rawVertexVec
      dsimp only
      have hsum0 : (∑ F_int : Fin 0 → Fin 4,
          multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).1 *
            E.ψ_int_u F_int (mb, fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1)) = 0 := by
        refine Finset.sum_eq_zero fun F_int _ => ?_
        have hψ0 : E.ψ_int_u F_int
            (mb, fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1) = 0 := by
          change (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
              deltaVec (targetBits e.1.1 0) (fun j => (outWires (w, mb) j).1) = 0
          by_cases hmb : mb.1 = 0 ∧ mb.2 = (0 : Fin 2)
          · have ht : (fun j => (outWires (w, mb) j).1) ≠ targetBits e.1.1 0 := fun h =>
              hbad ⟨Prod.ext hmb.1 hmb.2, h⟩
            unfold deltaVec
            simp only [hmb, and_self, ↓reduceIte, ht, mul_zero]
          · simp only [hmb, ↓reduceIte, zero_mul]
        rw [hψ0, mul_zero]
      rw [hsum0, mul_zero, zero_mul]
    have h2 : (outWires (w, mb) j_u).2 = z_e 0 := by
      by_contra hbad
      apply hne
      unfold edgeSliceU rawVertexVec
      dsimp only
      have htau0 : sliceTau E.k_ext_u E.r_e E.σ_u E.τ_ext_u z_e
          (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).2) = 0 := by
        unfold sliceTau
        have hsp2 : (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2)
            (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).2)).2 ≠ z_e := by
          intro heq
          apply hbad
          have hr : (splitEquivFun (m + 1) 1 (splitAtPort j_u) (Fin 2)
              (fun j => (outWires (w, mb) j).2)).2 (0 : Fin 1) = z_e 0 :=
            congrFun heq 0
          exact hr
        simp only [hsp2, ↓reduceIte]
      rw [htau0, star_zero, mul_zero]
    exact ⟨h1.1, h1.2, h2⟩
  have hsliceV_zero : ∀ (z_e : Fin E.r_e → Fin 2) (cv : CliqueVertexCfg m),
      edgeSliceV E z_e cv ≠ 0 →
        cv.2 = (0, 0) ∧
          (fun j => (outWires cv j).1) = targetBits e.1.2 1 ∧
          (outWires cv j_v).2 = z_e 0 := by
    intro z_e cv hne
    rcases cv with ⟨w, mb⟩
    have h1 : mb = (0, 0) ∧ (fun j => (outWires (w, mb) j).1) = targetBits e.1.2 1 := by
      by_contra hbad
      apply hne
      unfold edgeSliceV rawVertexVec
      dsimp only
      have hsum0 : (∑ F_int : Fin 0 → Fin 4,
          multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).1 *
            E.ψ_int_v F_int (mb, fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1)) = 0 := by
        refine Finset.sum_eq_zero fun F_int _ => ?_
        have hψ0 : E.ψ_int_v F_int
            (mb, fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).1) = 0 := by
          change (if mb.1 = 0 ∧ mb.2 = (0 : Fin 2) then (1 : ℂ) else 0) *
              deltaVec (targetBits e.1.2 1) (fun j => (outWires (w, mb) j).1) = 0
          by_cases hmb : mb.1 = 0 ∧ mb.2 = (0 : Fin 2)
          · have ht : (fun j => (outWires (w, mb) j).1) ≠ targetBits e.1.2 1 := fun h =>
              hbad ⟨Prod.ext hmb.1 hmb.2, h⟩
            unfold deltaVec
            simp only [hmb, and_self, ↓reduceIte, ht, mul_zero]
          · simp only [hmb, ↓reduceIte, zero_mul]
        rw [hψ0, mul_zero]
      rw [hsum0, mul_zero, zero_mul]
    have h2 : (outWires (w, mb) j_v).2 = z_e 0 := by
      by_contra hbad
      apply hne
      unfold edgeSliceV rawVertexVec
      dsimp only
      have htau0 : sliceTau E.k_ext_v E.r_e E.σ_v E.τ_ext_v z_e
          (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).2) = 0 := by
        unfold sliceTau
        have hsp2 : (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2)
            (fun j => ((splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) w).2 j).2)).2 ≠ z_e := by
          intro heq
          apply hbad
          have hr : (splitEquivFun (m + 1) 1 (splitAtPort j_v) (Fin 2)
              (fun j => (outWires (w, mb) j).2)).2 (0 : Fin 1) = z_e 0 :=
            congrFun heq 0
          exact hr
        simp only [hsp2, ↓reduceIte]
      rw [htau0, star_zero, mul_zero]
    exact ⟨h1.1, h1.2, h2⟩
  refine ⟨?_, ?_⟩
  · intro ⟨cu, cv⟩ hbad
    change (invSqrt2C ^ E.r_e) *
        (∑ z_e : Fin E.r_e → Fin 2, edgeSliceU E z_e cu * edgeSliceV E z_e cv) = 0
    suffices hs : (∑ z_e : Fin E.r_e → Fin 2,
        edgeSliceU E z_e cu * edgeSliceV E z_e cv) = 0 by
      rw [hs, mul_zero]
    refine Finset.sum_eq_zero fun z_e _ => ?_
    by_contra hprod
    have hu_ne : edgeSliceU E z_e cu ≠ 0 := left_ne_zero_of_mul hprod
    have hv_ne : edgeSliceV E z_e cv ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨hcu2, hcu_t, hcu_z⟩ := hsliceU_zero z_e cu hu_ne
    obtain ⟨hcv2, hcv_t, hcv_z⟩ := hsliceV_zero z_e cv hv_ne
    apply hbad
    refine ⟨⟨hcu2, 0, hcu_t⟩, ⟨hcv2, 1, hcv_t⟩, ?_, ?_⟩
    · have h1 := congrFun hcu_t j_u
      have h2 := congrFun hcv_t j_v
      rw [h1, h2, hbit_u, hbit_v]
    · exact hcu_z.trans hcv_z.symm
  · intro ⟨cu, cv⟩
    have heval : ∀ b : Fin 2,
        edgePreimageVec E (setEdgePartnerBits e b (cu, cv)) =
          (invSqrt2C ^ E.r_e) *
            (edgeSliceU E (fun _ => b) (setPartnerBit j_u b cu) *
              edgeSliceV E (fun _ => b) (setPartnerBit j_v b cv)) := by
      intro b
      change (invSqrt2C ^ E.r_e) *
          (∑ z_e : Fin E.r_e → Fin 2,
            edgeSliceU E z_e (setPartnerBit j_u b cu) *
              edgeSliceV E z_e (setPartnerBit j_v b cv)) = _
      congr 1
      rw [Finset.sum_eq_single (fun _ : Fin E.r_e => b)]
      · intro z_e _ hne
        have hz : z_e 0 ≠ b := by
          intro h0
          apply hne
          funext r
          have hr : r = (0 : Fin 1) := Subsingleton.elim _ _
          rw [hr, h0]
        by_cases hu0 : edgeSliceU E z_e (setPartnerBit j_u b cu) = 0
        · rw [hu0, zero_mul]
        · obtain ⟨_, _, hcu_z⟩ := hsliceU_zero z_e (setPartnerBit j_u b cu) hu0
          rw [outWires_setPartnerBit, Function.update_self] at hcu_z
          exact absurd hcu_z.symm hz
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heval 0, heval 1]
    have hu_eq : edgeSliceU E (fun _ => 0) (setPartnerBit j_u 0 cu) =
        edgeSliceU E (fun _ => 1) (setPartnerBit j_u 1 cu) := by
      have htau_u : ∀ b : Fin 2,
          sliceTau E.k_ext_u E.r_e E.σ_u E.τ_ext_u (fun _ => b)
            (fun j => (outWires (setPartnerBit j_u b cu) j).2) =
          E.τ_ext_u (fun i => (outWires cu (E.σ_u (Sum.inl i))).2) := by
        intro b
        unfold sliceTau
        have hsp2 : (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2)
            (fun j => (outWires (setPartnerBit j_u b cu) j).2)).2 = (fun _ => b) := by
          funext r
          change (outWires (setPartnerBit j_u b cu) (splitAtPort j_u (Sum.inr r))).2 = b
          rw [splitAtPort_inr, outWires_setPartnerBit, Function.update_self]
        have hsp1 : (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2)
            (fun j => (outWires (setPartnerBit j_u b cu) j).2)).1 =
            (fun i => (outWires cu (E.σ_u (Sum.inl i))).2) := by
          funext i
          change (outWires (setPartnerBit j_u b cu) (splitAtPort j_u (Sum.inl i))).2 =
            (outWires cu (splitAtPort j_u (Sum.inl i))).2
          rw [outWires_setPartnerBit, Function.update_of_ne (splitAtPort_inl_ne j_u i)]
        simp only [hsp2, ↓reduceIte, hsp1]
      have hsp1_eq : ∀ b : Fin 2,
          (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_u b cu).1).1 =
            (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) cu.1).1 := by
        intro b
        unfold setPartnerBit
        dsimp only
        rw [(splitFinAdd 0 (m + 2) (Fin 2 × Fin 2)).apply_symm_apply]
      unfold edgeSliceU rawVertexVec
      change ((1 / 2 : ℂ) ^ 0) *
          (∑ F_int : Fin 0 → Fin 4,
            multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_u 0 cu).1).1 *
              E.ψ_int_u F_int
                ((setPartnerBit j_u 0 cu).2, fun j => (outWires (setPartnerBit j_u 0 cu) j).1)) *
          star (sliceTau E.k_ext_u E.r_e E.σ_u E.τ_ext_u (fun _ => 0)
            (fun j => (outWires (setPartnerBit j_u 0 cu) j).2)) =
        ((1 / 2 : ℂ) ^ 0) *
          (∑ F_int : Fin 0 → Fin 4,
            multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_u 1 cu).1).1 *
              E.ψ_int_u F_int
                ((setPartnerBit j_u 1 cu).2, fun j => (outWires (setPartnerBit j_u 1 cu) j).1)) *
          star (sliceTau E.k_ext_u E.r_e E.σ_u E.τ_ext_u (fun _ => 1)
            (fun j => (outWires (setPartnerBit j_u 1 cu) j).2))
      rw [htau_u 0, htau_u 1, hsp1_eq 0, hsp1_eq 1,
        outWires_fst_setPartnerBit j_u 0 cu, outWires_fst_setPartnerBit j_u 1 cu]
      rfl
    have hv_eq : edgeSliceV E (fun _ => 0) (setPartnerBit j_v 0 cv) =
        edgeSliceV E (fun _ => 1) (setPartnerBit j_v 1 cv) := by
      have htau_v : ∀ b : Fin 2,
          sliceTau E.k_ext_v E.r_e E.σ_v E.τ_ext_v (fun _ => b)
            (fun j => (outWires (setPartnerBit j_v b cv) j).2) =
          E.τ_ext_v (fun i => (outWires cv (E.σ_v (Sum.inl i))).2) := by
        intro b
        unfold sliceTau
        have hsp2 : (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2)
            (fun j => (outWires (setPartnerBit j_v b cv) j).2)).2 = (fun _ => b) := by
          funext r
          change (outWires (setPartnerBit j_v b cv) (splitAtPort j_v (Sum.inr r))).2 = b
          rw [splitAtPort_inr, outWires_setPartnerBit, Function.update_self]
        have hsp1 : (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2)
            (fun j => (outWires (setPartnerBit j_v b cv) j).2)).1 =
            (fun i => (outWires cv (E.σ_v (Sum.inl i))).2) := by
          funext i
          change (outWires (setPartnerBit j_v b cv) (splitAtPort j_v (Sum.inl i))).2 =
            (outWires cv (splitAtPort j_v (Sum.inl i))).2
          rw [outWires_setPartnerBit, Function.update_of_ne (splitAtPort_inl_ne j_v i)]
        simp only [hsp2, ↓reduceIte, hsp1]
      have hsp1_eq : ∀ b : Fin 2,
          (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_v b cv).1).1 =
            (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) cv.1).1 := by
        intro b
        unfold setPartnerBit
        dsimp only
        rw [(splitFinAdd 0 (m + 2) (Fin 2 × Fin 2)).apply_symm_apply]
      unfold edgeSliceV rawVertexVec
      change ((1 / 2 : ℂ) ^ 0) *
          (∑ F_int : Fin 0 → Fin 4,
            multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_v 0 cv).1).1 *
              E.ψ_int_v F_int
                ((setPartnerBit j_v 0 cv).2, fun j => (outWires (setPartnerBit j_v 0 cv) j).1)) *
          star (sliceTau E.k_ext_v E.r_e E.σ_v E.τ_ext_v (fun _ => 0)
            (fun j => (outWires (setPartnerBit j_v 0 cv) j).2)) =
        ((1 / 2 : ℂ) ^ 0) *
          (∑ F_int : Fin 0 → Fin 4,
            multiBellVec F_int (splitFinAdd 0 (m + 2) (Fin 2 × Fin 2) (setPartnerBit j_v 1 cv).1).1 *
              E.ψ_int_v F_int
                ((setPartnerBit j_v 1 cv).2, fun j => (outWires (setPartnerBit j_v 1 cv) j).1)) *
          star (sliceTau E.k_ext_v E.r_e E.σ_v E.τ_ext_v (fun _ => 1)
            (fun j => (outWires (setPartnerBit j_v 1 cv) j).2))
      rw [htau_v 0, htau_v 1, hsp1_eq 0, hsp1_eq 1,
        outWires_fst_setPartnerBit j_v 0 cv, outWires_fst_setPartnerBit j_v 1 cv]
      rfl
    rw [hu_eq, hv_eq]

/-- Concrete exact-projector `BNZ26` distributed teleportation-PEPS parent + output Hamiltonian
model on `K_{m+3}` (`m : ℕ`) with gray-box parameter `δ`. -/
abbrev cliqueBNZModel (m : ℕ) (δ : ℝ) :
    DistributedPEPSModel (Fin (m + 3)) (CliqueEdge (m + 3)) (fun _ => 0) where
  ep_u := fun e => e.1.1
  ep_v := fun e => e.1.2
  ep_ne := fun e => ne_of_lt e.2
  s_int := fun _ => 0
  k_out := fun _ => m + 2
  β := fun _ => Fin 2
  instFintypeβ := fun _ => inferInstance
  instDecEqβ := fun _ => inferInstance
  b₀ := fun _ => 0
  d := fun _ => Fintype.card (CliqueVertexCfg m)
  siteEquiv := fun _ => Fintype.equivFin (CliqueVertexCfg m)
  h_v_raw := fun v => orthComplProjMatrix (deformedVertexSubspace m δ v)
  h_v_psd := fun v => posSemidef_orthComplProjMatrix (deformedVertexSubspace m δ v)
  h_v_le_one := fun v => posSemidef_one_sub_orthComplProjMatrix (deformedVertexSubspace m δ v)
  h_e_raw := fun e => orthComplProjMatrix (deformedEdgeSubspace m δ e)
  h_e_psd := fun e => posSemidef_orthComplProjMatrix (deformedEdgeSubspace m δ e)
  h_e_le_one := fun e => posSemidef_one_sub_orthComplProjMatrix (deformedEdgeSubspace m δ e)
  h_out_raw := fun _ => cliqueOutputProj m
  h_out_psd := fun _ => posSemidef_cliqueOutputProj m
  h_out_accept := fun _ => cliqueOutputProj_accept m

theorem clique_hWv_ker (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (v : Fin (m + 3)) :
    (cliqueBNZModel m δ).h_v_raw v *ᵥ
      (deformVertexOp (M := 0) (β := Fin 2)
        (bnzIsotropicLam (0 + (m + 2)) δ) 1 *ᵥ
        vertexPreimageVec (cliqueVertexPreimage m v)) = 0 := by
  dsimp [cliqueBNZModel]
  rw [orthComplProjMatrix_mulVec_eq_zero_iff]
  change cliqueDeformInvOp m δ *ᵥ
      (cliqueDeformOp m δ *ᵥ vertexPreimageVec (cliqueVertexPreimage m v)) ∈
    undeformedVertexSubspace v
  rw [Matrix.mulVec_mulVec, cliqueDeformInvOp_mul m hδ, Matrix.one_mulVec]
  exact vertexPreimageVec_mem_undeformed m v

theorem clique_hWe_ker (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (e : CliqueEdge (m + 3)) :
    (cliqueBNZModel m δ).h_e_raw e *ᵥ
      (deformPairOp
        (deformVertexOp (M := 0) (β := Fin 2) (bnzIsotropicLam (0 + (m + 2)) δ) 1)
        (deformVertexOp (M := 0) (β := Fin 2) (bnzIsotropicLam (0 + (m + 2)) δ) 1) *ᵥ
        edgePreimageVec (cliqueEdgePreimage m e)) = 0 := by
  let x : CliqueVertexCfg m × CliqueVertexCfg m → ℂ :=
    deformPairOp (cliqueDeformOp m δ) (cliqueDeformOp m δ) *ᵥ
      edgePreimageVec (cliqueEdgePreimage m e)
  have hx : x ∈ deformedEdgeSubspace m δ e := by
    change deformPairOp (cliqueDeformInvOp m δ) (cliqueDeformInvOp m δ) *ᵥ
        (deformPairOp (cliqueDeformOp m δ) (cliqueDeformOp m δ) *ᵥ
          edgePreimageVec (cliqueEdgePreimage m e)) ∈
      undeformedEdgeSubspace e
    rw [Matrix.mulVec_mulVec, deformPairOp_mul, cliqueDeformInvOp_mul m hδ, deformPairOp_one]
    have hone : (1 : Matrix (CliqueVertexCfg m × CliqueVertexCfg m)
          (CliqueVertexCfg m × CliqueVertexCfg m) ℂ) *ᵥ
        edgePreimageVec (cliqueEdgePreimage m e) =
        edgePreimageVec (cliqueEdgePreimage m e) :=
      Matrix.one_mulVec _
    convert edgePreimageVec_mem_undeformed m e using 1
    convert hone
  exact (orthComplProjMatrix_mulVec_eq_zero_iff (deformedEdgeSubspace m δ e) x).mpr hx

end CliqueBNZModelConstruction

/-! ## Section 4: Global Inverse Deformation, Uniform Combinatorial Soundness, and Main Theorem C -/

section GlobalInverseDeformationAndMainSeparation

/-- Global `(m + 3)`-fold tensor-product matrix action `(⨂_{v : Fin (m + 3)} A_v) Φ` on
vertex-configuration words `Fin (m + 3) → CliqueVertexCfg m`. -/
def tensorProdAct {m : ℕ}
    (A : Fin (m + 3) → Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ)
    (Φ : (Fin (m + 3) → CliqueVertexCfg m) → ℂ) :
    (Fin (m + 3) → CliqueVertexCfg m) → ℂ :=
  fun c => ∑ c' : Fin (m + 3) → CliqueVertexCfg m, (∏ v : Fin (m + 3), A v (c v) (c' v)) * Φ c'

theorem tensorProdAct_zero {m : ℕ}
    (A : Fin (m + 3) → Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ) :
    tensorProdAct A 0 = 0 := by
  funext c; simp [tensorProdAct]

theorem tensorProdAct_comp {m : ℕ}
    (A B : Fin (m + 3) → Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ)
    (Φ : (Fin (m + 3) → CliqueVertexCfg m) → ℂ) :
    tensorProdAct A (tensorProdAct B Φ) =
      tensorProdAct (fun v => A v * B v) Φ := by
  funext c
  unfold tensorProdAct
  calc (∑ c' : Fin (m + 3) → CliqueVertexCfg m,
          (∏ v : Fin (m + 3), A v (c v) (c' v)) *
            ∑ c'' : Fin (m + 3) → CliqueVertexCfg m,
              (∏ v : Fin (m + 3), B v (c' v) (c'' v)) * Φ c'')
      = ∑ c'' : Fin (m + 3) → CliqueVertexCfg m,
          (∑ c' : Fin (m + 3) → CliqueVertexCfg m,
            ∏ v : Fin (m + 3), (A v (c v) (c' v) * B v (c' v) (c'' v))) * Φ c'' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c'' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [← mul_assoc, Finset.prod_mul_distrib]
    _ = ∑ c'' : Fin (m + 3) → CliqueVertexCfg m,
          (∏ v : Fin (m + 3), (A v * B v) (c v) (c'' v)) * Φ c'' := by
        refine Finset.sum_congr rfl fun c'' _ => ?_
        congr 1
        exact (Fintype.prod_sum (fun (v : Fin (m + 3)) (x : CliqueVertexCfg m) =>
          A v (c v) x * B v x (c'' v))).symm

theorem tensorProdAct_one {m : ℕ} (Φ : (Fin (m + 3) → CliqueVertexCfg m) → ℂ) :
    tensorProdAct (fun _ => (1 : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ)) Φ = Φ := by
  funext c
  unfold tensorProdAct
  rw [Finset.sum_eq_single c]
  · have h1 : (∏ v : Fin (m + 3),
        (1 : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ) (c v) (c v)) = 1 := by
      simp
    rw [h1, one_mul]
  · intro c' _ hne
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (m + 3), c v₀ ≠ c' v₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun v => (hall v).symm)
    have hp0 : (∏ v : Fin (m + 3),
        (1 : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ) (c v) (c' v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp [hv₀]
    rw [hp0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

theorem tensorProdAct_deformInv_ne_zero {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Ψ_cfg : (Fin (m + 3) → CliqueVertexCfg m) → ℂ} (hΨ : Ψ_cfg ≠ 0) :
    tensorProdAct (fun _ => cliqueDeformInvOp m δ) Ψ_cfg ≠ 0 := by
  intro hzero
  apply hΨ
  have h1 := congrArg (tensorProdAct (fun _ => cliqueDeformOp m δ)) hzero
  rw [tensorProdAct_zero, tensorProdAct_comp] at h1
  have hmul : (fun _ : Fin (m + 3) => cliqueDeformOp m δ * cliqueDeformInvOp m δ) =
      (fun _ : Fin (m + 3) => (1 : Matrix (CliqueVertexCfg m) (CliqueVertexCfg m) ℂ)) := by
    funext _; rw [cliqueDeformOp_mul_inv m hδ]
  rw [hmul, tensorProdAct_one] at h1
  exact h1

/-- Equivalence `{w : Fin (m + 3) // w ∈ ({u, v} : Finset (Fin (m + 3)))} → α ≃ α × α` for
`u ≠ v`. -/
def pairSubtypeFunEquiv {m : ℕ} {u v : Fin (m + 3)} (huv : u ≠ v) (α : Type*) :
    ({w : Fin (m + 3) // w ∈ ({u, v} : Finset (Fin (m + 3)))} → α) ≃ α × α where
  toFun f :=
    (f ⟨u, Finset.mem_insert_self u {v}⟩,
     f ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
  invFun p i := if i.1 = u then p.1 else p.2
  left_inv f := by
    funext ⟨w, hw⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp
    · have hwv : w = v := Finset.mem_singleton.mp hw'
      subst hwv
      simp [huv.symm]
  right_inv := by
    rintro ⟨a, b⟩
    simp [huv.symm]

/-- If `edgeSpinTerm e *ᵥ Ψ = 0` on `K_{m+3}`, then the inverse-deformed state
`Φ = (⨂_w D_w⁻¹) Ψ_cfg` vanishes on every global configuration `c` whose `(u_e, v_e)` pair falls
outside `isValidEdgeSupport e`. -/
theorem tensorProdAct_inv_eq_zero_of_edge_ker (m : ℕ) {δ : ℝ}
    (e : CliqueEdge (m + 3))
    (Ψ : SpinWord (cliqueBNZModel m δ).d → ℂ)
    (he_ker : (cliqueBNZModel m δ).edgeSpinTerm e *ᵥ Ψ = 0)
    (c : Fin (m + 3) → CliqueVertexCfg m)
    (hbad : ¬ isValidEdgeSupport e (c e.1.1, c e.1.2)) :
    tensorProdAct (fun _ => cliqueDeformInvOp m δ)
      (fun c' => Ψ (fun w => (cliqueBNZModel m δ).siteEquiv w (c' w))) c = 0 := by
  let M := cliqueBNZModel m δ
  let u : Fin (m + 3) := e.1.1
  let v : Fin (m + 3) := e.1.2
  have huv : u ≠ v := ne_of_lt e.2
  let Ψ_cfg : (Fin (m + 3) → CliqueVertexCfg m) → ℂ :=
    fun c' => Ψ (fun w => M.siteEquiv w (c' w))
  let ep := Equiv.piEquivPiSubtypeProd
    (fun w : Fin (m + 3) => w ∈ ({u, v} : Finset (Fin (m + 3))))
    (fun _ => CliqueVertexCfg m)
  let ep2 := pairSubtypeFunEquiv huv (CliqueVertexCfg m)
  let efull : (Fin (m + 3) → CliqueVertexCfg m) ≃
      (CliqueVertexCfg m × CliqueVertexCfg m) ×
        ({w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))} → CliqueVertexCfg m) :=
    ep.trans (Equiv.prodCongr ep2 (Equiv.refl _))
  have hfu : ∀ (cu' cv' : CliqueVertexCfg m)
      (c_off : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))} → CliqueVertexCfg m),
      efull.symm ((cu', cv'), c_off) u = cu' := by
    intro cu' cv' c_off
    have hu_in : u ∈ ({u, v} : Finset (Fin (m + 3))) := Finset.mem_insert_self u {v}
    dsimp [efull, ep, ep2, Equiv.piEquivPiSubtypeProd, pairSubtypeFunEquiv]
    simp [hu_in]
  have hfv : ∀ (cu' cv' : CliqueVertexCfg m)
      (c_off : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))} → CliqueVertexCfg m),
      efull.symm ((cu', cv'), c_off) v = cv' := by
    intro cu' cv' c_off
    have hv_in : v ∈ ({u, v} : Finset (Fin (m + 3))) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    dsimp [efull, ep, ep2, Equiv.piEquivPiSubtypeProd, pairSubtypeFunEquiv]
    simp [hv_in, huv.symm]
  have hfoff : ∀ (cu' cv' : CliqueVertexCfg m)
      (c_off : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))} → CliqueVertexCfg m)
      (w : Fin (m + 3)) (hw : w ∉ ({u, v} : Finset (Fin (m + 3)))),
      efull.symm ((cu', cv'), c_off) w = c_off ⟨w, hw⟩ := by
    intro cu' cv' c_off w hw
    dsimp [efull, ep, ep2, Equiv.piEquivPiSubtypeProd]
    simp [hw]
  have hslice_vanish : ∀ c_off :
      {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))} → CliqueVertexCfg m,
      (∑ cu' : CliqueVertexCfg m, ∑ cv' : CliqueVertexCfg m,
        cliqueDeformInvOp m δ (c u) cu' * cliqueDeformInvOp m δ (c v) cv' *
          Ψ_cfg (efull.symm ((cu', cv'), c_off))) = 0 := by
    intro c_off
    let y_off : WordOff M.d ({u, v} : Finset (Fin (m + 3))) :=
      fun i => M.siteEquiv i.1 (c_off i)
    let slice : CliqueVertexCfg m × CliqueVertexCfg m → ℂ :=
      fun p => Ψ_cfg (efull.symm (p, c_off))
    have hloc := local_ker_of_spinLift_mulVec_eq_zero ({u, v} : Finset (Fin (m + 3)))
      (reindexOp (pairWordEquiv M.siteEquiv huv) (M.h_e_raw e)) Ψ he_ker y_off
    have harg : (fun x : WordOn M.d ({u, v} : Finset (Fin (m + 3))) =>
        Ψ ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off))) =
        fun x : WordOn M.d ({u, v} : Finset (Fin (m + 3))) =>
          slice (pairWordEquiv M.siteEquiv huv x) := by
      funext x
      dsimp only [slice, Ψ_cfg]
      congr 1
      funext w
      by_cases hw : w ∈ ({u, v} : Finset (Fin (m + 3)))
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · rw [hfu]
          change ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off)) u =
            M.siteEquiv u ((pairWordEquiv M.siteEquiv huv x).1)
          have hu_in : u ∈ ({u, v} : Finset (Fin (m + 3))) := Finset.mem_insert_self u {v}
          have hsp_u : ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off)) u =
              x ⟨u, hu_in⟩ := by
            simp [splitSpinSites, Equiv.piEquivPiSubtypeProd]
          rw [hsp_u]
          dsimp [pairWordEquiv]
          exact ((M.siteEquiv u).apply_symm_apply _).symm
        · have hwv : w = v := Finset.mem_singleton.mp hw'
          subst hwv
          rw [hfv]
          change ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off)) v =
            M.siteEquiv v ((pairWordEquiv M.siteEquiv huv x).2)
          have hv_in : v ∈ ({u, v} : Finset (Fin (m + 3))) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          have hsp_v : ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off)) v =
              x ⟨v, hv_in⟩ := by
            simp [splitSpinSites, Equiv.piEquivPiSubtypeProd]
          rw [hsp_v]
          dsimp [pairWordEquiv]
          exact ((M.siteEquiv v).apply_symm_apply _).symm
      · rw [hfoff _ _ c_off w hw]
        have hw_ne : w ≠ u ∧ w ≠ v := by simpa using hw
        have hsp_w : ((splitSpinSites M.d ({u, v} : Finset (Fin (m + 3)))).symm (x, y_off)) w =
            y_off ⟨w, hw⟩ := by
          simp [splitSpinSites, Equiv.piEquivPiSubtypeProd, hw_ne.1, hw_ne.2]
        rw [hsp_w]
    rw [harg] at hloc
    have hraw_ker : M.h_e_raw e *ᵥ slice = 0 := by
      funext p
      have hp := congrFun hloc ((pairWordEquiv M.siteEquiv huv).symm p)
      rw [Pi.zero_apply, reindexOp_mulVec, Equiv.apply_symm_apply] at hp
      simpa using hp
    have hmem : slice ∈ deformedEdgeSubspace m δ e :=
      (orthComplProjMatrix_mulVec_eq_zero_iff (deformedEdgeSubspace m δ e) slice).mp hraw_ker
    have hund : deformPairOp (cliqueDeformInvOp m δ) (cliqueDeformInvOp m δ) *ᵥ slice ∈
        undeformedEdgeSubspace e := hmem
    have h0 := hund.1 (c u, c v) hbad
    have hexpand : (deformPairOp (cliqueDeformInvOp m δ) (cliqueDeformInvOp m δ) *ᵥ slice)
        (c u, c v) =
        ∑ cu' : CliqueVertexCfg m, ∑ cv' : CliqueVertexCfg m,
          cliqueDeformInvOp m δ (c u) cu' * cliqueDeformInvOp m δ (c v) cv' *
            slice (cu', cv') := by
      change ∑ p : CliqueVertexCfg m × CliqueVertexCfg m,
          (cliqueDeformInvOp m δ (c u) p.1 * cliqueDeformInvOp m δ (c v) p.2) * slice p = _
      exact Fintype.sum_prod_type _
    rw [← hexpand]
    exact h0
  change (∑ c' : Fin (m + 3) → CliqueVertexCfg m,
      (∏ w : Fin (m + 3), cliqueDeformInvOp m δ (c w) (c' w)) * Ψ_cfg c') = 0
  rw [← Equiv.sum_comp efull.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun c_off _ => ?_
  rw [Fintype.sum_prod_type]
  have hprod_split : ∀ (cu' cv' : CliqueVertexCfg m),
      (∏ w : Fin (m + 3), cliqueDeformInvOp m δ (c w) (efull.symm ((cu', cv'), c_off) w)) =
        (cliqueDeformInvOp m δ (c u) cu' * cliqueDeformInvOp m δ (c v) cv') *
          (∏ i : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))},
            cliqueDeformInvOp m δ (c i.1) (c_off i)) := by
    intro cu' cv'
    let f : Fin (m + 3) → ℂ :=
      fun w => cliqueDeformInvOp m δ (c w) (efull.symm ((cu', cv'), c_off) w)
    have h1 := (Finset.prod_mul_prod_compl ({u, v} : Finset (Fin (m + 3))) f).symm
    rw [h1]
    congr 1
    · rw [Finset.prod_pair huv]
      dsimp only [f]
      rw [hfu, hfv]
    · calc (∏ w ∈ ({u, v} : Finset (Fin (m + 3)))ᶜ, f w)
          = ∏ i : {w : Fin (m + 3) // w ∈ ({u, v} : Finset (Fin (m + 3)))ᶜ}, f i.1 :=
            Finset.prod_subtype ({u, v} : Finset (Fin (m + 3)))ᶜ (fun _ => Iff.rfl) f
        _ = ∏ i : {w : Fin (m + 3) // w ∈ ({u, v} : Finset (Fin (m + 3)))ᶜ},
              cliqueDeformInvOp m δ (c i.1) (c_off ⟨i.1, Finset.mem_compl.mp i.2⟩) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [f]
            rw [hfoff cu' cv' c_off i.1 (Finset.mem_compl.mp i.2)]
        _ = ∏ i : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))},
              cliqueDeformInvOp m δ (c i.1) (c_off i) := by
            refine Fintype.prod_equiv
              { toFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
                invFun := fun j => ⟨j.1, Finset.mem_compl.mpr j.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  calc (∑ cu' : CliqueVertexCfg m, ∑ cv' : CliqueVertexCfg m,
          (∏ w : Fin (m + 3), cliqueDeformInvOp m δ (c w) (efull.symm ((cu', cv'), c_off) w)) *
            Ψ_cfg (efull.symm ((cu', cv'), c_off)))
      = (∏ i : {w : Fin (m + 3) // w ∉ ({u, v} : Finset (Fin (m + 3)))},
          cliqueDeformInvOp m δ (c i.1) (c_off i)) *
          (∑ cu' : CliqueVertexCfg m, ∑ cv' : CliqueVertexCfg m,
            cliqueDeformInvOp m δ (c u) cu' * cliqueDeformInvOp m δ (c v) cv' *
              Ψ_cfg (efull.symm ((cu', cv'), c_off))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cu' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cv' _ => ?_
        rw [hprod_split cu' cv']
        ring
    _ = 0 := by rw [hslice_vanish c_off, mul_zero]

/-- Boolean indicator of coherent color branch `a = 1` at vertex `v : Fin (m + 3)`. -/
def inBranch1 {m : ℕ} (v : Fin (m + 3)) (cv : CliqueVertexCfg m) : Bool :=
  decide (cv.2 = (0, 0) ∧ (fun j => (outWires cv j).1) = targetBits v 1)

theorem not_isValidEdgeSupport_of_inBranch1_eq {m : ℕ} (e : CliqueEdge (m + 3))
    (cu cv : CliqueVertexCfg m)
    (heq : inBranch1 e.1.1 cu = inBranch1 e.1.2 cv) :
    ¬ isValidEdgeSupport e (cu, cv) := by
  rintro ⟨⟨hcu2, a_u, hcu_t⟩, ⟨hcv2, a_v, hcv_t⟩, hmsg, _⟩
  have h1 := congrFun hcu_t (edgePortU e)
  have h2 := congrFun hcv_t (edgePortV e)
  dsimp at h1 h2
  have htu : targetBits e.1.1 a_u (edgePortU e) = flipBit a_u := by
    unfold targetBits edgePortU
    rw [neighborOfPort_portOfNeighbor]
    simp only [e.2, ↓reduceIte]
  have htv : targetBits e.1.2 a_v (edgePortV e) = a_v := by
    unfold targetBits edgePortV
    rw [neighborOfPort_portOfNeighbor]
    have hnot : ¬(e.1.2 < e.1.1) := not_lt_of_gt e.2
    simp only [hnot, ↓reduceIte]
  have hflip : flipBit a_u = a_v := by
    rw [← htu, ← h1, hmsg, h2, htv]
  fin_cases a_u
  · have hav : a_v = 1 := by simpa using hflip.symm
    subst hav
    have hbu : inBranch1 e.1.1 cu = false := by
      unfold inBranch1
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h1'⟩
      exact targetBits_zero_ne_one e.1.1 (hcu_t.symm.trans h1')
    have hbv : inBranch1 e.1.2 cv = true := by
      unfold inBranch1
      rw [decide_eq_true_iff]
      exact ⟨hcv2, hcv_t⟩
    rw [hbu, hbv] at heq
    exact Bool.false_ne_true heq
  · have hav : a_v = 0 := by simpa using hflip.symm
    subst hav
    have hbu : inBranch1 e.1.1 cu = true := by
      unfold inBranch1
      rw [decide_eq_true_iff]
      exact ⟨hcu2, hcu_t⟩
    have hbv : inBranch1 e.1.2 cv = false := by
      unfold inBranch1
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h1'⟩
      exact targetBits_zero_ne_one e.1.2 (hcv_t.symm.trans h1')
    rw [hbu, hbv] at heq
    exact Bool.false_ne_true heq.symm

namespace DistributedPEPSModel

variable {V E_idx : Type}
  [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E_idx] [DecidableEq E_idx] [Nonempty E_idx]
  {M_meas : V → ℕ}
  (M : DistributedPEPSModel V E_idx M_meas)

/-- Combinatorial violated-constraint probability of `Ψ` under the `H_TN` constraint distribution
(`1 / (2 |V|)` per vertex constraint, `1 / (2 |E|)` per edge constraint; total probability mass
`= 1`). -/
def combEnergyTN (Ψ : SpinWord M.d → ℂ) : ℝ :=
  ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
    ((Finset.univ.filter (fun v : V => M.vertexSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ) +
  ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) *
    ((Finset.univ.filter (fun e : E_idx => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card : ℝ)

/-- Combinatorial violated-constraint probability of `Ψ` under the normalized probability
distribution of the full Hamiltonian `H = H_TN + 𝔼_v h_{out,v}` (`1 / (4 |V|)` per vertex
constraint, `1 / (4 |E|)` per edge constraint, `1 / (2 |V|)` per output constraint; total
probability mass `= 1`, matching `BNZ26` Section 9 Definition [Combinatorial energy]). -/
def combEnergyFull (Ψ : SpinWord M.d → ℂ) : ℝ :=
  ((1 : ℝ) / (4 * (Fintype.card V : ℝ))) *
    ((Finset.univ.filter (fun v : V => M.vertexSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ) +
  ((1 : ℝ) / (4 * (Fintype.card E_idx : ℝ))) *
    ((Finset.univ.filter (fun e : E_idx => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card : ℝ) +
  ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
    ((Finset.univ.filter (fun v : V => M.outputSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ)

omit [DecidableEq V] [DecidableEq E_idx] in
theorem combProbMass_full_eq_one :
    ((1 : ℝ) / (4 * (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) +
    ((1 : ℝ) / (4 * (Fintype.card E_idx : ℝ))) * (Fintype.card E_idx : ℝ) +
    ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) = 1 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hE : (Fintype.card E_idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hV, hE]
  norm_num

end DistributedPEPSModel

theorem isHermitian_and_idempotent_clique_edgeSpinTerm (m : ℕ) (δ : ℝ)
    (e : CliqueEdge (m + 3)) :
    ((cliqueBNZModel m δ).edgeSpinTerm e).IsHermitian ∧
      (cliqueBNZModel m δ).edgeSpinTerm e * (cliqueBNZModel m δ).edgeSpinTerm e =
        (cliqueBNZModel m δ).edgeSpinTerm e := by
  unfold DistributedPEPSModel.edgeSpinTerm
  apply isHermitian_and_idempotent_spinLift
  · exact isHermitian_reindexOp _ (isHermitian_orthComplProjMatrix _)
  · rw [reindexOp_mul]
    congr 1
    exact orthComplProjMatrix_mul_self _

/-- **Main Theorem C: Unconditional Separation Between Uniform Constant Combinatorial Soundness
and Exponentially Vanishing Quantum Spectral Gap on `BNZ26` Distributed Teleportation-PEPS
Hamiltonians (`K_{m+3}`, `m : ℕ`).**

For every `m : ℕ` (clique size `d = m + 3 ≥ 3`, communication degree `D = m + 2`) and every
gray-box parameter `δ > 0`, the concrete commuting 2-local `BNZ26` distributed teleportation-PEPS
parent + output Hamiltonian `M = cliqueBNZModel m δ` (`k_out = m + 2`, exact Hermitian idempotent
local projectors) satisfies:
1. **Universal Nonzero-State Frustration & Constant Combinatorial Gap**: For **every** nonzero
   quantum state `Ψ : SpinWord M.d → ℂ` (`Ψ ≠ 0`, arbitrarily entangled),
   - `Ψ` violates at least `1 / 3` of all `|E(K_{m+3})|` edge checks
     (`|E(K_{m+3})| ≤ 3 · |{e | M.edgeSpinTerm e *ᵥ Ψ ≠ 0}|`),
   - `1 / 6 ≤ M.combEnergyTN Ψ` and `1 / 12 ≤ M.combEnergyFull Ψ`, and
   - `0 < (vecInner Ψ (M.hamiltonian *ᵥ Ψ)).re` (`ker M.hamiltonian = {0}`);
2. **Simultaneous Exponential Separable Quantum Spectral Collapse**: The unentangled Bell-vacuum
   product state `M.vacSpinVec` (`‖M.vacSpinVec‖² = 1`) achieves zero output energy and satisfies
   `0 < (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ≤ (1 / 2)^(m + 2) · ((3 / 2) δ² + (8 / 9) δ⁴)`. -/
theorem bnz_clique_combinatorial_vs_quantum_gap_collapse
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let M := cliqueBNZModel m δ
    (∀ Ψ : SpinWord M.d → ℂ, Ψ ≠ 0 →
      Fintype.card (CliqueEdge (m + 3)) ≤
          3 * (Finset.univ.filter (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card ∧
        (1 / 6 : ℝ) ≤ M.combEnergyTN Ψ ∧
        (1 / 12 : ℝ) ≤ M.combEnergyFull Ψ ∧
        0 < (vecInner Ψ (M.hamiltonian *ᵥ Ψ)).re ∧
        M.hamiltonian *ᵥ Ψ ≠ 0) ∧
      vecNormSq M.vacSpinVec = 1 ∧
      (∀ v : Fin (m + 3), vecInner M.vacSpinVec (M.outputSpinTerm v *ᵥ M.vacSpinVec) = 0) ∧
      0 < (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ∧
      (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ≤
        ((1 / 2 : ℝ) ^ (m + 2)) * ((3 / 2 : ℝ) * δ ^ 2 + (8 / 9 : ℝ) * δ ^ 4) := by
  intro M
  have hall_Ψ : ∀ Ψ : SpinWord M.d → ℂ, Ψ ≠ 0 →
      Fintype.card (CliqueEdge (m + 3)) ≤
          3 * (Finset.univ.filter (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card ∧
        (1 / 6 : ℝ) ≤ M.combEnergyTN Ψ ∧
        (1 / 12 : ℝ) ≤ M.combEnergyFull Ψ ∧
        0 < (vecInner Ψ (M.hamiltonian *ᵥ Ψ)).re ∧
        M.hamiltonian *ᵥ Ψ ≠ 0 := by
    intro Ψ hΨ
    let Ψ_cfg : (Fin (m + 3) → CliqueVertexCfg m) → ℂ :=
      fun c' => Ψ (fun w => M.siteEquiv w (c' w))
    have hΨ_cfg : Ψ_cfg ≠ 0 := by
      intro h0
      apply hΨ
      funext w
      change Ψ w = 0
      have hw : Ψ_cfg (fun v => (M.siteEquiv v).symm (w v)) = 0 := by
        rw [h0]; rfl
      dsimp only [Ψ_cfg] at hw
      have harg : (fun v : Fin (m + 3) => M.siteEquiv v ((M.siteEquiv v).symm (w v))) = w := by
        funext v
        exact (M.siteEquiv v).apply_symm_apply (w v)
      rw [harg] at hw
      exact hw
    have hΦ_ne := tensorProdAct_deformInv_ne_zero hδ hΨ_cfg
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (m + 3) → CliqueVertexCfg m,
        tensorProdAct (fun _ => cliqueDeformInvOp m δ) Ψ_cfg c₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hΦ_ne (funext hall0)
    let col : Fin (m + 3) → Bool := fun v => inBranch1 v (c₀ v)
    have hsub : Finset.univ.filter (fun e : CliqueEdge (m + 3) => col e.1.1 = col e.1.2) ⊆
        Finset.univ.filter (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      intro he_zero
      have hbad := not_isValidEdgeSupport_of_inBranch1_eq e (c₀ e.1.1) (c₀ e.1.2) he
      exact hc₀ (tensorProdAct_inv_eq_zero_of_edge_ker m e Ψ he_zero c₀ hbad)
    have hcard_viol : Fintype.card (CliqueEdge (m + 3)) ≤
        3 * (Finset.univ.filter (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card :=
      le_trans (three_mul_monochromatic_edges_ge m col)
        (Nat.mul_le_mul_left 3 (Finset.card_le_card hsub))
    have hE_pos_nat : 0 < Fintype.card (CliqueEdge (m + 3)) := Fintype.card_pos
    have hE_pos : (0 : ℝ) < (Fintype.card (CliqueEdge (m + 3)) : ℝ) := Nat.cast_pos.mpr hE_pos_nat
    have hV_pos : (0 : ℝ) < (Fintype.card (Fin (m + 3)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_viol_R : (Fintype.card (CliqueEdge (m + 3)) : ℝ) ≤
        3 * ((Finset.univ.filter
          (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card : ℝ) := by
      exact_mod_cast hcard_viol
    have hcombTN : (1 / 6 : ℝ) ≤ M.combEnergyTN Ψ := by
      unfold DistributedPEPSModel.combEnergyTN
      have hv_nn : (0 : ℝ) ≤ ((1 : ℝ) / (2 * (Fintype.card (Fin (m + 3)) : ℝ))) *
          ((Finset.univ.filter (fun v : Fin (m + 3) => M.vertexSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ) := by
        positivity
      have he_ge : (1 / 6 : ℝ) ≤ ((1 : ℝ) / (2 * (Fintype.card (CliqueEdge (m + 3)) : ℝ))) *
          ((Finset.univ.filter
            (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hcombFull : (1 / 12 : ℝ) ≤ M.combEnergyFull Ψ := by
      unfold DistributedPEPSModel.combEnergyFull
      have hv_nn : (0 : ℝ) ≤ ((1 : ℝ) / (4 * (Fintype.card (Fin (m + 3)) : ℝ))) *
          ((Finset.univ.filter (fun v : Fin (m + 3) => M.vertexSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ) := by
        positivity
      have hout_nn : (0 : ℝ) ≤ ((1 : ℝ) / (2 * (Fintype.card (Fin (m + 3)) : ℝ))) *
          ((Finset.univ.filter (fun v : Fin (m + 3) => M.outputSpinTerm v *ᵥ Ψ ≠ 0)).card : ℝ) := by
        positivity
      have he_ge : (1 / 12 : ℝ) ≤ ((1 : ℝ) / (4 * (Fintype.card (CliqueEdge (m + 3)) : ℝ))) *
          ((Finset.univ.filter
            (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hex_viol : ∃ e₀ : CliqueEdge (m + 3), M.edgeSpinTerm e₀ *ᵥ Ψ ≠ 0 := by
      have hne_card : 0 < (Finset.univ.filter
          (fun e : CliqueEdge (m + 3) => M.edgeSpinTerm e *ᵥ Ψ ≠ 0)).card := by
        omega
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hne_card
      exact ⟨e₀, (Finset.mem_filter.mp he₀).2⟩
    obtain ⟨e₀, he₀⟩ := hex_viol
    have hlin_sum : ∀ {ι : Type} (s : Finset ι) (A : ι → SpinOp M.d),
        (vecInner Ψ ((∑ i ∈ s, A i) *ᵥ Ψ)).re =
          ∑ i ∈ s, (vecInner Ψ (A i *ᵥ Ψ)).re := by
      intro ι s A
      induction s using Finset.induction_on with
      | empty => simp [vecInner]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Matrix.add_mulVec, vecInner_add_right,
          Complex.add_re, ih, Finset.sum_insert hi]
    have hH_re : (vecInner Ψ (M.hamiltonian *ᵥ Ψ)).re =
        ((1 : ℝ) / (2 * (Fintype.card (Fin (m + 3)) : ℝ))) *
          (∑ v : Fin (m + 3), (vecInner Ψ (M.vertexSpinTerm v *ᵥ Ψ)).re) +
        ((1 : ℝ) / (2 * (Fintype.card (CliqueEdge (m + 3)) : ℝ))) *
          (∑ e : CliqueEdge (m + 3), (vecInner Ψ (M.edgeSpinTerm e *ᵥ Ψ)).re) +
        ((1 : ℝ) / (Fintype.card (Fin (m + 3)) : ℝ)) *
          (∑ v : Fin (m + 3), (vecInner Ψ (M.outputSpinTerm v *ᵥ Ψ)).re) := by
      unfold DistributedPEPSModel.hamiltonian
      rw [Matrix.add_mulVec, Matrix.add_mulVec, vecInner_add_right, vecInner_add_right,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        vecInner_smul_right, vecInner_smul_right, vecInner_smul_right]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [hlin_sum Finset.univ M.vertexSpinTerm,
        hlin_sum Finset.univ M.edgeSpinTerm,
        hlin_sum Finset.univ M.outputSpinTerm]
    have hv_sum_nn : 0 ≤ ∑ v : Fin (m + 3), (vecInner Ψ (M.vertexSpinTerm v *ᵥ Ψ)).re := by
      refine Finset.sum_nonneg fun v _ => ?_
      have hpsd : (M.vertexSpinTerm v).PosSemidef :=
        posSemidef_spinLift (posSemidef_reindexOp _ (M.h_v_psd v))
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg Ψ)).1
    have hout_sum_nn : 0 ≤ ∑ v : Fin (m + 3), (vecInner Ψ (M.outputSpinTerm v *ᵥ Ψ)).re := by
      refine Finset.sum_nonneg fun v _ => ?_
      have hpsd : (M.outputSpinTerm v).PosSemidef :=
        posSemidef_spinLift (posSemidef_reindexOp _ (M.h_out_psd v))
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg Ψ)).1
    have he_term_nn : ∀ e : CliqueEdge (m + 3),
        0 ≤ (vecInner Ψ (M.edgeSpinTerm e *ᵥ Ψ)).re := by
      intro e
      have hpsd : (M.edgeSpinTerm e).PosSemidef :=
        posSemidef_spinLift (posSemidef_reindexOp _ (M.h_e_psd e))
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg Ψ)).1
    have he₀_pos : 0 < (vecInner Ψ (M.edgeSpinTerm e₀ *ᵥ Ψ)).re := by
      obtain ⟨hH_e, hP_e⟩ := isHermitian_and_idempotent_clique_edgeSpinTerm m δ e₀
      rw [vecInner_re_eq_vecNormSq_of_isProj hH_e hP_e Ψ]
      exact (vecNormSq_pos_iff _).mpr he₀
    have he_sum_pos : 0 < ∑ e : CliqueEdge (m + 3), (vecInner Ψ (M.edgeSpinTerm e *ᵥ Ψ)).re := by
      have hle := Finset.single_le_sum (fun e _ => he_term_nn e) (Finset.mem_univ e₀)
      linarith
    have hpos_H : 0 < (vecInner Ψ (M.hamiltonian *ᵥ Ψ)).re := by
      rw [hH_re]
      have hp1 : 0 ≤ ((1 : ℝ) / (2 * (Fintype.card (Fin (m + 3)) : ℝ))) *
          (∑ v : Fin (m + 3), (vecInner Ψ (M.vertexSpinTerm v *ᵥ Ψ)).re) :=
        mul_nonneg (by positivity) hv_sum_nn
      have hp2 : 0 < ((1 : ℝ) / (2 * (Fintype.card (CliqueEdge (m + 3)) : ℝ))) *
          (∑ e : CliqueEdge (m + 3), (vecInner Ψ (M.edgeSpinTerm e *ᵥ Ψ)).re) :=
        mul_pos (by positivity) he_sum_pos
      have hp3 : 0 ≤ ((1 : ℝ) / (Fintype.card (Fin (m + 3)) : ℝ)) *
          (∑ v : Fin (m + 3), (vecInner Ψ (M.outputSpinTerm v *ᵥ Ψ)).re) :=
        mul_nonneg (by positivity) hout_sum_nn
      linarith
    have hne_H : M.hamiltonian *ᵥ Ψ ≠ 0 := by
      intro h0
      rw [h0] at hpos_H
      simp [vecInner] at hpos_H
    exact ⟨hcard_viol, hcombTN, hcombFull, hpos_H, hne_H⟩
  have hcollapse := bnz_separable_vacuum_exponential_collapse M
    (k_min := m + 2) (M_max := 0)
    (by omega)
    (fun _ => le_rfl)
    (fun _ => le_rfl)
    (δ := δ) (η := 1)
    (Or.inl ⟨rfl, rfl⟩)
    (fun v => cliqueVertexPreimage m v)
    (fun _ => rfl)
    (fun v => clique_hWv_ker m hδ v)
    (fun e => cliqueEdgePreimage m e)
    (fun _ => ⟨rfl, rfl⟩)
    (fun e => clique_hWe_ker m hδ e)
  have hvac_ne : M.vacSpinVec ≠ 0 :=
    (vecNormSq_pos_iff M.vacSpinVec).mp (by rw [hcollapse.2.1]; norm_num)
  have hvac_pos := (hall_Ψ M.vacSpinVec hvac_ne).2.2.2.1
  have hub := hcollapse.2.2.2.2
  simp only [inv_one, one_pow, mul_one] at hub
  exact ⟨hall_Ψ, hcollapse.2.1, hcollapse.2.2.1, hvac_pos, hub⟩

end GlobalInverseDeformationAndMainSeparation

end
end TruthMines.DistributedPEPSGapObstruction
