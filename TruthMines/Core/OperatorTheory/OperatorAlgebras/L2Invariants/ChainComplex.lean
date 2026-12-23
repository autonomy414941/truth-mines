module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants.Dimension

/-!
# Hilbert `L(Γ)`-chain complexes, reduced `L²`-homology, and `L²`-Betti numbers

We define finite-type Hilbert `L(Γ)`-chain complexes `L2ChainComplex Γ` whose degree-`p` term is
`ℓ²(Γ)^(C.dim p)` with bounded `Γ`-equivariant differentials `C.d p : ℓ²(Γ)^(dim (p+1)) → ℓ²(Γ)^(dim p)`
satisfying `C.d p ∘L C.d (p + 1) = 0`.

The reduced `L²`-homology in degree `p` is `C.reducedHomology p = C.cycles p ⊓ (C.boundaries p)ᗮ`,
where `C.boundaries p = (C.d p).range.topologicalClosure`, and the `p`-th `L²`-Betti number is
`C.l2Betti p = l2Dim (C.reducedHomology p)`.

We prove:
* range bounds and vanishing criterion (`l2Betti_nonneg`, `l2Betti_le_dim`, `l2Betti_eq_zero_iff`);
* the **Euler–Poincaré identity** (`l2_euler_poincare`) for bounded finite-type complexes;
* **chain-homotopy invariance** of `L²`-Betti numbers (`l2Betti_eq_of_homotopyEquiv`);
* computation of the `L²`-invariants dimension (`l2Dim_l2InvariantsVec`) and the zeroth `L²`-Betti
  number of the Cayley `1`-skeleton of any finitely generated group (`l2Betti_zero_cayleyOneComplex`),
  yielding `1 / Nat.card Γ` when `Γ` is finite and `0` when `Γ` is infinite.

## References

* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Sections 1.2 & 1.3.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants

open TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {Γ : Type*} [Group Γ]

/-! ### Finite-type Hilbert `L(Γ)`-chain complexes and reduced `L²`-homology -/

/-- A finite-type Hilbert `L(Γ)`-chain complex supported in nonnegative degrees. -/
structure L2ChainComplex (Γ : Type*) [Group Γ] where
  dim : ℕ → ℕ
  d : ∀ p : ℕ, l2Vec Γ (dim (p + 1)) →L[ℂ] l2Vec Γ (dim p)
  d_equiv : ∀ p : ℕ, IsGammaEquiv (d p)
  d_comp_d : ∀ p : ℕ, d p ∘L d (p + 1) = 0

/-- The cycle submodule `ker d_{p-1}` (with `cycles 0 = ⊤`). -/
def L2ChainComplex.cycles (C : L2ChainComplex Γ) : (p : ℕ) → Submodule ℂ (l2Vec Γ (C.dim p))
  | 0 => ⊤
  | p + 1 => (C.d p).ker

/-- The closure of the boundary submodule `closure (im d_p)`. -/
def L2ChainComplex.boundaries (C : L2ChainComplex Γ) (p : ℕ) : Submodule ℂ (l2Vec Γ (C.dim p)) :=
  (C.d p).range.topologicalClosure

/-- The reduced `L²`-homology `H_p^{(2)}(C) = ker d_{p-1} ⊓ (closure (im d_p))ᗮ`. -/
def L2ChainComplex.reducedHomology (C : L2ChainComplex Γ) (p : ℕ) :
    Submodule ℂ (l2Vec Γ (C.dim p)) :=
  C.cycles p ⊓ (C.boundaries p)ᗮ

/-- The `p`-th `L²`-Betti number `b_p^{(2)}(C) = dim_{L(Γ)}(H_p^{(2)}(C))`. -/
def L2ChainComplex.l2Betti (C : L2ChainComplex Γ) (p : ℕ) : ℝ :=
  l2Dim (C.reducedHomology p)

theorem L2ChainComplex.isL2Module_cycles (C : L2ChainComplex Γ) (p : ℕ) :
    IsL2Module (C.cycles p) := by
  cases p with
  | zero => exact isL2Module_top
  | succ p => exact IsL2Module.ker (C.d_equiv p)

theorem L2ChainComplex.isL2Module_boundaries (C : L2ChainComplex Γ) (p : ℕ) :
    IsL2Module (C.boundaries p) :=
  IsL2Module.closure_range (C.d_equiv p)

theorem L2ChainComplex.boundaries_le_cycles (C : L2ChainComplex Γ) (p : ℕ) :
    C.boundaries p ≤ C.cycles p := by
  cases p with
  | zero => exact le_top
  | succ p =>
    intro y hy
    refine closure_minimal ?_ (C.d p).isClosed_ker hy
    rintro _ ⟨x, rfl⟩
    change (C.d p ∘L C.d (p + 1)) x = 0
    rw [C.d_comp_d p, zero_apply]

theorem L2ChainComplex.isL2Module_reducedHomology (C : L2ChainComplex Γ) (p : ℕ) :
    IsL2Module (C.reducedHomology p) :=
  (C.isL2Module_cycles p).inf (C.isL2Module_boundaries p).orthogonal

theorem L2ChainComplex.l2Betti_nonneg (C : L2ChainComplex Γ) (p : ℕ) :
    0 ≤ C.l2Betti p :=
  l2Dim_nonneg _

theorem L2ChainComplex.l2Betti_le_dim (C : L2ChainComplex Γ) (p : ℕ) :
    C.l2Betti p ≤ C.dim p :=
  l2Dim_le _

theorem L2ChainComplex.l2Betti_eq_zero_iff (C : L2ChainComplex Γ) (p : ℕ) :
    C.l2Betti p = 0 ↔ C.boundaries p = C.cycles p := by
  have hcl : (C.reducedHomology p).topologicalClosure = C.reducedHomology p :=
    (C.isL2Module_reducedHomology p).1.submodule_topologicalClosure_eq
  rw [L2ChainComplex.l2Betti, l2Dim_eq_zero_iff (by rw [hcl]; exact C.isL2Module_reducedHomology p)]
  have hBmod : IsL2Module (C.boundaries p) := C.isL2Module_boundaries p
  constructor
  · intro h
    let _ : CompleteSpace (C.boundaries p) := hBmod.1.isComplete.completeSpace_coe
    let _ : (C.boundaries p).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    refine le_antisymm (C.boundaries_le_cycles p) fun x hx => ?_
    have hsub : x - (C.boundaries p).starProjection x ∈ C.reducedHomology p :=
      ⟨sub_mem hx (C.boundaries_le_cycles p ((C.boundaries p).starProjection_apply_mem x)),
        (C.boundaries p).sub_starProjection_mem_orthogonal x⟩
    rw [h] at hsub
    have := sub_eq_zero.mp hsub
    rw [this]
    exact (C.boundaries p).starProjection_apply_mem x
  · intro h
    rw [L2ChainComplex.reducedHomology, h]
    exact (C.cycles p).inf_orthogonal_eq_bot

theorem L2ChainComplex.l2Betti_add_boundaries_zero (C : L2ChainComplex Γ) :
    C.l2Betti 0 + l2Dim (C.boundaries 0) = C.dim 0 := by
  have h := l2Dim_add_orthogonal (C.boundaries 0)
  have hred : C.reducedHomology 0 = (C.boundaries 0)ᗮ := by
    simp [L2ChainComplex.reducedHomology, L2ChainComplex.cycles]
  rw [L2ChainComplex.l2Betti, hred]
  linarith

theorem L2ChainComplex.l2Betti_add_boundaries_succ (C : L2ChainComplex Γ) (p : ℕ) :
    C.l2Betti (p + 1) + l2Dim (C.boundaries (p + 1)) + l2Dim (C.boundaries p) =
      C.dim (p + 1) := by
  have hadd := l2Dim_add_inf_orthogonal (C.isL2Module_boundaries (p + 1)).1
    (C.isL2Module_cycles (p + 1)).1 (C.boundaries_le_cycles (p + 1))
  have hrn := l2Dim_ker_add_range (C.d_equiv p)
  have hb : l2Dim (C.boundaries p) = l2Dim (C.d p).range := l2Dim_topologicalClosure _
  change l2Dim (C.boundaries (p + 1)) + l2Dim (C.reducedHomology (p + 1)) = l2Dim (C.d p).ker at hadd
  change l2Dim (C.reducedHomology (p + 1)) + l2Dim (C.boundaries (p + 1)) +
    l2Dim (C.boundaries p) = C.dim (p + 1)
  linarith

private lemma partial_euler_poincare (C : L2ChainComplex Γ) (N : ℕ) :
    (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * C.l2Betti p) =
      (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * (C.dim p : ℝ)) -
        (-1 : ℝ) ^ N * l2Dim (C.boundaries N) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one]
    simp only [pow_zero, one_mul]
    linarith [C.l2Betti_add_boundaries_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1), ih]
    have hstep := C.l2Betti_add_boundaries_succ N
    have hpow : (-1 : ℝ) ^ (N + 1) = -((-1 : ℝ) ^ N) := by ring
    rw [hpow]
    linear_combination -((-1 : ℝ) ^ N) * hstep

/-- **Euler–Poincaré identity for `L²`-Betti numbers.** If `C.dim (N + 1) = 0`, then
`∑_{p=0}^N (-1)^p b_p^{(2)}(C) = ∑_{p=0}^N (-1)^p C.dim p`. -/
theorem l2_euler_poincare (C : L2ChainComplex Γ) {N : ℕ} (hN : C.dim (N + 1) = 0) :
    (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * C.l2Betti p) =
      ∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p * (C.dim p : ℝ) := by
  rw [partial_euler_poincare C N]
  have hd0 : C.d N = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : x = 0 := by
      ext i
      have hlt : i.val < 0 := hN ▸ i.isLt
      exact (Nat.not_lt_zero _ hlt).elim
    rw [hx, map_zero, zero_apply]
  have hb0 : C.boundaries N = ⊥ := by
    rw [L2ChainComplex.boundaries, hd0]
    have hr : (0 : l2Vec Γ (C.dim (N + 1)) →L[ℂ] l2Vec Γ (C.dim N)).range = ⊥ := by
      ext y; simp
    rw [hr]
    exact (isClosed_singleton (x := (0 : l2Vec Γ (C.dim N)))).submodule_topologicalClosure_eq
  rw [hb0, l2Dim_bot, mul_zero, sub_zero]

/-! ### Chain maps and homotopy invariance of `L²`-Betti numbers -/

/-- A bounded `Γ`-equivariant chain map between Hilbert `L(Γ)`-chain complexes. -/
structure L2ChainMap (C D : L2ChainComplex Γ) where
  f : ∀ p : ℕ, l2Vec Γ (C.dim p) →L[ℂ] l2Vec Γ (D.dim p)
  f_equiv : ∀ p : ℕ, IsGammaEquiv (f p)
  comm : ∀ p : ℕ, D.d p ∘L f (p + 1) = f p ∘L C.d p

/-- A bounded `Γ`-equivariant chain homotopy equivalence between Hilbert `L(Γ)`-chain complexes. -/
structure L2ChainHomotopyEquiv (C D : L2ChainComplex Γ) where
  toFun : L2ChainMap C D
  invFun : L2ChainMap D C
  hC : ∀ p : ℕ, l2Vec Γ (C.dim p) →L[ℂ] l2Vec Γ (C.dim (p + 1))
  hD : ∀ p : ℕ, l2Vec Γ (D.dim p) →L[ℂ] l2Vec Γ (D.dim (p + 1))
  left_zero : invFun.f 0 ∘L toFun.f 0 - 1 = C.d 0 ∘L hC 0
  left_succ : ∀ p : ℕ,
    invFun.f (p + 1) ∘L toFun.f (p + 1) - 1 = C.d (p + 1) ∘L hC (p + 1) + hC p ∘L C.d p
  right_zero : toFun.f 0 ∘L invFun.f 0 - 1 = D.d 0 ∘L hD 0
  right_succ : ∀ p : ℕ,
    toFun.f (p + 1) ∘L invFun.f (p + 1) - 1 = D.d (p + 1) ∘L hD (p + 1) + hD p ∘L D.d p

private lemma map_cycles_le {C D : L2ChainComplex Γ} (f : L2ChainMap C D) (p : ℕ) :
    (C.cycles p).map (f.f p).toLinearMap ≤ D.cycles p := by
  cases p with
  | zero => exact le_top
  | succ p =>
    rintro _ ⟨x, hx, rfl⟩
    change (D.d p ∘L f.f (p + 1)) x = 0
    rw [f.comm p, ContinuousLinearMap.comp_apply, show C.d p x = 0 from hx, map_zero]

private lemma map_boundaries_le {C D : L2ChainComplex Γ} (f : L2ChainMap C D) (p : ℕ) :
    (C.boundaries p).map (f.f p).toLinearMap ≤ D.boundaries p := by
  rintro _ ⟨x, hx, rfl⟩
  have hsub : ((C.d p).range : Set (l2Vec Γ (C.dim p))) ⊆
      (f.f p) ⁻¹' (D.boundaries p : Set (l2Vec Γ (D.dim p))) := by
    rintro _ ⟨y, rfl⟩
    apply Submodule.le_topologicalClosure
    exact ⟨f.f (p + 1) y, congrArg (fun R => R y) (f.comm p)⟩
  exact closure_minimal hsub ((D.isL2Module_boundaries p).1.preimage (f.f p).continuous) hx

private lemma induced_comp_apply {C D : L2ChainComplex Γ}
    (g : L2ChainMap D C) (f : L2ChainMap C D) (p : ℕ) {x : l2Vec Γ (C.dim p)}
    (hx : x ∈ C.cycles p) :
    l2Proj (C.reducedHomology p) (g.f p (l2Proj (D.reducedHomology p) (f.f p x))) =
      l2Proj (C.reducedHomology p) (g.f p (f.f p x)) := by
  have hDcl : IsClosed (D.reducedHomology p : Set (l2Vec Γ (D.dim p))) :=
    (D.isL2Module_reducedHomology p).1
  have hCcl : IsClosed (C.reducedHomology p : Set (l2Vec Γ (C.dim p))) :=
    (C.isL2Module_reducedHomology p).1
  have hDBcl : IsClosed (D.boundaries p : Set (l2Vec Γ (D.dim p))) :=
    (D.isL2Module_boundaries p).1
  let _ : CompleteSpace (D.reducedHomology p) := hDcl.isComplete.completeSpace_coe
  let _ : (D.reducedHomology p).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let _ : CompleteSpace (C.reducedHomology p) := hCcl.isComplete.completeSpace_coe
  let _ : (C.reducedHomology p).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let _ : CompleteSpace (D.boundaries p) := hDBcl.isComplete.completeSpace_coe
  let _ : (D.boundaries p).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [l2Proj_eq_starProjection (D.reducedHomology p) hDcl,
    l2Proj_eq_starProjection (C.reducedHomology p) hCcl]
  have hfx : f.f p x ∈ D.cycles p := map_cycles_le f p ⟨x, hx, rfl⟩
  have hdecomp : f.f p x = (D.reducedHomology p).starProjection (f.f p x) +
      (D.boundaries p).starProjection (f.f p x) := by
    have hmem : (D.boundaries p)ᗮ.starProjection (f.f p x) ∈ D.reducedHomology p := by
      refine ⟨?_, (D.boundaries p)ᗮ.starProjection_apply_mem _⟩
      have : (D.boundaries p)ᗮ.starProjection (f.f p x) =
          f.f p x - (D.boundaries p).starProjection (f.f p x) := by
        rw [Submodule.starProjection_orthogonal']; simp
      rw [this]
      exact sub_mem hfx (D.boundaries_le_cycles p ((D.boundaries p).starProjection_apply_mem _))
    have hPeq : (D.reducedHomology p).starProjection (f.f p x) =
        (D.boundaries p)ᗮ.starProjection (f.f p x) :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw =>
        (D.boundaries p)ᗮ.starProjection_inner_eq_zero _ w hw.2
    rw [hPeq, add_comm]
    exact ((D.boundaries p).starProjection_add_starProjection_orthogonal (f.f p x)).symm
  have hkill : (C.reducedHomology p).starProjection
      (g.f p ((D.boundaries p).starProjection (f.f p x))) = 0 := by
    have hmem : g.f p ((D.boundaries p).starProjection (f.f p x)) ∈ C.boundaries p :=
      map_boundaries_le g p ⟨_, (D.boundaries p).starProjection_apply_mem _, rfl⟩
    have horth : g.f p ((D.boundaries p).starProjection (f.f p x)) ∈ (C.reducedHomology p)ᗮ :=
      fun w hw => inner_eq_zero_symm.mp (hw.2 _ hmem)
    have : g.f p ((D.boundaries p).starProjection (f.f p x)) ∈
        (C.reducedHomology p).starProjection.ker := by
      rw [(C.reducedHomology p).ker_starProjection]; exact horth
    exact this
  conv_rhs => rw [hdecomp, map_add, map_add, hkill, add_zero]

private lemma induced_homotopy_eq_self {C D : L2ChainComplex Γ}
    (e : L2ChainHomotopyEquiv C D) (p : ℕ) {x : l2Vec Γ (C.dim p)}
    (hx : x ∈ C.reducedHomology p) :
    l2Proj (C.reducedHomology p) (e.invFun.f p (l2Proj (D.reducedHomology p) (e.toFun.f p x))) =
      x := by
  rw [induced_comp_apply e.invFun e.toFun p hx.1]
  have hCcl : IsClosed (C.reducedHomology p : Set (l2Vec Γ (C.dim p))) :=
    (C.isL2Module_reducedHomology p).1
  let _ : CompleteSpace (C.reducedHomology p) := hCcl.isComplete.completeSpace_coe
  let _ : (C.reducedHomology p).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [l2Proj_eq_starProjection (C.reducedHomology p) hCcl]
  have hdiff : e.invFun.f p (e.toFun.f p x) - x ∈ C.boundaries p := by
    apply Submodule.le_topologicalClosure
    cases p with
    | zero =>
      have h := congrArg (fun R => R x) e.left_zero
      exact ⟨e.hC 0 x, by simpa using h.symm⟩
    | succ p =>
      have h := congrArg (fun R => R x) (e.left_succ p)
      have hcx : C.d p x = 0 := hx.1
      refine ⟨e.hC (p + 1) x, ?_⟩
      simpa [hcx] using h.symm
  have hkill : (C.reducedHomology p).starProjection (e.invFun.f p (e.toFun.f p x) - x) = 0 := by
    have horth : e.invFun.f p (e.toFun.f p x) - x ∈ (C.reducedHomology p)ᗮ :=
      fun w hw => inner_eq_zero_symm.mp (hw.2 _ hdiff)
    have : e.invFun.f p (e.toFun.f p x) - x ∈ (C.reducedHomology p).starProjection.ker := by
      rw [(C.reducedHomology p).ker_starProjection]; exact horth
    exact this
  rw [map_sub, sub_eq_zero] at hkill
  rw [hkill, (C.reducedHomology p).starProjection_eq_self_iff.mpr hx]

/-- **Chain-homotopy invariance of `L²`-Betti numbers.** If `C` and `D` are boundedly
`Γ`-equivariantly chain-homotopy equivalent, then `b_p^{(2)}(C) = b_p^{(2)}(D)` for all `p`. -/
theorem l2Betti_eq_of_homotopyEquiv {C D : L2ChainComplex Γ}
    (e : L2ChainHomotopyEquiv C D) (p : ℕ) :
    C.l2Betti p = D.l2Betti p := by
  let H : l2Vec Γ (C.dim p) →L[ℂ] l2Vec Γ (D.dim p) :=
    l2Proj (D.reducedHomology p) ∘L e.toFun.f p
  have hPDeq : IsGammaEquiv (l2Proj (D.reducedHomology p)) := by
    have hcl := (D.isL2Module_reducedHomology p).1
    let _ : CompleteSpace (D.reducedHomology p) := hcl.isComplete.completeSpace_coe
    let _ : (D.reducedHomology p).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    rw [l2Proj_eq_starProjection _ hcl]
    exact starProjection_isGammaEquiv (D.isL2Module_reducedHomology p)
  have hHeq : IsGammaEquiv H := hPDeq.comp (e.toFun.f_equiv p)
  have hinj : C.reducedHomology p ⊓ H.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hker⟩
    have hinv := induced_homotopy_eq_self e p hx
    have hHx : H x = 0 := hker
    simp only [H, ContinuousLinearMap.comp_apply] at hHx
    rw [hHx, map_zero, map_zero] at hinv
    exact hinv.symm
  let eSwap : L2ChainHomotopyEquiv D C :=
    { toFun := e.invFun
      invFun := e.toFun
      hC := e.hD
      hD := e.hC
      left_zero := e.right_zero
      left_succ := e.right_succ
      right_zero := e.left_zero
      right_succ := e.left_succ }
  have hmap : (C.reducedHomology p).map H.toLinearMap = D.reducedHomology p := by
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      have hcl := (D.isL2Module_reducedHomology p).1
      let _ : CompleteSpace (D.reducedHomology p) := hcl.isComplete.completeSpace_coe
      let _ : (D.reducedHomology p).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace _
      change l2Proj (D.reducedHomology p) (e.toFun.f p x) ∈ D.reducedHomology p
      rw [l2Proj_eq_starProjection _ hcl]
      exact (D.reducedHomology p).starProjection_apply_mem _
    · intro y hy
      let x := l2Proj (C.reducedHomology p) (e.invFun.f p y)
      have hx : x ∈ C.reducedHomology p := by
        have hcl := (C.isL2Module_reducedHomology p).1
        let _ : CompleteSpace (C.reducedHomology p) := hcl.isComplete.completeSpace_coe
        let _ : (C.reducedHomology p).HasOrthogonalProjection :=
          Submodule.HasOrthogonalProjection.ofCompleteSpace _
        change l2Proj (C.reducedHomology p) (e.invFun.f p y) ∈ C.reducedHomology p
        rw [l2Proj_eq_starProjection _ hcl]
        exact (C.reducedHomology p).starProjection_apply_mem _
      exact ⟨x, hx, induced_homotopy_eq_self eSwap p hy⟩
  have hdense : ((C.reducedHomology p).map H.toLinearMap).topologicalClosure =
      D.reducedHomology p := by
    rw [hmap]
    exact (D.isL2Module_reducedHomology p).1.submodule_topologicalClosure_eq
  exact l2Dim_eq_of_weak_iso hHeq (C.isL2Module_reducedHomology p) hinj hdense

/-! ### Zeroth `L²`-Betti number and the Cayley `1`-skeleton -/

/-- The closed `Γ`-invariant subspace of left-translation-invariant vectors in `ℓ²(Γ)^1`. -/
def l2InvariantsVec (G : Type*) [Group G] : Submodule ℂ (l2Vec G 1) where
  carrier := {x | ∀ g : G, leftTranslation g (x 0) = x 0}
  add_mem' {a b} ha hb g := by
    change leftTranslation g (a 0 + b 0) = a 0 + b 0
    rw [map_add, ha g, hb g]
  zero_mem' g := by simp
  smul_mem' c {a} ha g := by
    change leftTranslation g (c • a 0) = c • a 0
    rw [map_smul, ha g]

theorem isL2Module_l2InvariantsVec : IsL2Module (l2InvariantsVec Γ) := by
  refine ⟨?_, ?_⟩
  · have hset : (l2InvariantsVec Γ : Set (l2Vec Γ 1)) =
        ⋂ g : Γ, (((leftTranslation g - 1) ∘L coordProj 1 0).ker : Set (l2Vec Γ 1)) := by
      ext x
      constructor
      · intro hx
        refine Set.mem_iInter.mpr fun g => ?_
        change (leftTranslation g - 1) (x 0) = 0
        rw [sub_apply, one_apply_eq_self, hx g, sub_self]
      · intro hx g
        have hg : (leftTranslation g - 1) (x 0) = 0 := Set.mem_iInter.mp hx g
        rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hg
        exact hg
    rw [hset]
    exact isClosed_iInter fun g => ((leftTranslation g - 1) ∘L coordProj 1 0).isClosed_ker
  · intro h x hx g
    have hcomm := congrArg (fun R => R (x 0)) (leftTranslation_commute_rightTranslation g h)
    simp only [mul_apply_eq_comp] at hcomm
    simp only [diagRight_apply]
    rw [hcomm, hx g]

open Classical in
/-- The Murray–von Neumann dimension of the left-invariant vectors in `ℓ²(Γ)` is `1 / |Γ|`
for finite `Γ` and `0` for infinite `Γ`. -/
theorem l2Dim_l2InvariantsVec :
    l2Dim (l2InvariantsVec Γ) = if Finite Γ then (1 : ℝ) / Nat.card Γ else 0 := by
  have hconst : ∀ x ∈ l2InvariantsVec Γ, ∀ g : Γ, x 0 g = x 0 1 := by
    intro x hx g
    have := congrArg (fun f : lp (fun _ : Γ => ℂ) 2 => f g) (hx g)
    simpa [leftTranslation_apply] using this.symm
  by_cases hfin : Finite Γ
  · rw [ite_eq_left hfin]
    let _ : Fintype Γ := Fintype.ofFinite Γ
    let v : l2Vec Γ 1 := ∑ g : Γ, coordIncl 1 0 (pointMass g)
    have hv_apply : ∀ g : Γ, v 0 g = 1 := by
      intro g
      rw [WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply,
        Finset.sum_eq_single g]
      · simp [pointMass_apply]
      · intro h _ hh; simp [pointMass_apply, hh.symm]
      · simp
    have hv_mem : v ∈ l2InvariantsVec Γ := by
      intro g
      ext h
      simp [leftTranslation_apply, hv_apply]
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrArg (fun x : l2Vec Γ 1 => x 0 1) h0
      simp [hv_apply] at this
    have hspan : l2InvariantsVec Γ = Submodule.span ℂ ({v} : Set (l2Vec Γ 1)) := by
      apply le_antisymm
      · intro x hx
        have : x = (x 0 1) • v := by
          ext i g
          fin_cases i
          simp [hv_apply, hconst x hx g]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    rw [l2Dim_eq_finrank_div_card isL2Module_l2InvariantsVec, hspan,
      finrank_span_singleton hv_ne, Nat.cast_one, Fintype.card_eq_nat_card]
  · rw [ite_eq_right hfin]
    have _ : Infinite Γ := not_finite_iff_infinite.mp hfin
    have hbot : l2InvariantsVec Γ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hs : Summable (fun _ : Γ => ‖x 0 1‖ ^ (2 : ENNReal).toReal) := by
        have hs0 := (memℓp_gen_iff (by norm_num)).mp (x 0).2
        refine hs0.congr fun g => by rw [hconst x hx g]
      have h0 : ‖x 0 1‖ ^ (2 : ENNReal).toReal = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero
      have hx1 : x 0 1 = 0 := by
        have : ‖x 0 1‖ = 0 := by
          by_contra hne
          have hpos : 0 < ‖x 0 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
          have := Real.rpow_pos_of_pos hpos (2 : ENNReal).toReal
          linarith
        exact norm_eq_zero.mp this
      ext i g
      fin_cases i
      change x 0 g = 0
      rw [hconst x hx g, hx1]
    rw [hbot, l2Dim_bot]

/-- The Cayley `1`-skeleton Hilbert `L(Γ)`-chain complex associated to a finite family
`S : Fin m → Γ`: `ℓ²(Γ)^m → ℓ²(Γ)^1` given by `f ↦ ∑ i, (λ_{S i} - 1)(f i)`. -/
def cayleyOneComplex {m : ℕ} (S : Fin m → Γ) : L2ChainComplex Γ where
  dim
    | 0 => 1
    | 1 => m
    | _ + 2 => 0
  d
    | 0 => ∑ i : Fin m, coordIncl 1 0 ∘L (leftTranslation (S i) - 1) ∘L coordProj m i
    | _ + 1 => 0
  d_equiv
    | 0 => fun g => by
      have hterm : ∀ i : Fin m,
          IsGammaEquiv (coordIncl 1 0 ∘L (leftTranslation (S i) - 1) ∘L coordProj m i) := by
        intro i
        rw [isGammaEquiv_iff_entries_mem]
        intro a b
        fin_cases a
        dsimp only
        by_cases hbi : b = i
        · subst hbi
          have heq : entryCLM 0 b
              (coordIncl 1 0 ∘L (leftTranslation (S b) - 1) ∘L coordProj m b) =
              leftTranslation (S b) - 1 := by
            ext f k
            simp [entryCLM]
          change entryCLM 0 b _ ∈ groupVonNeumann Γ
          rw [heq]
          exact sub_mem ((mem_groupVonNeumann_iff Γ _).mpr fun h =>
            (leftTranslation_commute_rightTranslation (S b) h).symm) (one_mem _)
        · have heq : entryCLM 0 b
              (coordIncl 1 0 ∘L (leftTranslation (S i) - 1) ∘L coordProj m i) = 0 := by
            ext f k
            simp [entryCLM, hbi]
          change entryCLM 0 b _ ∈ groupVonNeumann Γ
          rw [heq]
          exact zero_mem _
      have hsum : ∀ (s : Finset (Fin m)),
          IsGammaEquiv (∑ i ∈ s, coordIncl 1 0 ∘L (leftTranslation (S i) - 1) ∘L coordProj m i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [IsGammaEquiv]
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          exact (hterm a).add ih
      exact hsum Finset.univ g
    | _ + 1 => fun _ => by simp
  d_comp_d
    | _ => by simp

open Classical in
/-- **Zeroth `L²`-Betti number of a finitely generated group.** If `S : Fin m → Γ` generates `Γ`,
then `b_0^{(2)}(cayleyOneComplex S) = 1 / |Γ|` if `Γ` is finite and `0` if `Γ` is infinite. -/
theorem l2Betti_zero_cayleyOneComplex {m : ℕ} (S : Fin m → Γ)
    (hgen : Subgroup.closure (Set.range S) = ⊤) :
    (cayleyOneComplex S).l2Betti 0 = if Finite Γ then (1 : ℝ) / Nat.card Γ else 0 := by
  let d0 : l2Vec Γ m →L[ℂ] l2Vec Γ 1 :=
    ∑ i : Fin m, coordIncl 1 0 ∘L (leftTranslation (S i) - 1) ∘L coordProj m i
  have hred : d0.rangeᗮ = l2InvariantsVec Γ := by
    ext y
    constructor
    · intro hy
      have hgen_fix : ∀ i : Fin m, leftTranslation (S i) (y 0) = y 0 := by
        intro i
        have hperp : ∀ f : lp (fun _ : Γ => ℂ) 2,
            ⟪(leftTranslation (S i) - 1) f, y 0⟫_ℂ = 0 := by
          intro f
          have hval : d0 (coordIncl m i f) =
              coordIncl 1 0 ((leftTranslation (S i) - 1) f) := by
            dsimp only [d0]
            rw [sum_apply, Finset.sum_eq_single i]
            · simp [ContinuousLinearMap.comp_apply]
            · intro j _ hj
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                coordProj_apply, coordIncl_apply, Pi.single_eq_of_ne hj,
                map_zero, map_zero]
            · simp
          have h := hy _ ⟨coordIncl m i f, hval⟩
          rw [PiLp.inner_apply, Finset.sum_eq_single 0] at h
          · simpa using h
          · intro j _ hj; fin_cases j; exact absurd rfl hj
          · simp
        have hzero : (leftTranslation (S i) - 1).adjoint (y 0) = 0 := by
          refine ext_inner_left ℂ fun f => ?_
          rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
          exact hperp f
        have hadj : (leftTranslation (S i) - 1).adjoint = leftTranslation (S i)⁻¹ - 1 := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_leftTranslation, star_one]
        rw [hadj, sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
        have h := congrArg (leftTranslation (S i)) hzero
        rw [← mul_apply_eq_comp, ← leftTranslation_mul, mul_inv_cancel, leftTranslation_one,
          one_apply_eq_self] at h
        exact h.symm
      let stab : Subgroup Γ :=
        { carrier := {g | leftTranslation g (y 0) = y 0}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            change leftTranslation (a * b) (y 0) = y 0
            rw [leftTranslation_mul, mul_apply_eq_comp, hb, ha]
          inv_mem' := fun {a} ha => by
            change leftTranslation a⁻¹ (y 0) = y 0
            have h := congrArg (leftTranslation a⁻¹) ha
            rw [← mul_apply_eq_comp, ← leftTranslation_mul, inv_mul_cancel, leftTranslation_one,
              one_apply_eq_self] at h
            exact h.symm }
      have hle : Subgroup.closure (Set.range S) ≤ stab :=
        (Subgroup.closure_le stab).mpr (by rintro _ ⟨i, rfl⟩; exact hgen_fix i)
      intro g
      exact hle (by rw [hgen]; trivial)
    · intro hy u hu
      rcases hu with ⟨x, rfl⟩
      rw [PiLp.inner_apply, Finset.sum_eq_single 0]
      · have hsum : (d0 x) 0 = ∑ i : Fin m, (leftTranslation (S i) - 1) (x i) := by
          dsimp only [d0]
          rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
          simp [ContinuousLinearMap.comp_apply]
        change ⟪(d0 x) 0, y 0⟫_ℂ = 0
        rw [hsum, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hadj : (leftTranslation (S i) - 1).adjoint = leftTranslation (S i)⁻¹ - 1 := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_leftTranslation, star_one]
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj, sub_apply, one_apply_eq_self,
          hy (S i)⁻¹, sub_self, inner_zero_right]
      · intro j _ hj; fin_cases j; exact absurd rfl hj
      · simp
  have horth : d0.range.topologicalClosureᗮ = d0.rangeᗮ := by
    refine le_antisymm (Submodule.orthogonal_le (Submodule.le_topologicalClosure _)) ?_
    intro y hy x hx
    have hcl : IsClosed ((fun z => ⟪z, y⟫_ℂ) ⁻¹' {0}) :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    exact closure_minimal (fun z hz => hy z hz) hcl hx
  have hl2 : (cayleyOneComplex S).l2Betti 0 = l2Dim (d0.range.topologicalClosureᗮ) := by
    change l2Dim ((⊤ : Submodule ℂ (l2Vec Γ 1)) ⊓ d0.range.topologicalClosureᗮ) =
      l2Dim (d0.range.topologicalClosureᗮ)
    rw [top_inf_eq]
  rw [hl2, horth, hred, l2Dim_l2InvariantsVec]

end TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants
