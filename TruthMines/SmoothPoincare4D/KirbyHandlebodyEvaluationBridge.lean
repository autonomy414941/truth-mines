/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.DiagramReidemeisterInvariance

/-!
# Pillar XXI (Part 2): 4D Kirby Handlebody Diagram-to-Lasagna Evaluation Bridge & Slide Sharpness

Building directly on the general `n`-crossing planar link diagram compiler
(`CheckerboardLinkDiagram.toNatCochainComplex R h t`) and its two-sided Reidemeister I, II, III
chain-homotopy equivalences (`DiagramReidemeisterInvariance.lean`), this module formalizes and
audits the bridge from combinatorial **4D Kirby handlebody diagrams** (`Kirby4DHandlebodyDiagram`)
to 4D skein lasagna evaluation (`SmoothLasagnaFunctorPackage`):

1. **Section 1 — Disjoint Union of Compiled Planar Link Diagrams (`CheckerboardLinkDiagram.disjointUnion`)
   & Degree-`0` Künneth Monoidal Product**:
   * `blockPerm p₁ p₂ : Equiv.Perm (Fin (m₁ + m₂))` and `CheckerboardLinkDiagram.disjointUnion D₁ D₂ :
     CheckerboardLinkDiagram (n₁ + n₂) (m₁ + m₂)`.
   * Exact smoothed permutation factorization `smoothedPerm_disjointUnion` across all `2^(n₁ + n₂)`
     vertices, canonical `CycleRep` sum decomposition `cycleRepBlockEquiv`, and circle additivity
     `smoothedCircleCount_disjointUnion`.
   * Canonical `R`-linear degree-`0` cochain identification `diagramObjZeroEquiv`, `R`-bilinear
     degree-`0` Künneth product `disjointUnionHZeroBilin`, `disjointUnionHZeroKunneth :
     TensorProduct R H⁰(D₁) H⁰(D₂) →ₗ[R] H⁰(D₁ ⊔ D₂)`, injectivity over every field `k`
     (`disjointUnionHZeroKunneth_injective`), and `finrank` supermultiplicativity
     `disjointUnion_HZero_finrank_mul_le`.
2. **Section 2 — Hopf-Link `oppositeParallelPairClass` Degree-`0` Cocycle & Raw-`H⁰` Kirby Handle-Slide
   Non-Invariance Sharpness (`2 ≠ 4` over Every Field and All `(h, t)`)**:
   * Explicit `oneUnknotDiagram` (`n = 0, m = 1`) and `twoUnlinkDiagram` (`n = 0, m = 2`) with exact
     `R`-module equivalence `twoUnlinkHZeroEquiv : H⁰(twoUnlinkDiagram; R, h, t) ≃ₗ[R] (Fin 4 → R)`.
   * Explicit universal Hopf-link degree-`0` cocycles `hopfOppositePairCochain` (`X ⊗ 1 - 1 ⊗ X`,
     matching `oppositeParallelPairClass h t`) and `hopfQuadraticPairCochain`
     (`X ⊗ X - h (X ⊗ 1) - t (1 ⊗ 1)`), proving an exact `R`-module equivalence
     `hopfHZeroEquiv : H⁰(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)` over *every* commutative ring
     `R` and *all* `(h, t) ∈ R × R`.
   * Concrete Kirby 2-handle slide from the `(+1, 0)`-framed Hopf link (`hopfPlumbingPresentation`,
     `det = -1`) to the `(+1, -1)`-framed `2`-component unlink (`slidUnlinkPresentation`, `det = -1`)
     showing `finrank_k H⁰(hopfLinkDiagram) = 2 ≠ 4 = finrank_k H⁰(twoUnlinkDiagram)`: raw diagram
     `H⁰` is **strictly not invariant under Kirby 2-handle slides**, certifying why 4D lasagna
     evaluation must quotient by 2-handle belt-disk / handle-slide relations.
3. **Section 3 — Combinatorial 4D Kirby Handlebody Diagrams (`Kirby4DHandlebodyDiagram`), Boundary
   Connected Sum `♮`, & the `12 × 12` Unimodular Marked-Exterior Gram Presentation**:
   * `Kirby4DHandlebodyDiagram`, `emptyKirbyB4`, `Kirby4DHandlebodyDiagram.bdySum` (`K₁ ♮ K₂`) with
     block-diagonal intersection determinant multiplicativity (`bdySum_linking_det`),
     writhe-renormalized Kirby phase multiplicativity (`bdySum_renormalizedKirbyPhase`), and
     iterated `2^m` `H⁰` growth (`iterKirbyBdySum_HZero_finrank_two_pow_le`).
   * Concrete `12 × 12` symmetric unimodular (`det = 1`) marked-exterior Gram presentation
     `markedExteriorGramKirbyPresentation : KirbyHandlePresentation 12` built from `Bᵀ * B` where
     `B = capAndHandleBarsMatrix`.
4. **Section 4 — Exact Two-Factor Kirby-to-Smooth-4-Manifold Evaluation Bridge Decomposition**:
   * `KirbyRealizedLasagnaBridge` and `kirbyToSmoothManifold_exact_bridge_decomposition`, cleanly
     separating all unconditionally machine-checked planar-diagram / Reidemeister I–II–III /
     writhe-framing / geometric `8`-seam torus neck-cutting DVR `2^m` theorems from the two remaining
     geometric realization inputs needed for an unconditional result on `SmoothPoincareConjecture4D`.
-/

set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

noncomputable section

universe u

/-! ## Section 1: Disjoint Union of Compiled Planar Link Diagrams & Degree-`0` Künneth Product -/

section DisjointUnionAndKunneth

/-- Block-diagonal permutation on `Fin (m₁ + m₂)` induced by `p₁ : Perm (Fin m₁)` on the lower
block `Fin.castAdd m₂` and `p₂ : Perm (Fin m₂)` on the upper block `Fin.natAdd m₁`. -/
def blockPerm {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) :
    Equiv.Perm (Fin (m₁ + m₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

@[simp]
theorem finSumFinEquiv_inl_eq {m₁ m₂ : ℕ} (x : Fin m₁) :
    finSumFinEquiv (Sum.inl x : Fin m₁ ⊕ Fin m₂) = Fin.castAdd m₂ x :=
  finSumFinEquiv_apply_left x

@[simp]
theorem finSumFinEquiv_inr_eq {m₁ m₂ : ℕ} (y : Fin m₂) :
    finSumFinEquiv (Sum.inr y : Fin m₁ ⊕ Fin m₂) = Fin.natAdd m₁ y :=
  finSumFinEquiv_apply_right y

@[simp]
theorem blockPerm_castAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (x : Fin m₁) :
    blockPerm p₁ p₂ (Fin.castAdd m₂ x) = Fin.castAdd m₂ (p₁ x) := by
  change finSumFinEquiv ((Equiv.Perm.sumCongr p₁ p₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)))) = finSumFinEquiv (Sum.inl (p₁ x))
  simp

@[simp]
theorem blockPerm_natAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (y : Fin m₂) :
    blockPerm p₁ p₂ (Fin.natAdd m₁ y) = Fin.natAdd m₁ (p₂ y) := by
  change finSumFinEquiv ((Equiv.Perm.sumCongr p₁ p₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr y)))) = finSumFinEquiv (Sum.inr (p₂ y))
  simp

@[simp]
theorem blockPerm_one_one {m₁ m₂ : ℕ} :
    blockPerm (1 : Equiv.Perm (Fin m₁)) (1 : Equiv.Perm (Fin m₂)) = 1 := by
  ext z
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective z
  rcases s with x | y <;> simp

theorem blockPerm_mul {m₁ m₂ : ℕ}
    (p₁ q₁ : Equiv.Perm (Fin m₁)) (p₂ q₂ : Equiv.Perm (Fin m₂)) :
    blockPerm (p₁ * q₁) (p₂ * q₂) = blockPerm p₁ p₂ * blockPerm q₁ q₂ := by
  ext z
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective z
  rcases s with x | y <;> simp [Equiv.Perm.mul_apply]

theorem blockPerm_pow_castAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (k : ℕ) (x : Fin m₁) :
    ((blockPerm p₁ p₂) ^ k) (Fin.castAdd m₂ x) = Fin.castAdd m₂ ((p₁ ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, blockPerm_castAdd, Equiv.Perm.mul_apply]

theorem blockPerm_pow_natAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (k : ℕ) (y : Fin m₂) :
    ((blockPerm p₁ p₂) ^ k) (Fin.natAdd m₁ y) = Fin.natAdd m₁ ((p₂ ^ k) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, blockPerm_natAdd, Equiv.Perm.mul_apply]

theorem blockPerm_swap_left {m₁ m₂ : ℕ} (a b : Fin m₁) :
    blockPerm (Equiv.swap a b) (1 : Equiv.Perm (Fin m₂)) =
      Equiv.swap (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) := by
  ext z
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective z
  rcases s with x | y
  · simp only [finSumFinEquiv_inl_eq, blockPerm_castAdd]
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp
      · have h1 : Fin.castAdd m₂ x ≠ Fin.castAdd m₂ a :=
          fun h => hxa ((Fin.castAdd_injective m₁ m₂) h)
        have h2 : Fin.castAdd m₂ x ≠ Fin.castAdd m₂ b :=
          fun h => hxb ((Fin.castAdd_injective m₁ m₂) h)
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [finSumFinEquiv_inr_eq, blockPerm_natAdd, Equiv.Perm.one_apply]
    have h1 : Fin.natAdd m₁ y ≠ Fin.castAdd m₂ a := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    have h2 : Fin.natAdd m₁ y ≠ Fin.castAdd m₂ b := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem blockPerm_swap_right {m₁ m₂ : ℕ} (c d : Fin m₂) :
    blockPerm (1 : Equiv.Perm (Fin m₁)) (Equiv.swap c d) =
      Equiv.swap (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) := by
  ext z
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective z
  rcases s with x | y
  · simp only [finSumFinEquiv_inl_eq, blockPerm_castAdd, Equiv.Perm.one_apply]
    have h1 : Fin.castAdd m₂ x ≠ Fin.natAdd m₁ c := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    have h2 : Fin.castAdd m₂ x ≠ Fin.natAdd m₁ d := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [finSumFinEquiv_inr_eq, blockPerm_natAdd]
    by_cases hyc : y = c
    · subst hyc; simp
    · by_cases hyd : y = d
      · subst hyd; simp
      · have h1 : Fin.natAdd m₁ y ≠ Fin.natAdd m₁ c :=
          fun h => hyc ((Fin.natAdd_injective m₂ m₁) h)
        have h2 : Fin.natAdd m₁ y ≠ Fin.natAdd m₁ d :=
          fun h => hyd ((Fin.natAdd_injective m₂ m₁) h)
        rw [Equiv.swap_apply_of_ne_of_ne hyc hyd, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem permOrbit_blockPerm_castAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (x : Fin m₁) :
    permOrbit (blockPerm p₁ p₂) (Fin.castAdd m₂ x) =
      (permOrbit p₁ x).map ⟨Fin.castAdd m₂, Fin.castAdd_injective m₁ m₂⟩ := by
  ext z
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_permOrbit_iff_exists_pow]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(p₁ ^ k) x, ⟨k, rfl⟩, (blockPerm_pow_castAdd p₁ p₂ k x).symm⟩
  · rintro ⟨x', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, blockPerm_pow_castAdd p₁ p₂ k x⟩

theorem permOrbit_blockPerm_natAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (y : Fin m₂) :
    permOrbit (blockPerm p₁ p₂) (Fin.natAdd m₁ y) =
      (permOrbit p₂ y).map ⟨Fin.natAdd m₁, Fin.natAdd_injective m₂ m₁⟩ := by
  ext z
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_permOrbit_iff_exists_pow]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(p₂ ^ k) y, ⟨k, rfl⟩, (blockPerm_pow_natAdd p₁ p₂ k y).symm⟩
  · rintro ⟨y', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, blockPerm_pow_natAdd p₁ p₂ k y⟩

@[simp]
theorem cycleMin_blockPerm_castAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (x : Fin m₁) :
    cycleMin (blockPerm p₁ p₂) (Fin.castAdd m₂ x) = Fin.castAdd m₂ (cycleMin p₁ x) := by
  unfold cycleMin
  rw [Finset.min'_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [permOrbit_blockPerm_castAdd, Finset.mem_map]
    exact ⟨(permOrbit p₁ x).min' (permOrbit_nonempty p₁ x),
      Finset.min'_mem _ _, rfl⟩
  · intro z hz
    rw [permOrbit_blockPerm_castAdd, Finset.mem_map] at hz
    rcases hz with ⟨x', hx', rfl⟩
    have hle : (permOrbit p₁ x).min' (permOrbit_nonempty p₁ x) ≤ x' :=
      Finset.min'_le _ _ hx'
    exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle)

@[simp]
theorem cycleMin_blockPerm_natAdd {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) (y : Fin m₂) :
    cycleMin (blockPerm p₁ p₂) (Fin.natAdd m₁ y) = Fin.natAdd m₁ (cycleMin p₂ y) := by
  unfold cycleMin
  rw [Finset.min'_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [permOrbit_blockPerm_natAdd, Finset.mem_map]
    exact ⟨(permOrbit p₂ y).min' (permOrbit_nonempty p₂ y),
      Finset.min'_mem _ _, rfl⟩
  · intro z hz
    rw [permOrbit_blockPerm_natAdd, Finset.mem_map] at hz
    rcases hz with ⟨y', hy', rfl⟩
    have hle : (permOrbit p₂ y).min' (permOrbit_nonempty p₂ y) ≤ y' :=
      Finset.min'_le _ _ hy'
    exact Fin.le_iff_val_le_val.mpr (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hle) m₁)

/-- Canonical bijection between `CycleRep p₁ ⊕ CycleRep p₂` and `CycleRep (blockPerm p₁ p₂)`. -/
def cycleRepBlockEquiv {m₁ m₂ : ℕ}
    (p₁ : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂)) :
    CycleRep p₁ ⊕ CycleRep p₂ ≃ CycleRep (blockPerm p₁ p₂) where
  toFun
    | Sum.inl c₁ => ⟨Fin.castAdd m₂ c₁.1, by
        rw [cycleMin_blockPerm_castAdd, c₁.2]⟩
    | Sum.inr c₂ => ⟨Fin.natAdd m₁ c₂.1, by
        rw [cycleMin_blockPerm_natAdd, c₂.2]⟩
  invFun C :=
    if hlt : C.1.1 < m₁ then
      Sum.inl ⟨⟨C.1.1, hlt⟩, by
        have hC : C.1 = Fin.castAdd m₂ ⟨C.1.1, hlt⟩ := Fin.ext rfl
        have hc := C.2
        change cycleMin (blockPerm p₁ p₂) C.1 = C.1 at hc
        rw [hC, cycleMin_blockPerm_castAdd] at hc
        exact (Fin.castAdd_injective m₁ m₂) hc⟩
    else
      Sum.inr ⟨⟨C.1.1 - m₁, by omega⟩, by
        have hC : C.1 = Fin.natAdd m₁ ⟨C.1.1 - m₁, by omega⟩ := by
          apply Fin.ext; simp; omega
        have hc := C.2
        change cycleMin (blockPerm p₁ p₂) C.1 = C.1 at hc
        rw [hC, cycleMin_blockPerm_natAdd] at hc
        exact (Fin.natAdd_injective m₂ m₁) hc⟩
  left_inv s := by
    rcases s with c₁ | c₂
    · dsimp only
      have hlt : (Fin.castAdd m₂ c₁.1).1 < m₁ := c₁.1.2
      simp only [hlt, ↓reduceDIte]
      congr 1
    · dsimp only
      have hnot : ¬ (Fin.natAdd m₁ c₂.1).1 < m₁ := by simp
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Fin.ext; simp
  right_inv C := by
    dsimp only
    by_cases hlt : C.1.1 < m₁
    · simp only [hlt, ↓reduceDIte]; apply Subtype.ext; rfl
    · simp only [hlt, ↓reduceDIte]; apply Subtype.ext; apply Fin.ext; dsimp only [Fin.val_natAdd]; omega

/-- Disjoint union `D₁ ⊔ D₂ : CheckerboardLinkDiagram (n₁ + n₂) (m₁ + m₂)` of two planar
checkerboard/bipartite link diagrams `D₁` and `D₂`. -/
def CheckerboardLinkDiagram.disjointUnion {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    CheckerboardLinkDiagram (n₁ + n₂) (m₁ + m₂) where
  basePerm := blockPerm D₁.basePerm D₂.basePerm
  dartA k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => Fin.castAdd m₂ (D₁.dartA i)
    | Sum.inr j => Fin.natAdd m₁ (D₂.dartA j)
  dartB k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => Fin.castAdd m₂ (D₁.dartB i)
    | Sum.inr j => Fin.natAdd m₁ (D₂.dartB j)
  dart_ne k := by
    rcases finSumFinEquiv.symm k with i | j
    · exact fun h => D₁.dart_ne i ((Fin.castAdd_injective m₁ m₂) h)
    · exact fun h => D₂.dart_ne j ((Fin.natAdd_injective m₂ m₁) h)
  disjoint_crossings {k₁ k₂} hne := by
    have hsymm : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      fun h => hne (finSumFinEquiv.symm.injective h)
    cases h1 : finSumFinEquiv.symm k₁ with
    | inl i₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ =>
            have hi : i₁ ≠ i₂ := fun e => hsymm (h1.trans (e ▸ h2.symm))
            obtain ⟨d1, d2, d3, d4⟩ := D₁.disjoint_crossings hi
            exact ⟨fun e => d1 ((Fin.castAdd_injective m₁ m₂) e),
                   fun e => d2 ((Fin.castAdd_injective m₁ m₂) e),
                   fun e => d3 ((Fin.castAdd_injective m₁ m₂) e),
                   fun e => d4 ((Fin.castAdd_injective m₁ m₂) e)⟩
        | inr j₂ =>
            have hlt : ∀ (x : Fin m₁) (y : Fin m₂), Fin.castAdd m₂ x ≠ Fin.natAdd m₁ y := by
              intro x y e; have hv := congrArg Fin.val e; simp at hv; omega
            exact ⟨hlt _ _, hlt _ _, hlt _ _, hlt _ _⟩
    | inr j₁ =>
        cases h2 : finSumFinEquiv.symm k₂ with
        | inl i₂ =>
            have hgt : ∀ (y : Fin m₂) (x : Fin m₁), Fin.natAdd m₁ y ≠ Fin.castAdd m₂ x := by
              intro y x e; have hv := congrArg Fin.val e; simp at hv; omega
            exact ⟨hgt _ _, hgt _ _, hgt _ _, hgt _ _⟩
        | inr j₂ =>
            have hj : j₁ ≠ j₂ := fun e => hsymm (h1.trans (e ▸ h2.symm))
            obtain ⟨d1, d2, d3, d4⟩ := D₂.disjoint_crossings hj
            exact ⟨fun e => d1 ((Fin.natAdd_injective m₂ m₁) e),
                   fun e => d2 ((Fin.natAdd_injective m₂ m₁) e),
                   fun e => d3 ((Fin.natAdd_injective m₂ m₁) e),
                   fun e => d4 ((Fin.natAdd_injective m₂ m₁) e)⟩

/-- Concatenate two smoothing cube vertices `v₁ : CubeVertex n₁` and `v₂ : CubeVertex n₂`. -/
def appendVertex {n₁ n₂ : ℕ} (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) :
    CubeVertex (n₁ + n₂) :=
  fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => v₁ i
    | Sum.inr j => v₂ j

@[simp]
theorem appendVertex_castAdd {n₁ n₂ : ℕ}
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) (i : Fin n₁) :
    appendVertex v₁ v₂ (Fin.castAdd n₂ i) = v₁ i := by
  unfold appendVertex
  have h : finSumFinEquiv.symm (Fin.castAdd n₂ i) = Sum.inl i := by
    rw [← finSumFinEquiv_inl_eq, finSumFinEquiv.symm_apply_apply]
  rw [h]

@[simp]
theorem appendVertex_natAdd {n₁ n₂ : ℕ}
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) (j : Fin n₂) :
    appendVertex v₁ v₂ (Fin.natAdd n₁ j) = v₂ j := by
  unfold appendVertex
  have h : finSumFinEquiv.symm (Fin.natAdd n₁ j) = Sum.inr j := by
    rw [← finSumFinEquiv_inr_eq, finSumFinEquiv.symm_apply_apply]
  rw [h]

private theorem list_finRange_add (n₁ n₂ : ℕ) :
    List.finRange (n₁ + n₂) =
      (List.finRange n₁).map (Fin.castAdd n₂) ++ (List.finRange n₂).map (Fin.natAdd n₁) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [List.getElem_finRange]
    by_cases hlt : k < n₁
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      apply Fin.ext; simp; omega

private theorem list_prod_blockPerm_left {m₁ m₂ : ℕ} :
    ∀ (l : List (Equiv.Perm (Fin m₁))),
      (l.map (fun p => blockPerm p (1 : Equiv.Perm (Fin m₂)))).prod = blockPerm l.prod 1
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons, list_prod_blockPerm_left tl,
        ← blockPerm_mul, mul_one]

private theorem list_prod_blockPerm_right {m₁ m₂ : ℕ} :
    ∀ (l : List (Equiv.Perm (Fin m₂))),
      (l.map (fun p => blockPerm (1 : Equiv.Perm (Fin m₁)) p)).prod = blockPerm 1 l.prod
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons, list_prod_blockPerm_right tl,
        ← blockPerm_mul, mul_one]

/-- Exact block-diagonal factorization of `smoothedPerm` on `D₁.disjointUnion D₂` across all
`2^(n₁ + n₂)` cube vertices `appendVertex v₁ v₂`. -/
theorem smoothedPerm_disjointUnion {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) :
    smoothedPerm (D₁.disjointUnion D₂) (appendVertex v₁ v₂) =
      blockPerm (smoothedPerm D₁ v₁) (smoothedPerm D₂ v₂) := by
  unfold smoothedPerm
  rw [list_finRange_add n₁ n₂, List.map_append, List.prod_append, List.map_map, List.map_map]
  have hmap1 :
      (crossingFactor (D₁.disjointUnion D₂) (appendVertex v₁ v₂) ∘ Fin.castAdd n₂) =
        (fun p => blockPerm p (1 : Equiv.Perm (Fin m₂))) ∘ crossingFactor D₁ v₁ := by
    funext i
    dsimp only [Function.comp_apply, crossingFactor, CheckerboardLinkDiagram.disjointUnion]
    have hs : finSumFinEquiv.symm (Fin.castAdd n₂ i) = Sum.inl i := by
      rw [← finSumFinEquiv_inl_eq, finSumFinEquiv.symm_apply_apply]
    rw [appendVertex_castAdd, hs]
    by_cases hvi : v₁ i = true
    · simp [hvi, blockPerm_swap_left]
    · simp [hvi]
  have hmap2 :
      (crossingFactor (D₁.disjointUnion D₂) (appendVertex v₁ v₂) ∘ Fin.natAdd n₁) =
        (fun p => blockPerm (1 : Equiv.Perm (Fin m₁)) p) ∘ crossingFactor D₂ v₂ := by
    funext j
    dsimp only [Function.comp_apply, crossingFactor, CheckerboardLinkDiagram.disjointUnion]
    have hs : finSumFinEquiv.symm (Fin.natAdd n₁ j) = Sum.inr j := by
      rw [← finSumFinEquiv_inr_eq, finSumFinEquiv.symm_apply_apply]
    rw [appendVertex_natAdd, hs]
    by_cases hvj : v₂ j = true
    · simp [hvj, blockPerm_swap_right]
    · simp [hvj]
  rw [hmap1, hmap2, ← List.map_map, ← List.map_map,
      list_prod_blockPerm_left, list_prod_blockPerm_right]
  change blockPerm D₁.basePerm D₂.basePerm *
      (blockPerm ((List.finRange n₁).map (crossingFactor D₁ v₁)).prod 1 *
        blockPerm 1 ((List.finRange n₂).map (crossingFactor D₂ v₂)).prod) =
    blockPerm (D₁.basePerm * ((List.finRange n₁).map (crossingFactor D₁ v₁)).prod)
      (D₂.basePerm * ((List.finRange n₂).map (crossingFactor D₂ v₂)).prod)
  rw [← blockPerm_mul, one_mul, mul_one, ← blockPerm_mul]

/-- Exact smoothed-circle count additivity across all `2^(n₁ + n₂)` vertices of `D₁.disjointUnion D₂`. -/
theorem smoothedCircleCount_disjointUnion {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (v₁ : CubeVertex n₁) (v₂ : CubeVertex n₂) :
    smoothedCircleCount (D₁.disjointUnion D₂) (appendVertex v₁ v₂) =
      smoothedCircleCount D₁ v₁ + smoothedCircleCount D₂ v₂ := by
  unfold smoothedCircleCount
  rw [← Fintype.card_sum]
  have hsub :
      CycleRep (smoothedPerm (D₁.disjointUnion D₂) (appendVertex v₁ v₂)) ≃
        CycleRep (blockPerm (smoothedPerm D₁ v₁) (smoothedPerm D₂ v₂)) :=
    Equiv.subtypeEquivRight (fun z => by rw [smoothedPerm_disjointUnion])
  exact Fintype.card_congr (hsub.trans (cycleRepBlockEquiv _ _).symm)

/-- All-`false` (`0`-smoothing) vertex of the `n`-cube, which is the unique vertex of weight `0`. -/
def zeroCubeVertex (n : ℕ) : { v : CubeVertex n // cubeWeight v = 0 } :=
  ⟨fun _ => false, by simp [cubeWeight]⟩

theorem eq_zeroCubeVertex {n : ℕ} (u : { v : CubeVertex n // cubeWeight v = 0 }) :
    u = zeroCubeVertex n := by
  apply Subtype.ext; funext i
  by_cases hi : u.1 i = true
  · have hpos : 0 < cubeWeight u.1 := Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    rw [u.2] at hpos; omega
  · exact Bool.eq_false_iff.mpr hi

@[simp]
theorem smoothedPerm_zeroCubeVertex {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    smoothedPerm D (fun _ => false) = D.basePerm := by
  unfold smoothedPerm
  have h1 : ∀ l : List (Fin n), (l.map (crossingFactor D (fun _ => false))).prod = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons, ih, mul_one]
        unfold crossingFactor; simp
  rw [h1, mul_one]

/-- Canonical `R`-linear isomorphism identifying `(D.toNatCochainComplex R h t).obj 0` with the
concrete finite function space `(CycleRep D.basePerm → Bool) → R` at the unique weight-`0` vertex. -/
def diagramObjZeroEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    (D.toNatCochainComplex R h t).obj 0 ≃ₗ[R] ((CycleRep D.basePerm → Bool) → R) where
  toFun x :=
    let f : MultiCircleState R (CycleRep (smoothedPerm D (fun _ => false))) := x (zeroCubeVertex n)
    castPermState (smoothedPerm_zeroCubeVertex D) f
  map_add' x y := by
    let x' : DiagramDegObj R D 0 := x
    let y' : DiagramDegObj R D 0 := y
    change castPermState (smoothedPerm_zeroCubeVertex D) ((x' + y') (zeroCubeVertex n)) =
      castPermState (smoothedPerm_zeroCubeVertex D) (x' (zeroCubeVertex n)) +
        castPermState (smoothedPerm_zeroCubeVertex D) (y' (zeroCubeVertex n))
    rfl
  map_smul' r x := by
    let x' : DiagramDegObj R D 0 := x
    change castPermState (smoothedPerm_zeroCubeVertex D) ((r • x') (zeroCubeVertex n)) =
      r • castPermState (smoothedPerm_zeroCubeVertex D) (x' (zeroCubeVertex n))
    rfl
  invFun f :=
    show DiagramDegObj R D 0 from fun u =>
      have hu : smoothedPerm D u.1 = D.basePerm :=
        (congrArg (smoothedPerm D) (congrArg Subtype.val (eq_zeroCubeVertex u))).trans
          (smoothedPerm_zeroCubeVertex D)
      castPermState hu.symm f
  left_inv x := by
    let x' : DiagramDegObj R D 0 := x
    change (fun u : { v : CubeVertex n // cubeWeight v = 0 } => _) = x'
    funext u
    rw [eq_zeroCubeVertex u]
    have hcancel : ∀ (P Q : Equiv.Perm (Fin m)) (e : P = Q) (g : MultiCircleState R (CycleRep P)),
        castPermState e.symm (castPermState e g) = g := by
      rintro _ _ rfl _; rfl
    exact hcancel _ _ (smoothedPerm_zeroCubeVertex D) (x' (zeroCubeVertex n))
  right_inv f := by
    have hcancel : ∀ (P Q : Equiv.Perm (Fin m)) (e : P = Q) (g : MultiCircleState R (CycleRep Q)),
        castPermState e (castPermState e.symm g) = g := by
      rintro _ _ rfl _; rfl
    exact hcancel _ _ (smoothedPerm_zeroCubeVertex D) f

theorem diagramHZero_finiteDimensional (k : Type u) [Field k] (h t : k)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    FiniteDimensional k (D.toNatCochainComplex k h t).HZero := by
  have : FiniteDimensional k ((D.toNatCochainComplex k h t).obj 0) :=
    Module.Finite.equiv (diagramObjZeroEquiv k h t D).symm
  exact Submodule.finiteDimensional_of_le
    (le_top : (D.toNatCochainComplex k h t).HZero ≤ ⊤)

/-- External product `f₁ ⊠ f₂ : MultiCircleState R (CycleRep (blockPerm p₁ p₂))` of circle states
on `p₁` and `p₂`. -/
def blockCircleStateMul {R : Type u} [CommRing R] {m₁ m₂ : ℕ}
    {p₁ : Equiv.Perm (Fin m₁)} {p₂ : Equiv.Perm (Fin m₂)}
    (f₁ : MultiCircleState R (CycleRep p₁))
    (f₂ : MultiCircleState R (CycleRep p₂)) :
    MultiCircleState R (CycleRep (blockPerm p₁ p₂)) :=
  fun σ =>
    f₁ (fun c₁ => σ (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁))) *
      f₂ (fun c₂ => σ (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)))

private theorem blockCircleStateMul_permSwap_left {R : Type u} [CommRing R] (h t : R)
    {m₁ m₂ : ℕ} (p₁ p₁' : Equiv.Perm (Fin m₁)) (p₂ : Equiv.Perm (Fin m₂))
    (a b : Fin m₁) (hab : a ≠ b) (hp₁ : p₁' = p₁ * Equiv.swap a b)
    (f₁ : MultiCircleState R (CycleRep p₁))
    (f₂ : MultiCircleState R (CycleRep p₂)) :
    let P := blockPerm p₁ p₂
    let P' := blockPerm p₁' p₂
    let hAB : Fin.castAdd m₂ a ≠ Fin.castAdd m₂ b :=
      fun e => hab ((Fin.castAdd_injective m₁ m₂) e)
    let hP : P' = P * Equiv.swap (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) := by
      dsimp only [P, P']
      rw [hp₁, ← blockPerm_swap_left (m₂ := m₂) a b, ← blockPerm_mul, mul_one]
    (permSwapValidSaddle P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP).toPlanarSaddleEdge.eval
        h t (blockCircleStateMul f₁ f₂) =
      blockCircleStateMul
        ((permSwapValidSaddle p₁ p₁' a b hab hp₁).toPlanarSaddleEdge.eval h t f₁) f₂ := by
  intro P P' hAB hP
  have hrep_inl : ∀ (q : Equiv.Perm (Fin m₁)) (x : Fin m₁),
      cycleRepOf (blockPerm q p₂) (Fin.castAdd m₂ x) =
        cycleRepBlockEquiv q p₂ (Sum.inl (cycleRepOf q x)) := by
    intro q x; apply Subtype.ext
    change cycleMin (blockPerm q p₂) (Fin.castAdd m₂ x) = Fin.castAdd m₂ (cycleMin q x)
    exact cycleMin_blockPerm_castAdd q p₂ x
  have hfwd_inl : ∀ c₁ : CycleRep p₁,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inl (cycleFwd p₁ p₁' c₁)) := by
    intro c₁; apply Subtype.ext
    change cycleMin P' (Fin.castAdd m₂ c₁.1) = Fin.castAdd m₂ (cycleMin p₁' c₁.1)
    exact cycleMin_blockPerm_castAdd p₁' p₂ c₁.1
  have hfwd_inr : ∀ c₂ : CycleRep p₂,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂) := by
    intro c₂; apply Subtype.ext
    change cycleMin P' (Fin.natAdd m₁ c₂.1) = Fin.natAdd m₁ c₂.1
    rw [cycleMin_blockPerm_natAdd, c₂.2]
  have hinr_ne_inl : ∀ (q : Equiv.Perm (Fin m₁)) (c₂ : CycleRep p₂) (c₁ : CycleRep q),
      cycleRepBlockEquiv q p₂ (Sum.inr c₂) ≠ cycleRepBlockEquiv q p₂ (Sum.inl c₁) :=
    fun q c₂ c₁ h => by cases (cycleRepBlockEquiv q p₂).injective h
  by_cases hsame : cycleRepOf p₁ a = cycleRepOf p₁ b
  · have hPsame : cycleRepOf P (Fin.castAdd m₂ a) = cycleRepOf P (Fin.castAdd m₂ b) := by
      dsimp only [P]; rw [hrep_inl, hrep_inl, hsame]
    have hsP := permSwapEdge_sameSaddle_split P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP
      hPsame (cycleRepOf P (Fin.castAdd m₂ a))
      (cycleRepOf P' (Fin.castAdd m₂ a)) (cycleRepOf P' (Fin.castAdd m₂ b)) rfl (Or.inl ⟨rfl, rfl⟩)
    have hsp := permSwapEdge_sameSaddle_split p₁ p₁' a b hab hp₁ hsame
      (cycleRepOf p₁ a) (cycleRepOf p₁' a) (cycleRepOf p₁' b) rfl (Or.inl ⟨rfl, rfl⟩)
    rw [hsP.eval_eq h t, hsp.eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b_in : Bool) (c₁ : CycleRep p₁),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.castAdd m₂ a)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          liftSplitState (cycleFwd p₁ p₁') (cycleRepOf p₁ a)
            (fun c => σ (cycleRepBlockEquiv p₁' p₂ (Sum.inl c))) b_in c₁ := by
      intro b_in c₁
      unfold liftSplitState
      rw [hrep_inl p₁ a]
      by_cases hc : c₁ = cycleRepOf p₁ a
      · subst hc; simp only [↓reduceIte]
      · have hne : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ a)) :=
          fun h => hc (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        simp only [hc, hne, ↓reduceIte, hfwd_inl]
    have hl_inr : ∀ (b_in : Bool) (c₂ : CycleRep p₂),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.castAdd m₂ a)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          σ (cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂)) := by
      intro b_in c₂
      unfold liftSplitState
      rw [hrep_inl p₁ a]
      simp only [hinr_ne_inl p₁ c₂ (cycleRepOf p₁ a), ↓reduceIte, hfwd_inr]
    have houtA : cycleRepOf P' (Fin.castAdd m₂ a) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inl (cycleRepOf p₁' a)) := hrep_inl p₁' a
    have houtB : cycleRepOf P' (Fin.castAdd m₂ b) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inl (cycleRepOf p₁' b)) := hrep_inl p₁' b
    simp_rw [hl_inl, hl_inr, houtA, houtB]
    ring
  · have hPdiff : cycleRepOf P (Fin.castAdd m₂ a) ≠ cycleRepOf P (Fin.castAdd m₂ b) := by
      dsimp only [P]; rw [hrep_inl, hrep_inl]
      exact fun h => hsame (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
    have hmP := permSwapEdge_sameSaddle_merge P P' (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) hAB hP
      hPdiff (cycleRepOf P (Fin.castAdd m₂ a)) (cycleRepOf P (Fin.castAdd m₂ b))
      (cycleRepOf P' (Fin.castAdd m₂ a)) (Or.inl ⟨rfl, rfl⟩) rfl
    have hmp := permSwapEdge_sameSaddle_merge p₁ p₁' a b hab hp₁ hsame
      (cycleRepOf p₁ a) (cycleRepOf p₁ b) (cycleRepOf p₁' a) (Or.inl ⟨rfl, rfl⟩) rfl
    rw [hmP.eval_eq h t, hmp.eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b₁ b₂ : Bool) (c₁ : CycleRep p₁),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.castAdd m₂ a)) (cycleRepOf P (Fin.castAdd m₂ b)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          liftMergeState (cycleFwd p₁ p₁') (cycleRepOf p₁ a) (cycleRepOf p₁ b)
            (fun c => σ (cycleRepBlockEquiv p₁' p₂ (Sum.inl c))) b₁ b₂ c₁ := by
      intro b₁ b₂ c₁
      unfold liftMergeState
      rw [hrep_inl p₁ a, hrep_inl p₁ b]
      by_cases hca : c₁ = cycleRepOf p₁ a
      · subst hca; simp only [↓reduceIte]
      · have hnea : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ a)) :=
          fun h => hca (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        by_cases hcb : c₁ = cycleRepOf p₁ b
        · subst hcb; simp only [hca, hnea, ↓reduceIte]
        · have hneb : cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁) ≠
              cycleRepBlockEquiv p₁ p₂ (Sum.inl (cycleRepOf p₁ b)) :=
            fun h => hcb (Sum.inl.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
          simp only [hca, hcb, hnea, hneb, ↓reduceIte, hfwd_inl]
    have hl_inr : ∀ (b₁ b₂ : Bool) (c₂ : CycleRep p₂),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.castAdd m₂ a)) (cycleRepOf P (Fin.castAdd m₂ b)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          σ (cycleRepBlockEquiv p₁' p₂ (Sum.inr c₂)) := by
      intro b₁ b₂ c₂
      unfold liftMergeState
      rw [hrep_inl p₁ a, hrep_inl p₁ b]
      simp only [hinr_ne_inl p₁ c₂ (cycleRepOf p₁ a),
        hinr_ne_inl p₁ c₂ (cycleRepOf p₁ b), ↓reduceIte, hfwd_inr]
    have houtA : cycleRepOf P' (Fin.castAdd m₂ a) =
        cycleRepBlockEquiv p₁' p₂ (Sum.inl (cycleRepOf p₁' a)) := hrep_inl p₁' a
    simp_rw [hl_inl, hl_inr, houtA]
    ring

private theorem blockCircleStateMul_permSwap_right {R : Type u} [CommRing R] (h t : R)
    {m₁ m₂ : ℕ} (p₁ : Equiv.Perm (Fin m₁)) (p₂ p₂' : Equiv.Perm (Fin m₂))
    (c d : Fin m₂) (hcd : c ≠ d) (hp₂ : p₂' = p₂ * Equiv.swap c d)
    (f₁ : MultiCircleState R (CycleRep p₁))
    (f₂ : MultiCircleState R (CycleRep p₂)) :
    let P := blockPerm p₁ p₂
    let P' := blockPerm p₁ p₂'
    let hCD : Fin.natAdd m₁ c ≠ Fin.natAdd m₁ d :=
      fun e => hcd ((Fin.natAdd_injective m₂ m₁) e)
    let hP : P' = P * Equiv.swap (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) := by
      dsimp only [P, P']
      rw [hp₂, ← blockPerm_swap_right (m₁ := m₁) c d, ← blockPerm_mul, mul_one]
    (permSwapValidSaddle P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP).toPlanarSaddleEdge.eval
        h t (blockCircleStateMul f₁ f₂) =
      blockCircleStateMul f₁
        ((permSwapValidSaddle p₂ p₂' c d hcd hp₂).toPlanarSaddleEdge.eval h t f₂) := by
  intro P P' hCD hP
  have hrep_inr : ∀ (q : Equiv.Perm (Fin m₂)) (y : Fin m₂),
      cycleRepOf (blockPerm p₁ q) (Fin.natAdd m₁ y) =
        cycleRepBlockEquiv p₁ q (Sum.inr (cycleRepOf q y)) := by
    intro q y; apply Subtype.ext
    change cycleMin (blockPerm p₁ q) (Fin.natAdd m₁ y) = Fin.natAdd m₁ (cycleMin q y)
    exact cycleMin_blockPerm_natAdd p₁ q y
  have hfwd_inl : ∀ c₁ : CycleRep p₁,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁) := by
    intro c₁; apply Subtype.ext
    change cycleMin P' (Fin.castAdd m₂ c₁.1) = Fin.castAdd m₂ c₁.1
    rw [cycleMin_blockPerm_castAdd, c₁.2]
  have hfwd_inr : ∀ c₂ : CycleRep p₂,
      cycleFwd P P' (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inr (cycleFwd p₂ p₂' c₂)) := by
    intro c₂; apply Subtype.ext
    change cycleMin P' (Fin.natAdd m₁ c₂.1) = Fin.natAdd m₁ (cycleMin p₂' c₂.1)
    exact cycleMin_blockPerm_natAdd p₁ p₂' c₂.1
  have hinl_ne_inr : ∀ (q : Equiv.Perm (Fin m₂)) (c₁ : CycleRep p₁) (c₂ : CycleRep q),
      cycleRepBlockEquiv p₁ q (Sum.inl c₁) ≠ cycleRepBlockEquiv p₁ q (Sum.inr c₂) :=
    fun q c₁ c₂ h => by cases (cycleRepBlockEquiv p₁ q).injective h
  by_cases hsame : cycleRepOf p₂ c = cycleRepOf p₂ d
  · have hPsame : cycleRepOf P (Fin.natAdd m₁ c) = cycleRepOf P (Fin.natAdd m₁ d) := by
      dsimp only [P]; rw [hrep_inr, hrep_inr, hsame]
    have hsP := permSwapEdge_sameSaddle_split P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP
      hPsame (cycleRepOf P (Fin.natAdd m₁ c))
      (cycleRepOf P' (Fin.natAdd m₁ c)) (cycleRepOf P' (Fin.natAdd m₁ d)) rfl (Or.inl ⟨rfl, rfl⟩)
    have hsp := permSwapEdge_sameSaddle_split p₂ p₂' c d hcd hp₂ hsame
      (cycleRepOf p₂ c) (cycleRepOf p₂' c) (cycleRepOf p₂' d) rfl (Or.inl ⟨rfl, rfl⟩)
    rw [hsP.eval_eq h t, hsp.eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b_in : Bool) (c₁ : CycleRep p₁),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.natAdd m₁ c)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          σ (cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁)) := by
      intro b_in c₁
      unfold liftSplitState
      rw [hrep_inr p₂ c]
      simp only [hinl_ne_inr p₂ c₁ (cycleRepOf p₂ c), ↓reduceIte, hfwd_inl]
    have hl_inr : ∀ (b_in : Bool) (c₂ : CycleRep p₂),
        liftSplitState (cycleFwd P P') (cycleRepOf P (Fin.natAdd m₁ c)) σ b_in
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          liftSplitState (cycleFwd p₂ p₂') (cycleRepOf p₂ c)
            (fun c' => σ (cycleRepBlockEquiv p₁ p₂' (Sum.inr c'))) b_in c₂ := by
      intro b_in c₂
      unfold liftSplitState
      rw [hrep_inr p₂ c]
      by_cases hc : c₂ = cycleRepOf p₂ c
      · subst hc; simp only [↓reduceIte]
      · have hne : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ c)) :=
          fun h => hc (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        simp only [hc, hne, ↓reduceIte, hfwd_inr]
    have houtC : cycleRepOf P' (Fin.natAdd m₁ c) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inr (cycleRepOf p₂' c)) := hrep_inr p₂' c
    have houtD : cycleRepOf P' (Fin.natAdd m₁ d) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inr (cycleRepOf p₂' d)) := hrep_inr p₂' d
    simp_rw [hl_inl, hl_inr, houtC, houtD]
    ring
  · have hPdiff : cycleRepOf P (Fin.natAdd m₁ c) ≠ cycleRepOf P (Fin.natAdd m₁ d) := by
      dsimp only [P]; rw [hrep_inr, hrep_inr]
      exact fun h => hsame (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
    have hmP := permSwapEdge_sameSaddle_merge P P' (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) hCD hP
      hPdiff (cycleRepOf P (Fin.natAdd m₁ c)) (cycleRepOf P (Fin.natAdd m₁ d))
      (cycleRepOf P' (Fin.natAdd m₁ c)) (Or.inl ⟨rfl, rfl⟩) rfl
    have hmp := permSwapEdge_sameSaddle_merge p₂ p₂' c d hcd hp₂ hsame
      (cycleRepOf p₂ c) (cycleRepOf p₂ d) (cycleRepOf p₂' c) (Or.inl ⟨rfl, rfl⟩) rfl
    rw [hmP.eval_eq h t, hmp.eval_eq h t]
    funext σ
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, blockCircleStateMul, boolSum]
    have hl_inl : ∀ (b₁ b₂ : Bool) (c₁ : CycleRep p₁),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.natAdd m₁ c)) (cycleRepOf P (Fin.natAdd m₁ d)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inl c₁)) =
          σ (cycleRepBlockEquiv p₁ p₂' (Sum.inl c₁)) := by
      intro b₁ b₂ c₁
      unfold liftMergeState
      rw [hrep_inr p₂ c, hrep_inr p₂ d]
      simp only [hinl_ne_inr p₂ c₁ (cycleRepOf p₂ c),
        hinl_ne_inr p₂ c₁ (cycleRepOf p₂ d), ↓reduceIte, hfwd_inl]
    have hl_inr : ∀ (b₁ b₂ : Bool) (c₂ : CycleRep p₂),
        liftMergeState (cycleFwd P P')
            (cycleRepOf P (Fin.natAdd m₁ c)) (cycleRepOf P (Fin.natAdd m₁ d)) σ b₁ b₂
            (cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂)) =
          liftMergeState (cycleFwd p₂ p₂') (cycleRepOf p₂ c) (cycleRepOf p₂ d)
            (fun c' => σ (cycleRepBlockEquiv p₁ p₂' (Sum.inr c'))) b₁ b₂ c₂ := by
      intro b₁ b₂ c₂
      unfold liftMergeState
      rw [hrep_inr p₂ c, hrep_inr p₂ d]
      by_cases hcc : c₂ = cycleRepOf p₂ c
      · subst hcc; simp only [↓reduceIte]
      · have hnec : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
            cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ c)) :=
          fun h => hcc (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
        by_cases hcd' : c₂ = cycleRepOf p₂ d
        · subst hcd'; simp only [hcc, hnec, ↓reduceIte]
        · have hned : cycleRepBlockEquiv p₁ p₂ (Sum.inr c₂) ≠
              cycleRepBlockEquiv p₁ p₂ (Sum.inr (cycleRepOf p₂ d)) :=
            fun h => hcd' (Sum.inr.inj ((cycleRepBlockEquiv p₁ p₂).injective h))
          simp only [hcc, hcd', hnec, hned, ↓reduceIte, hfwd_inr]
    have houtC : cycleRepOf P' (Fin.natAdd m₁ c) =
        cycleRepBlockEquiv p₁ p₂' (Sum.inr (cycleRepOf p₂' c)) := hrep_inr p₂' c
    simp_rw [hl_inl, hl_inr, houtC]
    ring

/-- Pure base-permutation `R`-bilinear state product
`((CycleRep D₁.basePerm → Bool) → R) →ₗ[R] ((CycleRep D₂.basePerm → Bool) → R) →ₗ[R]
 ((CycleRep (D₁.disjointUnion D₂).basePerm → Bool) → R)`. -/
def baseStateMulBilin (R : Type u) [CommRing R]
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    ((CycleRep D₁.basePerm → Bool) → R) →ₗ[R]
      ((CycleRep D₂.basePerm → Bool) → R) →ₗ[R]
        ((CycleRep (D₁.disjointUnion D₂).basePerm → Bool) → R) where
  toFun f₁ :=
    { toFun := fun f₂ σ => blockCircleStateMul f₁ f₂ σ
      map_add' := fun f₂ g₂ => by
        funext σ; change blockCircleStateMul f₁ (f₂ + g₂) σ =
          blockCircleStateMul f₁ f₂ σ + blockCircleStateMul f₁ g₂ σ
        dsimp only [blockCircleStateMul, Pi.add_apply]; ring
      map_smul' := fun r f₂ => by
        funext σ; change blockCircleStateMul f₁ (r • f₂) σ = r * blockCircleStateMul f₁ f₂ σ
        dsimp only [blockCircleStateMul, Pi.smul_apply, smul_eq_mul]; ring }
  map_add' f₁ g₁ := by
    apply LinearMap.ext; intro f₂; funext σ
    change blockCircleStateMul (f₁ + g₁) f₂ σ =
      blockCircleStateMul f₁ f₂ σ + blockCircleStateMul g₁ f₂ σ
    dsimp only [blockCircleStateMul, Pi.add_apply]; ring
  map_smul' r f₁ := by
    apply LinearMap.ext; intro f₂; funext σ
    change blockCircleStateMul (r • f₁) f₂ σ = r * blockCircleStateMul f₁ f₂ σ
    dsimp only [blockCircleStateMul, Pi.smul_apply, smul_eq_mul]; ring

/-- `R`-bilinear external product of degree-`0` cochains on `D₁` and `D₂` landing in degree-`0`
cochains on `D₁.disjointUnion D₂`, constructed cleanly by transporting `baseStateMulBilin` along
`diagramObjZeroEquiv`. -/
def disjointUnionZeroBilin (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    (D₁.toNatCochainComplex R h t).obj 0 →ₗ[R]
      (D₂.toNatCochainComplex R h t).obj 0 →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).obj 0 where
  toFun x₁ :=
    ((diagramObjZeroEquiv R h t (D₁.disjointUnion D₂)).symm.toLinearMap.comp
      (baseStateMulBilin R D₁ D₂ (diagramObjZeroEquiv R h t D₁ x₁))).comp
      (diagramObjZeroEquiv R h t D₂).toLinearMap
  map_add' x₁ y₁ := by
    apply LinearMap.ext; intro x₂
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply]
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' r x₁ := by
    apply LinearMap.ext; intro x₂
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      RingHom.id_apply]
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

private theorem unique_true_of_cubeWeight_one {n : ℕ}
    (w : CubeVertex n) (hw : cubeWeight w = 1) :
    ∃ k₀ : Fin n, w k₀ = true ∧ (∀ k : Fin n, k ≠ k₀ → w k = false) ∧
      Function.update w k₀ false = (fun _ => false) := by
  obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hw
  have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin n => w k = true) :=
    hk₀_eq ▸ Finset.mem_singleton_self k₀
  have hk₀ : w k₀ = true := (Finset.mem_filter.mp hk₀_mem).2
  have hother : ∀ k : Fin n, k ≠ k₀ → w k = false := by
    intro k hk
    by_cases hwk : w k = true
    · have hm : k ∈ ({k₀} : Finset (Fin n)) :=
        hk₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩
      exact absurd (Finset.mem_singleton.mp hm) hk
    · exact Bool.eq_false_iff.mpr hwk
  refine ⟨k₀, hk₀, hother, ?_⟩
  funext k
  by_cases hk : k = k₀
  · subst hk; simp
  · rw [Function.update_of_ne hk, hother k hk]

private theorem koszulEdgeSign_zeroVertex {R : Type u} [CommRing R] {n : ℕ} (k₀ : Fin n) :
    koszulEdgeSign R (fun _ : Fin n => false) k₀ = 1 := by
  unfold koszulEdgeSign
  have hempty : koszulPrefixSet (fun _ : Fin n => false) k₀ = ∅ := by
    ext j; simp [koszulPrefixSet]
  rw [hempty, Finset.card_empty, pow_zero]

private theorem d0_single_vertex_eval_base {R : Type u} [CommRing R] (h t : R)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (x : (D.toNatCochainComplex R h t).obj 0)
    (w : { v : CubeVertex n // cubeWeight v = 1 })
    (k₀ : Fin n) (hk₀ : w.1 k₀ = true)
    (hother : ∀ k : Fin n, k ≠ k₀ → w.1 k = false)
    (hupd : Function.update w.1 k₀ false = (fun _ => false)) :
    ((D.toNatCochainComplex R h t).d 0 x : DiagramDegObj R D 1) w =
      (permSwapValidSaddle D.basePerm (smoothedPerm D w.1)
        (D.dartA k₀) (D.dartB k₀) (D.dart_ne k₀)
        (by
          have hstep := smoothedPerm_step D w.1 k₀ hk₀
          rwa [hupd, smoothedPerm_zeroCubeVertex] at hstep)).toPlanarSaddleEdge.eval h t
        (diagramObjZeroEquiv R h t D x) := by
  let x' : DiagramDegObj R D 0 := x
  rw [diagramToNatComplex_d_apply D h t 0 x' w]
  rw [Finset.sum_eq_single k₀]
  · simp only [hk₀, ↓reduceDIte]
    have hv0 : cubeWeight (Function.update w.1 k₀ false) = 0 := by
      rw [hupd]; simp [cubeWeight]
    simp only [hv0, ↓reduceDIte]
    have hsign : koszulEdgeSign R (Function.update w.1 k₀ false) k₀ = 1 := by
      rw [hupd]; exact koszulEdgeSign_zeroVertex k₀
    rw [hsign, one_smul]
    have hperm_src : smoothedPerm D (Function.update w.1 k₀ false) = D.basePerm := by
      rw [hupd, smoothedPerm_zeroCubeVertex]
    have hx_eq :
        x' ⟨Function.update w.1 k₀ false, hv0⟩ =
          castPermState hperm_src.symm (diagramObjZeroEquiv R h t D x) := by
      have hu : (⟨Function.update w.1 k₀ false, hv0⟩ : { v // cubeWeight v = 0 }) =
          zeroCubeVertex n := eq_zeroCubeVertex _
      have hgen :
          ∀ (u₀ : { v : CubeVertex n // cubeWeight v = 0 })
            (hu₀ : u₀ = zeroCubeVertex n)
            (hp₀ : smoothedPerm D u₀.1 = D.basePerm),
            x' u₀ = castPermState hp₀.symm
              (castPermState (smoothedPerm_zeroCubeVertex D) (x' (zeroCubeVertex n))) := by
        rintro _ rfl hp₀
        have hc : ∀ (P Q : Equiv.Perm (Fin m)) (e : P = Q) (g : MultiCircleState R (CycleRep P)),
            g = castPermState e.symm (castPermState e g) := by
          rintro _ _ rfl _; rfl
        exact hc _ _ hp₀ _
      exact hgen _ hu hperm_src
    rw [hx_eq]
    have hsaddle :
        ∀ (P₀ : Equiv.Perm (Fin m)) (e₀ : P₀ = D.basePerm)
          (hp₁ : smoothedPerm D w.1 = P₀ * Equiv.swap (D.dartA k₀) (D.dartB k₀))
          (hp₂ : smoothedPerm D w.1 = D.basePerm * Equiv.swap (D.dartA k₀) (D.dartB k₀))
          (fx : MultiCircleState R (CycleRep D.basePerm)),
          (permSwapValidSaddle P₀ (smoothedPerm D w.1)
            (D.dartA k₀) (D.dartB k₀) (D.dart_ne k₀) hp₁).toPlanarSaddleEdge.eval h t
            (castPermState e₀.symm fx) =
          (permSwapValidSaddle D.basePerm (smoothedPerm D w.1)
            (D.dartA k₀) (D.dartB k₀) (D.dart_ne k₀) hp₂).toPlanarSaddleEdge.eval h t fx := by
      rintro _ rfl _ _ _; rfl
    exact hsaddle _ hperm_src _ _ _
  · intro k _ hk_ne
    simp [hother k hk_ne]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

/-- **Degree-`0` Cocycle Preservation Under `disjointUnionZeroBilin`**:
if `x₁ ∈ H⁰(D₁)` and `x₂ ∈ H⁰(D₂)` are degree-`0` cocycles, then their external product
`disjointUnionZeroBilin R h t D₁ D₂ x₁ x₂` is a degree-`0` cocycle of `D₁.disjointUnion D₂`
over *every* commutative ring `R` and arbitrary deformed Frobenius parameters `h, t : R`. -/
theorem disjointUnionZeroBilin_mem_HZero (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (x₁ : (D₁.toNatCochainComplex R h t).HZero)
    (x₂ : (D₂.toNatCochainComplex R h t).HZero) :
    disjointUnionZeroBilin R h t D₁ D₂ x₁.1 x₂.1 ∈
      ((D₁.disjointUnion D₂).toNatCochainComplex R h t).HZero := by
  rw [LinearMap.mem_ker]
  change (((D₁.disjointUnion D₂).toNatCochainComplex R h t).d 0
    (disjointUnionZeroBilin R h t D₁ D₂ x₁.1 x₂.1) :
      DiagramDegObj R (D₁.disjointUnion D₂) 1) = 0
  funext w
  obtain ⟨k₀, hk₀, hother, hupd⟩ := unique_true_of_cubeWeight_one w.1 w.2
  rw [d0_single_vertex_eval_base h t (D₁.disjointUnion D₂)
      (disjointUnionZeroBilin R h t D₁ D₂ x₁.1 x₂.1) w k₀ hk₀ hother hupd]
  have hbilin_eq :
      diagramObjZeroEquiv R h t (D₁.disjointUnion D₂)
        (disjointUnionZeroBilin R h t D₁ D₂ x₁.1 x₂.1) =
      blockCircleStateMul (diagramObjZeroEquiv R h t D₁ x₁.1)
        (diagramObjZeroEquiv R h t D₂ x₂.1) := by
    dsimp [disjointUnionZeroBilin]
    exact (diagramObjZeroEquiv R h t (D₁.disjointUnion D₂)).apply_symm_apply _
  rw [hbilin_eq]
  have hstep_w :
      smoothedPerm (D₁.disjointUnion D₂) w.1 =
        (D₁.disjointUnion D₂).basePerm *
          Equiv.swap ((D₁.disjointUnion D₂).dartA k₀) ((D₁.disjointUnion D₂).dartB k₀) := by
    have hs := smoothedPerm_step (D₁.disjointUnion D₂) w.1 k₀ hk₀
    rwa [hupd, smoothedPerm_zeroCubeVertex] at hs
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k₀
  rcases s with i₁ | i₂
  · -- Crossing in `D₁`
    let w₁ : CubeVertex n₁ := Function.update (fun _ => false) i₁ true
    have hw₁_wt : cubeWeight w₁ = 1 := by
      have hflt : Finset.univ.filter (fun i : Fin n₁ => w₁ i = true) = {i₁} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w₁]
        by_cases hi : i = i₁
        · subst hi; simp
        · rw [Function.update_of_ne hi]; simp [hi]
      dsimp [cubeWeight]; rw [hflt, Finset.card_singleton]
    have hw_app : w.1 = appendVertex w₁ (fun _ => false) := by
      funext k
      obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
      rcases sk with i | j
      · simp only [finSumFinEquiv_inl_eq, appendVertex_castAdd, w₁]
        by_cases hi : i = i₁
        · subst hi; simpa using hk₀
        · rw [Function.update_of_ne hi]
          exact hother (finSumFinEquiv (Sum.inl i))
            (fun e => hi (Sum.inl.inj (finSumFinEquiv.injective e)))
      · simp only [finSumFinEquiv_inr_eq, appendVertex_natAdd]
        exact hother (finSumFinEquiv (Sum.inr j)) (fun e => by cases finSumFinEquiv.injective e)
    have hpw : smoothedPerm (D₁.disjointUnion D₂) w.1 =
        blockPerm (smoothedPerm D₁ w₁) D₂.basePerm := by
      rw [hw_app, smoothedPerm_disjointUnion, smoothedPerm_zeroCubeVertex]
    have hA : (D₁.disjointUnion D₂).dartA (finSumFinEquiv (Sum.inl i₁)) =
        Fin.castAdd m₂ (D₁.dartA i₁) := by
      dsimp [CheckerboardLinkDiagram.disjointUnion]; simp
    have hB : (D₁.disjointUnion D₂).dartB (finSumFinEquiv (Sum.inl i₁)) =
        Fin.castAdd m₂ (D₁.dartB i₁) := by
      dsimp [CheckerboardLinkDiagram.disjointUnion]; simp
    have hi1_other : ∀ i : Fin n₁, i ≠ i₁ → w₁ i = false := by
      intro i hi; dsimp [w₁]; rw [Function.update_of_ne hi]
    have hi1_upd : Function.update w₁ i₁ false = (fun _ => false) := by
      funext i; by_cases hi : i = i₁
      · subst hi; simp [w₁]
      · dsimp [w₁]; rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hdx₁ :
        (permSwapValidSaddle D₁.basePerm (smoothedPerm D₁ w₁)
          (D₁.dartA i₁) (D₁.dartB i₁) (D₁.dart_ne i₁)
          (by
            have hstep := smoothedPerm_step D₁ w₁ i₁ (by simp [w₁])
            rwa [hi1_upd, smoothedPerm_zeroCubeVertex] at hstep)).toPlanarSaddleEdge.eval h t
          (diagramObjZeroEquiv R h t D₁ x₁.1) = 0 := by
      have hd0 : ((D₁.toNatCochainComplex R h t).d 0 x₁.1 : DiagramDegObj R D₁ 1) ⟨w₁, hw₁_wt⟩ = 0 := by
        have hker : ((D₁.toNatCochainComplex R h t).d 0 x₁.1 : DiagramDegObj R D₁ 1) = 0 :=
          LinearMap.mem_ker.mp x₁.2
        exact congrFun hker ⟨w₁, hw₁_wt⟩
      rwa [d0_single_vertex_eval_base h t D₁ x₁.1 ⟨w₁, hw₁_wt⟩ i₁ (by simp [w₁])
        hi1_other hi1_upd] at hd0
    have hcast :
        ∀ (P₀ P₁ : Equiv.Perm (Fin (m₁ + m₂)))
          (e₀ : P₀ = blockPerm D₁.basePerm D₂.basePerm)
          (e₁ : P₁ = blockPerm (smoothedPerm D₁ w₁) D₂.basePerm)
          (X Y : Fin (m₁ + m₂)) (hXY : X ≠ Y)
          (eX : X = Fin.castAdd m₂ (D₁.dartA i₁)) (eY : Y = Fin.castAdd m₂ (D₁.dartB i₁))
          (hP : P₁ = P₀ * Equiv.swap X Y),
          (permSwapValidSaddle P₀ P₁ X Y hXY hP).toPlanarSaddleEdge.eval
            h t (castPermState e₀.symm
                  (blockCircleStateMul (diagramObjZeroEquiv R h t D₁ x₁.1)
                    (diagramObjZeroEquiv R h t D₂ x₂.1))) =
          castPermState e₁.symm
            (blockCircleStateMul
              ((permSwapValidSaddle D₁.basePerm (smoothedPerm D₁ w₁)
                (D₁.dartA i₁) (D₁.dartB i₁) (D₁.dart_ne i₁)
                (by
                  have hstep := smoothedPerm_step D₁ w₁ i₁ (by simp [w₁])
                  rwa [hi1_upd, smoothedPerm_zeroCubeVertex] at hstep)).toPlanarSaddleEdge.eval h t
                (diagramObjZeroEquiv R h t D₁ x₁.1))
              (diagramObjZeroEquiv R h t D₂ x₂.1)) := by
      rintro _ _ rfl rfl _ _ _ rfl rfl _
      exact blockCircleStateMul_permSwap_left h t D₁.basePerm (smoothedPerm D₁ w₁) D₂.basePerm
        (D₁.dartA i₁) (D₁.dartB i₁) (D₁.dart_ne i₁) _ _ _
    have hres := hcast (D₁.disjointUnion D₂).basePerm
      (smoothedPerm (D₁.disjointUnion D₂) w.1) rfl hpw _ _
      ((D₁.disjointUnion D₂).dart_ne _) hA hB hstep_w
    change _ = (0 : MultiCircleState R _)
    exact hres.trans (by rw [hdx₁]; funext σ; simp [castPermState, blockCircleStateMul])
  · -- Crossing in `D₂`
    let w₂ : CubeVertex n₂ := Function.update (fun _ => false) i₂ true
    have hw₂_wt : cubeWeight w₂ = 1 := by
      have hflt : Finset.univ.filter (fun j : Fin n₂ => w₂ j = true) = {i₂} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w₂]
        by_cases hj : j = i₂
        · subst hj; simp
        · rw [Function.update_of_ne hj]; simp [hj]
      dsimp [cubeWeight]; rw [hflt, Finset.card_singleton]
    have hw_app : w.1 = appendVertex (fun _ => false) w₂ := by
      funext k
      obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
      rcases sk with i | j
      · simp only [finSumFinEquiv_inl_eq, appendVertex_castAdd]
        exact hother (finSumFinEquiv (Sum.inl i)) (fun e => by cases finSumFinEquiv.injective e)
      · simp only [finSumFinEquiv_inr_eq, appendVertex_natAdd, w₂]
        by_cases hj : j = i₂
        · subst hj; simpa using hk₀
        · rw [Function.update_of_ne hj]
          exact hother (finSumFinEquiv (Sum.inr j))
            (fun e => hj (Sum.inr.inj (finSumFinEquiv.injective e)))
    have hpw : smoothedPerm (D₁.disjointUnion D₂) w.1 =
        blockPerm D₁.basePerm (smoothedPerm D₂ w₂) := by
      rw [hw_app, smoothedPerm_disjointUnion, smoothedPerm_zeroCubeVertex]
    have hA : (D₁.disjointUnion D₂).dartA (finSumFinEquiv (Sum.inr i₂)) =
        Fin.natAdd m₁ (D₂.dartA i₂) := by
      dsimp [CheckerboardLinkDiagram.disjointUnion]; simp
    have hB : (D₁.disjointUnion D₂).dartB (finSumFinEquiv (Sum.inr i₂)) =
        Fin.natAdd m₁ (D₂.dartB i₂) := by
      dsimp [CheckerboardLinkDiagram.disjointUnion]; simp
    have hi2_other : ∀ j : Fin n₂, j ≠ i₂ → w₂ j = false := by
      intro j hj; dsimp [w₂]; rw [Function.update_of_ne hj]
    have hi2_upd : Function.update w₂ i₂ false = (fun _ => false) := by
      funext j; by_cases hj : j = i₂
      · subst hj; simp [w₂]
      · dsimp [w₂]; rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hdx₂ :
        (permSwapValidSaddle D₂.basePerm (smoothedPerm D₂ w₂)
          (D₂.dartA i₂) (D₂.dartB i₂) (D₂.dart_ne i₂)
          (by
            have hstep := smoothedPerm_step D₂ w₂ i₂ (by simp [w₂])
            rwa [hi2_upd, smoothedPerm_zeroCubeVertex] at hstep)).toPlanarSaddleEdge.eval h t
          (diagramObjZeroEquiv R h t D₂ x₂.1) = 0 := by
      have hd0 : ((D₂.toNatCochainComplex R h t).d 0 x₂.1 : DiagramDegObj R D₂ 1) ⟨w₂, hw₂_wt⟩ = 0 := by
        have hker : ((D₂.toNatCochainComplex R h t).d 0 x₂.1 : DiagramDegObj R D₂ 1) = 0 :=
          LinearMap.mem_ker.mp x₂.2
        exact congrFun hker ⟨w₂, hw₂_wt⟩
      rwa [d0_single_vertex_eval_base h t D₂ x₂.1 ⟨w₂, hw₂_wt⟩ i₂ (by simp [w₂])
        hi2_other hi2_upd] at hd0
    have hcast :
        ∀ (P₀ P₁ : Equiv.Perm (Fin (m₁ + m₂)))
          (e₀ : P₀ = blockPerm D₁.basePerm D₂.basePerm)
          (e₁ : P₁ = blockPerm D₁.basePerm (smoothedPerm D₂ w₂))
          (X Y : Fin (m₁ + m₂)) (hXY : X ≠ Y)
          (eX : X = Fin.natAdd m₁ (D₂.dartA i₂)) (eY : Y = Fin.natAdd m₁ (D₂.dartB i₂))
          (hP : P₁ = P₀ * Equiv.swap X Y),
          (permSwapValidSaddle P₀ P₁ X Y hXY hP).toPlanarSaddleEdge.eval
            h t (castPermState e₀.symm
                  (blockCircleStateMul (diagramObjZeroEquiv R h t D₁ x₁.1)
                    (diagramObjZeroEquiv R h t D₂ x₂.1))) =
          castPermState e₁.symm
            (blockCircleStateMul (diagramObjZeroEquiv R h t D₁ x₁.1)
              ((permSwapValidSaddle D₂.basePerm (smoothedPerm D₂ w₂)
                (D₂.dartA i₂) (D₂.dartB i₂) (D₂.dart_ne i₂)
                (by
                  have hstep := smoothedPerm_step D₂ w₂ i₂ (by simp [w₂])
                  rwa [hi2_upd, smoothedPerm_zeroCubeVertex] at hstep)).toPlanarSaddleEdge.eval h t
                (diagramObjZeroEquiv R h t D₂ x₂.1))) := by
      rintro _ _ rfl rfl _ _ _ rfl rfl _
      exact blockCircleStateMul_permSwap_right h t D₁.basePerm D₂.basePerm (smoothedPerm D₂ w₂)
        (D₂.dartA i₂) (D₂.dartB i₂) (D₂.dart_ne i₂) _ _ _
    have hres := hcast (D₁.disjointUnion D₂).basePerm
      (smoothedPerm (D₁.disjointUnion D₂) w.1) rfl hpw _ _
      ((D₁.disjointUnion D₂).dart_ne _) hA hB hstep_w
    change _ = (0 : MultiCircleState R _)
    exact hres.trans (by rw [hdx₂]; funext σ; simp [castPermState, blockCircleStateMul])

/-- `R`-bilinear Künneth product `H⁰(D₁) →ₗ[R] H⁰(D₂) →ₗ[R] H⁰(D₁ ⊔ D₂)`. -/
def disjointUnionHZeroBilin (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    (D₁.toNatCochainComplex R h t).HZero →ₗ[R]
      (D₂.toNatCochainComplex R h t).HZero →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).HZero where
  toFun x₁ :=
    { toFun := fun x₂ =>
        ⟨disjointUnionZeroBilin R h t D₁ D₂ x₁.1 x₂.1,
         disjointUnionZeroBilin_mem_HZero R h t D₁ D₂ x₁ x₂⟩
      map_add' := fun x₂ y₂ =>
        Subtype.ext (map_add (disjointUnionZeroBilin R h t D₁ D₂ x₁.1) x₂.1 y₂.1)
      map_smul' := fun r x₂ =>
        Subtype.ext (map_smul (disjointUnionZeroBilin R h t D₁ D₂ x₁.1) r x₂.1) }
  map_add' x₁ y₁ := by
    apply LinearMap.ext; intro x₂; apply Subtype.ext
    change disjointUnionZeroBilin R h t D₁ D₂ (x₁.1 + y₁.1) x₂.1 = _
    rw [map_add, LinearMap.add_apply]; rfl
  map_smul' r x₁ := by
    apply LinearMap.ext; intro x₂; apply Subtype.ext
    change disjointUnionZeroBilin R h t D₁ D₂ (r • x₁.1) x₂.1 = _
    rw [map_smul, LinearMap.smul_apply]; rfl

/-- Universal `R`-linear degree-`0` Künneth map
`TensorProduct R H⁰(D₁) H⁰(D₂) →ₗ[R] H⁰(D₁ ⊔ D₂)`. -/
def disjointUnionHZeroKunneth (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    TensorProduct R (D₁.toNatCochainComplex R h t).HZero (D₂.toNatCochainComplex R h t).HZero →ₗ[R]
      ((D₁.disjointUnion D₂).toNatCochainComplex R h t).HZero :=
  TensorProduct.lift (disjointUnionHZeroBilin R h t D₁ D₂)

/-- Right-slice base-state functional fixing `σ₂ : CycleRep D₂.basePerm → Bool`. -/
private def evalRightBaseSlice (R : Type u) [CommRing R]
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (σ₂ : CycleRep D₂.basePerm → Bool) :
    ((CycleRep (D₁.disjointUnion D₂).basePerm → Bool) → R) →ₗ[R]
      ((CycleRep D₁.basePerm → Bool) → R) where
  toFun z σ₁ :=
    z (fun C =>
      match (cycleRepBlockEquiv D₁.basePerm D₂.basePerm).symm C with
      | Sum.inl c₁ => σ₁ c₁
      | Sum.inr c₂ => σ₂ c₂)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalRightBaseSlice_mul (R : Type u) [CommRing R]
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (σ₂ : CycleRep D₂.basePerm → Bool)
    (f₁ : (CycleRep D₁.basePerm → Bool) → R)
    (f₂ : (CycleRep D₂.basePerm → Bool) → R) :
    evalRightBaseSlice R D₁ D₂ σ₂ (baseStateMulBilin R D₁ D₂ f₁ f₂) = f₂ σ₂ • f₁ := by
  funext σ₁
  let e := cycleRepBlockEquiv D₁.basePerm D₂.basePerm
  let σ : CycleRep (blockPerm D₁.basePerm D₂.basePerm) → Bool := fun C =>
    match e.symm C with
    | Sum.inl c₁ => σ₁ c₁
    | Sum.inr c₂ => σ₂ c₂
  have h₁ : (fun c₁ => σ (e (Sum.inl c₁))) = σ₁ := by
    funext c₁; dsimp only [σ, e]; rw [Equiv.symm_apply_apply]
  have h₂ : (fun c₂ => σ (e (Sum.inr c₂))) = σ₂ := by
    funext c₂; dsimp only [σ, e]; rw [Equiv.symm_apply_apply]
  change f₁ (fun c₁ => σ (e (Sum.inl c₁))) * f₂ (fun c₂ => σ (e (Sum.inr c₂))) =
    f₂ σ₂ * f₁ σ₁
  rw [h₁, h₂]
  ring

/-- **Injectivity of the Degree-`0` Künneth Map Over Every Field `k`**:
`disjointUnionHZeroKunneth k h t D₁ D₂ : H⁰(D₁) ⊗_k H⁰(D₂) →ₗ[k] H⁰(D₁ ⊔ D₂)` is injective for
*every* field `k`, arbitrary deformed Frobenius parameters `h, t : k`, and arbitrary planar
checkerboard diagrams `D₁, D₂`. -/
theorem disjointUnionHZeroKunneth_injective (k : Type u) [Field k] (h t : k)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    Function.Injective (disjointUnionHZeroKunneth k h t D₁ D₂) := by
  classical
  let H₁ := (D₁.toNatCochainComplex k h t).HZero
  let H₂ := (D₂.toNatCochainComplex k h t).HZero
  let e₀_1 := diagramObjZeroEquiv k h t D₁
  let e₀_2 := diagramObjZeroEquiv k h t D₂
  let e₀_12 := diagramObjZeroEquiv k h t (D₁.disjointUnion D₂)
  let b₁ := Module.Free.chooseBasis k H₁
  let b₂ := Module.Free.chooseBasis k H₂
  let b₁₂ := b₁.tensorProduct b₂
  let FK := disjointUnionHZeroKunneth k h t D₁ D₂
  have hb₁₂_apply : ∀ i j, b₁₂ (i, j) = b₁ i ⊗ₜ[k] b₂ j :=
    fun i j => Module.Basis.tensorProduct_apply b₁ b₂ i j
  have hFK_base : ∀ (u₁ : H₁) (u₂ : H₂),
      e₀_12 (FK (u₁ ⊗ₜ[k] u₂)).1 = baseStateMulBilin k D₁ D₂ (e₀_1 u₁.1) (e₀_2 u₂.1) := by
    intro u₁ u₂
    dsimp only [FK, disjointUnionHZeroKunneth, TensorProduct.lift.tmul,
      disjointUnionHZeroBilin, disjointUnionZeroBilin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact e₀_12.apply_symm_apply _
  have hLI : LinearIndependent k (fun p => FK (b₁₂ p)) := by
    rw [linearIndependent_iff']
    intro S g hsum p₀ hp₀
    rcases p₀ with ⟨i₀, j₀⟩
    let S₁ := S.image Prod.fst
    let S₂ := S.image Prod.snd
    let g' : _ × _ → k := fun p => if p ∈ S then g p else 0
    have hsub : S ⊆ S₁ ×ˢ S₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hval0 : ∑ p ∈ S, g p •
        baseStateMulBilin k D₁ D₂ (e₀_1 (b₁ p.1).1) (e₀_2 (b₂ p.2).1) = 0 := by
      have hv := congrArg (fun u => e₀_12 u.1) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        map_zero, map_sum, map_smul] at hv
      rw [← hv]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rcases p with ⟨i, j⟩
      rw [hb₁₂_apply i j, hFK_base]
    have hprod0 : ∑ p ∈ S₁ ×ˢ S₂, g' p •
        baseStateMulBilin k D₁ D₂ (e₀_1 (b₁ p.1).1) (e₀_2 (b₂ p.2).1) = 0 := by
      have hss := Finset.sum_subset hsub
        (f := fun p => g' p • baseStateMulBilin k D₁ D₂ (e₀_1 (b₁ p.1).1) (e₀_2 (b₂ p.2).1))
        (by intro p _ hpnot; simp [g', hpnot])
      rw [← hss, ← hval0]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      simp [g', hp]
    rw [Finset.sum_product] at hprod0
    have hfactor :
        (∑ i ∈ S₁, baseStateMulBilin k D₁ D₂ (e₀_1 (b₁ i).1)
          (∑ j ∈ S₂, g' (i, j) • e₀_2 (b₂ j).1)) = 0 := by
      rw [← hprod0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul]
    have hcoef_zero : (∑ j ∈ S₂, g' (i₀, j) • b₂ j) = 0 := by
      apply Subtype.ext
      apply e₀_2.injective
      rw [ZeroMemClass.coe_zero, map_zero]
      have hmap_sum :
          e₀_2 (∑ j ∈ S₂, g' (i₀, j) • b₂ j).1 = ∑ j ∈ S₂, g' (i₀, j) • e₀_2 (b₂ j).1 := by
        simp [map_sum, map_smul]
      rw [hmap_sum]
      funext σ₂
      change (∑ j ∈ S₂, g' (i₀, j) • e₀_2 (b₂ j).1) σ₂ = 0
      have hslice := congrArg (evalRightBaseSlice k D₁ D₂ σ₂) hfactor
      rw [map_zero, map_sum] at hslice
      have hslice' :
          ∑ i ∈ S₁, ((∑ j ∈ S₂, g' (i, j) • e₀_2 (b₂ j).1) σ₂) • b₁ i = 0 := by
        apply Subtype.ext
        apply e₀_1.injective
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          map_zero, map_sum, map_smul]
        rw [← hslice]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (evalRightBaseSlice_mul k D₁ D₂ σ₂ (e₀_1 (b₁ i).1) _).symm
      have hi₀_mem : i₀ ∈ S₁ := Finset.mem_image_of_mem Prod.fst hp₀
      exact linearIndependent_iff'.mp b₁.linearIndependent S₁
        (fun i => (∑ j ∈ S₂, g' (i, j) • e₀_2 (b₂ j).1) σ₂) hslice' i₀ hi₀_mem
    have hj₀_mem : j₀ ∈ S₂ := Finset.mem_image_of_mem Prod.snd hp₀
    have hg'0 := linearIndependent_iff'.mp b₂.linearIndependent S₂
      (fun j => g' (i₀, j)) hcoef_zero j₀ hj₀_mem
    simpa [g', hp₀] using hg'0
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hrepr : (b₁₂.repr z).sum (fun p c => c • b₁₂ p) = z := by
    rw [← Finsupp.linearCombination_apply (R := k), ← b₁₂.repr_symm_apply,
      LinearEquiv.symm_apply_apply]
  rw [← hrepr] at hz ⊢
  rw [Finsupp.sum, map_sum] at hz
  have hz' : ∑ p ∈ (b₁₂.repr z).support, (b₁₂.repr z p) • FK (b₁₂ p) = 0 := by
    rw [← hz]
    exact Finset.sum_congr rfl (fun p _ => (map_smul FK _ _).symm)
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hc0 := linearIndependent_iff'.mp hLI (b₁₂.repr z).support (b₁₂.repr z) hz' p hp
  simp [hc0]

/-- **Degree-`0` Khovanov Cohomology `finrank` Supermultiplicativity Under Disjoint Union**:
over every field `k` and arbitrary deformed Frobenius parameters `h, t : k`,
`finrank_k H⁰(D₁) * finrank_k H⁰(D₂) ≤ finrank_k H⁰(D₁ ⊔ D₂)`. -/
theorem disjointUnion_HZero_finrank_mul_le (k : Type u) [Field k] (h t : k)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    Module.finrank k (D₁.toNatCochainComplex k h t).HZero *
      Module.finrank k (D₂.toNatCochainComplex k h t).HZero ≤
      Module.finrank k ((D₁.disjointUnion D₂).toNatCochainComplex k h t).HZero := by
  have hfin : FiniteDimensional k ((D₁.disjointUnion D₂).toNatCochainComplex k h t).HZero :=
    diagramHZero_finiteDimensional k h t (D₁.disjointUnion D₂)
  rw [← Module.finrank_tensorProduct (R := k) (S := k)]
  exact LinearMap.finrank_le_finrank_of_injective
    (disjointUnionHZeroKunneth_injective k h t D₁ D₂)

end DisjointUnionAndKunneth

/-! ## Section 2: Hopf-Link `oppositeParallelPairClass` Degree-`0` Cocycle & Raw-`H⁰` Kirby
Handle-Slide Non-Invariance Sharpness (`2 ≠ 4`) -/

section HopfCocycleAndKirbySlideSharpness

/-- Crossing-free `1`-component unknot checkerboard diagram (`0` crossings, `1` dart). -/
def oneUnknotDiagram : CheckerboardLinkDiagram 0 1 where
  basePerm := 1
  dartA i := Fin.elim0 i
  dartB i := Fin.elim0 i
  dart_ne i := Fin.elim0 i
  disjoint_crossings {i _} _ := Fin.elim0 i

/-- Crossing-free `2`-component split unlink checkerboard diagram (`0` crossings, `2` darts),
defined as `oneUnknotDiagram.disjointUnion oneUnknotDiagram`. -/
def twoUnlinkDiagram : CheckerboardLinkDiagram 0 2 :=
  oneUnknotDiagram.disjointUnion oneUnknotDiagram

private def twoUnlinkCircle0 : CycleRep twoUnlinkDiagram.basePerm :=
  ⟨0, by decide⟩

private def twoUnlinkCircle1 : CycleRep twoUnlinkDiagram.basePerm :=
  ⟨1, by decide⟩

private theorem twoUnlink_cycleRep_cases (c : CycleRep twoUnlinkDiagram.basePerm) :
    c = twoUnlinkCircle0 ∨ c = twoUnlinkCircle1 := by
  rcases c with ⟨x, hx⟩
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact `R`-linear equivalence `H⁰(twoUnlinkDiagram; R, h, t) ≃ₗ[R] (Fin 4 → R)` over *every*
commutative ring `R` and *all* `(h, t) ∈ R × R` (ordered as `(1⊗1, X⊗1, 1⊗X, X⊗X)`). -/
def twoUnlinkHZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (twoUnlinkDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 4 → R) where
  toFun z :=
    let f := diagramObjZeroEquiv R h t twoUnlinkDiagram z.1
    ![f (fun c => if c.1 = 0 then false else false),
      f (fun c => if c.1 = 0 then true else false),
      f (fun c => if c.1 = 0 then false else true),
      f (fun c => if c.1 = 0 then true else true)]
  map_add' x y := by
    have hmap : diagramObjZeroEquiv R h t twoUnlinkDiagram (x + y).1 =
        diagramObjZeroEquiv R h t twoUnlinkDiagram x.1 +
          diagramObjZeroEquiv R h t twoUnlinkDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i <;> (dsimp only; rw [hmap]; rfl)
  map_smul' r x := by
    have hmap : diagramObjZeroEquiv R h t twoUnlinkDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t twoUnlinkDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i <;> (dsimp only; rw [hmap]; rfl)
  invFun v :=
    ⟨(diagramObjZeroEquiv R h t twoUnlinkDiagram).symm (fun σ =>
      match σ twoUnlinkCircle0, σ twoUnlinkCircle1 with
      | false, false => v 0
      | true,  false => v 1
      | false, true  => v 2
      | true,  true  => v 3),
     by
       rw [LinearMap.mem_ker]
       change ((twoUnlinkDiagram.toNatCochainComplex R h t).d 0 _ :
         DiagramDegObj R twoUnlinkDiagram 1) = 0
       funext w
       have hw := w.2
       have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
       omega⟩
  left_inv z := by
    apply Subtype.ext
    apply (diagramObjZeroEquiv R h t twoUnlinkDiagram).injective
    dsimp only
    rw [(diagramObjZeroEquiv R h t twoUnlinkDiagram).apply_symm_apply]
    funext σ
    have hσ_eq : σ = (fun c => if c.1 = 0 then σ twoUnlinkCircle0 else σ twoUnlinkCircle1) := by
      funext c
      rcases twoUnlink_cycleRep_cases c with rfl | rfl <;> rfl
    cases h0 : σ twoUnlinkCircle0 <;> cases h1 : σ twoUnlinkCircle1 <;>
      exact congrArg (diagramObjZeroEquiv R h t twoUnlinkDiagram z.1)
        (hσ_eq.trans (by simp [h0, h1])).symm
  right_inv v := by
    funext i
    dsimp only
    simp only [(diagramObjZeroEquiv R h t twoUnlinkDiagram).apply_symm_apply]
    fin_cases i <;> rfl

theorem twoUnlinkDiagram_finrank_HZero (k : Type u) [Field k] (h t : k) :
    Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4 := by
  rw [(twoUnlinkHZeroEquiv k h t).finrank_eq, Module.finrank_fin_fun]

/-- First `0`-smoothing circle `(0 1)` of `hopfLinkDiagram`. -/
def hopfBaseCircle0 : CycleRep hopfLinkDiagram.basePerm :=
  ⟨0, by decide⟩

/-- Second `0`-smoothing circle `(2 3)` of `hopfLinkDiagram`. -/
def hopfBaseCircle2 : CycleRep hopfLinkDiagram.basePerm :=
  ⟨2, by decide⟩

private theorem hopfBase_cycleRep_cases (c : CycleRep hopfLinkDiagram.basePerm) :
    c = hopfBaseCircle0 ∨ c = hopfBaseCircle2 := by
  rcases c with ⟨x, hx⟩
  fin_cases x
  · exact Or.inl rfl
  · exfalso
    have : cycleMin hopfLinkDiagram.basePerm 1 = 0 := by decide
    exact absurd (this.symm.trans hx) (by decide)
  · exact Or.inr rfl
  · exfalso
    have : cycleMin hopfLinkDiagram.basePerm 3 = 2 := by decide
    exact absurd (this.symm.trans hx) (by decide)

/-- Universal degree-`0` cochain on `hopfLinkDiagram` representing the **opposite-orientation
parallel pair** `ω_opp = X ⊗ 1 - 1 ⊗ X` (`oppositeParallelPairClass h t` from Pillar XIX/XX). -/
def hopfOppositePairCochain (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).obj 0 :=
  (diagramObjZeroEquiv R h t hopfLinkDiagram).symm (fun σ =>
    match σ hopfBaseCircle0, σ hopfBaseCircle2 with
    | true,  false => 1
    | false, true  => -1
    | _,     _     => 0)

/-- Second universal degree-`0` cochain on `hopfLinkDiagram` representing
`ω_quad = X ⊗ X - h (X ⊗ 1) - t (1 ⊗ 1)`. -/
def hopfQuadraticPairCochain (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).obj 0 :=
  (diagramObjZeroEquiv R h t hopfLinkDiagram).symm (fun σ =>
    match σ hopfBaseCircle0, σ hopfBaseCircle2 with
    | true,  true  => 1
    | true,  false => -h
    | false, false => -t
    | false, true  => 0)

private def hopfBasePairState (b₀ b₂ : Bool) : CycleRep hopfLinkDiagram.basePerm → Bool :=
  fun c => if c.1 = 0 then b₀ else b₂

@[simp]
private theorem hopfBasePairState_circle0 (b₀ b₂ : Bool) :
    hopfBasePairState b₀ b₂ hopfBaseCircle0 = b₀ := rfl

@[simp]
private theorem hopfBasePairState_circle2 (b₀ b₂ : Bool) :
    hopfBasePairState b₀ b₂ hopfBaseCircle2 = b₂ := rfl

private theorem hopfWeightOne_cases (w : { v : CubeVertex 2 // cubeWeight v = 1 }) :
    w.1 = ![true, false] ∨ w.1 = ![false, true] := by
  have hw := w.2
  have h01 : w.1 = ![w.1 0, w.1 1] := by
    funext i; fin_cases i <;> rfl
  cases hb0 : w.1 0 <;> cases hb1 : w.1 1
  · have : cubeWeight (![false, false] : CubeVertex 2) = 0 := by decide
    rw [h01, hb0, hb1] at hw; exact absurd (this.symm.trans hw) (by decide)
  · right; rw [h01, hb0, hb1]
  · left; rw [h01, hb0, hb1]
  · have : cubeWeight (![true, true] : CubeVertex 2) = 2 := by decide
    rw [h01, hb0, hb1] at hw; exact absurd (this.symm.trans hw) (by decide)

private theorem hopf_d0_eq_merge_zero (R : Type u) [CommRing R] (h t : R)
    (z : (hopfLinkDiagram.toNatCochainComplex R h t).obj 0) :
    (hopfLinkDiagram.toNatCochainComplex R h t).d 0 z = 0 ↔
      diagramObjZeroEquiv R h t hopfLinkDiagram z (hopfBasePairState false false) +
          t * diagramObjZeroEquiv R h t hopfLinkDiagram z (hopfBasePairState true true) = 0 ∧
        diagramObjZeroEquiv R h t hopfLinkDiagram z (hopfBasePairState false true) +
          diagramObjZeroEquiv R h t hopfLinkDiagram z (hopfBasePairState true false) +
          h * diagramObjZeroEquiv R h t hopfLinkDiagram z (hopfBasePairState true true) = 0 := by
  let f := diagramObjZeroEquiv R h t hopfLinkDiagram z
  have hc20 : hopfBaseCircle2 ≠ hopfBaseCircle0 := by decide
  let w₀ : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![true, false], by decide⟩
  let w₁ : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![false, true], by decide⟩
  have hedge0 :
      ∀ (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, false]) → Bool),
        (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z :
            DiagramDegObj R hopfLinkDiagram 1) w₀) σ =
          (if σ ⟨0, by decide⟩ = false then
             f (hopfBasePairState false false) + t * f (hopfBasePairState true true)
           else
             f (hopfBasePairState false true) + f (hopfBasePairState true false) +
               h * f (hopfBasePairState true true)) := by
    intro σ
    have hother : ∀ k : Fin 2, k ≠ 0 → (![true, false] : CubeVertex 2) k = false := by
      intro k hk; fin_cases k
      · exact absurd rfl hk
      · rfl
    have hupd : Function.update (![true, false] : CubeVertex 2) 0 false = (fun _ => false) := by
      funext k; fin_cases k <;> rfl
    rw [d0_single_vertex_eval_base h t hopfLinkDiagram z w₀ 0 rfl hother hupd]
    have hdiff :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 0) ≠
          cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartB 0) := by
      decide
    have hrepA :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 0) = hopfBaseCircle0 := by
      decide
    have hrepB :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartB 0) = hopfBaseCircle2 := by
      decide
    have hrepOut :
        cycleRepOf (smoothedPerm hopfLinkDiagram ![true, false]) (hopfLinkDiagram.dartA 0) =
          ⟨0, by decide⟩ := by decide
    have hm := permSwapEdge_sameSaddle_merge
      hopfLinkDiagram.basePerm
      (smoothedPerm hopfLinkDiagram ![true, false])
      (hopfLinkDiagram.dartA 0) (hopfLinkDiagram.dartB 0) (hopfLinkDiagram.dart_ne 0)
      (by
        have hstep := smoothedPerm_step hopfLinkDiagram ![true, false] 0 rfl
        rwa [hupd, smoothedPerm_zeroCubeVertex] at hstep)
      hdiff hopfBaseCircle0 hopfBaseCircle2 ⟨0, by decide⟩
      (Or.inl ⟨hrepA, hrepB⟩) hrepOut
    rw [hm.eval_eq h t]
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum]
    have hlift : ∀ b₁ b₂ : Bool,
        liftMergeState (cycleFwd hopfLinkDiagram.basePerm
            (smoothedPerm hopfLinkDiagram ![true, false]))
          hopfBaseCircle0 hopfBaseCircle2 σ b₁ b₂ = hopfBasePairState b₁ b₂ := by
      intro b₁ b₂
      funext c
      rcases hopfBase_cycleRep_cases c with rfl | rfl
      · unfold liftMergeState; simp only [hopfBasePairState_circle0, ↓reduceIte]
      · unfold liftMergeState; simp only [hopfBasePairState_circle2, hc20, ↓reduceIte]
    simp_rw [hlift]
    cases hσ : σ ⟨0, by decide⟩ <;>
      (dsimp only [frobeniusMulCoeff, f]; simp only [↓reduceIte, Bool.true_eq_false]; ring)
  have hedge1 :
      ∀ (σ : CycleRep (smoothedPerm hopfLinkDiagram ![false, true]) → Bool),
        (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z :
            DiagramDegObj R hopfLinkDiagram 1) w₁) σ =
          (if σ ⟨0, by decide⟩ = false then
             f (hopfBasePairState false false) + t * f (hopfBasePairState true true)
           else
             f (hopfBasePairState false true) + f (hopfBasePairState true false) +
               h * f (hopfBasePairState true true)) := by
    intro σ
    have hother : ∀ k : Fin 2, k ≠ 1 → (![false, true] : CubeVertex 2) k = false := by
      intro k hk; fin_cases k
      · rfl
      · exact absurd rfl hk
    have hupd : Function.update (![false, true] : CubeVertex 2) 1 false = (fun _ => false) := by
      funext k; fin_cases k <;> rfl
    rw [d0_single_vertex_eval_base h t hopfLinkDiagram z w₁ 1 rfl hother hupd]
    have hdiff :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 1) ≠
          cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartB 1) := by
      decide
    have hrepA :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 1) = hopfBaseCircle0 := by
      decide
    have hrepB :
        cycleRepOf hopfLinkDiagram.basePerm (hopfLinkDiagram.dartB 1) = hopfBaseCircle2 := by
      decide
    have hrepOut :
        cycleRepOf (smoothedPerm hopfLinkDiagram ![false, true]) (hopfLinkDiagram.dartA 1) =
          ⟨0, by decide⟩ := by decide
    have hm := permSwapEdge_sameSaddle_merge
      hopfLinkDiagram.basePerm
      (smoothedPerm hopfLinkDiagram ![false, true])
      (hopfLinkDiagram.dartA 1) (hopfLinkDiagram.dartB 1) (hopfLinkDiagram.dart_ne 1)
      (by
        have hstep := smoothedPerm_step hopfLinkDiagram ![false, true] 1 rfl
        rwa [hupd, smoothedPerm_zeroCubeVertex] at hstep)
      hdiff hopfBaseCircle0 hopfBaseCircle2 ⟨0, by decide⟩
      (Or.inl ⟨hrepA, hrepB⟩) hrepOut
    rw [hm.eval_eq h t]
    dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum]
    have hlift : ∀ b₁ b₂ : Bool,
        liftMergeState (cycleFwd hopfLinkDiagram.basePerm
            (smoothedPerm hopfLinkDiagram ![false, true]))
          hopfBaseCircle0 hopfBaseCircle2 σ b₁ b₂ = hopfBasePairState b₁ b₂ := by
      intro b₁ b₂
      funext c
      rcases hopfBase_cycleRep_cases c with rfl | rfl
      · unfold liftMergeState; simp only [hopfBasePairState_circle0, ↓reduceIte]
      · unfold liftMergeState; simp only [hopfBasePairState_circle2, hc20, ↓reduceIte]
    simp_rw [hlift]
    cases hσ : σ ⟨0, by decide⟩ <;>
      (dsimp only [frobeniusMulCoeff, f]; simp only [↓reduceIte, Bool.true_eq_false]; ring)
  constructor
  · intro hd0
    have hd0' : ((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z :
        DiagramDegObj R hopfLinkDiagram 1) = 0 := hd0
    have h0F : (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z :
        DiagramDegObj R hopfLinkDiagram 1) w₀) (fun _ => false) = 0 := by
      rw [hd0']; rfl
    have h0T : (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z :
        DiagramDegObj R hopfLinkDiagram 1) w₀) (fun _ => true) = 0 := by
      rw [hd0']; rfl
    have heqF := (hedge0 (fun _ => false)).symm.trans h0F
    have heqT := (hedge0 (fun _ => true)).symm.trans h0T
    simpa [f] using And.intro heqF heqT
  · rintro ⟨hF, hT⟩
    funext w
    rcases hopfWeightOne_cases w with hw | hw
    · have hww : w = w₀ := Subtype.ext hw
      subst hww; funext σ; rw [hedge0 σ]; split_ifs <;> assumption
    · have hww : w = w₁ := Subtype.ext hw
      subst hww; funext σ; rw [hedge1 σ]; split_ifs <;> assumption

/-- **Universal Hopf-Link `oppositeParallelPairClass` Degree-`0` Cocycle Theorem**:
`hopfOppositePairCochain R h t` (`X ⊗ 1 - 1 ⊗ X`) lies in `H⁰(hopfLinkDiagram; R, h, t)` over
*every* commutative ring `R` and arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`. -/
theorem hopfOppositePairCochain_mem_HZero (R : Type u) [CommRing R] (h t : R) :
    hopfOppositePairCochain R h t ∈ (hopfLinkDiagram.toNatCochainComplex R h t).HZero := by
  rw [LinearMap.mem_ker, hopf_d0_eq_merge_zero]
  dsimp only [hopfOppositePairCochain]
  rw [(diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
  dsimp only [hopfBasePairState, hopfBaseCircle0, hopfBaseCircle2]
  simp

/-- `hopfQuadraticPairCochain R h t` (`X ⊗ X - h (X ⊗ 1) - t (1 ⊗ 1)`) lies in
`H⁰(hopfLinkDiagram; R, h, t)` over *every* commutative ring `R` and arbitrary `h, t : R`. -/
theorem hopfQuadraticPairCochain_mem_HZero (R : Type u) [CommRing R] (h t : R) :
    hopfQuadraticPairCochain R h t ∈ (hopfLinkDiagram.toNatCochainComplex R h t).HZero := by
  rw [LinearMap.mem_ker, hopf_d0_eq_merge_zero]
  dsimp only [hopfQuadraticPairCochain]
  rw [(diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
  dsimp only [hopfBasePairState, hopfBaseCircle0, hopfBaseCircle2]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
  constructor <;> ring

/-- **Exact `R`-Linear Basis Equivalence `H⁰(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`**:
over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`, `H⁰(hopfLinkDiagram)` is free of
rank `2`, freely spanned by `hopfOppositePairCochain` (`ω_opp = X ⊗ 1 - 1 ⊗ X`) and
`hopfQuadraticPairCochain` (`ω_quad = X ⊗ X - h (X ⊗ 1) - t (1 ⊗ 1)`). -/
def hopfHZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 2 → R) where
  toFun z :=
    let f := diagramObjZeroEquiv R h t hopfLinkDiagram z.1
    ![f (hopfBasePairState true false) + h * f (hopfBasePairState true true),
      f (hopfBasePairState true true)]
  map_add' x y := by
    have hmap : diagramObjZeroEquiv R h t hopfLinkDiagram (x + y).1 =
        diagramObjZeroEquiv R h t hopfLinkDiagram x.1 +
          diagramObjZeroEquiv R h t hopfLinkDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i
    · dsimp only; rw [hmap]
      simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]; ring
    · dsimp only; rw [hmap]
      simp only [Fin.mk_one, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  map_smul' r x := by
    have hmap : diagramObjZeroEquiv R h t hopfLinkDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t hopfLinkDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i
    · dsimp only; rw [hmap]
      simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_zero]; ring
    · dsimp only; rw [hmap]
      simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
  invFun v :=
    v 0 • ⟨hopfOppositePairCochain R h t, hopfOppositePairCochain_mem_HZero R h t⟩ +
      v 1 • ⟨hopfQuadraticPairCochain R h t, hopfQuadraticPairCochain_mem_HZero R h t⟩
  left_inv z := by
    have ⟨hF, hT⟩ := (hopf_d0_eq_merge_zero R h t z.1).mp (LinearMap.mem_ker.mp z.2)
    apply Subtype.ext
    apply (diagramObjZeroEquiv R h t hopfLinkDiagram).injective
    dsimp only
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul, map_smul]
    dsimp only [hopfOppositePairCochain, hopfQuadraticPairCochain]
    rw [(diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply,
        (diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
    funext σ
    have hσ_eq : σ = hopfBasePairState (σ hopfBaseCircle0) (σ hopfBaseCircle2) := by
      funext c
      rcases hopfBase_cycleRep_cases c with rfl | rfl <;> rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases h0 : σ hopfBaseCircle0 <;> cases h2 : σ hopfBaseCircle2
    · have he := congrArg (diagramObjZeroEquiv R h t hopfLinkDiagram z.1)
        (hσ_eq.trans (by rw [h0, h2]))
      rw [he]; linear_combination -hF
    · have he := congrArg (diagramObjZeroEquiv R h t hopfLinkDiagram z.1)
        (hσ_eq.trans (by rw [h0, h2]))
      rw [he]; linear_combination -hT
    · have he := congrArg (diagramObjZeroEquiv R h t hopfLinkDiagram z.1)
        (hσ_eq.trans (by rw [h0, h2]))
      rw [he]; ring
    · have he := congrArg (diagramObjZeroEquiv R h t hopfLinkDiagram z.1)
        (hσ_eq.trans (by rw [h0, h2]))
      rw [he]; ring
  right_inv v := by
    funext i
    dsimp only
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul, map_smul]
    dsimp only [hopfOppositePairCochain, hopfQuadraticPairCochain]
    rw [(diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply,
        (diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one,
         hopfBasePairState_circle0, hopfBasePairState_circle2]
       ring)

theorem hopfLinkDiagram_finrank_HZero (k : Type u) [Field k] (h t : k) :
    Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero = 2 := by
  rw [(hopfHZeroEquiv k h t).finrank_eq, Module.finrank_fin_fun]

/-- `(+1, 0)`-framed `2`-component Hopf-link Kirby presentation (`linking = !![1, 1; 1, 0]`,
`det = -1`, representing `(ℂP² # \overline{ℂP²}) \setminus B⁴`). -/
def hopfPlumbingPresentation : KirbyHandlePresentation 2 where
  writhe := ![2, 0]
  framing := ![1, 0]
  linking := !![1, 1; 1, 0]
  diag_eq_framing i := by fin_cases i <;> rfl
  linking_symm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Kirby 2-handle slide of component `1` (`0`-framed) over component `0` (`+1`-framed) with sign
`ε = -1`, unlinking the Hopf link into the `(+1, -1)`-framed `2`-component split unlink
(`linking = !![1, 0; 0, -1]`, `det = -1`). -/
def slidUnlinkPresentation : KirbyHandlePresentation 2 :=
  hopfPlumbingPresentation.slide 1 0 (-1) (-2)

/-- **Raw-`H⁰` Kirby 2-Handle Slide Non-Invariance Sharpness Theorem
(`raw_HZero_kirby_handleSlide_nonInvariance_sharpness`)**:
proves over *every* field `k` and *all* deformed Frobenius parameters `(h, t) ∈ k × k` that:
1. Sliding component `1` over component `0` in `hopfPlumbingPresentation` preserves the unimodular
   intersection determinant (`det = -1`) and transforms `linking = !![1, 1; 1, 0]` (Hopf link) into
   the diagonal unlink matrix `!![1, 0; 0, -1]` (`twoUnlinkDiagram`).
2. Yet on raw un-quotiented planar diagram cohomology `H⁰`,
   `finrank_k H⁰(hopfLinkDiagram; k, h, t) = 2 ≠ 4 = finrank_k H⁰(twoUnlinkDiagram; k, h, t)`!
This certifies in Lean why raw planar-diagram Khovanov cohomology `H⁰(D)` of a Kirby attaching link
is *not* a 4D handlebody invariant without quotienting by 2-handle belt-disk / handle-slide relations. -/
theorem raw_HZero_kirby_handleSlide_nonInvariance_sharpness
    (k : Type u) [Field k] (h t : k) :
    hopfPlumbingPresentation.linking.det = -1 ∧
      slidUnlinkPresentation.linking = !![(1 : ℤ), 0; 0, -1] ∧
      slidUnlinkPresentation.linking.det = -1 ∧
      Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero = 2 ∧
      Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4 ∧
      Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero ≠
        Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero := by
  have hdet_hopf : hopfPlumbingPresentation.linking.det = -1 := by decide
  have hslid_mat : slidUnlinkPresentation.linking = !![(1 : ℤ), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdet_slid : slidUnlinkPresentation.linking.det = -1 := by
    rw [hslid_mat]; decide
  have hfin2 := hopfLinkDiagram_finrank_HZero k h t
  have hfin4 := twoUnlinkDiagram_finrank_HZero k h t
  exact ⟨hdet_hopf, hslid_mat, hdet_slid, hfin2, hfin4, by rw [hfin2, hfin4]; decide⟩

end HopfCocycleAndKirbySlideSharpness

/-! ## Section 3: Combinatorial 4D Kirby Handlebody Diagrams, Boundary Connected Sum `♮`,
& the `12 × 12` Unimodular Marked-Exterior Gram Presentation -/

section KirbyHandlebodyDiagramsAndMarkedExterior

/-- Combinatorial **4D `2`-handlebody Kirby diagram** (`0`-handle `B⁴` plus `r` framed `2`-handles
attached along an explicit `n`-crossing planar checkerboard link diagram on `m` darts). -/
structure Kirby4DHandlebodyDiagram where
  crossings : ℕ
  darts : ℕ
  components : ℕ
  diagram : CheckerboardLinkDiagram crossings darts
  presentation : KirbyHandlePresentation components

/-- Empty `0`-crossing, `0`-dart checkerboard link diagram. -/
def emptyCheckerboardDiagram : CheckerboardLinkDiagram 0 0 where
  basePerm := 1
  dartA i := Fin.elim0 i
  dartB i := Fin.elim0 i
  dart_ne i := Fin.elim0 i
  disjoint_crossings {i _} _ := Fin.elim0 i

/-- Empty `0`-component Kirby handle presentation. -/
def emptyKirbyPresentation : KirbyHandlePresentation 0 where
  writhe i := Fin.elim0 i
  framing i := Fin.elim0 i
  linking := 0
  diag_eq_framing i := Fin.elim0 i
  linking_symm := Matrix.isSymm_zero

/-- Empty Kirby diagram representing the standard 4-ball `B⁴` (`0` crossings, `0` darts, `0`
`2`-handles, intersection determinant `1`). -/
@[reducible]
def emptyKirbyB4 : Kirby4DHandlebodyDiagram where
  crossings := 0
  darts := 0
  components := 0
  diagram := emptyCheckerboardDiagram
  presentation := emptyKirbyPresentation

@[simp]
theorem emptyKirbyB4_linking_det : emptyKirbyB4.presentation.linking.det = 1 :=
  Matrix.det_isEmpty

@[simp]
theorem emptyKirbyB4_renormalizedPhase {R : Type*} [CommRing R] (α : Rˣ) :
    renormalizedKirbyPhase α emptyKirbyB4.presentation = 1 := by
  simp [emptyKirbyB4, emptyKirbyPresentation, renormalizedKirbyPhase,
    rawBlackboardPhase, framingCompensationPhase]

/-- Block-diagonal concatenation of two `KirbyHandlePresentation`s under 4D boundary connected
sum `W₁ ♮ W₂`. -/
def KirbyHandlePresentation.bdySum {r₁ r₂ : ℕ}
    (P₁ : KirbyHandlePresentation r₁) (P₂ : KirbyHandlePresentation r₂) :
    KirbyHandlePresentation (r₁ + r₂) where
  writhe k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => P₁.writhe i
    | Sum.inr j => P₂.writhe j
  framing k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => P₁.framing i
    | Sum.inr j => P₂.framing j
  linking :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks P₁.linking 0 0 P₂.linking)
  diag_eq_framing k := by
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm k with i | j <;> simp [P₁.diag_eq_framing, P₂.diag_eq_framing]
  linking_symm := by
    ext k₁ k₂
    dsimp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm k₁ with i₁ | j₁ <;>
      rcases finSumFinEquiv.symm k₂ with i₂ | j₂
    · exact congrFun (congrFun P₁.linking_symm i₁) i₂
    · rfl
    · rfl
    · exact congrFun (congrFun P₂.linking_symm j₁) j₂

/-- Boundary connected sum `K₁ ♮ K₂` of two combinatorial 4D Kirby handlebody diagrams. -/
def Kirby4DHandlebodyDiagram.bdySum
    (K₁ K₂ : Kirby4DHandlebodyDiagram) : Kirby4DHandlebodyDiagram where
  crossings := K₁.crossings + K₂.crossings
  darts := K₁.darts + K₂.darts
  components := K₁.components + K₂.components
  diagram := K₁.diagram.disjointUnion K₂.diagram
  presentation := K₁.presentation.bdySum K₂.presentation

/-- Iterated `m`-fold boundary connected sum `K^{♮ m}` starting from `emptyKirbyB4`. -/
def iterKirbyBdySum : ℕ → Kirby4DHandlebodyDiagram → Kirby4DHandlebodyDiagram
  | 0, _ => emptyKirbyB4
  | m + 1, K => K.bdySum (iterKirbyBdySum m K)

/-- **Intersection Determinant Multiplicativity Under Kirby Boundary Connected Sum `K₁ ♮ K₂`**. -/
theorem Kirby4DHandlebodyDiagram.bdySum_linking_det
    (K₁ K₂ : Kirby4DHandlebodyDiagram) :
    (K₁.bdySum K₂).presentation.linking.det =
      K₁.presentation.linking.det * K₂.presentation.linking.det := by
  change ((Matrix.reindex finSumFinEquiv finSumFinEquiv)
    (Matrix.fromBlocks K₁.presentation.linking 0 0 K₂.presentation.linking)).det =
    K₁.presentation.linking.det * K₂.presentation.linking.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- **Writhe-Renormalized Kirby Framing Phase Multiplicativity Under `K₁ ♮ K₂`**. -/
theorem Kirby4DHandlebodyDiagram.bdySum_renormalizedKirbyPhase
    {R : Type*} [CommRing R] (α : Rˣ) (K₁ K₂ : Kirby4DHandlebodyDiagram) :
    renormalizedKirbyPhase α (K₁.bdySum K₂).presentation =
      renormalizedKirbyPhase α K₁.presentation * renormalizedKirbyPhase α K₂.presentation := by
  have hrenorm : ∀ {r : ℕ} (Q : KirbyHandlePresentation r),
      renormalizedKirbyPhase α Q = α ^ (∑ k : Fin r, Q.framing k) := by
    intro r Q
    dsimp [renormalizedKirbyPhase, rawBlackboardPhase, framingCompensationPhase]
    rw [← zpow_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    omega
  rw [hrenorm, hrenorm, hrenorm, ← zpow_add]
  congr 1
  change (∑ k : Fin (K₁.components + K₂.components),
      (K₁.presentation.bdySum K₂.presentation).framing k) =
    (∑ i : Fin K₁.components, K₁.presentation.framing i) +
      (∑ j : Fin K₂.components, K₂.presentation.framing j)
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [KirbyHandlePresentation.bdySum]
    rw [← finSumFinEquiv_inl_eq, finSumFinEquiv.symm_apply_apply]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [KirbyHandlePresentation.bdySum]
    rw [← finSumFinEquiv_inr_eq, finSumFinEquiv.symm_apply_apply]

/-- **`2^m` Iterated Kirby Boundary Connected Sum Degree-`0` Cohomology Growth**:
for any `K : Kirby4DHandlebodyDiagram` whose attaching link diagram satisfies
`2 ≤ finrank_k H⁰(K.diagram; k, h, t)`, the `m`-fold boundary connected sum `iterKirbyBdySum m K`
satisfies `2 ^ m ≤ finrank_k H⁰((iterKirbyBdySum m K).diagram; k, h, t)` for all `m : ℕ`. -/
theorem iterKirbyBdySum_HZero_finrank_two_pow_le
    (k : Type u) [Field k] (h t : k) (K : Kirby4DHandlebodyDiagram)
    (hK : 2 ≤ Module.finrank k (K.diagram.toNatCochainComplex k h t).HZero) :
    ∀ m : ℕ,
      2 ^ m ≤
        Module.finrank k ((iterKirbyBdySum m K).diagram.toNatCochainComplex k h t).HZero
  | 0 => by
      dsimp only [iterKirbyBdySum]
      let D₀ : CheckerboardLinkDiagram 0 0 := emptyKirbyB4.diagram
      change 1 ≤ Module.finrank k (D₀.toNatCochainComplex k h t).HZero
      let u1 : (D₀.toNatCochainComplex k h t).HZero :=
        ⟨(diagramObjZeroEquiv k h t D₀).symm (fun _ => 1), by
          rw [LinearMap.mem_ker]
          change ((D₀.toNatCochainComplex k h t).d 0 _ : DiagramDegObj k D₀ 1) = 0
          funext w
          have hw := w.2
          have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
          omega⟩
      have hu1_ne : u1 ≠ 0 := by
        intro heq
        have hv : diagramObjZeroEquiv k h t D₀ u1.1 (fun c => Fin.elim0 c.1) = 0 := by
          have hu0 : u1.1 = 0 := congrArg Subtype.val heq
          rw [hu0, map_zero]; rfl
        dsimp only [u1] at hv
        rw [(diagramObjZeroEquiv k h t D₀).apply_symm_apply] at hv
        exact one_ne_zero hv
      have : Nontrivial (D₀.toNatCochainComplex k h t).HZero := ⟨⟨u1, 0, hu1_ne⟩⟩
      have : FiniteDimensional k (D₀.toNatCochainComplex k h t).HZero :=
        diagramHZero_finiteDimensional k h t D₀
      exact Module.finrank_pos
  | m + 1 => by
      dsimp only [iterKirbyBdySum, Kirby4DHandlebodyDiagram.bdySum]
      calc
        2 ^ (m + 1) = 2 * 2 ^ m := by ring
        _ ≤ Module.finrank k (K.diagram.toNatCochainComplex k h t).HZero *
              Module.finrank k
                ((iterKirbyBdySum m K).diagram.toNatCochainComplex k h t).HZero :=
            Nat.mul_le_mul hK (iterKirbyBdySum_HZero_finrank_two_pow_le k h t K hK m)
        _ ≤ Module.finrank k
              (((K.diagram.disjointUnion (iterKirbyBdySum m K).diagram).toNatCochainComplex
                k h t).HZero) :=
            disjointUnion_HZero_finrank_mul_le k h t K.diagram (iterKirbyBdySum m K).diagram

/-- Concrete **`12 × 12` Symmetric Unimodular Marked-Exterior Gram Kirby Presentation**
(`Bᵀ * B` where `B = capAndHandleBarsMatrix ∈ GL₁₂(ℤ)` from `MarkedExteriorTopology.lean`),
certifying an explicit symmetric unimodular (`det = 1`) `12`-component integer homology-sphere
handlebody intersection form directly from the `X(K₀, K₁)` cap-and-handlebars matrix. -/
def markedExteriorGramKirbyPresentation : KirbyHandlePresentation 12 where
  writhe := fun _ => 0
  framing := fun i => (capAndHandleBarsMatrix.transpose * capAndHandleBarsMatrix) i i
  linking := capAndHandleBarsMatrix.transpose * capAndHandleBarsMatrix
  diag_eq_framing _ := rfl
  linking_symm := by
    dsimp [Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Strict Unimodularity (`det = 1`) of `markedExteriorGramKirbyPresentation`**:
proved directly from `isUnit_det_capAndHandleBarsMatrix` (`det(Bᵀ * B) = (det B)² = (±1)² = 1`,
zero `native_decide`). -/
theorem markedExteriorGramKirbyPresentation_det_eq_one :
    markedExteriorGramKirbyPresentation.linking.det = 1 := by
  dsimp [markedExteriorGramKirbyPresentation]
  rw [Matrix.det_mul, Matrix.det_transpose]
  rcases isUnit_det_capAndHandleBarsMatrix.2 with h1 | hm1
  · rw [h1]; ring
  · rw [hm1]; ring

end KirbyHandlebodyDiagramsAndMarkedExterior

/-! ## Section 4: Exact Two-Factor Kirby-to-Smooth-4-Manifold Evaluation Bridge Decomposition -/

section KirbyToSmoothManifoldBridgeAudit

/-- Explicit two-factor geometric realization package bridging a unimodular combinatorial 4D Kirby
handlebody diagram `K₁` (`det linking = ±1`) and Pillar XX's parameter-free geometric `8`-seam +
torus neck-cutting sewed DVR Gauss–Manin space into a `SmoothLasagnaFunctorPackage k fam`:
* **Factor 1 (`eval_from_geometric_dvr`)**: `k`-linear injection from the `2`-dimensional (`m = 1`)
  geometric `8`-seam torus-cut sewed DVR Gauss–Manin cohomology into the handle-slide-invariant 4D
  lasagna value `pkg.H X₁` of the smooth 4-ball candidate `X₁` realizing `K₁`.
* **Factor 2 (`closure_homotopy_sphere`)**: homotopy equivalence `fam.close4 (X₁^{♮ m}) ≃ 𝕊⁴` for
  each `m ≥ 1` under true 4D `C^∞` boundary connected sum and 4-ball capping. -/
structure KirbyRealizedLasagnaBridge
    (k : Type) [Field k] [CharZero k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    (pkg : SmoothLasagnaFunctorPackage k fam) where
  kirbySeed : Kirby4DHandlebodyDiagram
  kirbySeed_unimodular : IsUnit kirbySeed.presentation.linking.det
  smoothSeed : Ball4
  eval_from_geometric_dvr :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) V :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    ∀ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k)
      (gpkg : GeometricTorusSeamDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red 1),
      ∃ ev : (geometricHandlebodySewedExtK resV hFV_red w_V gpkg.h2_k true 1).H2 →ₗ[k]
          pkg.H smoothSeed,
        Function.Injective ev
  closure_homotopy_sphere :
    ∀ {m : ℕ}, 1 ≤ m →
      Nonempty (ContinuousMap.HomotopyEquiv
        (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m smoothSeed))
        (StandardSphere 4))

/-- **Master Pillar XXI Audit & Exact Two-Factor Kirby-to-Smooth-4-Manifold Bridge Decomposition
(`kirbyToSmoothManifold_exact_bridge_decomposition`)**:
certifies in a single theorem:
1. **Unconditional General-`n` Reidemeister I, II, III Chain-Homotopy Invariance** on compiled
   planar checkerboard link diagrams over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`.
2. **Universal Hopf `oppositeParallelPairClass` Cocycle & Kirby Handle-Slide Sharpness (`2 ≠ 4`)**:
   `hopfOppositePairCochain ∈ H⁰(hopfLinkDiagram)` for all `(h, t)`, while raw diagram `H⁰` shifts
   from dimension `2` to dimension `4` under a single Kirby 2-handle band slide
   (`hopfPlumbingPresentation → slidUnlinkPresentation`), proving why 4D evaluation must pass
   through the 2-handle belt-disk / handle-slide lasagna quotient.
3. **Unimodular `12 × 12` Marked-Exterior Gram Presentation (`det = 1`)** and multiplicative
   Kirby boundary connected sum `K₁ ♮ K₂` (`det` and `renormalizedKirbyPhase`).
4. **Exact Geometric Bridge Consequence**: any `KirbyRealizedLasagnaBridge k fam pkg` over a
   quadratically closed characteristic-zero field `k` immediately yields `2^m ≤ finrank_k H(X₁^{♮ m})`,
   infinitely many pairwise smoothly non-diffeomorphic closed 4-manifolds (`m₁ ≠ m₂`), and
   `ExoticFourSphere ∧ ¬ SmoothPoincareConjecture4D`. -/
theorem kirbyToSmoothManifold_exact_bridge_decomposition
    (k : Type) [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) :
    (∀ (h t : k) {n m : ℕ} (D : CheckerboardLinkDiagram n m)
       (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
       (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c),
      Nonempty (NatChainHomotopyEquiv
        ((D.r3BraidLeft a b c hab hac hbc ha hb hc).toNatCochainComplex k h t)
        ((D.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex k h t))) ∧
    (∀ (h t : k),
      hopfOppositePairCochain k h t ∈ (hopfLinkDiagram.toNatCochainComplex k h t).HZero ∧
      Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero = 2 ∧
      Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4 ∧
      slidUnlinkPresentation.linking = !![(1 : ℤ), 0; 0, -1]) ∧
    (markedExteriorGramKirbyPresentation.linking.det = 1 ∧
      ∀ K₁ K₂ : Kirby4DHandlebodyDiagram,
        (K₁.bdySum K₂).presentation.linking.det =
          K₁.presentation.linking.det * K₂.presentation.linking.det) ∧
    (∀ {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
       {pkg : SmoothLasagnaFunctorPackage k fam}
       (B : KirbyRealizedLasagnaBridge k fam pkg),
      (∀ m : ℕ, 2 ^ m ≤
        Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m B.smoothSeed))) ∧
      (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
        IsEmpty (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₁ B.smoothSeed) ≃ₘ⟮𝓡 4, 𝓡 4⟯
          fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₂ B.smoothSeed))) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m B.smoothSeed)) ∧
          ¬ SmoothPoincareConjecture4D)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h t n m D a b c hab hac hbc ha hb hc
    exact ⟨diagram_reidemeister3_braid_natChainHomotopyEquiv k h t D a b c hab hac hbc ha hb hc⟩
  · intro h t
    obtain ⟨_, hslid, _, h2, h4, _⟩ := raw_HZero_kirby_handleSlide_nonInvariance_sharpness k h t
    exact ⟨hopfOppositePairCochain_mem_HZero k h t, h2, h4, hslid⟩
  · exact ⟨markedExteriorGramKirbyPresentation_det_eq_one,
           Kirby4DHandlebodyDiagram.bdySum_linking_det⟩
  · intro Ball4 fam pkg B
    obtain ⟨hpow, hnodiff, hexotic⟩ :=
      smoothLasagna_wired_to_geometric_torus_seam_dvr hquad_closed pkg B.smoothSeed
        B.eval_from_geometric_dvr
    exact ⟨hpow, hnodiff, fun hm => hexotic hm (B.closure_homotopy_sphere hm)⟩

end KirbyToSmoothManifoldBridgeAudit

end

end TruthMines.SmoothPoincare4D
