module

public import TruthMines.AreaLawLocalDimension.Main

/-!
# Constants of area laws in higher dimensions

A chain is a nearest-neighbour system on a path in `ℤ ^ D`, and a single edge joins the two halves
of the path.  So in every dimension `D ≥ 1` the constant in an area law for gapped
nearest-neighbour Hamiltonians on finite subsets of `ℤ ^ D` is at least quadratic in the logarithm
of the local dimension.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TruthMines.AreaLawLocalDimension

open Core.OperatorTheory.ManyBody.LiebRobinson

variable {D m : ℕ}

/-- The distance on `ℤ ^ D` whose unit steps are the edges of the cubic lattice. -/
def latticeDist (x y : Fin D → ℤ) : ℤ := ∑ i, |x i - y i|

/-- The lattice edges from a site in `A` to a site outside `A`.  Site `t` has position `pos t`. -/
def edgeBoundary (pos : Fin m → Fin D → ℤ) (A : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ latticeDist (pos p.1) (pos p.2) = 1

/-- A gapped nearest-neighbour Hamiltonian on `m` sites of dimension `d` at the positions `pos` in
`ℤ ^ D`.  It is a sum of Hermitian terms of norm at most one, each acting on a single site or on
two neighbouring sites.  The ground state is unique up to scalars, and every other eigenvalue
exceeds the ground energy by at least `γ`. -/
structure LatticeSystem (pos : Fin m → Fin D → ℤ) (d : ℕ) (γ : ℝ) where
  /-- The term acting on a set of sites. -/
  h : Finset (Fin m) → SpinOp (fun _ : Fin m => d)
  supported : ∀ X, SupportedOn X (h X)
  nearest : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, latticeDist (pos x) (pos y) ≤ 1
  isHermitian : ∀ X, (h X).IsHermitian
  norm_le : ∀ X (ψ : SpinWord (fun _ : Fin m => d) → ℂ),
    ∑ x, ‖(h X *ᵥ ψ) x‖ ^ 2 ≤ ∑ x, ‖ψ x‖ ^ 2
  /-- The ground energy. -/
  energy : ℝ
  /-- The ground state. -/
  ground : SpinWord (fun _ : Fin m => d) → ℂ
  norm_ground : ∑ x, ‖ground x‖ ^ 2 = 1
  h_ground : (∑ X, h X) *ᵥ ground = (energy : ℂ) • ground
  unique : ∀ ψ : SpinWord (fun _ : Fin m => d) → ℂ, (∑ X, h X) *ᵥ ψ = (energy : ℂ) • ψ →
    ∃ z : ℂ, ψ = z • ground
  gap : ∀ (μ : ℝ) (ψ : SpinWord (fun _ : Fin m => d) → ℂ), ψ ≠ 0 →
    (∑ X, h X) *ᵥ ψ = (μ : ℂ) • ψ → μ = energy ∨ energy + γ ≤ μ

section Axis

variable (hD : 0 < D)

/-- Positions on the first coordinate axis. -/
def axis (t : Fin m) : Fin D → ℤ := fun i => if i = ⟨0, hD⟩ then (t.val : ℤ) else 0

theorem latticeDist_axis (s t : Fin m) :
    latticeDist (axis hD s) (axis hD t) = |(s.val : ℤ) - t.val| := by
  rw [latticeDist, Finset.sum_eq_single (⟨0, hD⟩ : Fin D)]
  · simp [axis]
  · intro i _ hi
    simp [axis, hi]
  · simp

theorem axis_injective : Function.Injective (axis (m := m) hD) := by
  intro s t h
  have h0 := congrFun h ⟨0, hD⟩
  simp only [axis, ite_true] at h0
  exact Fin.ext (by exact_mod_cast h0)

theorem card_edgeBoundary_axis {n : ℕ} (hn : 0 < n) :
    (edgeBoundary (axis hD) (firstSites (2 * n) n)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(⟨n - 1, by omega⟩, ⟨n, by omega⟩), ?_⟩
  ext ⟨s, t⟩
  simp only [edgeBoundary, firstSites, Finset.mem_filter, Finset.mem_univ, true_and,
    latticeDist_axis, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
    abs_eq (zero_le_one (α := ℤ))]
  omega

end Axis

theorem bondSites_injective : Function.Injective (bondSites (m := m)) := by
  intro b c h
  have h1 : (⟨b, by omega⟩ : Fin m) ∈ bondSites c := h ▸ Finset.mem_insert_self _ _
  have h2 : (⟨c, by omega⟩ : Fin m) ∈ bondSites b := h ▸ Finset.mem_insert_self _ _
  simp only [bondSites, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
  exact Fin.ext (by omega)

theorem norm_mulVec_le_of_proj {W : Type*} [Fintype W] {A : Matrix W W ℂ} (hA : A.IsHermitian)
    (hA' : A * A = A) (v : W → ℂ) : ∑ x, ‖(A *ᵥ v) x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  have h := (isProj_matOp (Equiv.refl W) hA hA').compl.norm_sub_le (pull (Equiv.refl W) v)
  simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel, matOp_pull] at h
  rwa [norm_sq_pull, norm_sq_pull] at h

/-- A chain of projections as a system on the first coordinate axis. -/
noncomputable def ProjectionChain.toLattice {d : ℕ} {γ : ℝ}
    (C : ProjectionChain (fun _ : Fin m => d) γ) (hD : 0 < D) :
    LatticeSystem (axis (m := m) hD) d γ :=
  have hsum : ∑ X, ∑ b with bondSites b = X, C.h b = ∑ b, C.h b := Finset.sum_fiberwise _ _ _
  have hcase : ∀ X, ∑ b with bondSites b = X, C.h b = 0 ∨
      ∃ b, bondSites b = X ∧ ∑ b with bondSites b = X, C.h b = C.h b := by
    intro X
    by_cases h : ∃ b, bondSites b = X
    · obtain ⟨b, rfl⟩ := h
      refine Or.inr ⟨b, rfl, ?_⟩
      simp only [bondSites_injective.eq_iff, Finset.sum_filter, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · push Not at h
      exact Or.inl (Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.mp hb).2 (h b))
  { h := fun X => ∑ b with bondSites b = X, C.h b
    supported := fun X => by
      rcases hcase X with h | ⟨b, rfl, h⟩ <;> rw [h]
      · exact supportedOn_zero X
      · exact C.supported b
    nearest := fun X hX x hx y hy => by
      obtain ⟨b, rfl, -⟩ := (hcase X).resolve_left hX
      simp only [bondSites, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx hy
      rw [latticeDist_axis, abs_le]
      omega
    isHermitian := fun X => by
      rcases hcase X with h | ⟨b, rfl, h⟩ <;> rw [h]
      · exact Matrix.isHermitian_zero
      · exact C.isHermitian b
    norm_le := fun X ψ => by
      rcases hcase X with h | ⟨b, rfl, h⟩ <;> rw [h]
      · simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
        exact Finset.sum_le_sum fun x _ => sq_nonneg _
      · exact norm_mulVec_le_of_proj (C.isHermitian b) (C.idempotent b) ψ
    energy := 0
    ground := C.ground
    norm_ground := C.norm_ground
    h_ground := by
      rw [hsum, Matrix.sum_mulVec, Finset.sum_eq_zero fun b _ => C.h_ground b,
        Complex.ofReal_zero, zero_smul]
    unique := fun ψ h => C.unique ψ (by rwa [hsum, Complex.ofReal_zero, zero_smul] at h)
    gap := fun μ ψ hψ h => by
      rw [zero_add]
      exact C.gap Finset.univ μ ψ hψ (by rwa [hsum] at h) }

/-- **The constant of an area law is at least quadratic in the logarithm of the local dimension.**
In every dimension `D ≥ 1` and for every `n ≥ 1` there is a gapped nearest-neighbour Hamiltonian on
`2 n` sites of `ℤ ^ D` of dimension `d = 257 ^ (4 n)`, with terms of norm at most one and gap at
least `1 / 4`, and a set of sites with a single boundary edge whose entanglement entropy in the
ground state is `(log d) ^ 2 / (16 log 257)`. -/
theorem exists_lattice_system (hD : 0 < D) {n : ℕ} (hn : 0 < n) :
    ∃ (pos : Fin (2 * n) → Fin D → ℤ) (_ : Function.Injective pos)
      (H : LatticeSystem pos (257 ^ (4 * n)) (1 / 4)) (A : Finset (Fin (2 * n))),
      (edgeBoundary pos A).card = 1 ∧ entanglementEntropy A H.norm_ground =
        Real.log ((257 ^ (4 * n) : ℕ) : ℝ) ^ 2 / (16 * Real.log 257) := by
  obtain ⟨C, hC⟩ := exists_entropy_eq_sq hn
  exact ⟨axis hD, axis_injective hD, C.toLattice hD, firstSites (2 * n) n,
    card_edgeBoundary_axis hD hn, hC⟩

end TruthMines.AreaLawLocalDimension
