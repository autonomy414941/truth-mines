import TruthMines.SplitPlaceGramAndArtinCofactor.UnconditionalArtinRegularCofactorAndGRH
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Frobenius-Reciprocity Coset Splitting and Intermediate-Subfield Artin Zero-Multiplicity Bounds

Building on the all-prime ramified coset Euler-factor engine (`isEulerFactor_cosetPermRep_tower`),
the `NumberField.dedekindZeta` Euler-product convergence theorem
(`hasProd_dedekindZeta_eulerProduct`), and the Maschke invariant-free cofactor theorem
(`artinConjecture_entire_of_invariants_eq_bot`)—while noting that the classical regular-representation
cofactor consequence `ArtinRegularCofactorFactorization` is externally settled (recorded in
`frontier/notes/artin-regular-cofactor-factorization.md`, cf. Cogdell pp. 7–9, 12–13)—this module
proves a quantitative intermediate-subfield zero-multiplicity bound advancing
Murty–Perelli's nonreal zero-simplicity problem for Artin `L`-functions:

1. **Frobenius-Reciprocity Schur–Maschke Splitting of `cosetPermRep G H`**
   (`schur_endomorphism_eq_smul_id`,
    `equivariant_sum_injective_of_linearIndependent`,
    `frobenius_reciprocity_cosetPermRep_splitting`):
   for any finite group `G`, subgroup `H ≤ G`, and nontrivial finite-dimensional irreducible
   complex representation `ρ : Representation ℂ G V` (`[Nontrivial V]`), setting
   `m_H = Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype))`, the permutation module
   `cosetPermRep G H` on `G ⧸ H → ℂ` splits `G`-equivariantly as
   `1_G ⊕ ρ^{⊕ m_H} ⊕ U_H` with `Representation.invariants ρ_{U_H} = ⊥`.
2. **Cofactor-Free `ERH ∧ ArtinConjecture` Intermediate-Subfield Fixed-Space Multiplicity Bound**
   (`erh_and_artin_subfield_fixed_space_zero_multiplicity_bound`,
    `erh_and_artin_simple_subfield_zero_implies_artin_simplicity`):
   under `ExtendedRiemannHypothesisStatement` and `ArtinConjecture` alone, for **every**
   Galois-closed number-field tower `K → M → L` (`[IsGalois K L]`) and **every** nontrivial
   irreducible representation `ρ` of `L ≃ₐ[K] L` with `Gal(L/M)`-fixed-space dimension
   `m_M = Module.finrank ℂ (Representation.invariants (ρ.comp Gal(L/M).subtype))`, there exists an
   entire cofactor `g_M : ℂ → ℂ` such that `Z_M s = Z_K s * ((f s) ^ m_M * g_M s)` for all `s ∈ ℂ`,
   yielding at every `s₀ ∈ ℂ`:
   `m_M * analyticOrderNatAt f s₀ + analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀`.
   In particular, whenever `1 ≤ m_M` and `analyticOrderNatAt Z_M s₀ ≤ 1`, `analyticOrderNatAt f s₀ ≤ 1`
   (forcing zero simplicity of `f` at `s₀` regardless of how large `analyticOrderNatAt Z_L s₀` is
   in the Galois closure `L`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SplitPlaceGramAndArtinCofactor

open NumberField IsDedekindDomain
open scoped BigOperators

noncomputable section

section FrobeniusReciprocityCosetSplitting

/-- Group-averaged Hermitian sesquilinear form on a finite-dimensional `ℂ`-representation `V` of a
finite group `G`, defined with respect to `Module.finBasis ℂ V` without requiring an external
`InnerProductSpace` instance. -/
def avgBasisInner {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x y : V) : ℂ :=
  let b := Module.finBasis ℂ V
  ∑ g : G, ∑ i : Fin (Module.finrank ℂ V),
    starRingEnd ℂ (b.repr (ρ g x) i) * (b.repr (ρ g y) i)

lemma avgBasisInner_add_right {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x y₁ y₂ : V) :
    avgBasisInner ρ x (y₁ + y₂) = avgBasisInner ρ x y₁ + avgBasisInner ρ x y₂ := by
  unfold avgBasisInner
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma avgBasisInner_smul_right {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x : V) (c : ℂ) (y : V) :
    avgBasisInner ρ x (c • y) = c * avgBasisInner ρ x y := by
  unfold avgBasisInner
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring

lemma avgBasisInner_add_left {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x₁ x₂ y : V) :
    avgBasisInner ρ (x₁ + x₂) y = avgBasisInner ρ x₁ y + avgBasisInner ρ x₂ y := by
  unfold avgBasisInner
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma avgBasisInner_smul_left {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (c : ℂ) (x y : V) :
    avgBasisInner ρ (c • x) y = starRingEnd ℂ c * avgBasisInner ρ x y := by
  unfold avgBasisInner
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by
    rw [map_mul]; ring

lemma avgBasisInner_sum_left {G V ι : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (S : Finset ι) (x : ι → V) (y : V) :
    avgBasisInner ρ (∑ s ∈ S, x s) y = ∑ s ∈ S, avgBasisInner ρ (x s) y := by
  classical
  induction S using Finset.induction with
  | empty =>
      unfold avgBasisInner
      simp
  | insert a S' ha ih =>
      rw [Finset.sum_insert ha, avgBasisInner_add_left, ih, Finset.sum_insert ha]

lemma avgBasisInner_equivariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (u : G) (x y : V) :
    avgBasisInner ρ (ρ u x) (ρ u y) = avgBasisInner ρ x y := by
  unfold avgBasisInner
  dsimp only
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun g => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change starRingEnd ℂ ((Module.finBasis ℂ V).repr (ρ g (ρ u x)) i) *
      ((Module.finBasis ℂ V).repr (ρ g (ρ u y)) i) =
    starRingEnd ℂ ((Module.finBasis ℂ V).repr (ρ (g * u) x) i) *
      ((Module.finBasis ℂ V).repr (ρ (g * u) y) i)
  rw [map_mul, Module.End.mul_apply, Module.End.mul_apply]

lemma avgBasisInner_adj {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (u : G) (x y : V) :
    avgBasisInner ρ (ρ u x) y = avgBasisInner ρ x (ρ u⁻¹ y) := by
  have h := avgBasisInner_equivariant ρ u⁻¹ (ρ u x) y
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
  exact h.symm

lemma avgBasisInner_self_eq_zero {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {x : V} (h0 : avgBasisInner ρ x x = 0) :
    x = 0 := by
  let b := Module.finBasis ℂ V
  have hre : (avgBasisInner ρ x x).re =
      ∑ g : G, ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ g x) i) := by
    unfold avgBasisInner
    dsimp only
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : starRingEnd ℂ (b.repr (ρ g x) i) * (b.repr (ρ g x) i) =
        (Complex.normSq (b.repr (ρ g x) i) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hc, Complex.ofReal_re]
  rw [h0, Complex.zero_re] at hre
  have h1_sum_zero :
      (∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ (1 : G) x) i)) = 0 := by
    have hle :
        (∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ (1 : G) x) i)) ≤
          ∑ g : G, ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ g x) i) :=
      Finset.single_le_sum
        (f := fun g : G => ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ g x) i))
        (fun g _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
        (Finset.mem_univ (1 : G))
    have hnn : 0 ≤ ∑ i : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ (1 : G) x) i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith [hre, hle, hnn]
  have hcoord : ∀ i : Fin (Module.finrank ℂ V), b.repr x i = 0 := by
    intro i
    have hle : Complex.normSq (b.repr (ρ (1 : G) x) i) ≤
        ∑ j : Fin (Module.finrank ℂ V), Complex.normSq (b.repr (ρ (1 : G) x) j) :=
      Finset.single_le_sum
        (f := fun j : Fin (Module.finrank ℂ V) => Complex.normSq (b.repr (ρ (1 : G) x) j))
        (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)
    have hnsq_zero : Complex.normSq (b.repr (ρ (1 : G) x) i) = 0 :=
      le_antisymm (h1_sum_zero ▸ hle) (Complex.normSq_nonneg _)
    have hz : b.repr (ρ (1 : G) x) i = 0 := Complex.normSq_eq_zero.mp hnsq_zero
    simpa using hz
  apply b.repr.injective
  ext i
  simp [hcoord i]

attribute [irreducible] avgBasisInner

/-- **Complex Schur's Lemma for Irreducible `G`-Modules**:
every `G`-equivariant `ℂ`-linear endomorphism of a nontrivial finite-dimensional irreducible
`G`-representation is scalar multiplication by some `c : ℂ`. -/
theorem schur_endomorphism_eq_smul_id {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (E : V →ₗ[ℂ] V)
    (hE : ∀ (g : G) (x : V), E (ρ g x) = ρ g (E x)) :
    ∃ c : ℂ, ∀ x : V, E x = c • x := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue E
  have heig_ne_bot : Module.End.eigenspace E c ≠ ⊥ := hc
  have heig_inv : ∀ g : G, ∀ x ∈ Module.End.eigenspace E c, ρ g x ∈ Module.End.eigenspace E c := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change E (ρ g x) = c • ρ g x
    rw [hE g x, hx, map_smul]
  have heig_top : Module.End.eigenspace E c = ⊤ :=
    (hirr _ heig_inv).resolve_left heig_ne_bot
  refine ⟨c, fun x => ?_⟩
  have hx : x ∈ Module.End.eigenspace E c := by rw [heig_top]; trivial
  exact Module.End.mem_eigenspace_iff.mp hx

/-- Diagonal `m`-fold direct-power `G`-representation `(Fin m → V)`. -/
def piDiagRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (m : ℕ) (ρ : Representation ℂ G V) :
    Representation ℂ G (Fin m → V) where
  toFun g :=
    { toFun := fun f r => ρ g (f r)
      map_add' := fun f₁ f₂ => by ext r; simp
      map_smul' := fun c f => by ext r; simp }
  map_one' := by ext f r; simp
  map_mul' g₁ g₂ := by ext f r; simp

/-- Any `ℂ`-linearly independent finite tuple of `G`-equivariant maps from a nontrivial
finite-dimensional irreducible `G`-module `V` into a `G`-module `W` has injective direct-sum map
`(Fin k → V) →ₗ[ℂ] W`. -/
theorem equivariant_sum_injective_of_linearIndependent {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (ρW : Representation ℂ G W)
    (hirr : ∀ S : Submodule ℂ V, (∀ g : G, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∀ (k : ℕ) (T : Fin k → (V →ₗ[ℂ] W)),
      (∀ (r : Fin k) (g : G) (v : V), T r (ρ g v) = ρW g (T r v)) →
      (∀ c : Fin k → ℂ, (∑ r : Fin k, c r • T r = 0) → ∀ r : Fin k, c r = 0) →
      Function.Injective (fun f : Fin k → V => ∑ r : Fin k, T r (f r))
  | 0, _, _, _ => by
      intro f₁ f₂ _
      exact Subsingleton.elim f₁ f₂
  | k + 1, T, heq, hlin => by
      let T_init : Fin k → (V →ₗ[ℂ] W) := fun i => T i.castSucc
      let T_last : V →ₗ[ℂ] W := T (Fin.last k)
      have hinit_lin : ∀ c : Fin k → ℂ, (∑ i : Fin k, c i • T_init i = 0) → ∀ i : Fin k, c i = 0 := by
        intro c hc i
        let c_ext : Fin (k + 1) → ℂ := Fin.snoc c 0
        have hext_zero : ∑ r : Fin (k + 1), c_ext r • T r = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [c_ext, T_init, hc]
        have hi := hlin c_ext hext_zero i.castSucc
        simpa [c_ext] using hi
      have hS_inj : Function.Injective (fun f : Fin k → V => ∑ i : Fin k, T_init i (f i)) :=
        equivariant_sum_injective_of_linearIndependent ρ ρW hirr k T_init
          (fun i => heq i.castSucc) hinit_lin
      let S_map : (Fin k → V) →ₗ[ℂ] W :=
        { toFun := fun f => ∑ i : Fin k, T_init i (f i)
          map_add' := fun f₁ f₂ => by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun c f => by simp [map_smul, Finset.smul_sum] }
      have hS_equiv : ∀ (g : G) (f : Fin k → V),
          S_map (piDiagRep k ρ g f) = ρW g (S_map f) := by
        intro g f
        change (∑ i : Fin k, T_init i (ρ g (f i))) = ρW g (∑ i : Fin k, T_init i (f i))
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => heq i.castSucc g (f i)
      have hlast_ne : T_last ≠ 0 := by
        intro h0
        let c_last : Fin (k + 1) → ℂ := Fin.snoc (fun _ : Fin k => 0) 1
        have hsum0 : ∑ r : Fin (k + 1), c_last r • T r = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [c_last, T_last, h0]
        have h10 := hlin c_last hsum0 (Fin.last k)
        simp [c_last] at h10
      have hlast_inj : Function.Injective T_last := by
        rw [← LinearMap.ker_eq_bot]
        have hker_inv : ∀ g : G, ∀ x ∈ LinearMap.ker T_last, ρ g x ∈ LinearMap.ker T_last := by
          intro g x hx
          rw [LinearMap.mem_ker] at hx ⊢
          rw [heq (Fin.last k) g x, hx, map_zero]
        refine (hirr _ hker_inv).resolve_right ?_
        intro htop
        apply hlast_ne
        ext x
        have hx : x ∈ LinearMap.ker T_last := by rw [htop]; trivial
        exact LinearMap.mem_ker.mp hx
      let P : Submodule ℂ V := (LinearMap.range S_map).comap T_last
      have hP_inv : ∀ g : G, ∀ x ∈ P, ρ g x ∈ P := by
        intro g x hx
        rcases hx with ⟨f, hf⟩
        refine ⟨piDiagRep k ρ g f, ?_⟩
        dsimp [T_last] at hf ⊢
        rw [hS_equiv g f, hf, heq (Fin.last k) g x]
      rcases hirr P hP_inv with hP_bot | hP_top
      · intro f₁ f₂ hf_eq
        have hsub :
            S_map (fun i => f₁ i.castSucc - f₂ i.castSucc) +
              T_last (f₁ (Fin.last k) - f₂ (Fin.last k)) = 0 := by
          have h1 : (∑ r : Fin (k + 1), T r (f₁ r)) - (∑ r : Fin (k + 1), T r (f₂ r)) = 0 :=
            sub_eq_zero.mpr hf_eq
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h1
          change (∑ i : Fin k, T_init i (f₁ i.castSucc - f₂ i.castSucc)) +
            T_last (f₁ (Fin.last k) - f₂ (Fin.last k)) = 0
          simp only [map_sub, Finset.sum_sub_distrib]
          rw [← h1]; abel
        have hmem_P : f₁ (Fin.last k) - f₂ (Fin.last k) ∈ P := by
          refine ⟨-(fun i => f₁ i.castSucc - f₂ i.castSucc), ?_⟩
          rw [map_neg]
          exact (eq_neg_of_add_eq_zero_right hsub).symm
        rw [hP_bot, Submodule.mem_bot] at hmem_P
        rw [hmem_P, map_zero, add_zero] at hsub
        have hinit_zero : (fun i : Fin k => f₁ i.castSucc - f₂ i.castSucc) = 0 :=
          hS_inj (by simpa [S_map] using hsub)
        ext r
        refine Fin.lastCases ?_ ?_ r
        · exact sub_eq_zero.mp hmem_P
        · intro i
          exact sub_eq_zero.mp (congrFun hinit_zero i)
      · exfalso
        let eRange : (Fin k → V) ≃ₗ[ℂ] LinearMap.range S_map :=
          LinearEquiv.ofInjective S_map hS_inj
        have hmem_all : ∀ v : V, T_last v ∈ LinearMap.range S_map := by
          intro v
          have hv : v ∈ P := by rw [hP_top]; trivial
          exact hv
        let liftToRange : V →ₗ[ℂ] LinearMap.range S_map :=
          { toFun := fun v => ⟨T_last v, hmem_all v⟩
            map_add' := fun x y => Subtype.ext (map_add T_last x y)
            map_smul' := fun c x => Subtype.ext (map_smul T_last c x) }
        let E_all : V →ₗ[ℂ] (Fin k → V) := eRange.symm.toLinearMap.comp liftToRange
        have hSE : ∀ v : V, S_map (E_all v) = T_last v := by
          intro v
          have h := eRange.apply_symm_apply ⟨T_last v, hmem_all v⟩
          exact congrArg Subtype.val h
        have hE_equiv : ∀ (g : G) (v : V), E_all (ρ g v) = piDiagRep k ρ g (E_all v) := by
          intro g v
          apply hS_inj
          change S_map (E_all (ρ g v)) = S_map (piDiagRep k ρ g (E_all v))
          rw [hSE (ρ g v), hS_equiv g (E_all v), hSE v, heq (Fin.last k) g v]
        have hex_scalar : ∀ i : Fin k, ∃ μ : ℂ, ∀ v : V, E_all v i = μ • v := by
          intro i
          let E_i : V →ₗ[ℂ] V :=
            { toFun := fun v => E_all v i
              map_add' := fun x y => by rw [map_add]; rfl
              map_smul' := fun c x => by rw [map_smul]; rfl }
          exact schur_endomorphism_eq_smul_id ρ hirr E_i fun g v =>
            congrFun (hE_equiv g v) i
        choose μ hμ using hex_scalar
        let c_rel : Fin (k + 1) → ℂ := Fin.snoc μ (-1 : ℂ)
        have hrel_zero : ∑ r : Fin (k + 1), c_rel r • T r = 0 := by
          ext v
          rw [Fin.sum_univ_castSucc]
          simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.zero_apply, c_rel, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
          have hlast_eq : T_last v = ∑ i : Fin k, μ i • T_init i v := by
            rw [← hSE v]
            change (∑ i : Fin k, T_init i (E_all v i)) = _
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hμ i v, map_smul]
          change (∑ i : Fin k, μ i • T_init i v) + -(T_last v) = 0
          rw [hlast_eq, add_neg_cancel]
        have hneg_one_zero := hlin c_rel hrel_zero (Fin.last k)
        simp [c_rel] at hneg_one_zero

/-- Frobenius-reciprocity matrix-coefficient intertwiner `V →ₗ[ℂ] ((G ⧸ H) → ℂ)` attached to an
`H`-invariant vector `w ∈ V^H`: sends `v` to `gH ↦ avgBasisInner ρ w (ρ g⁻¹ v)`. -/
def frobeniusCosetIntertwiner {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (w : Representation.invariants (ρ.comp H.subtype)) :
    V →ₗ[ℂ] ((G ⧸ H) → ℂ) where
  toFun v :=
    Quotient.lift (fun g : G => avgBasisInner ρ w.1 (ρ g⁻¹ v)) fun a b hab => by
      have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      let hsub : H := ⟨a⁻¹ * b, hmem⟩
      have hb : b = a * hsub.1 := by simp [hsub]
      have hw_fix : ρ hsub.1 w.1 = w.1 := w.2 hsub
      change avgBasisInner ρ w.1 (ρ a⁻¹ v) = avgBasisInner ρ w.1 (ρ b⁻¹ v)
      rw [hb, mul_inv_rev, map_mul, Module.End.mul_apply, ← avgBasisInner_adj ρ hsub.1, hw_fix]
  map_add' v₁ v₂ := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change avgBasisInner ρ w.1 (ρ g⁻¹ (v₁ + v₂)) =
      avgBasisInner ρ w.1 (ρ g⁻¹ v₁) + avgBasisInner ρ w.1 (ρ g⁻¹ v₂)
    rw [map_add, avgBasisInner_add_right]
  map_smul' c v := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change avgBasisInner ρ w.1 (ρ g⁻¹ (c • v)) = c * avgBasisInner ρ w.1 (ρ g⁻¹ v)
    rw [map_smul, avgBasisInner_smul_right]

lemma frobeniusCosetIntertwiner_equivariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (w : Representation.invariants (ρ.comp H.subtype)) (u : G) (v : V) :
    frobeniusCosetIntertwiner ρ H w (ρ u v) =
      cosetPermRep G H u (frobeniusCosetIntertwiner ρ H w v) := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change avgBasisInner ρ w.1 (ρ g⁻¹ (ρ u v)) = avgBasisInner ρ w.1 (ρ (u⁻¹ * g)⁻¹ v)
  rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

lemma frobeniusCosetIntertwiner_eval_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (w : Representation.invariants (ρ.comp H.subtype)) (v : V) :
    frobeniusCosetIntertwiner ρ H w v ((1 : G) : G ⧸ H) = avgBasisInner ρ w.1 v := by
  change avgBasisInner ρ w.1 (ρ (1 : G)⁻¹ v) = avgBasisInner ρ w.1 v
  simp

attribute [irreducible] frobeniusCosetIntertwiner

private def frobeniusDirectSumMap {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) {m : ℕ}
    (bH : Module.Basis (Fin m) ℂ (Representation.invariants (ρ.comp H.subtype))) :
    (Fin m → V) →ₗ[ℂ] ((G ⧸ H) → ℂ) where
  toFun f := ∑ r : Fin m, frobeniusCosetIntertwiner ρ H (bH r) (f r)
  map_add' f₁ f₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [map_smul, Finset.smul_sum]

private lemma frobeniusCosetIntertwiner_basis_linearIndependent {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) {m : ℕ}
    (bH : Module.Basis (Fin m) ℂ (Representation.invariants (ρ.comp H.subtype)))
    (c : Fin m → ℂ)
    (hc : ∑ r : Fin m, c r • frobeniusCosetIntertwiner ρ H (bH r) = 0) :
    ∀ r : Fin m, c r = 0 := by
  let w_comb : Representation.invariants (ρ.comp H.subtype) :=
    ∑ r : Fin m, starRingEnd ℂ (c r) • bH r
  have heval0 :
      ((∑ r : Fin m, c r • frobeniusCosetIntertwiner ρ H (bH r)) w_comb.1) ((1 : G) : G ⧸ H) = 0 := by
    rw [hc]; rfl
  have hinner_eq :
      ((∑ r : Fin m, c r • frobeniusCosetIntertwiner ρ H (bH r)) w_comb.1) ((1 : G) : G ⧸ H) =
        avgBasisInner ρ w_comb.1 w_comb.1 := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, frobeniusCosetIntertwiner_eval_one]
    have hval : w_comb.1 = ∑ r : Fin m, starRingEnd ℂ (c r) • (bH r).1 :=
      AddSubmonoidClass.coe_finsetSum _ _
    rw [hval, avgBasisInner_sum_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [avgBasisInner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hinner_eq] at heval0
  have hw_zero : w_comb = 0 := Subtype.ext (avgBasisInner_self_eq_zero ρ heval0)
  intro s
  have hrepr := congrFun (congrArg (fun z => (bH.repr z : Fin m → ℂ)) hw_zero) s
  have hrepr_eval : (bH.repr w_comb) s = starRingEnd ℂ (c s) := by
    dsimp only [w_comb]
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrepr_eval, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
  simpa using congrArg (starRingEnd ℂ) hrepr

private lemma frobeniusDirectSumMap_injective {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    {m : ℕ} (bH : Module.Basis (Fin m) ℂ (Representation.invariants (ρ.comp H.subtype))) :
    Function.Injective (frobeniusDirectSumMap ρ H bH) :=
  equivariant_sum_injective_of_linearIndependent ρ (cosetPermRep G H) hirr m
    (fun r => frobeniusCosetIntertwiner ρ H (bH r))
    (fun r => frobeniusCosetIntertwiner_equivariant ρ H (bH r))
    (frobeniusCosetIntertwiner_basis_linearIndependent ρ H bH)

private lemma frobeniusDirectSumMap_equivariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) {m : ℕ}
    (bH : Module.Basis (Fin m) ℂ (Representation.invariants (ρ.comp H.subtype)))
    (g : G) (f : Fin m → V) :
    frobeniusDirectSumMap ρ H bH (piDiagRep m ρ g f) =
      cosetPermRep G H g (frobeniusDirectSumMap ρ H bH f) := by
  change (∑ r : Fin m, frobeniusCosetIntertwiner ρ H (bH r) (ρ g (f r))) =
    cosetPermRep G H g (∑ r : Fin m, frobeniusCosetIntertwiner ρ H (bH r) (f r))
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => frobeniusCosetIntertwiner_equivariant ρ H (bH r) g (f r)

private def cosetConstMap (G : Type*) [Group G] (H : Subgroup G) :
    ℂ →ₗ[ℂ] ((G ⧸ H) → ℂ) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma mem_invariants_cosetPermRep_iff {G : Type*} [Group G] (H : Subgroup G)
    (φ : (G ⧸ H) → ℂ) :
    φ ∈ Representation.invariants (cosetPermRep G H) ↔
      ∀ x : G ⧸ H, φ x = φ ((1 : G) : G ⧸ H) := by
  constructor
  · intro hφ x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg := congrFun (hφ g⁻¹) ((1 : G) : G ⧸ H)
    simpa [cosetPermRep] using hg
  · intro hconst g
    ext x
    rw [hconst x]
    exact hconst (g⁻¹ • x)

private lemma frobeniusCosetSubspace_equiv {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (hV_inv_bot : Representation.invariants ρ = ⊥)
    {m : ℕ} (Φ : (Fin m → V) →ₗ[ℂ] ((G ⧸ H) → ℂ))
    (hΦ_inj : Function.Injective Φ)
    (hΦ_equiv : ∀ (g : G) (f : Fin m → V), Φ (piDiagRep m ρ g f) = cosetPermRep G H g (Φ f)) :
    let S : Submodule ℂ ((G ⧸ H) → ℂ) :=
      Representation.invariants (cosetPermRep G H) ⊔ LinearMap.range Φ
    (∀ g : G, ∀ φ ∈ S, cosetPermRep G H g φ ∈ S) ∧
    ∃ eS : (ℂ × (Fin m → V)) ≃ₗ[ℂ] S,
      ∀ p : ℂ × (Fin m → V), (eS p).1 = cosetConstMap G H p.1 + Φ p.2 := by
  intro S
  let C₁ : Submodule ℂ ((G ⧸ H) → ℂ) := Representation.invariants (cosetPermRep G H)
  let M : Submodule ℂ ((G ⧸ H) → ℂ) := LinearMap.range Φ
  have hC₁_inv : ∀ g : G, ∀ φ ∈ C₁, cosetPermRep G H g φ ∈ C₁ := fun g _ hφ u => by
    rw [hφ g]; exact hφ u
  have hM_inv : ∀ g : G, ∀ φ ∈ M, cosetPermRep G H g φ ∈ M := by
    rintro g _ ⟨f, rfl⟩
    exact ⟨piDiagRep m ρ g f, hΦ_equiv g f⟩
  have hS_inv : ∀ g : G, ∀ φ ∈ S, cosetPermRep G H g φ ∈ S := by
    intro g φ hφ
    rcases Submodule.mem_sup.mp hφ with ⟨y, hy, z, hz, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hC₁_inv g y hy) (hM_inv g z hz)
  have hdisj : Disjoint C₁ M := by
    rw [Submodule.disjoint_def]
    rintro _ hφC ⟨f, rfl⟩
    have hf_zero : f = 0 := by
      ext r
      have hmem : f r ∈ Representation.invariants ρ := fun g =>
        congrFun (hΦ_inj ((hΦ_equiv g f).trans (hφC g))) r
      rwa [hV_inv_bot, Submodule.mem_bot] at hmem
    rw [hf_zero, map_zero]
  have hconst_mem : ∀ c : ℂ, cosetConstMap G H c ∈ C₁ := fun _ =>
    (mem_invariants_cosetPermRep_iff H _).mpr fun _ => rfl
  let psiS : (ℂ × (Fin m → V)) →ₗ[ℂ] S :=
    { toFun := fun p =>
        ⟨cosetConstMap G H p.1 + Φ p.2,
          Submodule.add_mem_sup (hconst_mem p.1) ⟨p.2, rfl⟩⟩
      map_add' := fun p q => Subtype.ext (by
        change cosetConstMap G H (p.1 + q.1) + Φ (p.2 + q.2) =
          (cosetConstMap G H p.1 + Φ p.2) + (cosetConstMap G H q.1 + Φ q.2)
        rw [map_add, map_add]
        abel)
      map_smul' := fun c p => Subtype.ext (by
        change cosetConstMap G H (c • p.1) + Φ (c • p.2) =
          c • (cosetConstMap G H p.1 + Φ p.2)
        rw [map_smul, map_smul, smul_add]) }
  have hpsiS_bij : Function.Bijective psiS := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, f₁⟩ ⟨c₂, f₂⟩ h
      have hv : cosetConstMap G H c₁ + Φ f₁ = cosetConstMap G H c₂ + Φ f₂ :=
        congrArg Subtype.val h
      have hdiff : cosetConstMap G H (c₁ - c₂) = Φ (f₂ - f₁) := by
        rw [map_sub, map_sub]
        ext x
        have hx := congrFun hv x
        simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
        linear_combination hx
      have hc0 : cosetConstMap G H (c₁ - c₂) = 0 :=
        Submodule.disjoint_def.mp hdisj _ (hconst_mem (c₁ - c₂)) ⟨f₂ - f₁, hdiff.symm⟩
      have hc_eq : c₁ = c₂ := sub_eq_zero.mp (congrFun hc0 ((1 : G) : G ⧸ H))
      have hΦ0 : Φ (f₂ - f₁) = 0 := hdiff.symm.trans hc0
      have hf_eq : f₁ = f₂ :=
        (sub_eq_zero.mp (hΦ_inj (hΦ0.trans (map_zero Φ).symm))).symm
      exact Prod.ext hc_eq hf_eq
    · rintro ⟨s, hs⟩
      rcases Submodule.mem_sup.mp hs with ⟨y, hy, _, ⟨f, rfl⟩, rfl⟩
      refine ⟨(y ((1 : G) : G ⧸ H), f), Subtype.ext ?_⟩
      ext x
      change cosetConstMap G H (y ((1 : G) : G ⧸ H)) x + Φ f x = y x + Φ f x
      have hyx : y x = y ((1 : G) : G ⧸ H) := (mem_invariants_cosetPermRep_iff H y).mp hy x
      rw [hyx]
      rfl
  exact ⟨hS_inv, LinearEquiv.ofBijective psiS hpsiS_bij, fun _ => rfl⟩

/-- **Frobenius-Reciprocity Schur–Maschke Splitting of `cosetPermRep G H`**:
for any finite group `G`, subgroup `H ≤ G`, and nontrivial finite-dimensional irreducible complex
representation `ρ : Representation ℂ G V` (`[Nontrivial V]`), setting
`m_H = Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype))`, there exist a
finite-dimensional complement `(U, ρU)` with `Representation.invariants ρU = ⊥` and a `ℂ`-linear
equivalence `e : ((ℂ × (Fin m_H → V)) × U) ≃ₗ[ℂ] ((G ⧸ H) → ℂ)` intertwining `1_G ⊕ ρ^{⊕ m_H} ⊕ ρU`
with `cosetPermRep G H`. -/
theorem frobenius_reciprocity_cosetPermRep_splitting
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (H : Subgroup G)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g : G, ρ g ≠ 1) :
    let m_H := Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype))
    ∃ (U : Submodule ℂ ((G ⧸ H) → ℂ))
      (ρU : Representation ℂ G U)
      (e : ((ℂ × (Fin m_H → V)) × U) ≃ₗ[ℂ] ((G ⧸ H) → ℂ)),
      Representation.invariants ρU = ⊥ ∧
      ∀ (g : G) (c : ℂ) (f : Fin m_H → V) (u : U),
        cosetPermRep G H g (e ((c, f), u)) =
          e ((c, piDiagRep m_H ρ g f), ρU g u) := by
  intro m_H
  obtain ⟨bH⟩ :
      Nonempty (Module.Basis (Fin m_H) ℂ (Representation.invariants (ρ.comp H.subtype))) :=
    ⟨Module.finBasis ℂ (Representation.invariants (ρ.comp H.subtype))⟩
  have hV_inv_bot : Representation.invariants ρ = ⊥ :=
    TruthMines.ArtinGRHStepanovBarriers.invariants_eq_bot_of_nontrivial_irrep ρ hirr hnontriv
  obtain ⟨hS_inv, eS, heS_val⟩ :=
    frobeniusCosetSubspace_equiv ρ H hV_inv_bot (frobeniusDirectSumMap ρ H bH)
      (frobeniusDirectSumMap_injective ρ H hirr bH)
      (frobeniusDirectSumMap_equivariant ρ H bH)
  let S : Submodule ℂ ((G ⧸ H) → ℂ) :=
    Representation.invariants (cosetPermRep G H) ⊔ LinearMap.range (frobeniusDirectSumMap ρ H bH)
  obtain ⟨U, hU_inv, hCompl_SU, eSU, heSU⟩ :=
    TruthMines.ArtinGRHStepanovBarriers.maschke_equivariant_complement (cosetPermRep G H) S hS_inv
  let ρU : Representation ℂ G U :=
    { toFun := fun g =>
        { toFun := fun u => ⟨cosetPermRep G H g u.1, hU_inv g u.1 u.2⟩
          map_add' := fun a b => Subtype.ext (map_add (cosetPermRep G H g) a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul (cosetPermRep G H g) c a.1) }
      map_one' := by ext u x; simp [cosetPermRep]
      map_mul' := fun a b => by ext u x; simp [cosetPermRep, mul_inv_rev, mul_smul] }
  have hU_invariants_bot : Representation.invariants ρU = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    have huC : u.1 ∈ Representation.invariants (cosetPermRep G H) :=
      fun g => congrArg Subtype.val (hu g)
    have hu0 : u.1 = 0 :=
      Submodule.disjoint_def.mp hCompl_SU.disjoint u.1 (Submodule.mem_sup_left huC) u.2
    have hu_eq : u = 0 := Subtype.ext hu0
    rw [hu_eq]
    exact Submodule.zero_mem ⊥
  refine ⟨U, ρU, (eS.prodCongr (LinearEquiv.refl ℂ U)).trans eSU, hU_invariants_bot, ?_⟩
  intro g c f u
  have heS_inter :
      (⟨cosetPermRep G H g (eS (c, f)).1, hS_inv g (eS (c, f)).1 (eS (c, f)).2⟩ : S) =
        eS (c, piDiagRep m_H ρ g f) := by
    apply Subtype.ext
    change cosetPermRep G H g (eS (c, f)).1 = (eS (c, piDiagRep m_H ρ g f)).1
    rw [heS_val (c, f), heS_val (c, piDiagRep m_H ρ g f), map_add,
      ← frobeniusDirectSumMap_equivariant ρ H bH g f]
    rfl
  change cosetPermRep G H g (eSU (eS (c, f), u)) =
    eSU (eS (c, piDiagRep m_H ρ g f), ⟨cosetPermRep G H g u.1, hU_inv g u.1 u.2⟩)
  rw [heSU g (eS (c, f)) u, heS_inter]

end FrobeniusReciprocityCosetSplitting

section SubfieldFixedSpaceZeroMultiplicity

/-- Local Artin Euler factor `(P z)^m` of the `m`-fold direct power `piDiagRep m ρ`. -/
theorem isEulerFactor_piDiagRep_pow {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) {P : ℂ → ℂ} (hP : IsEulerFactor ρ v P) :
    ∀ m : ℕ, IsEulerFactor (piDiagRep m ρ) v (fun z => P z ^ m)
  | 0 => by
      simpa using isEulerFactor_subsingleton (piDiagRep 0 ρ) v
  | m + 1 => by
      have hih := isEulerFactor_piDiagRep_pow ρ v hP m
      have hprod := isEulerFactor_prod (piDiagRep m ρ) ρ v hih hP
      let eSplit : ((Fin m → V) × V) ≃ₗ[ℂ] (Fin (m + 1) → V) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
          left_inv := fun p => by
            ext
            · simp
            · simp
          right_inv := fun f => by
            ext r
            refine Fin.lastCases ?_ ?_ r
            · simp
            · intro i; simp
          map_add' := fun p q => by
            ext r
            refine Fin.lastCases ?_ ?_ r <;> simp
          map_smul' := fun c p => by
            ext r
            refine Fin.lastCases ?_ ?_ r <;> simp }
      have hinter : ∀ (g : L ≃ₐ[K] L) (p : (Fin m → V) × V),
          eSplit (((piDiagRep m ρ).prod ρ) g p) = piDiagRep (m + 1) ρ g (eSplit p) := by
        intro g p
        ext r
        refine Fin.lastCases ?_ ?_ r
        · simp [eSplit, piDiagRep, Representation.prod]
        · intro i
          simp [eSplit, piDiagRep, Representation.prod]
      have hstep := isEulerFactor_congr_equiv ((piDiagRep m ρ).prod ρ) (piDiagRep (m + 1) ρ)
        eSplit hinter v hprod
      simpa [pow_succ] using hstep

/-- **Cofactor-Free Intermediate-Subfield Fixed-Space Artin Zero-Multiplicity Bound**:
under `ExtendedRiemannHypothesisStatement` and `ArtinConjecture` alone, for **every**
Galois-closed number-field tower `K → M → L` (`[IsGalois K L]`) and **every** nontrivial
finite-dimensional irreducible complex representation `ρ : Representation ℂ (L ≃ₐ[K] L) V`
(`[Nontrivial V]`), letting
`m_M = Module.finrank ℂ (Representation.invariants (ρ.comp Gal(L/M).subtype))` be the dimension of
its `Gal(L/M)`-fixed subspace, there exist entire functions `f, g_M, Z_K, Z_M : ℂ → ℂ` such that:
1. `f` represents the global Artin Euler product of `ρ` on `1 < s.re`;
2. `Z_K s = (s - 1) * ζ_K(s)` and `Z_M s = (s - 1) * ζ_M(s)` on `1 < s.re`, and
   `Z_M s = Z_K s * (f s ^ m_M * g_M s)` for **all** `s ∈ ℂ`;
3. every zero of `f` in `0 < s.re` lies on `s.re = 1 / 2` and `f s ≠ 0` on `1 ≤ s.re`; and
4. at **every** `s₀ ∈ ℂ`,
   `analyticOrderNatAt Z_M s₀ = analyticOrderNatAt Z_K s₀ + m_M * analyticOrderNatAt f s₀ +
     analyticOrderNatAt g_M s₀`,
   and hence
   `m_M * analyticOrderNatAt f s₀ + analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀`. -/
theorem erh_and_artin_subfield_fixed_space_zero_multiplicity_bound
    (hERH : TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement)
    (hArtin_barriers : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture)
    (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [hV : Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ g : L ≃ₐ[K] L, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g : L ≃ₐ[K] L, ρ g ≠ 1) :
    let H : Subgroup (L ≃ₐ[K] L) :=
      (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
    let m_M := Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype))
    ∃ (f g_M Z_K Z_M : ℂ → ℂ),
      Differentiable ℂ f ∧ Differentiable ℂ g_M ∧
      Differentiable ℂ Z_K ∧ Differentiable ℂ Z_M ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s)) ∧
      (∀ s : ℂ, 1 < s.re → Z_K s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → Z_M s = (s - 1) * NumberField.dedekindZeta M s) ∧
      (∀ s : ℂ, Z_M s = Z_K s * (f s ^ m_M * g_M s)) ∧
      (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
      (∀ s₀ : ℂ,
        analyticOrderNatAt Z_M s₀ =
          analyticOrderNatAt Z_K s₀ + m_M * analyticOrderNatAt f s₀ +
            analyticOrderNatAt g_M s₀ ∧
        m_M * analyticOrderNatAt f s₀ + analyticOrderNatAt Z_K s₀ ≤
          analyticOrderNatAt Z_M s₀) := by
  intro H m_M
  obtain ⟨f, _g_reg, _ZK_reg, _ZL_reg, hf_diff, _hg_reg, _hZK_reg, _hZL_reg,
    hf_prod, _hZK_eq_reg, _hZL_eq_reg, _hglob_reg, hf_grh, hf_ge_one, _hord_reg⟩ :=
    erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity
      hERH hArtin_barriers K L V ρ hirr hnontriv
  rcases Nat.eq_zero_or_pos m_M with hm_zero | hm_pos
  · obtain ⟨F_M, Z_K, Z_M, hFM_diff, hZK_diff, hZM_diff, _hfac_re, hZK_eq, hZM_eq,
      hZM_glob, _hFM_grh, _hFM_ge1, hFM_ord⟩ :=
      erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity
        hERH hArtin_barriers K M L
    refine ⟨f, F_M, Z_K, Z_M, hf_diff, hFM_diff, hZK_diff, hZM_diff, hf_prod,
      hZK_eq, hZM_eq, ?_, hf_grh, hf_ge_one, ?_⟩
    · intro s
      rw [hm_zero, pow_zero, one_mul]
      exact hZM_glob s
    · intro s₀
      have ho := (hFM_ord s₀).1
      rw [hm_zero, zero_mul, add_zero]
      exact ⟨ho, by omega⟩
  · have hArtin : ArtinConjecture := artinConjecture_iff_barriers.mpr hArtin_barriers
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
    obtain ⟨U, ρU, eSplit, hU_inv_bot, heSplit⟩ :=
      frobenius_reciprocity_cosetPermRep_splitting ρ H hirr hnontriv
    let P_ρ : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := canonicalEulerFactor ρ
    have hP_ρ : ∀ v, IsEulerFactor ρ v (P_ρ v) := canonicalEulerFactor_spec ρ
    let P_U : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := canonicalEulerFactor ρU
    have hP_U : ∀ v, IsEulerFactor ρU v (P_U v) := canonicalEulerFactor_spec ρU
    obtain ⟨g_M, hgM_diff, hgM_prod⟩ :=
      artinConjecture_entire_of_invariants_eq_bot hArtin
        (Module.finrank ℂ U) K L U rfl ρU hU_inv_bot P_U hP_U
    let P_coset : HeightOneSpectrum (𝓞 K) → ℂ → ℂ :=
      fun v z => ((1 - z) * (P_ρ v z) ^ m_M) * P_U v z
    have hP_coset : ∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[K] L) H) v (P_coset v) := by
      intro v
      have h1 : IsEulerFactor (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) v (fun z => 1 - z) :=
        isEulerFactor_trivial_one v
      have hpi : IsEulerFactor (piDiagRep m_M ρ) v (fun z => (P_ρ v z) ^ m_M) :=
        isEulerFactor_piDiagRep_pow ρ v (hP_ρ v) m_M
      have h1pi := isEulerFactor_prod (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) (piDiagRep m_M ρ)
        v h1 hpi
      have hfull := isEulerFactor_prod
        ((1 : Representation ℂ (L ≃ₐ[K] L) ℂ).prod (piDiagRep m_M ρ)) ρU v h1pi (hP_U v)
      have hinter :
          ∀ (g : L ≃ₐ[K] L) (p : (ℂ × (Fin m_M → V)) × U),
            eSplit ((((1 : Representation ℂ (L ≃ₐ[K] L) ℂ).prod (piDiagRep m_M ρ)).prod ρU) g p) =
              cosetPermRep (L ≃ₐ[K] L) H g (eSplit p) := by
        intro g ⟨⟨c, f_vec⟩, u⟩
        exact (heSplit g c f_vec u).symm
      exact isEulerFactor_congr_equiv _ _ eSplit hinter v hfull
    have hfac_re : ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta M s =
          NumberField.dedekindZeta K s * (f s ^ m_M * g_M s) := by
      intro s hs
      have hzetaM := hasProd_dedekindZeta_tower_cosetPermRep (K := K) (M := M) (L := L)
        P_coset hP_coset hs
      have hzetaK := hasProd_dedekindZeta_eulerProduct K hs
      have hf_pow :
          HasProd
            (fun v : HeightOneSpectrum (𝓞 K) =>
              ((P_ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ^ m_M)⁻¹)
            (f s ^ m_M) := by
        have hp := (hf_prod s hs).pow m_M
        have hinv_pow :
            (fun v : HeightOneSpectrum (𝓞 K) =>
              ((P_ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) ^ m_M) =
            (fun v : HeightOneSpectrum (𝓞 K) =>
              ((P_ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ^ m_M)⁻¹) := by
          funext v
          rw [inv_pow]
        rwa [hinv_pow] at hp
      have hprod_rhs := hzetaK.mul (hf_pow.mul (hgM_prod s hs))
      have hfun_eq :
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (P_coset v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
              (((P_ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ^ m_M)⁻¹ *
                (P_U v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)) := by
        funext v
        dsimp [P_coset]
        rw [mul_inv, mul_inv, mul_assoc]
      rw [hfun_eq] at hzetaM
      exact hzetaM.unique hprod_rhs
    let fam : Fin 2 → ℂ → ℂ := ![f, g_M]
    let deg : Fin 2 → ℕ := ![m_M, 1]
    have hdeg : ∀ i : Fin 2, 1 ≤ deg i := by
      intro i
      fin_cases i
      · exact hm_pos
      · exact le_rfl
    have hfam_diff : ∀ i : Fin 2, Differentiable ℂ (fam i) := by
      intro i
      fin_cases i
      · exact hf_diff
      · exact hgM_diff
    have hfac_prod : ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta M s =
          NumberField.dedekindZeta K s * ∏ i : Fin 2, fam i s ^ deg i := by
      intro s hs
      rw [Fin.prod_univ_two]
      simpa [fam, deg] using hfac_re s hs
    obtain ⟨Z_K, Z_M, hZK_diff, hZM_diff, hZK_eq, hZM_eq, hglobal, _hgrh, _hge_one, _htop, hord⟩ :=
      TruthMines.ArtinGRHStepanovBarriers.erh_and_entire_factorization_implies_artin_grh_and_taylor_orders
        hERH K M deg hdeg fam hfam_diff hfac_prod
    refine ⟨f, g_M, Z_K, Z_M, hf_diff, hgM_diff, hZK_diff, hZM_diff, hf_prod,
      hZK_eq, hZM_eq, ?_, hf_grh, hf_ge_one, ?_⟩
    · intro s
      have hg := hglobal s
      rw [Fin.prod_univ_two] at hg
      simpa [fam, deg] using hg
    · intro s₀
      have ho := hord s₀
      rw [Fin.sum_univ_two] at ho
      dsimp [fam, deg] at ho
      rw [one_mul] at ho
      exact ⟨by omega, by omega⟩

/-- **Zero Simplicity of `L(s, ρ)` at Simple Subfield Zeros (`analyticOrderNatAt Z_M s₀ ≤ 1`)**:
under `ExtendedRiemannHypothesisStatement` and `ArtinConjecture`, whenever an intermediate field
`K → M → L` carries a nonzero `Gal(L/M)`-fixed vector (`∃ w : V, w ≠ 0 ∧ ∀ τ : L ≃ₐ[M] L, ...`),
every point `s₀ ∈ ℂ` at which `Z_M` has order at most `1` forces `analyticOrderNatAt f s₀ ≤ 1`
(and `analyticOrderNatAt f s₀ = 0` if `analyticOrderNatAt Z_K s₀ = 1` as well). -/
theorem erh_and_artin_simple_subfield_zero_implies_artin_simplicity
    (hERH : TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement)
    (hArtin_barriers : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture)
    (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [hV : Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ g : L ≃ₐ[K] L, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g : L ≃ₐ[K] L, ρ g ≠ 1)
    (hfixed :
      ∃ w : V, w ≠ 0 ∧
        ∀ h ∈ (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range,
          ρ h w = w) :
    ∃ (f Z_M : ℂ → ℂ),
      Differentiable ℂ f ∧ Differentiable ℂ Z_M ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s)) ∧
      (∀ s : ℂ, 1 < s.re → Z_M s = (s - 1) * NumberField.dedekindZeta M s) ∧
      (∀ s₀ : ℂ, analyticOrderNatAt Z_M s₀ ≤ 1 → analyticOrderNatAt f s₀ ≤ 1) := by
  let H : Subgroup (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
  obtain ⟨w, hw_ne, hw_fix⟩ := hfixed
  have hw_mem : w ∈ Representation.invariants (ρ.comp H.subtype) := by
    intro ⟨h, hh⟩
    exact hw_fix h hh
  have hinv_nontriv : Nontrivial (Representation.invariants (ρ.comp H.subtype)) :=
    ⟨⟨⟨w, hw_mem⟩, 0, fun h => hw_ne (congrArg Subtype.val h)⟩⟩
  have hm_pos : 1 ≤ Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) :=
    Module.finrank_pos
  obtain ⟨f, _g_M, _Z_K, Z_M, hf_diff, _hgM_diff, _hZK_diff, hZM_diff,
    hf_prod, _hZK_eq, hZM_eq, _hglob, _hgrh, _hge1, hord⟩ :=
    erh_and_artin_subfield_fixed_space_zero_multiplicity_bound
      hERH hArtin_barriers K M L V ρ hirr hnontriv
  refine ⟨f, Z_M, hf_diff, hZM_diff, hf_prod, hZM_eq, ?_⟩
  intro s₀ hZM_le
  have hle : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) *
      analyticOrderNatAt f s₀ + analyticOrderNatAt _Z_K s₀ ≤ analyticOrderNatAt Z_M s₀ :=
    (hord s₀).2
  have hmul_le :
      Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) *
        analyticOrderNatAt f s₀ ≤ 1 := by
    omega
  nlinarith [hm_pos, hmul_le]

end SubfieldFixedSpaceZeroMultiplicity

end

end TruthMines.SplitPlaceGramAndArtinCofactor
