import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Isomorphisms
import TruthMines.BuchsbaumEisenbudHorrocks.UniformizerTransferAndBockstein

/-!
# All-Dimension Symplectic-Koszul Mod-Two Ceiling for the Mixed-Characteristic Total Rank Conjecture

After Walker (*Ann. of Math.* 186 (2017)) and VandeBogert–Walker (*Duke Math. J.* 174 (2025)),
mixed characteristic `(0, 2)` is the sole remaining open case of Avramov's Total Rank Conjecture
`∑_{i=0}^c βᵢ^R(M) ≥ 2^c`. In Corollary 1.10 / Corollary 4.3, VandeBogert and Walker prove the
best known universal mixed-characteristic `(0, 2)` lower bound `∑_{i=0}^c βᵢ^R(M) ≥ 2^(c - 1)` by
reducing a minimal `R`-free resolution `P` modulo `2` to `G = P / 2P` over `S = R / 2R`
(`dim S = c - 1`) and applying their characteristic-two Total Rank theorem (`≥ 2^(dim S)`) for
free complexes concentrated in `[0, dim S + 1]` with nonzero finite-length homology.

By `modUniformizer_acyclic_above_degree_one` and `modUniformizer_firstHomology_equiv_torsion`
(proved in `UniformizerTransferAndBockstein.lean`), any such mod-`2` reduction `G = P / 2P` of a
finite-length module `M` is minimal, concentrated in `[0, c]`, exact in all degrees `≥ 2`, and has
finite-length homology `H₀(G) ≅ M / 2M` and `H₁(G) ≅ M[2]` (for instance `H₀(G) ≅ k` and
`H₁(G) ≅ k` when `M = R / (4, x₁, ..., x_{c-1})`).

This module proves that **no purely characteristic-two bound** on minimal free complexes over
`S = k[x₁, ..., x_{c-1}]` (`char(k) = 2`) with this exact mod-`2` Bockstein homology profile
(`H₀ ≅ k`, `H₁ ≅ k`, `H_{≥ 2} = 0`, concentrated in `[0, c]`) can reach `2^c`, nor even exceed
`(1/2 + 2^{-⌈c/2⌉}) 2^c`:

1. **Symplectic-Koszul Strong Deformation Retract (`symplecticKoszulEvenComplex`)**: for every
   `r ≥ 1` (`d = 2r`, `c = 2r + 1 ≥ 3`) and field `k` of characteristic `2`, contracting the
   `2r`-variable Koszul complex along the degree-`(-2)` symplectic form
   `ω = ∑_{j=1}^r e_{2j-1}^* ∧ e_{2j}^*` yields a lower-triangular extension `E` whose single-step
   splitting homotopy `h(a, b) = (σ(π_V(b)), 0)` satisfies `h² = 0`, `h D h = h`, and the
   characteristic-two cancellation identity `β(v) + β(σ(β(v))) = 0` for all `v ∈ V`. Passing to
   the Schur-complement retract produces an explicit strictly minimal free complex over
   `k[x₁, ..., x_{2r}]` concentrated in `[0, 2r + 1]` with `H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`,
   and exact total Betti rank `2^(2r) + 2^r < 2^(2r + 1)`.
2. **Codimension-Three Sharpness (`codimThreeModTwoCeiling_totalRank_eq_six`)**: at `r = 1`
   (`c = 3`), the Symplectic-Koszul retract over `k[x₁, x₂]` (`char(k) = 2`) has Betti vector
   `(1, 2, 2, 1)` and total rank `6 < 8 = 2^3`, demonstrating that the UFD lower bound `≥ 8`
   proved in `codimThreeGorenstein_totalRank_ge_eight` genuinely requires mixed-characteristic /
   `2`-adic liftability beyond `P / 2P`.
3. **Odd-Dimension Cone Extension & Unified All-Codimension Ceiling
   (`symplecticKoszulModTwoComplex`, `modTwoBocksteinCeiling_all_codim`)**: extending by a scalar
   mapping cone along a fresh variable `x_{2r+1}` preserves strict minimality and the exact
   mod-`2` Bockstein homology profile (`H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`) while doubling total
   rank to `2^(2r + 1) + 2^(r + 1) < 2^(2r + 2)`. Thus for **every** codimension `c ≥ 3` (even or
   odd), the minimal characteristic-two total rank with exact Bockstein homology profile is at most
   `2^(c - 1) + 2^(c / 2) < 2^c`, proving that VandeBogert–Walker Corollary 1.10's `2^(c - 1)`
   bound is asymptotically tight up to the vanishing relative term `2^{-⌈c/2⌉} → 0`.
-/

set_option autoImplicit false

namespace TruthMines.BuchsbaumEisenbudHorrocks

open scoped BigOperators

section CharTwoLinearHelpers

variable {A : Type*} [CommRing A]

private lemma charTwo_add_self (hchar : (2 : A) = 0) (a : A) : a + a = 0 := by
  calc
    a + a = (2 : A) * a := by ring
    _ = 0 * a := by rw [hchar]
    _ = 0 := zero_mul a

private lemma charTwo_neg_eq_self (hchar : (2 : A) = 0) (a : A) : -a = a := by
  rw [neg_eq_iff_add_eq_zero]
  exact charTwo_add_self hchar a

private lemma charTwo_sub_eq_add (hchar : (2 : A) = 0) (a b : A) : a - b = a + b := by
  rw [sub_eq_add_neg, charTwo_neg_eq_self hchar]

/-- In characteristic `2`, any symmetric double sum over `Fin n` with vanishing diagonal is zero. -/
private lemma sum_fin_symm_eq_zero {n : ℕ} (hchar : (2 : A) = 0) (f : Fin n → Fin n → A)
    (hdiag : ∀ i : Fin n, f i i = 0)
    (hsymm : ∀ i j : Fin n, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let upper : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hdisj_ul : Disjoint upper lower := by
    rw [Finset.disjoint_filter]
    intro p _ hlt hgt
    exact lt_asymm hlt hgt
  have hdisj_ud : Disjoint (upper ∪ lower) diag := by
    rw [Finset.disjoint_left]
    intro p hp hd
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, upper, lower,
      diag] at hp hd
    rcases hp with hlt | hgt
    · exact ne_of_lt hlt hd
    · exact ne_of_gt hgt hd
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = (upper ∪ lower) ∪ diag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      upper, lower, diag]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  rw [huniv, Finset.sum_union hdisj_ud, Finset.sum_union hdisj_ul]
  have hdiag_sum : ∑ p ∈ diag, f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, diag] at hp
    rw [hp, hdiag]
  have hswap : ∑ p ∈ lower, f p.1 p.2 = ∑ p ∈ upper, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lower, upper] at hp ⊢
      exact hp
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨a, b⟩ hab
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hab ⊢
      exact hab
    · intro p _
      exact hsymm p.1 p.2
  rw [hdiag_sum, add_zero, hswap]
  exact charTwo_add_self hchar _

end CharTwoLinearHelpers

/-! ### Finite-Index Free Complexes and Strong Deformation Retracts -/

/-- A non-negatively graded complex of finite product `A`-modules `Idx i → A`, convertible to
`BoundedFreeComplex A` via `Fintype.equivFin`. Working directly over combinatorial index types
avoids index-encoding boilerplate during homotopy and retract proofs. -/
private structure IndexedFreeComplex (A : Type*) [CommRing A] where
  Idx : ℕ → Type
  instFintype : ∀ i : ℕ, Fintype (Idx i)
  instDecEq : ∀ i : ℕ, DecidableEq (Idx i)
  diff : ∀ i : ℕ, (Idx (i + 1) → A) →ₗ[A] (Idx i → A)
  diff_comp_diff : ∀ i : ℕ, (diff i).comp (diff (i + 1)) = 0

attribute [instance] IndexedFreeComplex.instFintype IndexedFreeComplex.instDecEq

namespace IndexedFreeComplex

section GeneralRing

variable {A : Type*} [CommRing A]

private lemma diff_apply_diff_eq_zero (C : IndexedFreeComplex A) (i : ℕ)
    (v : C.Idx (i + 2) → A) :
    C.diff i (C.diff (i + 1) v) = 0 := by
  have h := LinearMap.congr_fun (C.diff_comp_diff i) v
  simpa using h

private lemma range_le_ker (C : IndexedFreeComplex A) (i : ℕ) :
    LinearMap.range (C.diff (i + 1)) ≤ LinearMap.ker (C.diff i) := by
  rintro _ ⟨v, rfl⟩
  exact C.diff_apply_diff_eq_zero i v

private abbrev zerothHomology (C : IndexedFreeComplex A) :=
  (C.Idx 0 → A) ⧸ LinearMap.range (C.diff 0)

private def posBoundaries (C : IndexedFreeComplex A) (i : ℕ) :
    Submodule A (LinearMap.ker (C.diff i)) :=
  LinearMap.range ((C.diff (i + 1)).codRestrict (LinearMap.ker (C.diff i)) (fun v =>
    C.range_le_ker i (LinearMap.mem_range_self (C.diff (i + 1)) v)))

private abbrev posHomology (C : IndexedFreeComplex A) (i : ℕ) :=
  LinearMap.ker (C.diff i) ⧸ C.posBoundaries i

/-- Coordinate equivalence `(C.Idx i → A) ≃ₗ[A] (Fin (Fintype.card (C.Idx i)) → A)`. -/
private noncomputable def coordEquiv (C : IndexedFreeComplex A) (i : ℕ) :
    (C.Idx i → A) ≃ₗ[A] (Fin (Fintype.card (C.Idx i)) → A) :=
  LinearEquiv.piCongrLeft A (fun _ => A) (Fintype.equivFin (C.Idx i))

@[simp]
private lemma coordEquiv_apply (C : IndexedFreeComplex A) (i : ℕ)
    (v : C.Idx i → A) (k : Fin (Fintype.card (C.Idx i))) :
    C.coordEquiv i v k = v ((Fintype.equivFin (C.Idx i)).symm k) := by
  simp [coordEquiv, LinearEquiv.piCongrLeft]

@[simp]
private lemma coordEquiv_symm_apply (C : IndexedFreeComplex A) (i : ℕ)
    (w : Fin (Fintype.card (C.Idx i)) → A) (idx : C.Idx i) :
    (C.coordEquiv i).symm w idx = w (Fintype.equivFin (C.Idx i) idx) := by
  simp [coordEquiv, LinearEquiv.piCongrLeft]

/-- Conversion of an `IndexedFreeComplex A` to a standard `BoundedFreeComplex A`. -/
private noncomputable def toBoundedFreeComplex (C : IndexedFreeComplex A) :
    BoundedFreeComplex A where
  rank i := Fintype.card (C.Idx i)
  diff i := (C.coordEquiv i).toLinearMap.comp ((C.diff i).comp (C.coordEquiv (i + 1)).symm.toLinearMap)
  diff_comp_diff i := by
    apply LinearMap.ext; intro v; funext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.zero_apply]
    have hmid : (C.coordEquiv (i + 1)).symm (C.coordEquiv (i + 1)
        (C.diff (i + 1) ((C.coordEquiv (i + 2)).symm v))) =
        C.diff (i + 1) ((C.coordEquiv (i + 2)).symm v) :=
      (C.coordEquiv (i + 1)).symm_apply_apply _
    rw [hmid, C.diff_apply_diff_eq_zero, map_zero, Pi.zero_apply]

@[simp]
private lemma toBoundedFreeComplex_rank (C : IndexedFreeComplex A) (i : ℕ) :
    C.toBoundedFreeComplex.rank i = Fintype.card (C.Idx i) := rfl

private lemma toBoundedFreeComplex_supportedUpTo {len : ℕ} (C : IndexedFreeComplex A)
    (hempty : ∀ i : ℕ, len < i → IsEmpty (C.Idx i)) :
    C.toBoundedFreeComplex.SupportedUpTo len := by
  intro i hi
  exact @Fintype.card_eq_zero _ _ (hempty i hi)

private lemma toBoundedFreeComplex_isMinimal {m : Ideal A} (C : IndexedFreeComplex A)
    (hmin : ∀ (i : ℕ) (v : C.Idx (i + 1) → A) (idx : C.Idx i), C.diff i v idx ∈ m) :
    C.toBoundedFreeComplex.IsMinimal m := by
  dsimp [BoundedFreeComplex.IsMinimal, toBoundedFreeComplex]
  intro i w k
  rw [coordEquiv_apply]
  exact hmin i _ _

private lemma toBoundedFreeComplex_exact_at (C : IndexedFreeComplex A) (i : ℕ)
    (hex : LinearMap.ker (C.diff i) = LinearMap.range (C.diff (i + 1))) :
    LinearMap.ker (C.toBoundedFreeComplex.diff i) =
      LinearMap.range (C.toBoundedFreeComplex.diff (i + 1)) := by
  apply le_antisymm _ (C.toBoundedFreeComplex.range_le_ker i)
  intro w hw
  have hw0 : C.toBoundedFreeComplex.diff i w = 0 := LinearMap.mem_ker.mp hw
  change C.coordEquiv i (C.diff i ((C.coordEquiv (i + 1)).symm w)) = 0 at hw0
  have hker : (C.coordEquiv (i + 1)).symm w ∈ LinearMap.ker (C.diff i) :=
    LinearMap.mem_ker.mpr ((C.coordEquiv i).map_eq_zero_iff.mp hw0)
  rw [hex] at hker
  rcases hker with ⟨z, hz⟩
  refine LinearMap.mem_range.mpr ⟨C.coordEquiv (i + 2) z, ?_⟩
  change C.coordEquiv (i + 1) (C.diff (i + 1) ((C.coordEquiv (i + 2)).symm (C.coordEquiv (i + 2) z))) = w
  rw [(C.coordEquiv (i + 2)).symm_apply_apply, hz]
  exact (C.coordEquiv (i + 1)).apply_symm_apply w

/-- A chain map pair `(proj, incl)` with `proj ∘ incl = id` and `incl ∘ proj` chain-homotopic to
`id` on `C` transfers homology isomorphically in all degrees. -/
private structure StrongDeformationRetract (C G : IndexedFreeComplex A) where
  proj : ∀ i : ℕ, (C.Idx i → A) →ₗ[A] (G.Idx i → A)
  incl : ∀ i : ℕ, (G.Idx i → A) →ₗ[A] (C.Idx i → A)
  homotopy : ∀ i : ℕ, (C.Idx i → A) →ₗ[A] (C.Idx (i + 1) → A)
  proj_comp_incl : ∀ i : ℕ, (proj i).comp (incl i) = LinearMap.id
  proj_comm_diff : ∀ i : ℕ, (proj i).comp (C.diff i) = (G.diff i).comp (proj (i + 1))
  incl_comm_diff : ∀ i : ℕ, (C.diff i).comp (incl (i + 1)) = (incl i).comp (G.diff i)
  homotopy_zero : ∀ x : C.Idx 0 → A,
    incl 0 (proj 0 x) - x ∈ LinearMap.range (C.diff 0)
  homotopy_pos : ∀ (i : ℕ) (x : C.Idx (i + 1) → A),
    C.diff i x = 0 → incl (i + 1) (proj (i + 1) x) - x ∈ LinearMap.range (C.diff (i + 1))

private noncomputable def chainIsoToBounded (C : IndexedFreeComplex A) :
    C.zerothHomology ≃ₗ[A] C.toBoundedFreeComplex.zerothHomology := by
  dsimp [BoundedFreeComplex.zerothHomology, toBoundedFreeComplex]
  refine Submodule.Quotient.equiv (LinearMap.range (C.diff 0))
    (LinearMap.range ((C.coordEquiv 0).toLinearMap.comp
      ((C.diff 0).comp (C.coordEquiv 1).symm.toLinearMap))) (C.coordEquiv 0) ?_
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨C.coordEquiv 1 v, ?_⟩
    change C.coordEquiv 0 (C.diff 0 ((C.coordEquiv 1).symm (C.coordEquiv 1 v))) =
      C.coordEquiv 0 (C.diff 0 v)
    rw [(C.coordEquiv 1).symm_apply_apply]
  · rintro ⟨u, rfl⟩
    refine ⟨C.diff 0 ((C.coordEquiv 1).symm u), ⟨(C.coordEquiv 1).symm u, rfl⟩, rfl⟩

private noncomputable def posHomologyIsoToBounded (C : IndexedFreeComplex A) (i : ℕ) :
    C.posHomology i ≃ₗ[A] C.toBoundedFreeComplex.posHomology i := by
  dsimp [BoundedFreeComplex.posHomology, BoundedFreeComplex.posBoundaries, toBoundedFreeComplex]
  let dB : (Fin (Fintype.card (C.Idx (i + 1))) → A) →ₗ[A] (Fin (Fintype.card (C.Idx i)) → A) :=
    (C.coordEquiv i).toLinearMap.comp ((C.diff i).comp (C.coordEquiv (i + 1)).symm.toLinearMap)
  let dB_next :
      (Fin (Fintype.card (C.Idx (i + 2))) → A) →ₗ[A] (Fin (Fintype.card (C.Idx (i + 1))) → A) :=
    (C.coordEquiv (i + 1)).toLinearMap.comp
      ((C.diff (i + 1)).comp (C.coordEquiv (i + 2)).symm.toLinearMap)
  have hker_fwd : ∀ x ∈ LinearMap.ker (C.diff i),
      C.coordEquiv (i + 1) x ∈ LinearMap.ker dB := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change C.coordEquiv i (C.diff i ((C.coordEquiv (i + 1)).symm (C.coordEquiv (i + 1) x))) = 0
    rw [(C.coordEquiv (i + 1)).symm_apply_apply, hx, map_zero]
  have hker_bwd : ∀ y ∈ LinearMap.ker dB,
      (C.coordEquiv (i + 1)).symm y ∈ LinearMap.ker (C.diff i) := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    change C.coordEquiv i (C.diff i ((C.coordEquiv (i + 1)).symm y)) = 0 at hy
    exact (C.coordEquiv i).map_eq_zero_iff.mp hy
  let eKer : LinearMap.ker (C.diff i) ≃ₗ[A] LinearMap.ker dB :=
    { toFun := fun x => ⟨C.coordEquiv (i + 1) x.1, hker_fwd x.1 x.2⟩
      invFun := fun y => ⟨(C.coordEquiv (i + 1)).symm y.1, hker_bwd y.1 y.2⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add (C.coordEquiv (i + 1)) x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact LinearEquiv.map_smul (C.coordEquiv (i + 1)) c x.1
      left_inv := fun x => by apply Subtype.ext; exact (C.coordEquiv (i + 1)).symm_apply_apply x.1
      right_inv := fun y => by apply Subtype.ext; exact (C.coordEquiv (i + 1)).apply_symm_apply y.1 }
  refine Submodule.Quotient.equiv (C.posBoundaries i) _ eKer ?_
  ext y
  simp only [Submodule.mem_map, posBoundaries, LinearMap.mem_range]
  constructor
  · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
    refine ⟨C.coordEquiv (i + 2) v, ?_⟩
    apply Subtype.ext
    change C.coordEquiv (i + 1)
      (C.diff (i + 1) ((C.coordEquiv (i + 2)).symm (C.coordEquiv (i + 2) v))) =
      C.coordEquiv (i + 1) (C.diff (i + 1) v)
    rw [(C.coordEquiv (i + 2)).symm_apply_apply]
  · rintro ⟨u, rfl⟩
    refine ⟨⟨C.diff (i + 1) ((C.coordEquiv (i + 2)).symm u),
        C.range_le_ker i ⟨_, rfl⟩⟩, ⟨(C.coordEquiv (i + 2)).symm u, rfl⟩, ?_⟩
    apply Subtype.ext
    rfl

namespace StrongDeformationRetract

private noncomputable def zerothHomologyEquiv {C G : IndexedFreeComplex A}
    (sdr : StrongDeformationRetract C G) :
    C.zerothHomology ≃ₗ[A] G.zerothHomology := by
  have hp_rng : LinearMap.range (C.diff 0) ≤
      Submodule.comap (sdr.proj 0) (LinearMap.range (G.diff 0)) := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_comap]
    have hc := LinearMap.congr_fun (sdr.proj_comm_diff 0) v
    exact ⟨sdr.proj 1 v, hc.symm⟩
  have hi_rng : LinearMap.range (G.diff 0) ≤
      Submodule.comap (sdr.incl 0) (LinearMap.range (C.diff 0)) := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_comap]
    have hc := LinearMap.congr_fun (sdr.incl_comm_diff 0) w
    exact ⟨sdr.incl 1 w, hc⟩
  let f : C.zerothHomology →ₗ[A] G.zerothHomology :=
    Submodule.mapQ _ _ (sdr.proj 0) hp_rng
  let g : G.zerothHomology →ₗ[A] C.zerothHomology :=
    Submodule.mapQ _ _ (sdr.incl 0) hi_rng
  exact
    { f with
      invFun := g
      left_inv := by
        intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨x, rfl⟩
        change Submodule.Quotient.mk (sdr.incl 0 (sdr.proj 0 x)) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        exact sdr.homotopy_zero x
      right_inv := by
        intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨y, rfl⟩
        change Submodule.Quotient.mk (sdr.proj 0 (sdr.incl 0 y)) = Submodule.Quotient.mk y
        have hc := LinearMap.congr_fun (sdr.proj_comp_incl 0) y
        simpa using congr_arg Submodule.Quotient.mk hc }

private noncomputable def posHomologyEquiv {C G : IndexedFreeComplex A}
    (sdr : StrongDeformationRetract C G) (i : ℕ) :
    C.posHomology i ≃ₗ[A] G.posHomology i := by
  have hp_ker : ∀ x ∈ LinearMap.ker (C.diff i),
      sdr.proj (i + 1) x ∈ LinearMap.ker (G.diff i) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hc := LinearMap.congr_fun (sdr.proj_comm_diff i) x
    dsimp at hc
    rw [← hc, hx, map_zero]
  have hi_ker : ∀ y ∈ LinearMap.ker (G.diff i),
      sdr.incl (i + 1) y ∈ LinearMap.ker (C.diff i) := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    have hc := LinearMap.congr_fun (sdr.incl_comm_diff i) y
    dsimp at hc
    rw [hc, hy, map_zero]
  let pKer : LinearMap.ker (C.diff i) →ₗ[A] LinearMap.ker (G.diff i) :=
    (sdr.proj (i + 1)).restrict hp_ker
  let iKer : LinearMap.ker (G.diff i) →ₗ[A] LinearMap.ker (C.diff i) :=
    (sdr.incl (i + 1)).restrict hi_ker
  have hp_bnd : C.posBoundaries i ≤ Submodule.comap pKer (G.posBoundaries i) := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨sdr.proj (i + 2) v, ?_⟩
    apply Subtype.ext
    have hc := LinearMap.congr_fun (sdr.proj_comm_diff (i + 1)) v
    exact hc.symm
  have hi_bnd : G.posBoundaries i ≤ Submodule.comap iKer (C.posBoundaries i) := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨sdr.incl (i + 2) w, ?_⟩
    apply Subtype.ext
    have hc := LinearMap.congr_fun (sdr.incl_comm_diff (i + 1)) w
    exact hc
  let f : C.posHomology i →ₗ[A] G.posHomology i :=
    Submodule.mapQ _ _ pKer hp_bnd
  let g : G.posHomology i →ₗ[A] C.posHomology i :=
    Submodule.mapQ _ _ iKer hi_bnd
  exact
    { f with
      invFun := g
      left_inv := by
        intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨x, rfl⟩
        change Submodule.Quotient.mk (iKer (pKer x)) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        rcases sdr.homotopy_pos i x.1 x.2 with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply Subtype.ext
        exact hz
      right_inv := by
        intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨y, rfl⟩
        change Submodule.Quotient.mk (pKer (iKer y)) = Submodule.Quotient.mk y
        congr 1
        apply Subtype.ext
        exact LinearMap.congr_fun (sdr.proj_comp_incl (i + 1)) y.1 }

private lemma exact_transfer {C G : IndexedFreeComplex A}
    (sdr : StrongDeformationRetract C G) (i : ℕ)
    (hex : LinearMap.ker (C.diff i) = LinearMap.range (C.diff (i + 1))) :
    LinearMap.ker (G.diff i) = LinearMap.range (G.diff (i + 1)) := by
  apply le_antisymm _ (G.range_le_ker i)
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have hker : sdr.incl (i + 1) y ∈ LinearMap.ker (C.diff i) := by
    rw [LinearMap.mem_ker]
    have hc := LinearMap.congr_fun (sdr.incl_comm_diff i) y
    dsimp at hc
    rw [hc, hy, map_zero]
  rw [hex] at hker
  rcases hker with ⟨z, hz⟩
  refine ⟨sdr.proj (i + 2) z, ?_⟩
  have hc := LinearMap.congr_fun (sdr.proj_comm_diff (i + 1)) z
  dsimp at hc
  rw [← hc, hz]
  exact LinearMap.congr_fun (sdr.proj_comp_incl (i + 1)) y

end StrongDeformationRetract

end GeneralRing

end IndexedFreeComplex

/-! ### Characteristic-Two Boolean-Cube Koszul Complex and Regular-Sequence Exactness -/

/-- Boolean state space `{0, 1}^m` indexing the exterior basis of the `m`-variable Koszul complex. -/
private abbrev BState (m : ℕ) : Type := Fin m → Bool

/-- Hamming weight `∑ᵢ [sᵢ = true]` of a Boolean state `s : BState m`, equal to its exterior
homological degree. -/
private def bweight {m : ℕ} (s : BState m) : ℕ :=
  ∑ i : Fin m, if s i = true then 1 else 0

private lemma bweight_le {m : ℕ} (s : BState m) : bweight s ≤ m := by
  calc
    bweight s ≤ ∑ _ : Fin m, 1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> omega
    _ = m := by simp

private lemma bweight_eq_zero_iff {m : ℕ} (s : BState m) :
    bweight s = 0 ↔ s = fun _ => false := by
  unfold bweight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    cases hsi : s i
    · rfl
    · simp [hsi] at hi
  · rintro rfl i _
    simp

private lemma bweight_init_add_last {m : ℕ} (s : BState (m + 1)) :
    bweight s = bweight (Fin.init s) + (if s (Fin.last m) = true then 1 else 0) := by
  unfold bweight
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma bweight_snoc {m : ℕ} (s₀ : BState m) (b : Bool) :
    bweight (Fin.snoc s₀ b : BState (m + 1)) =
      bweight s₀ + (if b = true then 1 else 0) := by
  rw [bweight_init_add_last, Fin.init_snoc, Fin.snoc_last]

/-- Toggle bit `i` of a Boolean state `s`. -/
private def flipBit {m : ℕ} (i : Fin m) (s : BState m) : BState m :=
  Function.update s i (!s i)

@[simp]
private lemma flipBit_same {m : ℕ} (i : Fin m) (s : BState m) :
    flipBit i s i = !s i := by
  simp [flipBit]

private lemma flipBit_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) (s : BState m) :
    flipBit i s j = s j := by
  simp [flipBit, h]

private lemma flipBit_involutive {m : ℕ} (i : Fin m) (s : BState m) :
    flipBit i (flipBit i s) = s := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

private lemma flipBit_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (s : BState m) :
    flipBit i (flipBit j s) = flipBit j (flipBit i s) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [flipBit, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [flipBit, hki]
    · simp [flipBit, hki, hkj]

private lemma bweight_flipBit_of_false {m : ℕ} {i : Fin m} {s : BState m} (h : s i = false) :
    bweight (flipBit i s) = bweight s + 1 := by
  unfold bweight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if flipBit i s j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if s j = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [flipBit_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, flipBit_same, h]
  simp
  omega

private lemma bweight_flipBit_of_true {m : ℕ} {i : Fin m} {s : BState m} (h : s i = true) :
    bweight s = bweight (flipBit i s) + 1 := by
  have hfalse : flipBit i s i = false := by simp [h]
  have hstep := bweight_flipBit_of_false hfalse
  rw [flipBit_involutive] at hstep
  exact hstep

private lemma flipBit_snoc_castSucc {m : ℕ} (i : Fin m) (s₀ : BState m) (b : Bool) :
    flipBit (Fin.castSucc i) (Fin.snoc s₀ b : BState (m + 1)) =
      Fin.snoc (flipBit i s₀) b := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [flipBit_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last, Fin.snoc_last]
  · by_cases hji : j = i
    · subst hji
      simp [flipBit, Fin.snoc_castSucc]
    · have hne : Fin.castSucc j ≠ Fin.castSucc i := fun hc => hji (Fin.castSucc_inj.mp hc)
      rw [flipBit_of_ne hne, Fin.snoc_castSucc, Fin.snoc_castSucc, flipBit_of_ne hji]

private lemma flipBit_snoc_last {m : ℕ} (s₀ : BState m) (b : Bool) :
    flipBit (Fin.last m) (Fin.snoc s₀ b : BState (m + 1)) =
      Fin.snoc s₀ (!b) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [flipBit, Fin.snoc_last]
  · rw [flipBit_of_ne (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Degree-`q` basis index set of the `m`-variable Boolean Koszul complex. -/
private abbrev KIdx (m q : ℕ) : Type := { s : BState m // bweight s = q }

private lemma kIdx_isEmpty_of_gt {m q : ℕ} (hq : m < q) : IsEmpty (KIdx m q) :=
  ⟨fun ⟨s, hs⟩ => Nat.not_lt.mpr (bweight_le s) (hs ▸ hq)⟩

section KoszulOverCharTwoRing

variable {A : Type*} [CommRing A]

/-- Characteristic-two Koszul differential `d_K : K_{q+1} → K_q` for parameters `x : Fin m → A`:
`(koszulDiff x q v) t = ∑_{i : tᵢ = false} xᵢ · v(flipBit i t)`. -/
private def koszulDiff {m : ℕ} (x : Fin m → A) (q : ℕ) :
    (KIdx m (q + 1) → A) →ₗ[A] (KIdx m q → A) where
  toFun v t :=
    ∑ i : Fin m,
      if h : t.1 i = false then
        x i * v ⟨flipBit i t.1, by rw [bweight_flipBit_of_false h, t.2]⟩
      else 0
  map_add' u v := by
    funext t
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c v := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private lemma koszulDiff_comp_koszulDiff {m : ℕ} (hchar : (2 : A) = 0)
    (x : Fin m → A) (q : ℕ) :
    (koszulDiff x q).comp (koszulDiff x (q + 1)) = 0 := by
  apply LinearMap.ext; intro v; funext t
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, koszulDiff,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hexpand :
      (∑ i : Fin m,
        if hi : t.1 i = false then
          x i * ∑ j : Fin m,
            if hj : (flipBit i t.1) j = false then
              x j * v ⟨flipBit j (flipBit i t.1), by
                rw [bweight_flipBit_of_false hj, bweight_flipBit_of_false hi, t.2]⟩
            else 0
        else 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        if hi : t.1 i = false then
          if hj : (flipBit i t.1) j = false then
            x i * (x j * v ⟨flipBit j (flipBit i t.1), by
              rw [bweight_flipBit_of_false hj, bweight_flipBit_of_false hi, t.2]⟩)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : t.1 i = false
    · simp only [dite_eq_left hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (flipBit i t.1) j = false
      · rw [dite_eq_left hj, dite_eq_left hj]
      · simp [dite_eq_right hj]
    · simp [dite_eq_right hi]
  rw [hexpand]
  refine sum_fin_symm_eq_zero hchar _ ?_ ?_
  · intro i
    by_cases hi : t.1 i = false
    · have hji : ¬ (flipBit i t.1) i = false := by simp [hi]
      rw [dite_eq_left hi, dite_eq_right hji]
    · simp [dite_eq_right hi]
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have h_ij : (flipBit i t.1) j = t.1 j := flipBit_of_ne hji t.1
      have h_ji : (flipBit j t.1) i = t.1 i := flipBit_of_ne hij t.1
      by_cases hi : t.1 i = false
      · by_cases hj : t.1 j = false
        · have hi' : (flipBit j t.1) i = false := h_ji.trans hi
          have hj' : (flipBit i t.1) j = false := h_ij.trans hj
          simp only [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi', dite_eq_left hj']
          have hst : (⟨flipBit j (flipBit i t.1), by
              rw [bweight_flipBit_of_false hj', bweight_flipBit_of_false hi, t.2]⟩ :
              KIdx m (q + 2)) =
            ⟨flipBit i (flipBit j t.1), by
              rw [bweight_flipBit_of_false hi', bweight_flipBit_of_false hj, t.2]⟩ := by
            apply Subtype.ext
            exact flipBit_comm hji t.1
          rw [hst, mul_left_comm]
        · have hj' : ¬ (flipBit i t.1) j = false := by rwa [h_ij]
          simp [dite_eq_left hi, dite_eq_right hj, dite_eq_right hj']
      · have hi' : ¬ (flipBit j t.1) i = false := by rwa [h_ji]
        by_cases hj : t.1 j = false
        · simp [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi']
        · rw [dite_eq_right hi, dite_eq_right hj]

/-- Every differential entry of `koszulDiff x q` lies in `m` whenever all parameters `x i ∈ m`. -/
private lemma koszulDiff_mem_ideal {m : ℕ} {I : Ideal A} {x : Fin m → A}
    (hx : ∀ i : Fin m, x i ∈ I) (q : ℕ) (v : KIdx m (q + 1) → A) (t : KIdx m q) :
    koszulDiff x q v t ∈ I := by
  change ∑ i : Fin m, _ ∈ I
  refine Submodule.sum_mem I fun i _ => ?_
  by_cases hi : t.1 i = false
  · simp only [dite_eq_left hi]
    exact Ideal.mul_mem_right _ I (hx i)
  · simp [dite_eq_right hi]

/-- The unique degree-`0` Boolean state `fun _ => false`. -/
private def zeroKIdx (m : ℕ) : KIdx m 0 :=
  ⟨fun _ => false, (bweight_eq_zero_iff _).mpr rfl⟩

private lemma kIdx_zero_eq (m : ℕ) (t : KIdx m 0) : t = zeroKIdx m := by
  apply Subtype.ext
  exact (bweight_eq_zero_iff t.1).mp t.2

/-- Identification `(KIdx m 0 → A) ≃ₗ[A] A` evaluating at `zeroKIdx m`. -/
private def kIdxZeroEquiv (m : ℕ) : (KIdx m 0 → A) ≃ₗ[A] A where
  toFun v := v (zeroKIdx m)
  invFun a _ := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext t
    rw [kIdx_zero_eq m t]
  right_inv _ := rfl

/-- Regularity of a finite sequence `x : Fin m → A`: each `x j` is a nonzerodivisor modulo the
ideal generated by earlier elements `{x i | i < j}`. -/
private def IsRegularSeq {m : ℕ} (x : Fin m → A) : Prop :=
  ∀ (j : Fin m) (a : A),
    x j * a ∈ Ideal.span (Set.image x { i : Fin m | i.val < j.val }) →
      a ∈ Ideal.span (Set.image x { i : Fin m | i.val < j.val })

private lemma isRegularSeq_init {m : ℕ} {x : Fin (m + 1) → A} (hreg : IsRegularSeq x) :
    IsRegularSeq (x ∘ Fin.castSucc) := by
  intro j a ha
  have hset : Set.image (x ∘ Fin.castSucc) { i : Fin m | i.val < j.val } =
      Set.image x { i : Fin (m + 1) | i.val < (Fin.castSucc j).val } := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.castSucc i, hi, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hkm : k.val < m := lt_trans hk j.isLt
      refine ⟨⟨k.val, hkm⟩, hk, ?_⟩
      congr 1
  rw [hset] at ha ⊢
  exact hreg (Fin.castSucc j) a ha

private lemma isRegularSeq_last {m : ℕ} {x : Fin (m + 1) → A} (hreg : IsRegularSeq x) (a : A)
    (ha : x (Fin.last m) * a ∈ Ideal.span (Set.range (x ∘ Fin.castSucc))) :
    a ∈ Ideal.span (Set.range (x ∘ Fin.castSucc)) := by
  have hset : Set.range (x ∘ Fin.castSucc) =
      Set.image x { i : Fin (m + 1) | i.val < (Fin.last m).val } := by
    ext r
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq, Fin.val_last]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castSucc i, i.isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k.val, hk⟩, by congr 1⟩
  rw [hset] at ha ⊢
  exact hreg (Fin.last m) a ha

private def leftK {m q : ℕ} (v : KIdx (m + 1) q → A) : KIdx m q → A :=
  fun s₀ => v ⟨Fin.snoc s₀ false, by simp [bweight_snoc, s₀.2]⟩

private def rightK {m q : ℕ} (v : KIdx (m + 1) (q + 1) → A) : KIdx m q → A :=
  fun s₀ => v ⟨Fin.snoc s₀ true, by simp [bweight_snoc, s₀.2]⟩

private lemma bweight_init_of_last_false {m q : ℕ} {s : BState (m + 1)}
    (hw : bweight s = q) (hf : s (Fin.last m) = false) :
    bweight (Fin.init s) = q := by
  have h := bweight_init_add_last s
  simp [hf] at h
  omega

private lemma bweight_init_of_last_true {m q : ℕ} {s : BState (m + 1)}
    (hw : bweight s = q + 1) (ht : ¬ s (Fin.last m) = false) :
    bweight (Fin.init s) = q := by
  have htrue : s (Fin.last m) = true := by
    cases h : s (Fin.last m)
    · exact False.elim (ht h)
    · rfl
  have h := bweight_init_add_last s
  simp [htrue] at h
  omega

private def joinK {m q : ℕ} (vL : KIdx m (q + 1) → A) (vR : KIdx m q → A) :
    KIdx (m + 1) (q + 1) → A :=
  fun s =>
    if hf : s.1 (Fin.last m) = false then
      vL ⟨Fin.init s.1, bweight_init_of_last_false s.2 hf⟩
    else
      vR ⟨Fin.init s.1, bweight_init_of_last_true s.2 hf⟩

omit [CommRing A] in
@[simp]
private lemma leftK_joinK {m q : ℕ} (vL : KIdx m (q + 1) → A) (vR : KIdx m q → A) :
    leftK (joinK vL vR) = vL := by
  funext s₀
  simp [leftK, joinK, Fin.snoc_last, Fin.init_snoc]

omit [CommRing A] in
@[simp]
private lemma rightK_joinK {m q : ℕ} (vL : KIdx m (q + 1) → A) (vR : KIdx m q → A) :
    rightK (joinK vL vR) = vR := by
  funext s₀
  simp [rightK, joinK, Fin.snoc_last, Fin.init_snoc]

omit [CommRing A] in
private lemma joinK_leftK_rightK {m q : ℕ} (v : KIdx (m + 1) (q + 1) → A) :
    joinK (leftK v) (rightK v) = v := by
  funext ⟨s, hs⟩
  by_cases hf : s (Fin.last m) = false
  · simp only [joinK, dite_eq_left hf, leftK]
    congr 1
    apply Subtype.ext
    simpa [hf] using Fin.snoc_init_self s
  · have htrue : s (Fin.last m) = true := by
      cases h : s (Fin.last m)
      · exact False.elim (hf h)
      · rfl
    simp only [joinK, dite_eq_right hf, rightK]
    congr 1
    apply Subtype.ext
    simpa [htrue] using Fin.snoc_init_self s

private lemma koszulDiff_snoc_false {m q : ℕ} (x : Fin (m + 1) → A)
    (v : KIdx (m + 1) (q + 1) → A) (t₀ : KIdx m q) :
    koszulDiff x q v ⟨Fin.snoc t₀.1 false, by simp [bweight_snoc, t₀.2]⟩ =
      koszulDiff (x ∘ Fin.castSucc) q (leftK v) t₀ + x (Fin.last m) * rightK v t₀ := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hbit : (Fin.snoc t₀.1 false : BState (m + 1)) (Fin.castSucc i) = t₀.1 i :=
      Fin.snoc_castSucc _ _ _
    by_cases hi : t₀.1 i = false
    · have hi' : (Fin.snoc t₀.1 false : BState (m + 1)) (Fin.castSucc i) = false :=
        hbit.trans hi
      simp only [dite_eq_left hi, dite_eq_left hi', Function.comp_apply, leftK]
      congr 2
      apply Subtype.ext
      exact flipBit_snoc_castSucc i t₀.1 false
    · have hi' : ¬ (Fin.snoc t₀.1 false : BState (m + 1)) (Fin.castSucc i) = false := by
        rwa [hbit]
      rw [dite_eq_right hi, dite_eq_right hi']
  · have hlast : (Fin.snoc t₀.1 false : BState (m + 1)) (Fin.last m) = false :=
      Fin.snoc_last _ _
    simp only [dite_eq_left hlast, rightK]
    congr 2
    apply Subtype.ext
    exact flipBit_snoc_last t₀.1 false

private lemma koszulDiff_snoc_true {m q : ℕ} (x : Fin (m + 1) → A)
    (v : KIdx (m + 1) (q + 2) → A) (t₀ : KIdx m q) :
    koszulDiff x (q + 1) v ⟨Fin.snoc t₀.1 true, by simp [bweight_snoc, t₀.2]⟩ =
      koszulDiff (x ∘ Fin.castSucc) q (rightK v) t₀ := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.snoc t₀.1 true : BState (m + 1)) (Fin.last m) = false := by
    simp [Fin.snoc_last]
  rw [dite_eq_right hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbit : (Fin.snoc t₀.1 true : BState (m + 1)) (Fin.castSucc i) = t₀.1 i :=
    Fin.snoc_castSucc _ _ _
  by_cases hi : t₀.1 i = false
  · have hi' : (Fin.snoc t₀.1 true : BState (m + 1)) (Fin.castSucc i) = false :=
      hbit.trans hi
    simp only [dite_eq_left hi, dite_eq_left hi', Function.comp_apply, rightK]
    congr 2
    apply Subtype.ext
    exact flipBit_snoc_castSucc i t₀.1 true
  · have hi' : ¬ (Fin.snoc t₀.1 true : BState (m + 1)) (Fin.castSucc i) = false := by
      rwa [hbit]
    rw [dite_eq_right hi, dite_eq_right hi']

/-- Image of `koszulDiff x 0` under `kIdxZeroEquiv m` is precisely `Ideal.span (Set.range x)`. -/
private lemma koszulDiff_zero_range_eq_span :
    ∀ {m : ℕ} (x : Fin m → A) (a : A),
      (∃ v : KIdx m 1 → A, kIdxZeroEquiv m (koszulDiff x 0 v) = a) ↔
        a ∈ Ideal.span (Set.range x)
  | 0, x, a => by
      have hempty : Set.range x = ∅ := Set.eq_empty_of_forall_notMem (by rintro _ ⟨i, _⟩; exact Fin.elim0 i)
      rw [hempty, Ideal.span_empty, Submodule.mem_bot]
      constructor
      · rintro ⟨v, rfl⟩
        simp [kIdxZeroEquiv, koszulDiff]
      · rintro rfl
        exact ⟨0, by simp⟩
  | m + 1, x, a => by
      have hset : Set.range x =
          insert (x (Fin.last m)) (Set.range (x ∘ Fin.castSucc)) := by
        ext r
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨k, rfl⟩
          refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) k
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨Fin.last m, rfl⟩
          · exact ⟨Fin.castSucc i, rfl⟩
      have hzero_snoc : zeroKIdx (m + 1) =
          ⟨Fin.snoc (zeroKIdx m).1 false, by simp [bweight_snoc, (zeroKIdx m).2]⟩ := by
        apply Subtype.ext
        funext k
        refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [zeroKIdx]
      rw [hset, Ideal.span_insert, Submodule.mem_sup]
      constructor
      · rintro ⟨v, rfl⟩
        dsimp [kIdxZeroEquiv]
        rw [hzero_snoc, koszulDiff_snoc_false]
        refine ⟨x (Fin.last m) * rightK v (zeroKIdx m),
          Ideal.mem_span_singleton.mpr ⟨rightK v (zeroKIdx m), rfl⟩,
          koszulDiff (x ∘ Fin.castSucc) 0 (leftK v) (zeroKIdx m), ?_, ?_⟩
        · exact (koszulDiff_zero_range_eq_span (x ∘ Fin.castSucc) _).mp ⟨leftK v, rfl⟩
        · ring
      · rintro ⟨y, hy, z, hz, rfl⟩
        rw [Ideal.mem_span_singleton] at hy
        rcases hy with ⟨c, rfl⟩
        rcases (koszulDiff_zero_range_eq_span (x ∘ Fin.castSucc) z).mpr hz with ⟨vL, hvL⟩
        refine ⟨joinK vL (fun _ => c), ?_⟩
        change koszulDiff x 0 (joinK vL (fun _ => c)) (zeroKIdx (m + 1)) = _
        rw [hzero_snoc, koszulDiff_snoc_false, leftK_joinK, rightK_joinK]
        change kIdxZeroEquiv m (koszulDiff (x ∘ Fin.castSucc) 0 vL) + x (Fin.last m) * c =
          x (Fin.last m) * c + z
        rw [hvL]
        ring

/-- Characteristic-two Boolean Koszul acyclicity: for any regular sequence `x : Fin m → A`,
`koszulDiff x` is exact in all positive homological degrees `q + 1 ≥ 1`. -/
private theorem koszulDiff_exact_of_isRegularSeq (hchar : (2 : A) = 0) :
    ∀ {m : ℕ} {x : Fin m → A}, IsRegularSeq x →
      ∀ q : ℕ, LinearMap.ker (koszulDiff x q) = LinearMap.range (koszulDiff x (q + 1))
  | 0, x, _ => by
      intro q
      apply le_antisymm
      · intro v _
        have hEmp : IsEmpty (KIdx 0 (q + 1)) := kIdx_isEmpty_of_gt (Nat.zero_lt_succ q)
        refine ⟨0, ?_⟩
        funext t
        exact hEmp.elim t
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        exact LinearMap.congr_fun (koszulDiff_comp_koszulDiff hchar x q) w
  | m + 1, x, hreg => by
      intro q
      have ih := koszulDiff_exact_of_isRegularSeq hchar (isRegularSeq_init hreg)
      apply le_antisymm
      · intro w hw
        rw [LinearMap.mem_ker] at hw
        cases q with
        | zero =>
            have h0 := congr_fun hw
              ⟨Fin.snoc (zeroKIdx m).1 false, by simp [bweight_snoc, (zeroKIdx m).2]⟩
            simp only [Pi.zero_apply, koszulDiff_snoc_false] at h0
            have hmul_mem : x (Fin.last m) * rightK w (zeroKIdx m) ∈
                Ideal.span (Set.range (x ∘ Fin.castSucc)) := by
              refine (koszulDiff_zero_range_eq_span (x ∘ Fin.castSucc) _).mp ⟨leftK w, ?_⟩
              change koszulDiff (x ∘ Fin.castSucc) 0 (leftK w) (zeroKIdx m) = _
              calc
                koszulDiff (x ∘ Fin.castSucc) 0 (leftK w) (zeroKIdx m) =
                    (koszulDiff (x ∘ Fin.castSucc) 0 (leftK w) (zeroKIdx m) +
                      x (Fin.last m) * rightK w (zeroKIdx m)) +
                    x (Fin.last m) * rightK w (zeroKIdx m) := by
                  rw [add_assoc, charTwo_add_self hchar, add_zero]
                _ = 0 + x (Fin.last m) * rightK w (zeroKIdx m) := by rw [h0]
                _ = x (Fin.last m) * rightK w (zeroKIdx m) := zero_add _
            have hc_mem : rightK w (zeroKIdx m) ∈
                Ideal.span (Set.range (x ∘ Fin.castSucc)) :=
              isRegularSeq_last hreg _ hmul_mem
            rcases (koszulDiff_zero_range_eq_span (x ∘ Fin.castSucc) _).mpr hc_mem with ⟨y, hy⟩
            have hy_eq : koszulDiff (x ∘ Fin.castSucc) 0 y = rightK w := by
              funext t₀
              rw [kIdx_zero_eq m t₀]
              exact hy
            have hker : leftK w + x (Fin.last m) • y ∈
                LinearMap.ker (koszulDiff (x ∘ Fin.castSucc) 0) := by
              rw [LinearMap.mem_ker, map_add, LinearMap.map_smul, hy_eq]
              funext t₀
              rw [kIdx_zero_eq m t₀]
              simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
            rw [ih 0] at hker
            rcases hker with ⟨z, hz⟩
            refine ⟨joinK z y, ?_⟩
            funext ⟨s, hs⟩
            by_cases hf : s (Fin.last m) = false
            · let t₀ : KIdx m 1 := ⟨Fin.init s, bweight_init_of_last_false hs hf⟩
              have hsnoc : (⟨s, hs⟩ : KIdx (m + 1) 1) =
                  ⟨Fin.snoc t₀.1 false, by simp [bweight_snoc, t₀.2]⟩ := by
                apply Subtype.ext
                simpa [t₀, hf] using (Fin.snoc_init_self s).symm
              rw [hsnoc, koszulDiff_snoc_false, leftK_joinK, rightK_joinK, hz]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leftK]
              rw [add_assoc, charTwo_add_self hchar, add_zero]
            · have htrue : s (Fin.last m) = true := by
                cases h : s (Fin.last m)
                · exact False.elim (hf h)
                · rfl
              let t₀ : KIdx m 0 := ⟨Fin.init s, bweight_init_of_last_true hs hf⟩
              have hsnoc : (⟨s, hs⟩ : KIdx (m + 1) 1) =
                  ⟨Fin.snoc t₀.1 true, by simp [bweight_snoc, t₀.2]⟩ := by
                apply Subtype.ext
                simpa [t₀, htrue] using (Fin.snoc_init_self s).symm
              rw [hsnoc, koszulDiff_snoc_true, rightK_joinK, hy_eq]
              rfl
        | succ r =>
            have hwR_ker : rightK w ∈ LinearMap.ker (koszulDiff (x ∘ Fin.castSucc) r) := by
              rw [LinearMap.mem_ker]
              funext t₀
              have ht := congr_fun hw
                ⟨Fin.snoc t₀.1 true, by simp [bweight_snoc, t₀.2]⟩
              simpa [koszulDiff_snoc_true] using ht
            rw [ih r] at hwR_ker
            rcases hwR_ker with ⟨y, hy⟩
            have hwL_ker : leftK w + x (Fin.last m) • y ∈
                LinearMap.ker (koszulDiff (x ∘ Fin.castSucc) (r + 1)) := by
              rw [LinearMap.mem_ker, map_add, LinearMap.map_smul, hy]
              funext t₀
              have hf := congr_fun hw
                ⟨Fin.snoc t₀.1 false, by simp [bweight_snoc, t₀.2]⟩
              simpa [koszulDiff_snoc_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hf
            rw [ih (r + 1)] at hwL_ker
            rcases hwL_ker with ⟨z, hz⟩
            refine ⟨joinK z y, ?_⟩
            funext ⟨s, hs⟩
            by_cases hf : s (Fin.last m) = false
            · let t₀ : KIdx m (r + 2) := ⟨Fin.init s, bweight_init_of_last_false hs hf⟩
              have hsnoc : (⟨s, hs⟩ : KIdx (m + 1) (r + 2)) =
                  ⟨Fin.snoc t₀.1 false, by simp [bweight_snoc, t₀.2]⟩ := by
                apply Subtype.ext
                simpa [t₀, hf] using (Fin.snoc_init_self s).symm
              rw [hsnoc, koszulDiff_snoc_false, leftK_joinK, rightK_joinK, hz]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leftK]
              rw [add_assoc, charTwo_add_self hchar, add_zero]
            · have htrue : s (Fin.last m) = true := by
                cases h : s (Fin.last m)
                · exact False.elim (hf h)
                · rfl
              let t₀ : KIdx m (r + 1) := ⟨Fin.init s, bweight_init_of_last_true hs hf⟩
              have hsnoc : (⟨s, hs⟩ : KIdx (m + 1) (r + 2)) =
                  ⟨Fin.snoc t₀.1 true, by simp [bweight_snoc, t₀.2]⟩ := by
                apply Subtype.ext
                simpa [t₀, htrue] using (Fin.snoc_init_self s).symm
              rw [hsnoc, koszulDiff_snoc_true, rightK_joinK, hy]
              rfl
      · rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        exact LinearMap.congr_fun (koszulDiff_comp_koszulDiff hchar x q) z

end KoszulOverCharTwoRing

/-! ### Symplectic Slot Decomposition `W ⊔ U ⊔ V` and Degree-`(-2)` Contraction `β` -/

section SymplecticCombinatorics

private def pairFirst {r : ℕ} (j : Fin r) : Fin (2 * r) :=
  ⟨2 * j.val, by omega⟩

private def pairSecond {r : ℕ} (j : Fin r) : Fin (2 * r) :=
  ⟨2 * j.val + 1, by omega⟩

private lemma pairFirst_ne_pairSecond_all {r : ℕ} (j l : Fin r) :
    pairFirst j ≠ pairSecond l := by
  intro h
  have hv := congr_arg Fin.val h
  dsimp [pairFirst, pairSecond] at hv
  omega

private lemma pairFirst_inj {r : ℕ} {j l : Fin r} (h : pairFirst j = pairFirst l) : j = l := by
  have hv := congr_arg Fin.val h
  dsimp [pairFirst] at hv
  ext
  omega

private lemma pairSecond_inj {r : ℕ} {j l : Fin r} (h : pairSecond j = pairSecond l) : j = l := by
  have hv := congr_arg Fin.val h
  dsimp [pairSecond] at hv
  ext
  omega

private def isExtremeSlot {r : ℕ} (s : BState (2 * r)) (j : Fin r) : Bool :=
  s (pairFirst j) == s (pairSecond j)

private def isZeroSlot {r : ℕ} (s : BState (2 * r)) (j : Fin r) : Bool :=
  (!s (pairFirst j)) && (!s (pairSecond j))

private def isFullSlot {r : ℕ} (s : BState (2 * r)) (j : Fin r) : Bool :=
  s (pairFirst j) && s (pairSecond j)

private lemma isZeroSlot_iff {r : ℕ} {s : BState (2 * r)} {j : Fin r} :
    isZeroSlot s j = true ↔ s (pairFirst j) = false ∧ s (pairSecond j) = false := by
  unfold isZeroSlot
  cases s (pairFirst j) <;> cases s (pairSecond j) <;> simp

private lemma isFullSlot_iff {r : ℕ} {s : BState (2 * r)} {j : Fin r} :
    isFullSlot s j = true ↔ s (pairFirst j) = true ∧ s (pairSecond j) = true := by
  unfold isFullSlot
  cases s (pairFirst j) <;> cases s (pairSecond j) <;> simp

private lemma isExtremeSlot_iff_zero_or_full {r : ℕ} {s : BState (2 * r)} {j : Fin r} :
    isExtremeSlot s j = true ↔ isZeroSlot s j = true ∨ isFullSlot s j = true := by
  unfold isExtremeSlot isZeroSlot isFullSlot
  cases s (pairFirst j) <;> cases s (pairSecond j) <;> simp

private lemma not_isZeroSlot_and_isFullSlot {r : ℕ} {s : BState (2 * r)} {j : Fin r} :
    ¬ (isZeroSlot s j = true ∧ isFullSlot s j = true) := by
  unfold isZeroSlot isFullSlot
  cases s (pairFirst j) <;> cases s (pairSecond j) <;> simp

/-- Toggle both bits of symplectic pair `j : Fin r`. -/
private def flipPair {r : ℕ} (j : Fin r) (s : BState (2 * r)) : BState (2 * r) :=
  flipBit (pairFirst j) (flipBit (pairSecond j) s)

private lemma flipPair_pairFirst_same {r : ℕ} (j : Fin r) (s : BState (2 * r)) :
    flipPair j s (pairFirst j) = !s (pairFirst j) := by
  unfold flipPair
  rw [flipBit_same, flipBit_of_ne (pairFirst_ne_pairSecond_all j j)]

private lemma flipPair_pairSecond_same {r : ℕ} (j : Fin r) (s : BState (2 * r)) :
    flipPair j s (pairSecond j) = !s (pairSecond j) := by
  unfold flipPair
  rw [flipBit_of_ne (pairFirst_ne_pairSecond_all j j).symm, flipBit_same]

private lemma flipPair_of_ne_slot {r : ℕ} {j : Fin r} {i : Fin (2 * r)}
    (h1 : i ≠ pairFirst j) (h2 : i ≠ pairSecond j) (s : BState (2 * r)) :
    flipPair j s i = s i := by
  unfold flipPair
  rw [flipBit_of_ne h1, flipBit_of_ne h2]

private lemma flipPair_pairFirst_of_ne {r : ℕ} {j l : Fin r} (h : l ≠ j)
    (s : BState (2 * r)) :
    flipPair j s (pairFirst l) = s (pairFirst l) :=
  flipPair_of_ne_slot (fun hc => h (pairFirst_inj hc)) (pairFirst_ne_pairSecond_all l j) s

private lemma flipPair_pairSecond_of_ne {r : ℕ} {j l : Fin r} (h : l ≠ j)
    (s : BState (2 * r)) :
    flipPair j s (pairSecond l) = s (pairSecond l) :=
  flipPair_of_ne_slot (pairFirst_ne_pairSecond_all j l).symm (fun hc => h (pairSecond_inj hc)) s

private lemma flipPair_involutive {r : ℕ} (j : Fin r) (s : BState (2 * r)) :
    flipPair j (flipPair j s) = s := by
  unfold flipPair
  funext i
  by_cases h1 : i = pairFirst j
  · subst h1
    simp [flipBit, pairFirst_ne_pairSecond_all j j]
  · by_cases h2 : i = pairSecond j
    · subst h2
      simp [flipBit, (pairFirst_ne_pairSecond_all j j).symm]
    · simp [flipBit, h1, h2]

private lemma flipPair_comm {r : ℕ} {j l : Fin r} (hjl : j ≠ l) (s : BState (2 * r)) :
    flipPair j (flipPair l s) = flipPair l (flipPair j s) := by
  funext i
  by_cases h1 : i = pairFirst j
  · subst h1
    rw [flipPair_pairFirst_same, flipPair_pairFirst_of_ne hjl,
      flipPair_pairFirst_of_ne hjl, flipPair_pairFirst_same]
  · by_cases h2 : i = pairSecond j
    · subst h2
      rw [flipPair_pairSecond_same, flipPair_pairSecond_of_ne hjl,
        flipPair_pairSecond_of_ne hjl, flipPair_pairSecond_same]
    · rw [flipPair_of_ne_slot h1 h2]
      by_cases h3 : i = pairFirst l
      · subst h3
        rw [flipPair_pairFirst_same, flipPair_pairFirst_same, flipPair_pairFirst_of_ne hjl.symm]
      · by_cases h4 : i = pairSecond l
        · subst h4
          rw [flipPair_pairSecond_same, flipPair_pairSecond_same, flipPair_pairSecond_of_ne hjl.symm]
        · rw [flipPair_of_ne_slot h3 h4, flipPair_of_ne_slot h3 h4, flipPair_of_ne_slot h1 h2]

private lemma flipPair_flipBit_comm {r : ℕ} {j : Fin r} {i : Fin (2 * r)}
    (h1 : i ≠ pairFirst j) (h2 : i ≠ pairSecond j) (s : BState (2 * r)) :
    flipPair j (flipBit i s) = flipBit i (flipPair j s) := by
  unfold flipPair
  rw [flipBit_comm h2.symm, flipBit_comm h1.symm]

private lemma bweight_flipPair_of_zero {r : ℕ} {j : Fin r} {s : BState (2 * r)}
    (hz : isZeroSlot s j = true) :
    bweight (flipPair j s) = bweight s + 2 := by
  rcases isZeroSlot_iff.mp hz with ⟨hf1, hf2⟩
  unfold flipPair
  have hf1' : flipBit (pairSecond j) s (pairFirst j) = false := by
    rw [flipBit_of_ne (pairFirst_ne_pairSecond_all j j), hf1]
  rw [bweight_flipBit_of_false hf1', bweight_flipBit_of_false hf2]

private lemma bweight_flipPair_of_full {r : ℕ} {j : Fin r} {s : BState (2 * r)}
    (hf : isFullSlot s j = true) :
    bweight s = bweight (flipPair j s) + 2 := by
  rcases isFullSlot_iff.mp hf with ⟨ht1, ht2⟩
  have hz : isZeroSlot (flipPair j s) j = true := by
    rw [isZeroSlot_iff, flipPair_pairFirst_same, flipPair_pairSecond_same, ht1, ht2]
    simp
  have h := bweight_flipPair_of_zero hz
  rw [flipPair_involutive] at h
  exact h

private lemma isZeroSlot_flipPair_same_of_full {r : ℕ} {j : Fin r} {s : BState (2 * r)}
    (hf : isFullSlot s j = true) :
    isZeroSlot (flipPair j s) j = true := by
  rcases isFullSlot_iff.mp hf with ⟨ht1, ht2⟩
  rw [isZeroSlot_iff, flipPair_pairFirst_same, flipPair_pairSecond_same, ht1, ht2]
  simp

private lemma isFullSlot_flipPair_same_of_zero {r : ℕ} {j : Fin r} {s : BState (2 * r)}
    (hz : isZeroSlot s j = true) :
    isFullSlot (flipPair j s) j = true := by
  rcases isZeroSlot_iff.mp hz with ⟨hf1, hf2⟩
  rw [isFullSlot_iff, flipPair_pairFirst_same, flipPair_pairSecond_same, hf1, hf2]
  simp

private lemma isZeroSlot_flipPair_of_ne {r : ℕ} {j l : Fin r} (h : l ≠ j)
    (s : BState (2 * r)) :
    isZeroSlot (flipPair j s) l = isZeroSlot s l := by
  unfold isZeroSlot
  rw [flipPair_pairFirst_of_ne h, flipPair_pairSecond_of_ne h]

private lemma isFullSlot_flipPair_of_ne {r : ℕ} {j l : Fin r} (h : l ≠ j)
    (s : BState (2 * r)) :
    isFullSlot (flipPair j s) l = isFullSlot s l := by
  unfold isFullSlot
  rw [flipPair_pairFirst_of_ne h, flipPair_pairSecond_of_ne h]

/-- Key invariance: `flipPair j` preserves `isExtremeSlot · l` at **every** slot `l` (including
`l = j`), so it never changes the set or minimum index of extreme slots! -/
private lemma isExtremeSlot_flipPair {r : ℕ} (j l : Fin r) (s : BState (2 * r)) :
    isExtremeSlot (flipPair j s) l = isExtremeSlot s l := by
  by_cases hlj : l = j
  · subst hlj
    unfold isExtremeSlot
    rw [flipPair_pairFirst_same, flipPair_pairSecond_same]
    cases s (pairFirst l) <;> cases s (pairSecond l) <;> rfl
  · unfold isExtremeSlot
    rw [flipPair_pairFirst_of_ne hlj, flipPair_pairSecond_of_ne hlj]

private def extremeFinset {r : ℕ} (s : BState (2 * r)) : Finset (Fin r) :=
  Finset.univ.filter (fun j => isExtremeSlot s j = true)

@[simp]
private lemma extremeFinset_flipPair {r : ℕ} (j : Fin r) (s : BState (2 * r)) :
    extremeFinset (flipPair j s) = extremeFinset s := by
  ext l
  simp [extremeFinset, isExtremeSlot_flipPair]

private def inW {r : ℕ} (s : BState (2 * r)) : Bool :=
  decide (extremeFinset s = ∅)

private def inU {r : ℕ} (s : BState (2 * r)) : Bool :=
  if h : (extremeFinset s).Nonempty then
    isFullSlot s ((extremeFinset s).min' h)
  else
    false

private def inV {r : ℕ} (s : BState (2 * r)) : Bool :=
  if h : (extremeFinset s).Nonempty then
    isZeroSlot s ((extremeFinset s).min' h)
  else
    false

private def inVW {r : ℕ} (s : BState (2 * r)) : Bool :=
  !inU s

private def inUW {r : ℕ} (s : BState (2 * r)) : Bool :=
  !inV s

/-- Every state in `BState (2 * r)` belongs to exactly one of `U`, `V`, or `W`. -/
private lemma partition_UVW {r : ℕ} (s : BState (2 * r)) :
    (inU s = true ∧ inV s = false ∧ inW s = false) ∨
    (inU s = false ∧ inV s = true ∧ inW s = false) ∨
    (inU s = false ∧ inV s = false ∧ inW s = true) := by
  by_cases h : (extremeFinset s).Nonempty
  · have hne : extremeFinset s ≠ ∅ := Finset.Nonempty.ne_empty h
    have hw : inW s = false := decide_eq_false hne
    let j₀ := (extremeFinset s).min' h
    have hj₀_mem : j₀ ∈ extremeFinset s := Finset.min'_mem _ h
    simp only [extremeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    rcases isExtremeSlot_iff_zero_or_full.mp hj₀_mem with hz | hf
    · refine Or.inr (Or.inl ⟨?_, ?_, hw⟩)
      · unfold inU
        simp only [dite_eq_left h]
        cases hfull : isFullSlot s j₀
        · rfl
        · exact False.elim (not_isZeroSlot_and_isFullSlot ⟨hz, hfull⟩)
      · unfold inV
        simpa [dite_eq_left h] using hz
    · refine Or.inl ⟨?_, ?_, hw⟩
      · unfold inU
        simpa [dite_eq_left h] using hf
      · unfold inV
        simp only [dite_eq_left h]
        cases hzero : isZeroSlot s j₀
        · rfl
        · exact False.elim (not_isZeroSlot_and_isFullSlot ⟨hzero, hf⟩)
  · have hemp : extremeFinset s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    refine Or.inr (Or.inr ⟨?_, ?_, decide_eq_true hemp⟩)
    · simp [inU, h]
    · simp [inV, h]

private lemma inVW_iff {r : ℕ} (s : BState (2 * r)) :
    inVW s = true ↔ inV s = true ∨ inW s = true := by
  unfold inVW
  rcases partition_UVW s with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    simp [hu, hv, hw]

private lemma inUW_iff {r : ℕ} (s : BState (2 * r)) :
    inUW s = true ↔ inU s = true ∨ inW s = true := by
  unfold inUW
  rcases partition_UVW s with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    simp [hu, hv, hw]

/-- Any state in `U` contains at least one `(true, true)` slot and hence has weight `≥ 2`. -/
private lemma two_le_bweight_of_inU {r : ℕ} {s : BState (2 * r)} (hu : inU s = true) :
    2 ≤ bweight s := by
  unfold inU at hu
  by_cases h : (extremeFinset s).Nonempty
  · simp only [dite_eq_left h] at hu
    let j₀ := (extremeFinset s).min' h
    rcases isFullSlot_iff.mp hu with ⟨ht1, ht2⟩
    have hne : pairFirst j₀ ≠ pairSecond j₀ := pairFirst_ne_pairSecond_all j₀ j₀
    have hsub : ({pairFirst j₀, pairSecond j₀} : Finset (Fin (2 * r))) ⊆ Finset.univ :=
      Finset.subset_univ _
    calc
      2 = ∑ i ∈ ({pairFirst j₀, pairSecond j₀} : Finset (Fin (2 * r))),
            (if s i = true then 1 else 0) := by
        rw [Finset.sum_pair hne, ht1, ht2]
        simp
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (2 * r))), (if s i = true then 1 else 0) :=
        Finset.sum_le_sum_of_subset hsub
      _ = bweight s := rfl
  · simp [h] at hu

private lemma inU_eq_false_of_bweight_lt_two {r : ℕ} {s : BState (2 * r)}
    (hw : bweight s < 2) : inU s = false := by
  cases hu : inU s
  · rfl
  · exfalso
    have := two_le_bweight_of_inU hu
    omega

/-- The involution `σ` on `BState (2 * r)` toggling the minimum extreme slot (fixing `W`). -/
private def sigmaFlip {r : ℕ} (s : BState (2 * r)) : BState (2 * r) :=
  if h : (extremeFinset s).Nonempty then
    flipPair ((extremeFinset s).min' h) s
  else
    s

private lemma extremeFinset_sigmaFlip {r : ℕ} (s : BState (2 * r)) :
    extremeFinset (sigmaFlip s) = extremeFinset s := by
  unfold sigmaFlip
  by_cases h : (extremeFinset s).Nonempty
  · simp [dite_eq_left h, extremeFinset_flipPair]
  · simp [dite_eq_right h]

private lemma sigmaFlip_involutive {r : ℕ} (s : BState (2 * r)) :
    sigmaFlip (sigmaFlip s) = s := by
  by_cases h : (extremeFinset s).Nonempty
  · have h' : (extremeFinset (sigmaFlip s)).Nonempty := by
      rwa [extremeFinset_sigmaFlip]
    have hmin_eq : (extremeFinset (sigmaFlip s)).min' h' = (extremeFinset s).min' h := by
      congr 1
      exact extremeFinset_sigmaFlip s
    calc
      sigmaFlip (sigmaFlip s) =
          flipPair ((extremeFinset (sigmaFlip s)).min' h') (sigmaFlip s) := by
        unfold sigmaFlip
        exact dite_eq_left h'
      _ = flipPair ((extremeFinset s).min' h) (flipPair ((extremeFinset s).min' h) s) := by
        rw [hmin_eq]
        unfold sigmaFlip
        rw [dite_eq_left h]
      _ = s := flipPair_involutive _ s
  · have h' : ¬ (extremeFinset (sigmaFlip s)).Nonempty := by
      rwa [extremeFinset_sigmaFlip]
    have hstep1 : sigmaFlip (sigmaFlip s) = sigmaFlip s := by
      unfold sigmaFlip; exact dite_eq_right h'
    have hstep2 : sigmaFlip s = s := by
      unfold sigmaFlip; exact dite_eq_right h
    exact hstep1.trans hstep2

private lemma inV_sigmaFlip_of_inU {r : ℕ} {s : BState (2 * r)} (hu : inU s = true) :
    inV (sigmaFlip s) = true := by
  unfold inU at hu
  by_cases h : (extremeFinset s).Nonempty
  · simp only [dite_eq_left h] at hu
    have h' : (extremeFinset (sigmaFlip s)).Nonempty := by
      rwa [extremeFinset_sigmaFlip]
    have hmin_eq : (extremeFinset (sigmaFlip s)).min' h' = (extremeFinset s).min' h := by
      congr 1
      exact extremeFinset_sigmaFlip s
    unfold inV
    rw [dite_eq_left h', hmin_eq]
    unfold sigmaFlip
    rw [dite_eq_left h]
    exact isZeroSlot_flipPair_same_of_full hu
  · simp [h] at hu

private lemma inU_sigmaFlip_of_inV {r : ℕ} {s : BState (2 * r)} (hv : inV s = true) :
    inU (sigmaFlip s) = true := by
  unfold inV at hv
  by_cases h : (extremeFinset s).Nonempty
  · simp only [dite_eq_left h] at hv
    have h' : (extremeFinset (sigmaFlip s)).Nonempty := by
      rwa [extremeFinset_sigmaFlip]
    have hmin_eq : (extremeFinset (sigmaFlip s)).min' h' = (extremeFinset s).min' h := by
      congr 1
      exact extremeFinset_sigmaFlip s
    unfold inU
    rw [dite_eq_left h', hmin_eq]
    unfold sigmaFlip
    rw [dite_eq_left h]
    exact isFullSlot_flipPair_same_of_zero hv
  · simp [h] at hv

private lemma bweight_sigmaFlip_of_inU {r : ℕ} {s : BState (2 * r)} (hu : inU s = true) :
    bweight s = bweight (sigmaFlip s) + 2 := by
  unfold inU at hu
  by_cases h : (extremeFinset s).Nonempty
  · simp only [dite_eq_left h] at hu
    unfold sigmaFlip
    rw [dite_eq_left h]
    exact bweight_flipPair_of_full hu
  · simp [h] at hu

private lemma bweight_sigmaFlip_of_inV {r : ℕ} {s : BState (2 * r)} (hv : inV s = true) :
    bweight (sigmaFlip s) = bweight s + 2 := by
  have hu : inU (sigmaFlip s) = true := inU_sigmaFlip_of_inV hv
  have h := bweight_sigmaFlip_of_inU hu
  rw [sigmaFlip_involutive] at h
  exact h

private lemma middleState_inW (r : ℕ) (b : Fin r → Bool) :
    inW (fun idx : Fin (2 * r) =>
      let j : Fin r := ⟨idx.val / 2, by omega⟩
      if idx.val % 2 = 0 then b j else !b j) = true := by
  unfold inW
  refine decide_eq_true (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_)
  have hj_ext : isExtremeSlot (fun idx : Fin (2 * r) =>
      let j' : Fin r := ⟨idx.val / 2, by omega⟩
      if idx.val % 2 = 0 then b j' else !b j') j = true :=
    (Finset.mem_filter.mp hj).2
  unfold isExtremeSlot at hj_ext
  have hd1 : (pairFirst j).val / 2 = j.val := by dsimp [pairFirst]; omega
  have hm1 : (pairFirst j).val % 2 = 0 := by dsimp [pairFirst]; omega
  have hd2 : (pairSecond j).val / 2 = j.val := by dsimp [pairSecond]; omega
  have hm2 : (pairSecond j).val % 2 = 1 := by dsimp [pairSecond]; omega
  have h1 : (⟨(pairFirst j).val / 2, by omega⟩ : Fin r) = j := by ext; exact hd1
  have h2 : (⟨(pairSecond j).val / 2, by omega⟩ : Fin r) = j := by ext; exact hd2
  simp only [hm1, ↓reduceIte, h1, hm2, Nat.one_ne_zero, h2] at hj_ext
  cases b j <;> simp at hj_ext

/-- Bijection `{ s : BState (2 * r) // inW s = true } ≃ (Fin r → Bool)` projecting each middle
pair `(b, !b)` to its first bit `b`. -/
private def middleStateEquiv (r : ℕ) :
    { s : BState (2 * r) // inW s = true } ≃ (Fin r → Bool) where
  toFun s j := s.1 (pairFirst j)
  invFun b :=
    ⟨fun idx =>
      let j : Fin r := ⟨idx.val / 2, by omega⟩
      if idx.val % 2 = 0 then b j else !b j,
      middleState_inW r b⟩
  left_inv := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    have hemp : extremeFinset s = ∅ := of_decide_eq_true hs
    have hmid : ∀ j : Fin r, s (pairSecond j) = !s (pairFirst j) := by
      intro j
      have hj_false : isExtremeSlot s j = false := by
        cases hex : isExtremeSlot s j
        · rfl
        · exfalso
          have hmem : j ∈ extremeFinset s :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hex⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty j hmem
      unfold isExtremeSlot at hj_false
      cases h1 : s (pairFirst j) <;> cases h2 : s (pairSecond j) <;> simp [h1, h2] at hj_false ⊢
    funext idx
    let j : Fin r := ⟨idx.val / 2, by omega⟩
    by_cases hmod : idx.val % 2 = 0
    · have hidx : idx = pairFirst j := by
        ext; dsimp [pairFirst, j]; omega
      show (if idx.val % 2 = 0 then s (pairFirst j) else !s (pairFirst j)) = s idx
      rw [ite_eq_left hmod, ← hidx]
    · have hidx : idx = pairSecond j := by
        ext; dsimp [pairSecond, j]; omega
      show (if idx.val % 2 = 0 then s (pairFirst j) else !s (pairFirst j)) = s idx
      rw [ite_eq_right hmod, hidx, hmid j]
  right_inv b := by
    funext j
    have hdiv : (2 * j.val) / 2 = j.val := by omega
    have hmod : (2 * j.val) % 2 = 0 := by omega
    dsimp [pairFirst]
    simp [hmod, hdiv]

private lemma card_inW (r : ℕ) :
    Fintype.card { s : BState (2 * r) // inW s = true } = 2 ^ r := by
  rw [Fintype.card_congr (middleStateEquiv r), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma card_inVW_add_card_inUW (r : ℕ) :
    Fintype.card { s : BState (2 * r) // inVW s = true } +
      Fintype.card { s : BState (2 * r) // inUW s = true } =
      2 ^ (2 * r) + 2 ^ r := by
  have hVW : Fintype.card { s : BState (2 * r) // inVW s = true } =
      ∑ s : BState (2 * r), (if inVW s = true then 1 else 0) := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hUW : Fintype.card { s : BState (2 * r) // inUW s = true } =
      ∑ s : BState (2 * r), (if inUW s = true then 1 else 0) := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hW : Fintype.card { s : BState (2 * r) // inW s = true } =
      ∑ s : BState (2 * r), (if inW s = true then 1 else 0) := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hAll : Fintype.card (BState (2 * r)) = 2 ^ (2 * r) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpoint : ∀ s : BState (2 * r),
      (if inVW s = true then 1 else 0) + (if inUW s = true then 1 else 0) =
        1 + (if inW s = true then 1 else 0) := by
    intro s
    unfold inVW inUW
    rcases partition_UVW s with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
      simp [hu, hv, hw]
  rw [hVW, hUW, ← Finset.sum_add_distrib]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hAll, ← hW, card_inW]

end SymplecticCombinatorics

/-! ### Symplectic Contraction `β`, Splitting Lift `σ`, and Master Cancellation Identities -/

section SymplecticLinearOperators

variable {A : Type*} [CommRing A]

/-- Degree-`(-2)` symplectic contraction `β : K_{q+2} → K_q`:
`(betaMap r q v) t = ∑_{j : isZeroSlot t j = true} v(flipPair j t)`. -/
private def betaMap (r q : ℕ) :
    (KIdx (2 * r) (q + 2) → A) →ₗ[A] (KIdx (2 * r) q → A) where
  toFun v t :=
    ∑ j : Fin r,
      if hz : isZeroSlot t.1 j = true then
        v ⟨flipPair j t.1, by rw [bweight_flipPair_of_zero hz, t.2]⟩
      else 0
  map_add' u v := by
    funext t
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  map_smul' c v := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

private lemma betaMap_mem_ideal {r q : ℕ} {I : Ideal A}
    {v : KIdx (2 * r) (q + 2) → A} (hv : ∀ s, v s ∈ I) (t : KIdx (2 * r) q) :
    betaMap r q v t ∈ I := by
  change ∑ j : Fin r, _ ∈ I
  refine Submodule.sum_mem I fun j _ => ?_
  by_cases hz : isZeroSlot t.1 j = true
  · simp only [dite_eq_left hz]
    exact hv _
  · simp [dite_eq_right hz]

private lemma betaMap_comp_betaMap (hchar : (2 : A) = 0) (r q : ℕ) :
    (betaMap (A := A) r q).comp (betaMap r (q + 2)) = 0 := by
  apply LinearMap.ext; intro v; funext t
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, betaMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hexpand :
      (∑ j : Fin r,
        if hj : isZeroSlot t.1 j = true then
          ∑ l : Fin r,
            if hl : isZeroSlot (flipPair j t.1) l = true then
              v ⟨flipPair l (flipPair j t.1), by
                rw [bweight_flipPair_of_zero hl, bweight_flipPair_of_zero hj, t.2]⟩
            else 0
        else 0) =
      ∑ j : Fin r, ∑ l : Fin r,
        if hj : isZeroSlot t.1 j = true then
          if hl : isZeroSlot (flipPair j t.1) l = true then
            v ⟨flipPair l (flipPair j t.1), by
              rw [bweight_flipPair_of_zero hl, bweight_flipPair_of_zero hj, t.2]⟩
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : isZeroSlot t.1 j = true
    · simp [dite_eq_left hj]
    · simp [dite_eq_right hj]
  rw [hexpand]
  refine sum_fin_symm_eq_zero hchar _ ?_ ?_
  · intro j
    by_cases hj : isZeroSlot t.1 j = true
    · have hfull : isFullSlot (flipPair j t.1) j = true := isFullSlot_flipPair_same_of_zero hj
      have hnot : ¬ isZeroSlot (flipPair j t.1) j = true := fun hz =>
        not_isZeroSlot_and_isFullSlot ⟨hz, hfull⟩
      simp [dite_eq_left hj, dite_eq_right hnot]
    · simp [dite_eq_right hj]
  · intro j l
    by_cases hjl : j = l
    · subst hjl; rfl
    · have hlj : l ≠ j := Ne.symm hjl
      have h_jl : isZeroSlot (flipPair j t.1) l = isZeroSlot t.1 l :=
        isZeroSlot_flipPair_of_ne hlj t.1
      have h_lj : isZeroSlot (flipPair l t.1) j = isZeroSlot t.1 j :=
        isZeroSlot_flipPair_of_ne hjl t.1
      by_cases hj : isZeroSlot t.1 j = true
      · by_cases hl : isZeroSlot t.1 l = true
        · have hj' : isZeroSlot (flipPair l t.1) j = true := h_lj.trans hj
          have hl' : isZeroSlot (flipPair j t.1) l = true := h_jl.trans hl
          simp only [dite_eq_left hj, dite_eq_left hl, dite_eq_left hj', dite_eq_left hl']
          congr 1
          apply Subtype.ext
          exact flipPair_comm hlj t.1
        · have hl' : ¬ isZeroSlot (flipPair j t.1) l = true := by rwa [h_jl]
          simp [dite_eq_left hj, dite_eq_right hl, dite_eq_right hl']
      · have hj' : ¬ isZeroSlot (flipPair l t.1) j = true := by rwa [h_lj]
        by_cases hl : isZeroSlot t.1 l = true
        · simp [dite_eq_right hj, dite_eq_left hl, dite_eq_right hj']
        · rw [dite_eq_right hj, dite_eq_right hl]

private lemma koszulDiff_comp_betaMap {r : ℕ} (x : Fin (2 * r) → A) (q : ℕ) :
    (koszulDiff x q).comp (betaMap r (q + 1)) =
      (betaMap r q).comp (koszulDiff x (q + 2)) := by
  apply LinearMap.ext; intro v; funext t
  simp only [LinearMap.comp_apply, koszulDiff, betaMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hL :
      (∑ i : Fin (2 * r),
        if hi : t.1 i = false then
          x i * ∑ j : Fin r,
            if hj : isZeroSlot (flipBit i t.1) j = true then
              v ⟨flipPair j (flipBit i t.1), by
                rw [bweight_flipPair_of_zero hj, bweight_flipBit_of_false hi, t.2]⟩
            else 0
        else 0) =
      ∑ i : Fin (2 * r), ∑ j : Fin r,
        if hi : t.1 i = false then
          if hj : isZeroSlot (flipBit i t.1) j = true then
            x i * v ⟨flipPair j (flipBit i t.1), by
              rw [bweight_flipPair_of_zero hj, bweight_flipBit_of_false hi, t.2]⟩
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : t.1 i = false
    · simp only [dite_eq_left hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp [dite_eq_right hi]
  have hR :
      (∑ j : Fin r,
        if hj : isZeroSlot t.1 j = true then
          ∑ i : Fin (2 * r),
            if hi : (flipPair j t.1) i = false then
              x i * v ⟨flipBit i (flipPair j t.1), by
                rw [bweight_flipBit_of_false hi, bweight_flipPair_of_zero hj, t.2]⟩
            else 0
        else 0) =
      ∑ i : Fin (2 * r), ∑ j : Fin r,
        if hj : isZeroSlot t.1 j = true then
          if hi : (flipPair j t.1) i = false then
            x i * v ⟨flipBit i (flipPair j t.1), by
              rw [bweight_flipBit_of_false hi, bweight_flipPair_of_zero hj, t.2]⟩
          else 0
        else 0 := by
    rw [ ← Finset.sum_comm ]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : isZeroSlot t.1 j = true
    · simp [dite_eq_left hj]
    · simp [dite_eq_right hj]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i = pairFirst j
  · subst h1
    by_cases hi : t.1 (pairFirst j) = false
    · have hj_not : ¬ isZeroSlot (flipBit (pairFirst j) t.1) j = true := by
        intro hz
        have := (isZeroSlot_iff.mp hz).1
        simp [hi] at this
      by_cases hj : isZeroSlot t.1 j = true
      · have hi_not : ¬ (flipPair j t.1) (pairFirst j) = false := by
          rw [flipPair_pairFirst_same, hi]; simp
        rw [dite_eq_left hi, dite_eq_right hj_not, dite_eq_left hj, dite_eq_right hi_not]
      · simp [dite_eq_left hi, dite_eq_right hj_not, dite_eq_right hj]
    · have hj_not : ¬ isZeroSlot t.1 j = true := fun hz => hi (isZeroSlot_iff.mp hz).1
      rw [dite_eq_right hi, dite_eq_right hj_not]
  · by_cases h2 : i = pairSecond j
    · subst h2
      by_cases hi : t.1 (pairSecond j) = false
      · have hj_not : ¬ isZeroSlot (flipBit (pairSecond j) t.1) j = true := by
          intro hz
          have := (isZeroSlot_iff.mp hz).2
          simp [hi] at this
        by_cases hj : isZeroSlot t.1 j = true
        · have hi_not : ¬ (flipPair j t.1) (pairSecond j) = false := by
            rw [flipPair_pairSecond_same, hi]; simp
          rw [dite_eq_left hi, dite_eq_right hj_not, dite_eq_left hj, dite_eq_right hi_not]
        · simp [dite_eq_left hi, dite_eq_right hj_not, dite_eq_right hj]
      · have hj_not : ¬ isZeroSlot t.1 j = true := fun hz => hi (isZeroSlot_iff.mp hz).2
        rw [dite_eq_right hi, dite_eq_right hj_not]
    · have hbit_eq : (flipPair j t.1) i = t.1 i := flipPair_of_ne_slot h1 h2 t.1
      have hslot_eq : isZeroSlot (flipBit i t.1) j = isZeroSlot t.1 j := by
        unfold isZeroSlot
        rw [flipBit_of_ne (Ne.symm h1), flipBit_of_ne (Ne.symm h2)]
      by_cases hi : t.1 i = false
      · by_cases hj : isZeroSlot t.1 j = true
        · have hi' : (flipPair j t.1) i = false := hbit_eq.trans hi
          have hj' : isZeroSlot (flipBit i t.1) j = true := hslot_eq.trans hj
          simp only [dite_eq_left hi, dite_eq_left hj', dite_eq_left hj, dite_eq_left hi']
          congr 2
          apply Subtype.ext
          exact flipPair_flipBit_comm h1 h2 t.1
        · have hj' : ¬ isZeroSlot (flipBit i t.1) j = true := by rwa [hslot_eq]
          simp [dite_eq_left hi, dite_eq_right hj', dite_eq_right hj]
      · have hi' : ¬ (flipPair j t.1) i = false := by rwa [hbit_eq]
        by_cases hj : isZeroSlot t.1 j = true
        · simp [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi']
        · rw [dite_eq_right hi, dite_eq_right hj]

/-- Coordinatewise masked projection onto states satisfying a predicate `cond : BState (2 * r) → Bool`. -/
private def maskMap {r q : ℕ} (cond : BState (2 * r) → Bool) :
    (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) where
  toFun f s := if cond s.1 = true then f s else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private abbrev projU (r q : ℕ) : (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) :=
  maskMap inU

private abbrev projV (r q : ℕ) : (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) :=
  maskMap inV

private abbrev projW (r q : ℕ) : (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) :=
  maskMap inW

private abbrev projVW (r q : ℕ) : (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) :=
  maskMap inVW

private abbrev projUW (r q : ℕ) : (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A) :=
  maskMap inUW

private lemma projU_add_projVW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projU r q f + projVW r q f = f := by
  funext s
  simp only [Pi.add_apply, projU, projVW, maskMap, LinearMap.coe_mk, AddHom.coe_mk, inVW]
  rcases Bool.dichotomy (inU s.1) with h | h <;> simp [h]

private lemma projV_add_projUW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projV r q f + projUW r q f = f := by
  funext s
  simp only [Pi.add_apply, projV, projUW, maskMap, LinearMap.coe_mk, AddHom.coe_mk, inUW]
  rcases Bool.dichotomy (inV s.1) with h | h <;> simp [h]

private lemma projVW_eq_projV_add_projW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projVW r q f = projV r q f + projW r q f := by
  funext s
  simp only [Pi.add_apply, projVW, projV, projW, maskMap, LinearMap.coe_mk, AddHom.coe_mk, inVW]
  rcases partition_UVW s.1 with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    simp [hu, hv, hw]

private lemma projU_zero_degree {r : ℕ} (f : KIdx (2 * r) 0 → A) :
    projU r 0 f = 0 := by
  funext s
  have hu : inU s.1 = false := inU_eq_false_of_bweight_lt_two (by rw [s.2]; omega)
  simp [projU, maskMap, hu]

private lemma projU_one_degree {r : ℕ} (f : KIdx (2 * r) 1 → A) :
    projU r 1 f = 0 := by
  funext s
  have hu : inU s.1 = false := inU_eq_false_of_bweight_lt_two (by rw [s.2]; omega)
  simp [projU, maskMap, hu]

private lemma projVW_zero_degree {r : ℕ} (f : KIdx (2 * r) 0 → A) :
    projVW r 0 f = f := by
  have h := projU_add_projVW f
  rwa [projU_zero_degree, zero_add] at h

/-- Degree-`(+2)` splitting lift `σ : K_q → K_{q+2}` supported on `V_q` and landing in `U_{q+2}`:
`(sigmaMap r q f) u = if inU u = true then f(sigmaFlip u) else 0`. -/
private def sigmaMap (r q : ℕ) :
    (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) (q + 2) → A) where
  toFun f u :=
    if hu : inU u.1 = true then
      f ⟨sigmaFlip u.1, by
        have hbw := bweight_sigmaFlip_of_inU hu
        omega⟩
    else 0
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma sigmaMap_mem_ideal {r q : ℕ} {I : Ideal A}
    {f : KIdx (2 * r) q → A} (hf : ∀ s, f s ∈ I) (u : KIdx (2 * r) (q + 2)) :
    sigmaMap r q f u ∈ I := by
  change (if hu : inU u.1 = true then _ else 0) ∈ I
  by_cases hu : inU u.1 = true
  · simp only [dite_eq_left hu]
    exact hf _
  · simp [dite_eq_right hu]

@[simp]
private lemma sigmaMap_projV {r q : ℕ} (f : KIdx (2 * r) q → A) :
    sigmaMap r q (projV r q f) = sigmaMap r q f := by
  funext u
  simp only [sigmaMap, projV, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : inU u.1 = true
  · have hv : inV (sigmaFlip u.1) = true := inV_sigmaFlip_of_inU hu
    simp [dite_eq_left hu, hv]
  · simp [dite_eq_right hu]

@[simp]
private lemma sigmaMap_projUW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    sigmaMap r q (projUW r q f) = 0 := by
  funext u
  simp only [sigmaMap, projUW, maskMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, inUW]
  by_cases hu : inU u.1 = true
  · have hv : inV (sigmaFlip u.1) = true := inV_sigmaFlip_of_inU hu
    simp [dite_eq_left hu, hv]
  · simp [dite_eq_right hu]

@[simp]
private lemma projU_sigmaMap {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projU r (q + 2) (sigmaMap r q f) = sigmaMap r q f := by
  funext u
  simp only [projU, maskMap, sigmaMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : inU u.1 = true <;> simp [hu]

@[simp]
private lemma projVW_sigmaMap {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projVW r (q + 2) (sigmaMap r q f) = 0 := by
  funext u
  simp only [projVW, maskMap, sigmaMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, inVW]
  by_cases hu : inU u.1 = true <;> simp [hu]

@[simp]
private lemma projV_sigmaMap {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projV r (q + 2) (sigmaMap r q f) = 0 := by
  funext u
  simp only [projV, maskMap, sigmaMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rcases partition_UVW u.1 with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;>
    simp [hu, hv]

private lemma betaMap_apply_projW {r q : ℕ} (f : KIdx (2 * r) (q + 2) → A) :
    betaMap r q (projW r (q + 2) f) = 0 := by
  funext t
  simp only [betaMap, projW, maskMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hz : isZeroSlot t.1 j = true
  · have hj_ext : isExtremeSlot t.1 j = true := isExtremeSlot_iff_zero_or_full.mpr (Or.inl hz)
    have hne : (extremeFinset (flipPair j t.1)).Nonempty := by
      rw [extremeFinset_flipPair]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ext⟩⟩
    have hw_false : inW (flipPair j t.1) = false :=
      decide_eq_false (Finset.Nonempty.ne_empty hne)
    simp [dite_eq_left hz, hw_false]
  · simp [dite_eq_right hz]

/-- `β(V) ⊆ V`: applying `betaMap` to any `V`-supported vector vanishes outside `V`. -/
private lemma projV_betaMap_projV {r q : ℕ} (f : KIdx (2 * r) (q + 2) → A) :
    projV r q (betaMap r q (projV r (q + 2) f)) = betaMap r q (projV r (q + 2) f) := by
  funext t
  simp only [projV, maskMap, betaMap, LinearMap.coe_mk, AddHom.coe_mk]
  rcases partition_UVW t.1 with ⟨hu, hv, _⟩ | ⟨_, hv, _⟩ | ⟨_, hv, hw⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : isZeroSlot t.1 j = true
    · unfold inU at hu
      by_cases hne : (extremeFinset t.1).Nonempty
      · simp only [dite_eq_left hne] at hu
        let j₀ := (extremeFinset t.1).min' hne
        have hj_ne : j₀ ≠ j := by
          intro hEq
          have hu_j : isFullSlot t.1 j = true := hEq ▸ hu
          exact not_isZeroSlot_and_isFullSlot ⟨hz, hu_j⟩
        have hne' : (extremeFinset (flipPair j t.1)).Nonempty := by
          rwa [extremeFinset_flipPair]
        have hmin_eq : (extremeFinset (flipPair j t.1)).min' hne' = j₀ := by
          congr 1
          exact extremeFinset_flipPair j t.1
        have hu' : inU (flipPair j t.1) = true := by
          unfold inU
          rw [dite_eq_left hne', hmin_eq, isFullSlot_flipPair_of_ne hj_ne]
          exact hu
        have hv' : inV (flipPair j t.1) = false := by
          rcases partition_UVW (flipPair j t.1) with ⟨_, hvf, _⟩ | ⟨huf, _, _⟩ | ⟨huf, _, _⟩
          · exact hvf
          · rw [hu'] at huf; cases huf
          · rw [hu'] at huf; cases huf
        simp [dite_eq_left hz, hv']
      · simp [hne] at hu
    · simp [dite_eq_right hz]
  · simp [hv]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    symm
    have hemp : extremeFinset t.1 = ∅ := of_decide_eq_true hw
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ isZeroSlot t.1 j = true := by
      intro hz
      have hj_mem : j ∈ extremeFinset t.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          isExtremeSlot_iff_zero_or_full.mpr (Or.inl hz)⟩
      rw [hemp] at hj_mem
      exact Finset.notMem_empty j hj_mem
    simp [dite_eq_right hnot]

/-- Degree-preserving operator `σ ∘ β ∘ π_V` defined uniformly for all `q : ℕ` (`0` for `q < 2`). -/
private def sigmaBeta (r : ℕ) : ∀ q : ℕ, (KIdx (2 * r) q → A) →ₗ[A] (KIdx (2 * r) q → A)
  | 0 => 0
  | 1 => 0
  | q + 2 => (sigmaMap r q).comp ((betaMap r q).comp (projV r (q + 2)))

@[simp]
private lemma projV_sigmaBeta {r : ℕ} :
    ∀ (q : ℕ) (f : KIdx (2 * r) q → A), projV r q (sigmaBeta r q f) = 0
  | 0, _ => by simp [sigmaBeta]
  | 1, _ => by simp [sigmaBeta]
  | q + 2, f => by simp [sigmaBeta]

@[simp]
private lemma sigmaMap_sigmaBeta {r : ℕ} (q : ℕ) (f : KIdx (2 * r) q → A) :
    sigmaMap r q (sigmaBeta r q f) = 0 := by
  rw [← sigmaMap_projV, projV_sigmaBeta, map_zero]

/-- **Master Symplectic-Koszul Decomposition Identity**:
`β(σ(f)) = π_V(f) + σ(β(π_V(f)))` for every `q : ℕ` and every `f : KIdx (2 * r) q → A`. -/
private theorem betaMap_apply_sigmaMap {r : ℕ} :
    ∀ (q : ℕ) (f : KIdx (2 * r) q → A),
      betaMap r q (sigmaMap r q f) = projV r q f + sigmaBeta r q f := by
  have hpoint : ∀ (q : ℕ) (f : KIdx (2 * r) q → A) (t : KIdx (2 * r) q),
      (inV t.1 = true → betaMap r q (sigmaMap r q f) t = f t) ∧
      (inW t.1 = true → betaMap r q (sigmaMap r q f) t = 0) := by
    intro q f t
    constructor
    · intro hv
      unfold inV at hv
      by_cases hne : (extremeFinset t.1).Nonempty
      · simp only [dite_eq_left hne] at hv
        let j₀ := (extremeFinset t.1).min' hne
        simp only [betaMap, sigmaMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀,
            (if hz : isZeroSlot t.1 j = true then
              if hu : inU (flipPair j t.1) = true then
                f ⟨sigmaFlip (flipPair j t.1), by
                  have hbw := bweight_sigmaFlip_of_inU hu
                  have hbw2 := bweight_flipPair_of_zero hz
                  omega⟩
              else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_ne : j₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
          by_cases hz : isZeroSlot t.1 j = true
          · have hne' : (extremeFinset (flipPair j t.1)).Nonempty := by
              rwa [extremeFinset_flipPair]
            have hmin_eq : (extremeFinset (flipPair j t.1)).min' hne' = j₀ := by
              congr 1; exact extremeFinset_flipPair j t.1
            have hz' : isZeroSlot (flipPair j t.1) j₀ = true := by
              rw [isZeroSlot_flipPair_of_ne hj_ne]; exact hv
            have hu_not : ¬ inU (flipPair j t.1) = true := by
              unfold inU
              rw [dite_eq_left hne', hmin_eq]
              intro hfull
              exact not_isZeroSlot_and_isFullSlot ⟨hz', hfull⟩
            simp [dite_eq_left hz, dite_eq_right hu_not]
          · simp [dite_eq_right hz]
        rw [hrest, add_zero]
        have hu₀ : inU (flipPair j₀ t.1) = true := by
          have hsig : flipPair j₀ t.1 = sigmaFlip t.1 := by
            unfold sigmaFlip; rw [dite_eq_left hne]
          rw [hsig]
          exact inU_sigmaFlip_of_inV (by unfold inV; simpa [dite_eq_left hne] using hv)
        rw [dite_eq_left hv, dite_eq_left hu₀]
        congr 1
        apply Subtype.ext
        change sigmaFlip (flipPair j₀ t.1) = t.1
        have hsig : flipPair j₀ t.1 = sigmaFlip t.1 := by
          unfold sigmaFlip; rw [dite_eq_left hne]
        rw [hsig, sigmaFlip_involutive]
      · simp [hne] at hv
    · intro hw
      have hemp : extremeFinset t.1 = ∅ := of_decide_eq_true hw
      simp only [betaMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ isZeroSlot t.1 j = true := by
        intro hz
        have hj_mem : j ∈ extremeFinset t.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            isExtremeSlot_iff_zero_or_full.mpr (Or.inl hz)⟩
        rw [hemp] at hj_mem
        exact Finset.notMem_empty j hj_mem
      simp [dite_eq_right hnot]
  intro q f
  cases q with
  | zero =>
      funext t
      have hu : inU t.1 = false := inU_eq_false_of_bweight_lt_two (by rw [t.2]; omega)
      rcases partition_UVW t.1 with ⟨hut, _, _⟩ | ⟨_, hv, _⟩ | ⟨_, hv, hw⟩
      · rw [hu] at hut; cases hut
      · simp [sigmaBeta, projV, maskMap, hv, (hpoint 0 f t).1 hv]
      · simp [sigmaBeta, projV, maskMap, hv, (hpoint 0 f t).2 hw]
  | succ n =>
      cases n with
      | zero =>
          funext t
          have hu : inU t.1 = false := inU_eq_false_of_bweight_lt_two (by rw [t.2]; omega)
          rcases partition_UVW t.1 with ⟨hut, _, _⟩ | ⟨_, hv, _⟩ | ⟨_, hv, hw⟩
          · rw [hu] at hut; cases hut
          · simp [sigmaBeta, projV, maskMap, hv, (hpoint 1 f t).1 hv]
          · simp [sigmaBeta, projV, maskMap, hv, (hpoint 1 f t).2 hw]
      | succ m =>
          funext t
          rcases partition_UVW t.1 with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, hw⟩
          · -- Case `inU t.1 = true`: `projV f t = 0`, compare `β(σ f) t` with `σ(β(π_V f)) t`
            have hprojV : projV r (m + 2) f t = 0 := by simp [projV, maskMap, hv]
            simp only [Pi.add_apply, hprojV, zero_add, sigmaBeta, LinearMap.comp_apply]
            unfold inU at hu
            by_cases hne : (extremeFinset t.1).Nonempty
            · have hu_orig : inU t.1 = true := by unfold inU; exact hu
              simp only [dite_eq_left hne] at hu
              let j₀ := (extremeFinset t.1).min' hne
              simp only [betaMap, sigmaMap, projV, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
              rw [dite_eq_left hu_orig]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              have hsig_eq : sigmaFlip t.1 = flipPair j₀ t.1 := by
                unfold sigmaFlip; rw [dite_eq_left hne]
              have hz₀_not : ¬ isZeroSlot t.1 j₀ = true := fun hz =>
                not_isZeroSlot_and_isFullSlot ⟨hz, hu⟩
              have hz₀_sig : isZeroSlot (sigmaFlip t.1) j₀ = true := by
                rw [hsig_eq]; exact isZeroSlot_flipPair_same_of_full hu
              have hback₀ : flipPair j₀ (sigmaFlip t.1) = t.1 := by
                rw [hsig_eq, flipPair_involutive]
              have hterm₀_L :
                  (if hz : isZeroSlot t.1 j₀ = true then
                    if hu' : inU (flipPair j₀ t.1) = true then
                      f ⟨sigmaFlip (flipPair j₀ t.1), by
                        have hbw := bweight_sigmaFlip_of_inU hu'
                        have hbw2 := bweight_flipPair_of_zero hz
                        omega⟩
                    else 0
                  else 0) = 0 := by
                simp [dite_eq_right hz₀_not]
              have hterm₀_R :
                  (if hz : isZeroSlot (sigmaFlip t.1) j₀ = true then
                    if inV (flipPair j₀ (sigmaFlip t.1)) = true then
                      f ⟨flipPair j₀ (sigmaFlip t.1), by
                        have hbw := bweight_sigmaFlip_of_inU hu_orig
                        have hbw2 := bweight_flipPair_of_zero hz
                        omega⟩
                    else 0
                  else 0) = 0 := by
                simp [dite_eq_left hz₀_sig, hback₀, hv]
              rw [hterm₀_L, hterm₀_R, zero_add, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
              have hz_eq : isZeroSlot (sigmaFlip t.1) j = isZeroSlot t.1 j := by
                rw [hsig_eq]; exact isZeroSlot_flipPair_of_ne hj_ne t.1
              by_cases hz : isZeroSlot t.1 j = true
              · have hz' : isZeroSlot (sigmaFlip t.1) j = true := hz_eq.trans hz
                have hne_j : (extremeFinset (flipPair j t.1)).Nonempty := by
                  rwa [extremeFinset_flipPair]
                have hmin_j : (extremeFinset (flipPair j t.1)).min' hne_j = j₀ := by
                  congr 1; exact extremeFinset_flipPair j t.1
                have hu_j : inU (flipPair j t.1) = true := by
                  unfold inU
                  rw [dite_eq_left hne_j, hmin_j, isFullSlot_flipPair_of_ne hj_ne.symm]
                  exact hu
                have hcomm_st : sigmaFlip (flipPair j t.1) = flipPair j (sigmaFlip t.1) := by
                  calc
                    sigmaFlip (flipPair j t.1) = flipPair j₀ (flipPair j t.1) := by
                      unfold sigmaFlip; rw [dite_eq_left hne_j, hmin_j]
                    _ = flipPair j (flipPair j₀ t.1) := flipPair_comm hj_ne.symm t.1
                    _ = flipPair j (sigmaFlip t.1) := by rw [hsig_eq]
                have hv_j : inV (flipPair j (sigmaFlip t.1)) = true := by
                  rw [← hcomm_st]
                  exact inV_sigmaFlip_of_inU hu_j
                simp only [dite_eq_left hz, dite_eq_left hu_j, dite_eq_left hz', hv_j, ↓reduceIte]
                congr 1
                apply Subtype.ext
                exact hcomm_st
              · have hz' : ¬ isZeroSlot (sigmaFlip t.1) j = true := by rwa [hz_eq]
                rw [dite_eq_right hz, dite_eq_right hz']
            · simp [hne] at hu
          · -- Case `inV t.1 = true`: `sigmaBeta f t = 0`
            have hsb : sigmaBeta r (m + 2) f t = 0 := by
              simp [sigmaBeta, sigmaMap, hu]
            simp [hsb, projV, maskMap, hv, (hpoint (m + 2) f t).1 hv]
          · -- Case `inW t.1 = true`: both `projV` and `sigmaBeta` vanish at `t`
            have hsb : sigmaBeta r (m + 2) f t = 0 := by
              simp [sigmaBeta, sigmaMap, hu]
            simp [hsb, projV, maskMap, hv, (hpoint (m + 2) f t).2 hw]

private lemma projV_betaMap_sigmaMap {r q : ℕ} (f : KIdx (2 * r) q → A) :
    projV r q (betaMap r q (sigmaMap r q f)) = projV r q f := by
  rw [betaMap_apply_sigmaMap, map_add, projV_sigmaBeta, add_zero]
  funext s
  simp only [projV, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hv : inV s.1 = true <;> simp [hv]

private lemma sigmaMap_betaMap_sigmaMap {r q : ℕ} (f : KIdx (2 * r) q → A) :
    sigmaMap r q (betaMap r q (sigmaMap r q f)) = sigmaMap r q f := by
  rw [← sigmaMap_projV (betaMap r q (sigmaMap r q f)), projV_betaMap_sigmaMap, sigmaMap_projV]

/-- Characteristic-two boundary cancellation on `V`: `β(σ(β(π_V f))) = β(π_V f)`, so
`β(a_{VW}) + β(σ(β(a_{VW}))) = 0` for every `VW`-supported vector `a_{VW}`! -/
private lemma betaMap_apply_sigmaBeta (hchar : (2 : A) = 0) {r q : ℕ}
    (f : KIdx (2 * r) (q + 2) → A) :
    betaMap r q (sigmaBeta r (q + 2) f) = betaMap r q (projV r (q + 2) f) := by
  have hzero : betaMap r q (betaMap r (q + 2) (sigmaMap r (q + 2) f)) = 0 :=
    LinearMap.congr_fun (betaMap_comp_betaMap hchar r q) (sigmaMap r (q + 2) f)
  rw [betaMap_apply_sigmaMap, map_add] at hzero
  funext t
  have hz0 := congr_fun hzero t
  simp only [Pi.add_apply, Pi.zero_apply] at hz0
  calc
    betaMap r q (sigmaBeta r (q + 2) f) t =
        betaMap r q (projV r (q + 2) f) t +
          (betaMap r q (projV r (q + 2) f) t + betaMap r q (sigmaBeta r (q + 2) f) t) := by
      rw [← add_assoc, charTwo_add_self hchar, zero_add]
    _ = betaMap r q (projV r (q + 2) f) t + 0 := by rw [hz0]
    _ = betaMap r q (projV r (q + 2) f) t := add_zero _

end SymplecticLinearOperators

/-! ### Symplectic-Koszul Extension `E`, 1-Step Splitting Homotopy, and Minimal Retract `G` -/

section SymplecticKoszulRetract

variable {A : Type*} [CommRing A]

private def EIdx (r : ℕ) : ℕ → Type
  | 0 => KIdx (2 * r) 0
  | i + 1 => KIdx (2 * r) (i + 1) ⊕ KIdx (2 * r) i

private instance eIdxFintype (r i : ℕ) : Fintype (EIdx r i) := by
  cases i with
  | zero => dsimp [EIdx]; infer_instance
  | succ n => dsimp [EIdx]; infer_instance

private instance eIdxDecEq (r i : ℕ) : DecidableEq (EIdx r i) := by
  cases i with
  | zero => dsimp [EIdx]; infer_instance
  | succ n => dsimp [EIdx]; infer_instance

private def fstE {r i : ℕ} (v : EIdx r (i + 1) → A) : KIdx (2 * r) (i + 1) → A :=
  fun s => v (Sum.inl s)

private def sndE {r i : ℕ} (v : EIdx r (i + 1) → A) : KIdx (2 * r) i → A :=
  fun t => v (Sum.inr t)

private def pairE {r i : ℕ} (a : KIdx (2 * r) (i + 1) → A) (b : KIdx (2 * r) i → A) :
    EIdx r (i + 1) → A :=
  Sum.elim a b

omit [CommRing A] in
@[simp]
private lemma fstE_pairE {r i : ℕ} (a : KIdx (2 * r) (i + 1) → A) (b : KIdx (2 * r) i → A) :
    fstE (pairE a b) = a := rfl

omit [CommRing A] in
@[simp]
private lemma sndE_pairE {r i : ℕ} (a : KIdx (2 * r) (i + 1) → A) (b : KIdx (2 * r) i → A) :
    sndE (pairE a b) = b := rfl

omit [CommRing A] in
@[simp]
private lemma pairE_fstE_sndE {r i : ℕ} (v : EIdx r (i + 1) → A) :
    pairE (fstE v) (sndE v) = v := by
  funext x
  cases x <;> rfl

private lemma pairE_add {r i : ℕ}
    (a₁ a₂ : KIdx (2 * r) (i + 1) → A) (b₁ b₂ : KIdx (2 * r) i → A) :
    pairE (a₁ + a₂) (b₁ + b₂) = pairE a₁ b₁ + pairE a₂ b₂ := by
  funext x
  cases x <;> rfl

private lemma pairE_zero {r i : ℕ} :
    pairE (0 : KIdx (2 * r) (i + 1) → A) (0 : KIdx (2 * r) i → A) = 0 := by
  funext x
  cases x <;> rfl

private lemma pairE_smul {r i : ℕ} (c : A)
    (a : KIdx (2 * r) (i + 1) → A) (b : KIdx (2 * r) i → A) :
    pairE (c • a) (c • b) = c • pairE a b := by
  funext x
  cases x <;> rfl

private def extDiff {r : ℕ} (x : Fin (2 * r) → A) :
    ∀ i : ℕ, (EIdx r (i + 1) → A) →ₗ[A] (EIdx r i → A)
  | 0 =>
      { toFun := fun v => koszulDiff x 0 (fstE v)
        map_add' := fun u v => by
          change koszulDiff x 0 (fstE u + fstE v) = koszulDiff x 0 (fstE u) + koszulDiff x 0 (fstE v)
          rw [map_add]
        map_smul' := fun c v => by
          change koszulDiff x 0 (c • fstE v) = _
          rw [LinearMap.map_smul]; rfl }
  | n + 1 =>
      { toFun := fun v =>
          pairE (koszulDiff x (n + 1) (fstE v))
            (betaMap r n (fstE v) + koszulDiff x n (sndE v))
        map_add' := fun u v => by
          have hf : fstE (u + v) = fstE u + fstE v := rfl
          have hs : sndE (u + v) = sndE u + sndE v := rfl
          rw [hf, hs, map_add, map_add, map_add, ← pairE_add]
          congr 1
          ext t
          simp only [Pi.add_apply]
          ring
        map_smul' := fun c v => by
          have hf : fstE (c • v) = c • fstE v := rfl
          have hs : sndE (c • v) = c • sndE v := rfl
          rw [hf, hs, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← smul_add,
            pairE_smul]
          rfl }

private lemma extDiff_comp_extDiff {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (extDiff x i).comp (extDiff x (i + 1)) = 0 := by
  apply LinearMap.ext; intro v; funext idx
  cases i with
  | zero =>
      change koszulDiff x 0 (koszulDiff x 1 (fstE v)) idx = 0
      have h := LinearMap.congr_fun (koszulDiff_comp_koszulDiff hchar x 0) (fstE v)
      exact congr_fun h idx
  | succ n =>
      cases idx with
      | inl s =>
          change koszulDiff x (n + 1) (koszulDiff x (n + 2) (fstE v)) s = 0
          have h := LinearMap.congr_fun (koszulDiff_comp_koszulDiff hchar x (n + 1)) (fstE v)
          exact congr_fun h s
      | inr t =>
          change (betaMap r n (koszulDiff x (n + 2) (fstE v)) +
            koszulDiff x n (betaMap r (n + 1) (fstE v) + koszulDiff x (n + 1) (sndE v))) t = 0
          rw [map_add]
          have hcomm := LinearMap.congr_fun (koszulDiff_comp_betaMap x n) (fstE v)
          have hdd := LinearMap.congr_fun (koszulDiff_comp_koszulDiff hchar x n) (sndE v)
          dsimp at hcomm hdd
          rw [hdd, add_zero, hcomm]
          simp only [Pi.add_apply]
          exact charTwo_add_self hchar _

private abbrev extIdxComplex {r : ℕ} (hchar : (2 : A) = 0) (x : Fin (2 * r) → A) :
    IndexedFreeComplex A where
  Idx := EIdx r
  instFintype := eIdxFintype r
  instDecEq := eIdxDecEq r
  diff := extDiff x
  diff_comp_diff := extDiff_comp_extDiff hchar x

/-- Single-step splitting homotopy `h_i : E_i → E_{i+1}` defined by `h_0 = 0` and
`h_{n+1}(a, b) = (σ(b), 0)`. -/
private def extHomotopy (r : ℕ) :
    ∀ i : ℕ, (EIdx r i → A) →ₗ[A] (EIdx r (i + 1) → A)
  | 0 => 0
  | n + 1 =>
      { toFun := fun v => pairE (sigmaMap r n (sndE v)) 0
        map_add' := fun u v => by
          have hs : sndE (u + v) = sndE u + sndE v := rfl
          rw [hs, map_add, ← pairE_add, add_zero]
        map_smul' := fun c v => by
          have hs : sndE (c • v) = c • sndE v := rfl
          rw [hs, LinearMap.map_smul, ← pairE_smul, smul_zero]
          rfl }

private lemma extHomotopy_comp_extHomotopy (r i : ℕ) :
    (extHomotopy (A := A) r (i + 1)).comp (extHomotopy r i) = 0 := by
  apply LinearMap.ext; intro v; funext idx
  cases i with
  | zero => simp [extHomotopy]
  | succ n =>
      change pairE (sigmaMap r (n + 1) (sndE (pairE (sigmaMap r n (sndE v)) 0))) 0 idx = 0
      rw [sndE_pairE, map_zero, pairE_zero]
      rfl

private lemma extHomotopy_diff_homotopy {r : ℕ} (x : Fin (2 * r) → A) (i : ℕ) :
    (extHomotopy r i).comp ((extDiff x i).comp (extHomotopy r i)) = extHomotopy r i := by
  apply LinearMap.ext; intro v; funext idx
  cases i with
  | zero => simp [extHomotopy]
  | succ n =>
      change pairE (sigmaMap r n
        (betaMap r n (sigmaMap r n (sndE v)) + koszulDiff x n 0)) 0 idx =
        pairE (sigmaMap r n (sndE v)) 0 idx
      rw [map_zero, add_zero, sigmaMap_betaMap_sigmaMap]

private def extNullQ {r : ℕ} (x : Fin (2 * r) → A) :
    ∀ i : ℕ, (EIdx r i → A) →ₗ[A] (EIdx r i → A)
  | 0 => (extDiff x 0).comp (extHomotopy r 0)
  | n + 1 =>
      (extDiff x (n + 1)).comp (extHomotopy r (n + 1)) +
        (extHomotopy r n).comp (extDiff x n)

private def extProjP {r : ℕ} (x : Fin (2 * r) → A) (i : ℕ) :
    (EIdx r i → A) →ₗ[A] (EIdx r i → A) :=
  LinearMap.id + extNullQ x i

private lemma extNullQ_zero_eq_zero {r : ℕ} (x : Fin (2 * r) → A) :
    extNullQ x 0 = 0 := by
  apply LinearMap.ext; intro v; funext idx
  simp [extNullQ, extHomotopy]

private lemma extProjP_zero_eq_id {r : ℕ} (x : Fin (2 * r) → A) :
    extProjP x 0 = LinearMap.id := by
  simp [extProjP, extNullQ_zero_eq_zero]

private lemma extNullQ_comp_self {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (extNullQ x i).comp (extNullQ x i) = extNullQ x i := by
  cases i with
  | zero => simp [extNullQ_zero_eq_zero]
  | succ n =>
      apply LinearMap.ext; intro v; funext idx
      have hDD_up := LinearMap.congr_fun (extDiff_comp_extDiff hchar x n)
        (extHomotopy r (n + 1) v)
      have hhh_down : extHomotopy r (n + 1) (extHomotopy r n (extDiff x n v)) = 0 :=
        LinearMap.congr_fun (extHomotopy_comp_extHomotopy r n) (extDiff x n v)
      have hhdh_up : extHomotopy r (n + 1)
          (extDiff x (n + 1) (extHomotopy r (n + 1) v)) = extHomotopy r (n + 1) v :=
        LinearMap.congr_fun (extHomotopy_diff_homotopy x (n + 1)) v
      have hdh_down : extHomotopy r n
          (extDiff x n (extHomotopy r n (extDiff x n v))) =
          extHomotopy r n (extDiff x n v) :=
        LinearMap.congr_fun (extHomotopy_diff_homotopy x n) (extDiff x n v)
      dsimp [extNullQ] at hDD_up ⊢
      change (extDiff x (n + 1) (extHomotopy r (n + 1)
          (extDiff x (n + 1) (extHomotopy r (n + 1) v) + extHomotopy r n (extDiff x n v))) +
        extHomotopy r n (extDiff x n
          (extDiff x (n + 1) (extHomotopy r (n + 1) v) + extHomotopy r n (extDiff x n v)))) idx = _
      rw [map_add, hhdh_up, hhh_down, add_zero, map_add, hDD_up, zero_add, hdh_down]
      rfl

private lemma extProjP_comp_self {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (extProjP x i).comp (extProjP x i) = extProjP x i := by
  apply LinearMap.ext; intro v; funext idx
  have hQQ := LinearMap.congr_fun (extNullQ_comp_self hchar x i) v
  simp only [extProjP, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add] at hQQ ⊢
  rw [hQQ]
  simp only [Pi.add_apply]
  have hcancel : extNullQ x i v idx + extNullQ x i v idx = 0 :=
    charTwo_add_self hchar _
  calc
    (v idx + extNullQ x i v idx) + (extNullQ x i v idx + extNullQ x i v idx) =
        (v idx + extNullQ x i v idx) + 0 := by rw [hcancel]
    _ = v idx + extNullQ x i v idx := add_zero _

private lemma extDiff_comp_extProjP {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (extDiff x i).comp (extProjP x (i + 1)) = (extProjP x i).comp (extDiff x i) := by
  apply LinearMap.ext; intro v; funext idx
  have hDD_hi := LinearMap.congr_fun (extDiff_comp_extDiff hchar x i)
    (extHomotopy r (i + 1) v)
  dsimp at hDD_hi
  cases i with
  | zero =>
      have h0 : extHomotopy (A := A) r 0 = 0 := rfl
      dsimp [extProjP, extNullQ]
      rw [h0]
      simp only [LinearMap.zero_apply, map_zero, map_add, hDD_hi, Pi.add_apply, Pi.zero_apply,
        add_zero]
  | succ n =>
      have hDD_lo := LinearMap.congr_fun (extDiff_comp_extDiff hchar x n) v
      dsimp at hDD_lo
      dsimp [extProjP, extNullQ]
      rw [map_add, map_add, hDD_hi, zero_add, hDD_lo, map_zero]
      simp only [Pi.add_apply, Pi.zero_apply, add_zero]

/-- Basis index family `GIdx r` of the minimal Schur-complement retract `G^{(2r)}`:
`G_0 = V_0 ⊕ W_0`, `G_{i+1} = (V_{i+1} ⊕ W_{i+1}) ⊕ (U_i ⊕ W_i)`. -/
private def GIdx (r : ℕ) : ℕ → Type
  | 0 => { s : KIdx (2 * r) 0 // inVW s.1 = true }
  | i + 1 =>
      { s : KIdx (2 * r) (i + 1) // inVW s.1 = true } ⊕
        { t : KIdx (2 * r) i // inUW t.1 = true }

private instance gIdxFintype (r i : ℕ) : Fintype (GIdx r i) := by
  cases i with
  | zero => dsimp [GIdx]; infer_instance
  | succ n => dsimp [GIdx]; infer_instance

private instance gIdxDecEq (r i : ℕ) : DecidableEq (GIdx r i) := by
  cases i with
  | zero => dsimp [GIdx]; infer_instance
  | succ n => dsimp [GIdx]; infer_instance

private lemma gIdx_isEmpty_of_gt (r : ℕ) {i : ℕ} (hi : 2 * r + 1 < i) :
    IsEmpty (GIdx r i) := by
  cases i with
  | zero => omega
  | succ n =>
      dsimp [GIdx]
      have hEmpL : IsEmpty (KIdx (2 * r) (n + 1)) := kIdx_isEmpty_of_gt (by omega)
      have hEmpR : IsEmpty (KIdx (2 * r) n) := kIdx_isEmpty_of_gt (by omega)
      exact ⟨fun x => by
        cases x with
        | inl s => exact hEmpL.elim s.1
        | inr t => exact hEmpR.elim t.1⟩

private def restrictVW {r q : ℕ} :
    (KIdx (2 * r) q → A) →ₗ[A] ({ s : KIdx (2 * r) q // inVW s.1 = true } → A) where
  toFun f s := f s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extendVW {r q : ℕ} :
    ({ s : KIdx (2 * r) q // inVW s.1 = true } → A) →ₗ[A] (KIdx (2 * r) q → A) where
  toFun g s := if h : inVW s.1 = true then g ⟨s, h⟩ else 0
  map_add' g₁ g₂ := by
    funext s; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c g := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private def restrictUW {r q : ℕ} :
    (KIdx (2 * r) q → A) →ₗ[A] ({ t : KIdx (2 * r) q // inUW t.1 = true } → A) where
  toFun f t := f t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extendUW {r q : ℕ} :
    ({ t : KIdx (2 * r) q // inUW t.1 = true } → A) →ₗ[A] (KIdx (2 * r) q → A) where
  toFun g t := if h : inUW t.1 = true then g ⟨t, h⟩ else 0
  map_add' g₁ g₂ := by
    funext t; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c g := by
    funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp]
private lemma restrictVW_extendVW {r q : ℕ}
    (g : { s : KIdx (2 * r) q // inVW s.1 = true } → A) :
    restrictVW (extendVW g) = g := by
  funext ⟨s, hs⟩
  simp [restrictVW, extendVW, hs]

@[simp]
private lemma extendVW_restrictVW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    extendVW (restrictVW f) = projVW r q f := by
  funext s
  simp only [extendVW, restrictVW, projVW, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : inVW s.1 = true <;> simp [h]

@[simp]
private lemma restrictUW_extendUW {r q : ℕ}
    (g : { t : KIdx (2 * r) q // inUW t.1 = true } → A) :
    restrictUW (extendUW g) = g := by
  funext ⟨t, ht⟩
  simp [restrictUW, extendUW, ht]

@[simp]
private lemma extendUW_restrictUW {r q : ℕ} (f : KIdx (2 * r) q → A) :
    extendUW (restrictUW f) = projUW r q f := by
  funext t
  simp only [extendUW, restrictUW, projUW, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : inUW t.1 = true <;> simp [h]

@[simp]
private lemma projU_extendVW {r q : ℕ}
    (g : { s : KIdx (2 * r) q // inVW s.1 = true } → A) :
    projU r q (extendVW g) = 0 := by
  funext s
  change (if inU s.1 = true then (if h : inVW s.1 = true then g ⟨s, h⟩ else 0) else 0) = 0
  unfold inVW
  rcases Bool.dichotomy (inU s.1) with h | h <;> simp [h]

@[simp]
private lemma projV_extendUW {r q : ℕ}
    (g : { t : KIdx (2 * r) q // inUW t.1 = true } → A) :
    projV r q (extendUW g) = 0 := by
  funext t
  change (if inV t.1 = true then (if h : inUW t.1 = true then g ⟨t, h⟩ else 0) else 0) = 0
  unfold inUW
  rcases Bool.dichotomy (inV t.1) with h | h <;> simp [h]

private def rawProj (r : ℕ) : ∀ i : ℕ, (EIdx r i → A) →ₗ[A] (GIdx r i → A)
  | 0 => restrictVW
  | n + 1 =>
      { toFun := fun v => Sum.elim (restrictVW (fstE v)) (restrictUW (sndE v))
        map_add' := fun u v => by funext idx; cases idx <;> rfl
        map_smul' := fun c v => by funext idx; cases idx <;> rfl }

private def rawIncl (r : ℕ) : ∀ i : ℕ, (GIdx r i → A) →ₗ[A] (EIdx r i → A)
  | 0 => extendVW
  | n + 1 =>
      { toFun := fun g =>
          pairE (extendVW (fun s => g (Sum.inl s))) (extendUW (fun t => g (Sum.inr t)))
        map_add' := fun g₁ g₂ => by
          funext idx
          cases idx with
          | inl s =>
              have hL : (fun s' => (g₁ + g₂) (Sum.inl s')) =
                  (fun s' => g₁ (Sum.inl s')) + (fun s' => g₂ (Sum.inl s')) := rfl
              change extendVW (fun s' => (g₁ + g₂) (Sum.inl s')) s =
                extendVW (fun s' => g₁ (Sum.inl s')) s +
                  extendVW (fun s' => g₂ (Sum.inl s')) s
              rw [hL, map_add]
              rfl
          | inr t =>
              have hR : (fun t' => (g₁ + g₂) (Sum.inr t')) =
                  (fun t' => g₁ (Sum.inr t')) + (fun t' => g₂ (Sum.inr t')) := rfl
              change extendUW (fun t' => (g₁ + g₂) (Sum.inr t')) t =
                extendUW (fun t' => g₁ (Sum.inr t')) t +
                  extendUW (fun t' => g₂ (Sum.inr t')) t
              rw [hR, map_add]
              rfl
        map_smul' := fun c g => by
          funext idx
          cases idx with
          | inl s =>
              have hL : (fun s' => (c • g) (Sum.inl s')) =
                  c • (fun s' => g (Sum.inl s')) := rfl
              change extendVW (fun s' => (c • g) (Sum.inl s')) s =
                c * extendVW (fun s' => g (Sum.inl s')) s
              rw [hL, LinearMap.map_smul]
              rfl
          | inr t =>
              have hR : (fun t' => (c • g) (Sum.inr t')) =
                  c • (fun t' => g (Sum.inr t')) := rfl
              change extendUW (fun t' => (c • g) (Sum.inr t')) t =
                c * extendUW (fun t' => g (Sum.inr t')) t
              rw [hR, LinearMap.map_smul]
              rfl }

@[simp]
private lemma rawProj_rawIncl (r i : ℕ) (g : GIdx r i → A) :
    rawProj r i (rawIncl r i g) = g := by
  cases i with
  | zero => exact restrictVW_extendVW g
  | succ n =>
      funext idx
      cases idx with
      | inl s =>
          change restrictVW (extendVW (fun s' => g (Sum.inl s'))) s = g (Sum.inl s)
          rw [restrictVW_extendVW]
      | inr t =>
          change restrictUW (extendUW (fun t' => g (Sum.inr t'))) t = g (Sum.inr t)
          rw [restrictUW_extendUW]

private def sdrProj {r : ℕ} (x : Fin (2 * r) → A) (i : ℕ) :
    (EIdx r i → A) →ₗ[A] (GIdx r i → A) :=
  (rawProj r i).comp (extProjP x i)

private def sdrIncl {r : ℕ} (x : Fin (2 * r) → A) (i : ℕ) :
    (GIdx r i → A) →ₗ[A] (EIdx r i → A) :=
  (extProjP x i).comp (rawIncl r i)

private lemma sndE_extProjP_projV_eq_zero {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (n : ℕ) (v : EIdx r (n + 1) → A) :
    projV r n (sndE (extProjP x (n + 1) v)) = 0 := by
  have hsnd : sndE (extProjP x (n + 1) v) =
      sndE v + betaMap r n (sigmaMap r n (sndE v)) := by
    cases n with
    | zero =>
        have h0 : extHomotopy (A := A) r 0 = 0 := rfl
        funext t
        change (v + (extDiff x 1 (extHomotopy r 1 v) + extHomotopy r 0 (extDiff x 0 v))) (Sum.inr t) =
          v (Sum.inr t) + betaMap r 0 (sigmaMap r 0 (sndE v)) t
        rw [h0, LinearMap.zero_apply, add_zero]
        change v (Sum.inr t) + (betaMap r 0 (sigmaMap r 0 (sndE v)) + koszulDiff x 0 0) t = _
        rw [map_zero, add_zero]
    | succ m =>
        funext t
        change v (Sum.inr t) + ((betaMap r (m + 1) (sigmaMap r (m + 1) (sndE v)) +
          koszulDiff x (m + 1) 0) t + 0) =
          v (Sum.inr t) + betaMap r (m + 1) (sigmaMap r (m + 1) (sndE v)) t
        rw [add_zero, map_zero, add_zero]
  rw [hsnd, betaMap_apply_sigmaMap, map_add, map_add, projV_sigmaBeta, add_zero]
  funext t
  have hvv : projV r n (projV r n (sndE v)) t = projV r n (sndE v) t := by
    simp only [projV, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hv : inV t.1 = true <;> simp [hv]
  simp only [Pi.add_apply, hvv, Pi.zero_apply]
  exact charTwo_add_self hchar _

private lemma extProjP_kill_projU_left {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (n : ℕ) (a : KIdx (2 * r) (n + 1) → A) :
    extProjP x (n + 1) (pairE (projU r (n + 1) a) 0) = 0 := by
  cases n with
  | zero =>
      rw [projU_one_degree, pairE_zero, map_zero]
  | succ m =>
      have hhom : extHomotopy r (m + 2) (pairE (projU r (m + 2) a) 0) = 0 := by
        change pairE (sigmaMap r (m + 1) 0) 0 = 0
        rw [map_zero, pairE_zero]
      have hlow : extHomotopy r (m + 1) (extDiff x (m + 1) (pairE (projU r (m + 2) a) 0)) =
          pairE (projU r (m + 2) a) 0 := by
        change pairE (sigmaMap r m (betaMap r m (projU r (m + 2) a) + koszulDiff x m 0)) 0 = _
        rw [map_zero, add_zero]
        congr 1
        funext u
        by_cases hu : inU u.1 = true
        · have hv_sig : inV (sigmaFlip u.1) = true := inV_sigmaFlip_of_inU hu
          let t₀ : KIdx (2 * r) m := ⟨sigmaFlip u.1, by
            have hbw := bweight_sigmaFlip_of_inU hu
            omega⟩
          have hsigma_t₀ : sigmaFlip t₀.1 = u.1 := sigmaFlip_involutive u.1
          -- Evaluate `betaMap` at `t₀` on `projU a`: only the `minExtreme` slot `j₀` contributes!
          simp only [sigmaMap, projU, maskMap, LinearMap.coe_mk, AddHom.coe_mk,
            hu, ↓reduceDIte, ↓reduceIte]
          change betaMap r m (projU r (m + 2) a) t₀ = a u
          have hv_t₀ : inV t₀.1 = true := hv_sig
          unfold inV at hv_t₀
          by_cases hne : (extremeFinset t₀.1).Nonempty
          · rw [dite_eq_left hne] at hv_t₀
            let j₀ := (extremeFinset t₀.1).min' hne
            simp only [betaMap, projU, maskMap, LinearMap.coe_mk, AddHom.coe_mk]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hrest : ∑ j ∈ Finset.univ.erase j₀,
                (if hz : isZeroSlot t₀.1 j = true then
                  if inU (flipPair j t₀.1) = true then
                    a ⟨flipPair j t₀.1, by rw [bweight_flipPair_of_zero hz, t₀.2]⟩
                  else 0
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hj_ne : j₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
              by_cases hz : isZeroSlot t₀.1 j = true
              · have hne' : (extremeFinset (flipPair j t₀.1)).Nonempty := by
                  rwa [extremeFinset_flipPair]
                have hmin' : (extremeFinset (flipPair j t₀.1)).min' hne' = j₀ := by
                  congr 1; exact extremeFinset_flipPair j t₀.1
                have hz' : isZeroSlot (flipPair j t₀.1) j₀ = true := by
                  rw [isZeroSlot_flipPair_of_ne hj_ne]; exact hv_t₀
                have hu_false : inU (flipPair j t₀.1) = false := by
                  unfold inU
                  rw [dite_eq_left hne', hmin']
                  cases hf : isFullSlot (flipPair j t₀.1) j₀
                  · rfl
                  · exact False.elim (not_isZeroSlot_and_isFullSlot ⟨hz', hf⟩)
                simp [dite_eq_left hz, hu_false]
              · simp [dite_eq_right hz]
            rw [hrest, add_zero]
            have hflip_j₀ : flipPair j₀ t₀.1 = u.1 := by
              have hsig_t₀ : sigmaFlip t₀.1 = flipPair j₀ t₀.1 := by
                unfold sigmaFlip; rw [dite_eq_left hne]
              rw [← hsig_t₀, hsigma_t₀]
            rw [dite_eq_left hv_t₀]
            simp only [hflip_j₀, hu, ↓reduceIte]
          · rw [dite_eq_right hne] at hv_t₀
            cases hv_t₀
        · simp [sigmaMap, projU, maskMap, hu]
      change pairE (projU r (m + 2) a) 0 +
        (extDiff x (m + 2) (extHomotopy r (m + 2) (pairE (projU r (m + 2) a) 0)) +
          extHomotopy r (m + 1) (extDiff x (m + 1) (pairE (projU r (m + 2) a) 0))) = 0
      rw [hhom, map_zero, zero_add, hlow]
      funext idx
      exact charTwo_add_self hchar _

private lemma sdrProj_comp_sdrIncl {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (sdrProj x i).comp (sdrIncl x i) = LinearMap.id := by
  have hPP : (extProjP x i).comp ((extProjP x i).comp (rawIncl r i)) =
      (extProjP x i).comp (rawIncl r i) := by
    rw [← LinearMap.comp_assoc, extProjP_comp_self hchar x i]
  have hcollapse : (sdrProj x i).comp (sdrIncl x i) =
      (rawProj r i).comp ((extProjP x i).comp (rawIncl r i)) := by
    unfold sdrProj sdrIncl
    rw [LinearMap.comp_assoc, hPP]
  rw [hcollapse]
  apply LinearMap.ext; intro g; funext idx
  cases i with
  | zero =>
      change rawProj r 0 (extProjP x 0 (rawIncl r 0 g)) idx = g idx
      rw [extProjP_zero_eq_id]
      exact congr_fun (rawProj_rawIncl r 0 g) idx
  | succ n =>
      let aVW := extendVW (fun s => g (Sum.inl s))
      let bUW := extendUW (fun t => g (Sum.inr t))
      have hhom_top : extHomotopy r (n + 1) (pairE aVW bUW) = 0 := by
        change pairE (sigmaMap r n bUW) 0 = 0
        rw [← sigmaMap_projV, projV_extendUW, map_zero, pairE_zero]
      cases n with
      | zero =>
          change rawProj r (0 + 1) (pairE aVW bUW +
            (extDiff x (0 + 1) (extHomotopy r (0 + 1) (pairE aVW bUW)) + 0)) idx = g idx
          rw [hhom_top, map_zero, add_zero, add_zero]
          exact congr_fun (rawProj_rawIncl r (0 + 1) g) idx
      | succ m =>
          change rawProj r (m + 2) (pairE aVW bUW +
            (extDiff x (m + 2) (extHomotopy r (m + 2) (pairE aVW bUW)) +
              extHomotopy r (m + 1) (extDiff x (m + 1) (pairE aVW bUW)))) idx = g idx
          rw [hhom_top, map_zero, zero_add]
          let c := betaMap r m aVW + koszulDiff x m bUW
          have hlow : extHomotopy r (m + 1) (extDiff x (m + 1) (pairE aVW bUW)) =
              pairE (sigmaMap r m c) 0 := rfl
          rw [hlow, ← pairE_add, add_zero]
          cases idx with
          | inl s =>
              change (aVW + sigmaMap r m c) s.1 = g (Sum.inl s)
              have hsig_zero : sigmaMap r m c s.1 = 0 := by
                have hs_vw : inVW s.1.1 = true := s.2
                have hu_false : inU s.1.1 = false := by
                  unfold inVW at hs_vw
                  cases h : inU s.1.1 <;> simp [h] at hs_vw ⊢
                simp [sigmaMap, hu_false]
              simp only [Pi.add_apply, hsig_zero, add_zero]
              exact congr_fun (restrictVW_extendVW (fun s' => g (Sum.inl s'))) s
          | inr t =>
              exact congr_fun (restrictUW_extendUW (fun t' => g (Sum.inr t'))) t

private lemma sdrIncl_comp_sdrProj {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (sdrIncl x i).comp (sdrProj x i) = extProjP x i := by
  apply LinearMap.ext; intro v; funext idx
  cases i with
  | zero =>
      dsimp [EIdx] at v idx
      simp only [sdrIncl, sdrProj, extProjP_zero_eq_id]
      change extendVW (restrictVW v) idx = v idx
      rw [extendVW_restrictVW, projVW_zero_degree]
  | succ n =>
      set w := extProjP x (n + 1) v
      have hw_idem : extProjP x (n + 1) w = w :=
        LinearMap.congr_fun (extProjP_comp_self hchar x (n + 1)) v
      have hsnd_V : projV r n (sndE w) = 0 :=
        sndE_extProjP_projV_eq_zero hchar x n v
      have hsnd_UW : projUW r n (sndE w) = sndE w := by
        have h := projV_add_projUW (sndE w)
        rwa [hsnd_V, zero_add] at h
      have hraw : rawIncl r (n + 1) (rawProj r (n + 1) w) =
          pairE (projVW r (n + 1) (fstE w)) (sndE w) := by
        change pairE (extendVW (restrictVW (fstE w))) (extendUW (restrictUW (sndE w))) = _
        rw [extendVW_restrictVW, extendUW_restrictUW, hsnd_UW]
      have hsplit_w : w = pairE (projU r (n + 1) (fstE w)) 0 +
          pairE (projVW r (n + 1) (fstE w)) (sndE w) := by
        rw [← pairE_add, projU_add_projVW, zero_add, pairE_fstE_sndE]
      have hkill : extProjP x (n + 1) (pairE (projU r (n + 1) (fstE w)) 0) = 0 :=
        extProjP_kill_projU_left hchar x n (fstE w)
      change extProjP x (n + 1) (rawIncl r (n + 1) (rawProj r (n + 1) w)) idx = w idx
      rw [hraw]
      have hsum := congr_arg (extProjP x (n + 1)) hsplit_w
      rw [map_add, hkill, zero_add, hw_idem] at hsum
      exact congr_fun hsum.symm idx

private lemma extProjP_comp_sdrIncl {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (extProjP x i).comp (sdrIncl x i) = sdrIncl x i := by
  unfold sdrIncl
  rw [← LinearMap.comp_assoc, extProjP_comp_self hchar x i]

private lemma sdrProj_comp_extProjP {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (sdrProj x i).comp (extProjP x i) = sdrProj x i := by
  unfold sdrProj
  rw [LinearMap.comp_assoc, extProjP_comp_self hchar x i]

private def minRetractDiff {r : ℕ} (x : Fin (2 * r) → A) (i : ℕ) :
    (GIdx r (i + 1) → A) →ₗ[A] (GIdx r i → A) :=
  (sdrProj x i).comp ((extDiff x i).comp (sdrIncl x (i + 1)))

private lemma minRetractDiff_comp_self {r : ℕ} (hchar : (2 : A) = 0)
    (x : Fin (2 * r) → A) (i : ℕ) :
    (minRetractDiff x i).comp (minRetractDiff x (i + 1)) = 0 := by
  apply LinearMap.ext; intro g; funext idx
  have hIP : sdrIncl x (i + 1) (sdrProj x (i + 1)
      (extDiff x (i + 1) (sdrIncl x (i + 2) g))) =
      extProjP x (i + 1) (extDiff x (i + 1) (sdrIncl x (i + 2) g)) :=
    LinearMap.congr_fun (sdrIncl_comp_sdrProj hchar x (i + 1)) _
  have hcomm : extDiff x i (extProjP x (i + 1) (extDiff x (i + 1) (sdrIncl x (i + 2) g))) =
      extProjP x i (extDiff x i (extDiff x (i + 1) (sdrIncl x (i + 2) g))) :=
    LinearMap.congr_fun (extDiff_comp_extProjP hchar x i) _
  have hDD : extDiff x i (extDiff x (i + 1) (sdrIncl x (i + 2) g)) = 0 :=
    LinearMap.congr_fun (extDiff_comp_extDiff hchar x i) _
  change sdrProj x i (extDiff x i
    (sdrIncl x (i + 1) (sdrProj x (i + 1) (extDiff x (i + 1) (sdrIncl x (i + 2) g))))) idx = 0
  rw [hIP, hcomm, hDD, map_zero, map_zero, Pi.zero_apply]

private abbrev minRetractIdxComplex {r : ℕ} (hchar : (2 : A) = 0) (x : Fin (2 * r) → A) :
    IndexedFreeComplex A where
  Idx := GIdx r
  instFintype := gIdxFintype r
  instDecEq := gIdxDecEq r
  diff := minRetractDiff x
  diff_comp_diff := minRetractDiff_comp_self hchar x

private def symplecticKoszulSDR {r : ℕ} (hchar : (2 : A) = 0) (x : Fin (2 * r) → A) :
    IndexedFreeComplex.StrongDeformationRetract
      (extIdxComplex hchar x) (minRetractIdxComplex hchar x) where
  proj := sdrProj x
  incl := sdrIncl x
  homotopy := extHomotopy r
  proj_comp_incl := sdrProj_comp_sdrIncl hchar x
  proj_comm_diff i := by
    apply LinearMap.ext; intro v; funext idx
    have hIP : sdrIncl x (i + 1) (sdrProj x (i + 1) v) = extProjP x (i + 1) v :=
      LinearMap.congr_fun (sdrIncl_comp_sdrProj hchar x (i + 1)) v
    have hDP : extDiff x i (extProjP x (i + 1) v) = extProjP x i (extDiff x i v) :=
      LinearMap.congr_fun (extDiff_comp_extProjP hchar x i) v
    have hPP : sdrProj x i (extProjP x i (extDiff x i v)) = sdrProj x i (extDiff x i v) :=
      LinearMap.congr_fun (sdrProj_comp_extProjP hchar x i) (extDiff x i v)
    change sdrProj x i (extDiff x i v) idx =
      sdrProj x i (extDiff x i (sdrIncl x (i + 1) (sdrProj x (i + 1) v))) idx
    rw [hIP, hDP]
    exact (congr_fun hPP idx).symm
  incl_comm_diff i := by
    apply LinearMap.ext; intro g; funext idx
    have hIP : sdrIncl x i (sdrProj x i (extDiff x i (sdrIncl x (i + 1) g))) =
        extProjP x i (extDiff x i (sdrIncl x (i + 1) g)) :=
      LinearMap.congr_fun (sdrIncl_comp_sdrProj hchar x i)
        (extDiff x i (sdrIncl x (i + 1) g))
    have hDP : extDiff x i (extProjP x (i + 1) (sdrIncl x (i + 1) g)) =
        extProjP x i (extDiff x i (sdrIncl x (i + 1) g)) :=
      LinearMap.congr_fun (extDiff_comp_extProjP hchar x i) (sdrIncl x (i + 1) g)
    have hPI : extProjP x (i + 1) (sdrIncl x (i + 1) g) = sdrIncl x (i + 1) g :=
      LinearMap.congr_fun (extProjP_comp_sdrIncl hchar x (i + 1)) g
    change extDiff x i (sdrIncl x (i + 1) g) idx =
      sdrIncl x i (sdrProj x i (extDiff x i (sdrIncl x (i + 1) g))) idx
    rw [hIP, ← hDP, hPI]
  homotopy_zero v := by
    have hip : sdrIncl x 0 (sdrProj x 0 v) = v := by
      have h := LinearMap.congr_fun (sdrIncl_comp_sdrProj hchar x 0) v
      rw [extProjP_zero_eq_id] at h
      exact h
    rw [hip, sub_self]
    exact ⟨0, map_zero _⟩
  homotopy_pos i v hv := by
    have hip : sdrIncl x (i + 1) (sdrProj x (i + 1) v) = extProjP x (i + 1) v :=
      LinearMap.congr_fun (sdrIncl_comp_sdrProj hchar x (i + 1)) v
    rw [hip]
    change (v + (extDiff x (i + 1) (extHomotopy r (i + 1) v) +
      extHomotopy r i (extDiff x i v))) - v ∈ LinearMap.range (extDiff x (i + 1))
    rw [hv, map_zero, add_zero, add_sub_cancel_left]
    exact ⟨extHomotopy r (i + 1) v, rfl⟩

/-- **Strict Minimality Theorem**: whenever `x j ∈ I` for all `j`, every differential of
`minRetractIdxComplex hchar x` lands in `I`. -/
private theorem minRetract_mem_ideal {r : ℕ} (hchar : (2 : A) = 0)
    {I : Ideal A} {x : Fin (2 * r) → A} (hx : ∀ j : Fin (2 * r), x j ∈ I)
    (i : ℕ) (g : GIdx r (i + 1) → A) (idx : GIdx r i) :
    (minRetractIdxComplex hchar x).diff i g idx ∈ I := by
  have hextP_mem : ∀ (k : ℕ) (w : EIdx r k → A),
      (∀ e, w e ∈ I) → ∀ e, extProjP x k w e ∈ I := by
    intro k w hw
    cases k with
    | zero =>
        intro e
        simpa [extProjP_zero_eq_id] using hw e
    | succ n =>
        intro e
        have htop : ∀ e', extDiff x (n + 1) (extHomotopy r (n + 1) w) e' ∈ I := by
          intro e'
          have hsig : ∀ u, sigmaMap r n (sndE w) u ∈ I :=
            sigmaMap_mem_ideal (fun t => hw (Sum.inr t))
          cases e' with
          | inl s => exact koszulDiff_mem_ideal hx (n + 1) _ s
          | inr t =>
              change betaMap r n (sigmaMap r n (sndE w)) t + koszulDiff x n 0 t ∈ I
              rw [map_zero, Pi.zero_apply, add_zero]
              exact betaMap_mem_ideal hsig t
        have hbot : ∀ e', extHomotopy r n (extDiff x n w) e' ∈ I := by
          cases n with
          | zero => intro e'; simp [extHomotopy]
          | succ m =>
              intro e'
              cases e' with
              | inl u =>
                  change sigmaMap r m
                    (betaMap r m (fstE w) + koszulDiff x m (sndE w)) u ∈ I
                  refine sigmaMap_mem_ideal (fun t => ?_) u
                  exact Ideal.add_mem I
                    (betaMap_mem_ideal (fun s => hw (Sum.inl s)) t)
                    (koszulDiff_mem_ideal hx m (sndE w) t)
              | inr t => exact Ideal.zero_mem I
        exact Ideal.add_mem I (hw e) (Ideal.add_mem I (htop e) (hbot e))
  have hrawProj_mem : ∀ (k : ℕ) (w : EIdx r k → A),
      (∀ e, w e ∈ I) → ∀ c, rawProj r k w c ∈ I := by
    intro k w hw c
    cases k with
    | zero => exact hw c.1
    | succ n =>
        cases c with
        | inl s => exact hw (Sum.inl s.1)
        | inr t => exact hw (Sum.inr t.1)
  change rawProj r i (extProjP x i (extDiff x i (sdrIncl x (i + 1) g))) idx ∈ I
  refine hrawProj_mem i _ (hextP_mem i _ fun e => ?_) idx
  cases i with
  | zero =>
      exact koszulDiff_mem_ideal hx 0 _ e
  | succ n =>
      let aVW := extendVW (fun s => g (Sum.inl s))
      let bUW := extendUW (fun t => g (Sum.inr t))
      have hhom_top : extHomotopy r (n + 2) (pairE aVW bUW) = 0 := by
        change pairE (sigmaMap r (n + 1) bUW) 0 = 0
        rw [← sigmaMap_projV, projV_extendUW, map_zero, pairE_zero]
      have hincl : sdrIncl x (n + 2) g =
          pairE (aVW + sigmaMap r n (betaMap r n aVW + koszulDiff x n bUW)) bUW := by
        change pairE aVW bUW +
          (extDiff x (n + 2) (extHomotopy r (n + 2) (pairE aVW bUW)) +
            extHomotopy r (n + 1) (extDiff x (n + 1) (pairE aVW bUW))) = _
        rw [hhom_top, map_zero, zero_add]
        change pairE aVW bUW + pairE (sigmaMap r n (betaMap r n aVW + koszulDiff x n bUW)) 0 = _
        rw [← pairE_add, add_zero]
      rw [hincl]
      cases e with
      | inl s =>
          exact koszulDiff_mem_ideal hx (n + 1) _ s
      | inr t =>
          change (betaMap r n (aVW + sigmaMap r n (betaMap r n aVW + koszulDiff x n bUW)) +
            koszulDiff x n bUW) t ∈ I
          rw [map_add, map_add, map_add]
          -- Cancel `β(aVW) + β(σ(β(aVW))) = 0` in characteristic 2!
          have ha_split : aVW = projV r (n + 2) aVW + projW r (n + 2) aVW := by
            have h1 := (projU_add_projVW aVW).symm
            rw [projU_extendVW, zero_add, projVW_eq_projV_add_projW] at h1
            exact h1
          have hbeta_a : betaMap r n aVW = betaMap r n (projV r (n + 2) aVW) := by
            conv_lhs => rw [ha_split]
            rw [map_add, betaMap_apply_projW, add_zero]
          have hsig_beta : sigmaMap r n (betaMap r n aVW) = sigmaBeta r (n + 2) aVW := by
            simp [sigmaBeta, hbeta_a]
          have hbeta_sig : betaMap r n (sigmaMap r n (betaMap r n aVW)) =
              betaMap r n (projV r (n + 2) aVW) := by
            rw [hsig_beta]
            exact betaMap_apply_sigmaBeta hchar aVW
          have hcancel : (betaMap r n aVW +
              betaMap r n (sigmaMap r n (betaMap r n aVW))) t = 0 := by
            rw [hbeta_sig, hbeta_a, Pi.add_apply]
            exact charTwo_add_self hchar _
          simp only [Pi.add_apply] at hcancel ⊢
          rw [← add_assoc (betaMap r n aVW t), hcancel, zero_add]
          exact Ideal.add_mem I
            (betaMap_mem_ideal (sigmaMap_mem_ideal (koszulDiff_mem_ideal hx n bUW)) t)
            (koszulDiff_mem_ideal hx n bUW t)

/-! ### Exact Total Betti Rank `2^(2r) + 2^r` and Homology of the Symplectic-Koszul Retract -/

private lemma sum_card_kIdx_filter (r : ℕ) (cond : BState (2 * r) → Bool) (bound : ℕ)
    (hbound : 2 * r < bound) :
    ∑ q ∈ Finset.range bound,
      Fintype.card { s : KIdx (2 * r) q // cond s.1 = true } =
      Fintype.card { s : BState (2 * r) // cond s = true } := by
  let S : Finset (BState (2 * r)) := Finset.univ.filter (fun s => cond s = true)
  have hRHS : Fintype.card { s : BState (2 * r) // cond s = true } = S.card := by
    rw [Fintype.card_subtype]
  have hterm : ∀ q : ℕ,
      Fintype.card { s : KIdx (2 * r) q // cond s.1 = true } =
        (S.filter (fun s => bweight s = q)).card := by
    intro q
    let e : { s : KIdx (2 * r) q // cond s.1 = true } ≃
        { s : BState (2 * r) // s ∈ S.filter (fun s' => bweight s' = q) } :=
      { toFun := fun ⟨⟨s, hw⟩, hc⟩ =>
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, hc⟩, hw⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          let h1 := Finset.mem_filter.mp hs
          let h2 := Finset.mem_filter.mp h1.1
          ⟨⟨s, h1.2⟩, h2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [hRHS]
  simp_rw [hterm]
  symm
  refine Finset.card_eq_sum_card_fiberwise (f := bweight) (t := Finset.range bound) ?_
  intro s _
  rw [Finset.mem_coe, Finset.mem_range]
  exact lt_of_le_of_lt (bweight_le s) hbound

private theorem minRetract_totalRank {r : ℕ} (hchar : (2 : A) = 0) (x : Fin (2 * r) → A) :
    (minRetractIdxComplex hchar x).toBoundedFreeComplex.totalRank (2 * r + 1) =
      2 ^ (2 * r) + 2 ^ r := by
  unfold BoundedFreeComplex.totalRank
  rw [Finset.sum_range_succ']
  dsimp [IndexedFreeComplex.toBoundedFreeComplex, minRetractIdxComplex]
  have hzero : Fintype.card (GIdx r 0) =
      Fintype.card { s : KIdx (2 * r) 0 // inVW s.1 = true } := rfl
  have hsucc : ∀ i : ℕ, Fintype.card (GIdx r (i + 1)) =
      Fintype.card { s : KIdx (2 * r) (i + 1) // inVW s.1 = true } +
        Fintype.card { t : KIdx (2 * r) i // inUW t.1 = true } := fun _ => Fintype.card_sum
  simp_rw [hsucc]
  rw [Finset.sum_add_distrib, hzero]
  have hVW_sum :
      (∑ i ∈ Finset.range (2 * r + 1),
        Fintype.card { s : KIdx (2 * r) (i + 1) // inVW s.1 = true }) +
      Fintype.card { s : KIdx (2 * r) 0 // inVW s.1 = true } =
      ∑ q ∈ Finset.range (2 * r + 2),
        Fintype.card { s : KIdx (2 * r) q // inVW s.1 = true } := by
    rw [← Finset.sum_range_succ' (fun q =>
      Fintype.card { s : KIdx (2 * r) q // inVW s.1 = true }) (2 * r + 1)]
  have h1 : (∑ i ∈ Finset.range (2 * r + 1),
        Fintype.card { s : KIdx (2 * r) (i + 1) // inVW s.1 = true } +
      ∑ i ∈ Finset.range (2 * r + 1),
        Fintype.card { t : KIdx (2 * r) i // inUW t.1 = true }) +
      Fintype.card { s : KIdx (2 * r) 0 // inVW s.1 = true } =
      ((∑ i ∈ Finset.range (2 * r + 1),
        Fintype.card { s : KIdx (2 * r) (i + 1) // inVW s.1 = true }) +
      Fintype.card { s : KIdx (2 * r) 0 // inVW s.1 = true }) +
      ∑ i ∈ Finset.range (2 * r + 1),
        Fintype.card { t : KIdx (2 * r) i // inUW t.1 = true } := by omega
  rw [h1, hVW_sum, sum_card_kIdx_filter r inVW (2 * r + 2) (by omega),
    sum_card_kIdx_filter r inUW (2 * r + 1) (by omega)]
  exact card_inVW_add_card_inUW r

/-- Exactness of `extIdxComplex hchar x` (and hence `minRetractIdxComplex hchar x`) in all
degrees `≥ 2` whenever `IsRegularSeq x`. -/
private theorem extIdxComplex_exact_above_one {r : ℕ} (hchar : (2 : A) = 0)
    {x : Fin (2 * r) → A} (hreg : IsRegularSeq x) (j : ℕ) :
    LinearMap.ker ((extIdxComplex hchar x).diff (j + 1)) =
      LinearMap.range ((extIdxComplex hchar x).diff (j + 2)) := by
  have hk_exact := koszulDiff_exact_of_isRegularSeq hchar hreg
  apply le_antisymm _ ((extIdxComplex hchar x).range_le_ker (j + 1))
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hfst : koszulDiff x (j + 1) (fstE v) = 0 := by
    funext s
    exact congr_fun hv (Sum.inl s)
  have hsnd : betaMap r j (fstE v) + koszulDiff x j (sndE v) = 0 := by
    funext t
    exact congr_fun hv (Sum.inr t)
  have hfst_ker : fstE v ∈ LinearMap.ker (koszulDiff x (j + 1)) := hfst
  rw [hk_exact (j + 1)] at hfst_ker
  rcases hfst_ker with ⟨aNext, haNext⟩
  have hb_ker : sndE v + betaMap r (j + 1) aNext ∈ LinearMap.ker (koszulDiff x j) := by
    rw [LinearMap.mem_ker, map_add]
    have hcomm := LinearMap.congr_fun (koszulDiff_comp_betaMap x j) aNext
    dsimp at hcomm
    rw [hcomm, haNext, add_comm]
    exact hsnd
  rw [hk_exact j] at hb_ker
  rcases hb_ker with ⟨bNext, hbNext⟩
  refine ⟨pairE aNext bNext, ?_⟩
  change pairE (koszulDiff x (j + 2) aNext) (betaMap r (j + 1) aNext + koszulDiff x (j + 1) bNext) = v
  rw [haNext, hbNext]
  have hcancel : betaMap r (j + 1) aNext + (sndE v + betaMap r (j + 1) aNext) = sndE v := by
    funext t
    simp only [Pi.add_apply]
    rw [add_left_comm, charTwo_add_self hchar, add_zero]
  rw [hcancel, pairE_fstE_sndE]

/-- Zeroth homology of `extIdxComplex hchar x` is canonically `A ⧸ Ideal.span (Set.range x)`. -/
private noncomputable def extIdxComplex_zerothHomologyEquiv {r : ℕ}
    (hchar : (2 : A) = 0) (x : Fin (2 * r) → A) :
    (extIdxComplex hchar x).zerothHomology ≃ₗ[A] (A ⧸ Ideal.span (Set.range x)) := by
  refine Submodule.Quotient.equiv
    (LinearMap.range ((extIdxComplex hchar x).diff 0))
    (Ideal.span (Set.range x))
    (kIdxZeroEquiv (2 * r)) ?_
  ext a
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact (koszulDiff_zero_range_eq_span x _).mp ⟨fstE v, rfl⟩
  · intro ha
    rcases (koszulDiff_zero_range_eq_span x a).mpr ha with ⟨w, hw⟩
    exact ⟨koszulDiff x 0 w, ⟨pairE w 0, rfl⟩, hw⟩

/-- First homology `H_1(extIdxComplex hchar x)` is canonically `A ⧸ Ideal.span (Set.range x)`
whenever `IsRegularSeq x`, via the connecting Bockstein functional
`(a_1, b_0) ↦ [b_0 + β(a_2)]` where `d_K(a_2) = a_1`. -/
private noncomputable def extIdxComplex_firstHomologyEquiv {r : ℕ}
    (hchar : (2 : A) = 0) {x : Fin (2 * r) → A} (hreg : IsRegularSeq x) :
    (extIdxComplex hchar x).posHomology 0 ≃ₗ[A] (A ⧸ Ideal.span (Set.range x)) := by
  have hk_exact := koszulDiff_exact_of_isRegularSeq hchar hreg
  have hlift_ex : ∀ z : LinearMap.ker ((extIdxComplex hchar x).diff 0),
      ∃ a₂ : KIdx (2 * r) 2 → A, koszulDiff x 1 a₂ = fstE z.1 := by
    intro z
    have hker : fstE z.1 ∈ LinearMap.ker (koszulDiff x 0) := z.2
    rw [hk_exact 0] at hker
    rcases hker with ⟨a₂, ha₂⟩
    exact ⟨a₂, ha₂⟩
  have hwell : ∀ (a₂ a₂' : KIdx (2 * r) 2 → A),
      koszulDiff x 1 a₂ = koszulDiff x 1 a₂' →
      kIdxZeroEquiv (2 * r) (betaMap r 0 a₂) -
        kIdxZeroEquiv (2 * r) (betaMap r 0 a₂') ∈ Ideal.span (Set.range x) := by
    intro a₂ a₂' heq
    have hker : a₂ + a₂' ∈ LinearMap.ker (koszulDiff x 1) := by
      rw [LinearMap.mem_ker, map_add, heq]
      funext s; exact charTwo_add_self hchar _
    rw [hk_exact 1] at hker
    rcases hker with ⟨a₃, ha₃⟩
    have hsub : kIdxZeroEquiv (2 * r) (betaMap r 0 a₂) -
        kIdxZeroEquiv (2 * r) (betaMap r 0 a₂') =
        kIdxZeroEquiv (2 * r) (betaMap r 0 (a₂ + a₂')) := by
      rw [charTwo_sub_eq_add hchar, ← map_add, ← map_add]
    rw [hsub, ← ha₃]
    have hcomm := LinearMap.congr_fun (koszulDiff_comp_betaMap x 0) a₃
    dsimp at hcomm
    rw [← hcomm]
    exact (koszulDiff_zero_range_eq_span x _).mp ⟨betaMap r 1 a₃, rfl⟩
  let phi : LinearMap.ker ((extIdxComplex hchar x).diff 0) →ₗ[A]
      (A ⧸ Ideal.span (Set.range x)) :=
    { toFun := fun z =>
        Submodule.Quotient.mk
          (kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 (Classical.choose (hlift_ex z))))
      map_add' := fun z₁ z₂ => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        set c₁ := Classical.choose (hlift_ex z₁)
        set c₂ := Classical.choose (hlift_ex z₂)
        set c₁₂ := Classical.choose (hlift_ex (z₁ + z₂))
        have hc₁ : koszulDiff x 1 c₁ = fstE z₁.1 := Classical.choose_spec (hlift_ex z₁)
        have hc₂ : koszulDiff x 1 c₂ = fstE z₂.1 := Classical.choose_spec (hlift_ex z₂)
        have hc₁₂ : koszulDiff x 1 c₁₂ = fstE (z₁ + z₂).1 :=
          Classical.choose_spec (hlift_ex (z₁ + z₂))
        have hd_eq : koszulDiff x 1 c₁₂ = koszulDiff x 1 (c₁ + c₂) := by
          rw [map_add, hc₁, hc₂, hc₁₂]; rfl
        have hmem := hwell c₁₂ (c₁ + c₂) hd_eq
        have hlin :
            kIdxZeroEquiv (2 * r) (sndE (z₁ + z₂).1 + betaMap r 0 c₁₂) -
              (kIdxZeroEquiv (2 * r) (sndE z₁.1 + betaMap r 0 c₁) +
                kIdxZeroEquiv (2 * r) (sndE z₂.1 + betaMap r 0 c₂)) =
            kIdxZeroEquiv (2 * r) (betaMap r 0 c₁₂) -
              kIdxZeroEquiv (2 * r) (betaMap r 0 (c₁ + c₂)) := by
          have hsnd : sndE (z₁ + z₂).1 = sndE z₁.1 + sndE z₂.1 := rfl
          simp only [hsnd, map_add]
          ring
        rw [hlin]
        exact hmem
      map_smul' := fun r₀ z => by
        set cz := Classical.choose (hlift_ex z)
        set crz := Classical.choose (hlift_ex (r₀ • z))
        change (Submodule.Quotient.mk
            (kIdxZeroEquiv (2 * r) (sndE (r₀ • z).1 + betaMap r 0 crz)) :
            A ⧸ Ideal.span (Set.range x)) =
          r₀ • Submodule.Quotient.mk (kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 cz))
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        have hcz : koszulDiff x 1 cz = fstE z.1 := Classical.choose_spec (hlift_ex z)
        have hcrz : koszulDiff x 1 crz = fstE (r₀ • z).1 :=
          Classical.choose_spec (hlift_ex (r₀ • z))
        have hd_eq : koszulDiff x 1 crz = koszulDiff x 1 (r₀ • cz) := by
          rw [LinearMap.map_smul, hcz, hcrz]; rfl
        have hmem := hwell crz (r₀ • cz) hd_eq
        have hlin :
            kIdxZeroEquiv (2 * r) (sndE (r₀ • z).1 + betaMap r 0 crz) -
              r₀ • kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 cz) =
            kIdxZeroEquiv (2 * r) (betaMap r 0 crz) -
              kIdxZeroEquiv (2 * r) (betaMap r 0 (r₀ • cz)) := by
          have hsnd : sndE (r₀ • z).1 = r₀ • sndE z.1 := rfl
          simp only [hsnd, map_add, LinearMap.map_smul, LinearEquiv.map_smul, smul_eq_mul]
          ring
        rw [hlin]
        exact hmem }
  have hphi_surj : Function.Surjective phi := by
    intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨a, rfl⟩
    let z : LinearMap.ker ((extIdxComplex hchar x).diff 0) :=
      ⟨pairE 0 ((kIdxZeroEquiv (2 * r)).symm a), by
        rw [LinearMap.mem_ker]
        change koszulDiff x 0 0 = 0
        exact map_zero _⟩
    refine ⟨z, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk a
    rw [Submodule.Quotient.eq]
    set cz := Classical.choose (hlift_ex z)
    have hcz : koszulDiff x 1 cz = koszulDiff x 1 0 := by
      rw [map_zero]
      exact Classical.choose_spec (hlift_ex z)
    have hmem := hwell cz 0 hcz
    simp only [map_zero, sub_zero] at hmem
    have hlin : kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 cz) - a =
        kIdxZeroEquiv (2 * r) (betaMap r 0 cz) := by
      simp only [z, sndE_pairE, map_add, LinearEquiv.apply_symm_apply]
      ring
    rw [hlin]
    exact hmem
  have hphi_ker : LinearMap.ker phi = (extIdxComplex hchar x).posBoundaries 0 := by
    ext z
    simp only [LinearMap.mem_ker, phi, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero, IndexedFreeComplex.posBoundaries, LinearMap.mem_range]
    set cz := Classical.choose (hlift_ex z)
    have hcz : koszulDiff x 1 cz = fstE z.1 := Classical.choose_spec (hlift_ex z)
    constructor
    · intro hmem
      rcases (koszulDiff_zero_range_eq_span x _).mpr hmem with ⟨b₁, hb₁⟩
      have hb₁_eq : koszulDiff x 0 b₁ = sndE z.1 + betaMap r 0 cz :=
        (kIdxZeroEquiv (2 * r)).injective hb₁
      refine ⟨pairE cz b₁, ?_⟩
      apply Subtype.ext
      change pairE (koszulDiff x 1 cz) (betaMap r 0 cz + koszulDiff x 0 b₁) = z.1
      rw [hcz, hb₁_eq]
      have hcancel : betaMap r 0 cz + (sndE z.1 + betaMap r 0 cz) = sndE z.1 := by
        funext t; simp only [Pi.add_apply]; rw [add_left_comm, charTwo_add_self hchar, add_zero]
      rw [hcancel, pairE_fstE_sndE]
    · rintro ⟨v, hv⟩
      have hv_val : (extIdxComplex hchar x).diff 1 v = z.1 := congr_arg Subtype.val hv
      have hfst : koszulDiff x 1 (fstE v) = fstE z.1 := by
        funext s; exact congr_fun hv_val (Sum.inl s)
      have hsnd : betaMap r 0 (fstE v) + koszulDiff x 0 (sndE v) = sndE z.1 := by
        funext t; exact congr_fun hv_val (Sum.inr t)
      have hd_eq : koszulDiff x 1 cz = koszulDiff x 1 (fstE v) := hcz.trans hfst.symm
      have hdiff_mem := hwell cz (fstE v) hd_eq
      have hbase_mem : kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 (fstE v)) ∈
          Ideal.span (Set.range x) := by
        refine (koszulDiff_zero_range_eq_span x _).mp ⟨sndE v, ?_⟩
        congr 1
        rw [← hsnd]
        funext t
        simp only [Pi.add_apply]
        rw [add_comm (betaMap r 0 (fstE v) t), add_assoc, charTwo_add_self hchar, add_zero]
      have hsum_mem := Ideal.add_mem (Ideal.span (Set.range x)) hbase_mem hdiff_mem
      have hlin : kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 (fstE v)) +
          (kIdxZeroEquiv (2 * r) (betaMap r 0 cz) -
            kIdxZeroEquiv (2 * r) (betaMap r 0 (fstE v))) =
          kIdxZeroEquiv (2 * r) (sndE z.1 + betaMap r 0 cz) := by
        simp only [map_add]
        ring
      rwa [hlin] at hsum_mem
  exact (Submodule.quotEquivOfEq _ _ hphi_ker.symm).trans
    (phi.quotKerEquivOfSurjective hphi_surj)

end SymplecticKoszulRetract

/-! ### Regularity of Polynomial Indeterminates and Scalar Cone Bockstein Preservation -/

section MvPolynomialRegularity

variable {k : Type*} [Field k]

private lemma mvPolynomial_mem_span_image_X {n : ℕ} (S : Set (Fin n))
    (p : MvPolynomial (Fin n) k) :
    p ∈ Ideal.span (MvPolynomial.X '' S) ↔
      ∀ d : Fin n →₀ ℕ, (∀ i ∈ S, d i = 0) → p.coeff d = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi, rfl⟩ d hd
      rw [MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠ d := by
        intro heq
        have h1 : (Finsupp.single i 1 : Fin n →₀ ℕ) i = 1 := Finsupp.single_eq_same
        rw [heq, hd i hi] at h1
        exact Nat.one_ne_zero h1.symm
      simp [hne]
    · intro d _; simp
    · intro f g _ _ ihf ihg d hd
      simp [ihf d hd, ihg d hd]
    · intro a f _ ihf d hd
      classical
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hd₂ : ∀ i ∈ S, x.2 i = 0 := by
        intro i hi
        have hsum : x.1 i + x.2 i = d i := by
          rw [← Finsupp.add_apply, hx]
        have hz := hd i hi
        omega
      rw [ihf x.2 hd₂, mul_zero]
  · intro hcoeff
    classical
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hex : ∃ i ∈ S, d i ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact hne (hcoeff d hall)
    rcases hex with ⟨i, hiS, hdi⟩
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) *
          MvPolynomial.X i := by
      have hd_eq : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
        ext j
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hji]
          omega
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hiS, rfl⟩)

private lemma mvPolynomial_X_regular {n : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∉ S)
    (p : MvPolynomial (Fin n) k)
    (hp : MvPolynomial.X j * p ∈ Ideal.span (MvPolynomial.X '' S)) :
    p ∈ Ideal.span (MvPolynomial.X '' S) := by
  rw [mvPolynomial_mem_span_image_X] at hp ⊢
  intro d hd
  have hd' : ∀ i ∈ S, ((Finsupp.single j (1 : ℕ) : Fin n →₀ ℕ) + d) i = 0 := by
    intro i hi
    have hne : j ≠ i := fun heq => hj (heq ▸ hi)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, hd i hi, zero_add]
  have hmul := hp (Finsupp.single j 1 + d) hd'
  rwa [MvPolynomial.coeff_X_mul] at hmul

private lemma mvPolynomial_isRegularSeq_all (n : ℕ) :
    IsRegularSeq (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) := by
  intro j p hp
  have hj_not : j ∉ { i : Fin n | i.val < j.val } := by simp
  exact mvPolynomial_X_regular hj_not p hp

private lemma mvPolynomial_isRegularSeq_castSucc (n : ℕ) :
    IsRegularSeq (fun i : Fin n =>
      (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) k)) := by
  have h := isRegularSeq_init (mvPolynomial_isRegularSeq_all (k := k) (n + 1))
  exact h

private lemma mvPolynomial_span_range_X_eq_ker_constantCoeff (n : ℕ) :
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) k →+* k) := by
  ext p
  have himg : Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) =
      MvPolynomial.X '' (Set.univ : Set (Fin n)) := Set.image_univ.symm
  rw [himg, mvPolynomial_mem_span_image_X, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (fun _ _ => rfl)
  · intro h0 d hd
    have hd_zero : d = 0 := by
      ext i
      exact hd i (Set.mem_univ i)
    rwa [hd_zero]

private noncomputable def mvPolynomial_quot_maximal_equiv (n : ℕ) :
    (MvPolynomial (Fin n) k ⧸
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ≃ₗ[k] k := by
  let ev : MvPolynomial (Fin n) k →ₗ[k] k :=
    (MvPolynomial.aeval (0 : Fin n → k)).toLinearMap
  have hev_surj : Function.Surjective ev := fun c =>
    ⟨MvPolynomial.C c, by simp [ev]⟩
  have hev_ker : LinearMap.ker ev =
      (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))).restrictScalars k := by
    ext p
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem,
      mvPolynomial_span_range_X_eq_ker_constantCoeff, RingHom.mem_ker]
    have haeval_eq : ev p = MvPolynomial.constantCoeff p := by
      change MvPolynomial.aeval (0 : Fin n → k) p = MvPolynomial.constantCoeff p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add f g ihf ihg => simp [map_add, ihf, ihg]
      | mul_X f i ihf => simp [map_mul, ihf]
    rw [haeval_eq]
  exact (Submodule.quotEquivOfEq _ _ hev_ker.symm).trans
    (ev.quotKerEquivOfSurjective hev_surj)

private lemma mvPolynomial_two_eq_zero (n : ℕ) [CharP k 2] :
    (2 : MvPolynomial (Fin n) k) = 0 := by
  have hk : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have hC : (MvPolynomial.C (2 : k) : MvPolynomial (Fin n) k) = 2 := map_ofNat MvPolynomial.C 2
  rw [← hC, hk, map_zero]

end MvPolynomialRegularity

/-! ### Scalar Cone Preservation of the Mod-Two Bockstein Homology Profile -/

section ScalarConeBocksteinProfile

variable {A : Type*} [CommRing A]

private lemma scalarCone_exact_above_one {u : A} {I : Ideal A}
    {C : BoundedFreeComplex A}
    (hex : ∀ j : ℕ, LinearMap.ker (C.diff (j + 1)) = LinearMap.range (C.diff (j + 2)))
    (e₁ : C.posHomology 0 ≃ₗ[A] (A ⧸ I))
    (hreg_u : ∀ a : A, u * a ∈ I → a ∈ I) :
    ∀ j : ℕ,
      LinearMap.ker ((C.scalarCone u).diff (j + 1)) =
        LinearMap.range ((C.scalarCone u).diff (j + 2)) := by
  have hinj_H₁ : ∀ z : LinearMap.ker (C.diff 0),
      u • z.1 ∈ LinearMap.range (C.diff 1) → z.1 ∈ LinearMap.range (C.diff 1) := by
    intro z huz
    have hmk_zero : (Submodule.Quotient.mk (u • z) : C.posHomology 0) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      rcases huz with ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
    have he_zero : e₁ (Submodule.Quotient.mk (u • z)) = 0 := by rw [hmk_zero, map_zero]
    rw [Submodule.Quotient.mk_smul, LinearEquiv.map_smul] at he_zero
    rcases Submodule.Quotient.mk_surjective I (e₁ (Submodule.Quotient.mk z)) with ⟨a, ha⟩
    rw [← ha, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at he_zero
    have ha_mem : a ∈ I := hreg_u a he_zero
    have hez_zero : e₁ (Submodule.Quotient.mk z) = 0 := by
      rw [← ha, Submodule.Quotient.mk_eq_zero]; exact ha_mem
    have hz_mk : (Submodule.Quotient.mk z : C.posHomology 0) = 0 :=
      e₁.injective (hez_zero.trans (map_zero e₁).symm)
    rw [Submodule.Quotient.mk_eq_zero] at hz_mk
    rcases hz_mk with ⟨w, hw⟩
    exact ⟨w, congr_arg Subtype.val hw⟩
  intro j
  apply le_antisymm _ ((C.scalarCone u).range_le_ker (j + 1))
  intro w hw
  rw [LinearMap.mem_ker] at hw
  cases j with
  | zero =>
      set wL := BoundedFreeComplex.leftBlock (C.rank 2) (C.rank 1) w
      set wR := BoundedFreeComplex.rightBlock (C.rank 2) (C.rank 1) w
      have hpair : C.diff 1 wL + u • wR = 0 ∧ - C.diff 0 wR = 0 :=
        BoundedFreeComplex.joinBlock_eq_zero_iff.mp hw
      have hwR_ker : wR ∈ LinearMap.ker (C.diff 0) := neg_eq_zero.mp hpair.2
      have hu_neg : u • (-wR) ∈ LinearMap.range (C.diff 1) := by
        refine ⟨wL, ?_⟩
        ext idx
        have h1 := congr_fun hpair.1 idx
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at h1 ⊢
        calc
          C.diff 1 wL idx = (C.diff 1 wL idx + u * wR idx) - u * wR idx := by ring
          _ = 0 - u * wR idx := by rw [h1]
          _ = u * -wR idx := by ring
      have hneg_ker : -wR ∈ LinearMap.ker (C.diff 0) := Submodule.neg_mem _ hwR_ker
      rcases hinj_H₁ ⟨-wR, hneg_ker⟩ hu_neg with ⟨y, hy⟩
      have hwL_ker : wL - u • y ∈ LinearMap.ker (C.diff 1) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, hy]
        ext idx
        have h1 := congr_fun hpair.1 idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at h1 ⊢
        calc
          C.diff 1 wL idx - u * -wR idx = C.diff 1 wL idx + u * wR idx := by ring
          _ = 0 := h1
      rw [hex 0] at hwL_ker
      rcases hwL_ker with ⟨z, hz⟩
      refine ⟨BoundedFreeComplex.joinBlock z y, ?_⟩
      change BoundedFreeComplex.joinBlock
        (C.diff 2 (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock z y)) +
          u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))
        (- C.diff 1 (BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))) = w
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        hz, sub_add_cancel, hy, neg_neg]
      exact BoundedFreeComplex.joinBlock_left_right w
  | succ m =>
      set wL := BoundedFreeComplex.leftBlock (C.rank (m + 3)) (C.rank (m + 2)) w
      set wR := BoundedFreeComplex.rightBlock (C.rank (m + 3)) (C.rank (m + 2)) w
      have hpair : C.diff (m + 2) wL + u • wR = 0 ∧ - C.diff (m + 1) wR = 0 :=
        BoundedFreeComplex.joinBlock_eq_zero_iff.mp hw
      have hwR_ker : wR ∈ LinearMap.ker (C.diff (m + 1)) := neg_eq_zero.mp hpair.2
      rw [hex m] at hwR_ker
      rcases hwR_ker with ⟨yneg, hyneg⟩
      let y := -yneg
      have hy : - C.diff (m + 2) y = wR := by simp [y, hyneg]
      have hwL_ker : wL - u • y ∈ LinearMap.ker (C.diff (m + 2)) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul]
        ext idx
        have h1 := congr_fun hpair.1 idx
        have hyi := congr_fun hy idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at h1 hyi ⊢
        have hyi' : C.diff (m + 2) y idx = - wR idx := by
          calc
            C.diff (m + 2) y idx = - (- C.diff (m + 2) y idx) := by ring
            _ = - wR idx := by rw [hyi]
        rw [hyi']
        calc
          C.diff (m + 2) wL idx - u * -wR idx = C.diff (m + 2) wL idx + u * wR idx := by ring
          _ = 0 := h1
      rw [hex (m + 1)] at hwL_ker
      rcases hwL_ker with ⟨z, hz⟩
      refine ⟨BoundedFreeComplex.joinBlock z y, ?_⟩
      change BoundedFreeComplex.joinBlock
        (C.diff (m + 3) (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock z y)) +
          u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))
        (- C.diff (m + 2) (BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))) = w
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        hz, sub_add_cancel, hy]
      exact BoundedFreeComplex.joinBlock_left_right w

private noncomputable def scalarCone_zerothHomologyEquiv (u : A) (I : Ideal A)
    {C : BoundedFreeComplex A} (e₀ : C.zerothHomology ≃ₗ[A] (A ⧸ I)) :
    (C.scalarCone u).zerothHomology ≃ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) := by
  let q₀ : (Fin (C.rank 0) → A) →ₗ[A] (A ⧸ I) :=
    e₀.toLinearMap.comp (Submodule.mkQ (LinearMap.range (C.diff 0)))
  let πu : (A ⧸ I) →ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) :=
    Submodule.factor (le_sup_right : I ≤ Ideal.span ({u} : Set A) ⊔ I)
  let Q₀ : (Fin ((C.scalarCone u).rank 0) → A) →ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) :=
    πu.comp q₀
  have hq₀_surj : Function.Surjective q₀ :=
    e₀.surjective.comp (Submodule.Quotient.mk_surjective _)
  have hQ₀_surj : Function.Surjective Q₀ := by
    intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨a, rfl⟩
    rcases hq₀_surj (Submodule.Quotient.mk a) with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change πu (q₀ v) = Submodule.Quotient.mk a
    rw [hv]
    rfl
  have hQ₀_ker : LinearMap.ker Q₀ = LinearMap.range ((C.scalarCone u).diff 0) := by
    ext v
    let v₀ : Fin (C.rank 0) → A := v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      rcases Submodule.Quotient.mk_surjective I (q₀ v₀) with ⟨a, ha⟩
      have ha_sup : a ∈ Ideal.span ({u} : Set A) ⊔ I := by
        have hmk0 : (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) = 0 := by
          calc
            (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) =
                πu (Submodule.Quotient.mk a) := rfl
            _ = πu (q₀ v₀) := by rw [ha]
            _ = 0 := hv
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk0
      rw [Submodule.mem_sup] at ha_sup
      rcases ha_sup with ⟨y, hy, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rcases hq₀_surj (Submodule.Quotient.mk c) with ⟨wR, hwR⟩
      have hdiff_q₀ : q₀ (v₀ - u • wR) = 0 := by
        rw [map_sub, LinearMap.map_smul, ← ha, hwR, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        have hsub_eq : u * c + z - u * c = z := by ring
        rwa [hsub_eq]
      have hmk_zero : (Submodule.Quotient.mk (v₀ - u • wR) : C.zerothHomology) = 0 :=
        e₀.injective (hdiff_q₀.trans (map_zero e₀).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hmk_zero
      rcases hmk_zero with ⟨wL, hwL⟩
      refine ⟨BoundedFreeComplex.joinBlock wL wR, ?_⟩
      change C.diff 0 (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock wL wR)) +
        u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock wL wR) = v₀
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        hwL, sub_add_cancel]
    · rintro ⟨w, rfl⟩
      change πu (q₀ (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w) +
        u • BoundedFreeComplex.rightBlock _ _ w)) = 0
      rw [map_add, LinearMap.map_smul]
      have hd0 : q₀ (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w)) = 0 := by
        change e₀ (Submodule.Quotient.mk (C.diff 0 _)) = 0
        have : (Submodule.Quotient.mk (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w)) :
            C.zerothHomology) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
        rw [this, map_zero]
      rw [hd0, zero_add, LinearMap.map_smul]
      rcases Submodule.Quotient.mk_surjective I
          (q₀ (BoundedFreeComplex.rightBlock _ _ w)) with ⟨c, hc⟩
      rw [← hc]
      change u • (Submodule.Quotient.mk c : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
  exact (Submodule.quotEquivOfEq _ _ hQ₀_ker.symm).trans
    (Q₀.quotKerEquivOfSurjective hQ₀_surj)

private noncomputable def scalarCone_firstHomologyEquiv (u : A) (I : Ideal A)
    {C : BoundedFreeComplex A}
    (e₀ : C.zerothHomology ≃ₗ[A] (A ⧸ I))
    (e₁ : C.posHomology 0 ≃ₗ[A] (A ⧸ I))
    (hreg_u : ∀ a : A, u * a ∈ I → a ∈ I) :
    (C.scalarCone u).posHomology 0 ≃ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) := by
  have hinj_H₀ : ∀ x : Fin (C.rank 0) → A,
      u • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0) := by
    intro x hux
    have hmk_zero : (Submodule.Quotient.mk (u • x) : C.zerothHomology) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hux
    have he_zero : e₀ (Submodule.Quotient.mk (u • x)) = 0 := by rw [hmk_zero, map_zero]
    rw [Submodule.Quotient.mk_smul, LinearEquiv.map_smul] at he_zero
    rcases Submodule.Quotient.mk_surjective I (e₀ (Submodule.Quotient.mk x)) with ⟨a, ha⟩
    rw [← ha, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at he_zero
    have ha_mem : a ∈ I := hreg_u a he_zero
    have hex_zero : e₀ (Submodule.Quotient.mk x) = 0 := by
      rw [← ha, Submodule.Quotient.mk_eq_zero]; exact ha_mem
    have hx_mk : (Submodule.Quotient.mk x : C.zerothHomology) = 0 :=
      e₀.injective (hex_zero.trans (map_zero e₀).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp hx_mk
  let q₁ : LinearMap.ker (C.diff 0) →ₗ[A] (A ⧸ I) :=
    e₁.toLinearMap.comp (Submodule.mkQ (C.posBoundaries 0))
  let πu : (A ⧸ I) →ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) :=
    Submodule.factor (le_sup_right : I ≤ Ideal.span ({u} : Set A) ⊔ I)
  have hq₁_surj : Function.Surjective q₁ :=
    e₁.surjective.comp (Submodule.Quotient.mk_surjective _)
  have hlift_wR : ∀ w : LinearMap.ker ((C.scalarCone u).diff 0),
      ∃ z : Fin (C.rank 1) → A,
        C.diff 0 z = BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1 := by
    intro w
    set wL := BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1
    set wR := BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1
    have hw : C.diff 0 wL + u • wR = 0 := w.2
    have huR : u • wR ∈ LinearMap.range (C.diff 0) := by
      refine ⟨-wL, ?_⟩
      rw [map_neg]
      ext idx
      have hi := congr_fun hw idx
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      calc
        -C.diff 0 wL idx = u • wR idx - (C.diff 0 wL idx + u • wR idx) := by ring
        _ = u • wR idx - 0 := by rw [hi]
        _ = u • wR idx := sub_zero _
    exact hinj_H₀ wR huR
  have hcycle_of_lift : ∀ (w : LinearMap.ker ((C.scalarCone u).diff 0))
      {z : Fin (C.rank 1) → A},
      C.diff 0 z = BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1 →
      BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z ∈
        LinearMap.ker (C.diff 0) := by
    intro w z hz
    rw [LinearMap.mem_ker, map_add, LinearMap.map_smul, hz]
    exact w.2
  have hwell_lift : ∀ (w : LinearMap.ker ((C.scalarCone u).diff 0))
      {z₁ z₂ : Fin (C.rank 1) → A}
      (hz₁ : C.diff 0 z₁ = BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1)
      (hz₂ : C.diff 0 z₂ = BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1),
      πu (q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z₁,
          hcycle_of_lift w hz₁⟩) =
        πu (q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z₂,
          hcycle_of_lift w hz₂⟩) := by
    intro w z₁ z₂ hz₁ hz₂
    have hdiff_ker : z₁ - z₂ ∈ LinearMap.ker (C.diff 0) := by
      rw [LinearMap.mem_ker, map_sub, hz₁, hz₂, sub_self]
    have hrel : (⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z₁,
          hcycle_of_lift w hz₁⟩ : LinearMap.ker (C.diff 0)) -
        ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z₂,
          hcycle_of_lift w hz₂⟩ =
        u • ⟨z₁ - z₂, hdiff_ker⟩ := by
      apply Subtype.ext
      ext idx
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hrel, LinearMap.map_smul, LinearMap.map_smul]
    rcases Submodule.Quotient.mk_surjective I (q₁ ⟨z₁ - z₂, hdiff_ker⟩) with ⟨c, hc⟩
    rw [← hc]
    change u • (Submodule.Quotient.mk c : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
  let Q₁ : LinearMap.ker ((C.scalarCone u).diff 0) →ₗ[A]
      (A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) :=
    { toFun := fun w =>
        πu (q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 +
            u • Classical.choose (hlift_wR w),
          hcycle_of_lift w (Classical.choose_spec (hlift_wR w))⟩)
      map_add' := fun w₁ w₂ => by
        set z₁ := Classical.choose (hlift_wR w₁)
        set z₂ := Classical.choose (hlift_wR w₂)
        have hz₁ := Classical.choose_spec (hlift_wR w₁)
        have hz₂ := Classical.choose_spec (hlift_wR w₂)
        have hz_sum : C.diff 0 (z₁ + z₂) =
            BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) (w₁ + w₂).1 := by
          rw [map_add, hz₁, hz₂]; rfl
        rw [hwell_lift (w₁ + w₂) (Classical.choose_spec (hlift_wR (w₁ + w₂))) hz_sum]
        have hadd_sub :
            (⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) (w₁ + w₂).1 + u • (z₁ + z₂),
              hcycle_of_lift (w₁ + w₂) hz_sum⟩ : LinearMap.ker (C.diff 0)) =
            ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w₁.1 + u • z₁,
                hcycle_of_lift w₁ hz₁⟩ +
              ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w₂.1 + u • z₂,
                hcycle_of_lift w₂ hz₂⟩ := by
          apply Subtype.ext
          ext idx
          change (w₁.1 _ + w₂.1 _) + u * (z₁ idx + z₂ idx) =
            (w₁.1 _ + u * z₁ idx) + (w₂.1 _ + u * z₂ idx)
          ring
        rw [hadd_sub, map_add, map_add]
      map_smul' := fun c w => by
        set z := Classical.choose (hlift_wR w)
        set zcw := Classical.choose (hlift_wR (c • w))
        have hz := Classical.choose_spec (hlift_wR w)
        have hzcw := Classical.choose_spec (hlift_wR (c • w))
        have hz_smul : C.diff 0 (c • z) =
            BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) (c • w).1 := by
          rw [LinearMap.map_smul, hz]; rfl
        have hwell_c := hwell_lift (c • w) hzcw hz_smul
        change πu (q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) (c • w).1 + u • zcw,
            hcycle_of_lift (c • w) hzcw⟩) =
          c • πu (q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z,
            hcycle_of_lift w hz⟩)
        rw [hwell_c]
        have hsmul_sub :
            (⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) (c • w).1 + u • (c • z),
              hcycle_of_lift (c • w) hz_smul⟩ : LinearMap.ker (C.diff 0)) =
            c • ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z,
              hcycle_of_lift w hz⟩ := by
          apply Subtype.ext
          ext idx
          change c * w.1 _ + u * (c * z idx) = c * (w.1 _ + u * z idx)
          ring
        rw [hsmul_sub, LinearMap.map_smul, LinearMap.map_smul] }
  have hQ₁_surj : Function.Surjective Q₁ := by
    intro _q; rcases Submodule.Quotient.mk_surjective _ _q with ⟨a, rfl⟩
    rcases hq₁_surj (Submodule.Quotient.mk a) with ⟨y, hy⟩
    let wVec : Fin (C.rank (0 + 1) + C.rank 0) → A :=
      BoundedFreeComplex.joinBlock (a := C.rank (0 + 1)) (b := C.rank 0) y.1 0
    have hw_mem : (C.scalarCone u).diff 0 wVec = 0 := by
      change C.diff 0 (BoundedFreeComplex.leftBlock (C.rank (0 + 1)) (C.rank 0) wVec) +
        u • BoundedFreeComplex.rightBlock (C.rank (0 + 1)) (C.rank 0) wVec = 0
      dsimp only [wVec]
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        y.2, smul_zero, add_zero]
    let w : LinearMap.ker ((C.scalarCone u).diff 0) := ⟨wVec, hw_mem⟩
    have hz0 : C.diff 0 (0 : Fin (C.rank 1) → A) =
        BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1 := by
      change C.diff 0 0 =
        BoundedFreeComplex.rightBlock (C.rank (0 + 1)) (C.rank 0)
          (BoundedFreeComplex.joinBlock (a := C.rank (0 + 1)) (b := C.rank 0) y.1 0)
      rw [BoundedFreeComplex.rightBlock_joinBlock, map_zero]
    refine ⟨w, ?_⟩
    change πu (q₁ _) = Submodule.Quotient.mk a
    rw [hwell_lift w (Classical.choose_spec (hlift_wR w)) hz0]
    have hy_eq : (⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • 0,
        hcycle_of_lift w hz0⟩ : LinearMap.ker (C.diff 0)) = y := by
      apply Subtype.ext
      change BoundedFreeComplex.leftBlock (C.rank (0 + 1)) (C.rank 0)
        (BoundedFreeComplex.joinBlock (a := C.rank (0 + 1)) (b := C.rank 0) y.1 0) + u • 0 = y.1
      rw [BoundedFreeComplex.leftBlock_joinBlock, smul_zero, add_zero]
    rw [hy_eq, hy]
    rfl
  have hQ₁_ker : LinearMap.ker Q₁ = (C.scalarCone u).posBoundaries 0 := by
    ext w
    rw [LinearMap.mem_ker]
    constructor
    · intro hw
      set z := Classical.choose (hlift_wR w)
      have hz := Classical.choose_spec (hlift_wR w)
      let y : LinearMap.ker (C.diff 0) :=
        ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z, hcycle_of_lift w hz⟩
      rcases Submodule.Quotient.mk_surjective I (q₁ y) with ⟨a, ha⟩
      have ha_sup : a ∈ Ideal.span ({u} : Set A) ⊔ I := by
        have hmk0 : (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) = 0 := by
          calc
            (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ I)) =
                πu (Submodule.Quotient.mk a) := rfl
            _ = πu (q₁ y) := by rw [ha]
            _ = 0 := hw
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk0
      rw [Submodule.mem_sup] at ha_sup
      rcases ha_sup with ⟨yu, hyu, zi, hzi, rfl⟩
      rw [Ideal.mem_span_singleton] at hyu
      rcases hyu with ⟨c, rfl⟩
      rcases hq₁_surj (Submodule.Quotient.mk c) with ⟨b₀, hb₀⟩
      have hdiff_q₁ : q₁ (y - u • b₀) = 0 := by
        rw [map_sub, LinearMap.map_smul, ← ha, hb₀, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        have hsub_eq : u * c + zi - u * c = zi := by ring
        rwa [hsub_eq]
      have hmk_zero : (Submodule.Quotient.mk (y - u • b₀) : C.posHomology 0) = 0 :=
        e₁.injective (hdiff_q₁.trans (map_zero e₁).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hmk_zero
      rcases hmk_zero with ⟨aL, haL⟩
      have haL_val : C.diff 1 aL =
          (BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z) - u • b₀.1 :=
        congr_arg Subtype.val haL
      refine ⟨BoundedFreeComplex.joinBlock aL (b₀.1 - z), ?_⟩
      apply Subtype.ext
      change BoundedFreeComplex.joinBlock
        (C.diff 1 (BoundedFreeComplex.leftBlock (C.rank 2) (C.rank 1)
            (BoundedFreeComplex.joinBlock aL (b₀.1 - z))) +
          u • BoundedFreeComplex.rightBlock (C.rank 2) (C.rank 1)
            (BoundedFreeComplex.joinBlock aL (b₀.1 - z)))
        (- C.diff 0 (BoundedFreeComplex.rightBlock (C.rank 2) (C.rank 1)
          (BoundedFreeComplex.joinBlock aL (b₀.1 - z)))) = w.1
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        haL_val, map_sub, b₀.2, zero_sub, neg_neg, hz]
      have hL_eq : (BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • z - u • b₀.1) +
          u • (b₀.1 - z) = BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 := by
        ext idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hL_eq]
      exact BoundedFreeComplex.joinBlock_left_right w.1
    · rintro ⟨v, hv⟩
      set vL := BoundedFreeComplex.leftBlock (C.rank 2) (C.rank 1) v
      set vR := BoundedFreeComplex.rightBlock (C.rank 2) (C.rank 1) v
      have hv_val : BoundedFreeComplex.joinBlock (C.diff 1 vL + u • vR) (- C.diff 0 vR) = w.1 :=
        congr_arg Subtype.val hv
      have hwL : BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 = C.diff 1 vL + u • vR := by
        rw [← hv_val, BoundedFreeComplex.leftBlock_joinBlock]
      have hwR : C.diff 0 (-vR) = BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w.1 := by
        rw [← hv_val, BoundedFreeComplex.rightBlock_joinBlock, map_neg]
      change πu (q₁ _) = 0
      rw [hwell_lift w (Classical.choose_spec (hlift_wR w)) hwR]
      have hbnd : (⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • (-vR),
          hcycle_of_lift w hwR⟩ : LinearMap.ker (C.diff 0)) ∈ C.posBoundaries 0 := by
        refine ⟨vL, ?_⟩
        apply Subtype.ext
        change C.diff 1 vL = BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • (-vR)
        rw [hwL, smul_neg, add_neg_cancel_right]
      have hq₁_zero : q₁ ⟨BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w.1 + u • (-vR),
          hcycle_of_lift w hwR⟩ = 0 := by
        change e₁ (Submodule.Quotient.mk _) = 0
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hbnd, map_zero]
      rw [hq₁_zero, map_zero]
  exact (Submodule.quotEquivOfEq _ _ hQ₁_ker.symm).trans
    (Q₁.quotKerEquivOfSurjective hQ₁_surj)

end ScalarConeBocksteinProfile

/-! ### Public Theorems: All-Dimension Symplectic-Koszul Mod-Two Ceiling -/

/-- The characteristic-two Symplectic-Koszul minimal free complex over `k[x₁, ..., x_{2r}]`
(`char(k) = 2`), concentrated in homological degrees `[0, 2r + 1]` with total rank
`2^(2r) + 2^r`. -/
noncomputable def symplecticKoszulEvenComplex (r : ℕ) (k : Type*) [Field k] [CharP k 2] :
    BoundedFreeComplex (MvPolynomial (Fin (2 * r)) k) :=
  (minRetractIdxComplex (mvPolynomial_two_eq_zero (2 * r))
    (MvPolynomial.X : Fin (2 * r) → MvPolynomial (Fin (2 * r)) k)).toBoundedFreeComplex

private lemma even_totalRank_lt_two_pow {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (2 * r) + 2 ^ r < 2 ^ (2 * r + 1) := by
  have hlt : r < 2 * r := by omega
  have hpow : 2 ^ r < 2 ^ (2 * r) := Nat.pow_lt_pow_right (by omega) hlt
  have hdouble : 2 ^ (2 * r + 1) = 2 ^ (2 * r) + 2 ^ (2 * r) := by
    rw [Nat.pow_succ]; omega
  omega

/-- **Even-Dimension Symplectic-Koszul Mod-Two Ceiling (`d = 2r`, `c = 2r + 1 ≥ 3`)**:
`symplecticKoszulEvenComplex r k` is concentrated in `[0, 2r + 1]`, strictly minimal with respect
to the maximal homogeneous ideal `ker(constantCoeff)`, has the exact mod-`2` Bockstein homology
profile (`H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`), and achieves exact total Betti rank
`2^(2r) + 2^r < 2^(2r + 1)` whenever `r ≥ 1`. -/
theorem symplecticKoszulEvenComplex_ceiling {r : ℕ} (hr : 1 ≤ r)
    (k : Type*) [Field k] [CharP k 2] :
    let G := symplecticKoszulEvenComplex r k
    let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * r)) k →+* k)
    G.SupportedUpTo (2 * r + 1) ∧
    G.IsMinimal m ∧
    Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
    Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
    (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
    G.totalRank (2 * r + 1) = 2 ^ (2 * r) + 2 ^ r ∧
    G.totalRank (2 * r + 1) < 2 ^ (2 * r + 1) := by
  set hchar := mvPolynomial_two_eq_zero (k := k) (2 * r)
  set x : Fin (2 * r) → MvPolynomial (Fin (2 * r)) k := MvPolynomial.X
  set Gidx := minRetractIdxComplex hchar x
  set sdr := symplecticKoszulSDR hchar x
  have hreg : IsRegularSeq x := mvPolynomial_isRegularSeq_all (2 * r)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Gidx.toBoundedFreeComplex_supportedUpTo (fun i hi => gIdx_isEmpty_of_gt r hi)
  · refine Gidx.toBoundedFreeComplex_isMinimal (minRetract_mem_ideal hchar ?_)
    intro j
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_X]
  · let eA : Gidx.toBoundedFreeComplex.zerothHomology ≃ₗ[MvPolynomial (Fin (2 * r)) k]
        (MvPolynomial (Fin (2 * r)) k ⧸ Ideal.span (Set.range x)) :=
      Gidx.chainIsoToBounded.symm.trans
        (sdr.zerothHomologyEquiv.symm.trans (extIdxComplex_zerothHomologyEquiv hchar x))
    exact ⟨(eA.restrictScalars k).trans (mvPolynomial_quot_maximal_equiv (2 * r))⟩
  · let eA : Gidx.toBoundedFreeComplex.posHomology 0 ≃ₗ[MvPolynomial (Fin (2 * r)) k]
        (MvPolynomial (Fin (2 * r)) k ⧸ Ideal.span (Set.range x)) :=
      (Gidx.posHomologyIsoToBounded 0).symm.trans
        ((sdr.posHomologyEquiv 0).symm.trans (extIdxComplex_firstHomologyEquiv hchar hreg))
    exact ⟨(eA.restrictScalars k).trans (mvPolynomial_quot_maximal_equiv (2 * r))⟩
  · intro j
    exact Gidx.toBoundedFreeComplex_exact_at (j + 1)
      (sdr.exact_transfer (j + 1) (extIdxComplex_exact_above_one hchar hreg j))
  · exact minRetract_totalRank hchar x
  · change Gidx.toBoundedFreeComplex.totalRank (2 * r + 1) < 2 ^ (2 * r + 1)
    rw [minRetract_totalRank hchar x]
    exact even_totalRank_lt_two_pow hr

/-- **Codimension-Three Sharpness (`r = 1`, `c = 3`)**: over `k[x₁, x₂]` (`char(k) = 2`),
`symplecticKoszulEvenComplex 1 k` is a strictly minimal complex concentrated in `[0, 3]` with
`H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`, and total Betti rank `6 < 8 = 2^3`, proving that the
codimension-three Gorenstein UFD lower bound `≥ 8` (`codimThreeGorenstein_totalRank_ge_eight`)
cannot be derived from mod-`2` reduction `P / 2P` alone. -/
theorem codimThreeModTwoCeiling_totalRank_eq_six (k : Type*) [Field k] [CharP k 2] :
    let G := symplecticKoszulEvenComplex 1 k
    let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * 1)) k →+* k)
    G.SupportedUpTo 3 ∧
    G.IsMinimal m ∧
    Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
    Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
    (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
    G.totalRank 3 = 6 ∧
    G.totalRank 3 < 8 := by
  have h := symplecticKoszulEvenComplex_ceiling (r := 1) (le_refl 1) k
  rcases h with ⟨hsupp, hmin, hH₀, hH₁, hex, htot, _⟩
  have hsix : (2 : ℕ) ^ (2 * 1) + 2 ^ 1 = 6 := rfl
  exact ⟨hsupp, hmin, hH₀, hH₁, hex, htot.trans hsix, by rw [htot, hsix]; omega⟩

/-- Embedded `2r`-variable Symplectic-Koszul retract over `k[x₁, ..., x_{2r+1}]` along the first
`2r` variables `Fin.castSucc`, prior to taking the scalar mapping cone along `x_{2r+1}`. -/
private noncomputable def symplecticKoszulOddBase (r : ℕ) (k : Type*) [Field k] [CharP k 2] :
    BoundedFreeComplex (MvPolynomial (Fin (2 * r + 1)) k) :=
  (minRetractIdxComplex (mvPolynomial_two_eq_zero (2 * r + 1))
    (fun i : Fin (2 * r) =>
      (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (2 * r + 1)) k))).toBoundedFreeComplex

private lemma symplecticKoszulOddBase_props (r : ℕ) (k : Type*) [Field k] [CharP k 2] :
    let A := MvPolynomial (Fin (2 * r + 1)) k
    let Gbase := symplecticKoszulOddBase r k
    let m := RingHom.ker (MvPolynomial.constantCoeff : A →+* k)
    let xInit : Fin (2 * r) → A := fun i => MvPolynomial.X (Fin.castSucc i)
    let I := Ideal.span (Set.range xInit)
    Gbase.SupportedUpTo (2 * r + 1) ∧
    Gbase.IsMinimal m ∧
    Nonempty (Gbase.zerothHomology ≃ₗ[A] (A ⧸ I)) ∧
    Nonempty (Gbase.posHomology 0 ≃ₗ[A] (A ⧸ I)) ∧
    (∀ j : ℕ, LinearMap.ker (Gbase.diff (j + 1)) = LinearMap.range (Gbase.diff (j + 2))) ∧
    Gbase.totalRank (2 * r + 1) = 2 ^ (2 * r) + 2 ^ r := by
  let A := MvPolynomial (Fin (2 * r + 1)) k
  let hchar := mvPolynomial_two_eq_zero (k := k) (2 * r + 1)
  let xInit : Fin (2 * r) → A := fun i => MvPolynomial.X (Fin.castSucc i)
  let Gidx := minRetractIdxComplex hchar xInit
  let sdr := symplecticKoszulSDR hchar xInit
  have hreg_init : IsRegularSeq xInit := mvPolynomial_isRegularSeq_castSucc (2 * r)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Gidx.toBoundedFreeComplex_supportedUpTo (fun i hi => gIdx_isEmpty_of_gt r hi)
  · refine Gidx.toBoundedFreeComplex_isMinimal (minRetract_mem_ideal hchar ?_)
    intro j
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_X]
  · exact ⟨Gidx.chainIsoToBounded.symm.trans
      (sdr.zerothHomologyEquiv.symm.trans (extIdxComplex_zerothHomologyEquiv hchar xInit))⟩
  · exact ⟨(Gidx.posHomologyIsoToBounded 0).symm.trans
      ((sdr.posHomologyEquiv 0).symm.trans (extIdxComplex_firstHomologyEquiv hchar hreg_init))⟩
  · intro j
    exact Gidx.toBoundedFreeComplex_exact_at (j + 1)
      (sdr.exact_transfer (j + 1) (extIdxComplex_exact_above_one hchar hreg_init j))
  · exact minRetract_totalRank hchar xInit

private def idealQuotLinearEquivOfEq {A : Type*} [CommRing A] {I J : Ideal A} (h : I = J) :
    (A ⧸ I) ≃ₗ[A] (A ⧸ J) :=
  h ▸ LinearEquiv.refl A (A ⧸ I)

private noncomputable def zerothHomology_to_field {n : ℕ} {k : Type*} [Field k]
    {C : BoundedFreeComplex (MvPolynomial (Fin n) k)}
    (e : C.zerothHomology ≃ₗ[MvPolynomial (Fin n) k]
      (MvPolynomial (Fin n) k ⧸
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))) :
    C.zerothHomology ≃ₗ[k] k :=
  (e.restrictScalars k).trans (mvPolynomial_quot_maximal_equiv n)

private noncomputable def firstHomology_to_field {n : ℕ} {k : Type*} [Field k]
    {C : BoundedFreeComplex (MvPolynomial (Fin n) k)}
    (e : C.posHomology 0 ≃ₗ[MvPolynomial (Fin n) k]
      (MvPolynomial (Fin n) k ⧸
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)))) :
    C.posHomology 0 ≃ₗ[k] k :=
  (e.restrictScalars k).trans (mvPolynomial_quot_maximal_equiv n)

private lemma oddScalarCone_ceiling_transfer {r : ℕ} (hr : 1 ≤ r)
    (k : Type*) [Field k]
    (Gbase : BoundedFreeComplex (MvPolynomial (Fin (2 * r + 1)) k))
    (hsupp_base : Gbase.SupportedUpTo (2 * r + 1))
    (hmin_base : Gbase.IsMinimal
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * r + 1)) k →+* k)))
    (e₀_base : Gbase.zerothHomology ≃ₗ[MvPolynomial (Fin (2 * r + 1)) k]
      (MvPolynomial (Fin (2 * r + 1)) k ⧸
        Ideal.span (Set.range (fun i : Fin (2 * r) =>
          (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (2 * r + 1)) k)))))
    (e₁_base : Gbase.posHomology 0 ≃ₗ[MvPolynomial (Fin (2 * r + 1)) k]
      (MvPolynomial (Fin (2 * r + 1)) k ⧸
        Ideal.span (Set.range (fun i : Fin (2 * r) =>
          (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (2 * r + 1)) k)))))
    (hex_base : ∀ j : ℕ, LinearMap.ker (Gbase.diff (j + 1)) = LinearMap.range (Gbase.diff (j + 2)))
    (hrank_base : Gbase.totalRank (2 * r + 1) = 2 ^ (2 * r) + 2 ^ r) :
    let G := Gbase.scalarCone (MvPolynomial.X (Fin.last (2 * r)))
    let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * r + 1)) k →+* k)
    G.SupportedUpTo (2 * r + 2) ∧
    G.IsMinimal m ∧
    Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
    Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
    (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
    G.totalRank (2 * r + 2) = 2 ^ (2 * r + 1) + 2 ^ (r + 1) ∧
    G.totalRank (2 * r + 2) < 2 ^ (2 * r + 2) := by
  let u : MvPolynomial (Fin (2 * r + 1)) k := MvPolynomial.X (Fin.last (2 * r))
  let xInit : Fin (2 * r) → MvPolynomial (Fin (2 * r + 1)) k :=
    fun i => MvPolynomial.X (Fin.castSucc i)
  let I : Ideal (MvPolynomial (Fin (2 * r + 1)) k) := Ideal.span (Set.range xInit)
  have hreg_all :
      IsRegularSeq (MvPolynomial.X : Fin (2 * r + 1) → MvPolynomial (Fin (2 * r + 1)) k) :=
    mvPolynomial_isRegularSeq_all (2 * r + 1)
  have hu_mem : u ∈
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * r + 1)) k →+* k) := by
    rw [RingHom.mem_ker, MvPolynomial.constantCoeff_X]
  have hx_comp : xInit =
      (MvPolynomial.X : Fin (2 * r + 1) → MvPolynomial (Fin (2 * r + 1)) k) ∘ Fin.castSucc := by
    funext i; rfl
  have hreg_u : ∀ a : MvPolynomial (Fin (2 * r + 1)) k, u * a ∈ I → a ∈ I := by
    dsimp only [I, u]
    rw [hx_comp]
    exact isRegularSeq_last hreg_all
  have hset_eq :
      Set.range (MvPolynomial.X : Fin (2 * r + 1) → MvPolynomial (Fin (2 * r + 1)) k) =
        insert u (Set.range xInit) := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, u, xInit]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last (2 * r), rfl⟩
      · exact ⟨Fin.castSucc i, rfl⟩
  have hsup_ideal : Ideal.span ({u} : Set (MvPolynomial (Fin (2 * r + 1)) k)) ⊔ I =
      Ideal.span (Set.range (MvPolynomial.X : Fin (2 * r + 1) → MvPolynomial (Fin (2 * r + 1)) k)) := by
    dsimp only [I]
    rw [hset_eq, Ideal.span_insert]
  have htot_eq : (Gbase.scalarCone u).totalRank (2 * r + 2) =
      2 ^ (2 * r + 1) + 2 ^ (r + 1) := by
    rw [BoundedFreeComplex.scalarCone_totalRank u hsupp_base, hrank_base]
    calc
      2 * (2 ^ (2 * r) + 2 ^ r) = 2 * 2 ^ (2 * r) + 2 * 2 ^ r := by ring
      _ = 2 ^ (2 * r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ', Nat.pow_succ']
  refine ⟨BoundedFreeComplex.scalarCone_supportedUpTo u hsupp_base,
    BoundedFreeComplex.scalarCone_isMinimal hu_mem hmin_base, ?_, ?_,
    scalarCone_exact_above_one hex_base e₁_base hreg_u, htot_eq, ?_⟩
  · exact ⟨zerothHomology_to_field
      ((scalarCone_zerothHomologyEquiv u I e₀_base).trans
        (idealQuotLinearEquivOfEq hsup_ideal))⟩
  · exact ⟨firstHomology_to_field
      ((scalarCone_firstHomologyEquiv u I e₀_base e₁_base hreg_u).trans
        (idealQuotLinearEquivOfEq hsup_ideal))⟩
  · rw [htot_eq]
    have hprev := even_totalRank_lt_two_pow hr
    calc
      2 ^ (2 * r + 1) + 2 ^ (r + 1) = 2 * (2 ^ (2 * r) + 2 ^ r) := by
        rw [Nat.pow_succ', Nat.pow_succ']; ring
      _ < 2 * 2 ^ (2 * r + 1) := by omega
      _ = 2 ^ (2 * r + 2) := by rw [Nat.pow_succ' (n := 2 * r + 1)]

/-- The odd-dimension characteristic-two Symplectic-Koszul minimal free complex over
`k[x₁, ..., x_{2r+1}]` (`char(k) = 2`), constructed as the scalar mapping cone along `x_{2r+1}` of
the `2r`-variable Symplectic-Koszul retract inside `k[x₁, ..., x_{2r+1}]`. -/
noncomputable def symplecticKoszulOddComplex (r : ℕ) (k : Type*) [Field k] [CharP k 2] :
    BoundedFreeComplex (MvPolynomial (Fin (2 * r + 1)) k) :=
  (symplecticKoszulOddBase r k).scalarCone (MvPolynomial.X (Fin.last (2 * r)))

/-- **Odd-Dimension Symplectic-Koszul Mod-Two Ceiling (`d = 2r + 1`, `c = 2r + 2 ≥ 4`)**:
`symplecticKoszulOddComplex r k` is concentrated in `[0, 2r + 2]`, strictly minimal with respect
to `ker(constantCoeff)`, has the exact mod-`2` Bockstein homology profile
(`H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`), and achieves exact total Betti rank
`2^(2r + 1) + 2^(r + 1) < 2^(2r + 2)` whenever `r ≥ 1`. -/
theorem symplecticKoszulOddComplex_ceiling {r : ℕ} (hr : 1 ≤ r)
    (k : Type*) [Field k] [CharP k 2] :
    let G := symplecticKoszulOddComplex r k
    let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (2 * r + 1)) k →+* k)
    G.SupportedUpTo (2 * r + 2) ∧
    G.IsMinimal m ∧
    Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
    Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
    (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
    G.totalRank (2 * r + 2) = 2 ^ (2 * r + 1) + 2 ^ (r + 1) ∧
    G.totalRank (2 * r + 2) < 2 ^ (2 * r + 2) := by
  rcases symplecticKoszulOddBase_props r k with
    ⟨hsupp_base, hmin_base, ⟨e₀_base⟩, ⟨e₁_base⟩, hex_base, hrank_base⟩
  exact oddScalarCone_ceiling_transfer hr k (symplecticKoszulOddBase r k)
    hsupp_base hmin_base e₀_base e₁_base hex_base hrank_base

/-- **Unified All-Codimension Mod-Two Bockstein Ceiling (`c ≥ 3`)**:
For **every** mixed-characteristic codimension `c ≥ 3` (even or odd) and every field `k` of
characteristic `2`, there exists an explicit strictly minimal free complex `G` over
`k[x₁, ..., x_{c-1}]` concentrated in homological degrees `[0, c]` with the exact mod-`2`
Bockstein homology profile (`H₀(G) ≅_k k`, `H₁(G) ≅_k k`, `Hᵢ(G) = 0` for all `i ≥ 2`) whose
total Betti rank equals
`2^(c - 1) + 2^(c / 2) < 2^c`
(strictly between VandeBogert–Walker Corollary 1.10's `2^(c - 1)` lower bound and the
mixed-characteristic Total Rank target `2^c`, with ratio `1/2 + 2^{-⌈c/2⌉} → 1/2`). -/
theorem modTwoBocksteinCeiling_all_codim {c : ℕ} (hc : 3 ≤ c)
    (k : Type*) [Field k] [CharP k 2] :
    ∃ G : BoundedFreeComplex (MvPolynomial (Fin (c - 1)) k),
      let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (c - 1)) k →+* k)
      G.SupportedUpTo c ∧
      G.IsMinimal m ∧
      Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
      Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
      (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
      G.totalRank c = 2 ^ (c - 1) + 2 ^ (c / 2) ∧
      2 ^ (c - 1) < G.totalRank c ∧
      G.totalRank c < 2 ^ c := by
  by_cases hodd : c % 2 = 1
  · obtain ⟨r, rfl⟩ : ∃ r, c = 2 * r + 1 := ⟨c / 2, by omega⟩
    have hr : 1 ≤ r := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rcases symplecticKoszulEvenComplex_ceiling hr k with
      ⟨hsupp, hmin, hH₀, hH₁, hex, htot, hlt⟩
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    refine ⟨symplecticKoszulEvenComplex r k, hsupp, hmin, hH₀, hH₁, hex, ?_, ?_, hlt⟩
    · change (symplecticKoszulEvenComplex r k).totalRank (2 * r + 1) =
        2 ^ (2 * r) + 2 ^ ((2 * r + 1) / 2)
      rw [htot, hdiv]
    · change 2 ^ (2 * r) < (symplecticKoszulEvenComplex r k).totalRank (2 * r + 1)
      rw [htot]; omega
  · obtain ⟨r, rfl⟩ : ∃ r, c = 2 * r + 2 := ⟨c / 2 - 1, by omega⟩
    have hr : 1 ≤ r := by omega
    have hdiv : (2 * r + 2) / 2 = r + 1 := by omega
    rcases symplecticKoszulOddComplex_ceiling hr k with
      ⟨hsupp, hmin, hH₀, hH₁, hex, htot, hlt⟩
    have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos (r + 1)
    refine ⟨symplecticKoszulOddComplex r k, hsupp, hmin, hH₀, hH₁, hex, ?_, ?_, hlt⟩
    · change (symplecticKoszulOddComplex r k).totalRank (2 * r + 2) =
        2 ^ (2 * r + 1) + 2 ^ ((2 * r + 2) / 2)
      rw [htot, hdiv]
    · change 2 ^ (2 * r + 1) < (symplecticKoszulOddComplex r k).totalRank (2 * r + 2)
      rw [htot]; omega

end TruthMines.BuchsbaumEisenbudHorrocks
