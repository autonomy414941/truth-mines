module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.Arith.Local.Pointed
public import TruthMines.Core.NumberTheory.Arith.CFT.GalLocal
import all TruthMines.Core.NumberTheory.Arith.CFT.Existence
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
import TruthMines.Core.NumberTheory.Arith.CFT.Dual
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeExt
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Galois cohomology with restricted ramification is finite

Let `K` be a number field, `s` a finite set of rational primes and `A` a finite discrete
`G_K`-module. The classes in `H¹(G_K, A)` whose restriction to the inertia subgroup at every
place above a prime outside `s` vanishes form a finite group (`finite_unramifiedOutside`).

## Main statements

* `finite_galChar_unramifiedOutside`: a number field has finitely many Galois characters of
  exponent `e` that are unramified at the finite places above the primes outside `s`.
* `unramifiedOutside A s`: the subgroup of `H¹(G_K, A)` of classes unramified outside `s`.
* `finite_unramifiedOutside`: this subgroup is finite when `A` is finite.

## Proof

The characters correspond to Hecke characters by Core class field theory. A Hecke character of
exponent `e` that is unramified outside `s` is trivial on an open subgroup of the idele group
that contains the principal ideles, and such a subgroup has finite index.

For the cohomology, let `N` be the kernel of the action on `A`. It is open, so `N = G_L` for a
number field `L`. The restriction `H¹(G_K, A) → H¹(N, A)` has finite kernel by
inflation-restriction. An unramified class restricts to a continuous homomorphism `N → A` that
is trivial on inertia, and the characters of `A` turn it into a family of characters of `G_L`
of the first kind, which determines it.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Lemma X.4.3 (finiteness) and
  Proposition VIII.1.6 (abelian extensions of exponent `m` unramified outside `S`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CategoryTheory groupCohomology

/-- **Abelian extensions with restricted ramification.** A number field has finitely many
Galois characters `χ` with `χ ^ e = 1` that are unramified at every finite place above a prime
outside the finite set `s`. -/
theorem finite_galChar_unramifiedOutside {L : IntermediateField ℚ ℂ} [NumberField L]
    {s : Set Nat.Primes} (hs : s.Finite) (e : ℕ) [NeZero e] :
    {χ : GalChar L | χ ^ e = 1 ∧
      ∀ v : FinPlace L, v.resPrime ∉ s → χ.IsUnramified v}.Finite := by
  have hfull : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  have hrec : CFT.Reciprocity := hfull.toReciprocity
  have hopen : IsOpen (Kummer.ray L s e : Set (Idele L)) := Kummer.open_ray hs
  have hd : Idele.diag.range ≤ Kummer.ray L s e := le_sup_right
  have hidx : (Kummer.ray L s e).FiniteIndex := Idele.finiteIndex hopen hd
  have hfin : Finite (Hecke.ann (Kummer.ray L s e)) :=
    Nat.finite_of_card_ne_zero (by rw [Hecke.card_ann hopen hd]; exact hidx.index_ne_zero)
  refine Set.Finite.of_finite_image (f := heckeHom) ?_ ?_
  · refine ((Set.finite_coe_iff (s := (Hecke.ann (Kummer.ray L s e) : Set (Hecke L)))).mp
      hfin).subset ?_
    rintro _ ⟨χ, ⟨hpow, hunr⟩, rfl⟩
    refine Kummer.mem_ann_ray hs ?_ (by rw [← map_pow, hpow, map_one])
    refine (Hecke.tail_le_ker_iff _ _ inf_mem_places).mpr fun v hv ↦ ?_
    rw [← finPlace_pointAt v]
    refine (Match.unramified_iff (pointAt v) (GalChar.match_hecke χ)).mpr fun g hg ↦ ?_
    exact hunr v (fun h ↦ hv ((fin_mem_places v).mpr h)) ⟨g, hg, rfl⟩
  · intro χ _ χ' _ h
    have h' : χ.hecke = χ'.hecke := h
    exact Match.unique_left (GalChar.match_hecke χ) (h' ▸ GalChar.match_hecke χ')

section Restriction

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The restriction of `H¹(G, A)` to an open normal subgroup of a compact group has finite
kernel when `A` is finite. -/
theorem finite_nativeRestriction_eq_zero [CompactSpace G] (A : Rep k G) [Finite A]
    (hA : ∀ a : A, IsLocallyConstant fun g : G ↦ A.ρ g a) (N : Subgroup G) [N.Normal]
    (hN : IsOpen (N : Set G)) : {x : nativeH1 A | nativeRestriction A N x = 0}.Finite := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN
  have : Finite (G ⧸ N) := finite_of_compact_of_discrete
  let B := A.quotientToInvariants N
  have : Finite B := Finite.of_injective (β := A) Subtype.val Subtype.val_injective
  have hH1 : Finite (H1 B) :=
    Finite.of_surjective (fun z : cocycles₁ B ↦ H1π B z)
      fun x ↦ H1_induction_on x fun z ↦ ⟨z, rfl⟩
  have hB : ∀ b : B, IsLocallyConstant fun q : G ⧸ N ↦ B.ρ q b :=
    fun b ↦ IsLocallyConstant.of_discrete _
  have hdom : Finite (nativeH1 B) :=
    Finite.of_injective _ (discreteH1Comparison B hB).injective
  have hex := (native_inflation_restriction A N hA).2
  refine (Set.finite_range (nativeInflation A N)).subset fun x hx ↦ ?_
  exact (hex x).mp hx

end Restriction

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The classes in `H¹(G_K, A)` that are unramified outside `s`: their restriction to the
inertia subgroup of every embedding `ι : ℚ̄ → ℚ̄_p` with `p ∉ s` is zero. -/
def unramifiedOutside (A : Rep ℤ (GK K)) (s : Set Nat.Primes) : AddSubgroup (nativeH1 A) where
  carrier := {x | ∀ p : Nat.Primes, p ∉ s → ∀ ι : qbar →+* Qpbar p,
    nativeRestriction A (inertiaAt K ι) x = 0}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun hx hy p hp ι ↦ by rw [map_add, hx p hp ι, hy p hp ι, add_zero]
  neg_mem' := fun hx p hp ι ↦ by rw [map_neg, hx p hp ι, neg_zero]

/-- **Finiteness of cohomology with restricted ramification.** For a finite discrete
`G_K`-module `A` and a finite set `s` of primes, the group of classes in `H¹(G_K, A)` that are
unramified outside `s` is finite. -/
theorem finite_unramifiedOutside (A : Rep ℤ (GK K)) [Finite A]
    (hA : ∀ a : A, IsLocallyConstant fun g : GK K ↦ A.ρ g a) {s : Set Nat.Primes}
    (hs : s.Finite) : Finite (unramifiedOutside A s) := by
  classical
  -- the kernel of the action is an open normal subgroup, hence `G_L` for a number field `L`
  have hNopen : IsOpen (A.ρ.ker : Set (GK K)) := by
    have hker : (A.ρ.ker : Set (GK K)) = ⋂ a : A, (fun g : GK K ↦ A.ρ g a) ⁻¹' {a} := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h a ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
    rw [hker]
    exact isOpen_iInter_of_finite fun a ↦ hA a {a}
  obtain ⟨L, hL, hKL, hN⟩ := exists_GKrel_eq A.ρ.ker hNopen
  have htriv : ∀ g : GK L, ∀ a : A, A.ρ ⟨g.1, GK_antitone hKL g.2⟩ a = a := fun g a ↦ by
    have hg : (⟨g.1, GK_antitone hKL g.2⟩ : GK K) ∈ A.ρ.ker := hN ▸ (show _ ∈ GKrel K L from g.2)
    rw [MonoidHom.mem_ker.mp hg]
    rfl
  -- a locally constant cocycle for each class
  have hrep : ∀ x : nativeH1 A, ∃ z : cocycles₁ A, IsLocallyConstant (z : GK K → A) ∧
      H1π A z = (discreteH1Comparison A hA x).val :=
    fun x ↦ (mem_continuousClasses_iff A _).mp (discreteH1Comparison A hA x).2
  choose z hzc hz using hrep
  -- its restriction to `G_L` is a locally constant homomorphism
  let c : nativeH1 A → GK L →* Multiplicative A := fun x ↦
    { toFun := fun g ↦ Multiplicative.ofAdd (z x ⟨g.1, GK_antitone hKL g.2⟩)
      map_one' := by
        change Multiplicative.ofAdd (z x 1) = 1
        rw [cocycles₁_map_one]
        rfl
      map_mul' := fun g h ↦ by
        change Multiplicative.ofAdd (z x (⟨g.1, GK_antitone hKL g.2⟩ * ⟨h.1, GK_antitone hKL h.2⟩))
          = _
        rw [(mem_cocycles₁_iff (z x)).mp (z x).2, htriv g, add_comm]
        rfl }
  have hc : ∀ x, IsLocallyConstant (c x) := fun x ↦
    ((hzc x).comp_continuous (continuous_subtype_val.subtype_mk _)).comp Multiplicative.ofAdd
  -- characters of `A` that separate its elements
  have hsep : ∀ a : Multiplicative A, ∃ φ : Multiplicative A →* qbarˣ, a ≠ 1 → φ a ≠ 1 := by
    intro a
    by_cases ha : a = 1
    · exact ⟨1, fun h ↦ (h ha).elim⟩
    · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
        (Multiplicative A) qbar ha
      exact ⟨φ, fun _ ↦ hφ⟩
  choose lam hlam using hsep
  let χ : nativeH1 A → Multiplicative A → GalChar L := fun x a ↦
    { toMonoidHom := ((Units.coeHom qbar).comp (lam a)).comp (c x)
      isOpen_ker := by
        rw [← MonoidHom.comap_ker]
        exact hc x (((Units.coeHom qbar).comp (lam a)).ker : Set (Multiplicative A)) }
  have hχ : ∀ x a g, χ x a g = (lam a (c x g) : qbar) := fun _ _ _ ↦ rfl
  let e := Nat.card (Multiplicative A)
  have : NeZero e := ⟨Nat.card_pos.ne'⟩
  -- the target of the comparison map is finite
  have hX := finite_galChar_unramifiedOutside (L := L) hs e
  have hY : (Set.pi Set.univ fun _ : Multiplicative A ↦
      {χ : GalChar L | χ ^ e = 1 ∧ ∀ v : FinPlace L, v.resPrime ∉ s → χ.IsUnramified v}).Finite :=
    Set.Finite.pi fun _ ↦ hX
  have hK := finite_nativeRestriction_eq_zero A hA A.ρ.ker hNopen
  -- classes with the same characters have the same restriction to the kernel of the action
  have hfib : ∀ x y : nativeH1 A, χ x = χ y → nativeRestriction A A.ρ.ker (x - y) = 0 := by
    intro x y hxy
    have hzxy : H1π A (z x - z y) = (discreteH1Comparison A hA (x - y)).val := by
      rw [map_sub, map_sub, hz x, hz y]
      rfl
    refine (nativeRestriction_eq_zero_iff A hA A.ρ.ker (x - y) (z x - z y) hzxy).mpr ⟨0, fun g ↦ ?_⟩
    rw [map_zero, sub_zero]
    change z x g - z y g = 0
    by_contra hne
    have hgK : (g : GK K) ∈ GKrel K L := by
      rw [hN]
      exact g.2
    have hgL : ((g : GK K) : GQ) ∈ GK L := Subgroup.mem_subgroupOf.mp hgK
    let g' : GK L := ⟨_, hgL⟩
    have hcg : c x g' / c y g' ≠ 1 := fun h ↦ hne (Multiplicative.ofAdd.injective h)
    have h1 := hlam _ hcg
    have h2 : (lam (c x g' / c y g') (c x g') : qbar) = lam (c x g' / c y g') (c y g') := by
      rw [← hχ, ← hχ, hxy]
    rw [map_div, Ne, div_eq_one] at h1
    exact h1 (Units.ext h2)
  -- unramified classes give unramified characters of exponent `e`
  have hmem : ∀ x ∈ unramifiedOutside A s, χ x ∈ Set.pi Set.univ fun _ : Multiplicative A ↦
      {χ : GalChar L | χ ^ e = 1 ∧ ∀ v : FinPlace L, v.resPrime ∉ s → χ.IsUnramified v} := by
    intro x hx a _
    refine ⟨?_, fun v hv g hg ↦ ?_⟩
    · ext g
      rw [Char.pow_apply, hχ, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one]
      rfl
    · obtain ⟨h, hh, rfl⟩ := hg
      obtain ⟨a₀, ha₀⟩ := (nativeRestriction_eq_zero_iff A hA (inertiaAt K (pointAt v)) x (z x)
        (hz x)).mp (hx v.resPrime hv (pointAt v))
      have hmemI : (⟨(resK L (pointAt v) h).1, GK_antitone hKL (resK L (pointAt v) h).2⟩ : GK K) ∈
          inertiaAt K (pointAt v) :=
        ⟨⟨h.1, localGal_antitone (pointAt v) hKL h.2⟩, hh, rfl⟩
      have h0 := ha₀ ⟨_, hmemI⟩
      rw [htriv, sub_self] at h0
      change (lam a (c x (resK L (pointAt v) h)) : qbar) = 1
      have hc1 : c x (resK L (pointAt v) h) = 1 := congrArg Multiplicative.ofAdd h0
      rw [hc1, map_one]
      rfl
  -- assemble
  refine (Set.finite_coe_iff (s := (unramifiedOutside A s : Set (nativeH1 A)))).mpr
    ((Set.Finite.preimage' hY fun f _ ↦ ?_).subset fun x hx ↦ hmem x hx)
  rcases (χ ⁻¹' {f}).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact Set.finite_empty
  · refine (hK.image (· + x₀)).subset fun x hx ↦ ⟨x - x₀, hfib x x₀ ?_, sub_add_cancel x x₀⟩
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hx₀).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
