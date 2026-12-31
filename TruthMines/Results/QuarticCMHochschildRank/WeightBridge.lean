module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.Results.QuarticCMHochschildRank.TwoPlaceBridge

/-!
# Weight-Space Decomposition and Block-Rank Bridge on `DolbeaultCohomology K 8`

This module proves Theorem 1 (`hochschildContractionRank2_eq_contractionNumber`), showing that for
every characteristic-zero field `K`, nonzero parameters `u ≠ 0`, `v ≠ 0`, and `5 × 5` coefficient
matrix `e : Entry K`, the genuine degree-2 Hochschild contraction rank
`hochschildContractionRank2 (quarticCMCharacter u v e)` on Mathlib's `16`-generator exterior algebra
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` equals
`contractionNumber u v e = 72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂`.

The proof proceeds in four stages:
1. Expressing `LinearMap.range (hochschildContraction 2 γ)` under `dolbeaultGrassmannEquiv K 8` as
   the span of the `120` ordered Grassmann operator pairs `grassGenOp16 K p ∘ grassGenOp16 K q`
   (`0 ≤ p < q < 16`).
2. Constructing the Koszul unshuffle equivalence `unshuffleEquiv : GrassmannSpace K 16 ≃ₗ[K]
   (Mask8 × Mask8 → K)`, which intertwines place-`0` and place-`1` creation/annihilation operators
   with `8`-bit single-place operators (evaluated via integer quadratic polynomials `QuadZ`) and
   factorizes `toGrassmann K 8 (placeBasisForm u 0 a * placeBasisForm v 1 b)` as a pure tensor
   product.
3. Partitioning the `120` pairs by `4`-block weight shift
   `delta16 : TwoPlaceMask → (ℤ × ℤ) × (ℤ × ℤ)` (`TwoPlaceMask = Mask8 × Mask8`) into `10`
   pairwise disjoint-support subspaces (`finrank_iSup_of_disjoint_support`), and reducing all `10`
   blocks via signed sub-block transposition (`swapFirstEquiv`, `swapSecondEquiv`) and place
   transposition (`flipTwoPlace`) to three base blocks: `Inter02` (`16` columns), `Diag0` (`6`
   columns), and `Cross01` (`16` columns).
4. Computing the exact kernel dimension of each base block (`finrank_inter02`, `finrank_diag0`,
   `finrank_cross01`):
   * `Inter02` (`16` columns): `LinearMap.ker (linCombMap (interCol u v e 0 0))` has dimension `0`
     when `hasMix e` holds (rank `16`) and dimension `4` when `¬ hasMix e` (rank `12`).
   * `Diag0` (`6` columns): `LinearMap.ker (linCombMap (diagCol u v e 0))` is `K`-linearly
     isomorphic to `K × LinearMap.ker (hankel e).transpose.mulVecLin`, giving rank `3 + rk H₁` and
     retaining `1` unavoidable kernel dimension per diagonal block (`4 × 1 = 4` across the four
     diagonal blocks).
   * `Cross01` (`16` columns): `LinearMap.ker (linCombMap (crossCol u v e))` is `K`-linearly
     isomorphic via `crossKerMap` to `(Fin 2 → K) × LinearMap.ker (hankel e).transpose.mulVecLin ×
     LinearMap.ker (hankel e).transpose.mulVecLin ×
     LinearMap.ker (kernelMatrix u e).transpose.mulVecLin`, giving rank `6 + 2 rk H₁ + rk K₁` and
     retaining `2` unavoidable kernel dimensions per coupled block (`2 × 2 = 4` across the two
     coupled blocks; together `4 + 4 = 8 = 120 - 112` account for the eight unavoidable kernel
     dimensions at full matrix rank).
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators ExteriorAlgebra

section DisjointSupportAndRankNullity

variable {K : Type*} [Field K]

/-- Linear combination map `(C → K) →ₗ[K] V` associated to an indexed family `v : C → V`. -/
def linCombMap {C V : Type*} [Fintype C] [AddCommGroup V] [Module K V]
    (v : C → V) : (C → K) →ₗ[K] V where
  toFun x := ∑ c : C, x c • v c
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

lemma range_linCombMap {C V : Type*} [Fintype C] [DecidableEq C] [AddCommGroup V] [Module K V]
    (v : C → V) :
    LinearMap.range (linCombMap (K := K) v) = Submodule.span K (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ (x c) (Submodule.subset_span ⟨c, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨c₀, rfl⟩
    refine ⟨fun c => if c = c₀ then 1 else 0, ?_⟩
    dsimp [linCombMap]
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma finrank_span_range_add_finrank_ker {C V : Type*} [Fintype C] [DecidableEq C]
    [AddCommGroup V] [Module K V] (v : C → V) :
    Module.finrank K (Submodule.span K (Set.range v)) +
      Module.finrank K (LinearMap.ker (linCombMap (K := K) v)) = Fintype.card C := by
  rw [← range_linCombMap v]
  have h := LinearMap.finrank_range_add_finrank_ker (linCombMap (K := K) v)
  rwa [Module.finrank_pi K] at h

lemma finrank_matrix_add_finrank_ker_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    A.rank + Module.finrank K (LinearMap.ker A.transpose.mulVecLin) = Fintype.card m := by
  have h := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [Module.finrank_pi K] at h
  have hr : A.rank = Module.finrank K (LinearMap.range A.transpose.mulVecLin) := by
    rw [← Matrix.rank_transpose]; rfl
  omega

/-- If finitely many subspaces `W b ≤ (I → K)` have pairwise disjoint coordinate supports witnessed
by a tag function `tag : I → Option B`, then `finrank (⨆ b, W b) = ∑ b, finrank (W b)`. -/
lemma finrank_iSup_of_disjoint_support {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (tag : I → Option B) (W : B → Submodule K (I → K))
    (htag : ∀ b : B, ∀ f ∈ W b, ∀ i : I, f i ≠ 0 → tag i = some b) :
    Module.finrank K ↥(⨆ b : B, W b) = ∑ b : B, Module.finrank K (W b) := by
  let phi : (∀ b : B, W b) →ₗ[K] ↥(⨆ b : B, W b) :=
    { toFun := fun w =>
        ⟨∑ b : B, (w b : I → K),
          Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem b (w b).2⟩
      map_add' := fun w₁ w₂ => by
        ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext i; simp [Finset.mul_sum] }
  have hinj : Function.Injective phi := by
    intro w₁ w₂ hEq
    have hdiff : ∑ b : B, ((w₁ b : I → K) - (w₂ b : I → K)) = 0 := by
      have hval := congrArg Subtype.val hEq
      dsimp [phi] at hval
      funext i
      have hi := congrFun hval i
      simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.zero_apply] at hi ⊢
      exact sub_eq_zero.mpr hi
    funext b₀
    apply Subtype.ext
    funext i
    have hmem : (w₁ b₀ : I → K) - (w₂ b₀ : I → K) ∈ W b₀ :=
      Submodule.sub_mem _ (w₁ b₀).2 (w₂ b₀).2
    by_contra hne
    have hne' : ((w₁ b₀ : I → K) - (w₂ b₀ : I → K)) i ≠ 0 := sub_ne_zero.mpr hne
    have hti : tag i = some b₀ := htag b₀ _ hmem i hne'
    have hsum_i := congrFun hdiff i
    simp only [Finset.sum_apply, Pi.zero_apply] at hsum_i
    rw [Finset.sum_eq_single b₀] at hsum_i
    · exact hne' hsum_i
    · intro b _ hbb₀
      have hmem_b : (w₁ b : I → K) - (w₂ b : I → K) ∈ W b :=
        Submodule.sub_mem _ (w₁ b).2 (w₂ b).2
      by_contra hneb
      have htb := htag b _ hmem_b i hneb
      rw [hti] at htb
      exact hbb₀ (Option.some.inj htb).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsurj : Function.Surjective phi := by
    rintro ⟨y, hy⟩
    have hrange : y ∈ Set.range (fun w : ∀ b : B, W b => (phi w : I → K)) := by
      let S : Submodule K (I → K) :=
        LinearMap.range (Submodule.subtype (⨆ b : B, W b) ∘ₗ phi)
      change y ∈ (S : Set (I → K))
      suffices hle : (⨆ b : B, W b) ≤ S from hle hy
      rw [iSup_le_iff]
      intro b₀ x hx
      refine ⟨fun b => if h : b = b₀ then ⟨x, h ▸ hx⟩ else 0, ?_⟩
      dsimp [phi]
      rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hbb₀; simp [hbb₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    rcases hrange with ⟨w, hw⟩
    exact ⟨w, Subtype.ext hw⟩
  have hequiv : (∀ b : B, W b) ≃ₗ[K] ↥(⨆ b : B, W b) :=
    LinearEquiv.ofBijective phi ⟨hinj, hsurj⟩
  rw [← hequiv.finrank_eq, Module.finrank_pi_fintype K]

end DisjointSupportAndRankNullity

section HochschildToGrassmann

/-- Ordered pair `(p, q)` of indices in `Fin 16` with `p < q` (`120` pairs). -/
abbrev OrderedPair16 : Type := {pq : Fin 16 × Fin 16 // pq.1 < pq.2}

/-- Standard `p`-th basis generator of `HochschildGen K 8 = Dual(HolCotangent K 8) × AntiCotangent K 8`. -/
def stdHochschildGen (K : Type*) [CommRing K] (p : Fin 16) : HochschildGen K 8 :=
  if hp : p.val < 8 then
    (LinearMap.proj ⟨p.val, hp⟩, 0)
  else
    (0, Pi.single ⟨p.val - 8, by omega⟩ 1)

/-- Coordinate `p` of `v : HochschildGen K 8` with respect to `stdHochschildGen`. -/
def hochschildCoord {K : Type*} [CommRing K] (v : HochschildGen K 8) (p : Fin 16) : K :=
  if hp : p.val < 8 then
    v.1 (Pi.single ⟨p.val, hp⟩ 1)
  else
    v.2 ⟨p.val - 8, by omega⟩

lemma hochschildGen_eq_sum_std {K : Type*} [CommRing K] (v : HochschildGen K 8) :
    v = ∑ p : Fin 16, hochschildCoord v p • stdHochschildGen K p := by
  apply Prod.ext
  · -- First projection: Dual K (Fin 8 → K)
    apply LinearMap.ext
    intro x
    simp only [Prod.fst_sum, Prod.smul_fst, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hx : x = ∑ i : Fin 8, x i • Pi.single i (1 : K) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hx, map_sum]
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    have hright : ∑ i : Fin 8,
        hochschildCoord v (Fin.natAdd 8 i) * (stdHochschildGen K (Fin.natAdd 8 i)).1 x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ 8 + i.val < 8 := by omega
      dsimp [stdHochschildGen]
      rw [dite_eq_right hnot]
      simp
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul]
    dsimp [hochschildCoord, stdHochschildGen]
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
    dsimp
    ring
  · -- Second projection: AntiCotangent K 8 = Fin 8 → K
    funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add (a := 8) (b := 8)]
    have hleft : ∑ i : Fin 8,
        hochschildCoord v (Fin.castAdd 8 i) * (stdHochschildGen K (Fin.castAdd 8 i)).2 j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [stdHochschildGen]
      rw [dite_eq_left i.isLt]
      simp
    rw [hleft, zero_add, Finset.sum_eq_single j]
    · have hnot : ¬ 8 + j.val < 8 := by omega
      dsimp [hochschildCoord, stdHochschildGen]
      rw [dite_eq_right hnot, dite_eq_right hnot]
      have hj : (⟨8 + j.val - 8, by omega⟩ : Fin 8) = j := by ext; dsimp; omega
      rw [hj]
      simp
    · intro i _ hij
      have hnot : ¬ 8 + i.val < 8 := by omega
      dsimp [stdHochschildGen]
      rw [dite_eq_right hnot]
      have hi : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := by ext; dsimp; omega
      rw [hi]
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Degree-1 Hochschild generator operator on `GrassmannSpace K 16`: annihilation on `0..7`,
creation on `8..15`. -/
def grassGenOp16 (K : Type*) [CommRing K] (p : Fin 16) : Module.End K (GrassmannSpace K 16) :=
  if p.val < 8 then grassAnnihilate p else grassCreate p

lemma toGrassmann_hochschildGenOp_std {K : Type*} [CommRing K]
    (p : Fin 16) (ω : DolbeaultCohomology K 8) :
    toGrassmann K 8 (hochschildGenOp (stdHochschildGen K p) ω) =
      grassGenOp16 K p (toGrassmann K 8 ω) := by
  by_cases hp : p.val < 8
  · rw [hochschildGenOp, TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildGenOp_apply]
    dsimp [stdHochschildGen, grassGenOp16]
    rw [dite_eq_left hp, ite_eq_left hp]
    have hzero : ((0 : HolCotangent K 8), (0 : AntiCotangent K 8)) = (0 : CotangentSpace K 8) := rfl
    simp only [hzero, map_zero, zero_mul, add_zero]
    simpa using toGrassmann_contractLeft_hol (K := K) (d := 8) ⟨p.val, hp⟩ ω
  · rw [hochschildGenOp, TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildGenOp_apply]
    dsimp [stdHochschildGen, grassGenOp16]
    rw [dite_eq_right hp, ite_eq_right hp]
    have hlift : liftHolDual (0 : Module.Dual K (HolCotangent K 8)) = 0 := by
      apply LinearMap.ext; intro x; rfl
    simp only [hlift, map_zero, LinearMap.zero_apply, zero_add]
    have hvec : ((0 : HolCotangent K 8),
        (Pi.single (⟨p.val - 8, by omega⟩ : Fin 8) (1 : K) : AntiCotangent K 8)) =
        cotangentStdVec (K := K) 8 p := by
      dsimp [cotangentStdVec]
      rw [dite_eq_right hp]
    rw [hvec, toGrassmann_mul, dolbeaultToGrassmannEnd_stdVec]

lemma hochschildContractionRank2_eq_finrank_grassSpan {K : Type*} [Field K]
    (γ : DolbeaultCohomology K 8) :
    hochschildContractionRank2 γ =
      Module.finrank K (Submodule.span K (Set.range fun pq : OrderedPair16 =>
        grassGenOp16 K pq.1.1 (grassGenOp16 K pq.1.2 (toGrassmann K 8 γ)))) := by
  let S : Submodule K (GrassmannSpace K 16) :=
    Submodule.span K (Set.range fun pq : OrderedPair16 =>
      grassGenOp16 K pq.1.1 (grassGenOp16 K pq.1.2 (toGrassmann K 8 γ)))
  have hmap_eq : Submodule.map (toGrassmann K 8)
      (LinearMap.range (hochschildContraction 2 γ)) = S := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨Ξ, hΞ⟩, rfl⟩, rfl⟩
      change toGrassmann K 8 (hochschildAction Ξ γ) ∈ S
      change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι K :
        HochschildGen K 8 →ₗ[K] HochschildPolyvectors K 8)) ^ 2 at hΞ
      rw [sq] at hΞ
      refine Submodule.mul_induction_on hΞ ?_ ?_
      · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        rw [hochschildGen_eq_sum_std x, hochschildGen_eq_sum_std y,
          map_sum, map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem S fun p _ => ?_
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem S fun q _ => ?_
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          AlgHom.map_smul_of_tower, LinearMap.smul_apply, map_smul]
        refine Submodule.smul_mem S _ ?_
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · rw [map_mul, Module.End.mul_apply, hochschildAction,
            TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
            TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
            toGrassmann_hochschildGenOp_std, toGrassmann_hochschildGenOp_std]
          exact Submodule.subset_span ⟨⟨(p, q), hpq⟩, rfl⟩
        · rw [ExteriorAlgebra.ι_sq_zero, map_zero, LinearMap.zero_apply, map_zero]
          exact Submodule.zero_mem S
        · rw [exterior_ι_anticomm (K := K) (stdHochschildGen K p) (stdHochschildGen K q),
            map_neg, LinearMap.neg_apply, map_neg, map_mul, Module.End.mul_apply,
            hochschildAction, TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
            TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
            toGrassmann_hochschildGenOp_std, toGrassmann_hochschildGenOp_std]
          exact Submodule.neg_mem S (Submodule.subset_span ⟨⟨(q, p), hqp⟩, rfl⟩)
      · intro a b ha hb
        rw [map_add, LinearMap.add_apply, map_add]
        exact Submodule.add_mem S ha hb
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨p, q⟩, hpq⟩, rfl⟩
      let Ξ : HochschildPolyvectors K 8 :=
        ExteriorAlgebra.ι K (stdHochschildGen K p) * ExteriorAlgebra.ι K (stdHochschildGen K q)
      have hΞ : Ξ ∈ (⋀[K]^2 (HochschildGen K 8)) := by
        change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι K)) ^ 2
        rw [sq]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
      refine ⟨hochschildContraction 2 γ ⟨Ξ, hΞ⟩, LinearMap.mem_range_self _ _, ?_⟩
      change toGrassmann K 8 (hochschildAction Ξ γ) = _
      dsimp [Ξ]
      rw [map_mul, Module.End.mul_apply, hochschildAction,
        TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
        TruthMines.Core.AlgebraicGeometry.Hodge.coordHochschildAction_ι,
        toGrassmann_hochschildGenOp_std, toGrassmann_hochschildGenOp_std]
  dsimp [hochschildContractionRank2]
  have hinj : Function.Injective (toGrassmann K 8) := (dolbeaultGrassmannEquiv K 8).injective
  have heq := (Submodule.equivMapOfInjective (toGrassmann K 8) hinj
    (LinearMap.range (hochschildContraction 2 γ))).finrank_eq
  rwa [hmap_eq] at heq

end HochschildToGrassmann

section KoszulUnshuffleAndLocalModel

/-- Balanced `8`-bit mask type `((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))`
representing the `4` holomorphic and `4` antiholomorphic bits of a single real place. -/
abbrev B2 := Bool × Bool
abbrev B4 := B2 × B2
abbrev Mask8 := B4 × B4

/-- Two-place bitmask pair `(m₀, m₁)`. -/
abbrev TwoPlaceMask := Mask8 × Mask8

/-- Unshuffled two-place Grassmann function space `Mask8 × Mask8 → K`. -/
abbrev TwoPlaceSpace (K : Type*) := TwoPlaceMask → K

def mask8Bit (m : Mask8) : Fin 8 → Bool
  | ⟨0, _⟩ => m.1.1.1 | ⟨1, _⟩ => m.1.1.2 | ⟨2, _⟩ => m.1.2.1 | ⟨3, _⟩ => m.1.2.2
  | ⟨4, _⟩ => m.2.1.1 | ⟨5, _⟩ => m.2.1.2 | ⟨6, _⟩ => m.2.2.1 | ⟨7, _⟩ => m.2.2.2

def ofFnMask8 (f : Fin 8 → Bool) : Mask8 :=
  (((f 0, f 1), (f 2, f 3)), ((f 4, f 5), (f 6, f 7)))

def emptyMask8 : Mask8 :=
  (((false, false), (false, false)), ((false, false), (false, false)))

def ofHexMask8 (n : ℕ) : Mask8 :=
  (((Nat.testBit n 0, Nat.testBit n 1), (Nat.testBit n 2, Nat.testBit n 3)),
   ((Nat.testBit n 4, Nat.testBit n 5), (Nat.testBit n 6, Nat.testBit n 7)))

def setMask8 (m : Mask8) (i : Fin 8) (v : Bool) : Mask8 :=
  ofFnMask8 (Function.update (mask8Bit m) i v)

def countBelow8 (i : Fin 8) (m : Mask8) : ℕ :=
  (if 0 < i.val && mask8Bit m 0 then 1 else 0) +
  (if 1 < i.val && mask8Bit m 1 then 1 else 0) +
  (if 2 < i.val && mask8Bit m 2 then 1 else 0) +
  (if 3 < i.val && mask8Bit m 3 then 1 else 0) +
  (if 4 < i.val && mask8Bit m 4 then 1 else 0) +
  (if 5 < i.val && mask8Bit m 5 then 1 else 0) +
  (if 6 < i.val && mask8Bit m 6 then 1 else 0) +
  (if 7 < i.val && mask8Bit m 7 then 1 else 0)

def countHol8 (m : Mask8) : ℕ :=
  (if m.1.1.1 then 1 else 0) + (if m.1.1.2 then 1 else 0) +
  (if m.1.2.1 then 1 else 0) + (if m.1.2.2 then 1 else 0)

def countAnti8 (m : Mask8) : ℕ :=
  (if m.2.1.1 then 1 else 0) + (if m.2.1.2 then 1 else 0) +
  (if m.2.2.1 then 1 else 0) + (if m.2.2.2 then 1 else 0)

def pop8 (m : Mask8) : ℕ := countHol8 m + countAnti8 m

def koszulSign (K : Type*) [CommRing K] (m₀ m₁ : Mask8) : K :=
  (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁)

lemma neg_one_pow_self_mul {K : Type*} [CommRing K] (n : ℕ) :
    (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma neg_one_pow_eq_of_mod_two {K : Type*} [CommRing K] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : K) ^ a = (-1 : K) ^ b := by
  have ha : (-1 : K) ^ a = (-1 : K) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2]
    rw [pow_add, pow_mul]
    norm_num
  have hb : (-1 : K) ^ b = (-1 : K) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [ha, hb, h]

def placeIdx (off : Fin 2) (l : Fin 8) : Fin 16 :=
  if l.val < 4 then ⟨4 * off.val + l.val, by omega⟩
  else ⟨8 + 4 * off.val + (l.val - 4), by omega⟩

def projMask8 (off : Fin 2) (m : BitMask 16) : Mask8 :=
  ofFnMask8 (fun l => m (placeIdx off l))

def mergeMask8 (m₀ m₁ : Mask8) : BitMask 16 := fun q =>
  if _ : q.val < 4 then mask8Bit m₀ ⟨q.val, by omega⟩
  else if _ : q.val < 8 then mask8Bit m₁ ⟨q.val - 4, by omega⟩
  else if _ : q.val < 12 then mask8Bit m₀ ⟨4 + (q.val - 8), by omega⟩
  else mask8Bit m₁ ⟨4 + (q.val - 12), by omega⟩

lemma projMask8_zero_merge (m₀ m₁ : Mask8) :
    projMask8 0 (mergeMask8 m₀ m₁) = m₀ := by
  rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl

lemma projMask8_one_merge (m₀ m₁ : Mask8) :
    projMask8 1 (mergeMask8 m₀ m₁) = m₁ := by
  rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl

lemma mergeMask8_proj (m : BitMask 16) :
    mergeMask8 (projMask8 0 m) (projMask8 1 m) = m := by
  funext q; fin_cases q <;> rfl

lemma mergeMask8_placeIdx_zero (m₀ m₁ : Mask8) (l : Fin 8) :
    mergeMask8 m₀ m₁ (placeIdx 0 l) = mask8Bit m₀ l := by
  fin_cases l <;> rfl

lemma mergeMask8_placeIdx_one (m₀ m₁ : Mask8) (l : Fin 8) :
    mergeMask8 m₀ m₁ (placeIdx 1 l) = mask8Bit m₁ l := by
  fin_cases l <;> rfl

lemma update_mergeMask8_place0 (m₀ m₁ : Mask8) (l : Fin 8) (v : Bool) :
    Function.update (mergeMask8 m₀ m₁) (placeIdx 0 l) v =
      mergeMask8 (setMask8 m₀ l v) m₁ := by
  funext q; fin_cases l <;> fin_cases q <;> rfl

lemma update_mergeMask8_place1 (m₀ m₁ : Mask8) (l : Fin 8) (v : Bool) :
    Function.update (mergeMask8 m₀ m₁) (placeIdx 1 l) v =
      mergeMask8 m₀ (setMask8 m₁ l v) := by
  funext q; fin_cases l <;> fin_cases q <;> rfl

/-- Koszul unshuffle linear equivalence `GrassmannSpace K 16 ≃ₗ[K] TwoPlaceSpace K`
compensating for the transposition of `hol₁ (4..7)` and `anti₀ (8..11)`. -/
def unshuffleEquiv (K : Type*) [CommRing K] :
    GrassmannSpace K 16 ≃ₗ[K] TwoPlaceSpace K where
  toFun g p := koszulSign K p.1 p.2 * g (mergeMask8 p.1 p.2)
  map_add' g₁ g₂ := by funext p; dsimp; ring
  map_smul' c g := by funext p; dsimp; ring
  invFun F m := koszulSign K (projMask8 0 m) (projMask8 1 m) * F (projMask8 0 m, projMask8 1 m)
  left_inv g := by
    funext m
    dsimp [koszulSign]
    rw [mergeMask8_proj, ← mul_assoc, neg_one_pow_self_mul, one_mul]
  right_inv F := by
    funext ⟨m₀, m₁⟩
    dsimp [koszulSign]
    rw [projMask8_zero_merge, projMask8_one_merge, ← mul_assoc, neg_one_pow_self_mul, one_mul]

private lemma countBelow16_expand (i : Fin 16) (m : BitMask 16) :
    countBelow i m =
      (if 0 < i.val ∧ m 0 = true then 1 else 0) +
      (if 1 < i.val ∧ m 1 = true then 1 else 0) +
      (if 2 < i.val ∧ m 2 = true then 1 else 0) +
      (if 3 < i.val ∧ m 3 = true then 1 else 0) +
      (if 4 < i.val ∧ m 4 = true then 1 else 0) +
      (if 5 < i.val ∧ m 5 = true then 1 else 0) +
      (if 6 < i.val ∧ m 6 = true then 1 else 0) +
      (if 7 < i.val ∧ m 7 = true then 1 else 0) +
      (if 8 < i.val ∧ m 8 = true then 1 else 0) +
      (if 9 < i.val ∧ m 9 = true then 1 else 0) +
      (if 10 < i.val ∧ m 10 = true then 1 else 0) +
      (if 11 < i.val ∧ m 11 = true then 1 else 0) +
      (if 12 < i.val ∧ m 12 = true then 1 else 0) +
      (if 13 < i.val ∧ m 13 = true then 1 else 0) +
      (if 14 < i.val ∧ m 14 = true then 1 else 0) +
      (if 15 < i.val ∧ m 15 = true then 1 else 0) := by
  dsimp [countBelow]
  rw [Finset.card_filter, Fin.sum_univ_add (a := 8) (b := 8),
    Fin.sum_univ_eight, Fin.sum_univ_eight]
  change (if 0 < i.val ∧ m 0 = true then 1 else 0) +
    (if 1 < i.val ∧ m 1 = true then 1 else 0) +
    (if 2 < i.val ∧ m 2 = true then 1 else 0) +
    (if 3 < i.val ∧ m 3 = true then 1 else 0) +
    (if 4 < i.val ∧ m 4 = true then 1 else 0) +
    (if 5 < i.val ∧ m 5 = true then 1 else 0) +
    (if 6 < i.val ∧ m 6 = true then 1 else 0) +
    (if 7 < i.val ∧ m 7 = true then 1 else 0) +
    ((if 8 < i.val ∧ m 8 = true then 1 else 0) +
    (if 9 < i.val ∧ m 9 = true then 1 else 0) +
    (if 10 < i.val ∧ m 10 = true then 1 else 0) +
    (if 11 < i.val ∧ m 11 = true then 1 else 0) +
    (if 12 < i.val ∧ m 12 = true then 1 else 0) +
    (if 13 < i.val ∧ m 13 = true then 1 else 0) +
    (if 14 < i.val ∧ m 14 = true then 1 else 0) +
    (if 15 < i.val ∧ m 15 = true then 1 else 0)) = _
  omega

private lemma mergeMask8_bits (m₀ m₁ : Mask8) :
    mergeMask8 m₀ m₁ 0 = m₀.1.1.1 ∧ mergeMask8 m₀ m₁ 1 = m₀.1.1.2 ∧
    mergeMask8 m₀ m₁ 2 = m₀.1.2.1 ∧ mergeMask8 m₀ m₁ 3 = m₀.1.2.2 ∧
    mergeMask8 m₀ m₁ 4 = m₁.1.1.1 ∧ mergeMask8 m₀ m₁ 5 = m₁.1.1.2 ∧
    mergeMask8 m₀ m₁ 6 = m₁.1.2.1 ∧ mergeMask8 m₀ m₁ 7 = m₁.1.2.2 ∧
    mergeMask8 m₀ m₁ 8 = m₀.2.1.1 ∧ mergeMask8 m₀ m₁ 9 = m₀.2.1.2 ∧
    mergeMask8 m₀ m₁ 10 = m₀.2.2.1 ∧ mergeMask8 m₀ m₁ 11 = m₀.2.2.2 ∧
    mergeMask8 m₀ m₁ 12 = m₁.2.1.1 ∧ mergeMask8 m₀ m₁ 13 = m₁.2.1.2 ∧
    mergeMask8 m₀ m₁ 14 = m₁.2.2.1 ∧ mergeMask8 m₀ m₁ 15 = m₁.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma countBelow_placeIdx_zero (l : Fin 8) (m₀ m₁ : Mask8) :
    countBelow (placeIdx 0 l) (mergeMask8 m₀ m₁) =
      countBelow8 l m₀ + (if l.val < 4 then 0 else countHol8 m₁) := by
  rcases mergeMask8_bits m₀ m₁ with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by
    fin_cases l <;> decide
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [countBelow16_expand, b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, b12, b13, b14, b15]
    dsimp [placeIdx, countBelow8, countHol8, mask8Bit]
    try norm_num
    try omega

private lemma countBelow_placeIdx_one (l : Fin 8) (m₀ m₁ : Mask8) :
    countBelow (placeIdx 1 l) (mergeMask8 m₀ m₁) =
      countBelow8 l m₁ + (if l.val < 4 then countHol8 m₀ else pop8 m₀) := by
  rcases mergeMask8_bits m₀ m₁ with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by
    fin_cases l <;> decide
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [countBelow16_expand, b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, b12, b13, b14, b15]
    dsimp [placeIdx, countBelow8, countHol8, countAnti8, pop8, mask8Bit]
    try norm_num
    try omega

private lemma countAnti8_setMask8_false (m₀ : Mask8) (l : Fin 8)
    (hl : mask8Bit m₀ l = true) :
    countAnti8 m₀ = countAnti8 (setMask8 m₀ l false) + (if l.val < 4 then 0 else 1) := by
  rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l hl; decide

private lemma countAnti8_setMask8_true (m₀ : Mask8) (l : Fin 8)
    (hl : mask8Bit m₀ l = false) :
    countAnti8 (setMask8 m₀ l true) = countAnti8 m₀ + (if l.val < 4 then 0 else 1) := by
  rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l hl; decide

private lemma countHol8_setMask8_false (m₁ : Mask8) (l : Fin 8)
    (hl : mask8Bit m₁ l = true) :
    countHol8 m₁ = countHol8 (setMask8 m₁ l false) + (if l.val < 4 then 1 else 0) := by
  rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l hl; decide

private lemma countHol8_setMask8_true (m₁ : Mask8) (l : Fin 8)
    (hl : mask8Bit m₁ l = false) :
    countHol8 (setMask8 m₁ l true) = countHol8 m₁ + (if l.val < 4 then 1 else 0) := by
  rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l hl; decide

/-- Single-place creation operator on `Mask8 → K`. -/
def grassCreate8 {K : Type*} [CommRing K] (l : Fin 8) (f : Mask8 → K) (m : Mask8) : K :=
  if mask8Bit m l = true then
    ((-1 : K) ^ countBelow8 l m) * f (setMask8 m l false)
  else 0

/-- Single-place annihilation operator on `Mask8 → K`. -/
def grassAnnihilate8 {K : Type*} [CommRing K] (l : Fin 8) (f : Mask8 → K) (m : Mask8) : K :=
  if mask8Bit m l = false then
    ((-1 : K) ^ countBelow8 l m) * f (setMask8 m l true)
  else 0

/-- Single-place Hochschild generator operator on `Mask8 → K` (`0..3` annihilate, `4..7` create). -/
def grassGenOp8 {K : Type*} [CommRing K] (l : Fin 8) (f : Mask8 → K) (m : Mask8) : K :=
  if l.val < 4 then grassAnnihilate8 l f m else grassCreate8 l f m

lemma unshuffle_grassCreate_place0 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassCreate (placeIdx 0 l) g) (m₀, m₁) =
      grassCreate8 l (fun k₀ => unshuffleEquiv K g (k₀, m₁)) m₀ := by
  dsimp [unshuffleEquiv, grassCreate8]
  rw [mergeMask8_placeIdx_zero]
  by_cases hm : mask8Bit m₀ l = true
  · rw [ite_eq_left hm, ite_eq_left hm, update_mergeMask8_place0, countBelow_placeIdx_zero]
    dsimp [koszulSign]
    set X := g (mergeMask8 (setMask8 m₀ l false) m₁)
    have hmul :
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁) *
          ((-1 : K) ^ (countBelow8 l m₀ + (if l.val < 4 then 0 else countHol8 m₁)) * X) =
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁ +
          (countBelow8 l m₀ + (if l.val < 4 then 0 else countHol8 m₁))) * X := by
      rw [← mul_assoc, ← pow_add]
    have hmul2 :
        (-1 : K) ^ countBelow8 l m₀ *
          ((-1 : K) ^ (countAnti8 (setMask8 m₀ l false) * countHol8 m₁) * X) =
        (-1 : K) ^ (countBelow8 l m₀ +
          countAnti8 (setMask8 m₀ l false) * countHol8 m₁) * X := by
      rw [← mul_assoc, ← pow_add]
    rw [hmul, hmul2]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    rw [countAnti8_setMask8_false m₀ l hm, add_mul]
    split_ifs <;> omega
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

lemma unshuffle_grassAnnihilate_place0 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassAnnihilate (placeIdx 0 l) g) (m₀, m₁) =
      grassAnnihilate8 l (fun k₀ => unshuffleEquiv K g (k₀, m₁)) m₀ := by
  dsimp [unshuffleEquiv, grassAnnihilate8]
  rw [mergeMask8_placeIdx_zero]
  by_cases hm : mask8Bit m₀ l = false
  · rw [ite_eq_left hm, ite_eq_left hm, update_mergeMask8_place0, countBelow_placeIdx_zero]
    dsimp [koszulSign]
    set X := g (mergeMask8 (setMask8 m₀ l true) m₁)
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    rw [countAnti8_setMask8_true m₀ l hm, add_mul]
    split_ifs <;> omega
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

lemma unshuffle_grassGenOp_place0 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassGenOp16 K (placeIdx 0 l) g) (m₀, m₁) =
      grassGenOp8 l (fun k₀ => unshuffleEquiv K g (k₀, m₁)) m₀ := by
  have hlt : (placeIdx 0 l).val < 8 ↔ l.val < 4 := by fin_cases l <;> decide
  dsimp [grassGenOp16, grassGenOp8]
  by_cases hl : l.val < 4
  · rw [ite_eq_left (hlt.mpr hl), ite_eq_left hl]
    exact unshuffle_grassAnnihilate_place0 l g m₀ m₁
  · rw [ite_eq_right (mt hlt.mp hl), ite_eq_right hl]
    exact unshuffle_grassCreate_place0 l g m₀ m₁

lemma unshuffle_grassCreate_place1 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassCreate (placeIdx 1 l) g) (m₀, m₁) =
      ((-1 : K) ^ pop8 m₀) * grassCreate8 l (fun k₁ => unshuffleEquiv K g (m₀, k₁)) m₁ := by
  dsimp [unshuffleEquiv, grassCreate8]
  rw [mergeMask8_placeIdx_one]
  by_cases hm : mask8Bit m₁ l = true
  · rw [ite_eq_left hm, ite_eq_left hm, update_mergeMask8_place1, countBelow_placeIdx_one]
    dsimp [koszulSign]
    set X := g (mergeMask8 m₀ (setMask8 m₁ l false))
    have hmul :
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁) *
          ((-1 : K) ^ (countBelow8 l m₁ + (if l.val < 4 then countHol8 m₀ else pop8 m₀)) * X) =
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁ +
          (countBelow8 l m₁ + (if l.val < 4 then countHol8 m₀ else pop8 m₀))) * X := by
      rw [← mul_assoc, ← pow_add]
    have hmul2 :
        (-1 : K) ^ pop8 m₀ *
          ((-1 : K) ^ countBelow8 l m₁ *
            ((-1 : K) ^ (countAnti8 m₀ * countHol8 (setMask8 m₁ l false)) * X)) =
        (-1 : K) ^ (pop8 m₀ + countBelow8 l m₁ +
          countAnti8 m₀ * countHol8 (setMask8 m₁ l false)) * X := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    rw [hmul, hmul2]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    rw [countHol8_setMask8_false m₁ l hm, mul_add]
    dsimp [pop8]
    split_ifs <;> omega
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero]

lemma unshuffle_grassAnnihilate_place1 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassAnnihilate (placeIdx 1 l) g) (m₀, m₁) =
      ((-1 : K) ^ pop8 m₀) * grassAnnihilate8 l (fun k₁ => unshuffleEquiv K g (m₀, k₁)) m₁ := by
  dsimp [unshuffleEquiv, grassAnnihilate8]
  rw [mergeMask8_placeIdx_one]
  by_cases hm : mask8Bit m₁ l = false
  · rw [ite_eq_left hm, ite_eq_left hm, update_mergeMask8_place1, countBelow_placeIdx_one]
    dsimp [koszulSign]
    set X := g (mergeMask8 m₀ (setMask8 m₁ l true))
    have hmul :
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁) *
          ((-1 : K) ^ (countBelow8 l m₁ + (if l.val < 4 then countHol8 m₀ else pop8 m₀)) * X) =
        (-1 : K) ^ (countAnti8 m₀ * countHol8 m₁ +
          (countBelow8 l m₁ + (if l.val < 4 then countHol8 m₀ else pop8 m₀))) * X := by
      rw [← mul_assoc, ← pow_add]
    have hmul2 :
        (-1 : K) ^ pop8 m₀ *
          ((-1 : K) ^ countBelow8 l m₁ *
            ((-1 : K) ^ (countAnti8 m₀ * countHol8 (setMask8 m₁ l true)) * X)) =
        (-1 : K) ^ (pop8 m₀ + countBelow8 l m₁ +
          countAnti8 m₀ * countHol8 (setMask8 m₁ l true)) * X := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    rw [hmul, hmul2]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    rw [countHol8_setMask8_true m₁ l hm, mul_add]
    dsimp [pop8]
    split_ifs <;> omega
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero]

lemma unshuffle_grassGenOp_place1 {K : Type*} [CommRing K]
    (l : Fin 8) (g : GrassmannSpace K 16) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassGenOp16 K (placeIdx 1 l) g) (m₀, m₁) =
      ((-1 : K) ^ pop8 m₀) * grassGenOp8 l (fun k₁ => unshuffleEquiv K g (m₀, k₁)) m₁ := by
  have hlt : (placeIdx 1 l).val < 8 ↔ l.val < 4 := by fin_cases l <;> decide
  dsimp [grassGenOp16, grassGenOp8]
  by_cases hl : l.val < 4
  · rw [ite_eq_left (hlt.mpr hl), ite_eq_left hl]
    exact unshuffle_grassAnnihilate_place1 l g m₀ m₁
  · rw [ite_eq_right (mt hlt.mp hl), ite_eq_right hl]
    exact unshuffle_grassCreate_place1 l g m₀ m₁

end KoszulUnshuffleAndLocalModel

section QuadZLocalFactorization

/-- Integer quadratic polynomial `c₀ + c₁ X + c₂ X²` representing coefficients in `ℤ[u]` of degree `≤ 2`. -/
abbrev QuadZ := ℤ × ℤ × ℤ

def zeroZ : QuadZ := (0, 0, 0)
def addZ (x y : QuadZ) : QuadZ := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def scaleZ (s : ℤ) (x : QuadZ) : QuadZ := (s * x.1, s * x.2.1, s * x.2.2)
def mulQuadZ (c x : QuadZ) : QuadZ :=
  (c.1 * x.1, c.1 * x.2.1 + c.2.1 * x.1, c.1 * x.2.2 + c.2.1 * x.2.1 + c.2.2 * x.1)

def evalQuadZ {K : Type*} [CommRing K] (u : K) (c : QuadZ) : K :=
  (c.1 : K) + (c.2.1 : K) * u + (c.2.2 : K) * u ^ 2

@[simp]
lemma evalQuadZ_zero {K : Type*} [CommRing K] (u : K) : evalQuadZ u zeroZ = 0 := by
  simp [evalQuadZ, zeroZ]

lemma evalQuadZ_add {K : Type*} [CommRing K] (u : K) (x y : QuadZ) :
    evalQuadZ u (addZ x y) = evalQuadZ u x + evalQuadZ u y := by
  dsimp [evalQuadZ, addZ]; push_cast; ring

lemma evalQuadZ_scale {K : Type*} [CommRing K] (u : K) (s : ℤ) (x : QuadZ) :
    evalQuadZ u (scaleZ s x) = (s : K) * evalQuadZ u x := by
  dsimp [evalQuadZ, scaleZ]; push_cast; ring

def unitVecZ : Mask8 → QuadZ := fun m => if m = emptyMask8 then (1, 0, 0) else zeroZ

def createZ (l : Fin 8) (f : Mask8 → QuadZ) (m : Mask8) : QuadZ :=
  if mask8Bit m l = true then
    scaleZ ((-1 : ℤ) ^ countBelow8 l m) (f (setMask8 m l false))
  else zeroZ

def annZ (l : Fin 8) (f : Mask8 → QuadZ) (m : Mask8) : QuadZ :=
  if mask8Bit m l = false then
    scaleZ ((-1 : ℤ) ^ countBelow8 l m) (f (setMask8 m l true))
  else zeroZ

def genOpZ (l : Fin 8) (f : Mask8 → QuadZ) (m : Mask8) : QuadZ :=
  if l.val < 4 then annZ l f m else createZ l f m

def monomVecZ : List (Fin 8) → Mask8 → QuadZ
  | [], m => unitVecZ m
  | l :: Ls, m => createZ l (monomVecZ Ls) m

lemma evalQuadZ_createZ {K : Type*} [CommRing K] (u : K) (l : Fin 8)
    (f : Mask8 → QuadZ) (m : Mask8) :
    evalQuadZ u (createZ l f m) = grassCreate8 l (fun k => evalQuadZ u (f k)) m := by
  dsimp [createZ, grassCreate8]
  split_ifs
  · rw [evalQuadZ_scale]; push_cast; rfl
  · exact evalQuadZ_zero u

lemma evalQuadZ_annZ {K : Type*} [CommRing K] (u : K) (l : Fin 8)
    (f : Mask8 → QuadZ) (m : Mask8) :
    evalQuadZ u (annZ l f m) = grassAnnihilate8 l (fun k => evalQuadZ u (f k)) m := by
  dsimp [annZ, grassAnnihilate8]
  split_ifs
  · rw [evalQuadZ_scale]; push_cast; rfl
  · exact evalQuadZ_zero u

lemma evalQuadZ_genOpZ {K : Type*} [CommRing K] (u : K) (l : Fin 8)
    (f : Mask8 → QuadZ) (m : Mask8) :
    evalQuadZ u (genOpZ l f m) = grassGenOp8 l (fun k => evalQuadZ u (f k)) m := by
  dsimp [genOpZ, grassGenOp8]
  split_ifs
  · exact evalQuadZ_annZ u l f m
  · exact evalQuadZ_createZ u l f m

/-- Explicit monomial specification `(coeff in ℤ[u], list of local bits in Fin 8)` of
`placeBasisForm u off a`. -/
def basisSpec : Place → List (QuadZ × List (Fin 8))
  | 0 => [((1, 0, 0), [])]
  | 1 => [((0, 3, 0), [0, 4]), ((1, 0, 0), [1, 5]), ((0, 3, 0), [2, 6]), ((1, 0, 0), [3, 7])]
  | 2 => [((0, 6, 0), [0, 4, 1, 5]), ((0, 0, 18), [0, 4, 2, 6]), ((0, 6, 0), [0, 4, 3, 7]),
          ((0, 6, 0), [1, 5, 2, 6]), ((2, 0, 0), [1, 5, 3, 7]), ((0, 6, 0), [2, 6, 3, 7])]
  | 3 => [((0, 0, 54), [0, 4, 1, 5, 2, 6]), ((0, 18, 0), [0, 4, 1, 5, 3, 7]),
          ((0, 0, 54), [0, 4, 2, 6, 3, 7]), ((0, 18, 0), [1, 5, 2, 6, 3, 7])]
  | 4 => [((0, 0, 216), [0, 1, 2, 3, 4, 5, 6, 7])]
  | 5 => [((0, 0, 9), [1, 2, 4, 6]), ((0, 0, 9), [0, 3, 4, 6]),
          ((0, 0, 9), [0, 2, 5, 6]), ((0, -3, 0), [1, 3, 5, 6]),
          ((0, 0, 9), [0, 2, 4, 7]), ((0, -3, 0), [1, 3, 4, 7]),
          ((0, -3, 0), [1, 2, 5, 7]), ((0, -3, 0), [0, 3, 5, 7])]

def sumSpecZ : List (QuadZ × List (Fin 8)) → Mask8 → QuadZ
  | [], _ => zeroZ
  | (c, L) :: rest, m => addZ (mulQuadZ c (monomVecZ L m)) (sumSpecZ rest m)

/-- Exact integer-polynomial Grassmann coordinate vector of `placeBasisForm u off a` on `Mask8`. -/
def localVecZ (a : Place) : Mask8 → QuadZ := sumSpecZ (basisSpec a)

def mask8ToNat (m : Mask8) : ℕ :=
  (if m.1.1.1 then 1 else 0) + (if m.1.1.2 then 2 else 0) +
  (if m.1.2.1 then 4 else 0) + (if m.1.2.2 then 8 else 0) +
  (if m.2.1.1 then 16 else 0) + (if m.2.1.2 then 32 else 0) +
  (if m.2.2.1 then 64 else 0) + (if m.2.2.2 then 128 else 0)

/-- Fast direct `24`-mask lookup table equal to `localVecZ`. -/
def fastLocalVecZ (a : Place) (m : Mask8) : QuadZ :=
  let n := mask8ToNat m
  match a.val with
  | 0 => if n == 0x00 then (1, 0, 0) else zeroZ
  | 1 =>
      if n == 0x11 then (0, 3, 0)
      else if n == 0x22 then (1, 0, 0)
      else if n == 0x44 then (0, 3, 0)
      else if n == 0x88 then (1, 0, 0)
      else zeroZ
  | 2 =>
      if n == 0x33 then (0, -6, 0)
      else if n == 0x55 then (0, 0, -18)
      else if n == 0x66 then (0, -6, 0)
      else if n == 0x99 then (0, -6, 0)
      else if n == 0xaa then (-2, 0, 0)
      else if n == 0xcc then (0, -6, 0)
      else zeroZ
  | 3 =>
      if n == 0x77 then (0, 0, -54)
      else if n == 0xbb then (0, -18, 0)
      else if n == 0xdd then (0, 0, -54)
      else if n == 0xee then (0, -18, 0)
      else zeroZ
  | 4 => if n == 0xff then (0, 0, 216) else zeroZ
  | _ =>
      if n == 0x56 then (0, 0, 9)
      else if n == 0x59 then (0, 0, 9)
      else if n == 0x65 then (0, 0, 9)
      else if n == 0x6a then (0, -3, 0)
      else if n == 0x95 then (0, 0, 9)
      else if n == 0x9a then (0, -3, 0)
      else if n == 0xa6 then (0, -3, 0)
      else if n == 0xa9 then (0, -3, 0)
      else zeroZ

private lemma localVecZ_eq_fast_0 (m : Mask8) : localVecZ 0 m = fastLocalVecZ 0 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma localVecZ_eq_fast_1 (m : Mask8) : localVecZ 1 m = fastLocalVecZ 1 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma localVecZ_eq_fast_2 (m : Mask8) : localVecZ 2 m = fastLocalVecZ 2 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma localVecZ_eq_fast_3 (m : Mask8) : localVecZ 3 m = fastLocalVecZ 3 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma localVecZ_eq_fast_4 (m : Mask8) : localVecZ 4 m = fastLocalVecZ 4 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma localVecZ_eq_fast_5 (m : Mask8) : localVecZ 5 m = fastLocalVecZ 5 m := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

lemma localVecZ_eq_fast (a : Place) : localVecZ a = fastLocalVecZ a := by
  funext m
  fin_cases a
  · exact localVecZ_eq_fast_0 m
  · exact localVecZ_eq_fast_1 m
  · exact localVecZ_eq_fast_2 m
  · exact localVecZ_eq_fast_3 m
  · exact localVecZ_eq_fast_4 m
  · exact localVecZ_eq_fast_5 m

private lemma monomVecZ_deg0 (L : List (Fin 8)) (m : Mask8) :
    (monomVecZ L m).2.1 = 0 ∧ (monomVecZ L m).2.2 = 0 := by
  induction L generalizing m with
  | nil =>
      dsimp [monomVecZ, unitVecZ]
      split_ifs <;> decide
  | cons l Ls ih =>
      dsimp [monomVecZ, createZ]
      split_ifs
      · dsimp [scaleZ]
        rw [(ih _).1, (ih _).2]
        simp
      · decide

private lemma evalQuadZ_mulQuadZ_monom {K : Type*} [CommRing K] (u : K)
    (c : QuadZ) (L : List (Fin 8)) (m : Mask8) :
    evalQuadZ u (mulQuadZ c (monomVecZ L m)) =
      evalQuadZ u c * evalQuadZ u (monomVecZ L m) := by
  rcases monomVecZ_deg0 L m with ⟨h1, h2⟩
  dsimp [evalQuadZ, mulQuadZ]
  rw [h1, h2]
  push_cast
  ring

private def placeMonom {K : Type*} [CommRing K] (off : Fin 2) (L : List (Fin 8)) :
    DolbeaultCohomology K 8 :=
  (L.map fun l => stdExtGen K 8 (placeIdx off l)).prod

private def sumSpecForm {K : Type*} [CommRing K] (u : K) (off : Fin 2) :
    List (QuadZ × List (Fin 8)) → DolbeaultCohomology K 8
  | [] => 0
  | (c, L) :: rest => evalQuadZ u c • placeMonom off L + sumSpecForm u off rest

private lemma stdExtGen_placeIdx_hol {K : Type*} [CommRing K] (off : Fin 2) (r : Fin 4) :
    holGen (K := K) (d := 8) ⟨4 * off.val + r.val, by omega⟩ =
      stdExtGen K 8 (placeIdx off ⟨r.val, by omega⟩) := by
  dsimp [holGen, stdExtGen, cotangentStdVec, placeIdx]
  have hr4 : r.val < 4 := r.isLt
  have hr8 : 4 * off.val + r.val < 8 := by omega
  simp [hr4, hr8]

private lemma stdExtGen_placeIdx_anti {K : Type*} [CommRing K] (off : Fin 2) (r : Fin 4) :
    antiGen (K := K) (d := 8) ⟨4 * off.val + r.val, by omega⟩ =
      stdExtGen K 8 (placeIdx off ⟨4 + r.val, by omega⟩) := by
  dsimp [antiGen, stdExtGen, cotangentStdVec, placeIdx]
  have hr4 : ¬ (4 + r.val < 4) := by omega
  have hr8 : ¬ (8 + 4 * off.val + r.val < 8) := by omega
  have hsub1 : 4 + r.val - 4 = r.val := by omega
  have hsub2 : 8 + 4 * off.val + r.val - 8 = 4 * off.val + r.val := by omega
  simp [hr4, hsub1, hr8, hsub2]

private lemma placePair_eq_placeMonom {K : Type*} [CommRing K] (off : Fin 2) (r : Fin 4) :
    placePair (K := K) off r = placeMonom off [⟨r.val, by omega⟩, ⟨4 + r.val, by omega⟩] := by
  dsimp [placePair, placeMonom]
  rw [stdExtGen_placeIdx_hol, stdExtGen_placeIdx_anti]
  simp [mul_one]

private lemma placeMonom_append {K : Type*} [CommRing K] (off : Fin 2) (L₁ L₂ : List (Fin 8)) :
    placeMonom (K := K) off L₁ * placeMonom off L₂ = placeMonom off (L₁ ++ L₂) := by
  dsimp [placeMonom]
  rw [List.map_append, List.prod_append]

private lemma placeBasisForm_eq_sumSpecForm {K : Type*} [Field K]
    (u : K) (off : Fin 2) (a : Place) :
    placeBasisForm u off a = sumSpecForm u off (basisSpec a) := by
  have hpow := sq_zero_four_sum_pow (placePair (K := K) off 0) (placePair off 1)
    (placePair off 2) (placePair off 3)
    (placePair_sq_zero off 0) (placePair_sq_zero off 1)
    (placePair_sq_zero off 2) (placePair_sq_zero off 3)
    (placePair_central off 0) (placePair_central off 1) (placePair_central off 2)
    (3 * u) 1 (3 * u) 1
  have hp0 : placePair (K := K) off 0 = placeMonom off [0, 4] := placePair_eq_placeMonom off 0
  have hp1 : placePair (K := K) off 1 = placeMonom off [1, 5] := placePair_eq_placeMonom off 1
  have hp2 : placePair (K := K) off 2 = placeMonom off [2, 6] := placePair_eq_placeMonom off 2
  have hp3 : placePair (K := K) off 3 = placeMonom off [3, 7] := placePair_eq_placeMonom off 3
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by fin_cases a <;> decide
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [placeBasisForm, basisSpec, sumSpecForm, placeMonom, evalQuadZ]
  · dsimp [placeBasisForm, basisSpec, sumSpecForm, evalQuadZ]
    simp only [pow_one, placeThetaForm_eq_pairs, hp0, hp1, hp2, hp3, add_zero]
    push_cast
    have c1 : ((0 : K) + 3 * u + 0 * u ^ 2) = 3 * u := by ring
    have c2 : ((1 : K) + 0 * u + 0 * u ^ 2) = 1 := by ring
    rw [c1, c2]
    simp only [one_smul]
    abel
  · dsimp [placeBasisForm, basisSpec, sumSpecForm, evalQuadZ]
    have h2 := hpow.1
    simp only [one_smul] at h2
    rw [← placeThetaForm_eq_pairs] at h2
    rw [h2, hp0, hp1, hp2, hp3]
    simp only [placeMonom_append, List.cons_append, List.nil_append, add_zero]
    push_cast
    have c6 : ((0 : K) + 6 * u + 0 * u ^ 2) = 6 * u := by ring
    have c18 : ((0 : K) + 0 * u + 18 * u ^ 2) = 18 * u ^ 2 := by ring
    have c2 : ((2 : K) + 0 * u + 0 * u ^ 2) = 2 := by ring
    have d1 : 2 * (3 * u) * 1 = 6 * u := by ring
    have d2 : 2 * (3 * u) * (3 * u) = 18 * u ^ 2 := by ring
    have d3 : 2 * (1 : K) * (3 * u) = 6 * u := by ring
    have d4 : 2 * (1 : K) * 1 = 2 := by ring
    rw [c6, c18, c2, d1, d2, d3, d4]
    abel
  · dsimp [placeBasisForm, basisSpec, sumSpecForm, evalQuadZ]
    have h3 := hpow.2.1
    simp only [one_smul] at h3
    rw [← placeThetaForm_eq_pairs] at h3
    rw [h3, hp0, hp1, hp2, hp3]
    simp only [placeMonom_append, List.cons_append, List.nil_append, add_zero]
    push_cast
    have c54 : ((0 : K) + 0 * u + 54 * u ^ 2) = 54 * u ^ 2 := by ring
    have c18 : ((0 : K) + 18 * u + 0 * u ^ 2) = 18 * u := by ring
    have d1 : 6 * (3 * u) * 1 * (3 * u) = 54 * u ^ 2 := by ring
    have d2 : 6 * (3 * u) * 1 * 1 = 18 * u := by ring
    have d3 : 6 * (3 * u) * (3 * u) * 1 = 54 * u ^ 2 := by ring
    have d4 : 6 * 1 * (3 * u) * 1 = 18 * u := by ring
    rw [c54, c18, d1, d2, d3, d4]
    abel
  · dsimp [placeBasisForm, basisSpec, sumSpecForm, evalQuadZ]
    have h4 := hpow.2.2.1
    simp only [one_smul] at h4
    rw [← placeThetaForm_eq_pairs, placePair_prod_eq_placeTopForm] at h4
    rw [h4]
    have htop : placeTopForm (K := K) off = placeMonom off [0, 1, 2, 3, 4, 5, 6, 7] := by
      dsimp [placeTopForm, placeMonom]
      have ha0 := stdExtGen_placeIdx_hol (K := K) off 0
      have ha1 := stdExtGen_placeIdx_hol (K := K) off 1
      have ha2 := stdExtGen_placeIdx_hol (K := K) off 2
      have ha3 := stdExtGen_placeIdx_hol (K := K) off 3
      have hb0 := stdExtGen_placeIdx_anti (K := K) off 0
      have hb1 := stdExtGen_placeIdx_anti (K := K) off 1
      have hb2 := stdExtGen_placeIdx_anti (K := K) off 2
      have hb3 := stdExtGen_placeIdx_anti (K := K) off 3
      dsimp at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
      rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [htop, add_zero]
    push_cast
    congr 1; ring
  · dsimp [placeBasisForm, placeWeilForm, basisSpec, sumSpecForm, evalQuadZ]
    have ha0 := stdExtGen_placeIdx_hol (K := K) off 0
    have ha1 := stdExtGen_placeIdx_hol (K := K) off 1
    have ha2 := stdExtGen_placeIdx_hol (K := K) off 2
    have ha3 := stdExtGen_placeIdx_hol (K := K) off 3
    have hb0 := stdExtGen_placeIdx_anti (K := K) off 0
    have hb1 := stdExtGen_placeIdx_anti (K := K) off 1
    have hb2 := stdExtGen_placeIdx_anti (K := K) off 2
    have hb3 := stdExtGen_placeIdx_anti (K := K) off 3
    dsimp at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    dsimp [placeMonom]
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc, add_zero,
      sub_eq_add_neg]
    push_cast
    have c9 : ((0 : K) + 0 * u + 9 * u ^ 2) = 9 * u ^ 2 := by ring
    have cm3 : ((0 : K) + (-3 : K) * u + 0 * u ^ 2) = -(3 * u) := by ring
    rw [c9, cm3]
    simp only [neg_smul]
    abel

private lemma unshuffle_emptyMask16 {K : Type*} [CommRing K] (m₀ m₁ : Mask8) :
    unshuffleEquiv K (grassBasis K (emptyMask 16)) (m₀, m₁) =
      evalQuadZ (0 : K) (unitVecZ m₀) * evalQuadZ (0 : K) (unitVecZ m₁) := by
  dsimp [unshuffleEquiv, grassBasis, unitVecZ, evalQuadZ]
  by_cases h0 : m₀ = emptyMask8
  · subst h0
    by_cases h1 : m₁ = emptyMask8
    · subst h1
      have hm : mergeMask8 emptyMask8 emptyMask8 = emptyMask 16 := by
        funext q; fin_cases q <;> rfl
      rw [ite_eq_left hm]
      dsimp [koszulSign, countAnti8, emptyMask8]
      ring
    · have hm : mergeMask8 emptyMask8 m₁ ≠ emptyMask 16 := by
        intro hEq
        apply h1
        have hp := congrArg (projMask8 1) hEq
        rw [projMask8_one_merge] at hp
        exact hp
      rw [ite_eq_right hm, ite_eq_right h1]
      simp [zeroZ]
  · have hm : mergeMask8 m₀ m₁ ≠ emptyMask 16 := by
      intro hEq
      apply h0
      have hp := congrArg (projMask8 0) hEq
      rw [projMask8_zero_merge] at hp
      exact hp
    rw [ite_eq_right hm, ite_eq_right h0]
    simp [zeroZ]

private lemma unshuffle_placeMonom_zero {K : Type*} [CommRing K]
    (u : K) (L : List (Fin 8)) (g : GrassmannSpace K 16)
    (h : Mask8 → K)
    (hg : ∀ k₀ m₁, unshuffleEquiv K g (k₀, m₁) = evalQuadZ u (unitVecZ k₀) * h m₁)
    (m₀ m₁ : Mask8) :
    unshuffleEquiv K (dolbeaultToGrassmannEnd K 8 (placeMonom 0 L) g) (m₀, m₁) =
      evalQuadZ u (monomVecZ L m₀) * h m₁ := by
  induction L generalizing m₀ with
  | nil =>
      simpa [placeMonom, monomVecZ] using hg m₀ m₁
  | cons l Ls ih =>
      have hprod : placeMonom (K := K) 0 (l :: Ls) =
          stdExtGen K 8 (placeIdx 0 l) * placeMonom 0 Ls := rfl
      rw [hprod, map_mul, Module.End.mul_apply, stdExtGen, dolbeaultToGrassmannEnd_stdVec,
        unshuffle_grassCreate_place0]
      dsimp [monomVecZ]
      rw [evalQuadZ_createZ]
      dsimp [grassCreate8]
      split_ifs
      · rw [ih]; ring
      · ring

private lemma unshuffle_placeMonom_one {K : Type*} [CommRing K]
    (v : K) (L : List (Fin 8)) (m₀ m₁ : Mask8) :
    unshuffleEquiv K
        (dolbeaultToGrassmannEnd K 8 (placeMonom 1 L) (grassBasis K (emptyMask 16)))
        (m₀, m₁) =
      evalQuadZ (0 : K) (unitVecZ m₀) * evalQuadZ v (monomVecZ L m₁) := by
  induction L generalizing m₁ with
  | nil =>
      dsimp [placeMonom, monomVecZ]
      have hu : evalQuadZ v (unitVecZ m₁) = evalQuadZ (0 : K) (unitVecZ m₁) := by
        dsimp [unitVecZ, evalQuadZ, zeroZ]; split_ifs <;> ring
      rw [hu]
      simpa using unshuffle_emptyMask16 (K := K) m₀ m₁
  | cons l Ls ih =>
      have hprod : placeMonom (K := K) 1 (l :: Ls) =
          stdExtGen K 8 (placeIdx 1 l) * placeMonom 1 Ls := rfl
      rw [hprod, map_mul, Module.End.mul_apply, stdExtGen, dolbeaultToGrassmannEnd_stdVec,
        unshuffle_grassCreate_place1]
      dsimp [monomVecZ]
      rw [evalQuadZ_createZ]
      dsimp [grassCreate8]
      by_cases h0 : m₀ = emptyMask8
      · subst h0
        have hp : pop8 emptyMask8 = 0 := rfl
        rw [hp, pow_zero, one_mul]
        split_ifs
        · rw [ih]; ring
        · ring
      · have hz : evalQuadZ (0 : K) (unitVecZ m₀) = 0 := by
          dsimp [unitVecZ, evalQuadZ, zeroZ]; rw [ite_eq_right h0]; ring
        split_ifs
        · rw [ih, hz]; ring
        · rw [hz]; ring

private lemma unshuffle_sumSpec_one {K : Type*} [CommRing K]
    (v : K) (S : List (QuadZ × List (Fin 8))) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (toGrassmann K 8 (sumSpecForm v 1 S)) (m₀, m₁) =
      evalQuadZ (0 : K) (unitVecZ m₀) * evalQuadZ v (sumSpecZ S m₁) := by
  induction S with
  | nil =>
      have h0 : toGrassmann K 8 (0 : DolbeaultCohomology K 8) = 0 := map_zero _
      simp [sumSpecForm, sumSpecZ, h0]
  | cons hd tl ih =>
      rcases hd with ⟨c, L⟩
      dsimp [sumSpecForm, sumSpecZ]
      rw [map_add, map_add, Pi.add_apply, ih, evalQuadZ_add, mul_add, map_smul, map_smul,
        Pi.smul_apply, smul_eq_mul, evalQuadZ_mulQuadZ_monom]
      congr 1
      have htg : toGrassmann K 8 (placeMonom 1 L) =
          dolbeaultToGrassmannEnd K 8 (placeMonom 1 L) (grassBasis K (emptyMask 16)) := by
        have h1 := toGrassmann_mul (K := K) (d := 8) (placeMonom 1 L) 1
        rwa [mul_one, toGrassmann_one] at h1
      rw [htg, unshuffle_placeMonom_one (v := v)]
      ring

private lemma unshuffle_sumSpec_zero {K : Type*} [CommRing K]
    (u : K) (S : List (QuadZ × List (Fin 8))) (g : GrassmannSpace K 16)
    (h : Mask8 → K)
    (hg : ∀ k₀ m₁, unshuffleEquiv K g (k₀, m₁) = evalQuadZ (0 : K) (unitVecZ k₀) * h m₁)
    (m₀ m₁ : Mask8) :
    unshuffleEquiv K (dolbeaultToGrassmannEnd K 8 (sumSpecForm u 0 S) g) (m₀, m₁) =
      evalQuadZ u (sumSpecZ S m₀) * h m₁ := by
  have hg' : ∀ k₀ m₁, unshuffleEquiv K g (k₀, m₁) = evalQuadZ u (unitVecZ k₀) * h m₁ := by
    intro k₀ m₁
    rw [hg k₀ m₁]
    congr 1
    dsimp [unitVecZ, evalQuadZ, zeroZ]; split_ifs <;> ring
  induction S with
  | nil =>
      simp [sumSpecForm, sumSpecZ]
  | cons hd tl ih =>
      rcases hd with ⟨c, L⟩
      dsimp [sumSpecForm, sumSpecZ]
      rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ih, evalQuadZ_add, add_mul,
        AlgHom.map_smul_of_tower, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        evalQuadZ_mulQuadZ_monom, unshuffle_placeMonom_zero u L g h hg']
      ring

/-- Pure tensor factorization of `toGrassmann K 8 (placeBasisForm u 0 a * placeBasisForm v 1 b)`
under `unshuffleEquiv`. -/
theorem unshuffle_toGrassmann_placeBasisForm {K : Type*} [Field K]
    (u v : K) (a b : Place) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (toGrassmann K 8 (placeBasisForm u 0 a * placeBasisForm v 1 b)) (m₀, m₁) =
      evalQuadZ u (localVecZ a m₀) * evalQuadZ v (localVecZ b m₁) := by
  rw [toGrassmann_mul, placeBasisForm_eq_sumSpecForm u 0 a,
    placeBasisForm_eq_sumSpecForm v 1 b]
  exact unshuffle_sumSpec_zero u (basisSpec a) _ (fun k₁ => evalQuadZ v (localVecZ b k₁))
    (fun k₀ k₁ => unshuffle_sumSpec_one v (basisSpec b) k₀ k₁) m₀ m₁

/-- Direct `6 × 6` two-place coefficient table of `quarticCMCharacter u v e`. -/
def quarticCMTable {K : Type*} [Field K] (e : Entry K) : TwoPlaceCoh K := fun a b =>
  if ha : a.val < 5 then
    if hb : b.val < 5 then
      e ⟨a.val, ha⟩ ⟨b.val, hb⟩ / ((a.val.factorial : K) * (b.val.factorial : K))
    else if a = 0 then 1 else 0
  else if b = 0 then 1 else 0

lemma quarticCMTable_transpose {K : Type*} [Field K] (e : Entry K) (a b : Place) :
    quarticCMTable e.transpose a b = quarticCMTable e b a := by
  dsimp [quarticCMTable]
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
  · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha]
    ring
  · have hb5 : b = 5 := by fin_cases b <;> first | contradiction | rfl
    subst hb5
    rw [dite_eq_left ha, dite_eq_right hb, dite_eq_right hb]
  · have ha5 : a = 5 := by fin_cases a <;> first | contradiction | rfl
    subst ha5
    rw [dite_eq_right ha, dite_eq_left hb, dite_eq_right ha]
  · have ha5 : a = 5 := by fin_cases a <;> first | contradiction | rfl
    have hb5 : b = 5 := by fin_cases b <;> first | contradiction | rfl
    subst ha5; subst hb5
    simp

lemma quarticCMCharacter_eq_twoPlaceEmbed {K : Type*} [Field K]
    (u v : K) (e : Entry K) :
    quarticCMCharacter u v e = twoPlaceEmbed u v (quarticCMTable e) := by
  dsimp [quarticCMCharacter]
  simp_rw [← twoPlaceEmbed_ch u v e]
  rw [← map_sum]
  congr 1
  funext a b
  simp only [Finset.sum_apply, twoPlaceCh, quarticCMTable]
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
  · simp only [ha, hb, ↓reduceDIte]
    rw [Finset.sum_eq_single (a.val + b.val)]
    · simp
    · intro k _ hk; exact ite_eq_right (Ne.symm hk)
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  · simp only [ha, hb, ↓reduceDIte]
    rw [Finset.sum_eq_single 2]
    · by_cases ha0 : a = 0 <;> simp [ha0]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (by decide : 2 ∈ Finset.range 9) h
  · simp only [ha, ↓reduceDIte]
    rw [Finset.sum_eq_single 2]
    · by_cases hb0 : b = 0 <;> simp [hb0]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (by decide : 2 ∈ Finset.range 9) h
  · simp only [ha, ↓reduceDIte]
    have hb0 : b ≠ 0 := by intro h; subst h; exact hb (by decide)
    simp [hb0]

theorem unshuffle_toGrassmann_quarticCMCharacter {K : Type*} [Field K]
    (u v : K) (e : Entry K) (m₀ m₁ : Mask8) :
    unshuffleEquiv K (toGrassmann K 8 (quarticCMCharacter u v e)) (m₀, m₁) =
      ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b * evalQuadZ u (localVecZ a m₀) * evalQuadZ v (localVecZ b m₁) := by
  rw [quarticCMCharacter_eq_twoPlaceEmbed]
  dsimp [twoPlaceEmbed]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [unshuffle_toGrassmann_placeBasisForm]
  ring

end QuadZLocalFactorization

section TenBlockDecompositionAndSymmetry

private lemma grassGenOp8_sum {K : Type*} [CommRing K] {ι : Type*}
    (l : Fin 8) (s : Finset ι) (F : ι → Mask8 → K) (m : Mask8) :
    grassGenOp8 l (fun k => ∑ x ∈ s, F x k) m = ∑ x ∈ s, grassGenOp8 l (F x) m := by
  dsimp [grassGenOp8, grassAnnihilate8, grassCreate8]
  split_ifs <;> simp [Finset.mul_sum]

private lemma grassGenOp8_const_mul {K : Type*} [CommRing K]
    (l : Fin 8) (c : K) (f : Mask8 → K) (m : Mask8) :
    grassGenOp8 l (fun k => c * f k) m = c * grassGenOp8 l f m := by
  dsimp [grassGenOp8, grassAnnihilate8, grassCreate8]
  split_ifs <;> ring

private lemma grassGenOp8_mul_const {K : Type*} [CommRing K]
    (l : Fin 8) (c : K) (f : Mask8 → K) (m : Mask8) :
    grassGenOp8 l (fun k => f k * c) m = grassGenOp8 l f m * c := by
  dsimp [grassGenOp8, grassAnnihilate8, grassCreate8]
  split_ifs <;> ring

/-- Weight `(hol₀₁ - anti₀₁, hol₂₃ - anti₂₃)` of an `8`-bit single-place mask. -/
def delta8 (m : Mask8) : ℤ × ℤ :=
  ((if m.1.1.1 then 1 else 0) + (if m.1.1.2 then 1 else 0) -
   (if m.2.1.1 then 1 else 0) - (if m.2.1.2 then 1 else 0),
   (if m.1.2.1 then 1 else 0) + (if m.1.2.2 then 1 else 0) -
   (if m.2.2.1 then 1 else 0) - (if m.2.2.2 then 1 else 0))

/-- `4`-block weight tuple of a two-place mask `(m₀, m₁)`. -/
def delta16 (p : TwoPlaceMask) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (delta8 p.1, delta8 p.2)

@[simp]
lemma scaleZ_zero (s : ℤ) : scaleZ s zeroZ = zeroZ := by
  dsimp [scaleZ, zeroZ]; simp

private lemma localVecZ_even_and_delta (a : Place) (m : Mask8) :
    localVecZ a m ≠ zeroZ → pop8 m % 2 = 0 ∧ delta8 m = (0, 0) := by
  rw [localVecZ_eq_fast]
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 a; decide

private lemma genOpZ_step_mask (l : Fin 8) (f : Mask8 → QuadZ) (m : Mask8)
    (hne : genOpZ l f m ≠ zeroZ) :
    let m' := setMask8 m l (decide (l.val < 4))
    mask8Bit m l = !decide (l.val < 4) ∧ f m' ≠ zeroZ := by
  dsimp [genOpZ, annZ, createZ] at hne
  by_cases hl : l.val < 4
  · rw [ite_eq_left hl] at hne
    by_cases hm : mask8Bit m l = false
    · rw [ite_eq_left hm] at hne
      simp only [hl, decide_true, Bool.not_true, hm, true_and]
      intro hf; apply hne; rw [hf, scaleZ_zero]
    · rw [ite_eq_right hm] at hne; exact absurd rfl hne
  · rw [ite_eq_right hl] at hne
    by_cases hm : mask8Bit m l = true
    · rw [ite_eq_left hm] at hne
      simp only [hl, decide_false, Bool.not_false, hm, true_and]
      intro hf; apply hne; rw [hf, scaleZ_zero]
    · rw [ite_eq_right hm] at hne; exact absurd rfl hne

private lemma setMask8_parity_and_delta (l : Fin 8) (m : Mask8)
    (hm : mask8Bit m l = !decide (l.val < 4)) :
    let m' := setMask8 m l (decide (l.val < 4))
    pop8 m % 2 = (pop8 m' + 1) % 2 ∧
    delta8 m = ((delta8 m').1 + (if l.val % 4 < 2 then -1 else 0),
                (delta8 m').2 + (if l.val % 4 < 2 then 0 else -1)) := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l hm; decide

private lemma genOpZ_odd_and_delta (l : Fin 8) (a : Place) (m : Mask8)
    (hne : genOpZ l (localVecZ a) m ≠ zeroZ) :
    pop8 m % 2 = 1 ∧ delta8 m = (if l.val % 4 < 2 then (-1, 0) else (0, -1)) := by
  rcases genOpZ_step_mask l (localVecZ a) m hne with ⟨hm, hf⟩
  rcases setMask8_parity_and_delta l m hm with ⟨hpar, hdel⟩
  rcases localVecZ_even_and_delta a _ hf with ⟨hpar0, hdel0⟩
  refine ⟨by omega, ?_⟩
  rw [hdel, hdel0]
  split_ifs <;> decide

private lemma genOpZ2_delta (l₁ l₂ : Fin 8) (a : Place) (m : Mask8)
    (hne : genOpZ l₁ (genOpZ l₂ (localVecZ a)) m ≠ zeroZ) :
    delta8 m =
      ((if l₁.val % 4 < 2 then -1 else 0) + (if l₂.val % 4 < 2 then -1 else 0),
       (if l₁.val % 4 < 2 then 0 else -1) + (if l₂.val % 4 < 2 then 0 else -1)) := by
  rcases genOpZ_step_mask l₁ (genOpZ l₂ (localVecZ a)) m hne with ⟨hm1, hf1⟩
  rcases setMask8_parity_and_delta l₁ m hm1 with ⟨_, hdel1⟩
  have hdel2 := (genOpZ_odd_and_delta l₂ a _ hf1).2
  rw [hdel1, hdel2]
  by_cases h1 : l₁.val % 4 < 2 <;> by_cases h2 : l₂.val % 4 < 2 <;>
    simp [h1, h2]

private lemma neg_one_pow_pop8_localVecZ {K : Type*} [CommRing K]
    (u : K) (a : Place) (m₀ : Mask8) :
    ((-1 : K) ^ pop8 m₀) * evalQuadZ u (localVecZ a m₀) = evalQuadZ u (localVecZ a m₀) := by
  by_cases hz : localVecZ a m₀ = zeroZ
  · rw [hz, evalQuadZ_zero, mul_zero]
  · have hev := (localVecZ_even_and_delta a m₀ hz).1
    have hp : (-1 : K) ^ pop8 m₀ = (-1 : K) ^ 0 := neg_one_pow_eq_of_mod_two hev
    rw [hp, pow_zero, one_mul]

private lemma neg_one_pow_pop8_genOpZ {K : Type*} [CommRing K]
    (u : K) (l : Fin 8) (a : Place) (m₀ : Mask8) :
    ((-1 : K) ^ pop8 m₀) * evalQuadZ u (genOpZ l (localVecZ a) m₀) =
      -evalQuadZ u (genOpZ l (localVecZ a) m₀) := by
  by_cases hz : genOpZ l (localVecZ a) m₀ = zeroZ
  · rw [hz, evalQuadZ_zero, mul_zero, neg_zero]
  · have hodd := (genOpZ_odd_and_delta l a m₀ hz).1
    have hp : (-1 : K) ^ pop8 m₀ = (-1 : K) ^ 1 := neg_one_pow_eq_of_mod_two hodd
    rw [hp, pow_one, neg_one_mul]

/-- Unshuffled vector in `TwoPlaceSpace K` produced by an ordered generator pair `(p, q)`. -/
def pairVec {K : Type*} [Field K] (u v : K) (e : Entry K) (p q : Fin 16) : TwoPlaceSpace K :=
  unshuffleEquiv K (grassGenOp16 K p (grassGenOp16 K q
    (toGrassmann K 8 (quarticCMCharacter u v e))))

lemma pairVec_place0_place0 {K : Type*} [Field K] (u v : K) (e : Entry K)
    (l₁ l₂ : Fin 8) (m₀ m₁ : Mask8) :
    pairVec u v e (placeIdx 0 l₁) (placeIdx 0 l₂) (m₀, m₁) =
      ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b *
          evalQuadZ u (genOpZ l₁ (genOpZ l₂ (localVecZ a)) m₀) *
          evalQuadZ v (localVecZ b m₁) := by
  dsimp [pairVec]
  rw [unshuffle_grassGenOp_place0]
  have hinner : (fun k₀ => unshuffleEquiv K (grassGenOp16 K (placeIdx 0 l₂)
      (toGrassmann K 8 (quarticCMCharacter u v e))) (k₀, m₁)) =
      fun k₀ => ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b * evalQuadZ u (genOpZ l₂ (localVecZ a) k₀) *
          evalQuadZ v (localVecZ b m₁) := by
    funext k₀
    rw [unshuffle_grassGenOp_place0]
    have h0 : (fun r₀ => unshuffleEquiv K
        (toGrassmann K 8 (quarticCMCharacter u v e)) (r₀, m₁)) =
        fun r₀ => ∑ a : Place, ∑ b : Place,
          quarticCMTable e a b * evalQuadZ u (localVecZ a r₀) * evalQuadZ v (localVecZ b m₁) := by
      funext r₀; exact unshuffle_toGrassmann_quarticCMCharacter u v e r₀ m₁
    rw [h0, grassGenOp8_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [grassGenOp8_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [grassGenOp8_mul_const, grassGenOp8_const_mul, ← evalQuadZ_genOpZ]
  rw [hinner, grassGenOp8_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [grassGenOp8_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [grassGenOp8_mul_const, grassGenOp8_const_mul, ← evalQuadZ_genOpZ]

lemma pairVec_place1_place1 {K : Type*} [Field K] (u v : K) (e : Entry K)
    (l₁ l₂ : Fin 8) (m₀ m₁ : Mask8) :
    pairVec u v e (placeIdx 1 l₁) (placeIdx 1 l₂) (m₀, m₁) =
      ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b *
          evalQuadZ u (localVecZ a m₀) *
          evalQuadZ v (genOpZ l₁ (genOpZ l₂ (localVecZ b)) m₁) := by
  dsimp [pairVec]
  rw [unshuffle_grassGenOp_place1]
  have hinner : (fun k₁ => unshuffleEquiv K (grassGenOp16 K (placeIdx 1 l₂)
      (toGrassmann K 8 (quarticCMCharacter u v e))) (m₀, k₁)) =
      fun k₁ => ((-1 : K) ^ pop8 m₀) * ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b * evalQuadZ u (localVecZ a m₀) *
          evalQuadZ v (genOpZ l₂ (localVecZ b) k₁) := by
    funext k₁
    rw [unshuffle_grassGenOp_place1]
    congr 1
    have h0 : (fun r₁ => unshuffleEquiv K
        (toGrassmann K 8 (quarticCMCharacter u v e)) (m₀, r₁)) =
        fun r₁ => ∑ a : Place, ∑ b : Place,
          (quarticCMTable e a b * evalQuadZ u (localVecZ a m₀)) *
            evalQuadZ v (localVecZ b r₁) := by
      funext r₁; exact unshuffle_toGrassmann_quarticCMCharacter u v e m₀ r₁
    rw [h0, grassGenOp8_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [grassGenOp8_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [grassGenOp8_const_mul, ← evalQuadZ_genOpZ]
  rw [hinner, grassGenOp8_const_mul, ← mul_assoc, neg_one_pow_self_mul, one_mul, grassGenOp8_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [grassGenOp8_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [grassGenOp8_const_mul, ← evalQuadZ_genOpZ]

lemma pairVec_place0_place1 {K : Type*} [Field K] (u v : K) (e : Entry K)
    (l₀ l₁ : Fin 8) (m₀ m₁ : Mask8) :
    pairVec u v e (placeIdx 0 l₀) (placeIdx 1 l₁) (m₀, m₁) =
      ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b *
          evalQuadZ u (genOpZ l₀ (localVecZ a) m₀) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁) := by
  dsimp [pairVec]
  rw [unshuffle_grassGenOp_place0]
  have hinner : (fun k₀ => unshuffleEquiv K (grassGenOp16 K (placeIdx 1 l₁)
      (toGrassmann K 8 (quarticCMCharacter u v e))) (k₀, m₁)) =
      fun k₀ => ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b * evalQuadZ u (localVecZ a k₀) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁) := by
    funext k₀
    rw [unshuffle_grassGenOp_place1]
    have h0 : (fun r₁ => unshuffleEquiv K
        (toGrassmann K 8 (quarticCMCharacter u v e)) (k₀, r₁)) =
        fun r₁ => ∑ a : Place, ∑ b : Place,
          (quarticCMTable e a b * evalQuadZ u (localVecZ a k₀)) *
            evalQuadZ v (localVecZ b r₁) := by
      funext r₁; exact unshuffle_toGrassmann_quarticCMCharacter u v e k₀ r₁
    rw [h0, grassGenOp8_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [grassGenOp8_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [grassGenOp8_const_mul, ← evalQuadZ_genOpZ]
    have hpar := neg_one_pow_pop8_localVecZ u a k₀
    calc (-1 : K) ^ pop8 k₀ * (quarticCMTable e a b * evalQuadZ u (localVecZ a k₀) *
            evalQuadZ v (genOpZ l₁ (localVecZ b) m₁))
        = quarticCMTable e a b * ((-1 : K) ^ pop8 k₀ * evalQuadZ u (localVecZ a k₀)) *
            evalQuadZ v (genOpZ l₁ (localVecZ b) m₁) := by ring
      _ = quarticCMTable e a b * evalQuadZ u (localVecZ a k₀) *
            evalQuadZ v (genOpZ l₁ (localVecZ b) m₁) := by rw [hpar]
  rw [hinner, grassGenOp8_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [grassGenOp8_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [grassGenOp8_mul_const, grassGenOp8_const_mul, ← evalQuadZ_genOpZ]

lemma pairVec_place1_place0 {K : Type*} [Field K] (u v : K) (e : Entry K)
    (l₁ l₀ : Fin 8) (m₀ m₁ : Mask8) :
    pairVec u v e (placeIdx 1 l₁) (placeIdx 0 l₀) (m₀, m₁) =
      -(∑ a : Place, ∑ b : Place,
        quarticCMTable e a b *
          evalQuadZ u (genOpZ l₀ (localVecZ a) m₀) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁)) := by
  dsimp [pairVec]
  rw [unshuffle_grassGenOp_place1]
  have hinner : (fun k₁ => unshuffleEquiv K (grassGenOp16 K (placeIdx 0 l₀)
      (toGrassmann K 8 (quarticCMCharacter u v e))) (m₀, k₁)) =
      fun k₁ => ∑ a : Place, ∑ b : Place,
        (quarticCMTable e a b * evalQuadZ u (genOpZ l₀ (localVecZ a) m₀)) *
          evalQuadZ v (localVecZ b k₁) := by
    funext k₁
    rw [unshuffle_grassGenOp_place0]
    have h0 : (fun r₀ => unshuffleEquiv K
        (toGrassmann K 8 (quarticCMCharacter u v e)) (r₀, k₁)) =
        fun r₀ => ∑ a : Place, ∑ b : Place,
          quarticCMTable e a b * evalQuadZ u (localVecZ a r₀) *
            evalQuadZ v (localVecZ b k₁) := by
      funext r₀; exact unshuffle_toGrassmann_quarticCMCharacter u v e r₀ k₁
    rw [h0, grassGenOp8_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [grassGenOp8_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [grassGenOp8_mul_const, grassGenOp8_const_mul, ← evalQuadZ_genOpZ]
  rw [hinner, grassGenOp8_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [grassGenOp8_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [grassGenOp8_const_mul, ← evalQuadZ_genOpZ]
  have hpar := neg_one_pow_pop8_genOpZ u l₀ a m₀
  calc (-1 : K) ^ pop8 m₀ * (quarticCMTable e a b * evalQuadZ u (genOpZ l₀ (localVecZ a) m₀) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁))
      = quarticCMTable e a b * ((-1 : K) ^ pop8 m₀ * evalQuadZ u (genOpZ l₀ (localVecZ a) m₀)) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁) := by ring
    _ = -(quarticCMTable e a b * evalQuadZ u (genOpZ l₀ (localVecZ a) m₀) *
          evalQuadZ v (genOpZ l₁ (localVecZ b) m₁)) := by rw [hpar]; ring

/-- Sub-block indices in `Fin 8`: `subLoc 0 = ![0, 1, 4, 5]` (`B₀`/`B₂`),
`subLoc 1 = ![2, 3, 6, 7]` (`B₁`/`B₃`). -/
def subLoc : Fin 2 → Fin 4 → Fin 8
  | 0 => ![0, 1, 4, 5]
  | 1 => ![2, 3, 6, 7]

/-- The `6` ordered pairs in `Fin 4`. -/
def diagPair6 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The `16` ordered pairs `(l₁, l₂)` (`l₁ < l₂`) across `B₀ = {0, 1, 4, 5}` and `B₁ = {2, 3, 6, 7}`. -/
def crossPair16 : Fin 16 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 6), (0, 7), (1, 2), (1, 3), (1, 6), (1, 7),
    (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)]

def diagCol {K : Type*} [Field K] (u v : K) (e : Entry K) (s : Fin 2)
    (c : Fin 6) : TwoPlaceSpace K := fun ⟨m₀, m₁⟩ =>
  ∑ a : Place, ∑ b : Place,
    quarticCMTable e a b *
      evalQuadZ u (genOpZ (subLoc s (diagPair6 c).1)
        (genOpZ (subLoc s (diagPair6 c).2) (localVecZ a)) m₀) *
      evalQuadZ v (localVecZ b m₁)

def crossCol {K : Type*} [Field K] (u v : K) (e : Entry K)
    (c : Fin 16) : TwoPlaceSpace K := fun ⟨m₀, m₁⟩ =>
  ∑ a : Place, ∑ b : Place,
    quarticCMTable e a b *
      evalQuadZ u (genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (localVecZ a)) m₀) *
      evalQuadZ v (localVecZ b m₁)

def interCol {K : Type*} [Field K] (u v : K) (e : Entry K) (s₀ s₁ : Fin 2)
    (idx : Fin 4 × Fin 4) : TwoPlaceSpace K := fun ⟨m₀, m₁⟩ =>
  ∑ a : Place, ∑ b : Place,
    quarticCMTable e a b *
      evalQuadZ u (genOpZ (subLoc s₀ idx.1) (localVecZ a) m₀) *
      evalQuadZ v (genOpZ (subLoc s₁ idx.2) (localVecZ b) m₁)

/-- Place-swap involution `(m₀, m₁) ↦ (m₁, m₀)` on `TwoPlaceSpace K`. -/
def flipTwoPlace (K : Type*) [CommRing K] : TwoPlaceSpace K ≃ₗ[K] TwoPlaceSpace K where
  toFun F p := F (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F p := F (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `10` canonical block subspaces of `TwoPlaceSpace K`:
`0, 1`: Place-0 diagonal (`B₀, B₁`); `2, 3`: Place-1 diagonal (`B₂, B₃`);
`4`: Place-0 cross (`B₀×B₁`); `5`: Place-1 cross (`B₂×B₃`);
`6..9`: Inter-place (`B₀×B₂, B₀×B₃, B₁×B₂, B₁×B₃`). -/
def canonicalBlock {K : Type*} [Field K] (u v : K) (e : Entry K) :
    Fin 10 → Submodule K (TwoPlaceSpace K)
  | 0 => Submodule.span K (Set.range (diagCol u v e 0))
  | 1 => Submodule.span K (Set.range (diagCol u v e 1))
  | 2 => Submodule.map (flipTwoPlace K).toLinearMap
          (Submodule.span K (Set.range (diagCol v u e.transpose 0)))
  | 3 => Submodule.map (flipTwoPlace K).toLinearMap
          (Submodule.span K (Set.range (diagCol v u e.transpose 1)))
  | 4 => Submodule.span K (Set.range (crossCol u v e))
  | 5 => Submodule.map (flipTwoPlace K).toLinearMap
          (Submodule.span K (Set.range (crossCol v u e.transpose)))
  | 6 => Submodule.span K (Set.range (interCol u v e 0 0))
  | 7 => Submodule.span K (Set.range (interCol u v e 0 1))
  | 8 => Submodule.span K (Set.range (interCol u v e 1 0))
  | 9 => Submodule.span K (Set.range (interCol u v e 1 1))

def targetDelta : Fin 10 → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((-2, 0), (0, 0))
  | 1 => ((0, -2), (0, 0))
  | 2 => ((0, 0), (-2, 0))
  | 3 => ((0, 0), (0, -2))
  | 4 => ((-1, -1), (0, 0))
  | 5 => ((0, 0), (-1, -1))
  | 6 => ((-1, 0), (-1, 0))
  | 7 => ((-1, 0), (0, -1))
  | 8 => ((0, -1), (-1, 0))
  | 9 => ((0, -1), (0, -1))

def deltaTag (p : TwoPlaceMask) : Option (Fin 10) :=
  let d := delta16 p
  if d = ((-2, 0), (0, 0)) then some 0
  else if d = ((0, -2), (0, 0)) then some 1
  else if d = ((0, 0), (-2, 0)) then some 2
  else if d = ((0, 0), (0, -2)) then some 3
  else if d = ((-1, -1), (0, 0)) then some 4
  else if d = ((0, 0), (-1, -1)) then some 5
  else if d = ((-1, 0), (-1, 0)) then some 6
  else if d = ((-1, 0), (0, -1)) then some 7
  else if d = ((0, -1), (-1, 0)) then some 8
  else if d = ((0, -1), (0, -1)) then some 9
  else none

private lemma deltaTag_of_eq (p : TwoPlaceMask) (bk : Fin 10)
    (h : delta16 p = targetDelta bk) : deltaTag p = some bk := by
  dsimp [deltaTag]
  rw [h]
  fin_cases bk <;> decide

private lemma diagCol_delta {K : Type*} [Field K] (u v : K) (e : Entry K)
    (s : Fin 2) (c : Fin 6) (p : TwoPlaceMask) (hne : diagCol u v e s c p ≠ 0) :
    delta16 p = (if s = 0 then ((-2, 0), (0, 0)) else ((0, -2), (0, 0))) := by
  rcases p with ⟨m₀, m₁⟩
  have hex : ∃ a b : Place,
      genOpZ (subLoc s (diagPair6 c).1) (genOpZ (subLoc s (diagPair6 c).2) (localVecZ a)) m₀ ≠ zeroZ ∧
      localVecZ b m₁ ≠ zeroZ := by
    by_contra hno
    apply hne
    dsimp [diagCol]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : genOpZ (subLoc s (diagPair6 c).1)
        (genOpZ (subLoc s (diagPair6 c).2) (localVecZ a)) m₀ = zeroZ
    · rw [h1, evalQuadZ_zero, mul_zero, zero_mul]
    · by_cases h2 : localVecZ b m₁ = zeroZ
      · rw [h2, evalQuadZ_zero, mul_zero]
      · exact absurd ⟨a, b, h1, h2⟩ hno
  rcases hex with ⟨a, b, h0, h1⟩
  have hd0 := genOpZ2_delta (subLoc s (diagPair6 c).1) (subLoc s (diagPair6 c).2) a m₀ h0
  have hd1 := (localVecZ_even_and_delta b m₁ h1).2
  dsimp [delta16]
  rw [hd0, hd1]
  have hfin : ∀ (s' : Fin 2) (c' : Fin 6),
      (((if (subLoc s' (diagPair6 c').1).val % 4 < 2 then (-1 : ℤ) else 0) +
        (if (subLoc s' (diagPair6 c').2).val % 4 < 2 then -1 else 0),
        (if (subLoc s' (diagPair6 c').1).val % 4 < 2 then (0 : ℤ) else -1) +
        (if (subLoc s' (diagPair6 c').2).val % 4 < 2 then 0 else -1)),
       ((0 : ℤ), (0 : ℤ))) =
      (if s' = 0 then ((-2, 0), (0, 0)) else ((0, -2), (0, 0))) := by decide
  exact hfin s c

private lemma crossCol_delta {K : Type*} [Field K] (u v : K) (e : Entry K)
    (c : Fin 16) (p : TwoPlaceMask) (hne : crossCol u v e c p ≠ 0) :
    delta16 p = ((-1, -1), (0, 0)) := by
  rcases p with ⟨m₀, m₁⟩
  have hex : ∃ a b : Place,
      genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (localVecZ a)) m₀ ≠ zeroZ ∧
      localVecZ b m₁ ≠ zeroZ := by
    by_contra hno
    apply hne
    dsimp [crossCol]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (localVecZ a)) m₀ = zeroZ
    · rw [h1, evalQuadZ_zero, mul_zero, zero_mul]
    · by_cases h2 : localVecZ b m₁ = zeroZ
      · rw [h2, evalQuadZ_zero, mul_zero]
      · exact absurd ⟨a, b, h1, h2⟩ hno
  rcases hex with ⟨a, b, h0, h1⟩
  have hd0 := genOpZ2_delta (crossPair16 c).1 (crossPair16 c).2 a m₀ h0
  have hd1 := (localVecZ_even_and_delta b m₁ h1).2
  dsimp [delta16]
  rw [hd0, hd1]
  have hfin : ∀ c' : Fin 16,
      (((if (crossPair16 c').1.val % 4 < 2 then (-1 : ℤ) else 0) +
        (if (crossPair16 c').2.val % 4 < 2 then -1 else 0),
        (if (crossPair16 c').1.val % 4 < 2 then (0 : ℤ) else -1) +
        (if (crossPair16 c').2.val % 4 < 2 then 0 else -1)),
       ((0 : ℤ), (0 : ℤ))) = ((-1, -1), (0, 0)) := by decide
  exact hfin c

private lemma interCol_delta {K : Type*} [Field K] (u v : K) (e : Entry K)
    (s₀ s₁ : Fin 2) (idx : Fin 4 × Fin 4) (p : TwoPlaceMask)
    (hne : interCol u v e s₀ s₁ idx p ≠ 0) :
    delta16 p =
      (if s₀ = 0 then (-1, 0) else (0, -1),
       if s₁ = 0 then (-1, 0) else (0, -1)) := by
  rcases p with ⟨m₀, m₁⟩
  have hex : ∃ a b : Place,
      genOpZ (subLoc s₀ idx.1) (localVecZ a) m₀ ≠ zeroZ ∧
      genOpZ (subLoc s₁ idx.2) (localVecZ b) m₁ ≠ zeroZ := by
    by_contra hno
    apply hne
    dsimp [interCol]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : genOpZ (subLoc s₀ idx.1) (localVecZ a) m₀ = zeroZ
    · rw [h1, evalQuadZ_zero, mul_zero, zero_mul]
    · by_cases h2 : genOpZ (subLoc s₁ idx.2) (localVecZ b) m₁ = zeroZ
      · rw [h2, evalQuadZ_zero, mul_zero]
      · exact absurd ⟨a, b, h1, h2⟩ hno
  rcases hex with ⟨a, b, h0, h1⟩
  have hd0 := (genOpZ_odd_and_delta (subLoc s₀ idx.1) a m₀ h0).2
  have hd1 := (genOpZ_odd_and_delta (subLoc s₁ idx.2) b m₁ h1).2
  dsimp [delta16]
  rw [hd0, hd1]
  have hfin : ∀ (s₀' s₁' : Fin 2) (i₀ i₁ : Fin 4),
      ((if (subLoc s₀' i₀).val % 4 < 2 then ((-1 : ℤ), (0 : ℤ)) else (0, -1)),
       (if (subLoc s₁' i₁).val % 4 < 2 then ((-1 : ℤ), (0 : ℤ)) else (0, -1))) =
      (if s₀' = 0 then (-1, 0) else (0, -1),
       if s₁' = 0 then (-1, 0) else (0, -1)) := by decide
  exact hfin s₀ s₁ idx.1 idx.2

private lemma span_support_subset {K I : Type*} [Field K] {S : Set (I → K)}
    {P : I → Prop} (hS : ∀ g ∈ S, ∀ i : I, g i ≠ 0 → P i) :
    ∀ f ∈ Submodule.span K S, ∀ i : I, f i ≠ 0 → P i := by
  intro f hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · exact fun g hg i hne => hS g hg i hne
  · intro i hne; exact absurd rfl hne
  · intro x y _ _ hx hy i hne
    by_cases hxi : x i = 0
    · apply hy i; intro hyi; apply hne; simp [hxi, hyi]
    · exact hx i hxi
  · intro r x _ hx i hne
    exact hx i fun hxi => hne (by simp [hxi])

private lemma canonicalBlock_tag {K : Type*} [Field K] (u v : K) (e : Entry K) :
    ∀ bk : Fin 10, ∀ f ∈ canonicalBlock u v e bk, ∀ p : TwoPlaceMask,
      f p ≠ 0 → deltaTag p = some bk := by
  intro bk f hf p hne
  apply deltaTag_of_eq p bk
  revert f hf p hne
  have hbk : bk = 0 ∨ bk = 1 ∨ bk = 2 ∨ bk = 3 ∨ bk = 4 ∨
      bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 := by fin_cases bk <;> decide
  rcases hbk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact diagCol_delta u v e 0 c p hp)
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact diagCol_delta u v e 1 c p hp)
  · rintro _ ⟨g, hg, rfl⟩ ⟨m₀, m₁⟩ hp
    have hd := span_support_subset
      (by rintro _ ⟨c, rfl⟩ q hq; exact diagCol_delta v u e.transpose 0 c q hq) g hg (m₁, m₀) hp
    dsimp [delta16] at hd ⊢
    rcases Prod.mk.inj hd with ⟨hd1, hd2⟩
    exact Prod.ext hd2 hd1
  · rintro _ ⟨g, hg, rfl⟩ ⟨m₀, m₁⟩ hp
    have hd := span_support_subset
      (by rintro _ ⟨c, rfl⟩ q hq; exact diagCol_delta v u e.transpose 1 c q hq) g hg (m₁, m₀) hp
    dsimp [delta16] at hd ⊢
    rcases Prod.mk.inj hd with ⟨hd1, hd2⟩
    exact Prod.ext hd2 hd1
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact crossCol_delta u v e c p hp)
  · rintro _ ⟨g, hg, rfl⟩ ⟨m₀, m₁⟩ hp
    have hd := span_support_subset
      (by rintro _ ⟨c, rfl⟩ q hq; exact crossCol_delta v u e.transpose c q hq) g hg (m₁, m₀) hp
    dsimp [delta16] at hd ⊢
    rcases Prod.mk.inj hd with ⟨hd1, hd2⟩
    exact Prod.ext hd2 hd1
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact interCol_delta u v e 0 0 c p hp)
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact interCol_delta u v e 0 1 c p hp)
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact interCol_delta u v e 1 0 c p hp)
  · exact span_support_subset (by rintro _ ⟨c, rfl⟩ p hp; exact interCol_delta u v e 1 1 c p hp)

private lemma classify_ordered_pairs :
    ∀ p q : Fin 16, p < q →
      (∃ s : Fin 2, ∃ c : Fin 6,
        p = placeIdx 0 (subLoc s (diagPair6 c).1) ∧ q = placeIdx 0 (subLoc s (diagPair6 c).2)) ∨
      (∃ s : Fin 2, ∃ c : Fin 6,
        p = placeIdx 1 (subLoc s (diagPair6 c).1) ∧ q = placeIdx 1 (subLoc s (diagPair6 c).2)) ∨
      (∃ c : Fin 16,
        p = placeIdx 0 (crossPair16 c).1 ∧ q = placeIdx 0 (crossPair16 c).2) ∨
      (∃ c : Fin 16,
        p = placeIdx 1 (crossPair16 c).1 ∧ q = placeIdx 1 (crossPair16 c).2) ∨
      (∃ s₀ s₁ : Fin 2, ∃ i₀ i₁ : Fin 4,
        (p = placeIdx 0 (subLoc s₀ i₀) ∧ q = placeIdx 1 (subLoc s₁ i₁)) ∨
        (p = placeIdx 1 (subLoc s₁ i₁) ∧ q = placeIdx 0 (subLoc s₀ i₀))) := by
  decide

private lemma diagPair6_ordered (off s : Fin 2) (c : Fin 6) :
    placeIdx off (subLoc s (diagPair6 c).1) < placeIdx off (subLoc s (diagPair6 c).2) := by
  revert off s c; decide

private lemma crossPair16_ordered (off : Fin 2) (c : Fin 16) :
    placeIdx off (crossPair16 c).1 < placeIdx off (crossPair16 c).2 := by
  revert off c; decide

private lemma interPair_ne (s₀ s₁ : Fin 2) (i₀ i₁ : Fin 4) :
    placeIdx 0 (subLoc s₀ i₀) ≠ placeIdx 1 (subLoc s₁ i₁) := by
  revert s₀ s₁ i₀ i₁; decide

private lemma flip_diagCol {K : Type*} [Field K] (u v : K) (e : Entry K)
    (s : Fin 2) (c : Fin 6) :
    flipTwoPlace K (diagCol v u e.transpose s c) =
      pairVec u v e (placeIdx 1 (subLoc s (diagPair6 c).1))
        (placeIdx 1 (subLoc s (diagPair6 c).2)) := by
  funext ⟨m₀, m₁⟩
  rw [pairVec_place1_place1]
  change (∑ b : Place, ∑ a : Place,
      quarticCMTable e.transpose b a *
        evalQuadZ v (genOpZ (subLoc s (diagPair6 c).1)
          (genOpZ (subLoc s (diagPair6 c).2) (localVecZ b)) m₁) *
        evalQuadZ u (localVecZ a m₀)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [quarticCMTable_transpose]
  ring

private lemma flip_crossCol {K : Type*} [Field K] (u v : K) (e : Entry K) (c : Fin 16) :
    flipTwoPlace K (crossCol v u e.transpose c) =
      pairVec u v e (placeIdx 1 (crossPair16 c).1) (placeIdx 1 (crossPair16 c).2) := by
  funext ⟨m₀, m₁⟩
  rw [pairVec_place1_place1]
  change (∑ b : Place, ∑ a : Place,
      quarticCMTable e.transpose b a *
        evalQuadZ v (genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (localVecZ b)) m₁) *
        evalQuadZ u (localVecZ a m₀)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [quarticCMTable_transpose]
  ring

lemma span_pairVec_eq_iSup_canonicalBlock {K : Type*} [Field K] (u v : K) (e : Entry K) :
    Submodule.span K (Set.range fun pq : OrderedPair16 => pairVec u v e pq.1.1 pq.1.2) =
      ⨆ bk : Fin 10, canonicalBlock u v e bk := by
  let S := Submodule.span K (Set.range fun pq : OrderedPair16 => pairVec u v e pq.1.1 pq.1.2)
  let T := ⨆ bk : Fin 10, canonicalBlock u v e bk
  change S = T
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨p, q⟩, hpq⟩, rfl⟩
    change pairVec u v e p q ∈ T
    rcases classify_ordered_pairs p q hpq with
      ⟨s, c, rfl, rfl⟩ | ⟨s, c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ |
      ⟨s₀, s₁, i₀, i₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have heq : pairVec u v e (placeIdx 0 (subLoc s (diagPair6 c).1))
          (placeIdx 0 (subLoc s (diagPair6 c).2)) = diagCol u v e s c := by
        funext ⟨m₀, m₁⟩; exact pairVec_place0_place0 u v e _ _ m₀ m₁
      rw [heq]
      fin_cases s
      · exact Submodule.mem_iSup_of_mem (0 : Fin 10) (Submodule.subset_span ⟨c, rfl⟩)
      · exact Submodule.mem_iSup_of_mem (1 : Fin 10) (Submodule.subset_span ⟨c, rfl⟩)
    · rw [← flip_diagCol u v e s c]
      fin_cases s
      · exact Submodule.mem_iSup_of_mem (2 : Fin 10) ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩
      · exact Submodule.mem_iSup_of_mem (3 : Fin 10) ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩
    · have heq : pairVec u v e (placeIdx 0 (crossPair16 c).1) (placeIdx 0 (crossPair16 c).2) =
          crossCol u v e c := by
        funext ⟨m₀, m₁⟩; exact pairVec_place0_place0 u v e _ _ m₀ m₁
      rw [heq]
      exact Submodule.mem_iSup_of_mem (4 : Fin 10) (Submodule.subset_span ⟨c, rfl⟩)
    · rw [← flip_crossCol u v e c]
      exact Submodule.mem_iSup_of_mem (5 : Fin 10) ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩
    · have heq : pairVec u v e (placeIdx 0 (subLoc s₀ i₀)) (placeIdx 1 (subLoc s₁ i₁)) =
          interCol u v e s₀ s₁ (i₀, i₁) := by
        funext ⟨m₀, m₁⟩; exact pairVec_place0_place1 u v e _ _ m₀ m₁
      rw [heq]
      fin_cases s₀ <;> fin_cases s₁
      · exact Submodule.mem_iSup_of_mem (6 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (7 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (8 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (9 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
    · have heq : pairVec u v e (placeIdx 1 (subLoc s₁ i₁)) (placeIdx 0 (subLoc s₀ i₀)) =
          -interCol u v e s₀ s₁ (i₀, i₁) := by
        funext ⟨m₀, m₁⟩; exact pairVec_place1_place0 u v e _ _ m₀ m₁
      rw [heq]
      apply Submodule.neg_mem
      fin_cases s₀ <;> fin_cases s₁
      · exact Submodule.mem_iSup_of_mem (6 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (7 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (8 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
      · exact Submodule.mem_iSup_of_mem (9 : Fin 10) (Submodule.subset_span ⟨(i₀, i₁), rfl⟩)
  · rw [iSup_le_iff]
    intro bk
    have hdiag0 : ∀ s : Fin 2, Submodule.span K (Set.range (diagCol u v e s)) ≤ S := by
      intro s
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have heq : diagCol u v e s c = pairVec u v e
          (placeIdx 0 (subLoc s (diagPair6 c).1)) (placeIdx 0 (subLoc s (diagPair6 c).2)) := by
        funext ⟨m₀, m₁⟩; exact (pairVec_place0_place0 u v e _ _ m₀ m₁).symm
      rw [heq]
      exact Submodule.subset_span ⟨⟨(_, _), diagPair6_ordered 0 s c⟩, rfl⟩
    have hdiag1 : ∀ s : Fin 2,
        Submodule.map (flipTwoPlace K).toLinearMap
          (Submodule.span K (Set.range (diagCol v u e.transpose s))) ≤ S := by
      intro s
      rw [Submodule.map_span_le]
      rintro _ ⟨c, rfl⟩
      change flipTwoPlace K (diagCol v u e.transpose s c) ∈ S
      rw [flip_diagCol]
      exact Submodule.subset_span ⟨⟨(_, _), diagPair6_ordered 1 s c⟩, rfl⟩
    have hinter : ∀ s₀ s₁ : Fin 2, Submodule.span K (Set.range (interCol u v e s₀ s₁)) ≤ S := by
      intro s₀ s₁
      rw [Submodule.span_le]
      rintro _ ⟨⟨i₀, i₁⟩, rfl⟩
      rcases lt_or_gt_of_ne (interPair_ne s₀ s₁ i₀ i₁) with hlt | hgt
      · have heq : interCol u v e s₀ s₁ (i₀, i₁) =
            pairVec u v e (placeIdx 0 (subLoc s₀ i₀)) (placeIdx 1 (subLoc s₁ i₁)) := by
          funext ⟨m₀, m₁⟩; exact (pairVec_place0_place1 u v e _ _ m₀ m₁).symm
        rw [heq]
        exact Submodule.subset_span ⟨⟨(_, _), hlt⟩, rfl⟩
      · have heq : interCol u v e s₀ s₁ (i₀, i₁) =
            -pairVec u v e (placeIdx 1 (subLoc s₁ i₁)) (placeIdx 0 (subLoc s₀ i₀)) := by
          funext ⟨m₀, m₁⟩
          change _ = -(pairVec u v e (placeIdx 1 (subLoc s₁ i₁)) (placeIdx 0 (subLoc s₀ i₀)) (m₀, m₁))
          rw [pairVec_place1_place0, neg_neg]
          rfl
        rw [heq]
        exact Submodule.neg_mem S (Submodule.subset_span ⟨⟨(_, _), hgt⟩, rfl⟩)
    have hbk : bk = 0 ∨ bk = 1 ∨ bk = 2 ∨ bk = 3 ∨ bk = 4 ∨
        bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 := by fin_cases bk <;> decide
    rcases hbk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdiag0 0
    · exact hdiag0 1
    · exact hdiag1 0
    · exact hdiag1 1
    · dsimp [canonicalBlock]
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      have heq : crossCol u v e c = pairVec u v e
          (placeIdx 0 (crossPair16 c).1) (placeIdx 0 (crossPair16 c).2) := by
        funext ⟨m₀, m₁⟩; exact (pairVec_place0_place0 u v e _ _ m₀ m₁).symm
      rw [heq]
      exact Submodule.subset_span ⟨⟨(_, _), crossPair16_ordered 0 c⟩, rfl⟩
    · dsimp [canonicalBlock]
      rw [Submodule.map_span_le]
      rintro _ ⟨c, rfl⟩
      change flipTwoPlace K (crossCol v u e.transpose c) ∈ S
      rw [flip_crossCol]
      exact Submodule.subset_span ⟨⟨(_, _), crossPair16_ordered 1 c⟩, rfl⟩
    · exact hinter 0 0
    · exact hinter 0 1
    · exact hinter 1 0
    · exact hinter 1 1

/-- Sub-block transposition `(0, 1) ↔ (2, 3)` and `(4, 5) ↔ (6, 7)` on `Mask8`. -/
def swapMask8 (m : Mask8) : Mask8 :=
  ((m.1.2, m.1.1), (m.2.2, m.2.1))

def swapExp8 (m : Mask8) : ℕ :=
  ((if m.1.1.1 then 1 else 0) + (if m.1.1.2 then 1 else 0)) *
    ((if m.1.2.1 then 1 else 0) + (if m.1.2.2 then 1 else 0)) +
  ((if m.2.1.1 then 1 else 0) + (if m.2.1.2 then 1 else 0)) *
    ((if m.2.2.1 then 1 else 0) + (if m.2.2.2 then 1 else 0))

def swapIdx8 : Fin 8 → Fin 8
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5

private lemma swapExp8_swapMask8_mod2 (m : Mask8) :
    swapExp8 (swapMask8 m) % 2 = swapExp8 m % 2 := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma swapZ_localVecZ (a : Place) (m : Mask8) :
    scaleZ ((-1 : ℤ) ^ swapExp8 m) (localVecZ a (swapMask8 m)) = localVecZ a m := by
  rw [localVecZ_eq_fast]
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 a; decide

private lemma swapMask8_bits_and_parity (l : Fin 8) (m : Mask8) (v : Bool) :
    ((swapIdx8 l).val < 4 ↔ l.val < 4) ∧
    mask8Bit (swapMask8 m) l = mask8Bit m (swapIdx8 l) ∧
    setMask8 (swapMask8 m) l v = swapMask8 (setMask8 m (swapIdx8 l) v) ∧
    (mask8Bit m (swapIdx8 l) = !v →
      (swapExp8 m + countBelow8 l (swapMask8 m)) % 2 =
        (countBelow8 (swapIdx8 l) m + swapExp8 (setMask8 m (swapIdx8 l) v)) % 2) := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 l v; decide

private lemma scaleZ_scaleZ (a b : ℤ) (x : QuadZ) :
    scaleZ a (scaleZ b x) = scaleZ (a * b) x := by
  dsimp [scaleZ]; ext <;> ring

private lemma swapZ_genOpZ_step (l : Fin 8) (f g : Mask8 → QuadZ)
    (hfg : ∀ k : Mask8, scaleZ ((-1 : ℤ) ^ swapExp8 k) (f (swapMask8 k)) = g k)
    (m : Mask8) :
    scaleZ ((-1 : ℤ) ^ swapExp8 m) (genOpZ l f (swapMask8 m)) =
      genOpZ (swapIdx8 l) g m := by
  rcases swapMask8_bits_and_parity l m (decide (l.val < 4)) with ⟨hlt, hbit, hset, hpar⟩
  dsimp [genOpZ, annZ, createZ]
  by_cases hl : l.val < 4
  · rw [ite_eq_left hl, ite_eq_left (hlt.mpr hl), hbit]
    by_cases hm : mask8Bit m (swapIdx8 l) = false
    · rw [ite_eq_left hm, ite_eq_left hm]
      simp only [hl, decide_true] at hset hpar
      have hp := hpar (by simp [hm])
      rw [hset, scaleZ_scaleZ, ← pow_add,
        neg_one_pow_eq_of_mod_two hp, pow_add, ← scaleZ_scaleZ, hfg]
    · rw [ite_eq_right hm, ite_eq_right hm, scaleZ_zero]
  · rw [ite_eq_right hl, ite_eq_right (mt hlt.mp hl), hbit]
    by_cases hm : mask8Bit m (swapIdx8 l) = true
    · rw [ite_eq_left hm, ite_eq_left hm]
      simp only [hl, decide_false] at hset hpar
      have hp := hpar (by simp [hm])
      rw [hset, scaleZ_scaleZ, ← pow_add,
        neg_one_pow_eq_of_mod_two hp, pow_add, ← scaleZ_scaleZ, hfg]
    · rw [ite_eq_right hm, ite_eq_right hm, scaleZ_zero]

private lemma swapZ_genOpZ_localVecZ (l : Fin 8) (a : Place) (m : Mask8) :
    scaleZ ((-1 : ℤ) ^ swapExp8 m) (genOpZ l (localVecZ a) (swapMask8 m)) =
      genOpZ (swapIdx8 l) (localVecZ a) m :=
  swapZ_genOpZ_step l (localVecZ a) (localVecZ a) (swapZ_localVecZ a) m

private lemma swapZ_genOpZ2_localVecZ (l₁ l₂ : Fin 8) (a : Place) (m : Mask8) :
    scaleZ ((-1 : ℤ) ^ swapExp8 m) (genOpZ l₁ (genOpZ l₂ (localVecZ a)) (swapMask8 m)) =
      genOpZ (swapIdx8 l₁) (genOpZ (swapIdx8 l₂) (localVecZ a)) m :=
  swapZ_genOpZ_step l₁ _ _ (swapZ_genOpZ_localVecZ l₂ a) m

/-- Signed sub-block transposition equivalence on the first place `m₀` of `TwoPlaceSpace K`. -/
def swapFirstEquiv (K : Type*) [CommRing K] : TwoPlaceSpace K ≃ₗ[K] TwoPlaceSpace K where
  toFun F p := ((-1 : K) ^ swapExp8 p.1) * F (swapMask8 p.1, p.2)
  map_add' _ _ := by funext p; dsimp; ring
  map_smul' _ _ := by funext p; dsimp; ring
  invFun F p := ((-1 : K) ^ swapExp8 p.1) * F (swapMask8 p.1, p.2)
  left_inv F := by
    funext ⟨m₀, m₁⟩
    dsimp
    have hmod : (-1 : K) ^ swapExp8 (swapMask8 m₀) = (-1 : K) ^ swapExp8 m₀ :=
      neg_one_pow_eq_of_mod_two (swapExp8_swapMask8_mod2 m₀)
    have hsw : swapMask8 (swapMask8 m₀) = m₀ := by
      rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl
    rw [hmod, hsw, ← mul_assoc, neg_one_pow_self_mul, one_mul]
  right_inv F := by
    funext ⟨m₀, m₁⟩
    dsimp
    have hmod : (-1 : K) ^ swapExp8 (swapMask8 m₀) = (-1 : K) ^ swapExp8 m₀ :=
      neg_one_pow_eq_of_mod_two (swapExp8_swapMask8_mod2 m₀)
    have hsw : swapMask8 (swapMask8 m₀) = m₀ := by
      rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl
    rw [hmod, hsw, ← mul_assoc, neg_one_pow_self_mul, one_mul]

/-- Signed sub-block transposition equivalence on the second place `m₁` of `TwoPlaceSpace K`. -/
def swapSecondEquiv (K : Type*) [CommRing K] : TwoPlaceSpace K ≃ₗ[K] TwoPlaceSpace K where
  toFun F p := ((-1 : K) ^ swapExp8 p.2) * F (p.1, swapMask8 p.2)
  map_add' _ _ := by funext p; dsimp; ring
  map_smul' _ _ := by funext p; dsimp; ring
  invFun F p := ((-1 : K) ^ swapExp8 p.2) * F (p.1, swapMask8 p.2)
  left_inv F := by
    funext ⟨m₀, m₁⟩
    dsimp
    have hmod : (-1 : K) ^ swapExp8 (swapMask8 m₁) = (-1 : K) ^ swapExp8 m₁ :=
      neg_one_pow_eq_of_mod_two (swapExp8_swapMask8_mod2 m₁)
    have hsw : swapMask8 (swapMask8 m₁) = m₁ := by
      rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl
    rw [hmod, hsw, ← mul_assoc, neg_one_pow_self_mul, one_mul]
  right_inv F := by
    funext ⟨m₀, m₁⟩
    dsimp
    have hmod : (-1 : K) ^ swapExp8 (swapMask8 m₁) = (-1 : K) ^ swapExp8 m₁ :=
      neg_one_pow_eq_of_mod_two (swapExp8_swapMask8_mod2 m₁)
    have hsw : swapMask8 (swapMask8 m₁) = m₁ := by
      rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩; rfl
    rw [hmod, hsw, ← mul_assoc, neg_one_pow_self_mul, one_mul]

private lemma swapFirst_diagCol {K : Type*} [Field K] (u v : K) (e : Entry K) (c : Fin 6) :
    swapFirstEquiv K (diagCol u v e 0 c) = diagCol u v e 1 c := by
  funext ⟨m₀, m₁⟩
  dsimp [swapFirstEquiv, diagCol]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub : swapIdx8 (subLoc 0 (diagPair6 c).1) = subLoc 1 (diagPair6 c).1 ∧
      swapIdx8 (subLoc 0 (diagPair6 c).2) = subLoc 1 (diagPair6 c).2 := by
    revert c; decide
  have hz := congrArg (evalQuadZ u)
    (swapZ_genOpZ2_localVecZ (subLoc 0 (diagPair6 c).1) (subLoc 0 (diagPair6 c).2) a m₀)
  rw [evalQuadZ_scale, hsub.1, hsub.2] at hz
  push_cast at hz
  calc (-1 : K) ^ swapExp8 m₀ * (quarticCMTable e a b *
          evalQuadZ u (genOpZ (subLoc 0 (diagPair6 c).1)
            (genOpZ (subLoc 0 (diagPair6 c).2) (localVecZ a)) (swapMask8 m₀)) *
          evalQuadZ v (localVecZ b m₁))
      = quarticCMTable e a b * ((-1 : K) ^ swapExp8 m₀ *
          evalQuadZ u (genOpZ (subLoc 0 (diagPair6 c).1)
            (genOpZ (subLoc 0 (diagPair6 c).2) (localVecZ a)) (swapMask8 m₀))) *
          evalQuadZ v (localVecZ b m₁) := by ring
    _ = _ := by rw [hz]

private lemma swapFirst_interCol {K : Type*} [Field K] (u v : K) (e : Entry K)
    (s₁ : Fin 2) (idx : Fin 4 × Fin 4) :
    swapFirstEquiv K (interCol u v e 0 s₁ idx) = interCol u v e 1 s₁ idx := by
  funext ⟨m₀, m₁⟩
  dsimp [swapFirstEquiv, interCol]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub : ∀ i₀ : Fin 4, swapIdx8 (subLoc 0 i₀) = subLoc 1 i₀ := by decide
  have hz := congrArg (evalQuadZ u) (swapZ_genOpZ_localVecZ (subLoc 0 idx.1) a m₀)
  rw [evalQuadZ_scale, hsub idx.1] at hz
  push_cast at hz
  calc (-1 : K) ^ swapExp8 m₀ * (quarticCMTable e a b *
          evalQuadZ u (genOpZ (subLoc 0 idx.1) (localVecZ a) (swapMask8 m₀)) *
          evalQuadZ v (genOpZ (subLoc s₁ idx.2) (localVecZ b) m₁))
      = quarticCMTable e a b * ((-1 : K) ^ swapExp8 m₀ *
          evalQuadZ u (genOpZ (subLoc 0 idx.1) (localVecZ a) (swapMask8 m₀))) *
          evalQuadZ v (genOpZ (subLoc s₁ idx.2) (localVecZ b) m₁) := by ring
    _ = _ := by rw [hz]

private lemma swapSecond_interCol {K : Type*} [Field K] (u v : K) (e : Entry K)
    (s₀ : Fin 2) (idx : Fin 4 × Fin 4) :
    swapSecondEquiv K (interCol u v e s₀ 0 idx) = interCol u v e s₀ 1 idx := by
  funext ⟨m₀, m₁⟩
  dsimp [swapSecondEquiv, interCol]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub : ∀ i₁ : Fin 4, swapIdx8 (subLoc 0 i₁) = subLoc 1 i₁ := by decide
  have hz := congrArg (evalQuadZ v) (swapZ_genOpZ_localVecZ (subLoc 0 idx.2) b m₁)
  rw [evalQuadZ_scale, hsub idx.2] at hz
  push_cast at hz
  calc (-1 : K) ^ swapExp8 m₁ * (quarticCMTable e a b *
          evalQuadZ u (genOpZ (subLoc s₀ idx.1) (localVecZ a) m₀) *
          evalQuadZ v (genOpZ (subLoc 0 idx.2) (localVecZ b) (swapMask8 m₁)))
      = quarticCMTable e a b * evalQuadZ u (genOpZ (subLoc s₀ idx.1) (localVecZ a) m₀) *
          ((-1 : K) ^ swapExp8 m₁ *
            evalQuadZ v (genOpZ (subLoc 0 idx.2) (localVecZ b) (swapMask8 m₁))) := by ring
    _ = _ := by rw [hz]

private lemma finrank_map_equiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V ≃ₗ[K] W) (S : Submodule K V) :
    Module.finrank K (Submodule.map f.toLinearMap S) = Module.finrank K S :=
  (Submodule.equivMapOfInjective f.toLinearMap f.injective S).finrank_eq.symm

/-- Reduction of `hochschildContractionRank2 (quarticCMCharacter u v e)` to the three base blocks
`Diag0`, `Inter02`, and `Cross01`. -/
lemma hochschildContractionRank2_eq_three_base_blocks {K : Type*} [Field K]
    (u v : K) (e : Entry K) :
    hochschildContractionRank2 (quarticCMCharacter u v e) =
      2 * Module.finrank K (Submodule.span K (Set.range (diagCol u v e 0))) +
      2 * Module.finrank K (Submodule.span K (Set.range (diagCol v u e.transpose 0))) +
      4 * Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 0))) +
      Module.finrank K (Submodule.span K (Set.range (crossCol u v e))) +
      Module.finrank K (Submodule.span K (Set.range (crossCol v u e.transpose))) := by
  rw [hochschildContractionRank2_eq_finrank_grassSpan]
  let S₀ := Submodule.span K (Set.range fun pq : OrderedPair16 =>
    grassGenOp16 K pq.1.1 (grassGenOp16 K pq.1.2
      (toGrassmann K 8 (quarticCMCharacter u v e))))
  have hunsh : Module.finrank K S₀ =
      Module.finrank K (Submodule.map (unshuffleEquiv K).toLinearMap S₀) :=
    (finrank_map_equiv (unshuffleEquiv K) S₀).symm
  have hmap_span : Submodule.map (unshuffleEquiv K).toLinearMap S₀ =
      Submodule.span K (Set.range fun pq : OrderedPair16 => pairVec u v e pq.1.1 pq.1.2) := by
    dsimp [S₀]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hunsh, hmap_span, span_pairVec_eq_iSup_canonicalBlock,
    finrank_iSup_of_disjoint_support deltaTag (canonicalBlock u v e) (canonicalBlock_tag u v e)]
  have hd1 : ∀ (u' v' : K) (e' : Entry K),
      Module.finrank K (Submodule.span K (Set.range (diagCol u' v' e' 1))) =
      Module.finrank K (Submodule.span K (Set.range (diagCol u' v' e' 0))) := by
    intro u' v' e'
    have hmap : Submodule.map (swapFirstEquiv K).toLinearMap
        (Submodule.span K (Set.range (diagCol u' v' e' 0))) =
        Submodule.span K (Set.range (diagCol u' v' e' 1)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [Function.comp, swapFirst_diagCol]
    rw [← hmap, finrank_map_equiv]
  have hi01 : Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 1))) =
      Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 0))) := by
    have hmap : Submodule.map (swapSecondEquiv K).toLinearMap
        (Submodule.span K (Set.range (interCol u v e 0 0))) =
        Submodule.span K (Set.range (interCol u v e 0 1)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [Function.comp, swapSecond_interCol]
    rw [← hmap, finrank_map_equiv]
  have hi10 : Module.finrank K (Submodule.span K (Set.range (interCol u v e 1 0))) =
      Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 0))) := by
    have hmap : Submodule.map (swapFirstEquiv K).toLinearMap
        (Submodule.span K (Set.range (interCol u v e 0 0))) =
        Submodule.span K (Set.range (interCol u v e 1 0)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [Function.comp, swapFirst_interCol]
    rw [← hmap, finrank_map_equiv]
  have hi11 : Module.finrank K (Submodule.span K (Set.range (interCol u v e 1 1))) =
      Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 0))) := by
    have hmap : Submodule.map (swapSecondEquiv K).toLinearMap
        (Submodule.span K (Set.range (interCol u v e 1 0))) =
        Submodule.span K (Set.range (interCol u v e 1 1)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext x; simp [Function.comp, swapSecond_interCol]
    rw [← hmap, finrank_map_equiv, hi10]
  have cb0 : canonicalBlock u v e 0 = Submodule.span K (Set.range (diagCol u v e 0)) := rfl
  have cb1 : canonicalBlock u v e 1 = Submodule.span K (Set.range (diagCol u v e 1)) := rfl
  have cb2 : canonicalBlock u v e 2 =
      Submodule.map (flipTwoPlace K).toLinearMap
        (Submodule.span K (Set.range (diagCol v u e.transpose 0))) := rfl
  have cb3 : canonicalBlock u v e 3 =
      Submodule.map (flipTwoPlace K).toLinearMap
        (Submodule.span K (Set.range (diagCol v u e.transpose 1))) := rfl
  have cb4 : canonicalBlock u v e 4 = Submodule.span K (Set.range (crossCol u v e)) := rfl
  have cb5 : canonicalBlock u v e 5 =
      Submodule.map (flipTwoPlace K).toLinearMap
        (Submodule.span K (Set.range (crossCol v u e.transpose))) := rfl
  have cb6 : canonicalBlock u v e 6 = Submodule.span K (Set.range (interCol u v e 0 0)) := rfl
  have cb7 : canonicalBlock u v e 7 = Submodule.span K (Set.range (interCol u v e 0 1)) := rfl
  have cb8 : canonicalBlock u v e 8 = Submodule.span K (Set.range (interCol u v e 1 0)) := rfl
  have cb9 : canonicalBlock u v e 9 = Submodule.span K (Set.range (interCol u v e 1 1)) := rfl
  rw [Fin.sum_univ_add (a := 8) (b := 2), Fin.sum_univ_eight, Fin.sum_univ_two]
  change (Module.finrank K ↥(canonicalBlock u v e 0) +
    Module.finrank K ↥(canonicalBlock u v e 1) +
    Module.finrank K ↥(canonicalBlock u v e 2) +
    Module.finrank K ↥(canonicalBlock u v e 3) +
    Module.finrank K ↥(canonicalBlock u v e 4) +
    Module.finrank K ↥(canonicalBlock u v e 5) +
    Module.finrank K ↥(canonicalBlock u v e 6) +
    Module.finrank K ↥(canonicalBlock u v e 7)) +
    (Module.finrank K ↥(canonicalBlock u v e 8) +
    Module.finrank K ↥(canonicalBlock u v e 9)) = _
  rw [cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7, cb8, cb9,
    finrank_map_equiv, finrank_map_equiv, finrank_map_equiv,
    hd1 u v e, hd1 v u e.transpose, hi01, hi10, hi11]
  omega

end TenBlockDecompositionAndSymmetry

section ThreeBaseBlockRanks

def fastSingleZ (l : Fin 8) (a : Place) (m : Mask8) : QuadZ :=
  genOpZ l (fastLocalVecZ a) m

def fastDiagZ (c : Fin 6) (a : Place) (m : Mask8) : QuadZ :=
  genOpZ (subLoc 0 (diagPair6 c).1) (genOpZ (subLoc 0 (diagPair6 c).2) (fastLocalVecZ a)) m

def fastCrossZ (c : Fin 16) (a : Place) (m : Mask8) : QuadZ :=
  genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (fastLocalVecZ a)) m

/-- Pivot masks for the `6` disjointly supported single-place basis vectors `fastLocalVecZ 0..5`. -/
def pivMask6 : Place → Mask8 :=
  ![ofHexMask8 0x00, ofHexMask8 0x22, ofHexMask8 0x33,
    ofHexMask8 0xbb, ofHexMask8 0xff, ofHexMask8 0x56]

def ownerPlace (m : Mask8) : Place :=
  let n := mask8ToNat m
  if n == 0x00 then 0
  else if n == 0x11 || n == 0x22 || n == 0x44 || n == 0x88 then 1
  else if n == 0x33 || n == 0x55 || n == 0x66 || n == 0x99 || n == 0xaa || n == 0xcc then 2
  else if n == 0x77 || n == 0xbb || n == 0xdd || n == 0xee then 3
  else if n == 0xff then 4
  else 5

private lemma fastLocalVecZ_eq_zero_of_ne_owner (b : Place) (m₁ : Mask8)
    (hb : b ≠ ownerPlace m₁) : fastLocalVecZ b m₁ = zeroZ := by
  rcases m₁ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 b hb; decide

private lemma ownerPlace_pivMask6 (b : Place) : ownerPlace (pivMask6 b) = b := by
  revert b; decide

private lemma evalQuadZ_pivMask6_ne_zero {K : Type*} [Field K] [CharZero K]
    {v : K} (hv : v ≠ 0) (b : Place) :
    evalQuadZ v (fastLocalVecZ b (pivMask6 b)) ≠ 0 := by
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by fin_cases b <;> decide
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · have hZ : fastLocalVecZ 0 (pivMask6 0) = (1, 0, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast; norm_num
  · have hZ : fastLocalVecZ 1 (pivMask6 1) = (1, 0, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast; norm_num
  · have hZ : fastLocalVecZ 2 (pivMask6 2) = (0, -6, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + (-6 : K) * v + 0 * v ^ 2 = (-6 : K) * v := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hv
  · have hZ : fastLocalVecZ 3 (pivMask6 3) = (0, -18, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + (-18 : K) * v + 0 * v ^ 2 = (-18 : K) * v := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hv
  · have hZ : fastLocalVecZ 4 (pivMask6 4) = (0, 0, 216) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * v + 216 * v ^ 2 = (216 : K) * v ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)
  · have hZ : fastLocalVecZ 5 (pivMask6 5) = (0, 0, 9) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * v + 9 * v ^ 2 = (9 : K) * v ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)

private lemma place1_decouple_iff {K C : Type*} [Field K] [CharZero K] [Fintype C]
    {v : K} (hv : v ≠ 0) (G : C → Place → Mask8 → K)
    (F : C → TwoPlaceSpace K)
    (hF : ∀ c m₀ m₁, F c (m₀, m₁) =
      ∑ b : Place, G c b m₀ * evalQuadZ v (fastLocalVecZ b m₁))
    (x : C → K) :
    x ∈ LinearMap.ker (linCombMap F) ↔
      ∀ b : Place, ∀ m₀ : Mask8, (∑ c : C, x c * G c b m₀) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx b m₀
    have hval := congrFun hx (m₀, pivMask6 b)
    simp only [linCombMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hF] at hval
    have hswap : (∑ c : C, x c * ∑ b' : Place,
          G c b' m₀ * evalQuadZ v (fastLocalVecZ b' (pivMask6 b))) =
        (∑ c : C, x c * G c b m₀) * evalQuadZ v (fastLocalVecZ b (pivMask6 b)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single b]
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      · intro b' _ hb'
        have hne : b' ≠ ownerPlace (pivMask6 b) := by rwa [ownerPlace_pivMask6]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [fastLocalVecZ_eq_zero_of_ne_owner b' _ hne, evalQuadZ_zero, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hswap] at hval
    exact (mul_eq_zero.mp hval).resolve_right (evalQuadZ_pivMask6_ne_zero hv b)
  · intro hzero
    funext ⟨m₀, m₁⟩
    simp only [linCombMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hmul : (∑ c : C, x c * (G c b m₀ * evalQuadZ v (fastLocalVecZ b m₁))) =
        (∑ c : C, x c * G c b m₀) * evalQuadZ v (fastLocalVecZ b m₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hmul, hzero b m₀, zero_mul]

/-! ### Base Block 1: `Inter02` (`12 + (if hasMix e then 4 else 0)`) -/

private def weilMask4 : Fin 4 → Mask8 :=
  ![ofHexMask8 0x58, ofHexMask8 0x68, ofHexMask8 0x7a, ofHexMask8 0x79]

private def unitMask2 : Fin 2 → Mask8 :=
  ![ofHexMask8 0x10, ofHexMask8 0x20]

private def mixPivMask : Fin 2 → Fin 4 → Mask8
  | 0 => ![ofHexMask8 0x10, ofHexMask8 0x32, ofHexMask8 0x76, ofHexMask8 0xfe]
  | 1 => ![ofHexMask8 0x20, ofHexMask8 0x31, ofHexMask8 0x75, ofHexMask8 0xfd]

private lemma fastSingleZ_weilMask4_off (k₀ i₀ : Fin 4) (a : Place)
    (h : ¬ (i₀ = k₀ ∧ a = 5)) :
    fastSingleZ (subLoc 0 i₀) a (weilMask4 k₀) = zeroZ := by
  revert k₀ i₀ a h; decide

private lemma fastSingleZ_unitMask2_zero_off (k₁ : Fin 2) (i₁ : Fin 4)
    (h : i₁.val ≠ 2 + k₁.val) :
    fastSingleZ (subLoc 0 i₁) 0 (unitMask2 k₁) = zeroZ := by
  revert k₁ i₁ h; decide

private lemma fastSingleZ_hol_zero (i₀ : Fin 2) (m : Mask8) :
    fastSingleZ (subLoc 0 ⟨i₀.val, by omega⟩) 0 m = zeroZ := by
  rcases m with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 i₀; decide

private lemma fastSingleZ_mixPivMask_off (s i₀ : Fin 2) (r : Fin 4) (a : Place)
    (h : ¬ (i₀ = s ∧ a = r.succ.castSucc)) :
    fastSingleZ (subLoc 0 ⟨i₀.val, by omega⟩) a (mixPivMask s r) = zeroZ := by
  revert s i₀ r a h; decide

private lemma evalQuadZ_weilMask4_ne_zero {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (k₀ : Fin 4) :
    evalQuadZ u (fastSingleZ (subLoc 0 k₀) 5 (weilMask4 k₀)) ≠ 0 := by
  have hk : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 := by fin_cases k₀ <;> decide
  rcases hk with rfl | rfl | rfl | rfl
  · have hZ : fastSingleZ (subLoc 0 0) 5 (weilMask4 0) = (0, 0, 9) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + 9 * u ^ 2 = 9 * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  · have hZ : fastSingleZ (subLoc 0 1) 5 (weilMask4 1) = (0, -3, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + (-3 : K) * u + 0 * u ^ 2 = (-3 : K) * u := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hu
  · have hZ : fastSingleZ (subLoc 0 2) 5 (weilMask4 2) = (0, -3, 0) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + (-3 : K) * u + 0 * u ^ 2 = (-3 : K) * u := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hu
  · have hZ : fastSingleZ (subLoc 0 3) 5 (weilMask4 3) = (0, 0, -9) := by decide
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + (-9 : K) * u ^ 2 = (-9 : K) * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)

private lemma evalQuadZ_unitMask2_eq_one {K : Type*} [CommRing K]
    (u : K) (k₁ : Fin 2) :
    evalQuadZ u (fastSingleZ (subLoc 0 ⟨2 + k₁.val, by omega⟩) 0 (unitMask2 k₁)) = 1 := by
  have hk : k₁ = 0 ∨ k₁ = 1 := by fin_cases k₁ <;> decide
  rcases hk with rfl | rfl
  · have hZ : fastSingleZ (subLoc 0 2) 0 (unitMask2 0) = (1, 0, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 2) 0 (unitMask2 0)) = 1
    rw [hZ]; dsimp [evalQuadZ]; push_cast; ring
  · have hZ : fastSingleZ (subLoc 0 3) 0 (unitMask2 1) = (1, 0, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 3) 0 (unitMask2 1)) = 1
    rw [hZ]; dsimp [evalQuadZ]; push_cast; ring

private lemma evalQuadZ_mixPivMask_ne_zero {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (s : Fin 2) (r : Fin 4) :
    evalQuadZ u (fastSingleZ (subLoc 0 ⟨s.val, by omega⟩) r.succ.castSucc (mixPivMask s r)) ≠ 0 := by
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> decide
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> decide
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl
  · have hZ : fastSingleZ (subLoc 0 0) 1 (mixPivMask 0 0) = (0, 3, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 0) 1 (mixPivMask 0 0)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 3 * u + 0 * u ^ 2 = 3 * u := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hu
  · have hZ : fastSingleZ (subLoc 0 0) 2 (mixPivMask 0 1) = (0, -6, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 0) 2 (mixPivMask 0 1)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + (-6 : K) * u + 0 * u ^ 2 = (-6 : K) * u := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hu
  · have hZ : fastSingleZ (subLoc 0 0) 3 (mixPivMask 0 2) = (0, 0, -54) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 0) 3 (mixPivMask 0 2)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + (-54 : K) * u ^ 2 = (-54 : K) * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  · have hZ : fastSingleZ (subLoc 0 0) 4 (mixPivMask 0 3) = (0, 0, 216) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 0) 4 (mixPivMask 0 3)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + 216 * u ^ 2 = 216 * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  · have hZ : fastSingleZ (subLoc 0 1) 1 (mixPivMask 1 0) = (1, 0, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 1) 1 (mixPivMask 1 0)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast; norm_num
  · have hZ : fastSingleZ (subLoc 0 1) 2 (mixPivMask 1 1) = (0, 6, 0) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 1) 2 (mixPivMask 1 1)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 6 * u + 0 * u ^ 2 = 6 * u := by ring
    rw [h]; exact mul_ne_zero (by norm_num) hu
  · have hZ : fastSingleZ (subLoc 0 1) 3 (mixPivMask 1 2) = (0, 0, 54) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 1) 3 (mixPivMask 1 2)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + 54 * u ^ 2 = 54 * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  · have hZ : fastSingleZ (subLoc 0 1) 4 (mixPivMask 1 3) = (0, 0, -216) := by decide
    change evalQuadZ u (fastSingleZ (subLoc 0 1) 4 (mixPivMask 1 3)) ≠ 0
    rw [hZ]; dsimp [evalQuadZ]; push_cast
    have h : (0 : K) + 0 * u + (-216 : K) * u ^ 2 = (-216 : K) * u ^ 2 := by ring
    rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)

private lemma interCol_fast_eq {K : Type*} [Field K] (u v : K) (e : Entry K)
    (idx : Fin 4 × Fin 4) (m₀ m₁ : Mask8) :
    interCol u v e 0 0 idx (m₀, m₁) =
      ∑ a : Place, ∑ b : Place,
        quarticCMTable e a b *
          evalQuadZ u (fastSingleZ (subLoc 0 idx.1) a m₀) *
          evalQuadZ v (fastSingleZ (subLoc 0 idx.2) b m₁) := by
  dsimp [interCol, fastSingleZ]
  simp_rw [localVecZ_eq_fast]

private lemma inter02_ker_border_zero {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    {x : Fin 4 × Fin 4 → K}
    (hx : x ∈ LinearMap.ker (linCombMap (interCol u v e 0 0))) :
    (∀ k₀ : Fin 4, ∀ k₁ : Fin 2, x (k₀, ⟨2 + k₁.val, by omega⟩) = 0) ∧
    (∀ k₀ : Fin 2, ∀ k₁ : Fin 4, x (⟨2 + k₀.val, by omega⟩, k₁) = 0) := by
  rw [LinearMap.mem_ker] at hx
  constructor
  · intro k₀ k₁
    let j₁ : Fin 4 := ⟨2 + k₁.val, by omega⟩
    have hval := congrFun hx (weilMask4 k₀, unitMask2 k₁)
    simp only [linCombMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, interCol_fast_eq] at hval
    rw [Finset.sum_eq_single (k₀, j₁)] at hval
    · rw [Finset.sum_eq_single (5 : Place)] at hval
      · rw [Finset.sum_eq_single (0 : Place)] at hval
        · have hq : quarticCMTable e 5 0 = 1 := by simp [quarticCMTable]
          rw [hq, one_mul, evalQuadZ_unitMask2_eq_one v k₁, mul_one] at hval
          exact (mul_eq_zero.mp hval).resolve_right (evalQuadZ_weilMask4_ne_zero hu k₀)
        · intro b _ hb0
          have hq : quarticCMTable e 5 b = 0 := by simp [quarticCMTable, hb0]
          rw [hq, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha5
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [fastSingleZ_weilMask4_off k₀ k₀ a (fun h => ha5 h.2), evalQuadZ_zero,
          mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨i₀, i₁⟩ _ hne
      suffices hcol : (∑ a : Place, ∑ b : Place,
          quarticCMTable e a b *
            evalQuadZ u (fastSingleZ (subLoc 0 i₀) a (weilMask4 k₀)) *
            evalQuadZ v (fastSingleZ (subLoc 0 i₁) b (unitMask2 k₁))) = 0 by
        rw [hcol, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hi₀ : i₀ = k₀ ∧ a = 5
      · rcases hi₀ with ⟨rfl, rfl⟩
        by_cases hb0 : b = 0
        · subst hb0
          have hij : i₁.val ≠ 2 + k₁.val := fun hEq => hne (Prod.ext rfl (Fin.ext hEq))
          rw [fastSingleZ_unitMask2_zero_off k₁ i₁ hij, evalQuadZ_zero, mul_zero]
        · have hq : quarticCMTable e 5 b = 0 := by simp [quarticCMTable, hb0]
          rw [hq, zero_mul, zero_mul]
      · rw [fastSingleZ_weilMask4_off k₀ i₀ a hi₀, evalQuadZ_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k₀ k₁
    let i₀_piv : Fin 4 := ⟨2 + k₀.val, by omega⟩
    have hval := congrFun hx (unitMask2 k₀, weilMask4 k₁)
    simp only [linCombMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, interCol_fast_eq] at hval
    rw [Finset.sum_eq_single (i₀_piv, k₁)] at hval
    · rw [Finset.sum_eq_single (0 : Place)] at hval
      · rw [Finset.sum_eq_single (5 : Place)] at hval
        · have hq : quarticCMTable e 0 5 = 1 := by simp [quarticCMTable]
          rw [hq, one_mul, evalQuadZ_unitMask2_eq_one u k₀, one_mul] at hval
          exact (mul_eq_zero.mp hval).resolve_right (evalQuadZ_weilMask4_ne_zero hv k₁)
        · intro b _ hb5
          rw [fastSingleZ_weilMask4_off k₁ k₁ b (fun h => hb5 h.2), evalQuadZ_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb5 : b = 5
        · subst hb5
          have hq : quarticCMTable e a 5 = 0 := by
            fin_cases a <;> first | contradiction | rfl
          rw [hq, zero_mul, zero_mul]
        · rw [fastSingleZ_weilMask4_off k₁ k₁ b (fun h => hb5 h.2), evalQuadZ_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨i₀, i₁⟩ _ hne
      suffices hcol : (∑ a : Place, ∑ b : Place,
          quarticCMTable e a b *
            evalQuadZ u (fastSingleZ (subLoc 0 i₀) a (unitMask2 k₀)) *
            evalQuadZ v (fastSingleZ (subLoc 0 i₁) b (weilMask4 k₁))) = 0 by
        rw [hcol, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hi₁ : i₁ = k₁ ∧ b = 5
      · rcases hi₁ with ⟨rfl, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0
          have hij : i₀.val ≠ 2 + k₀.val := fun hEq => hne (Prod.ext (Fin.ext hEq) rfl)
          rw [fastSingleZ_unitMask2_zero_off k₀ i₀ hij, evalQuadZ_zero, mul_zero, zero_mul]
        · have hq : quarticCMTable e a 5 = 0 := by
            fin_cases a <;> first | contradiction | rfl
          rw [hq, zero_mul, zero_mul]
      · rw [fastSingleZ_weilMask4_off k₁ i₁ b hi₁, evalQuadZ_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma finrank_inter02 {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    Module.finrank K (Submodule.span K (Set.range (interCol u v e 0 0))) =
      12 + (if hasMix e then 4 else 0) := by
  have hrn := finrank_span_range_add_finrank_ker (K := K) (interCol u v e 0 0)
  have hcard : Fintype.card (Fin 4 × Fin 4) = 16 := by decide
  rw [hcard] at hrn
  by_cases hmix : hasMix e
  · rw [ite_eq_left hmix]
    suffices hker0 : LinearMap.ker (linCombMap (interCol u v e 0 0)) = ⊥ by
      rw [hker0, finrank_bot] at hrn
      omega
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases inter02_ker_border_zero hu hv e hx with ⟨hb1, hb2⟩
    rcases hmix with ⟨r₀, r₁, her⟩
    funext ⟨i₀, i₁⟩
    by_cases hi₀ : i₀.val < 2
    · by_cases hi₁ : i₁.val < 2
      · let s₀ : Fin 2 := ⟨i₀.val, hi₀⟩
        let s₁ : Fin 2 := ⟨i₁.val, hi₁⟩
        rw [LinearMap.mem_ker] at hx
        have hval := congrFun hx (mixPivMask s₀ r₀, mixPivMask s₁ r₁)
        simp only [linCombMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, interCol_fast_eq] at hval
        rw [Finset.sum_eq_single (i₀, i₁)] at hval
        · rw [Finset.sum_eq_single r₀.succ.castSucc] at hval
          · rw [Finset.sum_eq_single r₁.succ.castSucc] at hval
            · have hq : quarticCMTable e r₀.succ.castSucc r₁.succ.castSucc ≠ 0 := by
                dsimp [quarticCMTable]
                have hlt0 : r₀.val + 1 < 5 := r₀.succ.isLt
                have hlt1 : r₁.val + 1 < 5 := r₁.succ.isLt
                rw [dite_eq_left hlt0, dite_eq_left hlt1]
                have hr0_eq : (⟨r₀.val + 1, hlt0⟩ : Fin 5) = r₀.succ := Fin.ext rfl
                have hr1_eq : (⟨r₁.val + 1, hlt1⟩ : Fin 5) = r₁.succ := Fin.ext rfl
                rw [hr0_eq, hr1_eq]
                have hf0 : ((r₀.val + 1).factorial : K) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hf1 : ((r₁.val + 1).factorial : K) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                exact div_ne_zero her (mul_ne_zero hf0 hf1)
              have hne1 := evalQuadZ_mixPivMask_ne_zero hu s₀ r₀
              have hne2 := evalQuadZ_mixPivMask_ne_zero hv s₁ r₁
              have hi0_eq : (⟨s₀.val, by omega⟩ : Fin 4) = i₀ := Fin.ext rfl
              have hi1_eq : (⟨s₁.val, by omega⟩ : Fin 4) = i₁ := Fin.ext rfl
              rw [hi0_eq] at hne1
              rw [hi1_eq] at hne2
              have hprod_ne : quarticCMTable e r₀.succ.castSucc r₁.succ.castSucc *
                  evalQuadZ u (fastSingleZ (subLoc 0 i₀) r₀.succ.castSucc (mixPivMask s₀ r₀)) *
                  evalQuadZ v (fastSingleZ (subLoc 0 i₁) r₁.succ.castSucc (mixPivMask s₁ r₁)) ≠ 0 :=
                mul_ne_zero (mul_ne_zero hq hne1) hne2
              exact (mul_eq_zero.mp hval).resolve_right hprod_ne
            · intro b _ hb
              have hne_b : ¬ (s₁ = s₁ ∧ b = r₁.succ.castSucc) := fun h => hb h.2
              have hz := fastSingleZ_mixPivMask_off s₁ s₁ r₁ b hne_b
              have hi1_eq : (⟨s₁.val, by omega⟩ : Fin 4) = i₁ := Fin.ext rfl
              rw [hi1_eq] at hz
              rw [hz, evalQuadZ_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne_a : ¬ (s₀ = s₀ ∧ a = r₀.succ.castSucc) := fun h => ha h.2
            have hz := fastSingleZ_mixPivMask_off s₀ s₀ r₀ a hne_a
            have hi0_eq : (⟨s₀.val, by omega⟩ : Fin 4) = i₀ := Fin.ext rfl
            rw [hi0_eq] at hz
            rw [hz, evalQuadZ_zero, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rintro ⟨j₀, j₁⟩ _ hne
          by_cases hj₀ : j₀.val < 2
          · by_cases hj₁ : j₁.val < 2
            · suffices hcol : (∑ a : Place, ∑ b : Place,
                  quarticCMTable e a b *
                    evalQuadZ u (fastSingleZ (subLoc 0 j₀) a (mixPivMask s₀ r₀)) *
                    evalQuadZ v (fastSingleZ (subLoc 0 j₁) b (mixPivMask s₁ r₁))) = 0 by
                rw [hcol, mul_zero]
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
              let t₀ : Fin 2 := ⟨j₀.val, hj₀⟩
              let t₁ : Fin 2 := ⟨j₁.val, hj₁⟩
              by_cases ht₀ : t₀ = s₀ ∧ a = r₀.succ.castSucc
              · have ht₁_ne : ¬ (t₁ = s₁ ∧ b = r₁.succ.castSucc) := by
                  rintro ⟨he1, _⟩
                  have hj0 : j₀ = i₀ := Fin.ext (by change t₀.val = s₀.val; rw [ht₀.1])
                  have hj1 : j₁ = i₁ := Fin.ext (by change t₁.val = s₁.val; rw [he1])
                  exact hne (Prod.ext hj0 hj1)
                have hz := fastSingleZ_mixPivMask_off s₁ t₁ r₁ b ht₁_ne
                have hj1_eq : (⟨t₁.val, by omega⟩ : Fin 4) = j₁ := Fin.ext rfl
                rw [hj1_eq] at hz
                rw [hz, evalQuadZ_zero, mul_zero]
              · have hz := fastSingleZ_mixPivMask_off s₀ t₀ r₀ a ht₀
                have hj0_eq : (⟨t₀.val, by omega⟩ : Fin 4) = j₀ := Fin.ext rfl
                rw [hj0_eq] at hz
                rw [hz, evalQuadZ_zero, mul_zero, zero_mul]
            · let k₁ : Fin 2 := ⟨j₁.val - 2, by omega⟩
              have hj1_eq : j₁ = ⟨2 + k₁.val, by omega⟩ := by ext; dsimp [k₁]; omega
              rw [hj1_eq, hb1 j₀ k₁, zero_mul]
          · let k₀ : Fin 2 := ⟨j₀.val - 2, by omega⟩
            have hj0_eq : j₀ = ⟨2 + k₀.val, by omega⟩ := by ext; dsimp [k₀]; omega
            rw [hj0_eq, hb2 k₀ j₁, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let k₁ : Fin 2 := ⟨i₁.val - 2, by omega⟩
        have hi1_eq : i₁ = ⟨2 + k₁.val, by omega⟩ := by ext; dsimp [k₁]; omega
        rw [hi1_eq]; exact hb1 i₀ k₁
    · let k₀ : Fin 2 := ⟨i₀.val - 2, by omega⟩
      have hi0_eq : i₀ = ⟨2 + k₀.val, by omega⟩ := by ext; dsimp [k₀]; omega
      rw [hi0_eq]; exact hb2 k₀ i₁
  · rw [ite_eq_right hmix]
    have hvan : ∀ s₀ s₁ : Fin 2,
        interCol u v e 0 0 (⟨s₀.val, by omega⟩, ⟨s₁.val, by omega⟩) = 0 := by
      intro s₀ s₁
      funext ⟨m₀, m₁⟩
      rw [interCol_fast_eq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases ha0 : a = 0
      · subst ha0
        rw [fastSingleZ_hol_zero s₀ m₀, evalQuadZ_zero, mul_zero, zero_mul]
      by_cases hb0 : b = 0
      · subst hb0
        rw [fastSingleZ_hol_zero s₁ m₁, evalQuadZ_zero, mul_zero]
      by_cases ha5 : a = 5
      · subst ha5
        have hq : quarticCMTable e 5 b = 0 := by simp [quarticCMTable, hb0]
        rw [hq, zero_mul, zero_mul]
      by_cases hb5 : b = 5
      · subst hb5
        have hq : quarticCMTable e a 5 = 0 := by
          fin_cases a <;> first | contradiction | rfl
        rw [hq, zero_mul, zero_mul]
      have ha_lt : a.val < 5 := by fin_cases a <;> first | contradiction | decide
      have hb_lt : b.val < 5 := by fin_cases b <;> first | contradiction | decide
      let r₀ : Fin 4 := ⟨a.val - 1, by omega⟩
      let r₁ : Fin 4 := ⟨b.val - 1, by omega⟩
      have her0 : e ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩ = 0 := by
        by_contra hne_e
        apply hmix
        refine ⟨r₀, r₁, ?_⟩
        have hr0 : r₀.succ = ⟨a.val, ha_lt⟩ := by
          ext; have : a.val ≠ 0 := fun h => ha0 (Fin.ext h); dsimp [r₀]; omega
        have hr1 : r₁.succ = ⟨b.val, hb_lt⟩ := by
          ext; have : b.val ≠ 0 := fun h => hb0 (Fin.ext h); dsimp [r₁]; omega
        rwa [hr0, hr1]
      have hq : quarticCMTable e a b = 0 := by
        dsimp [quarticCMTable]
        rw [dite_eq_left ha_lt, dite_eq_left hb_lt, her0, zero_div]
      rw [hq, zero_mul, zero_mul]
    have hker4 : Module.finrank K (LinearMap.ker (linCombMap (K := K) (interCol u v e 0 0))) = 4 := by
      let extW : (Fin 2 × Fin 2 → K) → (Fin 4 × Fin 4 → K) := fun w p =>
        if h0 : p.1.val < 2 then
          if h1 : p.2.val < 2 then w (⟨p.1.val, h0⟩, ⟨p.2.val, h1⟩) else 0
        else 0
      have h_mem : ∀ w : Fin 2 × Fin 2 → K,
          extW w ∈ LinearMap.ker (linCombMap (K := K) (interCol u v e 0 0)) := by
        intro w
        rw [LinearMap.mem_ker]
        dsimp [linCombMap, extW]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h0 : p.1.val < 2
        · by_cases h1 : p.2.val < 2
          · rw [dite_eq_left h0, dite_eq_left h1]
            have hv0 : interCol u v e 0 0 p = 0 := by
              have hp : p = (⟨(⟨p.1.val, h0⟩ : Fin 2).val, by omega⟩,
                  ⟨(⟨p.2.val, h1⟩ : Fin 2).val, by omega⟩) := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
              exact hp ▸ hvan ⟨p.1.val, h0⟩ ⟨p.2.val, h1⟩
            rw [hv0, smul_zero]
          · rw [dite_eq_left h0, dite_eq_right h1, zero_smul]
        · rw [dite_eq_right h0, zero_smul]
      let phi : (Fin 2 × Fin 2 → K) →ₗ[K] LinearMap.ker (linCombMap (K := K) (interCol u v e 0 0)) :=
        { toFun := fun w => ⟨extW w, h_mem w⟩
          map_add' := fun w₁ w₂ => by
            apply Subtype.ext; funext p; dsimp [extW]; split_ifs <;> simp
          map_smul' := fun r w => by
            apply Subtype.ext; funext p; dsimp [extW]; split_ifs <;> simp }
      have hinj : Function.Injective phi := by
        intro w₁ w₂ hEq
        funext ⟨s₀, s₁⟩
        have hv := congrFun (congrArg Subtype.val hEq) (⟨s₀.val, by omega⟩, ⟨s₁.val, by omega⟩)
        change extW w₁ (⟨s₀.val, by omega⟩, ⟨s₁.val, by omega⟩) =
          extW w₂ (⟨s₀.val, by omega⟩, ⟨s₁.val, by omega⟩) at hv
        dsimp only [extW] at hv
        rw [dite_eq_left s₀.isLt, dite_eq_left s₁.isLt, dite_eq_left s₀.isLt, dite_eq_left s₁.isLt] at hv
        exact hv
      have hsurj : Function.Surjective phi := by
        rintro ⟨x, hx⟩
        rcases inter02_ker_border_zero hu hv e hx with ⟨hb1, hb2⟩
        refine ⟨fun q => x (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_⟩
        apply Subtype.ext
        funext ⟨i₀, i₁⟩
        change extW (fun q => x (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)) (i₀, i₁) = x (i₀, i₁)
        dsimp only [extW]
        by_cases h0 : i₀.val < 2
        · by_cases h1 : i₁.val < 2
          · rw [dite_eq_left h0, dite_eq_left h1]
          · rw [dite_eq_left h0, dite_eq_right h1]
            let k₁ : Fin 2 := ⟨i₁.val - 2, by omega⟩
            have hi1 : i₁ = ⟨2 + k₁.val, by omega⟩ := by ext; dsimp [k₁]; omega
            rw [hi1]; exact (hb1 i₀ k₁).symm
        · rw [dite_eq_right h0]
          let k₀ : Fin 2 := ⟨i₀.val - 2, by omega⟩
          have hi0 : i₀ = ⟨2 + k₀.val, by omega⟩ := by ext; dsimp [k₀]; omega
          rw [hi0]; exact (hb2 k₀ i₁).symm
      rw [← (LinearEquiv.ofBijective phi ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi K]
      decide
    rw [hker4] at hrn
    omega

/-! ### Shared Transpose-Kernel Characterizations for `hankel` and `kernelMatrix` -/

lemma mem_ker_hankel_transpose_iff {K : Type*} [Field K]
    (e : Entry K) (h : Fin 2 → K) :
    h ∈ LinearMap.ker (hankel e).transpose.mulVecLin ↔
      ∀ j₁ : Fin 3, ∀ j₂ : Fin 5,
        e ⟨j₁.val + 1, by omega⟩ j₂ * h 0 + e ⟨j₁.val + 2, by omega⟩ j₂ * h 1 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hh j₁ j₂
    have hv := congrFun hh (j₁, j₂)
    dsimp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, hankel] at hv
    rw [Fin.sum_univ_two] at hv
    simpa using hv
  · intro hh
    funext ⟨j₁, j₂⟩
    dsimp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, hankel]
    rw [Fin.sum_univ_two]
    exact hh j₁ j₂

lemma mem_ker_kernelMatrix_transpose_iff {K : Type*} [Field K]
    (u : K) (e : Entry K) (w : Fin 4 → K) :
    w ∈ LinearMap.ker (kernelMatrix u e).transpose.mulVecLin ↔
      (e 1 0 * w 0 + e 2 0 * w 1 - w 3 = 0 ∧
       e 2 0 * w 0 + e 3 0 * w 1 + (1 / 2 : K) * w 2 = 0 ∧
       e 3 0 * w 0 + e 4 0 * w 1 = 0 ∧
       e 1 0 * w 2 + e 2 0 * w 3 - 12 * u * w 1 = 0 ∧
       e 2 0 * w 2 + e 3 0 * w 3 + 6 * u * w 0 = 0 ∧
       e 3 0 * w 2 + e 4 0 * w 3 = 0) ∧
      (∀ j₁ : Fin 3, ∀ j₂ : Fin 4,
        e ⟨j₁.val + 1, by omega⟩ j₂.succ * w 0 +
          e ⟨j₁.val + 2, by omega⟩ j₂.succ * w 1 = 0) ∧
      (∀ j₁ : Fin 3, ∀ j₂ : Fin 4,
        e ⟨j₁.val + 1, by omega⟩ j₂.succ * w 2 +
          e ⟨j₁.val + 2, by omega⟩ j₂.succ * w 3 = 0) := by
  rw [LinearMap.mem_ker]
  have hcol : ∀ j : BlockCol,
      (kernelMatrix u e).transpose.mulVecLin w j =
        kernelMatrix u e 0 j * w 0 + kernelMatrix u e 1 j * w 1 +
        kernelMatrix u e 2 j * w 2 + kernelMatrix u e 3 j * w 3 := by
    intro j
    dsimp [Matrix.mulVecLin, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_four]
  constructor
  · intro hw
    have hbase : ∀ k : Fin 6, (kernelMatrix u e).transpose.mulVecLin w (.inl k) = 0 :=
      fun k => congrFun hw (.inl k)
    have hm1 : ∀ k : MixedCol, (kernelMatrix u e).transpose.mulVecLin w (.inr (.inl k)) = 0 :=
      fun k => congrFun hw (.inr (.inl k))
    have hm2 : ∀ k : MixedCol, (kernelMatrix u e).transpose.mulVecLin w (.inr (.inr k)) = 0 :=
      fun k => congrFun hw (.inr (.inr k))
    have b0 := hbase 0; have b1 := hbase 1; have b2 := hbase 2
    have b3 := hbase 3; have b4 := hbase 4; have b5 := hbase 5
    rw [hcol] at b0 b1 b2 b3 b4 b5
    dsimp [kernelMatrix, kernelBase] at b0 b1 b2 b3 b4 b5
    refine ⟨⟨by linear_combination b0, by linear_combination b1, by linear_combination -b2,
      by linear_combination b3, by linear_combination -b4, by linear_combination -b5⟩,
      fun j₁ j₂ => ?_, fun j₁ j₂ => ?_⟩
    · have h := hm1 (j₁, j₂)
      rw [hcol] at h
      dsimp [kernelMatrix, mixCol, hankel] at h
      linear_combination h
    · have h := hm2 (j₁, j₂)
      rw [hcol] at h
      dsimp [kernelMatrix, mixCol, hankel] at h
      linear_combination h
  · rintro ⟨⟨c0, c1, c2, c3, c4, c5⟩, hm1, hm2⟩
    funext j
    rw [hcol]
    rcases j with k | (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩)
    · fin_cases k <;> dsimp [kernelMatrix, kernelBase]
      · linear_combination c0
      · linear_combination c1
      · linear_combination -c2
      · linear_combination c3
      · linear_combination -c4
      · linear_combination -c5
    · dsimp [kernelMatrix, mixCol, hankel]
      linear_combination hm1 j₁ j₂
    · dsimp [kernelMatrix, mixCol, hankel]
      linear_combination hm2 j₁ j₂

/-! ### Base Block 2: `Diag0` (`3 + (hankel e).rank`) -/

private lemma fin6_cases (r : Fin 6) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  fin_cases r <;> decide

private lemma fin16_cases (r : Fin 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  fin_cases r <;> decide

private inductive CoeffCode : Type
  | z0 | c1 | cm1 | c2 | cm2
  | u3 | um3 | u6 | um6 | u18 | um18
  | uu9 | uum9 | uu18 | uum18 | uu54 | uum54 | uu216 | uum216
  deriving DecidableEq, Repr

private def codeToQuadZ : CoeffCode → QuadZ
  | .z0 => (0, 0, 0) | .c1 => (1, 0, 0) | .cm1 => (-1, 0, 0)
  | .c2 => (2, 0, 0) | .cm2 => (-2, 0, 0)
  | .u3 => (0, 3, 0) | .um3 => (0, -3, 0)
  | .u6 => (0, 6, 0) | .um6 => (0, -6, 0)
  | .u18 => (0, 18, 0) | .um18 => (0, -18, 0)
  | .uu9 => (0, 0, 9) | .uum9 => (0, 0, -9)
  | .uu18 => (0, 0, 18) | .uum18 => (0, 0, -18)
  | .uu54 => (0, 0, 54) | .uum54 => (0, 0, -54)
  | .uu216 => (0, 0, 216) | .uum216 => (0, 0, -216)

private def evalCode {K : Type*} [Field K] (u : K) : CoeffCode → K
  | .z0 => 0 | .c1 => 1 | .cm1 => -1 | .c2 => 2 | .cm2 => -2
  | .u3 => 3 * u | .um3 => -3 * u | .u6 => 6 * u | .um6 => -6 * u
  | .u18 => 18 * u | .um18 => -18 * u
  | .uu9 => 9 * u ^ 2 | .uum9 => -9 * u ^ 2
  | .uu18 => 18 * u ^ 2 | .uum18 => -18 * u ^ 2
  | .uu54 => 54 * u ^ 2 | .uum54 => -54 * u ^ 2
  | .uu216 => 216 * u ^ 2 | .uum216 => -216 * u ^ 2

private lemma evalQuadZ_codeToQuadZ {K : Type*} [Field K] (u : K) (cc : CoeffCode) :
    evalQuadZ u (codeToQuadZ cc) = evalCode u cc := by
  cases cc <;> (dsimp [codeToQuadZ, evalCode, evalQuadZ]; push_cast; ring)

private def diagMask6 : Fin 6 → Mask8 :=
  ![ofHexMask8 0x30, ofHexMask8 0x74, ofHexMask8 0x78,
    ofHexMask8 0xb4, ofHexMask8 0xb8, ofHexMask8 0xfc]

private lemma delta8_neg2_zero_mem_diagMask6 (m₀ : Mask8)
    (h : delta8 m₀ = (-2, 0)) : ∃ r : Fin 6, m₀ = diagMask6 r := by
  rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 h; decide

private lemma fastDiagZ_outside_zero (m₀ : Mask8)
    (hout : ∀ r : Fin 6, m₀ ≠ diagMask6 r) (c : Fin 6) (a : Place) :
    fastDiagZ c a m₀ = zeroZ := by
  by_contra hne
  have hne' : genOpZ (subLoc 0 (diagPair6 c).1)
      (genOpZ (subLoc 0 (diagPair6 c).2) (localVecZ a)) m₀ ≠ zeroZ := by
    rwa [localVecZ_eq_fast]
  have hd := genOpZ2_delta (subLoc 0 (diagPair6 c).1) (subLoc 0 (diagPair6 c).2) a m₀ hne'
  have hc : ∀ c' : Fin 6,
      ((if (subLoc 0 (diagPair6 c').1).val % 4 < 2 then (-1 : ℤ) else 0) +
      (if (subLoc 0 (diagPair6 c').2).val % 4 < 2 then -1 else 0),
      (if (subLoc 0 (diagPair6 c').1).val % 4 < 2 then (0 : ℤ) else -1) +
      (if (subLoc 0 (diagPair6 c').2).val % 4 < 2 then 0 else -1)) = (-2, 0) := by
    decide
  rw [hc c] at hd
  rcases delta8_neg2_zero_mem_diagMask6 m₀ hd with ⟨r, hr⟩
  exact hout r hr

private lemma quarticCMTable_col5 {K : Type*} [Field K] (e : Entry K) :
    quarticCMTable e 0 5 = 1 ∧ quarticCMTable e 1 5 = 0 ∧ quarticCMTable e 2 5 = 0 ∧
    quarticCMTable e 3 5 = 0 ∧ quarticCMTable e 4 5 = 0 ∧ quarticCMTable e 5 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [quarticCMTable]

private lemma quarticCMTable_col_fin5 {K : Type*} [Field K] [CharZero K]
    (e : Entry K) (j₂ : Fin 5) :
    let b : Place := ⟨j₂.val, by omega⟩
    let invf : K := 1 / (j₂.val.factorial : K)
    quarticCMTable e 0 b = e 0 j₂ * invf ∧
    quarticCMTable e 1 b = e 1 j₂ * invf ∧
    quarticCMTable e 2 b = e 2 j₂ * invf / 2 ∧
    quarticCMTable e 3 b = e 3 j₂ * invf / 6 ∧
    quarticCMTable e 4 b = e 4 j₂ * invf / 24 ∧
    (j₂ = 0 → quarticCMTable e 5 b = 1) ∧
    (j₂ ≠ 0 → quarticCMTable e 5 b = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [quarticCMTable, Nat.factorial]; rw [ite_eq_left j₂.isLt]; push_cast; ring
  · dsimp [quarticCMTable, Nat.factorial]; rw [ite_eq_left j₂.isLt]; push_cast; ring
  · dsimp [quarticCMTable, Nat.factorial]; rw [ite_eq_left j₂.isLt]; ring
  · dsimp [quarticCMTable, Nat.factorial]; rw [ite_eq_left j₂.isLt]; ring
  · dsimp [quarticCMTable, Nat.factorial]; rw [ite_eq_left j₂.isLt]; ring
  · intro hj0; subst hj0; rfl
  · intro hj0; dsimp [quarticCMTable]
    have hb0 : (⟨j₂.val, by omega⟩ : Place) ≠ 0 :=
      fun h => hj0 (Fin.ext (by simpa using congrArg (fun p : Place => p.val) h))
    exact ite_eq_right hb0

private def diagCodeTable (c a r : ℕ) : CoeffCode :=
  match c with
  | 0 => match a with
    | 2 => match r with
      | 0 => .u6
      | _ => .z0
    | 3 => match r with
      | 1 => .uu54
      | 4 => .u18
      | _ => .z0
    | 4 => match r with
      | 5 => .uum216
      | _ => .z0
    | _ => .z0
  | 1 => match a with
    | 5 => match r with
      | 1 => .uu9
      | 4 => .um3
      | _ => .z0
    | _ => .z0
  | 2 => match a with
    | 1 => match r with
      | 0 => .u3
      | _ => .z0
    | 2 => match r with
      | 1 => .uu18
      | 4 => .u6
      | _ => .z0
    | 3 => match r with
      | 5 => .uum54
      | _ => .z0
    | 5 => match r with
      | 2 => .uum9
      | 3 => .uum9
      | _ => .z0
    | _ => .z0
  | 3 => match a with
    | 1 => match r with
      | 0 => .cm1
      | _ => .z0
    | 2 => match r with
      | 1 => .um6
      | 4 => .cm2
      | _ => .z0
    | 3 => match r with
      | 5 => .u18
      | _ => .z0
    | 5 => match r with
      | 2 => .um3
      | 3 => .um3
      | _ => .z0
    | _ => .z0
  | 4 => match a with
    | 5 => match r with
      | 1 => .uum9
      | 4 => .u3
      | _ => .z0
    | _ => .z0
  | 5 => match a with
    | 0 => match r with
      | 0 => .c1
      | _ => .z0
    | 1 => match r with
      | 1 => .u3
      | 4 => .c1
      | _ => .z0
    | 2 => match r with
      | 5 => .um6
      | _ => .z0
    | _ => .z0
  | _ => .z0

private lemma fastDiagZ_diagMask6_eq (c : Fin 6) (a : Place) (r : Fin 6) :
    fastDiagZ c a (diagMask6 r) = codeToQuadZ (diagCodeTable c.val a.val r.val) := by
  revert c a r; decide

private def diagRowVal {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 6 → K) (b : Place) (r : Fin 6) : K :=
  ∑ c : Fin 6, x c * ∑ a : Place, quarticCMTable e a b * evalQuadZ u (fastDiagZ c a (diagMask6 r))

private def diagFwd {K : Type*} [Field K] (u : K) (y₀ : K) (h : Fin 2 → K) : Fin 6 → K :=
  ![h 1, y₀, (1 / 2 : K) * h 0, (-3 * u / 2) * h 0, y₀, 0]

private lemma sum_fin6_nat_expand {K : Type*} [AddCommMonoid K] (f : Fin 6 → K)
    (g : ℕ → K) (hfg : ∀ i : Fin 6, f i = g i.val) :
    (∑ i : Fin 6, f i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_six, hfg 0, hfg 1, hfg 2, hfg 3, hfg 4, hfg 5]
  rfl

private lemma diagRowVal_code_eq {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 6 → K) (b : Place) (r : Fin 6) :
    diagRowVal u e x b r =
      ∑ c : Fin 6, x c *
        (quarticCMTable e 0 b * evalCode u (diagCodeTable c.val 0 r.val) +
         quarticCMTable e 1 b * evalCode u (diagCodeTable c.val 1 r.val) +
         quarticCMTable e 2 b * evalCode u (diagCodeTable c.val 2 r.val) +
         quarticCMTable e 3 b * evalCode u (diagCodeTable c.val 3 r.val) +
         quarticCMTable e 4 b * evalCode u (diagCodeTable c.val 4 r.val) +
         quarticCMTable e 5 b * evalCode u (diagCodeTable c.val 5 r.val)) := by
  dsimp [diagRowVal]
  refine Finset.sum_congr rfl fun c _ => congrArg (x c * ·) ?_
  exact sum_fin6_nat_expand _ (fun n =>
    quarticCMTable e (Fin.ofNat 6 n) b * evalCode u (diagCodeTable c.val n r.val))
    (fun a => by
      have ha : Fin.ofNat 6 a.val = a := by fin_cases a <;> rfl
      rw [ha, fastDiagZ_diagMask6_eq, evalQuadZ_codeToQuadZ])

private lemma fin6_val_0 : (0 : Fin 6).val = 0 := rfl
private lemma fin6_val_1 : (1 : Fin 6).val = 1 := rfl
private lemma fin6_val_2 : (2 : Fin 6).val = 2 := rfl
private lemma fin6_val_3 : (3 : Fin 6).val = 3 := rfl
private lemma fin6_val_4 : (4 : Fin 6).val = 4 := rfl
private lemma fin6_val_5 : (5 : Fin 6).val = 5 := rfl

private lemma diagRowVal_formula {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 6 → K) (b : Place) :
    diagRowVal u e x b 0 = x 0 * quarticCMTable e 2 b * (6 * u) + x 2 * quarticCMTable e 1 b * (3 * u) + x 3 * quarticCMTable e 1 b * (-1) + x 5 * quarticCMTable e 0 b * 1 ∧
    diagRowVal u e x b 1 = x 0 * quarticCMTable e 3 b * (54 * u ^ 2) + x 1 * quarticCMTable e 5 b * (9 * u ^ 2) + x 2 * quarticCMTable e 2 b * (18 * u ^ 2) + x 3 * quarticCMTable e 2 b * (-6 * u) + x 4 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 5 * quarticCMTable e 1 b * (3 * u) ∧
    diagRowVal u e x b 2 = x 2 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 3 * quarticCMTable e 5 b * (-3 * u) ∧
    diagRowVal u e x b 3 = x 2 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 3 * quarticCMTable e 5 b * (-3 * u) ∧
    diagRowVal u e x b 4 = x 0 * quarticCMTable e 3 b * (18 * u) + x 1 * quarticCMTable e 5 b * (-3 * u) + x 2 * quarticCMTable e 2 b * (6 * u) + x 3 * quarticCMTable e 2 b * (-2) + x 4 * quarticCMTable e 5 b * (3 * u) + x 5 * quarticCMTable e 1 b * 1 ∧
    diagRowVal u e x b 5 = x 0 * quarticCMTable e 4 b * (-216 * u ^ 2) + x 2 * quarticCMTable e 3 b * (-54 * u ^ 2) + x 3 * quarticCMTable e 3 b * (18 * u) + x 5 * quarticCMTable e 2 b * (-6 * u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring
  · rw [diagRowVal_code_eq, Fin.sum_univ_six]
    simp only [fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5,
      diagCodeTable, evalCode]
    ring

private lemma diagRowVal_expand {K : Type*} [Field K] [CharZero K]
    (u : K) (e : Entry K) (x : Fin 6 → K) :
    diagRowVal u e x 5 0 = x 5 ∧
    diagRowVal u e x 0 2 = -3 * u * (3 * u * x 2 + x 3) ∧
    diagRowVal u e x 0 1 - 3 * u * diagRowVal u e x 0 4 =
      18 * u ^ 2 * (x 1 - x 4) := by
  rcases quarticCMTable_col5 e with ⟨q50, q51, q52, _, _, _⟩
  rcases quarticCMTable_col_fin5 e 0 with ⟨_, _, _, _, _, hq05, _⟩
  have q05 := hq05 rfl
  have hb0 : (⟨(0 : Fin 5).val, by omega⟩ : Place) = 0 := rfl
  rw [hb0] at q05
  rcases diagRowVal_formula u e x 5 with ⟨d5_0, _, _, _, _, _⟩
  rcases diagRowVal_formula u e x 0 with ⟨_, d0_1, d0_2, _, d0_4, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [d5_0, q50, q51, q52]; ring
  · rw [d0_2, q05]; ring
  · rw [d0_1, d0_4, q05]; ring

private lemma diagRowVal_diagFwd {K : Type*} [Field K] [CharZero K]
    (u : K) (e : Entry K) (y₀ : K) (h : Fin 2 → K) :
    (∀ r : Fin 6, diagRowVal u e (diagFwd u y₀ h) 5 r = 0) ∧
    (∀ j₂ : Fin 5,
      let b : Place := ⟨j₂.val, by omega⟩
      let invf : K := 1 / (j₂.val.factorial : K)
      diagRowVal u e (diagFwd u y₀ h) b 0 =
        3 * u * invf * (e 1 j₂ * h 0 + e 2 j₂ * h 1) ∧
      diagRowVal u e (diagFwd u y₀ h) b 1 =
        9 * u ^ 2 * invf * (e 2 j₂ * h 0 + e 3 j₂ * h 1) ∧
      diagRowVal u e (diagFwd u y₀ h) b 2 = 0 ∧
      diagRowVal u e (diagFwd u y₀ h) b 3 = 0 ∧
      diagRowVal u e (diagFwd u y₀ h) b 4 =
        3 * u * invf * (e 2 j₂ * h 0 + e 3 j₂ * h 1) ∧
      diagRowVal u e (diagFwd u y₀ h) b 5 =
        (-9 * u ^ 2) * invf * (e 3 j₂ * h 0 + e 4 j₂ * h 1)) := by
  rcases quarticCMTable_col5 e with ⟨q50, q51, q52, q53, q54, q55⟩
  constructor
  · rcases diagRowVal_formula u e (diagFwd u y₀ h) 5 with ⟨f0, f1, f2, f3, f4, f5⟩
    intro r
    rcases fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0, q50, q51, q52]; dsimp [diagFwd]; ring
    · rw [f1, q51, q52, q53, q55]; dsimp [diagFwd]; ring
    · rw [f2, q55]; dsimp [diagFwd]; ring
    · rw [f3, q55]; dsimp [diagFwd]; ring
    · rw [f4, q51, q52, q53, q55]; dsimp [diagFwd]; ring
    · rw [f5, q52, q53, q54]; dsimp [diagFwd]; ring
  · intro j₂
    rcases quarticCMTable_col_fin5 e j₂ with ⟨q0, q1, q2, q3, q4, _, _⟩
    rcases diagRowVal_formula u e (diagFwd u y₀ h) ⟨j₂.val, by omega⟩ with ⟨f0, f1, f2, f3, f4, f5⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f0, q0, q1, q2]; dsimp [diagFwd]; ring
    · rw [f1, q1, q2, q3]; dsimp [diagFwd]; ring
    · rw [f2]; dsimp [diagFwd]; ring
    · rw [f3]; dsimp [diagFwd]; ring
    · rw [f4, q1, q2, q3]; dsimp [diagFwd]; ring
    · rw [f5, q2, q3, q4]; dsimp [diagFwd]; ring

lemma finrank_diag0 {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    Module.finrank K (Submodule.span K (Set.range (diagCol u v e 0))) =
      3 + (hankel e).rank := by
  have hrn := finrank_span_range_add_finrank_ker (K := K) (diagCol u v e 0)
  have hcard : Fintype.card (Fin 6) = 6 := by decide
  rw [hcard] at hrn
  have hhrn := finrank_matrix_add_finrank_ker_transpose (hankel e)
  have hcard2 : Fintype.card (Fin 2) = 2 := by decide
  rw [hcard2] at hhrn
  let G : Fin 6 → Place → Mask8 → K := fun c b m₀ =>
    ∑ a : Place, quarticCMTable e a b * evalQuadZ u (fastDiagZ c a m₀)
  have hF : ∀ c m₀ m₁, diagCol u v e 0 c (m₀, m₁) =
      ∑ b : Place, G c b m₀ * evalQuadZ v (fastLocalVecZ b m₁) := by
    intro c m₀ m₁
    dsimp [diagCol, G, fastDiagZ]
    simp_rw [localVecZ_eq_fast, Finset.sum_mul]
    exact Finset.sum_comm
  have hker_iff : ∀ x : Fin 6 → K,
      x ∈ LinearMap.ker (linCombMap (K := K) (diagCol u v e 0)) ↔
        ∀ b : Place, ∀ r : Fin 6, diagRowVal u e x b r = 0 := by
    intro x
    rw [place1_decouple_iff hv G (diagCol u v e 0) hF x]
    constructor
    · exact fun hall b r => hall b (diagMask6 r)
    · intro h6 b m₀
      by_cases hmem : ∃ r : Fin 6, m₀ = diagMask6 r
      · rcases hmem with ⟨r, rfl⟩; exact h6 b r
      · have hout : ∀ r : Fin 6, m₀ ≠ diagMask6 r := fun r hr => hmem ⟨r, hr⟩
        refine Finset.sum_eq_zero fun c _ => ?_
        have hG0 : G c b m₀ = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [fastDiagZ_outside_zero m₀ hout c a, evalQuadZ_zero, mul_zero]
        rw [hG0, mul_zero]
  have h_mem : ∀ (y₀ : K) (h : Fin 2 → K),
      h ∈ LinearMap.ker (hankel e).transpose.mulVecLin →
      diagFwd u y₀ h ∈ LinearMap.ker (linCombMap (K := K) (diagCol u v e 0)) := by
    intro y₀ h hh
    rw [hker_iff]
    have hht := (mem_ker_hankel_transpose_iff e h).mp hh
    rcases diagRowVal_diagFwd u e y₀ h with ⟨h5, h04⟩
    intro b r
    by_cases hb : b.val < 5
    · let j₂ : Fin 5 := ⟨b.val, hb⟩
      have hb_eq : b = ⟨j₂.val, by omega⟩ := Fin.ext rfl
      rw [hb_eq]
      rcases h04 j₂ with ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩
      have eq0 : e 1 j₂ * h 0 + e 2 j₂ * h 1 = 0 := hht 0 j₂
      have eq1 : e 2 j₂ * h 0 + e 3 j₂ * h 1 = 0 := hht 1 j₂
      have eq2 : e 3 j₂ * h 0 + e 4 j₂ * h 1 = 0 := hht 2 j₂
      rcases fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hr0, eq0, mul_zero]
      · rw [hr1, eq1, mul_zero]
      · exact hr2
      · exact hr3
      · rw [hr4, eq1, mul_zero]
      · rw [hr5, eq2, mul_zero]
    · have hb5 : b = 5 := by fin_cases b <;> first | contradiction | rfl
      subst hb5; exact h5 r
  let phi : (K × LinearMap.ker (hankel e).transpose.mulVecLin) →ₗ[K]
      LinearMap.ker (linCombMap (K := K) (diagCol u v e 0)) :=
    { toFun := fun p => ⟨diagFwd u p.1 p.2.1, h_mem p.1 p.2.1 p.2.2⟩
      map_add' := fun p₁ p₂ => by
        rcases p₁ with ⟨y₁, ⟨h₁, _⟩⟩
        rcases p₂ with ⟨y₂, ⟨h₂, _⟩⟩
        apply Subtype.ext; funext c
        rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
          { dsimp [diagFwd]; try ring }
      map_smul' := fun r p => by
        rcases p with ⟨y₀, ⟨h, _⟩⟩
        apply Subtype.ext; funext c
        rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
          { dsimp [diagFwd]; try ring } }
  have hinj : Function.Injective phi := by
    rintro ⟨y₁, ⟨h₁, hh₁⟩⟩ ⟨y₂, ⟨h₂, hh₂⟩⟩ hEq
    have hv : diagFwd u y₁ h₁ = diagFwd u y₂ h₂ := congrArg Subtype.val hEq
    have hy : y₁ = y₂ := congrFun hv 1
    have hh1 : h₁ 1 = h₂ 1 := congrFun hv 0
    have hh0_half : (1 / 2 : K) * h₁ 0 = (1 / 2 : K) * h₂ 0 := congrFun hv 2
    have hh0 : h₁ 0 = h₂ 0 := by
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp at hh0_half
      exact hh0_half
    refine Prod.ext hy (Subtype.ext ?_)
    funext i; fin_cases i
    · exact hh0
    · exact hh1
  have hsurj : Function.Surjective phi := by
    rintro ⟨x, hx⟩
    have hall := (hker_iff x).mp hx
    rcases diagRowVal_expand u e x with ⟨e50, e02, e14⟩
    have hx5 : x 5 = 0 := by rw [← e50]; exact hall 5 0
    have hx3 : x 3 = -3 * u * x 2 := by
      have h0 := hall 0 2
      rw [e02] at h0
      have h3u : (-3 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
      have hs := (mul_eq_zero.mp h0).resolve_left h3u
      linear_combination hs
    have hx4 : x 4 = x 1 := by
      have h0 : diagRowVal u e x 0 1 - 3 * u * diagRowVal u e x 0 4 = 0 := by
        rw [hall 0 1, hall 0 4]; ring
      rw [e14] at h0
      have h18 : (18 : K) * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
      have hs := (mul_eq_zero.mp h0).resolve_left h18
      linear_combination -hs
    let h : Fin 2 → K := ![2 * x 2, x 0]
    have hx_eq : x = diagFwd u (x 1) h := by
      funext c
      rcases fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · dsimp [diagFwd, h]; field_simp
      · dsimp [diagFwd, h]; rw [hx3]; field_simp
      · exact hx4
      · exact hx5
    have hh : h ∈ LinearMap.ker (hankel e).transpose.mulVecLin := by
      rw [mem_ker_hankel_transpose_iff]
      intro j₁ j₂
      rcases (diagRowVal_diagFwd u e (x 1) h).2 j₂ with ⟨hr0, hr1, _, _, _, hr5⟩
      have hinvf : (1 / (j₂.val.factorial : K)) ≠ 0 :=
        one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have h3u : (3 : K) * u * (1 / (j₂.val.factorial : K)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hu) hinvf
      have hm9u : (-9 : K) * u ^ 2 * (1 / (j₂.val.factorial : K)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) hinvf
      fin_cases j₁
      · have hval := hall ⟨j₂.val, by omega⟩ 0
        rw [hx_eq, hr0] at hval
        exact (mul_eq_zero.mp hval).resolve_left h3u
      · have hval1 := hall ⟨j₂.val, by omega⟩ 1
        rw [hx_eq, hr1] at hval1
        have h9u : (9 : K) * u ^ 2 * (1 / (j₂.val.factorial : K)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) hinvf
        exact (mul_eq_zero.mp hval1).resolve_left h9u
      · have hval := hall ⟨j₂.val, by omega⟩ 5
        rw [hx_eq, hr5] at hval
        exact (mul_eq_zero.mp hval).resolve_left hm9u
    refine ⟨(x 1, ⟨h, hh⟩), Subtype.ext hx_eq.symm⟩
  have hker_dim : Module.finrank K (LinearMap.ker (linCombMap (K := K) (diagCol u v e 0))) =
      1 + Module.finrank K (LinearMap.ker (hankel e).transpose.mulVecLin) := by
    rw [← (LinearEquiv.ofBijective phi ⟨hinj, hsurj⟩).finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  omega

/-! ### Base Block 3: `Cross01` (`6 + 2 * (hankel e).rank + (kernelMatrix u e).rank`) -/

private def crossMask16 : Fin 16 → Mask8 :=
  ![ofHexMask8 0x50, ofHexMask8 0x60, ofHexMask8 0x71, ofHexMask8 0x72,
    ofHexMask8 0x90, ofHexMask8 0xa0, ofHexMask8 0xb1, ofHexMask8 0xb2,
    ofHexMask8 0xd4, ofHexMask8 0xd8, ofHexMask8 0xe4, ofHexMask8 0xe8,
    ofHexMask8 0xf5, ofHexMask8 0xf6, ofHexMask8 0xf9, ofHexMask8 0xfa]

private lemma delta8_neg1_neg1_mem_crossMask16 (m₀ : Mask8)
    (h : delta8 m₀ = (-1, -1)) : ∃ r : Fin 16, m₀ = crossMask16 r := by
  rcases m₀ with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7 h; decide

private lemma fastCrossZ_outside_zero (m₀ : Mask8)
    (hout : ∀ r : Fin 16, m₀ ≠ crossMask16 r) (c : Fin 16) (a : Place) :
    fastCrossZ c a m₀ = zeroZ := by
  by_contra hne
  have hne' : genOpZ (crossPair16 c).1 (genOpZ (crossPair16 c).2 (localVecZ a)) m₀ ≠ zeroZ := by
    rwa [localVecZ_eq_fast]
  have hd := genOpZ2_delta (crossPair16 c).1 (crossPair16 c).2 a m₀ hne'
  have hc : ∀ c' : Fin 16,
      ((if (crossPair16 c').1.val % 4 < 2 then (-1 : ℤ) else 0) +
      (if (crossPair16 c').2.val % 4 < 2 then -1 else 0),
      (if (crossPair16 c').1.val % 4 < 2 then (0 : ℤ) else -1) +
      (if (crossPair16 c').2.val % 4 < 2 then 0 else -1)) = (-1, -1) := by
    decide
  rw [hc c] at hd
  rcases delta8_neg1_neg1_mem_crossMask16 m₀ hd with ⟨r, hr⟩
  exact hout r hr

private def crossRowVal {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) (r : Fin 16) : K :=
  ∑ c : Fin 16, x c * ∑ a : Place, quarticCMTable e a b * evalQuadZ u (fastCrossZ c a (crossMask16 r))

private def crossFwd {K : Type*} [Field K] (u : K)
    (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K) : Fin 16 → K :=
  let p₀ := (1 / 2 : K) * h₁ 0 + w 0
  let p₃ := (1 / 2 : K) * h₁ 0 - w 0
  let q₀ := (1 / 2 : K) * h₁ 1 + w 1
  let q₃ := (1 / 2 : K) * h₁ 1 - w 1
  let p₁ := (1 / 2 : K) * (w 2 + h₂ 0)
  let p₂ := (1 / 2 : K) * (w 2 - h₂ 0)
  let q₁ := (1 / 2 : K) * (w 3 + h₂ 1)
  let q₂ := (1 / 2 : K) * (w 3 - h₂ 1)
  let s₁ := -w 0
  let t₁ := -(1 / 2 : K) * w 2
  ![(1 / (3 * u)) * q₀, (1 / (3 * u)) * q₂, p₀ + s₁ + z 0,
    (1 / (3 * u)) * (p₂ + t₁) - z 1, (1 / (3 * u)) * q₁, q₃,
    p₁ + 3 * u * z 1, p₃ + z 0, s₁ + z 0, z 1, t₁ - 3 * u * z 1, z 0,
    0, 0, 0, 0]

private def crossInvZ {K : Type*} (x : Fin 16 → K) : Fin 2 → K :=
  ![x 11, x 9]

private def crossInvH₁ {K : Type*} [Field K] (u : K) (x : Fin 16 → K) : Fin 2 → K :=
  ![(x 2 - x 8) + (x 7 - x 11), 3 * u * x 0 + x 5]

private def crossInvH₂ {K : Type*} [Field K] (u : K) (x : Fin 16 → K) : Fin 2 → K :=
  ![(x 6 - 3 * u * x 9) - (3 * u * x 3 - x 10), 3 * u * x 4 - 3 * u * x 1]

private def crossInvW {K : Type*} [Field K] (u : K) (x : Fin 16 → K) : Fin 4 → K :=
  ![(1 / 2 : K) * ((x 2 - x 8) - (x 7 - x 11)),
    (1 / 2 : K) * (3 * u * x 0 - x 5),
    (x 6 - 3 * u * x 9) + (3 * u * x 3 - x 10),
    3 * u * x 4 + 3 * u * x 1]

private lemma crossInv_crossFwd {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K) :
    crossInvZ (crossFwd u z h₁ h₂ w) = z ∧
    crossInvH₁ u (crossFwd u z h₁ h₂ w) = h₁ ∧
    crossInvH₂ u (crossFwd u z h₁ h₂ w) = h₂ ∧
    crossInvW u (crossFwd u z h₁ h₂ w) = w := by
  have h3u : (3 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> (dsimp [crossInvH₁, crossFwd]; field_simp; ring)
  · funext i; fin_cases i <;> (dsimp [crossInvH₂, crossFwd]; field_simp; ring)
  · funext i; fin_cases i <;> (dsimp [crossInvW, crossFwd]; field_simp; ring)

private lemma sum_fin16_expand {K : Type*} [AddCommMonoid K] (f : Fin 16 → K) :
    (∑ c : Fin 16, f c) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [Fin.sum_univ_add (a := 8) (b := 8), Fin.sum_univ_eight, Fin.sum_univ_eight]
  change (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) +
    (f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15) = _
  abel

private def crossCodeTable (c a r : ℕ) : CoeffCode :=
  match c with
  | 0 => match a with
    | 2 => match r with
      | 0 => .uu18
      | _ => .z0
    | 3 => match r with
      | 3 => .uum54
      | 9 => .uu54
      | _ => .z0
    | 4 => match r with
      | 15 => .uu216
      | _ => .z0
    | 5 => match r with
      | 1 => .uum9
      | 4 => .uum9
      | _ => .z0
    | _ => .z0
  | 1 => match a with
    | 2 => match r with
      | 4 => .u6
      | _ => .z0
    | 3 => match r with
      | 7 => .um18
      | 8 => .uum54
      | _ => .z0
    | 4 => match r with
      | 13 => .uum216
      | _ => .z0
    | 5 => match r with
      | 0 => .uum9
      | 5 => .u3
      | _ => .z0
    | _ => .z0
  | 2 => match a with
    | 1 => match r with
      | 0 => .u3
      | _ => .z0
    | 2 => match r with
      | 3 => .um6
      | 9 => .u6
      | _ => .z0
    | 3 => match r with
      | 15 => .u18
      | _ => .z0
    | 5 => match r with
      | 8 => .uum9
      | 11 => .u3
      | _ => .z0
    | _ => .z0
  | 3 => match a with
    | 1 => match r with
      | 4 => .u3
      | _ => .z0
    | 2 => match r with
      | 7 => .um6
      | 8 => .uum18
      | _ => .z0
    | 3 => match r with
      | 13 => .uum54
      | _ => .z0
    | 5 => match r with
      | 9 => .uu9
      | 10 => .uu9
      | _ => .z0
    | _ => .z0
  | 4 => match a with
    | 2 => match r with
      | 1 => .u6
      | _ => .z0
    | 3 => match r with
      | 2 => .uu54
      | 11 => .u18
      | _ => .z0
    | 4 => match r with
      | 14 => .uum216
      | _ => .z0
    | 5 => match r with
      | 0 => .uum9
      | 5 => .u3
      | _ => .z0
    | _ => .z0
  | 5 => match a with
    | 2 => match r with
      | 5 => .c2
      | _ => .z0
    | 3 => match r with
      | 6 => .u18
      | 10 => .um18
      | _ => .z0
    | 4 => match r with
      | 12 => .uu216
      | _ => .z0
    | 5 => match r with
      | 1 => .u3
      | 4 => .u3
      | _ => .z0
    | _ => .z0
  | 6 => match a with
    | 1 => match r with
      | 1 => .c1
      | _ => .z0
    | 2 => match r with
      | 2 => .u6
      | 11 => .c2
      | _ => .z0
    | 3 => match r with
      | 14 => .um18
      | _ => .z0
    | 5 => match r with
      | 9 => .u3
      | 10 => .u3
      | _ => .z0
    | _ => .z0
  | 7 => match a with
    | 1 => match r with
      | 5 => .c1
      | _ => .z0
    | 2 => match r with
      | 6 => .u6
      | 10 => .um6
      | _ => .z0
    | 3 => match r with
      | 12 => .uu54
      | _ => .z0
    | 5 => match r with
      | 8 => .uu9
      | 11 => .um3
      | _ => .z0
    | _ => .z0
  | 8 => match a with
    | 1 => match r with
      | 0 => .um3
      | _ => .z0
    | 2 => match r with
      | 3 => .u6
      | 9 => .um6
      | _ => .z0
    | 3 => match r with
      | 15 => .um18
      | _ => .z0
    | 5 => match r with
      | 2 => .uum9
      | 7 => .u3
      | _ => .z0
    | _ => .z0
  | 9 => match a with
    | 1 => match r with
      | 1 => .um3
      | _ => .z0
    | 2 => match r with
      | 2 => .uum18
      | 11 => .um6
      | _ => .z0
    | 3 => match r with
      | 14 => .uu54
      | _ => .z0
    | 5 => match r with
      | 3 => .uu9
      | 6 => .uu9
      | _ => .z0
    | _ => .z0
  | 10 => match a with
    | 1 => match r with
      | 4 => .cm1
      | _ => .z0
    | 2 => match r with
      | 7 => .c2
      | 8 => .u6
      | _ => .z0
    | 3 => match r with
      | 13 => .u18
      | _ => .z0
    | 5 => match r with
      | 3 => .u3
      | 6 => .u3
      | _ => .z0
    | _ => .z0
  | 11 => match a with
    | 1 => match r with
      | 5 => .cm1
      | _ => .z0
    | 2 => match r with
      | 6 => .um6
      | 10 => .u6
      | _ => .z0
    | 3 => match r with
      | 12 => .uum54
      | _ => .z0
    | 5 => match r with
      | 2 => .uu9
      | 7 => .um3
      | _ => .z0
    | _ => .z0
  | 12 => match a with
    | 0 => match r with
      | 0 => .c1
      | _ => .z0
    | 1 => match r with
      | 3 => .cm1
      | 9 => .c1
      | _ => .z0
    | 2 => match r with
      | 15 => .c2
      | _ => .z0
    | 5 => match r with
      | 13 => .u3
      | 14 => .u3
      | _ => .z0
    | _ => .z0
  | 13 => match a with
    | 0 => match r with
      | 4 => .c1
      | _ => .z0
    | 1 => match r with
      | 7 => .cm1
      | 8 => .um3
      | _ => .z0
    | 2 => match r with
      | 13 => .um6
      | _ => .z0
    | 5 => match r with
      | 12 => .uu9
      | 15 => .um3
      | _ => .z0
    | _ => .z0
  | 14 => match a with
    | 0 => match r with
      | 1 => .c1
      | _ => .z0
    | 1 => match r with
      | 2 => .u3
      | 11 => .c1
      | _ => .z0
    | 2 => match r with
      | 14 => .um6
      | _ => .z0
    | 5 => match r with
      | 12 => .uu9
      | 15 => .um3
      | _ => .z0
    | _ => .z0
  | 15 => match a with
    | 0 => match r with
      | 5 => .c1
      | _ => .z0
    | 1 => match r with
      | 6 => .u3
      | 10 => .um3
      | _ => .z0
    | 2 => match r with
      | 12 => .uu18
      | _ => .z0
    | 5 => match r with
      | 13 => .uum9
      | 14 => .uum9
      | _ => .z0
    | _ => .z0
  | _ => .z0

private lemma fastCrossZ_crossMask16_eq (c : Fin 16) (a : Place) (r : Fin 16) :
    fastCrossZ c a (crossMask16 r) = codeToQuadZ (crossCodeTable c.val a.val r.val) := by
  revert c a r; decide

private lemma fin16_val_0 : (0 : Fin 16).val = 0 := rfl
private lemma fin16_val_1 : (1 : Fin 16).val = 1 := rfl
private lemma fin16_val_2 : (2 : Fin 16).val = 2 := rfl
private lemma fin16_val_3 : (3 : Fin 16).val = 3 := rfl
private lemma fin16_val_4 : (4 : Fin 16).val = 4 := rfl
private lemma fin16_val_5 : (5 : Fin 16).val = 5 := rfl
private lemma fin16_val_6 : (6 : Fin 16).val = 6 := rfl
private lemma fin16_val_7 : (7 : Fin 16).val = 7 := rfl
private lemma fin16_val_8 : (8 : Fin 16).val = 8 := rfl
private lemma fin16_val_9 : (9 : Fin 16).val = 9 := rfl
private lemma fin16_val_10 : (10 : Fin 16).val = 10 := rfl
private lemma fin16_val_11 : (11 : Fin 16).val = 11 := rfl
private lemma fin16_val_12 : (12 : Fin 16).val = 12 := rfl
private lemma fin16_val_13 : (13 : Fin 16).val = 13 := rfl
private lemma fin16_val_14 : (14 : Fin 16).val = 14 := rfl
private lemma fin16_val_15 : (15 : Fin 16).val = 15 := rfl

private lemma crossRowVal_code_eq {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) (r : Fin 16) :
    crossRowVal u e x b r =
      ∑ c : Fin 16, x c *
        (quarticCMTable e 0 b * evalCode u (crossCodeTable c.val 0 r.val) +
         quarticCMTable e 1 b * evalCode u (crossCodeTable c.val 1 r.val) +
         quarticCMTable e 2 b * evalCode u (crossCodeTable c.val 2 r.val) +
         quarticCMTable e 3 b * evalCode u (crossCodeTable c.val 3 r.val) +
         quarticCMTable e 4 b * evalCode u (crossCodeTable c.val 4 r.val) +
         quarticCMTable e 5 b * evalCode u (crossCodeTable c.val 5 r.val)) := by
  dsimp [crossRowVal]
  refine Finset.sum_congr rfl fun c _ => congrArg (x c * ·) ?_
  exact sum_fin6_nat_expand _ (fun n =>
    quarticCMTable e (Fin.ofNat 6 n) b * evalCode u (crossCodeTable c.val n r.val))
    (fun a => by
      have ha : Fin.ofNat 6 a.val = a := by fin_cases a <;> rfl
      rw [ha, fastCrossZ_crossMask16_eq, evalQuadZ_codeToQuadZ])

private lemma crossRowVal_formula_0 {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) :
    crossRowVal u e x b 0 = x 0 * quarticCMTable e 2 b * (18 * u ^ 2) + x 1 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 2 * quarticCMTable e 1 b * (3 * u) + x 4 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 8 * quarticCMTable e 1 b * (-3 * u) + x 12 * quarticCMTable e 0 b * 1 ∧
    crossRowVal u e x b 1 = x 0 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 4 * quarticCMTable e 2 b * (6 * u) + x 5 * quarticCMTable e 5 b * (3 * u) + x 6 * quarticCMTable e 1 b * 1 + x 9 * quarticCMTable e 1 b * (-3 * u) + x 14 * quarticCMTable e 0 b * 1 ∧
    crossRowVal u e x b 2 = x 4 * quarticCMTable e 3 b * (54 * u ^ 2) + x 6 * quarticCMTable e 2 b * (6 * u) + x 8 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 9 * quarticCMTable e 2 b * (-18 * u ^ 2) + x 11 * quarticCMTable e 5 b * (9 * u ^ 2) + x 14 * quarticCMTable e 1 b * (3 * u) ∧
    crossRowVal u e x b 3 = x 0 * quarticCMTable e 3 b * (-54 * u ^ 2) + x 2 * quarticCMTable e 2 b * (-6 * u) + x 8 * quarticCMTable e 2 b * (6 * u) + x 9 * quarticCMTable e 5 b * (9 * u ^ 2) + x 10 * quarticCMTable e 5 b * (3 * u) + x 12 * quarticCMTable e 1 b * (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring

private lemma crossRowVal_formula_1 {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) :
    crossRowVal u e x b 4 = x 0 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 1 * quarticCMTable e 2 b * (6 * u) + x 3 * quarticCMTable e 1 b * (3 * u) + x 5 * quarticCMTable e 5 b * (3 * u) + x 10 * quarticCMTable e 1 b * (-1) + x 13 * quarticCMTable e 0 b * 1 ∧
    crossRowVal u e x b 5 = x 1 * quarticCMTable e 5 b * (3 * u) + x 4 * quarticCMTable e 5 b * (3 * u) + x 5 * quarticCMTable e 2 b * 2 + x 7 * quarticCMTable e 1 b * 1 + x 11 * quarticCMTable e 1 b * (-1) + x 15 * quarticCMTable e 0 b * 1 ∧
    crossRowVal u e x b 6 = x 5 * quarticCMTable e 3 b * (18 * u) + x 7 * quarticCMTable e 2 b * (6 * u) + x 9 * quarticCMTable e 5 b * (9 * u ^ 2) + x 10 * quarticCMTable e 5 b * (3 * u) + x 11 * quarticCMTable e 2 b * (-6 * u) + x 15 * quarticCMTable e 1 b * (3 * u) ∧
    crossRowVal u e x b 7 = x 1 * quarticCMTable e 3 b * (-18 * u) + x 3 * quarticCMTable e 2 b * (-6 * u) + x 8 * quarticCMTable e 5 b * (3 * u) + x 10 * quarticCMTable e 2 b * 2 + x 11 * quarticCMTable e 5 b * (-3 * u) + x 13 * quarticCMTable e 1 b * (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring

private lemma crossRowVal_formula_2 {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) :
    crossRowVal u e x b 8 = x 1 * quarticCMTable e 3 b * (-54 * u ^ 2) + x 2 * quarticCMTable e 5 b * (-9 * u ^ 2) + x 3 * quarticCMTable e 2 b * (-18 * u ^ 2) + x 7 * quarticCMTable e 5 b * (9 * u ^ 2) + x 10 * quarticCMTable e 2 b * (6 * u) + x 13 * quarticCMTable e 1 b * (-3 * u) ∧
    crossRowVal u e x b 9 = x 0 * quarticCMTable e 3 b * (54 * u ^ 2) + x 2 * quarticCMTable e 2 b * (6 * u) + x 3 * quarticCMTable e 5 b * (9 * u ^ 2) + x 6 * quarticCMTable e 5 b * (3 * u) + x 8 * quarticCMTable e 2 b * (-6 * u) + x 12 * quarticCMTable e 1 b * 1 ∧
    crossRowVal u e x b 10 = x 3 * quarticCMTable e 5 b * (9 * u ^ 2) + x 5 * quarticCMTable e 3 b * (-18 * u) + x 6 * quarticCMTable e 5 b * (3 * u) + x 7 * quarticCMTable e 2 b * (-6 * u) + x 11 * quarticCMTable e 2 b * (6 * u) + x 15 * quarticCMTable e 1 b * (-3 * u) ∧
    crossRowVal u e x b 11 = x 2 * quarticCMTable e 5 b * (3 * u) + x 4 * quarticCMTable e 3 b * (18 * u) + x 6 * quarticCMTable e 2 b * 2 + x 7 * quarticCMTable e 5 b * (-3 * u) + x 9 * quarticCMTable e 2 b * (-6 * u) + x 14 * quarticCMTable e 1 b * 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring

private lemma crossRowVal_formula_3 {K : Type*} [Field K] (u : K) (e : Entry K)
    (x : Fin 16 → K) (b : Place) :
    crossRowVal u e x b 12 = x 5 * quarticCMTable e 4 b * (216 * u ^ 2) + x 7 * quarticCMTable e 3 b * (54 * u ^ 2) + x 11 * quarticCMTable e 3 b * (-54 * u ^ 2) + x 13 * quarticCMTable e 5 b * (9 * u ^ 2) + x 14 * quarticCMTable e 5 b * (9 * u ^ 2) + x 15 * quarticCMTable e 2 b * (18 * u ^ 2) ∧
    crossRowVal u e x b 13 = x 1 * quarticCMTable e 4 b * (-216 * u ^ 2) + x 3 * quarticCMTable e 3 b * (-54 * u ^ 2) + x 10 * quarticCMTable e 3 b * (18 * u) + x 12 * quarticCMTable e 5 b * (3 * u) + x 13 * quarticCMTable e 2 b * (-6 * u) + x 15 * quarticCMTable e 5 b * (-9 * u ^ 2) ∧
    crossRowVal u e x b 14 = x 4 * quarticCMTable e 4 b * (-216 * u ^ 2) + x 6 * quarticCMTable e 3 b * (-18 * u) + x 9 * quarticCMTable e 3 b * (54 * u ^ 2) + x 12 * quarticCMTable e 5 b * (3 * u) + x 14 * quarticCMTable e 2 b * (-6 * u) + x 15 * quarticCMTable e 5 b * (-9 * u ^ 2) ∧
    crossRowVal u e x b 15 = x 0 * quarticCMTable e 4 b * (216 * u ^ 2) + x 2 * quarticCMTable e 3 b * (18 * u) + x 8 * quarticCMTable e 3 b * (-18 * u) + x 12 * quarticCMTable e 2 b * 2 + x 13 * quarticCMTable e 5 b * (-3 * u) + x 14 * quarticCMTable e 5 b * (-3 * u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring
  · rw [crossRowVal_code_eq, sum_fin16_expand]
    simp only [fin16_val_0, fin16_val_1, fin16_val_2, fin16_val_3, fin16_val_4, fin16_val_5,
      fin16_val_6, fin16_val_7, fin16_val_8, fin16_val_9, fin16_val_10, fin16_val_11,
      fin16_val_12, fin16_val_13, fin16_val_14, fin16_val_15, crossCodeTable, evalCode]
    ring

private lemma crossRowVal_pivots {K : Type*} [Field K] [CharZero K]
    (u : K) (e : Entry K) (x : Fin 16 → K) :
    crossRowVal u e x 5 0 = x 12 ∧
    crossRowVal u e x 5 4 = x 13 ∧
    crossRowVal u e x 5 1 = x 14 ∧
    crossRowVal u e x 5 5 = x 15 ∧
    (x 12 = 0 → x 13 = 0 → x 14 = 0 → x 15 = 0 →
      crossRowVal u e x 0 8 - 3 * u * crossRowVal u e x 0 7 =
        -18 * u ^ 2 * ((x 8 - x 11) + (1 / 2 : K) * ((x 2 - x 8) - (x 7 - x 11))) ∧
      crossRowVal u e x 0 3 + crossRowVal u e x 0 9 =
        6 * u * ((3 * u * x 9 + x 10) +
          (1 / 2 : K) * ((x 6 - 3 * u * x 9) + (3 * u * x 3 - x 10)))) := by
  rcases quarticCMTable_col5 e with ⟨q50, q51, q52, _, _, q55⟩
  rcases quarticCMTable_col_fin5 e 0 with ⟨_, _, _, _, _, hq05, _⟩
  have q05 := hq05 rfl
  have hb0 : (⟨(0 : Fin 5).val, by omega⟩ : Place) = 0 := rfl
  rw [hb0] at q05
  rcases crossRowVal_formula_0 u e x 5 with ⟨c5_0, c5_1, _, _⟩
  rcases crossRowVal_formula_1 u e x 5 with ⟨c5_4, c5_5, _, _⟩
  rcases crossRowVal_formula_0 u e x 0 with ⟨_, _, _, c0_3⟩
  rcases crossRowVal_formula_1 u e x 0 with ⟨_, _, _, c0_7⟩
  rcases crossRowVal_formula_2 u e x 0 with ⟨c0_8, c0_9, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, fun h12 h13 h14 h15 => ⟨?_, ?_⟩⟩
  · rw [c5_0, q50, q51, q52, q55]; ring
  · rw [c5_4, q50, q51, q52, q55]; ring
  · rw [c5_1, q50, q51, q52, q55]; ring
  · rw [c5_5, q50, q51, q52, q55]; ring
  · rw [c0_8, c0_7, h13, q05]; ring
  · rw [c0_3, c0_9, h12, q05]; ring

private lemma crossRowVal_crossFwd_b5 {K : Type*} [Field K] [CharZero K]
    (u : K) (e : Entry K) (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K) (r : Fin 16) :
    crossRowVal u e (crossFwd u z h₁ h₂ w) 5 r = 0 := by
  rcases quarticCMTable_col5 e with ⟨q50, q51, q52, q53, q54, q55⟩
  rcases crossRowVal_formula_0 u e (crossFwd u z h₁ h₂ w) 5 with ⟨f0, f1, f2, f3⟩
  rcases crossRowVal_formula_1 u e (crossFwd u z h₁ h₂ w) 5 with ⟨f4, f5, f6, f7⟩
  rcases crossRowVal_formula_2 u e (crossFwd u z h₁ h₂ w) 5 with ⟨f8, f9, f10, f11⟩
  rcases crossRowVal_formula_3 u e (crossFwd u z h₁ h₂ w) 5 with ⟨f12, f13, f14, f15⟩
  rcases fin16_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0, q50, q51, q52, q55]; dsimp [crossFwd]; ring
  · rw [f1, q50, q51, q52, q55]; dsimp [crossFwd]; ring
  · rw [f2, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f3, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f4, q50, q51, q52, q55]; dsimp [crossFwd]; ring
  · rw [f5, q50, q51, q52, q55]; dsimp [crossFwd]; ring
  · rw [f6, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f7, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f8, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f9, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f10, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f11, q51, q52, q53, q55]; dsimp [crossFwd]; ring
  · rw [f12, q52, q53, q54, q55]; dsimp [crossFwd]; ring
  · rw [f13, q52, q53, q54, q55]; dsimp [crossFwd]; ring
  · rw [f14, q52, q53, q54, q55]; dsimp [crossFwd]; ring
  · rw [f15, q52, q53, q54, q55]; dsimp [crossFwd]; ring

private lemma crossRowVal_crossFwd_b0 {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (e : Entry K) (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K) :
    let H₁_0 := e 1 0 * h₁ 0 + e 2 0 * h₁ 1
    let H₁_1 := e 2 0 * h₁ 0 + e 3 0 * h₁ 1
    let H₁_2 := e 3 0 * h₁ 0 + e 4 0 * h₁ 1
    let H₂_0 := e 1 0 * h₂ 0 + e 2 0 * h₂ 1
    let H₂_1 := e 2 0 * h₂ 0 + e 3 0 * h₂ 1
    let H₂_2 := e 3 0 * h₂ 0 + e 4 0 * h₂ 1
    let K₀ := e 1 0 * w 0 + e 2 0 * w 1 - w 3
    let K₁ := e 2 0 * w 0 + e 3 0 * w 1 + (1 / 2 : K) * w 2
    let K₂ := e 3 0 * w 0 + e 4 0 * w 1
    let K₃ := e 1 0 * w 2 + e 2 0 * w 3 - 12 * u * w 1
    let K₄ := e 2 0 * w 2 + e 3 0 * w 3 + 6 * u * w 0
    let K₅ := e 3 0 * w 2 + e 4 0 * w 3
    let R := crossRowVal u e (crossFwd u z h₁ h₂ w) 0
    R 0 = (3 * u / 2) * H₁_0 + 3 * u * K₀ ∧
    R 1 = (1 / 2 : K) * H₂_0 + (1 / 2 : K) * K₃ ∧
    R 2 = (3 * u / 2) * H₂_1 + (3 * u / 2) * K₄ ∧
    R 3 = -(3 * u / 2) * H₁_1 - 3 * u * K₁ ∧
    R 4 = -(1 / 2 : K) * H₂_0 + (1 / 2 : K) * K₃ ∧
    R 5 = (1 / 2 : K) * H₁_0 - K₀ ∧
    R 6 = (3 * u / 2) * H₁_1 - 3 * u * K₁ ∧
    R 7 = (1 / 2 : K) * H₂_1 - (1 / 2 : K) * K₄ ∧
    R 8 = (3 * u / 2) * H₂_1 - (3 * u / 2) * K₄ ∧
    R 9 = (3 * u / 2) * H₁_1 + 3 * u * K₁ ∧
    R 10 = -(3 * u / 2) * H₁_1 + 3 * u * K₁ ∧
    R 11 = (1 / 2 : K) * H₂_1 + (1 / 2 : K) * K₄ ∧
    R 12 = (9 * u ^ 2 / 2) * H₁_2 - 9 * u ^ 2 * K₂ ∧
    R 13 = (3 * u / 2) * H₂_2 - (3 * u / 2) * K₅ ∧
    R 14 = -(3 * u / 2) * H₂_2 - (3 * u / 2) * K₅ ∧
    R 15 = (3 * u / 2) * H₁_2 + 3 * u * K₂ := by
  have h3u : (3 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  rcases quarticCMTable_col_fin5 e 0 with ⟨q00, q01, q02, q03, q04, hq05, _⟩
  have q05 := hq05 rfl
  have hb0 : (⟨(0 : Fin 5).val, by omega⟩ : Place) = 0 := rfl
  rw [hb0] at q00 q01 q02 q03 q04 q05
  rcases crossRowVal_formula_0 u e (crossFwd u z h₁ h₂ w) 0 with ⟨f0, f1, f2, f3⟩
  rcases crossRowVal_formula_1 u e (crossFwd u z h₁ h₂ w) 0 with ⟨f4, f5, f6, f7⟩
  rcases crossRowVal_formula_2 u e (crossFwd u z h₁ h₂ w) 0 with ⟨f8, f9, f10, f11⟩
  rcases crossRowVal_formula_3 u e (crossFwd u z h₁ h₂ w) 0 with ⟨f12, f13, f14, f15⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f0, q00, q01, q02, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f1, q00, q01, q02, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f2, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f3, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f4, q00, q01, q02, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f5, q00, q01, q02, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f6, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f7, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f8, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f9, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f10, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f11, q01, q02, q03, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f12, q02, q03, q04, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f13, q02, q03, q04, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f14, q02, q03, q04, q05]; dsimp [crossFwd]; field_simp; ring
  · rw [f15, q02, q03, q04, q05]; dsimp [crossFwd]; field_simp; ring

private lemma crossRowVal_crossFwd_bmix {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (e : Entry K) (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K) (j₂ : Fin 4) :
    let b : Place := ⟨j₂.succ.val, by omega⟩
    let invf : K := 1 / (j₂.succ.val.factorial : K)
    let H₁_0 := e 1 j₂.succ * h₁ 0 + e 2 j₂.succ * h₁ 1
    let H₁_1 := e 2 j₂.succ * h₁ 0 + e 3 j₂.succ * h₁ 1
    let H₁_2 := e 3 j₂.succ * h₁ 0 + e 4 j₂.succ * h₁ 1
    let H₂_0 := e 1 j₂.succ * h₂ 0 + e 2 j₂.succ * h₂ 1
    let H₂_1 := e 2 j₂.succ * h₂ 0 + e 3 j₂.succ * h₂ 1
    let H₂_2 := e 3 j₂.succ * h₂ 0 + e 4 j₂.succ * h₂ 1
    let W₀₁_0 := e 1 j₂.succ * w 0 + e 2 j₂.succ * w 1
    let W₀₁_1 := e 2 j₂.succ * w 0 + e 3 j₂.succ * w 1
    let W₀₁_2 := e 3 j₂.succ * w 0 + e 4 j₂.succ * w 1
    let W₂₃_0 := e 1 j₂.succ * w 2 + e 2 j₂.succ * w 3
    let W₂₃_1 := e 2 j₂.succ * w 2 + e 3 j₂.succ * w 3
    let W₂₃_2 := e 3 j₂.succ * w 2 + e 4 j₂.succ * w 3
    let R := crossRowVal u e (crossFwd u z h₁ h₂ w) b
    R 0 = invf * ((3 * u / 2) * H₁_0 + 3 * u * W₀₁_0) ∧
    R 1 = invf * ((1 / 2 : K) * H₂_0 + (1 / 2 : K) * W₂₃_0) ∧
    R 2 = invf * ((3 * u / 2) * H₂_1 + (3 * u / 2) * W₂₃_1) ∧
    R 3 = invf * (-(3 * u / 2) * H₁_1 - 3 * u * W₀₁_1) ∧
    R 4 = invf * (-(1 / 2 : K) * H₂_0 + (1 / 2 : K) * W₂₃_0) ∧
    R 5 = invf * ((1 / 2 : K) * H₁_0 - W₀₁_0) ∧
    R 6 = invf * ((3 * u / 2) * H₁_1 - 3 * u * W₀₁_1) ∧
    R 7 = invf * ((1 / 2 : K) * H₂_1 - (1 / 2 : K) * W₂₃_1) ∧
    R 8 = invf * ((3 * u / 2) * H₂_1 - (3 * u / 2) * W₂₃_1) ∧
    R 9 = invf * ((3 * u / 2) * H₁_1 + 3 * u * W₀₁_1) ∧
    R 10 = invf * (-(3 * u / 2) * H₁_1 + 3 * u * W₀₁_1) ∧
    R 11 = invf * ((1 / 2 : K) * H₂_1 + (1 / 2 : K) * W₂₃_1) ∧
    R 12 = invf * ((9 * u ^ 2 / 2) * H₁_2 - 9 * u ^ 2 * W₀₁_2) ∧
    R 13 = invf * ((3 * u / 2) * H₂_2 - (3 * u / 2) * W₂₃_2) ∧
    R 14 = invf * (-(3 * u / 2) * H₂_2 - (3 * u / 2) * W₂₃_2) ∧
    R 15 = invf * ((3 * u / 2) * H₁_2 + 3 * u * W₀₁_2) := by
  have h3u : (3 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  rcases quarticCMTable_col_fin5 e j₂.succ with ⟨q0, q1, q2, q3, q4, _, hq5⟩
  have q5 := hq5 (Fin.succ_ne_zero j₂)
  rcases crossRowVal_formula_0 u e (crossFwd u z h₁ h₂ w) ⟨j₂.succ.val, by omega⟩ with ⟨f0, f1, f2, f3⟩
  rcases crossRowVal_formula_1 u e (crossFwd u z h₁ h₂ w) ⟨j₂.succ.val, by omega⟩ with ⟨f4, f5, f6, f7⟩
  rcases crossRowVal_formula_2 u e (crossFwd u z h₁ h₂ w) ⟨j₂.succ.val, by omega⟩ with ⟨f8, f9, f10, f11⟩
  rcases crossRowVal_formula_3 u e (crossFwd u z h₁ h₂ w) ⟨j₂.succ.val, by omega⟩ with ⟨f12, f13, f14, f15⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f0, q0, q1, q2, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f1, q0, q1, q2, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f2, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f3, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f4, q0, q1, q2, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f5, q0, q1, q2, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f6, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f7, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f8, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f9, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f10, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f11, q1, q2, q3, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f12, q2, q3, q4, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f13, q2, q3, q4, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f14, q2, q3, q4, q5]; dsimp [crossFwd]; field_simp; ring
  · rw [f15, q2, q3, q4, q5]; dsimp [crossFwd]; field_simp; ring

private lemma mem_ker_crossCol_iff {K : Type*} [Field K] [CharZero K]
    {u v : K} (hv : v ≠ 0) (e : Entry K) (x : Fin 16 → K) :
    x ∈ LinearMap.ker (linCombMap (K := K) (crossCol u v e)) ↔
      ∀ b : Place, ∀ r : Fin 16, crossRowVal u e x b r = 0 := by
  let G : Fin 16 → Place → Mask8 → K := fun c b m₀ =>
    ∑ a : Place, quarticCMTable e a b * evalQuadZ u (fastCrossZ c a m₀)
  have hF : ∀ c m₀ m₁, crossCol u v e c (m₀, m₁) =
      ∑ b : Place, G c b m₀ * evalQuadZ v (fastLocalVecZ b m₁) := by
    intro c m₀ m₁
    dsimp [crossCol, G, fastCrossZ]
    simp_rw [localVecZ_eq_fast, Finset.sum_mul]
    exact Finset.sum_comm
  rw [place1_decouple_iff hv G (crossCol u v e) hF x]
  constructor
  · exact fun hall b r => hall b (crossMask16 r)
  · intro h16 b m₀
    by_cases hmem : ∃ r : Fin 16, m₀ = crossMask16 r
    · rcases hmem with ⟨r, rfl⟩; exact h16 b r
    · have hout : ∀ r : Fin 16, m₀ ≠ crossMask16 r := fun r hr => hmem ⟨r, hr⟩
      refine Finset.sum_eq_zero fun c _ => ?_
      have hG0 : G c b m₀ = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [fastCrossZ_outside_zero m₀ hout c a, evalQuadZ_zero, mul_zero]
      rw [hG0, mul_zero]

private lemma crossFwd_mem_ker {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    (z h₁ h₂ : Fin 2 → K) (w : Fin 4 → K)
    (hh₁ : h₁ ∈ LinearMap.ker (hankel e).transpose.mulVecLin)
    (hh₂ : h₂ ∈ LinearMap.ker (hankel e).transpose.mulVecLin)
    (hw : w ∈ LinearMap.ker (kernelMatrix u e).transpose.mulVecLin) :
    crossFwd u z h₁ h₂ w ∈ LinearMap.ker (linCombMap (K := K) (crossCol u v e)) := by
  rw [mem_ker_crossCol_iff hv e]
  have hht1 := (mem_ker_hankel_transpose_iff e h₁).mp hh₁
  have hht2 := (mem_ker_hankel_transpose_iff e h₂).mp hh₂
  rcases (mem_ker_kernelMatrix_transpose_iff u e w).mp hw with
    ⟨⟨k0, k1, k2, k3, k4, k5⟩, hm1, hm2⟩
  intro b r
  by_cases hb0 : b = 0
  · subst hb0
    rcases crossRowVal_crossFwd_b0 hu e z h₁ h₂ w with
      ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have h1_0 : e 1 0 * h₁ 0 + e 2 0 * h₁ 1 = 0 := hht1 0 0
    have h1_1 : e 2 0 * h₁ 0 + e 3 0 * h₁ 1 = 0 := hht1 1 0
    have h1_2 : e 3 0 * h₁ 0 + e 4 0 * h₁ 1 = 0 := hht1 2 0
    have h2_0 : e 1 0 * h₂ 0 + e 2 0 * h₂ 1 = 0 := hht2 0 0
    have h2_1 : e 2 0 * h₂ 0 + e 3 0 * h₂ 1 = 0 := hht2 1 0
    have h2_2 : e 3 0 * h₂ 0 + e 4 0 * h₂ 1 = 0 := hht2 2 0
    rcases fin16_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0, h1_0, k0]; ring
    · rw [r1, h2_0, k3]; ring
    · rw [r2, h2_1, k4]; ring
    · rw [r3, h1_1, k1]; ring
    · rw [r4, h2_0, k3]; ring
    · rw [r5, h1_0, k0]; ring
    · rw [r6, h1_1, k1]; ring
    · rw [r7, h2_1, k4]; ring
    · rw [r8, h2_1, k4]; ring
    · rw [r9, h1_1, k1]; ring
    · rw [r10, h1_1, k1]; ring
    · rw [r11, h2_1, k4]; ring
    · rw [r12, h1_2, k2]; ring
    · rw [r13, h2_2, k5]; ring
    · rw [r14, h2_2, k5]; ring
    · rw [r15, h1_2, k2]; ring
  · by_cases hb5 : b = 5
    · subst hb5; exact crossRowVal_crossFwd_b5 u e z h₁ h₂ w r
    · have hb_lt : b.val < 5 := by fin_cases b <;> first | contradiction | decide
      let j₂ : Fin 4 := ⟨b.val - 1, by omega⟩
      have hb_eq : b = ⟨j₂.succ.val, by omega⟩ := by
        ext; have : b.val ≠ 0 := fun h => hb0 (Fin.ext h); dsimp [j₂]; omega
      rw [hb_eq]
      rcases crossRowVal_crossFwd_bmix hu e z h₁ h₂ w j₂ with
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
      have h1_0 : e 1 j₂.succ * h₁ 0 + e 2 j₂.succ * h₁ 1 = 0 := hht1 0 j₂.succ
      have h1_1 : e 2 j₂.succ * h₁ 0 + e 3 j₂.succ * h₁ 1 = 0 := hht1 1 j₂.succ
      have h1_2 : e 3 j₂.succ * h₁ 0 + e 4 j₂.succ * h₁ 1 = 0 := hht1 2 j₂.succ
      have h2_0 : e 1 j₂.succ * h₂ 0 + e 2 j₂.succ * h₂ 1 = 0 := hht2 0 j₂.succ
      have h2_1 : e 2 j₂.succ * h₂ 0 + e 3 j₂.succ * h₂ 1 = 0 := hht2 1 j₂.succ
      have h2_2 : e 3 j₂.succ * h₂ 0 + e 4 j₂.succ * h₂ 1 = 0 := hht2 2 j₂.succ
      have w1_0 : e 1 j₂.succ * w 0 + e 2 j₂.succ * w 1 = 0 := hm1 0 j₂
      have w1_1 : e 2 j₂.succ * w 0 + e 3 j₂.succ * w 1 = 0 := hm1 1 j₂
      have w1_2 : e 3 j₂.succ * w 0 + e 4 j₂.succ * w 1 = 0 := hm1 2 j₂
      have w2_0 : e 1 j₂.succ * w 2 + e 2 j₂.succ * w 3 = 0 := hm2 0 j₂
      have w2_1 : e 2 j₂.succ * w 2 + e 3 j₂.succ * w 3 = 0 := hm2 1 j₂
      have w2_2 : e 3 j₂.succ * w 2 + e 4 j₂.succ * w 3 = 0 := hm2 2 j₂
      rcases fin16_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [r0, h1_0, w1_0]; ring
      · rw [r1, h2_0, w2_0]; ring
      · rw [r2, h2_1, w2_1]; ring
      · rw [r3, h1_1, w1_1]; ring
      · rw [r4, h2_0, w2_0]; ring
      · rw [r5, h1_0, w1_0]; ring
      · rw [r6, h1_1, w1_1]; ring
      · rw [r7, h2_1, w2_1]; ring
      · rw [r8, h2_1, w2_1]; ring
      · rw [r9, h1_1, w1_1]; ring
      · rw [r10, h1_1, w1_1]; ring
      · rw [r11, h2_1, w2_1]; ring
      · rw [r12, h1_2, w1_2]; ring
      · rw [r13, h2_2, w2_2]; ring
      · rw [r14, h2_2, w2_2]; ring
      · rw [r15, h1_2, w1_2]; ring

private def crossKerMap {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    ((Fin 2 → K) × LinearMap.ker (hankel e).transpose.mulVecLin ×
      LinearMap.ker (hankel e).transpose.mulVecLin ×
      LinearMap.ker (kernelMatrix u e).transpose.mulVecLin) →ₗ[K]
      LinearMap.ker (linCombMap (K := K) (crossCol u v e)) where
  toFun p :=
    ⟨crossFwd u p.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1,
      crossFwd_mem_ker hu hv e p.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 p.2.1.2 p.2.2.1.2 p.2.2.2.2⟩
  map_add' p₁ p₂ := by
    rcases p₁ with ⟨z₁, ⟨h₁₁, _⟩, ⟨h₂₁, _⟩, ⟨w₁, _⟩⟩
    rcases p₂ with ⟨z₂, ⟨h₁₂, _⟩, ⟨h₂₂, _⟩, ⟨w₂, _⟩⟩
    apply Subtype.ext; funext c
    rcases fin16_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      { dsimp [crossFwd]; try ring }
  map_smul' r p := by
    rcases p with ⟨z, ⟨h₁, _⟩, ⟨h₂, _⟩, ⟨w, _⟩⟩
    apply Subtype.ext; funext c
    rcases fin16_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      { dsimp [crossFwd]; try ring }

private lemma crossKerMap_injective {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    Function.Injective (crossKerMap hu hv e) := by
  rintro ⟨z₁, ⟨h₁₁, _⟩, ⟨h₂₁, _⟩, ⟨w₁, _⟩⟩ ⟨z₂, ⟨h₁₂, _⟩, ⟨h₂₂, _⟩, ⟨w₂, _⟩⟩ hEq
  have hval : crossFwd u z₁ h₁₁ h₂₁ w₁ = crossFwd u z₂ h₁₂ h₂₂ w₂ :=
    congrArg Subtype.val hEq
  rcases crossInv_crossFwd hu z₁ h₁₁ h₂₁ w₁ with ⟨iz1, ih11, ih21, iw1⟩
  rcases crossInv_crossFwd hu z₂ h₁₂ h₂₂ w₂ with ⟨iz2, ih12, ih22, iw2⟩
  have hz : z₁ = z₂ := by rw [← iz1, ← iz2, hval]
  have hh1 : h₁₁ = h₁₂ := by rw [← ih11, ← ih12, hval]
  have hh2 : h₂₁ = h₂₂ := by rw [← ih21, ← ih22, hval]
  have hw : w₁ = w₂ := by rw [← iw1, ← iw2, hval]
  exact Prod.ext hz (Prod.ext (Subtype.ext hh1) (Prod.ext (Subtype.ext hh2) (Subtype.ext hw)))

private lemma crossKerMap_surjective {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    Function.Surjective (crossKerMap hu hv e) := by
    rintro ⟨x, hx⟩
    have hall := (mem_ker_crossCol_iff hv e x).mp hx
    rcases crossRowVal_pivots u e x with ⟨p12, p13, p14, p15, py⟩
    have hx12 : x 12 = 0 := by rw [← p12]; exact hall 5 0
    have hx13 : x 13 = 0 := by rw [← p13]; exact hall 5 4
    have hx14 : x 14 = 0 := by rw [← p14]; exact hall 5 1
    have hx15 : x 15 = 0 := by rw [← p15]; exact hall 5 5
    rcases py hx12 hx13 hx14 hx15 with ⟨py0, py1⟩
    have hy0 : (x 8 - x 11) + (1 / 2 : K) * ((x 2 - x 8) - (x 7 - x 11)) = 0 := by
      have h0 : crossRowVal u e x 0 8 - 3 * u * crossRowVal u e x 0 7 = 0 := by
        rw [hall 0 8, hall 0 7]; ring
      rw [py0] at h0
      have h18 : (-18 : K) * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
      exact (mul_eq_zero.mp h0).resolve_left h18
    have hy1 : (3 * u * x 9 + x 10) +
        (1 / 2 : K) * ((x 6 - 3 * u * x 9) + (3 * u * x 3 - x 10)) = 0 := by
      have h0 : crossRowVal u e x 0 3 + crossRowVal u e x 0 9 = 0 := by
        rw [hall 0 3, hall 0 9]; ring
      rw [py1] at h0
      have h6 : (6 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
      exact (mul_eq_zero.mp h0).resolve_left h6
    let z := crossInvZ x
    let h₁ := crossInvH₁ u x
    let h₂ := crossInvH₂ u x
    let w := crossInvW u x
    have h3u : (3 : K) * u ≠ 0 := mul_ne_zero (by norm_num) hu
    have hy0_eq : x 2 = -x 8 + x 7 + x 11 := by
      have h := congrArg ((2 : K) * ·) hy0
      field_simp at h
      linear_combination h
    have hy1_eq : 3 * u * x 3 = -(3 * u * x 9) - x 6 - x 10 := by
      have h := congrArg ((2 : K) * ·) hy1
      field_simp at h
      linear_combination h
    have hx_eq : x = crossFwd u z h₁ h₂ w := by
      funext c
      rcases fin16_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [crossFwd, h₁, w, crossInvH₁, crossInvW]; field_simp; ring
      · dsimp [crossFwd, h₂, w, crossInvH₂, crossInvW]; field_simp; ring
      · dsimp [crossFwd, z, h₁, w, crossInvZ, crossInvH₁, crossInvW]; rw [hy0_eq]; field_simp; ring
      · dsimp [crossFwd, z, h₂, w, crossInvZ, crossInvH₂, crossInvW]
        apply mul_left_cancel₀ h3u
        rw [hy1_eq]
        field_simp
        ring
      · dsimp [crossFwd, h₂, w, crossInvH₂, crossInvW]; field_simp; ring
      · dsimp [crossFwd, h₁, w, crossInvH₁, crossInvW]; ring
      · dsimp [crossFwd, z, h₂, w, crossInvZ, crossInvH₂, crossInvW]; ring
      · dsimp [crossFwd, z, h₁, w, crossInvZ, crossInvH₁, crossInvW]; ring
      · dsimp [crossFwd, z, w, crossInvZ, crossInvW]; linear_combination hy0
      · rfl
      · dsimp [crossFwd, z, w, crossInvZ, crossInvW]; linear_combination hy1
      · rfl
      · exact hx12
      · exact hx13
      · exact hx14
      · exact hx15
    have h0_rows : ∀ r : Fin 16, crossRowVal u e (crossFwd u z h₁ h₂ w) 0 r = 0 := by
      intro r; rw [← hx_eq]; exact hall 0 r
    rcases crossRowVal_crossFwd_b0 hu e z h₁ h₂ w with
      ⟨r0, r1, r2, r3, r4, r5, _, r7, _, r9, r10, r11, r12, r13, r14, r15⟩
    have z0 := h0_rows 0; rw [r0] at z0
    have z1 := h0_rows 1; rw [r1] at z1
    have z4 := h0_rows 4; rw [r4] at z4
    have z5 := h0_rows 5; rw [r5] at z5
    have z7 := h0_rows 7; rw [r7] at z7
    have z9 := h0_rows 9; rw [r9] at z9
    have z10 := h0_rows 10; rw [r10] at z10
    have z11 := h0_rows 11; rw [r11] at z11
    have z12 := h0_rows 12; rw [r12] at z12
    have z13 := h0_rows 13; rw [r13] at z13
    have z14 := h0_rows 14; rw [r14] at z14
    have z15 := h0_rows 15; rw [r15] at z15
    have hmix_rows : ∀ (j₂ : Fin 4),
        (e 1 j₂.succ * h₁ 0 + e 2 j₂.succ * h₁ 1 = 0 ∧
         e 2 j₂.succ * h₁ 0 + e 3 j₂.succ * h₁ 1 = 0 ∧
         e 3 j₂.succ * h₁ 0 + e 4 j₂.succ * h₁ 1 = 0) ∧
        (e 1 j₂.succ * h₂ 0 + e 2 j₂.succ * h₂ 1 = 0 ∧
         e 2 j₂.succ * h₂ 0 + e 3 j₂.succ * h₂ 1 = 0 ∧
         e 3 j₂.succ * h₂ 0 + e 4 j₂.succ * h₂ 1 = 0) ∧
        (e 1 j₂.succ * w 0 + e 2 j₂.succ * w 1 = 0 ∧
         e 2 j₂.succ * w 0 + e 3 j₂.succ * w 1 = 0 ∧
         e 3 j₂.succ * w 0 + e 4 j₂.succ * w 1 = 0) ∧
        (e 1 j₂.succ * w 2 + e 2 j₂.succ * w 3 = 0 ∧
         e 2 j₂.succ * w 2 + e 3 j₂.succ * w 3 = 0 ∧
         e 3 j₂.succ * w 2 + e 4 j₂.succ * w 3 = 0) := by
      intro j₂
      let b : Place := ⟨j₂.succ.val, by omega⟩
      have hinvf : (1 / (j₂.succ.val.factorial : K)) ≠ 0 :=
        one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hb_rows : ∀ r : Fin 16, crossRowVal u e (crossFwd u z h₁ h₂ w) b r = 0 := by
        intro r; rw [← hx_eq]; exact hall b r
      rcases crossRowVal_crossFwd_bmix hu e z h₁ h₂ w j₂ with
        ⟨m0, m1, _, _, m4, m5, _, m7, _, m9, m10, m11, m12, m13, m14, m15⟩
      have q0 := (mul_eq_zero.mp (m0 ▸ hb_rows 0)).resolve_left hinvf
      have q1 := (mul_eq_zero.mp (m1 ▸ hb_rows 1)).resolve_left hinvf
      have q4 := (mul_eq_zero.mp (m4 ▸ hb_rows 4)).resolve_left hinvf
      have q5 := (mul_eq_zero.mp (m5 ▸ hb_rows 5)).resolve_left hinvf
      have q7 := (mul_eq_zero.mp (m7 ▸ hb_rows 7)).resolve_left hinvf
      have q9 := (mul_eq_zero.mp (m9 ▸ hb_rows 9)).resolve_left hinvf
      have q10 := (mul_eq_zero.mp (m10 ▸ hb_rows 10)).resolve_left hinvf
      have q11 := (mul_eq_zero.mp (m11 ▸ hb_rows 11)).resolve_left hinvf
      have q12 := (mul_eq_zero.mp (m12 ▸ hb_rows 12)).resolve_left hinvf
      have q13 := (mul_eq_zero.mp (m13 ▸ hb_rows 13)).resolve_left hinvf
      have q14 := (mul_eq_zero.mp (m14 ▸ hb_rows 14)).resolve_left hinvf
      have q15 := (mul_eq_zero.mp (m15 ▸ hb_rows 15)).resolve_left hinvf
      have h9u2 : (9 : K) * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination q0 + 3 * u * q5
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination q9 - q10
      · apply mul_left_cancel₀ h9u2; simp only [mul_zero]; linear_combination q12 + 3 * u * q15
      · linear_combination q1 - q4
      · linear_combination q11 + q7
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination q13 - q14
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]
        linear_combination (1 / 2 : K) * q0 - (3 * u / 2) * q5
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]
        linear_combination (1 / 2 : K) * q9 + (1 / 2 : K) * q10
      · apply mul_left_cancel₀ h9u2; simp only [mul_zero]
        linear_combination -(1 / 2 : K) * q12 + (3 * u / 2) * q15
      · linear_combination q1 + q4
      · linear_combination q11 - q7
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination -q13 - q14
    have h9u2 : (9 : K) * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
    have hh₁ : h₁ ∈ LinearMap.ker (hankel e).transpose.mulVecLin := by
      rw [mem_ker_hankel_transpose_iff]
      intro j₁ j₂
      by_cases hj₂ : j₂ = 0
      · subst hj₂
        fin_cases j₁ <;> dsimp
        · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination z0 + 3 * u * z5
        · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination z9 - z10
        · apply mul_left_cancel₀ h9u2; simp only [mul_zero]; linear_combination z12 + 3 * u * z15
      · let k₂ : Fin 4 := ⟨j₂.val - 1, by omega⟩
        have hk : j₂ = k₂.succ := by
          ext; have : j₂.val ≠ 0 := fun h => hj₂ (Fin.ext h); dsimp [k₂]; omega
        rw [hk]
        rcases (hmix_rows k₂).1 with ⟨a0, a1, a2⟩
        fin_cases j₁ <;> exact (by first | exact a0 | exact a1 | exact a2)
    have hh₂ : h₂ ∈ LinearMap.ker (hankel e).transpose.mulVecLin := by
      rw [mem_ker_hankel_transpose_iff]
      intro j₁ j₂
      by_cases hj₂ : j₂ = 0
      · subst hj₂
        fin_cases j₁ <;> dsimp
        · linear_combination z1 - z4
        · linear_combination z11 + z7
        · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination z13 - z14
      · let k₂ : Fin 4 := ⟨j₂.val - 1, by omega⟩
        have hk : j₂ = k₂.succ := by
          ext; have : j₂.val ≠ 0 := fun h => hj₂ (Fin.ext h); dsimp [k₂]; omega
        rw [hk]
        rcases (hmix_rows k₂).2.1 with ⟨a0, a1, a2⟩
        fin_cases j₁ <;> exact (by first | exact a0 | exact a1 | exact a2)
    have hw : w ∈ LinearMap.ker (kernelMatrix u e).transpose.mulVecLin := by
      rw [mem_ker_kernelMatrix_transpose_iff]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j₁ j₂ => ?_, fun j₁ j₂ => ?_⟩
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]
        linear_combination (1 / 2 : K) * z0 - (3 * u / 2) * z5
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]
        linear_combination (1 / 2 : K) * z9 + (1 / 2 : K) * z10
      · apply mul_left_cancel₀ h9u2; simp only [mul_zero]
        linear_combination -(1 / 2 : K) * z12 + (3 * u / 2) * z15
      · linear_combination z1 + z4
      · linear_combination z11 - z7
      · apply mul_left_cancel₀ h3u; simp only [mul_zero]; linear_combination -z13 - z14
      · rcases (hmix_rows j₂).2.2.1 with ⟨a0, a1, a2⟩
        fin_cases j₁ <;> exact (by first | exact a0 | exact a1 | exact a2)
      · rcases (hmix_rows j₂).2.2.2 with ⟨a0, a1, a2⟩
        fin_cases j₁ <;> exact (by first | exact a0 | exact a1 | exact a2)
    exact ⟨(z, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩, ⟨w, hw⟩), Subtype.ext hx_eq.symm⟩

lemma finrank_cross01 {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    Module.finrank K (Submodule.span K (Set.range (crossCol u v e))) =
      6 + 2 * (hankel e).rank + (kernelMatrix u e).rank := by
  have hrn := finrank_span_range_add_finrank_ker (K := K) (crossCol u v e)
  have hcard16 : Fintype.card (Fin 16) = 16 := by decide
  rw [hcard16] at hrn
  have hhrn := finrank_matrix_add_finrank_ker_transpose (hankel e)
  have hcard2 : Fintype.card (Fin 2) = 2 := by decide
  rw [hcard2] at hhrn
  have hkrn := finrank_matrix_add_finrank_ker_transpose (kernelMatrix u e)
  have hcard4 : Fintype.card (Fin 4) = 4 := by decide
  rw [hcard4] at hkrn
  have hker_dim : Module.finrank K (LinearMap.ker (linCombMap (K := K) (crossCol u v e))) =
      2 + 2 * Module.finrank K (LinearMap.ker (hankel e).transpose.mulVecLin) +
        Module.finrank K (LinearMap.ker (kernelMatrix u e).transpose.mulVecLin) := by
    rw [← (LinearEquiv.ofBijective (crossKerMap hu hv e)
      ⟨crossKerMap_injective hu hv e, crossKerMap_surjective hu hv e⟩).finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi K]
    have hc2 : Fintype.card (Fin 2) = 2 := by decide
    rw [hc2]
    omega
  omega

/-- **Weight-Space Bridge Proof**: Combines the `10`-block disjoint-support decomposition with
`finrank_inter02`, `finrank_diag0`, and `finrank_cross01` to establish
`hochschildContractionRank2 (quarticCMCharacter u v e) = contractionNumber u v e`. -/
theorem hochschildContractionRank2_eq_contractionNumber_proof
    {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    hochschildContractionRank2 (quarticCMCharacter u v e) = contractionNumber u v e := by
  rw [hochschildContractionRank2_eq_three_base_blocks u v e,
    finrank_diag0 hu hv e,
    finrank_diag0 hv hu e.transpose,
    finrank_inter02 hu hv e,
    finrank_cross01 hu hv e,
    finrank_cross01 hv hu e.transpose]
  dsimp [contractionNumber]
  split_ifs <;> omega

end ThreeBaseBlockRanks

end TruthMines.QuarticCMHochschildRank
