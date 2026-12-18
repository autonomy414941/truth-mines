import TruthMines.FrobeniusBidegreeNrcBarrier.DeterminantIdentity
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Frobenius-Bidegree Root Bounds and the Sharp `p = 3` vs `p ≥ 5` Dichotomy

Using the universal homogeneous determinant identity from `DeterminantIdentity.lean`, this file
establishes:

1. **Subset reindexing** (`cauchyCoeff_image`): evaluating `cauchyCoeff p e x y E` on any
   `M`-element subset `E` agrees with `cauchyCoeffFull p e (x ∘ ι) (y ∘ ι)` for any enumeration
   `ι : Fin M → Fin m` of `E`.
2. **Minor-vanishing linear relation**
   (`exists_nonzero_frobeniusBidegree_vanishing_of_all_cauchyCoeff_zero`): if `cauchyCoeff p e x y E = 0`
   for every `M`-subset `E ⊆ D` of projectively distinct points, then a nonzero linear combination
   of the Frobenius-bidegree homogeneous monomials vanishes on all of `D`.
3. **General-field root bound** (`exists_nonzero_cauchyCoeff_of_card_ge_general`): over any field
   of odd prime characteristic `p`, `|D| ≥ (p - 1)(e + 1) + e` guarantees some `M`-subset `E ⊆ D`
   with `cauchyCoeff p e x y E ≠ 0`.
4. **Finite-field Frobenius-twist root bound**
   (`exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist`): over `F` with `|F| = p^h` (`h ≥ 2`)
   and `e < p^(h - 1)`, `|D| ≥ (p - 2) * p^(h - 1) + e + 1` already guarantees some `M`-subset
   `E ⊆ D` with `cauchyCoeff p e x y E ≠ 0`.
5. **Degenerate regime** (`cauchyCoeff_eq_zero_of_ge_q_div_p`): over `F` with `|F| = p^h` (`h ≥ 1`),
   once `e ≥ p^(h - 1)`, EVERY `M`-subset `E` of projectively distinct points has
   `cauchyCoeff p e x y E = 0`.
6. **Sharp `p ≥ 5` trace-product rank drop** (`exists_trace_product_zero_locus`): for every
   prime `p ≥ 5`, `h ≥ 3`, `1 ≤ r ≤ p - 2`, and `r * p^(h - 2) ≤ e`, there is a set of
   `r * p^(h - 1) + 1` projectively distinct points in `PG(1, F)` (namely `∞` together with `r`
   trace fibers) on which EVERY `M`-subset `E` has `cauchyCoeff p e x y E = 0`.
-/

namespace TruthMines.FrobeniusBidegreeNrcBarrier

open scoped BigOperators
open Matrix Polynomial

section Reindexing

variable {R : Type*} [CommRing R]

/-- Pulling back `mulLin` along an injective map `ι : Fin n → Fin m`. -/
theorem mulLin_image {n m : ℕ} (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (L : Fin m → R) (f : SqFree m R) (g : SqFree n R)
    (hfg : ∀ A : Finset (Fin n), g A = f (A.image ι)) (A : Finset (Fin n)) :
    mulLin (L ∘ ι) g A = mulLin L f (A.image ι) := by
  classical
  simp only [mulLin, Function.comp_apply]
  rw [Finset.sum_image (fun a _ b _ h => hι h)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hfg (A.erase i), Finset.image_erase hι]

theorem mulLinLM_pow_image {n m : ℕ} (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (L : Fin m → R) (k : ℕ) (f : SqFree m R) (g : SqFree n R)
    (hfg : ∀ A : Finset (Fin n), g A = f (A.image ι)) (A : Finset (Fin n)) :
    ((mulLinLM (L ∘ ι)) ^ k) g A = ((mulLinLM L) ^ k) f (A.image ι) := by
  induction k generalizing f g A with
  | zero => simpa using hfg A
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      mulLinLM_apply, mulLinLM_apply]
    exact mulLin_image ι hι L _ _ (fun B => ih f g hfg B) A

theorem frobeniusSocleOpOn_image {n m : ℕ} (p e : ℕ)
    (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (L : Fin (e + 1) → Fin m → R) (s : Finset (Fin (e + 1)))
    (f : SqFree m R) (g : SqFree n R)
    (hfg : ∀ A : Finset (Fin n), g A = f (A.image ι)) (A : Finset (Fin n)) :
    frobeniusSocleOpOn p e (fun b => L b ∘ ι) s g A =
      frobeniusSocleOpOn p e L s f (A.image ι) := by
  classical
  induction s using Finset.induction_on generalizing f g A with
  | empty =>
    rw [frobeniusSocleOpOn_empty, frobeniusSocleOpOn_empty]
    exact hfg A
  | insert b s hb ih =>
    rw [frobeniusSocleOpOn_insert p e _ s hb, frobeniusSocleOpOn_insert p e _ s hb,
      Module.End.mul_apply, Module.End.mul_apply]
    exact mulLinLM_pow_image ι hι (L b) (p - 1) _ _ (fun B => ih f g hfg B) A

/-- Reindexing `cauchyCoeff` along an injective enumeration `ι` of `E`. -/
theorem cauchyCoeff_image {m : ℕ} (p e : ℕ) (x y : Fin m → R)
    (ι : Fin ((p - 1) * (e + 1)) → Fin m) (hι : Function.Injective ι)
    (E : Finset (Fin m)) (hE : Finset.univ.image ι = E) :
    cauchyCoeff p e x y E = cauchyCoeffFull p e (x ∘ ι) (y ∘ ι) := by
  rw [← hE]
  unfold cauchyCoeffFull cauchyCoeff frobeniusSocle frobeniusSocleOp
  symm
  refine frobeniusSocleOpOn_image p e ι hι
    (fun b i => x i ^ b.val * y i ^ (e - b.val)) Finset.univ sqOne sqOne ?_ Finset.univ
  intro A
  by_cases hA : A = ∅
  · subst hA; simp [sqOne]
  · have hne : A.image ι ≠ ∅ := by
      rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨a, ha⟩
      exact Finset.nonempty_iff_ne_empty.mp ⟨ι a, Finset.mem_image_of_mem ι ha⟩
    simp [sqOne, hA, hne]

end Reindexing

section ProjectiveDistinct

variable {F : Type*} [Field F]

/-- Pairwise distinctness of homogeneous projective points `(x i : y i)` on a subset `D`. -/
def ProjDistinct {m : ℕ} (x y : Fin m → F) (D : Finset (Fin m)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → x j * y i - x i * y j ≠ 0

theorem projDistinct_mono {m : ℕ} {x y : Fin m → F} {D₁ D₂ : Finset (Fin m)}
    (hsub : D₁ ⊆ D₂) (h : ProjDistinct x y D₂) : ProjDistinct x y D₁ :=
  fun i hi j hj hij => h i (hsub hi) j (hsub hj) hij

theorem projDistinct_not_both_zero {m : ℕ} {x y : Fin m → F} {D : Finset (Fin m)}
    (hD : ProjDistinct x y D) (hcard : 2 ≤ D.card) {i : Fin m} (hi : i ∈ D) :
    x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hxi, hyi⟩
  have h1 : 1 < D.card := by omega
  rcases Finset.exists_mem_ne h1 i with ⟨j, hjD, hji⟩
  have hne := hD i hi j hjD hji.symm
  rw [hxi, hyi] at hne
  simp at hne

theorem projDistinct_inf_card_le_one [DecidableEq F] {m : ℕ} {x y : Fin m → F} {D : Finset (Fin m)}
    (hD : ProjDistinct x y D) : (D.filter fun i => y i = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hij
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hne := hD i hi'.1 j hj'.1 hij
  rw [hi'.2, hj'.2] at hne
  simp at hne

theorem projDistinct_fin_injOn [DecidableEq F] {m : ℕ} {x y : Fin m → F} {D : Finset (Fin m)}
    (hD : ProjDistinct x y D) :
    Set.InjOn (fun i => x i / y i) ↑(D.filter fun i => y i ≠ 0) := by
  intro i hi j hj hdiv
  by_contra hij
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hne := hD i hi'.1 j hj'.1 hij
  have heq : x j * y i = x i * y j := ((div_eq_div_iff hi'.2 hj'.2).mp hdiv).symm
  exact hne (sub_eq_zero.mpr heq)

theorem projDistinct_vandermonde_ne_zero {m M : ℕ} {x y : Fin m → F} {D : Finset (Fin m)}
    (hD : ProjDistinct x y D) (ι : Fin M → Fin m) (hι : Function.Injective ι)
    (hmem : ∀ i : Fin M, ι i ∈ D) :
    (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (x (ι j) * y (ι i) - x (ι i) * y (ι j))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hlt : i < j := Finset.mem_Ioi.mp hj
  exact hD (ι i) (hmem i) (ι j) (hmem j) (fun h => ne_of_lt hlt (hι h))

end ProjectiveDistinct

section MinorVanishing

variable {F : Type*} [Field F]

/-- If every `M`-subset `E ⊆ D` has `cauchyCoeff p e x y E = 0`, then a nonzero linear combination
of the homogeneous Frobenius-bidegree monomials vanishes on all of `D`. -/
theorem exists_nonzero_frobeniusBidegree_vanishing_of_all_cauchyCoeff_zero
    {m : ℕ} (p e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (x y : Fin m → F) (D : Finset (Fin m)) (_hD : ProjDistinct x y D)
    (hzero : ∀ E ⊆ D, E.card = (p - 1) * (e + 1) → cauchyCoeff p e x y E = 0) :
    ∃ c : Fin ((p - 1) * (e + 1)) → F, c ≠ 0 ∧
      ∀ i ∈ D, ∑ j : Fin ((p - 1) * (e + 1)),
        c j * (x i ^ biDegExp p j.val * y i ^ (((p - 2) + p * e) - biDegExp p j.val)) = 0 := by
  classical
  let M := (p - 1) * (e + 1)
  let Deg := (p - 2) + p * e
  let r : D → (Fin M → F) := fun u j =>
    x u.1 ^ biDegExp p j.val * y u.1 ^ (Deg - biDegExp p j.val)
  let W : Submodule F (Fin M → F) := Submodule.span F (Set.range r)
  by_cases hW : W = ⊤
  · -- Contradiction: `Set.range r` contains a basis of `Fin M → F`, giving a nonzero `M × M` det.
    exfalso
    rcases exists_linearIndependent F (Set.range r) with ⟨s, hs_sub, hs_span, hs_li⟩
    have hspan_top : Submodule.span F s = ⊤ := by rw [hs_span]; exact hW
    have hs_fin : s.Finite := (Set.finite_range r).subset hs_sub
    have : Fintype s := hs_fin.fintype
    let B : Module.Basis s F (Fin M → F) :=
      Module.Basis.mk hs_li (by simp [Subtype.range_coe_subtype, hspan_top])
    have hcard : Fintype.card s = M := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun F] at h1
      exact h1.symm
    let eqv : Fin M ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    have hchoose : ∀ k : Fin M, ∃ u : D, r u = (eqv k).1 := fun k => hs_sub (eqv k).2
    let ι' : Fin M → D := fun k => Classical.choose (hchoose k)
    have hι'_eq : ∀ k : Fin M, r (ι' k) = (eqv k).1 := fun k => Classical.choose_spec (hchoose k)
    let ι : Fin M → Fin m := fun k => (ι' k).1
    have hι_inj : Function.Injective ι := by
      intro k₁ k₂ hk
      have hu : ι' k₁ = ι' k₂ := Subtype.ext hk
      have heqv : (eqv k₁).1 = (eqv k₂).1 := by rw [← hι'_eq k₁, ← hι'_eq k₂, hu]
      exact eqv.injective (Subtype.ext heqv)
    let E : Finset (Fin m) := Finset.univ.image ι
    have hED : E ⊆ D := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      exact (ι' k).2
    have hEcard : E.card = M := by
      rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_fin]
    have hc0 : cauchyCoeffFull p e (x ∘ ι) (y ∘ ι) = 0 := by
      rw [← cauchyCoeff_image p e x y ι hι_inj E rfl]
      exact hzero E hED hEcard
    have hdet0 : (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι)).det = 0 := by
      rw [det_frobeniusBidegree_hom p hp2 e (x ∘ ι) (y ∘ ι), hc0, mul_zero]
    have hdetT0 : (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι))ᵀ.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet0
    rcases (Matrix.exists_mulVec_eq_zero_iff (M := (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι))ᵀ)).mpr
        hdetT0 with ⟨v, hv_ne, hv_mul⟩
    have hli_rows : LinearIndependent F (fun k : Fin M => r (ι' k)) := by
      have hcomp : (fun k : Fin M => r (ι' k)) = (fun x : s => (x : Fin M → F)) ∘ eqv := by
        funext k; exact hι'_eq k
      rw [hcomp]
      exact hs_li.comp eqv eqv.injective
    have hlincomb : ∑ k : Fin M, v k • r (ι' k) = 0 := by
      funext j
      have hj := congrFun hv_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, frobeniusBidegreeMatrix,
        Matrix.of_apply, Function.comp_apply, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, r, Deg]
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hv_zero : ∀ k : Fin M, v k = 0 :=
      (Fintype.linearIndependent_iff.mp hli_rows) v hlincomb
    exact hv_ne (funext hv_zero)
  · -- Proper subspace `W < ⊤`: pick a nonzero functional vanishing on `W`.
    rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      apply hW
      have htop : W ⊔ W' = ⊤ := hcompl.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact htop
    have hex : ∃ v ∈ W', v ≠ (0 : Fin M → F) := by
      by_contra hall
      push Not at hall
      apply hW'_ne
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => hall v hv, fun hv => hv ▸ W'.zero_mem⟩
    rcases hex with ⟨v, hvW', hvne⟩
    have hexj : ∃ j₀ : Fin M, v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne (funext hall)
    rcases hexj with ⟨j₀, hvj₀⟩
    let φ : (Fin M → F) →ₗ[F] F :=
      (LinearMap.proj j₀).comp (W'.subtype.comp (Submodule.projectionOnto W' W hcompl.symm))
    have hφW : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      change ((W'.projectionOnto W hcompl.symm w : W') : Fin M → F) j₀ = 0
      have h0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
      simp [h0]
    have hφv : φ v = v j₀ := by
      change ((W'.projectionOnto W hcompl.symm v : W') : Fin M → F) j₀ = v j₀
      have h1 := Submodule.projectionOnto_apply_left hcompl.symm ⟨v, hvW'⟩
      simp [h1]
    let c : Fin M → F := fun j => φ (Pi.single j 1)
    have hφ_eq : ∀ u : Fin M → F, φ u = ∑ j : Fin M, c j * u j := by
      intro u
      have hu : u = ∑ j : Fin M, u j • Pi.single j (1 : F) := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro h; exact False.elim (h (Finset.mem_univ k))
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨c, ?_, ?_⟩
    · intro hc0
      apply hvj₀
      rw [← hφv, hφ_eq v, hc0]
      simp
    · intro i hi
      have hmemW : r ⟨i, hi⟩ ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have h0 := hφW (r ⟨i, hi⟩) hmemW
      rw [hφ_eq] at h0
      exact h0

end MinorVanishing

section GeneralRootBound

variable {F : Type*} [Field F]

/-- Helper: if a linear combination `∑ j, c j * x^a y^(Deg - a)` vanishes at a point `(x₀, 0)`
with `x₀ ≠ 0`, then the top coefficient `c ⟨M - 1, _⟩` is zero. -/
private theorem top_coeff_eq_zero_of_vanish_at_inf
    (p e : ℕ) (hp : 3 ≤ p) (c : Fin ((p - 1) * (e + 1)) → F)
    {x₀ : F} (hx₀ : x₀ ≠ 0)
    (hvan : ∑ j : Fin ((p - 1) * (e + 1)),
      c j * (x₀ ^ biDegExp p j.val * (0 : F) ^ (((p - 2) + p * e) - biDegExp p j.val)) = 0) :
    c ⟨(p - 1) * (e + 1) - 1, by
      have : 0 < (p - 1) * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
      omega⟩ = 0 := by
  have hp2 : 2 ≤ p := by omega
  have hMpos : 0 < (p - 1) * (e + 1) := Nat.mul_pos (by omega) (Nat.succ_pos e)
  let j_top : Fin ((p - 1) * (e + 1)) := ⟨(p - 1) * (e + 1) - 1, by omega⟩
  have htop_exp : biDegExp p j_top.val = (p - 2) + p * e := by
    have hval : j_top.val = (p - 2) + (p - 1) * e := by
      change (p - 1) * (e + 1) - 1 = (p - 2) + (p - 1) * e
      have h1 : (p - 1) * (e + 1) = (p - 1) + (p - 1) * e := by ring
      omega
    unfold biDegExp
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 2 < p - 1),
      Nat.add_mul_div_left _ _ (by omega : 0 < p - 1), Nat.div_eq_of_lt (by omega : p - 2 < p - 1),
      zero_add]
  have hlt_exp : ∀ j : Fin ((p - 1) * (e + 1)), j ≠ j_top → biDegExp p j.val < (p - 2) + p * e := by
    intro j hj
    have hle := biDegExp_le hp2 j
    have hne : biDegExp p j.val ≠ (p - 2) + p * e := by
      intro heq
      rw [← htop_exp] at heq
      exact hj (Fin.ext (biDegExp_injective hp2 heq))
    omega
  rw [Finset.sum_eq_single j_top] at hvan
  · rw [htop_exp, Nat.sub_self, pow_zero, mul_one] at hvan
    exact (mul_eq_zero.mp hvan).resolve_right (pow_ne_zero _ hx₀)
  · intro j _ hjne
    have hsubpos : (p - 2) + p * e - biDegExp p j.val ≠ 0 := by
      have := hlt_exp j hjne
      omega
    rw [zero_pow hsubpos, mul_zero, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ j_top))

/-- **General-field Frobenius-bidegree root bound**: over any field `F` of odd prime characteristic
`p`, any projectively distinct set `D` with `|D| ≥ (p - 1)(e + 1) + e` contains an
`(p - 1)(e + 1)`-subset `E` with `cauchyCoeff p e x y E ≠ 0`. -/
theorem exists_nonzero_cauchyCoeff_of_card_ge_general
    {m : ℕ} (p e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (x y : Fin m → F) (D : Finset (Fin m)) (hD : ProjDistinct x y D)
    (hcard : (p - 1) * (e + 1) + e ≤ D.card) :
    ∃ E ⊆ D, E.card = (p - 1) * (e + 1) ∧ cauchyCoeff p e x y E ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp2le : 2 ≤ p := hp.two_le
  let M := (p - 1) * (e + 1)
  let Deg := (p - 2) + p * e
  have hDeg_eq : Deg + 1 = M + e := by
    dsimp only [Deg, M]
    have h1 : (p - 1) * (e + 1) + e = (p - 1) + p * e := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc
        (p - 1) * (e + 1) + e = (p - 1) + ((p - 1) + 1) * e := by ring
        _ = (p - 1) + p * e := by rw [← hp1]
    omega
  by_contra hnone
  push Not at hnone
  rcases exists_nonzero_frobeniusBidegree_vanishing_of_all_cauchyCoeff_zero p e hp2 x y D hD hnone
    with ⟨c, hc_ne, hvan⟩
  let P : Polynomial F := ∑ j : Fin M, Polynomial.C (c j) * Polynomial.X ^ biDegExp p j.val
  have hP_coeff : ∀ j : Fin M, P.coeff (biDegExp p j.val) = c j := by
    intro j
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    · intro k _ hkj
      have hne : biDegExp p j.val ≠ biDegExp p k.val := fun h => hkj (Fin.ext (biDegExp_injective hp2le h)).symm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hc_ne
    funext j
    rw [← hP_coeff j, hP0, Polynomial.coeff_zero]
    rfl
  let D_fin := D.filter (fun i => y i ≠ 0)
  let D_inf := D.filter (fun i => y i = 0)
  have hsplit : D.card = D_fin.card + D_inf.card := by
    have hdisj : Disjoint D_fin D_inf := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1 h2
    have hunion : D_fin ∪ D_inf = D := by
      ext i; simp only [D_fin, D_inf, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hP_root : ∀ i ∈ D_fin, P.eval (x i / y i) = 0 := by
    intro i hi
    have hiD : i ∈ D := (Finset.mem_filter.mp hi).1
    have hyi : y i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hscale : y i ^ Deg * P.eval (x i / y i) =
        ∑ j : Fin M, c j * (x i ^ biDegExp p j.val * y i ^ (Deg - biDegExp p j.val)) := by
      dsimp only [P]
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        div_pow]
      have hle : biDegExp p j.val ≤ Deg := biDegExp_le hp2le j
      have hy_split : y i ^ Deg = y i ^ (Deg - biDegExp p j.val) * y i ^ biDegExp p j.val := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [mul_left_comm, hy_split, mul_assoc (y i ^ (Deg - biDegExp p j.val)),
        mul_div_cancel₀ _ (pow_ne_zero _ hyi), mul_comm (y i ^ (Deg - biDegExp p j.val))]
    have h0 := hvan i hiD
    rw [← hscale] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero Deg hyi)
  have hfin_le : D_fin.card ≤ P.natDegree := by
    have hsub : D_fin.image (fun i => x i / y i) ⊆ P.roots.toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hP_root i hi
    have hcard_img : (D_fin.image (fun i => x i / y i)).card = D_fin.card :=
      Finset.card_image_of_injOn (projDistinct_fin_injOn hD)
    calc
      D_fin.card = (D_fin.image (fun i => x i / y i)).card := hcard_img.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hD_card_ge2 : 2 ≤ D.card := by
    have : 2 ≤ M := by
      have h1 : 2 ≤ p - 1 := by omega
      have h2 : 1 ≤ e + 1 := Nat.succ_pos e
      exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul h1 h2)
    omega
  by_cases hinf : D_inf.Nonempty
  · rcases hinf with ⟨i₀, hi₀⟩
    have hi₀D : i₀ ∈ D := (Finset.mem_filter.mp hi₀).1
    have hy₀ : y i₀ = 0 := (Finset.mem_filter.mp hi₀).2
    have hx₀ : x i₀ ≠ 0 := (projDistinct_not_both_zero hD hD_card_ge2 hi₀D).resolve_right (not_not.mpr hy₀)
    have hvan₀ := hvan i₀ hi₀D
    rw [hy₀] at hvan₀
    have htop0 := top_coeff_eq_zero_of_vanish_at_inf p e hp3 c hx₀ hvan₀
    have hDeg_pos : 1 ≤ Deg := by dsimp only [Deg]; omega
    have hdeg_le : P.natDegree ≤ Deg - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkj : k = biDegExp p j.val
      · have hle := biDegExp_le hp2le j
        have heq_deg : biDegExp p j.val = Deg := by omega
        have hj_top : j = ⟨M - 1, by
            have : 0 < M := Nat.mul_pos (by omega) (Nat.succ_pos e); omega⟩ := by
          have htop_exp : biDegExp p (M - 1) = Deg := by
            have hval : M - 1 = (p - 2) + (p - 1) * e := by
              have h1 : (p - 1) * (e + 1) = (p - 1) + (p - 1) * e := by ring
              dsimp only [M]; omega
            unfold biDegExp
            rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 2 < p - 1),
              Nat.add_mul_div_left _ _ (by omega : 0 < p - 1),
              Nat.div_eq_of_lt (by omega : p - 2 < p - 1), zero_add]
          exact Fin.ext (biDegExp_injective hp2le (heq_deg.trans htop_exp.symm))
        rw [hj_top, htop0, zero_mul]
      · simp [hkj]
    have hinf_le : D_inf.card ≤ 1 := projDistinct_inf_card_le_one hD
    omega
  · have hinf0 : D_inf.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hinf)
    have hdeg_le : P.natDegree ≤ Deg := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hle := biDegExp_le hp2le j
      have hne : k ≠ biDegExp p j.val := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne]
    omega

end GeneralRootBound

section FrobeniusTwistBound

variable {F : Type*} [Field F]

/-- Frobenius power additivity: `(a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k)` in char `p`. -/
theorem add_pow_char_pow_local {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (a b : R) :
    (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

/-- Frobenius power additivity on finite sums. -/
theorem sum_pow_char_pow_local {R ι : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp : p.Prime := Fact.out
    simp [zero_pow (pow_ne_zero k hp.ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow_local p k, ih]

/-- Frobenius-twisted exponent `(j % (p - 1)) * N + (j / (p - 1))` for `N = p^(h - 1)`. -/
def twistExp (p N j : ℕ) : ℕ :=
  (j % (p - 1)) * N + (j / (p - 1))

theorem twistExp_injective {p e N : ℕ} (he : e < N) :
    Function.Injective (fun j : Fin ((p - 1) * (e + 1)) => twistExp p N j.val) := by
  intro j₁ j₂ h
  have hNpos : 0 < N := by omega
  have hd1 : j₁.val / (p - 1) < N := by
    have : j₁.val / (p - 1) < e + 1 := Nat.div_lt_of_lt_mul j₁.isLt
    omega
  have hd2 : j₂.val / (p - 1) < N := by
    have : j₂.val / (p - 1) < e + 1 := Nat.div_lt_of_lt_mul j₂.isLt
    omega
  have hmod : j₁.val / (p - 1) = j₂.val / (p - 1) := by
    have h1 := congrArg (· % N) h
    simp only [twistExp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at h1
    exact h1
  have hdiv : j₁.val % (p - 1) = j₂.val % (p - 1) := by
    have h1 := congrArg (· / N) h
    simp only [twistExp, mul_comm _ N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hd1,
      Nat.div_eq_of_lt hd2, add_zero] at h1
    exact h1
  ext
  rw [← Nat.mod_add_div j₁.val (p - 1), ← Nat.mod_add_div j₂.val (p - 1), hdiv, hmod]

theorem twistExp_le {p e N : ℕ} (hp : 2 ≤ p) (j : Fin ((p - 1) * (e + 1))) :
    twistExp p N j.val ≤ (p - 2) * N + e := by
  unfold twistExp
  have hmod : j.val % (p - 1) ≤ p - 2 := by
    have := Nat.mod_lt j.val (by omega : 0 < p - 1)
    omega
  have hdiv : j.val / (p - 1) ≤ e := by
    have := Nat.div_lt_of_lt_mul j.isLt
    omega
  have hmul : (j.val % (p - 1)) * N ≤ (p - 2) * N := Nat.mul_le_mul_right N hmod
  omega

/-- **Finite-field Frobenius-twist root bound**: over a finite field `F` with `|F| = p^h` (`h ≥ 2`),
for any `0 ≤ e < p^(h - 1)` and any projectively distinct set `D` with
`|D| ≥ (p - 2) * p^(h - 1) + e + 1`, there exists an `(p - 1)(e + 1)`-subset `E ⊆ D` with
`cauchyCoeff p e x y E ≠ 0`. -/
theorem exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist
    {m : ℕ} [Fintype F] (p h e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hq : Fintype.card F = p ^ h) (hh : 2 ≤ h) (he : e < p ^ (h - 1))
    (x y : Fin m → F) (D : Finset (Fin m)) (hD : ProjDistinct x y D)
    (hcard : (p - 2) * p ^ (h - 1) + e + 1 ≤ D.card) :
    ∃ E ⊆ D, E.card = (p - 1) * (e + 1) ∧ cauchyCoeff p e x y E ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp2le : 2 ≤ p := hp.two_le
  let M := (p - 1) * (e + 1)
  let Deg := (p - 2) + p * e
  let N := p ^ (h - 1)
  change e < N at he
  change (p - 2) * N + e + 1 ≤ D.card at hcard
  have hNpos : 0 < N := pow_pos hp.pos _
  have hpN : p * N = Fintype.card F := by
    rw [hq]
    dsimp only [N]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  by_contra hnone
  push Not at hnone
  rcases exists_nonzero_frobeniusBidegree_vanishing_of_all_cauchyCoeff_zero p e hp2 x y D hD hnone
    with ⟨c, hc_ne, hvan⟩
  let P : Polynomial F := ∑ j : Fin M, Polynomial.C (c j) * Polynomial.X ^ biDegExp p j.val
  let G : Polynomial F := ∑ j : Fin M, Polynomial.C (c j ^ N) * Polynomial.X ^ twistExp p N j.val
  have hG_coeff : ∀ j : Fin M, G.coeff (twistExp p N j.val) = c j ^ N := by
    intro j
    dsimp only [G]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    · intro k _ hkj
      have hne : twistExp p N j.val ≠ twistExp p N k.val :=
        fun h_eq => hkj (twistExp_injective he h_eq).symm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hG_ne : G ≠ 0 := by
    intro hG0
    apply hc_ne
    funext j
    have h0 : c j ^ N = 0 := by rw [← hG_coeff j, hG0, Polynomial.coeff_zero]
    by_contra hcj
    exact pow_ne_zero N hcj h0
  -- Key identity: `G.eval t = (P.eval t) ^ N` for every `t : F`.
  have hG_eval : ∀ t : F, G.eval t = (P.eval t) ^ N := by
    intro t
    dsimp only [P, G]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
      sum_pow_char_pow_local p (h - 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_pow]
    congr 1
    change t ^ ((j.val % (p - 1)) * N + (j.val / (p - 1))) =
      (t ^ ((j.val % (p - 1)) + p * (j.val / (p - 1)))) ^ N
    rw [pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
    congr 1
    have hcomm : p * (j.val / (p - 1)) * N = (p * N) * (j.val / (p - 1)) := by ring
    rw [hcomm, pow_mul, hpN, FiniteField.pow_card]
  let D_fin := D.filter (fun i => y i ≠ 0)
  let D_inf := D.filter (fun i => y i = 0)
  have hsplit : D.card = D_fin.card + D_inf.card := by
    have hdisj : Disjoint D_fin D_inf := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1 h2
    have hunion : D_fin ∪ D_inf = D := by
      ext i; simp only [D_fin, D_inf, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hG_root : ∀ i ∈ D_fin, G.eval (x i / y i) = 0 := by
    intro i hi
    have hiD : i ∈ D := (Finset.mem_filter.mp hi).1
    have hyi : y i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hP0 : P.eval (x i / y i) = 0 := by
      have hscale : y i ^ Deg * P.eval (x i / y i) =
          ∑ j : Fin M, c j * (x i ^ biDegExp p j.val * y i ^ (Deg - biDegExp p j.val)) := by
        dsimp only [P]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          div_pow]
        have hle : biDegExp p j.val ≤ Deg := biDegExp_le hp2le j
        have hy_split : y i ^ Deg = y i ^ (Deg - biDegExp p j.val) * y i ^ biDegExp p j.val := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [mul_left_comm, hy_split, mul_assoc (y i ^ (Deg - biDegExp p j.val)),
          mul_div_cancel₀ _ (pow_ne_zero _ hyi), mul_comm (y i ^ (Deg - biDegExp p j.val))]
      have h0 := hvan i hiD
      rw [← hscale] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero Deg hyi)
    rw [hG_eval, hP0, zero_pow (Nat.ne_of_gt hNpos)]
  have hfin_le : D_fin.card ≤ G.natDegree := by
    have hsub : D_fin.image (fun i => x i / y i) ⊆ G.roots.toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne]
      exact hG_root i hi
    have hcard_img : (D_fin.image (fun i => x i / y i)).card = D_fin.card :=
      Finset.card_image_of_injOn (projDistinct_fin_injOn hD)
    calc
      D_fin.card = (D_fin.image (fun i => x i / y i)).card := hcard_img.symm
      _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ G.roots.card := Multiset.toFinset_card_le G.roots
      _ ≤ G.natDegree := Polynomial.card_roots' G
  have hN_ge3 : 3 ≤ N := by
    dsimp only [N]
    have h1 : 1 ≤ h - 1 := by omega
    calc
      3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (h - 1) := Nat.pow_le_pow_right hp.pos h1
  have hD_card_ge2 : 2 ≤ D.card := by
    have : 3 ≤ (p - 2) * N := by
      have h1 : 1 ≤ p - 2 := by omega
      exact le_trans (by omega : 3 ≤ 1 * 3) (Nat.mul_le_mul h1 hN_ge3)
    omega
  by_cases hinf : D_inf.Nonempty
  · rcases hinf with ⟨i₀, hi₀⟩
    have hi₀D : i₀ ∈ D := (Finset.mem_filter.mp hi₀).1
    have hy₀ : y i₀ = 0 := (Finset.mem_filter.mp hi₀).2
    have hx₀ : x i₀ ≠ 0 := (projDistinct_not_both_zero hD hD_card_ge2 hi₀D).resolve_right (not_not.mpr hy₀)
    have hvan₀ := hvan i₀ hi₀D
    rw [hy₀] at hvan₀
    have htop0 := top_coeff_eq_zero_of_vanish_at_inf p e hp3 c hx₀ hvan₀
    have htop_twist : twistExp p N (M - 1) = (p - 2) * N + e := by
      have hval : M - 1 = (p - 2) + (p - 1) * e := by
        have h1 : (p - 1) * (e + 1) = (p - 1) + (p - 1) * e := by ring
        dsimp only [M]; omega
      unfold twistExp
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 2 < p - 1),
        Nat.add_mul_div_left _ _ (by omega : 0 < p - 1),
        Nat.div_eq_of_lt (by omega : p - 2 < p - 1), zero_add]
    have hdeg_le : G.natDegree ≤ (p - 2) * N + e - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp only [G]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkj : k = twistExp p N j.val
      · have hle := twistExp_le (N := N) hp2le j
        have hpos_deg : 1 ≤ (p - 2) * N + e := by
          have : 3 ≤ (p - 2) * N := le_trans (by omega : 3 ≤ 1 * 3) (Nat.mul_le_mul (by omega) hN_ge3)
          omega
        have heq_top : twistExp p N j.val = (p - 2) * N + e := by omega
        have hj_top : j = ⟨M - 1, by
            have : 0 < M := Nat.mul_pos (by omega) (Nat.succ_pos e); omega⟩ :=
          twistExp_injective he (heq_top.trans htop_twist.symm)
        rw [hj_top, htop0, zero_pow (Nat.ne_of_gt hNpos), zero_mul]
      · simp [hkj]
    have hinf_le : D_inf.card ≤ 1 := projDistinct_inf_card_le_one hD
    have hpos_deg : 1 ≤ (p - 2) * N + e := by
      have : 3 ≤ (p - 2) * N := le_trans (by omega : 3 ≤ 1 * 3) (Nat.mul_le_mul (by omega) hN_ge3)
      omega
    omega
  · have hinf0 : D_inf.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hinf)
    have hdeg_le : G.natDegree ≤ (p - 2) * N + e := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp only [G]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hle := twistExp_le (N := N) hp2le j
      have hne : k ≠ twistExp p N j.val := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne]
    omega

end FrobeniusTwistBound

section DegenerateRegime

variable {F : Type*} [Field F]

/-- **Degenerate regime (`e ≥ q / p`)**: over a finite field `F` with `|F| = p^h` (`h ≥ 1`),
once `p^(h - 1) ≤ e`, EVERY `M`-subset `E` of projectively distinct points has
`cauchyCoeff p e x y E = 0`, because columns `biDegExp = q` and `biDegExp = 1` coincide via
`x^q y = x y^q`. -/
theorem cauchyCoeff_eq_zero_of_ge_q_div_p
    {m : ℕ} [Fintype F] (p h e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hq : Fintype.card F = p ^ h) (hh : 1 ≤ h) (he : p ^ (h - 1) ≤ e)
    (x y : Fin m → F) (E : Finset (Fin m))
    (hEcard : E.card = (p - 1) * (e + 1)) (hE : ProjDistinct x y E) :
    cauchyCoeff p e x y E = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let M := (p - 1) * (e + 1)
  let Deg := (p - 2) + p * e
  let eqv : Fin M ≃ E := (Fintype.equivFinOfCardEq (by simp [hEcard, M])).symm
  let ι : Fin M → Fin m := fun k => (eqv k).1
  have hι_inj : Function.Injective ι := fun k₁ k₂ h => eqv.injective (Subtype.ext h)
  have hι_img : Finset.univ.image ι = E := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ι]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (eqv k).2, fun ha => ⟨eqv.symm ⟨a, ha⟩, by simp⟩⟩
  rw [cauchyCoeff_image p e x y ι hι_inj E hι_img]
  have hdet := det_frobeniusBidegree_hom p hp2 e (x ∘ ι) (y ∘ ι)
  -- Columns `j₁ = (p - 1) * p^(h - 1)` (`biDegExp = p^h`) and `j₂ = 1` (`biDegExp = 1`) agree!
  have hj1_lt : (p - 1) * p ^ (h - 1) < M := by
    dsimp only [M]
    exact Nat.mul_lt_mul_of_pos_left (by omega : p ^ (h - 1) < e + 1) (by omega)
  have hj2_lt : 1 < M := by
    dsimp only [M]
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : 1 ≤ e + 1 := Nat.succ_pos e
    exact lt_of_lt_of_le (by omega : 1 < 2 * 1) (Nat.mul_le_mul h1 h2)
  let j₁ : Fin M := ⟨(p - 1) * p ^ (h - 1), hj1_lt⟩
  let j₂ : Fin M := ⟨1, hj2_lt⟩
  have hj_ne : j₁ ≠ j₂ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j₁, j₂] at hval
    have h1 : 2 ≤ (p - 1) * p ^ (h - 1) :=
      le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (pow_pos hp.pos _))
    omega
  have hexp1 : biDegExp p j₁.val = p ^ h := by
    unfold biDegExp
    dsimp only [j₁]
    rw [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < p - 1), zero_add,
      ← pow_succ', Nat.sub_add_cancel hh]
  have hexp2 : biDegExp p j₂.val = 1 := by
    unfold biDegExp
    dsimp only [j₂]
    rw [Nat.mod_eq_of_lt (by omega : 1 < p - 1), Nat.div_eq_of_lt (by omega : 1 < p - 1),
      mul_zero, add_zero]
  have hcol_eq : ∀ i : Fin M,
      frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι) i j₁ =
        frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι) i j₂ := by
    intro i
    simp only [frobeniusBidegreeMatrix, Matrix.of_apply, Function.comp_apply, hexp1, hexp2, pow_one]
    have hph_le : p ^ h ≤ p * e := by
      rw [← Nat.sub_add_cancel hh, pow_succ']
      exact Nat.mul_le_mul_left p he
    have hph1 : 1 ≤ p ^ h := pow_pos hp.pos h
    by_cases hy0 : y (ι i) = 0
    · rw [hy0]
      have h1 : (p - 2) + p * e - p ^ h ≠ 0 := by omega
      have h2 : (p - 2) + p * e - 1 ≠ 0 := by omega
      rw [zero_pow h1, zero_pow h2, mul_zero, mul_zero]
    · have hxpow : x (ι i) ^ p ^ h = x (ι i) := by
        rw [← hq]; exact FiniteField.pow_card (x (ι i))
      have hypow : y (ι i) ^ (p ^ h - 1) = 1 := by
        rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one (y (ι i)) hy0
      have hsplit : (p - 2) + p * e - 1 = ((p - 2) + p * e - p ^ h) + (p ^ h - 1) := by
        omega
      rw [hxpow, hsplit, pow_add, hypow, mul_one]
  have hdet0 : (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι)).det = 0 :=
    Matrix.det_zero_of_column_eq hj_ne hcol_eq
  rw [hdet0] at hdet
  have hpref : ((-1 : F) ^ (e + 1) *
      ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (x (ι j) * y (ι i) - x (ι i) * y (ι j))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (projDistinct_vandermonde_ne_zero hE ι hι_inj (fun i => (eqv i).2))
  exact (mul_eq_zero.mp hdet.symm).resolve_left hpref

end DegenerateRegime

section TraceProductRankDrop

variable {F : Type*} [Field F]

/-- Absolute trace polynomial `Tr_{F_{p^h}/F_p}(T) = ∑_{i=0}^{h-1} T^{p^i}`. -/
noncomputable def tracePoly (p h : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range h, Polynomial.X ^ (p ^ i)

theorem tracePoly_monic (p h : ℕ) (hp : 2 ≤ p) (hh : 1 ≤ h) :
    (tracePoly (F := F) p h).Monic := by
  have hsplit : tracePoly (F := F) p h =
      (∑ i ∈ Finset.range (h - 1), Polynomial.X ^ (p ^ i)) + Polynomial.X ^ (p ^ (h - 1)) := by
    unfold tracePoly
    conv_lhs => rw [← Nat.sub_add_cancel hh, Finset.sum_range_succ]
  rw [hsplit]
  refine (Polynomial.monic_X_pow (p ^ (h - 1))).add_of_right ?_
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  rw [Polynomial.degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by omega : 1 < p) (Finset.mem_range.mp hi))

theorem tracePoly_natDegree (p h : ℕ) (hp : 2 ≤ p) (hh : 1 ≤ h) :
    (tracePoly (F := F) p h).natDegree = p ^ (h - 1) := by
  have hsplit : tracePoly (F := F) p h =
      (∑ i ∈ Finset.range (h - 1), Polynomial.X ^ (p ^ i)) + Polynomial.X ^ (p ^ (h - 1)) := by
    unfold tracePoly
    conv_lhs => rw [← Nat.sub_add_cancel hh, Finset.sum_range_succ]
  rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow _
  · rw [Polynomial.natDegree_X_pow]
    have hdeg_lt : (∑ i ∈ Finset.range (h - 1), (Polynomial.X : Polynomial F) ^ (p ^ i)).degree <
        (p ^ (h - 1) : ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by omega : 1 < p) (Finset.mem_range.mp hi))
    by_cases h0 : (∑ i ∈ Finset.range (h - 1), (Polynomial.X : Polynomial F) ^ (p ^ i)) = 0
    · rw [h0, Polynomial.natDegree_zero]; exact pow_pos (by omega) _
    · rw [Polynomial.degree_eq_natDegree h0] at hdeg_lt
      exact_mod_cast hdeg_lt

theorem tracePoly_eval_pow_p [Fintype F] (p h : ℕ) [Fact p.Prime] [CharP F p]
    (hq : Fintype.card F = p ^ h) (hh : 1 ≤ h) (t : F) :
    ((tracePoly (F := F) p h).eval t) ^ p = (tracePoly (F := F) p h).eval t := by
  unfold tracePoly
  rw [Polynomial.eval_finsetSum]
  have hsum : (∑ i ∈ Finset.range h, (Polynomial.X ^ (p ^ i)).eval t) ^ p =
      ∑ i ∈ Finset.range h, ((Polynomial.X ^ (p ^ i)).eval t) ^ p := by
    simpa [pow_one] using sum_pow_char_pow_local p 1 (Finset.range h) (fun i => (Polynomial.X ^ (p ^ i)).eval t)
  rw [hsum]
  have hrhs : ∑ i ∈ Finset.range h, ((Polynomial.X ^ (p ^ i)).eval t) ^ p =
      ∑ i ∈ Finset.range h, t ^ (p ^ (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← pow_mul, pow_succ]
  rw [hrhs]
  have hlhs : ∑ i ∈ Finset.range h, (Polynomial.X ^ (p ^ i)).eval t =
      ∑ i ∈ Finset.range h, t ^ (p ^ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hlhs]
  have h1 : ∑ i ∈ Finset.range h, t ^ (p ^ (i + 1)) =
      (∑ i ∈ Finset.range (h - 1), t ^ (p ^ (i + 1))) + t ^ (p ^ h) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, Finset.sum_range_succ]
    rw [Nat.sub_add_cancel hh]
  have h2 : ∑ i ∈ Finset.range h, t ^ (p ^ i) =
      t ^ (p ^ 0) + ∑ i ∈ Finset.range (h - 1), t ^ (p ^ (i + 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh]
    rw [Nat.sub_add_cancel hh]
    cases h with
    | zero => omega
    | succ h' =>
      rw [Finset.sum_range_succ']
      simp [add_comm]
  rw [h1, h2, ← hq, FiniteField.pow_card, pow_zero, pow_one, add_comm]

private theorem natCast_eq_of_lt (p : ℕ) [CharP F p]
    {a b : ℕ} (ha : a < p) (hb : b < p) (hab : (a : F) = (b : F)) : a = b := by
  rcases le_total a b with h | h
  · have h0 : ((b - a : ℕ) : F) = 0 := by rw [Nat.cast_sub h, hab, sub_self]
    have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff F p (b - a)).mp h0
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have h0 : ((a - b : ℕ) : F) = 0 := by rw [Nat.cast_sub h, hab, sub_self]
    have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff F p (a - b)).mp h0
    have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

theorem mem_primeField_of_pow_p_eq (p : ℕ) [Fact p.Prime] [CharP F p]
    {a : F} (ha : a ^ p = a) :
    ∃ c < p, a = (c : F) := by
  classical
  have hp : p.Prime := Fact.out
  let Q : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial F => f.coeff p) h0
    have hpne : p ≠ 1 := hp.ne_one
    simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, hpne.symm] at hcoeff
  have hQ_deg : Q.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
    exact max_le le_rfl hp.one_le
  let primeImg : Finset F := (Finset.range p).image (Nat.cast : ℕ → F)
  have hprime_card : primeImg.card = p := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range p
    · intro x hx y hy hxy
      exact natCast_eq_of_lt p (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) hxy
  have hcast_pow : ∀ n : ℕ, ((n : F)) ^ p = (n : F) := fun n => by
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  have hprime_sub : primeImg ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact hcast_pow c
  have hroots_eq : Q.roots.toFinset = primeImg := by
    refine (Finset.eq_of_subset_of_card_le hprime_sub ?_).symm
    calc
      Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p := hQ_deg
      _ = primeImg.card := hprime_card.symm
  have ha_mem : a ∈ primeImg := by
    rw [← hroots_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, ha]
  rcases Finset.mem_image.mp ha_mem with ⟨c, hc, rfl⟩
  exact ⟨c, Finset.mem_range.mp hc, rfl⟩

/-- Every fiber `{t ∈ F | Tr(t) = c}` (`c < p`) has exact size `p^(h - 1)`. -/
theorem traceFiber_card [DecidableEq F] [Fintype F] (p h : ℕ) [Fact p.Prime] [CharP F p]
    (hq : Fintype.card F = p ^ h) (hh : 1 ≤ h) (c : ℕ) (hc : c < p) :
    (Finset.univ.filter fun t : F => (tracePoly (F := F) p h).eval t = (c : F)).card =
      p ^ (h - 1) := by
  have hp : p.Prime := Fact.out
  let fiber : ℕ → Finset F := fun a =>
    Finset.univ.filter fun t : F => (tracePoly (F := F) p h).eval t = (a : F)
  have htr_monic : (tracePoly (F := F) p h).Monic := tracePoly_monic p h hp.two_le hh
  have hle : ∀ a ∈ Finset.range p, (fiber a).card ≤ p ^ (h - 1) := by
    intro a _
    let Q := tracePoly (F := F) p h - Polynomial.C (a : F)
    have hlt : (Polynomial.C (a : F)).degree < (tracePoly (F := F) p h).degree := by
      rw [Polynomial.degree_eq_natDegree htr_monic.ne_zero, tracePoly_natDegree p h hp.two_le hh]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (pow_pos hp.pos _))
    have hQ_monic : Q.Monic := htr_monic.sub_of_left hlt
    have hQ_deg : Q.natDegree = p ^ (h - 1) := by
      have h1 := Polynomial.degree_sub_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
        Polynomial.degree_eq_natDegree htr_monic.ne_zero,
        tracePoly_natDegree p h hp.two_le hh] at h1
      exact WithBot.coe_injective h1
    have hsub : fiber a ⊆ Q.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_monic.ne_zero, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
      exact (Finset.mem_filter.mp ht).2
    calc
      (fiber a).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = p ^ (h - 1) := hQ_deg
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range p) : Set ℕ) fiber := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (fiber a₁) (fiber a₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have heq : (a₁ : F) = (a₂ : F) :=
      (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
    exact hne (natCast_eq_of_lt p (Finset.mem_range.mp ha₁) (Finset.mem_range.mp ha₂) heq)
  have hunion : (Finset.range p).biUnion fiber = Finset.univ := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, fiber,
      Finset.mem_filter, true_and]
    exact mem_primeField_of_pow_p_eq p (tracePoly_eval_pow_p p h hq hh t)
  have hsum : ∑ a ∈ Finset.range p, (fiber a).card = ∑ _a ∈ Finset.range p, p ^ (h - 1) := by
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, hq, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← pow_succ', Nat.sub_add_cancel hh]
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum c (Finset.mem_range.mpr hc)

/-- **Sharp `p ≥ 5` trace-product rank drop**: for every prime `p ≥ 5`, `h ≥ 3`, `1 ≤ r ≤ p - 2`,
and `r * p^(h - 2) ≤ e`, there exists a set of `r * p^(h - 1) + 1` projectively distinct points
in `PG(1, F)` (the point `∞` together with `r` trace fibers) on which EVERY `(p - 1)(e + 1)`-subset
has `cauchyCoeff = 0`. -/
theorem exists_trace_product_zero_locus
    [Fintype F] (p h r e : ℕ) [Fact p.Prime] [CharP F p]
    (hq : Fintype.card F = p ^ h) (hp5 : 5 ≤ p) (hh3 : 3 ≤ h)
    (hr1 : 1 ≤ r) (hrp : r ≤ p - 2) (hre : r * p ^ (h - 2) ≤ e) :
    ∃ x y : Fin (r * p ^ (h - 1) + 1) → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin (r * p ^ (h - 1) + 1)),
        E.card = (p - 1) * (e + 1) → cauchyCoeff p e x y E = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp2le : 2 ≤ p := hp.two_le
  have hh1 : 1 ≤ h := by omega
  let M := (p - 1) * (e + 1)
  let Deg := (p - 2) + p * e
  let fiber : ℕ → Finset F := fun c =>
    Finset.univ.filter fun t : F => (tracePoly (F := F) p h).eval t = (c : F)
  let U : Finset F := (Finset.range r).biUnion fiber
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range r) : Set ℕ) fiber := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (fiber a₁) (fiber a₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have heq : (a₁ : F) = (a₂ : F) :=
      (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
    have ha1 : a₁ < p := lt_of_lt_of_le (Finset.mem_range.mp ha₁) (by omega)
    have ha2 : a₂ < p := lt_of_lt_of_le (Finset.mem_range.mp ha₂) (by omega)
    exact hne (natCast_eq_of_lt p ha1 ha2 heq)
  have hU_card : U.card = r * p ^ (h - 1) := by
    rw [Finset.card_biUnion hdisj]
    have hcongr : ∑ c ∈ Finset.range r, (fiber c).card = ∑ _c ∈ Finset.range r, p ^ (h - 1) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      exact traceFiber_card p h hq hh1 c (lt_of_lt_of_le (Finset.mem_range.mp hc) (by omega))
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  let eqvU : Fin (r * p ^ (h - 1)) ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
  -- Build `r * p^(h - 1) + 1` projectively distinct points: `0 ↦ (1, 0)` and `i.succ ↦ (eqvU i, 1)`.
  let x : Fin (r * p ^ (h - 1) + 1) → F := Fin.cases 1 (fun i => (eqvU i).1)
  let y : Fin (r * p ^ (h - 1) + 1) → F := Fin.cases 0 (fun _ => 1)
  have hPD : ProjDistinct x y Finset.univ := by
    intro a _ b _ hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (hab rfl)
      | succ j => simp [x, y]
    | succ i =>
      cases b using Fin.cases with
      | zero => simp [x, y]
      | succ j =>
        simp only [x, y, Fin.cases_succ, mul_one]
        intro h0
        have heq : (eqvU j).1 = (eqvU i).1 := sub_eq_zero.mp h0
        have hij : j = i := eqvU.injective (Subtype.ext heq)
        exact hab (congrArg Fin.succ hij.symm)
  -- Define `f = ∏ c < r, (tracePoly p h - C c)` and check its support lies in the bidegree grid!
  let f : Polynomial F := ∏ c ∈ Finset.range r, (tracePoly (F := F) p h - Polynomial.C (c : F))
  have htr_monic : (tracePoly (F := F) p h).Monic := tracePoly_monic p h hp2le hh1
  have hlin_monic : ∀ c : ℕ, (tracePoly (F := F) p h - Polynomial.C (c : F)).Monic := fun c => by
    have hlt : (Polynomial.C (c : F)).degree < (tracePoly (F := F) p h).degree := by
      rw [Polynomial.degree_eq_natDegree htr_monic.ne_zero, tracePoly_natDegree p h hp2le hh1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (pow_pos hp.pos _))
    exact htr_monic.sub_of_left hlt
  have hlin_deg : ∀ c : ℕ, (tracePoly (F := F) p h - Polynomial.C (c : F)).natDegree = p ^ (h - 1) :=
    fun c => by
      have hlt : (Polynomial.C (c : F)).degree < (tracePoly (F := F) p h).degree := by
        rw [Polynomial.degree_eq_natDegree htr_monic.ne_zero, tracePoly_natDegree p h hp2le hh1]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (pow_pos hp.pos _))
      have h1 := Polynomial.degree_sub_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_eq_natDegree (hlin_monic c).ne_zero,
        Polynomial.degree_eq_natDegree htr_monic.ne_zero,
        tracePoly_natDegree p h hp2le hh1] at h1
      exact WithBot.coe_injective h1
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic _ _ (fun c _ => hlin_monic c)
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  -- Coefficients of `∏ c < k, (Tr - c)` vanish outside `{d | d % p ≤ k ∧ d / p ≤ k * p^(h - 2)}`.
  have hcoeff_zero : ∀ k ≤ r, ∀ d : ℕ,
      ¬ (d % p ≤ k ∧ d / p ≤ k * p ^ (h - 2)) →
      (∏ c ∈ Finset.range k, (tracePoly (F := F) p h - Polynomial.C (c : F))).coeff d = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro d hd
      simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
      split_ifs with h0
      · subst h0; exfalso; apply hd; simp
      · rfl
    | succ k ih =>
      intro d hd
      rw [Finset.prod_range_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pair hpair => ?_
      have hsum : pair.1 + pair.2 = d := Finset.mem_antidiagonal.mp hpair
      by_cases h1 : pair.1 % p ≤ k ∧ pair.1 / p ≤ k * p ^ (h - 2)
      · have hx2_zero : pair.2 ≠ 0 := by
          intro h20
          apply hd
          rw [← hsum, h20, add_zero]
          refine ⟨by omega, le_trans h1.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
        have hx2_pow : ∀ i < h, pair.2 ≠ p ^ i := by
          intro i hi h2p
          apply hd
          rw [← hsum, h2p]
          cases i with
          | zero =>
            simp only [pow_zero]
            have h1lt : pair.1 % p + 1 < p := by omega
            have hmod_add : (pair.1 + 1) % p = pair.1 % p + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt h1lt]
            have hdiv_add : (pair.1 + 1) / p = pair.1 / p := by
              have hq' := Nat.div_add_mod pair.1 p
              have h1eq : pair.1 + 1 = p * (pair.1 / p) + (pair.1 % p + 1) := by omega
              rw [h1eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h1lt, add_zero]
            refine ⟨by omega, ?_⟩
            rw [hdiv_add]
            exact le_trans h1.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))
          | succ i' =>
            have hpi : p ^ (i' + 1) = p * p ^ i' := by rw [pow_succ']
            have hpow_le : p ^ i' ≤ p ^ (h - 2) := Nat.pow_le_pow_right hp.pos (by omega)
            rw [hpi, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos]
            refine ⟨by omega, ?_⟩
            calc
              pair.1 / p + p ^ i' ≤ k * p ^ (h - 2) + p ^ (h - 2) := Nat.add_le_add h1.2 hpow_le
              _ = (k + 1) * p ^ (h - 2) := by ring
        have hc2 : (tracePoly (F := F) p h - Polynomial.C (k : F)).coeff pair.2 = 0 := by
          rw [Polynomial.coeff_sub, tracePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C]
          have hs0 : ∑ i ∈ Finset.range h,
              ((Polynomial.X : Polynomial F) ^ (p ^ i)).coeff pair.2 = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Polynomial.coeff_X_pow]
            simp [hx2_pow i (Finset.mem_range.mp hi)]
          rw [hs0]
          simp [hx2_zero]
        rw [hc2, mul_zero]
      · rw [ih (by omega) pair.1 h1, zero_mul]
  -- Coefficients `c j := f.coeff (biDegExp p j.val)` represent `f` in the bidegree basis.
  let c : Fin M → F := fun j => f.coeff (biDegExp p j.val)
  have hf_repr : f = ∑ j : Fin M, Polynomial.C (c j) * Polynomial.X ^ biDegExp p j.val := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n % p ≤ r ∧ n / p ≤ r * p ^ (h - 2)
    · have hmod_ne : n % p ≠ p - 1 := by omega
      have hle_deg : n ≤ Deg := by
        have hq' := Nat.div_add_mod n p
        have hmul : p * (n / p) ≤ p * e :=
          Nat.mul_le_mul_left p (le_trans hn.2 hre)
        dsimp only [Deg]; omega
      let j₀ : Fin M := biDegInv hp2le n hle_deg hmod_ne
      have hj₀_exp : biDegExp p j₀.val = n := biDegExp_biDegInv hp2le n hle_deg hmod_ne
      rw [Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [c, hj₀_exp]
      · intro j _ hjj₀
        have hne : n ≠ biDegExp p j.val :=
          fun h => hjj₀ (Fin.ext (biDegExp_injective hp2le (h.symm.trans hj₀_exp.symm)))
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    · have hf0 : f.coeff n = 0 := hcoeff_zero r le_rfl n hn
      rw [hf0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · dsimp only [c]; rw [← h, hf0, mul_one]
      · rw [mul_zero]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hf_ne
    rw [hf_repr, hc0]
    simp
  -- Top coefficient `c ⟨M - 1, _⟩ = 0` because `f.natDegree = r * p^(h - 1) ≤ p * e < Deg`.
  have hf_deg_lt : f.natDegree < Deg := by
    have hdeg_f : f.natDegree = r * p ^ (h - 1) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => hlin_monic c)]
      have hcongr : ∑ c ∈ Finset.range r,
          (tracePoly (F := F) p h - Polynomial.C (c : F)).natDegree =
          ∑ _c ∈ Finset.range r, p ^ (h - 1) :=
        Finset.sum_congr rfl fun c _ => hlin_deg c
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hdeg_f]
    have hrp1 : r * p ^ (h - 1) = p * (r * p ^ (h - 2)) := by
      have hpow : p ^ (h - 1) = p * p ^ (h - 2) := by
        rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
      rw [hpow]; ring
    have hle_pe : r * p ^ (h - 1) ≤ p * e := by
      rw [hrp1]; exact Nat.mul_le_mul_left p hre
    dsimp only [Deg]; omega
  have hvan_all : ∀ a : Fin (r * p ^ (h - 1) + 1),
      ∑ j : Fin M, c j * (x a ^ biDegExp p j.val * y a ^ (Deg - biDegExp p j.val)) = 0 := by
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · -- At `a = 0`, `(x 0, y 0) = (1, 0)`. Every term has `Deg - biDegExp > 0` OR `c j = 0`.
      simp only [x, y, Fin.cases_zero, one_pow, one_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases htop : biDegExp p j.val = Deg
      · have hc0 : c j = 0 := by
          dsimp only [c]
          rw [htop]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hf_deg_lt
        rw [hc0, zero_mul]
      · have hle := biDegExp_le hp2le j
        have hpos : Deg - biDegExp p j.val ≠ 0 := by omega
        rw [zero_pow hpos, mul_zero]
    · -- At `a = i.succ`, `(x a, y a) = ((eqvU i).1, 1)` where `(eqvU i).1 ∈ U`.
      simp only [x, y, Fin.cases_succ, one_pow, mul_one]
      have heval : (∑ j : Fin M, c j * (eqvU i).1 ^ biDegExp p j.val) = f.eval (eqvU i).1 := by
        conv_rhs => rw [hf_repr]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [heval]
      rcases Finset.mem_biUnion.mp (eqvU i).2 with ⟨c₀, hc₀, ht⟩
      dsimp only [f]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hc₀ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
      exact (Finset.mem_filter.mp ht).2
  -- Conclude `cauchyCoeff p e x y E = 0` for every `M`-subset `E`!
  refine ⟨x, y, hPD, fun E hEcard => ?_⟩
  let eqvE : Fin M ≃ E := (Fintype.equivFinOfCardEq (by simp [hEcard, M])).symm
  let ι : Fin M → Fin (r * p ^ (h - 1) + 1) := fun k => (eqvE k).1
  have hι_inj : Function.Injective ι := fun k₁ k₂ h => eqvE.injective (Subtype.ext h)
  have hι_img : Finset.univ.image ι = E := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ι]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (eqvE k).2, fun ha => ⟨eqvE.symm ⟨a, ha⟩, by simp⟩⟩
  rw [cauchyCoeff_image p e x y ι hι_inj E hι_img]
  have hmul_zero : (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι)).mulVec c = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, frobeniusBidegreeMatrix, Matrix.of_apply,
      Function.comp_apply, Pi.zero_apply]
    have h0 := hvan_all (ι k)
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdet0 : (frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι)).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := frobeniusBidegreeMatrix p e (x ∘ ι) (y ∘ ι))).mp
      ⟨c, hc_ne, hmul_zero⟩
  have hdet := det_frobeniusBidegree_hom p hp2 e (x ∘ ι) (y ∘ ι)
  rw [hdet0] at hdet
  have hpref : ((-1 : F) ^ (e + 1) *
      ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (x (ι j) * y (ι i) - x (ι i) * y (ι j))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (projDistinct_vandermonde_ne_zero hPD ι hι_inj (fun _ => Finset.mem_univ _))
  exact (mul_eq_zero.mp hdet.symm).resolve_left hpref

/-- Concrete instantiation for `F_125` (`p = 5, h = 3, r = 3, e = 15`): 76 distinct points of
`PG(1, 125)` on which every 64-subset has `cauchyCoeff = 0` (exceeding `|D| = 70` at `k = 57`). -/
theorem trace_product_zero_locus_F125 [Fintype F] [CharP F 5] (hq : Fintype.card F = 5 ^ 3) :
    ∃ x y : Fin 76 → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin 76), E.card = 64 → cauchyCoeff 5 15 x y E = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using exists_trace_product_zero_locus (F := F) 5 3 3 15 hq (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete instantiation for `F_343` (`p = 7, h = 3, r = 4, e = 29`): 197 distinct points of
`PG(1, 343)` on which every 180-subset has `cauchyCoeff = 0` (exceeding `|D| = 186` at `k = 159`). -/
theorem trace_product_zero_locus_F343 [Fintype F] [CharP F 7] (hq : Fintype.card F = 7 ^ 3) :
    ∃ x y : Fin 197 → F,
      ProjDistinct x y Finset.univ ∧
      ∀ E : Finset (Fin 197), E.card = 180 → cauchyCoeff 7 29 x y E = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using exists_trace_product_zero_locus (F := F) 7 3 4 29 hq (by decide) (by decide)
    (by decide) (by decide) (by decide)

end TraceProductRankDrop

end TruthMines.FrobeniusBidegreeNrcBarrier
