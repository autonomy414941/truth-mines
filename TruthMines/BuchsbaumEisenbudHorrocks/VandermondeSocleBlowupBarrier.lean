import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TruthMines.BuchsbaumEisenbudHorrocks.UniformizerTransferAndBockstein

/-!
# Vandermonde–Gorenstein Mod-Two Socle Blowup Barrier for Mixed-Characteristic Total Rank

In mixed characteristic `(0, 2)`, reducing a finite-length quotient `M = R / I` modulo the
uniformizer `π = 2` yields the characteristic-two special fiber `M / 2M`. A natural strategy to
upgrade VandeBogert–Walker's `2^(c - 1)` mod-`2` lower bound toward `2^c` in codimension `c = 4`
is to bound the mixed-characteristic Betti numbers from below by invariants of the special fiber
`M / 2M`, such as its socle dimension `dim_k Soc(M / 2M)` or the minimal generator count of the
special-fiber relation module.

This module establishes a sharp **unbounded divergence barrier** between mixed-characteristic
free resolutions and special-fiber socle invariants in codimension `c = 4`:

1. **Nilpotent Perturbation Regularity & Constant-Rank Koszul Resolution
   (`nilpotentPerturbation_mul_injective`, `regularSequence_koszulResolution`,
   `twistedUniformizer_koszul_totalRank`, `threeVarTwistedUniformizer_totalRank_eq_sixteen`)**:
   Whenever `π` is regular on a commutative ring `Q` and `u^N = 0` in `Q`, `π - u` remains regular
   on `Q` via `(π - u) ∑_{j < N} π^(N - 1 - j) u^j = π^N`. Consequently, for any integral domain or
   `π`-torsion-free base ring `B` (such as `B = ℤ` with `π = 2`), any `s ≥ 1`, and any
   zero-constant-term polynomial `f̃_s ∈ B[x, y, z]`, the twisted sequence
   `(x^(2s + 1), y^(2s + 1), z^(2s + 1), π - f̃_s)`
   is a regular sequence of length `4` in `B[x, y, z]`, resolved minimally with respect to
   `(π, x, y, z)` by an explicit iterated-cone Koszul free resolution of **constant total Betti
   rank `2^4 = 16`**, completely independent of `s`.
2. **Vandermonde–Hankel Gram Factorization (`vandermondeHankelMatrix_eq_transpose_mul`,
   `vandermondeHankelMatrix_det_ne_zero`)**:
   Over any field `k` (including `char(k) = 2`) with an element `τ ∈ k` whose powers
   `τ^0, ..., τ^(s(s + 1))` are pairwise distinct, the degree-`4s` Macaulay-dual polynomial `f_s`
   associated to point evaluations at `(τ^r, τ^((s + 1) r), 1)` (`0 ≤ r < (s + 1)(s + 2) / 2`)
   induces a multiplication map `(A_s)_s → (A_s)_{5s}` inside the truncated Gorenstein cube algebra
   `A_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1))` whose matrix is the symmetric Gram
   square `H_s = E_sᵀ E_s` of a transposed Vandermonde matrix `E_s`, with
   `det(H_s) = (det E_s)^2 ≠ 0`.
3. **Unbounded Special-Fiber Socle Blowup (`vandermondeSocle_finrank_ge`,
   `charTwo_vandermondeSocle_unbounded`,
   `mixedCharTwistedLift_constantRank_vs_modTwoSocleBlowup`)**:
   Invertibility of `H_s` forces `(A_s)_{5s} ⊆ (f_s)` inside `A_s`, so the entire degree-`(5s - 1)`
   graded piece of the special fiber `Q_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)`
   annihilates `(x, y, z)` and embeds into `Soc(Q_s)`. By rank-nullity between
   `dim_k (A_s)_{5s - 1} = (s + 2)(s + 3) / 2` and `dim_k (A_s)_{s - 1} = s(s + 1) / 2`, we obtain
   `dim_k Soc(Q_s) ≥ 2s + 3` for all `s ≥ 1` (instantiated unconditionally in characteristic `2`
   over `k = RatFunc (ZMod 2)`), diverging to `∞` while the mixed-characteristic `(0, 2)` lift over
   `ℤ[x, y, z]` maintains constant total Betti rank `16`.
-/

set_option autoImplicit false

namespace TruthMines.BuchsbaumEisenbudHorrocks

open scoped BigOperators

/-! ### Part I: Nilpotent Perturbation Regularity and Iterated-Cone Koszul Resolutions -/

section NilpotentPerturbation

variable {Q : Type*} [CommRing Q]

private lemma geom_sub_telescope (π u : Q) :
    ∀ N : ℕ,
      (π - u) * (∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j) + u ^ N = π ^ N
  | 0 => by simp
  | N + 1 => by
      have ih := geom_sub_telescope π u N
      rw [Finset.sum_range_succ]
      have hterm :
          ∑ j ∈ Finset.range N, π ^ (N + 1 - 1 - j) * u ^ j =
            π * ∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : N + 1 - 1 - j = (N - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hlast : N + 1 - 1 - N = 0 := by omega
      rw [hterm, hlast, pow_zero, one_mul]
      calc
        (π - u) * (π * ∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j + u ^ N) + u ^ (N + 1)
            = π * ((π - u) * (∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j) + u ^ N) -
                u * u ^ N + u ^ (N + 1) := by ring
        _ = π * π ^ N - u ^ (N + 1) + u ^ (N + 1) := by rw [ih, pow_succ']
        _ = π ^ (N + 1) := by rw [← pow_succ']; ring

private lemma pow_mul_eq_zero_imp {π : Q} (hπ : ∀ q : Q, π * q = 0 → q = 0) :
    ∀ (N : ℕ) (q : Q), π ^ N * q = 0 → q = 0
  | 0, q, hq => by simpa using hq
  | N + 1, q, hq => by
      apply pow_mul_eq_zero_imp hπ N q
      apply hπ (π ^ N * q)
      calc
        π * (π ^ N * q) = π ^ (N + 1) * q := by rw [pow_succ']; ring
        _ = 0 := hq

/-- **Nilpotent Perturbation Regularity**: if multiplication by `π` is injective on `Q` and
`u ^ N = 0`, then multiplication by `π - u` is injective on `Q`. -/
theorem nilpotentPerturbation_mul_injective {π u : Q} {N : ℕ}
    (hπ : ∀ q : Q, π * q = 0 → q = 0) (hu : u ^ N = 0) :
    ∀ q : Q, (π - u) * q = 0 → q = 0 := by
  intro q hq
  apply pow_mul_eq_zero_imp hπ N q
  have htel := geom_sub_telescope π u N
  rw [hu, add_zero] at htel
  calc
    π ^ N * q = ((π - u) * ∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j) * q := by rw [← htel]
    _ = (∑ j ∈ Finset.range N, π ^ (N - 1 - j) * u ^ j) * ((π - u) * q) := by ring
    _ = 0 := by rw [hq, mul_zero]

/-- **Nilpotent Perturbation Regularity Modulo an Ideal**: if `π` is regular modulo `J` and
`u ^ N ∈ J`, then `π - u` is regular modulo `J`. -/
theorem nilpotentPerturbation_regular_mod_ideal {A : Type*} [CommRing A]
    {J : Ideal A} {π u : A} {N : ℕ}
    (hπ : ∀ a : A, π * a ∈ J → a ∈ J) (hu : u ^ N ∈ J) :
    ∀ a : A, (π - u) * a ∈ J → a ∈ J := by
  intro a ha
  have hπ_quot : ∀ q : A ⧸ J, (Ideal.Quotient.mk J π) * q = 0 → q = 0 := by
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨b, rfl⟩
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hπ b hq
  have hu_quot : (Ideal.Quotient.mk J u) ^ N = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hu
  have hq : ((Ideal.Quotient.mk J π) - (Ideal.Quotient.mk J u)) * (Ideal.Quotient.mk J a) = 0 := by
    rw [← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have ha_zero := nilpotentPerturbation_mul_injective hπ_quot hu_quot (Ideal.Quotient.mk J a) hq
  exact Ideal.Quotient.eq_zero_iff_mem.mp ha_zero

end NilpotentPerturbation

section IteratedConeKoszulResolution

variable {A : Type*} [CommRing A]

/-- Regularity of a finite sequence `r : Fin m → A` in an arbitrary commutative ring `A`:
each `r j` is regular modulo the ideal generated by `{r i | i < j}`. -/
def IsRegularSequence {m : ℕ} (r : Fin m → A) : Prop :=
  ∀ (j : Fin m) (a : A),
    r j * a ∈ Ideal.span (Set.image r { i : Fin m | i.val < j.val }) →
      a ∈ Ideal.span (Set.image r { i : Fin m | i.val < j.val })

private lemma isRegularSequence_init {m : ℕ} {r : Fin (m + 1) → A}
    (hreg : IsRegularSequence r) :
    IsRegularSequence (r ∘ Fin.castSucc) := by
  intro j a ha
  have hset : Set.image (r ∘ Fin.castSucc) { i : Fin m | i.val < j.val } =
      Set.image r { i : Fin (m + 1) | i.val < (Fin.castSucc j).val } := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.castSucc i, hi, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k.val, lt_trans hk j.isLt⟩, hk, by congr 1⟩
  rw [hset] at ha ⊢
  exact hreg (Fin.castSucc j) a ha

private lemma isRegularSequence_last {m : ℕ} {r : Fin (m + 1) → A}
    (hreg : IsRegularSequence r) (a : A)
    (ha : r (Fin.last m) * a ∈ Ideal.span (Set.range (r ∘ Fin.castSucc))) :
    a ∈ Ideal.span (Set.range (r ∘ Fin.castSucc)) := by
  have hset : Set.range (r ∘ Fin.castSucc) =
      Set.image r { i : Fin (m + 1) | i.val < (Fin.last m).val } := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq, Fin.val_last]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castSucc i, i.isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k.val, hk⟩, by congr 1⟩
  rw [hset] at ha ⊢
  exact hreg (Fin.last m) a ha

/-- The rank-one degree-zero free complex `0 → A → 0`. -/
def unitBoundedFreeComplex (A : Type*) [CommRing A] : BoundedFreeComplex A where
  rank
    | 0 => 1
    | _ + 1 => 0
  diff _ := 0
  diff_comp_diff _ := LinearMap.zero_comp 0

/-- All-characteristic Koszul free complex of a finite sequence `r : Fin m → A`, constructed as the
`m`-fold iterated scalar mapping cone of `unitBoundedFreeComplex A`. -/
def iteratedScalarCone : ∀ {m : ℕ}, (Fin m → A) → BoundedFreeComplex A
  | 0, _ => unitBoundedFreeComplex A
  | m + 1, r => (iteratedScalarCone (r ∘ Fin.castSucc)).scalarCone (r (Fin.last m))

private def idealQuotEquivOfEq {I J : Ideal A} (h : I = J) :
    (A ⧸ I) ≃ₗ[A] (A ⧸ J) :=
  h ▸ LinearEquiv.refl A (A ⧸ I)

private noncomputable def coneZerothHomologyEquiv (u : A) (J : Ideal A)
    {C : BoundedFreeComplex A} (e : C.zerothHomology ≃ₗ[A] (A ⧸ J)) :
    (C.scalarCone u).zerothHomology ≃ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) := by
  let q : (Fin (C.rank 0) → A) →ₗ[A] (A ⧸ J) :=
    e.toLinearMap.comp (Submodule.mkQ (LinearMap.range (C.diff 0)))
  let πu : (A ⧸ J) →ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) :=
    Submodule.factor (le_sup_right : J ≤ Ideal.span ({u} : Set A) ⊔ J)
  let Q : (Fin ((C.scalarCone u).rank 0) → A) →ₗ[A] (A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) :=
    πu.comp q
  have hq_surj : Function.Surjective q :=
    e.surjective.comp (Submodule.Quotient.mk_surjective _)
  have hQ_surj : Function.Surjective Q := by
    intro y; rcases Submodule.Quotient.mk_surjective _ y with ⟨a, rfl⟩
    rcases hq_surj (Submodule.Quotient.mk a) with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change πu (q v) = Submodule.Quotient.mk a
    rw [hv]
    rfl
  have hQ_ker : LinearMap.ker Q = LinearMap.range ((C.scalarCone u).diff 0) := by
    ext v
    let vBase : Fin (C.rank 0) → A := v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      rcases Submodule.Quotient.mk_surjective J (q vBase) with ⟨a, ha⟩
      have ha_sup : a ∈ Ideal.span ({u} : Set A) ⊔ J := by
        have hmk : (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) = 0 := by
          calc
            (Submodule.Quotient.mk a : A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) =
                πu (Submodule.Quotient.mk a) := rfl
            _ = πu (q vBase) := by rw [ha]
            _ = 0 := hv
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk
      rw [Submodule.mem_sup] at ha_sup
      rcases ha_sup with ⟨yu, hyu, zj, hzj, rfl⟩
      rw [Ideal.mem_span_singleton] at hyu
      rcases hyu with ⟨c, rfl⟩
      rcases hq_surj (Submodule.Quotient.mk c) with ⟨wR, hwR⟩
      have hdiff : q (vBase - u • wR) = 0 := by
        rw [map_sub, LinearMap.map_smul, ← ha, hwR, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        have hsub : u * c + zj - u * c = zj := by ring
        rwa [hsub]
      have hmk_zero : (Submodule.Quotient.mk (vBase - u • wR) : C.zerothHomology) = 0 :=
        e.injective (hdiff.trans (map_zero e).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hmk_zero
      rcases hmk_zero with ⟨wL, hwL⟩
      refine ⟨BoundedFreeComplex.joinBlock wL wR, ?_⟩
      change C.diff 0 (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock wL wR)) +
        u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock wL wR) = vBase
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        hwL, sub_add_cancel]
    · rintro ⟨w, rfl⟩
      change πu (q (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w) +
        u • BoundedFreeComplex.rightBlock _ _ w)) = 0
      rw [map_add, LinearMap.map_smul]
      have hd : q (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w)) = 0 := by
        change e (Submodule.Quotient.mk (C.diff 0 _)) = 0
        have : (Submodule.Quotient.mk (C.diff 0 (BoundedFreeComplex.leftBlock _ _ w)) :
            C.zerothHomology) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
        rw [this, map_zero]
      rw [hd, zero_add, LinearMap.map_smul]
      rcases Submodule.Quotient.mk_surjective J
          (q (BoundedFreeComplex.rightBlock _ _ w)) with ⟨c, hc⟩
      rw [← hc]
      change u • (Submodule.Quotient.mk c : A ⧸ (Ideal.span ({u} : Set A) ⊔ J)) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
  exact (Submodule.quotEquivOfEq _ _ hQ_ker.symm).trans
    (Q.quotKerEquivOfSurjective hQ_surj)

private lemma coneExact_all_pos {u : A} {J : Ideal A} {C : BoundedFreeComplex A}
    (hex : ∀ i : ℕ, LinearMap.ker (C.diff i) = LinearMap.range (C.diff (i + 1)))
    (e : C.zerothHomology ≃ₗ[A] (A ⧸ J))
    (hreg_u : ∀ a : A, u * a ∈ J → a ∈ J) :
    ∀ i : ℕ,
      LinearMap.ker ((C.scalarCone u).diff i) =
        LinearMap.range ((C.scalarCone u).diff (i + 1)) := by
  have hinj_zero : ∀ x : Fin (C.rank 0) → A,
      u • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0) := by
    intro x hux
    have hmk : (Submodule.Quotient.mk (u • x) : C.zerothHomology) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hux
    have hez : e (Submodule.Quotient.mk (u • x)) = 0 := by rw [hmk, map_zero]
    rw [Submodule.Quotient.mk_smul, LinearEquiv.map_smul] at hez
    rcases Submodule.Quotient.mk_surjective J (e (Submodule.Quotient.mk x)) with ⟨a, ha⟩
    rw [← ha, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at hez
    have ha_mem : a ∈ J := hreg_u a hez
    have hex_z : e (Submodule.Quotient.mk x) = 0 := by
      rw [← ha, Submodule.Quotient.mk_eq_zero]; exact ha_mem
    have hx_mk : (Submodule.Quotient.mk x : C.zerothHomology) = 0 :=
      e.injective (hex_z.trans (map_zero e).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp hx_mk
  intro i
  apply le_antisymm _ ((C.scalarCone u).range_le_ker i)
  intro w hw
  rw [LinearMap.mem_ker] at hw
  cases i with
  | zero =>
      set wL := BoundedFreeComplex.leftBlock (C.rank 1) (C.rank 0) w
      set wR := BoundedFreeComplex.rightBlock (C.rank 1) (C.rank 0) w
      have hw_eq : C.diff 0 wL + u • wR = 0 := hw
      have huR : u • wR ∈ LinearMap.range (C.diff 0) := by
        refine ⟨-wL, ?_⟩
        rw [map_neg]
        ext idx
        have hi := congr_fun hw_eq idx
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
        calc
          -C.diff 0 wL idx = u • wR idx - (C.diff 0 wL idx + u • wR idx) := by ring
          _ = u • wR idx - 0 := by rw [hi]
          _ = u • wR idx := sub_zero _
      rcases hinj_zero wR huR with ⟨z, hz⟩
      have hker : wL + u • z ∈ LinearMap.ker (C.diff 0) := by
        rw [LinearMap.mem_ker, map_add, LinearMap.map_smul, hz]
        exact hw_eq
      rw [hex 0] at hker
      rcases hker with ⟨a, ha⟩
      refine ⟨BoundedFreeComplex.joinBlock a (-z), ?_⟩
      change BoundedFreeComplex.joinBlock
        (C.diff 1 (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock a (-z))) +
          u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock a (-z)))
        (- C.diff 0 (BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock a (-z)))) = w
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        ha, smul_neg, add_neg_cancel_right, map_neg, neg_neg, hz]
      exact BoundedFreeComplex.joinBlock_left_right w
  | succ j =>
      set wL := BoundedFreeComplex.leftBlock (C.rank (j + 2)) (C.rank (j + 1)) w
      set wR := BoundedFreeComplex.rightBlock (C.rank (j + 2)) (C.rank (j + 1)) w
      have hpair : C.diff (j + 1) wL + u • wR = 0 ∧ - C.diff j wR = 0 :=
        BoundedFreeComplex.joinBlock_eq_zero_iff.mp hw
      have hwR_ker : wR ∈ LinearMap.ker (C.diff j) := neg_eq_zero.mp hpair.2
      rw [hex j] at hwR_ker
      rcases hwR_ker with ⟨yneg, hyneg⟩
      let y := -yneg
      have hy : - C.diff (j + 1) y = wR := by simp [y, hyneg]
      have hwL_ker : wL - u • y ∈ LinearMap.ker (C.diff (j + 1)) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul]
        ext idx
        have h1 := congr_fun hpair.1 idx
        have hyi := congr_fun hy idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at h1 hyi ⊢
        have hyi' : C.diff (j + 1) y idx = - wR idx := by
          calc
            C.diff (j + 1) y idx = - (- C.diff (j + 1) y idx) := by ring
            _ = - wR idx := by rw [hyi]
        rw [hyi']
        calc
          C.diff (j + 1) wL idx - u * -wR idx = C.diff (j + 1) wL idx + u * wR idx := by ring
          _ = 0 := h1
      rw [hex (j + 1)] at hwL_ker
      rcases hwL_ker with ⟨z, hz⟩
      refine ⟨BoundedFreeComplex.joinBlock z y, ?_⟩
      change BoundedFreeComplex.joinBlock
        (C.diff (j + 2) (BoundedFreeComplex.leftBlock _ _ (BoundedFreeComplex.joinBlock z y)) +
          u • BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))
        (- C.diff (j + 1) (BoundedFreeComplex.rightBlock _ _ (BoundedFreeComplex.joinBlock z y))) = w
      rw [BoundedFreeComplex.leftBlock_joinBlock, BoundedFreeComplex.rightBlock_joinBlock,
        hz, sub_add_cancel, hy]
      exact BoundedFreeComplex.joinBlock_left_right w

/-- **All-Characteristic Iterated-Cone Koszul Resolution Theorem**:
For any regular sequence `r : Fin m → A` in any commutative ring `A` and any ideal `M` containing
`r 0, ..., r (m - 1)`, `iteratedScalarCone r` is concentrated in `[0, m]`, minimal with respect to
`M`, resolves `A ⧸ Ideal.span (Set.range r)` (`H₀ ≅ A ⧸ (r)` and exact in all degrees `≥ 1`), and
has total Betti rank `2 ^ m`. -/
theorem regularSequence_koszulResolution :
    ∀ {m : ℕ} {r : Fin m → A} {M : Ideal A},
      IsRegularSequence r →
      (∀ j : Fin m, r j ∈ M) →
      let K := iteratedScalarCone r
      K.SupportedUpTo m ∧
      K.IsMinimal M ∧
      Nonempty (K.zerothHomology ≃ₗ[A] (A ⧸ Ideal.span (Set.range r))) ∧
      (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
      K.totalRank m = 2 ^ m
  | 0, r, M, _, _ => by
      let K := unitBoundedFreeComplex A
      have hsupp : K.SupportedUpTo 0 := by
        intro i hi
        cases i with
        | zero => omega
        | succ n => rfl
      have hmin : K.IsMinimal M := by
        intro i v j
        change (0 : A) ∈ M
        exact Ideal.zero_mem M
      have he₀ : Nonempty (K.zerothHomology ≃ₗ[A] (A ⧸ Ideal.span (Set.range r))) := by
        let zIdx : Fin (K.rank 0) := ⟨0, Nat.zero_lt_one⟩
        let evalZero : (Fin (K.rank 0) → A) →ₗ[A] A :=
          { toFun := fun v => v zIdx
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let f : (Fin (K.rank 0) → A) →ₗ[A] (A ⧸ Ideal.span (Set.range r)) :=
          (Submodule.mkQ (Ideal.span (Set.range r))).comp evalZero
        have hf_surj : Function.Surjective f := fun q => by
          rcases Submodule.Quotient.mk_surjective _ q with ⟨a, rfl⟩
          exact ⟨fun _ => a, rfl⟩
        have hrange_empty : Set.range r = ∅ := by
          ext x
          simp
        have hf_ker : LinearMap.ker f = LinearMap.range (K.diff 0) := by
          ext v
          rw [LinearMap.mem_ker]
          change (Submodule.Quotient.mk (v zIdx) : A ⧸ Ideal.span (Set.range r)) = 0 ↔
            v ∈ LinearMap.range (K.diff 0)
          rw [Submodule.Quotient.mk_eq_zero, hrange_empty, Ideal.span_empty,
            Ideal.mem_bot]
          constructor
          · intro hv0
            refine ⟨0, ?_⟩
            rw [map_zero]
            ext idx
            have hidx : idx = zIdx := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
            rw [hidx]
            exact hv0.symm
          · rintro ⟨w, rfl⟩
            have hw : w = 0 := by ext j; exact Fin.elim0 j
            rw [hw, map_zero]
            rfl
        exact ⟨(Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
          (f.quotKerEquivOfSurjective hf_surj)⟩
      have hex : ∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1)) := by
        intro i
        apply le_antisymm
        · intro v _
          refine ⟨0, ?_⟩
          ext idx
          exact Fin.elim0 idx
        · exact K.range_le_ker i
      have htot : K.totalRank 0 = 2 ^ 0 := by
        simp [BoundedFreeComplex.totalRank, K, unitBoundedFreeComplex]
      exact ⟨hsupp, hmin, he₀, hex, htot⟩
  | m + 1, r, M, hreg, hmem => by
      have ih := regularSequence_koszulResolution
        (r := r ∘ Fin.castSucc) (M := M) (isRegularSequence_init hreg)
        (fun i => hmem (Fin.castSucc i))
      rcases ih with ⟨hsupp, hmin, ⟨e₀⟩, hex, htot⟩
      let u := r (Fin.last m)
      have hu_mem : u ∈ M := hmem (Fin.last m)
      have hreg_u : ∀ a : A, u * a ∈ Ideal.span (Set.range (r ∘ Fin.castSucc)) →
          a ∈ Ideal.span (Set.range (r ∘ Fin.castSucc)) :=
        isRegularSequence_last hreg
      have hset_eq : Set.range r = insert u (Set.range (r ∘ Fin.castSucc)) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Function.comp_apply, u]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨Fin.last m, rfl⟩
          · exact ⟨Fin.castSucc i, rfl⟩
      have hsup_eq : Ideal.span ({u} : Set A) ⊔ Ideal.span (Set.range (r ∘ Fin.castSucc)) =
          Ideal.span (Set.range r) := by
        rw [hset_eq, Ideal.span_insert]
      refine ⟨BoundedFreeComplex.scalarCone_supportedUpTo u hsupp,
        BoundedFreeComplex.scalarCone_isMinimal hu_mem hmin, ?_,
        coneExact_all_pos hex e₀ hreg_u, ?_⟩
      · exact ⟨(coneZerothHomologyEquiv u _ e₀).trans (idealQuotEquivOfEq hsup_eq)⟩
      · change ((iteratedScalarCone (r ∘ Fin.castSucc)).scalarCone u).totalRank (m + 1) =
          2 ^ (m + 1)
        rw [BoundedFreeComplex.scalarCone_totalRank u hsupp, htot, Nat.pow_succ']

end IteratedConeKoszulResolution

section TwistedUniformizerCompleteIntersection

variable {B : Type*} [CommRing B]

private lemma mvPoly_X_pow_eq_monomial {n : ℕ} (i : Fin n) (m : ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) B) ^ m) =
      MvPolynomial.monomial (Finsupp.single i m) (1 : B) := by
  induction m with
  | zero =>
      rw [pow_zero, Finsupp.single_zero, MvPolynomial.monomial_zero']
      exact (MvPolynomial.C_1).symm
  | succ m ih =>
      rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← Finsupp.single_add]

/-- Characterization of the monomial ideal `(Xᵢ^(eᵢ) : i ∈ S)` inside `MvPolynomial (Fin n) B`:
a polynomial belongs to the span iff every exponent tuple bounded strictly below `e` on `S` has
zero coefficient. -/
private lemma mem_span_monomialPowers_iff {n : ℕ} (e : Fin n → ℕ) (S : Set (Fin n))
    (p : MvPolynomial (Fin n) B) :
    p ∈ Ideal.span ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) '' S) ↔
      ∀ d : Fin n →₀ ℕ, (∀ i ∈ S, d i < e i) → p.coeff d = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi, rfl⟩ d hd
      dsimp only
      rw [mvPoly_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single i (e i) ≠ d := by
        intro heq
        have hval : (Finsupp.single i (e i) : Fin n →₀ ℕ) i = e i := Finsupp.single_eq_same
        rw [heq] at hval
        exact Nat.lt_irrefl (e i) (hval ▸ hd i hi)
      simp [hne]
    · intro d _; simp
    · intro f g _ _ ihf ihg d hd
      simp [ihf d hd, ihg d hd]
    · intro a f _ ihf d hd
      classical
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hd_right : ∀ i ∈ S, x.2 i < e i := by
        intro i hi
        have hsum : x.1 i + x.2 i = d i := by rw [← Finsupp.add_apply, hx]
        have hlt := hd i hi
        omega
      rw [ihf x.2 hd_right, mul_zero]
  · intro hcoeff
    classical
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hex : ∃ i ∈ S, e i ≤ d i := by
      by_contra hall
      simp only [not_exists, not_and, not_le] at hall
      exact hne (hcoeff d hall)
    rcases hex with ⟨i, hiS, hle⟩
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.monomial (d - Finsupp.single i (e i)) (p.coeff d) *
          ((MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) := by
      have hd_eq : d - Finsupp.single i (e i) + Finsupp.single i (e i) = d := by
        ext j
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hji : j = i
        · subst hji; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hji]; omega
      rw [mvPoly_X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hiS, rfl⟩)

private lemma monomialPower_regular_outside {n : ℕ} (e : Fin n → ℕ) {S : Set (Fin n)}
    {j : Fin n} (hj : j ∉ S) (p : MvPolynomial (Fin n) B)
    (hp : (MvPolynomial.X j : MvPolynomial (Fin n) B) ^ (e j) * p ∈
      Ideal.span ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) '' S)) :
    p ∈ Ideal.span ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) '' S) := by
  rw [mem_span_monomialPowers_iff] at hp ⊢
  intro d hd
  have hd_shift : ∀ i ∈ S, ((Finsupp.single j (e j) : Fin n →₀ ℕ) + d) i < e i := by
    intro i hi
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
    exact hd i hi
  have hmul := hp (Finsupp.single j (e j) + d) hd_shift
  rw [mvPoly_X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul] at hmul
  exact hmul

private lemma const_regular_mod_monomialPowers {n : ℕ} (e : Fin n → ℕ) {π : B}
    (hπ : ∀ b : B, π * b = 0 → b = 0) (p : MvPolynomial (Fin n) B)
    (hp : MvPolynomial.C π * p ∈
      Ideal.span (Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)))) :
    p ∈ Ideal.span (Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i))) := by
  have himg : Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) =
      (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) '' Set.univ :=
    Set.image_univ.symm
  rw [himg, mem_span_monomialPowers_iff] at hp ⊢
  intro d hd
  have hmul := hp d hd
  rw [MvPolynomial.coeff_C_mul] at hmul
  exact hπ (p.coeff d) hmul

private lemma pow_coeff_zero_of_sum_lt {n : ℕ} {f : MvPolynomial (Fin n) B}
    (hf : MvPolynomial.constantCoeff f = 0) :
    ∀ (k : ℕ) (d : Fin n →₀ ℕ), (∑ i : Fin n, d i) < k → (f ^ k).coeff d = 0
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, d, hlt => by
      classical
      rw [pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · have hf0 : f.coeff 0 = 0 := by
          rwa [← MvPolynomial.constantCoeff_eq]
        rw [hx2, hf0, mul_zero]
      · have hpos : 1 ≤ ∑ i : Fin n, x.2 i := by
          have hex : ∃ i : Fin n, x.2 i ≠ 0 := by
            by_contra hall
            apply hx2
            ext i
            exact not_not.mp (fun h => hall ⟨i, h⟩)
          rcases hex with ⟨i₀, hi₀⟩
          have hle : x.2 i₀ ≤ ∑ i : Fin n, x.2 i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        have hsum_add : (∑ i : Fin n, x.1 i) + (∑ i : Fin n, x.2 i) = ∑ i : Fin n, d i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finsupp.add_apply, hx]
        have hx1_lt : (∑ i : Fin n, x.1 i) < k := by omega
        rw [pow_coeff_zero_of_sum_lt hf k x.1 hx1_lt, zero_mul]

private lemma zeroConstantTerm_pow_mem_monomialPowers {n : ℕ} (e : Fin n → ℕ)
    {f : MvPolynomial (Fin n) B} (hf : MvPolynomial.constantCoeff f = 0) :
    f ^ ((∑ i : Fin n, e i) + 1) ∈
      Ideal.span (Set.range (fun i : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i))) := by
  have himg : Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) =
      (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) '' Set.univ :=
    Set.image_univ.symm
  rw [himg, mem_span_monomialPowers_iff]
  intro d hd
  apply pow_coeff_zero_of_sum_lt hf ((∑ i : Fin n, e i) + 1) d
  have hle : (∑ i : Fin n, d i) ≤ ∑ i : Fin n, e i :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt (hd i (Set.mem_univ i))
  omega

/-- The `(n + 1)`-element twisted complete-intersection sequence
`(X₀^(e₀), ..., X_{n-1}^(e_{n-1}), C π - fLift)` in `MvPolynomial (Fin n) B`. -/
noncomputable def twistedUniformizerSeq {n : ℕ} (e : Fin n → ℕ) (π : B)
    (fLift : MvPolynomial (Fin n) B) : Fin (n + 1) → MvPolynomial (Fin n) B :=
  Fin.snoc (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i))
    (MvPolynomial.C π - fLift)

/-- **Twisted Uniformizer Regularity Theorem**: if `π` is a nonzerodivisor on `B` and `fLift` has
zero constant term, then `(X₀^(e₀), ..., X_{n-1}^(e_{n-1}), C π - fLift)` is a regular sequence
of length `n + 1` in `MvPolynomial (Fin n) B`. -/
theorem twistedUniformizer_isRegularSequence {n : ℕ} (e : Fin n → ℕ) {π : B}
    (hπ : ∀ b : B, π * b = 0 → b = 0) {fLift : MvPolynomial (Fin n) B}
    (hf : MvPolynomial.constantCoeff fLift = 0) :
    IsRegularSequence (twistedUniformizerSeq e π fLift) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro p hp_last
    have hset : Set.image (twistedUniformizerSeq e π fLift)
        { k : Fin (n + 1) | k.val < (Fin.last n).val } =
        Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i)) := by
      ext q
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.val_last, Set.mem_range,
        twistedUniformizerSeq]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hcast : k = Fin.castSucc ⟨k.val, hk⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
        exact ⟨⟨k.val, hk⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castSucc i, i.isLt, Fin.snoc_castSucc _ _ _⟩
    have hlast_eq : twistedUniformizerSeq e π fLift (Fin.last n) = MvPolynomial.C π - fLift := by
      simp [twistedUniformizerSeq]
    rw [hset, hlast_eq] at hp_last
    rw [hset]
    exact nilpotentPerturbation_regular_mod_ideal
      (const_regular_mod_monomialPowers e hπ)
      (zeroConstantTerm_pow_mem_monomialPowers e hf) p hp_last
  · intro p hp_init
    have hset : Set.image (twistedUniformizerSeq e π fLift)
        { k : Fin (n + 1) | k.val < (Fin.castSucc i).val } =
        (fun l : Fin n => (MvPolynomial.X l : MvPolynomial (Fin n) B) ^ (e l)) ''
          { l : Fin n | l.val < i.val } := by
      ext q
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.val_castSucc, twistedUniformizerSeq]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hkn : k.val < n := lt_trans hk i.isLt
        have hcast : k = Fin.castSucc ⟨k.val, hkn⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
        exact ⟨⟨k.val, hkn⟩, hk, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨Fin.castSucc l, hl, Fin.snoc_castSucc _ _ _⟩
    have hi_eq : twistedUniformizerSeq e π fLift (Fin.castSucc i) =
        (MvPolynomial.X i : MvPolynomial (Fin n) B) ^ (e i) := by
      simp [twistedUniformizerSeq]
    rw [hset, hi_eq] at hp_init
    rw [hset]
    have hi_not : i ∉ { l : Fin n | l.val < i.val } := by simp
    exact monomialPower_regular_outside e hi_not p hp_init

private lemma zeroConstantTerm_mem_span_X {n : ℕ} {f : MvPolynomial (Fin n) B}
    (hf : MvPolynomial.constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)) := by
  classical
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, ← MvPolynomial.constantCoeff_eq] at hne
    exact hne hf
  have hex : ∃ i : Fin n, 1 ≤ d i := by
    by_contra hall
    apply hd_ne
    ext i
    have hlt : d i = 0 := by
      by_contra hdi
      exact hall ⟨i, Nat.one_le_iff_ne_zero.mpr hdi⟩
    exact hlt
  rcases hex with ⟨i, hi⟩
  have hmon : MvPolynomial.monomial d (f.coeff d) =
      MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) * MvPolynomial.X i := by
    have hd_eq : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hji : j = i
      · subst hji; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; omega
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hd_eq]
  rw [hmon]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Constant-Rank Twisted Uniformizer Koszul Resolution (`n` variables, codimension `n + 1`)**:
Whenever `π` is a nonzerodivisor on `B`, `1 ≤ e i` for all `i`, and `constantCoeff fLift = 0`, the
Koszul complex of `(X₀^(e₀), ..., X_{n-1}^(e_{n-1}), C π - fLift)` is concentrated in `[0, n + 1]`,
minimal with respect to `(C π, X₀, ..., X_{n-1})`, exact in all positive degrees, resolves the
twisted quotient `MvPolynomial (Fin n) B ⧸ Ideal.span (range (twistedUniformizerSeq ...))`, and has
constant total Betti rank `2 ^ (n + 1)`. -/
theorem twistedUniformizer_koszul_totalRank {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i : Fin n, 1 ≤ e i) {π : B} (hπ : ∀ b : B, π * b = 0 → b = 0)
    {fLift : MvPolynomial (Fin n) B} (hf : MvPolynomial.constantCoeff fLift = 0) :
    let r := twistedUniformizerSeq e π fLift
    let K := iteratedScalarCone r
    let M := Ideal.span (insert (MvPolynomial.C π)
      (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)))
    K.SupportedUpTo (n + 1) ∧
    K.IsMinimal M ∧
    Nonempty (K.zerothHomology ≃ₗ[MvPolynomial (Fin n) B]
      (MvPolynomial (Fin n) B ⧸ Ideal.span (Set.range r))) ∧
    (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
    K.totalRank (n + 1) = 2 ^ (n + 1) := by
  let r := twistedUniformizerSeq e π fLift
  let M : Ideal (MvPolynomial (Fin n) B) := Ideal.span (insert (MvPolynomial.C π)
    (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)))
  have hreg : IsRegularSequence r := twistedUniformizer_isRegularSequence e hπ hf
  have hmem : ∀ j : Fin (n + 1), r j ∈ M := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp only [r, twistedUniformizerSeq]
      rw [Fin.snoc_last]
      have hπ_mem : (MvPolynomial.C π : MvPolynomial (Fin n) B) ∈ M :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hf_mem : fLift ∈ M :=
        Ideal.span_mono (Set.subset_insert _ _) (zeroConstantTerm_mem_span_X hf)
      exact Ideal.sub_mem M hπ_mem hf_mem
    · dsimp only [r, twistedUniformizerSeq]
      rw [Fin.snoc_castSucc]
      obtain ⟨m, hm⟩ : ∃ m, e i = m + 1 := ⟨e i - 1, by have := he i; omega⟩
      rw [hm, pow_succ]
      exact Ideal.mul_mem_left M _
        (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  exact regularSequence_koszulResolution hreg hmem

/-- **Codimension-Four Mixed-Characteristic `(0, 2)` Constant Total Rank (`2^4 = 16`)**:
Over `ℤ[x, y, z]`, for every `s : ℕ` and every zero-constant-term integer polynomial lift
`fLift ∈ ℤ[x, y, z]`, the twisted sequence `(x^(2s + 1), y^(2s + 1), z^(2s + 1), 2 - fLift)` is
minimally resolved with respect to `(2, x, y, z)` by an exact free complex concentrated in `[0, 4]`
of **constant total Betti rank `16`**, independent of `s`. -/
theorem threeVarTwistedUniformizer_totalRank_eq_sixteen (s : ℕ)
    {fLift : MvPolynomial (Fin 3) ℤ} (hf : MvPolynomial.constantCoeff fLift = 0) :
    let r := twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : ℤ) fLift
    let K := iteratedScalarCone r
    let M := Ideal.span (insert (MvPolynomial.C (2 : ℤ))
      (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ)))
    K.SupportedUpTo 4 ∧
    K.IsMinimal M ∧
    Nonempty (K.zerothHomology ≃ₗ[MvPolynomial (Fin 3) ℤ]
      (MvPolynomial (Fin 3) ℤ ⧸ Ideal.span (Set.range r))) ∧
    (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
    K.totalRank 4 = 16 := by
  have he : ∀ _ : Fin 3, 1 ≤ 2 * s + 1 := fun _ => by omega
  have htwo : ∀ b : ℤ, (2 : ℤ) * b = 0 → b = 0 := fun b hb => by omega
  rcases twistedUniformizer_koszul_totalRank he htwo hf with
    ⟨hsupp, hmin, he₀, hex, htot⟩
  have hsixteen : (2 : ℕ) ^ (3 + 1) = 16 := rfl
  exact ⟨hsupp, hmin, he₀, hex, htot.trans hsixteen⟩

end TwistedUniformizerCompleteIntersection

/-! ### Part II: Triangular Monomial Combinatorics and Vandermonde–Hankel Gram Square -/

section TriangularMonomialCombinatoricsAndVandermondeHankel

/-- Index type of homogeneous degree-`d` monomials `x^a y^b z^(d - a - b)` in three variables:
pairs `(a, b) ∈ Fin (d + 1) × Fin (d + 1)` with `a + b ≤ d`. -/
abbrev TriangularMonomIdx (d : ℕ) : Type :=
  { p : Fin (d + 1) × Fin (d + 1) // p.1.val + p.2.val ≤ d }

/-- Twice the cardinality of `TriangularMonomIdx d` equals `(d + 1) * (d + 2)`. -/
theorem card_triangularMonomIdx_mul_two (d : ℕ) :
    2 * Fintype.card (TriangularMonomIdx d) = (d + 1) * (d + 2) := by
  let n := d + 2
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
  have hswap : upper.card = lower.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hp ⊢
      exact hp
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h; rfl
    · rintro ⟨a, b⟩ hab
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hab ⊢
      exact hab
  have hdiag_card : diag.card = n := by
    have hdiag_eq : diag = Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨a, b⟩
      simp [diag, eq_comm]
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have htotal : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum : 2 * upper.card + n = n * n := by
    have hcard := congr_arg Finset.card huniv
    rw [htotal, Finset.card_union_of_disjoint hdisj_ud, Finset.card_union_of_disjoint hdisj_ul,
      ← hswap, hdiag_card] at hcard
    omega
  let e : TriangularMonomIdx d ≃ { p : Fin n × Fin n // p ∈ upper } :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨(⟨a.val, by dsimp [n]; omega⟩, ⟨d + 1 - b.val, by dsimp [n]; omega⟩), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, upper]
          dsimp at hab ⊢
          omega⟩
      invFun := fun ⟨⟨i, j⟩, hij⟩ =>
        have hlt : i.val < j.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, upper] at hij
          exact hij
        ⟨(⟨i.val, by have := j.isLt; dsimp [n] at this; omega⟩,
          ⟨d + 1 - j.val, by dsimp [n] at *; omega⟩), by
          dsimp
          have := j.isLt; dsimp [n] at this; omega⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · ext; rfl
        · ext
          change d + 1 - (d + 1 - b.val) = b.val
          have hb := b.isLt
          omega
      right_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        have hlt : i.val < j.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, upper] at hij
          exact hij
        apply Subtype.ext
        apply Prod.ext
        · ext; rfl
        · ext
          change d + 1 - (d + 1 - j.val) = j.val
          have hj := j.isLt
          dsimp [n] at hj
          omega }
  have htri_eq : Fintype.card (TriangularMonomIdx d) = upper.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [htri_eq]
  have hn_expand : n * n = (d + 1) * (d + 2) + n := by
    dsimp [n]; ring
  omega

/-- Exact dimension jump between degree `s + 1` and degree `s - 1` homogeneous pieces in three
variables: `|TriangularMonomIdx (s + 1)| = |TriangularMonomIdx (s - 1)| + (2s + 3)` for `s ≥ 1`. -/
theorem triangularMonomIdx_gap {s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (TriangularMonomIdx (s + 1)) =
      Fintype.card (TriangularMonomIdx (s - 1)) + (2 * s + 3) := by
  have hc_hi := card_triangularMonomIdx_mul_two (s + 1)
  have hc_lo := card_triangularMonomIdx_mul_two (s - 1)
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hpoly : (m + 1 + 1 + 1) * (m + 1 + 1 + 2) =
      (m + 1) * (m + 2) + 2 * (2 * (m + 1) + 3) := by ring
  have hlo_simp : m + 1 - 1 = m := by omega
  rw [hlo_simp] at hc_lo ⊢
  omega

private def monomLinearWeight (s : ℕ) (q : TriangularMonomIdx s) : ℕ :=
  q.1.1.val + (s + 1) * q.1.2.val

private lemma monomLinearWeight_le (s : ℕ) (q : TriangularMonomIdx s) :
    monomLinearWeight s q ≤ s * (s + 1) := by
  dsimp [monomLinearWeight]
  have hab : q.1.1.val + q.1.2.val ≤ s := q.2
  have hb : q.1.2.val ≤ s := by omega
  have hmul : s * q.1.2.val ≤ s * s := Nat.mul_le_mul_left s hb
  calc
    q.1.1.val + (s + 1) * q.1.2.val = (q.1.1.val + q.1.2.val) + s * q.1.2.val := by ring
    _ ≤ s + s * s := Nat.add_le_add hab hmul
    _ = s * (s + 1) := by ring

private lemma monomLinearWeight_injective (s : ℕ) :
    Function.Injective (monomLinearWeight s) := by
  intro q₁ q₂ heq
  dsimp [monomLinearWeight] at heq
  have ha₁ : q₁.1.1.val < s + 1 := q₁.1.1.isLt
  have ha₂ : q₂.1.1.val < s + 1 := q₂.1.1.isLt
  have hb_eq : q₁.1.2.val = q₂.1.2.val := by
    have hmod := congr_arg (· / (s + 1)) heq
    have hdiv₁ : (q₁.1.1.val + (s + 1) * q₁.1.2.val) / (s + 1) = q₁.1.2.val := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr ha₁), zero_add]
    have hdiv₂ : (q₂.1.1.val + (s + 1) * q₂.1.2.val) / (s + 1) = q₂.1.2.val := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr ha₂), zero_add]
    rwa [hdiv₁, hdiv₂] at hmod
  have ha_eq : q₁.1.1.val = q₂.1.1.val := by
    rw [hb_eq] at heq; omega
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext ha_eq
  · exact Fin.ext hb_eq

/-- Evaluation matrix `E_s(r, q) = (τ^(a + (s + 1) b))^r` at the `D = |TriangularMonomIdx s|`
points `(τ^r, τ^((s + 1) r), 1)` on degree-`s` three-variable monomials. -/
noncomputable def vandermondeEvalMatrix {k : Type*} [CommRing k] (s : ℕ) (τ : k) :
    Matrix (Fin (Fintype.card (TriangularMonomIdx s))) (TriangularMonomIdx s) k :=
  fun r q => (τ ^ monomLinearWeight s q) ^ r.val

/-- Hankel Gram matrix `H_s(q₁, q₂) = ∑_{r < D} τ^(r * ((a₁ + a₂) + (s + 1) (b₁ + b₂)))` of
multiplication by the Vandermonde dual polynomial `f_s` from `(A_s)_s` to `(A_s)_{5s}`. -/
noncomputable def vandermondeHankelMatrix {k : Type*} [CommRing k] (s : ℕ) (τ : k) :
    Matrix (TriangularMonomIdx s) (TriangularMonomIdx s) k :=
  fun q₁ q₂ =>
    ∑ r : Fin (Fintype.card (TriangularMonomIdx s)),
      τ ^ (r.val * ((q₁.1.1.val + q₂.1.1.val) + (s + 1) * (q₁.1.2.val + q₂.1.2.val)))

/-- **Vandermonde–Hankel Gram Factorization (`H_s = E_sᵀ * E_s`)**:
The Hankel matrix `vandermondeHankelMatrix s τ` factors identically as the symmetric Gram square
`(vandermondeEvalMatrix s τ)ᵀ * vandermondeEvalMatrix s τ`. -/
theorem vandermondeHankelMatrix_eq_transpose_mul {k : Type*} [CommRing k] (s : ℕ) (τ : k) :
    vandermondeHankelMatrix s τ =
      (vandermondeEvalMatrix s τ).transpose * vandermondeEvalMatrix s τ := by
  ext q₁ q₂
  simp only [vandermondeHankelMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    vandermondeEvalMatrix]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  dsimp [monomLinearWeight]
  ring

/-- **Vandermonde–Hankel Nonvanishing Determinant Theorem**:
Over any integral domain or field `k` (including characteristic `2`), if `τ^0, ..., τ^(s(s + 1))`
are pairwise distinct in `k`, then `det(vandermondeHankelMatrix s τ) ≠ 0`. -/
theorem vandermondeHankelMatrix_det_ne_zero {k : Type*} [CommRing k] [IsDomain k]
    (s : ℕ) {τ : k}
    (hτ : ∀ m n : ℕ, m ≤ s * (s + 1) → n ≤ s * (s + 1) → τ ^ m = τ ^ n → m = n) :
    (vandermondeHankelMatrix s τ).det ≠ 0 := by
  classical
  let e : Fin (Fintype.card (TriangularMonomIdx s)) ≃ TriangularMonomIdx s :=
    (Fintype.equivFin (TriangularMonomIdx s)).symm
  let v : Fin (Fintype.card (TriangularMonomIdx s)) → k :=
    fun j => τ ^ monomLinearWeight s (e j)
  have hsub : (vandermondeHankelMatrix s τ).submatrix e e =
      Matrix.vandermonde v * (Matrix.vandermonde v).transpose := by
    ext j₁ j₂
    simp only [Matrix.submatrix_apply, vandermondeHankelMatrix_eq_transpose_mul,
      Matrix.mul_apply, Matrix.transpose_apply, vandermondeEvalMatrix,
      Matrix.vandermonde_apply, v]
  have hdet_eq : (vandermondeHankelMatrix s τ).det =
      (Matrix.vandermonde v).det * (Matrix.vandermonde v).det := by
    rw [← Matrix.det_submatrix_equiv_self e (vandermondeHankelMatrix s τ), hsub,
      Matrix.det_mul, Matrix.det_transpose]
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ hv_eq
    have hw_eq : monomLinearWeight s (e j₁) = monomLinearWeight s (e j₂) :=
      hτ _ _ (monomLinearWeight_le s (e j₁)) (monomLinearWeight_le s (e j₂)) hv_eq
    exact e.injective (monomLinearWeight_injective s hw_eq)
  have hdet_v_ne : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun heq => ne_of_gt hj (hv_inj heq)
  rw [hdet_eq]
  exact mul_ne_zero hdet_v_ne hdet_v_ne

end TriangularMonomialCombinatoricsAndVandermondeHankel

/-! ### Part III: Special-Fiber Socle Blowup in `k[x, y, z] / (x^(2s+1), y^(2s+1), z^(2s+1), f_s)` -/

section VandermondeSpecialFiberSocleBlowup

private noncomputable def mkTripleExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 3 =>
    if i.val = 0 then a else if i.val = 1 then b else c)

@[simp]
private lemma mkTripleExp_apply_zero (a b c : ℕ) : mkTripleExp a b c 0 = a := by
  simp [mkTripleExp]

@[simp]
private lemma mkTripleExp_apply_one (a b c : ℕ) : mkTripleExp a b c 1 = b := by
  simp [mkTripleExp]

@[simp]
private lemma mkTripleExp_apply_two (a b c : ℕ) : mkTripleExp a b c 2 = c := by
  simp [mkTripleExp]

private lemma eq_mkTripleExp_of_fin_three (d : Fin 3 →₀ ℕ) :
    d = mkTripleExp (d 0) (d 1) (d 2) := by
  ext i
  change d i = (if i.val = 0 then d 0 else if i.val = 1 then d 1 else d 2)
  have hi := i.isLt
  rcases i with ⟨val, hlt⟩
  interval_cases val <;> rfl

private lemma mkTripleExp_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    mkTripleExp a₁ b₁ c₁ + mkTripleExp a₂ b₂ c₂ =
      mkTripleExp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i
  rw [Finsupp.add_apply]
  rcases i with ⟨val, hlt⟩
  interval_cases val <;> simp [mkTripleExp]

private lemma mkTripleExp_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : mkTripleExp a₁ b₁ c₁ = mkTripleExp a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congr_arg (fun d : Fin 3 →₀ ℕ => d 0) h
  · simpa using congr_arg (fun d : Fin 3 →₀ ℕ => d 1) h
  · simpa using congr_arg (fun d : Fin 3 →₀ ℕ => d 2) h

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨val, hlt⟩
  interval_cases val
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private noncomputable def homogTripleExp (d : ℕ) (q : TriangularMonomIdx d) : Fin 3 →₀ ℕ :=
  mkTripleExp q.1.1.val q.1.2.val (d - q.1.1.val - q.1.2.val)

private lemma homogTripleExp_injective (d : ℕ) :
    Function.Injective (homogTripleExp d) := by
  intro q₁ q₂ h
  rcases mkTripleExp_inj h with ⟨ha, hb, _⟩
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext ha
  · exact Fin.ext hb

private noncomputable def cohomogTripleExp (s d : ℕ) (q : TriangularMonomIdx d) : Fin 3 →₀ ℕ :=
  mkTripleExp (2 * s - q.1.1.val) (2 * s - q.1.2.val)
    (2 * s - (d - q.1.1.val - q.1.2.val))

private lemma cohomogTripleExp_injective {s d : ℕ} (hd : d ≤ 2 * s) :
    Function.Injective (cohomogTripleExp s d) := by
  intro q₁ q₂ h
  rcases mkTripleExp_inj h with ⟨ha, hb, _⟩
  have ha₁ : q₁.1.1.val ≤ 2 * s := le_trans (by have := q₁.2; omega) hd
  have ha₂ : q₂.1.1.val ≤ 2 * s := le_trans (by have := q₂.2; omega) hd
  have hb₁ : q₁.1.2.val ≤ 2 * s := le_trans (by have := q₁.2; omega) hd
  have hb₂ : q₂.1.2.val ≤ 2 * s := le_trans (by have := q₂.2; omega) hd
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

private noncomputable def dualFourSExp (s : ℕ) (p : TriangularMonomIdx (2 * s)) : Fin 3 →₀ ℕ :=
  mkTripleExp (2 * s - p.1.1.val) (2 * s - p.1.2.val) (p.1.1.val + p.1.2.val)

private lemma dualFourSExp_injective (s : ℕ) :
    Function.Injective (dualFourSExp s) := by
  intro p₁ p₂ h
  rcases mkTripleExp_inj h with ⟨ha, hb, _⟩
  have ha₁ : p₁.1.1.val ≤ 2 * s := by have := p₁.2; omega
  have ha₂ : p₂.1.1.val ≤ 2 * s := by have := p₂.2; omega
  have hb₁ : p₁.1.2.val ≤ 2 * s := by have := p₁.2; omega
  have hb₂ : p₂.1.2.val ≤ 2 * s := by have := p₂.2; omega
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

/-- Homogeneous degree-`4s` Macaulay-dual polynomial `f_s ∈ k[x, y, z]` encoding the sum of point
evaluations at `(τ^r, τ^((s + 1) r), 1)` for `0 ≤ r < |TriangularMonomIdx s|`. -/
noncomputable def vandermondeDualPoly {k : Type*} [CommRing k] (s : ℕ) (τ : k) :
    MvPolynomial (Fin 3) k :=
  ∑ p : TriangularMonomIdx (2 * s),
    MvPolynomial.monomial (dualFourSExp s p)
      (∑ r : Fin (Fintype.card (TriangularMonomIdx s)),
        τ ^ (r.val * (p.1.1.val + (s + 1) * p.1.2.val)))

private lemma vandermondeDualPoly_coeff_eq_zero_of_sum_ne {k : Type*} [CommRing k]
    (s : ℕ) (τ : k) {d : Fin 3 →₀ ℕ} (hsum : d 0 + d 1 + d 2 ≠ 4 * s) :
    (vandermondeDualPoly s τ).coeff d = 0 := by
  classical
  unfold vandermondeDualPoly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [MvPolynomial.coeff_monomial]
  have hne : dualFourSExp s p ≠ d := by
    intro heq
    apply hsum
    rw [← heq]
    have hp := p.2
    simp only [dualFourSExp, mkTripleExp_apply_zero, mkTripleExp_apply_one, mkTripleExp_apply_two]
    omega
  simp [hne]

/-- For every `s ≥ 1`, `vandermondeDualPoly s τ` has zero constant term (homogeneous of degree
`4s ≥ 4`). -/
theorem vandermondeDualPoly_constantCoeff_eq_zero {k : Type*} [CommRing k]
    {s : ℕ} (hs : 1 ≤ s) (τ : k) :
    MvPolynomial.constantCoeff (vandermondeDualPoly s τ) = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  apply vandermondeDualPoly_coeff_eq_zero_of_sum_ne
  simp
  omega

private lemma vandermondeDualPoly_coeff_dualFourSExp {k : Type*} [CommRing k]
    (s : ℕ) (τ : k) (p : TriangularMonomIdx (2 * s)) :
    (vandermondeDualPoly s τ).coeff (dualFourSExp s p) =
      ∑ r : Fin (Fintype.card (TriangularMonomIdx s)),
        τ ^ (r.val * (p.1.1.val + (s + 1) * p.1.2.val)) := by
  classical
  unfold vandermondeDualPoly
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p]
  · simp [MvPolynomial.coeff_monomial]
  · intro p' _ hp'
    rw [MvPolynomial.coeff_monomial]
    have hne : dualFourSExp s p' ≠ dualFourSExp s p := fun h => hp' (dualFourSExp_injective s h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ p) hnot

/-- The monomial cube ideal `(x^(2s + 1), y^(2s + 1), z^(2s + 1))` in `k[x, y, z]`. -/
noncomputable def vandermondeCubeIdeal (k : Type*) [CommRing k] (s : ℕ) :
    Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span (Set.range (fun i : Fin 3 =>
    (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ (2 * s + 1)))

/-- The special-fiber compressed Gorenstein-quotient ideal
`(x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)` in `k[x, y, z]`. -/
noncomputable def vandermondeSpecialFiberIdeal {k : Type*} [CommRing k] (s : ℕ) (τ : k) :
    Ideal (MvPolynomial (Fin 3) k) :=
  vandermondeCubeIdeal k s ⊔ Ideal.span ({vandermondeDualPoly s τ} : Set (MvPolynomial (Fin 3) k))

/-- The special-fiber Artinian quotient algebra
`Q_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)`. -/
abbrev vandermondeSpecialFiberQuot {k : Type*} [CommRing k] (s : ℕ) (τ : k) : Type _ :=
  MvPolynomial (Fin 3) k ⧸ vandermondeSpecialFiberIdeal s τ

/-- The `k`-vector space socle `Soc(Q_s) = {z ∈ Q_s | x z = y z = z_var z = 0}` annihilated by the
maximal homogeneous ideal `(x, y, z)`. -/
noncomputable def vandermondeSpecialFiberSocle {k : Type*} [Field k] (s : ℕ) (τ : k) :
    Submodule k (vandermondeSpecialFiberQuot s τ) where
  carrier := { z | ∀ i : Fin 3,
    Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ) (MvPolynomial.X i) * z = 0 }
  zero_mem' := fun i => mul_zero _
  add_mem' := fun {z₁ z₂} hz₁ hz₂ i => by rw [mul_add, hz₁ i, hz₂ i, add_zero]
  smul_mem' := fun c {z} hz i => by
    rw [mul_smul_comm, hz i, smul_zero]

private abbrev CubeBox (s : ℕ) : Type :=
  Fin (2 * s + 1) × Fin (2 * s + 1) × Fin (2 * s + 1)

private noncomputable def cubeBoxExp {s : ℕ} (b : CubeBox s) : Fin 3 →₀ ℕ :=
  mkTripleExp b.1.val b.2.1.val b.2.2.val

private lemma cubeBoxExp_injective (s : ℕ) :
    Function.Injective (cubeBoxExp (s := s)) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  rcases mkTripleExp_inj h with ⟨ha, hb, hc⟩
  refine Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))

private lemma mem_vandermondeCubeIdeal_iff {k : Type*} [CommRing k] (s : ℕ)
    (p : MvPolynomial (Fin 3) k) :
    p ∈ vandermondeCubeIdeal k s ↔
      ∀ b : CubeBox s, p.coeff (cubeBoxExp b) = 0 := by
  unfold vandermondeCubeIdeal
  have himg : Set.range (fun i : Fin 3 =>
      (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ (2 * s + 1)) =
      (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ (2 * s + 1)) '' Set.univ :=
    Set.image_univ.symm
  rw [himg, mem_span_monomialPowers_iff (fun _ : Fin 3 => 2 * s + 1) Set.univ p]
  constructor
  · intro h b
    apply h (cubeBoxExp b)
    intro i _
    rcases i with ⟨val, hlt⟩
    interval_cases val
    · simpa [cubeBoxExp] using b.1.isLt
    · simpa [cubeBoxExp] using b.2.1.isLt
    · simpa [cubeBoxExp] using b.2.2.isLt
  · intro h d hd
    have h0 : d 0 < 2 * s + 1 := hd 0 (Set.mem_univ 0)
    have h1 : d 1 < 2 * s + 1 := hd 1 (Set.mem_univ 1)
    have h2 : d 2 < 2 * s + 1 := hd 2 (Set.mem_univ 2)
    let b : CubeBox s := (⟨d 0, h0⟩, ⟨d 1, h1⟩, ⟨d 2, h2⟩)
    have hd_eq : d = cubeBoxExp b := eq_mkTripleExp_of_fin_three d
    rw [hd_eq]
    exact h b

private lemma vandermondeSpecialFiberQuot_finite {k : Type*} [Field k] (s : ℕ) (τ : k) :
    Module.Finite k (vandermondeSpecialFiberQuot s τ) := by
  let polyBox : (CubeBox s → k) →ₗ[k] MvPolynomial (Fin 3) k :=
    { toFun := fun g => ∑ b : CubeBox s, MvPolynomial.monomial (cubeBoxExp b) (g b)
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, LinearMap.map_smul, RingHom.id_apply, Finset.smul_sum] }
  let liftBox : (CubeBox s → k) →ₗ[k] vandermondeSpecialFiberQuot s τ :=
    (Ideal.Quotient.mkₐ k (vandermondeSpecialFiberIdeal s τ)).toLinearMap.comp polyBox
  have hsurj : Function.Surjective liftBox := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
    let g : CubeBox s → k := fun b => p.coeff (cubeBoxExp b)
    refine ⟨g, ?_⟩
    change Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ)
        (∑ b : CubeBox s, MvPolynomial.monomial (cubeBoxExp b) (g b)) =
      Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ) p
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    refine Submodule.mem_sup_left ((mem_vandermondeCubeIdeal_iff s _).mpr fun b₀ => ?_)
    classical
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, Finset.sum_eq_single b₀]
    · simp [g, MvPolynomial.coeff_monomial]
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial]
      have hne : cubeBoxExp b ≠ cubeBoxExp b₀ := fun h => hb (cubeBoxExp_injective s h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ b₀) hnot
  exact Module.Finite.of_surjective liftBox hsurj

private lemma mul_vandermondeDualPoly_coeff_of_degree_s {k : Type*} [CommRing k]
    (s : ℕ) (τ : k) (x : TriangularMonomIdx s → k) :
    let g : MvPolynomial (Fin 3) k :=
      ∑ q₁ : TriangularMonomIdx s, MvPolynomial.monomial (homogTripleExp s q₁) (x q₁)
    (∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 ≠ 5 * s →
      (g * vandermondeDualPoly s τ).coeff d = 0) ∧
    (∀ q₂ : TriangularMonomIdx s,
      (g * vandermondeDualPoly s τ).coeff (cohomogTripleExp s s q₂) =
        ((vandermondeHankelMatrix s τ).mulVec x) q₂) := by
  classical
  intro g
  have hg_zero : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 ≠ s → g.coeff d = 0 := by
    intro d hne_s
    dsimp [g]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun q₁ _ => ?_
    rw [MvPolynomial.coeff_monomial]
    have hne : homogTripleExp s q₁ ≠ d := by
      intro heq
      apply hne_s
      rw [← heq]
      have hq₁ := q₁.2
      simp only [homogTripleExp, mkTripleExp_apply_zero, mkTripleExp_apply_one,
        mkTripleExp_apply_two]
      omega
    simp [hne]
  constructor
  · intro d hne
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : uv.1 0 + uv.1 1 + uv.1 2 = s
    · have hv : uv.2 0 + uv.2 1 + uv.2 2 ≠ 4 * s := by
        have h0 : uv.1 0 + uv.2 0 = d 0 := by rw [← Finsupp.add_apply, huv]
        have h1 : uv.1 1 + uv.2 1 = d 1 := by rw [← Finsupp.add_apply, huv]
        have h2 : uv.1 2 + uv.2 2 = d 2 := by rw [← Finsupp.add_apply, huv]
        omega
      rw [vandermondeDualPoly_coeff_eq_zero_of_sum_ne s τ hv, mul_zero]
    · rw [hg_zero uv.1 hu, zero_mul]
  · intro q₂
    dsimp [g, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [MvPolynomial.coeff_monomial_mul']
    have hq₁ := q₁.2
    have hq₂ := q₂.2
    have hle : homogTripleExp s q₁ ≤ cohomogTripleExp s s q₂ := by
      intro i
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        simp only [homogTripleExp, cohomogTripleExp, mkTripleExp_apply_zero,
          mkTripleExp_apply_one, mkTripleExp_apply_two] <;> omega
    simp only [hle, ↓reduceIte]
    let p : TriangularMonomIdx (2 * s) :=
      ⟨(⟨q₁.1.1.val + q₂.1.1.val, by omega⟩, ⟨q₁.1.2.val + q₂.1.2.val, by omega⟩),
        by dsimp; omega⟩
    have hsub_eq : cohomogTripleExp s s q₂ - homogTripleExp s q₁ = dualFourSExp s p := by
      ext i
      rw [Finsupp.tsub_apply]
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        simp only [cohomogTripleExp, homogTripleExp, dualFourSExp, p,
          mkTripleExp_apply_zero, mkTripleExp_apply_one, mkTripleExp_apply_two] <;> omega
    rw [hsub_eq, vandermondeDualPoly_coeff_dualFourSExp]
    simp only [vandermondeHankelMatrix, p]
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ring

private lemma degreeFiveS_monomial_mem_specialFiberIdeal {k : Type*} [Field k]
    (s : ℕ) {τ : k} (hdet : (vandermondeHankelMatrix s τ).det ≠ 0)
    {d : Fin 3 →₀ ℕ} (hd : d 0 + d 1 + d 2 = 5 * s) :
    MvPolynomial.monomial d (1 : k) ∈ vandermondeSpecialFiberIdeal s τ := by
  classical
  by_cases hbox : d 0 < 2 * s + 1 ∧ d 1 < 2 * s + 1 ∧ d 2 < 2 * s + 1
  · rcases hbox with ⟨h0, h1, h2⟩
    let a₂ := 2 * s - d 0
    let b₂ := 2 * s - d 1
    have hab₂ : a₂ + b₂ ≤ s := by omega
    let q₂ : TriangularMonomIdx s := ⟨(⟨a₂, by omega⟩, ⟨b₂, by omega⟩), hab₂⟩
    have hd_eq : d = cohomogTripleExp s s q₂ := by
      rw [eq_mkTripleExp_of_fin_three d]
      unfold cohomogTripleExp
      congr 1 <;> dsimp [q₂, a₂, b₂] <;> omega
    let H := vandermondeHankelMatrix s τ
    have hUnit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
    let x : TriangularMonomIdx s → k := H⁻¹.mulVec (Pi.single q₂ 1)
    have hHx : H.mulVec x = Pi.single q₂ 1 := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hUnit, Matrix.one_mulVec]
    let g : MvPolynomial (Fin 3) k :=
      ∑ q₁ : TriangularMonomIdx s, MvPolynomial.monomial (homogTripleExp s q₁) (x q₁)
    rcases mul_vandermondeDualPoly_coeff_of_degree_s s τ x with ⟨hother, hfive⟩
    have hdiff_cube :
        MvPolynomial.monomial d (1 : k) - g * vandermondeDualPoly s τ ∈
          vandermondeCubeIdeal k s := by
      rw [mem_vandermondeCubeIdeal_iff]
      intro b
      rw [MvPolynomial.coeff_sub]
      by_cases hsum : (cubeBoxExp b) 0 + (cubeBoxExp b) 1 + (cubeBoxExp b) 2 = 5 * s
      · let ab := 2 * s - b.1.val
        let bb := 2 * s - b.2.1.val
        have hab_le : ab + bb ≤ s := by
          have hb0 := b.1.isLt
          have hb1 := b.2.1.isLt
          have hb2 := b.2.2.isLt
          simp only [cubeBoxExp, mkTripleExp_apply_zero, mkTripleExp_apply_one,
            mkTripleExp_apply_two] at hsum
          omega
        let qb : TriangularMonomIdx s := ⟨(⟨ab, by omega⟩, ⟨bb, by omega⟩), hab_le⟩
        have hb_eq : cubeBoxExp b = cohomogTripleExp s s qb := by
          have hb0 := b.1.isLt
          have hb1 := b.2.1.isLt
          have hb2 := b.2.2.isLt
          simp only [cubeBoxExp, mkTripleExp_apply_zero, mkTripleExp_apply_one,
            mkTripleExp_apply_two] at hsum
          unfold cubeBoxExp cohomogTripleExp
          congr 1 <;> dsimp [qb, ab, bb] <;> omega
        rw [hd_eq, hb_eq, hfive qb, hHx, MvPolynomial.coeff_monomial]
        by_cases hqq : q₂ = qb
        · rw [hqq]; simp
        · have hne_exp : cohomogTripleExp s s q₂ ≠ cohomogTripleExp s s qb := fun h =>
            hqq (cohomogTripleExp_injective (by omega) h)
          have hne_symm : qb ≠ q₂ := Ne.symm hqq
          simp [hne_exp, Pi.single_eq_of_ne hne_symm]
      · rw [hother (cubeBoxExp b) hsum, sub_zero, MvPolynomial.coeff_monomial]
        have hne : d ≠ cubeBoxExp b := by
          intro heq
          apply hsum
          rw [← heq]
          exact hd
        simp [hne]
    have hmul_mem : g * vandermondeDualPoly s τ ∈ vandermondeSpecialFiberIdeal s τ :=
      Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, mul_comm _ _⟩)
    have hsum_eq : MvPolynomial.monomial d (1 : k) =
        (MvPolynomial.monomial d (1 : k) - g * vandermondeDualPoly s τ) +
          g * vandermondeDualPoly s τ := by ring
    rw [hsum_eq]
    exact Ideal.add_mem _ (Submodule.mem_sup_left hdiff_cube) hmul_mem
  · refine Submodule.mem_sup_left ((mem_vandermondeCubeIdeal_iff s _).mpr fun b => ?_)
    rw [MvPolynomial.coeff_monomial]
    have hne : d ≠ cubeBoxExp b := by
      intro heq
      apply hbox
      rw [heq]
      exact ⟨b.1.isLt, b.2.1.isLt, b.2.2.isLt⟩
    simp [hne]

/-- **Vandermonde–Gorenstein Special-Fiber Socle Blowup Theorem**:
Over any field `k` (including `char(k) = 2`), for every `s ≥ 1` and every `τ ∈ k` whose powers
`τ^0, ..., τ^(s(s + 1))` are pairwise distinct, the socle of
`Q_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)` satisfies
`2s + 3 ≤ dim_k Soc(Q_s)`. -/
theorem vandermondeSocle_finrank_ge {k : Type*} [Field k] {s : ℕ} (hs : 1 ≤ s) {τ : k}
    (hτ : ∀ m n : ℕ, m ≤ s * (s + 1) → n ≤ s * (s + 1) → τ ^ m = τ ^ n → m = n) :
    2 * s + 3 ≤ Module.finrank k (vandermondeSpecialFiberSocle s τ) := by
  classical
  have : Module.Finite k (vandermondeSpecialFiberQuot s τ) :=
    vandermondeSpecialFiberQuot_finite s τ
  have hdet : (vandermondeHankelMatrix s τ).det ≠ 0 :=
    vandermondeHankelMatrix_det_ne_zero s hτ
  let polyLift : (TriangularMonomIdx (s + 1) → k) →ₗ[k] MvPolynomial (Fin 3) k :=
    { toFun := fun w =>
        ∑ q' : TriangularMonomIdx (s + 1),
          MvPolynomial.monomial (cohomogTripleExp s (s + 1) q') (w q')
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, LinearMap.map_smul, RingHom.id_apply, Finset.smul_sum] }
  let quotMap : (TriangularMonomIdx (s + 1) → k) →ₗ[k] vandermondeSpecialFiberQuot s τ :=
    (Ideal.Quotient.mkₐ k (vandermondeSpecialFiberIdeal s τ)).toLinearMap.comp polyLift
  have hmem_socle : ∀ w : TriangularMonomIdx (s + 1) → k,
      quotMap w ∈ vandermondeSpecialFiberSocle s τ := by
    intro w i
    change Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ) (MvPolynomial.X i) *
      Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ) (polyLift w) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    dsimp [polyLift]
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun q' _ => ?_
    have hexp_eq :
        (MvPolynomial.X i : MvPolynomial (Fin 3) k) *
          MvPolynomial.monomial (cohomogTripleExp s (s + 1) q') (w q') =
        MvPolynomial.C (w q') *
          MvPolynomial.monomial (Finsupp.single i 1 + cohomogTripleExp s (s + 1) q') (1 : k) := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
    rw [hexp_eq]
    refine Ideal.mul_mem_left _ _ (degreeFiveS_monomial_mem_specialFiberIdeal s hdet ?_)
    have hq' := q'.2
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      simp only [Finsupp.add_apply, cohomogTripleExp, mkTripleExp_apply_zero,
        mkTripleExp_apply_one, mkTripleExp_apply_two]
    · have h0 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 1 := Finsupp.single_eq_same
      have h1 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h2 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      rw [h0, h1, h2]; omega
    · have h0 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h1 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 1 := Finsupp.single_eq_same
      have h2 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      rw [h0, h1, h2]; omega
    · have h0 : (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h1 : (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h2 : (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = 1 := Finsupp.single_eq_same
      rw [h0, h1, h2]; omega
  let socleEmbed : (TriangularMonomIdx (s + 1) → k) →ₗ[k] vandermondeSpecialFiberSocle s τ :=
    quotMap.codRestrict (vandermondeSpecialFiberSocle s τ) hmem_socle
  let relLift : (TriangularMonomIdx (s - 1) → k) →ₗ[k] MvPolynomial (Fin 3) k :=
    { toFun := fun y =>
        ∑ r : TriangularMonomIdx (s - 1),
          MvPolynomial.monomial (homogTripleExp (s - 1) r) (y r)
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, LinearMap.map_smul, RingHom.id_apply, Finset.smul_sum] }
  let relMap : (TriangularMonomIdx (s - 1) → k) →ₗ[k] (TriangularMonomIdx (s + 1) → k) :=
    { toFun := fun y q' =>
        (vandermondeDualPoly s τ * relLift y).coeff (cohomogTripleExp s (s + 1) q')
      map_add' := fun y₁ y₂ => by
        funext q'
        simp only [Pi.add_apply, map_add, mul_add, AddMonoidAlgebra.coeff_add]
        rfl
      map_smul' := fun c y => by
        funext q'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.map_smul,
          mul_smul_comm, MvPolynomial.coeff_smul] }
  have hker_le : LinearMap.ker socleEmbed ≤ LinearMap.range relMap := by
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hquot_zero : quotMap w = 0 := congr_arg Subtype.val hw
    change Ideal.Quotient.mk (vandermondeSpecialFiberIdeal s τ) (polyLift w) = 0 at hquot_zero
    rw [Ideal.Quotient.eq_zero_iff_mem] at hquot_zero
    unfold vandermondeSpecialFiberIdeal at hquot_zero
    rw [Submodule.mem_sup] at hquot_zero
    rcases hquot_zero with ⟨hcube, hcube_mem, hprin, hprin_mem, hsum_eq⟩
    rw [Ideal.mem_span_singleton] at hprin_mem
    rcases hprin_mem with ⟨g, rfl⟩
    let y : TriangularMonomIdx (s - 1) → k :=
      fun r => g.coeff (homogTripleExp (s - 1) r)
    refine ⟨y, ?_⟩
    funext q'
    have hq' := q'.2
    have hbox_q' :
        (cohomogTripleExp s (s + 1) q') 0 < 2 * s + 1 ∧
        (cohomogTripleExp s (s + 1) q') 1 < 2 * s + 1 ∧
        (cohomogTripleExp s (s + 1) q') 2 < 2 * s + 1 := by
      simp only [cohomogTripleExp, mkTripleExp_apply_zero, mkTripleExp_apply_one,
        mkTripleExp_apply_two]
      omega
    let bq : CubeBox s :=
      (⟨_, hbox_q'.1⟩, ⟨_, hbox_q'.2.1⟩, ⟨_, hbox_q'.2.2⟩)
    have hbq_eq : cohomogTripleExp s (s + 1) q' = cubeBoxExp bq :=
      eq_mkTripleExp_of_fin_three _
    have hcube_zero : hcube.coeff (cohomogTripleExp s (s + 1) q') = 0 := by
      rw [hbq_eq]
      exact (mem_vandermondeCubeIdeal_iff s hcube).mp hcube_mem bq
    have hpoly_coeff : (polyLift w).coeff (cohomogTripleExp s (s + 1) q') = w q' := by
      dsimp [polyLift]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single q']
      · simp [MvPolynomial.coeff_monomial]
      · intro q₂ _ hq₂
        rw [MvPolynomial.coeff_monomial]
        have hne : cohomogTripleExp s (s + 1) q₂ ≠ cohomogTripleExp s (s + 1) q' := fun h =>
          hq₂ (cohomogTripleExp_injective (by omega) h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ q') hnot
    have hfg_eq : (vandermondeDualPoly s τ * relLift y).coeff (cohomogTripleExp s (s + 1) q') =
        (vandermondeDualPoly s τ * g).coeff (cohomogTripleExp s (s + 1) q') := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : uv.1 0 + uv.1 1 + uv.1 2 = 4 * s
      · have hv_sum : uv.2 0 + uv.2 1 + uv.2 2 = s - 1 := by
          have h0 : uv.1 0 + uv.2 0 = (cohomogTripleExp s (s + 1) q') 0 := by
            rw [← Finsupp.add_apply, huv]
          have h1 : uv.1 1 + uv.2 1 = (cohomogTripleExp s (s + 1) q') 1 := by
            rw [← Finsupp.add_apply, huv]
          have h2 : uv.1 2 + uv.2 2 = (cohomogTripleExp s (s + 1) q') 2 := by
            rw [← Finsupp.add_apply, huv]
          simp only [cohomogTripleExp, mkTripleExp_apply_zero, mkTripleExp_apply_one,
            mkTripleExp_apply_two] at h0 h1 h2
          omega
        let r₀ : TriangularMonomIdx (s - 1) :=
          ⟨(⟨uv.2 0, by omega⟩, ⟨uv.2 1, by omega⟩), by dsimp; omega⟩
        have huv2_eq : uv.2 = homogTripleExp (s - 1) r₀ := by
          rw [eq_mkTripleExp_of_fin_three uv.2]
          unfold homogTripleExp
          congr 1
          dsimp [r₀]
          omega
        have hrel_coeff : (relLift y).coeff (homogTripleExp (s - 1) r₀) = y r₀ := by
          dsimp [relLift]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single r₀]
          · simp [MvPolynomial.coeff_monomial]
          · intro r' _ hr'
            rw [MvPolynomial.coeff_monomial]
            have hne : homogTripleExp (s - 1) r' ≠ homogTripleExp (s - 1) r₀ := fun h =>
              hr' (homogTripleExp_injective (s - 1) h)
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_univ r₀) hnot
        rw [huv2_eq, hrel_coeff]
      · rw [vandermondeDualPoly_coeff_eq_zero_of_sum_ne s τ hu, zero_mul, zero_mul]
    change (vandermondeDualPoly s τ * relLift y).coeff (cohomogTripleExp s (s + 1) q') = w q'
    have hcoeff_sum :
        (hcube + vandermondeDualPoly s τ * g).coeff (cohomogTripleExp s (s + 1) q') =
          hcube.coeff (cohomogTripleExp s (s + 1) q') +
            (vandermondeDualPoly s τ * g).coeff (cohomogTripleExp s (s + 1) q') := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [hfg_eq, ← hpoly_coeff, ← hsum_eq, hcoeff_sum, hcube_zero, zero_add]
  have hker_dim :
      Module.finrank k (LinearMap.ker socleEmbed) ≤
        Fintype.card (TriangularMonomIdx (s - 1)) := by
    calc
      Module.finrank k (LinearMap.ker socleEmbed)
          ≤ Module.finrank k (LinearMap.range relMap) := Submodule.finrank_mono hker_le
      _ ≤ Module.finrank k (TriangularMonomIdx (s - 1) → k) := LinearMap.finrank_range_le relMap
      _ = Fintype.card (TriangularMonomIdx (s - 1)) := Module.finrank_pi k
  have hrn := LinearMap.finrank_range_add_finrank_ker socleEmbed
  rw [Module.finrank_pi k] at hrn
  have hrange_le :
      Module.finrank k (LinearMap.range socleEmbed) ≤
        Module.finrank k (vandermondeSpecialFiberSocle s τ) :=
    Submodule.finrank_le (LinearMap.range socleEmbed)
  have hgap := triangularMonomIdx_gap hs
  omega

end VandermondeSpecialFiberSocleBlowup

/-! ### Part IV: Unconditional Characteristic-Two Instantiation and Constant-Rank Divergence -/

section CharTwoUnconditionalDivergence

private instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma ratFunc_X_pow_injective {K : Type*} [Field K] :
    ∀ m n : ℕ, (RatFunc.X : RatFunc K) ^ m = (RatFunc.X : RatFunc K) ^ n → m = n := by
  intro m n hpow
  have halg :
      algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X : Polynomial K) ^ m) =
        algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X : Polynomial K) ^ n) := by
    simpa [map_pow, RatFunc.algebraMap_X] using hpow
  have hpoly : (Polynomial.X : Polynomial K) ^ m = (Polynomial.X : Polynomial K) ^ n :=
    (RatFunc.algebraMap_injective K) halg
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

/-- **Unconditional Characteristic-Two Socle Blowup (`k = RatFunc (ZMod 2)`)**:
Over the characteristic-two rational function field `RatFunc (ZMod 2)` (`char(k) = 2`) at
`τ = RatFunc.X`, for **every** `s ≥ 1` the special-fiber compressed Gorenstein quotient
`Q_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)` satisfies
`2s + 3 ≤ dim_k Soc(Q_s)`. -/
theorem charTwo_vandermondeSocle_unbounded {s : ℕ} (hs : 1 ≤ s) :
    2 * s + 3 ≤
      Module.finrank (RatFunc (ZMod 2))
        (vandermondeSpecialFiberSocle s (RatFunc.X : RatFunc (ZMod 2))) :=
  vandermondeSocle_finrank_ge hs (fun m n _ _ h => ratFunc_X_pow_injective m n h)

/-- **Mixed-Characteristic `(0, 2)` Constant Total Rank vs. Mod-Two Socle Blowup Barrier**:
Over `k = RatFunc (ZMod 2)` (`[Field k]`, `[CharP k 2]`), for **every** integer `s ≥ 1`:
1. Every zero-constant-term mixed-characteristic lift `(x^(2s + 1), y^(2s + 1), z^(2s + 1), 2 - f̃)`
   in `ℤ[x, y, z]` is minimally resolved with respect to `(2, x, y, z)` by an exact Koszul complex
   concentrated in `[0, 4]` of **constant total Betti rank `16 = 2^4`**;
2. Meanwhile, in the characteristic-two special fiber
   `Q_s = k[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)`, the `k`-vector space socle
   dimension satisfies `2s + 3 ≤ dim_k Soc(Q_s)`, exceeding every prescribed bound `B_target` once
   `s ≥ B_target`. -/
theorem mixedCharTwistedLift_constantRank_vs_modTwoSocleBlowup :
    let k := RatFunc (ZMod 2)
    CharP k 2 ∧
    ∀ {s : ℕ}, 1 ≤ s →
      (∀ {fLift : MvPolynomial (Fin 3) ℤ},
        MvPolynomial.constantCoeff fLift = 0 →
          let r := twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : ℤ) fLift
          let K := iteratedScalarCone r
          let M := Ideal.span (insert (MvPolynomial.C (2 : ℤ))
            (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ)))
          K.SupportedUpTo 4 ∧
          K.IsMinimal M ∧
          (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
          K.totalRank 4 = 16) ∧
      2 * s + 3 ≤ Module.finrank k (vandermondeSpecialFiberSocle s (RatFunc.X : k)) := by
  refine ⟨inferInstance, fun {s} hs => ⟨?_, charTwo_vandermondeSocle_unbounded hs⟩⟩
  intro fLift hf
  rcases threeVarTwistedUniformizer_totalRank_eq_sixteen s hf with
    ⟨hsupp, hmin, _, hex, htot⟩
  exact ⟨hsupp, hmin, hex, htot⟩

/-- Functorial mod-`2` specialization from the mixed-characteristic `(0, 2)` domain
`Polynomial ℤ` (`ℤ[t]`) to the characteristic-two rational function field `RatFunc (ZMod 2)`
(`𝔽₂(t)`), mapping `2 ↦ 0` and `t ↦ X`, so the exact mixed-characteristic lift
`(x^(2s+1), y^(2s+1), z^(2s+1), 2 - vandermondeDualPoly s t)` over `ℤ[t][x, y, z]` has constant
Koszul total Betti rank `16` while its literal mod-`2` specialization generates
`vandermondeSpecialFiberIdeal s RatFunc.X` with socle dimension `≥ 2s + 3`. -/
theorem exactVandermondeLift_constantRank_and_specialFiber :
    let B := Polynomial ℤ
    let k := RatFunc (ZMod 2)
    let modTwoHom : B →+* k :=
      Polynomial.eval₂RingHom (Int.castRingHom k) (RatFunc.X : k)
    modTwoHom (2 : B) = 0 ∧
    modTwoHom (Polynomial.X : B) = (RatFunc.X : k) ∧
    ∀ {s : ℕ}, 1 ≤ s →
      let rLift := twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : B)
        (vandermondeDualPoly s (Polynomial.X : B))
      let K := iteratedScalarCone rLift
      let M := Ideal.span (insert (MvPolynomial.C (2 : B))
        (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) B)))
      K.SupportedUpTo 4 ∧
      K.IsMinimal M ∧
      (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
      K.totalRank 4 = 16 ∧
      Ideal.span (Set.range (MvPolynomial.map modTwoHom ∘ rLift)) =
        vandermondeSpecialFiberIdeal s (RatFunc.X : k) ∧
      2 * s + 3 ≤ Module.finrank k (vandermondeSpecialFiberSocle s (RatFunc.X : k)) := by
  let B := Polynomial ℤ
  let k := RatFunc (ZMod 2)
  let modTwoHom : B →+* k :=
    Polynomial.eval₂RingHom (Int.castRingHom k) (RatFunc.X : k)
  have htwo_zero : modTwoHom (2 : B) = 0 := by
    rw [map_ofNat]
    simpa using (CharP.cast_eq_zero k 2)
  have hX_map : modTwoHom (Polynomial.X : B) = (RatFunc.X : k) := by
    dsimp [modTwoHom]
    exact Polynomial.eval₂_X _ _
  refine ⟨htwo_zero, hX_map, fun {s} hs => ?_⟩
  have he : ∀ _ : Fin 3, 1 ≤ 2 * s + 1 := fun _ => by omega
  have htwo_reg : ∀ b : B, (2 : B) * b = 0 → b = 0 := by
    intro b hb
    have h2ne : (2 : B) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial ℤ => p.coeff 0) h0
      norm_num at hc
    exact (mul_eq_zero.mp hb).resolve_left h2ne
  have hf_const : MvPolynomial.constantCoeff (vandermondeDualPoly s (Polynomial.X : B)) = 0 :=
    vandermondeDualPoly_constantCoeff_eq_zero hs (Polynomial.X : B)
  rcases twistedUniformizer_koszul_totalRank he htwo_reg hf_const with
    ⟨hsupp, hmin, _, hex, htot⟩
  have hsixteen : (2 : ℕ) ^ (3 + 1) = 16 := rfl
  have hmap_poly :
      MvPolynomial.map modTwoHom (vandermondeDualPoly s (Polynomial.X : B)) =
        vandermondeDualPoly s (RatFunc.X : k) := by
    unfold vandermondeDualPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.map_monomial]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_pow, hX_map]
  have hideal_eq :
      Ideal.span (Set.range (MvPolynomial.map modTwoHom ∘
          twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : B)
            (vandermondeDualPoly s (Polynomial.X : B)))) =
        vandermondeSpecialFiberIdeal s (RatFunc.X : k) := by
    have hrange :
        Set.range (MvPolynomial.map modTwoHom ∘
          twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : B)
            (vandermondeDualPoly s (Polynomial.X : B))) =
        insert (- vandermondeDualPoly s (RatFunc.X : k))
          (Set.range (fun i : Fin 3 =>
            (MvPolynomial.X i : MvPolynomial (Fin 3) k) ^ (2 * s + 1))) := by
      ext q
      simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · left
          dsimp only [twistedUniformizerSeq]
          rw [Fin.snoc_last, map_sub, MvPolynomial.map_C, htwo_zero, map_zero, zero_sub, hmap_poly]
        · right
          refine ⟨i, ?_⟩
          dsimp only [twistedUniformizerSeq]
          rw [Fin.snoc_castSucc, map_pow, MvPolynomial.map_X]
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨Fin.last 3, ?_⟩
          dsimp only [twistedUniformizerSeq]
          rw [Fin.snoc_last, map_sub, MvPolynomial.map_C, htwo_zero, map_zero, zero_sub, hmap_poly]
        · refine ⟨Fin.castSucc i, ?_⟩
          dsimp only [twistedUniformizerSeq]
          rw [Fin.snoc_castSucc, map_pow, MvPolynomial.map_X]
    rw [hrange, Ideal.span_insert, sup_comm]
    unfold vandermondeSpecialFiberIdeal vandermondeCubeIdeal
    congr 1
    exact Ideal.span_singleton_neg (vandermondeDualPoly s (RatFunc.X : k))
  exact ⟨hsupp, hmin, hex, htot.trans hsixteen, hideal_eq, charTwo_vandermondeSocle_unbounded hs⟩

end CharTwoUnconditionalDivergence

end TruthMines.BuchsbaumEisenbudHorrocks
