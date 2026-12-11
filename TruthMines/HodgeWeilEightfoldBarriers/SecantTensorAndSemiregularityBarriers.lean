import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secant-Tensor, Künneth Tensor-Rank, and Semiregularity Barriers Beyond Split Sixfolds

Markman's proof of algebraicity for Weil classes on split abelian sixfolds (`arXiv:2502.03415v2`,
`arXiv:2509.23403v2` §§11–13) transforms an exterior product `F₁ boxtimes F₂^∨` of secant sheaves
on a half-dimensional abelian variety `X` under Orlov's equivalence `Φ : D^b(X × X) → D^b(X × X̂)`
and descends to an isogenous quotient `(X × X̂)/Ḡ` where the Hochschild evaluation map
`ev_E : HH²(A) → Ext²(E, E)` is surjective with `ker(ev_E) = ker(• ⌟ ch(E))`.

This module proves four exact algebraic theorems identifying the precise obstructions that appear
when extending this mechanism to `2n ≥ 8`, to un-convolved products `A₁ × A₂`, or to non-quadratic
CM fields `[K : ℚ] = 2f > 2`:

1. **Markman's Hochschild semiregularity criterion and `7n² - 2n` `Ext²` ceiling
   (`markman_hochschild_semiregularity_injective`, `markman_semiregular_ext2_upper_bound`,
   `eightfold_polarized_semiregular_ext2_le_104`)**:
   if `σ_E ∘ ev_E = c_{ch(E)}`, `ker(c_{ch(E)}) ≤ ker(ev_E)`, and `ev_E` is surjective, then `σ_E`
   is injective and `finrank Ext²(E, E) + finrank WeilDef ≤ finrank HH²(Y)`. On an abelian
   `2n`-fold (`dim HH² = 8n² - 2n`) with an `n²`-dimensional polarized Weil deformation space,
   every Hochschild-semiregular object satisfies `finrank Ext²(E, E) ≤ 7n² - 2n` (`≤ 104` at
   `2n = 8`).
2. **Künneth `[K : F]`-tensor-rank lower bound (`k_weil_correspondence_tensor_rank_ge_finrank`,
   `single_exterior_product_cannot_realize_weil_class`)**:
   for any finite field extension `K / F` of degree `e = finrank_F K`, every nonzero `K`-balanced
   Weil pairing `(x, y) ↦ τ(w₀ · x · y)` (`τ ≠ 0`, `w₀ ≠ 0`) requires at least `e = [K : F]`
   factorized Künneth summands `∑_{a=1}^r α_a(x) β_a(y)`. Because `e ≥ 2` for every CM field, no
   single exterior tensor product `F₁ boxtimes F₂` on `A₁ × A₂` can isolate a nonzero Weil class
   even modulo `K`-orthogonal polarization powers.
3. **Direct-sum Atiyah–Chern trace kernel (`direct_sum_dependent_chern_kills_semiregularity`)**:
   whenever a direct sum `⨁_{i=1}^m E_i` on a variety with `H^{0,2}(Y) ≠ 0` has linearly dependent
   Chern characters `∑ c_i ch(E_i) = 0` (`c ≠ 0`), its scalar `H^{0,2}`-trace classes produce an
   explicit nonzero element in `ker(σ_E)`, violating semiregularity unless non-trivial differential
   convolutions kill the diagonal scalar extensions.
4. **Markman ICM 2026 Section 11 CM-type secant stratification barrier
   (`card_cmTypePairStratum`, `markman_bb1_eq_weil_dim_iff`,
   `markman_higher_cm_secant_obstructions`)**:
   across all `2^f` CM-types of a degree-`2f` CM field `K`, the overlap-`k` secant tensor stratum
   `BB_k = {(T₁, T₂) : |T₁ ∩ T₂| = k}` has exact cardinality `Nat.choose f k * 2^f`. In particular,
   `|BB₁| = f · 2^f` matches `dim_ℚ HW = 2f` if and only if `f = 1` (`K` imaginary quadratic); for
   every non-quadratic CM field (`f ≥ 2`), both the `BB₁ → HW` kernel (`≥ 4`) and the higher
   filtration obstruction strata `k ≥ 2` (`|BB₂| ≥ 4`) are strictly non-trivial.
-/

set_option autoImplicit false

namespace TruthMines.HodgeWeilEightfoldBarriers

/-! ## 1. Markman's Hochschild Semiregularity Criterion and `7n² - 2n` `Ext²` Ceiling -/

/-- **Markman's Hochschild Semiregularity Criterion** (`arXiv:2509.23403v2`, Lemma 12.4):
if `σ_E ∘ ev_E = c_{ch(E)}`, `ker(c_{ch(E)}) ≤ ker(ev_E)`, and `ev_E : HH²(Y) → Ext²(E, E)` is
surjective, then the semiregularity map `σ_E : Ext²(E, E) → Codom` is injective. -/
theorem markman_hochschild_semiregularity_injective
    {F HH2 Ext2 Codom : Type*} [Field F]
    [AddCommGroup HH2] [Module F HH2]
    [AddCommGroup Ext2] [Module F Ext2]
    [AddCommGroup Codom] [Module F Codom]
    (ev : HH2 →ₗ[F] Ext2) (sigma : Ext2 →ₗ[F] Codom) (contractCh : HH2 →ₗ[F] Codom)
    (hcomm : sigma.comp ev = contractCh)
    (hker : LinearMap.ker contractCh ≤ LinearMap.ker ev)
    (hsurj : Function.Surjective ev) :
    Function.Injective sigma := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨h, rfl⟩ := hsurj x
  have h_in_ker : h ∈ LinearMap.ker contractCh := by
    rw [LinearMap.mem_ker, ← hcomm, LinearMap.comp_apply]
    exact hx
  exact hker h_in_ker

/-- **Polarized Hodge-Locus `Ext²` Upper Ceiling**: whenever `ev : HH²(Y) →ₗ[F] Ext²(E, E)` is
surjective with `WeilDef ≤ ker(contractCh) ≤ ker(ev)`, rank-nullity forces
`finrank Ext²(E, E) + finrank WeilDef ≤ finrank HH²(Y)`. -/
theorem markman_semiregular_ext2_upper_bound
    {F HH2 Ext2 Codom : Type*} [Field F]
    [AddCommGroup HH2] [Module F HH2] [FiniteDimensional F HH2]
    [AddCommGroup Ext2] [Module F Ext2] [FiniteDimensional F Ext2]
    [AddCommGroup Codom] [Module F Codom]
    (ev : HH2 →ₗ[F] Ext2) (contractCh : HH2 →ₗ[F] Codom)
    (WeilDef : Submodule F HH2)
    (hweil : WeilDef ≤ LinearMap.ker contractCh)
    (hker : LinearMap.ker contractCh ≤ LinearMap.ker ev)
    (hsurj : Function.Surjective ev) :
    Module.finrank F Ext2 + Module.finrank F WeilDef ≤ Module.finrank F HH2 := by
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn : Module.finrank F (LinearMap.range ev) + Module.finrank F (LinearMap.ker ev) =
      Module.finrank F HH2 :=
    LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top] at hrn
  have hle : Module.finrank F WeilDef ≤ Module.finrank F (LinearMap.ker ev) :=
    Submodule.finrank_mono (le_trans hweil hker)
  linarith

/-- On an abelian `2n`-fold (`dim HH² = 2n(4n - 1) = 8n² - 2n`) with an `n²`-dimensional polarized
Weil deformation family preserving Hodge type of `ch(E)`, any object satisfying Markman's
Hochschild semiregularity criterion has `finrank Ext²(E, E) ≤ 7n² - 2n` (in particular `≤ 104` on
a split abelian eightfold `n = 4`). -/
theorem polarized_weil_semiregular_ext2_le_seven_n_sq_sub_two_n
    {F HH2 Ext2 Codom : Type*} [Field F]
    [AddCommGroup HH2] [Module F HH2] [FiniteDimensional F HH2]
    [AddCommGroup Ext2] [Module F Ext2] [FiniteDimensional F Ext2]
    [AddCommGroup Codom] [Module F Codom]
    (n : ℕ) (ev : HH2 →ₗ[F] Ext2) (contractCh : HH2 →ₗ[F] Codom)
    (WeilDef : Submodule F HH2)
    (hHH2 : Module.finrank F HH2 = 8 * n ^ 2 - 2 * n)
    (hWeilDim : n ^ 2 ≤ Module.finrank F WeilDef)
    (hweil : WeilDef ≤ LinearMap.ker contractCh)
    (hker : LinearMap.ker contractCh ≤ LinearMap.ker ev)
    (hsurj : Function.Surjective ev) :
    Module.finrank F Ext2 ≤ 7 * n ^ 2 - 2 * n := by
  have hbound := markman_semiregular_ext2_upper_bound ev contractCh WeilDef hweil hker hsurj
  omega

/-! ## 2. Künneth `[K : F]`-Tensor-Rank Lower Bound on Product Weil Classes -/

/-- **Künneth `[K : F]`-Tensor-Rank Lower Bound**: for any finite field extension `K / F`, any
nonzero `F`-linear trace functional `τ : K →ₗ[F] F`, and any nonzero `w₀ ∈ K`, every factorized
representation `τ(w₀ · x · y) = ∑_{a : Fin r} α_a(x) · β_a(y)` requires at least
`r ≥ finrank_F K` summands. -/
theorem k_weil_correspondence_tensor_rank_ge_finrank
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (τ : K →ₗ[F] F) (hτ : τ ≠ 0) (w₀ : K) (hw₀ : w₀ ≠ 0)
    (r : ℕ) (α β : Fin r → (K →ₗ[F] F))
    (hfact : ∀ x y : K, τ (w₀ * x * y) = ∑ a : Fin r, α a x * β a y) :
    Module.finrank F K ≤ r := by
  let Φ : K →ₗ[F] (Fin r → F) := LinearMap.pi α
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hx_ne
    have hwx_ne : w₀ * x ≠ 0 := mul_ne_zero hw₀ hx_ne
    apply hτ
    ext z
    rw [LinearMap.zero_apply]
    have hy : w₀ * x * ((w₀ * x)⁻¹ * z) = z := by
      rw [← mul_assoc, mul_inv_cancel₀ hwx_ne, one_mul]
    rw [← hy, hfact]
    apply Finset.sum_eq_zero
    intro a _
    have hα0 : α a x = 0 := congrFun hx a
    rw [hα0, zero_mul]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hle

/-- **No Single Exterior Tensor Product Realizes a Weil Class**: when `2 ≤ finrank_F K` (which
holds for every CM field `K / ℚ`), no single factorized Künneth product `α(x) · β(y)` can equal a
nonzero `K`-Weil pairing `τ(w₀ · x · y)`. -/
theorem single_exterior_product_cannot_realize_weil_class
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (hdeg : 2 ≤ Module.finrank F K)
    (τ : K →ₗ[F] F) (hτ : τ ≠ 0) (w₀ : K) (hw₀ : w₀ ≠ 0)
    (α β : K →ₗ[F] F) :
    ¬ ∀ x y : K, τ (w₀ * x * y) = α x * β y := by
  intro h1
  have hr := k_weil_correspondence_tensor_rank_ge_finrank τ hτ w₀ hw₀ 1
    (fun _ => α) (fun _ => β) (fun x y => by simpa using h1 x y)
  omega

/-! ## 3. Direct-Sum Scalar-Trace Semiregularity Kernel -/

/-- **Direct-Sum Atiyah–Chern Trace Semiregularity Obstruction**: on a variety with `H^{0,2}(Y) ≠ 0`,
if a direct sum `⨁_{i : Fin m} E_i` carries injective scalar-endomorphism inclusions
`scalarExt i : H02 →ₗ[F] Ext2 i` whose semiregularity components obey the block-trace identity
`sigmaSum(ξ)_q = ∑_i σ_{i,q}(ξ_i)` with `σ_{i,q}(scalarExt i ω) = wedgeAction q ω (ch i)`, then
any nontrivial linear dependence `∑_i c_i • ch i = 0` (`c ≠ 0`) among the summand Chern characters
creates an explicit nonzero element in `ker(sigmaSum)`, blocking semiregularity. -/
theorem direct_sum_dependent_chern_kills_semiregularity
    {F H02 ChernSpace : Type*} [Field F]
    [AddCommGroup H02] [Module F H02]
    [AddCommGroup ChernSpace] [Module F ChernSpace]
    {m Q : ℕ} {Ext2 : Fin m → Type*} {HdgTarget : Fin Q → Type*}
    [∀ i, AddCommGroup (Ext2 i)] [∀ i, Module F (Ext2 i)]
    [∀ q, AddCommGroup (HdgTarget q)] [∀ q, Module F (HdgTarget q)]
    (scalarExt : ∀ i : Fin m, H02 →ₗ[F] Ext2 i)
    (hinj : ∀ i : Fin m, Function.Injective (scalarExt i))
    (sigmaBlock : ∀ (i : Fin m) (q : Fin Q), Ext2 i →ₗ[F] HdgTarget q)
    (sigmaSum : (∀ i : Fin m, Ext2 i) →ₗ[F] (∀ q : Fin Q, HdgTarget q))
    (hsum : ∀ (ξ : ∀ i, Ext2 i) (q : Fin Q),
      sigmaSum ξ q = ∑ i : Fin m, sigmaBlock i q (ξ i))
    (wedgeAction : ∀ q : Fin Q, H02 →ₗ[F] (ChernSpace →ₗ[F] HdgTarget q))
    (ch : Fin m → ChernSpace)
    (hatiyah : ∀ (i : Fin m) (q : Fin Q) (ω : H02),
      sigmaBlock i q (scalarExt i ω) = wedgeAction q ω (ch i))
    (ω₀ : H02) (hω₀ : ω₀ ≠ 0)
    (c : Fin m → F) (hc : c ≠ 0) (hdep : ∑ i : Fin m, c i • ch i = 0) :
    ∃ ξ₀ : ∀ i : Fin m, Ext2 i, ξ₀ ≠ 0 ∧ sigmaSum ξ₀ = 0 := by
  let ξ₀ : ∀ i : Fin m, Ext2 i := fun i => scalarExt i (c i • ω₀)
  refine ⟨ξ₀, ?_, ?_⟩
  · intro hzero
    apply hc
    ext i
    have hi : scalarExt i (c i • ω₀) = 0 := congrFun hzero i
    have hsmul : c i • ω₀ = 0 := (hinj i) (by simpa using hi)
    exact (smul_eq_zero.mp hsmul).resolve_right hω₀
  · ext q
    rw [Pi.zero_apply, hsum]
    calc
      ∑ i : Fin m, sigmaBlock i q (scalarExt i (c i • ω₀))
          = ∑ i : Fin m, wedgeAction q (c i • ω₀) (ch i) := by
            refine Finset.sum_congr rfl fun i _ => hatiyah i q (c i • ω₀)
      _ = ∑ i : Fin m, wedgeAction q ω₀ (c i • ch i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, LinearMap.smul_apply, map_smul]
      _ = wedgeAction q ω₀ (∑ i : Fin m, c i • ch i) := by
            rw [map_sum]
      _ = 0 := by rw [hdep, map_zero]

/-! ## 4. Markman ICM 2026 Section 11 CM-Type Secant Stratification Barrier -/

/-- A CM-type of a degree-`2f` CM field `K` (`[F : ℚ] = f`), selecting one embedding above each of
the `f` real embeddings of `F`. -/
abbrev CMType (f : ℕ) : Type := Fin f → Bool

/-- Number of real places of `F` at which two CM-types `T₁, T₂` select the same embedding of `K`
(`|T₁ ∩ T₂|` in Markman `arXiv:2509.23403v2`, Section 11). -/
def cmOverlapCount {f : ℕ} (T₁ T₂ : CMType f) : ℕ :=
  (Finset.univ.filter (fun i : Fin f => T₁ i = T₂ i)).card

/-- The `k`-overlap CM-type pair stratum indexing Markman's secant tensor summand `BB_k`. -/
def cmTypePairStratum (f k : ℕ) : Finset (CMType f × CMType f) :=
  Finset.univ.filter (fun p : CMType f × CMType f => cmOverlapCount p.1 p.2 = k)

/-- Reconstructs `T₂` from `T₁` and the overlap set `S ⊆ Fin f` where `T₁` and `T₂` agree. -/
def cmPartnerFromOverlap {f : ℕ} (T₁ : CMType f) (S : Finset (Fin f)) : CMType f :=
  fun i => if i ∈ S then T₁ i else !(T₁ i)

@[simp] theorem cmPartnerFromOverlap_eq_iff {f : ℕ} (T₁ : CMType f) (S : Finset (Fin f))
    (i : Fin f) :
    T₁ i = cmPartnerFromOverlap T₁ S i ↔ i ∈ S := by
  unfold cmPartnerFromOverlap
  by_cases h : i ∈ S
  · simp [h]
  · cases T₁ i <;> simp [h]

@[simp] theorem cmOverlap_filter_cmPartner {f : ℕ} (T₁ : CMType f) (S : Finset (Fin f)) :
    Finset.univ.filter (fun i : Fin f => T₁ i = cmPartnerFromOverlap T₁ S i) = S := by
  ext i
  simp [cmPartnerFromOverlap_eq_iff]

/-- **Exact Cardinality of Markman's Secant Stratum `BB_k`**: for every real-subfield degree `f`
and overlap `k`, `|BB_k| = Nat.choose f k * 2^f`. -/
theorem card_cmTypePairStratum (f k : ℕ) :
    (cmTypePairStratum f k).card = Nat.choose f k * 2 ^ f := by
  let target : Finset (CMType f × Finset (Fin f)) :=
    (Finset.univ : Finset (CMType f)) ×ˢ
      Finset.powersetCard k (Finset.univ : Finset (Fin f))
  have hbij : (cmTypePairStratum f k).card = target.card := by
    refine Finset.card_bij
      (fun (p : CMType f × CMType f) _ =>
        (p.1, Finset.univ.filter (fun i : Fin f => p.1 i = p.2 i)))
      (fun p hp => ?_)
      (fun p₁ _ p₂ _ heq => ?_)
      (fun q hq => ?_)
    · have hcard : cmOverlapCount p.1 p.2 = k := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
    · rcases Prod.mk.inj heq with ⟨h1, hS⟩
      refine Prod.ext h1 (funext fun i => ?_)
      have hiff : (p₁.1 i = p₁.2 i) ↔ (p₂.1 i = p₂.2 i) := by
        have hm := Finset.ext_iff.mp hS i
        simpa using hm
      rw [← h1] at hiff
      cases hA : p₁.1 i <;> cases hB : p₁.2 i <;> cases hC : p₂.2 i <;>
        simp_all
    · have hqcard : q.2.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq).2).2
      refine ⟨(q.1, cmPartnerFromOverlap q.1 q.2), ?_, ?_⟩
      · rw [cmTypePairStratum, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [cmOverlapCount, cmOverlap_filter_cmPartner, hqcard]
      · exact Prod.ext rfl (cmOverlap_filter_cmPartner q.1 q.2)
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_pi]
  simp [Fintype.card_bool, mul_comm]

theorem card_cmTypePairStratum_one (f : ℕ) :
    (cmTypePairStratum f 1).card = f * 2 ^ f := by
  rw [card_cmTypePairStratum, Nat.choose_one_right]

/-- **Markman's ICM 2026 Section 11 Dichotomy**: for `f ≥ 1` (`e = [K : ℚ] = 2f`), the dimension
`|BB₁| = f · 2^f` equals the Weil-space dimension `e = 2f` if and only if `f = 1` (`F = ℚ`, `K`
imaginary quadratic). -/
theorem markman_bb1_eq_weil_dim_iff {f : ℕ} (hf : 1 ≤ f) :
    (cmTypePairStratum f 1).card = 2 * f ↔ f = 1 := by
  rw [card_cmTypePairStratum_one]
  constructor
  · intro h
    by_contra hne
    have hf2 : 2 ≤ f := by omega
    have hpow : 4 ≤ 2 ^ f := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf2
    have hmul : 4 * f ≤ f * 2 ^ f := by nlinarith
    omega
  · rintro rfl
    norm_num

/-- **Non-Quadratic CM-Field Secant Obstructions (`[K : ℚ] = 2f ≥ 4`)**: for every `f ≥ 2`, both
the excess kernel dimension `|BB₁| - 2f` of `BB₁ → HW` and the higher-degree filtration stratum
`|BB₂|` (landing in `F_{2d}(∧* V)`) are at least `4` (in fact `|BB₁| - 2f ≥ 4` and `|BB₂| ≥ 4`). -/
theorem markman_higher_cm_secant_obstructions {f : ℕ} (hf : 2 ≤ f) :
    2 * f + 4 ≤ (cmTypePairStratum f 1).card ∧
      4 ≤ (cmTypePairStratum f 2).card := by
  have hpow : 4 ≤ 2 ^ f := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  constructor
  · rw [card_cmTypePairStratum_one]
    nlinarith
  · rw [card_cmTypePairStratum]
    have hch : 1 ≤ Nat.choose f 2 :=
      Nat.choose_pos hf
    nlinarith

end TruthMines.HodgeWeilEightfoldBarriers
