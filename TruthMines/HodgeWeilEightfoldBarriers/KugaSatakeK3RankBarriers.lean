import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kuga–Satake K3 Signature Ceilings and the Even-Clifford Sixfold Spinor Gap

Recent proofs of the Hodge conjecture for special K3 surfaces and their powers proceed by
embedding the transcendental quadratic space `(T(S), q)` (`rank T(S) = 22 - ρ(S)`, real signature
`(2, 20 - ρ(S))`) isometrically into a reference quadratic space `(V, Q)` whose Kuga–Satake
variety `KS(V)` decomposes into powers of a low-dimensional Weil abelian variety:

* Lombardo and Floccari–Fu (`arXiv:2504.13607v2`, Theorems 2.8 & 5.11) embed `T(S)` into
  `U_ℚ^⊕2 ⊕ ⟨-a⟩ ⊕ ⟨-b⟩` (signature `(2, 4)`) or `U_ℚ^⊕3 ⊕ ⟨-m⟩` (signature `(3, 4)`), reducing to
  Weil fourfolds (`dim_ℂ B = 4`, `KS  ∼ B^4`).
* The K3 quadratic-locus reduction in `Result 032` embeds `T(S)` into `U_ℚ^⊕2 ⊥ ⟨-1⟩^4`
  (signature `(2, 6)`, rank `8`), where the split Kuga–Satake spinor factor is an eightfold
  (`dim_ℂ B = 8`, `KS  ∼ B^8`).

This module establishes two unconditional barriers governing all such Kuga–Satake reductions:

1. **Basis-free Sylvester negative-index monotonicity and K3 Picard-number ceilings
   (`isometric_embedding_neg_finrank_le`, `k3_fourfold_locus_requires_picard_ge_16`,
   `k3_rank_eight_locus_requires_picard_ge_14`)**:
   if a quadratic space `(T, q_T)` containing an `n_T`-dimensional negative-definite subspace
   embeds `ℚ`-isometrically into any space `(V, q_V)` split orthogonally into a positive-semidefinite
   summand (of *arbitrary* dimension `p_V`) and an `n_V`-dimensional summand, then `n_T ≤ n_V`.
   Consequently, both Lombardo's `(2, 4)` locus and Floccari's `(3, 4)` locus force `ρ(S) ≥ 16`,
   and `U_ℚ^⊕2 ⊥ ⟨-1⟩^4` (signature `(2, 6)`) forces `ρ(S) ≥ 14`, excluding every projective K3
   surface of Picard number `1 ≤ ρ(S) ≤ 13`.
2. **Power-of-two Kuga–Satake spinor dimension theorem and the sixfold parity gap
   (`even_clifford_simple_spinor_complex_dim_eq_pow_two`,
   `sixfold_never_kuga_satake_simple_spinor_factor`,
   `generic_k3_kuga_satake_spinor_dim_ge_1024`)**:
   for any even-rank quadratic space `V` of rank `2m ≥ 4` whose even Clifford algebra `C⁺(V)`
   (`dim_ℚ = 2^(2m - 1)`) is a central simple algebra `Mat_t(D)` (`dim_K D = s²`) over an
   imaginary quadratic center `K`, every simple `C⁺(V)`-module `S = D^⊕t` has complex abelian
   dimension `(1/2) dim_ℚ S = 2^(m - 1 + a)` for some `a ≤ m - 1` (`s = 2^a`). In particular,
   `dim_ℂ B` is *never* `6` (explaining algebraically why Markman's split Weil sixfold theorem
   cannot unlock a new even-rank Kuga–Satake K3 step between `m = 3`, `dim = 4` and `m = 4`,
   `dim = 8`), and any Hodge-generic `ρ(S) = 1` K3 surface (`rank T(S) = 21`, `2m ≥ 22`) forces
   `dim_ℂ B ≥ 1024`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeWeilEightfoldBarriers

/-! ## 1. Basis-Free Sylvester Negative-Index Monotonicity over `ℚ` -/

/-- **Basis-Free Negative-Index Monotonicity**: if `NT ≤ T` is strictly negative-definite for `qT`
(`∀ x ∈ NT, x ≠ 0 → qT x < 0`), `f : T → qV` preserves the quadratic form (`qV (f x) = qT x`), and
`V` admits projections `projP : V →ₗ[ℚ] PV`, `projN : V →ₗ[ℚ] NV` decomposing `qV` as
`qV v = qP (projP v) + qN (projN v)` with `0 ≤ qP u` and `qN 0 = 0`, then
`finrank_ℚ NT ≤ finrank_ℚ NV` regardless of `finrank_ℚ PV`. -/
theorem isometric_embedding_neg_finrank_le
    {T V PV NV : Type*}
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup PV] [Module ℚ PV]
    [AddCommGroup NV] [Module ℚ NV] [FiniteDimensional ℚ NV]
    (qT : T → ℚ) (qV : V → ℚ) (qP : PV → ℚ) (qN : NV → ℚ)
    (NT : Submodule ℚ T)
    (hnegT : ∀ x : NT, x ≠ 0 → qT (x : T) < 0)
    (projP : V →ₗ[ℚ] PV) (projN : V →ₗ[ℚ] NV)
    (hsplit : ∀ v : V, qV v = qP (projP v) + qN (projN v))
    (hposP : ∀ u : PV, 0 ≤ qP u)
    (hqN0 : qN 0 = 0)
    (f : T →ₗ[ℚ] V) (hiso : ∀ x : T, qV (f x) = qT x) :
    Module.finrank ℚ NT ≤ Module.finrank ℚ NV := by
  let g : NT →ₗ[ℚ] NV := projN.comp (f.domRestrict NT)
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hx_ne
    have hlt : qT (x : T) < 0 := hnegT x hx_ne
    have hge : 0 ≤ qT (x : T) := by
      rw [← hiso (x : T), hsplit (f (x : T))]
      have hgx : projN (f (x : T)) = 0 := hx
      rw [hgx, hqN0, add_zero]
      exact hposP (projP (f (x : T)))
    linarith
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Explicit rational quadratic form of signature `(p, n)` on `(Fin p → ℚ) × (Fin n → ℚ)` with
positive weights `posW` (`> 0`) and negative weights `-negW` (`negW > 0`). -/
def splitSignatureQuadForm {p n : ℕ} (posW : Fin p → ℚ) (negW : Fin n → ℚ)
    (v : (Fin p → ℚ) × (Fin n → ℚ)) : ℚ :=
  (∑ i : Fin p, posW i * (v.1 i) ^ 2) + (-(∑ j : Fin n, negW j * (v.2 j) ^ 2))

/-- Explicit rational isometry `(x, y) ↦ ((x + y) / 2, (x - y) / 2)` from the rational hyperbolic
plane `2 x y` onto `u² - w²`, certifying that `U_ℚ^⊕k ⊥ ⟨-d₁, ..., -d_m⟩` has signature
`(k, k + m)`. -/
theorem hyperbolic_plane_rat_isometry (x y : ℚ) :
    let u := (x + y) / 2
    let w := (x - y) / 2
    u ^ 2 - w ^ 2 = x * y ∧ (2 * u) * (2 * u) - (2 * w) * (2 * w) = 4 * (x * y) := by
  constructor <;> ring

/-- Negative-definite subspace `{0} × (Fin n → ℚ)` inside `(Fin p → ℚ) × (Fin n → ℚ)`. -/
def negSubspace (p n : ℕ) : Submodule ℚ ((Fin p → ℚ) × (Fin n → ℚ)) :=
  LinearMap.ker (LinearMap.fst ℚ (Fin p → ℚ) (Fin n → ℚ))

theorem finrank_negSubspace (p n : ℕ) :
    Module.finrank ℚ (negSubspace p n) = n := by
  let e : (Fin n → ℚ) ≃ₗ[ℚ] negSubspace p n :=
    LinearEquiv.ofBijective
      ((LinearMap.inr ℚ (Fin p → ℚ) (Fin n → ℚ)).codRestrict (negSubspace p n) (fun x => rfl))
      ⟨fun x y hxy => by
          have h := congrArg Subtype.val hxy
          exact congrArg Prod.snd h,
       fun ⟨⟨u, w⟩, hu⟩ => by
          have hu0 : u = 0 := hu
          refine ⟨w, Subtype.ext ?_⟩
          change (0, w) = (u, w)
          rw [hu0]⟩
  rw [← e.finrank_eq, Module.finrank_pi]
  simp

/-- Any isometric embedding of a signature-`(p₁, n₁)` rational quadratic space into a
signature-`(p₂, n₂)` rational quadratic space forces `n₁ ≤ n₂` (independent of `p₁` and `p₂`). -/
theorem splitSignatureQuadForm_embedding_neg_le
    {p₁ n₁ p₂ n₂ : ℕ}
    (posW₁ : Fin p₁ → ℚ) (negW₁ : Fin n₁ → ℚ) (hneg₁ : ∀ j : Fin n₁, 0 < negW₁ j)
    (posW₂ : Fin p₂ → ℚ) (hpos₂ : ∀ i : Fin p₂, 0 ≤ posW₂ i) (negW₂ : Fin n₂ → ℚ)
    (f : ((Fin p₁ → ℚ) × (Fin n₁ → ℚ)) →ₗ[ℚ] ((Fin p₂ → ℚ) × (Fin n₂ → ℚ)))
    (hiso : ∀ v, splitSignatureQuadForm posW₂ negW₂ (f v) = splitSignatureQuadForm posW₁ negW₁ v) :
    n₁ ≤ n₂ := by
  have hle := isometric_embedding_neg_finrank_le
    (splitSignatureQuadForm posW₁ negW₁)
    (splitSignatureQuadForm posW₂ negW₂)
    (fun u : Fin p₂ → ℚ => ∑ i : Fin p₂, posW₂ i * (u i) ^ 2)
    (fun w : Fin n₂ → ℚ => -(∑ j : Fin n₂, negW₂ j * (w j) ^ 2))
    (negSubspace p₁ n₁)
    (fun ⟨⟨u, w⟩, hu⟩ hx_ne => by
      have hu0 : u = 0 := hu
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hx_ne
        apply Subtype.ext
        simp [hu0, hw0]
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n₁, w j ≠ 0 := Function.ne_iff.mp hw_ne
      simp only [splitSignatureQuadForm, hu0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, zero_add, neg_lt_zero]
      have hterm : 0 < negW₁ j₀ * (w j₀) ^ 2 := mul_pos (hneg₁ j₀) (sq_pos_of_ne_zero hj₀)
      have hsum_ge : negW₁ j₀ * (w j₀) ^ 2 ≤ ∑ j : Fin n₁, negW₁ j * (w j) ^ 2 :=
        Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hneg₁ j)) (sq_nonneg (w j)))
          (Finset.mem_univ j₀)
      linarith)
    (LinearMap.fst ℚ (Fin p₂ → ℚ) (Fin n₂ → ℚ))
    (LinearMap.snd ℚ (Fin p₂ → ℚ) (Fin n₂ → ℚ))
    (fun _ => rfl)
    (fun u => Finset.sum_nonneg fun i _ => mul_nonneg (hpos₂ i) (sq_nonneg (u i)))
    (by simp)
    f hiso
  simpa [finrank_negSubspace, Module.finrank_pi] using hle

/-- **Lombardo / Floccari–Fu Weil-Fourfold K3 Locus Ceiling (`ρ(S) ≥ 16`)**: for any projective K3
surface `S` (`1 ≤ ρ ≤ 20`, transcendental signature `(2, 20 - ρ)`), if `T(S)` embeds `ℚ`-isometrically
into *either* Lombardo's `(2, 4)` Weil-fourfold space `U_ℚ^⊕2 ⊥ ⟨-a, -b⟩` *or* Floccari's `(3, 4)`
space `U_ℚ^⊕3 ⊥ ⟨-m⟩` (`p₂` arbitrary, `n₂ = 4`), then `16 ≤ ρ`. -/
theorem k3_fourfold_locus_requires_picard_ge_16
    {ρ p₂ : ℕ} (hρ_le : ρ ≤ 20)
    (posW₁ : Fin 2 → ℚ) (negW₁ : Fin (20 - ρ) → ℚ) (hneg₁ : ∀ j, 0 < negW₁ j)
    (posW₂ : Fin p₂ → ℚ) (hpos₂ : ∀ i, 0 ≤ posW₂ i) (negW₂ : Fin 4 → ℚ)
    (f : ((Fin 2 → ℚ) × (Fin (20 - ρ) → ℚ)) →ₗ[ℚ] ((Fin p₂ → ℚ) × (Fin 4 → ℚ)))
    (hiso : ∀ v, splitSignatureQuadForm posW₂ negW₂ (f v) = splitSignatureQuadForm posW₁ negW₁ v) :
    16 ≤ ρ := by
  have hle : 20 - ρ ≤ 4 :=
    splitSignatureQuadForm_embedding_neg_le posW₁ negW₁ hneg₁ posW₂ hpos₂ negW₂ f hiso
  omega

/-- **Rank-8 K3 Quadratic-Locus Ceiling (`ρ(S) ≥ 14`)**: if `T(S)` (`1 ≤ ρ ≤ 20`, signature
`(2, 20 - ρ)`) embeds `ℚ`-isometrically into `U_ℚ^⊕2 ⊥ ⟨-1⟩^4` (or any quadratic space with `6`
negative directions and arbitrary positive index `p₂`), then `14 ≤ ρ`. Every projective K3 surface
with `1 ≤ ρ(S) ≤ 13` lies strictly outside this locus. -/
theorem k3_rank_eight_locus_requires_picard_ge_14
    {ρ p₂ : ℕ} (hρ_le : ρ ≤ 20)
    (posW₁ : Fin 2 → ℚ) (negW₁ : Fin (20 - ρ) → ℚ) (hneg₁ : ∀ j, 0 < negW₁ j)
    (posW₂ : Fin p₂ → ℚ) (hpos₂ : ∀ i, 0 ≤ posW₂ i) (negW₂ : Fin 6 → ℚ)
    (f : ((Fin 2 → ℚ) × (Fin (20 - ρ) → ℚ)) →ₗ[ℚ] ((Fin p₂ → ℚ) × (Fin 6 → ℚ)))
    (hiso : ∀ v, splitSignatureQuadForm posW₂ negW₂ (f v) = splitSignatureQuadForm posW₁ negW₁ v) :
    14 ≤ ρ := by
  have hle : 20 - ρ ≤ 6 :=
    splitSignatureQuadForm_embedding_neg_le posW₁ negW₁ hneg₁ posW₂ hpos₂ negW₂ f hiso
  omega

/-! ## 2. Power-of-Two Kuga–Satake Spinor Dimension Ladder and the Sixfold Gap -/

/-- **Power-of-Two Simple Even-Clifford Spinor Dimension**: if `C⁺(V) ≅ Mat_t(D)` is an even
Clifford algebra of `ℚ`-dimension `2^(2m - 1)` (`m ≥ 2`) with imaginary quadratic center `K`
(`dim_ℚ K = 2`, `dim_K D = s²`, so `2 · t² · s² = 2^(2m - 1)`), then `t · s = 2^(m - 1)` and the
simple `C⁺(V)`-module `S = D^⊕t` defines a simple Kuga–Satake abelian variety factor of complex
dimension `(1/2) · (2 · t · s²) = t · s² = 2^(m - 1 + a)` for some `a ≤ m - 1` (`s = 2^a`). -/
theorem even_clifford_simple_spinor_complex_dim_eq_pow_two
    {m t s : ℕ} (hm : 2 ≤ m)
    (hdim : 2 * t ^ 2 * s ^ 2 = 2 ^ (2 * m - 1)) :
    t * s = 2 ^ (m - 1) ∧
      ∃ a : ℕ, a ≤ m - 1 ∧ s = 2 ^ a ∧ t * s ^ 2 = 2 ^ (m - 1 + a) := by
  have hexp : 2 * m - 1 = 1 + 2 * (m - 1) := by omega
  have hsq_eq : (t * s) ^ 2 = (2 ^ (m - 1)) ^ 2 := by
    have h1 : 2 * (t * s) ^ 2 = 2 * (2 ^ (m - 1)) ^ 2 := by
      calc
        2 * (t * s) ^ 2 = 2 * t ^ 2 * s ^ 2 := by ring
        _ = 2 ^ (2 * m - 1) := hdim
        _ = 2 ^ (1 + 2 * (m - 1)) := by rw [hexp]
        _ = 2 * (2 ^ (m - 1)) ^ 2 := by
            rw [pow_add, pow_one, mul_comm (2 : ℕ) (m - 1), pow_mul]
    omega
  have hts : t * s = 2 ^ (m - 1) := by
    nlinarith [Nat.zero_le (t * s), Nat.zero_le (2 ^ (m - 1))]
  have hdvd : s ∣ 2 ^ (m - 1) := ⟨t, by linarith⟩
  obtain ⟨a, ha_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨hts, a, ha_le, rfl, ?_⟩
  calc
    t * (2 ^ a) ^ 2 = (t * 2 ^ a) * 2 ^ a := by ring
    _ = 2 ^ (m - 1) * 2 ^ a := by rw [hts]
    _ = 2 ^ (m - 1 + a) := (pow_add 2 (m - 1) a).symm

/-- `6` is never a power of `2`. -/
theorem two_pow_ne_six (k : ℕ) : 2 ^ k ≠ 6 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have h8 : 8 ≤ 2 ^ (k + 3) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **Sixfold Parity Gap in the Kuga–Satake Spinor Ladder**: no even-rank K3 quadratic space `V`
(`rank V = 2m ≥ 4`, `2 · t² · s² = 2^(2m - 1)`) admits a simple even-Clifford Kuga–Satake spinor
factor of complex dimension `6`. -/
theorem sixfold_never_kuga_satake_simple_spinor_factor
    {m t s : ℕ} (hm : 2 ≤ m)
    (hdim : 2 * t ^ 2 * s ^ 2 = 2 ^ (2 * m - 1)) :
    t * s ^ 2 ≠ 6 := by
  obtain ⟨_, a, _, _, hpow⟩ := even_clifford_simple_spinor_complex_dim_eq_pow_two hm hdim
  rw [hpow]
  exact two_pow_ne_six (m - 1 + a)

/-- **Hodge-Generic K3 Kuga–Satake Spinor Lower Bound (`ρ(S) = 1 ⟹ dim_ℂ B ≥ 1024`)**: when a
projective K3 surface of Picard number `ρ = 1` (`rank T(S) = 21`) embeds into an even-rank K3
container of rank `2m ≥ 22` (`11 ≤ m`), every simple even-Clifford Kuga–Satake spinor factor has
complex dimension `t · s² ≥ 1024` (and `2048` when `s = 2` is quaternionic). -/
theorem generic_k3_kuga_satake_spinor_dim_ge_1024
    {m t s : ℕ} (hm : 11 ≤ m)
    (hdim : 2 * t ^ 2 * s ^ 2 = 2 ^ (2 * m - 1)) :
    1024 ≤ t * s ^ 2 := by
  obtain ⟨_, a, _, _, hpow⟩ :=
    even_clifford_simple_spinor_complex_dim_eq_pow_two (by omega : 2 ≤ m) hdim
  rw [hpow]
  calc
    1024 = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ (m - 1 + a) := Nat.pow_le_pow_right (by norm_num) (by omega)

end TruthMines.HodgeWeilEightfoldBarriers
