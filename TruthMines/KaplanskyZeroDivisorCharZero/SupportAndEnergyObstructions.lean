import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import TruthMines.KaplanskyZeroDivisorCharZero.KrylovHankelTraceBarriers

/-!
# Multiplicative-Energy Signed-Lift Obstructions, Damped Lazy-Walk Krylov Decay, and Arithmetic Descent

Applies the all-degree Krylov–Hankel trace barrier and finite-support combinatorics to derive
structural obstructions and unconditional non-zero-divisor theorems for `MonoidAlgebra R G`:

1. **Nonabelian Multiplicative Energy & Signed-Graph Lift Obstruction**:
   Defines the ratio-representation count `ratioCount S h = |{(a, b) ∈ S × S : a⁻¹ b = h}|` and
   nonabelian multiplicative energy `mulEnergy S = ∑_h ratioCount(S, h)^2 = |{(a,b,c,d) ∈ S^4 : a⁻¹ b = c⁻¹ d}|`,
   proves left-right inversion symmetry `mulEnergy (invFinset S) = mulEnergy S` and the `ℓ²`
   autocorrelation domination `‖α* * α‖₂² ≤ M^4 · E^×(S)`, and deduces the universal signed-lift
   inequality `|S|^2 · E^×(T) + |T|^2 · E^×(S) ≤ E^×(S) · E^×(T)` (`|S|^2 / E^×(S) + |T|^2 / E^×(T) ≤ 1`),
   forbidding all uniform-modulus (`±c`) zero-divisors on multiplicative Sidon supports
   (`E^×(S) = 2|S|^2 - |S|`).
2. **Damped Lazy-Walk Return-Moment Krylov Identity & Quantitative Catalan Two-Term Decay**:
   Proves that `(1 - r • A)^d = 1 - krylovSum c d A` for every `d ∈ ℕ`, equates the `ℓ²`-residual
   `‖1 - krylovSum c d A‖₂²` at `r = (2 τ(A))⁻¹` to the lazy-walk binomial return-moment average
   `4⁻ᵈ ∑_{k=0}^{2d} C(2d, k) τ(W^k)` (`W = 1 - τ(A)⁻¹ • A`), proves `(2n + 1) C(2n, n)^2 ≤ 16^n`,
   and derives the quantitative `O(1 / √(4d + 1))` Catalan-Krylov decay `(‖β‖₂⁴ / ‖β β*‖₂²)^2 ≤ 1 / (4d + 1)`
   for `1 - g` (`g` of infinite order), alongside the general two-term infinite-order non-zero-divisor
   theorem over arbitrary integral domains.
3. **Rational-to-Integral Descent & Simultaneous All-Prime Primitive Annihilation**:
   Proves `NoZeroDivisors (MonoidAlgebra ℚ G) ↔ NoZeroDivisors (MonoidAlgebra ℤ G)` and shows that
   any nonzero zero-divisor pair in `ℚ[G]` descends to a single primitive pair `(α₀, β₀) ∈ ℤ[G]^2`
   whose reductions modulo `p` remain nonzero zero-divisors in `(ZMod p)[G]` simultaneously for
   every prime `p`.
-/

set_option autoImplicit false

namespace TruthMines.KaplanskyZeroDivisorCharZero

open scoped BigOperators

/-! ## 1. Nonabelian Multiplicative Energy and Signed/Weighted Lift Obstruction -/

/-- Number of pairs `(a, b) ∈ S × S` with ratio `a⁻¹ * b = h`. -/
def ratioCount {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h : G) : ℕ :=
  ((S ×ˢ S).filter fun p => p.1⁻¹ * p.2 = h).card

/-- Finite set of ratios `{a⁻¹ * b | (a, b) ∈ S × S}`. -/
def ratioImage {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Finset G :=
  (S ×ˢ S).image fun p => p.1⁻¹ * p.2

/-- Nonabelian multiplicative energy `E^×(S) = ∑_{h ∈ S⁻¹ S} r_{S⁻¹ S}(h)^2`. -/
def mulEnergy {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : ℕ :=
  ∑ h ∈ ratioImage S, ratioCount S h ^ 2

/-- Elementwise inverse `S⁻¹` of a finite subset `S ⊆ G`. -/
def invFinset {G : Type*} [InvolutiveInv G] (S : Finset G) : Finset G :=
  S.map ⟨Inv.inv, inv_injective⟩

@[simp]
theorem card_invFinset {G : Type*} [InvolutiveInv G] (S : Finset G) :
    (invFinset S).card = S.card :=
  Finset.card_map _

theorem ratioCount_eq_zero_of_notMem {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {h : G} (hh : h ∉ ratioImage S) :
    ratioCount S h = 0 := by
  rw [ratioCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp heq
  apply hh
  rw [ratioImage, Finset.mem_image]
  exact ⟨p, hp, heq⟩

/-- Exact quadruple-collision characterization:
`mulEnergy S = |{((a, b), (c, d)) ∈ (S × S) × (S × S) : a⁻¹ * b = c⁻¹ * d}|`. -/
theorem mulEnergy_eq_quadruple_card {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    mulEnergy S =
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q => q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2).card := by
  unfold mulEnergy ratioCount
  have hpart :
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q => q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2) =
        (ratioImage S).biUnion fun h =>
          ((S ×ˢ S).filter fun p => p.1⁻¹ * p.2 = h) ×ˢ
            ((S ×ˢ S).filter fun p => p.1⁻¹ * p.2 = h) := by
    ext ⟨p₁, p₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, ratioImage,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hp₁, hp₂⟩, heq⟩
      exact ⟨p₁.1⁻¹ * p₁.2, ⟨p₁, ⟨hp₁.1, hp₁.2⟩, rfl⟩, ⟨⟨hp₁.1, hp₁.2⟩, rfl⟩,
        ⟨⟨hp₂.1, hp₂.2⟩, heq.symm⟩⟩
    · rintro ⟨h, _, ⟨hp₁, heq₁⟩, ⟨hp₂, heq₂⟩⟩
      exact ⟨⟨hp₁, hp₂⟩, heq₁.trans heq₂.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_product, sq]
  · intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨p₁, p₂⟩ hm₁ hm₂
    simp only [Finset.mem_product, Finset.mem_filter] at hm₁ hm₂
    exact hne (hm₁.1.2.symm.trans hm₂.1.2)

/-- Left-right ratio symmetry `E^×(S⁻¹) = E^×(S)` in any (not necessarily abelian) group `G`,
via `a * b⁻¹ = c * d⁻¹ ↔ c⁻¹ * a = d⁻¹ * b`. -/
theorem mulEnergy_invFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    mulEnergy (invFinset S) = mulEnergy S := by
  rw [mulEnergy_eq_quadruple_card, mulEnergy_eq_quadruple_card]
  refine Finset.card_bij
    (fun q _ => ((q.2.1⁻¹, q.1.1⁻¹), (q.2.2⁻¹, q.1.2⁻¹)))
    (fun ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ hq => ?_)
    (fun ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ _ ⟨⟨u₁', u₂'⟩, ⟨v₁', v₂'⟩⟩ _ hEq => ?_)
    (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, invFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hq ⊢
    rcases hq with ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩⟩, heq⟩
    simp only [inv_inv] at heq ⊢
    refine ⟨⟨⟨hc, ha⟩, ⟨hd, hb⟩⟩, ?_⟩
    calc c⁻¹ * a = c⁻¹ * (a * b⁻¹) * b := by simp [mul_assoc]
      _ = c⁻¹ * (c * d⁻¹) * b := by rw [heq]
      _ = d⁻¹ * b := by simp
  · simp only [Prod.mk.injEq, inv_inj] at hEq
    rcases hEq with ⟨⟨h21, h11⟩, ⟨h22, h12⟩⟩
    subst h21; subst h11; subst h22; subst h12; rfl
  · simp only [Finset.mem_filter, Finset.mem_product, invFinset, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hq ⊢
    rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
    refine ⟨((b⁻¹, d⁻¹), (a⁻¹, c⁻¹)), ⟨⟨⟨⟨b, hb, rfl⟩, ⟨d, hd, rfl⟩⟩,
      ⟨⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩⟩⟩, ?_⟩, by simp⟩
    simp only [inv_inv]
    have h1 : b = a * (c⁻¹ * d) := by
      calc b = a * (a⁻¹ * b) := by simp
        _ = a * (c⁻¹ * d) := by rw [heq]
    calc b * d⁻¹ = a * (c⁻¹ * d) * d⁻¹ := by rw [h1]
      _ = a * c⁻¹ := by simp [mul_assoc]

/-- Exact formula `(α* * α).coeff h = ∑ p ∈ (S ×ˢ S).filter (p.1⁻¹ * p.2 = h), α_{p.1} α_{p.2}`
whenever `supp(α) ⊆ S`. -/
theorem coeff_leftGram_eq_sum_filter {R G : Type*} [CommRing R] [Group G] [DecidableEq G]
    (α : MonoidAlgebra R G) {S : Finset G} (hS : α.coeff.support ⊆ S) (h : G) :
    (leftGram α).coeff h =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = h), α.coeff p.1 * α.coeff p.2 := by
  unfold leftGram
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  have hstar_sub : (groupRingStar α).coeff.support ⊆ invFinset S := by
    intro u hu
    simp only [Finsupp.mem_support_iff, coeff_groupRingStar] at hu
    simp only [invFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨u⁻¹, hS (Finsupp.mem_support_iff.mpr hu), inv_inv u⟩
  have hout :
      (∑ u ∈ (groupRingStar α).coeff.support,
          α.coeff.sum fun b c => if u * b = h then (groupRingStar α).coeff u * c else 0) =
        ∑ u ∈ invFinset S,
          ∑ b ∈ S, if u * b = h then (groupRingStar α).coeff u * α.coeff b else 0 := by
    rw [Finset.sum_subset hstar_sub]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finsupp.sum, Finset.sum_subset hS]
      intro b _ hb
      simp [Finsupp.notMem_support_iff.mp hb]
    · intro u _ hu
      rw [Finsupp.notMem_support_iff.mp hu]
      simp [Finsupp.sum]
  rw [hout, invFinset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_groupRingStar, inv_inv]
  rw [← Finset.sum_product', Finset.sum_filter]

/-- **Pointwise and `ℓ²` Autocorrelation Bound via Nonabelian Multiplicative Energy**:
If `supp(α) ⊆ S` and `|α_g| ≤ M` (`0 ≤ M`) for all `g ∈ S`, then
`‖α* * α‖₂² ≤ M^4 · E^×(S)`. -/
theorem leftGram_energy_le_fourth_mul_mulEnergy {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G] [DecidableEq G]
    (α : MonoidAlgebra R G) {S : Finset G} (hS : α.coeff.support ⊆ S)
    {M : R} (hM : 0 ≤ M) (hbound : ∀ g ∈ S, |α.coeff g| ≤ M) :
    groupRingEnergy (leftGram α) ≤ M ^ 4 * (mulEnergy S : R) := by
  have hsupp : (leftGram α).coeff.support ⊆ ratioImage S := by
    intro h hh
    rw [Finsupp.mem_support_iff, coeff_leftGram_eq_sum_filter α hS h] at hh
    by_contra hnot
    apply hh
    have hemp : ((S ×ˢ S).filter fun p => p.1⁻¹ * p.2 = h) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact ratioCount_eq_zero_of_notMem hnot
    simp [hemp]
  unfold groupRingEnergy
  have hsub_sum :
      ∑ h ∈ (leftGram α).coeff.support, (leftGram α).coeff h * (leftGram α).coeff h ≤
        ∑ h ∈ ratioImage S, (leftGram α).coeff h * (leftGram α).coeff h :=
    Finset.sum_le_sum_of_subset_of_nonneg hsupp fun h _ _ => mul_self_nonneg _
  refine hsub_sum.trans ?_
  have hterm :
      ∀ h ∈ ratioImage S,
        (leftGram α).coeff h * (leftGram α).coeff h ≤ M ^ 4 * ((ratioCount S h ^ 2 : ℕ) : R) := by
    intro h _
    have habs : |(leftGram α).coeff h| ≤ (ratioCount S h : R) * M ^ 2 := by
      rw [coeff_leftGram_eq_sum_filter α hS h]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = h), |α.coeff p.1 * α.coeff p.2|
          ≤ ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = h), M ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_product] at hp
            rw [abs_mul, sq]
            exact mul_le_mul (hbound p.1 hp.1.1) (hbound p.2 hp.1.2) (abs_nonneg _) hM
        _ = (ratioCount S h : R) * M ^ 2 := by
            simp [ratioCount, nsmul_eq_mul]
    have hsq : (leftGram α).coeff h * (leftGram α).coeff h ≤
        ((ratioCount S h : R) * M ^ 2) * ((ratioCount S h : R) * M ^ 2) := by
      rw [← abs_mul_abs_self ((leftGram α).coeff h)]
      exact mul_le_mul habs habs (abs_nonneg _) (by positivity)
    refine hsq.trans (le_of_eq ?_)
    push_cast
    ring
  calc ∑ h ∈ ratioImage S, (leftGram α).coeff h * (leftGram α).coeff h
      ≤ ∑ h ∈ ratioImage S, M ^ 4 * ((ratioCount S h ^ 2 : ℕ) : R) := Finset.sum_le_sum hterm
    _ = M ^ 4 * (mulEnergy S : R) := by
        rw [← Finset.mul_sum, mulEnergy, Nat.cast_sum]

/-- Right-Gram `ℓ²` autocorrelation bound `‖β * β*‖₂² ≤ M^4 · E^×(T)` for `supp(β) ⊆ T`. -/
theorem rightGram_energy_le_fourth_mul_mulEnergy {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G] [DecidableEq G]
    (β : MonoidAlgebra R G) {T : Finset G} (hT : β.coeff.support ⊆ T)
    {M : R} (hM : 0 ≤ M) (hbound : ∀ g ∈ T, |β.coeff g| ≤ M) :
    groupRingEnergy (rightGram β) ≤ M ^ 4 * (mulEnergy T : R) := by
  have hEq : rightGram β = leftGram (groupRingStar β) := by
    simp [rightGram, leftGram]
  have hsupp : (groupRingStar β).coeff.support ⊆ invFinset T := by
    intro u hu
    simp only [Finsupp.mem_support_iff, coeff_groupRingStar] at hu
    simp only [invFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨u⁻¹, hT (Finsupp.mem_support_iff.mpr hu), inv_inv u⟩
  have hbnd : ∀ u ∈ invFinset T, |(groupRingStar β).coeff u| ≤ M := by
    intro u hu
    simp only [invFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ⟨g, hg, rfl⟩
    simpa [coeff_groupRingStar] using hbound g hg
  rw [hEq, ← mulEnergy_invFinset T]
  exact leftGram_energy_le_fourth_mul_mulEnergy (groupRingStar β) hsupp hM hbnd

/-- **Universal Uniform-Modulus / Signed-Lift Multiplicative-Energy Obstruction**:
Let `α, β ∈ R[G]` be nonzero elements over a strictly ordered commutative ring `R` with uniform
coefficient squares `(α_s)^2 = c_α^2` on `S = supp(α)` and `(β_t)^2 = c_β^2` on `T = supp(β)`
(covering every `±1`-signed lift of an `𝔽_p[G]` construction). If `α * β = 0`, then
`|S|^2 · E^×(T) + |T|^2 · E^×(S) ≤ E^×(S) · E^×(T)`. -/
theorem uniformModulus_mulEnergy_obstruction {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G] [DecidableEq G]
    {α β : MonoidAlgebra R G} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α * β = 0)
    {cα cβ : R} (hcα : 0 < cα) (hcβ : 0 < cβ)
    (hunifα : ∀ s ∈ α.coeff.support, |α.coeff s| = cα)
    (hunifβ : ∀ t ∈ β.coeff.support, |β.coeff t| = cβ) :
    α.coeff.support.card ^ 2 * mulEnergy β.coeff.support +
      β.coeff.support.card ^ 2 * mulEnergy α.coeff.support ≤
    mulEnergy α.coeff.support * mulEnergy β.coeff.support := by
  set S := α.coeff.support
  set T := β.coeff.support
  have hEA : groupRingEnergy α = (S.card : R) * cα ^ 2 := by
    unfold groupRingEnergy
    calc ∑ s ∈ S, α.coeff s * α.coeff s
        = ∑ s ∈ S, cα ^ 2 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [← abs_mul_abs_self (α.coeff s), hunifα s hs, sq]
      _ = (S.card : R) * cα ^ 2 := by simp [nsmul_eq_mul]
  have hEB : groupRingEnergy β = (T.card : R) * cβ ^ 2 := by
    unfold groupRingEnergy
    calc ∑ t ∈ T, β.coeff t * β.coeff t
        = ∑ t ∈ T, cβ ^ 2 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [← abs_mul_abs_self (β.coeff t), hunifβ t ht, sq]
      _ = (T.card : R) * cβ ^ 2 := by simp [nsmul_eq_mul]
  have hLA_pos : 0 < groupRingEnergy (leftGram α) :=
    groupRingEnergy_pos_of_ne_zero (leftGram_ne_zero_of_ne_zero hα)
  have hRB_pos : 0 < groupRingEnergy (rightGram β) :=
    groupRingEnergy_pos_of_ne_zero (rightGram_ne_zero_of_ne_zero hβ)
  have hLA_le : groupRingEnergy (leftGram α) ≤ cα ^ 4 * (mulEnergy S : R) :=
    leftGram_energy_le_fourth_mul_mulEnergy α (Finset.Subset.refl _) (le_of_lt hcα)
      (fun g hg => le_of_eq (hunifα g hg))
  have hRB_le : groupRingEnergy (rightGram β) ≤ cβ ^ 4 * (mulEnergy T : R) :=
    rightGram_energy_le_fourth_mul_mulEnergy β (Finset.Subset.refl _) (le_of_lt hcβ)
      (fun g hg => le_of_eq (hunifβ g hg))
  have hdeg1 := degreeOne_reciprocal_autocorrelation_bound hαβ
  set m₁A := groupRingEnergy α
  set m₁B := groupRingEnergy β
  set m₂A := groupRingEnergy (leftGram α)
  set m₂B := groupRingEnergy (rightGram β)
  set UA := cα ^ 4 * (mulEnergy S : R)
  set UB := cβ ^ 4 * (mulEnergy T : R)
  have hcross : m₁A ^ 2 * UB + m₁B ^ 2 * UA ≤ UA * UB := by
    have hUA_nonneg : 0 ≤ UA := le_trans (le_of_lt hLA_pos) hLA_le
    have hUB_nonneg : 0 ≤ UB := le_trans (le_of_lt hRB_pos) hRB_le
    have hid :
        (m₂A * m₂B) * (UA * UB - (m₁A ^ 2 * UB + m₁B ^ 2 * UA)) =
          (UA * UB) * (m₂A * m₂B - (m₁A ^ 2 * m₂B + m₁B ^ 2 * m₂A)) +
            (m₁A ^ 2 * UB * m₂B) * (UA - m₂A) +
            (m₁B ^ 2 * UA * m₂A) * (UB - m₂B) := by
      ring
    have h1 : 0 ≤ (UA * UB) * (m₂A * m₂B - (m₁A ^ 2 * m₂B + m₁B ^ 2 * m₂A)) :=
      mul_nonneg (mul_nonneg hUA_nonneg hUB_nonneg) (by linarith)
    have h2 : 0 ≤ (m₁A ^ 2 * UB * m₂B) * (UA - m₂A) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hUB_nonneg) (le_of_lt hRB_pos)) (by linarith)
    have h3 : 0 ≤ (m₁B ^ 2 * UA * m₂A) * (UB - m₂B) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hUA_nonneg) (le_of_lt hLA_pos)) (by linarith)
    have hprod_nonneg : 0 ≤ (m₂A * m₂B) * (UA * UB - (m₁A ^ 2 * UB + m₁B ^ 2 * UA)) := by
      rw [hid]
      linarith
    have hinner := nonneg_of_mul_nonneg_right hprod_nonneg (mul_pos hLA_pos hRB_pos)
    linarith
  have hR :
      (cα ^ 4 * cβ ^ 4) *
          (((S.card ^ 2 * mulEnergy T + T.card ^ 2 * mulEnergy S : ℕ) : R)) ≤
        (cα ^ 4 * cβ ^ 4) * ((mulEnergy S * mulEnergy T : ℕ) : R) := by
    have hEA' : groupRingEnergy α = (S.card : R) * cα ^ 2 := hEA
    have hEB' : groupRingEnergy β = (T.card : R) * cβ ^ 2 := hEB
    change groupRingEnergy α ^ 2 * (cβ ^ 4 * (mulEnergy T : R)) +
        groupRingEnergy β ^ 2 * (cα ^ 4 * (mulEnergy S : R)) ≤
      (cα ^ 4 * (mulEnergy S : R)) * (cβ ^ 4 * (mulEnergy T : R)) at hcross
    rw [hEA', hEB'] at hcross
    push_cast
    linarith
  have hc_pos : 0 < cα ^ 4 * cβ ^ 4 := mul_pos (pow_pos hcα 4) (pow_pos hcβ 4)
  have hcast :
      ((S.card ^ 2 * mulEnergy T + T.card ^ 2 * mulEnergy S : ℕ) : R) ≤
        ((mulEnergy S * mulEnergy T : ℕ) : R) :=
    le_of_mul_le_mul_left hR hc_pos
  exact Nat.cast_le.mp hcast

/-- A finite subset `S ⊆ G` is a **multiplicative Sidon set** if all non-identity left ratios
`a⁻¹ * b` (`a ≠ b` in `S`) are distinct. -/
def IsMulSidonSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a⁻¹ * b = c⁻¹ * d → a = c ∧ b = d

/-- In any `2`-torsion-free group `G`, every two-element subset `{g₁, g₂}` is a multiplicative
Sidon set (in sharp contrast to `2`-torsion pairs `{1, g}` with `g^2 = 1`, where `1⁻¹ g = g⁻¹ 1`). -/
theorem pair_isMulSidonSet_of_twoTorsionFree {G : Type*} [Group G] [DecidableEq G]
    (hG : IsTwoTorsionFreeGroup G) (g₁ g₂ : G) :
    IsMulSidonSet ({g₁, g₂} : Finset G) := by
  have hno_swap : ∀ x y : G, x ≠ y → x⁻¹ * y = y⁻¹ * x → False := by
    intro x y hxy heq
    have hsq : (x⁻¹ * y) ^ 2 = 1 := by
      calc (x⁻¹ * y) ^ 2 = (x⁻¹ * y) * (y⁻¹ * x) := by rw [sq, heq]
        _ = 1 := by simp [mul_assoc]
    exact hxy (inv_mul_eq_one.mp (hG _ hsq))
  intro a ha b hb c hc d hd hab heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  have hcd : c ≠ d := by
    rintro rfl
    rw [inv_mul_cancel] at heq
    exact hab (inv_mul_eq_one.mp heq)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact False.elim (hcd rfl)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hno_swap _ _ hab heq)
    · exact False.elim (hcd rfl)
  · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact False.elim (hcd rfl)
    · exact False.elim (hno_swap _ _ hab heq)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hcd rfl)
  · exact False.elim (hab rfl)

/-- Exact multiplicative energy `E^×(S) = 2 |S|^2 - |S|` of any multiplicative Sidon set `S ⊆ G`. -/
theorem mulEnergy_eq_of_isMulSidonSet {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} (hSidon : IsMulSidonSet S) :
    mulEnergy S = 2 * S.card ^ 2 - S.card := by
  rw [mulEnergy_eq_quadruple_card]
  set Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun q => q.1.1⁻¹ * q.1.2 = q.2.1⁻¹ * q.2.2
  set Qdiag := (S ×ˢ S).map ⟨fun p => ((p.1, p.1), (p.2, p.2)), fun p₁ p₂ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.1⟩
  set Qoff := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).map
    ⟨fun p => (p, p), fun p₁ p₂ h => (Prod.mk.inj h).1⟩
  have hQ : Q = Qdiag ∪ Qoff := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Q, Qdiag, Qoff, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
      by_cases hab : a = b
      · subst hab
        rw [inv_mul_cancel] at heq
        have hcd : c = d := inv_mul_eq_one.mp heq.symm
        subst hcd
        exact Or.inl ⟨(a, c), ⟨ha, hc⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hSidon a ha b hb c hc d hd hab heq
        exact Or.inr ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    · rintro (⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, _⟩, hEq⟩)
      · change ((u, u), (v, v)) = ((a, b), (c, d)) at hEq
        rcases Prod.mk.inj hEq with ⟨hab, hcd⟩
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hu, hu⟩, ⟨hv, hv⟩⟩, by rw [inv_mul_cancel, inv_mul_cancel]⟩
      · change ((u, v), (u, v)) = ((a, b), (c, d)) at hEq
        rcases Prod.mk.inj hEq with ⟨hab, hcd⟩
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hu, hv⟩, ⟨hu, hv⟩⟩, rfl⟩
  have hdisj : Disjoint Qdiag Qoff := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Qdiag, Qoff, Finset.mem_map, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨⟨u, v⟩, _, rfl⟩
    rcases h2 with ⟨⟨a, b⟩, ⟨_, hab⟩, hEq⟩
    change ((a, b), (a, b)) = ((u, u), (v, v)) at hEq
    rcases Prod.mk.inj hEq with ⟨h1, _⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hab rfl
  rw [hQ, Finset.card_union_of_disjoint hdisj]
  have hcard_diag : Qdiag.card = S.card ^ 2 := by
    rw [Finset.card_map, Finset.card_product, sq]
  have hcard_off : Qoff.card = S.card ^ 2 - S.card := by
    rw [Finset.card_map]
    have hsplit : (S ×ˢ S).card =
        ((S ×ˢ S).filter fun p => p.1 = p.2).card + ((S ×ˢ S).filter fun p => ¬p.1 = p.2).card :=
      (Finset.card_filter_add_card_filter_not (fun p : G × G => p.1 = p.2)).symm
    have hdiag_S : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
      have himg : ((S ×ˢ S).filter fun p => p.1 = p.2) =
          S.map ⟨fun x => (x, x), fun x₁ x₂ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map]
        refine ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, ?_⟩, fun ⟨x, hx, hEq⟩ => ?_⟩
        · subst hab; rfl
        · change (x, x) = (a, b) at hEq
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨hx, hx⟩, rfl⟩
      rw [himg, Finset.card_map]
    rw [Finset.card_product, ← sq, hdiag_S] at hsplit
    change ((S ×ˢ S).filter fun p => ¬p.1 = p.2).card = S.card ^ 2 - S.card
    omega
  rw [hcard_diag, hcard_off]
  have hle : S.card ≤ S.card ^ 2 := Nat.le_self_pow (by decide) S.card
  omega

/-- **Sidon Signed-Lift Zero-Divisor Obstruction**:
No two nonzero uniform-modulus (`|α_s| = c_α`, `|β_t| = c_β`) elements supported on multiplicative
Sidon subsets of `G` can satisfy `α * β = 0` over a strictly ordered commutative ring `R`. -/
theorem uniformModulus_mul_ne_zero_of_isMulSidonSet {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G] [DecidableEq G]
    {α β : MonoidAlgebra R G} (hα : α ≠ 0) (hβ : β ≠ 0)
    {cα cβ : R} (hcα : 0 < cα) (hcβ : 0 < cβ)
    (hunifα : ∀ s ∈ α.coeff.support, |α.coeff s| = cα)
    (hunifβ : ∀ t ∈ β.coeff.support, |β.coeff t| = cβ)
    (hSidonα : IsMulSidonSet α.coeff.support)
    (hSidonβ : IsMulSidonSet β.coeff.support) :
    α * β ≠ 0 := by
  intro hαβ
  have hobs := uniformModulus_mulEnergy_obstruction hα hβ hαβ hcα hcβ hunifα hunifβ
  rw [mulEnergy_eq_of_isMulSidonSet hSidonα, mulEnergy_eq_of_isMulSidonSet hSidonβ] at hobs
  have hm : 1 ≤ α.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun h0 => hα (by ext g; simp [h0]))
  have hn : 1 ≤ β.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun h0 => hβ (by ext g; simp [h0]))
  set m := α.coeff.support.card
  set n := β.coeff.support.card
  have hm2 : m ≤ 2 * m ^ 2 := by
    have : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    omega
  have hn2 : n ≤ 2 * n ^ 2 := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    omega
  have hZ :
      (m : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - (n : ℤ)) + (n : ℤ) ^ 2 * (2 * (m : ℤ) ^ 2 - (m : ℤ)) ≤
        (2 * (m : ℤ) ^ 2 - (m : ℤ)) * (2 * (n : ℤ) ^ 2 - (n : ℤ)) := by
    have hobsZ : ((m ^ 2 * (2 * n ^ 2 - n) + n ^ 2 * (2 * m ^ 2 - m) : ℕ) : ℤ) ≤
        (((2 * m ^ 2 - m) * (2 * n ^ 2 - n) : ℕ) : ℤ) := Int.ofNat_le.mpr hobs
    have hsub_m : ((2 * m ^ 2 - m : ℕ) : ℤ) = 2 * (m : ℤ) ^ 2 - (m : ℤ) := by
      rw [Int.ofNat_sub hm2]; push_cast; rfl
    have hsub_n : ((2 * n ^ 2 - n : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - (n : ℤ) := by
      rw [Int.ofNat_sub hn2]; push_cast; rfl
    push_cast [hsub_m, hsub_n] at hobsZ
    exact hobsZ
  have hgap :
      ((m : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - (n : ℤ)) + (n : ℤ) ^ 2 * (2 * (m : ℤ) ^ 2 - (m : ℤ))) -
        (2 * (m : ℤ) ^ 2 - (m : ℤ)) * (2 * (n : ℤ) ^ 2 - (n : ℤ)) =
      (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 1) := by
    ring
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
  have hpos : 0 < (m : ℤ) * (n : ℤ) * ((m : ℤ) + (n : ℤ) - 1) := by
    have hmn : 0 < (m : ℤ) * (n : ℤ) := mul_pos (by linarith) (by linarith)
    exact mul_pos hmn (by linarith)
  linarith

/-! ## 2. Damped Lazy-Walk Binomial-Catalan Krylov Decay and Two-Term Infinite-Order Theorems -/

/-- Every damped power `(1 - X)^d` lies in the affine Krylov coset `1 - krylovSum c d X`. -/
theorem one_sub_pow_eq_one_sub_krylovSum {R G : Type*} [CommRing R] [Monoid G]
    (X : MonoidAlgebra R G) (d : ℕ) :
    ∃ c : ℕ → R, (1 - X) ^ d = 1 - krylovSum c d X := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → R := fun i =>
      if i = 0 then 1 + c 0
      else if i < d then c i - c (i - 1)
      else if i = d then -c (d - 1)
      else 0
    -- Even cleaner constructive witness without index case-splits:
    let cNext : ℕ → R := fun i =>
      (if i = 0 then (1 : R) else 0) +
      (if i < d then c i else 0) -
      (if 0 < i ∧ i - 1 < d then c (i - 1) else 0)
    refine ⟨cNext, ?_⟩
    rw [pow_succ, hc]
    have hks :
        krylovSum cNext (d + 1) X = X + krylovSum c d X - krylovSum c d X * X := by
      unfold krylovSum
      have hterm1 :
          ∑ i ∈ Finset.range (d + 1), (if i = 0 then (1 : R) else 0) • X ^ (i + 1) = X := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          simp [hi0]
        · intro h0
          exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ d)))
      have hterm2 :
          ∑ i ∈ Finset.range (d + 1), (if i < d then c i else 0) • X ^ (i + 1) =
            ∑ i ∈ Finset.range d, c i • X ^ (i + 1) := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < d := Finset.mem_range.mp hi
        simp [hlt]
      have hterm3 :
          ∑ i ∈ Finset.range (d + 1),
              (if 0 < i ∧ i - 1 < d then c (i - 1) else 0) • X ^ (i + 1) =
            (∑ i ∈ Finset.range d, c i • X ^ (i + 1)) * X := by
        rw [Finset.sum_range_succ', Finset.sum_mul]
        simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_smul, add_zero,
          Nat.succ_pos, true_and, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < d := Finset.mem_range.mp hi
        simp [hlt, Algebra.smul_mul_assoc, ← pow_succ]
      have hsplit :
          ∑ i ∈ Finset.range (d + 1), cNext i • X ^ (i + 1) =
            (∑ i ∈ Finset.range (d + 1), (if i = 0 then (1 : R) else 0) • X ^ (i + 1)) +
            (∑ i ∈ Finset.range (d + 1), (if i < d then c i else 0) • X ^ (i + 1)) -
            (∑ i ∈ Finset.range (d + 1),
              (if 0 < i ∧ i - 1 < d then c (i - 1) else 0) • X ^ (i + 1)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [cNext]
        rw [sub_smul, add_smul]
      rw [hsplit, hterm1, hterm2, hterm3]
    rw [hks]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel

/-- **Damped Lazy-Walk Binomial Return-Moment Krylov Bound**:
For any `α ∈ K[G] \ {0}` (`A = α* * α`, `W = 1 - τ(A)⁻¹ • A`), every degree `d ∈ ℕ` admits a
positive-power Krylov polynomial `p_d = krylovSum c d A` whose `ℓ²` residual equals the `2d`-step
lazy-walk return-moment average:
`‖1 - krylovSum c d A‖₂² = (4^d)⁻¹ · ∑_{k=0}^{2d} C(2d, k) τ(W^k)`. -/
theorem damped_lazyWalk_krylov_energy {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {α : MonoidAlgebra K G} (hα : α ≠ 0) (d : ℕ) :
    let A := leftGram α
    let W := 1 - (groupRingTrace A)⁻¹ • A
    ∃ c : ℕ → K,
      groupRingEnergy (1 - krylovSum c d A) =
        ((4 : K) ^ d)⁻¹ *
          ∑ k ∈ Finset.range (2 * d + 1), (Nat.choose (2 * d) k : K) * groupRingTrace (W ^ k) := by
  intro A W
  have hm₁_pos : 0 < groupRingTrace A := by
    rw [groupRingTrace_leftGram]
    exact groupRingEnergy_pos_of_ne_zero hα
  have hm₁_ne : groupRingTrace A ≠ 0 := ne_of_gt hm₁_pos
  set r : K := (2 * groupRingTrace A)⁻¹
  obtain ⟨c₀, hc₀⟩ := one_sub_pow_eq_one_sub_krylovSum (r • A) d
  let c : ℕ → K := fun i => c₀ i * r ^ (i + 1)
  have hks_scale : krylovSum c₀ d (r • A) = krylovSum c d A := by
    unfold krylovSum
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [c]
    rw [Algebra.smul_def r A]
    have hcomm : Commute (algebraMap K (MonoidAlgebra K G) r) A := Algebra.commutes r A
    rw [hcomm.mul_pow, ← map_pow, ← Algebra.smul_def, smul_smul]
  refine ⟨c, ?_⟩
  rw [← hks_scale, ← hc₀]
  have hR_star : groupRingStar ((1 - r • A) ^ d) = (1 - r • A) ^ d := by
    rw [groupRingStar_pow, groupRingStar_sub, groupRingStar_one, groupRingStar_smul,
      groupRingStar_leftGram]
  rw [← groupRingTrace_sq_of_star_eq hR_star, ← pow_mul]
  have hhalf : (1 : MonoidAlgebra K G) - r • A = (2 : K)⁻¹ • (W + 1) := by
    dsimp [W, r]
    have h1 : (1 : MonoidAlgebra K G) + 1 = (2 : K) • (1 : MonoidAlgebra K G) := by
      rw [Algebra.smul_def, map_ofNat, mul_one, ← one_add_one_eq_two]
    calc (1 : MonoidAlgebra K G) - (2 * groupRingTrace A)⁻¹ • A
        = (2 : K)⁻¹ • ((2 : K) • (1 : MonoidAlgebra K G) - (groupRingTrace A)⁻¹ • A) := by
            rw [smul_sub, smul_smul, smul_smul]
            have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
            have h2m : (2 : K)⁻¹ * (groupRingTrace A)⁻¹ = (2 * groupRingTrace A)⁻¹ := by
              field_simp [hm₁_ne]
            rw [h2, one_smul, h2m]
      _ = (2 : K)⁻¹ • (1 - (groupRingTrace A)⁻¹ • A + 1) := by
            congr 1
            rw [← h1]
            abel
  rw [hhalf, Algebra.smul_def (2 : K)⁻¹ (W + 1)]
  have hcomm2 : Commute (algebraMap K (MonoidAlgebra K G) (2 : K)⁻¹) (W + 1) :=
    Algebra.commutes _ _
  rw [hcomm2.mul_pow, ← map_pow, ← Algebra.smul_def, groupRingTrace_smul]
  have h4 : ((2 : K)⁻¹) ^ (d * 2) = ((4 : K) ^ d)⁻¹ := by
    rw [mul_comm d 2, pow_mul, inv_pow, inv_pow]
    norm_num
  rw [h4]
  congr 1
  have hW1 : Commute W 1 := Commute.one_right W
  rw [mul_comm d 2, hW1.add_pow]
  have htr_sum :
      ∀ s : Finset ℕ,
        groupRingTrace (∑ k ∈ s, W ^ k * 1 ^ (2 * d - k) * (Nat.choose (2 * d) k : MonoidAlgebra K G)) =
          ∑ k ∈ s, (Nat.choose (2 * d) k : K) * groupRingTrace (W ^ k) := by
    intro s
    refine Finset.induction_on s (by simp) fun k s hk ih => ?_
    rw [Finset.sum_insert hk, groupRingTrace_add, ih, Finset.sum_insert hk, one_pow, mul_one]
    have hnat :
        W ^ k * (Nat.choose (2 * d) k : MonoidAlgebra K G) =
          (Nat.choose (2 * d) k : K) • W ^ k := by
      rw [Algebra.smul_def, ← map_natCast (algebraMap K (MonoidAlgebra K G)),
        (Algebra.commutes (Nat.choose (2 * d) k : K) (W ^ k)).symm]
    rw [hnat, groupRingTrace_smul]
  exact htr_sum (Finset.range (2 * d + 1))

/-- **Central Binomial Square Bound**: `(2n + 1) · C(2n, n)^2 ≤ 16^n` for all `n ∈ ℕ`. -/
theorem centralBinom_sq_mul_succ_le (n : ℕ) :
    (2 * n + 1) * Nat.choose (2 * n) n ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec1 : Nat.choose (2 * n + 2) (n + 1) * (n + 1) =
        (2 * n + 2) * Nat.choose (2 * n + 1) n :=
      (Nat.add_one_mul_choose_eq (2 * n + 1) n).symm
    have hsymm : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hrec2 : Nat.choose (2 * n + 1) (n + 1) * (n + 1) =
        (2 * n + 1) * Nat.choose (2 * n) n :=
      (Nat.add_one_mul_choose_eq (2 * n) n).symm
    have hrec : (n + 1) * Nat.choose (2 * n + 2) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      calc (n + 1) * Nat.choose (2 * n + 2) (n + 1)
          = Nat.choose (2 * n + 2) (n + 1) * (n + 1) := mul_comm _ _
        _ = (2 * n + 2) * Nat.choose (2 * n + 1) n := hrec1
        _ = 2 * (Nat.choose (2 * n + 1) (n + 1) * (n + 1)) := by rw [hsymm]; ring
        _ = 2 * ((2 * n + 1) * Nat.choose (2 * n) n) := by rw [hrec2]
        _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n := (mul_assoc _ _ _).symm
    have hmul :
        (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.choose (2 * (n + 1)) (n + 1) ^ 2) ≤
          (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have hL :
          (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.choose (2 * (n + 1)) (n + 1) ^ 2) =
            4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * Nat.choose (2 * n) n ^ 2) := by
        have h2n : 2 * (n + 1) = 2 * n + 2 := by ring
        have h2n1 : 2 * n + 2 + 1 = 2 * n + 3 := rfl
        rw [h2n, h2n1]
        calc (n + 1) ^ 2 * ((2 * n + 3) * Nat.choose (2 * n + 2) (n + 1) ^ 2)
            = (2 * n + 3) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1)) ^ 2 := by ring
          _ = (2 * n + 3) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) ^ 2 := by rw [hrec]
          _ = 4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * Nat.choose (2 * n) n ^ 2) := by ring
      rw [hL]
      have hstep1 :
          4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * Nat.choose (2 * n) n ^ 2) ≤
            4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n :=
        Nat.mul_le_mul_left _ ih
      have hstep2 : 4 * (2 * n + 3) * (2 * n + 1) ≤ 16 * (n + 1) ^ 2 := by
        nlinarith
      calc 4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * Nat.choose (2 * n) n ^ 2)
          ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := hstep1
        _ ≤ (16 * (n + 1) ^ 2) * 16 ^ n := Nat.mul_le_mul_right _ hstep2
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (Nat.succ_pos n) 2)

/-- **Quantitative Catalan–Krylov Annihilation Bound for `(1 - g) * β = 0`**:
For any element `g ∈ G` of infinite order (`∀ n > 0, g^n ≠ 1`) and any `β ∈ K[G]` over an
Archimedean/ordered field `K` satisfying `(1 - single g 1) * β = 0`, every degree `d ≥ 1` forces
`(4d + 1) · ‖β‖₂⁸ ≤ ‖β * β*‖₂⁴` (i.e. `‖β‖₂⁴ / ‖β * β*‖₂² ≤ 1 / √(4d + 1)`), hence `β = 0`. -/
theorem one_sub_infiniteOrder_catalan_krylov_bound {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {g : G} (hg_inf : ∀ n : ℕ, 0 < n → g ^ n ≠ 1)
    {β : MonoidAlgebra K G} (hβ0 : (1 - MonoidAlgebra.single g (1 : K)) * β = 0)
    (d : ℕ) :
    ((4 * d + 1 : ℕ) : K) * groupRingEnergy β ^ 4 ≤ groupRingEnergy (rightGram β) ^ 2 := by
  classical
  set α : MonoidAlgebra K G := 1 - MonoidAlgebra.single g 1
  set A : MonoidAlgebra K G := leftGram α
  obtain ⟨c₀, hc₀⟩ := one_sub_pow_eq_one_sub_krylovSum ((4 : K)⁻¹ • A) d
  let c : ℕ → K := fun i => c₀ i * ((4 : K)⁻¹) ^ (i + 1)
  have hks_scale : krylovSum c₀ d ((4 : K)⁻¹ • A) = krylovSum c d A := by
    unfold krylovSum
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [c]
    rw [Algebra.smul_def (4 : K)⁻¹ A]
    have hcomm : Commute (algebraMap K (MonoidAlgebra K G) (4 : K)⁻¹) A :=
      Algebra.commutes (4 : K)⁻¹ A
    rw [hcomm.mul_pow, ← map_pow, ← Algebra.smul_def, smul_smul]
  have hbound := oneSided_krylov_annihilation_bound hβ0 (1 : K) c d
  rw [one_mul, map_one, ← hks_scale, ← hc₀] at hbound
  -- Compute `(1 - 4⁻¹ • A) = 4⁻¹ • (single g⁻¹ 1 * (1 + single g 1)^2)`
  set ug : MonoidAlgebra K G := MonoidAlgebra.single g 1
  set uginv : MonoidAlgebra K G := MonoidAlgebra.single g⁻¹ 1
  have hug_inv : uginv * ug = 1 := by
    simp [ug, uginv, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have hug_inv' : ug * uginv = 1 := by
    simp [ug, uginv, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have h2_one : (1 : MonoidAlgebra K G) + 1 = (2 : K) • (1 : MonoidAlgebra K G) := by
    rw [Algebra.smul_def, map_ofNat, mul_one, ← one_add_one_eq_two]
  have hA_eq : A = (2 : K) • (1 : MonoidAlgebra K G) - ug - uginv := by
    dsimp [A, leftGram, α]
    rw [groupRingStar_sub, groupRingStar_one, groupRingStar_single]
    change (1 - uginv) * (1 - ug) = (2 : K) • (1 : MonoidAlgebra K G) - ug - uginv
    simp only [sub_mul, mul_sub, one_mul, mul_one, hug_inv, ← h2_one]
    abel
  have hR1 : (1 : MonoidAlgebra K G) - (4 : K)⁻¹ • A = (4 : K)⁻¹ • (uginv * (ug + 1) ^ 2) := by
    have hprod : uginv * (ug + 1) ^ 2 = (2 : K) • (1 : MonoidAlgebra K G) + ug + uginv := by
      rw [sq]
      simp only [add_mul, mul_add, mul_one, one_mul, ← mul_assoc, hug_inv, ← h2_one]
      abel
    rw [hA_eq, hprod, sub_eq_iff_eq_add, ← smul_add]
    have hsum :
        (2 : K) • (1 : MonoidAlgebra K G) + ug + uginv +
          ((2 : K) • (1 : MonoidAlgebra K G) - ug - uginv) =
        ((2 : K) + 2) • (1 : MonoidAlgebra K G) := by
      rw [add_smul]
      abel
    rw [hsum, smul_smul]
    have h4 : (4 : K)⁻¹ * ((2 : K) + 2) = 1 := by norm_num
    rw [h4, one_smul]
  have hR_star : groupRingStar ((1 - (4 : K)⁻¹ • A) ^ d) = (1 - (4 : K)⁻¹ • A) ^ d := by
    rw [groupRingStar_pow, groupRingStar_sub, groupRingStar_one, groupRingStar_smul,
      groupRingStar_leftGram]
  have hE_eq : groupRingEnergy ((1 - (4 : K)⁻¹ • A) ^ d) =
      ((16 : K) ^ d)⁻¹ * (Nat.choose (4 * d) (2 * d) : K) := by
    rw [← groupRingTrace_sq_of_star_eq hR_star, ← pow_mul, hR1]
    have hcomm_ug : Commute uginv (ug + 1) := by
      apply Commute.add_right
      · rw [Commute, SemiconjBy, hug_inv, hug_inv']
      · exact Commute.one_right _
    have hpow_inner :
        ((4 : K)⁻¹ • (uginv * (ug + 1) ^ 2)) ^ (d * 2) =
          ((16 : K) ^ d)⁻¹ • (uginv ^ (2 * d) * (ug + 1) ^ (4 * d)) := by
      rw [Algebra.smul_def (4 : K)⁻¹ _]
      have hc1 : Commute (algebraMap K (MonoidAlgebra K G) (4 : K)⁻¹) (uginv * (ug + 1) ^ 2) :=
        Algebra.commutes _ _
      rw [hc1.mul_pow, ← map_pow, ← Algebra.smul_def]
      have h16 : ((4 : K)⁻¹) ^ (d * 2) = ((16 : K) ^ d)⁻¹ := by
        rw [mul_comm d 2, pow_mul, inv_pow, inv_pow]
        norm_num
      rw [h16, (hcomm_ug.pow_right 2).mul_pow, ← pow_mul, mul_comm d 2]
      have h4d : 2 * (2 * d) = 4 * d := by ring
      rw [h4d]
    rw [hpow_inner, groupRingTrace_smul]
    congr 1
    -- Evaluate `τ(uginv^(2d) * (ug + 1)^(4d))` using binomial expansion and infinite order of `g`
    have huginv_pow : ∀ m : ℕ, uginv ^ m = MonoidAlgebra.single ((g⁻¹) ^ m) (1 : K) := by
      intro m
      induction m with
      | zero => simp [MonoidAlgebra.one_def]
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        simp [uginv, MonoidAlgebra.single_mul_single]
    have hug_pow : ∀ m : ℕ, ug ^ m = MonoidAlgebra.single (g ^ m) (1 : K) := by
      intro m
      induction m with
      | zero => simp [MonoidAlgebra.one_def]
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        simp [ug, MonoidAlgebra.single_mul_single]
    rw [(Commute.one_right ug).add_pow, Finset.mul_sum]
    have htr_sum :
        ∀ s : Finset ℕ,
          groupRingTrace
              (∑ k ∈ s, uginv ^ (2 * d) *
                (ug ^ k * 1 ^ (4 * d - k) * (Nat.choose (4 * d) k : MonoidAlgebra K G))) =
            ∑ k ∈ s,
              if (g⁻¹) ^ (2 * d) * g ^ k = 1 then (Nat.choose (4 * d) k : K) else 0 := by
      intro s
      refine Finset.induction_on s (by simp) fun k s hk ih => ?_
      rw [Finset.sum_insert hk, groupRingTrace_add, ih, Finset.sum_insert hk]
      congr 1
      rw [one_pow, mul_one, huginv_pow, hug_pow]
      have hprod_single :
          MonoidAlgebra.single ((g⁻¹) ^ (2 * d)) (1 : K) *
            (MonoidAlgebra.single (g ^ k) (1 : K) * (Nat.choose (4 * d) k : MonoidAlgebra K G)) =
          MonoidAlgebra.single ((g⁻¹) ^ (2 * d) * g ^ k) (Nat.choose (4 * d) k : K) := by
        have hcast : (Nat.choose (4 * d) k : MonoidAlgebra K G) =
            MonoidAlgebra.single (1 : G) (Nat.choose (4 * d) k : K) := by
          rw [← map_natCast (algebraMap K (MonoidAlgebra K G))]
          rfl
        rw [hcast, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          mul_one, one_mul, one_mul]
      rw [hprod_single]
      simp only [groupRingTrace, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [htr_sum (Finset.range (4 * d + 1))]
    rw [Finset.sum_eq_single (2 * d)]
    · have heq1 : (g⁻¹) ^ (2 * d) * g ^ (2 * d) = 1 := by
        rw [inv_pow, inv_mul_cancel]
      simp only [heq1, ↓reduceIte]
    · intro k _ hkne
      have hmul_ne : (g⁻¹) ^ (2 * d) * g ^ k ≠ 1 := by
        intro h1
        have hpow_eq : g ^ k = g ^ (2 * d) := by
          rw [inv_pow] at h1
          exact (inv_mul_eq_one.mp h1).symm
        rcases lt_trichotomy k (2 * d) with hlt | rfl | hgt
        · have hdiff : g ^ (2 * d - k) = 1 := by
            have hadd : (2 * d - k) + k = 2 * d := Nat.sub_add_cancel (le_of_lt hlt)
            have hmul : g ^ (2 * d - k) * g ^ k = 1 * g ^ k := by
              rw [← pow_add, hadd, one_mul, hpow_eq]
            exact mul_right_cancel hmul
          exact hg_inf (2 * d - k) (Nat.sub_pos_of_lt hlt) hdiff
        · exact hkne rfl
        · have hdiff : g ^ (k - 2 * d) = 1 := by
            have hadd : (k - 2 * d) + 2 * d = k := Nat.sub_add_cancel (le_of_lt hgt)
            have hmul : g ^ (k - 2 * d) * g ^ (2 * d) = 1 * g ^ (2 * d) := by
              rw [← pow_add, hadd, one_mul, hpow_eq]
            exact mul_right_cancel hmul
          exact hg_inf (k - 2 * d) (Nat.sub_pos_of_lt hgt) hdiff
      simp only [hmul_ne, ↓reduceIte]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  rw [hE_eq] at hbound
  -- Square `groupRingEnergy β ^ 2 ≤ groupRingEnergy (rightGram β) * (16⁻ᵈ * C(4d, 2d))`
  -- and apply `(4d + 1) * C(4d, 2d)^2 ≤ 16^(2d)`!
  have hcat_nat := centralBinom_sq_mul_succ_le (2 * d)
  have h4d_eq : 2 * (2 * d) = 4 * d := by ring
  rw [h4d_eq] at hcat_nat
  have hcat : ((4 * d + 1 : ℕ) : K) * (Nat.choose (4 * d) (2 * d) : K) ^ 2 ≤ ((16 : K) ^ d) ^ 2 := by
    have h16_pow : (16 : ℕ) ^ (2 * d) = (16 ^ d) ^ 2 := by rw [mul_comm 2 d, pow_mul]
    rw [h16_pow] at hcat_nat
    exact_mod_cast hcat_nat
  have hsq_bound :
      (groupRingEnergy β ^ 2) ^ 2 ≤
        (groupRingEnergy (rightGram β) * (((16 : K) ^ d)⁻¹ * (Nat.choose (4 * d) (2 * d) : K))) ^ 2 := by
    have hnn : 0 ≤ groupRingEnergy β ^ 2 := sq_nonneg _
    exact pow_le_pow_left₀ hnn hbound 2
  have h16_pos : 0 < (16 : K) ^ d := pow_pos (by norm_num) d
  have h16_ne : (16 : K) ^ d ≠ 0 := ne_of_gt h16_pos
  calc ((4 * d + 1 : ℕ) : K) * groupRingEnergy β ^ 4
      = ((4 * d + 1 : ℕ) : K) * (groupRingEnergy β ^ 2) ^ 2 := by ring
    _ ≤ ((4 * d + 1 : ℕ) : K) *
          (groupRingEnergy (rightGram β) * (((16 : K) ^ d)⁻¹ * (Nat.choose (4 * d) (2 * d) : K))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_bound (Nat.cast_nonneg _)
    _ = groupRingEnergy (rightGram β) ^ 2 *
          ((((4 * d + 1 : ℕ) : K) * (Nat.choose (4 * d) (2 * d) : K) ^ 2) * (((16 : K) ^ d) ^ 2)⁻¹) := by
        field_simp [h16_ne]
    _ ≤ groupRingEnergy (rightGram β) ^ 2 *
          (((16 : K) ^ d) ^ 2 * (((16 : K) ^ d) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hcat (inv_nonneg.mpr (sq_nonneg _))
    _ = groupRingEnergy (rightGram β) ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero 2 h16_ne), mul_one]

/-- Coefficient extraction for left-multiplication by a monomial `single g r` in a group ring. -/
theorem coeff_single_mul_group {R G : Type*} [Semiring R] [Group G]
    (g x : G) (r : R) (β : MonoidAlgebra R G) :
    (MonoidAlgebra.single g r * β).coeff (g * x) = r * β.coeff x := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  have hsingle : (MonoidAlgebra.single g r).coeff = Finsupp.single g r := rfl
  rw [hsingle, Finsupp.sum_single_index (by simp [Finsupp.sum])]
  rw [Finsupp.sum]
  by_cases hx : x ∈ β.coeff.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx
      have hne : g * b ≠ g * x := fun h => hbx (mul_left_cancel h)
      simp [hne]
    · intro hnot
      exact False.elim (hnot hx)
  · rw [Finsupp.notMem_support_iff.mp hx, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbx : b ≠ x := fun heq => hx (heq ▸ hb)
    have hne : g * b ≠ g * x := fun h => hbx (mul_left_cancel h)
    simp [hne]

/-- **General Integral-Domain Two-Term Infinite-Order Non-Zero-Divisor Theorem**:
Over any integral domain `R` (of arbitrary characteristic) and any group `G`, if
`α = single g₁ a + single g₂ b ∈ R[G]` has `(a ≠ 0 ∨ b ≠ 0)` and `g₁⁻¹ * g₂` has infinite order
(`∀ n > 0, (g₁⁻¹ * g₂)^n ≠ 1`), then `α` is neither a left nor a right zero-divisor in `R[G]`. -/
theorem twoTerm_infiniteOrder_not_leftZeroDivisor {R G : Type*}
    [CommRing R] [IsDomain R] [Group G]
    {g₁ g₂ : G} (hinf : ∀ n : ℕ, 0 < n → (g₁⁻¹ * g₂) ^ n ≠ 1)
    {a b : R} (hab_ne : a ≠ 0 ∨ b ≠ 0)
    {β : MonoidAlgebra R G}
    (hmul : (MonoidAlgebra.single g₁ a + MonoidAlgebra.single g₂ b) * β = 0) :
    β = 0 := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab_ne.resolve_left (by simp)
    rw [MonoidAlgebra.single_zero, zero_add] at hmul
    ext x
    have hc : (MonoidAlgebra.single g₂ b * β).coeff (g₂ * x) = 0 := by
      rw [hmul]; rfl
    rw [coeff_single_mul_group] at hc
    exact (mul_eq_zero.mp hc).resolve_left hb0
  by_cases hb0 : b = 0
  · subst hb0
    rw [MonoidAlgebra.single_zero, add_zero] at hmul
    ext x
    have hc : (MonoidAlgebra.single g₁ a * β).coeff (g₁ * x) = 0 := by
      rw [hmul]; rfl
    rw [coeff_single_mul_group] at hc
    exact (mul_eq_zero.mp hc).resolve_left ha0
  set h : G := g₁⁻¹ * g₂
  have hshift : (MonoidAlgebra.single (1 : G) a + MonoidAlgebra.single h b) * β = 0 := by
    have hl : MonoidAlgebra.single g₁⁻¹ (1 : R) *
        ((MonoidAlgebra.single g₁ a + MonoidAlgebra.single g₂ b) * β) = 0 := by
      rw [hmul, mul_zero]
    rw [← mul_assoc, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      inv_mul_cancel, one_mul, one_mul] at hl
    exact hl
  by_contra hβ
  have hsupp_ne : β.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hβ
    ext x
    simp [h0]
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have horb_inj : Function.Injective (fun k : ℕ => h ^ k * x₀) := by
    intro i j hij
    have hp : h ^ i = h ^ j := mul_right_cancel hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hdiff : h ^ (j - i) = 1 := by
        have hadd : (j - i) + i = j := Nat.sub_add_cancel (le_of_lt hlt)
        have hm : h ^ (j - i) * h ^ i = 1 * h ^ i := by
          rw [← pow_add, hadd, one_mul, hp]
        exact mul_right_cancel hm
      exact hinf (j - i) (Nat.sub_pos_of_lt hlt) hdiff
    · rfl
    · exfalso
      have hdiff : h ^ (i - j) = 1 := by
        have hadd : (i - j) + j = i := Nat.sub_add_cancel (le_of_lt hgt)
        have hm : h ^ (i - j) * h ^ j = 1 * h ^ j := by
          rw [← pow_add, hadd, one_mul, hp]
        exact mul_right_cancel hm
      exact hinf (i - j) (Nat.sub_pos_of_lt hgt) hdiff
  have hex_out : ∃ k : ℕ, h ^ (k + 1) * x₀ ∉ β.coeff.support := by
    by_contra hall
    have hall0 : ∀ k : ℕ, h ^ k * x₀ ∈ β.coeff.support := by
      intro k
      cases k with
      | zero => simpa using hx₀
      | succ k =>
        by_contra hout
        exact hall ⟨k, hout⟩
    let emb : ℕ ↪ G := ⟨fun k => h ^ k * x₀, horb_inj⟩
    have hsub : (Finset.range (β.coeff.support.card + 1)).map emb ⊆ β.coeff.support := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨k, _, rfl⟩
      exact hall0 k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at hcard
    omega
  let k₀ : ℕ := Nat.find hex_out
  have hk₀_out : h ^ (k₀ + 1) * x₀ ∉ β.coeff.support := Nat.find_spec hex_out
  have hk₀_in : h ^ k₀ * x₀ ∈ β.coeff.support := by
    cases hcase : k₀ with
    | zero => simpa using hx₀
    | succ m =>
      have hm_lt : m < k₀ := by omega
      have hnot_out := Nat.find_min hex_out hm_lt
      simpa [hcase] using not_not.mp hnot_out
  have hcoeff0 :
      ((MonoidAlgebra.single (1 : G) a + MonoidAlgebra.single h b) * β).coeff
        (h ^ (k₀ + 1) * x₀) = 0 := by
    rw [hshift]; rfl
  rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff0
  have hfirst :
      (MonoidAlgebra.single (1 : G) a * β).coeff (h ^ (k₀ + 1) * x₀) =
        a * β.coeff (h ^ (k₀ + 1) * x₀) := by
    have h1mul : (1 : G) * (h ^ (k₀ + 1) * x₀) = h ^ (k₀ + 1) * x₀ := one_mul _
    rw [← h1mul, coeff_single_mul_group, h1mul]
  have hsecond :
      (MonoidAlgebra.single h b * β).coeff (h ^ (k₀ + 1) * x₀) =
        b * β.coeff (h ^ k₀ * x₀) := by
    have hrew : h ^ (k₀ + 1) * x₀ = h * (h ^ k₀ * x₀) := by
      rw [pow_succ', mul_assoc]
    rw [hrew, coeff_single_mul_group]
  rw [hfirst, hsecond, Finsupp.notMem_support_iff.mp hk₀_out, mul_zero, zero_add] at hcoeff0
  exact (Finsupp.mem_support_iff.mp hk₀_in) ((mul_eq_zero.mp hcoeff0).resolve_left hb0)

/-! ## 3. Rational-to-Integral Descent and All-Prime Simultaneous Primitive Annihilation -/

/-- Underlying coefficient-mapping function `MonoidAlgebra R G → MonoidAlgebra S G`. -/
noncomputable def mapCoeffsFun {R S G : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : MonoidAlgebra R G) : MonoidAlgebra S G :=
  MonoidAlgebra.ofCoeff (x.coeff.mapRange f (map_zero f))

@[simp]
theorem coeff_mapCoeffsFun {R S G : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffsFun f x).coeff g = f (x.coeff g) :=
  rfl

/-- Ring homomorphism `MonoidAlgebra R G →+* MonoidAlgebra S G` induced by `f : R →+* S`. -/
noncomputable def mapCoeffsRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    (f : R →+* S) : MonoidAlgebra R G →+* MonoidAlgebra S G where
  toFun := mapCoeffsFun f
  map_zero' := by ext g; simp
  map_one' := by
    classical
    ext g
    simp only [coeff_mapCoeffsFun, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hg : (1 : G) = g
    · simp only [hg, ↓reduceIte, map_one]
    · simp only [hg, ↓reduceIte, map_zero]
  map_add' x y := by ext g; simp
  map_mul' x y := by
    classical
    ext g
    simp only [coeff_mapCoeffsFun, MonoidAlgebra.coeff_mul]
    have hcx : (mapCoeffsFun f x).coeff = x.coeff.mapRange f (map_zero f) := rfl
    have hcy : (mapCoeffsFun f y).coeff = y.coeff.mapRange f (map_zero f) := rfl
    rw [hcx, hcy]
    rw [Finsupp.sum_mapRange_index (by simp)]
    have hinner :
        ∀ (a : G) (r : R),
          (y.coeff.mapRange f (map_zero f)).sum
              (fun b c => if a * b = g then f r * c else 0) =
            y.coeff.sum (fun b c => if a * b = g then f r * f c else 0) := by
      intro a r
      exact Finsupp.sum_mapRange_index (by simp)
    simp_rw [hinner]
    simp only [Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a * b = g
    · simp only [hab, ↓reduceIte, map_mul]
    · simp only [hab, ↓reduceIte, map_zero]

@[simp]
theorem coeff_mapCoeffsRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    (f : R →+* S) (x : MonoidAlgebra R G) (g : G) :
    (mapCoeffsRingHom f x).coeff g = f (x.coeff g) :=
  rfl

/-- Clear rational denominators of `α ∈ ℚ[G]` by multiplying by `∏_{g ∈ supp(α)} (α_g).den ∈ ℕ+`. -/
noncomputable def ratClearDenom {G : Type*} (α : MonoidAlgebra ℚ G) : ℕ :=
  ∏ g ∈ α.coeff.support, (α.coeff g).den

theorem ratClearDenom_pos {G : Type*} (α : MonoidAlgebra ℚ G) :
    0 < ratClearDenom α :=
  Finset.prod_pos fun g _ => (α.coeff g).den_pos

theorem exists_int_lift_of_rat {G : Type*} [Monoid G] (α : MonoidAlgebra ℚ G) :
    ∃ αZ : MonoidAlgebra ℤ G,
      mapCoeffsRingHom (Int.castRingHom ℚ) αZ = (ratClearDenom α : ℚ) • α := by
  classical
  let fZ : G → ℤ := fun g =>
    if g ∈ α.coeff.support then
      (α.coeff g).num * ((∏ h ∈ α.coeff.support.erase g, (α.coeff h).den : ℕ) : ℤ)
    else 0
  have hmem : ∀ g, fZ g ≠ 0 → g ∈ α.coeff.support := by
    intro g hne
    by_contra hnot
    dsimp only [fZ] at hne
    simp only [hnot, ↓reduceIte] at hne
    exact hne rfl
  let cZ : G →₀ ℤ := Finsupp.onFinset α.coeff.support fZ hmem
  refine ⟨MonoidAlgebra.ofCoeff cZ, ?_⟩
  ext g
  rw [coeff_mapCoeffsRingHom]
  have hcZ : (MonoidAlgebra.ofCoeff cZ).coeff g = cZ g := rfl
  rw [hcZ]
  change ((cZ g : ℤ) : ℚ) = (ratClearDenom α : ℚ) * α.coeff g
  simp only [cZ, Finsupp.onFinset_apply, fZ]
  by_cases hg : g ∈ α.coeff.support
  · simp only [hg, ↓reduceIte]
    have hprod :
        ratClearDenom α = (α.coeff g).den * ∏ h ∈ α.coeff.support.erase g, (α.coeff h).den := by
      unfold ratClearDenom
      rw [← Finset.mul_prod_erase _ _ hg]
    rw [hprod]
    push_cast
    have hrat : (α.coeff g : ℚ) * ((α.coeff g).den : ℚ) = ((α.coeff g).num : ℚ) :=
      Rat.mul_den_eq_num (α.coeff g)
    calc ((α.coeff g).num : ℚ) * (∏ x ∈ α.coeff.support.erase g, ((α.coeff x).den : ℚ))
        = ((α.coeff g : ℚ) * ((α.coeff g).den : ℚ)) *
            (∏ x ∈ α.coeff.support.erase g, ((α.coeff x).den : ℚ)) := by rw [hrat]
      _ = (((α.coeff g).den : ℚ) * ∏ x ∈ α.coeff.support.erase g, ((α.coeff x).den : ℚ)) *
            α.coeff g := by ring
  · simp [hg, Finsupp.notMem_support_iff.mp hg]

/-- **Gauss Rational-to-Integral Zero-Divisor Equivalence**:
`ℚ[G]` has no nonzero zero-divisors if and only if `ℤ[G]` has no nonzero zero-divisors. -/
theorem noZeroDivisors_rat_iff_noZeroDivisors_int (G : Type*) [Monoid G] :
    NoZeroDivisors (MonoidAlgebra ℚ G) ↔ NoZeroDivisors (MonoidAlgebra ℤ G) := by
  have hinj : Function.Injective (mapCoeffsRingHom (Int.castRingHom ℚ) :
      MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G) := by
    intro x y hxy
    ext g
    have hg : ((x.coeff g : ℤ) : ℚ) = ((y.coeff g : ℤ) : ℚ) := by
      simpa using congrArg (fun z => z.coeff g) hxy
    exact Int.cast_injective hg
  constructor
  · intro hQ
    refine ⟨fun {x y} hxy => ?_⟩
    have hQ0 : mapCoeffsRingHom (Int.castRingHom ℚ) x *
        mapCoeffsRingHom (Int.castRingHom ℚ) y = 0 := by
      rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp hQ0 with hx | hy
    · exact Or.inl (hinj (hx.trans (map_zero _).symm))
    · exact Or.inr (hinj (hy.trans (map_zero _).symm))
  · intro hZ
    refine ⟨fun {α β} hαβ => ?_⟩
    obtain ⟨αZ, hαZ⟩ := exists_int_lift_of_rat α
    obtain ⟨βZ, hβZ⟩ := exists_int_lift_of_rat β
    have hmulQ : mapCoeffsRingHom (Int.castRingHom ℚ) (αZ * βZ) = 0 := by
      rw [map_mul, hαZ, hβZ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hαβ,
        smul_zero, smul_zero]
    have hmulZ : αZ * βZ = 0 := hinj (hmulQ.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hmulZ with rfl | rfl
    · left
      have h0 : (ratClearDenom α : ℚ) • α = 0 := by rw [← hαZ, map_zero]
      have hd_ne : (ratClearDenom α : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (ratClearDenom_pos α))
      exact (smul_eq_zero.mp h0).resolve_left hd_ne
    · right
      have h0 : (ratClearDenom β : ℚ) • β = 0 := by rw [← hβZ, map_zero]
      have hd_ne : (ratClearDenom β : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (ratClearDenom_pos β))
      exact (smul_eq_zero.mp h0).resolve_left hd_ne

/-- Integer content `gcd_{g ∈ supp(x)} |x_g|` of an element `x ∈ ℤ[G]`. -/
def intGroupRingContent {G : Type*} (x : MonoidAlgebra ℤ G) : ℕ :=
  x.coeff.support.gcd fun g => (x.coeff g).natAbs

theorem intGroupRingContent_pos_of_ne_zero {G : Type*}
    {x : MonoidAlgebra ℤ G} (hx : x ≠ 0) :
    0 < intGroupRingContent x := by
  have hne : x.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hx
    ext g
    simp [h0]
  obtain ⟨g₀, hg₀⟩ := hne
  apply Nat.pos_of_ne_zero
  intro hgcd0
  have hdvd : intGroupRingContent x ∣ (x.coeff g₀).natAbs :=
    Finset.gcd_dvd hg₀
  rw [hgcd0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
  exact (Finsupp.mem_support_iff.mp hg₀) hdvd

/-- Extract the primitive integer factor `x₀ ∈ ℤ[G]` with `x = content(x) • x₀` and
`content(x₀) = 1`, whose reduction modulo every prime `p` is nonzero in `(ZMod p)[G]`. -/
theorem exists_primitive_factor_nonvanishing_all_primes {G : Type*} [Monoid G]
    {x : MonoidAlgebra ℤ G} (hx : x ≠ 0) :
    ∃ x₀ : MonoidAlgebra ℤ G,
      (intGroupRingContent x : ℤ) • x₀ = x ∧
      ∀ (p : ℕ), Nat.Prime p → mapCoeffsRingHom (Int.castRingHom (ZMod p)) x₀ ≠ 0 := by
  set d : ℕ := intGroupRingContent x
  have hd_pos : 0 < d := intGroupRingContent_pos_of_ne_zero hx
  have hdZ_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  let f₀ : G → ℤ := fun g => x.coeff g / (d : ℤ)
  have hdvd_coeff : ∀ g : G, (d : ℤ) ∣ x.coeff g := by
    intro g
    by_cases hg : g ∈ x.coeff.support
    · exact Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hg)
    · rw [Finsupp.notMem_support_iff.mp hg]
      exact dvd_zero _
  have hmul_f₀ : ∀ g : G, (d : ℤ) * f₀ g = x.coeff g := fun g =>
    Int.mul_ediv_cancel' (hdvd_coeff g)
  have hmem : ∀ g : G, f₀ g ≠ 0 → g ∈ x.coeff.support := by
    intro g hne
    rw [Finsupp.mem_support_iff, ← hmul_f₀ g]
    exact mul_ne_zero hdZ_ne hne
  let x₀ : MonoidAlgebra ℤ G := MonoidAlgebra.ofCoeff (Finsupp.onFinset x.coeff.support f₀ hmem)
  have hx₀_eq : (d : ℤ) • x₀ = x := by
    ext g
    change (d : ℤ) * f₀ g = x.coeff g
    exact hmul_f₀ g
  refine ⟨x₀, hx₀_eq, ?_⟩
  intro p hp hmod0
  -- If `x₀ ≡ 0 (mod p)`, then `(p : ℤ) ∣ f₀ g` for all `g`, so `d * p ∣ |x_g|` for all `g ∈ supp(x)`!
  have hdvd_dp : ∀ g ∈ x.coeff.support, d * p ∣ (x.coeff g).natAbs := by
    intro g _
    have hg0 : ((x₀.coeff g : ℤ) : ZMod p) = 0 := by
      simpa using congrArg (fun z => z.coeff g) hmod0
    have hpdvdZ : (p : ℤ) ∣ f₀ g := (ZMod.intCast_zmod_eq_zero_iff_dvd (f₀ g) p).mp hg0
    have hdpZ : ((d * p : ℕ) : ℤ) ∣ x.coeff g := by
      rw [Nat.cast_mul, ← hmul_f₀ g]
      exact mul_dvd_mul_left (d : ℤ) hpdvdZ
    exact Int.ofNat_dvd_left.mp hdpZ
  have hdp_dvd_gcd : d * p ∣ d := Finset.dvd_gcd hdvd_dp
  have hle : d * p ≤ d := Nat.le_of_dvd hd_pos hdp_dvd_gcd
  have hgt : d * 1 < d * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hd_pos
  omega

/-- **Simultaneous All-Prime Annihilation Barrier for Characteristic-Zero Zero-Divisors**:
Any nonzero zero-divisor pair `α * β = 0` in `ℚ[G]` yields a single fixed pair `(α₀, β₀) ∈ ℤ[G]^2`
such that `α₀ * β₀ = 0` in `ℤ[G]` and, simultaneously for **every** prime `p`, the reductions
`ᾱ₀, β̄₀ ∈ (ZMod p)[G]` are **both nonzero** and satisfy `ᾱ₀ * β̄₀ = 0`. -/
theorem exists_simultaneous_allPrime_zeroDivisors_of_rat {G : Type*} [Monoid G]
    {α β : MonoidAlgebra ℚ G} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α * β = 0) :
    ∃ α₀ β₀ : MonoidAlgebra ℤ G,
      α₀ ≠ 0 ∧ β₀ ≠ 0 ∧ α₀ * β₀ = 0 ∧
      ∀ (p : ℕ), Nat.Prime p →
        let π := mapCoeffsRingHom (Int.castRingHom (ZMod p))
        π α₀ ≠ 0 ∧ π β₀ ≠ 0 ∧ π α₀ * π β₀ = 0 := by
  have hinj : Function.Injective (mapCoeffsRingHom (Int.castRingHom ℚ) :
      MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G) := by
    intro x y hxy
    ext g
    have hg : ((x.coeff g : ℤ) : ℚ) = ((y.coeff g : ℤ) : ℚ) :=
      congrArg (fun z => z.coeff g) hxy
    exact Int.cast_injective hg
  obtain ⟨αZ, hαZ⟩ := exists_int_lift_of_rat α
  obtain ⟨βZ, hβZ⟩ := exists_int_lift_of_rat β
  have hαZ_ne : αZ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hαZ
    have hd_ne : (ratClearDenom α : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (ratClearDenom_pos α))
    exact hα ((smul_eq_zero.mp hαZ.symm).resolve_left hd_ne)
  have hβZ_ne : βZ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hβZ
    have hd_ne : (ratClearDenom β : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (ratClearDenom_pos β))
    exact hβ ((smul_eq_zero.mp hβZ.symm).resolve_left hd_ne)
  have hmulZ : αZ * βZ = 0 := by
    apply hinj
    rw [map_mul, hαZ, hβZ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hαβ,
      smul_zero, smul_zero, map_zero]
  obtain ⟨α₀, hα₀_eq, hα₀_primes⟩ := exists_primitive_factor_nonvanishing_all_primes hαZ_ne
  obtain ⟨β₀, hβ₀_eq, hβ₀_primes⟩ := exists_primitive_factor_nonvanishing_all_primes hβZ_ne
  have hα₀_ne : α₀ ≠ 0 := fun h0 => hαZ_ne (by rw [← hα₀_eq, h0, smul_zero])
  have hβ₀_ne : β₀ ≠ 0 := fun h0 => hβZ_ne (by rw [← hβ₀_eq, h0, smul_zero])
  have hα₀β₀ : α₀ * β₀ = 0 := by
    have hscaled : ((intGroupRingContent αZ : ℤ) * (intGroupRingContent βZ : ℤ)) • (α₀ * β₀) = 0 := by
      calc ((intGroupRingContent αZ : ℤ) * (intGroupRingContent βZ : ℤ)) • (α₀ * β₀)
          = ((intGroupRingContent αZ : ℤ) • α₀) * ((intGroupRingContent βZ : ℤ) • β₀) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = αZ * βZ := by rw [hα₀_eq, hβ₀_eq]
        _ = 0 := hmulZ
    have hc_ne : (intGroupRingContent αZ : ℤ) * (intGroupRingContent βZ : ℤ) ≠ 0 :=
      mul_ne_zero
        (Nat.cast_ne_zero.mpr (ne_of_gt (intGroupRingContent_pos_of_ne_zero hαZ_ne)))
        (Nat.cast_ne_zero.mpr (ne_of_gt (intGroupRingContent_pos_of_ne_zero hβZ_ne)))
    ext g
    have hg : ((intGroupRingContent αZ : ℤ) * (intGroupRingContent βZ : ℤ)) * (α₀ * β₀).coeff g = 0 :=
      congrArg (fun z => z.coeff g) hscaled
    exact (mul_eq_zero.mp hg).resolve_left hc_ne
  refine ⟨α₀, β₀, hα₀_ne, hβ₀_ne, hα₀β₀, ?_⟩
  intro p hp
  refine ⟨hα₀_primes p hp, hβ₀_primes p hp, ?_⟩
  rw [← map_mul, hα₀β₀, map_zero]

end TruthMines.KaplanskyZeroDivisorCharZero

