module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.RationalConstants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.MordellWeilCount
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified
public import TruthMines.Results.BirchSwinnertonDyer.AnalyticGerm

/-!
# Torsion Structure, Primary Finiteness Criterion, and `n`-Descent Rank-Zero Reduction for `Ш(W/F)`

Establishes unconditional Galois-cohomological and descent properties of `pointSha F W` and
`StrongBSD F W` across all algebraic number fields `F ⊂ ℂ`:

1. **Unconditional Torsion Property (`isOfFinAddOrder_nativeH1`, `isOfFinAddOrder_pointSha`)**:
   Every continuous degree-`1` cohomology class in `H¹_cont(G_F, W(ℚ̄))`—and hence every element of
   the Tate–Shafarevich group `Ш(W/F)`—has finite additive order.
2. **Bounded-Exponent & `p`-Primary Finiteness Equivalences**:
   Combining (1) with unconditional finiteness of `Ш(W/F)[n]` (`finite_pointShaN`), `Ш(W/F)` is
   finite if and only if it has bounded exponent (`∃ N ≠ 0, ∀ x, N • x = 0`), and if and only if
   every `p`-primary subgroup `pointShaPrimary F W p = Ш(W/F)[p^∞]` is finite and `Ш(W/F)[p]` is
   trivial for all but finitely many primes `p`.
3. **Exact `n`-Descent Rank-Zero Reduction (`finrank_eq_zero_and_shaN_subsingleton_of_card_selmer`)**:
   For any `n ≥ 2`, `#Sel_n(W/F) ≤ #W(F)[n]` forces `rk_ℤ W(F) = 0`, `mordellWeilRegulator W = 1`,
   and `Ш(W/F)[n] = 0`, simplifying `bsdLeadingTerm F W` and `StrongBSD F W` directly to the
   rank-`0` period–Tamagawa–torsion quotient.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open CategoryTheory MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical BigOperators

section ShaTorsionAndFiniteness

private theorem nat_card_nsmul_eq_zero {A : Type*} [AddGroup A] [Finite A] (x : A) :
    Nat.card A • x = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- Every class in `nativeH1 A` for a profinite group `G` and discrete `ℤ[G]`-module `A` has finite
additive order. -/
theorem isOfFinAddOrder_nativeH1 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (A : Rep.{0} ℤ G)
    (y : nativeH1 A) :
    IsOfFinAddOrder y := by
  let e := finiteQuotientCohomologyEquiv A 1
  obtain ⟨i, x, hx⟩ := Module.DirectLimit.exists_of (e.symm y)
  let N := OrderDual.ofDual i
  let H := G ⧸ N.toSubgroup
  have _ : Finite H := openNormalQuotient_finite N
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Nat.card H, Nat.card_pos, ?_⟩
  apply e.symm.injective
  rw [map_nsmul, map_zero, ← hx, ← map_nsmul, finiteGroup_cohomology_card_nsmul _ 0 x, map_zero]

/-- **Unconditional Torsion of `Ш(W/F)`**:
Every element of `pointSha F W` has finite additive order over any algebraic number field `F ⊂ ℂ`. -/
theorem isOfFinAddOrder_pointSha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (x : pointSha F W) :
    IsOfFinAddOrder x := by
  obtain ⟨n, hn_pos, hn_zero⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_nativeH1 (pointRep W) x.1)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, Subtype.ext hn_zero⟩

/-- **Bounded-Exponent Criterion for `Finite (pointSha F W)`**:
Over any number field `F ⊂ ℂ`, `Ш(W/F)` is finite if and only if it has bounded exponent. -/
theorem finite_pointSha_iff_bounded_exponent (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Finite (pointSha F W) ↔ ∃ n : ℕ, n ≠ 0 ∧ ∀ x : pointSha F W, n • x = 0 := by
  constructor
  · intro hfin
    have _ : Nonempty (pointSha F W) := ⟨0⟩
    exact ⟨Nat.card (pointSha F W), Nat.card_pos.ne', nat_card_nsmul_eq_zero⟩
  · rintro ⟨n, hn, hkill⟩
    have _ : Finite (pointShaN F W n) := finite_pointShaN F W hn
    exact Finite.of_injective
      (fun x : pointSha F W ↦
        (⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (hkill x)⟩ : pointShaN F W n))
      fun _ _ hxy ↦ congrArg Subtype.val hxy

/-- The `p`-primary subgroup `Ш(W/F)[p^∞] = {x ∈ Ш(W/F) | ∃ k, (p ^ k) • x = 0}`. -/
def pointShaPrimary (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) : AddSubgroup (pointSha F W) where
  carrier := {x | ∃ k : ℕ, (p ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨ka, hka⟩ ⟨kb, hkb⟩
    refine ⟨ka + kb, ?_⟩
    rw [nsmul_add, pow_add, mul_nsmul, hka, nsmul_zero, zero_add,
      mul_comm (p ^ ka) (p ^ kb), mul_nsmul, hkb, nsmul_zero]
  neg_mem' := by
    rintro a ⟨ka, hka⟩
    exact ⟨ka, by rw [smul_neg, hka, neg_zero]⟩

/-- **`p`-Primary & Cofinite-Vanishing Criterion for `Finite (pointSha F W)`**:
`Ш(W/F)` is finite if and only if every `p`-primary subgroup `Ш(W/F)[p^∞]` is finite and
`Ш(W/F)[p]` is non-trivial for at most finitely many primes `p`. -/
theorem finite_pointSha_iff_primary_finite_and_cofinite
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Finite (pointSha F W) ↔
      (∀ p : ℕ, p.Prime → Finite (pointShaPrimary F W p)) ∧
      {p : ℕ | p.Prime ∧ Nontrivial (pointShaN F W p)}.Finite := by
  constructor
  · intro hfin
    have _ : Nonempty (pointSha F W) := ⟨0⟩
    refine ⟨fun _ _ ↦ Subtype.finite, ?_⟩
    refine (Set.finite_Iic (Nat.card (pointSha F W))).subset ?_
    rintro p ⟨hp, ⟨x, y, hxy⟩⟩
    let z : pointShaN F W p := x - y
    have hz_ne : z.1 ≠ 0 := fun h0 ↦ hxy (sub_eq_zero.mp (Subtype.ext h0))
    have hkill : p • z.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp z.2
    have hord_dvd_p : addOrderOf z.1 ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
    have hord_eq_p : addOrderOf z.1 = p := by
      rcases (Nat.dvd_prime hp).mp hord_dvd_p with h1 | hp_eq
      · exfalso
        apply hz_ne
        rw [← one_nsmul z.1, ← h1, addOrderOf_nsmul_eq_zero]
      · exact hp_eq
    have hdvd_card : addOrderOf z.1 ∣ Nat.card (pointSha F W) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (nat_card_nsmul_eq_zero z.1)
    rw [hord_eq_p] at hdvd_card
    exact Nat.le_of_dvd Nat.card_pos hdvd_card
  · rintro ⟨hprim, hcof⟩
    rw [finite_pointSha_iff_bounded_exponent]
    let S := hcof.toFinset
    let e : ℕ → ℕ := fun p ↦ if p.Prime then Nat.card (pointShaPrimary F W p) else 1
    let N : ℕ := ∏ p ∈ S, e p
    have hN_ne : N ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hpS ↦ ?_
      have hp : p.Prime := (hcof.mem_toFinset.mp hpS).1
      have _ : Finite (pointShaPrimary F W p) := hprim p hp
      have _ : Nonempty (pointShaPrimary F W p) := ⟨0⟩
      simp only [e, hp, ↓reduceIte]
      exact Nat.card_pos.ne'
    refine ⟨N, hN_ne, fun x ↦ ?_⟩
    let y : pointSha F W := N • x
    by_contra hy_ne
    have hy_fin : IsOfFinAddOrder y := isOfFinAddOrder_pointSha F W y
    have hm_pos : 0 < addOrderOf y := hy_fin.addOrderOf_pos
    have hm_ne_one : addOrderOf y ≠ 1 := by
      intro h1
      apply hy_ne
      change y = 0
      rw [← one_nsmul y, ← h1, addOrderOf_nsmul_eq_zero]
    let q : ℕ := (addOrderOf y).minFac
    have hq : q.Prime := Nat.minFac_prime hm_ne_one
    have hq_dvd : q ∣ addOrderOf y := Nat.minFac_dvd (addOrderOf y)
    let z : pointSha F W := (addOrderOf y / q) • y
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hdvd : addOrderOf y ∣ addOrderOf y / q :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz0
      have hlt : addOrderOf y / q < addOrderOf y := Nat.div_lt_self hm_pos hq.one_lt
      have hdiv_pos : 0 < addOrderOf y / q :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd) hq.pos
      exact (Nat.le_of_dvd hdiv_pos hdvd).not_gt hlt
    have hqz : q • z = 0 := by
      dsimp [z]
      rw [← mul_nsmul, Nat.div_mul_cancel hq_dvd, addOrderOf_nsmul_eq_zero]
    have hq_nontriv : Nontrivial (pointShaN F W q) :=
      ⟨⟨⟨z, AddSubgroup.torsionBy.nsmul_iff.mpr hqz⟩, 0, fun h ↦ hz_ne (congrArg Subtype.val h)⟩⟩
    have hqS : q ∈ S := hcof.mem_toFinset.mpr ⟨hq, hq_nontriv⟩
    have hx_fin : IsOfFinAddOrder x := isOfFinAddOrder_pointSha F W x
    obtain ⟨k, u, hnot_dvd, hMx⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hx_fin.addOrderOf_pos.ne' q hq.ne_one
    have hux_mem : u • x ∈ pointShaPrimary F W q := by
      refine ⟨k, ?_⟩
      rw [← mul_nsmul, mul_comm u (q ^ k), ← hMx, addOrderOf_nsmul_eq_zero]
    have _ : Finite (pointShaPrimary F W q) := hprim q hq
    have heq_kill : e q • (u • x) = 0 := by
      have hsub : Nat.card (pointShaPrimary F W q) •
          (⟨u • x, hux_mem⟩ : pointShaPrimary F W q) = 0 :=
        nat_card_nsmul_eq_zero (⟨u • x, hux_mem⟩ : pointShaPrimary F W q)
      have hval : Nat.card (pointShaPrimary F W q) • (u • x) = 0 := congrArg Subtype.val hsub
      simpa only [e, hq, ↓reduceIte] using hval
    have heq_dvd_N : e q ∣ N := Finset.dvd_prod_of_mem e hqS
    obtain ⟨c, hc⟩ := heq_dvd_N
    have huy_zero : u • y = 0 := by
      dsimp [y]
      rw [← mul_nsmul, hc, show e q * c * u = u * e q * c by ring, mul_nsmul, mul_nsmul,
        heq_kill, nsmul_zero]
    have hm_dvd_u : addOrderOf y ∣ u := addOrderOf_dvd_iff_nsmul_eq_zero.mpr huy_zero
    exact hnot_dvd (hq_dvd.trans hm_dvd_u)

end ShaTorsionAndFiniteness

section DescentRankZeroReduction

private def basePointsPointEquiv (F : IntermediateField ℚ ℂ) (W : WeierstrassCurve F) :
    BasePoints W ≃+ W.toAffine.Point :=
  affineCurveEqPointEquiv (by
    change (W.map (algebraMap F F)).toAffine = W.toAffine
    exact congrArg WeierstrassCurve.toAffine (W.map_id))

private theorem finrank_basePoints_eq (F : IntermediateField ℚ ℂ) (W : WeierstrassCurve F) :
    Module.finrank ℤ (BasePoints W) = Module.finrank ℤ W.toAffine.Point :=
  (basePointsPointEquiv F W).toIntLinearEquiv.finrank_eq

private theorem card_ker_nsmul_basePoints_eq (F : IntermediateField ℚ ℂ)
    (W : WeierstrassCurve F) (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := by
  let e := basePointsPointEquiv F W
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, ?_⟩
      invFun := fun y ↦ ⟨e.symm y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  · change n • e x.1 = 0
    rw [← map_nsmul, show n • x.1 = 0 from x.2, map_zero]
  · change n • e.symm y.1 = 0
    rw [← map_nsmul, show n • y.1 = 0 from y.2, map_zero]

/-- **`n`-Descent Rank-Zero & `Ш[n]`-Vanishing Criterion (`n ≥ 2`)**:
If `#Sel_n(W/F) ≤ #W(F)[n]` for some `n ≥ 2`, then unconditionally `Module.finrank ℤ W(F) = 0`,
`mordellWeilRegulator W = 1`, and `Subsingleton (pointShaN F W n)`. -/
theorem finrank_eq_zero_and_shaN_subsingleton_of_card_selmer
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} (hn2 : 2 ≤ n)
    (hsel : Nat.card (pointSelmerN F W n) ≤
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      mordellWeilRegulator W = 1 ∧
      Subsingleton (pointShaN F W n) := by
  have hn0 : n ≠ 0 := by omega
  have hcard := card_pointSelmerN F W hn0
  rw [finrank_basePoints_eq F W, card_ker_nsmul_basePoints_eq F W n] at hcard
  have _ : Finite (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := finite_ker_nsmul W hn0
  have _ : Finite (pointShaN F W n) := finite_pointShaN F W hn0
  have _ : Nonempty (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker := ⟨0⟩
  have _ : Nonempty (pointShaN F W n) := ⟨0⟩
  let r := Module.finrank ℤ W.toAffine.Point
  let t := Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker
  let s := Nat.card (pointShaN F W n)
  have ht_pos : 0 < t := Nat.card_pos
  have hs_pos : 0 < s := Nat.card_pos
  have hprod_le : n ^ r * t * s ≤ t := by
    have hcard' : Nat.card (pointSelmerN F W n) = n ^ r * t * s := hcard
    omega
  have hns_le_one : n ^ r * s ≤ 1 := by
    have hmul : (n ^ r * s) * t ≤ 1 * t := by
      calc (n ^ r * s) * t = n ^ r * t * s := by ring
        _ ≤ t := hprod_le
        _ = 1 * t := (one_mul t).symm
    exact Nat.le_of_mul_le_mul_right hmul ht_pos
  have hnr_eq_one : n ^ r = 1 := by
    have hnr_pos : 0 < n ^ r := pow_pos (by omega) r
    have hle : n ^ r ≤ n ^ r * s := Nat.le_mul_of_pos_right _ hs_pos
    omega
  have hs_eq_one : s = 1 := by
    rw [hnr_eq_one, one_mul] at hns_le_one
    omega
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hgt : 1 < n ^ r := one_lt_pow₀ (by omega : 1 < n) hr_ne
    omega
  exact ⟨hr0, mordellWeilRegulator_eq_one_of_finrank_eq_zero W hr0,
    (Nat.card_eq_one_iff_unique.mp hs_eq_one).1⟩

/-- Rank-`0` `n`-descent simplification of `StrongBSD F W`: whenever `#Sel_n(W/F) ≤ #W(F)[n]` for
some `n ≥ 2`, `StrongBSD F W` reduces directly to `Finite (pointSha F W)` and
`L(1) = (#Ш(W/F) · vol_Tam(W(𝔸_F))) / (#W(F)_tors)²`. -/
theorem strongBSD_iff_of_card_selmer_le_torsion
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} (hn2 : 2 ≤ n)
    (hsel : Nat.card (pointSelmerN F W n) ≤
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) n).ker) :
    StrongBSD F W ↔
      Finite (pointSha F W) ∧
      ∃ L : ℂ → ℂ,
        HasMeromorphicHasseWeilL W L ∧
        L 1 = ((((Nat.card (pointSha F W) : ℝ) *
          (adelicTamagawaMeasure W Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hr0, hreg1, _⟩ := finrank_eq_zero_and_shaN_subsingleton_of_card_selmer F W hn2 hsel
  rw [strongBSD_iff_of_finrank_eq_zero F W hr0]
  simp only [bsdLeadingTerm, hreg1, mul_one]

end DescentRankZeroReduction

end TruthMines.Results.BirchSwinnertonDyer
