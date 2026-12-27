module

public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer
public import TruthMines.Core.NumberTheory.Arith.Place.Product
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscTorsion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalGroupBanachDivisibility
public import TruthMines.Results.BirchSwinnertonDyer.TwoIsogenyEulerAndBsdDuality

/-!
# Unconditional Finite-Place Haar–Kummer Duality and All-Place Local Tate Index Product

Advances the general number-field `2`-isogeny Birch–Swinnerton-Dyer theory
(`Milne, Arithmetic Duality Theorems, Ch. I, §7, Lemma I.7.1 & Lemma I.7.2`;
`Cassels 1965, Paper VIII`) across arbitrary algebraic number fields `F ⊂ ℂ`:

1. **Formal Sub-Disc Filtration & Exact `minimalFiniteGauge` Scaling (`Section 1`)**:
   - At *every* finite completion `L = v.place.Completion` of a number field `F` (including
     arbitrary ramified dyadic completions `v ∣ 2`), defines the formal sub-disc filtration
     `formalSubDisc v T N = {P ∈ E₁(L) | ‖nativeZ T P‖ ≤ step^{-(N + 1)}}` (`N : ℕ`) on any
     minimal Weierstrass curve `T`.
   - Proves via `nativeFormalDisc_add_approx_of_algClosed` that each successive quotient
     `formalSubDisc v T N ⧸ formalSubDisc v T (N + 1)` is isomorphic to the additive group of
     `ResidueField (integers L)` of cardinality `q_v = #ResidueField (integers L)`, establishing
     `[E₁(L) : formalSubDisc v T N] = q_v ^ N` and
     `minimalFiniteGauge v T (formalSubDisc v T N) = ((q_v : ℝ≥0∞) ^ (N + 1))⁻¹`.
2. **Unconditional Finite-Place `p`-Adic Haar–Kummer & All-Place Local Tate Index Theorem
   (`Section 2`)**:
   - Transports `formalSubDisc` to large-abscissa subgroups `{0} ∪ {(x, y) | ‖x‖ ≥ step^{2 M}}` on
     `twoIsogenyCurve L a b` and `twoIsogenyCodomain L a b`, where the differential scale
     `(‖u‖ ^ deg)⁻¹` cancels `q_v ^ k` identically via `(q_v : ℝ) = step ^ deg`.
   - Proves via characteristic-free Banach contraction on `g(t) = 1 - (b / (X - a)²) / t`
     (`‖t - 1‖ ≤ 1/2`, zero division by `2`) and the rational `Y`-lifting identity
     `y = Y / (1 - b / x²)` that `twoIsogenyHom` restricts to an additive bijection between small
     formal neighborhoods at **100% of finite places `z : FinPlace F` (including `z ∣ 2`)**.
   - Deduces the unconditional finite-place Euler–Haar–Kummer identity
     `2 · ℰ_z(E') · Vol_z(E') = #im(δ_{φ, F_z}) · ℰ_z(E) · Vol_z(E)` and local Kummer finiteness
     `0 < #im(δ_{φ, F_z})` at all `z : FinPlace F`, unconditional
     `2 · Vol_z(E') = #im(δ_{φ, F_z}) · Vol_z(E)` at all odd finite places `z ∤ 2`, and the
     **Unconditional All-Place Tate Local Duality Index Theorem**
     `(#im(δ_{φ, F_v}) : ℝ) * (#im(δ_{φ̂, F_v}) : ℝ) = 4 / (v.abv (2 : F) ^ v.deg)` across all real,
     complex, odd finite, and ramified dyadic finite places `v : Place F`, together with the global
     product identity `∏ᶠ v : Place F, ((#im(δ_{φ, F_v}) : ℝ) * (#im(δ_{φ̂, F_v}) : ℝ) / 4) = 1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open Filter Topology MeasureTheory Set Polynomial NumberField WeierstrassCurve
open WeierstrassCurve.Affine IsLocalRing
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open scoped Classical BigOperators ENNReal Padic

/-! ## 1. Formal Sub-Disc Filtration and Exact `minimalFiniteGauge` Scaling at All Finite Places -/

section FormalSubDiscMeasureScaling

variable {F : Type*} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] (v : PPlace F p)

local notation "L" => v.place.Completion
local notation "O" => integers L
local notation "q" => Nat.card (ResidueField O)

omit [Fact p.Prime] in
/-- Discrete-valuation step characterization of strict norm inequalities on `(Place.fin z).Completion`:
for every `m : ℤ`, `‖x‖ ≤ z.step ^ (-m) ↔ ‖x‖ < z.step ^ (-(m - 1))`. -/
theorem norm_le_step_neg_iff_lt_prev_finPlace (z : FinPlace F)
    (x : (Place.fin z).Completion) (m : ℤ) :
    ‖x‖ ≤ z.step ^ (-m) ↔ ‖x‖ < z.step ^ (-(m - 1)) := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact ⟨fun _ ↦ zpow_pos z.step_pos _, fun _ ↦ zpow_nonneg z.step_pos.le _⟩
  · obtain ⟨n, hn⟩ := z.norm_eq_step hx
    rw [hn, zpow_le_zpow_iff_right₀ z.one_lt_step,
      zpow_lt_zpow_iff_right₀ z.one_lt_step]
    omega

omit [Fact p.Prime] in
theorem norm_le_step_neg_iff_lt_prev (x : L) (m : ℤ) :
    ‖x‖ ≤ v.val.step ^ (-m) ↔ ‖x‖ < v.val.step ^ (-(m - 1)) :=
  norm_le_step_neg_iff_lt_prev_finPlace v.val x m

omit [Fact p.Prime] in
theorem pplace_norm_lt_one_iff_le_inv_step (x : L) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ v.val.step ^ (-1 : ℤ) :=
  FinPlace.norm_lt_one_iff_le_inv_step v.val x

omit [Fact p.Prime] in
/-- Residue cardinality formula `(Nat.card (ResidueField O) : ℝ) = v.val.step ^ v.place.deg`. -/
theorem card_residueField_eq_step_pow_deg :
    (q : ℝ) = v.val.step ^ v.place.deg := by
  rw [PPlace.card_res v]
  exact v.val.step_pow_deg.symm

/-- Formal sub-disc additive subgroup `formalSubDisc v T (N + 1)` (`N : ℕ`, depth `k = N + 1 ≥ 1`)
on an `O`-integral elliptic curve `T` over `L = v.place.Completion`:
`{P ∈ placeNativeFormalDisc v T | ‖nativeZ T P‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ))}`. -/
def formalSubDisc (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O] (N : ℕ) :
    AddSubgroup T.toAffine.Point where
  carrier := {P : T.toAffine.Point |
    P ∈ placeNativeFormalDisc v T ∧ ‖nativeZ T P‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ))}
  zero_mem' := by
    refine ⟨(placeNativeFormalDisc v T).zero_mem, ?_⟩
    change ‖(0 : L)‖ ≤ _
    rw [norm_zero]
    exact zpow_nonneg v.val.step_pos.le _
  add_mem' := by
    intro A B ⟨hA₁, hA₂⟩ ⟨hB₁, hB₂⟩
    refine ⟨(placeNativeFormalDisc v T).add_mem hA₁ hB₁, ?_⟩
    let τ : L →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
    have hiso := (nativeFormalDisc_add_isometry_of_algClosed τ.toRingHom (v.norm_algHom τ) T).2.2
    have hnegA : -A ∈ placeNativeFormalDisc v T := (placeNativeFormalDisc v T).neg_mem hA₁
    have hneg_norm : ‖nativeZ T (-A)‖ = ‖nativeZ T A‖ := by
      have h1 := hiso (-A) A 0 hnegA hA₁ (placeNativeFormalDisc v T).zero_mem
      rw [neg_add_cancel, add_zero, show nativeZ T 0 = 0 from rfl, zero_sub, sub_zero,
        norm_neg] at h1
      exact h1
    have h2 := hiso A B (-A) hA₁ hB₁ hnegA
    rw [add_neg_cancel, show nativeZ T 0 = 0 from rfl, sub_zero] at h2
    rw [h2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hB₂ ?_)
    rw [norm_neg, hneg_norm]
    exact hA₂
  neg_mem' := by
    intro A ⟨hA₁, hA₂⟩
    have hnegA : -A ∈ placeNativeFormalDisc v T := (placeNativeFormalDisc v T).neg_mem hA₁
    refine ⟨hnegA, ?_⟩
    let τ : L →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
    have hiso := (nativeFormalDisc_add_isometry_of_algClosed τ.toRingHom (v.norm_algHom τ) T).2.2
    have h1 := hiso (-A) A 0 hnegA hA₁ (placeNativeFormalDisc v T).zero_mem
    rw [neg_add_cancel, add_zero, show nativeZ T 0 = 0 from rfl, zero_sub, sub_zero,
      norm_neg] at h1
    rwa [h1]

theorem mem_formalSubDisc_iff (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O]
    (N : ℕ) (P : T.toAffine.Point) :
    P ∈ formalSubDisc v T N ↔
      P ∈ placeNativeFormalDisc v T ∧ ‖nativeZ T P‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ)) :=
  Iff.rfl

/-- At `N = 0` (depth `1`), `formalSubDisc v T 0` is identically `placeNativeFormalDisc v T`. -/
theorem formalSubDisc_zero (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O] :
    formalSubDisc v T 0 = placeNativeFormalDisc v T := by
  ext P
  rw [mem_formalSubDisc_iff]
  simp only [Nat.zero_add, Nat.cast_one, and_iff_left_iff_imp]
  intro hP
  exact (pplace_norm_lt_one_iff_le_inv_step v (nativeZ T P)).mp (formalParameter_small T hP)

theorem formalSubDisc_antitone (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O]
    {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    formalSubDisc v T N₂ ≤ formalSubDisc v T N₁ := by
  intro P ⟨hP₁, hP₂⟩
  refine ⟨hP₁, hP₂.trans ?_⟩
  exact (zpow_le_zpow_iff_right₀ v.val.one_lt_step).mpr (by omega)

theorem formalSubDisc_le_placeNativeFormalDisc (T : WeierstrassCurve L)
    [T.IsElliptic] [T.IsIntegral O] (N : ℕ) :
    formalSubDisc v T N ≤ placeNativeFormalDisc v T := by
  rw [← formalSubDisc_zero v T]
  exact formalSubDisc_antitone v T (Nat.zero_le N)

/-- In `finitePlacePointMetric v T`, `formalSubDisc v T N` is the open metric ball of radius
`v.val.step ^ (-(N : ℤ))` around `0`. -/
theorem formalSubDisc_eq_ball (T : WeierstrassCurve L) [T.IsElliptic] [T.IsMinimal O] (N : ℕ) :
    letI : MetricSpace T.toAffine.Point := finitePlacePointMetric v T
    (formalSubDisc v T N : Set T.toAffine.Point) =
      Metric.ball (0 : T.toAffine.Point) (v.val.step ^ (-(N : ℤ))) := by
  let _ : MetricSpace T.toAffine.Point := finitePlacePointMetric v T
  ext P
  rw [SetLike.mem_coe, mem_formalSubDisc_iff, Metric.mem_ball]
  change (P ∈ placeNativeFormalDisc v T ∧
      ‖nativeZ T P‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ))) ↔
    finitePlacePointDist v T P 0 < v.val.step ^ (-(N : ℤ))
  unfold finitePlacePointDist
  rw [sub_zero]
  have hrad_le_one : v.val.step ^ (-(N : ℤ)) ≤ 1 := by
    rw [← zpow_zero v.val.step, zpow_le_zpow_iff_right₀ v.val.one_lt_step]
    omega
  by_cases hP : P ∈ placeNativeFormalDisc v T
  · rw [ite_eq_left hP]
    simp only [hP, true_and]
    have hstep := norm_le_step_neg_iff_lt_prev v (nativeZ T P) ((N + 1 : ℕ) : ℤ)
    have hexp : -(((N + 1 : ℕ) : ℤ) - 1) = -(N : ℤ) := by push_cast; ring
    rwa [hexp] at hstep
  · rw [ite_eq_right hP]
    simp only [hP, false_and, false_iff, not_lt]
    exact hrad_le_one

/-- Every `formalSubDisc v T N` is Borel measurable in `nativePointAmbientBorel T`. -/
theorem measurableSet_formalSubDisc (T : WeierstrassCurve L) [T.IsElliptic] [T.IsMinimal O]
    (N : ℕ) :
    @MeasurableSet T.toAffine.Point (nativePointAmbientBorel T)
      (formalSubDisc v T N : Set T.toAffine.Point) := by
  rw [← finitePlacePointMetric_borel_eq_ambient v T]
  let _ : MetricSpace T.toAffine.Point := finitePlacePointMetric v T
  let _ : MeasurableSpace T.toAffine.Point := borel T.toAffine.Point
  let _ : BorelSpace T.toAffine.Point := ⟨rfl⟩
  rw [formalSubDisc_eq_ball v T N]
  exact Metric.isOpen_ball.measurableSet

/-- Successive formal-parameter linear reduction map
`formalSubDisc v T N →+ ResidueField O`, `A ↦ residue O (nativeZ T A / π ^ (N + 1))`. -/
def formalSubDiscStepHom (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O] (N : ℕ) :
    formalSubDisc v T N →+ ResidueField O := by
  let π : O := integerUniformizer v.val
  have hπ_norm : ‖((π : L) ^ (N + 1))‖ = v.val.step ^ (-((N + 1 : ℕ) : ℤ)) :=
    norm_integerUniformizer_pow v.val (N + 1)
  have hπ_ne : ((π : L) ^ (N + 1)) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hπ_norm]
    exact (zpow_pos v.val.step_pos _).ne'
  have hint : ∀ A : formalSubDisc v T N, ‖nativeZ T A.1 / ((π : L) ^ (N + 1))‖ ≤ 1 := by
    intro A
    rw [norm_div, hπ_norm]
    exact (div_le_one (zpow_pos v.val.step_pos _)).mpr A.2.2
  refine
    { toFun := fun A ↦ residue O ⟨nativeZ T A.1 / ((π : L) ^ (N + 1)), mem_integers.mpr (hint A)⟩
      map_zero' := by
        have h0 : (⟨nativeZ T (0 : formalSubDisc v T N).1 / ((π : L) ^ (N + 1)),
            mem_integers.mpr (hint 0)⟩ : O) = 0 := by
          ext; change (0 : L) / _ = 0; simp
        rw [h0, map_zero]
      map_add' := fun A B ↦ ?_ }
  rw [← map_add]
  apply residue_eq_iff_norm.mpr
  change ‖nativeZ T (A.1 + B.1) / ((π : L) ^ (N + 1)) -
      (nativeZ T A.1 / ((π : L) ^ (N + 1)) + nativeZ T B.1 / ((π : L) ^ (N + 1)))‖ < 1
  rw [← add_div, ← sub_div, norm_div, hπ_norm,
    div_lt_one (zpow_pos v.val.step_pos _)]
  let τ : L →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
  have happrox := nativeFormalDisc_add_approx_of_algClosed τ.toRingHom (v.norm_algHom τ) T
    A.2.1 B.2.1
  have hmax : max ‖nativeZ T A.1‖ ‖nativeZ T B.1‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ)) :=
    max_le A.2.2 B.2.2
  have hsq : max ‖nativeZ T A.1‖ ‖nativeZ T B.1‖ ^ 2 ≤
      v.val.step ^ (-(2 * ((N + 1 : ℕ) : ℤ))) := by
    calc max ‖nativeZ T A.1‖ ‖nativeZ T B.1‖ ^ 2
        ≤ (v.val.step ^ (-((N + 1 : ℕ) : ℤ))) ^ 2 :=
          pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hmax 2
      _ = v.val.step ^ (-(2 * ((N + 1 : ℕ) : ℤ))) := by
          rw [← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; ring
  refine (happrox.trans hsq).trans_lt ?_
  rw [zpow_lt_zpow_iff_right₀ v.val.one_lt_step]
  omega

theorem ker_formalSubDiscStepHom (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O]
    (N : ℕ) :
    (formalSubDiscStepHom v T N).ker =
      (formalSubDisc v T (N + 1)).addSubgroupOf (formalSubDisc v T N) := by
  let π : O := integerUniformizer v.val
  have hπ_norm : ‖((π : L) ^ (N + 1))‖ = v.val.step ^ (-((N + 1 : ℕ) : ℤ)) :=
    norm_integerUniformizer_pow v.val (N + 1)
  have hπ_pos : 0 < v.val.step ^ (-((N + 1 : ℕ) : ℤ)) := zpow_pos v.val.step_pos _
  ext A
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  unfold formalSubDiscStepHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [residue_eq_zero_iff_norm, mem_formalSubDisc_iff]
  change ‖nativeZ T A.1 / ((π : L) ^ (N + 1))‖ < 1 ↔ _
  rw [pplace_norm_lt_one_iff_le_inv_step v, norm_div, hπ_norm, div_le_iff₀ hπ_pos,
    ← zpow_add₀ v.val.step_pos.ne']
  have hexp : (-1 : ℤ) + -((N + 1 : ℕ) : ℤ) = -((N + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp]
  exact ⟨fun h ↦ ⟨A.2.1, h⟩, fun h ↦ h.2⟩

theorem formalSubDiscStepHom_surjective (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O]
    (N : ℕ) :
    Function.Surjective (formalSubDiscStepHom v T N) := by
  let π : O := integerUniformizer v.val
  have hπ_norm : ‖((π : L) ^ (N + 1))‖ = v.val.step ^ (-((N + 1 : ℕ) : ℤ)) :=
    norm_integerUniformizer_pow v.val (N + 1)
  have hπ_ne : ((π : L) ^ (N + 1)) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hπ_norm]; exact (zpow_pos v.val.step_pos _).ne'
  intro r
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective (R := O) r
  let t : O := u * π ^ (N + 1)
  have ht_norm : ‖(t : L)‖ ≤ v.val.step ^ (-((N + 1 : ℕ) : ℤ)) := by
    change ‖(u : L) * ((π : L) ^ (N + 1))‖ ≤ _
    rw [norm_mul, hπ_norm]
    exact mul_le_of_le_one_left (zpow_nonneg v.val.step_pos.le _) (mem_integers.mp u.property)
  have ht_lt_one : ‖(t : L)‖ < 1 := by
    refine ht_norm.trans_lt ?_
    rw [← zpow_zero v.val.step, zpow_lt_zpow_iff_right₀ v.val.one_lt_step]
    omega
  have ht_max : t ∈ maximalIdeal O :=
    (IsLocalRing.residue_eq_zero_iff t).mp ((residue_eq_zero_iff_norm (x := t)).mpr ht_lt_one)
  obtain ⟨P, ⟨hP_inf, hP_z⟩, _⟩ := nativeSpecializationKernel_parameter T t ht_max
  have hP_sub : P ∈ formalSubDisc v T N := by
    refine ⟨hP_inf, ?_⟩
    rwa [hP_z]
  refine ⟨⟨P, hP_sub⟩, ?_⟩
  unfold formalSubDiscStepHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1
  ext
  change nativeZ T P / ((π : L) ^ (N + 1)) = (u : L)
  rw [hP_z]
  change ((u : L) * ((π : L) ^ (N + 1))) / ((π : L) ^ (N + 1)) = (u : L)
  exact mul_div_cancel_right₀ (u : L) hπ_ne

/-- Single-step relative index `[formalSubDisc v T N : formalSubDisc v T (N + 1)] = q`. -/
theorem formalSubDisc_relIndex_succ (T : WeierstrassCurve L) [T.IsElliptic] [T.IsIntegral O]
    (N : ℕ) :
    (formalSubDisc v T (N + 1)).relIndex (formalSubDisc v T N) = q := by
  unfold AddSubgroup.relIndex AddSubgroup.index
  rw [← ker_formalSubDiscStepHom v T N]
  exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (formalSubDiscStepHom v T N)
      (formalSubDiscStepHom_surjective v T N)).toEquiv

/-- Relative index `[placeNativeFormalDisc v T : formalSubDisc v T N] = q ^ N` for all `N : ℕ`. -/
theorem formalSubDisc_relIndex_placeNativeFormalDisc (T : WeierstrassCurve L)
    [T.IsElliptic] [T.IsIntegral O] (N : ℕ) :
    (formalSubDisc v T N).relIndex (placeNativeFormalDisc v T) = q ^ N := by
  induction N with
  | zero =>
    rw [formalSubDisc_zero, AddSubgroup.relIndex_self, pow_zero]
  | succ N ih =>
    have h1 : formalSubDisc v T (N + 1) ≤ formalSubDisc v T N :=
      formalSubDisc_antitone v T (Nat.le_succ N)
    have h2 : formalSubDisc v T N ≤ placeNativeFormalDisc v T :=
      formalSubDisc_le_placeNativeFormalDisc v T N
    have hmul := AddSubgroup.relIndex_mul_relIndex (formalSubDisc v T (N + 1))
      (formalSubDisc v T N) (placeNativeFormalDisc v T) h1 h2
    rw [formalSubDisc_relIndex_succ v T N, ih, ← pow_succ'] at hmul
    exact hmul.symm

/-- Every `formalSubDisc v T N` has finite index `(placeNativeFormalDisc v T).index * q ^ N > 0`
in `T.toAffine.Point`. -/
theorem formalSubDisc_index (T : WeierstrassCurve L) [T.IsElliptic] [T.IsMinimal O] (N : ℕ) :
    (formalSubDisc v T N).index = (placeNativeFormalDisc v T).index * q ^ N ∧
      0 < (formalSubDisc v T N).index := by
  have _ : Finite (T.toAffine.Point ⧸ placeNativeFormalDisc v T) :=
    nativeInftyCoset_finiteQuotient T (placeNativeFormalDisc v T) fun _ h ↦ h
  let _ : (placeNativeFormalDisc v T).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have h1_pos : 0 < (placeNativeFormalDisc v T).index :=
    Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := placeNativeFormalDisc v T))
  have hle : formalSubDisc v T N ≤ placeNativeFormalDisc v T :=
    formalSubDisc_le_placeNativeFormalDisc v T N
  have hidx := (AddSubgroup.relIndex_mul_index hle).symm
  rw [formalSubDisc_relIndex_placeNativeFormalDisc v T N, mul_comm] at hidx
  have hq_pos : 0 < q := Nat.card_pos
  exact ⟨hidx, hidx ▸ Nat.mul_pos h1_pos (pow_pos hq_pos N)⟩

/-- **Exact `minimalFiniteGauge` Volume of `formalSubDisc v T N`**:
for every `O`-minimal elliptic curve `T` over `L = v.place.Completion` and every `N : ℕ`,
`minimalFiniteGauge v T (formalSubDisc v T N) = ((q : ℝ≥0∞) ^ (N + 1))⁻¹`. -/
theorem minimalFiniteGauge_formalSubDisc (T : WeierstrassCurve L)
    [T.IsElliptic] [T.IsMinimal O] (N : ℕ) :
    minimalFiniteGauge v T (formalSubDisc v T N : Set T.toAffine.Point) =
      ((q : ℝ≥0∞) ^ (N + 1))⁻¹ := by
  let _ : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let _ : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let _ : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  let _ : IsTopologicalAddGroup T.toAffine.Point := by
    change @IsTopologicalAddGroup T.toAffine.Point (nativePointAffineCompactificationTopology T) _
    rw [← finitePlacePointTopology_eq_affineCompactification v T]
    exact finitePlacePointMetric_topologicalGroup v T
  obtain ⟨hHaar, _, hDiskMeas, hDiskMass, _⟩ := minimalFiniteGauge_spec v T
  let _ : (minimalFiniteGauge v T).IsAddHaarMeasure := hHaar
  obtain ⟨hidx_eq, hidx_pos⟩ := formalSubDisc_index v T N
  have _ : (formalSubDisc v T N).FiniteIndex := ⟨hidx_pos.ne'⟩
  have _ : Finite (T.toAffine.Point ⧸ placeNativeFormalDisc v T) :=
    nativeInftyCoset_finiteQuotient T (placeNativeFormalDisc v T) fun _ h ↦ h
  let _ : (placeNativeFormalDisc v T).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have h1_pos : 0 < (placeNativeFormalDisc v T).index :=
    Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := placeNativeFormalDisc v T))
  have hN_meas : MeasurableSet (formalSubDisc v T N : Set T.toAffine.Point) :=
    measurableSet_formalSubDisc v T N
  have hmulN := (formalSubDisc v T N).index_mul_measure hN_meas (minimalFiniteGauge v T)
  have hmul1 := (placeNativeFormalDisc v T).index_mul_measure hDiskMeas (minimalFiniteGauge v T)
  have hq_pos : 0 < q := Nat.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hDiskMass' :
      minimalFiniteGauge v T (placeNativeFormalDisc v T : Set T.toAffine.Point) =
        (q : ℝ≥0∞)⁻¹ := by
    rw [hDiskMass, ENNReal.ofReal_inv_of_pos hq_real_pos, ENNReal.ofReal_natCast]
  rw [hDiskMass'] at hmul1
  rw [← hmul1, hidx_eq, Nat.cast_mul, Nat.cast_pow, mul_assoc] at hmulN
  have hc1_ne0 : ((placeNativeFormalDisc v T).index : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast h1_pos.ne'
  have hc1_top : ((placeNativeFormalDisc v T).index : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  have hstep := (ENNReal.mul_right_inj hc1_ne0 hc1_top).mp hmulN
  have hqN_ne0 : (q : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N (by exact_mod_cast hq_pos.ne')
  have hqN_top : (q : ℝ≥0∞) ^ N ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc minimalFiniteGauge v T (formalSubDisc v T N : Set T.toAffine.Point)
      = ((q : ℝ≥0∞) ^ N)⁻¹ *
          ((q : ℝ≥0∞) ^ N *
            minimalFiniteGauge v T (formalSubDisc v T N : Set T.toAffine.Point)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hqN_ne0 hqN_top, one_mul]
    _ = ((q : ℝ≥0∞) ^ N)⁻¹ * (q : ℝ≥0∞)⁻¹ := by rw [hstep]
    _ = ((q : ℝ≥0∞) ^ (N + 1))⁻¹ := by
          rw [pow_succ, ENNReal.mul_inv (Or.inl hqN_ne0) (Or.inl hqN_top)]

end FormalSubDiscMeasureScaling

/-! ## 2. Unconditional Finite-Place `p`-Adic Haar–Kummer & All-Place Local Tate Index Duality -/

section FinitePlaceTwoIsogenyHaarKummer

/-- Large-abscissa neighborhood `{0} ∪ {Point.some x y h | R ≤ ‖x‖}` near the point at infinity on
any Weierstrass curve over a normed field. -/
def largeXSet {K : Type*} [NormedField K] (W : WeierstrassCurve K) (R : ℝ) :
    Set W.toAffine.Point :=
  {P : W.toAffine.Point |
    match P with
    | .zero => True
    | .some x _ _ => R ≤ ‖x‖}

@[simp]
theorem zero_mem_largeXSet {K : Type*} [NormedField K] (W : WeierstrassCurve K) (R : ℝ) :
    (0 : W.toAffine.Point) ∈ largeXSet W R :=
  trivial

@[simp]
theorem some_mem_largeXSet_iff {K : Type*} [NormedField K] (W : WeierstrassCurve K) (R : ℝ)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    Point.some x y h ∈ largeXSet W R ↔ R ≤ ‖x‖ :=
  Iff.rfl

/-- On an `O`-integral elliptic curve `T` over an ultrametric field `K`, every nonzero point
`Point.some x' y' h'` in the identity specialization disc satisfies `0 < ‖nativeZ T P‖` and
`‖x'‖ = (‖nativeZ T P‖ ^ 2)⁻¹`. -/
theorem norm_x_eq_inv_sq_nativeZ_of_specializesInfinity
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (T : WeierstrassCurve K) [T.IsElliptic] [T.IsIntegral (integers K)]
    {x' y' : K} (h' : T.toAffine.Nonsingular x' y')
    (hspec : nativeProjectiveSpecializesInfinity T (Point.some x' y' h')) :
    0 < ‖nativeZ T (Point.some x' y' h')‖ ∧
      ‖x'‖ = (‖nativeZ T (Point.some x' y' h')‖ ^ 2)⁻¹ := by
  have hRed : nativeReducesInfinity T (Point.some x' y' h') :=
    (nativeProjectiveSpecializesInfinity_iff T _).mp hspec
  have hy_gt : 1 < ‖y'‖ := (reduces_infinity_affine_iff.mp hRed).1
  have hy_pos : 0 < ‖y'‖ := zero_lt_one.trans hy_gt
  have hy_ne : y' ≠ 0 := norm_pos_iff.mp hy_pos
  have hw_eq : ‖nativeW T (Point.some x' y' h')‖ =
      ‖nativeZ T (Point.some x' y' h')‖ ^ 3 :=
    nativeW_norm_of_reducesInfinity T (normIntegral_of_isIntegral T) hRed
  have hw_val : ‖nativeW T (Point.some x' y' h')‖ = ‖y'‖⁻¹ := by
    change ‖-(y'⁻¹)‖ = ‖y'‖⁻¹
    rw [norm_neg, norm_inv]
  have hy_inv : ‖y'‖⁻¹ = ‖nativeZ T (Point.some x' y' h')‖ ^ 3 := hw_val ▸ hw_eq
  have hz_pos : 0 < ‖nativeZ T (Point.some x' y' h')‖ := by
    by_contra hnot
    have hz0 : ‖nativeZ T (Point.some x' y' h')‖ = 0 :=
      le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    rw [hz0] at hy_inv
    norm_num at hy_inv
    exact hy_ne hy_inv
  have hz_val : ‖nativeZ T (Point.some x' y' h')‖ = ‖x'‖ / ‖y'‖ := by
    change ‖-(x' / y')‖ = ‖x'‖ / ‖y'‖
    rw [norm_neg, norm_div]
  refine ⟨hz_pos, ?_⟩
  have hy_eq : ‖y'‖ = (‖nativeZ T (Point.some x' y' h')‖ ^ 3)⁻¹ := by
    rw [← hy_inv, inv_inv]
  calc ‖x'‖ = ‖nativeZ T (Point.some x' y' h')‖ * ‖y'‖ := by
          rw [hz_val, div_mul_cancel₀ _ hy_pos.ne']
    _ = ‖nativeZ T (Point.some x' y' h')‖ *
          (‖nativeZ T (Point.some x' y' h')‖ ^ 3)⁻¹ := by rw [hy_eq]
    _ = (‖nativeZ T (Point.some x' y' h')‖ ^ 2)⁻¹ := by
          have hzne : ‖nativeZ T (Point.some x' y' h')‖ ≠ 0 := hz_pos.ne'
          field_simp [hzne]

/-- Exact transport between `formalSubDisc v T N` (`T = C.val • V`, `‖C.val.u‖ = step ^ k`,
`((N + 1 : ℕ) : ℤ) = M - k`) and `largeXSet V (step ^ (2 * M))` whenever
`‖C.val.r‖ < step ^ (2 * M)`. -/
theorem image_formalSubDisc_eq_largeXSet
    {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W)
    {k M : ℤ} {N : ℕ}
    (hu : ‖(C.val.u : v.place.Completion)‖ = v.val.step ^ k)
    (hN : ((N + 1 : ℕ) : ℤ) = M - k)
    (hr : ‖C.val.r‖ < v.val.step ^ (2 * M)) :
    let L := v.place.Completion
    let V := W.baseChange L
    let T := C.val • V
    letI : T.IsMinimal (integers L) := C.property
    (variableChangePointEquiv C.val V : T.toAffine.Point → V.toAffine.Point) ''
      (formalSubDisc v T N : Set T.toAffine.Point) =
      largeXSet V (v.val.step ^ (2 * M)) := by
  let L := v.place.Completion
  let O := integers L
  let V := W.baseChange L
  let T := C.val • V
  let _ : T.IsMinimal O := C.property
  let e := variableChangePointEquiv C.val V
  have hstep_pos : 0 < v.val.step := v.val.step_pos
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, mem_formalSubDisc_iff] at hQ
    rcases Q with _ | ⟨x', y', h'⟩
    · change e 0 ∈ largeXSet V (v.val.step ^ (2 * M))
      rw [map_zero]
      exact trivial
    · obtain ⟨hz_pos, hx'_eq⟩ := norm_x_eq_inv_sq_nativeZ_of_specializesInfinity T h' hQ.1
      have hz_le : ‖nativeZ T (Point.some x' y' h')‖ ≤ v.val.step ^ (-(M - k)) := by
        simpa only [hN] using hQ.2
      have hz_sq_le : ‖nativeZ T (Point.some x' y' h')‖ ^ 2 ≤
          v.val.step ^ (-(2 * (M - k))) := by
        calc ‖nativeZ T (Point.some x' y' h')‖ ^ 2
            ≤ (v.val.step ^ (-(M - k))) ^ 2 := pow_le_pow_left₀ hz_pos.le hz_le 2
          _ = v.val.step ^ (-(2 * (M - k))) := by
              rw [← zpow_natCast, ← zpow_mul]
              congr 1; push_cast; ring
      have hx'_ge : v.val.step ^ (2 * (M - k)) ≤ ‖x'‖ := by
        rw [hx'_eq]
        exact (le_inv_comm₀ (zpow_pos hstep_pos (2 * (M - k))) (sq_pos_of_pos hz_pos)).mpr
          (hz_sq_le.trans_eq (zpow_neg v.val.step (2 * (M - k))))
      have hu2x' : v.val.step ^ (2 * M) ≤ ‖(C.val.u : L) ^ 2 * x'‖ := by
        rw [norm_mul, norm_pow, hu, ← zpow_natCast, ← zpow_mul]
        calc v.val.step ^ (2 * M)
            = v.val.step ^ (k * (2 : ℕ)) * v.val.step ^ (2 * (M - k)) := by
                rw [← zpow_add₀ hstep_pos.ne']
                congr 1; push_cast; ring
          _ ≤ v.val.step ^ (k * (2 : ℕ)) * ‖x'‖ :=
                mul_le_mul_of_nonneg_left hx'_ge (zpow_nonneg hstep_pos.le _)
      change Point.some (variableChangeX C.val x') (variableChangeY C.val x' y') _ ∈
        largeXSet V (v.val.step ^ (2 * M))
      rw [some_mem_largeXSet_iff]
      unfold variableChangeX
      have hr_lt : ‖C.val.r‖ < ‖(C.val.u : L) ^ 2 * x'‖ := lt_of_lt_of_le hr hu2x'
      have hnorm_add : ‖(C.val.u : L) ^ 2 * x' + C.val.r‖ = ‖(C.val.u : L) ^ 2 * x'‖ := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hr_lt.ne', max_eq_left hr_lt.le]
      rwa [hnorm_add]
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, (formalSubDisc v T N).zero_mem, map_zero e⟩
    · rw [some_mem_largeXSet_iff] at hP
      refine ⟨e.symm (Point.some x y h), ?_, e.apply_symm_apply _⟩
      rw [SetLike.mem_coe, mem_formalSubDisc_iff]
      let x' := variableChangeXInv C.val x
      let y' := variableChangeYInv C.val x y
      have hsymm_eq : ∃ h' : T.toAffine.Nonsingular x' y',
          e.symm (Point.some x y h) = Point.some x' y' h' := ⟨_, rfl⟩
      obtain ⟨h', hsymm⟩ := hsymm_eq
      rw [hsymm]
      have hr_lt : ‖C.val.r‖ < ‖x‖ := lt_of_lt_of_le hr hP
      have hsub_norm : ‖x - C.val.r‖ = ‖x‖ := by
        rw [sub_eq_add_neg,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hr_lt.ne'),
          max_eq_left (by rw [norm_neg]; exact hr_lt.le)]
      have hx'_ge : v.val.step ^ (2 * (M - k)) ≤ ‖x'‖ := by
        dsimp [x', variableChangeXInv]
        rw [norm_mul, norm_pow, norm_inv, hu, hsub_norm, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
        calc v.val.step ^ (2 * (M - k))
            = v.val.step ^ (-k * (2 : ℕ)) * v.val.step ^ (2 * M) := by
                rw [← zpow_add₀ hstep_pos.ne']
                congr 1; push_cast; ring
          _ ≤ v.val.step ^ (-k * (2 : ℕ)) * ‖x‖ :=
                mul_le_mul_of_nonneg_left hP (zpow_nonneg hstep_pos.le _)
      have hx'_gt_one : 1 < ‖x'‖ := by
        refine lt_of_lt_of_le ?_ hx'_ge
        rw [← zpow_zero v.val.step, zpow_lt_zpow_iff_right₀ v.val.one_lt_step]
        omega
      have hspec : nativeProjectiveSpecializesInfinity T (Point.some x' y' h') := by
        rcases nativeAffine_nonintegral_to_infinity T (normIntegral_of_isIntegral T) h' with
          ⟨hx'_le, _⟩ | hInf
        · linarith
        · exact hInf
      refine ⟨hspec, ?_⟩
      obtain ⟨hz_pos, hx'_eq⟩ := norm_x_eq_inv_sq_nativeZ_of_specializesInfinity T h' hspec
      rw [hx'_eq] at hx'_ge
      have hstep_pow_pos : 0 < v.val.step ^ (2 * (M - k)) := zpow_pos hstep_pos _
      have hz_sq_le : ‖nativeZ T (Point.some x' y' h')‖ ^ 2 ≤
          (v.val.step ^ (-(M - k))) ^ 2 := by
        have h1 : ‖nativeZ T (Point.some x' y' h')‖ ^ 2 ≤ (v.val.step ^ (2 * (M - k)))⁻¹ :=
          (le_inv_comm₀ (sq_pos_of_pos hz_pos) hstep_pow_pos).mpr hx'_ge
        refine h1.trans_eq ?_
        rw [← zpow_neg v.val.step (2 * (M - k)), ← zpow_natCast, ← zpow_mul]
        congr 1; push_cast; ring
      have hz_le : ‖nativeZ T (Point.some x' y' h')‖ ≤ v.val.step ^ (-(M - k)) := by
        nlinarith [zpow_pos hstep_pos (-(M - k))]
      simpa only [hN] using hz_le

/-- Well-defined finite-place local Euler mass `ℰ_z(W) = P_z(q_z⁻¹) > 0` on
`L = (Place.fin z).Completion`, independent of local minimalizing variable changes. -/
def finitePlaceEulerMass {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (z : FinPlace F) : ℝ :=
  let L := (Place.fin z).Completion
  let O := integers L
  let q := Nat.card (ResidueField O)
  (((W.baseChange L).localPolynomial O).eval₂ (Int.castRingHom ℚ) ((q : ℚ)⁻¹) : ℚ)

theorem finiteEulerMass_toReal_eq_finitePlaceEulerMass
    {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    let L := v.place.Completion
    let T := C.val • W.baseChange L
    (finiteEulerMass v T).toReal = finitePlaceEulerMass W v.val ∧
      0 < finitePlaceEulerMass W v.val := by
  let L := v.place.Completion
  let O := integers L
  let V := W.baseChange L
  let T := C.val • V
  let _ : T.IsMinimal O := C.property
  have hpoly : T.localPolynomial O = V.localPolynomial O :=
    dvr_localPolynomial_variableChange O V V.Δ'.ne_zero C.val
  have hE_pos_fin := finiteEulerMass_pos_finite v T
  have htoReal_pos : 0 < (finiteEulerMass v T).toReal :=
    ENNReal.toReal_pos hE_pos_fin.1.ne' hE_pos_fin.2.ne
  let r : ℝ := (((V.localPolynomial O).eval₂ (Int.castRingHom ℚ)
    ((Nat.card (ResidueField O) : ℚ)⁻¹) : ℚ) : ℝ)
  have hE_eq : finiteEulerMass v T = ENNReal.ofReal r := by
    unfold finiteEulerMass
    rw [hpoly]
  have hr_pos : 0 < r := by
    by_contra hnot
    have h0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hnot)
    rw [hE_eq, h0, ENNReal.toReal_zero] at htoReal_pos
    exact lt_irrefl 0 htoReal_pos
  have hval : (finiteEulerMass v T).toReal = r := by
    rw [hE_eq, ENNReal.toReal_ofReal hr_pos.le]
  exact ⟨hval, hr_pos⟩

/-- **Exact Euler–Volume–Index Identity on Pushed-Forward Formal Sub-Discs**:
For any elliptic curve `W / F`, finite place `v : PPlace F p`, minimalizing change `C`, and
`‖C.val.u‖ = step ^ k` with `((N + 1 : ℕ) : ℤ) = M - k`, pushing `formalSubDisc v T N` forward to
`H_V ≤ (W.baseChange L).toAffine.Point` eliminates `k` completely:
`finitePlaceEulerMass W v.val * (finiteLocalGauge v W C Set.univ).toReal =
  (H_V.index : ℝ) * (q : ℝ) ^ (-M)`. -/
theorem eulerMass_mul_finiteLocalGauge_eq_index_mul_q_zpow
    {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W)
    {k M : ℤ} {N : ℕ}
    (hu : ‖(C.val.u : v.place.Completion)‖ = v.val.step ^ k)
    (hN : ((N + 1 : ℕ) : ℤ) = M - k) :
    let L := v.place.Completion
    let O := integers L
    let q := Nat.card (ResidueField O)
    let V := W.baseChange L
    let T := C.val • V
    letI : T.IsMinimal O := C.property
    let H_V := (formalSubDisc v T N).map (variableChangePointEquiv C.val V).toAddMonoidHom
    finitePlaceEulerMass W v.val * (finiteLocalGauge v W C Set.univ).toReal =
      (H_V.index : ℝ) * (q : ℝ) ^ (-M) := by
  let L := v.place.Completion
  let O := integers L
  let q := Nat.card (ResidueField O)
  let V := W.baseChange L
  let T := C.val • V
  let _ : T.IsMinimal O := C.property
  let e := variableChangePointEquiv C.val V
  let H_T := formalSubDisc v T N
  let H_V := H_T.map e.toAddMonoidHom
  have hidx_map : H_V.index = H_T.index := H_T.index_map_equiv e
  let _ : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let _ : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let _ : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  let _ : IsTopologicalAddGroup T.toAffine.Point := by
    change @IsTopologicalAddGroup T.toAffine.Point (nativePointAffineCompactificationTopology T) _
    rw [← finitePlacePointTopology_eq_affineCompactification v T]
    exact finitePlacePointMetric_topologicalGroup v T
  obtain ⟨hHaar, _, _, _, hMinUniv⟩ := minimalFiniteGauge_spec v T
  let _ : (minimalFiniteGauge v T).IsAddHaarMeasure := hHaar
  have _ : H_T.FiniteIndex := ⟨(formalSubDisc_index v T N).2.ne'⟩
  have hmulN := H_T.index_mul_measure (measurableSet_formalSubDisc v T N) (minimalFiniteGauge v T)
  rw [minimalFiniteGauge_formalSubDisc v T N, hMinUniv] at hmulN
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < q)
  have htoR_min := congrArg ENNReal.toReal hmulN
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast] at htoR_min
  obtain ⟨hE_eq, _⟩ := finiteEulerMass_toReal_eq_finitePlaceEulerMass v W C
  rw [hE_eq] at htoR_min
  have hgauge_univ := congrArg ENNReal.toReal (finiteLocalGauge_univ v W C)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hgauge_univ
  have hscale_toReal : (finiteDifferentialScale v C.val).toReal = (q : ℝ) ^ (-k) := by
    unfold finiteDifferentialScale
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (norm_nonneg (C.val.u : L)), hu,
      ← zpow_natCast, ← zpow_mul, mul_comm k (v.place.deg : ℤ),
      zpow_mul, zpow_natCast, ← card_residueField_eq_step_pow_deg v, ← zpow_neg]
  rw [hscale_toReal] at hgauge_univ
  have hpow_N : ((q : ℝ) ^ (N + 1))⁻¹ = (q : ℝ) ^ (-(M - k)) := by
    rw [← zpow_natCast, ← zpow_neg, hN]
  rw [hpow_N] at htoR_min
  calc finitePlaceEulerMass W v.val * (finiteLocalGauge v W C Set.univ).toReal
      = (((placeNativeSmoothReductionSubgroup v T).index : ℝ) *
          finitePlaceEulerMass W v.val) * (q : ℝ) ^ (-k) := by
          rw [hgauge_univ]; ring
    _ = ((H_T.index : ℝ) * (q : ℝ) ^ (-(M - k))) * (q : ℝ) ^ (-k) := by
          rw [← htoR_min]
    _ = (H_V.index : ℝ) * ((q : ℝ) ^ (-(M - k)) * (q : ℝ) ^ (-k)) := by
          rw [hidx_map]; ring
    _ = (H_V.index : ℝ) * (q : ℝ) ^ (-M) := by
          rw [← zpow_add₀ hq_pos.ne']
          congr 2; ring

/-- **Characteristic-Free Ultrametric `2`-Isogeny Bijection on Large-Abscissa Neighborhoods**:
Over *any* complete ultrametric field `K` of characteristic `≠ 2` (including ramified `2`-adic
completions `K / ℚ₂`), for every threshold `R > max 1 (max ‖a‖ (8 * ‖b‖))`:
1. `twoIsogenyHom h2 hb hdisc` maps `largeXSet (twoIsogenyCurve K a b) R` **onto**
   `largeXSet (twoIsogenyCodomain K a b) R`, and
2. `largeXSet (twoIsogenyCurve K a b) R ∩ (twoIsogenyHom h2 hb hdisc).ker = {0}`. -/
theorem twoIsogenyHom_image_largeXSet_eq
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {R : ℝ} (hR : max 1 (max ‖a‖ (8 * ‖b‖)) < R) :
    (twoIsogenyHom h2 hb hdisc : _ → _) '' largeXSet (twoIsogenyCurve K a b) R =
        largeXSet (twoIsogenyCodomain K a b) R ∧
      ∀ P ∈ largeXSet (twoIsogenyCurve K a b) R,
        P ∈ (twoIsogenyHom h2 hb hdisc).ker → P = 0 := by
  have hR_gt_1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hR_gt_a : ‖a‖ < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right 1 _)) hR
  have hR_gt_8b : 8 * ‖b‖ < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right 1 _)) hR
  have hR_gt_b : ‖b‖ < R := by linarith [norm_nonneg b]
  let φ := twoIsogenyHom h2 hb hdisc
  have hker_disj : ∀ P ∈ largeXSet (twoIsogenyCurve K a b) R, P ∈ φ.ker → P = 0 := by
    intro P hP hker
    rw [mem_ker_twoIsogenyHom_iff h2 hb hdisc] at hker
    rcases hker with rfl | rfl
    · rfl
    · exfalso
      dsimp [twoIsogenyOrigin] at hP
      rw [some_mem_largeXSet_iff, norm_zero] at hP
      linarith
  refine ⟨?_, hker_disj⟩
  ext Q
  constructor
  · rintro ⟨P, hP, rfl⟩
    rcases P with _ | ⟨x, y, hns⟩
    · change φ 0 ∈ largeXSet _ R
      rw [map_zero]; exact trivial
    · rw [some_mem_largeXSet_iff] at hP
      have hx_gt_1 : 1 < ‖x‖ := lt_of_lt_of_le hR_gt_1 hP
      have hx_ne : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx_gt_1)
      change twoIsogenyFun h2 hb hdisc (Point.some x y hns) ∈ largeXSet _ R
      rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx_ne, some_mem_largeXSet_iff]
      unfold twoIsogenyX
      have ha_lt_x : ‖a‖ < ‖x‖ := lt_of_lt_of_le hR_gt_a hP
      have hbx_lt_x : ‖b / x‖ < ‖x‖ := by
        rw [norm_div]
        have hb_lt_x : ‖b‖ < ‖x‖ := lt_of_lt_of_le hR_gt_b hP
        calc ‖b‖ / ‖x‖ < ‖b‖ / 1 :=
              div_lt_div_of_pos_left (norm_pos_iff.mpr hb) zero_lt_one hx_gt_1
          _ = ‖b‖ := div_one _
          _ < ‖x‖ := hb_lt_x
      have habx_lt : ‖a + b / x‖ < ‖x‖ :=
        (IsUltrametricDist.norm_add_le_max a (b / x)).trans_lt (max_lt ha_lt_x hbx_lt_x)
      rw [add_assoc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm habx_lt.ne',
        max_eq_left habx_lt.le]
      exact hP
  · intro hQ
    rcases Q with _ | ⟨X, Y, hnsQ⟩
    · exact ⟨0, trivial, map_zero φ⟩
    · rw [some_mem_largeXSet_iff] at hQ
      have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
      have heqQ : Y ^ 2 = X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X :=
        (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hnsQ
      have ha_lt_X : ‖a‖ < ‖X‖ := lt_of_lt_of_le hR_gt_a hQ
      have hX_gt_1 : 1 < ‖X‖ := lt_of_lt_of_le hR_gt_1 hQ
      have hXa_norm : ‖X - a‖ = ‖X‖ := by
        rw [sub_eq_add_neg,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [norm_neg]; exact ha_lt_X.ne'),
          max_eq_left (by rw [norm_neg]; exact ha_lt_X.le)]
      have hXa_ne : X - a ≠ 0 := norm_pos_iff.mp (by rw [hXa_norm]; linarith)
      let c : K := b / (X - a) ^ 2
      have hc_le : ‖c‖ ≤ 1 / 8 := by
        dsimp [c]
        rw [norm_div, norm_pow, hXa_norm]
        have hX_sq_ge : R ≤ ‖X‖ ^ 2 := by
          calc R ≤ 1 * ‖X‖ := by rw [one_mul]; exact hQ
            _ ≤ ‖X‖ * ‖X‖ := mul_le_mul_of_nonneg_right hX_gt_1.le (norm_nonneg X)
            _ = ‖X‖ ^ 2 := (sq ‖X‖).symm
        rw [div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans hX_gt_1))]
        linarith
      have hunit_of_ball : ∀ t : K, ‖t - 1‖ ≤ 1 / 2 → ‖t‖ = 1 ∧ t ≠ 0 := by
        intro t ht
        have hlt : ‖t - 1‖ < ‖(1 : K)‖ := by rw [norm_one]; linarith
        have hn : ‖t‖ = 1 := by
          calc ‖t‖ = ‖(1 : K) + (t - 1)‖ := by ring_nf
            _ = max ‖(1 : K)‖ ‖t - 1‖ :=
                  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
            _ = 1 := by rw [max_eq_left hlt.le, norm_one]
        exact ⟨hn, norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)⟩
      let g : K → K := fun t ↦ 1 - c / t
      have hg_map : ∀ t : K, ‖t - 1‖ ≤ 1 / 2 → ‖g t - 1‖ ≤ 1 / 2 := by
        intro t ht
        obtain ⟨ht_norm, _⟩ := hunit_of_ball t ht
        have hsub : g t - 1 = -(c / t) := by dsimp [g]; ring
        rw [hsub, norm_neg, norm_div, ht_norm, div_one]
        linarith
      have hg_lip : ∀ t₁ t₂ : K, ‖t₁ - 1‖ ≤ 1 / 2 → ‖t₂ - 1‖ ≤ 1 / 2 →
          ‖g t₁ - g t₂‖ ≤ (1 / 8 : ℝ) * ‖t₁ - t₂‖ := by
        intro t₁ t₂ ht₁ ht₂
        obtain ⟨ht₁_norm, ht₁_ne⟩ := hunit_of_ball t₁ ht₁
        obtain ⟨ht₂_norm, ht₂_ne⟩ := hunit_of_ball t₂ ht₂
        have hdiff : g t₁ - g t₂ = c * (t₁ - t₂) / (t₁ * t₂) := by
          dsimp [g]
          field_simp [ht₁_ne, ht₂_ne]
          ring
        rw [hdiff, norm_div, norm_mul, norm_mul, ht₁_norm, ht₂_norm, mul_one, div_one]
        exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
      obtain ⟨t, ⟨ht_ball, hgt⟩, _⟩ :=
        existsUnique_fixedPoint_on_closedBall (1 : K) (r := 1 / 2) (q := 1 / 8)
          (by norm_num) (by norm_num) (by norm_num) g hg_map hg_lip
      obtain ⟨ht_norm, ht_ne⟩ := hunit_of_ball t ht_ball
      let x : K := (X - a) * t
      have hx_norm : ‖x‖ = ‖X‖ := by
        dsimp [x]; rw [norm_mul, hXa_norm, ht_norm, mul_one]
      have hx_ge : R ≤ ‖x‖ := hx_norm.symm ▸ hQ
      have hx_ne : x ≠ 0 := mul_ne_zero hXa_ne ht_ne
      have hX_rec : twoIsogenyX a b x = X := by
        have ht_quad : t ^ 2 - t + c = 0 := by
          have hm := congrArg (fun z ↦ z * t) hgt
          dsimp [g] at hm
          field_simp [ht_ne] at hm
          linear_combination -hm
        unfold twoIsogenyX
        dsimp [x, c] at ht_quad ⊢
        field_simp [hXa_ne, ht_ne] at ht_quad ⊢
        linear_combination ht_quad
      have hbx2_lt_1 : ‖b / x ^ 2‖ < 1 := by
        rw [norm_div, norm_pow, hx_norm]
        have hb_lt_X2 : ‖b‖ < ‖X‖ ^ 2 := by
          have h1 : ‖b‖ < R := hR_gt_b
          have h2 : R ≤ ‖X‖ ^ 2 := by nlinarith
          linarith
        exact (div_lt_one (sq_pos_of_pos (zero_lt_one.trans hX_gt_1))).mpr hb_lt_X2
      have hden_ne : 1 - b / x ^ 2 ≠ 0 := by
        intro h0
        have heq1 : b / x ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        rw [heq1, norm_one] at hbx2_lt_1
        exact lt_irrefl 1 hbx2_lt_1
      let y : K := Y / (1 - b / x ^ 2)
      have hy_curve : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
        dsimp [y]
        rw [div_pow, eq_comm, eq_div_iff (pow_ne_zero 2 hden_ne)]
        rw [heqQ, ← hX_rec]
        unfold twoIsogenyX
        field_simp [hx_ne]
        ring
      have hnsP : (twoIsogenyCurve K a b).toAffine.Nonsingular x y :=
        (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy_curve
      refine ⟨Point.some x y hnsP, hx_ge, ?_⟩
      change twoIsogenyFun h2 hb hdisc (Point.some x y hnsP) = Point.some X Y hnsQ
      rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hnsP hx_ne]
      simp only [Point.some.injEq]
      refine ⟨hX_rec, ?_⟩
      unfold twoIsogenyY
      dsimp [y]
      exact div_mul_cancel₀ Y hden_ne

/-- Second isomorphism index identity for disjoint subgroups `H, K ≤ A` of an abelian group:
`H.relIndex (H ⊔ K) = Nat.card K`. -/
theorem relIndex_sup_eq_card_of_disjoint
    {A : Type*} [AddCommGroup A] (H J : AddSubgroup A)
    (hdisj : ∀ a ∈ H, a ∈ J → a = 0) :
    H.relIndex (H ⊔ J) = Nat.card J := by
  let f : J →+ ↥(H ⊔ J) ⧸ H.addSubgroupOf (H ⊔ J) :=
    (QuotientAddGroup.mk' (H.addSubgroupOf (H ⊔ J))).comp
      (AddSubgroup.inclusion (le_sup_right : J ≤ H ⊔ J))
  have hf_inj : Function.Injective f := by
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hfg
    change QuotientAddGroup.mk (s := H.addSubgroupOf (H ⊔ J))
        ⟨k₁, (le_sup_right : J ≤ H ⊔ J) hk₁⟩ =
      QuotientAddGroup.mk (s := H.addSubgroupOf (H ⊔ J))
        ⟨k₂, (le_sup_right : J ≤ H ⊔ J) hk₂⟩ at hfg
    rw [QuotientAddGroup.eq] at hfg
    have hmemH : -k₁ + k₂ ∈ H := by
      simpa [AddSubgroup.mem_addSubgroupOf] using hfg
    have hmemK : -k₁ + k₂ ∈ J := J.add_mem (J.neg_mem hk₁) hk₂
    have h0 : -k₁ + k₂ = 0 := hdisj _ hmemH hmemK
    ext
    exact neg_add_eq_zero.mp h0
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨h, hh, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine ⟨⟨k, hk⟩, ?_⟩
    change QuotientAddGroup.mk (s := H.addSubgroupOf (H ⊔ J))
        ⟨k, (le_sup_right : J ≤ H ⊔ J) hk⟩ =
      QuotientAddGroup.mk (s := H.addSubgroupOf (H ⊔ J)) ⟨h + k, hx⟩
    rw [QuotientAddGroup.eq]
    change -k + (h + k) ∈ H
    have heq : -k + (h + k) = h := by abel
    rw [heq]
    exact hh
  let e : J ≃+ (↥(H ⊔ J) ⧸ H.addSubgroupOf (H ⊔ J)) :=
    AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact Nat.card_congr e.symm.toEquiv

/-- **Exact Kummer–Subgroup Index Identity**:
For an exact sequence `A --φ--> B --δ--> C` (`δ.ker = φ.range`) of abelian groups and a subgroup
`H ≤ A` disjoint from `φ.ker` such that `(H.map φ).index ≠ 0`:
1. `0 < Nat.card (Set.range δ)` (so `im(δ)` is finite), and
2. `Nat.card φ.ker * (H.map φ).index = H.index * Nat.card (Set.range δ)`. -/
theorem card_ker_mul_index_map_eq_index_mul_card_range_kummer
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddGroup C]
    (φ : A →+ B) (δ : B →+ C) (H : AddSubgroup A)
    (hexact : δ.ker = φ.range)
    (hdisj : ∀ a ∈ H, a ∈ φ.ker → a = 0)
    (hfin' : (H.map φ).index ≠ 0) :
    0 < Nat.card (Set.range δ) ∧
      Nat.card φ.ker * (H.map φ).index = H.index * Nat.card (Set.range δ) := by
  let K_R : AddSubgroup φ.range := (H.map φ).addSubgroupOf φ.range
  have hcomap : K_R.comap φ.rangeRestrict = H ⊔ φ.ker := by
    ext a
    simp only [AddSubgroup.mem_comap, K_R, AddSubgroup.mem_addSubgroupOf,
      AddMonoidHom.coe_rangeRestrict, AddSubgroup.mem_map, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨h, hh, hφ⟩
      refine ⟨h, hh, a - h, ?_, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub, hφ, sub_self]
    · rintro ⟨h, hh, k, hk, rfl⟩
      refine ⟨h, hh, ?_⟩
      rw [map_add, AddMonoidHom.mem_ker.mp hk, add_zero]
  have hrel_map : (H.map φ).relIndex φ.range = (H ⊔ φ.ker).index := by
    calc (H.map φ).relIndex φ.range
        = K_R.index := rfl
      _ = (K_R.comap φ.rangeRestrict).index :=
            (AddSubgroup.index_comap_of_surjective K_R φ.rangeRestrict_surjective).symm
      _ = (H ⊔ φ.ker).index := by rw [hcomap]
  have hmul_B : (H.map φ).relIndex φ.range * φ.range.index = (H.map φ).index :=
    AddSubgroup.relIndex_mul_index (AddSubgroup.map_le_range φ H)
  have hrange_idx_eq : φ.range.index = Nat.card (Set.range δ) := by
    rw [← hexact]
    unfold AddSubgroup.index
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv
  have hrange_ne : φ.range.index ≠ 0 :=
    fun h0 ↦ hfin' (by rw [← hmul_B, h0, mul_zero])
  have hcard_pos : 0 < Nat.card (Set.range δ) :=
    Nat.pos_of_ne_zero (hrange_idx_eq ▸ hrange_ne)
  have hmul_A : H.relIndex (H ⊔ φ.ker) * (H ⊔ φ.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have hrel_A : H.relIndex (H ⊔ φ.ker) = Nat.card φ.ker :=
    relIndex_sup_eq_card_of_disjoint H φ.ker hdisj
  refine ⟨hcard_pos, ?_⟩
  calc Nat.card φ.ker * (H.map φ).index
      = Nat.card φ.ker * ((H.map φ).relIndex φ.range * φ.range.index) := by rw [← hmul_B]
    _ = (H.relIndex (H ⊔ φ.ker) * (H ⊔ φ.ker).index) * Nat.card (Set.range δ) := by
          rw [hrel_A, hrel_map, hrange_idx_eq]; ring
    _ = H.index * Nat.card (Set.range δ) := by rw [hmul_A]

private theorem card_ker_twoIsogenyHom_eq_two
    {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (twoIsogenyHom h2 hb hdisc).ker = 2 := by
  have hne : (0 : (twoIsogenyCurve K a b).toAffine.Point) ≠ twoIsogenyOrigin h2 hb hdisc := by
    dsimp [twoIsogenyOrigin]; exact fun h ↦ nomatch h
  let S : Finset (twoIsogenyCurve K a b).toAffine.Point := {0, twoIsogenyOrigin h2 hb hdisc}
  have hset : ((twoIsogenyHom h2 hb hdisc).ker : Set (twoIsogenyCurve K a b).toAffine.Point) =
      (↑S : Set (twoIsogenyCurve K a b).toAffine.Point) := by
    ext P
    simp [S, mem_ker_twoIsogenyHom_iff h2 hb hdisc]
  have hcard_eq : Nat.card (twoIsogenyHom h2 hb hdisc).ker =
      Nat.card (↑S : Set (twoIsogenyCurve K a b).toAffine.Point) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hset x)
  rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

private theorem affineCurveEqPointEquiv_image_largeXSet
    {K : Type*} [NormedField K] {W₁ W₂ : WeierstrassCurve K} (hW : W₁ = W₂) (R : ℝ) :
    (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hW) : _ → _) ''
      largeXSet W₁ R = largeXSet W₂ R := by
  subst hW
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rcases Q with _ | ⟨x, y, h⟩
    · exact trivial
    · exact hQ
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨Point.some x y h, hP, rfl⟩

private theorem finPlace_norm_eq_step
    {F : Type*} [Field F] [NumberField F]
    (z : FinPlace F) {x : (Place.fin z).Completion} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = z.step ^ k :=
  FinPlace.norm_eq_step z hx

private theorem two_mul_eulerMass_mul_finiteLocalGauge_twoIsogeny_eq
    {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p)
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (h2L : (2 : v.place.Completion) ≠ 0)
    (hbL : algebraMap F v.place.Completion b ≠ 0)
    (hdL : (algebraMap F v.place.Completion a) ^ 2 - 4 * algebraMap F v.place.Completion b ≠ 0)
    (C₁ : MinimalizingHeightChangeAtPPlace v (twoIsogenyCurve F a b))
    (C₂ : MinimalizingHeightChangeAtPPlace v (twoIsogenyCodomain F a b)) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    0 < Nat.card (Set.range (twoIsogenyKummerHom h2L hbL hdL)) ∧
      2 * finitePlaceEulerMass (twoIsogenyCodomain F a b) v.val *
          (finiteLocalGauge v (twoIsogenyCodomain F a b) C₂ Set.univ).toReal =
        (Nat.card (Set.range (twoIsogenyKummerHom h2L hbL hdL)) : ℝ) *
          finitePlaceEulerMass (twoIsogenyCurve F a b) v.val *
          (finiteLocalGauge v (twoIsogenyCurve F a b) C₁ Set.univ).toReal := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let L := v.place.Completion
  let O := integers L
  let q := Nat.card (ResidueField O)
  obtain ⟨k₁, hk₁⟩ := finPlace_norm_eq_step v.val (C₁.val.u.ne_zero : (C₁.val.u : L) ≠ 0)
  obtain ⟨k₂, hk₂⟩ := finPlace_norm_eq_step v.val (C₂.val.u.ne_zero : (C₂.val.u : L) ≠ 0)
  let aL : L := algebraMap F L a
  let bL : L := algebraMap F L b
  let B₀ : ℝ := max (max 1 (max ‖aL‖ (8 * ‖bL‖))) (max ‖C₁.val.r‖ ‖C₂.val.r‖)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B₀ v.val.one_lt_step
  let M : ℤ := max (max (k₁ + 1) (k₂ + 1)) ((m : ℤ) + 1)
  have hk₁_lt : k₁ < M :=
    lt_of_lt_of_le (lt_add_one k₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hk₂_lt : k₂ < M :=
    lt_of_lt_of_le (lt_add_one k₂) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm_le_2M : (m : ℤ) ≤ 2 * M := by
    have hM_ge : (m : ℤ) + 1 ≤ M := le_max_right _ _
    omega
  have hB₀_lt : B₀ < v.val.step ^ (2 * M) := by
    calc B₀ < v.val.step ^ m := hm
      _ = v.val.step ^ (m : ℤ) := (zpow_natCast v.val.step m).symm
      _ ≤ v.val.step ^ (2 * M) := zpow_le_zpow_right₀ v.val.one_lt_step.le hm_le_2M
  have hr₁ : ‖C₁.val.r‖ < v.val.step ^ (2 * M) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB₀_lt
  have hr₂ : ‖C₂.val.r‖ < v.val.step ^ (2 * M) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hB₀_lt
  have hR_cond : max 1 (max ‖aL‖ (8 * ‖bL‖)) < v.val.step ^ (2 * M) :=
    lt_of_le_of_lt (le_max_left _ _) hB₀_lt
  let N₁ : ℕ := (M - k₁ - 1).toNat
  let N₂ : ℕ := (M - k₂ - 1).toNat
  have hN₁ : ((N₁ + 1 : ℕ) : ℤ) = M - k₁ := by dsimp [N₁]; omega
  have hN₂ : ((N₂ + 1 : ℕ) : ℤ) = M - k₂ := by dsimp [N₂]; omega
  let T₁ := C₁.val • E.baseChange L
  let T₂ := C₂.val • E'.baseChange L
  let _ : T₁.IsMinimal O := C₁.property
  let _ : T₂.IsMinimal O := C₂.property
  let H₁ :=
    (formalSubDisc v T₁ N₁).map (variableChangePointEquiv C₁.val (E.baseChange L)).toAddMonoidHom
  let H₂ :=
    (formalSubDisc v T₂ N₂).map (variableChangePointEquiv C₂.val (E'.baseChange L)).toAddMonoidHom
  have hbc₁ : E.baseChange L = twoIsogenyCurve L aL bL := baseChange_twoIsogenyCurve_eq a b
  have hbc₂ : E'.baseChange L = twoIsogenyCodomain L aL bL := baseChange_twoIsogenyCodomain_eq a b
  let eq₁ := affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hbc₁)
  let eq₂ := affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hbc₂)
  let G₁ := H₁.map eq₁.toAddMonoidHom
  let G₂ := H₂.map eq₂.toAddMonoidHom
  have hG₁_idx : G₁.index = H₁.index := H₁.index_map_equiv eq₁
  have hG₂_idx : G₂.index = H₂.index := H₂.index_map_equiv eq₂
  have hH₂_idx : H₂.index = (formalSubDisc v T₂ N₂).index :=
    (formalSubDisc v T₂ N₂).index_map_equiv (variableChangePointEquiv C₂.val (E'.baseChange L))
  have hG₂_ne0 : G₂.index ≠ 0 := by
    rw [hG₂_idx, hH₂_idx]
    exact (formalSubDisc_index v T₂ N₂).2.ne'
  have hG₁_set : (G₁ : Set (twoIsogenyCurve L aL bL).toAffine.Point) =
      largeXSet (twoIsogenyCurve L aL bL) (v.val.step ^ (2 * M)) := by
    change eq₁ '' (H₁ : Set _) = _
    have hH₁_set : (H₁ : Set (E.baseChange L).toAffine.Point) =
        largeXSet (E.baseChange L) (v.val.step ^ (2 * M)) :=
      image_formalSubDisc_eq_largeXSet v E C₁ hk₁ hN₁ hr₁
    rw [hH₁_set]
    exact affineCurveEqPointEquiv_image_largeXSet hbc₁ _
  have hG₂_set : (G₂ : Set (twoIsogenyCodomain L aL bL).toAffine.Point) =
      largeXSet (twoIsogenyCodomain L aL bL) (v.val.step ^ (2 * M)) := by
    change eq₂ '' (H₂ : Set _) = _
    have hH₂_set : (H₂ : Set (E'.baseChange L).toAffine.Point) =
        largeXSet (E'.baseChange L) (v.val.step ^ (2 * M)) :=
      image_formalSubDisc_eq_largeXSet v E' C₂ hk₂ hN₂ hr₂
    rw [hH₂_set]
    exact affineCurveEqPointEquiv_image_largeXSet hbc₂ _
  let φ := twoIsogenyHom (a := aL) (b := bL) h2L hbL hdL
  obtain ⟨hφ_img, hφ_disj_set⟩ := twoIsogenyHom_image_largeXSet_eq (a := aL) (b := bL) h2L hbL hdL hR_cond
  have hmap_eq : G₁.map φ = G₂ := by
    apply SetLike.coe_injective
    change φ '' (G₁ : Set _) = (G₂ : Set _)
    rw [hG₁_set, hG₂_set]
    exact hφ_img
  have hdisj : ∀ P ∈ G₁, P ∈ φ.ker → P = 0 := by
    intro P hP hker
    apply hφ_disj_set P
    · rw [← hG₁_set]; exact hP
    · exact hker
  let _ : AddGroup (Additive (Descent.Classes v.place.Completion)) :=
    @Additive.addGroup (Descent.Classes v.place.Completion)
      (@QuotientGroup.Quotient.group _ _ (Descent.squares v.place.Completion) inferInstance)
  obtain ⟨hkum_pos, hidx_rel⟩ :=
    card_ker_mul_index_map_eq_index_mul_card_range_kummer
      (C := Additive (Descent.Classes v.place.Completion))
      φ (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL) G₁
      (ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom (a := aL) (b := bL) h2L hbL hdL) hdisj
      (hmap_eq.symm ▸ hG₂_ne0)
  rw [card_ker_twoIsogenyHom_eq_two (a := aL) (b := bL) h2L hbL hdL, hmap_eq, hG₂_idx,
    hG₁_idx] at hidx_rel
  refine ⟨hkum_pos, ?_⟩
  have hE₁ := eulerMass_mul_finiteLocalGauge_eq_index_mul_q_zpow v E C₁ hk₁ hN₁
  have hE₂ := eulerMass_mul_finiteLocalGauge_eq_index_mul_q_zpow v E' C₂ hk₂ hN₂
  change finitePlaceEulerMass E v.val * (finiteLocalGauge v E C₁ Set.univ).toReal =
    (H₁.index : ℝ) * (q : ℝ) ^ (-M) at hE₁
  change finitePlaceEulerMass E' v.val * (finiteLocalGauge v E' C₂ Set.univ).toReal =
    (H₂.index : ℝ) * (q : ℝ) ^ (-M) at hE₂
  have hidx_real : (2 : ℝ) * (H₂.index : ℝ) =
      (H₁.index : ℝ) *
        (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ) := by
    exact_mod_cast hidx_rel
  calc 2 * finitePlaceEulerMass E' v.val * (finiteLocalGauge v E' C₂ Set.univ).toReal
      = (2 * (H₂.index : ℝ)) * (q : ℝ) ^ (-M) := by
          calc 2 * finitePlaceEulerMass E' v.val * (finiteLocalGauge v E' C₂ Set.univ).toReal
              = 2 * (finitePlaceEulerMass E' v.val *
                  (finiteLocalGauge v E' C₂ Set.univ).toReal) := by ring
            _ = (2 * (H₂.index : ℝ)) * (q : ℝ) ^ (-M) := by rw [hE₂]; ring
    _ = ((H₁.index : ℝ) *
          (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ)) *
          (q : ℝ) ^ (-M) := by rw [hidx_real]
    _ = (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ) *
          finitePlaceEulerMass E v.val *
          (finiteLocalGauge v E C₁ Set.univ).toReal := by
          calc ((H₁.index : ℝ) *
                (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ)) *
                (q : ℝ) ^ (-M)
              = (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ) *
                  ((H₁.index : ℝ) * (q : ℝ) ^ (-M)) := by ring
            _ = (Nat.card (Set.range (twoIsogenyKummerHom (a := aL) (b := bL) h2L hbL hdL)) : ℝ) *
                  (finitePlaceEulerMass E v.val *
                    (finiteLocalGauge v E C₁ Set.univ).toReal) := by rw [← hE₁]
            _ = _ := by ring

/-- **Unconditional All-Finite-Place `2`-Isogeny Euler–Haar–Kummer Identity
(`Milne ADT Lemma I.7.2` at 100% of Finite Places, Including All Ramified Dyadic Places `z ∣ 2`)**:
For every algebraic number field `F`, every `a b : F` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
and **every** finite place `z : FinPlace F` (odd or dyadic, good or bad reduction):
1. `0 < localTwoIsogenyKummerCard hb hdisc (.fin z)` (the local Kummer image in
   `F_zˣ / (F_zˣ)²` is finite), and
2. `2 * finitePlaceEulerMass (twoIsogenyCodomain F a b) z *
     (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
   (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) *
     finitePlaceEulerMass (twoIsogenyCurve F a b) z *
     (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal`. -/
theorem two_mul_finitePlaceEulerMass_mul_finiteGaugeAt_twoIsogenyCodomain_eq
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (z : FinPlace F) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    0 < localTwoIsogenyKummerCard hb hdisc (.fin z) ∧
      2 * finitePlaceEulerMass (twoIsogenyCodomain F a b) z *
          (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
        (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) *
          finitePlaceEulerMass (twoIsogenyCurve F a b) z *
          (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let p : ℕ := z.resPrime.val
  let _ : Fact p.Prime := ⟨z.resPrime.property⟩
  let v : PPlace F p := ⟨z, rfl⟩
  let C₁ : MinimalizingHeightChangeAtPPlace v E := gaugeMinimalizingChangeAt v E
  let C₂ : MinimalizingHeightChangeAtPPlace v E' := gaugeMinimalizingChangeAt v E'
  have hfg₁ : (finiteGaugeAt E z Set.univ).toReal =
      (finiteLocalGauge v E C₁ Set.univ).toReal := by
    change (adelicLocalFactor E v.place Set.univ).toReal = _
    exact congrArg (fun μ ↦ (μ Set.univ).toReal)
      (adelicLocalFactor_fin_eq_of_minimalizing E z C₁)
  have hfg₂ : (finiteGaugeAt E' z Set.univ).toReal =
      (finiteLocalGauge v E' C₂ Set.univ).toReal := by
    change (adelicLocalFactor E' v.place Set.univ).toReal = _
    exact congrArg (fun μ ↦ (μ Set.univ).toReal)
      (adelicLocalFactor_fin_eq_of_minimalizing E' z C₂)
  have h2L : (2 : v.place.Completion) ≠ 0 := by
    rw [← map_ofNat (algebraMap F v.place.Completion) 2]
    exact (map_ne_zero_iff (algebraMap F v.place.Completion) (RingHom.injective _)).mpr two_ne_zero
  have hbL : algebraMap F v.place.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.place.Completion) (RingHom.injective _)).mpr hb
  have hdL : (algebraMap F v.place.Completion a) ^ 2 -
      4 * algebraMap F v.place.Completion b ≠ 0 := by
    have hm : algebraMap F v.place.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.place.Completion a) ^ 2 - 4 * algebraMap F v.place.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.place.Completion) (RingHom.injective _)).mpr hdisc
  obtain ⟨hkum_pos, hrel⟩ :=
    two_mul_eulerMass_mul_finiteLocalGauge_twoIsogeny_eq v hb hdisc h2L hbL hdL C₁ C₂
  have hkcard : localTwoIsogenyKummerCard hb hdisc (.fin z) =
      Nat.card (Set.range (twoIsogenyKummerHom h2L hbL hdL)) := by
    unfold localTwoIsogenyKummerCard
    exact (card_range_twoIsogenyKummerHom_ringEquiv
      (RingEquiv.refl (Place.fin z).Completion) _ _ _).trans
      (card_range_twoIsogenyKummerHom_congr rfl rfl _ _ _ _ _ _)
  refine ⟨hkcard.symm ▸ hkum_pos, ?_⟩
  rw [hfg₁, hfg₂, hkcard]
  exact hrel

theorem residue_two_ne_zero_of_resPrime_ne_two
    {F : Type*} [Field F] [NumberField F]
    (z : FinPlace F) (hodd : z.resPrime.val ≠ 2) :
    (2 : ResidueField (integers (Place.fin z).Completion)) ≠ 0 := by
  intro h0
  have hred : z.red ((2 : ℕ) : 𝓞 F) = 0 := by
    simpa [map_ofNat] using h0
  have hmem : ((2 : ℕ) : 𝓞 F) ∈ z.asIdeal := (z.red_eq_zero _).mp hred
  exact hodd ((z.prime_mem_iff 2 Nat.prime_two).mp hmem)

theorem finPlace_abv_two_eq_one_of_resPrime_ne_two
    {F : Type*} [Field F] [NumberField F]
    (z : FinPlace F) (hodd : z.resPrime.val ≠ 2) :
    z.abv (2 : F) = 1 := by
  have hle : z.abv (((2 : ℕ) : 𝓞 F) : F) ≤ 1 := z.abv_le_one ((2 : ℕ) : 𝓞 F)
  have hnot_lt : ¬ z.abv (((2 : ℕ) : 𝓞 F) : F) < 1 := by
    rw [z.abv_lt_one_iff]
    exact fun hm ↦ hodd ((z.prime_mem_iff 2 Nat.prime_two).mp hm)
  have heq : z.abv (((2 : ℕ) : 𝓞 F) : F) = 1 := le_antisymm hle (not_lt.mp hnot_lt)
  norm_num at heq
  exact heq

/-- At every odd finite place `z : FinPlace F` (`z.resPrime.val ≠ 2`, across **all** good,
multiplicative, and additive reduction classes), `finitePlaceEulerMass` is `2`-isogeny invariant and
cancels unconditionally to yield:
`2 * (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
  (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) *
    (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal`. -/
theorem two_mul_finiteGaugeAt_twoIsogenyCodomain_eq_of_odd
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (z : FinPlace F) (hodd : z.resPrime.val ≠ 2) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    2 * (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
      (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) *
        (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let L := (Place.fin z).Completion
  let O := integers L
  have h2res : (2 : ResidueField O) ≠ 0 := residue_two_ne_zero_of_resPrime_ne_two z hodd
  have hbL : algebraMap F L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hb
  have hdL : (algebraMap F L a) ^ 2 - 4 * algebraMap F L b ≠ 0 := by
    have hm : algebraMap F L (a ^ 2 - 4 * b) =
        (algebraMap F L a) ^ 2 - 4 * algebraMap F L b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hdisc
  have hpoly : (E'.baseChange L).localPolynomial O = (E.baseChange L).localPolynomial O := by
    rw [baseChange_twoIsogenyCodomain_eq, baseChange_twoIsogenyCurve_eq]
    exact localPolynomial_twoIsogeny_eq_of_two_ne_zero O h2res hbL hdL
  have heuler_eq : finitePlaceEulerMass E' z = finitePlaceEulerMass E z := by
    unfold finitePlaceEulerMass
    dsimp only
    rw [hpoly]
  let p : ℕ := z.resPrime.val
  let _ : Fact p.Prime := ⟨z.resPrime.property⟩
  let v : PPlace F p := ⟨z, rfl⟩
  have heuler_pos : 0 < finitePlaceEulerMass E z :=
    (finiteEulerMass_toReal_eq_finitePlaceEulerMass v E (gaugeMinimalizingChangeAt v E)).2
  have hmain := (two_mul_finitePlaceEulerMass_mul_finiteGaugeAt_twoIsogenyCodomain_eq hb hdisc z).2
  change 2 * finitePlaceEulerMass E' z * (finiteGaugeAt E' z Set.univ).toReal =
    (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) * finitePlaceEulerMass E z *
      (finiteGaugeAt E z Set.univ).toReal at hmain
  rw [heuler_eq] at hmain
  apply mul_left_cancel₀ heuler_pos.ne'
  linarith

/-- Local dual `2`-isogeny Kummer image cardinality `#im(δ_{φ̂, F_v})` in `v.Completion` at any place
`v : Place F` of a number field `F`. -/
def localDualTwoIsogenyKummerCard {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) : ℕ :=
  have h2v : (2 : v.Completion) ≠ 0 := by
    rw [← map_ofNat (algebraMap F v.Completion) 2]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr two_ne_zero
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  Nat.card (Set.range (dualTwoIsogenyKummerHom h2v hbv hdv))

theorem card_range_dualTwoIsogenyKummerHom_eq
    {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (Set.range (dualTwoIsogenyKummerHom h2 hb hdisc)) =
      Nat.card (Set.range (twoIsogenyKummerHom h2 hdisc
        (twoIsogenyDualDisc_ne_zero h2 hb))) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  let eqv := (affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm)).trans
    (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b))
  have hcomm : ∀ R : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point,
      dualTwoIsogenyKummerHom h2 hb hdisc (eqv R) =
        twoIsogenyKummerHom h2 hdisc hdisc' R := by
    intro R
    rcases R with _ | ⟨X', Y', hns'⟩
    · change dualTwoIsogenyKummerHom h2 hb hdisc (eqv 0) = twoIsogenyKummerHom h2 hdisc hdisc' 0
      rw [map_zero, map_zero, map_zero]
    · change Additive.ofMul (twoIsogenySelfKummerFun (eqv (Point.some X' Y' hns'))) =
        Additive.ofMul (twoIsogenySelfKummerFun (Point.some X' Y' hns'))
      congr 1
      change twoIsogenySelfKummerFun
          (Point.some (variableChangeX (twoIsogenyHalfChange h2) X')
            (variableChangeY (twoIsogenyHalfChange h2) X' Y') _) =
        twoIsogenySelfKummerFun (Point.some X' Y' hns')
      have hX_eq : variableChangeX (twoIsogenyHalfChange h2) X' = (2 : K)⁻¹ ^ 2 * X' := by
        simp [variableChangeX, twoIsogenyHalfChange]
      by_cases hX' : X' = 0
      · subst hX'
        have hXs0 : variableChangeX (twoIsogenyHalfChange h2) 0 = 0 := by
          rw [hX_eq, mul_zero]
        simp only [twoIsogenySelfKummerFun, hXs0, ↓reduceIte]
        have h16b : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (4 * 4) * b := by ring
        rw [h16b, Descent.classOf_mul (mul_ne_zero h4 h4) hb, Descent.classOf_square,
          one_mul (M := Descent.Classes K)]
      · have hXs_ne : variableChangeX (twoIsogenyHalfChange h2) X' ≠ 0 := by
          rw [hX_eq]
          exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2)) hX'
        simp only [twoIsogenySelfKummerFun, hX', hXs_ne, ↓reduceIte]
        rw [hX_eq, sq, Descent.classOf_mul (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h2)) hX',
          Descent.classOf_square, one_mul (M := Descent.Classes K)]
  have hrange : Set.range (dualTwoIsogenyKummerHom h2 hb hdisc) =
      Set.range (twoIsogenyKummerHom h2 hdisc hdisc') := by
    ext c
    simp only [Set.mem_range]
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨eqv.symm P, ?_⟩
      rw [← hcomm (eqv.symm P), eqv.apply_symm_apply]
    · rintro ⟨R, rfl⟩
      exact ⟨eqv R, hcomm R⟩
  rw [hrange]

theorem localDualTwoIsogenyKummerCard_eq_codomain
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) :
    localDualTwoIsogenyKummerCard hb hdisc v =
      localTwoIsogenyKummerCard hdisc
        (twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb) v := by
  unfold localDualTwoIsogenyKummerCard localTwoIsogenyKummerCard
  have h2v : (2 : v.Completion) ≠ 0 := by
    rw [← map_ofNat (algebraMap F v.Completion) 2]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr two_ne_zero
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  rw [card_range_dualTwoIsogenyKummerHom_eq h2v hbv hdv]
  refine card_range_twoIsogenyKummerHom_congr ?_ ?_ _ _ _ _ _ _
  · simp [map_mul, map_neg, map_ofNat]
  · simp [map_sub, map_pow, map_mul, map_ofNat]

/-- **Unconditional All-Place Tate Local Duality Index Theorem for `2`-Isogenies
(`Milne ADT Lemma I.7.1(b)` Across 100% of Places of Any Number Field `F`)**:
For every algebraic number field `F`, every `a b : F` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
and **every** place `v : Place F` (real archimedean, complex archimedean, odd finite, or ramified
dyadic finite of arbitrary reduction type):
`(localTwoIsogenyKummerCard hb hdisc v : ℝ) * (localDualTwoIsogenyKummerCard hb hdisc v : ℝ) =
  4 / (v.abv (2 : F) ^ v.deg)`. -/
theorem localTwoIsogenyKummerCard_mul_dual_eq_four_div_abv_two
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (v : Place F) :
    (localTwoIsogenyKummerCard hb hdisc v : ℝ) *
      (localDualTwoIsogenyKummerCard hb hdisc v : ℝ) =
      4 / (v.abv (2 : F) ^ v.deg) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb
  rw [localDualTwoIsogenyKummerCard_eq_codomain hb hdisc v]
  cases v with
  | inf w =>
    have habv2 : (Place.inf w).abv (2 : F) = 2 := by
      have h2nat : (2 : F) = ((2 : ℕ) : F) := by norm_num
      rw [Place.abv_inf, h2nat]
      exact (InfinitePlace.map_natCast w 2).trans (by norm_num)
    by_cases hw : w.IsReal
    · have hdeg : (Place.inf w).deg = 1 := InfinitePlace.mult_isReal ⟨w, hw⟩
      rw [habv2, hdeg, pow_one]
      let _ : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
      let eR : (Place.inf w).Completion ≃ₐ[F] ℝ := archCompletionReal w hw
      have haR : eR (algebraMap F (Place.inf w).Completion a) = algebraMap F ℝ a := eR.commutes a
      have hbR : eR (algebraMap F (Place.inf w).Completion b) = algebraMap F ℝ b := eR.commutes b
      have h2w : (2 : (Place.inf w).Completion) ≠ 0 := by
        rw [← map_ofNat (algebraMap F (Place.inf w).Completion) 2]
        exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
          two_ne_zero
      have hbR_ne : algebraMap F ℝ b ≠ 0 :=
        (map_ne_zero_iff (algebraMap F ℝ) (RingHom.injective _)).mpr hb
      have hdR_ne : (algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b ≠ 0 := by
        have hm : algebraMap F ℝ (a ^ 2 - 4 * b) =
            (algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b := by
          simp [map_sub, map_pow, map_mul, map_ofNat]
        rw [← hm]
        exact (map_ne_zero_iff (algebraMap F ℝ) (RingHom.injective _)).mpr hdisc
      have hdR'_ne : (-2 * algebraMap F ℝ a) ^ 2 -
          4 * ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) ≠ 0 :=
        twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hbR_ne
      have hc₁ : localTwoIsogenyKummerCard hb hdisc (.inf w) =
          if IsPositiveRealTwoIsogenyRegime (algebraMap F ℝ a) (algebraMap F ℝ b) then 1 else 2 := by
        unfold localTwoIsogenyKummerCard
        rw [(card_range_twoIsogenyKummerHom_ringEquiv eR.toRingEquiv h2w _ _).trans
          (card_range_twoIsogenyKummerHom_congr haR hbR _ _ _ hbR_ne _ hdR_ne)]
        exact card_range_twoIsogenyKummerHom_real hbR_ne hdR_ne
      have ha'R : eR (algebraMap F (Place.inf w).Completion (-2 * a)) =
          -2 * algebraMap F ℝ a := by
        rw [eR.commutes]; simp [map_mul, map_neg, map_ofNat]
      have hb'R : eR (algebraMap F (Place.inf w).Completion (a ^ 2 - 4 * b)) =
          (algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b := by
        rw [eR.commutes]; simp [map_sub, map_pow, map_mul, map_ofNat]
      have hc₂ : localTwoIsogenyKummerCard hdisc hdisc' (.inf w) =
          if IsPositiveRealTwoIsogenyRegime (-2 * algebraMap F ℝ a)
            ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) then 1 else 2 := by
        unfold localTwoIsogenyKummerCard
        rw [(card_range_twoIsogenyKummerHom_ringEquiv eR.toRingEquiv h2w _ _).trans
          (card_range_twoIsogenyKummerHom_congr ha'R hb'R _ _ _ hdR_ne _ hdR'_ne)]
        exact card_range_twoIsogenyKummerHom_real hdR_ne hdR'_ne
      rw [hc₁, hc₂]
      have hdual_iff :
          IsPositiveRealTwoIsogenyRegime (-2 * algebraMap F ℝ a)
            ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) ↔
          ¬ IsPositiveRealTwoIsogenyRegime (algebraMap F ℝ a) (algebraMap F ℝ b) := by
        unfold IsPositiveRealTwoIsogenyRegime
        have hd2 : (-2 * algebraMap F ℝ a) ^ 2 -
            4 * ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) = 16 * algebraMap F ℝ b := by ring
        rw [hd2]
        constructor
        · rintro ⟨h16b, hneg_or⟩ ⟨hd_pos, hb_or⟩
          rcases hneg_or with hd_neg | ha_neg
          · linarith
          · rcases hb_or with hb_neg | ha_pos <;> linarith
        · intro hnot
          rcases lt_or_gt_of_ne hdR_ne with hd_neg | hd_pos
          · have hb_pos : 0 < algebraMap F ℝ b := by nlinarith [sq_nonneg (algebraMap F ℝ a)]
            exact ⟨by linarith, Or.inl hd_neg⟩
          · have hnor : ¬ (algebraMap F ℝ b < 0 ∨ 0 < algebraMap F ℝ a) :=
              fun hor ↦ hnot ⟨hd_pos, hor⟩
            push Not at hnor
            have hb_pos : 0 < algebraMap F ℝ b := lt_of_le_of_ne hnor.1 hbR_ne.symm
            have ha_ne : algebraMap F ℝ a ≠ 0 := fun ha0 ↦ by rw [ha0] at hd_pos; linarith
            have ha_neg : algebraMap F ℝ a < 0 := lt_of_le_of_ne hnor.2 ha_ne
            exact ⟨by linarith, Or.inr (by linarith)⟩
      by_cases hreg : IsPositiveRealTwoIsogenyRegime (algebraMap F ℝ a) (algebraMap F ℝ b)
      · have hnd : ¬ IsPositiveRealTwoIsogenyRegime (-2 * algebraMap F ℝ a)
            ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) :=
          fun hd ↦ (hdual_iff.mp hd) hreg
        rw [ite_eq_left hreg, ite_eq_right hnd]
        norm_num
      · have hd : IsPositiveRealTwoIsogenyRegime (-2 * algebraMap F ℝ a)
            ((algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b) :=
          hdual_iff.mpr hreg
        rw [ite_eq_right hreg, ite_eq_left hd]
        norm_num
    · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      have hdeg : (Place.inf w).deg = 2 := InfinitePlace.mult_isComplex ⟨w, hc⟩
      rw [habv2, hdeg]
      let _ : Algebra F ℂ := w.embedding.toAlgebra
      let eC : (Place.inf w).Completion ≃ₐ[F] ℂ := archCompletionComplex w hc
      have h2w : (2 : (Place.inf w).Completion) ≠ 0 := by
        rw [← map_ofNat (algebraMap F (Place.inf w).Completion) 2]
        exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
          two_ne_zero
      have hone : ∀ {a₁ b₁ : F} (hb₁ : b₁ ≠ 0) (hd₁ : a₁ ^ 2 - 4 * b₁ ≠ 0),
          localTwoIsogenyKummerCard hb₁ hd₁ (.inf w) = 1 := by
        intro a₁ b₁ hb₁ hd₁
        unfold localTwoIsogenyKummerCard
        have haC : eC (algebraMap F (Place.inf w).Completion a₁) = algebraMap F ℂ a₁ :=
          eC.commutes a₁
        have hbC : eC (algebraMap F (Place.inf w).Completion b₁) = algebraMap F ℂ b₁ :=
          eC.commutes b₁
        have hbC_ne : algebraMap F ℂ b₁ ≠ 0 :=
          (map_ne_zero_iff (algebraMap F ℂ) (RingHom.injective _)).mpr hb₁
        have hdC_ne : (algebraMap F ℂ a₁) ^ 2 - 4 * algebraMap F ℂ b₁ ≠ 0 := by
          have hm : algebraMap F ℂ (a₁ ^ 2 - 4 * b₁) =
              (algebraMap F ℂ a₁) ^ 2 - 4 * algebraMap F ℂ b₁ := by
            simp [map_sub, map_pow, map_mul, map_ofNat]
          rw [← hm]
          exact (map_ne_zero_iff (algebraMap F ℂ) (RingHom.injective _)).mpr hd₁
        rw [(card_range_twoIsogenyKummerHom_ringEquiv eC.toRingEquiv h2w _ _).trans
          (card_range_twoIsogenyKummerHom_congr haC hbC _ _ _ hbC_ne _ hdC_ne)]
        exact card_range_twoIsogenyKummerHom_of_isAlgClosed (two_ne_zero : (2 : ℂ) ≠ 0)
          hbC_ne hdC_ne
      rw [hone hb hdisc, hone hdisc hdisc']
      norm_num
  | fin z =>
    let E := twoIsogenyCurve F a b
    let E' := twoIsogenyCodomain F a b
    let E'' := twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b)
    let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    let _ : E''.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hdisc hdisc'
    have h₁ := (two_mul_finitePlaceEulerMass_mul_finiteGaugeAt_twoIsogenyCodomain_eq hb hdisc z).2
    have h₂ :=
      (two_mul_finitePlaceEulerMass_mul_finiteGaugeAt_twoIsogenyCodomain_eq hdisc hdisc' z).2
    change 2 * finitePlaceEulerMass E' z * (finiteGaugeAt E' z Set.univ).toReal =
      (localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) * finitePlaceEulerMass E z *
        (finiteGaugeAt E z Set.univ).toReal at h₁
    change 2 * finitePlaceEulerMass E'' z * (finiteGaugeAt E'' z Set.univ).toReal =
      (localTwoIsogenyKummerCard hdisc hdisc' (.fin z) : ℝ) * finitePlaceEulerMass E' z *
        (finiteGaugeAt E' z Set.univ).toReal at h₂
    let p : ℕ := z.resPrime.val
    let _ : Fact p.Prime := ⟨z.resPrime.property⟩
    let w : PPlace F p := ⟨z, rfl⟩
    let L := w.place.Completion
    let O := integers L
    have h2L : (2 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap F L) 2]
      exact (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr two_ne_zero
    let Chalf : VariableChange L := twoIsogenyHalfChange h2L
    have hsmul_L : Chalf • E.baseChange L = E''.baseChange L := by
      have h1 : E.baseChange L = twoIsogenyCurve L (algebraMap F L a) (algebraMap F L b) :=
        baseChange_twoIsogenyCurve_eq a b
      have h2 : E''.baseChange L = twoIsogenyCodomain L (-2 * algebraMap F L a)
          ((algebraMap F L a) ^ 2 - 4 * algebraMap F L b) := by
        rw [baseChange_twoIsogenyCodomain_eq]
        congr 1
        · simp [map_mul, map_neg, map_ofNat]; ring
        · simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [h1, h2]
      exact twoIsogenyHalfChange_smul h2L
    have heuler_E'' : finitePlaceEulerMass E'' z = finitePlaceEulerMass E z := by
      unfold finitePlaceEulerMass
      dsimp only
      have hpoly_eq :
          (E''.baseChange (Place.fin z).Completion).localPolynomial
              (integers (Place.fin z).Completion) =
            (E.baseChange (Place.fin z).Completion).localPolynomial
              (integers (Place.fin z).Completion) := by
        change (E''.baseChange L).localPolynomial O = (E.baseChange L).localPolynomial O
        rw [← hsmul_L]
        exact dvr_localPolynomial_variableChange O (E.baseChange L) (E.baseChange L).Δ'.ne_zero Chalf
      rw [hpoly_eq]
    let C_E : MinimalizingHeightChangeAtPPlace w E := gaugeMinimalizingChangeAt w E
    have hT_eq_raw : (C_E.val * Chalf⁻¹) • E''.baseChange L = C_E.val • E.baseChange L := by
      rw [← hsmul_L, smul_smul, mul_assoc, inv_mul_cancel, mul_one]
    have hmin_E'' : ((C_E.val * Chalf⁻¹) • E''.baseChange L).IsMinimal O := by
      rw [hT_eq_raw]
      exact C_E.property
    let C_E'' : MinimalizingHeightChangeAtPPlace w E'' := ⟨C_E.val * Chalf⁻¹, hmin_E''⟩
    have hT_eq : C_E''.val • E''.baseChange L = C_E.val • E.baseChange L := hT_eq_raw
    have hidx_eq : ∀ (U V : WeierstrassCurve L) [U.IsElliptic] [V.IsElliptic]
        [U.IsMinimal O] [V.IsMinimal O],
        U = V → (placeNativeSmoothReductionSubgroup w U).index =
          (placeNativeSmoothReductionSubgroup w V).index := by
      intro U V _ _ _ _ h; subst h; rfl
    have hnorm2 : ‖(2 : L)‖ = (Place.fin z).abv (2 : F) := by
      have hm : (2 : L) = algebraMap F L (2 : F) := (map_ofNat (algebraMap F L) 2).symm
      rw [hm, Place.norm_algebraMap]; rfl
    have habv2_pos : 0 < (Place.fin z).abv (2 : F) :=
      (Place.fin z).abv.pos (two_ne_zero : (2 : F) ≠ 0)
    have hvol_E'' : (finiteGaugeAt E'' z Set.univ).toReal =
        ((Place.fin z).abv (2 : F) ^ (Place.fin z).deg)⁻¹ *
          (finiteGaugeAt E z Set.univ).toReal := by
      have hfgE'' : (finiteGaugeAt E'' z Set.univ).toReal =
          (finiteLocalGauge w E'' C_E'' Set.univ).toReal := by
        change (adelicLocalFactor E'' w.place Set.univ).toReal = _
        exact congrArg (fun μ ↦ (μ Set.univ).toReal)
          (adelicLocalFactor_fin_eq_of_minimalizing E'' z C_E'')
      have hfgE : (finiteGaugeAt E z Set.univ).toReal =
          (finiteLocalGauge w E C_E Set.univ).toReal := by
        change (adelicLocalFactor E w.place Set.univ).toReal = _
        exact congrArg (fun μ ↦ (μ Set.univ).toReal)
          (adelicLocalFactor_fin_eq_of_minimalizing E z C_E)
      rw [hfgE'', hfgE]
      have hu₁ := congrArg ENNReal.toReal (finiteLocalGauge_univ w E C_E)
      have hu₂ := congrArg ENNReal.toReal (finiteLocalGauge_univ w E'' C_E'')
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hu₁ hu₂
      let _ : (C_E.val • E.baseChange L).IsMinimal O := C_E.property
      let _ : (C_E''.val • E''.baseChange L).IsMinimal O := C_E''.property
      rw [hu₁, hu₂, hidx_eq _ _ hT_eq]
      have hscale : (finiteDifferentialScale w C_E''.val).toReal =
          ((Place.fin z).abv (2 : F) ^ (Place.fin z).deg)⁻¹ *
            (finiteDifferentialScale w C_E.val).toReal := by
        unfold finiteDifferentialScale
        rw [ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (norm_nonneg (C_E''.val.u : L)),
          ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (norm_nonneg (C_E.val.u : L))]
        have hu_mul : (C_E''.val.u : L) = (C_E.val.u : L) * 2 := by
          dsimp [C_E'', Chalf, twoIsogenyHalfChange]
          simp [VariableChange.mul_def, VariableChange.inv_def]
        rw [hu_mul, norm_mul, hnorm2, mul_pow, mul_inv, mul_comm]
        rfl
      rw [hscale]; ring
    rw [heuler_E'', hvol_E''] at h₂
    have hEE_pos : 0 < finitePlaceEulerMass E z :=
      (finiteEulerMass_toReal_eq_finitePlaceEulerMass w E C_E).2
    have hEE'_pos : 0 < finitePlaceEulerMass E' z :=
      (finiteEulerMass_toReal_eq_finitePlaceEulerMass w E' (gaugeMinimalizingChangeAt w E')).2
    have hVE_pos : 0 < (finiteGaugeAt E z Set.univ).toReal :=
      ENNReal.toReal_pos (adelicLocalMass_pos_finite E (.fin z)).1.ne'
        (adelicLocalMass_pos_finite E (.fin z)).2.ne
    have hVE'_pos : 0 < (finiteGaugeAt E' z Set.univ).toReal :=
      ENNReal.toReal_pos (adelicLocalMass_pos_finite E' (.fin z)).1.ne'
        (adelicLocalMass_pos_finite E' (.fin z)).2.ne
    have hprod_pos : 0 < finitePlaceEulerMass E z * (finiteGaugeAt E z Set.univ).toReal *
        (finitePlaceEulerMass E' z * (finiteGaugeAt E' z Set.univ).toReal) :=
      mul_pos (mul_pos hEE_pos hVE_pos) (mul_pos hEE'_pos hVE'_pos)
    apply mul_right_cancel₀ hprod_pos.ne'
    have hcomb :
        ((localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) *
          (localTwoIsogenyKummerCard hdisc hdisc' (.fin z) : ℝ)) *
          (finitePlaceEulerMass E z * (finiteGaugeAt E z Set.univ).toReal *
            (finitePlaceEulerMass E' z * (finiteGaugeAt E' z Set.univ).toReal)) =
        ((localTwoIsogenyKummerCard hb hdisc (.fin z) : ℝ) * finitePlaceEulerMass E z *
          (finiteGaugeAt E z Set.univ).toReal) *
        ((localTwoIsogenyKummerCard hdisc hdisc' (.fin z) : ℝ) * finitePlaceEulerMass E' z *
          (finiteGaugeAt E' z Set.univ).toReal) := by ring
    rw [hcomb, ← h₁, ← h₂, div_eq_mul_inv]
    ring

/-- **Global Local-Tate Kummer Index Product Formula (`∏ᶠ v, (#im(δ_{φ, v}) · #im(δ_{φ̂, v}) / 4) = 1`)**:
Across all places `v : Place F` of any algebraic number field `F`:
1. The ratio `(#im(δ_{φ, F_v}) · #im(δ_{φ̂, F_v})) / 4` equals `1` at **every** odd finite place
   `z ∤ 2` (good or bad reduction), hence has finite multiplicative support on `Place F`; and
2. Its product across all places `v : Place F` is identically `1`. -/
theorem finprod_localTwoIsogenyKummerCard_mul_dual_div_four_eq_one
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place F ↦
      ((localTwoIsogenyKummerCard hb hdisc v : ℝ) *
        (localDualTwoIsogenyKummerCard hb hdisc v : ℝ)) / 4) ∧
    ∏ᶠ v : Place F,
      (((localTwoIsogenyKummerCard hb hdisc v : ℝ) *
        (localDualTwoIsogenyKummerCard hb hdisc v : ℝ)) / 4) = 1 := by
  have hfun_eq : (fun v : Place F ↦
      ((localTwoIsogenyKummerCard hb hdisc v : ℝ) *
        (localDualTwoIsogenyKummerCard hb hdisc v : ℝ)) / 4) =
      (fun v : Place F ↦ (v.abv (2 : F) ^ v.deg)⁻¹) := by
    ext v
    rw [localTwoIsogenyKummerCard_mul_dual_eq_four_div_abv_two hb hdisc v]
    ring
  have hsupp_abv : Function.HasFiniteMulSupport (fun v : Place F ↦ v.abv (2 : F) ^ v.deg) := by
    refine (Place.hasFiniteMulSupport (two_ne_zero : (2 : F) ≠ 0)).subset ?_
    intro v hv h1
    apply hv
    dsimp only at h1 ⊢
    rw [h1, one_pow]
  have hsupp_inv :
      Function.HasFiniteMulSupport (fun v : Place F ↦ (v.abv (2 : F) ^ v.deg)⁻¹) := by
    refine hsupp_abv.subset ?_
    intro v hv h1
    apply hv
    dsimp only at h1 ⊢
    rw [h1, inv_one]
  refine ⟨hfun_eq ▸ hsupp_inv, ?_⟩
  rw [hfun_eq, finprod_inv_distrib, Place.finprod_abv_pow_deg (two_ne_zero : (2 : F) ≠ 0),
    inv_one]

end FinitePlaceTwoIsogenyHaarKummer

end TruthMines.Results.BirchSwinnertonDyer

end
