module

public import TruthMines.Results.BinaryCubicCampana.BelyiTail
public import TruthMines.Results.BinaryCubicCampana.QuarticStratum
public import TruthMines.Core.NumberTheory.Campana.LabelVariation

/-!
# Power-Saving Counting Formula for Squareful Values of Separable Binary Cubic Forms

Main counting theorems for `squarefulPoints F B`, counting canonical projective representatives
`[x : y] ∈ ℙ¹(ℚ)` of naive height `max(|x|, |y|) ≤ B` with `F(x, y) ≠ 0` and `|F(x, y)|` squareful
(`Campana.Full 2`), for any separable integer binary cubic form
`F(X, Y) = c₃ X³ + c₂ X² Y + c₁ X Y² + c₀ Y³ ∈ ℤ[X, Y]` (`F.Separable`, i.e. `disc(F) ≠ 0`):

* `BinaryCubicCampana.constant`: leading asymptotic density constant `c(F) ≥ 0`
  (`constant_nonneg`), constructed as a convergent infinite series over squarefree cubic residual
  strata `d ≥ 1` (without identifying `c(F)` with a separate conjectural Tamagawa formula).
* `BinaryCubicCampana.power_saving`: power-saving counting formula
  `|#(squarefulPoints F B) - constant F * √B| ≤ K * B^(1/2 - δ)` (`δ > 0`, `K > 0`, `∀ B ≥ 1`),
  with nonnegative coefficient `constant F ≥ 0` (`constant_nonneg`) that is strictly positive—giving
  positive `B^(1/2)` growth—if and only if at least one qualifying coprime point exists
  (`constant_pos_iff`). When `F` is primitive (`gcd(c₃, c₂, c₁, c₀) = 1`) and irreducible over `ℚ`
  (`V(F)(ℚ) = ∅`), `squarefulPoints F B` coincides with the Campana `ℤ`-points of bounded height on
  `(ℙ¹_ℤ, (1/2) V(F))` and `power_saving` establishes the predicted `B^(1/2) (log B)^0` (`a = 1/2,
  b = 1`) growth order with power saving whenever at least one Campana `ℤ`-point exists (and shows
  the count vanishes identically otherwise); for primitive reducible `F` it counts weak Campana
  points on the open complement `ℙ¹ \ V(F)` (excluding the finitely many rational zeros of `F` and
  requiring product squarefulness).
* `BinaryCubicCampana.asymptotic`: asymptotic limit `#(squarefulPoints F B) / √B → constant F` as
  `B → ∞`.
* `BinaryCubicCampana.constant_pos_iff`: positivity criterion
  `0 < constant F ↔ ∃ p : ℤ × ℤ, IsCoprime p.1 p.2 ∧ F.eval p ≠ 0 ∧ Campana.Full 2 |F(p)|`.

The large-residual stratum tail bound (`BelyiTail.tail_bound`) uses the in-repo `abc` estimate
`TruthMines.Core.NumberTheory.ABC.abc.variants.lt_constant_mul` via `AbcCounting.signed_count`.
-/

public section

open Filter Finset Real TruthMines.Core.NumberTheory
open scoped Topology Classical

noncomputable section

namespace BinaryCubicCampana

private def kStr {F : BinaryCubic} (hF : F.Separable) : ℕ :=
  (stratum_asymptotic hF).choose

private def cStr {F : BinaryCubic} (hF : F.Separable) : ℝ :=
  (stratum_asymptotic hF).choose_spec.choose

private def strCoeff {F : BinaryCubic} (hF : F.Separable) : ℕ → ℝ :=
  (stratum_asymptotic hF).choose_spec.choose_spec.choose

private lemma strPkg_spec {F : BinaryCubic} (hF : F.Separable) :
    0 < cStr hF ∧
    (∀ d, 0 ≤ strCoeff hF d) ∧
    (∀ {d : ℕ} {B : ℝ}, 1 ≤ d → 1 ≤ B →
      |(#(stratum F B d) : ℝ) - strCoeff hF d * Real.sqrt B| ≤
        cStr hF * (d : ℝ) ^ kStr hF * B ^ (3 / 8 : ℝ)) ∧
    (∀ {d : ℕ}, 1 ≤ d →
      (0 < strCoeff hF d ↔ ∃ B0 : ℝ, 1 ≤ B0 ∧ (stratum F B0 d).Nonempty)) :=
  (stratum_asymptotic hF).choose_spec.choose_spec.choose_spec

private def radPow {F : BinaryCubic} (hF : F.Separable) : ℕ :=
  2 * (kStr hF + 4)

private lemma radPow_pos {F : BinaryCubic} (hF : F.Separable) : 0 < radPow hF := by
  unfold radPow; omega

private def htPow {F : BinaryCubic} (hF : F.Separable) : ℕ :=
  4 * radPow hF

private lemma htPow_pos {F : BinaryCubic} (hF : F.Separable) : 0 < htPow hF := by
  unfold htPow radPow; omega

private def labelOf (F : BinaryCubic) (p : ℤ × ℤ) : Campana.Form :=
  ⟨resRoot (F.eval p).natAbs, 1, 1, resRoot_pos _, Nat.zero_lt_one, Nat.zero_lt_one⟩

private def formStratum (F : BinaryCubic) (B : ℝ) (f : Campana.Form) : Finset (ℤ × ℤ) :=
  (positiveSquareful F B).filter fun p => labelOf F p = f

private lemma formStratum_eq_stratum (F : BinaryCubic) (B : ℝ) {f : Campana.Form}
    (hf : f.b = 1 ∧ f.c = 1) :
    formStratum F B f = stratum F B f.a := by
  ext p
  rw [formStratum, stratum, Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun heq => congrArg Campana.Form.a heq, fun ha => ?_⟩
  exact Campana.Form.ext ha hf.1.symm hf.2.symm

private lemma formStratum_eq_empty (F : BinaryCubic) (B : ℝ) {f : Campana.Form}
    (hf : ¬ (f.b = 1 ∧ f.c = 1)) :
    formStratum F B f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  have heq := (mem_filter.mp hp).2
  exact hf ⟨(congrArg Campana.Form.b heq).symm, (congrArg Campana.Form.c heq).symm⟩

private lemma form_weight_eq_a {f : Campana.Form} (hf : f.b = 1 ∧ f.c = 1) :
    f.weight = f.a := by
  unfold Campana.Form.weight
  rw [hf.1, hf.2, mul_one, mul_one]

private def normCount {F : BinaryCubic} (hF : F.Separable) (T : ℝ) (f : Campana.Form) : ℝ :=
  (#(formStratum F (T ^ htPow hF) f) : ℝ) / (T ^ radPow hF) ^ 2

private def formCoeff {F : BinaryCubic} (hF : F.Separable) (f : Campana.Form) : ℝ :=
  if f.b = 1 ∧ f.c = 1 then strCoeff hF f.a else 0

private lemma normCount_nonneg {F : BinaryCubic} (hF : F.Separable) (T : ℝ) (f : Campana.Form) :
    0 ≤ normCount hF T f :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma formCoeff_nonneg {F : BinaryCubic} (hF : F.Separable) (f : Campana.Form) :
    0 ≤ formCoeff hF f := by
  unfold formCoeff
  split_ifs
  · exact (strPkg_spec hF).2.1 f.a
  · exact le_rfl

private lemma per_label_error {F : BinaryCubic} (hF : F.Separable) {T : ℝ} (hT : 1 ≤ T)
    (f : Campana.Form) (hf : (f.weight : ℝ) ≤ T) :
    |normCount hF T f - formCoeff hF f| ≤ cStr hF / T ^ 4 := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hc_pos : 0 < cStr hF := (strPkg_spec hF).1
  by_cases hline : f.b = 1 ∧ f.c = 1
  · have hfa1 : 1 ≤ f.a := f.ha
    have hfa_le : (f.a : ℝ) ≤ T := by rwa [← form_weight_eq_a hline]
    have hB1 : 1 ≤ T ^ htPow hF := one_le_pow₀ hT
    have hsqrt : Real.sqrt (T ^ htPow hF) = (T ^ radPow hF) ^ 2 := by
      have hsq : T ^ htPow hF = ((T ^ radPow hF) ^ 2) ^ 2 := by unfold htPow; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hrpow38 : (T ^ htPow hF) ^ (3 / 8 : ℝ) = (T ^ (kStr hF + 4)) ^ 3 := by
      have h4 : T ^ htPow hF = (T ^ radPow hF) ^ (4 : ℕ) := by unfold htPow; ring
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (3 / 8 : ℝ) = (3 / 2 : ℝ) by norm_num]
      exact Campana.power_scale (kStr hF) hT
    have herr := (strPkg_spec hF).2.2.1 hfa1 hB1
    rw [hsqrt, hrpow38] at herr
    have hden_pos : 0 < (T ^ radPow hF) ^ 2 := by positivity
    have hfc : formCoeff hF f = strCoeff hF f.a := by
      unfold formCoeff; simp only [hline, and_self, ↓reduceIte]
    unfold normCount
    rw [hfc, formStratum_eq_stratum F _ hline, div_sub' hden_pos.ne',
      mul_comm ((T ^ radPow hF) ^ 2) (strCoeff hF f.a), abs_div, abs_of_pos hden_pos]
    have hnum_le :
        cStr hF * (f.a : ℝ) ^ kStr hF * (T ^ (kStr hF + 4)) ^ 3 ≤
          cStr hF * T ^ kStr hF * (T ^ (kStr hF + 4)) ^ 3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg f.a) hfa_le _) hc_pos.le)
        (by positivity)
    calc |(#(stratum F (T ^ htPow hF) f.a) : ℝ) - strCoeff hF f.a * (T ^ radPow hF) ^ 2| /
            (T ^ radPow hF) ^ 2
      _ ≤ (cStr hF * T ^ kStr hF * (T ^ (kStr hF + 4)) ^ 3) / (T ^ radPow hF) ^ 2 :=
            div_le_div_of_nonneg_right (herr.trans hnum_le) hden_pos.le
      _ = cStr hF / T ^ 4 := by
            unfold radPow
            rw [mul_assoc (cStr hF)]
            simp only [← pow_mul, ← pow_add]
            have hexp : 2 * (kStr hF + 4) * 2 = (kStr hF + (kStr hF + 4) * 3) + 4 := by ring
            rw [hexp]
            field_simp
            simp only [pow_add]
  · have hfc : formCoeff hF f = 0 := by
      unfold formCoeff; simp only [hline, ↓reduceIte]
    unfold normCount
    rw [hfc, formStratum_eq_empty F _ hline]
    simp only [card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    positivity

private lemma small_labels_error {F : BinaryCubic} (hF : F.Separable)
    {T : ℝ} {S : Finset Campana.Form} (hT : 1 ≤ T)
    (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, |normCount hF T f - formCoeff hF f| ≤ cStr hF / T := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hc_pos : 0 < cStr hF := (strPkg_spec hF).1
  refine (sum_le_sum fun f hf => per_label_error hF hT f (hS f hf)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc (#S : ℝ) * (cStr hF / T ^ 4)
    _ ≤ T ^ 3 * (cStr hF / T ^ 4) :=
          mul_le_mul_of_nonneg_right (Campana.labels_bound hT hS) (by positivity)
    _ = cStr hF / T := by field_simp

private lemma large_labels_tail {F : BinaryCubic} (hF : F.Separable) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ T D : ℝ, 1 ≤ T → 1 ≤ D → ∀ S : Finset Campana.Form,
        (∀ f ∈ S, D ≤ (f.weight : ℝ)) →
          ∑ f ∈ S, normCount hF T f ≤ C_tail * T ^ (1 / 4 : ℝ) / D ^ (1 / 2 : ℝ) := by
  have hht_pos : (0 : ℝ) < (htPow hF : ℝ) := Nat.cast_pos.mpr (htPow_pos hF)
  let ε : ℝ := 1 / (4 * (htPow hF : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C_tail, hC_tail, htail⟩ := tail_bound hF hε
  refine ⟨C_tail, hC_tail, fun T D hT hD S hS => ?_⟩
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  let B : ℝ := T ^ htPow hF
  have hB1 : 1 ≤ B := one_le_pow₀ hT
  have hdisj : (S : Set Campana.Form).PairwiseDisjoint (formStratum F B) :=
    fun f1 _ f2 _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 =>
      hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  have hsub : S.biUnion (formStratum F B) ⊆
      (positiveSquareful F B).filter (fun p => D ≤ (resRoot (F.eval p).natAbs : ℝ)) := by
    intro p hp
    obtain ⟨f, hfS, hpf⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpC, hlab⟩ := mem_filter.mp hpf
    have hline : f.b = 1 ∧ f.c = 1 :=
      ⟨(congrArg Campana.Form.b hlab).symm, (congrArg Campana.Form.c hlab).symm⟩
    have ha : resRoot (F.eval p).natAbs = f.a := congrArg Campana.Form.a hlab
    have hw : f.weight = resRoot (F.eval p).natAbs := (form_weight_eq_a hline).trans ha.symm
    exact mem_filter.mpr ⟨hpC, by rw [← hw]; exact hS f hfS⟩
  have hcard_nat :
      ∑ f ∈ S, #(formStratum F B f) ≤
        #((positiveSquareful F B).filter (fun p => D ≤ (resRoot (F.eval p).natAbs : ℝ))) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_real :
      (∑ f ∈ S, (#(formStratum F B f) : ℝ)) ≤
        C_tail * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2) := by
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr hcard_nat).trans (htail B D hB1 hD)
  have hB_scale : B ^ ((1 : ℝ) / 2 + ε) = (T ^ radPow hF) ^ 2 * T ^ (1 / 4 : ℝ) := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    have hexp : (htPow hF : ℝ) * ((1 : ℝ) / 2 + ε) =
        ((2 * radPow hF : ℕ) : ℝ) + (1 / 4 : ℝ) := by
      dsimp [ε]
      have hne : (htPow hF : ℝ) ≠ 0 := hht_pos.ne'
      have hht_eq : (htPow hF : ℝ) = 4 * (radPow hF : ℝ) := by unfold htPow; push_cast; ring
      field_simp
      rw [hht_eq]
      push_cast; ring
    rw [hexp, Real.rpow_add hT_pos, Real.rpow_natCast, mul_comm 2 (radPow hF), pow_mul]
  have hden_pos : 0 < (T ^ radPow hF) ^ 2 := by positivity
  unfold normCount
  rw [← Finset.sum_div]
  calc (∑ f ∈ S, (#(formStratum F B f) : ℝ)) / (T ^ radPow hF) ^ 2
    _ ≤ (C_tail * B ^ ((1 : ℝ) / 2 + ε) / D ^ ((1 : ℝ) / 2)) / (T ^ radPow hF) ^ 2 :=
          div_le_div_of_nonneg_right hcard_real hden_pos.le
    _ = C_tail * T ^ (1 / 4 : ℝ) / D ^ (1 / 2 : ℝ) := by
          rw [hB_scale]; field_simp

private lemma finite_variation {F : BinaryCubic} (hF : F.Separable) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Campana.Form,
      ∑ f ∈ S, |normCount hF T f - formCoeff hF f| ≤ K * T ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_tail, hC_tail, hlarge⟩ := large_labels_tail hF
  have hcomp : Campana.Comparison (normCount hF) (formCoeff hF)
      (cStr hF) C_tail (1 / 4 : ℝ) (1 / 2 : ℝ) :=
    ⟨normCount_nonneg hF, formCoeff_nonneg hF, (strPkg_spec hF).1, hC_tail,
     by norm_num, by norm_num, fun hT hS => small_labels_error hF hT hS, hlarge⟩
  have hfin := hcomp.finite (σ := 0) le_rfl (by norm_num)
  simpa only [Real.rpow_zero, one_mul,
    show (0 : ℝ) + 1 / 4 - 1 / 2 = -(1 / 4 : ℝ) by norm_num] using hfin

private lemma summable_formCoeff {F : BinaryCubic} (hF : F.Separable) :
    Summable (formCoeff hF) := by
  obtain ⟨K, hK, hvar⟩ := finite_variation hF
  apply summable_of_sum_le (formCoeff_nonneg hF) (c := (#(positiveSquareful F 1) : ℝ) + K)
  intro S
  have h1 := hvar 1 le_rfl S
  rw [Real.one_rpow, mul_one] at h1
  have hhas : HasSum (fun f : Campana.Form => (#(formStratum F 1 f) : ℝ))
      (#(positiveSquareful F 1) : ℝ) :=
    Campana.fiberwise_hasSum (positiveSquareful F 1) (labelOf F)
  have hm1 : ∑ f ∈ S, normCount hF 1 f ≤ (#(positiveSquareful F 1) : ℝ) := by
    have heq : ∀ f, normCount hF 1 f = (#(formStratum F 1 f) : ℝ) := fun f => by
      unfold normCount; simp
    simp_rw [heq]
    exact hhas.summable.sum_le_tsum S (fun _ _ => Nat.cast_nonneg _) |>.trans_eq hhas.tsum_eq
  have htri : ∑ f ∈ S, formCoeff hF f ≤
      ∑ f ∈ S, normCount hF 1 f + ∑ f ∈ S, |normCount hF 1 f - formCoeff hF f| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    have := neg_le_abs (normCount hF 1 f - formCoeff hF f)
    linarith
  linarith

/-- Leading asymptotic density constant `c(F)` for squareful values of `F` on `ℙ¹(ℚ)`,
defined as the sum of fixed-residual stratum densities. -/
def constant (F : BinaryCubic) : ℝ :=
  if hF : F.Separable then ∑' f : Campana.Form, formCoeff hF f else 0

theorem constant_nonneg (F : BinaryCubic) : 0 ≤ constant F := by
  unfold constant
  split_ifs with hF
  · exact tsum_nonneg (formCoeff_nonneg hF)
  · exact le_rfl

private lemma total_scaled_error {F : BinaryCubic} (hF : F.Separable) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      |(#(positiveSquareful F (T ^ htPow hF)) : ℝ) / (T ^ radPow hF) ^ 2 - constant F| ≤
        K * T ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K, hK, hvar⟩ := finite_variation hF
  refine ⟨K, hK, fun T hT => ?_⟩
  have hconst : constant F = ∑' f : Campana.Form, formCoeff hF f := by
    unfold constant; simp only [hF, ↓reduceDIte]
  have hstr : HasSum (fun f : Campana.Form => (#(formStratum F (T ^ htPow hF) f) : ℝ))
      (#(positiveSquareful F (T ^ htPow hF)) : ℝ) :=
    Campana.fiberwise_hasSum (positiveSquareful F (T ^ htPow hF)) (labelOf F)
  have hdiff := (hstr.div_const ((T ^ radPow hF) ^ 2)).sub (summable_formCoeff hF).hasSum
  rw [hconst, ← hdiff.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hdiff.summable.norm).trans ?_
  have hbound : ∀ S : Finset Campana.Form,
      ∑ f ∈ S, ‖(#(formStratum F (T ^ htPow hF) f) : ℝ) / (T ^ radPow hF) ^ 2 -
        formCoeff hF f‖ ≤ K * T ^ (-(1 / 4 : ℝ)) := fun S => by
    simpa only [Real.norm_eq_abs, normCount] using hvar T hT S
  exact Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hbound

/-- **Power-saving counting formula for squareful values of separable binary cubic forms**:
For every separable integer binary cubic form `F`, there exist `δ > 0` and `K > 0` such that
`|#(squarefulPoints F B) - constant F * √B| ≤ K * B^(1/2 - δ)` for all `B ≥ 1`, with
`constant F ≥ 0` (`constant_nonneg`) and `0 < constant F` if and only if a qualifying coprime point
exists (`constant_pos_iff`). -/
theorem power_saving {F : BinaryCubic} (hF : F.Separable) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(squarefulPoints F B) : ℝ) - constant F * Real.sqrt B| ≤
        K * B ^ ((1 : ℝ) / 2 - δ) := by
  obtain ⟨K, hK, htot⟩ := total_scaled_error hF
  have hht : 0 < htPow hF := htPow_pos hF
  have hht_r : (0 : ℝ) < (htPow hF : ℝ) := Nat.cast_pos.mpr hht
  let δ : ℝ := (htPow hF : ℝ)⁻¹ * (1 / 4 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, K, hK, fun B hB => ?_⟩
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  let T : ℝ := B ^ ((htPow hF : ℝ)⁻¹)
  have hT1 : 1 ≤ T := Real.one_le_rpow hB (by positivity)
  have hThP : T ^ htPow hF = B := Real.rpow_inv_natCast_pow hB_pos.le hht.ne'
  have hTrad : (T ^ radPow hF) ^ 2 = Real.sqrt B := by
    dsimp [T]
    rw [← pow_mul, ← Real.rpow_mul_natCast hB_pos.le, Real.sqrt_eq_rpow]
    congr 1
    unfold htPow
    have hrad_ne : (radPow hF : ℝ) ≠ 0 := (Nat.cast_pos.mpr (radPow_pos hF)).ne'
    push_cast; field_simp; ring
  have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have he := htot T hT1
  rw [hThP, hTrad, ← card_squarefulPoints_eq_positive F B,
    div_sub' hsqrt_pos.ne', mul_comm (Real.sqrt B) (constant F),
    abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos] at he
  refine he.trans_eq ?_
  dsimp [T, δ]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le, mul_assoc,
    ← Real.rpow_add hB_pos, mul_neg, add_comm, sub_eq_add_neg]

/-- **Normalized limit for squareful values of separable binary cubic forms**:
For every separable integer binary cubic form `F`, `#(squarefulPoints F B) / √B → constant F`
as `B → ∞`. -/
theorem asymptotic {F : BinaryCubic} (hF : F.Separable) :
    Tendsto (fun B : ℝ => (#(squarefulPoints F B) : ℝ) / Real.sqrt B) atTop (𝓝 (constant F)) := by
  obtain ⟨δ, hδ, K, _, hsav⟩ := power_saving hF
  have hsav' : ∀ B : ℝ, 1 ≤ B →
      |(#(squarefulPoints F B) : ℝ) - constant F * B ^ ((1 : ℝ) / 2)| ≤
        K * B ^ ((1 : ℝ) / 2 - δ) := fun B hB => by
    simpa only [Real.sqrt_eq_rpow] using hsav B hB
  have hlim := Campana.limit_of_saving hδ hsav'
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B _
  rw [Real.sqrt_eq_rpow]

/-- **Positivity criterion for `constant F`**:
For every separable integer binary cubic form `F`, `0 < constant F` holds if and only if there
exists at least one primitive integer pair `p = (x, y) ∈ ℤ²` (`IsCoprime x y`) with `F(x, y) ≠ 0`
and `|F(x, y)|` squareful (`Campana.Full 2 (F.eval p).natAbs`). Because `F(-x, -y) = -F(x, y)` is
homogeneous of odd degree `3`, existence of such a coprime pair is equivalent to existence of a
canonical projective representative in `squarefulPoints F B` for sufficiently large `B`. -/
theorem constant_pos_iff {F : BinaryCubic} (hF : F.Separable) :
    0 < constant F ↔
      ∃ p : ℤ × ℤ, IsCoprime p.1 p.2 ∧ F.eval p ≠ 0 ∧ Campana.Full 2 (F.eval p).natAbs := by
  have hconst : constant F = ∑' f : Campana.Form, formCoeff hF f := by
    unfold constant; simp only [hF, ↓reduceDIte]
  rw [hconst]
  constructor
  · intro hpos
    have hex_f : ∃ f : Campana.Form, 0 < formCoeff hF f := by
      by_contra! hall
      have hzero : ∀ f, formCoeff hF f = 0 := fun f =>
        le_antisymm (hall f) (formCoeff_nonneg hF f)
      simp [hzero] at hpos
    obtain ⟨f, hf_pos⟩ := hex_f
    unfold formCoeff at hf_pos
    split_ifs at hf_pos with hline
    · obtain ⟨B0, _, p, hp⟩ := ((strPkg_spec hF).2.2.2 f.ha).mp hf_pos
      obtain ⟨hcop, _, hfp_pos, hfull⟩ := mem_positiveSquareful.mp (mem_filter.mp hp).1
      exact ⟨p, hcop, hfp_pos.ne', hfull⟩
    · exact (lt_irrefl 0 hf_pos).elim
  · rintro ⟨p0, hcop0, hne0, hfull0⟩
    obtain ⟨p, hcop, hfp_pos, hfull⟩ :
        ∃ p : ℤ × ℤ, IsCoprime p.1 p.2 ∧ 0 < F.eval p ∧ Campana.Full 2 (F.eval p).natAbs := by
      rcases lt_trichotomy (F.eval p0) 0 with hlt | h0 | hgt
      · obtain ⟨u, v, huv⟩ := hcop0
        have hcop_neg : IsCoprime (-p0.1) (-p0.2) := ⟨-u, -v, by linear_combination huv⟩
        have hev_neg : 0 < F.eval (-p0.1, -p0.2) := by rw [F.eval_neg]; omega
        have habs : (F.eval (-p0.1, -p0.2)).natAbs = (F.eval p0).natAbs := by
          rw [F.eval_neg, Int.natAbs_neg]
        exact ⟨(-p0.1, -p0.2), hcop_neg, hev_neg, habs ▸ hfull0⟩
      · exact (hne0 h0).elim
      · exact ⟨p0, hcop0, hgt, hfull0⟩
    let B0 : ℝ := max 1 (height p : ℝ)
    have hB0 : 1 ≤ B0 := le_max_left _ _
    let d0 : ℕ := resRoot (F.eval p).natAbs
    have hd0 : 1 ≤ d0 := resRoot_pos _
    have hp_str : p ∈ stratum F B0 d0 :=
      mem_filter.mpr ⟨mem_positiveSquareful.mpr ⟨hcop, le_max_right _ _, hfp_pos, hfull⟩, rfl⟩
    have hc_pos : 0 < strCoeff hF d0 :=
      ((strPkg_spec hF).2.2.2 hd0).mpr ⟨B0, hB0, ⟨p, hp_str⟩⟩
    let f0 : Campana.Form := ⟨d0, 1, 1, hd0, Nat.zero_lt_one, Nat.zero_lt_one⟩
    have hf0_pos : 0 < formCoeff hF f0 := by
      unfold formCoeff; simp only [f0, and_self, ↓reduceIte]; exact hc_pos
    exact lt_of_lt_of_le hf0_pos
      ((summable_formCoeff hF).le_tsum f0 fun f _ => formCoeff_nonneg hF f)

theorem constant_eq_zero_of_not_separable {F : BinaryCubic} (hF : ¬ F.Separable) :
    constant F = 0 := by
  unfold constant; simp [hF]

end BinaryCubicCampana
