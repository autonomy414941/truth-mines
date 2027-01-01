module

public import TruthMines.Results.YangMills4DMassGap.BondPlaquetteSchur

/-! Exact bond-plane comparison for character-normalized, variable
plaquette couplings. The crossing exponent and its omitted local
normalization constants are both restored in the actual partition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private def BondNegPlaquette (M : ℕ) (p : Plaquette4D L) : Prop :=
  ¬ IsCrossingPlaquette M p ∧ ¬ IsLinkPosPlaquette M p

private instance (M : ℕ) : DecidablePred (BondNegPlaquette (L := L) M) :=
  fun p => inferInstanceAs (Decidable (¬ IsCrossingPlaquette M p ∧ ¬ IsLinkPosPlaquette M p))

omit [∀ i, NeZero (L i)] in
private theorem bondPos_not_crossing {M : ℕ} {p : Plaquette4D L}
    (hp : IsLinkPosPlaquette M p) : ¬ IsCrossingPlaquette M p := by
  rintro ⟨h, ht⟩
  unfold IsLinkPosPlaquette at hp
  simp only [h, ↓reduceIte] at hp
  omega

private theorem bondNeg_iff_reflect_pos {M : ℕ} (heven : L 0 = 2 * M) (hM : 2 ≤ M)
    (p : Plaquette4D L) :
    BondNegPlaquette M p ↔ IsLinkPosPlaquette M (linkReflectPlaquette p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [BondNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, ↓reduceIte, true_and, siteReflect, Function.update_self]
    by_cases h0 : (x 0).val = 0
    · have hx0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h0, Nat.cast_zero]
      simp [hx0]
    · rw [zmod_val_neg_of_pos (by omega)]
      omega
  · simp only [BondNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, hμ, ↓reduceIte, false_and, not_false_eq_true, true_and,
      linkReflectSite_time_val (by omega : 2 ≤ L 0)]
    split_ifs with h0 h1 <;> omega

private theorem bondPos_edge_supported {M : ℕ} (heven : L 0 = 2*M)
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) (i : Fin 4) :
    IsLinkPosHalf M (plaquetteEdge p i) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hsν : ((shiftSite x ν) 0).val = (x 0).val := by
    simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
  by_cases hμ : μ = 0
  · subst μ
    have hx : 1 ≤ (x 0).val ∧ (x 0).val < M := hp
    have hs0 : ((shiftSite x 0) 0).val = (x 0).val + 1 := by
      have hcast : (shiftSite x 0) 0 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        simp only [shiftSite, Function.update_self, Nat.cast_add, Nat.cast_one]
        rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    fin_cases i <;> simp [plaquetteEdge, IsLinkPosHalf, hν, hsν, hs0, hx]
    all_goals omega
  · have hx : 1 ≤ (x 0).val ∧ (x 0).val ≤ M := by
      simpa [IsLinkPosPlaquette, hμ] using hp
    have hsμ : ((shiftSite x μ) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hμ)]
    fin_cases i <;> simp [plaquetteEdge, IsLinkPosHalf, hμ, hν, hsν, hsμ, hx]

private theorem bond_prod_split (M : ℕ) (f : Plaquette4D L → ℝ) :
    (∏ p : Plaquette4D L, f p) =
      (∏ p ∈ Finset.univ.filter (IsCrossingPlaquette M), f p) *
      (∏ p ∈ Finset.univ.filter (IsLinkPosPlaquette M), f p) *
      (∏ p ∈ Finset.univ.filter (BondNegPlaquette M), f p) := by
  let C := Finset.univ.filter (IsCrossingPlaquette M (L := L))
  let P := Finset.univ.filter (IsLinkPosPlaquette M (L := L))
  let N := Finset.univ.filter (BondNegPlaquette M (L := L))
  have hu : (C ∪ P) ∪ N = Finset.univ := by
    ext p
    simp [C, P, N, BondNegPlaquette]
    tauto
  have hCP : Disjoint C P := Finset.disjoint_left.mpr fun p hp hq =>
    bondPos_not_crossing (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2
  have hCPN : Disjoint (C ∪ P) N := Finset.disjoint_left.mpr fun p hp hq => by
    rcases Finset.mem_union.mp hp with hc | hp
    · exact (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hc).2
    · exact (Finset.mem_filter.mp hq).2.2 (Finset.mem_filter.mp hp).2
  change _ = (∏ p ∈ C, f p) * (∏ p ∈ P, f p) * (∏ p ∈ N, f p)
  rw [← Finset.prod_union hCP, ← Finset.prod_union hCPN, hu]

/-- The ratio of character-normalized plaquette factors on the positive
half torus, relative to the constant reference coupling. -/
def bondHalfRatio (M : ℕ) (b : ℝ) (s : Plaquette4D L → ℝ) (U : GaugeConfig 2 L) : ℝ :=
  ∏ p ∈ Finset.univ.filter (IsLinkPosPlaquette M),
    normalizedPlaquetteFactor (s p) U p / normalizedPlaquetteFactor b U p

theorem continuous_bondHalfRatio (M : ℕ) {b : ℝ} (hb : 0 ≤ b) (s : Plaquette4D L → ℝ) :
    Continuous (bondHalfRatio M b s) :=
  continuous_finsetProd _ fun p _ => (continuous_normalizedPlaquetteFactor (s p) p).div
    (continuous_normalizedPlaquetteFactor b p) (fun U => (normalizedPlaquetteFactor_pos hb U p).ne')

private theorem bondHalfRatio_gauge (M : ℕ) (b : ℝ) (s : Plaquette4D L → ℝ)
    (g : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    bondHalfRatio M b s (gaugeTransform g U) = bondHalfRatio M b s U := by
  simp [bondHalfRatio, normalizedPlaquetteFactor, wilsonPlaquetteKernel, halfTrace,
    trace_plaquetteHolonomy_gaugeTransform]

private theorem bondHalfRatio_supported {M : ℕ} (heven : L 0 = 2*M)
    (b : ℝ) (s : Plaquette4D L → ℝ) (U V : GaugeConfig 2 L)
    (h : ∀ e, IsLinkPosHalf M e → U e = V e) :
    bondHalfRatio M b s U = bondHalfRatio M b s V := by
  unfold bondHalfRatio
  apply Finset.prod_congr rfl
  intro p hp
  simp only [normalizedPlaquetteFactor, plaquetteHolonomy_eq_of_edge_agreement p
    (fun i => h _ (bondPos_edge_supported heven (Finset.mem_filter.mp hp).2 i))]

/-- Join the two reflected halves and leave actual crossing couplings c
unchanged. -/
def bondPlaquettePatch (M : ℕ) (c s t : Plaquette4D L → ℝ) (p : Plaquette4D L) : ℝ :=
  if IsCrossingPlaquette M p then c p else
    if IsLinkPosPlaquette M p then s p else t (linkReflectPlaquette p)

/-- The crossing attenuation parameter is relative to the positive reference
coupling b. It yields the exact coupling b(1-t_p)=c_p. -/
def bondCrossParameter (M : ℕ) (b : ℝ) (c : Plaquette4D L → ℝ) :
    CrossingPlaqSub M L → ℝ :=
  fun p => 1 - c p.1 / b

/-- The action constants and character normalizers on the crossing faces. -/
def bondCrossNormalizer (M : ℕ) (b : ℝ) (c : Plaquette4D L → ℝ) : ℝ :=
  ∏ p : CrossingPlaqSub M L,
    Real.exp (b - c p.1) * wilsonCharacterCoeff 0 b / wilsonCharacterCoeff 0 (c p.1)

omit [∀ i, NeZero (L i)] in
private theorem normalizedFactor_ratio {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    normalizedPlaquetteFactor a U p / normalizedPlaquetteFactor b U p =
      (Real.exp (b-a) * wilsonCharacterCoeff 0 b / wilsonCharacterCoeff 0 a) *
        Real.exp ((a-b) * halfTrace (plaquetteHolonomy U p)) := by
  unfold normalizedPlaquetteFactor wilsonPlaquetteKernel
  have h : (Real.exp (-a * (1 - halfTrace (plaquetteHolonomy U p))) /
      wilsonCharacterCoeff 0 a) /
      (Real.exp (-b * (1 - halfTrace (plaquetteHolonomy U p))) / wilsonCharacterCoeff 0 b) =
      (wilsonCharacterCoeff 0 b / wilsonCharacterCoeff 0 a) *
        (Real.exp (-a * (1 - halfTrace (plaquetteHolonomy U p))) /
          Real.exp (-b * (1 - halfTrace (plaquetteHolonomy U p)))) := by
    field_simp [(trivialWilsonCoeff_pos hb).ne', (trivialWilsonCoeff_pos ha).ne',
      (Real.exp_pos _).ne']
  rw [h, ← Real.exp_sub]
  rw [show -a*(1-halfTrace (plaquetteHolonomy U p)) - (-b*(1-halfTrace (plaquetteHolonomy U p))) =
    (b-a) + (a-b)*halfTrace (plaquetteHolonomy U p) by ring, Real.exp_add]
  ring

private theorem crossRatio_eq {M : ℕ} {b : ℝ} (hb : 0 < b)
    (c : Plaquette4D L → ℝ) (hc : ∀ p, 0 ≤ c p) (U : GaugeConfig 2 L) :
    (∏ p ∈ Finset.univ.filter (IsCrossingPlaquette M),
      normalizedPlaquetteFactor (c p) U p / normalizedPlaquetteFactor b U p) =
      bondCrossNormalizer M b c * bondCrossAttenuation b (bondCrossParameter M b c) U := by
  rw [← Finset.prod_subtype_eq_prod_filter (p := IsCrossingPlaquette M), Finset.subtype_univ]
  simp_rw [normalizedFactor_ratio hb.le (hc _), Finset.prod_mul_distrib]
  unfold bondCrossNormalizer bondCrossAttenuation
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold bondCrossParameter halfTrace
  field_simp [hb.ne']
  ring

private theorem bond_product_eq_patch {M : ℕ} (heven : L 0 = 2*M) (hM : 2 ≤ M)
    {b : ℝ} (hb : 0 < b) (c s t : Plaquette4D L → ℝ)
    (hc : ∀ p, 0 ≤ c p) (U : GaugeConfig 2 L) :
    normalizedPlaquetteProduct (bondPlaquettePatch M c s t) U =
      normalizedPlaquetteProduct (fun _ => b) U *
        (bondCrossNormalizer M b c *
          (bondCrossAttenuation b (bondCrossParameter M b c) U *
            (bondHalfRatio M b t (linkReflectConfig U) * bondHalfRatio M b s U))) := by
  have hRatio : normalizedPlaquetteProduct (bondPlaquettePatch M c s t) U =
      normalizedPlaquetteProduct (fun _ => b) U *
        (∏ p : Plaquette4D L, normalizedPlaquetteFactor (bondPlaquettePatch M c s t p) U p /
          normalizedPlaquetteFactor b U p) := by
    unfold normalizedPlaquetteProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    field_simp [(normalizedPlaquetteFactor_pos hb.le U p).ne']
  rw [hRatio, bond_prod_split M]
  have hC : (∏ p ∈ Finset.univ.filter (IsCrossingPlaquette M),
      normalizedPlaquetteFactor (bondPlaquettePatch M c s t p) U p / normalizedPlaquetteFactor b U p) =
      bondCrossNormalizer M b c * bondCrossAttenuation b (bondCrossParameter M b c) U := by
    rw [← crossRatio_eq hb c hc U]
    apply Finset.prod_congr rfl
    intro p hp
    rw [bondPlaquettePatch, ite_eq_left (Finset.mem_filter.mp hp).2]
  have hP : (∏ p ∈ Finset.univ.filter (IsLinkPosPlaquette M),
      normalizedPlaquetteFactor (bondPlaquettePatch M c s t p) U p / normalizedPlaquetteFactor b U p) =
      bondHalfRatio M b s U := by
    unfold bondHalfRatio
    apply Finset.prod_congr rfl
    intro p hp
    rw [bondPlaquettePatch, ite_eq_right (bondPos_not_crossing (Finset.mem_filter.mp hp).2),
      ite_eq_left (Finset.mem_filter.mp hp).2]
  have hN : (∏ p ∈ Finset.univ.filter (BondNegPlaquette M),
      normalizedPlaquetteFactor (bondPlaquettePatch M c s t p) U p / normalizedPlaquetteFactor b U p) =
      bondHalfRatio M b t (linkReflectConfig U) := by
    unfold bondHalfRatio
    refine Finset.prod_bij (fun p _ => linkReflectPlaquette p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (bondNeg_iff_reflect_pos heven hM p).mp (Finset.mem_filter.mp hp).2⟩
    · intro p _ q _ h
      simpa only [linkReflectPlaquette_involutive] using congrArg linkReflectPlaquette h
    · intro q hq
      refine ⟨linkReflectPlaquette q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        linkReflectPlaquette_involutive q⟩
      rw [bondNeg_iff_reflect_pos heven hM, linkReflectPlaquette_involutive]
      exact (Finset.mem_filter.mp hq).2
    · intro p hp
      rw [bondPlaquettePatch, ite_eq_right (Finset.mem_filter.mp hp).2.1,
        ite_eq_right (Finset.mem_filter.mp hp).2.2]
      simp only [normalizedPlaquetteFactor, wilsonPlaquetteKernel, halfTrace,
        plaquetteHolonomy_linkReflectConfig_re_trace, linkReflectPlaquette_involutive]
  rw [hC, hP, hN]
  ring

private theorem bond_partition_eq_pair {M : ℕ} (heven : L 0 = 2*M) (hM : 2 ≤ M)
    {b : ℝ} (hb : 0 < b) (c s t : Plaquette4D L → ℝ) (hc : ∀ p, 0 ≤ c p) :
    normalizedPlaquettePartition (bondPlaquettePatch M c s t) =
      (normalizedPlaquettePartition (L := L) (fun _ => b) * bondCrossNormalizer M b c) *
        bondPlaquettePair b (bondCrossParameter M b c) (bondHalfRatio M b t) (bondHalfRatio M b s) := by
  let K := bondCrossNormalizer M b c
  let d := wilsonCharacterCoeff 0 b ^ Fintype.card (Plaquette4D L)
  let q := fun U : GaugeConfig 2 L => bondCrossAttenuation b (bondCrossParameter M b c) U *
    (bondHalfRatio M b t (linkReflectConfig U) * bondHalfRatio M b s U)
  calc
    _ = ∫ U, K * (q U * boltzmannWeight b U / d) ∂configHaar 2 L := by
      unfold normalizedPlaquettePartition
      apply integral_congr_ae
      filter_upwards with U
      rw [bond_product_eq_patch heven hM hb c s t hc U, normalizedPlaquetteProduct_uniform]
      dsimp only [K, q, d]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_div, normalizedPlaquettePartition_uniform,
        bondPlaquettePair, wilsonExpectation]
      change _ = (partitionFunction 2 L b / d * K) *
        ((∫ U, q U * boltzmannWeight b U ∂configHaar 2 L) / partitionFunction 2 L b)
      field_simp [(partitionFunction_pos 2 L b).ne', (pow_pos (trivialWilsonCoeff_pos hb.le) _).ne']

/-- The bond-plane geometric-mean inequality for the actual normalized
patches, with arbitrary nonnegative crossing couplings. -/
theorem normalizedPlaquettePartition_bondPlaneComparison {M : ℕ}
    (heven : L 0 = 2*M) (hM : 2 ≤ M) {b : ℝ} (hb : 0 < b)
    (c s t : Plaquette4D L → ℝ) (hc : ∀ p, 0 ≤ c p) :
    normalizedPlaquettePartition (bondPlaquettePatch M c s t)^2 ≤
      normalizedPlaquettePartition (bondPlaquettePatch M c s s) *
      normalizedPlaquettePartition (bondPlaquettePatch M c t t) := by
  let K := normalizedPlaquettePartition (L := L) (fun _ => b) * bondCrossNormalizer M b c
  have ht (p : CrossingPlaqSub M L) : bondCrossParameter M b c p ≤ 1 := by
    unfold bondCrossParameter
    linarith [div_nonneg (hc p.1) hb.le]
  have h := bondPlaquettePair_sq_le heven hM hb.le (bondCrossParameter M b c) ht
    (continuous_bondHalfRatio M hb.le t) (continuous_bondHalfRatio M hb.le s)
    (bondHalfRatio_gauge M b t) (bondHalfRatio_gauge M b s)
    (bondHalfRatio_supported heven b t) (bondHalfRatio_supported heven b s)
  rw [bond_partition_eq_pair heven hM hb c s t hc, bond_partition_eq_pair heven hM hb c s s hc,
    bond_partition_eq_pair heven hM hb c t t hc]
  change (K * _)^2 ≤ (K * _) * (K * _)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg K)]

/-- The actual bond-plane comparison with an arbitrary input field. -/
theorem normalizedPlaquettePartition_bondPlaneReflect {M : ℕ}
    (heven : L 0 = 2*M) (hM : 2 ≤ M) {b : ℝ} (hb : 0 < b)
    (s : Plaquette4D L → ℝ) (hs : ∀ p, 0 ≤ s p) :
    normalizedPlaquettePartition s^2 ≤
      normalizedPlaquettePartition (bondPlaquettePatch M s s s) *
      normalizedPlaquettePartition (bondPlaquettePatch M s (s ∘ linkReflectPlaquette)
        (s ∘ linkReflectPlaquette)) := by
  have h := normalizedPlaquettePartition_bondPlaneComparison heven hM hb s s (s ∘ linkReflectPlaquette) hs
  have he : bondPlaquettePatch M s s (s ∘ linkReflectPlaquette) = s := by
    funext p
    by_cases hc : IsCrossingPlaquette M p <;> by_cases hp : IsLinkPosPlaquette M p <;>
      simp [bondPlaquettePatch, hc, hp, linkReflectPlaquette_involutive]
  rwa [he] at h

end TruthMines.Results.YangMills4DMassGap
