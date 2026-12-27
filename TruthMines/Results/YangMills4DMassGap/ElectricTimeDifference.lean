/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Witness
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedTranslations

/-!
# The cutoff cost of time differences

Subtracting the preceding time cell in a single insertion translates the test in that slot.
Differentiating the translated test against a fixed tempered distribution gives one power of
the mesh per difference, uniformly in the lattice law. No translation invariance is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.YangMills4DMassGap

open Filter MeasureTheory LineDeriv
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Wightman.EuclideanAnalytic.TestedDirectionTranslation
open scoped Topology SchwartzMap

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
variable {n : ℕ}

/-- Subtract the observation one time step earlier in the slots belonging to `s`. -/
def timeDiffSlots (s : Finset (Fin n)) (O : Fin n → C(LinkField G, ℂ)) (i : Fin n) :
    C(LinkField G, ℂ) :=
  if i ∈ s then O i - (O i).comp ⟨latticeTranslate (timeSite (-1) 0),
    continuous_latticeTranslate _⟩ else O i

private def backSlot (i : Fin n) (j : Fin n) : Schwinger.Euclidean4 :=
  if j = i then EuclideanSpace.single 0 (-1 : ℝ) else 0

private lemma sample_backSlot (i : Fin n) (x : Fin n → Schwinger.Euclidean4)
    {a : ℝ} (ha : 0 < a) :
    (fun μ : Fin 4 => ⌊(x + a • backSlot i) i μ / a⌋) =
      timeSite (-1) 0 + fun μ => ⌊x i μ / a⌋ := by
  funext μ
  by_cases h : μ = 0
  · subst μ
    simp [backSlot, timeSite, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ha.ne', add_div, add_comm]
    simpa [sub_eq_add_neg, add_comm] using Int.floor_sub_one (x i 0 / a)
  · simp [backSlot, timeSite, h, PiLp.add_apply, PiLp.smul_apply]

private lemma prod_sub_slot {A B C : Fin n → ℂ} (i : Fin n)
    (hi : A i = B i - C i) (h : ∀ j, j ≠ i → A j = B j ∧ C j = B j) :
    ∏ j, A j = (∏ j, B j) - ∏ j, C j := by
  have hA : ∏ j ∈ Finset.univ.erase i, A j = ∏ j ∈ Finset.univ.erase i, B j :=
    Finset.prod_congr rfl fun j hj => (h j (Finset.mem_erase.mp hj).1).1
  have hC : ∏ j ∈ Finset.univ.erase i, C j = ∏ j ∈ Finset.univ.erase i, B j :=
    Finset.prod_congr rfl fun j hj => (h j (Finset.mem_erase.mp hj).1).2
  have eq (D : Fin n → ℂ) := Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)
  rw [← eq A, ← eq B, ← eq C, hA, hC, hi, sub_mul]

variable [BorelSpace G] [SecondCountableTopology G]

private lemma correlation_timeDiff_insert (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Fin n → C(LinkField G, ℂ)) {a : ℝ} (ha : 0 < a)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : Fin n → Schwinger.Euclidean4) :
    latticeCorrelation μ (timeDiffSlots (insert i s) O) a id x =
      latticeCorrelation μ (timeDiffSlots s O) a id x -
      latticeCorrelation μ (timeDiffSlots s O) a id (x + a • backSlot i) := by
  have hint (y : Fin n → Schwinger.Euclidean4) :
      Integrable (fun u => ∏ j, timeDiffSlots s O j
        (latticeTranslate (fun ν => ⌊y j ν / a⌋) u)) μ := by
    have h := continuous_finsetProd (s := Finset.univ) (fun j _ =>
      (timeDiffSlots s O j).continuous.comp
        (continuous_latticeTranslate (fun ν => ⌊y j ν / a⌋)))
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [latticeCorrelation, id_eq]
  rw [← integral_sub (hint x) (hint (x + a • backSlot i))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply prod_sub_slot i
  · rw [sample_backSlot i x ha]
    simp [timeDiffSlots, hi, latticeTranslate_add]
  · intro j hj
    simp [timeDiffSlots, hj, backSlot]

private lemma schwinger_timeDiff_insert (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Fin n → C(LinkField G, ℂ)) {a : ℝ} (ha : 0 < a)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (f : Schwinger.Test n) :
    latticeSchwinger μ (timeDiffSlots (insert i s) O) a n id f =
      latticeSchwinger μ (timeDiffSlots s O) a n id f -
      latticeSchwinger μ (timeDiffSlots s O) a n id (f.compSubConstCLM ℂ (a • backSlot i)) := by
  let g := f.compSubConstCLM ℂ (a • backSlot i)
  let R := latticeCorrelation μ (timeDiffSlots s O) a id
  have hI (h : Schwinger.Test n) :=
    integrable_mul_latticeCorrelation μ (timeDiffSlots s O) a id h
  simp only [latticeSchwinger_apply]
  change (∫ x, f x * latticeCorrelation μ (timeDiffSlots (insert i s) O) a id x) =
    (∫ x, f x * R x) - ∫ x, g x * R x
  have shift := integral_add_right_eq_self (μ := volume) (fun x => g x * R x) (a • backSlot i)
  rw [← shift]
  refine Eq.trans ?_ (integral_sub (hI f) ((hI g).comp_add_right (a • backSlot i)))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [correlation_timeDiff_insert μ O ha hi, mul_sub, g, R, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]

private lemma tested_step (T : Schwinger.Test n →L[ℂ] ℂ) (v y : Fin n → Schwinger.Euclidean4)
    (f : Schwinger.Test n) {a C : ℝ} (ha : 0 < a)
    (h : ∀ z, ‖T ((∂_{v} f : Schwinger.Test n).compSubConstCLM ℂ z)‖ ≤ C) :
    ‖T (f.compSubConstCLM ℂ y) -
      T ((f.compSubConstCLM ℂ y).compSubConstCLM ℂ (a • v))‖ ≤ C * a := by
  let Ty := T.comp (SchwartzMap.compSubConstCLM ℂ y)
  have hb (t : ℝ) :
      ‖-Ty ((∂_{v} f : Schwinger.Test n).compSubConstCLM ℂ (t • v))‖ ≤ C := by
    simp only [Ty, norm_neg, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_comp]
    exact h _
  have est := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := a)
    (fun t _ => (tested_translation_hasDerivAt Ty f v t).hasDerivWithinAt)
    (fun t _ => hb t) a (Set.right_mem_Icc.mpr ha.le)
  rw [norm_sub_rev]
  simpa only [Ty, ContinuousLinearMap.comp_apply, zero_smul, SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply, SchwartzMap.compSubConstCLM_comp, add_comm y, sub_zero] using est

/-- For every fixed test one power of the mesh is gained at every differenced slot,
uniformly over all translates of the test, continuous observations and probability laws. -/
theorem norm_latticeSchwinger_timeDiffSlots (s : Finset (Fin n)) (f : Schwinger.Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
      (O : Fin n → C(LinkField G, ℂ)) (a : ℝ), 0 < a → ∀ y : Fin n → Schwinger.Euclidean4,
      ‖latticeSchwinger μ (timeDiffSlots s O) a n id (f.compSubConstCLM ℂ y)‖ ≤
        C * (∏ j, ‖O j‖) * a ^ s.card := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let _ := Schwinger.testVolumeHasTemperateGrowth n
    refine ⟨∫ x, ‖f x‖, integral_nonneg fun _ => norm_nonneg _, ?_⟩
    intro μ hμ O a ha y
    have he : timeDiffSlots ∅ O = O := by ext; simp [timeDiffSlots]
    rw [he, latticeSchwinger_apply, Finset.card_empty, pow_zero, mul_one]
    have hI := ((f.compSubConstCLM ℂ y).integrable (μ := volume)).norm.mul_const (∏ j, ‖O j‖)
    calc
      _ ≤ ∫ x, ‖f (x - y)‖ * ∏ j, ‖O j‖ := by
        refine norm_integral_le_of_norm_le hI (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        unfold latticeCorrelation
        simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := ∏ j, ‖O j‖)
          (f := fun u => ∏ j, O j (latticeTranslate (fun ν => ⌊x j ν / a⌋) u))
          (ae_of_all μ fun _ =>
          (norm_prod _ _).le.trans <| Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun _ _ => ContinuousMap.norm_coe_le_norm _ _)
      _ = _ := by rw [integral_mul_const, integral_sub_right_eq_self (fun x => ‖f x‖)]
  | @insert i s hi ih =>
    obtain ⟨C, hC, hb⟩ := ih (∂_{backSlot i} f)
    refine ⟨C, hC, ?_⟩
    intro μ hμ O a ha y
    rw [schwinger_timeDiff_insert μ O ha hi, Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc]
    exact tested_step (latticeSchwinger μ (timeDiffSlots s O) a n id) (backSlot i) y f ha
      (hb μ O a ha)

private def electricBase : C(LinkField (SUN 2), ℂ) :=
  ⟨fun u => (plaquettePlaneRaw (CompactGraph.sunUnitaryInclusion 2) 0 1 u : ℂ),
    Complex.continuous_ofReal.comp
      (continuous_plaquettePlaneRaw _ (CompactGraph.continuous_sunUnitaryInclusion 2) 0 1)⟩

/-- The observation and its reflected partner can occur with arbitrary signs and labels.
The estimate uses the actual sampling rule, even for tests meeting collision diagonals. -/
theorem norm_electric_word (f : Schwinger.Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (LinkField (SUN 2))) [IsProbabilityMeasure μ]
      (a : ℝ), 0 < a → ∀ {Label : Type} (O : Label → C(LinkField (SUN 2), ℂ))
      (w : Fin n → Label) (R : ℝ), 0 ≤ R →
      (∀ j, ∃ c : ℂ, ‖c‖ ≤ R ∧ ∀ u, O (w j) u = c * (electricTimeDiffSU2 u : ℂ)) →
      ‖latticeSchwinger μ O a n w f‖ ≤ C * (R * a) ^ n := by
  obtain ⟨C, hC, h⟩ := norm_latticeSchwinger_timeDiffSlots (G := SUN 2) Finset.univ f
  refine ⟨C * ‖electricBase‖ ^ n, by positivity, ?_⟩
  intro μ hμ a ha Label O w R hR hw
  choose c hc he using hw
  let P (i : Fin n) := c i • electricBase
  have hEq : latticeSchwinger μ O a n w f =
      latticeSchwinger μ (timeDiffSlots Finset.univ P) a n id f := by
    rw [latticeSchwinger_apply, latticeSchwinger_apply]
    have hop (j : Fin n) (u : LinkField (SUN 2)) :
        O (w j) u = timeDiffSlots Finset.univ P j u := by
      rw [he j]
      simp [timeDiffSlots, electricTimeDiffSU2, electricBase, P, mul_sub]
    simp only [latticeCorrelation, id_eq, hop]
  have hb := h μ P a ha 0
  simp only [SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply,
    Finset.card_univ, Fintype.card_fin] at hb
  have hp : ∏ j, ‖P j‖ ≤ (R * ‖electricBase‖) ^ n := by
    have hprod (j : Fin n) (_ : j ∈ Finset.univ) : ‖P j‖ ≤ R * ‖electricBase‖ := by
      rw [show P j = c j • electricBase from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) hprod
  rw [hEq]
  apply hb.trans
  calc
    _ ≤ C * (R * ‖electricBase‖) ^ n * a ^ n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The pure odd observation with an arbitrary real renormalization. -/
def scaledElectric (Z : ℕ → ℝ) (k : ℕ) (_ : Unit) : C(LinkField (SUN 2), ℂ) :=
  ⟨fun u => ((Z k * electricTimeDiffSU2 u : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.mul electricTimeDiffSU2.continuous)⟩

/-- The empty word has its usual normalization and each nonempty word vanishes. -/
def nullFamily (Label : Type) : Schwinger.Family Label :=
  latticeSchwinger (Measure.dirac (1 : LinkField (SUN 2)))
    (fun _ : Label => 0) 1

private lemma nullFamily_apply {Label : Type} (w : Fin n → Label) (f : Schwinger.Test n) :
    nullFamily Label n w f = if n = 0 then ∫ x, f x else 0 := by
  rw [nullFamily, latticeSchwinger_apply]
  cases n <;> simp [latticeCorrelation]

/-- Growth of the odd coefficient alone does not obstruct a doubled limit. If
`|Z| a → 0`, all positive-arity pairings tend to zero, including the mixed ones. -/
theorem hasReflectedDoubleOffDiagLimit_scaledElectric
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z : ℕ → ℝ) (φ : ℕ → ℕ)
    (hZ : Tendsto (fun k => |Z (φ k)| * a (φ k)) atTop (𝓝 0)) :
    HasReflectedDoubleOffDiagLimit (CompactGraph.sunUnitaryInclusion 2)
      (CompactGraph.continuous_sunUnitaryInclusion 2) hTr (scaledElectric Z) φ (nullFamily Unit) := by
  let _ := hTr.neZero
  let _ : Fact (Continuous (CompactGraph.sunUnitaryInclusion 2)) :=
    ⟨CompactGraph.continuous_sunUnitaryInclusion 2⟩
  refine ⟨nullFamily _, fun n w f _ => by rw [nullFamily_apply, nullFamily_apply], ?_⟩
  intro n w f _
  dsimp only
  rw [nullFamily_apply]
  cases n with
  | zero =>
    simp only [latticeSchwinger_apply, latticeCorrelation, Finset.univ_eq_empty,
      Finset.prod_empty, integral_const, probReal_univ, one_smul, mul_one, ite_true]
    exact tendsto_const_nhds
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    obtain ⟨C, _, h⟩ := norm_electric_word f
    apply squeeze_zero_norm _ (show Tendsto (fun k => C * (|Z (φ k)| * a (φ k))^(n+1))
      atTop (𝓝 0) from by simpa using (hZ.pow (n+1)).const_mul C)
    intro k
    refine h _ _ (hTr.mesh_pos _) _ _ _ (abs_nonneg _) ?_
    intro j
    cases w j with
    | inl l =>
      refine ⟨(Z (φ k) : ℂ), by simp, ?_⟩
      intro u
      simp [reflectedDoubleObs, scaledElectric]
    | inr l =>
      refine ⟨-(Z (φ k) : ℂ), by simp, ?_⟩
      intro u
      simp [reflectedDoubleObs, reflectedPartnerObs, scaledElectric, electricTimeDiffSU2_reflection]

/-- In particular the unrenormalized electric pairing cannot stay bounded away from zero,
even along a subsequence and even if the underlying laws change arbitrarily. -/
theorem tendsto_electricTimeDiffSU2 {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (h0 : Tendsto a atTop (𝓝 0)) (μ : ℕ → Measure (LinkField (SUN 2)))
    [∀ k, IsProbabilityMeasure (μ k)] (hn : n ≠ 0) (f : Schwinger.Test n) :
    Tendsto (fun k => latticeSchwinger (μ k)
      (fun _ : Unit => ⟨fun u => (electricTimeDiffSU2 u : ℂ),
        Complex.continuous_ofReal.comp electricTimeDiffSU2.continuous⟩)
      (a k) n (fun _ => ()) f) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := norm_electric_word f
  refine squeeze_zero_norm (fun k => h (μ k) (a k) (ha k) _ _ 1 zero_le_one ?_)
    (by simpa [zero_pow hn] using (h0.pow n).const_mul C)
  exact fun _ => ⟨1, by simp, fun u => (one_mul _).symm⟩

/-- Every allowed trajectory has an unbounded renormalization for which the nonzero,
odd gauge-invariant observation still has a joint reflected limit. -/
theorem exists_unbounded_scaledElectric
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop atTop ∧
      HasReflectedDoubleOffDiagLimit (CompactGraph.sunUnitaryInclusion 2)
        (CompactGraph.continuous_sunUnitaryInclusion 2) hTr (scaledElectric Z) id (nullFamily Unit) := by
  have hp (k : ℕ) := Real.sqrt_pos.mpr (hTr.mesh_pos k)
  have hz : Tendsto (fun k => Real.sqrt (a k)) atTop (𝓝 0) := by
    simpa using hTr.mesh_zero.sqrt
  refine ⟨fun k => (Real.sqrt (a k))⁻¹, ?_,
    hasReflectedDoubleOffDiagLimit_scaledElectric hTr _ id ?_⟩
  · exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz, Eventually.of_forall hp⟩)
  · apply hz.congr
    intro k
    simp only [id_eq, abs_of_pos (inv_pos.mpr (hp k))]
    calc
      _ = (Real.sqrt (a k))⁻¹ * (Real.sqrt (a k) * Real.sqrt (a k)) :=
        (inv_mul_cancel_left₀ (hp k).ne' _).symm
      _ = _ := by rw [← sq, Real.sq_sqrt (hTr.mesh_pos k).le]

end TruthMines.Results.YangMills4DMassGap
