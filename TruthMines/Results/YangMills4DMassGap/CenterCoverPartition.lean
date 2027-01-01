/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Statement
public import TruthMines.Results.YangMills4DMassGap.CenterCoverSectorSum
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Actual covering partition identity

A finite central covering is given by its continuous surjective group
homomorphism and the true finite central coefficient group. The twist is
inserted in each Wilson plaquette holonomy; the integration is over the
original product Haar measure of the cover.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set
open scoped BigOperators Matrix

variable {A : Type*} [AddCommGroup A] {L : Fin 4 → ℕ}

/-- Multiplicative central insertion with additively written coefficients. -/
def centralAct {H : Type} [Group H] (j : Multiplicative A →* H) (a : A) (g : H) : H :=
  j (Multiplicative.ofAdd a) * g

theorem centralAct_mul {H : Type} [Group H] (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (a b : A) (g h : H) :
    centralAct j a g * centralAct j b h = centralAct j (a+b) (g*h) := by
  unfold centralAct
  rw [show Multiplicative.ofAdd (a+b) = Multiplicative.ofAdd a * Multiplicative.ofAdd b from rfl,map_mul]
  calc
    _ = j (Multiplicative.ofAdd a) * (g * j (Multiplicative.ofAdd b)) * h := by simp [mul_assoc]
    _ = _ := by rw [hc b g]; simp [mul_assoc]

theorem centralAct_inv {H : Type} [Group H] (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (a : A) (g : H) :
    (centralAct j a g)⁻¹ = centralAct j (-a) g⁻¹ := by
  unfold centralAct
  rw [mul_inv_rev,← map_inv]
  change g⁻¹ * j (Multiplicative.ofAdd (-a)) = j (Multiplicative.ofAdd (-a)) * g⁻¹
  exact hc (-a) _

def centralLinkTranslation {H : Type} [Group H] (j : Multiplicative A →* H)
    (τ : Link4D L → A) (U : Link4D L → H) : Link4D L → H :=
  fun e => centralAct j (τ e) (U e)

theorem plaquetteHolonomyG_centralTranslation {H : Type} [Group H]
    (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (τ : Link4D L → A) (U : Link4D L → H) (p : Plaquette4D L) :
    plaquetteHolonomyG (centralLinkTranslation j τ U) p =
      centralAct j (boundary τ p) (plaquetteHolonomyG U p) := by
  simp only [plaquetteHolonomyG,centralLinkTranslation,centralAct_inv j hc,
    centralAct_mul j hc,boundary,sub_eq_add_neg]

section Haar

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [CompactSpace H] [CompactSpace G]
  [MeasurableSpace H] [MeasurableSpace G] [BorelSpace H] [BorelSpace G]
  [∀ i, NeZero (L i)]

/-- Haar on the actual cover maps to Haar on the quotient, with no factor
because both are normalized probabilities. This is coordinatewise on links. -/
theorem coverConfig_measurePreserving (q : H →* G) (hq : Continuous q)
    (hs : Function.Surjective q) :
    MeasurePreserving (fun U : Link4D L → H => fun e => q (U e))
      (configHaarG H L) (configHaarG G L) := by
  let : (groupHaar H).IsHaarMeasure := by unfold groupHaar; infer_instance
  let : (groupHaar G).IsHaarMeasure := by unfold groupHaar; infer_instance
  have hm : MeasurePreserving q (groupHaar H) (groupHaar G) :=
    MonoidHom.measurePreserving hq hs (by simp)
  exact measurePreserving_pi _ _ (fun _ : Link4D L => hm)

omit [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup H] [IsTopologicalGroup G]
  [CompactSpace H] [CompactSpace G] [MeasurableSpace H] [MeasurableSpace G]
  [BorelSpace H] [BorelSpace G] [∀ i, NeZero (L i)] in
theorem plaquetteHolonomyG_map (q : H →* G) (U : Link4D L → H) (p : Plaquette4D L) :
    plaquetteHolonomyG (fun e => q (U e)) p = q (plaquetteHolonomyG U p) := by
  simp [plaquetteHolonomyG,map_mul,map_inv]

/-- The literal product of centrally twisted plaquette weights. -/
def coverTwistedWeight (j : Multiplicative A →* H) (w : H → ℝ)
    (σ : Plaquette4D L → A) (U : Link4D L → H) : ℝ :=
  ∏ p, w (centralAct j (σ p) (plaquetteHolonomyG U p))

/-- The finite twisted partition of the cover. -/
def coverTwistedPartition (j : Multiplicative A →* H) (w : H → ℝ)
    (σ : Plaquette4D L → A) : ℝ :=
  ∫ U, coverTwistedWeight j w σ U ∂configHaarG H L

/-- Actual left Haar translation on links proves equality of partitions
for central cocycles differing by a signed coboundary. -/
theorem coverTwistedPartition_coboundary (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (w : H → ℝ) (σ : Plaquette4D L → A) (τ : Link4D L → A) :
    coverTwistedPartition j w (σ + boundary τ) = coverTwistedPartition j w σ := by
  have he (U : Link4D L → H) :
      coverTwistedWeight j w (σ + boundary τ) U =
        coverTwistedWeight j w σ (centralLinkTranslation j τ U) := by
    unfold coverTwistedWeight
    apply Finset.prod_congr rfl
    intro p _
    rw [plaquetteHolonomyG_centralTranslation j hc]
    simp [centralAct,show ∀a b : A, Multiplicative.ofAdd (a+b) =
      Multiplicative.ofAdd a * Multiplicative.ofAdd b from fun _ _ => rfl,mul_assoc]
  let : (configHaarG H L).IsMulLeftInvariant := by unfold configHaarG groupHaar; infer_instance
  unfold coverTwistedPartition
  simp_rw [he]
  exact integral_mul_left_eq_self (coverTwistedWeight j w σ) (fun e => j (Multiplicative.ofAdd (τ e)))

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] in
private theorem coverWeight_continuous (j : Multiplicative A →* H) (w : H → ℝ)
    (hw : Continuous w) (σ : Plaquette4D L → A) :
    Continuous (coverTwistedWeight j w σ) := by
  unfold coverTwistedWeight centralAct plaquetteHolonomyG
  exact continuous_finsetProd _ fun _ _ => hw.comp (by fun_prop)

variable [SecondCountableTopology H] [SecondCountableTopology G] [Fintype A] {d : ℕ}

/-- Wilson partition on the quotient equals the sum over all central
plaquette lifts of the actual periodized cover weight. -/
theorem partition_cover_expand (q : H →* G) (hq : Continuous q) (hs : Function.Surjective q)
    (j : Multiplicative A →* H) (w : H → ℝ) (hw : Continuous w)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) (β : ℝ)
    (hp : ∀ g : H, (∑ a : A, w (centralAct j a g)) =
      Real.exp (-(β*(1 - (ρ (q g)).1.trace.re / (d : ℝ))))) :
    partitionFunctionG ρ L β = ∑ σ : Plaquette4D L → A, coverTwistedPartition j w σ := by
  classical
  let W : (Link4D L → G) → ℝ := fun U => Real.exp (-wilsonActionG ρ β U)
  have hW : Continuous W := by
    have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
      rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
          fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
      exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
    unfold W wilsonActionG plaquetteHolonomyG
    exact Real.continuous_exp.comp (continuous_const.mul <| continuous_finsetSum _ fun _ _ =>
      continuous_const.sub ((hcT.comp (hρ.comp (by fun_prop))).div_const _)).neg
  have hmp := coverConfig_measurePreserving (L:=L) q hq hs
  have he (U : Link4D L → H) : W (fun e => q (U e)) =
      ∑ σ : Plaquette4D L → A, coverTwistedWeight j w σ U := by
    unfold W wilsonActionG coverTwistedWeight
    rw [Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum]
    simp_rw [plaquetteHolonomyG_map,← hp]
    exact Finset.prod_univ_sum _ _
  change (∫ U, W U ∂configHaarG G L) = _
  rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable
    hW.aestronglyMeasurable]
  simp_rw [he]
  rw [integral_finsetSum _ (fun σ _ => (coverWeight_continuous j w hw σ).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  rfl

/-- The covering identity with the exact factor and the actual monopole
and period representatives. The periodization hypothesis is explicit. -/
theorem partition_cover_monopoles (q : H →* G) (hq : Continuous q) (hs : Function.Surjective q)
    (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (w : H → ℝ) (hw : Continuous w)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) (β : ℝ)
    (hp : ∀ g : H, (∑ a : A, w (centralAct j a g)) =
      Real.exp (-(β*(1 - (ρ (q g)).1.trace.re / (d : ℝ))))) :
    partitionFunctionG ρ L β =
      (Fintype.card A : ℝ) ^ (3 * Fintype.card (Site4D L) - 3) *
        ∑ m : B3 L A, ∑ ω : FluxLabel A,
          coverTwistedPartition j w (monopoleRepresentative m + faceSector ω) := by
  rw [partition_cover_expand q hq hs j w hw ρ hρ β hp]
  exact sum_monopole_periods (coverTwistedPartition j w)
    (coverTwistedPartition_coboundary j hc w)

omit [SecondCountableTopology H] in
/-- Restriction to the monopole-free sector is a distinct finite sum. -/
theorem partition_cover_closed (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (w : H → ℝ) :
    (∑ σ : ClosedFace L A, coverTwistedPartition j w σ.1) =
      (Fintype.card A : ℝ) ^ (3 * Fintype.card (Site4D L) - 3) *
        ∑ ω : FluxLabel A, coverTwistedPartition (L:=L) j w (faceSector ω) :=
  sum_closed_periods (coverTwistedPartition j w) (coverTwistedPartition_coboundary j hc w)

end Haar

end TruthMines.Results.YangMills4DMassGap.CenterCover
