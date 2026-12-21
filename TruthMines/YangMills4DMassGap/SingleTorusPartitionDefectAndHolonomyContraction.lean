module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Pi
public import TruthMines.YangMills4DMassGap.Lattice4DWilson
public import TruthMines.YangMills4DMassGap.LinkReflectionPositivity
public import TruthMines.YangMills4DMassGap.SUNCasimir
public import TruthMines.YangMills4DMassGap.SliceCorrelatorHankel

/-!
# Single-Torus Partition-Function Defect `a(b; β)`, Conformal Trace-Anomaly Bridge, Spatial-Screening Telescoping, and Non-Abelian `SU(N)` Holonomy Contraction

Unconditional machine-checked foundations for the single-torus partition-function ratio route
`a_N(b; β) = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N([2b]^4; β)` on 4D periodic `SU(N)` Wilson
tori:

1. **Full 4D Spacetime Axis-Permutation Symmetry (`S₄`) & Exact Plaquette Cardinality**:
   - `partitionFunction_spacetimePerm` & `partitionFunction_comp_perm`: proves
     `partitionFunction N (L ∘ σ) β = partitionFunction N L β` for every `σ : Equiv.Perm (Fin 4)`
     (full four-axis interchangeability on arbitrary anisotropic 4-tori);
   - `card_site4D` & `card_plaquette4D`: `Fintype.card (Plaquette4D L) = 6 * (L 0 * L 1 * L 2 * L 3)`.
2. **Exact Thermodynamic Calculus & Free-Energy Convexity**:
   - `hasDerivAt_partitionFunction`, `hasDerivAt_log_partitionFunction`, and
     `hasDerivAt_neg_expected_unitWilsonAction`: proves exact differentiability of `log Z_N(L; β)`
     to second order with `(d/dβ) log Z = -⟨S₁⟩` and `(d²/dβ²) log Z = Var_β(S₁) ≥ 0`, establishing
     global convexity `convexOn_log_partitionFunction`.
3. **Single-Torus Partition-Function Defect `singleTorusPartitionDefect` & Vertical-Ray Scale Bridge**:
   - `hasDerivAt_singleTorusPartitionDefect`: exact cancellation of all `48 b⁴` bulk UV terms,
     `(d/dβ) a_N(b; β) = 48 b⁴ (avgPlaquetteTrace(b, 2b³; β) - avgPlaquetteTrace([2b]⁴; β))`;
   - `singleTorusPartitionDefect_le_of_anchor_and_plaquetteExcess`: strong-coupling-anchored
     vertical-ray scale-bridging bound avoiding the sub-physical UV deconfinement regime.
4. **Exact 4D Spatial-Screening Telescoping Identity**:
   - `singleTorusSpatialScreening_telescoping_eq`: exact algebraic identity recovering the three
     finite-temperature spatial-screening Rényi-2 defects `-(8 δ₁ + 4 δ₂ + 2 δ₃)` omitted by pure
     Schatten subadditivity when doubling `(b, 2b, 2b, 2b) → (2b, 4b, 4b, 4b)`.
5. **Non-Abelian `SU(N)` Adjoint Holonomy Contraction vs Unbroken-Cartan (Georgi–Glashow) Zero-Mode
   Survival**:
   - `integral_sunHaar_conj_entry_eq_zero`: `∫ g : SUN N, (g X g⁻¹)_{a,b} dμ_Haar(g) = 0` for
     every traceless `N × N` complex matrix `X` (`X.trace = 0`);
   - `integral_nonAbelianSpatialHolonomy_quadForm_eq_diag` &
     `integral_nonAbelianSpatialHolonomy_quadForm_le`: independent `SU(N)` slice holonomies
     annihilate all off-diagonal `x ≠ y` spatial propagation and contract even the `k = 0`
     constant zero mode by `max_x E(x, x)`;
   - `unbrokenCartanSpatialHolonomy_quadForm_eq_const`: in contrast, any holonomy law preserving an
     unbroken Cartan generator `H₀` (as in 4D Georgi–Glashow or `SU(4)` adjoint-Higgs) leaves the
     `k = 0` constant Cartan zero mode unattenuated (`= ‖H₀‖_HS²`) at every spatial volume.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Full 4D Spacetime Axis-Permutation Symmetry (`S₄`) & Plaquette Cardinality -/

/-- Permuted 4D torus side-length tuple `(spacetimePermDim σ L) μ = L (σ.symm μ)`. -/
abbrev spacetimePermDim (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L (σ.symm μ)

instance instNeZeroSpacetimePermDim (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    [h : ∀ μ, NeZero (L μ)] (μ : Fin 4) : NeZero (spacetimePermDim σ L μ) :=
  h (σ.symm μ)

/-- Site bijection `Site4D L ≃ Site4D (spacetimePermDim σ L)` induced by `σ : Equiv.Perm (Fin 4)`. -/
def spacetimePermSiteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Site4D L ≃ Site4D (spacetimePermDim σ L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) σ

private theorem spacetimePermSiteEquiv_apply (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (x : Site4D L) (ρ : Fin 4) :
    spacetimePermSiteEquiv σ L x ρ = x (σ.symm ρ) := rfl

theorem spacetimePermSiteEquiv_shiftSite (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) :
    spacetimePermSiteEquiv σ L (shiftSite x μ) =
      shiftSite (spacetimePermSiteEquiv σ L x) (σ μ) := by
  ext ρ
  rw [spacetimePermSiteEquiv_apply]
  unfold shiftSite
  by_cases h : σ.symm ρ = μ
  · subst h
    rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self,
      spacetimePermSiteEquiv_apply]
  · have h' : ρ ≠ σ μ := fun heq => h ((Equiv.symm_apply_eq σ).mpr heq)
    rw [Function.update_of_ne h, Function.update_of_ne h', spacetimePermSiteEquiv_apply]

/-- Link bijection `Link4D L ≃ Link4D (spacetimePermDim σ L)` induced by `σ : Equiv.Perm (Fin 4)`. -/
def spacetimePermLinkEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Link4D L ≃ Link4D (spacetimePermDim σ L) :=
  Equiv.prodCongr (spacetimePermSiteEquiv σ L) σ

/-- Pullback measurable equivalence `GaugeConfig N (spacetimePermDim σ L) ≃ᵐ GaugeConfig N L`
under 4D spacetime axis permutation `σ : Equiv.Perm (Fin 4)`. -/
noncomputable def pullSpacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    GaugeConfig N (spacetimePermDim σ L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (spacetimePermLinkEquiv σ L).symm

private theorem pullSpacetimePerm_apply {N : ℕ} (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (U' : GaugeConfig N (spacetimePermDim σ L)) (x : Site4D L) (μ : Fin 4) :
    pullSpacetimePerm N σ L U' (x, μ) =
      U' (spacetimePermSiteEquiv σ L x, σ μ) := by
  simp only [pullSpacetimePerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, spacetimePermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

private def permOrientedPair4D (σ : Equiv.Perm (Fin 4)) :
    { q : Fin 4 × Fin 4 // q.1 < q.2 } ≃ { q : Fin 4 × Fin 4 // q.1 < q.2 } where
  toFun q :=
    ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt q.2))⟩
  invFun q' :=
    ⟨(min (σ.symm q'.1.1) (σ.symm q'.1.2), max (σ.symm q'.1.1) (σ.symm q'.1.2)),
      min_lt_max.mpr (σ.symm.injective.ne (ne_of_lt q'.2))⟩
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv q' := by
    rcases q' with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.symm.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

private def spacetimePlaquetteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (spacetimePermDim σ L) where
  toFun p :=
    let q' := permOrientedPair4D σ ⟨p.1.2, p.2⟩
    ⟨(spacetimePermSiteEquiv σ L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := (permOrientedPair4D σ).symm ⟨p'.1.2, p'.2⟩
    ⟨((spacetimePermSiteEquiv σ L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, pair⟩, h⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).left_inv ⟨pair, h⟩)
  right_inv p' := by
    rcases p' with ⟨⟨x', pair'⟩, h'⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).right_inv ⟨pair', h'⟩)

theorem wilsonAction_pullSpacetimePerm {N : ℕ} (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U' : GaugeConfig N (spacetimePermDim σ L)) :
    wilsonAction β (pullSpacetimePerm N σ L U') = wilsonAction β U' := by
  unfold wilsonAction
  apply congrArg (β * ·)
  have htr : ∀ p : Plaquette4D L,
      (plaquetteHolonomy (pullSpacetimePerm N σ L U') p).1.trace.re =
        (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L p)).1.trace.re := by
    intro p
    rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hμν⟩
    rcases lt_trichotomy (σ μ) (σ ν) with hlt | heq | hgt
    · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
          plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩) := by
        unfold plaquetteHolonomy
        rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
          pullSpacetimePerm_apply, pullSpacetimePerm_apply,
          spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
        have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
            spacetimePermSiteEquiv σ L x := rfl
        have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ μ :=
          min_eq_left (le_of_lt hlt)
        have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ ν :=
          max_eq_right (le_of_lt hlt)
        rw [hp1, hp2, hp3]
      rw [hhol]
    · exact absurd (σ.injective heq) (ne_of_lt hμν)
    · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
          (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩))⁻¹ := by
        unfold plaquetteHolonomy
        rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
          pullSpacetimePerm_apply, pullSpacetimePerm_apply,
          spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
        have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
            spacetimePermSiteEquiv σ L x := rfl
        have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ ν :=
          min_eq_right (le_of_lt hgt)
        have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ μ :=
          max_eq_left (le_of_lt hgt)
        rw [hp1, hp2, hp3]
        group
      rw [hhol, re_trace_sun_inv]
  simp_rw [htr]
  exact Fintype.sum_equiv (spacetimePlaquetteEquiv σ L) _ _ (fun _ => rfl)

/-- **Full 4D Spacetime Axis-Permutation Invariance (`S₄`) of the `SU(N)` Wilson Partition
Function**: permuting the four torus dimensions `L` by any `σ : Equiv.Perm (Fin 4)` preserves
`partitionFunction` identically at every coupling `β : ℝ`. -/
theorem partitionFunction_spacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N L β = partitionFunction N (spacetimePermDim σ L) β := by
  have hmp : MeasurePreserving (pullSpacetimePerm N σ L)
      (configHaar N (spacetimePermDim σ L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spacetimePermLinkEquiv σ L).symm
  unfold partitionFunction
  rw [← hmp.integral_comp' (boltzmannWeight β)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [wilsonAction_pullSpacetimePerm]

/-- Covariant spelling `partitionFunction N (L ∘ σ) β = partitionFunction N L β` for any 4D axis
permutation `σ : Equiv.Perm (Fin 4)`. -/
theorem partitionFunction_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero ((L ∘ σ) μ)] (β : ℝ) :
    partitionFunction N (L ∘ σ) β = partitionFunction N L β := by
  have hdim : L ∘ σ = spacetimePermDim σ.symm L := rfl
  simpa only [hdim] using (partitionFunction_spacetimePerm N σ.symm L β).symm

/-- Exact number of sites `L₀ L₁ L₂ L₃` on the 4D periodic torus `Site4D L`. -/
theorem card_site4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Site4D L) = L 0 * L 1 * L 2 * L 3 := by
  rw [Fintype.card_pi]
  simp [ZMod.card, Fin.prod_univ_four, mul_assoc]

/-- Exact number of positively oriented elementary plaquettes `6 L₀ L₁ L₂ L₃` on `Plaquette4D L`. -/
theorem card_plaquette4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * (L 0 * L 1 * L 2 * L 3) := by
  let e : Plaquette4D L ≃ Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun r => ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, card_site4D]
  have h6 : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
  rw [h6]
  ring

/-! ## Section 2: Exact Thermodynamic Calculus & Global Convexity of `log Z_N(L; β)` -/

/-- Unscaled total plaquette defect `S₁(U) = ∑_{p ∈ Plaquette4D L} (1 - (1 / N) Re Tr(U_p))`,
so that `wilsonAction β U = β * unitWilsonAction U`. -/
noncomputable def unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem wilsonAction_eq_mul_unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * unitWilsonAction U := by
  rfl

theorem continuous_unitWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (unitWilsonAction (N := N) (L := L)) := by
  have hpt : (unitWilsonAction (N := N) (L := L)) = fun U => wilsonAction 1 U := by
    funext U
    unfold wilsonAction unitWilsonAction
    ring
  rw [hpt]
  exact continuous_wilsonAction 1

theorem abs_unitWilsonAction_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    |unitWilsonAction U| ≤ 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
  unfold unitWilsonAction
  calc
    |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))|
        ≤ ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hN0 : N = 0
          · subst hN0; norm_num
          · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
            have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
              rw [abs_div, abs_of_pos hNr, div_le_one hNr]
              exact abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
            have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
            norm_num at htri
            linarith
    _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]

/-- Normalized lattice-averaged plaquette expectation
`ū_{N,L}(β) = |Plaquette4D L|⁻¹ ∑_{p} ⟨(1 / N) Re Tr(U_p)⟩_{N,L,β}`. -/
noncomputable def avgPlaquetteTrace (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  (∑ p : Plaquette4D L,
    wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) /
  (Fintype.card (Plaquette4D L) : ℝ)

theorem partitionFunction_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    partitionFunction N L 0 = 1 := by
  unfold partitionFunction boltzmannWeight wilsonAction
  simp [Measure.real, measure_univ]

theorem wilsonExpectation_unitWilsonAction_eq (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    wilsonExpectation N L β unitWilsonAction =
      (Fintype.card (Plaquette4D L) : ℝ) * (1 - avgPlaquetteTrace N L β) := by
  have hcard_pos_nat : 0 < Fintype.card (Plaquette4D L) := by
    rw [card_plaquette4D]
    have h0 : 0 < L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
    have h1 : 0 < L 1 := Nat.pos_of_ne_zero (NeZero.ne (L 1))
    have h2 : 0 < L 2 := Nat.pos_of_ne_zero (NeZero.ne (L 2))
    have h3 : 0 < L 3 := Nat.pos_of_ne_zero (NeZero.ne (L 3))
    positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos_nat
  have hcard_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have htr_cont : ∀ p : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    intro p
    have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
        fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
      funext U
      change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
      exact map_sum Complex.reAddGroupHom _ _
    refine (Continuous.div_const ?_ _)
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp
      (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
  unfold unitWilsonAction avgPlaquetteTrace
  have hpt : (fun U : GaugeConfig N L =>
      ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
      fun U => (Fintype.card (Plaquette4D L) : ℝ) +
        (-1 : ℝ) * ∑ p : Plaquette4D L, (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    funext U
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hsum_cont : Continuous (fun U : GaugeConfig N L =>
      ∑ p : Plaquette4D L, (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) :=
    continuous_finsetSum _ fun p _ => htr_cont p
  have hsum_eq : wilsonExpectation N L β
      (fun U : GaugeConfig N L =>
        ∑ p : Plaquette4D L, (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
      ∑ p : Plaquette4D L,
        wilsonExpectation N L β (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
    unfold wilsonExpectation
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ
      (f := fun p U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) * boltzmannWeight β U)
      (fun p _ => ((htr_cont p).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), Finset.sum_div]
  rw [hpt,
    wilsonExpectation_add β
      (f := fun _ => (Fintype.card (Plaquette4D L) : ℝ))
      (g := fun U => (-1 : ℝ) * ∑ p : Plaquette4D L, (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))
      continuous_const (continuous_const.mul hsum_cont),
    wilsonExpectation_const, wilsonExpectation_const_mul, hsum_eq]
  field_simp [hcard_ne]
  ring

private theorem boltzmannWeight_le_on_ball {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β₀ : ℝ) {x : ℝ} (hx : x ∈ Metric.ball β₀ 1) (U : GaugeConfig N L) :
    boltzmannWeight x U ≤
      Real.exp ((|β₀| + 1) * (2 * (Fintype.card (Plaquette4D L) : ℝ))) := by
  unfold boltzmannWeight
  apply Real.exp_le_exp.mpr
  have hx_abs : |x| ≤ |β₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have htri := abs_sub_abs_le_abs_sub x β₀
    linarith
  calc
    -wilsonAction x U ≤ |wilsonAction x U| := neg_le_abs _
    _ = |x| * |unitWilsonAction U| := by
          rw [wilsonAction_eq_mul_unitWilsonAction, abs_mul]
    _ ≤ (|β₀| + 1) * (2 * (Fintype.card (Plaquette4D L) : ℝ)) :=
          mul_le_mul hx_abs (abs_unitWilsonAction_le U) (abs_nonneg _) (by positivity)

/-- Parametric `β`-derivative of `∫ F(U) exp(-S_W(β, U)) dμ_Haar(U)` for any continuous observable
`F : GaugeConfig N L → ℝ`. -/
theorem hasDerivAt_wilsonUnnormalizedIntegral {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F) (β₀ : ℝ) :
    HasDerivAt
      (fun β : ℝ => ∫ U : GaugeConfig N L, F U * boltzmannWeight β U ∂(configHaar N L))
      (-(∫ U : GaugeConfig N L,
          (F U * unitWilsonAction U) * boltzmannWeight β₀ U ∂(configHaar N L)))
      β₀ := by
  obtain ⟨M_F, hMF⟩ : ∃ M_F : ℝ, ∀ U, |F U| ≤ M_F := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hF_cont.continuousOn
    refine ⟨max C 0, fun U => ?_⟩
    simpa only [Real.norm_eq_abs] using le_trans (hC U (Set.mem_univ U)) (le_max_left C 0)
  have hMF_nn : 0 ≤ M_F := le_trans (abs_nonneg (F (fun _ => 1))) (hMF _)
  let K : ℝ := 2 * (Fintype.card (Plaquette4D L) : ℝ)
  let B : ℝ := M_F * K * Real.exp ((|β₀| + 1) * K)
  let G : ℝ → GaugeConfig N L → ℝ := fun β U => F U * boltzmannWeight β U
  let G' : ℝ → GaugeConfig N L → ℝ := fun β U =>
    -((F U * unitWilsonAction U) * boltzmannWeight β U)
  have hs : Metric.ball β₀ 1 ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ zero_lt_one
  have hG_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (G β) (configHaar N L) :=
    Filter.Eventually.of_forall fun β =>
      (hF_cont.mul (continuous_boltzmannWeight β)).aestronglyMeasurable
  have hG_int : Integrable (G β₀) (configHaar N L) :=
    (hF_cont.mul (continuous_boltzmannWeight β₀)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG'_meas : AEStronglyMeasurable (G' β₀) (configHaar N L) :=
    (((hF_cont.mul continuous_unitWilsonAction).mul
      (continuous_boltzmannWeight β₀)).neg).aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂(configHaar N L), ∀ x ∈ Metric.ball β₀ 1, ‖G' x U‖ ≤ B := by
    refine Filter.Eventually.of_forall fun U x hx => ?_
    dsimp only [G', B, K]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
      abs_of_pos (boltzmannWeight_pos x U)]
    have h1 : |F U| * |unitWilsonAction U| ≤ M_F * (2 * (Fintype.card (Plaquette4D L) : ℝ)) :=
      mul_le_mul (hMF U) (abs_unitWilsonAction_le U) (abs_nonneg _) hMF_nn
    exact mul_le_mul h1 (boltzmannWeight_le_on_ball β₀ hx U)
      (le_of_lt (boltzmannWeight_pos x U)) (by positivity)
  have h_diff : ∀ᵐ U ∂(configHaar N L), ∀ x ∈ Metric.ball β₀ 1,
      HasDerivAt (fun β => G β U) (G' x U) x := by
    refine Filter.Eventually.of_forall fun U x _ => ?_
    dsimp only [G, G']
    have h1 : HasDerivAt (fun β : ℝ => β * unitWilsonAction U) (1 * unitWilsonAction U) x :=
      (hasDerivAt_id x).mul_const (unitWilsonAction U)
    have hlin : HasDerivAt (fun β : ℝ => -(β * unitWilsonAction U)) (-(1 * unitWilsonAction U)) x :=
      h1.neg
    have hexp : HasDerivAt (fun β : ℝ => boltzmannWeight β U)
        (Real.exp (-(x * unitWilsonAction U)) * (-(1 * unitWilsonAction U))) x := by
      simpa only [boltzmannWeight, wilsonAction_eq_mul_unitWilsonAction, Function.comp_def] using
        (Real.hasDerivAt_exp (-(x * unitWilsonAction U))).comp x hlin
    have hmul := hexp.const_mul (F U)
    convert hmul using 1
    unfold boltzmannWeight wilsonAction
    change -((F U * unitWilsonAction U) * Real.exp (-(x * unitWilsonAction U))) = _
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hG_meas hG_int hG'_meas
    h_bound (integrable_const B) h_diff).2
  simpa only [G, G', integral_neg] using hres

/-- Exact `β`-derivative of the 4D `SU(N)` partition function `Z_N(L; β)`. -/
theorem hasDerivAt_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (partitionFunction N L)
      (-(∫ U : GaugeConfig N L, unitWilsonAction U * boltzmannWeight β U ∂(configHaar N L)))
      β := by
  have h := hasDerivAt_wilsonUnnormalizedIntegral (N := N) (L := L)
    (F := fun _ => (1 : ℝ)) continuous_const β
  have hfn : (fun β' : ℝ => ∫ U : GaugeConfig N L, (1 : ℝ) * boltzmannWeight β' U ∂(configHaar N L)) =
      partitionFunction N L := by
    funext β'
    unfold partitionFunction
    simp only [one_mul]
  rw [hfn] at h
  simpa only [one_mul] using h

/-- Exact first `β`-derivative of `log Z_N(L; β)`:
`(d/dβ) log Z_N(L; β) = -⟨S₁⟩_{N,L,β}`. -/
theorem hasDerivAt_log_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (fun β' : ℝ => Real.log (partitionFunction N L β'))
      (-wilsonExpectation N L β unitWilsonAction) β := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hd : HasDerivAt (fun β' : ℝ => Real.log (partitionFunction N L β'))
      ((1 / partitionFunction N L β) *
        (-(∫ U : GaugeConfig N L, unitWilsonAction U * boltzmannWeight β U ∂(configHaar N L)))) β := by
    simpa only [Function.comp_def, inv_eq_one_div] using
      (Real.hasDerivAt_log (ne_of_gt hZ_pos)).comp β (hasDerivAt_partitionFunction N L β)
  convert hd using 1
  unfold wilsonExpectation
  ring

/-- Exact second `β`-derivative of `log Z_N(L; β)`:
`(d/dβ)(-⟨S₁⟩_{N,L,β}) = Var_{N,L,β}(S₁) ≥ 0`. -/
theorem hasDerivAt_neg_expected_unitWilsonAction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    HasDerivAt (fun β' : ℝ => -wilsonExpectation N L β' unitWilsonAction)
      (wilsonVariance N L β unitWilsonAction) β := by
  let num : ℝ → ℝ := fun β' =>
    ∫ U : GaugeConfig N L, unitWilsonAction U * boltzmannWeight β' U ∂(configHaar N L)
  let den : ℝ → ℝ := partitionFunction N L
  have hnum : HasDerivAt num
      (-(∫ U : GaugeConfig N L,
          (unitWilsonAction U * unitWilsonAction U) * boltzmannWeight β U ∂(configHaar N L)))
      β := hasDerivAt_wilsonUnnormalizedIntegral continuous_unitWilsonAction β
  have hden : HasDerivAt den (-(num β)) β := hasDerivAt_partitionFunction N L β
  have hZ_pos : 0 < den β := partitionFunction_pos N L β
  have hquot : HasDerivAt (fun β' : ℝ => -(num β' / den β'))
      (-((-(∫ U : GaugeConfig N L,
            (unitWilsonAction U * unitWilsonAction U) * boltzmannWeight β U ∂(configHaar N L)) *
          den β - num β * (-(num β))) / (den β) ^ 2)) β :=
    (HasDerivAt.div hnum hden (ne_of_gt hZ_pos)).neg
  have hfn : (fun β' : ℝ => -(num β' / den β')) =
      fun β' : ℝ => -wilsonExpectation N L β' unitWilsonAction := rfl
  rw [hfn] at hquot
  convert hquot using 1
  have hZ_ne : den β ≠ 0 := ne_of_gt hZ_pos
  have hvar_eq : wilsonVariance N L β unitWilsonAction =
      wilsonExpectation N L β (fun U => (unitWilsonAction U) ^ 2) -
        (wilsonExpectation N L β unitWilsonAction) ^ 2 := by
    let μ : ℝ := wilsonExpectation N L β unitWilsonAction
    have hexp : (fun U : GaugeConfig N L => (unitWilsonAction U - μ) ^ 2) =
        fun U => (unitWilsonAction U) ^ 2 + ((-2 * μ) * unitWilsonAction U + μ ^ 2) := by
      funext U; ring
    unfold wilsonVariance
    dsimp only [μ] at hexp ⊢
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (unitWilsonAction U) ^ 2)
        (g := fun U => (-2 * wilsonExpectation N L β unitWilsonAction) * unitWilsonAction U +
          (wilsonExpectation N L β unitWilsonAction) ^ 2)
        (continuous_unitWilsonAction.pow 2)
        ((continuous_const.mul continuous_unitWilsonAction).add continuous_const),
      wilsonExpectation_add β
        (f := fun U => (-2 * wilsonExpectation N L β unitWilsonAction) * unitWilsonAction U)
        (g := fun _ => (wilsonExpectation N L β unitWilsonAction) ^ 2)
        (continuous_const.mul continuous_unitWilsonAction) continuous_const,
      wilsonExpectation_const_mul, wilsonExpectation_const]
    ring
  rw [hvar_eq]
  unfold wilsonExpectation
  dsimp only [num, den]
  have hsq : (∫ U : GaugeConfig N L,
      unitWilsonAction U ^ 2 * boltzmannWeight β U ∂(configHaar N L)) =
      ∫ U : GaugeConfig N L,
        (unitWilsonAction U * unitWilsonAction U) * boltzmannWeight β U ∂(configHaar N L) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    ring
  rw [hsq]
  field_simp [hZ_ne]
  ring

/-- **Global Convexity of `log Z_N(L; β)`**: on every 4D periodic torus `L`,
`β ↦ log Z_N(L; β)` is convex across all `β ∈ ℝ`. -/
theorem convexOn_log_partitionFunction (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    ConvexOn ℝ Set.univ (fun β : ℝ => Real.log (partitionFunction N L β)) := by
  have hd1 : deriv (fun β' : ℝ => Real.log (partitionFunction N L β')) =
      fun β' : ℝ => -wilsonExpectation N L β' unitWilsonAction := by
    funext β'
    exact (hasDerivAt_log_partitionFunction N L β').deriv
  refine convexOn_univ_of_deriv2_nonneg
    (fun β => (hasDerivAt_log_partitionFunction N L β).differentiableAt)
    (by rw [hd1]; exact fun β => (hasDerivAt_neg_expected_unitWilsonAction N L β).differentiableAt)
    fun β => ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1,
    (hasDerivAt_neg_expected_unitWilsonAction N L β).deriv]
  unfold wilsonVariance wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

/-! ## Section 3: Single-Torus Partition-Function Defect `a(b; β)` & Vertical-Ray Scale Bridge -/

/-- Explicit 4D torus side-length constructor `vec4Dim a c d e = ![a, c, d, e]` carrying automatic
`NeZero` synthesis on every coordinate. -/
def vec4Dim (a c d e : ℕ) : Fin 4 → ℕ := ![a, c, d, e]

instance instNeZeroVec4Dim (a c d e : ℕ) [ha : NeZero a] [hc : NeZero c]
    [hd : NeZero d] [he : NeZero e] (μ : Fin 4) : NeZero (vec4Dim a c d e μ) := by
  fin_cases μ
  · exact ha
  · exact hc
  · exact hd
  · exact he

/-- Aspect-ratio-`2` thermal 4-torus `(b, 2b, 2b, 2b)` of volume `8 b⁴` (`48 b⁴` plaquettes). -/
abbrev halfTorusDim (b : ℕ) : Fin 4 → ℕ := vec4Dim b (2 * b) (2 * b) (2 * b)

/-- Isotropic doubled 4-torus `(2b, 2b, 2b, 2b)` of volume `16 b⁴` (`96 b⁴` plaquettes). -/
abbrev isoDoubleTorusDim (b : ℕ) : Fin 4 → ℕ := vec4Dim (2 * b) (2 * b) (2 * b) (2 * b)

private instance instNeZeroTwoMul (b : ℕ) [NeZero b] : NeZero (2 * b) :=
  ⟨by have := NeZero.ne b; omega⟩

private instance instNeZeroFourMul (b : ℕ) [NeZero b] : NeZero (4 * b) :=
  ⟨by have := NeZero.ne b; omega⟩

/-- **Single-Torus Rényi-2 Partition-Function Defect**:
`a_N(b; β) = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N(2b, 2b, 2b, 2b; β)`. -/
noncomputable def singleTorusPartitionDefect (N b : ℕ) [NeZero b] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (halfTorusDim b) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim b) β)

theorem singleTorusPartitionDefect_zero (N b : ℕ) [NeZero b] :
    singleTorusPartitionDefect N b 0 = 0 := by
  unfold singleTorusPartitionDefect
  rw [partitionFunction_zero, partitionFunction_zero, Real.log_one]
  ring

/-- **Exact Conformal Trace-Anomaly Derivative of `a_N(b; β)`**:
All `48 b⁴` bulk constant UV terms cancel identically between `log Z_N(b, 2b, 2b, 2b; β)` and
`(1 / 2) log Z_N([2b]⁴; β)`, yielding
`(d/dβ) a_N(b; β) = 48 b⁴ * (avgPlaquetteTrace(b, 2b³; β) - avgPlaquetteTrace([2b]⁴; β))`. -/
theorem hasDerivAt_singleTorusPartitionDefect (N b : ℕ) [NeZero b] (β : ℝ) :
    HasDerivAt (singleTorusPartitionDefect N b)
      (48 * (b : ℝ) ^ 4 *
        (avgPlaquetteTrace N (halfTorusDim b) β -
          avgPlaquetteTrace N (isoDoubleTorusDim b) β))
      β := by
  have hd1 := hasDerivAt_log_partitionFunction N (halfTorusDim b) β
  have hd2 := (hasDerivAt_log_partitionFunction N (isoDoubleTorusDim b) β).const_mul (1 / 2 : ℝ)
  have hsub := hd1.sub hd2
  change HasDerivAt (singleTorusPartitionDefect N b) _ β at hsub
  convert hsub using 1
  rw [wilsonExpectation_unitWilsonAction_eq, wilsonExpectation_unitWilsonAction_eq,
    card_plaquette4D (halfTorusDim b), card_plaquette4D (isoDoubleTorusDim b)]
  have h0 : halfTorusDim b 0 = b := rfl
  have h1 : halfTorusDim b 1 = 2 * b := rfl
  have h2 : halfTorusDim b 2 = 2 * b := rfl
  have h3 : halfTorusDim b 3 = 2 * b := rfl
  have d0 : isoDoubleTorusDim b 0 = 2 * b := rfl
  have d1 : isoDoubleTorusDim b 1 = 2 * b := rfl
  have d2 : isoDoubleTorusDim b 2 = 2 * b := rfl
  have d3 : isoDoubleTorusDim b 3 = 2 * b := rfl
  rw [h0, h1, h2, h3, d0, d1, d2, d3]
  push_cast
  ring

/-- **Strong-Coupling-Anchored Vertical-Ray Scale-Bridging Bound for `a_N(b; β)`**:
For any anchor coupling `β₀ ≤ β` (such as `β₀` in the convergent Kotecký–Preiss / 3D-cube polymer
regime where `a_N(b; β₀)` is exponentially small in `b`), if the finite-size single-plaquette
excess `avgPlaquetteTrace(b, 2b³; β') - avgPlaquetteTrace([2b]⁴; β')` along the vertical ray
`β' ∈ [β₀, β]` at fixed box size `b` is bounded above by `ε`, then
`a_N(b; β) ≤ a_N(b; β₀) + 48 b⁴ (β - β₀) ε`. -/
theorem singleTorusPartitionDefect_le_of_anchor_and_plaquetteExcess
    (N b : ℕ) [NeZero b] {β₀ β ε : ℝ} (hβ : β₀ ≤ β)
    (hexcess : ∀ β' ∈ Set.Icc β₀ β,
      avgPlaquetteTrace N (halfTorusDim b) β' -
        avgPlaquetteTrace N (isoDoubleTorusDim b) β' ≤ ε) :
    singleTorusPartitionDefect N b β ≤
      singleTorusPartitionDefect N b β₀ + 48 * (b : ℝ) ^ 4 * (β - β₀) * ε := by
  by_cases heq : β₀ = β
  · subst heq; simp
  · have hlt : β₀ < β := lt_of_le_of_ne hβ heq
    have hdiff_all : Differentiable ℝ (singleTorusPartitionDefect N b) :=
      fun x => (hasDerivAt_singleTorusPartitionDefect N b x).differentiableAt
    have hcont : ContinuousOn (singleTorusPartitionDefect N b) (Set.Icc β₀ β) :=
      hdiff_all.continuous.continuousOn
    have hdiff : ∀ x ∈ Set.Ioo β₀ β,
        HasDerivAt (singleTorusPartitionDefect N b)
          (48 * (b : ℝ) ^ 4 *
            (avgPlaquetteTrace N (halfTorusDim b) x -
              avgPlaquetteTrace N (isoDoubleTorusDim b) x)) x :=
      fun x _ => hasDerivAt_singleTorusPartitionDefect N b x
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (singleTorusPartitionDefect N b)
      _ hlt hcont hdiff
    have hc_Icc : c ∈ Set.Icc β₀ β := Set.Ioo_subset_Icc_self hc_mem
    have h48 : 0 ≤ 48 * (b : ℝ) ^ 4 := by positivity
    have hslope_le : (singleTorusPartitionDefect N b β - singleTorusPartitionDefect N b β₀) /
        (β - β₀) ≤ 48 * (b : ℝ) ^ 4 * ε := by
      rw [← hc_eq]
      exact mul_le_mul_of_nonneg_left (hexcess c hc_Icc) h48
    have hdiff_pos : 0 < β - β₀ := sub_pos.mpr hlt
    have hmul := (div_le_iff₀ hdiff_pos).mp hslope_le
    linarith [show 48 * (b : ℝ) ^ 4 * ε * (β - β₀) = 48 * (b : ℝ) ^ 4 * (β - β₀) * ε by ring]

/-! ## Section 4: Exact 4D Spatial-Screening Telescoping Identity -/

/-- **Exact 4D Spatial-Screening Telescoping Identity for Doubling `b → 2b`**:
With `y₀, y₁, y₂` the three intermediate doubled-time defects along `D₀ → D₁ → D₂ → D₃` and
`δ₁, δ₂, δ₃` the three finite-temperature spatial-screening defects at temporal extent `b`,
`log Z(4b, 4b, 4b, b) - (1/2) log Z(4b, 4b, 4b, 2b) = 8 a_N(b; β) + (4 y₀ + 2 y₁ + y₂) - (8 δ₁ + 4 δ₂ + 2 δ₃)`. -/
theorem singleTorusSpatialScreening_telescoping_eq (N b : ℕ) [NeZero b] (β : ℝ) :
    let D0 := vec4Dim (2 * b) (2 * b) (2 * b) (2 * b)
    let D1 := vec4Dim (4 * b) (2 * b) (2 * b) (2 * b)
    let D2 := vec4Dim (4 * b) (4 * b) (2 * b) (2 * b)
    let D3 := vec4Dim (4 * b) (4 * b) (4 * b) (2 * b)
    let S0 := vec4Dim b (2 * b) (2 * b) (2 * b)
    let S1 := vec4Dim b (4 * b) (2 * b) (2 * b)
    let S2 := vec4Dim b (4 * b) (4 * b) (2 * b)
    let S3 := vec4Dim b (4 * b) (4 * b) (4 * b)
    let y0 := Real.log (partitionFunction N D0 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N D1 β)
    let y1 := Real.log (partitionFunction N D1 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N D2 β)
    let y2 := Real.log (partitionFunction N D2 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N D3 β)
    let δ1 := Real.log (partitionFunction N S0 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S1 β)
    let δ2 := Real.log (partitionFunction N S1 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S2 β)
    let δ3 := Real.log (partitionFunction N S2 β) - (1 / 2 : ℝ) * Real.log (partitionFunction N S3 β)
    let x3 := Real.log (partitionFunction N (vec4Dim (4 * b) (4 * b) (4 * b) b) β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D3 β)
    x3 = 8 * singleTorusPartitionDefect N b β + (4 * y0 + 2 * y1 + y2) -
      (8 * δ1 + 4 * δ2 + 2 * δ3) := by
  dsimp only
  have hperm : partitionFunction N (vec4Dim (4 * b) (4 * b) (4 * b) b) β =
      partitionFunction N (vec4Dim b (4 * b) (4 * b) (4 * b)) β := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    have hcomp : vec4Dim (4 * b) (4 * b) (4 * b) b =
        (vec4Dim b (4 * b) (4 * b) (4 * b)) ∘ σ := by
      ext μ
      fin_cases μ <;> rfl
    have : ∀ μ, NeZero (((vec4Dim b (4 * b) (4 * b) (4 * b)) ∘ σ) μ) := by
      rw [← hcomp]; infer_instance
    simpa only [hcomp] using partitionFunction_comp_perm N σ (vec4Dim b (4 * b) (4 * b) (4 * b)) β
  unfold singleTorusPartitionDefect halfTorusDim isoDoubleTorusDim
  rw [hperm]
  ring

/-! ## Section 5: Non-Abelian `SU(N)` Adjoint Holonomy Annihilation & Spatial-Propagator Contraction vs Georgi–Glashow Unbroken-Cartan Zero-Mode Survival -/

/-- Adjoint action `Ad(g)(X) = g X g⁻¹` of `g : SUN N` on `N × N` complex matrices. -/
def sunAdjoint {N : ℕ} (g : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  g.1 * X * (g⁻¹).1

theorem continuous_sunAdjoint_entry {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    Continuous (fun g : SUN N => sunAdjoint g X a b) := by
  have hmat_entry : ∀ r c : Fin N, Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M r c) := by
    intro r c
    change Continuous (fun M : Fin N → Fin N → ℂ => M r c)
    exact (continuous_apply c).comp (continuous_apply r)
  have hpt : (fun g : SUN N => sunAdjoint g X a b) =
      fun g : SUN N => ∑ l : Fin N, (∑ k : Fin N, g.1 a k * X k l) * (g⁻¹).1 l b := by
    funext g
    simp [sunAdjoint, Matrix.mul_apply]
  rw [hpt]
  refine continuous_finsetSum _ fun l _ => ?_
  have hc1 : Continuous (fun g : SUN N => ∑ k : Fin N, g.1 a k * X k l) :=
    continuous_finsetSum _ fun k _ =>
      ((hmat_entry a k).comp continuous_subtype_val).mul continuous_const
  have hinv_cont : Continuous (Inv.inv : SUN N → SUN N) := continuous_inv
  have hc2 : Continuous (fun g : SUN N => (g⁻¹).1 l b) :=
    (hmat_entry l b).comp (continuous_subtype_val.comp hinv_cont)
  exact hc1.mul hc2

theorem sunAdjoint_trace {N : ℕ} (g : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    (sunAdjoint g X).trace = X.trace := by
  unfold sunAdjoint
  rw [Matrix.trace_mul_cycle]
  have hinv : (g⁻¹).1 * g.1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    change (g⁻¹ * g).1 = 1
    rw [inv_mul_cancel]
    rfl
  rw [hinv, Matrix.one_mul]

theorem sunAdjoint_hsNormSq {N : ℕ} (g : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    ((sunAdjoint g X)ᴴ * sunAdjoint g X).trace = (Xᴴ * X).trace := by
  have hinv_eq : (g⁻¹).1 = (g.1)ᴴ := by
    change (star g).1 = (g.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  have hghg : (g.1)ᴴ * g.1 = 1 := by
    rw [← hinv_eq]
    change (g⁻¹ * g).1 = 1
    rw [inv_mul_cancel]; rfl
  have hadj : (sunAdjoint g X)ᴴ = g.1 * Xᴴ * (g⁻¹).1 := by
    unfold sunAdjoint
    rw [hinv_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hprod : (sunAdjoint g X)ᴴ * sunAdjoint g X = sunAdjoint g (Xᴴ * X) := by
    rw [hadj]
    unfold sunAdjoint
    calc
      (g.1 * Xᴴ * (g⁻¹).1) * (g.1 * X * (g⁻¹).1)
          = g.1 * Xᴴ * ((g⁻¹).1 * g.1) * X * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (Xᴴ * X) * (g⁻¹).1 := by
            rw [hinv_eq, hghg]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, sunAdjoint_trace]

/-- **Exact `SU(N)` Adjoint Haar-Annihilation Theorem**:
For every `N : ℕ` and every traceless matrix `X : Matrix (Fin N) (Fin N) ℂ` (`X.trace = 0`),
averaging `Ad(g)(X) = g X g⁻¹` over `g ~ sunHaar N` yields `0` on every matrix entry `(a, b)`. -/
theorem integral_sunHaar_conj_entry_eq_zero {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hXtr : X.trace = 0) (a b : Fin N) :
    ∫ g : SUN N, sunAdjoint g X a b ∂(sunHaar N) = 0 := by
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 a
  let M : Matrix (Fin N) (Fin N) ℂ := fun r c =>
    ∫ g : SUN N, sunAdjoint g X r c ∂(sunHaar N)
  change M a b = 0
  have hint : ∀ r c : Fin N, Integrable (fun g : SUN N => sunAdjoint g X r c) (sunHaar N) :=
    fun r c => (continuous_sunAdjoint_entry X r c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconj_M : ∀ h : SUN N, h.1 * M = M * h.1 := by
    intro h
    have h1 : h.1 * M * (h⁻¹).1 = M := by
      ext r c
      have hmul : (h.1 * M * (h⁻¹).1) r c =
          ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (M k l * (h⁻¹).1 l c) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [hmul]
      have hpush : (∑ k : Fin N, ∑ l : Fin N, h.1 r k * (M k l * (h⁻¹).1 l c)) =
          ∫ g : SUN N,
            (∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c))
            ∂(sunHaar N) := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          ((hint k l).mul_const _).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => ((hint k l).mul_const _).const_mul _]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul, integral_mul_const]
      rw [hpush]
      have hpt : (fun g : SUN N =>
          ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c)) =
          fun g : SUN N => sunAdjoint (h * g) X r c := by
        funext g
        have hm : (h.1 * sunAdjoint g X * (h⁻¹).1) r c =
            ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        rw [← hm]
        unfold sunAdjoint
        have hinv_mul : ((h * g)⁻¹).1 = (g⁻¹).1 * (h⁻¹).1 := by
          rw [_root_.mul_inv_rev]; rfl
        have hmul_coe : (h * g).1 = h.1 * g.1 := rfl
        rw [hmul_coe, hinv_mul]
        simp only [Matrix.mul_assoc]
      rw [hpt, integral_mul_left_eq_self (μ := sunHaar N) (fun u => sunAdjoint u X r c) h]
    calc
      h.1 * M = (h.1 * M * (h⁻¹).1) * h.1 := by
        have hh : (h⁻¹).1 * h.1 = 1 := by
          change (h⁻¹ * h).1 = 1; rw [inv_mul_cancel]; rfl
        rw [Matrix.mul_assoc, hh, Matrix.mul_one]
      _ = M * h.1 := by rw [h1]
  have hcomm_lie : ∀ (B : Matrix (Fin N) (Fin N) ℂ),
      B.IsHermitian → B.trace = 0 → B * M = M * B := by
    intro B hBH hBtr
    ext r c
    have heq_t : ∀ t : ℝ,
        (TruthMines.Core.unitaryExp B t * M) r c = (M * TruthMines.Core.unitaryExp B t) r c :=
      fun t => congrFun (congrFun (hconj_M (sunExp B hBH hBtr t)) r) c
    have hd_lhs : HasDerivAt
        (fun t : ℝ => (TruthMines.Core.unitaryExp B t * M) r c)
        (Complex.I * (B * M) r c) 0 := by
      have hpt : (fun t : ℝ => (TruthMines.Core.unitaryExp B t * M) r c) =
          fun t : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B t r k * M k c := by
        funext t; simp [Matrix.mul_apply]
      rw [hpt]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
        have h1 : HasDerivAt (fun t : ℝ => TruthMines.Core.unitaryExp B t r k)
            ((TruthMines.Core.unitaryExp B 0 * (Complex.I • B)) r k) 0 := by
          simpa [TruthMines.Core.unitaryExpCurve] using
            TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B r k 0
        exact h1.mul_const (M k c)
      convert hd using 1
      rw [TruthMines.Core.unitaryExp_zero, Matrix.one_mul]
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have hd_rhs : HasDerivAt
        (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c)
        (Complex.I * (M * B) r c) 0 := by
      have hpt : (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c) =
          fun t : ℝ => ∑ k : Fin N, M r k * TruthMines.Core.unitaryExp B t k c := by
        funext t; simp [Matrix.mul_apply]
      rw [hpt]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
        have h1 : HasDerivAt (fun t : ℝ => TruthMines.Core.unitaryExp B t k c)
            ((TruthMines.Core.unitaryExp B 0 * (Complex.I • B)) k c) 0 := by
          simpa [TruthMines.Core.unitaryExpCurve] using
            TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B k c 0
        exact h1.const_mul (M r k)
      convert hd using 1
      rw [TruthMines.Core.unitaryExp_zero, Matrix.one_mul]
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hd_lhs' : HasDerivAt
        (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c)
        (Complex.I * (B * M) r c) 0 := by
      simpa only [funext heq_t] using hd_lhs
    have hI_eq := hd_lhs'.unique hd_rhs
    exact mul_left_cancel₀ Complex.I_ne_zero hI_eq
  have hoff : ∀ i j : Fin N, i ≠ j → M i j = 0 := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    let B₁ : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k => if k = i then 1 else if k = j then -1 else 0)
    have hB₁_H : B₁.IsHermitian := by
      ext r c
      simp only [B₁, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; split_ifs <;> simp
      · simp [hrc, Ne.symm hrc]
    have hB₁_tr : B₁.trace = 0 := by
      dsimp only [B₁]
      rw [Matrix.trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      simp only [↓reduceIte, hji]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          (if x = i then (1 : ℂ) else if x = j then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxj]
      rw [hrest]; ring
    have hc := congrFun (congrFun (hcomm_lie B₁ hB₁_H hB₁_tr) i) j
    simp only [B₁, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, hji] at hc
    have h2 : (2 : ℂ) * M i j = 0 := by linear_combination hc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdiag_eq : ∀ i j : Fin N, M i i = M j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · let B₂ : Matrix (Fin N) (Fin N) ℂ := fun r c =>
        if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then 1 else 0
      have hB₂_H : B₂.IsHermitian := by
        ext r c
        rw [Matrix.conjTranspose_apply]
        dsimp only [B₂]
        by_cases h : (c = i ∧ r = j) ∨ (c = j ∧ r = i)
        · have h' : (r = i ∧ c = j) ∨ (r = j ∧ c = i) := by tauto
          simp only [h, h', ↓reduceIte, star_one]
        · have h' : ¬((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := by tauto
          simp only [h, h', ↓reduceIte, star_zero]
      have hB₂_tr : B₂.trace = 0 := by
        unfold Matrix.trace Matrix.diag
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [B₂]
        have hk : ¬((k = i ∧ k = j) ∨ (k = j ∧ k = i)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact hij h
          · exact hij h.symm
        simp only [hk, ↓reduceIte]
      have hc := congrFun (congrFun (hcomm_lie B₂ hB₂_H hB₂_tr) i) j
      have hlhs : (B₂ * M) i j = M j j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [B₂]
        · intro k _ hkj
          simp [B₂, hkj, hij]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hrhs : (M * B₂) i j = M i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [B₂]
        · intro k _ hki
          simp [B₂, hki, Ne.symm hij]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hlhs, hrhs] at hc
      exact hc.symm
  have htr_M : M.trace = 0 := by
    unfold Matrix.trace Matrix.diag
    dsimp only [M]
    rw [← integral_finsetSum _ fun k _ => hint k k]
    have hpt : (fun g : SUN N => ∑ k : Fin N, sunAdjoint g X k k) = fun _ => (0 : ℂ) := by
      funext g
      change (sunAdjoint g X).trace = 0
      rw [sunAdjoint_trace, hXtr]
    rw [hpt, integral_zero]
  by_cases hab : a = b
  · subst hab
    have hsum : M.trace = (N : ℂ) * M a a := by
      unfold Matrix.trace Matrix.diag
      have hconst : ∀ k : Fin N, M k k = M a a := fun k => hdiag_eq k a
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [htr_M] at hsum
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    exact (mul_eq_zero.mp hsum.symm).resolve_left hNc
  · exact hoff a b hab

/-- Real/imaginary component corollary `∫ g : SUN N, cPart s (sunAdjoint g X a b) dμ_Haar(g) = 0`
for every traceless `X`. -/
theorem integral_sunHaar_cPart_conj_eq_zero {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hXtr : X.trace = 0) (s : Fin 2) (a b : Fin N) :
    ∫ g : SUN N, cPart s (sunAdjoint g X a b) ∂(sunHaar N) = 0 := by
  have hz := integral_sunHaar_conj_entry_eq_zero hXtr a b
  have hint : Integrable (fun g : SUN N => sunAdjoint g X a b) (sunHaar N) :=
    (continuous_sunAdjoint_entry X a b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold cPart
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    exact (Complex.reCLM.integral_comp_comm hint).trans (by rw [hz, map_zero])
  · simp only [hs, ↓reduceIte]
    exact (Complex.imCLM.integral_comp_comm hint).trans (by rw [hz, map_zero])

/-- **Exact Non-Abelian Spatial Holonomy Diagonalization & Off-Diagonal Annihilation Theorem**:
For any finite spatial set `S` (`[Fintype S]`), any spatial propagation kernel `E : S → S → ℝ`, and
any traceless `𝔰𝔲(N)` field `Φ : S → Matrix (Fin N) (Fin N) ℂ` (`∀ x, (Φ x).trace = 0`), averaging
under independent `SU(N)` slice holonomies `u ~ ⨂_{x ∈ S} sunHaar N` annihilates all off-diagonal
`x ≠ y` terms and preserves the diagonal Hilbert–Schmidt norms:
`𝔼_u[∑_{x, y} E(x, y) Re Tr((Ad(u_x) Φ_x)ᴴ (Ad(u_y) Φ_y))] = ∑_x E(x, x) Re Tr((Φ_x)ᴴ Φ_x)`. -/
theorem integral_nonAbelianSpatialHolonomy_quadForm_eq_diag
    {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (E : S → S → ℝ) (Φ : S → Matrix (Fin N) (Fin N) ℂ)
    (hΦ_tr : ∀ x : S, (Φ x).trace = 0) :
    (∫ u : S → SUN N,
        (∑ x : S, ∑ y : S,
          E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re)
        ∂(Measure.pi fun _ : S => sunHaar N)) =
      ∑ x : S, E x x * ((Φ x)ᴴ * Φ x).trace.re := by
  let μS : Measure (S → SUN N) := Measure.pi fun _ : S => sunHaar N
  have hhs_expand : ∀ (x y : S) (u : S → SUN N),
      ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re =
        ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
          cPart s (sunAdjoint (u x) (Φ x) a b) *
            cPart s (sunAdjoint (u y) (Φ y) a b) := by
    intro x y u
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    simp [cPart, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hterm_cont : ∀ x y : S,
      Continuous (fun u : S → SUN N =>
        E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) := by
    intro x y
    have hpt : (fun u : S → SUN N =>
        E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) =
        fun u : S → SUN N => E x y *
          ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
            cPart s (sunAdjoint (u x) (Φ x) a b) *
              cPart s (sunAdjoint (u y) (Φ y) a b) :=
      funext fun u => congrArg (E x y * ·) (hhs_expand x y u)
    rw [hpt]
    refine continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun s _ => ?_)
    exact ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ x) a b).comp
        (continuous_apply x))).mul
      ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ y) a b).comp
        (continuous_apply y)))
  change (∫ u : S → SUN N,
      (∑ x : S, ∑ y : S,
        E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) ∂μS) = _
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (hterm_cont x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ =>
    (hterm_cont x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [Finset.sum_eq_single x]
  · have hdiag : (fun u : S → SUN N =>
        E x x * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u x) (Φ x)).trace.re) =
        fun _ => E x x * ((Φ x)ᴴ * Φ x).trace.re := by
      funext u
      rw [sunAdjoint_hsNormSq]
    rw [hdiag, integral_const]
    have hprob : μS.real Set.univ = 1 := by
      dsimp only [μS]; simp [Measure.real, measure_univ]
    rw [hprob, one_smul]
  · intro y _ hyx
    have hpt : (fun u : S → SUN N =>
        E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) =
        fun u : S → SUN N => E x y *
          ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
            cPart s (sunAdjoint (u x) (Φ x) a b) *
              cPart s (sunAdjoint (u y) (Φ y) a b) :=
      funext fun u => congrArg (E x y * ·) (hhs_expand x y u)
    rw [hpt, integral_const_mul]
    suffices hz : (∫ u : S → SUN N,
        (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
          cPart s (sunAdjoint (u x) (Φ x) a b) *
            cPart s (sunAdjoint (u y) (Φ y) a b)) ∂μS) = 0 by
      rw [hz, mul_zero]
    have hsub_cont : ∀ a b s,
        Continuous (fun u : S → SUN N =>
          cPart s (sunAdjoint (u x) (Φ x) a b) *
            cPart s (sunAdjoint (u y) (Φ y) a b)) := fun a b s =>
      ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ x) a b).comp
        (continuous_apply x))).mul
      ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ y) a b).comp
        (continuous_apply y)))
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun s _ =>
        (hsub_cont a b s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun s _ =>
      (hsub_cont a b s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [integral_finsetSum _ fun s _ =>
      (hsub_cont a b s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_eq_zero fun s _ => ?_
    let f : S → SUN N → ℝ := fun z g =>
      if z = x then cPart s (sunAdjoint g (Φ x) a b)
      else if z = y then cPart s (sunAdjoint g (Φ y) a b)
      else 1
    have hprod_eq : (fun u : S → SUN N =>
        cPart s (sunAdjoint (u x) (Φ x) a b) *
          cPart s (sunAdjoint (u y) (Φ y) a b)) =
        fun u : S → SUN N => ∏ z : S, f z (u z) := by
      funext u
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
      rw [← Finset.mul_prod_erase _ _ hy_mem]
      have hrest : ∏ z ∈ (Finset.univ.erase x).erase y, f z (u z) = 1 := by
        refine Finset.prod_eq_one fun z hz => ?_
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        simp [f, hzx, hzy]
      rw [hrest, mul_one]
      simp [f, hyx]
    rw [hprod_eq]
    dsimp only [μS]
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    simp only [f, ↓reduceIte]
    exact integral_sunHaar_cPart_conj_eq_zero (hΦ_tr x) s a b
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- **Quantitative Non-Abelian Spatial Holonomy Contraction Bound (Including `k = 0`)**:
Whenever the diagonal return weight of the spatial propagator satisfies `∀ x, E x x ≤ ρ` (for the
3D lattice propagator `E = exp(-ω)`, `E(x, x) → 0.25867 < 1`), independent `SU(N)` slice holonomies
contract the expected quadratic form of **every** traceless `𝔰𝔲(N)` state `Φ` (including the
spatially constant `k = 0` zero mode!) by `ρ`. -/
theorem integral_nonAbelianSpatialHolonomy_quadForm_le
    {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (E : S → S → ℝ) {ρ : ℝ} (hE_diag : ∀ x : S, E x x ≤ ρ)
    (Φ : S → Matrix (Fin N) (Fin N) ℂ) (hΦ_tr : ∀ x : S, (Φ x).trace = 0) :
    (∫ u : S → SUN N,
        (∑ x : S, ∑ y : S,
          E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re)
        ∂(Measure.pi fun _ : S => sunHaar N)) ≤
      ρ * ∑ x : S, ((Φ x)ᴴ * Φ x).trace.re := by
  rw [integral_nonAbelianSpatialHolonomy_quadForm_eq_diag E Φ hΦ_tr, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hhs_nn : 0 ≤ ((Φ x)ᴴ * Φ x).trace.re := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    rw [TruthMines.Core.complex_star_mul_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  exact mul_le_mul_of_nonneg_right (hE_diag x) hhs_nn

/-- **Unbroken-Cartan / Georgi–Glashow Litmus Counterpart (`k = 0` Zero-Mode Survival)**:
In sharp contrast to `integral_nonAbelianSpatialHolonomy_quadForm_le`, if a holonomy configuration
`u : S → SUN N` preserves a traceless Cartan direction `H₀` (`∀ x, (u x).1 * H₀ = H₀ * (u x).1`, as
holds almost surely on the unbroken `U(1)_γ` photon generator in unitary-gauge 4D Georgi–Glashow or
single-group 4D `SU(4)` adjoint-Higgs) and `E` is Markov-normalized (`∀ x, ∑ y, E x y = 1`), then
the normalized spatially constant `k = 0` mode `Φ_const(x) = |S|^{-1/2} H₀` experiences **zero**
contraction (`= Re Tr(H₀ᴴ H₀)`) at every spatial volume `|S| ≥ 1`. -/
theorem unbrokenCartanSpatialHolonomy_quadForm_eq_const
    {N : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (E : S → S → ℝ) (hE_markov : ∀ x : S, ∑ y : S, E x y = 1)
    (H₀ : Matrix (Fin N) (Fin N) ℂ)
    (u : S → SUN N) (hu_comm : ∀ x : S, (u x).1 * H₀ = H₀ * (u x).1) :
    let Φ_const : S → Matrix (Fin N) (Fin N) ℂ :=
      fun _ => (((1 / Real.sqrt (Fintype.card S : ℝ)) : ℝ) : ℂ) • H₀
    (∑ x : S, ∑ y : S,
        E x y * ((sunAdjoint (u x) (Φ_const x))ᴴ * sunAdjoint (u y) (Φ_const y)).trace.re) =
      (H₀ᴴ * H₀).trace.re := by
  intro Φ_const
  have hadj_const : ∀ x : S, sunAdjoint (u x) (Φ_const x) = Φ_const x := by
    intro x
    dsimp only [Φ_const]
    unfold sunAdjoint
    rw [Matrix.mul_smul, Matrix.smul_mul, hu_comm x, Matrix.mul_assoc]
    have hinv : (u x).1 * ((u x)⁻¹).1 = 1 := by
      change (u x * (u x)⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
    rw [hinv, Matrix.mul_one]
  simp_rw [hadj_const]
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := ne_of_gt hS_pos
  let c : ℝ := 1 / Real.sqrt (Fintype.card S : ℝ)
  have hnorm_pt : ((Φ_const (Classical.arbitrary S))ᴴ *
      Φ_const (Classical.arbitrary S)).trace.re =
      c ^ 2 * (H₀ᴴ * H₀).trace.re := by
    dsimp only [Φ_const, c]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hconst_xy : ∀ x y : S,
      ((Φ_const x)ᴴ * Φ_const y).trace.re = c ^ 2 * (H₀ᴴ * H₀).trace.re :=
    fun _ _ => hnorm_pt
  simp_rw [hconst_xy, ← Finset.sum_mul, hE_markov, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hc2 : c ^ 2 = 1 / (Fintype.card S : ℝ) := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hS_pos)]
  rw [hc2]
  field_simp [hS_ne]

/-- **Correlated Non-Abelian Spatial Holonomy Schur Contraction Theorem (Bridging Intermediate to
Physical Scale)**:
For **any** probability measure `μ` on slice holonomies `u : S → SUN N` (not assumed spatially
independent), any symmetric nonnegative Markov spatial propagator `E : S → S → ℝ` (`E x y = E y x`,
`0 ≤ E x y`, `∑ y, E x y = 1`), and any symmetric nonnegative adjoint correlation envelope
`κ : S → S → ℝ` bounding pairwise adjoint correlations of `Φ : S → Matrix (Fin N) (Fin N) ℂ`:
if the uniform spatial-decorrelation deficit satisfies `∀ x, γ ≤ ∑ y, E x y * (1 - κ x y)`, then
`|𝔼_μ[∑_{x, y} E(x, y) Re Tr((Ad(u_x) Φ_x)ᴴ (Ad(u_y) Φ_y))]| ≤ (1 - γ) * ∑_x Re Tr((Φ_x)ᴴ Φ_x)`
across **all** modes on `S` (including the `k = 0` spatially constant mode). -/
theorem abs_integral_correlatedSpatialHolonomy_quadForm_le
    {N : ℕ} {S : Type*} [Fintype S]
    (μ : Measure (S → SUN N)) [IsProbabilityMeasure μ]
    (E κ : S → S → ℝ)
    (hE_symm : ∀ x y : S, E x y = E y x)
    (hE_nn : ∀ x y : S, 0 ≤ E x y)
    (hE_markov : ∀ x : S, ∑ y : S, E x y = 1)
    (hκ_symm : ∀ x y : S, κ x y = κ y x)
    (hκ_nn : ∀ x y : S, 0 ≤ κ x y)
    {γ : ℝ} (hdeficit : ∀ x : S, γ ≤ ∑ y : S, E x y * (1 - κ x y))
    (Φ : S → Matrix (Fin N) (Fin N) ℂ)
    (hcorr : ∀ x y : S,
      |∫ u : S → SUN N,
          ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ| ≤
        κ x y * Real.sqrt (((Φ x)ᴴ * Φ x).trace.re) *
          Real.sqrt (((Φ y)ᴴ * Φ y).trace.re)) :
    |∫ u : S → SUN N,
        (∑ x : S, ∑ y : S,
          E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) ∂μ| ≤
      (1 - γ) * ∑ x : S, ((Φ x)ᴴ * Φ x).trace.re := by
  let nrm : S → ℝ := fun x => ((Φ x)ᴴ * Φ x).trace.re
  have hnrm_nn : ∀ x : S, 0 ≤ nrm x := by
    intro x
    dsimp only [nrm]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    rw [TruthMines.Core.complex_star_mul_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hinner_cont : ∀ x y : S,
      Continuous (fun u : S → SUN N =>
        ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) := by
    intro x y
    have hpt : (fun u : S → SUN N =>
        ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) =
        fun u : S → SUN N =>
          ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
            cPart s (sunAdjoint (u x) (Φ x) a b) *
              cPart s (sunAdjoint (u y) (Φ y) a b) := by
      funext u
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.sum_univ_two]
      simp [cPart, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hpt]
    refine continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun s _ => ?_
    exact ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ x) a b).comp
        (continuous_apply x))).mul
      ((continuous_cPart s).comp ((continuous_sunAdjoint_entry (Φ y) a b).comp
        (continuous_apply y)))
  have hint_xy : ∀ x y : S,
      Integrable (fun u : S → SUN N =>
        E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) μ :=
    fun x y => ((continuous_const.mul (hinner_cont x y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hpush :
      (∫ u : S → SUN N,
        (∑ x : S, ∑ y : S,
          E x y * ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re) ∂μ) =
      ∑ x : S, ∑ y : S,
        E x y * ∫ u : S → SUN N,
          ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint_xy x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hint_xy x y]
    refine Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  rw [hpush]
  have hstep1 :
      |∑ x : S, ∑ y : S,
        E x y * ∫ u : S → SUN N,
          ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ| ≤
      ∑ x : S, ∑ y : S, E x y * κ x y * ((nrm x + nrm y) / 2) := by
    calc
      |∑ x : S, ∑ y : S,
          E x y * ∫ u : S → SUN N,
            ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ|
          ≤ ∑ x : S,
              |∑ y : S, E x y * ∫ u : S → SUN N,
                ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : S, ∑ y : S,
            |E x y * ∫ u : S → SUN N,
              ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : S, ∑ y : S, E x y * κ x y * ((nrm x + nrm y) / 2) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hE_nn x y)]
            have hc := mul_le_mul_of_nonneg_left (hcorr x y) (hE_nn x y)
            have hamgm : Real.sqrt (nrm x) * Real.sqrt (nrm y) ≤ (nrm x + nrm y) / 2 := by
              have hsq := sq_nonneg (Real.sqrt (nrm x) - Real.sqrt (nrm y))
              have hx2 : Real.sqrt (nrm x) ^ 2 = nrm x := Real.sq_sqrt (hnrm_nn x)
              have hy2 : Real.sqrt (nrm y) ^ 2 = nrm y := Real.sq_sqrt (hnrm_nn y)
              nlinarith
            have hEκ_nn : 0 ≤ E x y * κ x y := mul_nonneg (hE_nn x y) (hκ_nn x y)
            calc
              E x y * |∫ u : S → SUN N,
                  ((sunAdjoint (u x) (Φ x))ᴴ * sunAdjoint (u y) (Φ y)).trace.re ∂μ|
                  ≤ E x y * (κ x y * Real.sqrt (nrm x) * Real.sqrt (nrm y)) := hc
              _ = (E x y * κ x y) * (Real.sqrt (nrm x) * Real.sqrt (nrm y)) := by ring
              _ ≤ (E x y * κ x y) * ((nrm x + nrm y) / 2) :=
                    mul_le_mul_of_nonneg_left hamgm hEκ_nn
  have hsymm_sum :
      (∑ x : S, ∑ y : S, E x y * κ x y * ((nrm x + nrm y) / 2)) =
        ∑ x : S, (∑ y : S, E x y * κ x y) * nrm x := by
    have hsplit : ∀ x y : S,
        E x y * κ x y * ((nrm x + nrm y) / 2) =
          (1 / 2 : ℝ) * (E x y * κ x y * nrm x) + (1 / 2 : ℝ) * (E x y * κ x y * nrm y) :=
      fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        (∑ x : S, ∑ y : S, E x y * κ x y * nrm y) =
          ∑ x : S, ∑ y : S, E x y * κ x y * nrm x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [hE_symm x y, hκ_symm x y]
    rw [hswap]
    have hcombine : ∀ a : ℝ, (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * a = a := fun a => by ring
    rw [hcombine]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  rw [hsymm_sum] at hstep1
  refine le_trans hstep1 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hrow : ∑ y : S, E x y * κ x y ≤ 1 - γ := by
    have hid : (∑ y : S, E x y * κ x y) + (∑ y : S, E x y * (1 - κ x y)) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y : S, E x y * κ x y + E x y * (1 - κ x y) = E x y := fun _ => by ring
      simp_rw [hpt]
      exact hE_markov x
    linarith [hdeficit x]
  exact mul_le_mul_of_nonneg_right hrow (hnrm_nn x)

end TruthMines.YangMills4DMassGap
