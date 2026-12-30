-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicGroupHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.WeilShellCutoff4
import TruthMines.Core.MeasureTheory.FactorizationHaar

/-! # Equivariant polynomial centralizer coordinate for actual Cartan cosets

The inverse group matrix followed by the Cartan evaluation matrix determines
the coefficient of the first-vector cyclic-frame factorization. Its behavior
under subgroup multiplication is proved on the entire chart, not merely for
one representative. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

/-- The inverse centralizer factor B in g = P B⁻¹, realized in the native
polynomial commutant. -/
def centralizerFirstVector4 (d : V4) (g : RealGL4) : M4 :=
  companionCentralizerLinear4 d (fun i => g⁻¹.val i 0)

private theorem commute_inverse_matrix4 (u : RealGL4) (d : V4)
    (h : Commute u.val (companionMatrix4 d)) : Commute u⁻¹.val (companionMatrix4 d) := by
  change u⁻¹.val * companionMatrix4 d = companionMatrix4 d * u⁻¹.val
  have hL : u.val * u⁻¹.val = 1 := u.val_inv
  have hR : u⁻¹.val * u.val = 1 := u.inv_val
  calc
    _ = ((u⁻¹.val * companionMatrix4 d) * u.val) * u⁻¹.val := by
      rw [Matrix.mul_assoc, hL,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_assoc u⁻¹.val,← h.eq,← Matrix.mul_assoc,hR,Matrix.one_mul]

/-- Exact right-equivariance of the inverse commutant factor. -/
theorem centralizerFirstVector_mul4 (d : V4) (g u : RealGL4)
    (hu : Commute u.val (companionMatrix4 d)) :
    centralizerFirstVector4 d (g*u) = u⁻¹.val * centralizerFirstVector4 d g := by
  apply companionCentralizer_eq_of_col4 d
  · exact companionCentralizerLinear4_commutes d _
  · exact (commute_inverse_matrix4 u d hu).mul_left (companionCentralizerLinear4_commutes d _)
  · intro i
    rw [centralizerFirstVector4,companionCentralizerLinear4_col,_root_.mul_inv_rev]
    change (u⁻¹.val * g⁻¹.val) i 0 = _
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [centralizerFirstVector4,companionCentralizerLinear4_col]

private theorem firstVector_det_ne_zero_mul_iff4 (d : V4) (g u : RealGL4)
    (hu : Commute u.val (companionMatrix4 d)) :
    (centralizerFirstVector4 d (g*u)).det ≠ 0 ↔ (centralizerFirstVector4 d g).det ≠ 0 := by
  rw [centralizerFirstVector_mul4 d g u hu,Matrix.det_mul,mul_ne_zero_iff]
  simp [u.det_ne_zero]

/-- The invariant open chart in the original left-Cartan coordinates. -/
def cartanProductChartDomain4 (d : V4) (S : RealGL4) : Set RealGL4 :=
  {g | (centralizerFirstVector4 d (g⁻¹*S)).det ≠ 0}

private theorem continuous_centralizerFirstVector4 (d : V4) :
    Continuous (centralizerFirstVector4 d) := by
  apply (companionCentralizerLinear4 d).toContinuousLinearMap.continuous.comp
  exact continuous_pi fun i => (continuous_apply 0).comp ((continuous_apply i).comp
    ((realGL_chart 4).continuous.comp continuous_inv))

theorem isOpen_cartanProductChartDomain4 (d : V4) (S : RealGL4) :
    IsOpen (cartanProductChartDomain4 d S) :=
  isOpen_ne_fun ((continuous_centralizerFirstVector4 d).comp
    (continuous_inv.mul continuous_const)).matrix_det continuous_const

/-- Full measure for the left-Cartan chart, from the full measure of the
right-centralizer chart and actual group inversion/right translation. -/
theorem ae_cartanProductChartDomain4 (d : V4) (S : RealGL4) :
    ∀ᵐ g : RealGL4 ∂realGLWeighted 4, g ∈ cartanProductChartDomain4 d S := by
  let : IsMulRightInvariant (realGLHaar 4) := realGLHaar_rightInvariant 4
  have hm := (measurePreserving_mul_right (realGLHaar 4) S).comp (realGLHaar_inv_measurePreserving 4)
  have he := hm.quasiMeasurePreserving.ae (ae_centralizerProductRange4 d)
  suffices hh : ∀ᵐ g : RealGL4 ∂realGLHaar 4, g ∈ cartanProductChartDomain4 d S by
    exact (ae_le_iff_absolutelyContinuous.mpr realGLWeighted_ac_Haar4) hh
  filter_upwards [he] with g hg
  have hh : (companionCentralizerLinear4 d (fun i => ((g⁻¹*S).val)⁻¹ i 0)).det ≠ 0 := hg.2
  change (companionCentralizerLinear4 d (fun i => (g⁻¹*S)⁻¹.val i 0)).det ≠ 0
  rw [GeneralLinearGroup.coe_inv]
  exact hh

variable (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
variable (hcomm : ∀ u : H, Commute (S⁻¹*u.val*S).val (companionMatrix4 d))
variable (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)

include hcomm in
/-- Invariance of the actual chart under subgroup multiplication. -/
theorem cartanProductChartDomain_stable4 (u : H) (g : RealGL4) :
    u.val*g ∈ cartanProductChartDomain4 d S ↔ g ∈ cartanProductChartDomain4 d S := by
  let v := S⁻¹*u.val⁻¹*S
  have hv : v = (S⁻¹*u.val*S)⁻¹ := by dsimp [v]; group
  have hvc : Commute v.val (companionMatrix4 d) := by
    rw [hv]
    exact commute_inverse_matrix4 _ _ (hcomm u)
  change (centralizerFirstVector4 d ((u.val*g)⁻¹*S)).det ≠ 0 ↔
    (centralizerFirstVector4 d (g⁻¹*S)).det ≠ 0
  rw [show (u.val*g)⁻¹*S = (g⁻¹*S)*v by dsimp [v]; group]
  exact firstVector_det_ne_zero_mul_iff4 d _ _ hvc

/-- The actual group-valued centralizer coordinate on the full-measure chart,
extended by the identity only on its exceptional complement. -/
def cartanCentralizerCoordinate4 (g : RealGL4) : H :=
  if hg : g ∈ cartanProductChartDomain4 d S then
    let B := Matrix.GeneralLinearGroup.mkOfDetNeZero (centralizerFirstVector4 d (g⁻¹*S)) hg
    ⟨S*B*S⁻¹,hmem B (companionCentralizerLinear4_commutes d _)⟩
  else 1

include hmem in
theorem cartanCentralizerCoordinate_val4 (g : RealGL4)
    (hg : g ∈ cartanProductChartDomain4 d S) :
    (cartanCentralizerCoordinate4 H d S hmem g).val.val =
      S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val := by
  rw [cartanCentralizerCoordinate4,dite_eq_left hg]
  rfl

include hmem in
/-- Measurability of the genuine group-valued polynomial coordinate. -/
theorem measurable_cartanCentralizerCoordinate4 :
    Measurable (cartanCentralizerCoordinate4 H d S hmem) := by
  have hm : Measurable (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val.val) := by
    have hf : Continuous (fun g : RealGL4 => S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val) :=
      (continuous_const.mul ((continuous_centralizerFirstVector4 d).comp
        (continuous_inv.mul continuous_const))).mul continuous_const
    have he : (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val.val) =
        fun g => if g ∈ cartanProductChartDomain4 d S then S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val else 1 := by
      funext g
      by_cases hg : g ∈ cartanProductChartDomain4 d S
      · rw [ite_eq_left hg,cartanCentralizerCoordinate_val4 H d S hmem g hg]
      · rw [ite_eq_right hg,cartanCentralizerCoordinate4,dite_eq_right hg]
        rfl
    rw [he]
    exact Measurable.ite (isOpen_cartanProductChartDomain4 d S).measurableSet hf.measurable measurable_const
  have hv : Measurable (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val) :=
    (realGL_chart 4).measurableEmbedding.measurable_comp_iff.mp hm
  exact hv.subtype_mk

include hcomm hmem in
/-- Equivariance in the chart required by the actual Weil shell formula. -/
theorem cartanCentralizerCoordinate_mul4 (u : H) (g : RealGL4)
    (hg : g ∈ cartanProductChartDomain4 d S) :
    cartanCentralizerCoordinate4 H d S hmem (u.val*g) = u*cartanCentralizerCoordinate4 H d S hmem g := by
  have hgu := (cartanProductChartDomain_stable4 H d S hcomm u g).mpr hg
  apply Subtype.ext
  apply Units.ext
  change (cartanCentralizerCoordinate4 H d S hmem (u.val*g)).val.val =
    u.val.val * (cartanCentralizerCoordinate4 H d S hmem g).val.val
  rw [cartanCentralizerCoordinate_val4 H d S hmem _ hgu,cartanCentralizerCoordinate_val4 H d S hmem _ hg]
  let v := S⁻¹*u.val⁻¹*S
  have hv : v⁻¹ = S⁻¹*u.val*S := by dsimp [v]; group
  have hvc : Commute v.val (companionMatrix4 d) := by
    have hv' : v = (S⁻¹*u.val*S)⁻¹ := by dsimp [v]; group
    rw [hv']
    exact commute_inverse_matrix4 _ _ (hcomm u)
  rw [show (u.val*g)⁻¹*S = (g⁻¹*S)*v by dsimp [v]; group,
    centralizerFirstVector_mul4 d _ _ hvc,hv]
  change S.val * ((S⁻¹.val * u.val.val * S.val) * centralizerFirstVector4 d (g⁻¹*S)) * S⁻¹.val = _
  have hS : S.val * S⁻¹.val = 1 := S.val_inv
  calc
    _ = (S.val*S⁻¹.val)*u.val.val*S.val*centralizerFirstVector4 d (g⁻¹*S)*S⁻¹.val := by noncomm_ring
    _ = _ := by rw [hS,Matrix.one_mul]; noncomm_ring

/-- The normalization by a positive compact shell in the frozen statement,
for an actual equivariant subgroup coordinate on a full-measure chart. -/
theorem realQuotientMeasureAbelian4_eq_shellMembership4
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x*y = y*x)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V)
    (D : Set RealGL4) (hD : MeasurableSet D) (hfull : ∀ᵐ g ∂realGLWeighted 4, g ∈ D)
    (hstable : ∀ (u : H) (g : RealGL4), u.val*g ∈ D ↔ g ∈ D)
    (χ : RealGL4 → H) (hχ : Measurable χ)
    (heq : ∀ (u : H) (g : RealGL4), g ∈ D → (χ (u.val*g) ∈ B ↔ u*χ g ∈ B)) :
    realQuotientMeasureAbelian4 H hH hComm B V =
      (ENNReal.ofReal V)⁻¹ • ((realGLWeighted 4).restrict (χ ⁻¹' B)).map (inverseCoset H) := by
  let : LocallyCompactSpace M4 := inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → RealGL4)).secondCountableTopology
  let : BorelSpace H := Subtype.borelSpace _
  let : IsHaarMeasure (realGLWeighted 4) := realGLWeighted4_isHaar
  let μ₀ : Measure H := Measure.haar
  let a := Place.positiveOrOne (V * (μ₀.real B)⁻¹)
  let η : Measure H := ENNReal.ofReal a • μ₀
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne'
  let : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ₀ ha₀ ENNReal.ofReal_ne_top
  let : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  have hB₀ : μ₀ B ≠ 0 := (measure_pos_of_nonempty_interior μ₀ hBint).ne'
  have hBtop : μ₀ B ≠ ∞ := hBcompact.measure_lt_top.ne
  have hBreal : 0 < (μ₀ B).toReal := ENNReal.toReal_pos hB₀ hBtop
  have ha : a = V * (μ₀ B).toReal⁻¹ := by
    change Place.positiveOrOne (V * (μ₀ B).toReal⁻¹) = _
    simp [Place.positiveOrOne,mul_pos hV (inv_pos.mpr hBreal)]
  have hηB : η B = ENNReal.ofReal V := by
    change (ENNReal.ofReal a • μ₀) B = _
    rw [Measure.smul_apply,smul_eq_mul,ha]
    calc
      _ = ENNReal.ofReal (V * (μ₀ B).toReal⁻¹) * ENNReal.ofReal ((μ₀ B).toReal) := by
        rw [ENNReal.ofReal_toReal hBtop]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hBreal.ne']
  change quotientMeasureLCSC H (realGLWeighted 4) η hH = _
  rw [quotientMeasureLCSC_eq_shell_restriction_mem4 H hH (realGLWeighted 4) η D hD hfull hstable
      χ hχ B hBcompact.measurableSet heq
      (by rw [hηB]; exact (ENNReal.ofReal_pos.mpr hV).ne') (by rw [hηB]; exact ENNReal.ofReal_ne_top),hηB]

/-- Genuine equivariance is a special case of shell-membership
equivariance; the latter also allows the sign of a split factor to be
absorbed into a compact coordinate. -/
theorem realQuotientMeasureAbelian4_eq_equivariantShell4
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x*y = y*x)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V)
    (D : Set RealGL4) (hD : MeasurableSet D) (hfull : ∀ᵐ g ∂realGLWeighted 4, g ∈ D)
    (hstable : ∀ (u : H) (g : RealGL4), u.val*g ∈ D ↔ g ∈ D)
    (χ : RealGL4 → H) (hχ : Measurable χ)
    (heq : ∀ (u : H) (g : RealGL4), g ∈ D → χ (u.val*g) = u*χ g) :
    realQuotientMeasureAbelian4 H hH hComm B V =
      (ENNReal.ofReal V)⁻¹ • ((realGLWeighted 4).restrict (χ ⁻¹' B)).map (inverseCoset H) :=
  realQuotientMeasureAbelian4_eq_shellMembership4 H hH hComm B hBcompact hBint V hV
    D hD hfull hstable χ hχ (fun u g hg => by rw [heq u g hg])

include hcomm hmem in
/-- Exact compatibility of the left-Cartan shell restriction with the
actual Haar normalization in the frozen statement. -/
theorem realQuotientMeasureAbelian4_eq_shell
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x*y = y*x)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V) :
    realQuotientMeasureAbelian4 H hH hComm B V =
      (ENNReal.ofReal V)⁻¹ • ((realGLWeighted 4).restrict
        ((cartanCentralizerCoordinate4 H d S hmem) ⁻¹' B)).map (inverseCoset H) :=
  realQuotientMeasureAbelian4_eq_equivariantShell4 H hH hComm B hBcompact hBint V hV _
      (isOpen_cartanProductChartDomain4 d S).measurableSet (ae_cartanProductChartDomain4 d S)
      (cartanProductChartDomain_stable4 H d S hcomm)
      (cartanCentralizerCoordinate4 H d S hmem)
      (measurable_cartanCentralizerCoordinate4 H d S hmem)
      (cartanCentralizerCoordinate_mul4 H d S hcomm hmem)

/-- Inversion of the compact reference shell does not change the Haar
calibration.  This permits the direct commutant coordinates in the cyclic
product chart rather than their inverses. -/
theorem realQuotientMeasureAbelian4_inv_shell
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x*y = y*x)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) :
    realQuotientMeasureAbelian4 H hH hComm (Inv.inv ⁻¹' B) V =
      realQuotientMeasureAbelian4 H hH hComm B V := by
  let : LocallyCompactSpace M4 := inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → RealGL4)).secondCountableTopology
  let : BorelSpace H := Subtype.borelSpace _
  let μ₀ : Measure H := Measure.haar
  let : IsMulRightInvariant μ₀ := ⟨fun g => by
    have hL : Measure.map (g * ·) μ₀ = μ₀ := map_mul_left_eq_self μ₀ g
    have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  let C : TopologicalSpace.PositiveCompacts H := ⟨⟨B,hBcompact⟩,hBint⟩
  let : IsInvInvariant μ₀ := TruthMines.Core.MeasureTheory.HaarFactorization.invInvariant_of_left_right μ₀ C
  have hB : μ₀ (Inv.inv ⁻¹' B) = μ₀ B :=
    (Measure.measurePreserving_inv μ₀).measure_preimage hBcompact.measurableSet.nullMeasurableSet
  have hBr : μ₀.real (Inv.inv ⁻¹' B) = μ₀.real B := congrArg ENNReal.toReal hB
  let f (r : ℝ) : Measure (RealGL4 ⧸ H) :=
    let a := ENNReal.ofReal (Place.positiveOrOne (V * r⁻¹))
    let η : Measure H := a • μ₀
    let : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ₀
      (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne' ENNReal.ofReal_ne_top
    let : IsMulRightInvariant η := ⟨fun g => by
      have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
      have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
      rwa [hEq]⟩
    quotientMeasureLCSC H (realGLWeighted 4) η hH
  change f (μ₀.real (Inv.inv ⁻¹' B)) = f (μ₀.real B)
  exact congrArg f hBr

include hcomm hmem in
theorem realQuotientMeasureAbelian4_eq_inverseShell4
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x*y = y*x)
    (B : Set H) (hBcompact : IsCompact B) (hBint : (interior B).Nonempty)
    (V : ℝ) (hV : 0 < V) :
    realQuotientMeasureAbelian4 H hH hComm B V =
      (ENNReal.ofReal V)⁻¹ • ((realGLWeighted 4).restrict
        ((cartanCentralizerCoordinate4 H d S hmem) ⁻¹' (Inv.inv ⁻¹' B))).map (inverseCoset H) := by
  have hE : (Inv.inv ⁻¹' B) = (Inv.inv '' B) := by
    ext g
    constructor
    · intro hg; exact ⟨g⁻¹,hg,inv_inv g⟩
    · rintro ⟨g,hg,rfl⟩; simpa using hg
  have hC : IsCompact (Inv.inv ⁻¹' B) := hE ▸ hBcompact.image continuous_inv
  have hI : (interior (Inv.inv ⁻¹' B)).Nonempty := by
    obtain ⟨g,hg⟩ := hBint
    refine ⟨g⁻¹,?_⟩
    have hsub : Inv.inv ⁻¹' interior B ⊆ Inv.inv ⁻¹' B := preimage_mono interior_subset
    apply interior_mono hsub
    rw [(isOpen_interior.preimage continuous_inv).interior_eq]
    simpa using hg
  rw [← realQuotientMeasureAbelian4_inv_shell H hH hComm B hBcompact hBint V]
  exact realQuotientMeasureAbelian4_eq_shell H d S hcomm hmem hH hComm _ hC hI V hV

end TruthMines.Results.GL4BeyondEndoscopy
