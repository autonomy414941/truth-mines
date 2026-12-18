module

public import TruthMines.YangMills4DMassGap.ToronModuliObstructionAndMaxwellRGLinearization

/-!
# Complete 4D Toron Flat-Connection Moduli Classification & Lüscher Commutator Action, Time-Uniform Box Maxwell/Balaban Small-Field Coercivity, and Exact Newton–Schulz Unitary Polar RG Blocking

Advances the non-perturbative weak-coupling (`β → ∞`) core of four-dimensional `SU(N)` (`N ≥ 2`)
Wilson lattice gauge theory on periodic 4D tori in three tightly connected directions:

1. **Exact Lüscher Non-Abelian Quartic Toron Action, Complete 4D Flat-Connection Moduli
   Classification (`Hom(π₁(𝕋⁴), SU(N)) / SU(N)`), and Dynamical Weak-Coupling Localization onto
   `(SU(N)⁴)_{comm}` (`toronRootLink`, `combToronModes`, `combToronProjection`,
   `toronModuliSheetPlaquettes`, `luscher_toron_commutator_action_and_moduli_classification`,
   `weakCoupling_toron_commutator_and_moduli_localization`)**:
   - Evaluates the exact non-Abelian 4D Wilson action on `toronFlatConfig W` across all `W ∈ SU(N)⁴`,
     deriving Lüscher's finite-volume quartic commutator potential
     `S_W(β, toronFlatConfig W) = (β / (2 N)) ∑_{μ < ν} (∏_α L_α / (L_μ L_ν)) ‖[W_μ, W_ν]‖_F²`
     non-perturbatively at finite lattice spacing.
   - Constructs the canonical comb-gauge toron projection `combToronModes` / `combToronProjection`,
     proving `combToronModes U μ = axisLineHolonomy μ 0 U (L μ)`, rigid origin-conjugation gauge
     covariance, idempotence, and the global non-Abelian Poincaré–Stokes torus inequality bounding
     `‖combGaugeFix U e - combToronProjection U e‖_F²` on **every** 4D link `e` (both bulk
     non-wrapping and boundary wrapping links), yielding the complete classification of all
     zero-action flat 4D `SU(N)` lattice connections:
     `wilsonAction β U = 0 ↔ combGaugeFix U = combToronProjection U ∧ ∀ μ < ν, [W_μ(U), W_ν(U)] = 0`.
   - Proves dynamical weak-coupling (`β → ∞`) localization under the full 4D non-Abelian Wilson
     measure `μ_β` on every even 4D periodic torus (`L_α = 2 M_α ≥ 4`, `1 ≤ β`, `ln β ≤ L_1, L_2, L_3`):
     both `‖[W_μ(U), W_ν(U)]‖_F²` (`O_N((L_μ L_ν)² / β)`) and every link fluctuation
     `‖combGaugeFix U e - combToronProjection U e‖_F²` (`O_N(|S_toron(e)|² / β)`) obey explicit
     second-moment and sub-Gaussian Peierls exponential concentration bounds.

2. **Exact Discrete Maxwell Cohomology `H¹(𝕋⁴)` & Time-Horizon-Independent (`R_0`-Free) 4D Box
   Maxwell Poincaré and Balaban Small-Field Non-Abelian Action Coercivity
   (`discreteExteriorDeriv`, `linearToron1Form`, `isInteriorBoxPlaquette`,
   `discreteMaxwell_hodgeToron_cohomology_and_poincare`,
   `combGauge_box_timeUniform_maxwell_and_balaban_coercivity`)**:
   - Proves that on the periodic 4D torus `𝕋⁴`, the kernel of `discreteExteriorDeriv` on
     comb-tree-vanishing matrix 1-forms is spanned identically by the 4-component harmonic toron
     1-forms `linearToron1Form τ` (`H¹(𝕋⁴)`), with an explicit global Poincaré–Friedrichs
     quadratic coercivity bound modulo `linearToron1Form`.
   - Proves that on any proper 4D sub-box `Λ_R = ∏_{α=0}^3 [0, R_α]` (`R_α < L_α`), all toron zero
     modes disappear and `discreteExteriorDeriv` satisfies a **Euclidean-time-uniform (`R_0`-free)**
     strict Poincaré–Friedrichs inequality with spatial constant
     `C_sp(R) = (R_1 + R_2 + R_3)(R_1 + 1)(R_2 + 1)(R_3 + 1)` completely independent of `R_0` and `L`.
   - Transfers this quadratic Maxwell coercivity non-perturbatively to the **non-Abelian `SU(N)`
     Wilson box action** (Balaban small-field coercivity): whenever interior box links satisfy
     `‖combGaugeFix U e - I_N‖_F² ≤ ε` with `768 C_sp(R) ε ≤ 1` (`ε ≤ 1`), the quartic non-Abelian
     curvature remainder is absorbed into the positive quadratic form, yielding
     `∑_{e ∈ Λ_R} ‖combGaugeFix U e - I_N‖_F² ≤ 8 N C_sp(R) ∑_{p ∈ Λ_R} (1 - Re Tr(U_p) / N)`
     with an `R_0`-independent threshold `ε_R` whose violation probability under `μ_β` decays
     exponentially in `β`.

3. **Exact Newton–Schulz Unitary Polar RG Block-Link Projection & Gauge-Invariant Unitary
   RG-Blocked Plaquette Stability (`rgPolarUnitaryProj`, `rgPolarBlockedPlaquette`,
   `rgPolarUnitaryProj_exact_unitarity_and_staple_stability`,
   `rgPolarBlockedPlaquette_gaugeInvariance_and_weakCoupling_stability`)**:
   - Constructs the exact unitary polar projection `rgPolarUnitaryProj : M_N(ℂ) → M_N(ℂ)` via
     quadratically convergent Newton–Schulz iteration `Y_{k+1} = Y_k + (1/2) Y_k (I_N - Y_k† Y_k)`,
     proving strict unitarity `rgPolarUnitaryProj M ∈ U(N)` whenever `‖I_N - M† M‖_F² < 1`,
     dimension-free closeness `‖rgPolarUnitaryProj M - M‖_F ≤ q / (√2 (1 - q))`, unconditional
     two-sided unitary gauge covariance `rgPolarUnitaryProj (g_L M g_R) = g_L (rgPolarUnitaryProj M) g_R`,
     and exponential small-field stability on 7-path 4D stapled RG block links.
   - Forms the coarse unitary RG-blocked plaquette holonomy `rgPolarBlockedPlaquette U p`, proving
     unconditional local `SU(N)` gauge invariance of its trace and Frobenius defect across all
     configurations `U`, exponential suppression of non-unitarity and large-field events, and
     4D-volume-uniform `O_N(1 / β)` expected RG-blocked Wilson plaquette defect under `μ_β`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Exact Lüscher Non-Abelian Quartic Toron Action, Complete 4D Flat-Connection
Moduli Classification, and Dynamical Weak-Coupling Localization onto `(SU(N)⁴)_{comm}` -/

/-- The 4 origin-anchored wrapping cycle links `e_root(μ) = ((0, ..., L_μ - 1, ..., 0), μ)`
representing the fundamental homotopy generators of the 4D periodic torus `∏_α (ℤ / L_α ℤ)`. -/
def toronRootLink {L : Fin 4 → ℕ} (μ : Fin 4) : Link4D L :=
  (Function.update (0 : Site4D L) μ ((L μ - 1 : ℕ) : ZMod (L μ)), μ)

/-- Canonical 4-component non-Abelian toron moduli map extracting the comb-gauge-fixed holonomies
on the 4 origin-anchored wrapping links `toronRootLink μ` (`= axisLineHolonomy μ 0 U (L μ)`). -/
def combToronModes {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) (μ : Fin 4) : SUN N :=
  combGaugeFix U (toronRootLink μ)

/-- Canonical comb-gauge projection of any 4D `SU(N)` gauge configuration `U` onto the wrapping
toron configuration space `toronFlatConfig (combToronModes U)`. -/
def combToronProjection {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) : GaugeConfig N L :=
  toronFlatConfig (combToronModes U)

private def toronBaseSite {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x : Site4D L) (α : Fin 4) : Site4D L :=
  fun ρ => if ρ < α then x ρ else 0

private def toronCylinderStage {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x : Site4D L) (α μ : Fin 4) (hαμ : α < μ) : Finset (Plaquette4D L) :=
  ((Finset.range (x α).val) ×ˢ (Finset.range (L μ))).image
    (fun sk : ℕ × ℕ =>
      let w0 := Function.update (toronBaseSite x α) α (sk.1 : ZMod (L α))
      (⟨(Function.update w0 μ (sk.2 : ZMod (L μ)), α, μ), hαμ⟩ : Plaquette4D L))

private def toronCylinderPlaquettes {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) : Finset (Plaquette4D L) :=
  let x := e.1
  let μ := e.2
  (if h0 : (0 : Fin 4) < μ then toronCylinderStage x 0 μ h0 else ∅) ∪
  (if h1 : (1 : Fin 4) < μ then toronCylinderStage x 1 μ h1 else ∅) ∪
  (if h2 : (2 : Fin 4) < μ then toronCylinderStage x 2 μ h2 else ∅)

/-- Unified 4D periodic-torus Poincaré–Stokes plaquette sheet connecting any link `e : Link4D L`
(bulk non-wrapping or boundary wrapping) to its canonical toron projection `combToronProjection U e`. -/
def toronModuliSheetPlaquettes {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) : Finset (Plaquette4D L) :=
  let x := e.1
  let μ := e.2
  let cylStage := fun (α : Fin 4) (hαμ : α < μ) =>
    ((Finset.range (x α).val) ×ˢ (Finset.range (L μ))).image
      (fun sk : ℕ × ℕ =>
        let w0 := Function.update (fun ρ : Fin 4 => if ρ < α then x ρ else 0) α (sk.1 : ZMod (L α))
        (⟨(Function.update w0 μ (sk.2 : ZMod (L μ)), α, μ), hαμ⟩ : Plaquette4D L))
  if (x μ).val + 1 = L μ then
    combSheetPlaquettes e ∪
      ((if h0 : (0 : Fin 4) < μ then cylStage 0 h0 else ∅) ∪
       (if h1 : (1 : Fin 4) < μ then cylStage 1 h1 else ∅) ∪
       (if h2 : (2 : Fin 4) < μ then cylStage 2 h2 else ∅))
  else
    combSheetPlaquettes e

private theorem toronModuliSheetPlaquettes_eq {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    toronModuliSheetPlaquettes e =
      if (e.1 e.2).val + 1 = L e.2 then
        combSheetPlaquettes e ∪ toronCylinderPlaquettes e
      else
        combSheetPlaquettes e :=
  rfl

private theorem zmod_val_add_one_lt_local {n : ℕ} [NeZero n] {z : ZMod n}
    (h : z.val + 1 < n) : (z + 1).val = z.val + 1 := by
  have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem zmod_eq_pred_of_val_add_one_eq {n : ℕ} [NeZero n] {z : ZMod n}
    (h : z.val + 1 = n) : z = ((n - 1 : ℕ) : ZMod n) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  apply ZMod.val_injective
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem toronRootLink_wrapping {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (μ : Fin 4) :
    ((toronRootLink (L := L) μ).1 μ).val + 1 = L μ := by
  have hL : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
  unfold toronRootLink
  dsimp only
  rw [Function.update_self, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem sqrt_frobNormSq_mul_sub_one_le_s1 {N : ℕ} (A B : SUN N) :
    Real.sqrt (frobNormSq ((A * B).1 - 1)) ≤
      Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hsplit : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = _
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hsplit]
  calc Real.sqrt (frobNormSq ((A.1 - 1) * B.1 + (B.1 - 1)))
      ≤ Real.sqrt (frobNormSq ((A.1 - 1) * B.1)) + Real.sqrt (frobNormSq (B.1 - 1)) :=
        sqrt_frobNormSq_add_le _ _
    _ = Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
        rw [frobNormSq_mul_unitary_right _ hB]

private theorem sqrt_frobNormSq_sub_le_s1 {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A - C)) ≤
      Real.sqrt (frobNormSq (A - B)) + Real.sqrt (frobNormSq (B - C)) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact sqrt_frobNormSq_add_le _ _

private theorem frobNormSq_groupComm_eq_matrixComm {N : ℕ} (A B : SUN N) :
    frobNormSq ((A * B * A⁻¹ * B⁻¹).1 - 1) =
      frobNormSq (A.1 * B.1 - B.1 * A.1) := by
  have hBA : (B * A).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B * A).2).1
  rw [← frobNormSq_mul_unitary_right ((A * B * A⁻¹ * B⁻¹).1 - 1) hBA]
  congr 1
  have hgrp : A * B * A⁻¹ * B⁻¹ * (B * A) = A * B := by group
  have hval : (A * B * A⁻¹ * B⁻¹).1 * (B * A).1 = A.1 * B.1 :=
    congrArg Subtype.val hgrp
  rw [Matrix.sub_mul, Matrix.one_mul, hval]
  rfl

private theorem frobNormSq_conj_SUN_s1 {N : ℕ} (W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (W.1 * M * (W⁻¹).1) = frobNormSq M := by
  have hW : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hWinv : (W⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W⁻¹).2).1
  rw [frobNormSq_mul_unitary_right _ hWinv, frobNormSq_unitary_mul_left hW]

private theorem axisLineHolonomy_gaugeTransform_s1 {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    ∀ k : ℕ,
      axisLineHolonomy μ x (gaugeTransform γ U) k =
        γ x * axisLineHolonomy μ x U k *
          (γ (Function.update x μ (x μ + (k : ZMod (L μ)))))⁻¹ := by
  intro k
  induction k with
  | zero => simp [axisLineHolonomy]
  | succ m ih =>
      let ym : Site4D L := Function.update x μ (x μ + (m : ZMod (L μ)))
      have hshift : shiftSite ym μ =
          Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ))) := by
        dsimp only [ym, shiftSite]
        rw [Function.update_self, Function.update_idem]
        refine congrArg (Function.update x μ) ?_
        push_cast; ring
      change axisLineHolonomy μ x (gaugeTransform γ U) m * gaugeTransform γ U (ym, μ) = _
      rw [ih]
      change (γ x * axisLineHolonomy μ x U m * (γ ym)⁻¹) *
          (γ ym * U (ym, μ) * (γ (shiftSite ym μ))⁻¹) = _
      rw [hshift]
      change _ = γ x * (axisLineHolonomy μ x U m * U (ym, μ)) *
        (γ (Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ)))))⁻¹
      group

private theorem combGaugeMap_origin_eq_one {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) :
    combGaugeMap U (0 : Site4D L) = 1 := by
  unfold combGaugeMap
  simp [axisLineHolonomy]

private theorem axisLineHolonomy_combGaugeFix_eq_wrappingLink {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (U : GaugeConfig N L) (μ : Fin 4) (w : Site4D L)
    (hwμ : w μ = 0) (hw_gt : ∀ ρ : Fin 4, μ < ρ → (w ρ).val = 0) :
    axisLineHolonomy μ w (combGaugeFix U) (L μ) =
      combGaugeFix U (Function.update w μ ((L μ - 1 : ℕ) : ZMod (L μ)), μ) := by
  have hL : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
  have htree := (combGaugeFix_properties U).2.2.2.1
  have hprefix : ∀ m : ℕ, m < L μ → axisLineHolonomy μ w (combGaugeFix U) m = 1 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
        have hk : k < L μ := Nat.lt_of_succ_lt hm
        rw [axisLineHolonomy, ih hk, one_mul]
        apply htree
        rw [isCombTreeLink_iff]
        dsimp only
        rw [hwμ, zero_add, Function.update_self, ZMod.val_natCast_of_lt hk]
        refine ⟨hm, fun ρ hρ => ?_⟩
        rw [Function.update_of_ne (ne_of_gt hρ)]
        exact hw_gt ρ hρ
  have hsplit : L μ = (L μ - 1) + 1 := by omega
  conv_lhs => rw [hsplit]
  rw [axisLineHolonomy, hprefix (L μ - 1) (by omega), one_mul, hwμ, zero_add]

private theorem combToronModes_eq_origin_axisLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (U : GaugeConfig N L) (μ : Fin 4) :
    combToronModes U μ = axisLineHolonomy μ (0 : Site4D L) U (L μ) := by
  unfold combToronModes toronRootLink
  rw [← axisLineHolonomy_combGaugeFix_eq_wrappingLink U μ 0 rfl (fun _ _ => ZMod.val_zero)]
  unfold combGaugeFix
  rw [axisLineHolonomy_gaugeTransform_s1 μ 0 (combGaugeMap U) U (L μ)]
  have hwrap : Function.update (0 : Site4D L) μ ((0 : Site4D L) μ + ((L μ : ℕ) : ZMod (L μ))) = 0 := by
    rw [ZMod.natCast_self, add_zero]
    exact Function.update_eq_self μ (0 : Site4D L)
  rw [hwrap, combGaugeMap_origin_eq_one]
  group

private theorem luscher_toron_action_formula {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL : ∀ α : Fin 4, 2 ≤ L α)
    (β : ℝ) (W : Fin 4 → SUN N) :
    wilsonAction β (toronFlatConfig (L := L) W) =
      (β / (2 * (N : ℝ))) *
        ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          ((∏ α : Fin 4, (L α : ℝ)) / ((L q.1.1 : ℝ) * (L q.1.2 : ℝ))) *
            frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1) := by
  classical
  have htoron := (toronFlatConfig_combGauge_and_flatness_iff (N := N) hL W).2.2.1
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ p : Plaquette4D L,
      1 - (plaquetteHolonomy (toronFlatConfig (L := L) W) p).1.trace.re / (N : ℝ) =
        if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
          frobNormSq ((W p.1.2.1).1 * (W p.1.2.2).1 - (W p.1.2.2).1 * (W p.1.2.1).1) /
            (2 * (N : ℝ))
        else 0 := by
    intro p
    rw [plaquetteDefect_eq_frobNormSq_div hN (plaquetteHolonomy (toronFlatConfig (L := L) W) p),
      htoron p]
    split_ifs with hc
    · rw [frobNormSq_groupComm_eq_matrixComm]
    · have h0 : ((1 : SUN N).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := sub_self 1
      rw [h0]
      unfold frobNormSq
      simp
  unfold wilsonAction
  simp_rw [hpt]
  let cornerSet : { q : Fin 4 × Fin 4 // q.1 < q.2 } → Finset (Plaquette4D L) := fun q =>
    Finset.univ.filter (fun p : Plaquette4D L =>
      p.1.2 = q.1 ∧ (p.1.1 q.1.1).val + 1 = L q.1.1 ∧ (p.1.1 q.1.2).val + 1 = L q.1.2)
  have hcard_corner : ∀ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
      ((cornerSet q).card : ℝ) =
        (∏ α : Fin 4, (L α : ℝ)) / ((L q.1.1 : ℝ) * (L q.1.2 : ℝ)) := by
    intro q
    rcases q with ⟨⟨μ, ν⟩, hμν⟩
    dsimp only at hμν ⊢
    have hne : μ ≠ ν := ne_of_lt hμν
    have hLμ : 1 ≤ L μ := by have := hL μ; omega
    have hLν : 1 ≤ L ν := by have := hL ν; omega
    let zμ : ZMod (L μ) := ((L μ - 1 : ℕ) : ZMod (L μ))
    let zν : ZMod (L ν) := ((L ν - 1 : ℕ) : ZMod (L ν))
    have hzμ_val : zμ.val + 1 = L μ := by
      dsimp only [zμ]; rw [ZMod.val_natCast_of_lt (by omega)]; omega
    have hzν_val : zν.val + 1 = L ν := by
      dsimp only [zν]; rw [ZMod.val_natCast_of_lt (by omega)]; omega
    let eqv : { p : Plaquette4D L // p ∈ cornerSet ⟨(μ, ν), hμν⟩ } × ZMod (L μ) × ZMod (L ν) ≃
        Site4D L :=
      { toFun := fun ⟨p, a, b⟩ => Function.update (Function.update p.1.1.1 μ a) ν b
        invFun := fun x =>
          (⟨⟨(Function.update (Function.update x μ zμ) ν zν, μ, ν), hμν⟩, by
            simp only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne hne, Function.update_self]; exact hzμ_val
            · rw [Function.update_self]; exact hzν_val⟩,
            x μ, x ν)
        left_inv := by
          rintro ⟨⟨⟨⟨x, μ', ν'⟩, hlt'⟩, hp⟩, a, b⟩
          simp only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpair : (μ', ν') = (μ, ν) := hp.1
          have hμ_eq : μ' = μ := congrArg Prod.fst hpair
          have hν_eq : ν' = ν := congrArg Prod.snd hpair
          cases hμ_eq; cases hν_eq
          have hxμ : x μ = zμ := zmod_eq_pred_of_val_add_one_eq hp.2.1
          have hxν : x ν = zν := zmod_eq_pred_of_val_add_one_eq hp.2.2
          have ha : Function.update (Function.update x μ a) ν b μ = a := by
            rw [Function.update_of_ne hne, Function.update_self]
          have hb : Function.update (Function.update x μ a) ν b ν = b := by
            rw [Function.update_self]
          have hx_back :
              Function.update
                (Function.update (Function.update (Function.update x μ a) ν b) μ zμ) ν zν = x := by
            ext α
            by_cases h1 : α = ν
            · subst h1; rw [Function.update_self, hxν]
            · rw [Function.update_of_ne h1]
              by_cases h2 : α = μ
              · subst h2; rw [Function.update_self, hxμ]
              · rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2]
          refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Prod.ext ha hb)
          exact Prod.ext hx_back rfl
        right_inv := by
          intro x
          ext α
          dsimp only
          by_cases h1 : α = ν
          · subst h1; rw [Function.update_self]
          · rw [Function.update_of_ne h1]
            by_cases h2 : α = μ
            · subst h2; rw [Function.update_self]
            · rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2] }
    have hcard_nat :
        (cornerSet ⟨(μ, ν), hμν⟩).card * (L μ * L ν) = ∏ α : Fin 4, L α := by
      have hc := Fintype.card_congr eqv
      simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_pi] at hc
      exact hc
    have hLμ_ne : (L μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLν_ne : (L ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_real :
        ((cornerSet ⟨(μ, ν), hμν⟩).card : ℝ) * ((L μ : ℝ) * (L ν : ℝ)) =
          ∏ α : Fin 4, (L α : ℝ) := by
      exact_mod_cast hcard_nat
    exact eq_div_of_mul_eq (mul_ne_zero hLμ_ne hLν_ne) hcard_real
  have hsum_split :
      (∑ p : Plaquette4D L,
        if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
          frobNormSq ((W p.1.2.1).1 * (W p.1.2.2).1 - (W p.1.2.2).1 * (W p.1.2.1).1) /
            (2 * (N : ℝ))
        else 0) =
        ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          ∑ p ∈ cornerSet q,
            frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1) /
              (2 * (N : ℝ)) := by
    let f_plaq : Plaquette4D L → ℝ := fun p =>
      frobNormSq ((W p.1.2.1).1 * (W p.1.2.2).1 - (W p.1.2.2).1 * (W p.1.2.1).1) / (2 * (N : ℝ))
    have hrhs :
        (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          ∑ p ∈ cornerSet q,
            frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1) /
              (2 * (N : ℝ))) =
        ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 }, ∑ p ∈ cornerSet q, f_plaq p := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p hp => ?_
      have hq := (Finset.mem_filter.mp hp).2.1
      dsimp only [f_plaq]
      rw [hq]
    rw [hrhs]
    have hdisj :
        (↑(Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
          Set { q : Fin 4 × Fin 4 // q.1 < q.2 }).PairwiseDisjoint cornerSet := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      exact hne (Subtype.ext (h1.symm.trans h2))
    rw [← Finset.sum_biUnion hdisj]
    symm
    calc (∑ p ∈ Finset.univ.biUnion cornerSet, f_plaq p)
        = ∑ p ∈ Finset.univ.biUnion cornerSet,
            (if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
              f_plaq p else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cornerSet, Finset.mem_filter] at hp
          rcases hp with ⟨q, hq, h1, h2⟩
          have hc : (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 := by
            rw [hq]; exact ⟨h1, h2⟩
          simp [hc]
      _ = ∑ p : Plaquette4D L,
            if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
              f_plaq p else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnot => ?_
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cornerSet,
            Finset.mem_filter] at hnot
          split_ifs with hc
          · exfalso; exact hnot ⟨⟨p.1.2, p.2⟩, rfl, hc.1, hc.2⟩
          · rfl
  rw [hsum_split]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_corner]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem combSheet_stage_injOn_s1 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) {m : ℕ} (hm : m < L ν) :
    Set.InjOn
      (fun k : ℕ => (⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩ : Plaquette4D L))
      ↑(Finset.range m) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hk₁_lt : k₁ < L ν := lt_trans (Finset.mem_range.mp hk₁) hm
  have hk₂_lt : k₂ < L ν := lt_trans (Finset.mem_range.mp hk₂) hm
  have hsite := congrArg (fun p : Plaquette4D L => p.1.1) heq
  have hcoord : (k₁ : ZMod (L ν)) = (k₂ : ZMod (L ν)) := by
    have h := congrFun hsite ν
    simpa only [Function.update_self] using h
  have hval := congrArg ZMod.val hcoord
  rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hval

private theorem toronCylinderStage_injOn {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x : Site4D L) {α μ : Fin 4} (hαμ : α < μ) :
    Set.InjOn
      (fun sk : ℕ × ℕ =>
        let w0 := Function.update (toronBaseSite x α) α (sk.1 : ZMod (L α))
        (⟨(Function.update w0 μ (sk.2 : ZMod (L μ)), α, μ), hαμ⟩ : Plaquette4D L))
      ↑((Finset.range (x α).val) ×ˢ (Finset.range (L μ))) := by
  have hne : α ≠ μ := ne_of_lt hαμ
  rintro ⟨s₁, k₁⟩ h₁ ⟨s₂, k₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
  have hs₁_lt : s₁ < L α := lt_trans h₁.1 (x α).val_lt
  have hs₂_lt : s₂ < L α := lt_trans h₂.1 (x α).val_lt
  have hsite := congrArg (fun p : Plaquette4D L => p.1.1) heq
  have hcα : (s₁ : ZMod (L α)) = (s₂ : ZMod (L α)) := by
    have h := congrFun hsite α
    simpa only [Function.update_of_ne hne, Function.update_self] using h
  have hcμ : (k₁ : ZMod (L μ)) = (k₂ : ZMod (L μ)) := by
    have h := congrFun hsite μ
    simpa only [Function.update_self] using h
  have hvα := congrArg ZMod.val hcα
  rw [ZMod.val_natCast_of_lt hs₁_lt, ZMod.val_natCast_of_lt hs₂_lt] at hvα
  have hvμ := congrArg ZMod.val hcμ
  rw [ZMod.val_natCast_of_lt h₁.2, ZMod.val_natCast_of_lt h₂.2] at hvμ
  exact Prod.ext hvα hvμ

private theorem combDescent_diff_stage {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
    (hzero_gt : ∀ ρ : Fin 4, ν < ρ → (z ρ).val = 0) :
    ∀ {m : ℕ}, m < L ν →
      Real.sqrt (frobNormSq
        ((combGaugeFix U (Function.update z ν (m : ZMod (L ν)), μ)).1 -
          (combGaugeFix U (Function.update z ν 0, μ)).1)) ≤
        ∑ k ∈ Finset.range m,
          Real.sqrt (frobNormSq
            ((plaquetteHolonomy U ⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩).1 - 1)) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have hprop := combGaugeFix_properties U
  set V : GaugeConfig N L := combGaugeFix U
  have htree : ∀ e : Link4D L, isCombTreeLink e = true → V e = 1 := hprop.2.2.2.1
  have hplaq_eq : ∀ p : Plaquette4D L,
      frobNormSq ((plaquetteHolonomy V p).1 - 1) =
        frobNormSq ((plaquetteHolonomy U p).1 - 1) := hprop.2.2.1
  clear_value V; clear hprop
  intro m hm
  induction m with
  | zero =>
      simp [frobNormSq]
  | succ k ih =>
      have hk_lt : k < L ν := Nat.lt_of_succ_lt hm
      let yk : Site4D L := Function.update z ν (k : ZMod (L ν))
      let yk1 : Site4D L := Function.update z ν ((k + 1 : ℕ) : ZMod (L ν))
      let pk : Plaquette4D L := ⟨(yk, μ, ν), hμν⟩
      have hshift_ν : shiftSite yk ν = yk1 := by
        dsimp only [yk, yk1, shiftSite]
        rw [Function.update_self, Function.update_idem]
        refine congrArg (Function.update z ν) ?_
        push_cast; rfl
      have hyk_val : (yk ν).val + 1 < L ν := by
        dsimp only [yk]; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt]; exact hm
      have htree_L : V (yk, ν) = 1 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨hyk_val, fun ρ hρ => ?_⟩
        dsimp only [yk]; rw [Function.update_of_ne (ne_of_gt hρ)]; exact hzero_gt ρ hρ
      have htree_R : V (shiftSite yk μ, ν) = 1 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [shiftSite]; rw [Function.update_of_ne hne.symm]; exact hyk_val
        · dsimp only [shiftSite, yk]
          rw [Function.update_of_ne (ne_of_gt (lt_trans hμν hρ)),
            Function.update_of_ne (ne_of_gt hρ)]
          exact hzero_gt ρ hρ
      have hhol : plaquetteHolonomy V pk = V (yk, μ) * (V (yk1, μ))⁻¹ := by
        unfold plaquetteHolonomy
        dsimp only [pk]
        rw [htree_R, htree_L, hshift_ν]
        group
      have hstep_frob :
          frobNormSq ((V (yk1, μ)).1 - (V (yk, μ)).1) =
            frobNormSq ((plaquetteHolonomy U pk).1 - 1) := by
        rw [← hplaq_eq pk, hhol]
        let A := V (yk, μ)
        let B := V (yk1, μ)
        have hB_unit : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
        rw [← frobNormSq_mul_unitary_right ((A * B⁻¹).1 - 1) hB_unit]
        have hAB : (A * B⁻¹).1 * B.1 = A.1 := by
          change (A * B⁻¹ * B).1 = A.1; congr 1; group
        rw [Matrix.sub_mul, Matrix.one_mul, hAB, ← frobNormSq_neg (B.1 - A.1), neg_sub]
      calc Real.sqrt (frobNormSq ((V (yk1, μ)).1 - (V (Function.update z ν 0, μ)).1))
          ≤ Real.sqrt (frobNormSq ((V (yk1, μ)).1 - (V (yk, μ)).1)) +
              Real.sqrt (frobNormSq ((V (yk, μ)).1 - (V (Function.update z ν 0, μ)).1)) :=
            sqrt_frobNormSq_sub_le_s1 _ _ _
        _ ≤ Real.sqrt (frobNormSq ((plaquetteHolonomy U pk).1 - 1)) +
              ∑ j ∈ Finset.range k,
                Real.sqrt (frobNormSq
                  ((plaquetteHolonomy U
                    ⟨(Function.update z ν (j : ZMod (L ν)), μ, ν), hμν⟩).1 - 1)) := by
            rw [hstep_frob]; linarith [ih hk_lt]
        _ = ∑ j ∈ Finset.range (k + 1),
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update z ν (j : ZMod (L ν)), μ, ν), hμν⟩).1 - 1)) := by
            rw [Finset.sum_range_succ, add_comm]

private theorem toronCylinder_diff_stage {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) (x : Site4D L) {α μ : Fin 4} (hαμ : α < μ) :
    let z := toronBaseSite x α
    let zμ : ZMod (L μ) := ((L μ - 1 : ℕ) : ZMod (L μ))
    ∀ {m : ℕ}, m < L α →
      Real.sqrt (frobNormSq
        ((combGaugeFix U (Function.update (Function.update z α (m : ZMod (L α))) μ zμ, μ)).1 -
          (combGaugeFix U (Function.update z μ zμ, μ)).1)) ≤
        ∑ s ∈ Finset.range m, ∑ k ∈ Finset.range (L μ),
          Real.sqrt (frobNormSq
            ((plaquetteHolonomy U
              ⟨(Function.update (Function.update z α (s : ZMod (L α))) μ (k : ZMod (L μ)),
                α, μ), hαμ⟩).1 - 1)) := by
  intro z zμ m hm
  have hne : α ≠ μ := ne_of_lt hαμ
  have hprop := combGaugeFix_properties U
  have htree := hprop.2.2.2.1
  have hplaq_eq := hprop.2.2.1
  let V := combGaugeFix U
  have hzμ0 : z μ = 0 := by
    dsimp only [z, toronBaseSite]; simp [not_lt.mpr (le_of_lt hαμ)]
  have hz_gt : ∀ ρ : Fin 4, α < ρ → (z ρ).val = 0 := by
    intro ρ hρ
    dsimp only [z, toronBaseSite]
    simp [not_lt.mpr (le_of_lt hρ)]
  induction m with
  | zero =>
      have h0 : Function.update z α ((0 : ℕ) : ZMod (L α)) = z := by
        ext ρ
        by_cases hρ : ρ = α
        · subst hρ; rw [Function.update_self]; dsimp only [z, toronBaseSite]; simp
        · rw [Function.update_of_ne hρ]
      rw [h0]
      simp [frobNormSq]
  | succ s ih =>
      have hs_lt : s < L α := Nat.lt_of_succ_lt hm
      let ws : Site4D L := Function.update z α (s : ZMod (L α))
      let ws1 : Site4D L := Function.update z α ((s + 1 : ℕ) : ZMod (L α))
      have hws_μ : ws μ = 0 := by
        dsimp only [ws]; rw [Function.update_of_ne hne.symm]; exact hzμ0
      have hws1_μ : ws1 μ = 0 := by
        dsimp only [ws1]; rw [Function.update_of_ne hne.symm]; exact hzμ0
      have hws_gt : ∀ ρ : Fin 4, μ < ρ → (ws ρ).val = 0 := by
        intro ρ hρ; dsimp only [ws]
        rw [Function.update_of_ne (ne_of_gt (lt_trans hαμ hρ))]
        exact hz_gt ρ (lt_trans hαμ hρ)
      have hws1_gt : ∀ ρ : Fin 4, μ < ρ → (ws1 ρ).val = 0 := by
        intro ρ hρ; dsimp only [ws1]
        rw [Function.update_of_ne (ne_of_gt (lt_trans hαμ hρ))]
        exact hz_gt ρ (lt_trans hαμ hρ)
      have hH0 : axisLineHolonomy μ ws (combGaugeFix U) (L μ) =
          combGaugeFix U (Function.update ws μ zμ, μ) :=
        axisLineHolonomy_combGaugeFix_eq_wrappingLink U μ ws hws_μ hws_gt
      have hH1 : axisLineHolonomy μ ws1 (combGaugeFix U) (L μ) =
          combGaugeFix U (Function.update ws1 μ zμ, μ) :=
        axisLineHolonomy_combGaugeFix_eq_wrappingLink U μ ws1 hws1_μ hws1_gt
      have hih := ih hs_lt
      clear ih
      set V0 : GaugeConfig N L := combGaugeFix U
      clear_value V0; clear hprop
      have hrung0 : V0 (ws, α) = 1 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [ws]; rw [Function.update_self, ZMod.val_natCast_of_lt hs_lt]; exact hm
        · dsimp only [ws]; rw [Function.update_of_ne (ne_of_gt hρ)]; exact hz_gt ρ hρ
      let rk : ℕ → SUN N := fun k => V0 (Function.update ws μ (k : ZMod (L μ)), α)
      let H0 : ℕ → SUN N := fun k => axisLineHolonomy μ ws V0 k
      let H1 : ℕ → SUN N := fun k => axisLineHolonomy μ ws1 V0 k
      let Q : ℕ → SUN N := fun k => H0 k * rk k * (H1 k)⁻¹
      have hQ0 : Q 0 = 1 := by
        dsimp only [Q, H0, H1, rk, axisLineHolonomy]
        have hu0 : Function.update ws μ ((0 : ℕ) : ZMod (L μ)) = ws := by
          rw [Nat.cast_zero, ← hws_μ, Function.update_eq_self]
        rw [hu0, hrung0]
        group
      have hQL : Q (L μ) = H0 (L μ) * (H1 (L μ))⁻¹ := by
        dsimp only [Q, rk]
        have huL : Function.update ws μ ((L μ : ℕ) : ZMod (L μ)) = ws := by
          rw [ZMod.natCast_self, ← hws_μ, Function.update_eq_self]
        rw [huL, hrung0, mul_one]
      have hQ_ind : ∀ n : ℕ,
          Real.sqrt (frobNormSq ((Q n).1 - 1)) ≤
            ∑ k ∈ Finset.range n,
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update ws μ (k : ZMod (L μ)), α, μ), hαμ⟩).1 - 1)) := by
        intro n
        induction n with
        | zero =>
            rw [hQ0]; simp [frobNormSq]
        | succ k ihk =>
            let uk : Site4D L := Function.update ws μ (k : ZMod (L μ))
            let uk' : Site4D L := Function.update ws1 μ (k : ZMod (L μ))
            let psk : Plaquette4D L := ⟨(uk, α, μ), hαμ⟩
            have hshift_uk_α : shiftSite uk α = uk' := by
              ext ρ
              dsimp only [uk, uk', ws, ws1, shiftSite]
              by_cases hρα : ρ = α
              · subst hρα
                rw [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne,
                  Function.update_self, Function.update_self]
                push_cast; ring
              · rw [Function.update_of_ne hρα]
                by_cases hρμ : ρ = μ
                · subst hρμ; rw [Function.update_self, Function.update_self]
                · rw [Function.update_of_ne hρμ, Function.update_of_ne hρμ,
                    Function.update_of_ne hρα, Function.update_of_ne hρα]
            have hshift_uk_μ : shiftSite uk μ =
                Function.update ws μ (((k + 1 : ℕ) : ZMod (L μ))) := by
              dsimp only [uk, shiftSite]
              rw [Function.update_self, Function.update_idem]
              refine congrArg (Function.update ws μ) ?_
              push_cast; ring
            have hH0_succ : H0 (k + 1) = H0 k * V0 (uk, μ) := by
              dsimp only [H0, axisLineHolonomy, uk]
              rw [hws_μ, zero_add]
            have hH1_succ : H1 (k + 1) = H1 k * V0 (uk', μ) := by
              dsimp only [H1, axisLineHolonomy, uk']
              rw [hws1_μ, zero_add]
            have hW_def : plaquetteHolonomy V0 psk =
                rk k * V0 (uk', μ) * (rk (k + 1))⁻¹ * (V0 (uk, μ))⁻¹ := by
              unfold plaquetteHolonomy
              dsimp only [psk, rk]
              rw [hshift_uk_α, hshift_uk_μ]
            have hQ_step : Q (k + 1) =
                (H0 k * (plaquetteHolonomy V0 psk)⁻¹ * (H0 k)⁻¹) * Q k := by
              dsimp only [Q]
              rw [hH0_succ, hH1_succ, hW_def]
              group
            have hconj_frob :
                frobNormSq (((H0 k * (plaquetteHolonomy V0 psk)⁻¹ * (H0 k)⁻¹) : SUN N).1 - 1) =
                  frobNormSq ((plaquetteHolonomy U psk).1 - 1) := by
              have hsub :
                  ((H0 k * (plaquetteHolonomy V0 psk)⁻¹ * (H0 k)⁻¹) : SUN N).1 - 1 =
                    (H0 k).1 * (((plaquetteHolonomy V0 psk)⁻¹).1 - 1) * ((H0 k)⁻¹).1 := by
                have hgg : (H0 k).1 * ((H0 k)⁻¹).1 = 1 :=
                  congrArg Subtype.val (mul_inv_cancel (H0 k))
                change (H0 k).1 * ((plaquetteHolonomy V0 psk)⁻¹).1 * ((H0 k)⁻¹).1 - 1 = _
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgg]
              rw [hsub, frobNormSq_conj_SUN_s1, frobNormSq_inv_sub_one, hplaq_eq psk]
            calc Real.sqrt (frobNormSq ((Q (k + 1)).1 - 1))
                ≤ Real.sqrt (frobNormSq
                    (((H0 k * (plaquetteHolonomy V0 psk)⁻¹ * (H0 k)⁻¹) : SUN N).1 - 1)) +
                    Real.sqrt (frobNormSq ((Q k).1 - 1)) := by
                  rw [hQ_step]; exact sqrt_frobNormSq_mul_sub_one_le_s1 _ _
              _ ≤ Real.sqrt (frobNormSq ((plaquetteHolonomy U psk).1 - 1)) +
                    ∑ j ∈ Finset.range k,
                      Real.sqrt (frobNormSq
                        ((plaquetteHolonomy U
                          ⟨(Function.update ws μ (j : ZMod (L μ)), α, μ), hαμ⟩).1 - 1)) := by
                  rw [hconj_frob]; linarith [ihk]
              _ = ∑ j ∈ Finset.range (k + 1),
                    Real.sqrt (frobNormSq
                      ((plaquetteHolonomy U
                        ⟨(Function.update ws μ (j : ZMod (L μ)), α, μ), hαμ⟩).1 - 1)) := by
                  rw [Finset.sum_range_succ, add_comm]
      have hstep_frob :
          frobNormSq ((V0 (Function.update ws1 μ zμ, μ)).1 -
            (V0 (Function.update ws μ zμ, μ)).1) =
            frobNormSq ((Q (L μ)).1 - 1) := by
        rw [hQL]
        dsimp only [H0, H1]
        rw [hH0, hH1]
        let A := V0 (Function.update ws μ zμ, μ)
        let B := V0 (Function.update ws1 μ zμ, μ)
        have hB_unit : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
        rw [← frobNormSq_mul_unitary_right ((A * B⁻¹).1 - 1) hB_unit]
        have hAB : (A * B⁻¹).1 * B.1 = A.1 := by
          change (A * B⁻¹ * B).1 = A.1; congr 1; group
        rw [Matrix.sub_mul, Matrix.one_mul, hAB, ← frobNormSq_neg (B.1 - A.1), neg_sub]
      calc Real.sqrt (frobNormSq ((V0 (Function.update ws1 μ zμ, μ)).1 -
              (V0 (Function.update z μ zμ, μ)).1))
          ≤ Real.sqrt (frobNormSq ((V0 (Function.update ws1 μ zμ, μ)).1 -
              (V0 (Function.update ws μ zμ, μ)).1)) +
              Real.sqrt (frobNormSq ((V0 (Function.update ws μ zμ, μ)).1 -
                (V0 (Function.update z μ zμ, μ)).1)) :=
            sqrt_frobNormSq_sub_le_s1 _ _ _
        _ ≤ (∑ k ∈ Finset.range (L μ),
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update ws μ (k : ZMod (L μ)), α, μ), hαμ⟩).1 - 1))) +
              ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range (L μ),
                Real.sqrt (frobNormSq
                  ((plaquetteHolonomy U
                    ⟨(Function.update (Function.update z α (j : ZMod (L α))) μ (k : ZMod (L μ)),
                      α, μ), hαμ⟩).1 - 1)) := by
            rw [hstep_frob]; linarith [hQ_ind (L μ), hih]
        _ = ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (L μ),
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update (Function.update z α (j : ZMod (L α))) μ (k : ZMod (L μ)),
                    α, μ), hαμ⟩).1 - 1)) := by
            rw [Finset.sum_range_succ, add_comm]

private theorem combSheetPlaquettes_first_dir {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    p.1.2.1 = e.2 := by
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp1).elim

private theorem combSheetPlaquettes_card_le_s1 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    (combSheetPlaquettes e).card ≤ (e.1 1).val + (e.1 2).val + (e.1 3).val := by
  rcases e with ⟨x, μ⟩
  unfold combSheetPlaquettes
  dsimp only
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  let S3 : Finset (Plaquette4D L) :=
    if h3 : μ < 3 then
      (Finset.range (x 3).val).image
        (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
    else ∅
  let S2 : Finset (Plaquette4D L) :=
    if h2 : μ < 2 then
      (Finset.range (x 2).val).image
        (fun k : ℕ => (⟨(Function.update x2 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
    else ∅
  let S1 : Finset (Plaquette4D L) :=
    if h1 : μ < 1 then
      (Finset.range (x 1).val).image
        (fun k : ℕ => (⟨(Function.update x1 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
    else ∅
  have hc3 : S3.card ≤ (x 3).val := by
    dsimp only [S3]; split_ifs with h3
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hc2 : S2.card ≤ (x 2).val := by
    dsimp only [S2]; split_ifs with h2
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hc1 : S1.card ≤ (x 1).val := by
    dsimp only [S1]; split_ifs with h1
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  calc ((S3 ∪ S2) ∪ S1).card
      ≤ (S3 ∪ S2).card + S1.card := Finset.card_union_le _ _
    _ ≤ (S3.card + S2.card) + S1.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (x 1).val + (x 2).val + (x 3).val := by omega

private theorem toronCylinderPlaquettes_card_and_disjoint {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    Disjoint (combSheetPlaquettes e) (toronCylinderPlaquettes e) ∧
      (toronCylinderPlaquettes e).card ≤
        ((e.1 0).val + (e.1 1).val + (e.1 2).val) * L e.2 := by
  rcases e with ⟨x, μ⟩
  let C0 : Finset (Plaquette4D L) :=
    if h0 : (0 : Fin 4) < μ then toronCylinderStage x 0 μ h0 else ∅
  let C1 : Finset (Plaquette4D L) :=
    if h1 : (1 : Fin 4) < μ then toronCylinderStage x 1 μ h1 else ∅
  let C2 : Finset (Plaquette4D L) :=
    if h2 : (2 : Fin 4) < μ then toronCylinderStage x 2 μ h2 else ∅
  have hC0_lt : ∀ p ∈ C0, p.1.2.1 < μ := by
    intro p hp; dsimp only [C0] at hp; split_ifs at hp with h0
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact h0
    · exact (Finset.notMem_empty p hp).elim
  have hC1_lt : ∀ p ∈ C1, p.1.2.1 < μ := by
    intro p hp; dsimp only [C1] at hp; split_ifs at hp with h1
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact h1
    · exact (Finset.notMem_empty p hp).elim
  have hC2_lt : ∀ p ∈ C2, p.1.2.1 < μ := by
    intro p hp; dsimp only [C2] at hp; split_ifs at hp with h2
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact h2
    · exact (Finset.notMem_empty p hp).elim
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hcomb hcyl
    have hfirst := combSheetPlaquettes_first_dir (x, μ) hcomb
    dsimp only at hfirst
    unfold toronCylinderPlaquettes at hcyl
    dsimp only at hcyl
    rcases Finset.mem_union.mp hcyl with hc01 | hc2
    · rcases Finset.mem_union.mp hc01 with hc0 | hc1
      · have hlt := hC0_lt p hc0; rw [hfirst] at hlt; exact lt_irrefl _ hlt
      · have hlt := hC1_lt p hc1; rw [hfirst] at hlt; exact lt_irrefl _ hlt
    · have hlt := hC2_lt p hc2; rw [hfirst] at hlt; exact lt_irrefl _ hlt
  · have hc0 : C0.card ≤ (x 0).val * L μ := by
      dsimp only [C0]; split_ifs with h0
      · unfold toronCylinderStage
        exact le_trans Finset.card_image_le (by simp)
      · simp
    have hc1 : C1.card ≤ (x 1).val * L μ := by
      dsimp only [C1]; split_ifs with h1
      · unfold toronCylinderStage
        exact le_trans Finset.card_image_le (by simp)
      · simp
    have hc2 : C2.card ≤ (x 2).val * L μ := by
      dsimp only [C2]; split_ifs with h2
      · unfold toronCylinderStage
        exact le_trans Finset.card_image_le (by simp)
      · simp
    unfold toronCylinderPlaquettes
    dsimp only
    calc ((C0 ∪ C1) ∪ C2).card
        ≤ (C0 ∪ C1).card + C2.card := Finset.card_union_le _ _
      _ ≤ (C0.card + C1.card) + C2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (x 0).val * L μ + (x 1).val * L μ + (x 2).val * L μ := by omega
      _ = ((x 0).val + (x 1).val + (x 2).val) * L μ := by ring

private theorem frobNormSq_combGaugeFix_sub_toronProjection_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (U : GaugeConfig N L) (e : Link4D L) :
    (toronModuliSheetPlaquettes e).card ≤
        ((e.1 1).val + (e.1 2).val + (e.1 3).val) +
          (if (e.1 e.2).val + 1 = L e.2 then
            ((e.1 0).val + (e.1 1).val + (e.1 2).val) * L e.2
          else 0) ∧
      frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤
        ((toronModuliSheetPlaquettes e).card : ℝ) *
          ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  classical
  rcases e with ⟨x, μ⟩
  have hc_comb := combSheetPlaquettes_card_le_s1 (x, μ)
  rcases toronCylinderPlaquettes_card_and_disjoint (x, μ) with ⟨hdisj, hc_cyl⟩
  dsimp only at hc_comb hc_cyl ⊢
  by_cases hwrap : (x μ).val + 1 = L μ
  · have hsheet : toronModuliSheetPlaquettes (x, μ) =
        combSheetPlaquettes (x, μ) ∪ toronCylinderPlaquettes (x, μ) := by
      rw [toronModuliSheetPlaquettes_eq]; simp [hwrap]
    have hcard_bound :
        (toronModuliSheetPlaquettes (x, μ)).card ≤
          ((x 1).val + (x 2).val + (x 3).val) + ((x 0).val + (x 1).val + (x 2).val) * L μ := by
      rw [hsheet]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hc_comb hc_cyl)
    simp only [hwrap, ↓reduceIte]
    refine ⟨hcard_bound, ?_⟩
    have hproj_eq : combToronProjection U (x, μ) = combGaugeFix U (toronRootLink μ) := by
      unfold combToronProjection toronFlatConfig combToronModes
      simp [hwrap]
    rw [hproj_eq]
    let zμ : ZMod (L μ) := ((L μ - 1 : ℕ) : ZMod (L μ))
    have hxμ : x μ = zμ := zmod_eq_pred_of_val_add_one_eq hwrap
    let V := combGaugeFix U
    let g : Plaquette4D L → ℝ := fun p =>
      Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))
    have hg_nn : ∀ p : Plaquette4D L, 0 ≤ g p := fun _ => Real.sqrt_nonneg _
    let x2 : Site4D L := Function.update x 3 0
    let x1 : Site4D L := Function.update x2 2 0
    let x0 : Site4D L := Function.update x1 1 0
    -- Stage A sums are bounded by `∑ p ∈ combSheetPlaquettes (x, μ), g p`
    let S3 : Finset (Plaquette4D L) :=
      if h3 : μ < 3 then
        (Finset.range (x 3).val).image
          (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
      else ∅
    let S2 : Finset (Plaquette4D L) :=
      if h2 : μ < 2 then
        (Finset.range (x 2).val).image
          (fun k : ℕ => (⟨(Function.update x2 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
      else ∅
    let S1 : Finset (Plaquette4D L) :=
      if h1 : μ < 1 then
        (Finset.range (x 1).val).image
          (fun k : ℕ => (⟨(Function.update x1 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
      else ∅
    have hS3_dir : ∀ p ∈ S3, p.1.2.2 = 3 := by
      intro p hp; dsimp only [S3] at hp; split_ifs at hp with h3
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hS2_dir : ∀ p ∈ S2, p.1.2.2 = 2 := by
      intro p hp; dsimp only [S2] at hp; split_ifs at hp with h2
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hS1_dir : ∀ p ∈ S1, p.1.2.2 = 1 := by
      intro p hp; dsimp only [S1] at hp; split_ifs at hp with h1
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hdisj32 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun p hp3 hp2 => by
      have h := (hS3_dir p hp3).symm.trans (hS2_dir p hp2); exact absurd h (by decide)
    have hdisj32_1 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun p hp32 hp1 => by
      rcases Finset.mem_union.mp hp32 with hp3 | hp2
      · have h := (hS3_dir p hp3).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
      · have h := (hS2_dir p hp2).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
    have hsum_comb_split :
        (∑ p ∈ combSheetPlaquettes (x, μ), g p) =
          (∑ p ∈ S3, g p) + (∑ p ∈ S2, g p) + (∑ p ∈ S1, g p) := by
      change (∑ p ∈ (S3 ∪ S2) ∪ S1, g p) = _
      rw [Finset.sum_union hdisj32_1, Finset.sum_union hdisj32]
    let C0 : Finset (Plaquette4D L) :=
      if h0 : (0 : Fin 4) < μ then toronCylinderStage x 0 μ h0 else ∅
    let C1 : Finset (Plaquette4D L) :=
      if h1 : (1 : Fin 4) < μ then toronCylinderStage x 1 μ h1 else ∅
    let C2 : Finset (Plaquette4D L) :=
      if h2 : (2 : Fin 4) < μ then toronCylinderStage x 2 μ h2 else ∅
    have hC0_dir : ∀ p ∈ C0, p.1.2.1 = 0 := by
      intro p hp; dsimp only [C0] at hp; split_ifs at hp with h0
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hC1_dir : ∀ p ∈ C1, p.1.2.1 = 1 := by
      intro p hp; dsimp only [C1] at hp; split_ifs at hp with h1
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hC2_dir : ∀ p ∈ C2, p.1.2.1 = 2 := by
      intro p hp; dsimp only [C2] at hp; split_ifs at hp with h2
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hdisjC01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun p hp0 hp1 => by
      have h := (hC0_dir p hp0).symm.trans (hC1_dir p hp1); exact absurd h (by decide)
    have hdisjC01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_left.mpr fun p hp01 hp2 => by
      rcases Finset.mem_union.mp hp01 with hp0 | hp1
      · have h := (hC0_dir p hp0).symm.trans (hC2_dir p hp2); exact absurd h (by decide)
      · have h := (hC1_dir p hp1).symm.trans (hC2_dir p hp2); exact absurd h (by decide)
    have hsum_cyl_split :
        (∑ p ∈ toronCylinderPlaquettes (x, μ), g p) =
          (∑ p ∈ C0, g p) + (∑ p ∈ C1, g p) + (∑ p ∈ C2, g p) := by
      change (∑ p ∈ (C0 ∪ C1) ∪ C2, g p) = _
      rw [Finset.sum_union hdisjC01_2, Finset.sum_union hdisjC01]
    have hstage3 : ∀ (h3 : μ < 3),
        Real.sqrt (frobNormSq ((V (x, μ)).1 - (V (x2, μ)).1)) ≤ ∑ p ∈ S3, g p := by
      intro h3
      have hx_eq : Function.update x 3 (((x 3).val : ℕ) : ZMod (L 3)) = x := by
        rw [ZMod.natCast_zmod_val, Function.update_eq_self]
      have hd := combDescent_diff_stage U x h3 (fun ρ hρ => by omega) (x 3).val_lt
      rw [hx_eq] at hd
      dsimp only [S3]
      simp only [h3, ↓reduceDIte]
      rw [Finset.sum_image (combSheet_stage_injOn_s1 x h3 (x 3).val_lt)]
      exact hd
    have hstage2 : ∀ (h2 : μ < 2),
        Real.sqrt (frobNormSq ((V (x2, μ)).1 - (V (x1, μ)).1)) ≤ ∑ p ∈ S2, g p := by
      intro h2
      have hx2_eq : Function.update x2 2 (((x 2).val : ℕ) : ZMod (L 2)) = x2 := by
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have hv : (x2 2).val = (x 2).val := by dsimp only [x2]; rw [Function.update_of_ne h23]
        rw [← hv, ZMod.natCast_zmod_val, Function.update_eq_self]
      have hz2 : ∀ ρ : Fin 4, (2 : Fin 4) < ρ → (x2 ρ).val = 0 := by
        intro ρ hρ
        have hρ3 : ρ = 3 := by omega
        subst hρ3; dsimp only [x2]; rw [Function.update_self]; exact ZMod.val_zero
      have hd := combDescent_diff_stage U x2 h2 hz2 (x 2).val_lt
      rw [hx2_eq] at hd
      dsimp only [S2]
      simp only [h2, ↓reduceDIte]
      rw [Finset.sum_image (combSheet_stage_injOn_s1 x2 h2 (x 2).val_lt)]
      exact hd
    have hstage1 : ∀ (h1 : μ < 1),
        Real.sqrt (frobNormSq ((V (x1, μ)).1 - (V (x0, μ)).1)) ≤ ∑ p ∈ S1, g p := by
      intro h1
      have hx1_eq : Function.update x1 1 (((x 1).val : ℕ) : ZMod (L 1)) = x1 := by
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have hv : (x1 1).val = (x 1).val := by
          dsimp only [x1, x2]; rw [Function.update_of_ne h12, Function.update_of_ne h13]
        rw [← hv, ZMod.natCast_zmod_val, Function.update_eq_self]
      have hz1 : ∀ ρ : Fin 4, (1 : Fin 4) < ρ → (x1 ρ).val = 0 := by
        intro ρ hρ
        have hcases : ρ = 2 ∨ ρ = 3 := by omega
        rcases hcases with rfl | rfl
        · dsimp only [x1]; rw [Function.update_self]; exact ZMod.val_zero
        · have h32 : (3 : Fin 4) ≠ 2 := by decide
          dsimp only [x1, x2]; rw [Function.update_of_ne h32, Function.update_self]
          exact ZMod.val_zero
      have hd := combDescent_diff_stage U x1 h1 hz1 (x 1).val_lt
      rw [hx1_eq] at hd
      dsimp only [S1]
      simp only [h1, ↓reduceDIte]
      rw [Finset.sum_image (combSheet_stage_injOn_s1 x1 h1 (x 1).val_lt)]
      exact hd
    have hcyl_stage : ∀ (α : Fin 4) (hα : α < μ),
        Real.sqrt (frobNormSq
          ((V (Function.update (Function.update (toronBaseSite x α) α (x α)) μ zμ, μ)).1 -
            (V (Function.update (toronBaseSite x α) μ zμ, μ)).1)) ≤
          ∑ p ∈ toronCylinderStage x α μ hα, g p := by
      intro α hα
      have hd := toronCylinder_diff_stage U x hα (x α).val_lt
      rw [ZMod.natCast_zmod_val] at hd
      unfold toronCylinderStage
      rw [Finset.sum_image (toronCylinderStage_injOn x hα), Finset.sum_product]
      exact hd
    have hfin4_cases : ∀ ξ : Fin 4, ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := by
      intro ξ; fin_cases ξ <;> simp
    change frobNormSq ((V (x, μ)).1 - (V (toronRootLink μ)).1) ≤ _
    clear_value V
    have hsqrt_total :
        Real.sqrt (frobNormSq ((V (x, μ)).1 - (V (toronRootLink μ)).1)) ≤
          ∑ p ∈ toronModuliSheetPlaquettes (x, μ), g p := by
      rw [hsheet, Finset.sum_union hdisj, hsum_comb_split, hsum_cyl_split]
      rcases hfin4_cases μ with rfl | rfl | rfl | rfl
      · -- μ = 0: Stage A goes x → x2 → x1 → x0 = (toronRootLink 0).1
        have hx0_root : (x0, (0 : Fin 4)) = toronRootLink 0 := by
          refine Prod.ext ?_ rfl
          ext ρ
          unfold toronRootLink
          dsimp only [x0, x1, x2]
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_self]
            exact hxμ
          · rw [Function.update_self, Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self, Function.update_of_ne (by decide)]; rfl
        rw [← hx0_root]
        have htri1 := sqrt_frobNormSq_sub_le_s1 (V (x, 0)).1 (V (x2, 0)).1 (V (x0, 0)).1
        have htri2 := sqrt_frobNormSq_sub_le_s1 (V (x2, 0)).1 (V (x1, 0)).1 (V (x0, 0)).1
        have hs3 := hstage3 (by decide)
        have hs2 := hstage2 (by decide)
        have hs1 := hstage1 (by decide)
        have hC0_emp : (∑ p ∈ C0, g p) = 0 := by dsimp only [C0]; simp
        have hC1_emp : (∑ p ∈ C1, g p) = 0 := by dsimp only [C1]; simp
        have hC2_emp : (∑ p ∈ C2, g p) = 0 := by dsimp only [C2]; simp
        linarith
      · -- μ = 1: Stage A goes x → x2 → x1; Stage B α = 0 goes x1 → (toronRootLink 1).1
        have hjunc : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 1 zμ = x1 := by
          ext ρ
          unfold toronBaseSite
          dsimp only [x1, x2]
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          · rw [Function.update_self, Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            exact hxμ.symm
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self]
            rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_self]
            rfl
        have hroot1 : (Function.update (toronBaseSite x 0) 1 zμ, (1 : Fin 4)) = toronRootLink 1 := by
          refine Prod.ext ?_ rfl
          ext ρ
          unfold toronBaseSite toronRootLink
          dsimp only
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        have hs3 := hstage3 (by decide)
        have hs2 := hstage2 (by decide)
        have hc0 := hcyl_stage 0 (by decide)
        rw [hjunc, hroot1] at hc0
        have hC0_eq : (∑ p ∈ C0, g p) = ∑ p ∈ toronCylinderStage x 0 1 (by decide), g p := by
          dsimp only [C0]; simp
        have hS1_nn : 0 ≤ ∑ p ∈ S1, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hC1_nn : 0 ≤ ∑ p ∈ C1, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hC2_nn : 0 ≤ ∑ p ∈ C2, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have htri1 := sqrt_frobNormSq_sub_le_s1 (V (x, 1)).1 (V (x2, 1)).1 (V (toronRootLink 1)).1
        have htri2 := sqrt_frobNormSq_sub_le_s1 (V (x2, 1)).1 (V (x1, 1)).1 (V (toronRootLink 1)).1
        linarith
      · -- μ = 2: Stage A goes x → x2; Stage B α = 1, 0 goes x2 → mid → (toronRootLink 2).1
        let mid2 : Site4D L := Function.update (toronBaseSite x 1) 2 zμ
        have hjunc1 : Function.update (Function.update (toronBaseSite x 1) 1 (x 1)) 2 zμ = x2 := by
          ext ρ
          unfold toronBaseSite
          dsimp only [x2]
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide)]
          · rw [Function.update_self, Function.update_of_ne (by decide)]
            exact hxμ.symm
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self]
            rfl
        have hjunc0 : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 2 zμ = mid2 := by
          ext ρ
          dsimp only [mid2]
          unfold toronBaseSite
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
        have hroot2 : (Function.update (toronBaseSite x 0) 2 zμ, (2 : Fin 4)) = toronRootLink 2 := by
          refine Prod.ext ?_ rfl
          ext ρ
          unfold toronBaseSite toronRootLink
          dsimp only
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        have hs3 := hstage3 (by decide)
        have hc1 := hcyl_stage 1 (by decide)
        rw [hjunc1] at hc1
        have hc0 := hcyl_stage 0 (by decide)
        rw [hjunc0, hroot2] at hc0
        have hC1_eq : (∑ p ∈ C1, g p) = ∑ p ∈ toronCylinderStage x 1 2 (by decide), g p := by
          dsimp only [C1]; simp
        have hC0_eq : (∑ p ∈ C0, g p) = ∑ p ∈ toronCylinderStage x 0 2 (by decide), g p := by
          dsimp only [C0]; simp
        have hS2_nn : 0 ≤ ∑ p ∈ S2, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hS1_nn : 0 ≤ ∑ p ∈ S1, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hC2_nn : 0 ≤ ∑ p ∈ C2, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have htri1 := sqrt_frobNormSq_sub_le_s1 (V (x, 2)).1 (V (x2, 2)).1 (V (toronRootLink 2)).1
        have htri2 := sqrt_frobNormSq_sub_le_s1 (V (x2, 2)).1 (V (mid2, 2)).1 (V (toronRootLink 2)).1
        linarith
      · -- μ = 3: Stage B α = 2, 1, 0 goes x → mid3_2 → mid3_1 → (toronRootLink 3).1
        let mid3_2 : Site4D L := Function.update (toronBaseSite x 2) 3 zμ
        let mid3_1 : Site4D L := Function.update (toronBaseSite x 1) 3 zμ
        have hjunc2 : Function.update (Function.update (toronBaseSite x 2) 2 (x 2)) 3 zμ = x := by
          ext ρ
          unfold toronBaseSite
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_self]
          · rw [Function.update_self]; exact hxμ.symm
        have hjunc1 : Function.update (Function.update (toronBaseSite x 1) 1 (x 1)) 3 zμ = mid3_2 := by
          ext ρ
          dsimp only [mid3_2]
          unfold toronBaseSite
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
        have hjunc0 : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 3 zμ = mid3_1 := by
          ext ρ
          dsimp only [mid3_1]
          unfold toronBaseSite
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_self,
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
        have hroot3 : (Function.update (toronBaseSite x 0) 3 zμ, (3 : Fin 4)) = toronRootLink 3 := by
          refine Prod.ext ?_ rfl
          ext ρ
          unfold toronBaseSite toronRootLink
          dsimp only
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
          · rw [Function.update_self, Function.update_self]
        have hc2 := hcyl_stage 2 (by decide)
        rw [hjunc2] at hc2
        have hc1 := hcyl_stage 1 (by decide)
        rw [hjunc1] at hc1
        have hc0 := hcyl_stage 0 (by decide)
        rw [hjunc0, hroot3] at hc0
        have hC2_eq : (∑ p ∈ C2, g p) = ∑ p ∈ toronCylinderStage x 2 3 (by decide), g p := by
          dsimp only [C2]; simp
        have hC1_eq : (∑ p ∈ C1, g p) = ∑ p ∈ toronCylinderStage x 1 3 (by decide), g p := by
          dsimp only [C1]; simp
        have hC0_eq : (∑ p ∈ C0, g p) = ∑ p ∈ toronCylinderStage x 0 3 (by decide), g p := by
          dsimp only [C0]; simp
        have hS3_nn : 0 ≤ ∑ p ∈ S3, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hS2_nn : 0 ≤ ∑ p ∈ S2, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have hS1_nn : 0 ≤ ∑ p ∈ S1, g p := Finset.sum_nonneg fun p _ => hg_nn p
        have htri1 := sqrt_frobNormSq_sub_le_s1 (V (x, 3)).1 (V (mid3_2, 3)).1 (V (toronRootLink 3)).1
        have htri2 := sqrt_frobNormSq_sub_le_s1 (V (mid3_2, 3)).1 (V (mid3_1, 3)).1 (V (toronRootLink 3)).1
        linarith
    let Γ := toronModuliSheetPlaquettes (x, μ)
    have hsq_le : frobNormSq ((V (x, μ)).1 - (V (toronRootLink μ)).1) ≤ (∑ p ∈ Γ, (1 : ℝ) * g p) ^ 2 := by
      have h1 : (∑ p ∈ Γ, (1 : ℝ) * g p) = ∑ p ∈ Γ, g p := by simp
      rw [h1, ← Real.sq_sqrt (frobNormSq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_total 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Γ (fun _ => (1 : ℝ)) g
    have hsum1 : (∑ _p ∈ Γ, (1 : ℝ) ^ 2) = (Γ.card : ℝ) := by simp
    have hsum_g : (∑ p ∈ Γ, g p ^ 2) = ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
      refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (frobNormSq_nonneg _)
    rw [hsum1, hsum_g] at hcs
    exact le_trans hsq_le hcs
  · have hlt : (x μ).val + 1 < L μ := by
      have hv := (x μ).val_lt; omega
    have hsheet : toronModuliSheetPlaquettes (x, μ) = combSheetPlaquettes (x, μ) := by
      rw [toronModuliSheetPlaquettes_eq]; simp [hwrap]
    have hproj1 : combToronProjection U (x, μ) = 1 := by
      unfold combToronProjection toronFlatConfig; simp [hwrap]
    simp only [hwrap, ↓reduceIte, add_zero]
    rw [hsheet, hproj1]
    exact ⟨hc_comb, (frobNormSq_combGaugeFix_sub_one_le_combSheet U hlt).2.2⟩

private theorem frobNormSq_eq_zero_iff_eq_s1 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = 0 ↔ A = B := by
  constructor
  · intro h0
    ext i j
    have hij_le : ‖(A - B) i j‖ ^ 2 ≤ frobNormSq (A - B) := by
      unfold frobNormSq
      have h1 : ‖(A - B) i j‖ ^ 2 ≤ ∑ j' : Fin N, ‖(A - B) i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' : Fin N => ‖(A - B) i j'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_trans h1
        (Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, ‖(A - B) i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [h0] at hij_le
    have hsq0 : ‖(A - B) i j‖ ^ 2 = 0 := le_antisymm hij_le (sq_nonneg _)
    have hn0 : ‖(A - B) i j‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  · rintro rfl
    rw [sub_self]
    unfold frobNormSq
    simp

/-- **Exact Lüscher Non-Abelian Quartic Toron Action, Global Poincaré–Stokes Toron Projection,
and Complete 4D Periodic-Torus Flat-Connection Moduli Classification (`Hom(π₁(𝕋⁴), SU(N)) / SU(N)`)**:
On any 4D periodic torus `∏_{α=0}^3 (ℤ / L_α ℤ)` with `∀ α, 2 ≤ L α`:
1. **Exact Non-Perturbative Lüscher Quartic Commutator Action**: for every `1 ≤ N`, `β ∈ ℝ`, and
   `W : Fin 4 → SUN N`,
   `wilsonAction β (toronFlatConfig W) =
     (β / (2 N)) ∑_{μ < ν} ((∏_α L_α) / (L_μ L_ν)) ‖(W μ).1 * (W ν).1 - (W ν).1 * (W μ).1‖_F²`.
2. **Canonical Holonomy, Origin-Conjugation Gauge Covariance, and Idempotence of
   `combToronModes` / `combToronProjection`**:
   - `combToronModes U μ = axisLineHolonomy μ 0 U (L μ)` for all `U` and `μ`;
   - every local gauge transformation `γ : Site4D L → SUN N` acts on `combToronModes U` and
     `combToronProjection U` purely by constant origin conjugation `γ 0 * (·) * (γ 0)⁻¹`;
   - `combToronModes (toronFlatConfig W) = W` and
     `combToronProjection (combToronProjection U) = combToronProjection U`.
3. **Global Non-Abelian Poincaré–Stokes Bound & Complete Zero-Action Flat-Connection
   Classification**:
   - for every link `e : Link4D L` (bulk non-wrapping or boundary wrapping) and every `U`,
     `‖combGaugeFix U e - combToronProjection U e‖_F² ≤
       |toronModuliSheetPlaquettes e| ∑_{p ∈ toronModuliSheetPlaquettes e} ‖U_p - I_N‖_F²`;
   - for `1 ≤ N` and `0 < β`, a 4D `SU(N)` gauge field `U` has `wilsonAction β U = 0` if and only
     if `combGaugeFix U = combToronProjection U` and its 4 toron holonomies pairwise commute
     (`∀ μ < ν, combToronModes U μ * combToronModes U ν = combToronModes U ν * combToronModes U μ`). -/
theorem luscher_toron_commutator_action_and_moduli_classification
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL : ∀ α : Fin 4, 2 ≤ L α) :
    (1 ≤ N → ∀ (β : ℝ) (W : Fin 4 → SUN N),
      wilsonAction β (toronFlatConfig (L := L) W) =
        (β / (2 * (N : ℝ))) *
          ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
            ((∏ α : Fin 4, (L α : ℝ)) / ((L q.1.1 : ℝ) * (L q.1.2 : ℝ))) *
              frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1)) ∧
    (∀ (U : GaugeConfig N L),
      (∀ μ : Fin 4, combToronModes U μ = axisLineHolonomy μ (0 : Site4D L) U (L μ)) ∧
      (∀ (γ : Site4D L → SUN N),
        (∀ μ : Fin 4,
          combToronModes (gaugeTransform γ U) μ = γ 0 * combToronModes U μ * (γ 0)⁻¹) ∧
        (∀ e : Link4D L,
          combToronProjection (gaugeTransform γ U) e =
            γ 0 * combToronProjection U e * (γ 0)⁻¹ ∧
          frobNormSq
              ((combGaugeFix (gaugeTransform γ U) e).1 -
                (combToronProjection (gaugeTransform γ U) e).1) =
            frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1))) ∧
      combToronProjection (combToronProjection U) = combToronProjection U) ∧
    (∀ W : Fin 4 → SUN N, combToronModes (toronFlatConfig (L := L) W) = W) ∧
    (∀ (U : GaugeConfig N L) (e : Link4D L),
      (toronModuliSheetPlaquettes e).card ≤
        ((e.1 1).val + (e.1 2).val + (e.1 3).val) +
          (if (e.1 e.2).val + 1 = L e.2 then
            ((e.1 0).val + (e.1 1).val + (e.1 2).val) * L e.2
          else 0) ∧
      frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤
        ((toronModuliSheetPlaquettes e).card : ℝ) *
          ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 < β → ∀ (U : GaugeConfig N L),
      wilsonAction β U = 0 ↔
        (combGaugeFix U = combToronProjection U ∧
          ∀ μ ν : Fin 4, μ < ν →
            combToronModes U μ * combToronModes U ν =
              combToronModes U ν * combToronModes U μ)) := by
  have hmodes_toron : ∀ W : Fin 4 → SUN N,
      combToronModes (toronFlatConfig (L := L) W) = W := by
    intro W
    funext μ
    unfold combToronModes
    rw [(toronFlatConfig_combGauge_and_flatness_iff hL W).1.2.2]
    unfold toronFlatConfig
    have hw := toronRootLink_wrapping (L := L) μ
    change (if ((toronRootLink μ).1 (toronRootLink μ).2).val + 1 = L (toronRootLink μ).2 then
      W (toronRootLink μ).2 else 1) = W μ
    have h2 : (toronRootLink (L := L) μ).2 = μ := rfl
    rw [h2]
    simp only [hw, ↓reduceIte]
  refine ⟨fun hN β W => luscher_toron_action_formula hN hL β W, ?_, hmodes_toron,
    fun U e => frobNormSq_combGaugeFix_sub_toronProjection_le U e, ?_⟩
  · intro U
    refine ⟨fun μ => combToronModes_eq_origin_axisLineHolonomy U μ, ?_, ?_⟩
    · intro γ
      have hprop := (combGaugeFix_properties U).2.2.2.2.2 γ
      have hmodes_γ : ∀ μ : Fin 4,
          combToronModes (gaugeTransform γ U) μ = γ 0 * combToronModes U μ * (γ 0)⁻¹ :=
        fun μ => (hprop (toronRootLink μ)).1
      refine ⟨hmodes_γ, fun e => ?_⟩
      have hproj_γ :
          combToronProjection (gaugeTransform γ U) e =
            γ 0 * combToronProjection U e * (γ 0)⁻¹ := by
        unfold combToronProjection toronFlatConfig
        by_cases hw : (e.1 e.2).val + 1 = L e.2
        · simp [hw, hmodes_γ e.2]
        · simp only [hw, ↓reduceIte]; group
      refine ⟨hproj_γ, ?_⟩
      rw [(hprop e).1, hproj_γ]
      have hsub :
          (γ 0 * combGaugeFix U e * (γ 0)⁻¹).1 - (γ 0 * combToronProjection U e * (γ 0)⁻¹).1 =
            (γ 0).1 * ((combGaugeFix U e).1 - (combToronProjection U e).1) * ((γ 0)⁻¹).1 := by
        change (γ 0).1 * (combGaugeFix U e).1 * ((γ 0)⁻¹).1 -
          (γ 0).1 * (combToronProjection U e).1 * ((γ 0)⁻¹).1 = _
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub, frobNormSq_conj_SUN_s1]
    · unfold combToronProjection
      rw [hmodes_toron (combToronModes U)]
  · intro hN β hβ U
    constructor
    · intro hact0
      have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum0 : ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) = 0 := by
        unfold wilsonAction at hact0
        exact (mul_eq_zero.mp hact0).resolve_left (ne_of_gt hβ)
      have hplaq0 : ∀ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) = 0 := by
        intro p
        have hdef0 : 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ) = 0 := by
          have hle := Finset.single_le_sum
            (fun q _ => plaquetteDefect_nonneg hN U q) (Finset.mem_univ p)
          linarith [plaquetteDefect_nonneg hN U p]
        have hrel := plaquetteDefect_eq_frobNormSq_div hN (plaquetteHolonomy U p)
        rw [hdef0] at hrel
        have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hrel.symm).resolve_right h2N
      have hcomb_eq : combGaugeFix U = combToronProjection U := by
        funext e
        apply Subtype.ext
        rw [← frobNormSq_eq_zero_iff_eq_s1]
        have hb := (frobNormSq_combGaugeFix_sub_toronProjection_le U e).2
        have hs0 : (∑ p ∈ toronModuliSheetPlaquettes e,
            frobNormSq ((plaquetteHolonomy U p).1 - 1)) = 0 :=
          Finset.sum_eq_zero fun p _ => hplaq0 p
        rw [hs0, mul_zero] at hb
        exact le_antisymm hb (frobNormSq_nonneg _)
      have hact_proj : wilsonAction β (combToronProjection U) = 0 := by
        rw [← hcomb_eq, (combGaugeFix_properties U).2.1 β, hact0]
      have hcomm :=
        ((toronFlatConfig_combGauge_and_flatness_iff hL (combToronModes U)).2.2.2 hN hβ).mp
          hact_proj
      exact ⟨hcomb_eq, hcomm⟩
    · rintro ⟨hcomb_eq, hcomm⟩
      rw [← (combGaugeFix_properties U).2.1 β, hcomb_eq]
      exact ((toronFlatConfig_combGauge_and_flatness_iff hL (combToronModes U)).2.2.2 hN hβ).mpr
        hcomm

private theorem continuous_combToronModes {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (μ : Fin 4) :
    Continuous (fun U : GaugeConfig N L => combToronModes U μ) := by
  have h : (fun U : GaugeConfig N L => combToronModes U μ) =
      fun U => axisLineHolonomy μ (0 : Site4D L) U (L μ) :=
    funext fun U => combToronModes_eq_origin_axisLineHolonomy U μ
  rw [h]
  have hcont : ∀ k : ℕ,
      Continuous (fun U : GaugeConfig N L => axisLineHolonomy μ (0 : Site4D L) U k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ m ih => exact ih.mul (continuous_apply _)
  exact hcont (L μ)

private theorem continuous_combToronProjection_apply {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    Continuous (fun U : GaugeConfig N L => combToronProjection U e) := by
  unfold combToronProjection toronFlatConfig
  by_cases hw : (e.1 e.2).val + 1 = L e.2
  · simp only [hw, ↓reduceIte]; exact continuous_combToronModes e.2
  · simp only [hw, ↓reduceIte]; exact continuous_const

private theorem continuous_combGaugeFix_apply_s1 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    Continuous (fun U : GaugeConfig N L => combGaugeFix U e) := by
  have hcont_line : ∀ (ν : Fin 4) (y : Site4D L) (k : ℕ),
      Continuous (fun U : GaugeConfig N L => axisLineHolonomy ν y U k) := by
    intro ν y k
    induction k with
    | zero => exact continuous_const
    | succ m ih => exact ih.mul (continuous_apply _)
  have hcont_map : ∀ x : Site4D L, Continuous (fun U : GaugeConfig N L => combGaugeMap U x) := by
    intro x
    unfold combGaugeMap
    exact (((hcont_line 0 0 (x 0).val).mul (hcont_line 1 _ (x 1).val)).mul
      (hcont_line 2 _ (x 2).val)).mul (hcont_line 3 _ (x 3).val)
  unfold combGaugeFix gaugeTransform
  exact ((hcont_map e.1).mul (continuous_apply e)).mul (hcont_map (shiftSite e.1 e.2)).inv

/-- **Dynamical Weak-Coupling (`β → ∞`) Localization onto the Commuting Toron Moduli Variety
`(SU(N)⁴)_{comm}` under the 4D Non-Abelian Wilson Measure `μ_β`**:
On every even 4D periodic torus `L α = 2 * M α` (`2 ≤ M α`, `2 ≤ N`) at coupling `1 ≤ β` with
spatial logarithmic extent `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`:
1. **Non-Abelian Toron Commutator Localization**: for every pair of axes `μ < ν`, the toron
   commutator `‖[W_μ(U), W_ν(U)]‖_F²` satisfies
   `𝔼_β[‖(combToronModes U μ).1 * (combToronModes U ν).1 -
     (combToronModes U ν).1 * (combToronModes U μ).1‖_F²] ≤
       (2 N · stage1CancelRate N · (L μ * L ν)²) / β`
   and sub-Gaussian single-plane Peierls concentration
   `ℙ_β(δ ≤ ‖[W_μ(U), W_ν(U)]‖_F²) ≤
     exp(stage1CancelRate N · (L μ * L ν) - (β δ) / (2 N L μ L ν))` (`0 < δ`).
2. **Global 4D Torus Link Concentration Around `combToronProjection U`**: for every link
   `e : Link4D L` (including all wrapping boundary links!), letting
   `S_e := (toronModuliSheetPlaquettes e).card`,
   `𝔼_β[‖combGaugeFix U e - combToronProjection U e‖_F²] ≤
     (2 N · stage1CancelRate N · S_e²) / β`
   and for every `0 < δ`,
   `ℙ_β(δ ≤ ‖combGaugeFix U e - combToronProjection U e‖_F²) ≤
     exp((stage1CancelRate N / 6) · S_e - (β δ) / (12 N · max 1 S_e))`. -/
theorem weakCoupling_toron_commutator_and_moduli_localization
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    (∀ {μ ν : Fin 4}, μ < ν →
      wilsonExpectation N L β
          (fun U =>
            frobNormSq ((combToronModes U μ).1 * (combToronModes U ν).1 -
              (combToronModes U ν).1 * (combToronModes U μ).1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) ^ 2) / β ∧
      ∀ {δ : ℝ}, 0 < δ →
        wilsonProb N L β
            { U : GaugeConfig N L |
              δ ≤ frobNormSq ((combToronModes U μ).1 * (combToronModes U ν).1 -
                (combToronModes U ν).1 * (combToronModes U μ).1) } ≤
          Real.exp (stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) -
            (β * δ) / (2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ)))) ∧
    (∀ (e : Link4D L),
      let Se := (toronModuliSheetPlaquettes e).card
      wilsonExpectation N L β
          (fun U => frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N * (Se : ℝ) ^ 2) / β ∧
      ∀ {δ : ℝ}, 0 < δ →
        wilsonProb N L β
            { U : GaugeConfig N L |
              δ ≤ frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) } ≤
          Real.exp ((stage1CancelRate N / 6) * (Se : ℝ) -
            (β * δ) / (12 * (N : ℝ) * ((max 1 Se : ℕ) : ℝ)))) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  refine ⟨?_, ?_⟩
  · intro μ ν hμν
    have hvort := (torus2D_holonomy_commutator_and_vortex_suppression (N := N) hμν (0 : Site4D L)).2.2.2
      hN heven hM2 hβ hlogLs
    have hfun_eq :
        (fun U : GaugeConfig N L =>
          frobNormSq ((combToronModes U μ).1 * (combToronModes U ν).1 -
            (combToronModes U ν).1 * (combToronModes U μ).1)) =
        (fun U : GaugeConfig N L =>
          frobNormSq
            ((axisLineHolonomy μ 0 U (L μ) * axisLineHolonomy ν 0 U (L ν) *
              (axisLineHolonomy μ 0 U (L μ))⁻¹ * (axisLineHolonomy ν 0 U (L ν))⁻¹).1 - 1)) := by
      funext U
      rw [combToronModes_eq_origin_axisLineHolonomy U μ,
        combToronModes_eq_origin_axisLineHolonomy U ν,
        frobNormSq_groupComm_eq_matrixComm]
    rw [hfun_eq]
    refine ⟨hvort.1, fun {δ} hδ => ?_⟩
    have hset_eq :
        { U : GaugeConfig N L |
          δ ≤ frobNormSq ((combToronModes U μ).1 * (combToronModes U ν).1 -
            (combToronModes U ν).1 * (combToronModes U μ).1) } =
        { U : GaugeConfig N L |
          δ ≤ frobNormSq
            ((axisLineHolonomy μ 0 U (L μ) * axisLineHolonomy ν 0 U (L ν) *
              (axisLineHolonomy μ 0 U (L μ))⁻¹ * (axisLineHolonomy ν 0 U (L ν))⁻¹).1 - 1) } := by
      ext U; change (δ ≤ _) ↔ (δ ≤ _); rw [congrFun hfun_eq U]
    rw [hset_eq]
    exact hvort.2 hδ
  · intro e
    let Γ := toronModuliSheetPlaquettes e
    let Se := Γ.card
    have hcont_diff :
        Continuous (fun U : GaugeConfig N L =>
          frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (((continuous_apply j).comp ((continuous_apply i).comp
        (((continuous_combGaugeFix_apply_s1 e).subtype_val).sub
          ((continuous_combToronProjection_apply e).subtype_val)))).norm).pow 2
    have hcont_plaqFrob : ∀ p : Plaquette4D L,
        Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      intro p
      have hpt : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          fun U => 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        funext U
        have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
        have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
        linarith [(div_eq_iff hne).mp h.symm]
      rw [hpt]
      exact continuous_const.mul (continuous_const.sub
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))
    refine ⟨?_, ?_⟩
    · have hmono :
          wilsonExpectation N L β
              (fun U => frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
            wilsonExpectation N L β
              (fun U => (Se : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        refine integral_mono
          ((hcont_diff.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((continuous_const.mul (continuous_finsetSum Γ fun p _ => hcont_plaqFrob p)).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right
            (frobNormSq_combGaugeFix_sub_toronProjection_le U e).2
            (le_of_lt (boltzmannWeight_pos β U))
      have hlin :
          wilsonExpectation N L β
              (fun U => (Se : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            (Se : ℝ) * ∑ p ∈ Γ,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        unfold wilsonExpectation
        have hmul_sum :
            (fun U : GaugeConfig N L =>
              ((Se : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
                boltzmannWeight β U) =
            fun U => ∑ p ∈ Γ,
              (Se : ℝ) * (frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U) := by
          funext U; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        have hint_sum := integral_finsetSum (μ := configHaar N L) Γ
          (f := fun p (U : GaugeConfig N L) =>
            (Se : ℝ) * (frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U))
          (fun p _ =>
            (continuous_const.mul ((hcont_plaqFrob p).mul
              (continuous_boltzmannWeight β))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        rw [hmul_sum, hint_sum]
        simp_rw [integral_const_mul, ← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
      have hplaq_le : ∀ p ∈ Γ,
          wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
            (2 * (N : ℝ) * stage1CancelRate N) / β := by
        intro p _
        have hpt :
            (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          funext U
          have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
          have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
          linarith [(div_eq_iff hne).mp h.symm]
        rw [hpt]
        have hpull :
            wilsonExpectation N L β
              (fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
            (2 * (N : ℝ)) *
              (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
          unfold wilsonExpectation
          have hcont_tr :
              Continuous (fun U : GaugeConfig N L =>
                (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
            (Complex.continuous_re.comp
              (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _
          have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
            (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint_tr : Integrable
              (fun U : GaugeConfig N L =>
                ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U)
              (configHaar N L) :=
            (hcont_tr.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hm : (fun U : GaugeConfig N L =>
              ((2 * (N : ℝ)) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) *
                boltzmannWeight β U) =
              fun U => (2 * (N : ℝ)) *
                (boltzmannWeight β U -
                  ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U) := by
            funext U; ring
          rw [hm, integral_const_mul, integral_sub hint_bw hint_tr]
          have hZ_eq : ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L) =
              partitionFunction N L β := rfl
          rw [hZ_eq]
          field_simp [ne_of_gt hZ_pos]
        rw [hpull]
        have hind := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs p
        calc (2 * (N : ℝ)) *
                (1 - wilsonExpectation N L β
                  (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
            ≤ (2 * (N : ℝ)) * (stage1CancelRate N / β) :=
              mul_le_mul_of_nonneg_left hind (by positivity)
          _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring
      calc wilsonExpectation N L β
              (fun U => frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1))
          ≤ (Se : ℝ) * ∑ p ∈ Γ,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
            rwa [hlin] at hmono
        _ ≤ (Se : ℝ) * ∑ _p ∈ Γ, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hplaq_le) (Nat.cast_nonneg _)
        _ = (2 * (N : ℝ) * stage1CancelRate N * (Se : ℝ) ^ 2) / β := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [Se]; ring
    · intro δ hδ
      let E_link : Set (GaugeConfig N L) :=
        { U : GaugeConfig N L |
          δ ≤ frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) }
      by_cases hSe0 : Se = 0
      · have hemp : E_link = ∅ := by
          ext U
          simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ (δ ≤ frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1))
          rw [not_le]
          have hb := (frobNormSq_combGaugeFix_sub_toronProjection_le U e).2
          change frobNormSq _ ≤ (Se : ℝ) * _ at hb
          rw [hSe0, Nat.cast_zero, zero_mul] at hb
          exact lt_of_le_of_lt hb hδ
        change wilsonProb N L β E_link ≤ _
        unfold wilsonProb
        rw [hemp, Measure.restrict_empty, integral_zero_measure, zero_div]
        exact le_of_lt (Real.exp_pos _)
      · have hSe1 : 1 ≤ Se := Nat.one_le_iff_ne_zero.mpr hSe0
        have hmax_eq : max 1 Se = Se := Nat.max_eq_right hSe1
        rw [hmax_eq]
        have hSe_pos : (0 : ℝ) < (Se : ℝ) := Nat.cast_pos.mpr hSe1
        have hmeas : MeasurableSet E_link :=
          measurableSet_le measurable_const hcont_diff.measurable
        let γ : ℝ := β / 6
        let t : ℝ := (β * δ) / (12 * (N : ℝ) * (Se : ℝ))
        have hpt_exp : ∀ U ∈ E_link,
            Real.exp t ≤
              Real.exp (-wilsonAction β U) / boltzmannWeight β U *
                plaqWeightExp (fun p => if p ∈ Γ then γ else 0) U := by
          intro U hU
          unfold boltzmannWeight
          rw [div_self (ne_of_gt (Real.exp_pos _)), one_mul]
          unfold plaqWeightExp
          apply Real.exp_le_exp.mpr
          have hb := (frobNormSq_combGaugeFix_sub_toronProjection_le U e).2
          change frobNormSq _ ≤ (Se : ℝ) * _ at hb
          have hsum_ge : δ / (Se : ℝ) ≤ ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            rw [div_le_iff₀ hSe_pos]
            have hU' : δ ≤ frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) := hU
            linarith [le_trans hU' hb]
          have hsum_def :
              (∑ p : Plaquette4D L,
                (if p ∈ Γ then γ else 0) *
                  (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
              (γ / (2 * (N : ℝ))) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
              plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U _),
              ← Finset.mul_sum, ← Finset.sum_div]
            ring
          rw [hsum_def]
          calc t = (γ / (2 * (N : ℝ))) * (δ / (Se : ℝ)) := by
                dsimp only [t, γ]; field_simp [ne_of_gt hNr_pos, ne_of_gt hSe_pos]; ring
            _ ≤ (γ / (2 * (N : ℝ))) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
                mul_le_mul_of_nonneg_left hsum_ge (by dsimp only [γ]; positivity)
        have hmarkov :
            wilsonProb N L β E_link ≤
              Real.exp (-t) *
                wilsonExpectation N L β (plaqWeightExp (fun p => if p ∈ Γ then γ else 0)) := by
          have hcont_pw :
              Continuous (plaqWeightExp (N := N) (L := L)
                (fun p : Plaquette4D L => if p ∈ Γ then γ else 0)) := by
            unfold plaqWeightExp
            refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ => ?_)
            exact continuous_const.mul (continuous_const.sub
              ((Complex.continuous_re.comp
                (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))
          have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
            (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint_pw : Integrable
              (fun U : GaugeConfig N L =>
                plaqWeightExp (fun p => if p ∈ Γ then γ else 0) U * boltzmannWeight β U)
              (configHaar N L) :=
            (hcont_pw.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hset_le :
              Real.exp t * (∫ U in E_link, boltzmannWeight β U ∂(configHaar N L)) ≤
                ∫ U : GaugeConfig N L,
                  plaqWeightExp (fun p => if p ∈ Γ then γ else 0) U * boltzmannWeight β U
                    ∂(configHaar N L) := by
            rw [← integral_const_mul]
            have h1 :
                (∫ U in E_link, Real.exp t * boltzmannWeight β U ∂(configHaar N L)) ≤
                  ∫ U in E_link,
                    plaqWeightExp (fun p => if p ∈ Γ then γ else 0) U * boltzmannWeight β U
                      ∂(configHaar N L) := by
              refine setIntegral_mono_on (hint_bw.const_mul _).integrableOn hint_pw.integrableOn hmeas
                fun U hU => ?_
              have hp := hpt_exp U hU
              unfold boltzmannWeight at hp ⊢
              rw [div_self (ne_of_gt (Real.exp_pos _)), one_mul] at hp
              exact mul_le_mul_of_nonneg_right hp (le_of_lt (Real.exp_pos _))
            refine le_trans h1 ?_
            exact setIntegral_le_integral hint_pw
              (Eventually.of_forall fun U =>
                mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
          unfold wilsonProb wilsonExpectation
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
          calc (∫ U in E_link, boltzmannWeight β U ∂(configHaar N L))
              = Real.exp (-t) * (Real.exp t * ∫ U in E_link, boltzmannWeight β U ∂(configHaar N L)) := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ Real.exp (-t) * ∫ U : GaugeConfig N L,
                  plaqWeightExp (fun p => if p ∈ Γ then γ else 0) U * boltzmannWeight β U
                    ∂(configHaar N L) :=
                mul_le_mul_of_nonneg_left hset_le (le_of_lt (Real.exp_pos _))
        have hpeierls := polymer_largeField_peierls_exp_le hN heven hM2 hβ
          (by positivity) (le_refl _) hlogLs Γ
        calc wilsonProb N L β E_link
            ≤ Real.exp (-t) * Real.exp ((stage1CancelRate N / 6) * (Se : ℝ)) :=
              le_trans hmarkov (mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _)))
          _ = Real.exp ((stage1CancelRate N / 6) * (Se : ℝ) -
                (β * δ) / (12 * (N : ℝ) * (Se : ℝ))) := by
              rw [← Real.exp_add]
              congr 1
              ring


/-! ## Section 2: Exact Discrete Maxwell Cohomology `H¹(𝕋⁴)` & Time-Horizon-Independent (`R_0`-Free)
4D Box Maxwell Poincaré and Balaban Small-Field Non-Abelian Action Coercivity -/

/-- Discrete lattice exterior derivative `(dA)_p = A(e_0) + A(e_1) - A(e_2) - A(e_3)` of an
arbitrary `M_N(ℂ)`-valued lattice 1-form `A : Link4D L → Matrix (Fin N) (Fin N) ℂ` around oriented
plaquette `p = (x, μ, ν)` (`μ < ν`). -/
def discreteExteriorDeriv {N : ℕ} {L : Fin 4 → ℕ}
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    Matrix (Fin N) (Fin N) ℂ :=
  A (plaquetteBoundaryLinks p 0) +
    A (plaquetteBoundaryLinks p 1) -
    A (plaquetteBoundaryLinks p 2) -
    A (plaquetteBoundaryLinks p 3)

/-- Harmonic / cohomological toron 1-form assigning constant matrix `τ μ` to every wrapping link in
direction `μ` and `0` to all non-wrapping links, spanning `H¹(𝕋⁴; M_N(ℂ))` in comb gauge. -/
def linearToron1Form {N : ℕ} {L : Fin 4 → ℕ}
    (τ : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Link4D L → Matrix (Fin N) (Fin N) ℂ :=
  fun e => if (e.1 e.2).val + 1 = L e.2 then τ e.2 else 0

/-- Predicate asserting that all 4 vertices and all 4 boundary links of oriented plaquette
`p = (x, μ, ν)` (`μ < ν`) lie inside the 4D spacetime box `Λ_R = ∏_{α=0}^3 [0, R_α]`. -/
def isInteriorBoxPlaquette {L : Fin 4 → ℕ} (R : Fin 4 → ℕ) (p : Plaquette4D L) : Prop :=
  (∀ α : Fin 4, (p.1.1 α).val ≤ R α) ∧
    (p.1.1 p.1.2.1).val < R p.1.2.1 ∧
    (p.1.1 p.1.2.2).val < R p.1.2.2

private theorem discreteExteriorDeriv_linearToron1Form {N : ℕ} {L : Fin 4 → ℕ}
    (τ : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    discreteExteriorDeriv (linearToron1Form τ) p = 0 := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  unfold discreteExteriorDeriv linearToron1Form plaquetteBoundaryLinks
  dsimp only [shiftSite]
  simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
  abel

private theorem linearCombDescent_stage {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
    (hzero_gt : ∀ ρ : Fin 4, ν < ρ → (z ρ).val = 0) :
    ∀ {m : ℕ}, m < L ν →
      A (Function.update z ν (m : ZMod (L ν)), μ) - A (Function.update z ν 0, μ) =
        -∑ k ∈ Finset.range m,
          discreteExteriorDeriv A ⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩ := by
  have hne : μ ≠ ν := ne_of_lt hμν
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
      have hk_lt : k < L ν := Nat.lt_of_succ_lt hm
      let yk : Site4D L := Function.update z ν (k : ZMod (L ν))
      let yk1 : Site4D L := Function.update z ν ((k + 1 : ℕ) : ZMod (L ν))
      let pk : Plaquette4D L := ⟨(yk, μ, ν), hμν⟩
      have hshift_ν : shiftSite yk ν = yk1 := by
        dsimp only [yk, yk1, shiftSite]
        rw [Function.update_self, Function.update_idem]
        refine congrArg (Function.update z ν) ?_
        push_cast; rfl
      have hyk_val : (yk ν).val + 1 < L ν := by
        dsimp only [yk]; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt]; exact hm
      have htree_L : A (yk, ν) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨hyk_val, fun ρ hρ => ?_⟩
        dsimp only [yk]; rw [Function.update_of_ne (ne_of_gt hρ)]; exact hzero_gt ρ hρ
      have htree_R : A (shiftSite yk μ, ν) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [shiftSite]; rw [Function.update_of_ne hne.symm]; exact hyk_val
        · dsimp only [shiftSite, yk]
          rw [Function.update_of_ne (ne_of_gt (lt_trans hμν hρ)),
            Function.update_of_ne (ne_of_gt hρ)]
          exact hzero_gt ρ hρ
      have hd_pk : discreteExteriorDeriv A pk = A (yk, μ) - A (yk1, μ) := by
        unfold discreteExteriorDeriv plaquetteBoundaryLinks
        dsimp only [pk]
        rw [hshift_ν, htree_R, htree_L]
        abel
      rw [Finset.sum_range_succ, neg_add]
      calc A (yk1, μ) - A (Function.update z ν 0, μ)
          = (A (yk, μ) - A (Function.update z ν 0, μ)) + -(A (yk, μ) - A (yk1, μ)) := by abel
        _ = (-∑ j ∈ Finset.range k,
              discreteExteriorDeriv A ⟨(Function.update z ν (j : ZMod (L ν)), μ, ν), hμν⟩) +
              -discreteExteriorDeriv A pk := by
            rw [ih hk_lt, hd_pk]

private theorem sum_range_sub_succ_matrix {N : ℕ}
    (f : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (f k - f (k + 1))) = f 0 - f n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_sub_succ_matrix f n]
      abel

private theorem linearCylinderDescent_stage {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (x : Site4D L) {α μ : Fin 4} (hαμ : α < μ) :
    let z := toronBaseSite x α
    let zμ : ZMod (L μ) := ((L μ - 1 : ℕ) : ZMod (L μ))
    ∀ {m : ℕ}, m < L α →
      A (Function.update (Function.update z α (m : ZMod (L α))) μ zμ, μ) -
        A (Function.update z μ zμ, μ) =
        ∑ s ∈ Finset.range m, ∑ k ∈ Finset.range (L μ),
          discreteExteriorDeriv A
            ⟨(Function.update (Function.update z α (s : ZMod (L α))) μ (k : ZMod (L μ)),
              α, μ), hαμ⟩ := by
  intro z zμ m hm
  have hne : α ≠ μ := ne_of_lt hαμ
  have hLμ : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
  have hzμ0 : z μ = 0 := by
    unfold z toronBaseSite; simp [not_lt.mpr (le_of_lt hαμ)]
  have hz_gt : ∀ ρ : Fin 4, α < ρ → (z ρ).val = 0 := by
    intro ρ hρ; unfold z toronBaseSite; simp [not_lt.mpr (le_of_lt hρ)]
  induction m with
  | zero =>
      have h0 : Function.update z α ((0 : ℕ) : ZMod (L α)) = z := by
        ext ρ
        by_cases hρ : ρ = α
        · subst hρ; rw [Function.update_self]; unfold z toronBaseSite; simp
        · rw [Function.update_of_ne hρ]
      rw [h0]; simp
  | succ s ih =>
      have hs_lt : s < L α := Nat.lt_of_succ_lt hm
      let ws : Site4D L := Function.update z α (s : ZMod (L α))
      let ws1 : Site4D L := Function.update z α ((s + 1 : ℕ) : ZMod (L α))
      have hws_μ : ws μ = 0 := by
        dsimp only [ws]; rw [Function.update_of_ne hne.symm]; exact hzμ0
      have hws1_μ : ws1 μ = 0 := by
        dsimp only [ws1]; rw [Function.update_of_ne hne.symm]; exact hzμ0
      have hws_gt : ∀ ρ : Fin 4, μ < ρ → (ws ρ).val = 0 := by
        intro ρ hρ; dsimp only [ws]
        rw [Function.update_of_ne (ne_of_gt (lt_trans hαμ hρ))]
        exact hz_gt ρ (lt_trans hαμ hρ)
      have hws1_gt : ∀ ρ : Fin 4, μ < ρ → (ws1 ρ).val = 0 := by
        intro ρ hρ; dsimp only [ws1]
        rw [Function.update_of_ne (ne_of_gt (lt_trans hαμ hρ))]
        exact hz_gt ρ (lt_trans hαμ hρ)
      let uk : ℕ → Site4D L := fun k => Function.update ws μ (k : ZMod (L μ))
      let uk' : ℕ → Site4D L := fun k => Function.update ws1 μ (k : ZMod (L μ))
      have hpt : ∀ k : ℕ,
          discreteExteriorDeriv A ⟨(uk k, α, μ), hαμ⟩ =
            (A (uk k, α) - A (uk (k + 1), α)) + (A (uk' k, μ) - A (uk k, μ)) := by
        intro k
        have hshift_α : shiftSite (uk k) α = uk' k := by
          ext ρ
          dsimp only [uk, uk', ws, ws1, shiftSite]
          by_cases hρα : ρ = α
          · subst hρα
            rw [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne,
              Function.update_self, Function.update_self]
            push_cast; ring
          · rw [Function.update_of_ne hρα]
            by_cases hρμ : ρ = μ
            · subst hρμ; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hρμ, Function.update_of_ne hρμ,
                Function.update_of_ne hρα, Function.update_of_ne hρα]
        have hshift_μ : shiftSite (uk k) μ = uk (k + 1) := by
          dsimp only [uk, shiftSite]
          rw [Function.update_self, Function.update_idem]
          refine congrArg (Function.update ws μ) ?_
          push_cast; ring
        unfold discreteExteriorDeriv plaquetteBoundaryLinks
        dsimp only
        rw [hshift_α, hshift_μ]
        abel
      have hcyl_sum :
          (∑ k ∈ Finset.range (L μ), discreteExteriorDeriv A ⟨(uk k, α, μ), hαμ⟩) =
            A (Function.update ws1 μ zμ, μ) - A (Function.update ws μ zμ, μ) := by
        simp_rw [hpt, Finset.sum_add_distrib]
        have htel : (∑ k ∈ Finset.range (L μ), (A (uk k, α) - A (uk (k + 1), α))) = 0 := by
          rw [sum_range_sub_succ_matrix (fun k => A (uk k, α)) (L μ)]
          have hu0 : uk 0 = ws := by
            dsimp only [uk]; rw [Nat.cast_zero, ← hws_μ, Function.update_eq_self]
          have huL : uk (L μ) = ws := by
            dsimp only [uk]; rw [ZMod.natCast_self, ← hws_μ, Function.update_eq_self]
          rw [hu0, huL, sub_self]
        rw [htel, zero_add]
        have hsplit : L μ = (L μ - 1) + 1 := by omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_succ]
        have hzero_pref :
            (∑ k ∈ Finset.range (L μ - 1), (A (uk' k, μ) - A (uk k, μ))) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_lt1 : k + 1 < L μ := by have := Finset.mem_range.mp hk; omega
          have hk_lt0 : k < L μ := by omega
          have hA1 : A (uk' k, μ) = 0 := by
            apply htree; rw [isCombTreeLink_iff]
            refine ⟨?_, fun ρ hρ => ?_⟩
            · dsimp only [uk']; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt0]
              exact hk_lt1
            · dsimp only [uk']; rw [Function.update_of_ne (ne_of_gt hρ)]; exact hws1_gt ρ hρ
          have hA0 : A (uk k, μ) = 0 := by
            apply htree; rw [isCombTreeLink_iff]
            refine ⟨?_, fun ρ hρ => ?_⟩
            · dsimp only [uk]; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt0]
              exact hk_lt1
            · dsimp only [uk]; rw [Function.update_of_ne (ne_of_gt hρ)]; exact hws_gt ρ hρ
          rw [hA1, hA0, sub_self]
        rw [hzero_pref, zero_add]
      rw [Finset.sum_range_succ, ← ih hs_lt, hcyl_sum]
      abel

private theorem linear_combTree_exact_reconstruction {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (e : Link4D L) :
    A e - linearToron1Form (fun μ => A (toronRootLink μ)) e =
      (if (e.1 e.2).val + 1 = L e.2 then
        ∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p
       else 0) -
        ∑ p ∈ combSheetPlaquettes e, discreteExteriorDeriv A p := by
  classical
  rcases e with ⟨x, μ⟩
  dsimp only
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  let x0 : Site4D L := Function.update x1 1 0
  let S3 : Finset (Plaquette4D L) :=
    if h3 : μ < 3 then
      (Finset.range (x 3).val).image
        (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
    else ∅
  let S2 : Finset (Plaquette4D L) :=
    if h2 : μ < 2 then
      (Finset.range (x 2).val).image
        (fun k : ℕ => (⟨(Function.update x2 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
    else ∅
  let S1 : Finset (Plaquette4D L) :=
    if h1 : μ < 1 then
      (Finset.range (x 1).val).image
        (fun k : ℕ => (⟨(Function.update x1 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
    else ∅
  have hS3_dir : ∀ p ∈ S3, p.1.2.2 = 3 := by
    intro p hp; dsimp only [S3] at hp; split_ifs at hp with h3
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hS2_dir : ∀ p ∈ S2, p.1.2.2 = 2 := by
    intro p hp; dsimp only [S2] at hp; split_ifs at hp with h2
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hS1_dir : ∀ p ∈ S1, p.1.2.2 = 1 := by
    intro p hp; dsimp only [S1] at hp; split_ifs at hp with h1
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hdisj32 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun p hp3 hp2 => by
    have h := (hS3_dir p hp3).symm.trans (hS2_dir p hp2); exact absurd h (by decide)
  have hdisj32_1 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun p hp32 hp1 => by
    rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · have h := (hS3_dir p hp3).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
    · have h := (hS2_dir p hp2).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
  have hsum_comb_split :
      (∑ p ∈ combSheetPlaquettes (x, μ), discreteExteriorDeriv A p) =
        (∑ p ∈ S3, discreteExteriorDeriv A p) +
          (∑ p ∈ S2, discreteExteriorDeriv A p) +
          (∑ p ∈ S1, discreteExteriorDeriv A p) := by
    change (∑ p ∈ (S3 ∪ S2) ∪ S1, discreteExteriorDeriv A p) = _
    rw [Finset.sum_union hdisj32_1, Finset.sum_union hdisj32]
  have hstage3 : ∀ (h3 : μ < 3),
      A (x, μ) - A (x2, μ) = -∑ p ∈ S3, discreteExteriorDeriv A p := by
    intro h3
    have hx_eq : Function.update x 3 (((x 3).val : ℕ) : ZMod (L 3)) = x := by
      rw [ZMod.natCast_zmod_val, Function.update_eq_self]
    have hd := linearCombDescent_stage A htree x h3 (fun ρ hρ => by omega) (x 3).val_lt
    rw [hx_eq] at hd
    dsimp only [S3]; simp only [h3, ↓reduceDIte]
    rw [Finset.sum_image (combSheet_stage_injOn_s1 x h3 (x 3).val_lt)]
    exact hd
  have hstage2 : ∀ (h2 : μ < 2),
      A (x2, μ) - A (x1, μ) = -∑ p ∈ S2, discreteExteriorDeriv A p := by
    intro h2
    have hx2_eq : Function.update x2 2 (((x 2).val : ℕ) : ZMod (L 2)) = x2 := by
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      have hv : (x2 2).val = (x 2).val := by dsimp only [x2]; rw [Function.update_of_ne h23]
      rw [← hv, ZMod.natCast_zmod_val, Function.update_eq_self]
    have hz2 : ∀ ρ : Fin 4, (2 : Fin 4) < ρ → (x2 ρ).val = 0 := by
      intro ρ hρ; have hρ3 : ρ = 3 := by omega
      subst hρ3; dsimp only [x2]; rw [Function.update_self]; exact ZMod.val_zero
    have hd := linearCombDescent_stage A htree x2 h2 hz2 (x 2).val_lt
    rw [hx2_eq] at hd
    dsimp only [S2]; simp only [h2, ↓reduceDIte]
    rw [Finset.sum_image (combSheet_stage_injOn_s1 x2 h2 (x 2).val_lt)]
    exact hd
  have hstage1 : ∀ (h1 : μ < 1),
      A (x1, μ) - A (x0, μ) = -∑ p ∈ S1, discreteExteriorDeriv A p := by
    intro h1
    have hx1_eq : Function.update x1 1 (((x 1).val : ℕ) : ZMod (L 1)) = x1 := by
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have hv : (x1 1).val = (x 1).val := by
        dsimp only [x1, x2]; rw [Function.update_of_ne h12, Function.update_of_ne h13]
      rw [← hv, ZMod.natCast_zmod_val, Function.update_eq_self]
    have hz1 : ∀ ρ : Fin 4, (1 : Fin 4) < ρ → (x1 ρ).val = 0 := by
      intro ρ hρ
      have hcases : ρ = 2 ∨ ρ = 3 := by omega
      rcases hcases with rfl | rfl
      · dsimp only [x1]; rw [Function.update_self]; exact ZMod.val_zero
      · have h32 : (3 : Fin 4) ≠ 2 := by decide
        dsimp only [x1, x2]; rw [Function.update_of_ne h32, Function.update_self]
        exact ZMod.val_zero
    have hd := linearCombDescent_stage A htree x1 h1 hz1 (x 1).val_lt
    rw [hx1_eq] at hd
    dsimp only [S1]; simp only [h1, ↓reduceDIte]
    rw [Finset.sum_image (combSheet_stage_injOn_s1 x1 h1 (x 1).val_lt)]
    exact hd
  have hfin4_cases : ∀ ξ : Fin 4, ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := by
    intro ξ; fin_cases ξ <;> simp
  by_cases hwrap : (x μ).val + 1 = L μ
  · have hlin_toron :
        linearToron1Form (fun ν => A (toronRootLink ν)) (x, μ) = A (toronRootLink μ) := by
      unfold linearToron1Form; simp [hwrap]
    rw [hlin_toron]
    simp only [hwrap, ↓reduceIte]
    let zμ : ZMod (L μ) := ((L μ - 1 : ℕ) : ZMod (L μ))
    have hxμ : x μ = zμ := zmod_eq_pred_of_val_add_one_eq hwrap
    let C0 : Finset (Plaquette4D L) :=
      if h0 : (0 : Fin 4) < μ then toronCylinderStage x 0 μ h0 else ∅
    let C1 : Finset (Plaquette4D L) :=
      if h1 : (1 : Fin 4) < μ then toronCylinderStage x 1 μ h1 else ∅
    let C2 : Finset (Plaquette4D L) :=
      if h2 : (2 : Fin 4) < μ then toronCylinderStage x 2 μ h2 else ∅
    have hC0_dir : ∀ p ∈ C0, p.1.2.1 = 0 := by
      intro p hp; dsimp only [C0] at hp; split_ifs at hp with h0
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hC1_dir : ∀ p ∈ C1, p.1.2.1 = 1 := by
      intro p hp; dsimp only [C1] at hp; split_ifs at hp with h1
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hC2_dir : ∀ p ∈ C2, p.1.2.1 = 2 := by
      intro p hp; dsimp only [C2] at hp; split_ifs at hp with h2
      · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
      · exact (Finset.notMem_empty p hp).elim
    have hdisjC01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun p hp0 hp1 => by
      have h := (hC0_dir p hp0).symm.trans (hC1_dir p hp1); exact absurd h (by decide)
    have hdisjC01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_left.mpr fun p hp01 hp2 => by
      rcases Finset.mem_union.mp hp01 with hp0 | hp1
      · have h := (hC0_dir p hp0).symm.trans (hC2_dir p hp2); exact absurd h (by decide)
      · have h := (hC1_dir p hp1).symm.trans (hC2_dir p hp2); exact absurd h (by decide)
    have hsum_cyl_split :
        (∑ p ∈ toronCylinderPlaquettes (x, μ), discreteExteriorDeriv A p) =
          (∑ p ∈ C0, discreteExteriorDeriv A p) +
            (∑ p ∈ C1, discreteExteriorDeriv A p) +
            (∑ p ∈ C2, discreteExteriorDeriv A p) := by
      change (∑ p ∈ (C0 ∪ C1) ∪ C2, discreteExteriorDeriv A p) = _
      rw [Finset.sum_union hdisjC01_2, Finset.sum_union hdisjC01]
    have hcyl_stage : ∀ (α : Fin 4) (hα : α < μ),
        A (Function.update (Function.update (toronBaseSite x α) α (x α)) μ zμ, μ) -
          A (Function.update (toronBaseSite x α) μ zμ, μ) =
          ∑ p ∈ toronCylinderStage x α μ hα, discreteExteriorDeriv A p := by
      intro α hα
      have hd := linearCylinderDescent_stage A htree x hα (x α).val_lt
      rw [ZMod.natCast_zmod_val] at hd
      unfold toronCylinderStage
      rw [Finset.sum_image (toronCylinderStage_injOn x hα), Finset.sum_product]
      exact hd
    rw [hsum_comb_split, hsum_cyl_split]
    rcases hfin4_cases μ with rfl | rfl | rfl | rfl
    · have hx0_root : (x0, (0 : Fin 4)) = toronRootLink 0 := by
        refine Prod.ext ?_ rfl; ext ρ; unfold toronRootLink; dsimp only [x0, x1, x2]
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self]; exact hxμ
        · rw [Function.update_self, Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self, Function.update_of_ne (by decide)]; rfl
      rw [← hx0_root]
      have hs3 := hstage3 (by decide)
      have hs2 := hstage2 (by decide)
      have hs1 := hstage1 (by decide)
      have hC0_emp : (∑ p ∈ C0, discreteExteriorDeriv A p) = 0 := by dsimp only [C0]; simp
      have hC1_emp : (∑ p ∈ C1, discreteExteriorDeriv A p) = 0 := by dsimp only [C1]; simp
      have hC2_emp : (∑ p ∈ C2, discreteExteriorDeriv A p) = 0 := by dsimp only [C2]; simp
      rw [hC0_emp, hC1_emp, hC2_emp]
      calc A (x, 0) - A (x0, 0)
          = (A (x, 0) - A (x2, 0)) + (A (x2, 0) - A (x1, 0)) + (A (x1, 0) - A (x0, 0)) := by abel
        _ = (0 + 0 + 0) -
              ((∑ p ∈ S3, discreteExteriorDeriv A p) +
                (∑ p ∈ S2, discreteExteriorDeriv A p) +
                (∑ p ∈ S1, discreteExteriorDeriv A p)) := by
            rw [hs3, hs2, hs1]; abel
    · have hjunc : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 1 zμ = x1 := by
        ext ρ; unfold toronBaseSite; dsimp only [x1, x2]
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        · rw [Function.update_self, Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hxμ.symm
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self]; rfl
      have hroot1 : (Function.update (toronBaseSite x 0) 1 zμ, (1 : Fin 4)) = toronRootLink 1 := by
        refine Prod.ext ?_ rfl; ext ρ; unfold toronBaseSite toronRootLink; dsimp only
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
      have hs3 := hstage3 (by decide)
      have hs2 := hstage2 (by decide)
      have hc0 := hcyl_stage 0 (by decide)
      rw [hjunc, hroot1] at hc0
      have hC0_eq : (∑ p ∈ C0, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 0 1 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C0]; simp
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      have hC1_emp : (∑ p ∈ C1, discreteExteriorDeriv A p) = 0 := by dsimp only [C1]; simp
      have hC2_emp : (∑ p ∈ C2, discreteExteriorDeriv A p) = 0 := by dsimp only [C2]; simp
      rw [hC0_eq, hS1_emp, hC1_emp, hC2_emp]
      calc A (x, 1) - A (toronRootLink 1)
          = (A (x, 1) - A (x2, 1)) + (A (x2, 1) - A (x1, 1)) +
              (A (x1, 1) - A (toronRootLink 1)) := by abel
        _ = ((∑ p ∈ toronCylinderStage x 0 1 (by decide), discreteExteriorDeriv A p) + 0 + 0) -
              ((∑ p ∈ S3, discreteExteriorDeriv A p) +
                (∑ p ∈ S2, discreteExteriorDeriv A p) + 0) := by
            rw [hs3, hs2, hc0]; abel
    · let mid2 : Site4D L := Function.update (toronBaseSite x 1) 2 zμ
      have hjunc1 : Function.update (Function.update (toronBaseSite x 1) 1 (x 1)) 2 zμ = x2 := by
        ext ρ; unfold toronBaseSite; dsimp only [x2]
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide)]
        · rw [Function.update_self, Function.update_of_ne (by decide)]; exact hxμ.symm
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]; rfl
      have hjunc0 : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 2 zμ = mid2 := by
        ext ρ; dsimp only [mid2]; unfold toronBaseSite
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
      have hroot2 : (Function.update (toronBaseSite x 0) 2 zμ, (2 : Fin 4)) = toronRootLink 2 := by
        refine Prod.ext ?_ rfl; ext ρ; unfold toronBaseSite toronRootLink; dsimp only
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
      have hs3 := hstage3 (by decide)
      have hc1 := hcyl_stage 1 (by decide); rw [hjunc1] at hc1
      have hc0 := hcyl_stage 0 (by decide); rw [hjunc0, hroot2] at hc0
      have hC1_eq : (∑ p ∈ C1, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 1 2 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C1]; simp
      have hC0_eq : (∑ p ∈ C0, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 0 2 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C0]; simp
      have hS2_emp : (∑ p ∈ S2, discreteExteriorDeriv A p) = 0 := by dsimp only [S2]; simp
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      have hC2_emp : (∑ p ∈ C2, discreteExteriorDeriv A p) = 0 := by dsimp only [C2]; simp
      rw [hC1_eq, hC0_eq, hS2_emp, hS1_emp, hC2_emp]
      calc A (x, 2) - A (toronRootLink 2)
          = (A (x, 2) - A (x2, 2)) + (A (x2, 2) - A (mid2, 2)) +
              (A (mid2, 2) - A (toronRootLink 2)) := by abel
        _ = ((∑ p ∈ toronCylinderStage x 0 2 (by decide), discreteExteriorDeriv A p) +
              (∑ p ∈ toronCylinderStage x 1 2 (by decide), discreteExteriorDeriv A p) + 0) -
              ((∑ p ∈ S3, discreteExteriorDeriv A p) + 0 + 0) := by
            rw [hs3, hc1, hc0]; abel
    · let mid3_2 : Site4D L := Function.update (toronBaseSite x 2) 3 zμ
      let mid3_1 : Site4D L := Function.update (toronBaseSite x 1) 3 zμ
      have hjunc2 : Function.update (Function.update (toronBaseSite x 2) 2 (x 2)) 3 zμ = x := by
        ext ρ; unfold toronBaseSite
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_self]
        · rw [Function.update_self]; exact hxμ.symm
      have hjunc1 : Function.update (Function.update (toronBaseSite x 1) 1 (x 1)) 3 zμ = mid3_2 := by
        ext ρ; dsimp only [mid3_2]; unfold toronBaseSite
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
      have hjunc0 : Function.update (Function.update (toronBaseSite x 0) 0 (x 0)) 3 zμ = mid3_1 := by
        ext ρ; dsimp only [mid3_1]; unfold toronBaseSite
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_self,
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
      have hroot3 : (Function.update (toronBaseSite x 0) 3 zμ, (3 : Fin 4)) = toronRootLink 3 := by
        refine Prod.ext ?_ rfl; ext ρ; unfold toronBaseSite toronRootLink; dsimp only
        rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
        · rw [Function.update_self, Function.update_self]
      have hc2 := hcyl_stage 2 (by decide); rw [hjunc2] at hc2
      have hc1 := hcyl_stage 1 (by decide); rw [hjunc1] at hc1
      have hc0 := hcyl_stage 0 (by decide); rw [hjunc0, hroot3] at hc0
      have hC2_eq : (∑ p ∈ C2, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 2 3 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C2]; simp
      have hC1_eq : (∑ p ∈ C1, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 1 3 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C1]; simp
      have hC0_eq : (∑ p ∈ C0, discreteExteriorDeriv A p) =
          ∑ p ∈ toronCylinderStage x 0 3 (by decide), discreteExteriorDeriv A p := by
        dsimp only [C0]; simp
      have hS3_emp : (∑ p ∈ S3, discreteExteriorDeriv A p) = 0 := by dsimp only [S3]; simp
      have hS2_emp : (∑ p ∈ S2, discreteExteriorDeriv A p) = 0 := by dsimp only [S2]; simp
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      rw [hC2_eq, hC1_eq, hC0_eq, hS3_emp, hS2_emp, hS1_emp]
      calc A (x, 3) - A (toronRootLink 3)
          = (A (x, 3) - A (mid3_2, 3)) + (A (mid3_2, 3) - A (mid3_1, 3)) +
              (A (mid3_1, 3) - A (toronRootLink 3)) := by abel
        _ = ((∑ p ∈ toronCylinderStage x 0 3 (by decide), discreteExteriorDeriv A p) +
              (∑ p ∈ toronCylinderStage x 1 3 (by decide), discreteExteriorDeriv A p) +
              (∑ p ∈ toronCylinderStage x 2 3 (by decide), discreteExteriorDeriv A p)) -
              (0 + 0 + 0) := by
            rw [hc2, hc1, hc0]; abel
  · have hlt : (x μ).val + 1 < L μ := by have hv := (x μ).val_lt; omega
    have hlin_zero : linearToron1Form (fun ν => A (toronRootLink ν)) (x, μ) = 0 := by
      unfold linearToron1Form; simp [hwrap]
    rw [hlin_zero, sub_zero]
    simp only [hwrap, ↓reduceIte, zero_sub]
    rw [hsum_comb_split]
    rcases hfin4_cases μ with rfl | rfl | rfl | rfl
    · have htree0 : A (x0, 0) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [x0, x1, x2]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]
          exact hlt
        · rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · exact absurd hρ (lt_irrefl _)
          · dsimp only [x0]; rw [Function.update_self]; exact ZMod.val_zero
          · dsimp only [x0, x1]; rw [Function.update_of_ne (by decide), Function.update_self]
            exact ZMod.val_zero
          · dsimp only [x0, x1, x2]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self]
            exact ZMod.val_zero
      have hs3 := hstage3 (by decide)
      have hs2 := hstage2 (by decide)
      have hs1 := hstage1 (by decide)
      calc A (x, 0)
          = (A (x, 0) - A (x2, 0)) + (A (x2, 0) - A (x1, 0)) +
              (A (x1, 0) - A (x0, 0)) + A (x0, 0) := by abel
        _ = -((∑ p ∈ S3, discreteExteriorDeriv A p) +
              (∑ p ∈ S2, discreteExteriorDeriv A p) +
              (∑ p ∈ S1, discreteExteriorDeriv A p)) := by
            rw [hs3, hs2, hs1, htree0]; abel
    · have htree1 : A (x1, 1) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [x1, x2]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact hlt
        · dsimp only at hρ ⊢
          rcases hfin4_cases ρ with rfl | rfl | rfl | rfl
          · omega
          · omega
          · dsimp only [x1]; rw [Function.update_self]; exact ZMod.val_zero
          · dsimp only [x1, x2]; rw [Function.update_of_ne (by decide), Function.update_self]
            exact ZMod.val_zero
      have hs3 := hstage3 (by decide)
      have hs2 := hstage2 (by decide)
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      rw [hS1_emp]
      calc A (x, 1)
          = (A (x, 1) - A (x2, 1)) + (A (x2, 1) - A (x1, 1)) + A (x1, 1) := by abel
        _ = -((∑ p ∈ S3, discreteExteriorDeriv A p) +
              (∑ p ∈ S2, discreteExteriorDeriv A p) + 0) := by
            rw [hs3, hs2, htree1]; abel
    · have htree2 : A (x2, 2) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [x2]; rw [Function.update_of_ne (by decide)]; exact hlt
        · dsimp only at hρ ⊢
          have hρ3 : ρ = 3 := by omega
          subst hρ3; dsimp only [x2]; rw [Function.update_self]; exact ZMod.val_zero
      have hs3 := hstage3 (by decide)
      have hS2_emp : (∑ p ∈ S2, discreteExteriorDeriv A p) = 0 := by dsimp only [S2]; simp
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      rw [hS2_emp, hS1_emp]
      calc A (x, 2) = (A (x, 2) - A (x2, 2)) + A (x2, 2) := by abel
        _ = -((∑ p ∈ S3, discreteExteriorDeriv A p) + 0 + 0) := by
            rw [hs3, htree2]; abel
    · have htree3 : A (x, 3) = 0 := by
        apply htree; rw [isCombTreeLink_iff]
        refine ⟨hlt, fun ρ hρ => ?_⟩
        dsimp only at hρ
        omega
      have hS3_emp : (∑ p ∈ S3, discreteExteriorDeriv A p) = 0 := by dsimp only [S3]; simp
      have hS2_emp : (∑ p ∈ S2, discreteExteriorDeriv A p) = 0 := by dsimp only [S2]; simp
      have hS1_emp : (∑ p ∈ S1, discreteExteriorDeriv A p) = 0 := by dsimp only [S1]; simp
      rw [htree3, hS3_emp, hS2_emp, hS1_emp]
      simp

private theorem sqrt_frobNormSq_finsetSum_le {N : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (∑ i ∈ S, f i)) ≤
      ∑ i ∈ S, Real.sqrt (frobNormSq (f i)) := by
  induction S using Finset.induction_on with
  | empty => simp [frobNormSq]
  | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (sqrt_frobNormSq_add_le _ _) (by linarith)

private theorem frobNormSq_linear_toronModuliSheet_le {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (e : Link4D L) :
    frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
      ((toronModuliSheetPlaquettes e).card : ℝ) *
        ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p) := by
  classical
  rw [linear_combTree_exact_reconstruction A htree e]
  let Γ := toronModuliSheetPlaquettes e
  let g : Plaquette4D L → ℝ := fun p => Real.sqrt (frobNormSq (discreteExteriorDeriv A p))
  rcases toronCylinderPlaquettes_card_and_disjoint e with ⟨hdisj, _⟩
  have hsqrt_le :
      Real.sqrt
        (frobNormSq
          ((if (e.1 e.2).val + 1 = L e.2 then
              ∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p
            else 0) -
            ∑ p ∈ combSheetPlaquettes e, discreteExteriorDeriv A p)) ≤
        ∑ p ∈ Γ, g p := by
    by_cases hw : (e.1 e.2).val + 1 = L e.2
    · have hΓ : Γ = combSheetPlaquettes e ∪ toronCylinderPlaquettes e := by
        dsimp only [Γ]; rw [toronModuliSheetPlaquettes_eq]; simp [hw]
      simp only [hw, ↓reduceIte]
      have hsub_add :
          (∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p) -
            (∑ p ∈ combSheetPlaquettes e, discreteExteriorDeriv A p) =
          (∑ p ∈ combSheetPlaquettes e, (-discreteExteriorDeriv A p)) +
            (∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p) := by
        rw [Finset.sum_neg_distrib]; abel
      rw [hsub_add, hΓ, Finset.sum_union hdisj]
      calc Real.sqrt (frobNormSq
              ((∑ p ∈ combSheetPlaquettes e, (-discreteExteriorDeriv A p)) +
                (∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p)))
          ≤ Real.sqrt (frobNormSq (∑ p ∈ combSheetPlaquettes e, (-discreteExteriorDeriv A p))) +
              Real.sqrt (frobNormSq (∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p)) :=
            sqrt_frobNormSq_add_le _ _
        _ ≤ (∑ p ∈ combSheetPlaquettes e, Real.sqrt (frobNormSq (-discreteExteriorDeriv A p))) +
              (∑ p ∈ toronCylinderPlaquettes e, g p) :=
            add_le_add (sqrt_frobNormSq_finsetSum_le _ _) (sqrt_frobNormSq_finsetSum_le _ _)
        _ = (∑ p ∈ combSheetPlaquettes e, g p) + (∑ p ∈ toronCylinderPlaquettes e, g p) := by
            simp_rw [frobNormSq_neg]; rfl
    · have hΓ : Γ = combSheetPlaquettes e := by
        dsimp only [Γ]; rw [toronModuliSheetPlaquettes_eq]; simp [hw]
      simp only [hw, ↓reduceIte, zero_sub, frobNormSq_neg]
      rw [hΓ]
      exact sqrt_frobNormSq_finsetSum_le _ _
  have hsq_le :
      frobNormSq
        ((if (e.1 e.2).val + 1 = L e.2 then
            ∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p
          else 0) -
          ∑ p ∈ combSheetPlaquettes e, discreteExteriorDeriv A p) ≤
        (∑ p ∈ Γ, (1 : ℝ) * g p) ^ 2 := by
    have h1 : (∑ p ∈ Γ, (1 : ℝ) * g p) = ∑ p ∈ Γ, g p := by simp
    rw [h1, ← Real.sq_sqrt (frobNormSq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Γ (fun _ => (1 : ℝ)) g
  have hsum1 : (∑ _p ∈ Γ, (1 : ℝ) ^ 2) = (Γ.card : ℝ) := by simp
  have hsum_g : (∑ p ∈ Γ, g p ^ 2) = ∑ p ∈ Γ, frobNormSq (discreteExteriorDeriv A p) :=
    Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (frobNormSq_nonneg _)
  rw [hsum1, hsum_g] at hcs
  exact le_trans hsq_le hcs

/-- **Exact Discrete Maxwell Cohomology `H¹(𝕋⁴)` & Global Modulo-Toron Poincaré–Friedrichs
Quadratic Coercivity on 4D Periodic Tori**:
1. Compatibility with `combLinearFieldStrength`: for every `V : GaugeConfig N L` and `p`,
   `discreteExteriorDeriv (fun e => sunSkewProj (V e)) p = combLinearFieldStrength V p`.
2. Every harmonic toron 1-form `linearToron1Form τ` vanishes on all comb-tree links and is
   identically closed (`discreteExteriorDeriv (linearToron1Form τ) p = 0` for all `p`).
3. For every comb-tree-vanishing `M_N(ℂ)`-valued 1-form `A`
   (`∀ e, isCombTreeLink e = true → A e = 0`):
   - **Exact Cohomological Kernel (`ker d = H¹(𝕋⁴)`)**:
     `(∀ p : Plaquette4D L, discreteExteriorDeriv A p = 0) ↔
       A = linearToron1Form (fun μ => A (toronRootLink μ))`;
   - **Pointwise & Global 4D Torus Poincaré–Friedrichs Coercivity Modulo Torons**:
     `frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
       |toronModuliSheetPlaquettes e| ∑_{p ∈ toronModuliSheetPlaquettes e} ‖(dA)_p‖_F²`,
     and summing across `Link4D L` yields global quadratic coercivity modulo the 4 toron modes:
     `∑_{e : Link4D L} ‖A e - linearToron1Form (τ(A)) e‖_F² ≤
       ((4 ∏_α L_α) ((L_1 + L_2 + L_3) + (L_0 + L_1 + L_2)(L_0 + L_1 + L_2 + L_3)))
         ∑_{p : Plaquette4D L} ‖(dA)_p‖_F²`. -/
theorem discreteMaxwell_hodgeToron_cohomology_and_poincare
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    (∀ (V : GaugeConfig N L) (p : Plaquette4D L),
      discreteExteriorDeriv (fun e => sunSkewProj (V e)) p = combLinearFieldStrength V p) ∧
    (∀ (τ : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → linearToron1Form (L := L) τ e = 0) ∧
      (∀ p : Plaquette4D L, discreteExteriorDeriv (linearToron1Form (L := L) τ) p = 0)) ∧
    (∀ (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
        ((∀ p : Plaquette4D L, discreteExteriorDeriv A p = 0) ↔
          A = linearToron1Form (fun μ => A (toronRootLink μ))) ∧
        (∀ e : Link4D L,
          frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
            ((toronModuliSheetPlaquettes e).card : ℝ) *
              ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p)) ∧
        (∑ e : Link4D L,
            frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
          (((4 * ∏ α : Fin 4, L α) *
            ((L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)) : ℕ) : ℝ) *
            ∑ p : Plaquette4D L, frobNormSq (discreteExteriorDeriv A p))) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro τ
    refine ⟨fun e he => ?_, fun p => discreteExteriorDeriv_linearToron1Form τ p⟩
    have hlt := ((isCombTreeLink_iff e).mp he).1
    unfold linearToron1Form
    have hne : (e.1 e.2).val + 1 ≠ L e.2 := ne_of_lt hlt
    simp [hne]
  · intro A htree
    have hpt_le : ∀ e : Link4D L,
        frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
          ((toronModuliSheetPlaquettes e).card : ℝ) *
            ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p) :=
      fun e => frobNormSq_linear_toronModuliSheet_le A htree e
    refine ⟨?_, hpt_le, ?_⟩
    · constructor
      · intro hd0
        funext e
        rw [← sub_eq_zero]
        rw [linear_combTree_exact_reconstruction A htree e]
        have hs1 : (∑ p ∈ combSheetPlaquettes e, discreteExteriorDeriv A p) = 0 :=
          Finset.sum_eq_zero fun p _ => hd0 p
        have hs2 : (∑ p ∈ toronCylinderPlaquettes e, discreteExteriorDeriv A p) = 0 :=
          Finset.sum_eq_zero fun p _ => hd0 p
        rw [hs1, hs2]
        split_ifs <;> simp
      · intro hA p
        rw [hA]
        exact discreteExteriorDeriv_linearToron1Form _ p
    · let Smax : ℕ := (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)
      have hcard_le_Smax : ∀ e : Link4D L, (toronModuliSheetPlaquettes e).card ≤ Smax := by
        intro e
        have hb := (frobNormSq_combGaugeFix_sub_toronProjection_le (fun _ : Link4D L => (1 : SUN N)) e).1
        have hx0 : (e.1 0).val ≤ L 0 := le_of_lt (e.1 0).val_lt
        have hx1 : (e.1 1).val ≤ L 1 := le_of_lt (e.1 1).val_lt
        have hx2 : (e.1 2).val ≤ L 2 := le_of_lt (e.1 2).val_lt
        have hx3 : (e.1 3).val ≤ L 3 := le_of_lt (e.1 3).val_lt
        have hLe : L e.2 ≤ L 0 + L 1 + L 2 + L 3 := by
          have hcases : ∀ ξ : Fin 4, ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := fun ξ => by
            fin_cases ξ <;> simp
          rcases hcases e.2 with h | h | h | h <;> rw [h] <;> omega
        dsimp only [Smax]
        split_ifs at hb
        · calc (toronModuliSheetPlaquettes e).card
              ≤ ((e.1 1).val + (e.1 2).val + (e.1 3).val) +
                  ((e.1 0).val + (e.1 1).val + (e.1 2).val) * L e.2 := hb
            _ ≤ (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3) :=
                Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hLe)
        · omega
      have hpt_univ : ∀ e : Link4D L,
          frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
            (Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq (discreteExteriorDeriv A p) := by
        intro e
        calc frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e)
            ≤ ((toronModuliSheetPlaquettes e).card : ℝ) *
                ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p) :=
              hpt_le e
          _ ≤ (Smax : ℝ) *
                ∑ p : Plaquette4D L, frobNormSq (discreteExteriorDeriv A p) := by
              refine mul_le_mul (by exact_mod_cast hcard_le_Smax e) ?_
                (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (Nat.cast_nonneg _)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => frobNormSq_nonneg _
      have hlink_card : Fintype.card (Link4D L) = 4 * ∏ α : Fin 4, L α := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin]
        ring
      calc (∑ e : Link4D L,
              frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e))
          ≤ ∑ _e : Link4D L,
              ((Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq (discreteExteriorDeriv A p)) :=
            Finset.sum_le_sum fun e _ => hpt_univ e
        _ = (((4 * ∏ α : Fin 4, L α) * Smax : ℕ) : ℝ) *
              ∑ p : Plaquette4D L, frobNormSq (discreteExteriorDeriv A p) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlink_card]
            push_cast; ring

private theorem combSheetPlaquettes_time_eq {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    p.1.1 0 = e.1 0 := by
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨k, _, rfl⟩
        dsimp only
        rw [Function.update_of_ne (by decide)]
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
        dsimp only
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
      dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
    · exact (Finset.notMem_empty p hp1).elim

private theorem combSheetPlaquettes_subset_box {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} {e : Link4D L} (he : isInteriorBoxLink R e)
    {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    isInteriorBoxPlaquette R p := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hcoord, hμ_lt⟩
  dsimp only at hcoord hμ_lt
  have hfin4_cases : ∀ ξ : Fin 4, ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := by
    intro ξ; fin_cases ξ <;> simp
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨k, hk, rfl⟩
        have hk_lt_x3 : k < (x 3).val := Finset.mem_range.mp hk
        have hk_lt_L3 : k < L 3 := lt_trans hk_lt_x3 (x 3).val_lt
        have hk_lt_R3 : k < R 3 := lt_of_lt_of_le hk_lt_x3 (hcoord 3)
        refine ⟨fun α => ?_, ?_, ?_⟩
        · dsimp only
          by_cases hα : α = 3
          · subst hα; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L3]; omega
          · rw [Function.update_of_ne hα]; exact hcoord α
        · dsimp only; rw [Function.update_of_ne (ne_of_lt h3)]; exact hμ_lt
        · dsimp only; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L3]; exact hk_lt_R3
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨k, hk, rfl⟩
        have hk_lt_x2 : k < (x 2).val := Finset.mem_range.mp hk
        have hk_lt_L2 : k < L 2 := lt_trans hk_lt_x2 (x 2).val_lt
        have hk_lt_R2 : k < R 2 := lt_of_lt_of_le hk_lt_x2 (hcoord 2)
        refine ⟨fun α => ?_, ?_, ?_⟩
        · dsimp only [x2]
          by_cases hα2 : α = 2
          · subst hα2; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L2]; omega
          · rw [Function.update_of_ne hα2]
            by_cases hα3 : α = 3
            · subst hα3; rw [Function.update_self, ZMod.val_zero]; omega
            · rw [Function.update_of_ne hα3]; exact hcoord α
        · dsimp only [x2]
          have hμ3 : μ ≠ 3 := ne_of_lt (lt_trans h2 (by decide))
          rw [Function.update_of_ne (ne_of_lt h2), Function.update_of_ne hμ3]; exact hμ_lt
        · dsimp only; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L2]; exact hk_lt_R2
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨k, hk, rfl⟩
      have hk_lt_x1 : k < (x 1).val := Finset.mem_range.mp hk
      have hk_lt_L1 : k < L 1 := lt_trans hk_lt_x1 (x 1).val_lt
      have hk_lt_R1 : k < R 1 := lt_of_lt_of_le hk_lt_x1 (hcoord 1)
      have hμ0 : μ = 0 := by omega
      subst hμ0
      refine ⟨fun α => ?_, ?_, ?_⟩
      · dsimp only [x1, x2]
        rcases hfin4_cases α with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hcoord 0
        · rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L1]; omega
        · rw [Function.update_of_ne (by decide), Function.update_self, ZMod.val_zero]; omega
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self, ZMod.val_zero]; omega
      · dsimp only [x1, x2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hμ_lt
      · dsimp only; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L1]; exact hk_lt_R1
    · exact (Finset.notMem_empty p hp1).elim

private theorem plaquetteBoundaryLinks_mem_box {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} (hRL : ∀ α : Fin 4, R α < L α)
    {p : Plaquette4D L} (hp : isInteriorBoxPlaquette R p) (k : Fin 4) :
    isInteriorBoxLink R (plaquetteBoundaryLinks p k) := by
  rcases p with ⟨⟨y, μ, ν⟩, hμν⟩
  rcases hp with ⟨hcoord, hμ_lt, hν_lt⟩
  dsimp only at hμν hcoord hμ_lt hν_lt
  have hne : μ ≠ ν := ne_of_lt hμν
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact ⟨hcoord, hμ_lt⟩
  · refine ⟨fun α => ?_, ?_⟩
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      by_cases hα : α = μ
      · subst α
        rw [Function.update_self, zmod_val_add_one_lt_local (lt_of_le_of_lt hμ_lt (hRL μ))]
        omega
      · rw [Function.update_of_ne hα]; exact hcoord α
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      rw [Function.update_of_ne hne.symm]; exact hν_lt
  · refine ⟨fun α => ?_, ?_⟩
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      by_cases hα : α = ν
      · subst α
        rw [Function.update_self, zmod_val_add_one_lt_local (lt_of_le_of_lt hν_lt (hRL ν))]
        omega
      · rw [Function.update_of_ne hα]; exact hcoord α
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      rw [Function.update_of_ne hne]; exact hμ_lt
  · exact ⟨hcoord, hν_lt⟩

private theorem frobNormSq_add_le_two_mul_add {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (X + Y) ≤ 2 * frobNormSq X + 2 * frobNormSq Y := by
  have hsqrt := sqrt_frobNormSq_add_le X Y
  have hsq : frobNormSq (X + Y) ≤
      (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 := by
    rw [← Real.sq_sqrt (frobNormSq_nonneg (X + Y))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have h2ab : (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 ≤
      2 * (Real.sqrt (frobNormSq X)) ^ 2 + 2 * (Real.sqrt (frobNormSq Y)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (frobNormSq X) - Real.sqrt (frobNormSq Y))]
  rw [Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)] at h2ab
  exact le_trans hsq h2ab

private theorem balaban_box_algebra_s2 (S_links S_act C_sp Nr ε : ℝ)
    (hS_nn : 0 ≤ S_links)
    (hCε : 768 * C_sp * ε ≤ 1)
    (h1 : (3 / 4 : ℝ) * S_links ≤ C_sp * (4 * Nr * S_act + 32 * ε * (6 * S_links))) :
    S_links ≤ 8 * Nr * C_sp * S_act := by
  have h2 : (3 / 4 : ℝ) * S_links ≤ 4 * Nr * C_sp * S_act + (192 * C_sp * ε) * S_links := by
    have hr : C_sp * (4 * Nr * S_act + 32 * ε * (6 * S_links)) =
        4 * Nr * C_sp * S_act + (192 * C_sp * ε) * S_links := by ring
    linarith
  have h3 : (192 * C_sp * ε) * S_links ≤ (1 / 4 : ℝ) * S_links :=
    mul_le_mul_of_nonneg_right (by linarith) hS_nn
  linarith

/-- **Time-Horizon-Independent (`R_0`-Free) 4D Box Strict Maxwell Poincaré Inequality &
Constructive Balaban Small-Field Non-Abelian Wilson Action Coercivity**:
On any proper 4D spacetime box `R : Fin 4 → ℕ` (`∀ α, R α < L α`, `∀ α, 2 ≤ L α`), let
`C_sp := ((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℝ)` (strictly independent of
Euclidean time extent `R 0` and ambient 4D torus dimensions `L`):
1. **Strict Time-Uniform Linear Maxwell Coercivity on `Λ_R`**: for every comb-tree-vanishing
   `M_N(ℂ)`-valued 1-form `A` (`∀ e, isCombTreeLink e = true → A e = 0`),
   `∑_{e : isInteriorBoxLink R e} ‖A e‖_F² ≤ C_sp ∑_{p : isInteriorBoxPlaquette R p} ‖(dA)_p‖_F²`,
   and `(∀ p, isInteriorBoxPlaquette R p → discreteExteriorDeriv A p = 0) →
     ∀ e, isInteriorBoxLink R e → A e = 0`.
2. **Balaban Small-Field Non-Abelian Wilson Action Coercivity on `Λ_R`**: for every `1 ≤ N`,
   `U : GaugeConfig N L`, and `0 ≤ ε ≤ 1` satisfying `768 * C_sp * ε ≤ 1`, whenever
   `∀ e, isInteriorBoxLink R e → frobNormSq ((combGaugeFix U e).1 - 1) ≤ ε`,
   `∑_{e : isInteriorBoxLink R e} ‖combGaugeFix U e - I_N‖_F² ≤
     8 N C_sp ∑_{p : isInteriorBoxPlaquette R p} (1 - Re Tr(U_p) / N)`.
3. **Exponential Dominance of the Balaban Coercive Small-Field Regime under `μ_β`**: on any even
   4D periodic torus (`2 ≤ N`, `L α = 2 * M α`, `2 ≤ M α`, `1 ≤ β`, `∀ i : Fin 3, ln β ≤ L i.succ`)
   with `1 ≤ R 1 + R 2 + R 3`, the `μ_β`-probability that Balaban's strict non-Abelian quadratic
   coercivity bound fails on `Λ_R` is bounded by
   `≤ 4 (∏_α (R_α + 1)) exp((stage1CancelRate N / 6) R_sp - β / (9216 N R_sp C_sp))`. -/
theorem combGauge_box_timeUniform_maxwell_and_balaban_coercivity
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (R : Fin 4 → ℕ) [DecidablePred (isInteriorBoxLink (L := L) R)]
    [DecidablePred (isInteriorBoxPlaquette (L := L) R)]
    (hRL : ∀ α : Fin 4, R α < L α) :
    let boxLinks : Finset (Link4D L) := Finset.univ.filter (isInteriorBoxLink R)
    let boxPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isInteriorBoxPlaquette R)
    let C_sp : ℝ := (((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ)
    (∀ (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
        (∑ e ∈ boxLinks, frobNormSq (A e) ≤
          C_sp * ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p)) ∧
        ((∀ p ∈ boxPlaqs, discreteExteriorDeriv A p = 0) →
          ∀ e ∈ boxLinks, A e = 0)) ∧
    (1 ≤ N → ∀ (U : GaugeConfig N L) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 768 * C_sp * ε ≤ 1 →
      (∀ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) ≤ ε) →
        (∑ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1)) ≤
          8 * (N : ℝ) * C_sp *
            ∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ∧
    (2 ≤ N → 1 ≤ R 1 + R 2 + R 3 →
      ∀ {M : Fin 4 → ℕ}, (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 1 ≤ β → (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        wilsonProb N L β
            { U : GaugeConfig N L |
              8 * (N : ℝ) * C_sp *
                  (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
                ∑ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) } ≤
          4 * (∏ α : Fin 4, ((R α + 1 : ℕ) : ℝ)) *
            Real.exp ((stage1CancelRate N / 6) * ((R 1 + R 2 + R 3 : ℕ) : ℝ) -
              β / (9216 * (N : ℝ) * ((R 1 + R 2 + R 3 : ℕ) : ℝ) * C_sp))) := by
  intro boxLinks boxPlaqs C_sp
  have hmaxwell :
      ∀ (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
        (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
          (∑ e ∈ boxLinks, frobNormSq (A e) ≤
            C_sp * ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p)) ∧
          ((∀ p ∈ boxPlaqs, discreteExteriorDeriv A p = 0) →
            ∀ e ∈ boxLinks, A e = 0) := by
    classical
    intro A htree
    have hpt_box : ∀ e ∈ boxLinks,
        frobNormSq (A e) ≤
          ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
            ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p) := by
      intro e he
      have he_box : isInteriorBoxLink R e := (Finset.mem_filter.mp he).2
      have hnw : (e.1 e.2).val + 1 ≠ L e.2 := by
        have h1 : (e.1 e.2).val < R e.2 := he_box.2
        have h2 : R e.2 < L e.2 := hRL e.2
        omega
      have hlin0 : linearToron1Form (fun μ => A (toronRootLink μ)) e = 0 := by
        unfold linearToron1Form; simp [hnw]
      have hbase := frobNormSq_linear_toronModuliSheet_le A htree e
      rw [hlin0, sub_zero] at hbase
      have hsheet : toronModuliSheetPlaquettes e = combSheetPlaquettes e := by
        rw [toronModuliSheetPlaquettes_eq]; simp [hnw]
      rw [hsheet] at hbase
      have hcard_le : (combSheetPlaquettes e).card ≤ R 1 + R 2 + R 3 := by
        have hc := combSheetPlaquettes_card_le_s1 e
        have h1 := he_box.1 1; have h2 := he_box.1 2; have h3 := he_box.1 3
        omega
      exact le_trans hbase
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
          (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _))
    have hfib_le : ∀ p ∈ boxPlaqs,
        ((boxLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) ≤
          (((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) := by
      intro p _
      let fib := boxLinks.filter (fun e => p ∈ combSheetPlaquettes e)
      let grid : Finset (ℕ × ℕ × ℕ) :=
        (Finset.range (R 1 + 1)) ×ˢ ((Finset.range (R 2 + 1)) ×ˢ (Finset.range (R 3 + 1)))
      let φ : Link4D L → ℕ × ℕ × ℕ := fun e => ((e.1 1).val, (e.1 2).val, (e.1 3).val)
      have hmaps : ∀ e ∈ fib, φ e ∈ grid := by
        intro e he
        have he_box : isInteriorBoxLink R e :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        simp only [grid, φ, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (he_box.1 1), Nat.lt_succ_of_le (he_box.1 2),
          Nat.lt_succ_of_le (he_box.1 3)⟩
      have hinj : Set.InjOn φ ↑fib := by
        intro e₁ he₁ e₂ he₂ hφ
        rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        have hdir₁ := combSheetPlaquettes_first_dir e₁ he₁.2
        have hdir₂ := combSheetPlaquettes_first_dir e₂ he₂.2
        have ht₁ := combSheetPlaquettes_time_eq e₁ he₁.2
        have ht₂ := combSheetPlaquettes_time_eq e₂ he₂.2
        have hv1 : (e₁.1 1).val = (e₂.1 1).val := congrArg Prod.fst hφ
        have hv2 : (e₁.1 2).val = (e₂.1 2).val := congrArg (Prod.fst ∘ Prod.snd) hφ
        have hv3 : (e₁.1 3).val = (e₂.1 3).val := congrArg (Prod.snd ∘ Prod.snd) hφ
        refine Prod.ext ?_ (hdir₁.symm.trans hdir₂)
        ext α
        have hcases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ht₁.symm.trans ht₂
        · exact ZMod.val_injective _ hv1
        · exact ZMod.val_injective _ hv2
        · exact ZMod.val_injective _ hv3
      have hcard_nat : fib.card ≤ (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
        have hsub : fib.image φ ⊆ grid := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
          exact hmaps e he
        calc fib.card = (fib.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ grid.card := Finset.card_le_card hsub
          _ = (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
              simp only [grid, Finset.card_product, Finset.card_range]; ring
      exact_mod_cast hcard_nat
    have hdouble_sum :
        (∑ e ∈ boxLinks, ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p)) ≤
          (((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) *
            ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p) := by
      have hsub_all : ∀ e ∈ boxLinks, combSheetPlaquettes e ⊆ boxPlaqs := by
        intro e he p hp
        have he_box : isInteriorBoxLink R e := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, combSheetPlaquettes_subset_box he_box hp⟩
      have hswap :
          (∑ e ∈ boxLinks, ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p)) =
            ∑ p ∈ boxPlaqs,
              ((boxLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) *
                frobNormSq (discreteExteriorDeriv A p) := by
        calc (∑ e ∈ boxLinks, ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p))
            = ∑ e ∈ boxLinks, ∑ p ∈ boxPlaqs,
                (if p ∈ combSheetPlaquettes e then frobNormSq (discreteExteriorDeriv A p) else 0) := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub_all e he)]
          _ = ∑ p ∈ boxPlaqs, ∑ e ∈ boxLinks,
                (if p ∈ combSheetPlaquettes e then frobNormSq (discreteExteriorDeriv A p) else 0) :=
              Finset.sum_comm
          _ = ∑ p ∈ boxPlaqs,
                ((boxLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) *
                  frobNormSq (discreteExteriorDeriv A p) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right (hfib_le p hp) (frobNormSq_nonneg _)
    have hpoincare :
        (∑ e ∈ boxLinks, frobNormSq (A e)) ≤
          C_sp * ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p) := by
      calc (∑ e ∈ boxLinks, frobNormSq (A e))
          ≤ ∑ e ∈ boxLinks,
              (((R 1 + R 2 + R 3 : ℕ) : ℝ) *
                ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p)) :=
            Finset.sum_le_sum hpt_box
        _ = ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
              ∑ e ∈ boxLinks, ∑ p ∈ combSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p) := by
            rw [← Finset.mul_sum]
        _ ≤ ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
              ((((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) *
                ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p)) :=
            mul_le_mul_of_nonneg_left hdouble_sum (Nat.cast_nonneg _)
        _ = C_sp * ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p) := by
            dsimp only [C_sp]; push_cast; ring
    refine ⟨hpoincare, fun hd0 e he => ?_⟩
    have hs0 : (∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hd0 p hp]; unfold frobNormSq; simp
    have he_le : frobNormSq (A e) ≤ ∑ e' ∈ boxLinks, frobNormSq (A e') :=
      Finset.single_le_sum (f := fun e' => frobNormSq (A e'))
        (fun e' _ => frobNormSq_nonneg (A e')) he
    have htot := hpoincare
    rw [hs0, mul_zero] at htot
    have hA0 : frobNormSq (A e - 0) = 0 := by
      rw [sub_zero]; exact le_antisymm (le_trans he_le htot) (frobNormSq_nonneg _)
    exact (frobNormSq_eq_zero_iff_eq_s1 (A e) 0).mp hA0
  have hbalaban :
      1 ≤ N → ∀ (U : GaugeConfig N L) {ε : ℝ},
        0 ≤ ε → ε ≤ 1 → 768 * C_sp * ε ≤ 1 →
        (∀ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) ≤ ε) →
          (∑ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1)) ≤
            8 * (N : ℝ) * C_sp *
              ∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
    classical
    intro hN1 U ε hε0 hε1 hCε hsmall
    rcases unitary_skewHermitian_pythagoras_and_plaquette_linearization with ⟨hpyth, hAtree, hplin⟩
    have hAtree_U : ∀ e : Link4D L, isCombTreeLink e = true → sunSkewProj (combGaugeFix U e) = 0 :=
      fun e he => hAtree U e he
    have hplaq_U : ∀ p : Plaquette4D L,
        frobNormSq ((plaquetteHolonomy (combGaugeFix U) p).1 - 1) =
          frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      (combGaugeFix_properties U).2.2.1
    set V : GaugeConfig N L := combGaugeFix U
    clear_value V
    let A : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e => sunSkewProj (V e)
    have hA_comb : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0 := hAtree_U
    have hlink_lb : ∀ e ∈ boxLinks,
        (3 / 4 : ℝ) * frobNormSq ((V e).1 - 1) ≤ frobNormSq (A e) := by
      intro e he
      rcases hpyth (V e) with ⟨_, hdecomp, hrem⟩
      have hfe_le1 : frobNormSq ((V e).1 - 1) ≤ 1 := le_trans (hsmall e he) hε1
      have hsq_le : (frobNormSq ((V e).1 - 1)) ^ 2 ≤ frobNormSq ((V e).1 - 1) := by
        nlinarith [frobNormSq_nonneg ((V e).1 - 1)]
      dsimp only [A]
      linarith
    have hplaq_ub : ∀ p ∈ boxPlaqs,
        frobNormSq (discreteExteriorDeriv A p) ≤
          4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
            32 * ε * ∑ k : Fin 4, frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1) := by
      intro p hp
      have hp_box : isInteriorBoxPlaquette R p := (Finset.mem_filter.mp hp).2
      have hd_eq : discreteExteriorDeriv A p = combLinearFieldStrength V p := rfl
      have hsplit : combLinearFieldStrength V p =
          ((plaquetteHolonomy V p).1 - 1) +
            (-(((plaquetteHolonomy V p).1 - 1) - combLinearFieldStrength V p)) := by abel
      rw [hd_eq, hsplit]
      have h2 := frobNormSq_add_le_two_mul_add ((plaquetteHolonomy V p).1 - 1)
        (-(((plaquetteHolonomy V p).1 - 1) - combLinearFieldStrength V p))
      rw [frobNormSq_neg, hplaq_U p] at h2
      have hdef := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
      have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      have hfrob_def : frobNormSq ((plaquetteHolonomy U p).1 - 1) =
          2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        linarith [(div_eq_iff h2N).mp hdef.symm]
      have hrem_p := hplin V p
      have hsum_eps :
          (∑ k : Fin 4, (frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1)) ^ 2) ≤
            ε * ∑ k : Fin 4, frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hmem_k : plaquetteBoundaryLinks p k ∈ boxLinks :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, plaquetteBoundaryLinks_mem_box hRL hp_box k⟩
        have hk_le := hsmall _ hmem_k
        nlinarith [frobNormSq_nonneg ((V (plaquetteBoundaryLinks p k)).1 - 1)]
      linarith
    have hinc_sum :
        (∑ p ∈ boxPlaqs, ∑ k : Fin 4, frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1)) ≤
          6 * ∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1) := by
      let f : Link4D L → ℝ := fun e => frobNormSq ((V e).1 - 1)
      have hf_nn : ∀ e : Link4D L, 0 ≤ f e := fun _ => frobNormSq_nonneg _
      have hbnd_eq : ∀ p : Plaquette4D L,
          (∑ k : Fin 4, f (plaquetteBoundaryLinks p k)) = ∑ e ∈ boundaryFinset p, f e := by
        intro p
        unfold boundaryFinset
        rw [Finset.sum_image (fun i _ j _ hij => plaquetteBoundaryLinks_injective hL2 p hij)]
      have hbnd_sub : ∀ p ∈ boxPlaqs, boundaryFinset p ⊆ boxLinks := by
        intro p hp e he
        have hp_box : isInteriorBoxPlaquette R p := (Finset.mem_filter.mp hp).2
        unfold boundaryFinset at he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, plaquetteBoundaryLinks_mem_box hRL hp_box k⟩
      calc (∑ p ∈ boxPlaqs, ∑ k : Fin 4, f (plaquetteBoundaryLinks p k))
          = ∑ p ∈ boxPlaqs, ∑ e ∈ boundaryFinset p, f e :=
            Finset.sum_congr rfl fun p _ => hbnd_eq p
        _ = ∑ p ∈ boxPlaqs, ∑ e ∈ boxLinks, (if e ∈ boundaryFinset p then f e else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hbnd_sub p hp)]
        _ = ∑ e ∈ boxLinks, ∑ p ∈ boxPlaqs, (if e ∈ boundaryFinset p then f e else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ boxLinks, ((boxPlaqs.filter (fun p => e ∈ boundaryFinset p)).card : ℝ) * f e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ boxLinks, (6 : ℝ) * f e := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (hf_nn e)
            have hsub_inc : boxPlaqs.filter (fun p => e ∈ boundaryFinset p) ⊆ incidentPlaquettes e := by
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.2⟩
            have hc6 : (boxPlaqs.filter (fun p => e ∈ boundaryFinset p)).card ≤ 6 :=
              le_trans (Finset.card_le_card hsub_inc) (card_incidentPlaquettes_le_six e)
            exact_mod_cast hc6
        _ = 6 * ∑ e ∈ boxLinks, f e := by rw [← Finset.mul_sum]
    have hS_links_nn : 0 ≤ ∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1) :=
      Finset.sum_nonneg fun e _ => frobNormSq_nonneg ((V e).1 - 1)
    have hC_sp_nn : 0 ≤ C_sp := Nat.cast_nonneg _
    have h1 : (3 / 4 : ℝ) * (∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1)) ≤
        ∑ e ∈ boxLinks, frobNormSq (A e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hlink_lb
    have h2 : (∑ e ∈ boxLinks, frobNormSq (A e)) ≤
        C_sp * ∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p) :=
      (hmaxwell A hA_comb).1
    have h3 : (∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p)) ≤
        4 * (N : ℝ) * (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
          32 * ε * (6 * ∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1)) := by
      calc (∑ p ∈ boxPlaqs, frobNormSq (discreteExteriorDeriv A p))
          ≤ ∑ p ∈ boxPlaqs,
              (4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
                32 * ε * ∑ k : Fin 4, frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1)) :=
            Finset.sum_le_sum hplaq_ub
        _ = 4 * (N : ℝ) * (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * ∑ p ∈ boxPlaqs, ∑ k : Fin 4,
                frobNormSq ((V (plaquetteBoundaryLinks p k)).1 - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * (N : ℝ) * (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * (6 * ∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hinc_sum (mul_nonneg (by norm_num) hε0))
              (4 * (N : ℝ) * (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))))
    exact balaban_box_algebra_s2
      (∑ e ∈ boxLinks, frobNormSq ((V e).1 - 1))
      (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
      C_sp (N : ℝ) ε hS_links_nn hCε
      (le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 hC_sp_nn)))
  refine ⟨hmaxwell, hbalaban, ?_⟩
  intro hN2 hRsp M heven hM2 β hβ hlogLs
  have hN1 : 1 ≤ N := by omega
  have hC_sp_ge1 : (1 : ℝ) ≤ C_sp := by
    have hnat : 1 ≤ (R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hRsp
        (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _))
    dsimp only [C_sp]
    exact_mod_cast hnat
  let εR : ℝ := 1 / (768 * C_sp)
  have hεR_pos : 0 < εR := by dsimp only [εR]; positivity
  have hεR_le1 : εR ≤ 1 := by
    dsimp only [εR]
    rw [div_le_one (by linarith)]
    linarith
  have h768 : 768 * C_sp * εR ≤ 1 := by
    dsimp only [εR]
    field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hC_sp_ge1)]
    exact le_refl 1
  let E_fail : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L |
      8 * (N : ℝ) * C_sp *
          (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
        ∑ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) }
  let E_large : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L |
      ∃ e : Link4D L, isInteriorBoxLink R e ∧
        εR ≤ frobNormSq ((combGaugeFix U e).1 - 1) }
  have hsub_event : E_fail ⊆ E_large := by
    intro U hU
    by_contra hnot
    have hsmall_U : ∀ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) ≤ εR := by
      intro e he
      have he_box : isInteriorBoxLink R e := (Finset.mem_filter.mp he).2
      by_contra hgt
      exact hnot ⟨e, he_box, le_of_lt (not_le.mp hgt)⟩
    have hcoerc := hbalaban hN1 U (le_of_lt hεR_pos) hεR_le1 h768 hsmall_U
    have hU' :
        8 * (N : ℝ) * C_sp *
            (∑ p ∈ boxPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
          ∑ e ∈ boxLinks, frobNormSq ((combGaugeFix U e).1 - 1) := hU
    linarith
  have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprob_mono : wilsonProb N L β E_fail ≤ wilsonProb N L β E_large := by
    unfold wilsonProb
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact setIntegral_mono_set hint_bw.integrableOn
      (Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
      (Eventually.of_forall hsub_event)
  have hconc := (combGaugeFix_weakCoupling_smallField_box_concentration hN2 heven hM2 hβ hlogLs).2
    R hRL hRsp hεR_pos
  refine le_trans hprob_mono (le_trans hconc ?_)
  apply le_of_eq
  congr 2
  congr 1
  dsimp only [εR]
  have hCne : C_sp ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC_sp_ge1)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRne : ((R 1 + R 2 + R 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hCne, hNne, hRne]
  ring


/-! ## Section 3: Exact Newton–Schulz Unitary Polar RG Block-Link Projection & Gauge-Invariant
Unitary RG-Blocked Plaquette Stability -/

/-- Exact Newton–Schulz unitary polar projection `U_polar(M) : M_N(ℂ) → M_N(ℂ)` defined by the
limit of the quadratically convergent cubic iteration `Y_{k+1} = Y_k + (1/2) Y_k (I_N - Y_k† Y_k)`
(`Y_0 = M`) whenever `‖I_N - M† M‖_F² < 1` (and `0` outside the polar convergence ball). -/
noncomputable def rgPolarUnitaryProj {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if frobNormSq (1 - star M * M) < 1 then
    limUnder atTop (fun k : ℕ =>
      Nat.rec M (fun _ Y => Y + ((1 / 2 : ℝ) : ℂ) • (Y * (1 - star Y * Y))) k)
  else 0

/-- Unitary polar RG-blocked plaquette holonomy formed around `p = ⟨(x, μ, ν), hμν⟩` from the
polar-projected 7-path 4D stapled RG block links
`U_1(e) = rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))`. -/
noncomputable def rgPolarBlockedPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  let U1 : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e =>
    rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
  U1 (x, μ) * U1 (shiftSite x μ, ν) * star (U1 (shiftSite x ν, μ)) * star (U1 (x, ν))

private noncomputable def newtonSchulzStep {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Y + ((1 / 2 : ℝ) : ℂ) • (Y * (1 - star Y * Y))

private noncomputable def newtonSchulzIter {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Nat.rec M (fun _ Y => Y + ((1 / 2 : ℝ) : ℂ) • (Y * (1 - star Y * Y))) k

private theorem rgPolarUnitaryProj_eq_ite {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) :
    rgPolarUnitaryProj M =
      if frobNormSq (1 - star M * M) < 1 then limUnder atTop (newtonSchulzIter M) else 0 :=
  rfl

private theorem newtonSchulzIter_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    newtonSchulzIter M 0 = M :=
  rfl

private theorem newtonSchulzIter_succ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    newtonSchulzIter M (k + 1) = newtonSchulzStep (newtonSchulzIter M k) :=
  rfl

private theorem frobNormSq_star_s3 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (star A) = frobNormSq A := by
  unfold frobNormSq
  have h1 : ∀ i j : Fin N, ‖(star A) i j‖ ^ 2 = ‖A j i‖ ^ 2 := fun i j => by
    rw [Matrix.star_apply, norm_star]
  simp_rw [h1]
  exact Finset.sum_comm

private theorem frobNormSq_sub_comm_s3 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq (B - A) := by
  rw [← neg_sub B A, frobNormSq_neg]

private theorem frobNormSq_smul_real_s3 {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((c : ℂ) • A) = (c ^ 2) * frobNormSq A := by
  unfold frobNormSq
  have h1 : ∀ i j : Fin N, ‖((c : ℂ) • A) i j‖ ^ 2 = (c ^ 2) * ‖A i j‖ ^ 2 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp_rw [h1, ← Finset.mul_sum]

private theorem sqrt_frobNormSq_smul_nonneg_s3 {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq ((c : ℂ) • A)) = c * Real.sqrt (frobNormSq A) := by
  rw [frobNormSq_smul_real_s3, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem sqrt_frobNormSq_mul_le_s3 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A * B)) ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le A B)

private theorem entry_norm_le_sqrt_frobNormSq_s3 {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ Real.sqrt (frobNormSq A) := by
  rw [← Real.sqrt_sq (norm_nonneg (A i j))]
  refine Real.sqrt_le_sqrt ?_
  unfold frobNormSq
  exact le_trans
    (Finset.single_le_sum (fun b _ => sq_nonneg ‖A i b‖) (Finset.mem_univ j))
    (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A a b‖) (Finset.mem_univ i))

private theorem star_ofReal_smul_matrix_s3 {N : ℕ} (c : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    star ((c : ℂ) • A) = (c : ℂ) • star A := by
  ext i j
  simp [Matrix.star_apply, Matrix.smul_apply]

private theorem frobNormSq_eq_trace_star_mul_re_s3 {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = (star A * A).trace.re := by
  have hcz : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  unfold frobNormSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, hcz]
  exact Finset.sum_comm

private theorem newtonSchulzStep_defect_identity {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    let R := 1 - star Y * Y
    1 - star (newtonSchulzStep Y) * newtonSchulzStep Y =
      ((3 / 4 : ℝ) : ℂ) • (R * R) + ((1 / 4 : ℝ) : ℂ) • (R * R * R) := by
  intro R
  have hR_star : star R = R := by
    dsimp only [R]
    rw [star_sub, star_one, star_mul, star_star]
  have hYY : star Y * Y = 1 - R := by
    dsimp only [R]; abel
  have hprod1 : star Y * (Y * R) = R - R * R := by
    rw [← Matrix.mul_assoc, hYY, Matrix.sub_mul, Matrix.one_mul]
  have hprod2 : (R * star Y) * Y = R - R * R := by
    rw [Matrix.mul_assoc, hYY, Matrix.mul_sub, Matrix.mul_one]
  have hprod3 : (R * star Y) * (Y * R) = R * R - R * R * R := by
    calc (R * star Y) * (Y * R)
        = R * (star Y * (Y * R)) := Matrix.mul_assoc _ _ _
      _ = R * (R - R * R) := by rw [hprod1]
      _ = R * R - R * R * R := by rw [Matrix.mul_sub, ← Matrix.mul_assoc]
  have hstarY' :
      star (Y + ((1 / 2 : ℝ) : ℂ) • (Y * R)) =
        star Y + ((1 / 2 : ℝ) : ℂ) • (R * star Y) := by
    rw [star_add, star_ofReal_smul_matrix_s3, star_mul, hR_star]
  change 1 - star (Y + ((1 / 2 : ℝ) : ℂ) • (Y * R)) *
    (Y + ((1 / 2 : ℝ) : ℂ) • (Y * R)) = _
  rw [hstarY', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hYY, hprod1, hprod2, hprod3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem newtonSchulzStep_defect_sqrt_le {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℂ)
    (hR1 : Real.sqrt (frobNormSq (1 - star Y * Y)) ≤ 1) :
    Real.sqrt (frobNormSq (1 - star (newtonSchulzStep Y) * newtonSchulzStep Y)) ≤
      (Real.sqrt (frobNormSq (1 - star Y * Y))) ^ 2 := by
  let R := 1 - star Y * Y
  let r := Real.sqrt (frobNormSq R)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hRR : Real.sqrt (frobNormSq (R * R)) ≤ r * r :=
    sqrt_frobNormSq_mul_le_s3 R R
  have hRRR : Real.sqrt (frobNormSq (R * R * R)) ≤ r * r * r := by
    calc Real.sqrt (frobNormSq ((R * R) * R))
        ≤ Real.sqrt (frobNormSq (R * R)) * r := sqrt_frobNormSq_mul_le_s3 (R * R) R
      _ ≤ (r * r) * r := mul_le_mul_of_nonneg_right hRR hr0
  rw [newtonSchulzStep_defect_identity Y]
  calc Real.sqrt (frobNormSq (((3 / 4 : ℝ) : ℂ) • (R * R) + ((1 / 4 : ℝ) : ℂ) • (R * R * R)))
      ≤ Real.sqrt (frobNormSq (((3 / 4 : ℝ) : ℂ) • (R * R))) +
          Real.sqrt (frobNormSq (((1 / 4 : ℝ) : ℂ) • (R * R * R))) :=
        sqrt_frobNormSq_add_le _ _
    _ = (3 / 4 : ℝ) * Real.sqrt (frobNormSq (R * R)) +
          (1 / 4 : ℝ) * Real.sqrt (frobNormSq (R * R * R)) := by
        rw [sqrt_frobNormSq_smul_nonneg_s3 (by positivity),
          sqrt_frobNormSq_smul_nonneg_s3 (by positivity)]
    _ ≤ (3 / 4 : ℝ) * (r * r) + (1 / 4 : ℝ) * (r * r * r) := by
        linarith
    _ ≤ r ^ 2 := by
        have hr3 : r * r * r ≤ (r * r) * 1 :=
          mul_le_mul_of_nonneg_left hR1 (mul_nonneg hr0 hr0)
        nlinarith

private theorem frobNormSq_mul_defect_le_two_mul {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℂ)
    (hR1 : frobNormSq (1 - star Y * Y) ≤ 1) :
    frobNormSq (Y * (1 - star Y * Y)) ≤ 2 * frobNormSq (1 - star Y * Y) := by
  set R : Matrix (Fin N) (Fin N) ℂ := 1 - star Y * Y
  have hR_star : star R = R := by
    dsimp only [R]; rw [star_sub, star_one, star_mul, star_star]
  have hRR_star : star (R * R) = R * R := by
    rw [star_mul, hR_star]
  have hYY : star Y * Y = 1 - R := by
    dsimp only [R]; abel
  clear_value R
  have hYR : star (Y * R) * (Y * R) = R * R - R * R * R := by
    calc star (Y * R) * (Y * R)
        = (R * star Y) * (Y * R) := by rw [star_mul, hR_star]
      _ = R * ((star Y * Y) * R) := by simp only [Matrix.mul_assoc]
      _ = R * ((1 - R) * R) := by rw [hYY]
      _ = R * (R - R * R) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = R * R - R * R * R := by rw [Matrix.mul_sub, ← Matrix.mul_assoc]
  have htr_YR : frobNormSq (Y * R) = (R * R).trace.re - (R * R * R).trace.re := by
    rw [frobNormSq_eq_trace_star_mul_re_s3 (Y * R), hYR, Matrix.trace_sub, Complex.sub_re]
  have htr_R : (R * R).trace.re = frobNormSq R := by
    rw [frobNormSq_eq_trace_star_mul_re_s3 R, hR_star]
  have htr_RR : ((R * R) * (R * R)).trace.re = frobNormSq (R * R) := by
    rw [frobNormSq_eq_trace_star_mul_re_s3 (R * R), hRR_star]
  have hsum_sq :
      star (R + R * R) * (R + R * R) =
        R * R + R * R * R + R * R * R + (R * R) * (R * R) := by
    have hs : star (R + R * R) = R + R * R := by rw [star_add, hR_star, hRR_star]
    rw [hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc R R R]
    abel
  have hnn : 0 ≤ frobNormSq R + (R * R * R).trace.re + (R * R * R).trace.re + frobNormSq (R * R) := by
    have h0 : 0 ≤ frobNormSq (R + R * R) := frobNormSq_nonneg _
    rw [frobNormSq_eq_trace_star_mul_re_s3 (R + R * R), hsum_sq] at h0
    simp only [Matrix.trace_add, Complex.add_re, htr_R, htr_RR] at h0
    exact h0
  have hRR_le : frobNormSq (R * R) ≤ frobNormSq R := by
    calc frobNormSq (R * R)
        ≤ frobNormSq R * frobNormSq R := frobNormSq_mul_le R R
      _ ≤ 1 * frobNormSq R := mul_le_mul_of_nonneg_right hR1 (frobNormSq_nonneg R)
      _ = frobNormSq R := one_mul _
  linarith

private theorem newtonSchulzIter_defect_and_step_bounds {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hq1 : Real.sqrt (frobNormSq (1 - star M * M)) ≤ 1) :
    let q := Real.sqrt (frobNormSq (1 - star M * M))
    (∀ k : ℕ,
      Real.sqrt (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) ≤
        q ^ (2 ^ k)) ∧
    (∀ k : ℕ,
      Real.sqrt (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) ≤
        q ^ (k + 1)) ∧
    (∀ k : ℕ,
      Real.sqrt (frobNormSq (newtonSchulzIter M (k + 1) - newtonSchulzIter M k)) ≤
        (q / Real.sqrt 2) * q ^ k) := by
  intro q
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hquad : ∀ k : ℕ,
      Real.sqrt (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) ≤
        q ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
        simp [newtonSchulzIter_zero, q]
    | succ k ih =>
        have hk1 :
            Real.sqrt (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) ≤ 1 :=
          le_trans ih (pow_le_one₀ hq0 hq1)
        calc Real.sqrt
              (frobNormSq (1 - star (newtonSchulzIter M (k + 1)) * newtonSchulzIter M (k + 1)))
            ≤ (Real.sqrt
                (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k))) ^ 2 :=
              newtonSchulzStep_defect_sqrt_le (newtonSchulzIter M k) hk1
          _ ≤ (q ^ (2 ^ k)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2
          _ = q ^ (2 ^ (k + 1)) := by
              rw [← pow_mul, pow_succ]
  have hlin : ∀ k : ℕ,
      Real.sqrt (frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) ≤
        q ^ (k + 1) := by
    intro k
    have hk_pow : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    exact le_trans (hquad k) (pow_le_pow_of_le_one hq0 hq1 hk_pow)
  refine ⟨hquad, hlin, fun k => ?_⟩
  let Yk := newtonSchulzIter M k
  let Rk := 1 - star Yk * Yk
  have hRk_sqrt : Real.sqrt (frobNormSq Rk) ≤ q ^ (k + 1) := hlin k
  have hRk_le1 : frobNormSq Rk ≤ 1 := by
    have h1 : Real.sqrt (frobNormSq Rk) ≤ 1 := le_trans hRk_sqrt (pow_le_one₀ hq0 hq1)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (frobNormSq_nonneg _), one_pow] at h2
  have hdiff : newtonSchulzIter M (k + 1) - newtonSchulzIter M k = ((1 / 2 : ℝ) : ℂ) • (Yk * Rk) := by
    change (Yk + ((1 / 2 : ℝ) : ℂ) • (Yk * Rk)) - Yk = _
    abel
  have hstep_sq : frobNormSq (newtonSchulzIter M (k + 1) - newtonSchulzIter M k) ≤
      (1 / 2 : ℝ) * frobNormSq Rk := by
    rw [hdiff, frobNormSq_smul_real_s3]
    have h2 := frobNormSq_mul_defect_le_two_mul Yk hRk_le1
    dsimp only [Rk] at h2 ⊢
    linarith
  calc Real.sqrt (frobNormSq (newtonSchulzIter M (k + 1) - newtonSchulzIter M k))
      ≤ Real.sqrt ((1 / 2 : ℝ) * frobNormSq Rk) := Real.sqrt_le_sqrt hstep_sq
    _ = (1 / Real.sqrt 2) * Real.sqrt (frobNormSq Rk) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ (1 / Real.sqrt 2) * q ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hRk_sqrt (by positivity)
    _ = (q / Real.sqrt 2) * q ^ k := by
        rw [pow_succ]; ring

private theorem tendsto_matrix_sub_s3 {N : ℕ}
    {F G : ℕ → Matrix (Fin N) (Fin N) ℂ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hF : Tendsto F atTop (nhds A)) (hG : Tendsto G atTop (nhds B)) :
    Tendsto (fun k => F k - G k) atTop (nhds (A - B)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) j).sub
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG i) j))

private theorem tendsto_matrix_star_s3 {N : ℕ}
    {F : ℕ → Matrix (Fin N) (Fin N) ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hF : Tendsto F atTop (nhds A)) :
    Tendsto (fun k => star (F k)) atTop (nhds (star A)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF j) i).star

private theorem tendsto_matrix_mul_s3 {N : ℕ}
    {F G : ℕ → Matrix (Fin N) (Fin N) ℂ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hF : Tendsto F atTop (nhds A)) (hG : Tendsto G atTop (nhds B)) :
    Tendsto (fun k => F k * G k) atTop (nhds (A * B)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ =>
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) l).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG l) j))

private theorem tendsto_frobNormSq_s3 {N : ℕ}
    {F : ℕ → Matrix (Fin N) (Fin N) ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hF : Tendsto F atTop (nhds A)) :
    Tendsto (fun k => frobNormSq (F k)) atTop (nhds (frobNormSq A)) := by
  unfold frobNormSq
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) j).norm).pow 2)

private theorem geom_sum_le_inv_one_sub_s3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, q ^ k) ≤ 1 / (1 - q) := by
  have hident : (1 - q) * (∑ k ∈ Finset.range K, q ^ k) = 1 - q ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀' hpos, hident]
  linarith [pow_nonneg hq0 K]

private theorem rgPolarUnitaryProj_tendsto_and_properties {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hfrob : frobNormSq (1 - star M * M) < 1) :
    let q := Real.sqrt (frobNormSq (1 - star M * M))
    Tendsto (newtonSchulzIter M) atTop (nhds (rgPolarUnitaryProj M)) ∧
    rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    star (rgPolarUnitaryProj M) * rgPolarUnitaryProj M = 1 ∧
    rgPolarUnitaryProj M * star (rgPolarUnitaryProj M) = 1 ∧
    Real.sqrt (frobNormSq (rgPolarUnitaryProj M - M)) ≤
      q / (Real.sqrt 2 * (1 - q)) := by
  intro q
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hfrob
  rcases newtonSchulzIter_defect_and_step_bounds M (le_of_lt hq_lt1) with ⟨_, hlin, hstep⟩
  have hconv : ∀ i j : Fin N,
      ∃ z : ℂ, Tendsto (fun k => newtonSchulzIter M k i j) atTop (nhds z) := by
    intro i j
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (q / Real.sqrt 2) hq_lt1 ?_)
    intro k
    rw [dist_comm, dist_eq_norm]
    have he : newtonSchulzIter M (k + 1) i j - newtonSchulzIter M k i j =
        (newtonSchulzIter M (k + 1) - newtonSchulzIter M k) i j := rfl
    rw [he]
    exact le_trans (entry_norm_le_sqrt_frobNormSq_s3 _ i j) (hstep k)
  let Lmat : Matrix (Fin N) (Fin N) ℂ := fun i j => Classical.choose (hconv i j)
  have htend_L : Tendsto (newtonSchulzIter M) atTop (nhds Lmat) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Classical.choose_spec (hconv i j)
  have hproj_eq : rgPolarUnitaryProj M = Lmat := by
    rw [rgPolarUnitaryProj_eq_ite]
    simp only [hfrob, ↓reduceIte]
    exact htend_L.limUnder_eq
  rw [hproj_eq]
  have htend_def :
      Tendsto (fun k => frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k))
        atTop (nhds (frobNormSq (1 - star Lmat * Lmat))) :=
    tendsto_frobNormSq_s3
      (tendsto_matrix_sub_s3 tendsto_const_nhds
        (tendsto_matrix_mul_s3 (tendsto_matrix_star_s3 htend_L) htend_L))
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have htend_zero :
      Tendsto (fun k : ℕ => (q ^ 2) * (q ^ 2) ^ k) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) hq2_lt1).const_mul (q ^ 2)
  have hdef_sq_le : ∀ k : ℕ,
      frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k) ≤
        (q ^ 2) * (q ^ 2) ^ k := by
    intro k
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hlin k) 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
    calc frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)
        ≤ (q ^ (k + 1)) ^ 2 := hsq
      _ = (q ^ 2) * (q ^ 2) ^ k := by rw [pow_succ]; ring
  have htend_def0 :
      Tendsto (fun k => frobNormSq (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k))
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_zero
      (fun _ => frobNormSq_nonneg _) hdef_sq_le
  have hfrob_L0 : frobNormSq (1 - star Lmat * Lmat) = 0 :=
    tendsto_nhds_unique htend_def htend_def0
  have hstar_mul : star Lmat * Lmat = 1 :=
    ((frobNormSq_eq_zero_iff_eq_s1 1 (star Lmat * Lmat)).mp hfrob_L0).symm
  have hunit : Lmat ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hstar_mul
  have hmul_star : Lmat * star Lmat = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hunit
  have hpartial : ∀ K : ℕ,
      Real.sqrt (frobNormSq (newtonSchulzIter M K - M)) ≤
        q / (Real.sqrt 2 * (1 - q)) := by
    have hsum : ∀ K : ℕ,
        Real.sqrt (frobNormSq (newtonSchulzIter M K - M)) ≤
          ∑ k ∈ Finset.range K, (q / Real.sqrt 2) * q ^ k := by
      intro K
      induction K with
      | zero =>
          simp [newtonSchulzIter_zero, frobNormSq]
      | succ K ih =>
          have hsplit : newtonSchulzIter M (K + 1) - M =
              (newtonSchulzIter M K - M) + (newtonSchulzIter M (K + 1) - newtonSchulzIter M K) := by
            abel
          rw [hsplit, Finset.sum_range_succ]
          exact le_trans (sqrt_frobNormSq_add_le _ _) (add_le_add ih (hstep K))
    intro K
    calc Real.sqrt (frobNormSq (newtonSchulzIter M K - M))
        ≤ ∑ k ∈ Finset.range K, (q / Real.sqrt 2) * q ^ k := hsum K
      _ = (q / Real.sqrt 2) * ∑ k ∈ Finset.range K, q ^ k := by rw [← Finset.mul_sum]
      _ ≤ (q / Real.sqrt 2) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub_s3 hq0 hq_lt1 K) (by positivity)
      _ = q / (Real.sqrt 2 * (1 - q)) := by rw [div_mul_div_comm, mul_one]
  have htend_dist :
      Tendsto (fun K => Real.sqrt (frobNormSq (newtonSchulzIter M K - M)))
        atTop (nhds (Real.sqrt (frobNormSq (Lmat - M)))) :=
    (tendsto_frobNormSq_s3 (tendsto_matrix_sub_s3 htend_L tendsto_const_nhds)).sqrt
  have hclose : Real.sqrt (frobNormSq (Lmat - M)) ≤ q / (Real.sqrt 2 * (1 - q)) :=
    le_of_tendsto' htend_dist hpartial
  exact ⟨htend_L, hunit, hstar_mul, hmul_star, hclose⟩

private theorem rgPolarUnitaryProj_unitary_mul_covariant {N : ℕ}
    {gL gR : Matrix (Fin N) (Fin N) ℂ}
    (hgL : gL ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hgR : gR ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    rgPolarUnitaryProj (gL * M * gR) = gL * rgPolarUnitaryProj M * gR := by
  have hgL_star_mul : star gL * gL = 1 := Matrix.mem_unitaryGroup_iff'.mp hgL
  have hgR_star_mul : star gR * gR = 1 := Matrix.mem_unitaryGroup_iff'.mp hgR
  have hgR_mul_star : gR * star gR = 1 := Matrix.mem_unitaryGroup_iff.mp hgR
  have hgR_star_unit : star gR ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by rw [star_star]; exact hgR_mul_star)
  have hdef_conj : ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      1 - star (gL * Y * gR) * (gL * Y * gR) = star gR * (1 - star Y * Y) * gR := by
    intro Y
    have h1 : star (gL * Y * gR) * (gL * Y * gR) = star gR * (star Y * Y) * gR := by
      rw [star_mul, star_mul]
      calc (star gR * (star Y * star gL)) * ((gL * Y) * gR)
          = star gR * (star Y * ((star gL * gL) * Y)) * gR := by
              simp only [Matrix.mul_assoc]
        _ = star gR * (star Y * Y) * gR := by
              rw [hgL_star_mul, Matrix.one_mul]
    rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgR_star_mul]
  have hfrob_eq :
      frobNormSq (1 - star (gL * M * gR) * (gL * M * gR)) = frobNormSq (1 - star M * M) := by
    rw [hdef_conj M, frobNormSq_mul_unitary_right _ hgR,
      frobNormSq_unitary_mul_left hgR_star_unit]
  have hiter_cov : ∀ k : ℕ,
      newtonSchulzIter (gL * M * gR) k = gL * newtonSchulzIter M k * gR := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [newtonSchulzIter_succ, newtonSchulzIter_succ, ih]
        unfold newtonSchulzStep
        rw [hdef_conj (newtonSchulzIter M k)]
        have h2 :
            (gL * newtonSchulzIter M k * gR) *
              (star gR * (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k) * gR) =
            gL * (newtonSchulzIter M k *
              (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) * gR := by
          calc (gL * newtonSchulzIter M k * gR) *
                (star gR * (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k) * gR)
              = gL * newtonSchulzIter M k * ((gR * star gR) *
                  (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) * gR := by
                  simp only [Matrix.mul_assoc]
            _ = gL * (newtonSchulzIter M k *
                  (1 - star (newtonSchulzIter M k) * newtonSchulzIter M k)) * gR := by
                  rw [hgR_mul_star, Matrix.one_mul, Matrix.mul_assoc gL]
        rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  by_cases hfrob : frobNormSq (1 - star M * M) < 1
  · have hfrob' : frobNormSq (1 - star (gL * M * gR) * (gL * M * gR)) < 1 := by
      rwa [hfrob_eq]
    have ht1 := (rgPolarUnitaryProj_tendsto_and_properties (gL * M * gR) hfrob').1
    have ht2 := (rgPolarUnitaryProj_tendsto_and_properties M hfrob).1
    have ht2' :
        Tendsto (newtonSchulzIter (gL * M * gR)) atTop
          (nhds (gL * rgPolarUnitaryProj M * gR)) := by
      rw [funext hiter_cov]
      exact tendsto_matrix_mul_s3
        (tendsto_matrix_mul_s3 tendsto_const_nhds ht2) tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2'
  · have hfrob' : ¬ (frobNormSq (1 - star (gL * M * gR) * (gL * M * gR)) < 1) := by
      rwa [hfrob_eq]
    rw [rgPolarUnitaryProj_eq_ite, rgPolarUnitaryProj_eq_ite]
    simp only [hfrob, hfrob', ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

private theorem rgPolarUnitaryProj_close_of_nearUnitary_and_close {N : ℕ}
    (M W : Matrix (Fin N) (Fin N) ℂ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε36 : ε ≤ 1 / 36)
    (hclose : frobNormSq (M - W) ≤ ε)
    (hdef : frobNormSq (1 - star M * M) ≤ 9 * ε) :
    rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    frobNormSq (rgPolarUnitaryProj M - W) ≤ 28 * ε := by
  have hfrob_lt1 : frobNormSq (1 - star M * M) < 1 := by linarith
  rcases rgPolarUnitaryProj_tendsto_and_properties M hfrob_lt1 with
    ⟨_, hunit, _, _, hdist_M⟩
  refine ⟨hunit, ?_⟩
  let q := Real.sqrt (frobNormSq (1 - star M * M))
  have hq_le : q ≤ 3 * Real.sqrt ε := by
    calc q ≤ Real.sqrt (9 * ε) := Real.sqrt_le_sqrt hdef
      _ = 3 * Real.sqrt ε := by
          rw [Real.sqrt_mul (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
  have hsqrt_ε_le : Real.sqrt ε ≤ 1 / 6 := by
    calc Real.sqrt ε ≤ Real.sqrt (1 / 36 : ℝ) := Real.sqrt_le_sqrt hε36
      _ = 1 / 6 := by
          rw [show (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
  have hq_half : q ≤ 1 / 2 := by linarith
  have h1q_ge : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hdist_M_le :
      Real.sqrt (frobNormSq (rgPolarUnitaryProj M - M)) ≤
        3 * Real.sqrt 2 * Real.sqrt ε := by
    calc Real.sqrt (frobNormSq (rgPolarUnitaryProj M - M))
        ≤ q / (Real.sqrt 2 * (1 - q)) := hdist_M
      _ ≤ (3 * Real.sqrt ε) / (Real.sqrt 2 * (1 / 2)) := by
          refine div_le_div₀ (by positivity) hq_le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left h1q_ge (Real.sqrt_nonneg 2)
      _ = (6 / Real.sqrt 2) * Real.sqrt ε := by ring
      _ = 3 * Real.sqrt 2 * Real.sqrt ε := by
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
            Real.mul_self_sqrt (by positivity)
          have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp [hs2_ne]
          nlinarith [hs2]
  have htri :
      Real.sqrt (frobNormSq (rgPolarUnitaryProj M - W)) ≤
        (3 * Real.sqrt 2 + 1) * Real.sqrt ε := by
    have hsplit : rgPolarUnitaryProj M - W = (rgPolarUnitaryProj M - M) + (M - W) := by abel
    rw [hsplit]
    calc Real.sqrt (frobNormSq ((rgPolarUnitaryProj M - M) + (M - W)))
        ≤ Real.sqrt (frobNormSq (rgPolarUnitaryProj M - M)) +
            Real.sqrt (frobNormSq (M - W)) := sqrt_frobNormSq_add_le _ _
      _ ≤ 3 * Real.sqrt 2 * Real.sqrt ε + Real.sqrt ε :=
          add_le_add hdist_M_le (Real.sqrt_le_sqrt hclose)
      _ = (3 * Real.sqrt 2 + 1) * Real.sqrt ε := by ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _), mul_pow, Real.sq_sqrt hε0] at hsq
  have hc28 : (3 * Real.sqrt 2 + 1) ^ 2 ≤ (28 : ℝ) := by
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      norm_num
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    nlinarith
  exact le_trans hsq (mul_le_mul_of_nonneg_right hc28 hε0)

/-- **Exact Newton–Schulz Unitary Polar RG Block-Link Projection, Unconditional Two-Sided
Unitary Gauge Covariance, and 4D 7-Path Stapled Block-Link Unitary Concentration**:
1. **Exact Unitarity, Closeness, and `U(N)` Idempotence on the Polar Convergence Ball**:
   - Whenever `frobNormSq (1 - star M * M) < 1`, `rgPolarUnitaryProj M ∈ U(N)` (satisfying both
     `U_polar(M)† U_polar(M) = I_N` and `U_polar(M) U_polar(M)† = I_N`), with explicit
     dimension-free Frobenius error bound
     `‖rgPolarUnitaryProj M - M‖_F ≤ q / (√2 (1 - q))` where `q = ‖I_N - M† M‖_F`.
   - For every unitary matrix `M ∈ U(N)`, `rgPolarUnitaryProj M = M`.
2. **Unconditional Two-Sided Unitary Gauge Covariance**: For all `gL, gR ∈ U(N)` and every
   `M ∈ M_N(ℂ)` (inside or outside the convergence ball),
   `rgPolarUnitaryProj (gL * M * gR) = gL * rgPolarUnitaryProj M * gR`.
3. **Deterministic Small-Field Path-Family Unitary Stability**: For any nonempty finite index set
   `ι`, any `V : ι → SUN N`, any reference index `a₀ : ι`, and any `0 ≤ ε ≤ 1 / 36`, if
   `∀ a : ι, ‖V a - V a₀‖_F² ≤ ε`, then `U_1 = rgPolarUnitaryProj (rgBlockAveragedMatrix V)`
   satisfies `U_1 ∈ U(N)` and `‖U_1 - V a₀‖_F² ≤ 28 ε`.
4. **4D 7-Path Stapled Block-Link Unitary Concentration**: For every 4D link `e : Link4D L`,
   `U_1(e, U) = rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))` transforms
   gauge-covariantly under all local `SU(N)` gauge transformations `γ : Site4D L → SUN N`, and on
   every even 4D periodic torus (`2 ≤ N`, `L α = 2 M α ≥ 4`, `1 ≤ β`, `ln β ≤ L_1, L_2, L_3`) and
   `0 < ε ≤ 1 / 36`,
   `μ_β({ U_1(e, U) ∉ U(N) ∨ 28 ε < ‖U_1(e, U) - U e‖_F² }) ≤ 6 exp(stage1CancelRate N - β ε / (2 N))`. -/
theorem rgPolarUnitaryProj_exact_unitarity_and_staple_stability :
    (∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ),
      (frobNormSq (1 - star M * M) < 1 →
        rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        star (rgPolarUnitaryProj M) * rgPolarUnitaryProj M = 1 ∧
        rgPolarUnitaryProj M * star (rgPolarUnitaryProj M) = 1 ∧
        Real.sqrt (frobNormSq (rgPolarUnitaryProj M - M)) ≤
          Real.sqrt (frobNormSq (1 - star M * M)) /
            (Real.sqrt 2 * (1 - Real.sqrt (frobNormSq (1 - star M * M))))) ∧
      (M ∈ Matrix.unitaryGroup (Fin N) ℂ → rgPolarUnitaryProj M = M)) ∧
    (∀ {N : ℕ} {gL gR : Matrix (Fin N) (Fin N) ℂ},
      gL ∈ Matrix.unitaryGroup (Fin N) ℂ →
      gR ∈ Matrix.unitaryGroup (Fin N) ℂ →
      ∀ M : Matrix (Fin N) (Fin N) ℂ,
        rgPolarUnitaryProj (gL * M * gR) = gL * rgPolarUnitaryProj M * gR) ∧
    (∀ {N : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (V : ι → SUN N) (a₀ : ι) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 36 →
      (∀ a : ι, frobNormSq ((V a).1 - (V a₀).1) ≤ ε) →
        rgPolarUnitaryProj (rgBlockAveragedMatrix V) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        frobNormSq (rgPolarUnitaryProj (rgBlockAveragedMatrix V) - (V a₀).1) ≤ 28 * ε) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (e : Link4D L),
      (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e (gaugeTransform γ U))) =
          (γ e.1).1 * rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) *
            ((γ (shiftSite e.1 e.2))⁻¹).1) ∧
      (∀ {M : Fin 4 → ℕ} {β ε : ℝ},
        2 ≤ N →
        (∀ α : Fin 4, L α = 2 * M α) →
        (∀ α : Fin 4, 2 ≤ M α) →
        1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        0 < ε → ε ≤ 1 / 36 →
          wilsonProb N L β
              { U : GaugeConfig N L |
                let U1 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
                U1 ∉ Matrix.unitaryGroup (Fin N) ℂ ∨
                  28 * ε < frobNormSq (U1 - (U e).1) } ≤
            6 * Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))))) := by
  refine ⟨?_, fun hgL hgR M => rgPolarUnitaryProj_unitary_mul_covariant hgL hgR M, ?_, ?_⟩
  · intro N M
    refine ⟨?_, ?_⟩
    · intro hfrob
      rcases rgPolarUnitaryProj_tendsto_and_properties M hfrob with
        ⟨_, hunit, hs1, hs2, hcl⟩
      exact ⟨hunit, hs1, hs2, hcl⟩
    · intro hM_unit
      have hstarM : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM_unit
      have hfrob0 : frobNormSq (1 - star M * M) = 0 := by
        rw [hstarM, sub_self]
        simp [frobNormSq]
      have hfrob_lt1 : frobNormSq (1 - star M * M) < 1 := by linarith
      have hcl := (rgPolarUnitaryProj_tendsto_and_properties M hfrob_lt1).2.2.2.2
      rw [hfrob0, Real.sqrt_zero, zero_div] at hcl
      have hsq0 : frobNormSq (rgPolarUnitaryProj M - M) = 0 :=
        (Real.sqrt_eq_zero (frobNormSq_nonneg _)).mp
          (le_antisymm hcl (Real.sqrt_nonneg _))
      exact (frobNormSq_eq_zero_iff_eq_s1 (rgPolarUnitaryProj M) M).mp hsq0
  · intro N ι _ _ V a₀ ε hε0 hε36 hV
    have hε1 : ε < 1 := by linarith
    rcases (rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.1 V).2
      a₀ hε0 hε1 hV with ⟨hclose, hdef, _, _⟩
    rw [frobNormSq_sub_comm_s3] at hdef
    exact rgPolarUnitaryProj_close_of_nearUnitary_and_close
      (rgBlockAveragedMatrix V) (V a₀).1 hε0 hε36 hclose hdef
  · intro N L _ e
    refine ⟨?_, ?_⟩
    · intro γ U
      have hcov_avg :=
        (rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.2 e).2.1 γ U
      rw [hcov_avg]
      exact rgPolarUnitaryProj_unitary_mul_covariant
        (Matrix.mem_specialUnitaryGroup_iff.mp (γ e.1).2).1
        (Matrix.mem_specialUnitaryGroup_iff.mp ((γ (shiftSite e.1 e.2))⁻¹).2).1 _
    · intro M β ε hN heven hM2 hβ hlogLs hε0 hε36
      have hε1 : ε < 1 := by linarith
      have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
      let Epolar : Set (GaugeConfig N L) :=
        { U : GaugeConfig N L |
          let U1 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
          U1 ∉ Matrix.unitaryGroup (Fin N) ℂ ∨ 28 * ε < frobNormSq (U1 - (U e).1) }
      let Eavg : Set (GaugeConfig N L) :=
        { U : GaugeConfig N L |
          let Ubar := rgBlockAveragedMatrix (stapled7LinkPaths e U)
          ¬IsUnit Ubar ∨ Ubar.det = 0 ∨
            9 * ε < frobNormSq (star Ubar * Ubar - 1) ∨
            ε < frobNormSq (Ubar - (U e).1) }
      have hsub : Epolar ⊆ Eavg := by
        intro U hU
        by_contra hnot
        have hdef_le : frobNormSq (1 - star (rgBlockAveragedMatrix (stapled7LinkPaths e U)) *
            rgBlockAveragedMatrix (stapled7LinkPaths e U)) ≤ 9 * ε := by
          rw [frobNormSq_sub_comm_s3]
          by_contra hgt
          exact hnot (Or.inr (Or.inr (Or.inl (not_le.mp hgt))))
        have hcl_le :
            frobNormSq (rgBlockAveragedMatrix (stapled7LinkPaths e U) - (U e).1) ≤ ε := by
          by_contra hgt
          exact hnot (Or.inr (Or.inr (Or.inr (not_le.mp hgt))))
        rcases rgPolarUnitaryProj_close_of_nearUnitary_and_close
          (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e).1
          (le_of_lt hε0) hε36 hcl_le hdef_le with ⟨hu1, hcl1⟩
        rcases hU with hnu | hdist
        · exact hnu hu1
        · linarith
      have hmono : wilsonProb N L β Epolar ≤ wilsonProb N L β Eavg := by
        unfold wilsonProb
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact MeasureTheory.integral_mono_measure
          (MeasureTheory.Measure.restrict_mono_set (configHaar N L) hsub)
          (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
          ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
      exact le_trans hmono
        ((rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.2 e).2.2
          hN heven hM2 hβ hlogLs hε0 hε1)

private theorem sun_inv_val_eq_star_s3 {N : ℕ} (g : SUN N) :
    (g⁻¹).1 = star g.1 := by
  have hg_unit : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h2 : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.mp hg_unit
  calc (g⁻¹).1 = (g⁻¹).1 * (g.1 * star g.1) := by rw [h2, Matrix.mul_one]
    _ = ((g⁻¹).1 * g.1) * star g.1 := (Matrix.mul_assoc _ _ _).symm
    _ = star g.1 := by rw [h1, Matrix.one_mul]

private theorem star_mem_unitary_s3 {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    star W ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff.mp hW)

private theorem unitary_frobNormSq_sub_one_eq_and_le_s3 {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    frobNormSq (W - 1) = 2 * (N : ℝ) - 2 * W.trace.re ∧
    frobNormSq (W - 1) ≤ 4 * (N : ℝ) := by
  have hstarW : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have htr1 : ((1 : Matrix (Fin N) (Fin N) ℂ)).trace.re = (N : ℝ) := by
    simp [Matrix.trace]
  have htr_star : (star W).trace.re = W.trace.re := by
    simp [Matrix.trace]
  have hsub : frobNormSq (W - 1) = 2 * (N : ℝ) - 2 * W.trace.re := by
    rw [frobNormSq_eq_trace_star_mul_re_s3 (W - 1)]
    have hexp : star (W - 1) * (W - 1) = (1 : Matrix (Fin N) (Fin N) ℂ) - star W - W + 1 := by
      rw [star_sub, star_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hstarW, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      abel
    rw [hexp]
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
      htr1, htr_star]
    ring
  have hadd : 0 ≤ 2 * (N : ℝ) + 2 * W.trace.re := by
    have h0 : 0 ≤ frobNormSq (W + 1) := frobNormSq_nonneg _
    rw [frobNormSq_eq_trace_star_mul_re_s3 (W + 1)] at h0
    have hexp : star (W + 1) * (W + 1) = (1 : Matrix (Fin N) (Fin N) ℂ) + star W + W + 1 := by
      rw [star_add, star_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hstarW, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      abel
    rw [hexp] at h0
    simp only [Matrix.trace_add, Complex.add_re, htr1, htr_star] at h0
    linarith
  exact ⟨hsub, by linarith⟩

private theorem rgPolarUnitaryProj_unitary_or_zero_s3 {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) :
    rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ ∨ rgPolarUnitaryProj M = 0 := by
  by_cases hfrob : frobNormSq (1 - star M * M) < 1
  · exact Or.inl (rgPolarUnitaryProj_tendsto_and_properties M hfrob).2.1
  · rw [rgPolarUnitaryProj_eq_ite]
    simp [hfrob]

private theorem rgPolarBlockedPlaquette_unitary_or_zero_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    rgPolarBlockedPlaquette U p ∈ Matrix.unitaryGroup (Fin N) ℂ ∨
    rgPolarBlockedPlaquette U p = 0 := by
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  let U1 : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e =>
    rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
  rcases rgPolarUnitaryProj_unitary_or_zero_s3 (rgBlockAveragedMatrix (stapled7LinkPaths (x, μ) U))
    with h0 | h0
  · rcases rgPolarUnitaryProj_unitary_or_zero_s3
      (rgBlockAveragedMatrix (stapled7LinkPaths (shiftSite x μ, ν) U)) with h1 | h1
    · rcases rgPolarUnitaryProj_unitary_or_zero_s3
        (rgBlockAveragedMatrix (stapled7LinkPaths (shiftSite x ν, μ) U)) with h2 | h2
      · rcases rgPolarUnitaryProj_unitary_or_zero_s3
          (rgBlockAveragedMatrix (stapled7LinkPaths (x, ν) U)) with h3 | h3
        · left
          unfold rgPolarBlockedPlaquette
          exact Submonoid.mul_mem _
            (Submonoid.mul_mem _ (Submonoid.mul_mem _ h0 h1) (star_mem_unitary_s3 h2))
            (star_mem_unitary_s3 h3)
        · right; unfold rgPolarBlockedPlaquette; dsimp only; rw [h3]; simp
      · right; unfold rgPolarBlockedPlaquette; dsimp only; rw [h2]; simp
    · right; unfold rgPolarBlockedPlaquette; dsimp only; rw [h1]; simp
  · right; unfold rgPolarBlockedPlaquette; dsimp only; rw [h0]; simp

private theorem rgPolarBlockedPlaquette_gaugeTransform_s3 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (γ : Site4D L → SUN N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    rgPolarBlockedPlaquette (gaugeTransform γ U) p =
      (γ p.1.1).1 * rgPolarBlockedPlaquette U p * ((γ p.1.1)⁻¹).1 := by
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  have hne : μ ≠ ν := ne_of_lt p.2
  have hsh_comm : shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
    unfold shiftSite
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
  have hcov : ∀ e : Link4D L,
      rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e (gaugeTransform γ U))) =
        (γ e.1).1 * rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) *
          star (γ (shiftSite e.1 e.2)).1 := fun e => by
    rw [(rgPolarUnitaryProj_exact_unitarity_and_staple_stability.2.2.2 e).1 γ U,
      sun_inv_val_eq_star_s3]
  have hstar_mul : ∀ y : Site4D L, star (γ y).1 * (γ y).1 = 1 := fun y =>
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (γ y).2).1
  unfold rgPolarBlockedPlaquette
  dsimp only
  rw [hcov (x, μ), hcov (shiftSite x μ, ν), hcov (shiftSite x ν, μ), hcov (x, ν),
    sun_inv_val_eq_star_s3]
  dsimp only
  rw [ ← hsh_comm]
  let A0 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths (x, μ) U))
  let A1 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths (shiftSite x μ, ν) U))
  let A2 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths (shiftSite x ν, μ) U))
  let A3 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths (x, ν) U))
  change ((γ x).1 * A0 * star (γ (shiftSite x μ)).1) *
      ((γ (shiftSite x μ)).1 * A1 * star (γ (shiftSite (shiftSite x μ) ν)).1) *
      star ((γ (shiftSite x ν)).1 * A2 * star (γ (shiftSite (shiftSite x μ) ν)).1) *
      star ((γ x).1 * A3 * star (γ (shiftSite x ν)).1) =
    (γ x).1 * (A0 * A1 * star A2 * star A3) * star (γ x).1
  simp only [star_mul, star_star]
  calc ((γ x).1 * A0 * star (γ (shiftSite x μ)).1) *
        ((γ (shiftSite x μ)).1 * A1 * star (γ (shiftSite (shiftSite x μ) ν)).1) *
        ((γ (shiftSite (shiftSite x μ) ν)).1 * (star A2 * star (γ (shiftSite x ν)).1)) *
        ((γ (shiftSite x ν)).1 * (star A3 * star (γ x).1))
      = ((γ x).1 * A0 * ((star (γ (shiftSite x μ)).1 * (γ (shiftSite x μ)).1) * A1) *
          star (γ (shiftSite (shiftSite x μ) ν)).1) *
        ((γ (shiftSite (shiftSite x μ) ν)).1 * (star A2 * star (γ (shiftSite x ν)).1)) *
        ((γ (shiftSite x ν)).1 * (star A3 * star (γ x).1)) := by
          simp only [Matrix.mul_assoc]
    _ = ((γ x).1 * A0 * A1 *
          ((star (γ (shiftSite (shiftSite x μ) ν)).1 *
            (γ (shiftSite (shiftSite x μ) ν)).1) *
            (star A2 * star (γ (shiftSite x ν)).1))) *
        ((γ (shiftSite x ν)).1 * (star A3 * star (γ x).1)) := by
          rw [hstar_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = (γ x).1 * A0 * A1 * star A2 *
          ((star (γ (shiftSite x ν)).1 * (γ (shiftSite x ν)).1) *
            (star A3 * star (γ x).1)) := by
          rw [hstar_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = (γ x).1 * (A0 * A1 * star A2 * star A3) * star (γ x).1 := by
          rw [hstar_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]

private def stapleIncidentPlaquette_s3 {L : Fin 4 → ℕ} (e : Link4D L)
    (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) : Plaquette4D L :=
  let y := e.1
  let ρ := e.2
  let σ := q.1.1
  let base : Site4D L := if q.2 then y else unshiftSite y σ
  if h : ρ < σ then
    ⟨(base, ρ, σ), h⟩
  else
    ⟨(base, σ, ρ), lt_of_le_of_ne (not_lt.mp h) q.1.2⟩

private theorem frobNormSq_sub_eq_mul_inv_sub_one_s3 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) = frobNormSq ((A * B⁻¹).1 - 1) := by
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have h1 : (A.1 - B.1) * (B⁻¹).1 = (A * B⁻¹).1 - 1 := by
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    change (A.1 - B.1) * (B⁻¹).1 = A.1 * (B⁻¹).1 - 1
    rw [Matrix.sub_mul, hBB]
  rw [← frobNormSq_mul_unitary_right _ hBinv, h1]

private theorem frobNormSq_conj_sub_one_s3 {N : ℕ} (g P : SUN N) :
    frobNormSq ((g * P * g⁻¹).1 - 1) = frobNormSq (P.1 - 1) := by
  have h1 : (g * P * g⁻¹).1 - 1 = g.1 * (P.1 - 1) * (g⁻¹).1 := by
    have hgg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    change g.1 * P.1 * (g⁻¹).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg]
  rw [h1, frobNormSq_conj_SUN_s1]

private theorem stapled7LinkPaths_frobNormSq_sub_eq_plaquette_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (U : GaugeConfig N L) (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) :
    frobNormSq ((stapled7LinkPaths e U (some q)).1 - (stapled7LinkPaths e U none).1) =
      frobNormSq ((plaquetteHolonomy U (stapleIncidentPlaquette_s3 e q)).1 - 1) := by
  rcases q with ⟨⟨σ, hne⟩, b⟩
  have hz : shiftSite (unshiftSite e.1 σ) σ = e.1 := by
    ext τ; unfold shiftSite unshiftSite
    by_cases hτ : τ = σ
    · subst hτ; simp
    · simp [Function.update_of_ne hτ]
  cases b
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_eq_mul_inv_sub_one_s3,
        ← frobNormSq_conj_sub_one_s3 (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaquette_s3, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
    · rw [frobNormSq_sub_comm_s3, frobNormSq_sub_eq_mul_inv_sub_one_s3,
        ← frobNormSq_conj_sub_one_s3 (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaquette_s3, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_comm_s3, frobNormSq_sub_eq_mul_inv_sub_one_s3]
      congr 2
      dsimp only [stapleIncidentPlaquette_s3, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      group
    · rw [frobNormSq_sub_eq_mul_inv_sub_one_s3]
      congr 2
      dsimp only [stapleIncidentPlaquette_s3, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      rfl

private def rgPlaquetteNeighborhood {L : Fin 4 → ℕ}
    (p : Plaquette4D L) : Finset (Plaquette4D L) :=
  insert p ((Finset.univ : Finset (Fin 4)).biUnion fun k =>
    let ek := plaquetteBoundaryLinks p k
    (Finset.univ : Finset ({ σ : Fin 4 // σ ≠ ek.2 } × Bool)).image
      (stapleIncidentPlaquette_s3 ek))

private theorem rgPlaquetteNeighborhood_card_le_25 {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    (rgPlaquetteNeighborhood p).card ≤ 25 := by
  unfold rgPlaquetteNeighborhood
  have h1 : ∀ k : Fin 4,
      let ek := plaquetteBoundaryLinks p k
      ((Finset.univ : Finset ({ σ : Fin 4 // σ ≠ ek.2 } × Bool)).image
        (stapleIncidentPlaquette_s3 ek)).card ≤ 6 := fun k => by
    let ek := plaquetteBoundaryLinks p k
    have hc : Fintype.card ({ σ : Fin 4 // σ ≠ ek.2 } × Bool) = 6 := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
    exact le_trans Finset.card_image_le (by rw [Finset.card_univ, hc])
  calc (insert p ((Finset.univ : Finset (Fin 4)).biUnion fun k =>
          let ek := plaquetteBoundaryLinks p k
          (Finset.univ : Finset ({ σ : Fin 4 // σ ≠ ek.2 } × Bool)).image
            (stapleIncidentPlaquette_s3 ek))).card
      ≤ ((Finset.univ : Finset (Fin 4)).biUnion fun k =>
          let ek := plaquetteBoundaryLinks p k
          (Finset.univ : Finset ({ σ : Fin 4 // σ ≠ ek.2 } × Bool)).image
            (stapleIncidentPlaquette_s3 ek)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ k : Fin 4,
          let ek := plaquetteBoundaryLinks p k
          ((Finset.univ : Finset ({ σ : Fin 4 // σ ≠ ek.2 } × Bool)).image
            (stapleIncidentPlaquette_s3 ek)).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _k : Fin 4, 6) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun k _ => h1 k) 1
    _ = 25 := by norm_num

private theorem rgPolarBlockedPlaquette_smallField_deterministic_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε36 : ε ≤ 1 / 36)
    (hsmall : ∀ q ∈ rgPlaquetteNeighborhood p,
      frobNormSq ((plaquetteHolonomy U q).1 - 1) ≤ ε) :
    rgPolarBlockedPlaquette U p ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    frobNormSq (rgPolarBlockedPlaquette U p - 1) ≤ 500 * ε := by
  let U1 : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e =>
    rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
  have hlink : ∀ k : Fin 4,
      let ek := plaquetteBoundaryLinks p k
      U1 ek ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      frobNormSq (U1 ek - (U ek).1) ≤ 28 * ε := by
    intro k
    let ek := plaquetteBoundaryLinks p k
    have hall : ∀ a : Option ({ σ : Fin 4 // σ ≠ ek.2 } × Bool),
        frobNormSq ((stapled7LinkPaths ek U a).1 - (stapled7LinkPaths ek U none).1) ≤ ε := by
      intro a
      cases a with
      | none =>
          rw [sub_self]
          have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
          rw [h0]; exact hε0
      | some q =>
          rw [stapled7LinkPaths_frobNormSq_sub_eq_plaquette_s3]
          apply hsmall
          unfold rgPlaquetteNeighborhood
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
    exact rgPolarUnitaryProj_exact_unitarity_and_staple_stability.2.2.1
      (stapled7LinkPaths ek U) none hε0 hε36 hall
  rcases hlink 0 with ⟨hu0, hd0⟩
  rcases hlink 1 with ⟨hu1, hd1⟩
  rcases hlink 2 with ⟨hu2, hd2⟩
  rcases hlink 3 with ⟨hu3, hd3⟩
  dsimp only [plaquetteBoundaryLinks] at hu0 hd0 hu1 hd1 hu2 hd2 hu3 hd3
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  have hW_unit : rgPolarBlockedPlaquette U p ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    unfold rgPolarBlockedPlaquette
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hu0 hu1) (star_mem_unitary_s3 hu2))
      (star_mem_unitary_s3 hu3)
  refine ⟨hW_unit, ?_⟩
  let A0 := U1 (x, μ)
  let A1 := U1 (shiftSite x μ, ν)
  let A2 := star (U1 (shiftSite x ν, μ))
  let A3 := star (U1 (x, ν))
  let B0 := (U (x, μ)).1
  let B1 := (U (shiftSite x μ, ν)).1
  let B2 := star (U (shiftSite x ν, μ)).1
  let B3 := star (U (x, ν)).1
  have hB0 : B0 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (U (x, μ)).2).1
  have hB1 : B1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (U (shiftSite x μ, ν)).2).1
  have hB2 : B2 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    star_mem_unitary_s3 (Matrix.mem_specialUnitaryGroup_iff.mp (U (shiftSite x ν, μ)).2).1
  have hB3 : B3 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    star_mem_unitary_s3 (Matrix.mem_specialUnitaryGroup_iff.mp (U (x, ν)).2).1
  have hA2 : A2 ∈ Matrix.unitaryGroup (Fin N) ℂ := star_mem_unitary_s3 hu2
  have hA3 : A3 ∈ Matrix.unitaryGroup (Fin N) ℂ := star_mem_unitary_s3 hu3
  have hplaq_eq : (plaquetteHolonomy U p).1 = B0 * B1 * B2 * B3 := by
    rcases p with ⟨⟨x', μ', ν'⟩, hμν'⟩
    unfold plaquetteHolonomy
    dsimp only [B0, B1, B2, B3, x, μ, ν]
    change (U (x', μ')).1 * (U (shiftSite x' μ', ν')).1 *
      ((U (shiftSite x' ν', μ'))⁻¹).1 * ((U (x', ν'))⁻¹).1 = _
    rw [sun_inv_val_eq_star_s3, sun_inv_val_eq_star_s3]
  have hd2' : frobNormSq (A2 - B2) ≤ 28 * ε := by
    have hs : A2 - B2 = star (U1 (shiftSite x ν, μ) - (U (shiftSite x ν, μ)).1) := by
      dsimp only [A2, B2]; rw [star_sub]
    rw [hs, frobNormSq_star_s3]; exact hd2
  have hd3' : frobNormSq (A3 - B3) ≤ 28 * ε := by
    have hs : A3 - B3 = star (U1 (x, ν) - (U (x, ν)).1) := by
      dsimp only [A3, B3]; rw [star_sub]
    rw [hs, frobNormSq_star_s3]; exact hd3
  have htele :
      rgPolarBlockedPlaquette U p - 1 =
        ((A0 - B0) * (A1 * A2 * A3) + B0 * ((A1 - B1) * (A2 * A3))) +
        ((B0 * B1) * ((A2 - B2) * A3) + (B0 * B1 * B2) * (A3 - B3)) +
        ((plaquetteHolonomy U p).1 - 1) := by
    change A0 * A1 * A2 * A3 - 1 = _
    rw [hplaq_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have ht0 : frobNormSq ((A0 - B0) * (A1 * A2 * A3)) ≤ 28 * ε := by
    rw [frobNormSq_mul_unitary_right _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hu1 hA2) hA3)]
    exact hd0
  have ht1 : frobNormSq (B0 * ((A1 - B1) * (A2 * A3))) ≤ 28 * ε := by
    rw [frobNormSq_unitary_mul_left hB0,
      frobNormSq_mul_unitary_right _ (Submonoid.mul_mem _ hA2 hA3)]
    exact hd1
  have ht2 : frobNormSq ((B0 * B1) * ((A2 - B2) * A3)) ≤ 28 * ε := by
    rw [frobNormSq_unitary_mul_left (Submonoid.mul_mem _ hB0 hB1),
      frobNormSq_mul_unitary_right _ hA3]
    exact hd2'
  have ht3 : frobNormSq ((B0 * B1 * B2) * (A3 - B3)) ≤ 28 * ε := by
    rw [frobNormSq_unitary_mul_left (Submonoid.mul_mem _ (Submonoid.mul_mem _ hB0 hB1) hB2)]
    exact hd3'
  have htp : frobNormSq ((plaquetteHolonomy U p).1 - 1) ≤ ε :=
    hsmall p (Finset.mem_insert_self p _)
  have hsqrt_le :
      Real.sqrt (frobNormSq (rgPolarBlockedPlaquette U p - 1)) ≤
        (4 * Real.sqrt 28 + 1) * Real.sqrt ε := by
    rw [htele]
    have htri1 := sqrt_frobNormSq_add_le
      (((A0 - B0) * (A1 * A2 * A3) + B0 * ((A1 - B1) * (A2 * A3))) +
        ((B0 * B1) * ((A2 - B2) * A3) + (B0 * B1 * B2) * (A3 - B3)))
      ((plaquetteHolonomy U p).1 - 1)
    have htri2 := sqrt_frobNormSq_add_le
      ((A0 - B0) * (A1 * A2 * A3) + B0 * ((A1 - B1) * (A2 * A3)))
      ((B0 * B1) * ((A2 - B2) * A3) + (B0 * B1 * B2) * (A3 - B3))
    have htri3 := sqrt_frobNormSq_add_le
      ((A0 - B0) * (A1 * A2 * A3)) (B0 * ((A1 - B1) * (A2 * A3)))
    have htri4 := sqrt_frobNormSq_add_le
      ((B0 * B1) * ((A2 - B2) * A3)) ((B0 * B1 * B2) * (A3 - B3))
    have hs0 := Real.sqrt_le_sqrt ht0
    have hs1 := Real.sqrt_le_sqrt ht1
    have hs2 := Real.sqrt_le_sqrt ht2
    have hs3 := Real.sqrt_le_sqrt ht3
    have hsp := Real.sqrt_le_sqrt htp
    rw [Real.sqrt_mul (by positivity)] at hs0 hs1 hs2 hs3
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _), mul_pow, Real.sq_sqrt hε0] at hsq
  have hc500 : (4 * Real.sqrt 28 + 1) ^ 2 ≤ (500 : ℝ) := by
    have hs28 : Real.sqrt 28 ≤ 16 / 3 := by
      rw [Real.sqrt_le_left (by positivity)]
      norm_num
    have hs28_nn : 0 ≤ Real.sqrt 28 := Real.sqrt_nonneg 28
    nlinarith
  exact le_trans hsq (mul_le_mul_of_nonneg_right hc500 hε0)

private theorem continuous_plaqFrobNormSq_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (q : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
  have heq : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) =
      fun U => ∑ i : Fin N, ∑ j : Fin N,
        ‖(plaquetteHolonomy U q).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2 := by
    funext U; rfl
  rw [heq]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U q).1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_plaquetteHolonomy q).subtype_val)
  exact ((hentry.sub continuous_const).norm).pow 2

private theorem continuous_rgBlockAveraged_entry_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (i j : Fin N) :
    Continuous (fun U : GaugeConfig N L =>
      rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) := by
  have hpath : ∀ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
      Continuous (fun U : GaugeConfig N L => (stapled7LinkPaths e U a).1 i j) := by
    intro a
    have hmat : Continuous (fun U : GaugeConfig N L => (stapled7LinkPaths e U a).1) := by
      cases a with
      | none =>
          dsimp only [stapled7LinkPaths]
          exact (continuous_apply e).subtype_val
      | some q =>
          rcases q with ⟨⟨σ, hne⟩, b⟩
          cases b
          · dsimp only [stapled7LinkPaths]
            let z := unshiftSite e.1 σ
            exact ((((continuous_apply (z, σ)).inv.mul (continuous_apply (z, e.2))).mul
              (continuous_apply (shiftSite z e.2, σ))).subtype_val)
          · dsimp only [stapled7LinkPaths]
            exact ((((continuous_apply (e.1, σ)).mul (continuous_apply (shiftSite e.1 σ, e.2))).mul
              (continuous_apply (shiftSite e.1 e.2, σ)).inv).subtype_val)
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  have heq : (fun U : GaugeConfig N L => rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) =
      fun U => (((1 / (Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) : ℝ) : ℝ) : ℂ) *
        ∑ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool), (stapled7LinkPaths e U a).1 i j) := by
    funext U
    unfold rgBlockAveragedMatrix
    simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => hpath a)

private theorem continuous_newtonSchulzIter_blockLink_entry_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) :
    ∀ (k : ℕ) (i j : Fin N),
      Continuous (fun U : GaugeConfig N L =>
        newtonSchulzIter (rgBlockAveragedMatrix (stapled7LinkPaths e U)) k i j)
  | 0, i, j => continuous_rgBlockAveraged_entry_s3 e i j
  | k + 1, i, j => by
      have ih := fun (a b : Fin N) =>
        continuous_newtonSchulzIter_blockLink_entry_s3 (N := N) e k a b
      have heq :
          (fun U : GaugeConfig N L =>
            newtonSchulzIter (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (k + 1) i j) =
          fun U =>
            let Y := newtonSchulzIter (rgBlockAveragedMatrix (stapled7LinkPaths e U)) k
            Y i j + ((1 / 2 : ℝ) : ℂ) *
              ∑ l : Fin N, Y i l *
                ((1 : Matrix (Fin N) (Fin N) ℂ) l j -
                  ∑ m : Fin N, star (Y m l) * Y m j) := by
        funext U
        change newtonSchulzStep
          (newtonSchulzIter (rgBlockAveragedMatrix (stapled7LinkPaths e U)) k) i j = _
        unfold newtonSchulzStep
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.star_apply, smul_eq_mul]
      rw [heq]
      refine (ih i j).add (continuous_const.mul (continuous_finsetSum _ fun l _ => ?_))
      exact (ih i l).mul (continuous_const.sub
        (continuous_finsetSum _ fun m _ => (ih m l).star.mul (ih m j)))

private theorem measurable_rgPolarUnitaryProj_blockLink_entry_s3 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (e : Link4D L) (i j : Fin N) :
    Measurable (fun U : GaugeConfig N L =>
      rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) i j) := by
  let Ubar : GaugeConfig N L → Matrix (Fin N) (Fin N) ℂ :=
    fun U => rgBlockAveragedMatrix (stapled7LinkPaths e U)
  have hcont_def :
      Continuous (fun U : GaugeConfig N L => frobNormSq (1 - star (Ubar U) * Ubar U)) := by
    have heq : (fun U : GaugeConfig N L => frobNormSq (1 - star (Ubar U) * Ubar U)) =
        fun U => ∑ a : Fin N, ∑ b : Fin N,
          ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b -
            ∑ m : Fin N, star (Ubar U m a) * Ubar U m b‖ ^ 2 := by
      funext U
      unfold frobNormSq
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply]
    rw [heq]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    refine ((continuous_const.sub (continuous_finsetSum _ fun m _ => ?_)).norm).pow 2
    exact (continuous_rgBlockAveraged_entry_s3 e m a).star.mul
      (continuous_rgBlockAveraged_entry_s3 e m b)
  let B : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L | frobNormSq (1 - star (Ubar U) * Ubar U) < 1 }
  have hB_meas : MeasurableSet B := (isOpen_lt hcont_def continuous_const).measurableSet
  let fk : ℕ → GaugeConfig N L → ℂ := fun k =>
    B.indicator (fun U => newtonSchulzIter (Ubar U) k i j)
  have hfk_meas : ∀ k : ℕ, Measurable (fk k) := fun k =>
    (continuous_newtonSchulzIter_blockLink_entry_s3 e k i j).measurable.indicator hB_meas
  have hfk_tendsto :
      Tendsto fk atTop (nhds (fun U : GaugeConfig N L => rgPolarUnitaryProj (Ubar U) i j)) := by
    rw [tendsto_pi_nhds]
    intro U
    by_cases hU : U ∈ B
    · simp only [fk, Set.indicator_of_mem hU]
      have ht := (rgPolarUnitaryProj_tendsto_and_properties (Ubar U) hU).1
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j
    · simp only [fk, Set.indicator_of_notMem hU]
      have hU' : ¬ (frobNormSq (1 - star (Ubar U) * Ubar U) < 1) := hU
      have h0 : rgPolarUnitaryProj (Ubar U) i j = 0 := by
        rw [rgPolarUnitaryProj_eq_ite]
        simp [hU']
      rw [h0]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hfk_meas hfk_tendsto

private theorem measurable_rgPolarBlockedPlaquette_entry_s3 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (p : Plaquette4D L) (i j : Fin N) :
    Measurable (fun U : GaugeConfig N L => rgPolarBlockedPlaquette U p i j) := by
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  have h0 := measurable_rgPolarUnitaryProj_blockLink_entry_s3 (N := N) (x, μ)
  have h1 := measurable_rgPolarUnitaryProj_blockLink_entry_s3 (N := N) (shiftSite x μ, ν)
  have h2 := measurable_rgPolarUnitaryProj_blockLink_entry_s3 (N := N) (shiftSite x ν, μ)
  have h3 := measurable_rgPolarUnitaryProj_blockLink_entry_s3 (N := N) (x, ν)
  have heq : (fun U : GaugeConfig N L => rgPolarBlockedPlaquette U p i j) =
      fun U =>
        let U1 : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e =>
          rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
        ∑ b : Fin N, ∑ a : Fin N, ∑ c : Fin N,
          U1 (x, μ) i c * U1 (shiftSite x μ, ν) c a *
            star (U1 (shiftSite x ν, μ) b a) * star (U1 (x, ν) j b) := by
    funext U
    unfold rgPolarBlockedPlaquette
    dsimp only [x, μ, ν]
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [heq]
  refine Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun c _ => ?_
  exact (((h0 i c).mul (h1 c a)).mul (continuous_star.measurable.comp (h2 b a))).mul
    (continuous_star.measurable.comp (h3 j b))

/-- **Unconditional Local `SU(N)` Gauge Invariance & Weak-Coupling `O_N(1 / β)` Stability of
Unitary Polar RG-Blocked Plaquette Holonomies**:
For every 4D plaquette `p : Plaquette4D L`:
1. **Unconditional Local `SU(N)` Gauge Covariance & Trace / Frobenius-Defect Invariance**:
   Across **all** configurations `U : GaugeConfig N L` (with zero small-field hypothesis) and all
   local gauge transformations `γ : Site4D L → SUN N`:
   - `rgPolarBlockedPlaquette (gaugeTransform γ U) p =
       (γ p.1.1).1 * rgPolarBlockedPlaquette U p * ((γ p.1.1)⁻¹).1`;
   - `(rgPolarBlockedPlaquette (gaugeTransform γ U) p).trace = (rgPolarBlockedPlaquette U p).trace`;
   - `frobNormSq (rgPolarBlockedPlaquette (gaugeTransform γ U) p - 1) =
       frobNormSq (rgPolarBlockedPlaquette U p - 1)`;
   - `rgPolarBlockedPlaquette (gaugeTransform γ U) p ∈ U(N) ↔ rgPolarBlockedPlaquette U p ∈ U(N)`.
2. **Weak-Coupling Exponential Unitarity / Small-Field Concentration & Volume-Uniform `O_N(1 / β)`
   Coarse RG-Blocked Wilson Plaquette Defect**:
   On every even 4D periodic torus (`2 ≤ N`, `L α = 2 M α ≥ 4`, `1 ≤ β`, `ln β ≤ L_1, L_2, L_3`):
   - For every `0 < δ ≤ 12`,
     `μ_β({ rgPolarBlockedPlaquette U p ∉ U(N) ∨ δ < ‖rgPolarBlockedPlaquette U p - I_N‖_F² }) ≤
       25 exp(stage1CancelRate N - β δ / (1000 N))`;
   - The expected RG-blocked Wilson plaquette defect satisfies
     `0 ≤ ⟨1 - Re Tr(rgPolarBlockedPlaquette U p) / N⟩_β ≤ (6250 N stage1CancelRate N) / β` and
     `⟨‖rgPolarBlockedPlaquette U p - I_N‖_F²⟩_β ≤ (12500 N² stage1CancelRate N) / β`,
     uniformly in all 4D torus dimensions `L_0, L_1, L_2, L_3`. -/
theorem rgPolarBlockedPlaquette_gaugeInvariance_and_weakCoupling_stability
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (p : Plaquette4D L) :
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      rgPolarBlockedPlaquette (gaugeTransform γ U) p =
        (γ p.1.1).1 * rgPolarBlockedPlaquette U p * ((γ p.1.1)⁻¹).1 ∧
      (rgPolarBlockedPlaquette (gaugeTransform γ U) p).trace =
        (rgPolarBlockedPlaquette U p).trace ∧
      frobNormSq (rgPolarBlockedPlaquette (gaugeTransform γ U) p - 1) =
        frobNormSq (rgPolarBlockedPlaquette U p - 1) ∧
      (rgPolarBlockedPlaquette (gaugeTransform γ U) p ∈ Matrix.unitaryGroup (Fin N) ℂ ↔
        rgPolarBlockedPlaquette U p ∈ Matrix.unitaryGroup (Fin N) ℂ)) ∧
    (∀ {M : Fin 4 → ℕ} {β : ℝ},
      2 ≤ N →
      (∀ α : Fin 4, L α = 2 * M α) →
      (∀ α : Fin 4, 2 ≤ M α) →
      1 ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        (∀ {δ : ℝ}, 0 < δ → δ ≤ 12 →
          wilsonProb N L β
              { U : GaugeConfig N L |
                rgPolarBlockedPlaquette U p ∉ Matrix.unitaryGroup (Fin N) ℂ ∨
                  δ < frobNormSq (rgPolarBlockedPlaquette U p - 1) } ≤
            25 * Real.exp (stage1CancelRate N - (β * δ) / (1000 * (N : ℝ)))) ∧
        0 ≤ wilsonExpectation N L β
            (fun U => 1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ)) ∧
        wilsonExpectation N L β
            (fun U => 1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ)) ≤
          (6250 * (N : ℝ) * stage1CancelRate N) / β ∧
        wilsonExpectation N L β
            (fun U => frobNormSq (rgPolarBlockedPlaquette U p - 1)) ≤
          (12500 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
  refine ⟨?_, ?_⟩
  · intro γ U
    have hcov := rgPolarBlockedPlaquette_gaugeTransform_s3 γ U p
    let gx := γ p.1.1
    have hgg_inv : gx.1 * (gx⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel gx)
    have hinv_gg : (gx⁻¹).1 * gx.1 = 1 := congrArg Subtype.val (inv_mul_cancel gx)
    have hgx_u : gx.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp gx.2).1
    have hgx_inv_u : (gx⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (gx⁻¹).2).1
    refine ⟨hcov, ?_, ?_, ?_⟩
    · rw [hcov, Matrix.trace_mul_cycle, hinv_gg, Matrix.one_mul]
    · have hsub : gx.1 * rgPolarBlockedPlaquette U p * (gx⁻¹).1 - 1 =
          gx.1 * (rgPolarBlockedPlaquette U p - 1) * (gx⁻¹).1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg_inv]
      rw [hcov, hsub, frobNormSq_conj_SUN_s1]
    · constructor
      · intro hu
        have hback : rgPolarBlockedPlaquette U p =
            (gx⁻¹).1 * rgPolarBlockedPlaquette (gaugeTransform γ U) p * gx.1 := by
          rw [hcov, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv_gg, Matrix.one_mul,
            Matrix.mul_assoc, hinv_gg, Matrix.mul_one]
        rw [hback]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hgx_inv_u hu) hgx_u
      · intro hu
        rw [hcov]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hgx_u hu) hgx_inv_u
  · intro M β hN heven hM2 hβ hlogLs
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    let S25 : Finset (Plaquette4D L) := rgPlaquetteNeighborhood p
    have hS25_card : (S25.card : ℝ) ≤ 25 := by
      exact_mod_cast rgPlaquetteNeighborhood_card_le_25 p
    have hS25_det : ∀ (U : GaugeConfig N L) {ε : ℝ},
        0 ≤ ε → ε ≤ 1 / 36 →
        (∀ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1) ≤ ε) →
          rgPolarBlockedPlaquette U p ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
          frobNormSq (rgPolarBlockedPlaquette U p - 1) ≤ 500 * ε := by
      intro U ε hε0 hε36 hsmall
      exact rgPolarBlockedPlaquette_smallField_deterministic_s3 U p hε0 hε36 hsmall
    have hL1 : ∀ α : Fin 4, 1 ≤ L α := fun α => by
      have h1 := heven α; have h2 := hM2 α; omega
    have hsingle_tail : ∀ (q : Plaquette4D L) {ε : ℝ}, 0 < ε →
        wilsonProb N L β
          { U : GaugeConfig N L | ε ≤ frobNormSq ((plaquetteHolonomy U q).1 - 1) } ≤
        Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))) := by
      intro q ε hε0
      have h1x1_eq : ∀ U : GaugeConfig N L,
          coarseBlockPlaquetteHolonomy q.1.2.1 q.1.2.2 1 q.1.1 U = plaquetteHolonomy U q := by
        intro U
        rcases q with ⟨⟨y, μ, ν⟩, hμν⟩
        unfold coarseBlockPlaquetteHolonomy plaquetteHolonomy shiftSite
        dsimp only
        simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
          one_mul, Nat.cast_one]
      have htail :=
        (coarseBlockPlaquette_stokes_and_peierls_concentration q.2 1 q.1.1).2.2.2
          hN heven hM2 le_rfl (hL1 _) (hL1 _) hβ hlogLs |>.2.2 hε0
      simp_rw [h1x1_eq] at htail
      simpa only [Nat.cast_one, one_pow, mul_one] using htail
    have htail_part : ∀ {δ : ℝ}, 0 < δ → δ ≤ 12 →
        wilsonProb N L β
            { U : GaugeConfig N L |
              rgPolarBlockedPlaquette U p ∉ Matrix.unitaryGroup (Fin N) ℂ ∨
                δ < frobNormSq (rgPolarBlockedPlaquette U p - 1) } ≤
          25 * Real.exp (stage1CancelRate N - (β * δ) / (1000 * (N : ℝ))) := by
      intro δ hδ0 hδ12
      let ε : ℝ := δ / 500
      have hε0 : 0 < ε := by dsimp only [ε]; positivity
      have hε36 : ε ≤ 1 / 36 := by dsimp only [ε]; linarith
      let Ev : Plaquette4D L → Set (GaugeConfig N L) := fun q =>
        { U : GaugeConfig N L | ε ≤ frobNormSq ((plaquetteHolonomy U q).1 - 1) }
      have hEv_meas : ∀ q : Plaquette4D L, MeasurableSet (Ev q) := fun q =>
        (isClosed_le continuous_const (continuous_plaqFrobNormSq_s3 q)).measurableSet
      let Ebad : Set (GaugeConfig N L) :=
        { U : GaugeConfig N L |
          rgPolarBlockedPlaquette U p ∉ Matrix.unitaryGroup (Fin N) ℂ ∨
            δ < frobNormSq (rgPolarBlockedPlaquette U p - 1) }
      have hsub : Ebad ⊆ ⋃ q ∈ S25, Ev q := by
        intro U hU
        by_contra hnot
        have hsmall_U : ∀ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1) ≤ ε := by
          intro q hq
          by_contra hgt
          exact hnot (Set.mem_biUnion hq (le_of_lt (not_le.mp hgt)))
        rcases hS25_det U (le_of_lt hε0) hε36 hsmall_U with ⟨hu, hcl⟩
        have h500 : 500 * ε = δ := by dsimp only [ε]; ring
        rw [h500] at hcl
        rcases hU with hnu | hdist
        · exact hnu hu
        · linarith
      have hmono : wilsonProb N L β Ebad ≤ wilsonProb N L β (⋃ q ∈ S25, Ev q) := by
        unfold wilsonProb
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact MeasureTheory.integral_mono_measure
          (MeasureTheory.Measure.restrict_mono_set (configHaar N L) hsub)
          (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
          ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
      have hsubadd : ∀ S : Finset (Plaquette4D L),
          wilsonProb N L β (⋃ q ∈ S, Ev q) ≤ ∑ q ∈ S, wilsonProb N L β (Ev q) := by
        intro S
        induction S using Finset.induction_on with
        | empty => unfold wilsonProb; simp
        | @insert q s hq ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hq]
            have hmeas_s : MeasurableSet (⋃ r ∈ s, Ev r) := by
              clear ih hq q
              induction s using Finset.induction_on with
              | empty => simp
              | @insert r t _ iht =>
                  rw [Finset.set_biUnion_insert]
                  exact (hEv_meas r).union iht
            have hu_le :
                wilsonProb N L β (Ev q ∪ ⋃ r ∈ s, Ev r) ≤
                  wilsonProb N L β (Ev q) + wilsonProb N L β (⋃ r ∈ s, Ev r) := by
              unfold wilsonProb
              rw [← add_div]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
              rw [← MeasureTheory.integral_indicator ((hEv_meas q).union hmeas_s),
                ← MeasureTheory.integral_indicator (hEv_meas q),
                ← MeasureTheory.integral_indicator hmeas_s,
                ← integral_add
                  (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).indicator (hEv_meas q))
                  (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).indicator hmeas_s)]
              refine integral_mono
                (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).indicator ((hEv_meas q).union hmeas_s))
                ((((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).indicator (hEv_meas q)).add
                  (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).indicator hmeas_s))
                fun U => ?_
              by_cases h1 : U ∈ Ev q <;> by_cases h2 : U ∈ ⋃ r ∈ s, Ev r
              · simp [h1, h2, le_of_lt (boltzmannWeight_pos β U)]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            exact le_trans hu_le (add_le_add le_rfl ih)
      have hrate_eq :
          stage1CancelRate N - (β * ε) / (2 * (N : ℝ)) =
            stage1CancelRate N - (β * δ) / (1000 * (N : ℝ)) := by
        dsimp only [ε]; ring
      calc wilsonProb N L β Ebad
          ≤ wilsonProb N L β (⋃ q ∈ S25, Ev q) := hmono
        _ ≤ ∑ q ∈ S25, wilsonProb N L β (Ev q) := hsubadd S25
        _ ≤ ∑ _q ∈ S25, Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ))) :=
            Finset.sum_le_sum fun q _ => hsingle_tail q hε0
        _ = (S25.card : ℝ) * Real.exp (stage1CancelRate N - (β * δ) / (1000 * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hrate_eq]
        _ ≤ 25 * Real.exp (stage1CancelRate N - (β * δ) / (1000 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hS25_card (le_of_lt (Real.exp_pos _))
    have hpt_bounds : ∀ U : GaugeConfig N L,
        let sumS := ∑ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1)
        0 ≤ 1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) ∧
        1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) ≤ 125 * sumS ∧
        frobNormSq (rgPolarBlockedPlaquette U p - 1) ≤ (250 * (N : ℝ)) * sumS := by
      intro U
      let sumS : ℝ := ∑ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1)
      have hsumS_nn : 0 ≤ sumS :=
        Finset.sum_nonneg fun q _ => frobNormSq_nonneg ((plaquetteHolonomy U q).1 - 1)
      have hall_sumS : ∀ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1) ≤ sumS :=
        fun q hq => Finset.single_le_sum
          (f := fun r => frobNormSq ((plaquetteHolonomy U r).1 - 1))
          (fun r _ => frobNormSq_nonneg ((plaquetteHolonomy U r).1 - 1)) hq
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hdef_nn_and_global :
          0 ≤ 1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) ∧
          1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) ≤ 2 ∧
          frobNormSq (rgPolarBlockedPlaquette U p - 1) ≤ 4 * (N : ℝ) := by
        rcases rgPolarBlockedPlaquette_unitary_or_zero_s3 U p with hu | hz
        · rcases unitary_frobNormSq_sub_one_eq_and_le_s3 hu with ⟨heq_tr, hle4N⟩
          have hdef_eq :
              1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) =
                frobNormSq (rgPolarBlockedPlaquette U p - 1) / (2 * (N : ℝ)) := by
            field_simp [hN_ne]
            linarith only [heq_tr]
          rw [hdef_eq]
          refine ⟨div_nonneg (frobNormSq_nonneg _) (by positivity), ?_, hle4N⟩
          rw [div_le_iff₀ (by positivity)]
          linarith only [hle4N]
        · rw [hz]
          have hf1 : frobNormSq ((0 : Matrix (Fin N) (Fin N) ℂ) - 1) = (N : ℝ) := by
            rw [zero_sub, frobNormSq_neg]
            unfold frobNormSq
            have h1 : ∀ i : Fin N,
                (∑ j : Fin N, ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2) = 1 := fun i => by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Matrix.one_apply_ne' hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            simp_rw [h1]
            simp
          rw [hf1]
          simp only [Matrix.trace_zero, Complex.zero_re, zero_div, sub_zero]
          exact ⟨zero_le_one, by norm_num, by linarith only [hN_ge2]⟩
      refine ⟨hdef_nn_and_global.1, ?_, ?_⟩
      · by_cases hsmall : sumS ≤ 1 / 36
        · rcases hS25_det U hsumS_nn hsmall hall_sumS with ⟨hu, hcl⟩
          rcases unitary_frobNormSq_sub_one_eq_and_le_s3 hu with ⟨heq_tr, _⟩
          have hdef_eq :
              1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ) =
                frobNormSq (rgPolarBlockedPlaquette U p - 1) / (2 * (N : ℝ)) := by
            field_simp [hN_ne]
            linarith only [heq_tr]
          rw [hdef_eq, div_le_iff₀ (by positivity)]
          nlinarith only [hcl, hN_ge2, hsumS_nn]
        · have hgt : 1 / 36 < sumS := not_le.mp hsmall
          linarith only [hgt, hdef_nn_and_global.2.1]
      · by_cases hsmall : sumS ≤ 1 / 36
        · rcases hS25_det U hsumS_nn hsmall hall_sumS with ⟨_, hcl⟩
          calc frobNormSq (rgPolarBlockedPlaquette U p - 1)
              ≤ 500 * sumS := hcl
            _ ≤ (250 * (N : ℝ)) * sumS :=
                mul_le_mul_of_nonneg_right (by linarith only [hN_ge2]) hsumS_nn
        · have hgt : 1 / 36 < sumS := not_le.mp hsmall
          calc frobNormSq (rgPolarBlockedPlaquette U p - 1)
              ≤ 4 * (N : ℝ) := hdef_nn_and_global.2.2
            _ ≤ (144 * (N : ℝ)) * sumS := by
                have h36 : (1 : ℝ) ≤ 36 * sumS := by linarith only [hgt]
                nlinarith only [h36, hN_ge2]
            _ ≤ (250 * (N : ℝ)) * sumS :=
                mul_le_mul_of_nonneg_right (by linarith only [hN_ge2]) hsumS_nn
    let fDef : GaugeConfig N L → ℝ :=
      fun U => 1 - (rgPolarBlockedPlaquette U p).trace.re / (N : ℝ)
    let fFrob : GaugeConfig N L → ℝ :=
      fun U => frobNormSq (rgPolarBlockedPlaquette U p - 1)
    let gSum : GaugeConfig N L → ℝ :=
      fun U => ∑ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1)
    have hgSum_cont : Continuous gSum :=
      continuous_finsetSum S25 fun q _ => continuous_plaqFrobNormSq_s3 q
    have hfDef_meas : Measurable fDef := by
      have htr : Measurable (fun U : GaugeConfig N L => (rgPolarBlockedPlaquette U p).trace.re) := by
        have heq : (fun U : GaugeConfig N L => (rgPolarBlockedPlaquette U p).trace.re) =
            fun U => ∑ i : Fin N, (rgPolarBlockedPlaquette U p i i).re := by
          funext U; simp [Matrix.trace, Complex.re_sum]
        rw [heq]
        exact Finset.measurable_sum _ fun i _ =>
          Complex.continuous_re.measurable.comp (measurable_rgPolarBlockedPlaquette_entry_s3 p i i)
      exact measurable_const.sub (htr.div_const _)
    have hfFrob_meas : Measurable fFrob := by
      have heq : fFrob = fun U : GaugeConfig N L =>
          ∑ i : Fin N, ∑ j : Fin N,
            ‖rgPolarBlockedPlaquette U p i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2 := by
        funext U; rfl
      rw [heq]
      exact Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ =>
          (((measurable_rgPolarBlockedPlaquette_entry_s3 p i j).sub measurable_const).norm).pow_const 2
    have hbw_meas : Measurable (boltzmannWeight (N := N) (L := L) β) :=
      (continuous_boltzmannWeight β).measurable
    have hg125_int : Integrable (fun U => (125 * gSum U) * boltzmannWeight β U) (configHaar N L) :=
      ((continuous_const.mul hgSum_cont).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg250_int :
        Integrable (fun U => ((250 * (N : ℝ)) * gSum U) * boltzmannWeight β U) (configHaar N L) :=
      ((continuous_const.mul hgSum_cont).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfDef_int : Integrable (fun U => fDef U * boltzmannWeight β U) (configHaar N L) := by
      refine hg125_int.mono' (hfDef_meas.mul hbw_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (hpt_bounds U).1 hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hpt_bounds U).2.1 hbw_nn
    have hfFrob_int : Integrable (fun U => fFrob U * boltzmannWeight β U) (configHaar N L) := by
      refine hg250_int.mono' (hfFrob_meas.mul hbw_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hpt_bounds U).2.2 hbw_nn
    have hexp_nn : 0 ≤ wilsonExpectation N L β fDef := by
      unfold wilsonExpectation
      refine div_nonneg ?_ (le_of_lt hZ_pos)
      exact integral_nonneg fun U =>
        mul_nonneg (hpt_bounds U).1 (le_of_lt (boltzmannWeight_pos β U))
    have hgSum_exp :
        wilsonExpectation N L β gSum ≤ (50 * (N : ℝ) * stage1CancelRate N) / β := by
      have hN1 : 1 ≤ N := by omega
      have hlin_sum :
          wilsonExpectation N L β gSum =
            ∑ q ∈ S25,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
        unfold wilsonExpectation
        dsimp only [gSum]
        have hfn :
            (fun U : GaugeConfig N L =>
              (∑ q ∈ S25, frobNormSq ((plaquetteHolonomy U q).1 - 1)) * boltzmannWeight β U) =
            fun U => ∑ q ∈ S25,
              frobNormSq ((plaquetteHolonomy U q).1 - 1) * boltzmannWeight β U := by
          funext U; exact Finset.sum_mul _ _ _
        have hint_sum := integral_finsetSum (μ := configHaar N L) S25
          (f := fun q (U : GaugeConfig N L) =>
            frobNormSq ((plaquetteHolonomy U q).1 - 1) * boltzmannWeight β U)
          (fun q _ => ((continuous_plaqFrobNormSq_s3 q).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        rw [hfn, hint_sum, Finset.sum_div]
      have hplaq_le : ∀ q ∈ S25,
          wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤
            (2 * (N : ℝ) * stage1CancelRate N) / β := by
        intro q _
        have hpt :
            (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) =
            fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) := by
          funext U
          have hd := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U q)
          have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
          linarith only [(div_eq_iff hne).mp hd.symm]
        rw [hpt, wilsonExpectation_const_mul]
        have hpull :
            wilsonExpectation N L β
              (fun U => 1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) =
            1 - wilsonExpectation N L β
              (fun U => (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) := by
          unfold wilsonExpectation
          have hcont_tr :
              Continuous (fun U : GaugeConfig N L =>
                (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) :=
            (Complex.continuous_re.comp
              (((continuous_plaquetteHolonomy q).subtype_val).matrix_trace)).div_const _
          have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
            (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint_tr : Integrable
              (fun U : GaugeConfig N L =>
                ((plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U)
              (configHaar N L) :=
            (hcont_tr.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hm : (fun U : GaugeConfig N L =>
              (1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U) =
              fun U => boltzmannWeight β U -
                ((plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U := by
            funext U; ring
          rw [hm, integral_sub hint_bw hint_tr]
          have hZ_eq : ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L) =
              partitionFunction N L β := rfl
          rw [hZ_eq]
          field_simp [ne_of_gt hZ_pos]
        rw [hpull]
        have hind := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs q
        calc (2 * (N : ℝ)) *
              (1 - wilsonExpectation N L β
                (fun U => (plaquetteHolonomy U q).1.trace.re / (N : ℝ)))
            ≤ (2 * (N : ℝ)) * (stage1CancelRate N / β) :=
              mul_le_mul_of_nonneg_left hind (by positivity)
          _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring
      rw [hlin_sum]
      calc (∑ q ∈ S25,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)))
          ≤ ∑ _q ∈ S25, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
            Finset.sum_le_sum hplaq_le
        _ = (S25.card : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 25 * ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
            mul_le_mul_of_nonneg_right hS25_card
              (div_nonneg (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN)))
                (by linarith only [hβ]))
        _ = (50 * (N : ℝ) * stage1CancelRate N) / β := by ring
    have hexp_def_le :
        wilsonExpectation N L β fDef ≤ (6250 * (N : ℝ) * stage1CancelRate N) / β := by
      have h1 : wilsonExpectation N L β fDef ≤ wilsonExpectation N L β (fun U => 125 * gSum U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono hfDef_int hg125_int fun U =>
          mul_le_mul_of_nonneg_right (hpt_bounds U).2.1 (le_of_lt (boltzmannWeight_pos β U))
      rw [wilsonExpectation_const_mul] at h1
      calc wilsonExpectation N L β fDef
          ≤ 125 * wilsonExpectation N L β gSum := h1
        _ ≤ 125 * ((50 * (N : ℝ) * stage1CancelRate N) / β) :=
            mul_le_mul_of_nonneg_left hgSum_exp (by positivity)
        _ = (6250 * (N : ℝ) * stage1CancelRate N) / β := by ring
    have hexp_frob_le :
        wilsonExpectation N L β fFrob ≤ (12500 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
      have h1 : wilsonExpectation N L β fFrob ≤
          wilsonExpectation N L β (fun U => (250 * (N : ℝ)) * gSum U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono hfFrob_int hg250_int fun U =>
          mul_le_mul_of_nonneg_right (hpt_bounds U).2.2 (le_of_lt (boltzmannWeight_pos β U))
      rw [wilsonExpectation_const_mul] at h1
      calc wilsonExpectation N L β fFrob
          ≤ (250 * (N : ℝ)) * wilsonExpectation N L β gSum := h1
        _ ≤ (250 * (N : ℝ)) * ((50 * (N : ℝ) * stage1CancelRate N) / β) :=
            mul_le_mul_of_nonneg_left hgSum_exp (by positivity)
        _ = (12500 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by ring
    exact ⟨htail_part, hexp_nn, hexp_def_le, hexp_frob_le⟩

end TruthMines.YangMills4DMassGap
