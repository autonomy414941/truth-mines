module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronAnalytic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.LocalPointArcs
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCompletion
import TruthMines.Core.NumberTheory.Arith.Place.Approx
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Characterization of local Néron functions on every completed model

The difference of any two candidates extends continuously across the identity.
Doubling holds on a dense subset, hence everywhere. Compactness and iteration
force the difference to vanish. The existing local height is the witness;
the characterization also computes every summand of the global height.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve LocalReduction TruthMines.Core.NumberTheory.Arith
open Set Filter
open scoped Classical Topology

private theorem eq_zero_of_continuous_doubling {G₀ : Type*} [AddCommGroup G₀]
    [TopologicalSpace G₀] [CompactSpace G₀]
    (hD : Continuous (fun P : G₀ ↦ (2 : ℕ) • P))
    (hd : Dense ({P : G₀ | (2 : ℕ) • P ≠ 0} : Set G₀)) {g : G₀ → ℝ}
    (hc : Continuous g)
    (hg : ∀ P, (2 : ℕ) • P ≠ 0 → g ((2 : ℕ) • P) = 4 * g P) :
    g = 0 := by
  let s : Set G₀ := {P : G₀ | g ((2 : ℕ) • P) = 4 * g P}
  have hLeft : Continuous (fun P : G₀ ↦ g ((2 : ℕ) • P)) :=
    hc.comp hD
  have hRight : Continuous (fun P : G₀ ↦ 4 * g P) := continuous_const.mul hc
  have hs : IsClosed s := isClosed_eq hLeft hRight
  have hAll : closure ({P : G₀ | (2 : ℕ) • P ≠ 0} : Set G₀) ⊆ s :=
    closure_minimal (fun P hP ↦ hg P hP) hs
  rw [hd.closure_eq] at hAll
  have hRule (P : G₀) : g ((2 : ℕ) • P) = 4 * g P := hAll (mem_univ P)
  have hIter (P : G₀) (n : ℕ) : g ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * g P := by
    induction n with
    | zero => simp
    | succ n hn =>
      calc
        g ((2 ^ (n + 1) : ℕ) • P) = g ((2 : ℕ) • ((2 ^ n : ℕ) • P)) := by
          rw [smul_smul, pow_succ']
        _ = 4 * g ((2 ^ n : ℕ) • P) := hRule _
        _ = (4 : ℝ) ^ (n + 1) * g P := by rw [hn, pow_succ']; ring
  obtain ⟨B, hB⟩ := (isCompact_range hc.abs).bddAbove
  funext P
  change g P = 0
  by_contra hne
  have hpos : 0 < |g P| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |g P|) (by norm_num : (1 : ℝ) < 4)
  have hb : |g ((2 ^ n : ℕ) • P)| ≤ B := hB (mem_range_self _)
  rw [hIter, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4) _)] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp hn)


section ProperNormedField

variable {F : Type*} [NormedField F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point

/-- The conditions in Silverman C.18.1(i)–(iii) in the discriminant
normalization, on the actual punctured point group. -/
def IsLocalNeronFunction (f : {P : G // P ≠ 0} → ℝ) : Prop :=
  letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
  Continuous f ∧
  (∃ c : ℝ, Tendsto (fun P : {P : G // P ≠ 0} ↦ f P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
    (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 c)) ∧
  ∀ {x y : F} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some x y h ≠ 0),
    f ⟨(2 : ℕ) • Affine.Point.some x y h, h₂⟩ =
      4 * f ⟨Affine.Point.some x y h, by simp⟩ -
        Real.log ‖2 * y + W.a₁ * x + W.a₃‖ + Real.log ‖W.Δ‖ / 4


/-- Two continuous punctured functions with finite remainders after
subtracting the same logarithmic pole have a continuous difference on the
whole point space. This step is independent of the choice of a functional
equation for the Néron function. -/
theorem exists_continuous_localNeronDifference
    {f g : {P : G // P ≠ 0} → ℝ} {cf cg : ℝ} :
    letI : TopologicalSpace G := nativePointAffineCompactificationTopology W
    Continuous f → Continuous g →
    Tendsto (fun P : {P : G // P ≠ 0} ↦ f P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 cf) →
    Tendsto (fun P : {P : G // P ≠ 0} ↦ g P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 cg) →
    ∃ d : G → ℝ, Continuous d ∧ ∀ P : {P : G // P ≠ 0}, d P.val = f P - g P := by
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  intro hfC hgC hfLim hgLim
  let d (P : G) : ℝ := if hp : P ≠ 0 then f ⟨P,hp⟩ - g ⟨P,hp⟩ else cf - cg
  let s : Set G := {0}ᶜ
  have h₀ : d 0 = cf - cg := by simp [d]
  have hSubPunct :
      Tendsto (d ∘ (Subtype.val : {P : G // P ≠ 0} → G))
        (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) (𝓝 (cf - cg)) := by
    refine (hfLim.sub hgLim).congr' (Eventually.of_forall fun P ↦ ?_)
    simp only [Function.comp_def, d, dite_eq_left P.property]
    ring
  have hpunct : ContinuousWithinAt d s 0 := by
    change Tendsto d (𝓝[s] 0) (𝓝 (d 0))
    have hmap : Filter.map (Subtype.val : {P : G // P ≠ 0} → G)
        (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)) = 𝓝[s] 0 :=
      subtype_coe_map_comap s (𝓝 0)
    rw [h₀, ← hmap, tendsto_map'_iff]
    exact hSubPunct
  have hAt₀ : ContinuousAt d 0 := by
    have hin : insert 0 s = Set.univ := by
      ext P
      by_cases h : P = 0 <;> simp [s, h]
    have hi := hpunct.insert
    rwa [hin, continuousWithinAt_univ] at hi
  have hAway : ContinuousOn d s := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun P : {P : G // P ≠ 0} ↦ d P.val)
    have hd : (fun P : {P : G // P ≠ 0} ↦ d P.val) = (fun P ↦ f P - g P) := by
      funext P
      simp [d, P.property]
    rw [hd]
    exact hfC.sub hgC
  have hCont : Continuous d := by
    refine continuous_iff_continuousAt.2 fun P ↦ ?_
    by_cases hP : P = 0
    · simpa only [hP] using hAt₀
    · exact hAway.continuousAt (nativePoint_eventually_ne_identity W P hP)
  exact ⟨d, hCont, fun P ↦ by simp [d, P.property]⟩

end ProperNormedField

section Proper

variable {F : Type*} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

private theorem localNeronFunction_eq {f g : {P : G // P ≠ 0} → ℝ}
    (hf : IsLocalNeronFunction W f) (hg : IsLocalNeronFunction W g) :
    f = g := by
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  unfold IsLocalNeronFunction at hf hg
  obtain ⟨hfC, ⟨cf, hfLim⟩, hfDouble⟩ := hf
  obtain ⟨hgC, ⟨cg, hgLim⟩, hgDouble⟩ := hg
  obtain ⟨d, hCont, hd⟩ := exists_continuous_localNeronDifference W hfC hgC hfLim hgLim
  have hRec (P : G) (h₂ : (2 : ℕ) • P ≠ 0) : d ((2 : ℕ) • P) = 4 * d P := by
    cases P with
    | zero => exact (h₂ (show (2 : ℕ) • (0 : G) = 0 from nsmul_zero _)).elim
    | some x y hp =>
      have hn : (Affine.Point.some x y hp : G) ≠ 0 := by simp
      have hd₀ := hd ⟨Affine.Point.some x y hp, hn⟩
      have hd₂ := hd ⟨(2 : ℕ) • Affine.Point.some x y hp, h₂⟩
      change d (Affine.Point.some x y hp) =
        f ⟨Affine.Point.some x y hp, hn⟩ - g ⟨Affine.Point.some x y hp, hn⟩ at hd₀
      change d ((2 : ℕ) • Affine.Point.some x y hp) =
        f ⟨(2 : ℕ) • Affine.Point.some x y hp, h₂⟩ -
          g ⟨(2 : ℕ) • Affine.Point.some x y hp, h₂⟩ at hd₂
      rw [hd₀, hd₂, hfDouble hp h₂, hgDouble hp h₂]
      ring
  have he := eq_zero_of_continuous_doubling (nativePointDouble_continuous W)
    (nativePoint_nonTwoTorsion_dense W) hCont hRec
  funext P
  exact sub_eq_zero.mp ((hd P).symm.trans (congrFun he P.val))


/-- The three classical clauses characterize the existing normalized Néron
function in the ordinary coordinate topology, on any elliptic model over a
proper nontrivially normed field of characteristic zero. -/
theorem isLocalNeronFunction_iff_eq_localNeronHeight (f : {P : G // P ≠ 0} → ℝ) :
    IsLocalNeronFunction W f ↔ f = localNeronHeight (NormedField.toAbsoluteValue F) W := by
  have hCanonical : IsLocalNeronFunction W (localNeronHeight (NormedField.toAbsoluteValue F) W) := by
    refine ⟨localNeronHeight_continuous W, ⟨_, localNeronHeight_logarithmic_remainder W⟩, ?_⟩
    intro x y h h₂
    exact localNeronHeight_double_affine (NormedField.toAbsoluteValue F) W h h₂
  exact ⟨fun hf ↦ localNeronFunction_eq W hf hCanonical, fun hf ↦ hf.symm ▸ hCanonical⟩

/-- Silverman, *The Arithmetic of Elliptic Curves*, C.18, Proposition
18.1(i)–(iii), in discriminant normalization and without a model restriction.
In particular it applies both to finite and to infinite completions. -/
theorem localNeronFunction_existsUnique : ∃! f, IsLocalNeronFunction W f :=
  ⟨_, (isLocalNeronFunction_iff_eq_localNeronHeight W _).mpr rfl,
    fun f hf ↦ (isLocalNeronFunction_iff_eq_localNeronHeight W f).mp hf⟩

end Proper

section AllCompletions

variable {K : Type*} [Field K] [NumberField K]

/-- The local characterization for every completion of a number field,
including real and complex places and arbitrary Weierstrass equations. -/
theorem completionLocalNeronFunction_existsUnique (v : Place K)
    (W : WeierstrassCurve v.Completion) [W.IsElliptic] :
    ∃! f, IsLocalNeronFunction W f :=
  localNeronFunction_existsUnique W

/-- In the weighted global height decomposition each local summand may
be computed by any function satisfying the three local Néron clauses. -/
theorem numberFieldNeronTateHeight_eq_sum_neronFunctions
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0})
    (f : ∀ v : Place K, {Q : (W.baseChange v.Completion).toAffine.Point // Q ≠ 0} → ℝ)
    (hf : ∀ v : Place K, IsLocalNeronFunction (W.baseChange v.Completion) (f v)) :
    numberFieldNeronTateHeight W P.1 / (Module.finrank ℚ K : ℝ) =
      ∑ᶠ v : Place K, v.weight * f v
        ⟨baseChangePointHom v.Completion W P.1, fun h ↦
          P.2 (baseChangePointHom_injective _ W
            (h.trans (map_zero (baseChangePointHom v.Completion W)).symm))⟩ := by
  rw [numberFieldNeronTateHeight_eq_sum_completion]
  congr 1
  funext v
  rw [(isLocalNeronFunction_iff_eq_localNeronHeight (W.baseChange v.Completion) (f v)).mp (hf v)]

end AllCompletions

end TruthMines.Core.NumberTheory.EllipticArithmetic

end

end
