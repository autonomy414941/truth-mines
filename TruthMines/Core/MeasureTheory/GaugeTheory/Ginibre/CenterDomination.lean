module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.SignComparison
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.FreeEnergy
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# All-coupling center-vortex domination on the actual SU(2) Wilson torus

Average the actual center-link changes of variables over their finite group,
leaving any center-invariant additional density fixed. For each remaining
gauge configuration, the effective signed couplings are bounded by the
absolute fundamental coupling. The Ginibre two-replica inequality compares
the twisted-to-untwisted ratio to the genuine ferromagnetic Z2 gauge model.

The proof is valid at every real fundamental coupling and for arbitrary
positive continuous center-invariant density, in particular the standard
fundamental-adjoint action with arbitrary real adjoint coupling.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory
open scoped BigOperators Matrix
open Ginibre SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The independent Z2 gauge variables on precisely the existing oriented
positive links. Boolean addition is xor in Mathlib's Boolean ring. -/
abbrev CenterConfig (L : Fin 4 → ℕ) := Multiplicative (Link4D L → Bool)

/-- The true Z2 plaquette character, preserving repeated boundary
occurrences on short tori via the existing mod-two boundary incidence. -/
def faceCharacter (p : Plaquette4D L) : CenterConfig L →* ℝ where
  toFun s := sign (boundarySign s.toAdd p)
  map_one' := rfl
  map_mul' s t := by
    change sign (boundarySign (fun e => s.toAdd e ^^ t.toAdd e) p) = _
    simp only [boundarySign, sign_xor]
    ring

private theorem faceCharacter_sign (p : Plaquette4D L) (s : CenterConfig L) :
    faceCharacter p s = 1 ∨ faceCharacter p s = -1 := by
  change sign (boundarySign s.toAdd p) = 1 ∨ sign (boundarySign s.toAdd p) = -1
  cases boundarySign s.toAdd p <;> simp

/-- Unnormalized counting partition function on the actual Z2 plaquette
lattice. Its twist ratios equal those for normalized counting Haar. -/
noncomputable def centerPartition (κ : ℝ) (t : Plaquette4D L → Bool) : ℝ :=
  Ginibre.partition faceCharacter (Ginibre.twist t fun _ => κ)

theorem centerPartition_pos (κ : ℝ) (t : Plaquette4D L → Bool) :
    0 < centerPartition κ t := Ginibre.partition_pos _ _

/-- The physical Wilson partition with an additional center-invariant density
on the very same SU(2) configuration space. -/
noncomputable def weightedPartition (β : ℝ) (t : Plaquette4D L → Bool)
    (D : GaugeConfig 2 L → ℝ) : ℝ :=
  ∫ U, D U * twistedWeight β t U ∂configHaar 2 L

theorem weightedPartition_pos (β : ℝ) (t : Plaquette4D L → Bool)
    (D : GaugeConfig 2 L → ℝ) (hD : Continuous D) (hpos : ∀ U, 0 < D U) :
    0 < weightedPartition β t D := by
  have h (U : GaugeConfig 2 L) : 0 < D U * twistedWeight β t U :=
    mul_pos (hpos U) (Real.exp_pos _)
  have hi := (hD.mul (continuous_twistedWeight β t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [weightedPartition, integral_pos_iff_support_of_nonneg (fun U => (h U).le) hi]
  have hs : Function.support (fun U => D U * twistedWeight β t U) = Set.univ := by
    ext U
    simp [Function.mem_support, (h U).ne']
  rw [hs]
  simp

/-- The signed fundamental coupling in a fixed physical gauge configuration. -/
noncomputable def coupling (β : ℝ) (U : GaugeConfig 2 L) (p : Plaquette4D L) : ℝ :=
  β * halfTrace (plaquetteHolonomy U p)

theorem abs_coupling_le (β : ℝ) (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    |coupling β U p| ≤ |β| := by
  unfold coupling halfTrace
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  simpa using abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)

private theorem halfTrace_flip (b : Bool) (g : SUN 2) :
    halfTrace (flip b g) = sign b * halfTrace g := by
  cases b <;> simp [halfTrace]

private theorem weight_center_expansion (β : ℝ) (t : Plaquette4D L → Bool)
    (s : CenterConfig L) (U : GaugeConfig 2 L) :
    twistedWeight β t (flipConfig s.toAdd U) =
      Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) *
        Real.exp (∑ p : Plaquette4D L, Ginibre.twist t (coupling β U) p * faceCharacter p s) := by
  rw [twistedWeight_flipConfig, twistedWeight, ← Real.exp_add]
  congr 1
  simp_rw [show ∀ (b : Bool) (g : SUN 2), (flip b g).1.trace.re / 2 =
      sign b * halfTrace g from halfTrace_flip, sign_xor]
  have he : β * (∑ p : Plaquette4D L, sign (t p) *
      sign (boundarySign s.toAdd p) * halfTrace (plaquetteHolonomy U p)) =
      ∑ p : Plaquette4D L, Ginibre.twist t (coupling β U) p * faceCharacter p s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change β * (sign (t p) * sign (boundarySign s.toAdd p) * halfTrace (plaquetteHolonomy U p)) =
      sign (t p) * (β * halfTrace (plaquetteHolonomy U p)) * sign (boundarySign s.toAdd p)
    ring
  rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, he]
  ring

/-- The finite center average of the genuine gauge partition, without changing
the Haar configuration or assuming that the resulting couplings have one sign. -/
theorem weightedPartition_center_average (β : ℝ) (t : Plaquette4D L → Bool)
    (D : GaugeConfig 2 L → ℝ) (hD : Continuous D)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U) :
    (Fintype.card (CenterConfig L) : ℝ) * weightedPartition β t D =
      ∫ U, D U * Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) *
        Ginibre.partition faceCharacter (Ginibre.twist t (coupling β U)) ∂configHaar 2 L := by
  classical
  let f (s : CenterConfig L) (U : GaugeConfig 2 L) :=
    D U * twistedWeight β t (flipConfig s.toAdd U)
  have hshift (s : CenterConfig L) : (∫ U, f s U ∂configHaar 2 L) = weightedPartition β t D := by
    let c : GaugeConfig 2 L := fun e => signElement (s.toAdd e)
    have he (U : GaugeConfig 2 L) : f s U = (fun V => D V * twistedWeight β t V) (c*U) := by
      change D U * twistedWeight β t (flipConfig s.toAdd U) =
        D (flipConfig s.toAdd U) * twistedWeight β t (flipConfig s.toAdd U)
      rw [hinv]
    simp_rw [he]
    exact integral_mul_left_eq_self (fun V => D V * twistedWeight β t V) c
  have hi (s : CenterConfig L) : Integrable (f s) (configHaar 2 L) := by
    have hc : Continuous (f s) := by
      unfold f
      simp_rw [twistedWeight_flipConfig]
      exact hD.mul (continuous_twistedWeight _ _)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∑ s : CenterConfig L, ∫ U, f s U ∂configHaar 2 L := by
      simp_rw [hshift, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ∫ U, ∑ s : CenterConfig L, f s U ∂configHaar 2 L :=
      (integral_finsetSum _ fun s _ => hi s).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro U
      unfold f Ginibre.partition
      simp_rw [weight_center_expansion, ← mul_assoc]
      rw [Finset.mul_sum]

private theorem continuous_centerPartition_coupling (β : ℝ) (t : Plaquette4D L → Bool) :
    Continuous (fun U => Ginibre.partition faceCharacter (Ginibre.twist t (coupling β U))) := by
  unfold Ginibre.partition Ginibre.twist coupling
  exact continuous_finsetSum _ fun s _ => Real.continuous_exp.comp
    (continuous_finsetSum _ fun p _ => (continuous_const.mul
      (continuous_const.mul (continuous_halfTrace.comp (continuous_plaquetteHolonomy p)))).mul continuous_const)

/-- The exact cross-multiplied vortex domination inequality, valid for every
real fundamental coupling and every nonnegative continuous center-invariant
additional density. This is the all-coupling physical Ginibre comparison. -/
theorem weightedPartition_ginibre (β : ℝ) (t : Plaquette4D L → Bool)
    (D : GaugeConfig 2 L → ℝ) (hD : Continuous D) (hn : ∀ U, 0 ≤ D U)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U) :
    weightedPartition β (fun _ => false) D * centerPartition |β| t ≤
      weightedPartition β t D * centerPartition |β| (fun _ => false) := by
  let M : ℝ := Fintype.card (CenterConfig L)
  have hM : 0 < M := by
    unfold M
    exact_mod_cast Fintype.card_pos (α := CenterConfig L)
  apply (le_of_mul_le_mul_left _ hM)
  rw [← mul_assoc, ← mul_assoc, weightedPartition_center_average β _ D hD hinv,
    weightedPartition_center_average β _ D hD hinv, ← integral_mul_const, ← integral_mul_const]
  apply integral_mono
  · exact ((hD.mul continuous_const).mul (continuous_centerPartition_coupling β _)).mul_const _ |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((hD.mul continuous_const).mul (continuous_centerPartition_coupling β _)).mul_const _ |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro U
    have h := Ginibre.partition_ginibre faceCharacter faceCharacter_sign (coupling β U)
      (fun _ => |β|) (abs_coupling_le β U) t
    have e (J : Plaquette4D L → ℝ) : Ginibre.twist (fun _ => false) J = J := by
      funext p; simp [Ginibre.twist]
    simp only [centerPartition,e]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h
      (mul_nonneg (hn U) (Real.exp_pos _).le)

/-- The actual logarithmic free energy of the weighted Wilson center twist
is bounded above by that of the pure ferromagnetic Z2 lattice gauge model. -/
theorem weightedVortex_ginibre (β : ℝ) (t : Plaquette4D L → Bool)
    (D : GaugeConfig 2 L → ℝ) (hD : Continuous D) (hp : ∀ U, 0 < D U)
    (hinv : ∀ (s : Link4D L → Bool) U, D (flipConfig s U) = D U) :
    -Real.log (weightedPartition β t D / weightedPartition β (fun _ => false) D) ≤
      -Real.log (centerPartition |β| t / centerPartition |β| (fun _ => false)) := by
  have hz := weightedPartition_pos β (fun _ => false) D hD hp
  have htz := centerPartition_pos (L := L) |β| (fun _ => false)
  have hr := (div_le_div_iff₀ htz hz).mpr (by
    simpa [mul_comm] using weightedPartition_ginibre β t D hD (fun U => (hp U).le) hinv)
  exact neg_le_neg (Real.log_le_log (div_pos (centerPartition_pos _ _) htz) hr)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
