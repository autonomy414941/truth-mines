module

public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TruthMines.Core.NumberTheory.Arith.Thesis.Psi

/-!
# Conductor of the trace character and local self-dual mass

Tate, *Fourier analysis in number fields and Hecke's zeta-functions*,
§2.2, Lemma 2.2.3 and the normalization preceding Theorem 2.2.2.
The global fractional trace-dual is compared with the native finite
completion balls, and the ordinary absolute norm of the different
computes the product of finite integral Haar masses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Pointwise ENNReal

namespace TruthMines.Core.NumberTheory.Arith

open Thesis

variable {K : Type*} [Field K] [NumberField K]

local notation "codifferent(" K ")" => FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)

private theorem finite_diag_psi_prod (x : K) :
    (∏ᶠ v : FinPlace K, (Place.fin v).psi (algebraMap K (Place.fin v).Completion x)) =
      phase (-(Algebra.trace ℚ K x : ℝ)) := by
  apply prod_psiFin (Adele.eventually_norm_le_fin (algebraMap K (Adele K) x))
  intro v
  simp

private theorem phase_neg_trace_eq_one_of_mem_codifferent {x : K}
    (hx : x ∈ codifferent(K)) (y : 𝓞 K) :
    phase (-(Algebra.trace ℚ K (x * (y : K)) : ℝ)) = 1 := by
  have hy : (y : K) ∈ (1 : FracIdeal K) :=
    (FractionalIdeal.mem_one_iff _).mpr ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := (FractionalIdeal.mem_dual (by exact one_ne_zero)).mp hx _ hy
  rw [Algebra.traceForm_apply] at hn
  apply (phase_eq_one _).mpr
  refine ⟨-n, ?_⟩
  have hnr : ((algebraMap ℤ ℚ n : ℚ) : ℝ) = (Algebra.trace ℚ K (x * (y : K)) : ℝ) :=
    congrArg (fun q : ℚ => (q : ℝ)) hn
  simpa using congrArg Neg.neg hnr.symm

private theorem map_mem_dualBall_of_mem_codifferent {x : K} (hx : x ∈ codifferent(K)) (w : FinPlace K) :
    algebraMap K (Place.fin w).Completion x ∈ (Place.fin w).dualBall := by
  intro y hy
  let X (v : FinPlace K) : (Place.fin v).Completion := algebraMap K _ x
  let s : Set (FinPlace K) := {v | ¬ ‖X v‖ ≤ 1} ∪ {w}
  have hs : s.Finite :=
    (eventually_cofinite.mp (Adele.eventually_norm_le_fin
      (algebraMap K (Adele K) x))).union (Set.finite_singleton w)
  have hw : w ∈ s := Or.inr rfl
  let a : ∀ v : FinPlace K, (Place.fin v).Completion := Pi.single w y
  have hA (v : FinPlace K) (hv : v ∈ s) : ‖a v‖ ≤ 1 := by
    by_cases h : v = w
    · subst v
      simpa [a] using hy
    · simp [a, Pi.single_eq_of_ne h]
  let ε (v : FinPlace K) := (max 1 ‖X v‖)⁻¹
  have hpos (v : FinPlace K) : 0 < max 1 ‖X v‖ :=
    zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨b, hb⟩ := FinPlace.approx_integer_set hs a hA
    (ε := ε) (fun v _ => inv_pos.mpr (hpos v))
  let B (v : FinPlace K) : (Place.fin v).Completion := algebraMap K _ (b : K)
  have hsmall (v : FinPlace K) (hv : v ∈ s) : ‖X v * (B v - a v)‖ ≤ 1 := by
    calc
      ‖X v * (B v - a v)‖ = ‖X v‖ * ‖B v - a v‖ := norm_mul _ _
      _ ≤ max 1 ‖X v‖ * ε v :=
        mul_le_mul (le_max_right _ _) (hb v hv).le (norm_nonneg _) (hpos v).le
      _ = 1 := mul_inv_cancel₀ (hpos v).ne'
  let Y : Adele K := Adele.single (Place.fin w) (X w * y)
  have hYa (v : FinPlace K) : Y (Place.fin v) = X v * a v := by
    by_cases hvw : v = w
    · subst v
      simp [Y, a]
    · have hplaces : Place.fin v ≠ Place.fin w := fun h => hvw (Place.fin_injective h)
      simp [Y, a, Pi.single_eq_of_ne hvw, Adele.single_ne hplaces]
  have hCong : Congruent (x * (b : K)) (fun v => Y (Place.fin v)) := by
    intro v
    change ‖algebraMap K (Place.fin v).Completion (x * (b : K)) - Y (Place.fin v)‖ ≤ 1
    rw [map_mul, hYa]
    change ‖X v * B v - X v * a v‖ ≤ 1
    rw [← mul_sub]
    by_cases hv : v ∈ s
    · exact hsmall v hv
    · have hvw : v ≠ w := fun e => hv (Or.inr e)
      have hX : ‖X v‖ ≤ 1 := not_not.mp (fun hn => hv (Or.inl hn))
      have hB : ‖B v‖ ≤ 1 := Adele.finIntegral_diag b v
      have hprod : ‖X v‖ * ‖B v‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hX (norm_nonneg (B v))).trans (by simpa using hB)
      simpa [a, Pi.single_eq_of_ne hvw, norm_mul] using hprod
  have hz : Adele.archPart Y = 0 := by
    funext v
    change Adele.single (Place.fin w) (X w * y) (Place.inf v) = 0
    exact Adele.single_ne (by simp) _
  have hq := Adele.psi_of_congruent Y (x * (b : K)) hCong
  change Adele.psi (Adele.single (Place.fin w) (X w * y)) = _ at hq
  have hz0 : ArchPart.tr (0 : ArchPart K) = 0 := by simp [ArchPart.tr]
  rw [Adele.psi_single, hz, hz0, zero_sub] at hq
  exact hq.trans (phase_neg_trace_eq_one_of_mem_codifferent hx b)

private theorem mem_codifferent_of_map_mem_dualBall {x : K}
    (hx : ∀ w : FinPlace K, algebraMap K (Place.fin w).Completion x ∈ (Place.fin w).dualBall) :
    x ∈ codifferent(K) := by
  refine (FractionalIdeal.mem_dual (by exact one_ne_zero)).mpr fun y hy => ?_
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hy
  have hOne (v : FinPlace K) :
      (Place.fin v).psi (algebraMap K (Place.fin v).Completion (x * (b : K))) = 1 := by
    rw [map_mul]
    exact hx v _ (Adele.finIntegral_diag b v)
  have hprod := finite_diag_psi_prod (x * (b : K))
  simp only [hOne, finprod_one] at hprod
  obtain ⟨n, hn⟩ := (phase_eq_one _).mp hprod.symm
  refine ⟨-n, ?_⟩
  rw [Algebra.traceForm_apply]
  have hn' : ((-n : ℤ) : ℝ) = (Algebra.trace ℚ K (x * (b : K)) : ℝ) := by
    simpa using congrArg Neg.neg hn.symm
  exact_mod_cast hn'

/-- The conductor of the authentic finite local trace character is the
completed absolute codifferent, with no unramifiedness hypothesis. -/
theorem dualBall_eq_codifferent_radius (w : FinPlace K) :
    (Place.fin w).dualBall = Metric.closedBall 0 (w.radius (codifferent(K))) := by
  obtain ⟨u, hu⟩ := Place.exists_dual_radius w
  rw [hu]
  suffices hn : ‖(u : (Place.fin w).Completion)‖ = w.radius (codifferent(K)) by rw [hn]
  apply le_antisymm
  · let a : ∀ v : FinPlace K, (Place.fin v).Completion := Pi.single w (u : (Place.fin w).Completion)
    let ε (_ : FinPlace K) := ‖(u : (Place.fin w).Completion)‖
    have hε : 0 < ε w := norm_pos_iff.mpr u.ne_zero
    obtain ⟨b, hb, hc⟩ := FinPlace.approx_set (Set.finite_singleton w) a
      (ε := ε) (by simpa using hε)
    have hnear : ‖algebraMap K (Place.fin w).Completion b - (u : (Place.fin w).Completion)‖ <
        ‖(u : (Place.fin w).Completion)‖ := by
      simpa [a, ε] using hb w (Set.mem_singleton w)
    have hdist := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnear.ne
    rw [sub_add_cancel, max_eq_right hnear.le] at hdist
    have hb' : b ∈ codifferent(K) := mem_codifferent_of_map_mem_dualBall fun v => by
      by_cases h : v = w
      · subst v
        rw [hu]
        simp [Metric.mem_closedBall, dist_zero_right, hdist]
      · apply Place.closedBall_subset_dualBall v
        rw [Metric.mem_closedBall, dist_zero_right, Place.norm_algebraMap]
        exact hc v (by simpa using h)
    rw [← hdist, Place.norm_algebraMap]
    exact w.abv_le_radius hb'
  · obtain ⟨b, hb, hEq⟩ := w.exists_abv_eq_radius (codifferent(K))
    have h := map_mem_dualBall_of_mem_codifferent hb w
    rw [hu, Metric.mem_closedBall, dist_zero_right, Place.norm_algebraMap] at h
    change w.abv b ≤ ‖(u : (Place.fin w).Completion)‖ at h
    rwa [hEq] at h

/-- The square of the self-dual integral local mass is the inverse local
module of a generator of the completed codifferent. -/
theorem finiteSelfDualMass_square_eq_codifferent (v : FinPlace K) :
    ((Place.fin v).dx.real (Metric.closedBall 0 1)) ^ 2 = (v.radius (codifferent(K)))⁻¹ ^ v.deg := by
  let F := (Place.fin v).Completion
  let r := v.radius (codifferent(K))
  have hI : codifferent(K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero)
  have hr : 0 < r := v.radius_pos hI
  obtain ⟨a, ha⟩ : ∃ a : F, ‖a‖ = r := by
    change ∃ a : (Place.fin v).Completion, ‖a‖ = v.radius (codifferent(K))
    rw [v.radius_eq hI]
    exact v.exists_norm_eq_step_zpow _
  have ha' : 0 < ‖a‖ := by simpa [ha] using hr
  let u : Fˣ := Units.mk0 a (norm_pos_iff.mp ha')
  have hU : ‖(u : F)‖ = r := ha
  have hs : u • Metric.closedBall (0 : F) 1 = Metric.closedBall 0 r := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_closedBall, dist_zero_right,
      Metric.mem_closedBall, dist_zero_right, Units.smul_def, Units.val_inv_eq_inv_val,
      smul_eq_mul, norm_mul, norm_inv, hU, ← div_eq_inv_mul, div_le_iff₀ hr, one_mul]
  let μ := (Place.fin v).dx
  have hm := Place.dx_dualBall v
  change (μ (Metric.closedBall 0 1)).toReal * (μ (Place.fin v).dualBall).toReal = 1 at hm
  rw [dualBall_eq_codifferent_radius, ← hs, Place.dx_smul, ENNReal.toReal_mul,
    Place.moduleCharacter_def, Place.deg_fin, hU, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hm
  rw [inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero v.deg hr.ne')
  rw [inv_mul_cancel₀ (pow_ne_zero v.deg hr.ne')]
  change (μ (Metric.closedBall 0 1)).toReal ^ 2 * r ^ v.deg = 1
  calc
    _ = (μ (Metric.closedBall 0 1)).toReal * (r ^ v.deg * (μ (Metric.closedBall 0 1)).toReal) := by ring
    _ = 1 := hm

/-- The absolute norm of the actual codifferent is the reciprocal of the
absolute field discriminant. -/
private theorem absNorm_codifferent (K : Type*) [Field K] [NumberField K] :
    (FractionalIdeal.absNorm (codifferent(K)) : ℝ) = |(discr K : ℝ)|⁻¹ := by
  have h : (differentIdeal ℤ (𝓞 K) : FracIdeal K) = (codifferent(K))⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  have h' := congrArg Inv.inv h
  rw [inv_inv] at h'
  rw [← h', map_inv₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_natCast,
    NumberField.absNorm_differentIdeal K, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- The product of self-dual finite integral masses has square
(1/|d_K|), computed from the actual local trace-character conductors. -/
theorem finiteLocalSelfDualProduct_square_eq_inv_discriminant
    (K : Type*) [Field K] [NumberField K] :
    (∏ᶠ v : FinPlace K, (Place.fin v).dx.real (Place.fin v).subring) ^ 2 =
      |(discr K : ℝ)|⁻¹ := by
  let m (v : FinPlace K) := (Place.fin v).dx.real (Place.fin v).subring
  have he : ∀ᶠ v : FinPlace K in cofinite, (Place.fin v).dx (Place.fin v).subring = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K))
  have hm : Function.HasFiniteMulSupport m := eventually_cofinite.mp
    (he.mono fun v hv => by
      change ((Place.fin v).dx (Place.fin v).subring).toReal = 1
      rw [hv, ENNReal.toReal_one])
  have hI : codifferent(K) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ
    (show (1 : FracIdeal K) ≠ 0 from one_ne_zero)
  change (∏ᶠ v : FinPlace K, m v) ^ 2 = _
  rw [finprod_pow hm, ← absNorm_codifferent K, FinPlace.absNorm_eq_finprod hI]
  apply finprod_congr
  intro v
  have heq : ((Place.fin v).subring : Set (Place.fin v).Completion) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ (Place.fin v).subring ↔ x ∈ Metric.closedBall 0 1
    rw [Place.mem_subring_fin, Metric.mem_closedBall, dist_zero_right]
  simpa only [m, heq] using finiteSelfDualMass_square_eq_codifferent v

/-- The square of the actual normalized local mass is the residue
cardinality to minus the absolute different exponent. -/
theorem finiteSelfDualMass_square_eq_residueCard_zpow (v : FinPlace K) :
    ((Place.fin v).dx.real (Metric.closedBall 0 1)) ^ 2 =
      (v.asIdeal.absNorm : ℝ) ^
        (- FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FracIdeal K)) := by
  let I : FracIdeal K := FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)
  let D : FracIdeal K := (differentIdeal ℤ (𝓞 K) : FracIdeal K)
  let d : ℤ := FractionalIdeal.count K v D
  have hI : I ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ (by exact one_ne_zero)
  have hD : D = I⁻¹ := coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
  have hID : I = D⁻¹ := by rw [hD, inv_inv]
  have hc : FractionalIdeal.count K v I = -d := by
    rw [hID, FractionalIdeal.count_inv]
  rw [finiteSelfDualMass_square_eq_codifferent]
  change (v.radius I)⁻¹ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-d)
  rw [v.radius_eq hI, hc, neg_neg]
  have hswap : (v.step ^ d) ^ v.deg = (v.step ^ v.deg) ^ d := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm d, zpow_mul, zpow_natCast]
  rw [inv_pow, hswap, ← zpow_neg, v.step_pow_deg]


end TruthMines.Core.NumberTheory.Arith
