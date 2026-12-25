module

public import TruthMines.Results.TotallyRealFiniteFold.SquareClasses
public import TruthMines.Results.TotallyRealFiniteFold.HeightWindow
public import TruthMines.Core.NumberTheory.SingleFold.Rank

/-!
# The translation test over number fields

For the curve `y² = x³ - 25x`, use the three square classes attached to the
rational roots. Keeping all three also handles fields where a nonzero point
of order two has a half. No rank computation over the extension is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory.SingleFold
open Descent NumberField
open WeierstrassCurve.Affine.Point hiding map_zero

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

local notation "ι" => algebraMap (𝓞 K) K

private theorem finite_direction (e : 𝓞 K) (he : (ι e) ^ 3 - 25 * ι e = 0)
    (hb : 3 * (ι e) ^ 2 - 25 ≠ 0) : (Set.range (alpha (ι e) he hb)).Finite := by
  have he' : (3 * e ^ 2 - 25 : 𝓞 K) ≠ 0 := by
    intro h
    exact hb (by simpa [map_ofNat] using congrArg ι h)
  have h := cubic_classes (3 * e) (3 * e ^ 2 - 25) he'
  let d := 3 * (ι e) ^ 2 - 25
  apply (((h.insert (classOf d)).insert 1).image Additive.ofMul).subset
  rintro _ ⟨P, rfl⟩
  refine ⟨classOf (alphaVal e P), ?_, rfl⟩
  cases P with
  | zero => exact Or.inl (by change classOf (1 : K) = 1; exact classOf_one)
  | some x y hp =>
    right
    rw [alphaVal_some, adjusted]
    split_ifs with hx
    · exact Or.inl rfl
    right
    refine ⟨x - (ι e), y, hx, ?_, rfl⟩
    push_cast
    change y ^ 2 = (x - (ι e)) * ((x - (ι e)) ^ 2 +
      3 * (ι e) * (x - (ι e)) + (3 * (ι e) ^ 2 - 25))
    linear_combination equation hp + he

private def labels (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    (curve K).Point →+ Additive (Classes K) × Additive (Classes K) × Additive (Classes K) :=
  (alpha 0 (by norm_num) (by norm_num)).prod
    ((alpha 5 (by norm_num) (by norm_num)).prod (alpha (-5) (by norm_num) (by norm_num)))

private lemma finite_labels : (Set.range (labels K)).Finite := by
  have h0 := finite_direction (0 : 𝓞 K) (by norm_num) (by norm_num)
  have hp := finite_direction (5 : 𝓞 K) (by norm_num [map_ofNat]) (by norm_num [map_ofNat])
  have hn := finite_direction (-5 : 𝓞 K) (by norm_num [map_ofNat]) (by norm_num [map_ofNat])
  simp only [map_zero, map_neg, map_ofNat] at h0 hp hn
  apply (h0.prod (hp.prod hn)).subset
  rintro _ ⟨P, rfl⟩
  exact ⟨⟨P, rfl⟩, ⟨P, rfl⟩, ⟨P, rfl⟩⟩

private lemma half_of_labels_zero (P : (curve K).Point) (hp : labels K P = 0) :
    ∃ Q : (curve K).Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, by simp only [← zero_def, smul_zero]⟩
  | some x y h =>
    have sq (e : K) (hc : classOf (adjusted (3 * e ^ 2 - 25) (x - e)) = 1) :
        IsSquare (x - e) := by
      by_cases hx : x - e = 0
      · rw [hx]; exact IsSquare.zero
      exact (classOf_eq_one_iff hx).mp (by simpa only [adjusted, ite_eq_right hx] using hc)
    have h0 := sq 0 (congrArg Prod.fst hp)
    have h5 := sq 5 (congrArg (fun z => z.2.1) hp)
    have hn := sq (-5) (congrArg (fun z => z.2.2) hp)
    exact exists_half_of_squares h (by simpa using h0) h5 (by simpa using hn)

theorem finite_mod_two (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    ∃ F : Finset (curve K).Point, ∀ P, ∃ R ∈ F, ∃ Q, P = R + (2 : ℕ) • Q := by
  classical
  have : Finite (Set.range (labels K)) := finite_labels.to_subtype
  choose r hr using (fun a : Set.range (labels K) => a.property)
  let S := Set.finite_range r
  refine ⟨S.toFinset, ?_⟩
  intro P
  let a : Set.range (labels K) := ⟨labels K P, P, rfl⟩
  have hz : labels K (P - r a) = 0 := by rw [map_sub, hr]; exact sub_self (labels K P)
  obtain ⟨Q, hq⟩ := half_of_labels_zero _ hz
  exact ⟨r a, S.mem_toFinset.mpr ⟨a, rfl⟩, Q, by rw [hq]; abel⟩

/-- The extension of scalars on points preserves the normalized
projective coordinate. -/
theorem lift_rational_points (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    ∃ f : (curve ℚ).Point →+ (curve K).Point, Function.Injective f ∧
      ∀ P i, (f P).xRep i = (algebraMap ℚ K) (P.xRep i) := by
  let W := (curve ℚ)
  have he : WeierstrassCurve.baseChange W K = curve K := by
    simp [W, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hq : WeierstrassCurve.baseChange W ℚ = curve ℚ := by
    simp [W, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h : ∃ f : WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange W ℚ) →+
      WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange W K), Function.Injective f ∧
        ∀ P i, (f P).xRep i = (algebraMap ℚ K) (P.xRep i) := by
    refine ⟨baseChange (W' := W) ℚ K, map_injective (Algebra.ofId ℚ K), ?_⟩
    rintro (_ | ⟨x, y, hx⟩) i <;> fin_cases i <;>
      simp [baseChange, WeierstrassCurve.Affine.Point.map, xRep]
  rwa [he, hq] at h

/-- Uniform height test with a rational point available at every scale. -/
theorem elliptic_test (K : Type*) [Field K] [NumberField K] [DecidableEq K] :
    ∃ (S : Finset (curve K).Point) (a C : ℝ), 0 < a ∧ 1 ≤ C ∧
      (∀ (P : (curve K).Point) (t : ℝ), 0 ≤ t →
        (∀ Q ∈ S, (P + Q).naiveHeight ≤ P.naiveHeight + t) →
        P.naiveHeight ≤ (C + t) ^ 2) ∧
      ∀ n : ℕ, ∃ P : (curve K).Point,
        (∃ R : (curve ℚ).Point, ∀ i, P.xRep i = (algebraMap ℚ K) (R.xRep i)) ∧
        a * n ^ 2 - C ≤ P.naiveHeight ∧
        ∀ Q ∈ S, (P + Q).naiveHeight ≤ P.naiveHeight + C * (n + 1) := by
  obtain ⟨f, hf, hx⟩ := lift_rational_points K
  let G := ValuationRank.G
  have hg : (Set.range fun n : ℕ => n • f G).Infinite := by
    apply (Set.infinite_range_of_injective (hf.comp ValuationRank.dyadic_injective)).mono
    rintro _ ⟨n, rfl⟩
    exact ⟨2 ^ n, (map_nsmul f (2 ^ n) G).symm⟩
  have hz : (0 : (curve K).Point).naiveHeight = 0 := by
    rw [naiveHeight_eq_logHeight, xRep_zero, Height.logHeight_swap,
      ← Height.logHeight₁_eq_logHeight]
    simp
  obtain ⟨S, a, C, ha, hc, htest, hscale⟩ :=
    height_window naiveHeight hz (fun P => by rw [naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
      (WeierstrassCurve.Affine.approx_parallelogram_law (curve K))
      (finite_mod_two K) (f G) hg
  refine ⟨S, a, C, ha, hc, htest, fun n => ⟨n • f G, ⟨n • G, ?_⟩, hscale n⟩⟩
  rw [← map_nsmul]
  exact hx _

end TruthMines.Results.TotallyRealFiniteFold
