module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.DegenerateErgoregionKillingExtension.CollarNullConvexity
public import TruthMines.DegenerateErgoregionKillingExtension.GeodesicCompleteness4
public import TruthMines.DegenerateErgoregionKillingExtension.LocalKillingCarleman4
public import TruthMines.DegenerateErgoregionKillingExtension.PeriodicKillingGluing4

/-!
# Circularity, Geroch Quotient & Optical Metrics, and Uniform Complete-Orbit Bounds under `NT`

Formalizes Section 3 (together with Geroch quotient formulas `(2.15)–(2.21)`) of Radu
(`arXiv:2609.23872v3`, pages 10–11 and 22–30) on any smooth (`C^∞`, non-analytic) 4D stationary
Einstein pure-vacuum exterior `S : RotatingDegenerateVacuumExterior4` carrying a validated
degenerate (`κ = 0`) collar convexity package `P : DegenerateCollarConvexityPackage4 S`:

1. **Temporal Function Shift Equivariance & Causal Separation**: From `T(ϑ) = 1` and
   `g⁻¹(dϑ, dϑ) < 0` on `E = ℝ × S.Q`, `ϑ(t, q) = t + ϑ(0, q)`, `dϑ` is `T`-invariant, and
   `dϑ(w) ≠ 0` on every nonzero `g`-causal vector `w`, with uniform positive lower bound over
   Euclidean-unit causal vectors on compact subsets `K ⊆ S.Q`.
2. **Geroch's Conformally Rescaled Quotient Metric `h` on `Q_+ = {q ∈ S.Q | g(T, T)(0, q) > 0}`**:
   `(π^* h)(X, Y) = g(T, T) g(X, Y) - g(T, X) g(T, Y)` has 3D Lorentzian signature `(-, +, +)` on
   `Q_+`, satisfies `h(Z_3, Z_3) = -W[T, Z]`, equates stationary `T`-orthogonal null Hessians
   `D²(f_3 ∘ π)(X, X) = Hess_h f_3(dπ X, dπ X)` (`(2.18)`), and identifies `T`-orthogonal null
   geodesics in `ℝ × Q_+` with reparametrized `h`-null geodesics in `Q_+` (`(2.19)–(2.20)`).
3. **Axis-Evaluated Circularity, Nonvanishing Orbit Area `W[T, Z] > 0`, and Axis Exclusion**
   (Radu Lemma 3.1): On any connected open `W ⊆ S.Q` containing `P.C_plus` with an effective
   `2π`-periodic `T`-commuting Killing flow `(Z, Φ)` agreeing with `S.Z_col` on `ℝ × P.C_plus`,
   both Papapetrou–Carter circularity 4-forms vanish, `Z(ψ) = 0`, `g(Z, Z) > 0` and `W[T, Z] > 0`
   wherever `Z ≠ 0`, `{Z = 0} ∩ {g(T, T) > 0} = ∅`, and `∇^h_X Z_3 = (X log ρ) Z_3 -
   h(X, Z_3) ∇^h log ρ` (`(3.34)`).
4. **Euclidean-Arclength `T`-Orthogonal Null Geodesic Continuation and Compact Length Bound**
   (Radu Lemma 3.3) and **Uniform `C¹` Complete-Orbit Bounds on `Z_3 / ρ` and `d log ρ`**
   (Radu Proposition 3.4).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. Lorentzian causal cone separation and temporal function shift equivariance -/

/-- In any 4D Lorentzian inner product space `(ℝ⁴, M)` (`IsLorentzianMatrix4 M`), if `V` is
timelike (`quadForm4 M V < 0`) and `w` is causal (`quadForm4 M w ≤ 0`) with `bilinForm4 M V w = 0`,
then `w = 0`. -/
lemma eq_zero_of_timelike_orth_causal4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {V w : Vec4} (hV : quadForm4 M V < 0) (hw : quadForm4 M w ≤ 0)
    (horth : bilinForm4 M V w = 0) :
    w = 0 := by
  obtain ⟨t₀, ht₀_norm, ht₀_pos⟩ := hM.timelike_split
  let α : ℝ := -bilinForm4 M t₀ V
  let u₀ : Vec4 := V - α • t₀
  have hu₀_orth : bilinForm4 M t₀ u₀ = 0 := by
    dsimp only [u₀, α]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 M t₀ V - (-bilinForm4 M t₀ V) * quadForm4 M t₀ = 0
    rw [ht₀_norm]; ring
  have hV_split : V = α • t₀ + u₀ := by dsimp [u₀]; abel
  have hV_quad : quadForm4 M V = -α ^ 2 + quadForm4 M u₀ := by
    conv_lhs => rw [hV_split]
    unfold quadForm4
    rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_symm hM.symm u₀ t₀, hu₀_orth]
    change α * (α * quadForm4 M t₀) + α * 0 + (α * 0 + quadForm4 M u₀) =
      -α ^ 2 + quadForm4 M u₀
    rw [ht₀_norm]; ring
  have hu₀_nonneg : 0 ≤ quadForm4 M u₀ := by
    by_cases hu0 : u₀ = 0
    · rw [hu0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos u₀ hu₀_orth hu0)
  have hα_sq_gt : quadForm4 M u₀ < α ^ 2 := by linarith [hV, hV_quad]
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα_sq_gt; nlinarith [hu₀_nonneg]
  let β : ℝ := -bilinForm4 M t₀ w
  let v : Vec4 := w - β • t₀
  have hv_orth : bilinForm4 M t₀ v = 0 := by
    dsimp only [v, β]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 M t₀ w - (-bilinForm4 M t₀ w) * quadForm4 M t₀ = 0
    rw [ht₀_norm]; ring
  have hw_split : w = β • t₀ + v := by dsimp [v]; abel
  have hw_quad : quadForm4 M w = -β ^ 2 + quadForm4 M v := by
    conv_lhs => rw [hw_split]
    unfold quadForm4
    rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_symm hM.symm v t₀, hv_orth]
    change β * (β * quadForm4 M t₀) + β * 0 + (β * 0 + quadForm4 M v) =
      -β ^ 2 + quadForm4 M v
    rw [ht₀_norm]; ring
  have hv_nonneg : 0 ≤ quadForm4 M v := by
    by_cases hv0 : v = 0
    · rw [hv0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos v hv_orth hv0)
  have hv_le_β : quadForm4 M v ≤ β ^ 2 := by linarith [hw, hw_quad]
  have horth_expand : -α * β + bilinForm4 M u₀ v = 0 := by
    have h := horth
    rw [hV_split, hw_split, bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_symm hM.symm u₀ t₀, hu₀_orth, hv_orth] at h
    change α * (β * quadForm4 M t₀) + α * 0 + (β * 0 + bilinForm4 M u₀ v) = 0 at h
    rw [ht₀_norm] at h; linarith
  have hcs : (bilinForm4 M u₀ v) ^ 2 ≤ quadForm4 M u₀ * quadForm4 M v := by
    by_cases hv0 : v = 0
    · rw [hv0]
      have hb0 : bilinForm4 M u₀ 0 = 0 := by unfold bilinForm4; simp
      have hq0 : quadForm4 M 0 = 0 := by unfold quadForm4 bilinForm4; simp
      rw [hb0, hq0]; norm_num
    · have hqv_pos : 0 < quadForm4 M v := ht₀_pos v hv_orth hv0
      let c : ℝ := bilinForm4 M u₀ v / quadForm4 M v
      let z : Vec4 := u₀ - c • v
      have hz_orth : bilinForm4 M t₀ z = 0 := by
        dsimp [z]
        rw [bilinForm4_sub_right, bilinForm4_smul_right, hu₀_orth, hv_orth, mul_zero, sub_zero]
      have hz_nonneg : 0 ≤ quadForm4 M z := by
        by_cases hz0 : z = 0
        · rw [hz0]; unfold quadForm4 bilinForm4; simp
        · exact le_of_lt (ht₀_pos z hz_orth hz0)
      have hz_quad : quadForm4 M z =
          quadForm4 M u₀ - 2 * c * bilinForm4 M u₀ v + c ^ 2 * quadForm4 M v := by
        dsimp [z]
        rw [quadForm4_sub_smul hM.symm u₀ v c, bilinForm4_symm hM.symm v u₀]
      rw [hz_quad] at hz_nonneg
      have hmul := mul_le_mul_of_nonneg_right hz_nonneg (le_of_lt hqv_pos)
      dsimp only [c] at hmul
      have hsimpl :
          (quadForm4 M u₀ -
            2 * (bilinForm4 M u₀ v / quadForm4 M v) * bilinForm4 M u₀ v +
            (bilinForm4 M u₀ v / quadForm4 M v) ^ 2 * quadForm4 M v) * quadForm4 M v =
          quadForm4 M u₀ * quadForm4 M v - (bilinForm4 M u₀ v) ^ 2 := by
        field_simp [ne_of_gt hqv_pos]; ring
      linarith
  have hβ_zero : β = 0 := by
    by_contra hβ_ne
    have hβ_sq_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ_ne
    have h1 : α ^ 2 * β ^ 2 = (bilinForm4 M u₀ v) ^ 2 := by
      have : bilinForm4 M u₀ v = α * β := by linarith [horth_expand]
      rw [this]; ring
    have h2 : quadForm4 M u₀ * quadForm4 M v < α ^ 2 * β ^ 2 := by
      calc
        quadForm4 M u₀ * quadForm4 M v ≤ quadForm4 M u₀ * β ^ 2 :=
          mul_le_mul_of_nonneg_left hv_le_β hu₀_nonneg
        _ < α ^ 2 * β ^ 2 := mul_lt_mul_of_pos_right hα_sq_gt hβ_sq_pos
    linarith
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hqv_pos : 0 < quadForm4 M v := ht₀_pos v hv_orth hv_ne
    rw [hβ_zero] at hv_le_β
    linarith
  rw [hw_split, hβ_zero, hv_zero]; simp

/-- Convexity of the `t₀`-future timelike cone `{w ∈ ℝ⁴ | quadForm4 M w < 0 ∧ bilinForm4 M t₀ w < 0}`
around a unit timelike vector `t₀` (`quadForm4 M t₀ = -1`). -/
lemma timelike_future_cone_add4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {t₀ : Vec4} (ht₀_norm : quadForm4 M t₀ = -1)
    (ht₀_pos : ∀ u : Vec4, bilinForm4 M t₀ u = 0 → u ≠ 0 → 0 < quadForm4 M u)
    {w₁ w₂ : Vec4}
    (hw₁ : quadForm4 M w₁ < 0 ∧ bilinForm4 M t₀ w₁ < 0)
    (hw₂ : quadForm4 M w₂ < 0 ∧ bilinForm4 M t₀ w₂ < 0) :
    quadForm4 M (w₁ + w₂) < 0 ∧ bilinForm4 M t₀ (w₁ + w₂) < 0 := by
  let α₁ : ℝ := -bilinForm4 M t₀ w₁
  let α₂ : ℝ := -bilinForm4 M t₀ w₂
  have hα₁ : 0 < α₁ := neg_pos.mpr hw₁.2
  have hα₂ : 0 < α₂ := neg_pos.mpr hw₂.2
  let u₁ : Vec4 := w₁ - α₁ • t₀
  let u₂ : Vec4 := w₂ - α₂ • t₀
  have hu₁_orth : bilinForm4 M t₀ u₁ = 0 := by
    dsimp [u₁, α₁]; rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 M t₀ w₁ - (-bilinForm4 M t₀ w₁) * quadForm4 M t₀ = 0
    rw [ht₀_norm]; ring
  have hu₂_orth : bilinForm4 M t₀ u₂ = 0 := by
    dsimp [u₂, α₂]; rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 M t₀ w₂ - (-bilinForm4 M t₀ w₂) * quadForm4 M t₀ = 0
    rw [ht₀_norm]; ring
  have hq₁ : quadForm4 M w₁ = -α₁ ^ 2 + quadForm4 M u₁ := by
    have hs : w₁ = α₁ • t₀ + u₁ := by dsimp [u₁]; abel
    conv_lhs => rw [hs]
    unfold quadForm4
    rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_symm hM.symm u₁ t₀, hu₁_orth]
    change α₁ * (α₁ * quadForm4 M t₀) + α₁ * 0 + (α₁ * 0 + quadForm4 M u₁) =
      -α₁ ^ 2 + quadForm4 M u₁
    rw [ht₀_norm]; ring
  have hq₂ : quadForm4 M w₂ = -α₂ ^ 2 + quadForm4 M u₂ := by
    have hs : w₂ = α₂ • t₀ + u₂ := by dsimp [u₂]; abel
    conv_lhs => rw [hs]
    unfold quadForm4
    rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_smul_left, bilinForm4_smul_right,
        bilinForm4_symm hM.symm u₂ t₀, hu₂_orth]
    change α₂ * (α₂ * quadForm4 M t₀) + α₂ * 0 + (α₂ * 0 + quadForm4 M u₂) =
      -α₂ ^ 2 + quadForm4 M u₂
    rw [ht₀_norm]; ring
  have hu₁_lt : quadForm4 M u₁ < α₁ ^ 2 := by linarith [hw₁.1, hq₁]
  have hu₂_lt : quadForm4 M u₂ < α₂ ^ 2 := by linarith [hw₂.1, hq₂]
  have hu₁_nonneg : 0 ≤ quadForm4 M u₁ := by
    by_cases h0 : u₁ = 0
    · rw [h0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos u₁ hu₁_orth h0)
  have hu₂_nonneg : 0 ≤ quadForm4 M u₂ := by
    by_cases h0 : u₂ = 0
    · rw [h0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos u₂ hu₂_orth h0)
  have hcs : (bilinForm4 M u₁ u₂) ^ 2 ≤ quadForm4 M u₁ * quadForm4 M u₂ := by
    by_cases h0 : u₂ = 0
    · rw [h0]
      have hb0 : bilinForm4 M u₁ 0 = 0 := by unfold bilinForm4; simp
      have hq0 : quadForm4 M 0 = 0 := by unfold quadForm4 bilinForm4; simp
      rw [hb0, hq0]; norm_num
    · have hqv_pos : 0 < quadForm4 M u₂ := ht₀_pos u₂ hu₂_orth h0
      let c : ℝ := bilinForm4 M u₁ u₂ / quadForm4 M u₂
      let z : Vec4 := u₁ - c • u₂
      have hz_orth : bilinForm4 M t₀ z = 0 := by
        dsimp [z]
        rw [bilinForm4_sub_right, bilinForm4_smul_right, hu₁_orth, hu₂_orth, mul_zero, sub_zero]
      have hz_nonneg : 0 ≤ quadForm4 M z := by
        by_cases hz0 : z = 0
        · rw [hz0]; unfold quadForm4 bilinForm4; simp
        · exact le_of_lt (ht₀_pos z hz_orth hz0)
      rw [quadForm4_sub_smul hM.symm u₁ u₂ c, bilinForm4_symm hM.symm u₂ u₁] at hz_nonneg
      have hmul := mul_le_mul_of_nonneg_right hz_nonneg (le_of_lt hqv_pos)
      dsimp only [c] at hmul
      have hsimpl :
          (quadForm4 M u₁ -
            2 * (bilinForm4 M u₁ u₂ / quadForm4 M u₂) * bilinForm4 M u₁ u₂ +
            (bilinForm4 M u₁ u₂ / quadForm4 M u₂) ^ 2 * quadForm4 M u₂) * quadForm4 M u₂ =
          quadForm4 M u₁ * quadForm4 M u₂ - (bilinForm4 M u₁ u₂) ^ 2 := by
        field_simp [ne_of_gt hqv_pos]; ring
      linarith
  have hbu_lt : bilinForm4 M u₁ u₂ < α₁ * α₂ := by
    have hprod_lt : (bilinForm4 M u₁ u₂) ^ 2 < (α₁ * α₂) ^ 2 := by
      calc
        (bilinForm4 M u₁ u₂) ^ 2 ≤ quadForm4 M u₁ * quadForm4 M u₂ := hcs
        _ < α₁ ^ 2 * α₂ ^ 2 :=
          mul_lt_mul'' hu₁_lt hu₂_lt hu₁_nonneg hu₂_nonneg
        _ = (α₁ * α₂) ^ 2 := by ring
    exact lt_of_abs_lt ((sq_lt_sq.mp hprod_lt).trans_eq (abs_of_pos (mul_pos hα₁ hα₂)))
  have hsum_split : w₁ + w₂ = (α₁ + α₂) • t₀ + (u₁ + u₂) := by
    dsimp [u₁, u₂]; ext μ; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hu12_orth : bilinForm4 M t₀ (u₁ + u₂) = 0 := by
    rw [bilinForm4_add_right, hu₁_orth, hu₂_orth, add_zero]
  have hq12 : quadForm4 M (w₁ + w₂) =
      -(α₁ + α₂) ^ 2 + (quadForm4 M u₁ + 2 * bilinForm4 M u₁ u₂ + quadForm4 M u₂) := by
    let u12 : Vec4 := u₁ + u₂
    have hs12 : w₁ + w₂ = u12 - (-(α₁ + α₂)) • t₀ := by
      dsimp [u12]; rw [hsum_split]
      ext μ; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    rw [hs12, quadForm4_sub_smul hM.symm u12 t₀ (-(α₁ + α₂)), hu12_orth, ht₀_norm]
    have hu_exp : quadForm4 M u12 =
        quadForm4 M u₁ + 2 * bilinForm4 M u₁ u₂ + quadForm4 M u₂ := by
      dsimp [u12]; unfold quadForm4
      rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_symm hM.symm u₂ u₁]
      ring
    rw [hu_exp]; ring
  refine ⟨by nlinarith [hq12, hu₁_lt, hu₂_lt, hbu_lt], ?_⟩
  rw [bilinForm4_add_right]; linarith [hw₁.2, hw₂.2]

/-- Shift equivariance and causal positivity package extracted from `S.temporal_function`:
there exists `ϑ : Vec4 → ℝ` smooth on `ℝ × S.Q` such that:
1. `ϑ (spacetimePoint4 t q) = t + ϑ (spacetimePoint4 0 q)` for all `t ∈ ℝ` and `q ∈ S.Q`
   (and `ϑ (stationaryFlow4 s x) = s + ϑ x` for all `s ∈ ℝ`, `x ∈ ℝ × S.Q`);
2. `pderiv4 μ ϑ (spacetimePoint4 t q) = pderiv4 μ ϑ (spacetimePoint4 0 q)` (`dϑ` is `T`-invariant);
3. For every `x ∈ ℝ × S.Q` and every nonzero `g_x`-causal vector `w ≠ 0`
   (`quadForm4 (S.g x) w ≤ 0`), `dirDeriv4 ϑ x w ≠ 0`. -/
lemma RotatingDegenerateVacuumExterior4.exists_equivariant_temporal_function
    (S : RotatingDegenerateVacuumExterior4) :
    ∃ ϑ : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ϑ (stationaryCylinder4 S.Q) ∧
      (∀ t : ℝ, ∀ q ∈ S.Q, ϑ (spacetimePoint4 t q) = t + ϑ (spacetimePoint4 0 q)) ∧
      (∀ s : ℝ, ∀ x ∈ stationaryCylinder4 S.Q, ϑ (stationaryFlow4 s x) = s + ϑ x) ∧
      (∀ t : ℝ, ∀ q ∈ S.Q, ∀ μ : Fin 4,
        pderiv4 μ ϑ (spacetimePoint4 t q) = pderiv4 μ ϑ (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 S.Q, ∀ w : Vec4,
        w ≠ 0 → quadForm4 (S.g x) w ≤ 0 → dirDeriv4 ϑ x w ≠ 0) := by
  obtain ⟨ϑ, hϑ_cd, hϑ_T, hϑ_timelike⟩ := S.temporal_function
  have hopen : IsOpen (stationaryCylinder4 S.Q) := isOpen_stationaryCylinder4 S.isOpen_Q
  have hshift_pt : ∀ t : ℝ, ∀ q ∈ S.Q, ϑ (spacetimePoint4 t q) = t + ϑ (spacetimePoint4 0 q) := by
    intro t q hq
    let φ : ℝ → ℝ := fun u => ϑ (spacetimePoint4 u q) - u
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ 0 u := by
      intro u
      have hx : spacetimePoint4 u q ∈ stationaryCylinder4 S.Q :=
        (mem_stationaryCylinder4_spacetimePoint4 S.Q u q).mpr hq
      have hdiff : DifferentiableAt ℝ ϑ (spacetimePoint4 u q) :=
        ((hϑ_cd.contDiffAt (hopen.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hcurve : ∀ μ : Fin 4,
          HasDerivAt (fun τ => spacetimePoint4 τ q μ) (basisVec4 0 μ) u := by
        intro μ
        refine Fin.cases ?_ ?_ μ
        · simpa [spacetimePoint4, basisVec4] using hasDerivAt_id' u
        · intro i; simpa [spacetimePoint4, basisVec4] using hasDerivAt_const u (q i)
      have hcomp := hasDerivAt_comp_vec4_curve hdiff hcurve
      have hT1 : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ ϑ (spacetimePoint4 u q)) = 1 := by
        simpa [dirDeriv4, stationaryVec4] using hϑ_T (spacetimePoint4 u q) hx
      rw [hT1] at hcomp
      have hsub := HasDerivAt.fun_sub hcomp (hasDerivAt_id' u)
      simpa [φ] using hsub
    have hconst : φ t = φ 0 := by
      rcases le_total 0 t with hle | hle
      · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun u _ => (hφ_deriv u).hasDerivWithinAt)
          (fun _ _ => by simp)
          (convex_Icc 0 t) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
        exact hmvt
      · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun u _ => (hφ_deriv u).hasDerivWithinAt)
          (fun _ _ => by simp)
          (convex_Icc t 0) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
        exact hmvt.symm
    dsimp [φ] at hconst
    linarith
  have hshift_flow : ∀ s : ℝ, ∀ x ∈ stationaryCylinder4 S.Q,
      ϑ (stationaryFlow4 s x) = s + ϑ x := by
    intro s x hx
    unfold stationaryFlow4
    have h1 := hshift_pt (x 0 + s) (spatialProj4 x) hx
    have h2 := hshift_pt (x 0) (spatialProj4 x) hx
    have heta : spacetimePoint4 (x 0) (spatialProj4 x) = x := spacetimePoint4_eta x
    rw [heta] at h2
    linarith
  have hpderiv_eq : ∀ t : ℝ, ∀ q ∈ S.Q, ∀ μ : Fin 4,
      pderiv4 μ ϑ (spacetimePoint4 t q) = pderiv4 μ ϑ (spacetimePoint4 0 q) := by
    intro t q hq μ
    have hx_t : spacetimePoint4 t q ∈ stationaryCylinder4 S.Q :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Q t q).mpr hq
    have hx_0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Q :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq
    refine Fin.cases ?_ ?_ μ
    · have h1 := hϑ_T (spacetimePoint4 t q) hx_t
      have h2 := hϑ_T (spacetimePoint4 0 q) hx_0
      unfold dirDeriv4 stationaryVec4 at h1 h2
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h1 h2
      norm_num at h1 h2
      linarith
    · intro i
      have hev : (fun τ : ℝ => ϑ (spacetimePoint4 t q + τ • basisVec4 i.succ)) =ᶠ[nhds 0]
          (fun τ : ℝ => t + ϑ (spacetimePoint4 0 q + τ • basisVec4 i.succ)) := by
        have hnhds : ∀ᶠ τ : ℝ in nhds 0,
            spatialProj4 (spacetimePoint4 0 q + τ • basisVec4 i.succ) ∈ S.Q := by
          have hcont : Continuous (fun τ : ℝ =>
              spatialProj4 (spacetimePoint4 0 q + τ • basisVec4 i.succ)) :=
            continuous_spatialProj4.comp
              (continuous_const.add (continuous_id.smul continuous_const))
          have h0 : spatialProj4 (spacetimePoint4 0 q + (0 : ℝ) • basisVec4 i.succ) ∈ S.Q := by
            simpa using hq
          exact hcont.continuousAt.preimage_mem_nhds (S.isOpen_Q.mem_nhds h0)
        filter_upwards [hnhds] with τ hτQ
        have hpt_t : spacetimePoint4 t q + τ • basisVec4 i.succ =
            spacetimePoint4 t (spatialProj4 (spacetimePoint4 0 q + τ • basisVec4 i.succ)) := by
          ext ν
          refine Fin.cases ?_ ?_ ν
          · simp [spacetimePoint4, basisVec4, (Fin.succ_ne_zero i).symm]
          · intro j; simp [spacetimePoint4, spatialProj4, basisVec4]
        have hpt_0 : spacetimePoint4 0 q + τ • basisVec4 i.succ =
            spacetimePoint4 0 (spatialProj4 (spacetimePoint4 0 q + τ • basisVec4 i.succ)) := by
          ext ν
          refine Fin.cases ?_ ?_ ν
          · simp [spacetimePoint4, basisVec4, (Fin.succ_ne_zero i).symm]
          · intro j; simp [spacetimePoint4, spatialProj4, basisVec4]
        rw [hpt_t, hpt_0]
        exact hshift_pt t _ hτQ
      have hd0 : DifferentiableAt ℝ ϑ (spacetimePoint4 0 q) :=
        ((hϑ_cd.contDiffAt (hopen.mem_nhds hx_0)).of_le (by simp)).differentiableAt one_ne_zero
      have hhd0 : HasDerivAt (fun τ : ℝ => ϑ (spacetimePoint4 0 q + τ • basisVec4 i.succ))
          (pderiv4 i.succ ϑ (spacetimePoint4 0 q)) 0 := by
        have hsh := hasDerivAt_shift_basisVec4 (spacetimePoint4 0 q) i.succ 0
        have hpt0 : spacetimePoint4 0 q + (0 : ℝ) • basisVec4 i.succ = spacetimePoint4 0 q := by
          simp
        have hd0' : HasFDerivAt ϑ (fderiv ℝ ϑ (spacetimePoint4 0 q))
            (spacetimePoint4 0 q + (0 : ℝ) • basisVec4 i.succ) := by
          rw [hpt0]; exact hd0.hasFDerivAt
        have hc := hd0'.comp_hasDerivAt 0 hsh
        exact hc
      have hhd_t : HasDerivAt (fun τ : ℝ => ϑ (spacetimePoint4 t q + τ • basisVec4 i.succ))
          (pderiv4 i.succ ϑ (spacetimePoint4 0 q)) 0 :=
        (hhd0.const_add t).congr_of_eventuallyEq hev
      exact pderiv4_eq_of_hasDerivAt
        (((hϑ_cd.contDiffAt (hopen.mem_nhds hx_t)).of_le (by simp)).differentiableAt one_ne_zero)
        hhd_t
  refine ⟨ϑ, hϑ_cd, hshift_pt, hshift_flow, hpderiv_eq, ?_⟩
  intro x hx w hw_ne hw_causal hdir0
  have hlor : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x (S.Q_sub_Ω₃ hx)
  have hu : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
  let dϑ : Vec4 := fun μ => pderiv4 μ ϑ x
  let V : Vec4 := raiseCovec4 (S.g x) dϑ
  have hV_quad : quadForm4 (S.g x) V < 0 := by
    rw [quadForm4_raiseCovec4 hlor.symm hu]
    unfold invQuadForm4 quadForm4 bilinForm4
    have heq :
        (∑ μ : Fin 4, ∑ ν : Fin 4, dϑ μ * (S.g x)⁻¹ μ ν * dϑ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g x)⁻¹ μ ν * pderiv4 μ ϑ x * pderiv4 ν ϑ x :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by dsimp [dϑ]; ring
    rw [heq]
    exact hϑ_timelike x hx
  have hVw : bilinForm4 (S.g x) V w = 0 := by
    rw [bilinForm4_raiseCovec4_left hlor.symm hu]
    simpa [dirDeriv4, dϑ, mul_comm] using hdir0
  exact hw_ne (eq_zero_of_timelike_orth_causal4 hlor hV_quad hw_causal hVw)

/-! ### 2. Geroch's conformally rescaled quotient metric `h` on `Q_+ = {g(T, T) > 0}` -/

/-- Spatial open ergoregion `Q_+ = {q ∈ S.Q | 0 < g(T, T)(0, q)} ⊆ ℝ³`. -/
def RotatingDegenerateVacuumExterior4.openErgoregion3
    (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}

/-- Spatial closed ergoregion `E_{≥ 0, 3} = {q ∈ S.Q | 0 ≤ g(T, T)(0, q)} ⊆ ℝ³`. -/
def RotatingDegenerateVacuumExterior4.closedErgoregion3
    (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}

/-- Spatial ergosurface `E_{0, 3} = {q ∈ S.Q | g(T, T)(0, q) = 0} ⊆ ℝ³`. -/
def RotatingDegenerateVacuumExterior4.ergosurface3
    (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {q ∈ S.Q | killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0}

lemma RotatingDegenerateVacuumExterior4.isOpen_openErgoregion3
    (S : RotatingDegenerateVacuumExterior4) :
    IsOpen S.openErgoregion3 := by
  have hcont : ContinuousOn
      (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) S.Q := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.g x 0 0) (stationaryCylinder4 S.Ω₃) :=
      S.vacuum.smooth 0 0
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) S.Q :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0) S.Q :=
      h1.comp h2 (fun q hq => S.Q_sub_Ω₃ hq)
    refine h3.continuousOn.congr fun q _ => ?_
    exact S.killingNorm_stationary_eq_g00 (spacetimePoint4 0 q)
  exact hcont.isOpen_inter_preimage S.isOpen_Q (isOpen_lt continuous_const continuous_id)

/-- 3D Lorentzian matrix of signature `(-, +, +)`: symmetric, negative determinant, and admitting a
unit timelike vector `t` (`M(t, t) = -1`) whose `M`-orthogonal complement is positive definite. -/
structure IsLorentzianMatrix3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  symm : M.IsSymm
  det_neg : M.det < 0
  timelike_split :
    ∃ t : Vec3, quadForm3 M t = -1 ∧
      ∀ u : Vec3, bilinForm3 M t u = 0 → u ≠ 0 → 0 < quadForm3 M u

/-- 3D covariant `(0, 2)` tensor field on `ℝ³`. -/
abbrev Sym2Field3 : Type := Vec3 → Matrix (Fin 3) (Fin 3) ℝ

/-- 3D vector field on `ℝ³`. -/
abbrev VecField3 : Type := Vec3 → Vec3

/-- Geroch's conformally rescaled quotient metric `h` on `Q_+` (Radu eq. `(2.15)`):
`h_{ij}(q) = g_{00}(0, q) g_{i+1, j+1}(0, q) - g_{0, i+1}(0, q) g_{0, j+1}(0, q)`. -/
def quotientMetric3 (S : RotatingDegenerateVacuumExterior4) : Sym2Field3 :=
  fun q =>
    let x := spacetimePoint4 0 q
    Matrix.of fun i j =>
      S.g x 0 0 * S.g x i.succ j.succ - S.g x 0 i.succ * S.g x 0 j.succ

/-- Stationary horizontal lift `horLift4 S q u` of `u ∈ ℝ³` to `T_{(0,q)}^{⊥_g} ⊆ ℝ⁴`. -/
def horLift4 (S : RotatingDegenerateVacuumExterior4) (q : Vec3) (u : Vec3) : Vec4 :=
  let x := spacetimePoint4 0 q
  spacetimePoint4 (-(∑ i : Fin 3, S.g x 0 i.succ * u i) / S.g x 0 0) u

lemma spatialProj4_horLift4 (S : RotatingDegenerateVacuumExterior4) (q u : Vec3) :
    spatialProj4 (horLift4 S q u) = u := by
  ext i; rfl

lemma bilinForm4_stationary_horLift4
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3}
    (hq : q ∈ S.openErgoregion3) (u : Vec3) :
    bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q))
      (horLift4 S q u) = 0 := by
  have hg00 : 0 < S.g (spacetimePoint4 0 q) 0 0 := by
    have := hq.2
    rwa [S.killingNorm_stationary_eq_g00] at this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  unfold bilinForm4 stationaryVec4 horLift4
  simp only [basisVec4_apply, spacetimePoint4, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.isValue, ↓reduceIte, Fin.cases_zero, one_mul, h1, h2, h3]
  have hc1 : ∀ a : ℝ, Fin.cases a u 1 = u 0 := fun _ => rfl
  have hc2 : ∀ a : ℝ, Fin.cases a u 2 = u 1 := fun _ => rfl
  have hc3 : ∀ a : ℝ, Fin.cases a u 3 = u 2 := fun _ => rfl
  simp only [hc1, hc2, hc3]
  norm_num
  field_simp [ne_of_gt hg00]
  ring

lemma quotientMetric3_pullback_eq
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S.Ω₃)
    (X Y : Vec4) :
    bilinForm3 (quotientMetric3 S q) (spatialProj4 X) (spatialProj4 Y) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) *
        bilinForm4 (S.g (spacetimePoint4 0 q)) X Y -
      bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q)) X *
        bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q)) Y := by
  let x := spacetimePoint4 0 q
  have hx : x ∈ stationaryCylinder4 S.Ω₃ :=
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hq
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [S.killingNorm_stationary_eq_g00]
  have hgs10 : S.g (spacetimePoint4 0 q) 1 0 = S.g (spacetimePoint4 0 q) 0 1 := hgs 1 0
  have hgs20 : S.g (spacetimePoint4 0 q) 2 0 = S.g (spacetimePoint4 0 q) 0 2 := hgs 2 0
  have hgs30 : S.g (spacetimePoint4 0 q) 3 0 = S.g (spacetimePoint4 0 q) 0 3 := hgs 3 0
  unfold bilinForm3 quotientMetric3 bilinForm4 stationaryVec4 spatialProj4
  simp only [Matrix.of_apply, basisVec4_apply, Fin.sum_univ_three, Fin.sum_univ_four,
    Fin.isValue, ↓reduceIte, h1, h2, h3, hgs10, hgs20, hgs30]
  norm_num
  ring

lemma bilinForm3_quotientMetric3_horLift4
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3}
    (hq : q ∈ S.openErgoregion3) (u v : Vec3) :
    bilinForm3 (quotientMetric3 S q) u v =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) *
        bilinForm4 (S.g (spacetimePoint4 0 q)) (horLift4 S q u) (horLift4 S q v) := by
  have hpull := quotientMetric3_pullback_eq S (S.Q_sub_Ω₃ hq.1) (horLift4 S q u) (horLift4 S q v)
  rw [spatialProj4_horLift4, spatialProj4_horLift4,
      bilinForm4_stationary_horLift4 S hq u, zero_mul, sub_zero] at hpull
  exact hpull

lemma det_quotientMetric3_eq
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S.Ω₃) :
    (quotientMetric3 S q).det =
      (S.g (spacetimePoint4 0 q) 0 0) ^ 2 * (S.g (spacetimePoint4 0 q)).det := by
  let G := S.g (spacetimePoint4 0 q)
  change (Matrix.of fun i j : Fin 3 => G 0 0 * G i.succ j.succ - G 0 i.succ * G 0 j.succ).det =
    (G 0 0) ^ 2 * G.det
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ :=
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hq
  have hgs : ∀ a b : Fin 4, G a b = G b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian (spacetimePoint4 0 q) hx).symm b) a
    simpa [G, Matrix.transpose_apply] using this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [Matrix.det_fin_three, det_fin4_expand]
  simp only [Matrix.of_apply, Fin.isValue, h1, h2, h3]
  simp only [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
  ring

lemma isLorentzianMatrix3_quotientMetric3
    (S : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S.openErgoregion3) :
    IsLorentzianMatrix3 (quotientMetric3 S q) := by
  have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
  let x := spacetimePoint4 0 q
  have hx : x ∈ stationaryCylinder4 S.Ω₃ :=
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hqΩ
  have hlor4 : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x hx
  have hg00_pos : 0 < killingNorm4 stationaryVec4 S.g x := hq.2
  have hg00_pos' : 0 < S.g x 0 0 := by
    rwa [S.killingNorm_stationary_eq_g00] at hg00_pos
  have hsymm3 : (quotientMetric3 S q).IsSymm := by
    ext i j
    have hgs : S.g x j.succ i.succ = S.g x i.succ j.succ := by
      have := congr_fun (congr_fun hlor4.symm i.succ) j.succ
      simpa [Matrix.transpose_apply] using this
    simp only [quotientMetric3, Matrix.transpose_apply, Matrix.of_apply]
    change S.g x 0 0 * S.g x j.succ i.succ - S.g x 0 j.succ * S.g x 0 i.succ =
      S.g x 0 0 * S.g x i.succ j.succ - S.g x 0 i.succ * S.g x 0 j.succ
    rw [hgs]; ring
  have hdet_neg3 : (quotientMetric3 S q).det < 0 := by
    rw [det_quotientMetric3_eq S hqΩ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hg00_pos') hlor4.det_neg
  refine ⟨hsymm3, hdet_neg3, ?_⟩
  obtain ⟨t₄, ht₄_norm, ht₄_pos⟩ := hlor4.timelike_split
  let c : ℝ := bilinForm4 (S.g x) (stationaryVec4 x) t₄ / killingNorm4 stationaryVec4 S.g x
  let w₄ : Vec4 := t₄ - c • stationaryVec4 x
  have hw₄_orthT : bilinForm4 (S.g x) (stationaryVec4 x) w₄ = 0 := by
    dsimp [w₄, c]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 (S.g x) (stationaryVec4 x) t₄ -
      (bilinForm4 (S.g x) (stationaryVec4 x) t₄ / killingNorm4 stationaryVec4 S.g x) *
        killingNorm4 stationaryVec4 S.g x = 0
    field_simp [ne_of_gt hg00_pos]; ring
  have hw₄_quad : quadForm4 (S.g x) w₄ < 0 := by
    have hq_exp : quadForm4 (S.g x) w₄ =
        quadForm4 (S.g x) t₄ -
          (bilinForm4 (S.g x) (stationaryVec4 x) t₄) ^ 2 / killingNorm4 stationaryVec4 S.g x := by
      dsimp [w₄]
      rw [quadForm4_sub_smul hlor4.symm t₄ (stationaryVec4 x) c]
      change quadForm4 (S.g x) t₄ -
        2 * c * bilinForm4 (S.g x) (stationaryVec4 x) t₄ +
        c ^ 2 * killingNorm4 stationaryVec4 S.g x = _
      dsimp [c]
      field_simp [ne_of_gt hg00_pos]; ring
    have hnonneg :
        0 ≤ (bilinForm4 (S.g x) (stationaryVec4 x) t₄) ^ 2 /
          killingNorm4 stationaryVec4 S.g x :=
      div_nonneg (sq_nonneg _) (le_of_lt hg00_pos)
    rw [hq_exp, ht₄_norm]; linarith
  let w₃ : Vec3 := spatialProj4 w₄
  have hw₃_quad : quadForm3 (quotientMetric3 S q) w₃ < 0 := by
    unfold quadForm3
    rw [quotientMetric3_pullback_eq S hqΩ w₄ w₄, hw₄_orthT, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hg00_pos hw₄_quad
  let r : ℝ := Real.sqrt (-quadForm3 (quotientMetric3 S q) w₃)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hw₃_quad)
  let t₃ : Vec3 := r⁻¹ • w₃
  have ht₃_norm : quadForm3 (quotientMetric3 S q) t₃ = -1 := by
    dsimp [t₃]
    have hsmul : quadForm3 (quotientMetric3 S q) (r⁻¹ • w₃) =
        (r⁻¹) ^ 2 * quadForm3 (quotientMetric3 S q) w₃ := by
      unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsmul]
    have hr2 : r ^ 2 = -quadForm3 (quotientMetric3 S q) w₃ :=
      Real.sq_sqrt (le_of_lt (neg_pos.mpr hw₃_quad))
    field_simp [ne_of_gt hr_pos]
    linarith
  refine ⟨t₃, ht₃_norm, ?_⟩
  intro u hu_orth hu_ne
  have hw₃_u : bilinForm3 (quotientMetric3 S q) w₃ u = 0 := by
    have hsmul : bilinForm3 (quotientMetric3 S q) t₃ u =
        r⁻¹ * bilinForm3 (quotientMetric3 S q) w₃ u := by
      dsimp [t₃]; unfold bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsmul] at hu_orth
    exact (mul_eq_zero.mp hu_orth).resolve_left (inv_ne_zero (ne_of_gt hr_pos))
  let u₄ : Vec4 := horLift4 S q u
  have hu₄_ne : u₄ ≠ 0 := by
    intro h0
    apply hu_ne
    rw [← spatialProj4_horLift4 S q u]
    change spatialProj4 u₄ = 0
    rw [h0]; ext i; rfl
  have hw₄_eq_lift : w₄ = horLift4 S q w₃ := by
    ext μ
    refine Fin.cases ?_ ?_ μ
    · have h0 := hw₄_orthT
      unfold bilinForm4 stationaryVec4 at h0
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
      norm_num at h0
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      dsimp [horLift4, spacetimePoint4, w₃, spatialProj4, x] at h0 ⊢
      have hg00_ne : S.g (spacetimePoint4 0 q) 0 0 ≠ 0 := ne_of_gt hg00_pos'
      rw [eq_div_iff hg00_ne]
      simp only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3]
      linarith
    · intro i; rfl
  have hwu₄ : bilinForm4 (S.g x) w₄ u₄ = 0 := by
    have h1 := bilinForm3_quotientMetric3_horLift4 S hq w₃ u
    rw [← hw₄_eq_lift] at h1
    change bilinForm3 (quotientMetric3 S q) w₃ u =
      killingNorm4 stationaryVec4 S.g x * bilinForm4 (S.g x) w₄ u₄ at h1
    rw [hw₃_u] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hg00_pos)
  have ht₄_u₄ : bilinForm4 (S.g x) t₄ u₄ = 0 := by
    have ht_eq : t₄ = w₄ + c • stationaryVec4 x := by dsimp [w₄]; abel
    rw [ht_eq, bilinForm4_add_left, bilinForm4_smul_left, hwu₄,
        bilinForm4_stationary_horLift4 S hq u, mul_zero, add_zero]
  have hu₄_pos : 0 < quadForm4 (S.g x) u₄ := ht₄_pos u₄ ht₄_u₄ hu₄_ne
  unfold quadForm3
  rw [bilinForm3_quotientMetric3_horLift4 S hq u u]
  exact mul_pos hg00_pos hu₄_pos

lemma contDiffOn_quotientMetric3
    (S : RotatingDegenerateVacuumExterior4) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => quotientMetric3 S q i j) S.Ω₃ := by
  have hpt : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) S.Ω₃ :=
    (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hmaps : MapsTo (spacetimePoint4 0) S.Ω₃ (stationaryCylinder4 S.Ω₃) :=
    fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hq
  have hg : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S.g (spacetimePoint4 0 q) μ ν) S.Ω₃ :=
    fun μ ν => (S.vacuum.smooth μ ν).comp hpt hmaps
  exact ((hg 0 0).mul (hg i.succ j.succ)).sub ((hg 0 i.succ).mul (hg 0 j.succ))

lemma quadForm3_quotientMetric3_eq_neg_orbitArea
    (S : RotatingDegenerateVacuumExterior4) (Z : VecField4)
    {q : Vec3} (hq : q ∈ S.Ω₃) :
    quadForm3 (quotientMetric3 S q) (spatialProj4 (Z (spacetimePoint4 0 q))) =
      -orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q) := by
  unfold quadForm3 orbitAreaInvariant4
  rw [quotientMetric3_pullback_eq S hq (Z (spacetimePoint4 0 q)) (Z (spacetimePoint4 0 q))]
  unfold killingNorm4 quadForm4
  ring

/-- 3D directional derivative `u(f) = ∑_i u^i ∂_i f(q)`. -/
def dirDeriv3 (f : Vec3 → ℝ) (q u : Vec3) : ℝ :=
  ∑ i : Fin 3, u i * pderiv3 i f q

/-- 3D Levi-Civita Christoffel symbols `Γ^k_{ij}(q)` of a 3D metric `h`. -/
def christoffel3 (h : Sym2Field3) (q : Vec3) (k i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3, (h q)⁻¹ k m *
    (pderiv3 i (fun y => h y j m) q +
     pderiv3 j (fun y => h y i m) q -
     pderiv3 m (fun y => h y i j) q)

/-- 3D covariant derivative `(∇_v Y)^k(q)` of `Y : VecField3` along `v : Vec3`. -/
def covDerivAlongVec3 (h : Sym2Field3) (v : Vec3) (Y : VecField3) (q : Vec3) : Vec3 :=
  fun k =>
    (∑ i : Fin 3, v i * pderiv3 i (fun y => Y y k) q) +
    (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h q k i j * v i * Y q j)

/-- 3D covariant derivative `(∇_X Y)(q)`. -/
def covDerivVec3 (h : Sym2Field3) (X Y : VecField3) (q : Vec3) : Vec3 :=
  covDerivAlongVec3 h (X q) Y q

/-- 3D covariant Hessian `(Hess_h f)_q(u, v)` of `f : Vec3 → ℝ`. -/
def covHessian3 (h : Sym2Field3) (f : Vec3 → ℝ) (q u v : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (pderiv3 i (pderiv3 j f) q -
     ∑ k : Fin 3, christoffel3 h q k i j * pderiv3 k f q) * u i * v j

/-- 3D Lie derivative `(ℒ_X h)_{ij}(q)`. -/
def lieDerivMetric3 (X : VecField3) (h : Sym2Field3) (q : Vec3) (i j : Fin 3) : ℝ :=
  (∑ m : Fin 3, X q m * pderiv3 m (fun y => h y i j) q) +
  (∑ m : Fin 3, h q m j * pderiv3 i (fun y => X y m) q) +
  (∑ m : Fin 3, h q i m * pderiv3 j (fun y => X y m) q)

/-- Smooth 3D Killing vector field on `W ⊆ ℝ³`. -/
structure IsKillingField3 (X : VecField3) (h : Sym2Field3) (W : Set Vec3) : Prop where
  smooth : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => X q i) W
  killing : ∀ q ∈ W, ∀ i j : Fin 3, lieDerivMetric3 X h q i j = 0

lemma pderiv3_slice0_eq_pderiv4_succ
    {F : Vec4 → ℝ} {q : Vec3} {U : Set Vec4}
    (hU : IsOpen U) (hx : spacetimePoint4 0 q ∈ U)
    (hF : DifferentiableAt ℝ F (spacetimePoint4 0 q)) (i : Fin 3) :
    pderiv3 i (fun y => F (spacetimePoint4 0 y)) q = pderiv4 i.succ F (spacetimePoint4 0 q) := by
  let _ := hU
  let _ := hx
  have hin : HasFDerivAt (spacetimePoint4 0)
      (ContinuousLinearMap.pi fun μ : Fin 4 =>
        Fin.cases (0 : Vec3 →L[ℝ] ℝ) (fun j => coordCLM3 j) μ) q := by
    rw [hasFDerivAt_pi]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · simpa [spacetimePoint4] using hasFDerivAt_const (0 : ℝ) q
    · intro j; exact (coordCLM3 j).hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp q hin
  unfold pderiv3 pderiv4
  change (fderiv ℝ (F ∘ spacetimePoint4 0) q) (basisVec3 i) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [basisVec4, (Fin.succ_ne_zero i).symm]
  · intro j
    simp [coordCLM3, basisVec3, basisVec4]

lemma pderiv4_comp_spatialProj4
    {f₃ : Vec3 → ℝ} {x : Vec4}
    (hf₃ : DifferentiableAt ℝ f₃ (spatialProj4 x)) (μ : Fin 4) :
    pderiv4 μ (fun y => f₃ (spatialProj4 y)) x =
      Fin.cases 0 (fun i => pderiv3 i f₃ (spatialProj4 x)) μ := by
  have hproj : HasFDerivAt spatialProj4
      (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) x := by
    rw [hasFDerivAt_pi]
    intro j; exact (coordCLM4 j.succ).hasFDerivAt
  have hcomp := hf₃.hasFDerivAt.comp x hproj
  unfold pderiv4
  change (fderiv ℝ (f₃ ∘ spatialProj4) x) (basisVec4 μ) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  refine Fin.cases ?_ ?_ μ
  · have h0 : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
      ext j; simp [coordCLM4, basisVec4]
    rw [h0, map_zero]; rfl
  · intro i
    have hi : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 i.succ) =
        basisVec3 i := by
      ext j; simp [coordCLM4, basisVec4, basisVec3]
    rw [hi]; rfl

lemma pderiv4_metric_symm
    (S : RotatingDegenerateVacuumExterior4) {x : Vec4}
    (hxΩ : x ∈ stationaryCylinder4 S.Ω₃) (μ a b : Fin 4) :
    pderiv4 μ (fun y => S.g y b a) x = pderiv4 μ (fun y => S.g y a b) x := by
  have hopen : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  refine pderiv4_eq_of_eventuallyEq ?_ μ
  filter_upwards [hopen.mem_nhds hxΩ] with y hy
  have := congr_fun (congr_fun (S.vacuum.lorentzian y hy).symm a) b
  simpa [Matrix.transpose_apply] using this

/-- Any `T`-commuting 4D Killing vector field `Z` on `ℝ × W` (`W ⊆ S.Ω₃` open) projects via
`Z_3(q) = spatialProj4 (Z(0, q))` to a smooth 3D Killing vector field of Geroch's conformally
rescaled quotient metric `quotientMetric3 S` on `W`. -/
lemma isKillingField3_spatialProj_of_commuting_killing4
    (S : RotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} (hZ : IsKillingField4 Z S.g (stationaryCylinder4 W))
    (hcomm : ∀ x ∈ stationaryCylinder4 W, lieBracket4 stationaryVec4 Z x = 0) :
    IsKillingField3 (fun q => spatialProj4 (Z (spacetimePoint4 0 q))) (quotientMetric3 S) W := by
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  change IsKillingField3 Z₃ (quotientMetric3 S) W
  have hpt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) W :=
    (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hmaps_W : MapsTo (spacetimePoint4 0) W (stationaryCylinder4 W) :=
    fun q hq => (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
  refine ⟨fun i => (hZ.smooth i.succ).comp hpt_cd hmaps_W, ?_⟩
  intro q hq i j
  let x := spacetimePoint4 0 q
  have hxW : x ∈ stationaryCylinder4 W := hmaps_W hq
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := hW_sub hq
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW_open
  have hUΩ : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => S.g y a b) x := fun a b =>
    (((S.vacuum.smooth a b).contDiffAt (hUΩ.mem_nhds hxΩ)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hZ_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun y => Z y a) x := fun a =>
    (((hZ.smooth a).contDiffAt (hUW.mem_nhds hxW)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hg3_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun y => S.g (spacetimePoint4 0 y) a b) q := fun a b => by
    have hin : DifferentiableAt ℝ (spacetimePoint4 0) q :=
      ((contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) q
    exact (hg_diff a b).comp q hin
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun (S.vacuum.lorentzian x hxΩ).symm b) a
    simpa [Matrix.transpose_apply] using this
  -- `[T, Z] = 0` gives `pderiv4 0 (Z · σ) x = 0`
  have hpZ0 : ∀ σ : Fin 4, pderiv4 0 (fun y => Z y σ) x = 0 := by
    intro σ
    have h0 := congr_fun (hcomm x hxW) σ
    unfold lieBracket4 stationaryVec4 at h0
    simp only [Pi.zero_apply, basisVec4_apply, pderiv4_const, mul_zero, sub_zero,
      Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
    norm_num at h0
    exact h0
  have hpg0 : ∀ a b : Fin 4, pderiv4 0 (fun y => S.g y a b) x = 0 :=
    fun a b => S.pderiv4_zero_metric hxΩ a b
  have hp3_Z : ∀ k m : Fin 3,
      pderiv3 k (fun y => Z₃ y m) q = pderiv4 k.succ (fun y => Z y m.succ) x :=
    fun k m => pderiv3_slice0_eq_pderiv4_succ hUW hxW (hZ_diff m.succ) k
  have hp3_g : ∀ k : Fin 3, ∀ a b : Fin 4,
      pderiv3 k (fun y => S.g (spacetimePoint4 0 y) a b) q =
        pderiv4 k.succ (fun y => S.g y a b) x :=
    fun k a b => pderiv3_slice0_eq_pderiv4_succ hUΩ hxΩ (hg_diff a b) k
  have hp3_h : ∀ m : Fin 3,
      pderiv3 m (fun y => quotientMetric3 S y i j) q =
        pderiv4 m.succ (fun y => S.g y 0 0) x * S.g x i.succ j.succ +
        S.g x 0 0 * pderiv4 m.succ (fun y => S.g y i.succ j.succ) x -
        pderiv4 m.succ (fun y => S.g y 0 i.succ) x * S.g x 0 j.succ -
        S.g x 0 i.succ * pderiv4 m.succ (fun y => S.g y 0 j.succ) x := by
    intro m
    unfold quotientMetric3
    simp only [Matrix.of_apply]
    have hd1 := (hg3_diff 0 0).hasFDerivAt.fun_mul (hg3_diff i.succ j.succ).hasFDerivAt
    have hd2 := (hg3_diff 0 i.succ).hasFDerivAt.fun_mul (hg3_diff 0 j.succ).hasFDerivAt
    have hd := hd1.fun_sub hd2
    unfold pderiv3
    rw [hd.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change (S.g x 0 0 * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) i.succ j.succ) q +
        S.g x i.succ j.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 0) q) -
      (S.g x 0 i.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 j.succ) q +
        S.g x 0 j.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 i.succ) q) = _
    rw [hp3_g m i.succ j.succ, hp3_g m 0 0, hp3_g m 0 j.succ, hp3_g m 0 i.succ]
    ring
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hcomb :
      S.g x 0 0 * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y i.succ j.succ) x) +
        (∑ ρ : Fin 4, S.g x ρ j.succ * pderiv4 i.succ (fun y => Z y ρ) x) +
        (∑ ρ : Fin 4, S.g x i.succ ρ * pderiv4 j.succ (fun y => Z y ρ) x)) +
      S.g x i.succ j.succ * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y 0 0) x) +
        (∑ ρ : Fin 4, S.g x ρ 0 * pderiv4 0 (fun y => Z y ρ) x) +
        (∑ ρ : Fin 4, S.g x 0 ρ * pderiv4 0 (fun y => Z y ρ) x)) -
      S.g x 0 i.succ * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y 0 j.succ) x) +
        (∑ ρ : Fin 4, S.g x ρ j.succ * pderiv4 0 (fun y => Z y ρ) x) +
        (∑ ρ : Fin 4, S.g x 0 ρ * pderiv4 j.succ (fun y => Z y ρ) x)) -
      S.g x 0 j.succ * ((∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => S.g y 0 i.succ) x) +
        (∑ ρ : Fin 4, S.g x ρ i.succ * pderiv4 0 (fun y => Z y ρ) x) +
        (∑ ρ : Fin 4, S.g x 0 ρ * pderiv4 i.succ (fun y => Z y ρ) x)) = 0 := by
    have z00 := hZ.killing x hxW 0 0
    have z0j := hZ.killing x hxW 0 j.succ
    have z0i := hZ.killing x hxW 0 i.succ
    have zij := hZ.killing x hxW i.succ j.succ
    unfold lieDerivMetric4 at z00 z0j z0i zij
    rw [zij, z00, z0j, z0i]
    ring
  simp only [Fin.sum_univ_four, Fin.isValue, hpZ0, hpg0] at hcomb
  unfold lieDerivMetric3
  simp_rw [hp3_h, hp3_Z]
  have hqm : ∀ a b : Fin 3,
      quotientMetric3 S q a b =
        S.g x 0 0 * S.g x a.succ b.succ - S.g x 0 a.succ * S.g x 0 b.succ := fun _ _ => rfl
  have hZ₃_apply : ∀ m : Fin 3, Z₃ q m = Z x m.succ := fun _ => rfl
  simp_rw [hqm, hZ₃_apply]
  simp only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3]
  have hgs10 : S.g x 1 0 = S.g x 0 1 := hgs 1 0
  have hgs20 : S.g x 2 0 = S.g x 0 2 := hgs 2 0
  have hgs30 : S.g x 3 0 = S.g x 0 3 := hgs 3 0
  have hgs21 : S.g x 2 1 = S.g x 1 2 := hgs 2 1
  have hgs31 : S.g x 3 1 = S.g x 1 3 := hgs 3 1
  have hgs32 : S.g x 3 2 = S.g x 2 3 := hgs 3 2
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h1, h2, h3,
      hgs10, hgs20, hgs30, hgs21, hgs31, hgs32] at hcomb ⊢
    linarith [hcomb]

/-- Unified Christoffel quadratic-form relation between `(E, g)` and Geroch's conformally rescaled
quotient metric `(Q_+, h)` on `T`-orthogonal `g`-null vectors (Radu eqs. `(2.17)–(2.19)`):
for `q ∈ Q_+` and `X ∈ ℝ⁴` with `g(X, X) = 0` and `g(T, X) = 0` (`u = spatialProj4 X`),
`∑_{i,j} Γ^k_{ij}(h)(q) u^i u^j = ∑_{μ,ν} Γ^{k+1}_{μν}(g)(0, q) X^μ X^ν + (u(g_{00}) / g_{00}) u^k`. -/
lemma quotientMetric3_christoffel_quad_eq
    (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.openErgoregion3)
    {X : Vec4}
    (hnull : quadForm4 (S.g (spacetimePoint4 0 q)) X = 0)
    (horthT : bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q)) X = 0)
    (k : Fin 3) :
    let x := spacetimePoint4 0 q
    let u := spatialProj4 X
    (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q k i j * u i * u j) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 S.g x k.succ μ ν * X μ * X ν) +
      (dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) q u / S.g x 0 0) * u k := by
  intro x u
  have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ :=
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hqΩ
  have hUΩ : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hlor4 : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x hxΩ
  have hlor3 : IsLorentzianMatrix3 (quotientMetric3 S q) := isLorentzianMatrix3_quotientMetric3 S hq
  have hu4 : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor4.det_neg)
  have hu3 : IsUnit (quotientMetric3 S q).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor3.det_neg)
  have hg00_pos : 0 < S.g x 0 0 := by
    have := hq.2; rwa [S.killingNorm_stationary_eq_g00] at this
  have hg00_ne : S.g x 0 0 ≠ 0 := ne_of_gt hg00_pos
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => S.g y a b) x := fun a b =>
    (((S.vacuum.smooth a b).contDiffAt (hUΩ.mem_nhds hxΩ)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hg3_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun y => S.g (spacetimePoint4 0 y) a b) q := fun a b => by
    have hin : DifferentiableAt ℝ (spacetimePoint4 0) q :=
      ((contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) q
    exact (hg_diff a b).comp q hin
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun hlor4.symm b) a
    simpa [Matrix.transpose_apply] using this
  have hpg0 : ∀ a b : Fin 4, pderiv4 0 (fun y => S.g y a b) x = 0 :=
    fun a b => S.pderiv4_zero_metric hxΩ a b
  have hp3_g : ∀ m : Fin 3, ∀ a b : Fin 4,
      pderiv3 m (fun y => S.g (spacetimePoint4 0 y) a b) q =
        pderiv4 m.succ (fun y => S.g y a b) x :=
    fun m a b => pderiv3_slice0_eq_pderiv4_succ hUΩ hxΩ (hg_diff a b) m
  have hp3_h : ∀ m a b : Fin 3,
      pderiv3 m (fun y => quotientMetric3 S y a b) q =
        pderiv4 m.succ (fun y => S.g y 0 0) x * S.g x a.succ b.succ +
        S.g x 0 0 * pderiv4 m.succ (fun y => S.g y a.succ b.succ) x -
        pderiv4 m.succ (fun y => S.g y 0 a.succ) x * S.g x 0 b.succ -
        S.g x 0 a.succ * pderiv4 m.succ (fun y => S.g y 0 b.succ) x := by
    intro m a b
    unfold quotientMetric3
    simp only [Matrix.of_apply]
    have hd1 := (hg3_diff 0 0).hasFDerivAt.fun_mul (hg3_diff a.succ b.succ).hasFDerivAt
    have hd2 := (hg3_diff 0 a.succ).hasFDerivAt.fun_mul (hg3_diff 0 b.succ).hasFDerivAt
    have hd := hd1.fun_sub hd2
    unfold pderiv3
    rw [hd.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change (S.g x 0 0 * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) a.succ b.succ) q +
        S.g x a.succ b.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 0) q) -
      (S.g x 0 a.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 b.succ) q +
        S.g x 0 b.succ * pderiv3 m (fun y => S.g (spacetimePoint4 0 y) 0 a.succ) q) = _
    rw [hp3_g m a.succ b.succ, hp3_g m 0 0, hp3_g m 0 b.succ, hp3_g m 0 a.succ]
    ring
  let Γ3 : Vec3 := fun m =>
    ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q m i j * u i * u j
  let Γ4 : Vec4 := fun σ =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 S.g x σ μ ν * X μ * X ν
  let rhs : Vec3 := fun m =>
    Γ4 m.succ + (dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) q u / S.g x 0 0) * u m
  suffices hlow_eq : ∀ m : Fin 3,
      (∑ r : Fin 3, quotientMetric3 S q m r * Γ3 r) =
      (∑ r : Fin 3, quotientMetric3 S q m r * rhs r) by
    have hinv_mul : (quotientMetric3 S q)⁻¹ * quotientMetric3 S q = 1 :=
      Matrix.nonsing_inv_mul (quotientMetric3 S q) hu3
    have hrec : ∀ v : Vec3,
        v k = ∑ m : Fin 3, (quotientMetric3 S q)⁻¹ k m *
          (∑ r : Fin 3, quotientMetric3 S q m r * v r) := by
      intro v
      calc
        v k = ∑ r : Fin 3, ((quotientMetric3 S q)⁻¹ * quotientMetric3 S q) k r * v r := by
          rw [hinv_mul]; simp [Matrix.one_apply]
        _ = ∑ m : Fin 3, (quotientMetric3 S q)⁻¹ k m *
              (∑ r : Fin 3, quotientMetric3 S q m r * v r) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
    change Γ3 k = rhs k
    rw [hrec Γ3, hrec rhs]
    exact Finset.sum_congr rfl fun m _ => by rw [hlow_eq m]
  intro m
  have hHinv : ∀ s : Fin 3,
      (∑ r : Fin 3, quotientMetric3 S q m r * (quotientMetric3 S q)⁻¹ r s) =
        if m = s then 1 else 0 := fun s => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (quotientMetric3 S q) hu3) m) s
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hGinv : ∀ α τ : Fin 4,
      (∑ σ : Fin 4, S.g x α σ * (S.g x)⁻¹ σ τ) = if α = τ then 1 else 0 := fun α τ => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.g x) hu4) α) τ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hΓ3_low :
      (∑ r : Fin 3, quotientMetric3 S q m r * Γ3 r) =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 i (fun y => quotientMetric3 S y j m) q +
           pderiv3 j (fun y => quotientMetric3 S y i m) q -
           pderiv3 m (fun y => quotientMetric3 S y i j) q) * u i * u j := by
    dsimp [Γ3]
    unfold christoffel3
    have hpull :
        (∑ r : Fin 3, quotientMetric3 S q m r *
          ∑ i : Fin 3, ∑ j : Fin 3,
            ((1 / 2 : ℝ) * ∑ s : Fin 3, (quotientMetric3 S q)⁻¹ r s *
              (pderiv3 i (fun y => quotientMetric3 S y j s) q +
               pderiv3 j (fun y => quotientMetric3 S y i s) q -
               pderiv3 s (fun y => quotientMetric3 S y i j) q)) * u i * u j) =
        (1 / 2 : ℝ) * ∑ s : Fin 3,
          (∑ r : Fin 3, quotientMetric3 S q m r * (quotientMetric3 S q)⁻¹ r s) *
            (∑ i : Fin 3, ∑ j : Fin 3,
              (pderiv3 i (fun y => quotientMetric3 S y j s) q +
               pderiv3 j (fun y => quotientMetric3 S y i s) q -
               pderiv3 s (fun y => quotientMetric3 S y i j) q) * u i * u j) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hpull]
    simp_rw [hHinv]
    simp
  have hΓ4_low : ∀ α : Fin 4,
      (∑ σ : Fin 4, S.g x α σ * Γ4 σ) =
        (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (pderiv4 μ (fun y => S.g y ν α) x +
           pderiv4 ν (fun y => S.g y μ α) x -
           pderiv4 α (fun y => S.g y μ ν) x) * X μ * X ν := by
    intro α
    dsimp [Γ4]
    unfold christoffel4
    have hpull :
        (∑ σ : Fin 4, S.g x α σ *
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((1 / 2 : ℝ) * ∑ τ : Fin 4, (S.g x)⁻¹ σ τ *
              (pderiv4 μ (fun y => S.g y ν τ) x +
               pderiv4 ν (fun y => S.g y μ τ) x -
               pderiv4 τ (fun y => S.g y μ ν) x)) * X μ * X ν) =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (∑ σ : Fin 4, S.g x α σ * (S.g x)⁻¹ σ τ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              (pderiv4 μ (fun y => S.g y ν τ) x +
               pderiv4 ν (fun y => S.g y μ τ) x -
               pderiv4 τ (fun y => S.g y μ ν) x) * X μ * X ν) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hpull]
    simp_rw [hGinv α]
    simp
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hT_eq : S.g x 0 0 * X 0 + S.g x 0 1 * X 1 + S.g x 0 2 * X 2 + S.g x 0 3 * X 3 = 0 := by
    have h0 := horthT
    unfold bilinForm4 stationaryVec4 at h0
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at h0
    norm_num at h0
    exact h0
  have hnull_eq :
      ∑ μ : Fin 4, ∑ ν : Fin 4, X μ * S.g x μ ν * X ν = 0 := hnull
  have hgs10 : S.g x 1 0 = S.g x 0 1 := hgs 1 0
  have hgs20 : S.g x 2 0 = S.g x 0 2 := hgs 2 0
  have hgs30 : S.g x 3 0 = S.g x 0 3 := hgs 3 0
  have hgs21 : S.g x 2 1 = S.g x 1 2 := hgs 2 1
  have hgs31 : S.g x 3 1 = S.g x 1 3 := hgs 3 1
  have hgs32 : S.g x 3 2 = S.g x 2 3 := hgs 3 2
  have hrhs_split :
      (∑ r : Fin 3, quotientMetric3 S q m r * rhs r) =
        (S.g x 0 0 * (∑ σ : Fin 4, S.g x m.succ σ * Γ4 σ) -
         S.g x 0 m.succ * (∑ σ : Fin 4, S.g x 0 σ * Γ4 σ)) +
        (dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) q u / S.g x 0 0) *
          (∑ r : Fin 3, quotientMetric3 S q m r * u r) := by
    dsimp only [rhs]
    unfold quotientMetric3
    simp only [Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, h1, h2, h3]
    fin_cases m <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h1, h2, h3]
      try rw [hgs10]
      try rw [hgs20]
      try rw [hgs30]
      ring
  have hhu :
      (∑ r : Fin 3, quotientMetric3 S q m r * u r) =
        S.g x 0 0 * (S.g x m.succ 1 * X 1 + S.g x m.succ 2 * X 2 + S.g x m.succ 3 * X 3) -
        S.g x 0 m.succ * (S.g x 0 1 * X 1 + S.g x 0 2 * X 2 + S.g x 0 3 * X 3) := by
    have hu_apply : ∀ i : Fin 3, u i = X i.succ := fun _ => rfl
    unfold quotientMetric3
    simp only [Matrix.of_apply, hu_apply, Fin.sum_univ_three, Fin.isValue, h1, h2, h3]
    ring
  have hu_apply : ∀ i : Fin 3, u i = X i.succ := fun _ => rfl
  have hnull_eq' :
      X 0 * S.g x 0 0 * X 0 + X 0 * S.g x 0 1 * X 1 + X 0 * S.g x 0 2 * X 2 +
        X 0 * S.g x 0 3 * X 3 +
      (X 1 * S.g x 1 0 * X 0 + X 1 * S.g x 1 1 * X 1 + X 1 * S.g x 1 2 * X 2 +
        X 1 * S.g x 1 3 * X 3) +
      (X 2 * S.g x 2 0 * X 0 + X 2 * S.g x 2 1 * X 1 + X 2 * S.g x 2 2 * X 2 +
        X 2 * S.g x 2 3 * X 3) +
      (X 3 * S.g x 3 0 * X 0 + X 3 * S.g x 3 1 * X 1 + X 3 * S.g x 3 2 * X 2 +
        X 3 * S.g x 3 3 * X 3) = 0 := by
    simpa only [Fin.sum_univ_four, Fin.isValue] using hnull_eq
  rw [hgs10, hgs20, hgs30, hgs21, hgs31, hgs32] at hnull_eq'
  have hX0_val : X 0 =
      -(S.g x 0 1 * X 1 + S.g x 0 2 * X 2 + S.g x 0 3 * X 3) / S.g x 0 0 := by
    rw [eq_div_iff hg00_ne]; linarith [hT_eq]
  have hnull_sub :
      S.g x 0 0 * (X 1 * S.g x 1 1 * X 1 + 2 * (X 1 * S.g x 1 2 * X 2) +
        2 * (X 1 * S.g x 1 3 * X 3) + X 2 * S.g x 2 2 * X 2 +
        2 * (X 2 * S.g x 2 3 * X 3) + X 3 * S.g x 3 3 * X 3) -
      (S.g x 0 1 * X 1 + S.g x 0 2 * X 2 + S.g x 0 3 * X 3) ^ 2 = 0 := by
    have h0 := hnull_eq'
    rw [hX0_val] at h0
    field_simp [hg00_ne] at h0
    linarith [h0]
  have hpgs : ∀ μ : Fin 4,
      pderiv4 μ (fun y => S.g y 1 0) x = pderiv4 μ (fun y => S.g y 0 1) x ∧
      pderiv4 μ (fun y => S.g y 2 0) x = pderiv4 μ (fun y => S.g y 0 2) x ∧
      pderiv4 μ (fun y => S.g y 3 0) x = pderiv4 μ (fun y => S.g y 0 3) x ∧
      pderiv4 μ (fun y => S.g y 2 1) x = pderiv4 μ (fun y => S.g y 1 2) x ∧
      pderiv4 μ (fun y => S.g y 3 1) x = pderiv4 μ (fun y => S.g y 1 3) x ∧
      pderiv4 μ (fun y => S.g y 3 2) x = pderiv4 μ (fun y => S.g y 2 3) x :=
    fun μ => ⟨pderiv4_metric_symm S hxΩ μ 0 1, pderiv4_metric_symm S hxΩ μ 0 2,
      pderiv4_metric_symm S hxΩ μ 0 3, pderiv4_metric_symm S hxΩ μ 1 2,
      pderiv4_metric_symm S hxΩ μ 1 3, pderiv4_metric_symm S hxΩ μ 2 3⟩
  have hGoal_mul :
      2 * S.g x 0 0 ^ 2 * (∑ r : Fin 3, quotientMetric3 S q m r * Γ3 r) =
      2 * S.g x 0 0 ^ 2 * (∑ r : Fin 3, quotientMetric3 S q m r * rhs r) := by
    rw [hΓ3_low, hrhs_split, hhu, hΓ4_low m.succ, hΓ4_low 0]
    unfold dirDeriv3
    simp_rw [hp3_h, hp3_g, hu_apply]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, h1, h2, h3, hpg0]
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, h1, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 1).2.2.2.1, (hpgs 1).2.2.2.2.1, (hpgs 1).2.2.2.2.2,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1, (hpgs 2).2.2.2.1,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1, (hpgs 3).2.2.2.2.1]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (S.g x 0 0) * pderiv4 1 (fun y => S.g y 0 0) x * (-hnull_sub)
    · simp only [Fin.mk_one, Fin.isValue, h2, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1,
        (hpgs 2).2.2.2.1, (hpgs 2).2.2.2.2.1, (hpgs 2).2.2.2.2.2,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1, (hpgs 3).2.2.2.2.2]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (S.g x 0 0) * pderiv4 2 (fun y => S.g y 0 0) x * (-hnull_sub)
    · simp only [Fin.reduceFinMk, Fin.isValue, h3, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1,
        (hpgs 3).2.2.2.1, (hpgs 3).2.2.2.2.1, (hpgs 3).2.2.2.2.2]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (S.g x 0 0) * pderiv4 3 (fun y => S.g y 0 0) x * (-hnull_sub)
  have h2g_ne : 2 * S.g x 0 0 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hg00_ne)
  exact mul_left_cancel₀ h2g_ne hGoal_mul

/-- Stationary `T`-orthogonal null Hessian reduction (Radu eq. `(2.18)`):
if `f_3 : ℝ³ → ℝ` is `C²` at `q = spatialProj4 x ∈ Q_+` and `X ∈ ℝ⁴` satisfies
`X(f_3 ∘ π) = g(X, X) = g(T, X) = 0`, then
`covHessian4 S.g (f_3 ∘ spatialProj4) x X X = covHessian3 (quotientMetric3 S) f_3 q (spatialProj4 X) (spatialProj4 X)`. -/
lemma covHessian4_stationary_eq_covHessian3_quotientMetric3
    (S : RotatingDegenerateVacuumExterior4)
    {f₃ : Vec3 → ℝ} {x : Vec4}
    (hq : spatialProj4 x ∈ S.openErgoregion3)
    (hf₃ : ContDiffAt ℝ 2 f₃ (spatialProj4 x))
    {X : Vec4}
    (htan : dirDeriv4 (fun y => f₃ (spatialProj4 y)) x X = 0)
    (hnull : quadForm4 (S.g x) X = 0)
    (horthT : bilinForm4 (S.g x) (stationaryVec4 x) X = 0) :
    covHessian4 S.g (fun y => f₃ (spatialProj4 y)) x X X =
      covHessian3 (quotientMetric3 S) f₃ (spatialProj4 x) (spatialProj4 X) (spatialProj4 X) := by
  let q := spatialProj4 x
  let u := spatialProj4 X
  let f : Vec4 → ℝ := fun y => f₃ (spatialProj4 y)
  have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
  have hgx : S.g x = S.g (spacetimePoint4 0 q) := by
    have h1 := S.metric_spacetimePoint4_eq hqΩ (x 0)
    have h2 : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [h2] at h1
    exact h1
  have hchris_x : ∀ σ μ ν : Fin 4,
      christoffel4 S.g x σ μ ν = christoffel4 S.g (spacetimePoint4 0 q) σ μ ν := by
    intro σ μ ν
    have h1 := S.christoffel4_spacetimePoint4_eq hqΩ (x 0) σ μ ν
    have h2 : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [h2] at h1
    exact h1
  have hf₃_cd1 : ContDiffAt ℝ 1 f₃ q := hf₃.of_le one_le_two
  have hf₃_diff : DifferentiableAt ℝ f₃ q := hf₃_cd1.differentiableAt one_ne_zero
  have hp1_x : ∀ ν : Fin 4,
      pderiv4 ν f x = Fin.cases 0 (fun j => pderiv3 j f₃ q) ν :=
    pderiv4_comp_spatialProj4 hf₃_diff
  have hp3_diff : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv3 j f₃) q := by
    intro j
    let evj : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
    have hcd1 : ContDiffAt ℝ 1 (evj ∘ fderiv ℝ f₃) q :=
      evj.contDiff.contDiffAt.comp q (hf₃.fderiv_right (m := 1) (by norm_num))
    exact hcd1.differentiableAt one_ne_zero
  have hev_diff : ∀ᶠ z : Vec3 in nhds q, DifferentiableAt ℝ f₃ z := by
    filter_upwards [hf₃_cd1.eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  have hp2_x : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν f) x =
        Fin.cases 0 (fun i => Fin.cases 0 (fun j => pderiv3 i (pderiv3 j f₃) q) ν) μ := by
    intro μ ν
    have hev_p1 : pderiv4 ν f =ᶠ[nhds x]
        fun y => Fin.cases (0 : ℝ) (fun j => pderiv3 j f₃ (spatialProj4 y)) ν := by
      filter_upwards [continuous_spatialProj4.continuousAt.preimage_mem_nhds hev_diff] with y hy
      exact pderiv4_comp_spatialProj4 hy ν
    rw [pderiv4_eq_of_eventuallyEq hev_p1]
    refine Fin.cases ?_ ?_ ν
    · change pderiv4 μ (fun _ => (0 : ℝ)) x = _
      rw [pderiv4_const]
      exact Fin.cases rfl (fun _ => rfl) μ
    · intro j
      change pderiv4 μ (fun y => pderiv3 j f₃ (spatialProj4 y)) x = _
      have h := pderiv4_comp_spatialProj4 (f₃ := pderiv3 j f₃) (x := x) (hp3_diff j) μ
      rw [h]
      exact Fin.cases rfl (fun _ => rfl) μ
  have hu_apply : ∀ k : Fin 3, u k = X k.succ := fun _ => rfl
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hfc0 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 0 = 0 := fun _ => rfl
  have hfc1 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 1 = g 0 := fun _ => rfl
  have hfc2 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 2 = g 1 := fun _ => rfl
  have hfc3 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 3 = g 2 := fun _ => rfl
  have htan3 : (∑ k : Fin 3, u k * pderiv3 k f₃ q) = 0 := by
    have h0 := htan
    unfold dirDeriv4 at h0
    change (∑ ν : Fin 4, X ν * pderiv4 ν f x) = 0 at h0
    simp_rw [hp1_x] at h0
    simp only [Fin.sum_univ_four, Fin.isValue, hfc0, hfc1, hfc2, hfc3] at h0
    simp_rw [hu_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3]
    linarith [h0]
  unfold covHessian4 covHessian3
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
      (pderiv4 μ (pderiv4 ν f) x -
       ∑ σ : Fin 4, christoffel4 S.g x σ μ ν * pderiv4 σ f x) * X μ * X ν) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      (pderiv3 i (pderiv3 j f₃) q -
       ∑ k : Fin 3, christoffel3 (quotientMetric3 S) q k i j * pderiv3 k f₃ q) * u i * u j
  simp_rw [hp2_x, hp1_x, hchris_x]
  have hnull0 : quadForm4 (S.g (spacetimePoint4 0 q)) X = 0 := by rwa [← hgx]
  have horth0 : bilinForm4 (S.g (spacetimePoint4 0 q))
      (stationaryVec4 (spacetimePoint4 0 q)) X = 0 := by
    change bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 x) X = 0
    rwa [← hgx]
  have hquad_rel := fun k : Fin 3 =>
    quotientMetric3_christoffel_quad_eq S hq hnull0 horth0 k
  have hlhs :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (Fin.cases (0 : ℝ) (fun i => Fin.cases (0 : ℝ) (fun j => pderiv3 i (pderiv3 j f₃) q) ν) μ -
         ∑ σ : Fin 4, christoffel4 S.g (spacetimePoint4 0 q) σ μ ν *
           Fin.cases (0 : ℝ) (fun k => pderiv3 k f₃ q) σ) * X μ * X ν) =
      (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f₃) q * u i * u j) -
      ∑ k : Fin 3,
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (spacetimePoint4 0 q) k.succ μ ν * X μ * X ν) *
        pderiv3 k f₃ q := by
    simp_rw [hu_apply]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, h1, h2, h3,
      hfc0, hfc1, hfc2, hfc3]
    ring
  have hrhs :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (pderiv3 i (pderiv3 j f₃) q -
         ∑ k : Fin 3, christoffel3 (quotientMetric3 S) q k i j * pderiv3 k f₃ q) * u i * u j) =
      (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f₃) q * u i * u j) -
      ∑ k : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q k i j * u i * u j) *
        pderiv3 k f₃ q := by
    simp only [Fin.sum_univ_three, Fin.isValue]; ring
  rw [hlhs, hrhs]
  have hsum_eq :
      (∑ k : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q k i j * u i * u j) *
        pderiv3 k f₃ q) =
      (∑ k : Fin 3,
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (spacetimePoint4 0 q) k.succ μ ν * X μ * X ν) *
        pderiv3 k f₃ q) := by
    have hstep : ∀ k : Fin 3,
        (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q k i j * u i * u j) *
          pderiv3 k f₃ q =
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (spacetimePoint4 0 q) k.succ μ ν * X μ * X ν) * pderiv3 k f₃ q +
        (dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) q u /
          S.g (spacetimePoint4 0 q) 0 0) * (u k * pderiv3 k f₃ q) := by
      intro k
      have hk : (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (quotientMetric3 S) q k i j * u i * u j) =
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (spacetimePoint4 0 q) k.succ μ ν * X μ * X ν) +
          (dirDeriv3 (fun y => S.g (spacetimePoint4 0 y) 0 0) q u /
            S.g (spacetimePoint4 0 q) 0 0) * u k := hquad_rel k
      rw [hk]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htan3, mul_zero, add_zero]
  rw [hsum_eq]

/-! ### 3. Admissible periodic Killing extensions, pushforwards, and Radu Lemma 3.1 (Part I) -/

/-- Admissible `2π`-periodic `T`-commuting smooth Killing extension `(W, Z, Φ)` of the validated
degenerate collar `(P.C_plus, S.Z_col)` inside `S.Q` (Radu eq. `(3.1)`). -/
structure IsAdmissibleErgoregionKillingExt4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    (W : Set Vec3) (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) : Prop where
  W_open : IsOpen W
  W_connected : IsConnected W
  W_sub_Q : W ⊆ S.Q
  C_plus_sub_W : P.C_plus ⊆ W
  periodic_flow : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W)
  agrees_on_C_plus : ∀ x ∈ stationaryCylinder4 P.C_plus, Z x = S.Z_col x

/-- Any periodic Killing flow `(Z, Φ)` on an open domain `U` pushes both `Z` and `T = ∂₀` forward
to themselves (`(dΦ_θ)_x Z_x = Z_{Φ_θ x}` and `(dΦ_θ)_x T_x = T_{Φ_θ x}`), preserves `Z ≠ 0`
along every orbit, and keeps `killingNorm4 Z g` constant along every orbit. -/
lemma IsPeriodicKillingFlow4.pushforward_and_norm_const
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {Ω U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hflow : IsPeriodicKillingFlow4 Z Φ g U) :
    (∀ θ : ℝ, ∀ x ∈ U, fderiv ℝ (Φ θ) x (Z x) = Z (Φ θ x)) ∧
    (∀ θ : ℝ, ∀ x ∈ U, fderiv ℝ (Φ θ) x (stationaryVec4 x) = stationaryVec4 (Φ θ x)) ∧
    (∀ θ : ℝ, ∀ x ∈ U, Z x ≠ 0 → Z (Φ θ x) ≠ 0) ∧
    (∀ θ : ℝ, ∀ x ∈ U, killingNorm4 Z g (Φ θ x) = killingNorm4 Z g x) := by
  have hopen_prod : IsOpen (Set.univ ×ˢ U : Set (ℝ × Vec4)) := isOpen_univ.prod hU_open
  have hΦ_cd_at : ∀ (θ : ℝ) {y : Vec4}, y ∈ U →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (θ, y) := by
    intro θ y hy
    rw [contDiffAt_pi]
    intro μ
    exact (hflow.flow_smooth μ).contDiffAt (hopen_prod.mem_nhds ⟨trivial, hy⟩)
  have hΦ_t_diff : ∀ (θ : ℝ) {y : Vec4}, y ∈ U → DifferentiableAt ℝ (Φ θ) y := by
    intro θ y hy
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (Φ θ) y :=
      (hΦ_cd_at θ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (hcd.of_le (by simp)).differentiableAt one_ne_zero
  have hpush_Z : ∀ θ : ℝ, ∀ x ∈ U, fderiv ℝ (Φ θ) x (Z x) = Z (Φ θ x) := by
    intro θ x hx
    have hhd_x : HasDerivAt (fun τ => Φ τ x) (Z x) 0 := by
      have hcoord : ∀ μ : Fin 4, HasDerivAt (fun τ => Φ τ x μ) (Z x μ) 0 := by
        intro μ
        have h := hflow.hasDerivAt_flow hU_open hx 0 μ
        rwa [hflow.flow_zero x hx] at h
      have heq : (fun τ => Φ τ x) = fun τ => ∑ μ : Fin 4, (Φ τ x μ) • basisVec4 μ := by
        ext τ ν; exact congr_fun (vec4_eq_sum_basisVec4 (Φ τ x)) ν
      have hZ_eq : Z x = ∑ μ : Fin 4, (Z x μ) • basisVec4 μ := vec4_eq_sum_basisVec4 (Z x)
      rw [heq, hZ_eq]
      exact HasDerivAt.fun_sum fun μ _ => (hcoord μ).smul_const (basisVec4 μ)
    have hpt0 : Φ 0 x = x := hflow.flow_zero x hx
    have hfd : HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x) (Φ 0 x) := by
      rw [hpt0]; exact (hΦ_t_diff θ hx).hasFDerivAt
    have hcomp : HasDerivAt (fun τ => Φ θ (Φ τ x)) (fderiv ℝ (Φ θ) x (Z x)) 0 :=
      hfd.comp_hasDerivAt 0 hhd_x
    have hhd_lhs : HasDerivAt (fun τ => Φ (θ + τ) x) (Z (Φ θ x)) 0 := by
      have hcoord : ∀ μ : Fin 4, HasDerivAt (fun τ => Φ (θ + τ) x μ) (Z (Φ θ x) μ) 0 := by
        intro μ
        have hhd_θ : HasDerivAt (fun s => Φ s x μ) (Z (Φ θ x) μ) (θ + (0 : ℝ)) := by
          simpa using hflow.hasDerivAt_flow hU_open hx θ μ
        have h := hhd_θ.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ)
        rw [one_smul] at h
        exact h
      have heq : (fun τ => Φ (θ + τ) x) = fun τ => ∑ μ : Fin 4, (Φ (θ + τ) x μ) • basisVec4 μ := by
        ext τ ν; exact congr_fun (vec4_eq_sum_basisVec4 (Φ (θ + τ) x)) ν
      have hZ_eq : Z (Φ θ x) = ∑ μ : Fin 4, (Z (Φ θ x) μ) • basisVec4 μ :=
        vec4_eq_sum_basisVec4 (Z (Φ θ x))
      rw [heq, hZ_eq]
      exact HasDerivAt.fun_sum fun μ _ => (hcoord μ).smul_const (basisVec4 μ)
    have hfun_eq : (fun τ => Φ (θ + τ) x) = (fun τ => Φ θ (Φ τ x)) := by
      ext τ μ; rw [hflow.flow_add θ τ x hx]
    rw [hfun_eq] at hhd_lhs
    exact hcomp.unique hhd_lhs
  have hpush_T : ∀ θ : ℝ, ∀ x ∈ U,
      fderiv ℝ (Φ θ) x (stationaryVec4 x) = stationaryVec4 (Φ θ x) := by
    intro θ x hx
    have hhd_s : ∀ y : Vec4, HasDerivAt (fun s => stationaryFlow4 s y) (stationaryVec4 y) 0 := by
      intro y
      have hcoord : ∀ μ : Fin 4,
          HasDerivAt (fun s => stationaryFlow4 s y μ) (stationaryVec4 y μ) 0 := by
        intro μ
        refine Fin.cases ?_ ?_ μ
        · simpa [stationaryFlow4, spacetimePoint4, stationaryVec4, basisVec4] using
            (hasDerivAt_id 0).const_add (y 0)
        · intro i
          simpa [stationaryFlow4, spacetimePoint4, spatialProj4, stationaryVec4, basisVec4] using
            hasDerivAt_const (0 : ℝ) (y i.succ)
      have heq : (fun s => stationaryFlow4 s y) =
          fun s => ∑ μ : Fin 4, (stationaryFlow4 s y μ) • basisVec4 μ := by
        ext s ν; exact congr_fun (vec4_eq_sum_basisVec4 (stationaryFlow4 s y)) ν
      have hT_eq : stationaryVec4 y = ∑ μ : Fin 4, (stationaryVec4 y μ) • basisVec4 μ :=
        vec4_eq_sum_basisVec4 (stationaryVec4 y)
      rw [heq, hT_eq]
      exact HasDerivAt.fun_sum fun μ _ => (hcoord μ).smul_const (basisVec4 μ)
    have hpt0 : stationaryFlow4 0 x = x := by
      ext μ; cases μ using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    have hfd : HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) x) (stationaryFlow4 0 x) := by
      rw [hpt0]; exact (hΦ_t_diff θ hx).hasFDerivAt
    have hcomp : HasDerivAt (fun s => Φ θ (stationaryFlow4 s x))
        (fderiv ℝ (Φ θ) x (stationaryVec4 x)) 0 :=
      hfd.comp_hasDerivAt 0 (hhd_s x)
    have hfun_eq : (fun s => Φ θ (stationaryFlow4 s x)) =
        (fun s => stationaryFlow4 s (Φ θ x)) := by
      ext s μ; rw [hflow.flow_stationary θ s x hx]
    rw [hfun_eq] at hcomp
    exact hcomp.unique (hhd_s (Φ θ x))
  have hZ_ne : ∀ θ : ℝ, ∀ x ∈ U, Z x ≠ 0 → Z (Φ θ x) ≠ 0 := by
    intro θ x hx hne hzero
    apply hne
    have hy : Φ θ x ∈ U := hflow.flow_maps θ x hx
    have hback := hpush_Z (-θ) (Φ θ x) hy
    have hinv : Φ (-θ) (Φ θ x) = x := by
      rw [← hflow.flow_add (-θ) θ x hx, neg_add_cancel, hflow.flow_zero x hx]
    rw [hzero, map_zero, hinv] at hback
    exact hback.symm
  have hnorm_const : ∀ θ : ℝ, ∀ x ∈ U, killingNorm4 Z g (Φ θ x) = killingNorm4 Z g x := by
    intro θ x hx
    let φ : ℝ → ℝ := fun s => killingNorm4 Z g (Φ s x)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
      intro s
      let y := Φ s x
      have hyU : y ∈ U := hflow.flow_maps s x hx
      have hyΩ : y ∈ Ω := hU_sub hyU
      have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) y := fun a b =>
        (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hyΩ)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hZ_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) y := fun a =>
        (((hflow.killing.smooth a).contDiffAt (hU_open.mem_nhds hyU)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hkn_diff : DifferentiableAt ℝ (killingNorm4 Z g) y := by
        unfold killingNorm4 quadForm4 bilinForm4
        exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hZ_diff μ).fun_mul (hg_diff μ ν)).fun_mul (hZ_diff ν)
      have hcomp := hasDerivAt_comp_vec4_curve hkn_diff
        (fun μ => hflow.hasDerivAt_flow hU_open hx s μ)
      have hd_norm : ∀ ρ : Fin 4,
          pderiv4 ρ (killingNorm4 Z g) y =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              (pderiv4 ρ (fun z => Z z μ) y * g y μ ν * Z y ν +
               Z y μ * pderiv4 ρ (fun z => g z μ ν) y * Z y ν +
               Z y μ * g y μ ν * pderiv4 ρ (fun z => Z z ν) y) := by
        intro ρ
        unfold killingNorm4 quadForm4 bilinForm4
        rw [pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hZ_diff μ).fun_mul (hg_diff μ ν)).fun_mul (hZ_diff ν)) ρ]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (fun ν _ =>
          ((hZ_diff μ).fun_mul (hg_diff μ ν)).fun_mul (hZ_diff ν)) ρ]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderiv4_mul ((hZ_diff μ).fun_mul (hg_diff μ ν)) (hZ_diff ν) ρ,
            pderiv4_mul (hZ_diff μ) (hg_diff μ ν) ρ]
        ring
      have hdir0 : (∑ ρ : Fin 4, Z y ρ * pderiv4 ρ (killingNorm4 Z g) y) = 0 := by
        simp_rw [hd_norm]
        have halg :
            (∑ ρ : Fin 4, Z y ρ *
              ∑ μ : Fin 4, ∑ ν : Fin 4,
                (pderiv4 ρ (fun z => Z z μ) y * g y μ ν * Z y ν +
                 Z y μ * pderiv4 ρ (fun z => g z μ ν) y * Z y ν +
                 Z y μ * g y μ ν * pderiv4 ρ (fun z => Z z ν) y)) =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              Z y μ * lieDerivMetric4 Z g y μ ν * Z y ν := by
          unfold lieDerivMetric4
          simp only [Fin.sum_univ_four]; ring
        rw [halg]
        simp [hflow.killing.killing y hyU]
      rw [hdir0] at hcomp
      exact hcomp
    have h0 : φ 0 = killingNorm4 Z g x := by dsimp [φ]; rw [hflow.flow_zero x hx]
    rcases le_total 0 θ with hle | hle
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun u _ => (hφ_deriv u).hasDerivWithinAt)
        (fun _ _ => by simp)
        (convex_Icc 0 θ) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h0] at hmvt
      exact hmvt
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun u _ => (hφ_deriv u).hasDerivWithinAt)
        (fun _ _ => by simp)
        (convex_Icc θ 0) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h0] at hmvt
      exact hmvt.symm
  exact ⟨hpush_Z, hpush_T, hZ_ne, hnorm_const⟩

/-- Radu Lemma 3.1 (Part I: axis-evaluated circularity, twist orthogonality `Z(ψ) = 0`, and
strict spacelikeness `0 < g(Z, Z)` off `{Z = 0}`):
on any admissible extension `(W, Z, Φ)`, both Papapetrou–Carter circularity 4-forms vanish on
`ℝ × W`, `Z` is orthogonal to `ω^T`, and `0 < killingNorm4 Z S.g x` wherever `Z x ≠ 0`. -/
theorem admissible_ext_circularity_and_spacelike
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ) :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W) ∧
    (∀ x ∈ stationaryCylinder4 W,
      (∑ u : Fin 4, Z x u * twistOneForm4 S.g stationaryVec4 x u) = 0) ∧
    (∀ x ∈ stationaryCylinder4 W, Z x ≠ 0 → 0 < killingNorm4 Z S.g x) := by
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hadm.W_open
  have hUW_conn : IsConnected (stationaryCylinder4 W) :=
    isConnected_stationaryCylinder4 hadm.W_connected
  have hW_sub_Ω : W ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hUW_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => hW_sub_Ω hx
  obtain ⟨x_ax, hx_ax_C, hZ_col_ax⟩ := P.axis_in_C_plus
  have hx_ax_W : x_ax ∈ stationaryCylinder4 W := hadm.C_plus_sub_W hx_ax_C
  have hZ_ax : Z x_ax = 0 := by rw [hadm.agrees_on_C_plus x_ax hx_ax_C, hZ_col_ax]
  obtain ⟨hcirc, hZω⟩ := papapetrou_circularity_of_zero_point S
    hUW_open hUW_conn.isPreconnected hUW_sub_Ω
    hadm.periodic_flow.killing hadm.periodic_flow.commutes_stationary hx_ax_W hZ_ax
  refine ⟨hcirc, hZω, ?_⟩
  intro x hx hZ_ne
  by_contra hnot_pos
  have hle0 : killingNorm4 Z S.g x ≤ 0 := not_lt.mp hnot_pos
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨_, _, hZ_ne_orb, hnorm_const⟩ :=
    hpflow.pushforward_and_norm_const S.vacuum.toIsSmoothLorentzianMetric4 hUW_open hUW_sub_Ω
  obtain ⟨ϑ, hϑ_cd, _, _, _, hϑ_causal⟩ := S.exists_equivariant_temporal_function
  have hUQ_open : IsOpen (stationaryCylinder4 S.Q) := isOpen_stationaryCylinder4 S.isOpen_Q
  let f : ℝ → ℝ := fun θ => ϑ (Φ θ x)
  have hf_deriv : ∀ θ : ℝ, HasDerivAt f (dirDeriv4 ϑ (Φ θ x) (Z (Φ θ x))) θ := by
    intro θ
    have hyW : Φ θ x ∈ stationaryCylinder4 W := hpflow.flow_maps θ x hx
    have hyQ : Φ θ x ∈ stationaryCylinder4 S.Q := hadm.W_sub_Q hyW
    have hϑ_diff : DifferentiableAt ℝ ϑ (Φ θ x) :=
      ((hϑ_cd.contDiffAt (hUQ_open.mem_nhds hyQ)).of_le (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4_curve hϑ_diff
      (fun μ => hpflow.hasDerivAt_flow hUW_open hx θ μ)
  have hf_end : f 0 = f (2 * Real.pi) := by
    dsimp [f]
    rw [hpflow.flow_zero x hx, hpflow.flow_period x hx]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hf_cont : ContinuousOn f (Icc 0 (2 * Real.pi)) :=
    fun θ _ => (hf_deriv θ).continuousAt.continuousWithinAt
  obtain ⟨θ₀, hθ₀_Ioo, hderiv0⟩ := exists_deriv_eq_zero h2pi_pos hf_cont hf_end
  have hd_eq : deriv f θ₀ = dirDeriv4 ϑ (Φ θ₀ x) (Z (Φ θ₀ x)) := (hf_deriv θ₀).deriv
  rw [hd_eq] at hderiv0
  have hy₀_Q : Φ θ₀ x ∈ stationaryCylinder4 S.Q := hadm.W_sub_Q (hpflow.flow_maps θ₀ x hx)
  have hZy₀_ne : Z (Φ θ₀ x) ≠ 0 := hZ_ne_orb θ₀ x hx hZ_ne
  have hZy₀_causal : quadForm4 (S.g (Φ θ₀ x)) (Z (Φ θ₀ x)) ≤ 0 := by
    change killingNorm4 Z S.g (Φ θ₀ x) ≤ 0
    rw [hnorm_const θ₀ x hx]; exact hle0
  exact hϑ_causal (Φ θ₀ x) hy₀_Q (Z (Φ θ₀ x)) hZy₀_ne hZy₀_causal hderiv0


/-- Time derivative at `s = 0` of the spatial Jacobian `fderiv ℝ (Φ s) y₀` of a complete periodic
Killing flow equals `fderiv ℝ Z y₀`. -/
lemma IsPeriodicKillingFlow4.hasDerivAt_fderiv_zero
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    (hU_open : IsOpen U) {y₀ : Vec4} (hy₀ : y₀ ∈ U) (u : Vec4) (σ : Fin 4) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (Φ s) y₀ u σ)
      (∑ μ : Fin 4, u μ * pderiv4 μ (fun z => Z z σ) y₀) 0 := by
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΦ_diff : ∀ β : ℝ, ∀ y ∈ U, DifferentiableAt ℝ (Φ β) y := by
    intro β y hy
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Φ β z) y :=
      hp.comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (hcomp.of_le (by simp)).differentiableAt one_ne_zero
  let Ψ : ℝ × Vec4 → ℝ := fun p => Φ p.1 p.2 σ
  have hΨ_open : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU_open
  have hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ ((Set.univ : Set ℝ) ×ˢ U) :=
    hflow.flow_smooth σ
  have hdfΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) ((Set.univ : Set ℝ) ×ˢ U) :=
    hΨ_smooth.fderiv_of_isOpen hΨ_open (by simp)
  have hdfΨ_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, y₀) :=
    ((hdfΨ_smooth.contDiffAt
      (hΨ_open.mem_nhds ⟨trivial, hy₀⟩)).of_le (by simp)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), u) =
      fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec4)) := by
    refine second_derivative_symmetric_of_eventually (f := Ψ) ?_ hdfΨ_diff.hasFDerivAt _ _
    filter_upwards [hΨ_open.mem_nhds ⟨trivial, hy₀⟩] with p hp
    exact (((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hlhs : HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (s, y₀) ((0 : ℝ), u))
      (fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), u)) 0 := by
    have hin : HasDerivAt (fun s : ℝ => (s, y₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀)
    have hcomp1 := HasFDerivAt.comp_hasDerivAt 0 (l := fderiv ℝ Ψ)
      (f := fun s : ℝ => (s, y₀)) hdfΨ_diff.hasFDerivAt hin
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt 0 hcomp1
  have hlhs_eq : (fun s : ℝ => fderiv ℝ (Φ s) y₀ u σ) =ᶠ[nhds 0]
      fun s : ℝ => fderiv ℝ Ψ (s, y₀) ((0 : ℝ), u) := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hΨ_at : DifferentiableAt ℝ Ψ (s, y₀) :=
      ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hy₀⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin_y : HasFDerivAt (fun z : Vec4 => (s, z))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) y₀ :=
      (hasFDerivAt_const s y₀).prodMk (hasFDerivAt_id y₀)
    have hc1 : HasFDerivAt (fun z : Vec4 => Φ s z σ)
        ((fderiv ℝ Ψ (s, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y₀ :=
      hΨ_at.hasFDerivAt.comp y₀ hin_y
    have hc2 : HasFDerivAt (fun z : Vec4 => Φ s z σ)
        ((coordCLM4 σ).comp (fderiv ℝ (Φ s) y₀)) y₀ :=
      (coordCLM4 σ).hasFDerivAt.comp y₀ (hΦ_diff s y₀ hy₀).hasFDerivAt
    have heq_clm := hc2.unique hc1
    simpa using congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) heq_clm
  have hrhs_Z : fderiv ℝ (fderiv ℝ Ψ) (0, y₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec4)) =
      ∑ μ : Fin 4, u μ * pderiv4 μ (fun z => Z z σ) y₀ := by
    have hin_z : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) y₀ :=
      (hasFDerivAt_const (0 : ℝ) y₀).prodMk (hasFDerivAt_id y₀)
    have hc1 : HasFDerivAt (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4)))
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).comp
          (fderiv ℝ (fderiv ℝ Ψ) (0, y₀))).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).hasFDerivAt.comp (0, y₀)
        hdfΨ_diff.hasFDerivAt).comp y₀ hin_z
    have hev_Z : (fun z : Vec4 => fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) =ᶠ[nhds y₀]
        fun z : Vec4 => Z z σ := by
      filter_upwards [hU_open.mem_nhds hy₀] with z hz
      have hΨ_z : DifferentiableAt ℝ Ψ (0, z) :=
        ((hΨ_smooth.contDiffAt (hΨ_open.mem_nhds ⟨trivial, hz⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd_z : HasDerivAt (fun s : ℝ => Φ s z σ)
          (fderiv ℝ Ψ (0, z) ((1 : ℝ), (0 : Vec4))) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (l := Ψ) (f := fun s : ℝ => (s, z))
          hΨ_z.hasFDerivAt ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
      have h0z := hflow.hasDerivAt_flow hU_open hz 0 σ
      rw [hflow.flow_zero z hz] at h0z
      exact hd_z.unique h0z
    have hcZ := hc1.congr_of_eventuallyEq hev_Z.symm
    have hfdZ := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) hcZ.fderiv
    rw [fderiv_apply_eq_sum_pderiv4 (fun z => Z z σ) y₀ u] at hfdZ
    simpa using hfdZ.symm
  rw [hsymm, hrhs_Z] at hlhs
  exact hlhs.congr_of_eventuallyEq hlhs_eq

/-- Finite isometry property `(Φ α)^* g = g` (in bilinear-form form) for any complete periodic
Killing flow `IsPeriodicKillingFlow4 Z Φ g U`. -/
lemma IsPeriodicKillingFlow4.isometry
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U Ω : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    (hg : IsSmoothLorentzianMetric4 g Ω) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (α : ℝ) {x : Vec4} (hx : x ∈ U) (v w : Vec4) :
    bilinForm4 (g (Φ α x)) (fderiv ℝ (Φ α) x v) (fderiv ℝ (Φ α) x w) =
      bilinForm4 (g x) v w := by
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΦ_diff : ∀ β : ℝ, ∀ y ∈ U, DifferentiableAt ℝ (Φ β) y := by
    intro β y hy
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Φ β z) y :=
      hp.comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (hcomp.of_le (by simp)).differentiableAt one_ne_zero
  let H : ℝ → ℝ := fun β =>
    bilinForm4 (g (Φ β x)) (fderiv ℝ (Φ β) x v) (fderiv ℝ (Φ β) x w)
  have hH_deriv : ∀ β₀ : ℝ, HasDerivAt H 0 β₀ := by
    intro β₀
    let y₀ : Vec4 := Φ β₀ x
    have hy₀ : y₀ ∈ U := hflow.flow_maps β₀ x hx
    have hy₀_Ω : y₀ ∈ Ω := hU_sub hy₀
    let v₀ : Vec4 := fderiv ℝ (Φ β₀) x v
    let w₀ : Vec4 := fderiv ℝ (Φ β₀) x w
    have hH_shift : (fun s : ℝ => H (β₀ + s)) =ᶠ[nhds 0]
        fun s : ℝ => bilinForm4 (g (Φ s y₀))
          (fderiv ℝ (Φ s) y₀ v₀) (fderiv ℝ (Φ s) y₀ w₀) := by
      refine Filter.Eventually.of_forall fun s => ?_
      have hev_y : Φ (β₀ + s) =ᶠ[nhds x] fun z => Φ s (Φ β₀ z) := by
        filter_upwards [hU_open.mem_nhds hx] with z hz
        rw [add_comm β₀ s, hflow.flow_add s β₀ z hz]
      have hfd_eq : fderiv ℝ (Φ (β₀ + s)) x =
          (fderiv ℝ (Φ s) y₀).comp (fderiv ℝ (Φ β₀) x) := by
        have h1 : HasFDerivAt (fun z => Φ s (Φ β₀ z))
            ((fderiv ℝ (Φ s) y₀).comp (fderiv ℝ (Φ β₀) x)) x :=
          (hΦ_diff s y₀ hy₀).hasFDerivAt.comp x (hΦ_diff β₀ x hx).hasFDerivAt
        exact (h1.congr_of_eventuallyEq hev_y).fderiv
      have hy_eq : Φ (β₀ + s) x = Φ s y₀ := by
        rw [add_comm β₀ s, hflow.flow_add s β₀ x hx]
      dsimp only [H]
      rw [hy_eq, hfd_eq]
      rfl
    have hfd_zero : ∀ u : Vec4, fderiv ℝ (Φ 0) y₀ u = u := by
      intro u
      have hev0 : Φ 0 =ᶠ[nhds y₀] id := by
        filter_upwards [hU_open.mem_nhds hy₀] with z hz
        exact hflow.flow_zero z hz
      have h1 : HasFDerivAt (Φ 0) (ContinuousLinearMap.id ℝ Vec4) y₀ :=
        (hasFDerivAt_id y₀).congr_of_eventuallyEq hev0
      rw [h1.fderiv]; rfl
    have hΦ0_y : Φ 0 y₀ = y₀ := hflow.flow_zero y₀ hy₀
    have hg_deriv : ∀ a b : Fin 4,
        HasDerivAt (fun s : ℝ => g (Φ s y₀) a b)
          (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z a b) y₀) 0 := by
      intro a b
      have hg_diff : DifferentiableAt ℝ (fun z => g z a b) y₀ :=
        (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hy₀_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec4_curve (by rwa [hΦ0_y])
        (fun ρ => hflow.hasDerivAt_flow hU_open hy₀ 0 ρ)
      rwa [hΦ0_y] at hc
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => bilinForm4 (g (Φ s y₀))
          (fderiv ℝ (Φ s) y₀ v₀) (fderiv ℝ (Φ s) y₀ w₀))
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
           v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) 0 := by
      unfold bilinForm4
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      have h1 := hflow.hasDerivAt_fderiv_zero hU_open hy₀ v₀ μ
      have h2 := hg_deriv μ ν
      have h3 := hflow.hasDerivAt_fderiv_zero hU_open hy₀ w₀ ν
      have h12 := h1.fun_mul h2
      have h123 := h12.fun_mul h3
      convert h123 using 1
      simp only [hfd_zero v₀, hfd_zero w₀, hΦ0_y]
      ring
    have hlie0 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
           v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) = 0 := by
      have halg :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
             v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
             v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, v₀ μ * lieDerivMetric4 Z g y₀ μ ν * w₀ ν := by
        unfold lieDerivMetric4
        simp only [Fin.sum_univ_four]; ring
      rw [halg]
      simp [hflow.killing.killing y₀ hy₀]
    rw [hlie0] at hsum_deriv
    have h0 := hsum_deriv.congr_of_eventuallyEq hH_shift
    let g_sub : ℝ → ℝ := fun t => t - β₀
    have hg_sub : HasDerivAt g_sub 1 β₀ := (hasDerivAt_id' β₀).sub_const β₀
    have h0' : HasDerivAt (fun s : ℝ => H (β₀ + s)) 0 (g_sub β₀) := by
      dsimp [g_sub]; simpa [sub_self] using h0
    have hcomp := h0'.comp β₀ hg_sub
    have hfn : ((fun s : ℝ => H (β₀ + s)) ∘ fun t : ℝ => t - β₀) = H := by
      ext t; dsimp; ring_nf
    rwa [hfn, zero_mul] at hcomp
  have hH0 : H 0 = bilinForm4 (g x) v w := by
    dsimp [H]
    have hev0 : Φ 0 =ᶠ[nhds x] id := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      exact hflow.flow_zero z hz
    have h1 : HasFDerivAt (Φ 0) (ContinuousLinearMap.id ℝ Vec4) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev0
    rw [hflow.flow_zero x hx, h1.fderiv]
    rfl
  rcases le_total 0 α with hle | hle
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun u _ => (hH_deriv u).hasDerivWithinAt) (fun _ _ => by simp)
      (convex_Icc 0 α) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hH0] at hmvt
    exact hmvt
  · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun u _ => (hH_deriv u).hasDerivWithinAt) (fun _ _ => by simp)
      (convex_Icc α 0) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hH0] at hmvt
    exact hmvt.symm

/-- Because `Φ` is `2π`-periodic while `stationaryVec4 = ∂₀` generates noncompact time
translations, `stationaryVec4 x + c • Z x` can never vanish at any point `x ∈ U`. -/
lemma IsPeriodicKillingFlow4.stationaryVec4_add_smul_ne_zero
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U Ω : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    (hg : IsSmoothLorentzianMetric4 g Ω) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    {x : Vec4} (hx : x ∈ U) (c : ℝ) :
    stationaryVec4 x + c • Z x ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    stationaryVec4, basisVec4, ↓reduceIte] at h0
  have hc : c ≠ 0 := by
    intro hc0; rw [hc0, zero_mul, add_zero] at h0; norm_num at h0
  have hZx : Z x = -(c⁻¹) • stationaryVec4 x := by
    ext μ
    have hμ := congr_fun hzero μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hμ ⊢
    field_simp [hc]
    linarith
  obtain ⟨hpush_Z, hpush_T, _, _⟩ := hflow.pushforward_and_norm_const hg hU_open hU_sub
  have hZ0_orb : ∀ θ : ℝ, Z (Φ θ x) 0 = -(c⁻¹) := by
    intro θ
    rw [← hpush_Z θ x hx, hZx, map_smul, hpush_T θ x hx]
    simp [stationaryVec4, basisVec4]
  let φ : ℝ → ℝ := fun θ => Φ θ x 0 + c⁻¹ * θ
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ 0 θ := by
    intro θ
    have h1 := hflow.hasDerivAt_flow hU_open hx θ 0
    rw [hZ0_orb θ] at h1
    have h2 : HasDerivAt (fun τ : ℝ => c⁻¹ * τ) c⁻¹ θ := by
      simpa using (hasDerivAt_id θ).const_mul c⁻¹
    have h12 := h1.fun_add h2
    rw [neg_add_cancel] at h12
    exact h12
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun u _ => (hφ_deriv u).hasDerivWithinAt) (fun _ _ => by simp)
    (convex_Icc 0 (2 * Real.pi)) (left_mem_Icc.mpr h2pi_nonneg) (right_mem_Icc.mpr h2pi_nonneg)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  dsimp only [φ] at hmvt
  rw [hflow.flow_period x hx, hflow.flow_zero x hx, mul_zero, add_zero] at hmvt
  have hmul0 : c⁻¹ * (2 * Real.pi) = 0 := by linarith
  exact (mul_ne_zero (inv_ne_zero hc) (by positivity)) hmul0

/-- Periodicity mod `2π` of `Φ θ x` for a `2π`-periodic flow. -/
lemma IsPeriodicKillingFlow4.flow_add_int_mul_period
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) (k : ℤ) :
    Φ (θ + (k : ℝ) * (2 * Real.pi)) x = Φ θ x := by
  have hnat : ∀ n : ℕ, ∀ y ∈ U, Φ ((n : ℝ) * (2 * Real.pi)) y = y := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hflow.flow_zero y hy
    | succ n ih =>
      intro y hy
      rw [Nat.cast_succ, add_mul, one_mul, hflow.flow_add _ _ y hy,
          hflow.flow_period y hy, ih y hy]
  have hint : ∀ m : ℤ, ∀ y ∈ U, Φ ((m : ℝ) * (2 * Real.pi)) y = y := by
    intro m y hy
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using hnat n y hy
    · have hy' : Φ (-((n : ℝ) * (2 * Real.pi))) y ∈ U := hflow.flow_maps _ y hy
      have hback := hnat n (Φ (-((n : ℝ) * (2 * Real.pi))) y) hy'
      rw [← hflow.flow_add _ _ y hy, add_neg_cancel, hflow.flow_zero y hy] at hback
      simpa [Int.cast_neg, Int.cast_natCast, neg_mul] using hback.symm
  rw [hflow.flow_add θ ((k : ℝ) * (2 * Real.pi)) x hx, hint k x hx]

/-- Radu Lemma 3.1 (Part II: nonvanishing orbit-area invariant `W[T, Z] ≠ 0` off `{Z = 0}` under
orthogonal nontrapping `NT`):
if `p ∈ ℝ × W` has `Z p ≠ 0`, then `orbitAreaInvariant4 stationaryVec4 Z S.g p ≠ 0`. -/
theorem admissible_ext_orbitArea_ne_zero_of_ne_zero
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ)
    {p : Vec4} (hp : p ∈ stationaryCylinder4 W) (hZp : Z p ≠ 0) :
    orbitAreaInvariant4 stationaryVec4 Z S.g p ≠ 0 := by
  intro hW0
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hadm.W_open
  have hW_sub_Ω : W ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hUW_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => hW_sub_Ω hx
  have hUW_sub_Q : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Q :=
    fun _ hx => hadm.W_sub_Q hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W) :=
    { open_domain := hUW_open
      smooth := fun a b => (hgΩ.smooth a b).mono hUW_sub_Ω
      lorentzian := fun z hz => hgΩ.lorentzian z (hUW_sub_Ω hz) }
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨hpush_Z, hpush_T, _, _⟩ := hpflow.pushforward_and_norm_const hgΩ hUW_open hUW_sub_Ω
  obtain ⟨hcirc, _, hspacelike⟩ := admissible_ext_circularity_and_spacelike S P hadm
  have hZ_pos : 0 < killingNorm4 Z S.g p := hspacelike p hp hZp
  have hZ_ne : killingNorm4 Z S.g p ≠ 0 := ne_of_gt hZ_pos
  let Ω_h : ℝ := -bilinForm4 (S.g p) (stationaryVec4 p) (Z p) / killingNorm4 Z S.g p
  let V : VecField4 := fun y => stationaryVec4 y + Ω_h • Z y
  have hV_kill : IsKillingField4 V S.g (stationaryCylinder4 W) := by
    refine ⟨fun μ => ?_, fun y hy μ ν => ?_⟩
    · exact ((S.stationary_killing.smooth μ).mono hUW_sub_Ω).add
        (contDiffOn_const.mul (hpflow.killing.smooth μ))
    · have hT_d : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => stationaryVec4 z a) y := fun _ =>
        differentiableAt_const _
      have hZ_d : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) y := fun a =>
        (((hpflow.killing.smooth a).contDiffAt (hUW_open.mem_nhds hy)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hdV : ∀ a b : Fin 4,
          pderiv4 a (fun z => V z b) y =
            pderiv4 a (fun z => stationaryVec4 z b) y + Ω_h * pderiv4 a (fun z => Z z b) y := by
        intro a b
        dsimp only [V, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [pderiv4_add (hT_d b) ((differentiableAt_const Ω_h).fun_mul (hZ_d b)) a,
            pderiv4_mul (differentiableAt_const Ω_h) (hZ_d b) a,
            pderiv4_const, zero_mul, zero_add]
      have hlieT := S.stationary_killing.killing y (hUW_sub_Ω hy) μ ν
      have hlieZ := hpflow.killing.killing y hy μ ν
      unfold lieDerivMetric4 at hlieT hlieZ ⊢
      simp_rw [hdV]
      dsimp only [V, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.sum_univ_four] at hlieT hlieZ ⊢
      linear_combination hlieT + Ω_h * hlieZ
  have hZ_time : ∀ q ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) :=
    fun q hq t => vecField_spacetimePoint4_eq_of_commutes_stationary hadm.W_open
      (fun μ => (hpflow.killing.smooth μ).of_le (by simp)) hpflow.commutes_stationary hq t
  have hV_time : ∀ q ∈ W, ∀ t : ℝ, V (spacetimePoint4 t q) = V (spacetimePoint4 0 q) := by
    intro q hq t
    dsimp only [V]
    have hT : stationaryVec4 (spacetimePoint4 t q) = stationaryVec4 (spacetimePoint4 0 q) := rfl
    rw [hT, hZ_time q hq t]
  have hV_statFlow : ∀ s : ℝ, ∀ y ∈ stationaryCylinder4 W, V (stationaryFlow4 s y) = V y := by
    intro s y hy
    change V (spacetimePoint4 (y 0 + s) (spatialProj4 y)) = V y
    rw [hV_time (spatialProj4 y) hy (y 0 + s), ← hV_time (spatialProj4 y) hy (y 0),
        spacetimePoint4_eta]
  have hg_statFlow : ∀ s : ℝ, ∀ y ∈ stationaryCylinder4 W, S.g (stationaryFlow4 s y) = S.g y := by
    intro s y hy
    have hqΩ : spatialProj4 y ∈ S.Ω₃ := hW_sub_Ω hy
    change S.g (spacetimePoint4 (y 0 + s) (spatialProj4 y)) = S.g y
    rw [S.metric_spacetimePoint4_eq hqΩ (y 0 + s), ← S.metric_spacetimePoint4_eq hqΩ (y 0),
        spacetimePoint4_eta]
  have hV_push : ∀ θ : ℝ, ∀ y ∈ stationaryCylinder4 W, fderiv ℝ (Φ θ) y (V y) = V (Φ θ y) := by
    intro θ y hy
    dsimp only [V]
    rw [map_add, map_smul, hpush_T θ y hy, hpush_Z θ y hy]
  have hV_norm_orb : ∀ θ : ℝ, ∀ y ∈ stationaryCylinder4 W,
      killingNorm4 V S.g (Φ θ y) = killingNorm4 V S.g y := by
    intro θ y hy
    unfold killingNorm4 quadForm4
    rw [← hV_push θ y hy, hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hy (V y) (V y)]
  have hTV_orb : ∀ θ : ℝ, ∀ y ∈ stationaryCylinder4 W,
      bilinForm4 (S.g (Φ θ y)) (stationaryVec4 (Φ θ y)) (V (Φ θ y)) =
        bilinForm4 (S.g y) (stationaryVec4 y) (V y) := by
    intro θ y hy
    rw [← hpush_T θ y hy, ← hV_push θ y hy,
        hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hy (stationaryVec4 y) (V y)]
  have hVp_ne : V p ≠ 0 :=
    hpflow.stationaryVec4_add_smul_ne_zero hgΩ hUW_open hUW_sub_Ω hp Ω_h
  have hgs_p : ∀ μ ν : Fin 4, S.g p μ ν = S.g p ν μ := fun μ ν => by
    have := congr_fun (congr_fun (hgW.lorentzian p hp).symm ν) μ
    simpa [Matrix.transpose_apply] using this
  have hZV_orth : bilinForm4 (S.g p) (Z p) (V p) = 0 := by
    have hlin : bilinForm4 (S.g p) (Z p) (V p) =
        bilinForm4 (S.g p) (stationaryVec4 p) (Z p) + Ω_h * killingNorm4 Z S.g p := by
      dsimp only [V]
      unfold killingNorm4 quadForm4 bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      simp_rw [hgs_p 1 0, hgs_p 2 0, hgs_p 3 0, hgs_p 2 1, hgs_p 3 1, hgs_p 3 2]
      ring
    rw [hlin]; dsimp only [Ω_h]; field_simp [hZ_ne]; ring
  have hTV_orth : bilinForm4 (S.g p) (stationaryVec4 p) (V p) = 0 := by
    have hlin : bilinForm4 (S.g p) (stationaryVec4 p) (V p) =
        killingNorm4 stationaryVec4 S.g p + Ω_h * bilinForm4 (S.g p) (stationaryVec4 p) (Z p) := by
      dsimp only [V]
      unfold killingNorm4 quadForm4 bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hlin]; dsimp only [Ω_h]
    unfold orbitAreaInvariant4 at hW0
    field_simp [hZ_ne]
    linear_combination -hW0
  have hVV_null : killingNorm4 V S.g p = 0 := by
    have hlin : killingNorm4 V S.g p =
        bilinForm4 (S.g p) (stationaryVec4 p) (V p) + Ω_h * bilinForm4 (S.g p) (Z p) (V p) := by
      unfold killingNorm4 quadForm4 bilinForm4
      dsimp only [V]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hlin, hTV_orth, hZV_orth]; ring
  have hknV_cd : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 V S.g) (stationaryCylinder4 W) := by
    unfold killingNorm4 quadForm4 bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hV_kill.smooth μ).mul (hgW.smooth μ ν)).mul (hV_kill.smooth ν)
  have hZ_dir_knV : dirDeriv4 (killingNorm4 V S.g) p (Z p) = 0 := by
    have hkn_diff : DifferentiableAt ℝ (killingNorm4 V S.g) (Φ 0 p) := by
      rw [hpflow.flow_zero p hp]
      exact ((hknV_cd.contDiffAt (hUW_open.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hcomp := hasDerivAt_comp_vec4_curve hkn_diff
      (fun μ => hpflow.hasDerivAt_flow hUW_open hp 0 μ)
    rw [hpflow.flow_zero p hp] at hcomp
    have hconst : HasDerivAt (fun θ : ℝ => killingNorm4 V S.g (Φ θ p)) 0 0 := by
      have heq : (fun θ : ℝ => killingNorm4 V S.g (Φ θ p)) =
          fun _ : ℝ => killingNorm4 V S.g p := by
        ext θ; exact hV_norm_orb θ p hp
      rw [heq]; exact hasDerivAt_const 0 _
    exact hcomp.unique hconst
  -- Double contraction of `papapetrouFourForm4 V Z V S.g p = 0` gives `d(g(V, V))_p = lam • V♭_p`
  let a : Vec4 := covectorLower4 S.g V p
  let b : Vec4 := covectorLower4 S.g Z p
  let F : Fin 4 → Fin 4 → ℝ := covDerivCovec4 S.g V p
  let d : Vec4 := fun δ => ∑ γ : Fin 4, V p γ * F γ δ
  have hF_skew : ∀ γ δ : Fin 4, F δ γ = -F γ δ :=
    fun γ δ => covDerivCovec4_killing_skew hgW hV_kill hp γ δ
  have hd_eq : ∀ δ : Fin 4, d δ = -(1 / 2 : ℝ) * pderiv4 δ (killingNorm4 V S.g) p := by
    intro δ
    have hlow := covDerivVec4_self_killing_lower hgW hV_kill hp δ
    rw [← hlow]
    dsimp only [d, F]
    unfold covDerivCovec4 covectorLower4 covDerivVec4 covDerivAlongVec4
    have hg_d : ∀ m n : Fin 4, DifferentiableAt ℝ (fun z => S.g z m n) p := fun m n =>
      (((hgW.smooth m n).contDiffAt (hUW_open.mem_nhds hp)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hV_d : ∀ m : Fin 4, DifferentiableAt ℝ (fun z => V z m) p := fun m =>
      (((hV_kill.smooth m).contDiffAt (hUW_open.mem_nhds hp)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hpd_low : ∀ γ : Fin 4,
        pderiv4 γ (fun y => ∑ μ : Fin 4, S.g y δ μ * V y μ) p =
          ∑ μ : Fin 4,
            ((∑ τ : Fin 4,
                (christoffel4 S.g p τ γ δ * S.g p τ μ +
                 christoffel4 S.g p τ γ μ * S.g p δ τ)) * V p μ +
             S.g p δ μ * pderiv4 γ (fun y => V y μ) p) := by
      intro γ
      rw [pderiv4_sum univ (fun μ _ => (hg_d δ μ).fun_mul (hV_d μ)) γ]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_mul (hg_d δ μ) (hV_d μ) γ, pderiv4_metric_eq_christoffel_sum hgW hp γ δ μ]
    simp_rw [hpd_low]
    simp only [Fin.sum_univ_four]; ring
  have ha_V : (∑ α : Fin 4, V p α * a α) = 0 := by
    have heq : (∑ α : Fin 4, V p α * a α) = killingNorm4 V S.g p := by
      dsimp only [a]; unfold covectorLower4 killingNorm4 quadForm4 bilinForm4
      simp only [Fin.sum_univ_four]; ring
    rw [heq, hVV_null]
  have hb_V : (∑ α : Fin 4, V p α * b α) = 0 := by
    have heq : (∑ α : Fin 4, V p α * b α) = bilinForm4 (S.g p) (Z p) (V p) := by
      dsimp only [b]; unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four]
      simp_rw [hgs_p 0 1, hgs_p 0 2, hgs_p 0 3, hgs_p 1 2, hgs_p 1 3, hgs_p 2 3]
      ring
    rw [heq, hZV_orth]
  have ha_Z : (∑ γ : Fin 4, Z p γ * a γ) = 0 := by
    have heq : (∑ γ : Fin 4, Z p γ * a γ) = bilinForm4 (S.g p) (Z p) (V p) := by
      dsimp only [a]; unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four]; ring
    rw [heq, hZV_orth]
  have hb_Z : (∑ γ : Fin 4, Z p γ * b γ) = killingNorm4 Z S.g p := by
    dsimp only [b]; unfold covectorLower4 killingNorm4 quadForm4 bilinForm4
    simp only [Fin.sum_univ_four]; ring
  have hd_Z : (∑ γ : Fin 4, Z p γ * d γ) = 0 := by
    simp_rw [hd_eq]
    have heq : (∑ γ : Fin 4, Z p γ * (-(1 / 2 : ℝ) * pderiv4 γ (killingNorm4 V S.g) p)) =
        -(1 / 2 : ℝ) * dirDeriv4 (killingNorm4 V S.g) p (Z p) := by
      unfold dirDeriv4; simp only [Fin.sum_univ_four]; ring
    rw [heq, hZ_dir_knV, mul_zero]
  have hpap_VZV : papapetrouFourForm4 V Z V S.g p = 0 := by
    obtain ⟨hc1, hc2⟩ := hcirc p hp
    have ha_lin : ∀ α : Fin 4,
        covectorLower4 S.g V p α =
          covectorLower4 S.g stationaryVec4 p α + Ω_h * covectorLower4 S.g Z p α := by
      intro α; unfold covectorLower4; dsimp only [V]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hF_lin : ∀ γ δ : Fin 4,
        covDerivCovec4 S.g V p γ δ =
          covDerivCovec4 S.g stationaryVec4 p γ δ + Ω_h * covDerivCovec4 S.g Z p γ δ := by
      intro γ δ
      have hg_d : ∀ m n : Fin 4, DifferentiableAt ℝ (fun z => S.g z m n) p := fun m n =>
        (((hgW.smooth m n).contDiffAt (hUW_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hT_d : DifferentiableAt ℝ (fun z => covectorLower4 S.g stationaryVec4 z δ) p :=
        DifferentiableAt.fun_sum fun μ _ => (hg_d δ μ).fun_mul (differentiableAt_const _)
      have hZ_d : DifferentiableAt ℝ (fun z => covectorLower4 S.g Z z δ) p :=
        DifferentiableAt.fun_sum fun μ _ => (hg_d δ μ).fun_mul
          ((((hpflow.killing.smooth μ).contDiffAt (hUW_open.mem_nhds hp)).of_le
            (by simp)).differentiableAt one_ne_zero)
      unfold covDerivCovec4
      have hfn : (fun y => covectorLower4 S.g V y δ) =
          fun y => covectorLower4 S.g stationaryVec4 y δ + Ω_h * covectorLower4 S.g Z y δ := by
        ext y; unfold covectorLower4; dsimp only [V]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hfn, pderiv4_add hT_d ((differentiableAt_const Ω_h).fun_mul hZ_d) γ,
          pderiv4_mul (differentiableAt_const Ω_h) hZ_d γ,
          pderiv4_const, zero_mul, zero_add]
      simp_rw [ha_lin]
      simp only [Fin.sum_univ_four]; ring
    unfold papapetrouFourForm4 at hc1 hc2 ⊢
    simp_rw [ha_lin, hF_lin]
    have hsplit :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (covectorLower4 S.g stationaryVec4 p (σ 0) + Ω_h * covectorLower4 S.g Z p (σ 0)) *
            covectorLower4 S.g Z p (σ 1) *
            (covDerivCovec4 S.g stationaryVec4 p (σ 2) (σ 3) +
              Ω_h * covDerivCovec4 S.g Z p (σ 2) (σ 3))) =
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            covectorLower4 S.g stationaryVec4 p (σ 0) *
            covectorLower4 S.g Z p (σ 1) *
            covDerivCovec4 S.g stationaryVec4 p (σ 2) (σ 3)) +
        Ω_h * (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            covectorLower4 S.g stationaryVec4 p (σ 0) *
            covectorLower4 S.g Z p (σ 1) *
            covDerivCovec4 S.g Z p (σ 2) (σ 3)) +
        Ω_h * (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (covectorLower4 S.g Z p (σ 0) *
              (covectorLower4 S.g Z p (σ 1) *
                (covDerivCovec4 S.g stationaryVec4 p (σ 2) (σ 3) +
                  Ω_h * covDerivCovec4 S.g Z p (σ 2) (σ 3))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hsplit, hc1, hc2]
    have hZZ_zero :
        (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (covectorLower4 S.g Z p (σ 0) *
              (covectorLower4 S.g Z p (σ 1) *
                (covDerivCovec4 S.g stationaryVec4 p (σ 2) (σ 3) +
                  Ω_h * covDerivCovec4 S.g Z p (σ 2) (σ 3))))) = 0 := by
      rw [sum_perm_fin4_eq_sum_leviCivita4
        (fun α β γ δ =>
          covectorLower4 S.g Z p α *
            (covectorLower4 S.g Z p β *
              (covDerivCovec4 S.g stationaryVec4 p γ δ +
                Ω_h * covDerivCovec4 S.g Z p γ δ)))]
      let S_sum := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        leviCivita4 α β γ δ *
          (covectorLower4 S.g Z p α *
            (covectorLower4 S.g Z p β *
              (covDerivCovec4 S.g stationaryVec4 p γ δ +
                Ω_h * covDerivCovec4 S.g Z p γ δ)))
      change S_sum = 0
      have hneg : S_sum = -S_sum := by
        dsimp only [S_sum]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [leviCivita4_swap12 β α γ δ]
        ring
      linarith
    rw [hZZ_zero]; ring
  let Pf4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ δ =>
    a α * (b β * F γ δ - b γ * F β δ + b δ * F β γ) -
    b α * (a β * F γ δ - a γ * F β δ + a δ * F β γ) +
    F α β * (a γ * b δ - a δ * b γ) -
    F α γ * (a β * b δ - a δ * b β) +
    F α δ * (a β * b γ - a γ * b β)
  have hPf_alt : ∀ α β γ δ : Fin 4, Pf4 α β γ δ = leviCivita4 α β γ δ * Pf4 0 1 2 3 := by
    refine alt4_eq_leviCivita4_mul Pf4 ?_ ?_ ?_
    · intro α β γ δ; dsimp only [Pf4]; rw [hF_skew α β]; ring
    · intro α β γ δ; dsimp only [Pf4]; rw [hF_skew β γ]; ring
    · intro α β γ δ; dsimp only [Pf4]; rw [hF_skew γ δ]; ring
  have hPf_zero : ∀ α β γ δ : Fin 4, Pf4 α β γ δ = 0 := by
    have h0123 : Pf4 0 1 2 3 = 0 := by
      have hpap_eq : papapetrouFourForm4 V Z V S.g p = 2 * Pf4 0 1 2 3 := by
        unfold papapetrouFourForm4
        simp_rw [mul_assoc]
        rw [sum_perm_fin4_eq_sum_leviCivita4 (fun α β γ δ => a α * (b β * F γ δ))]
        have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
        simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
        norm_num
        rw [hF_skew 0 1, hF_skew 0 2, hF_skew 0 3, hF_skew 1 2, hF_skew 1 3, hF_skew 2 3]
        dsimp only [Pf4]
        ring
      linarith [hpap_VZV, hpap_eq]
    intro α β γ δ
    rw [hPf_alt α β γ δ, h0123, mul_zero]
  have hR3 : ∀ β γ δ : Fin 4,
      d β * (a γ * b δ - a δ * b γ) -
      d γ * (a β * b δ - a δ * b β) +
      d δ * (a β * b γ - a γ * b β) = 0 := by
    intro β γ δ
    have h0 : (∑ α : Fin 4, V p α * Pf4 α β γ δ) = 0 := by
      simp [hPf_zero]
    have hexp :
        (∑ α : Fin 4, V p α * Pf4 α β γ δ) =
        (∑ α : Fin 4, V p α * a α) * (b β * F γ δ - b γ * F β δ + b δ * F β γ) -
        (∑ α : Fin 4, V p α * b α) * (a β * F γ δ - a γ * F β δ + a δ * F β γ) +
        (d β * (a γ * b δ - a δ * b γ) -
         d γ * (a β * b δ - a δ * b β) +
         d δ * (a β * b γ - a γ * b β)) := by
      dsimp only [Pf4, d]
      simp only [Fin.sum_univ_four]; ring
    rw [hexp, ha_V, hb_V] at h0
    linarith
  have hda : ∀ β δ : Fin 4, d δ * a β = d β * a δ := by
    intro β δ
    have h0 : (∑ γ : Fin 4, Z p γ *
        (d β * (a γ * b δ - a δ * b γ) -
         d γ * (a β * b δ - a δ * b β) +
         d δ * (a β * b γ - a γ * b β))) = 0 := by
      simp [hR3]
    have hexp :
        (∑ γ : Fin 4, Z p γ *
          (d β * (a γ * b δ - a δ * b γ) -
           d γ * (a β * b δ - a δ * b β) +
           d δ * (a β * b γ - a γ * b β))) =
        d β * ((∑ γ : Fin 4, Z p γ * a γ) * b δ - a δ * (∑ γ : Fin 4, Z p γ * b γ)) -
        (∑ γ : Fin 4, Z p γ * d γ) * (a β * b δ - a δ * b β) +
        d δ * (a β * (∑ γ : Fin 4, Z p γ * b γ) - (∑ γ : Fin 4, Z p γ * a γ) * b β) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hexp, ha_Z, hb_Z, hd_Z] at h0
    have hmul : killingNorm4 Z S.g p * (d δ * a β - d β * a δ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hkn0 | hsub0
    · exact absurd hkn0 hZ_ne
    · linarith
  have ha_exists : ∃ β₀ : Fin 4, a β₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hVp_ne
    ext μ
    have hu_p : IsUnit (S.g p).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hgW.lorentzian p hp).det_neg)
    have hGinv : ∀ ρ : Fin 4,
        (∑ β : Fin 4, (S.g p)⁻¹ μ β * S.g p β ρ) = if μ = ρ then 1 else 0 := fun ρ => by
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (S.g p) hu_p) μ) ρ
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hrec : V p μ = ∑ β : Fin 4, (S.g p)⁻¹ μ β * a β := by
      dsimp only [a]; unfold covectorLower4
      have h1 : (∑ β : Fin 4, (S.g p)⁻¹ μ β * ∑ ρ : Fin 4, S.g p β ρ * V p ρ) =
          ∑ ρ : Fin 4, (∑ β : Fin 4, (S.g p)⁻¹ μ β * S.g p β ρ) * V p ρ := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]; simp [hGinv]
    rw [hrec]; simp [hnot]
  obtain ⟨β₀, haβ₀⟩ := ha_exists
  let lam : ℝ := -2 * (d β₀ / a β₀)
  have hpd_p : ∀ δ : Fin 4, pderiv4 δ (killingNorm4 V S.g) p = lam * a δ := by
    intro δ
    have hdδ : d δ = (d β₀ / a β₀) * a δ := by
      field_simp [haβ₀]; exact hda β₀ δ
    have h1 := hd_eq δ
    dsimp only [lam]
    linarith
  -- Step 2: Propagate `∂_δ (g(V, V)) = lam * V♭_δ` and `(∇_V V) = -(lam / 2) • V` along `Φ` and `Φ^T`
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × Vec4 => Φ r.1 r.2)
      ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 W) :=
    contDiffOn_pi.mpr fun μ => hpflow.flow_smooth μ
  have hΦ_diff : ∀ β : ℝ, ∀ y ∈ stationaryCylinder4 W, DifferentiableAt ℝ (Φ β) y := by
    intro β y hy
    have hp' : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × Vec4 => Φ r.1 r.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hy⟩)
    exact ((hp'.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpd_orb : ∀ θ : ℝ, ∀ δ : Fin 4,
      pderiv4 δ (killingNorm4 V S.g) (Φ θ p) = lam * covectorLower4 S.g V (Φ θ p) δ := by
    intro θ δ
    let q_θ := Φ θ p
    have hq_θ : q_θ ∈ stationaryCylinder4 W := hpflow.flow_maps θ p hp
    let u : Vec4 := fderiv ℝ (Φ (-θ)) q_θ (basisVec4 δ)
    have hΦ_inv_u : fderiv ℝ (Φ θ) p u = basisVec4 δ := by
      have hev : (id : Vec4 → Vec4) =ᶠ[nhds q_θ] ((Φ θ) ∘ (Φ (-θ))) := by
        filter_upwards [hUW_open.mem_nhds hq_θ] with z hz
        dsimp only [Function.comp_apply, id_eq]
        rw [← hpflow.flow_add θ (-θ) z hz, add_neg_cancel, hpflow.flow_zero z hz]
      have hback : Φ (-θ) q_θ = p := by
        dsimp [q_θ]; rw [← hpflow.flow_add (-θ) θ p hp, neg_add_cancel, hpflow.flow_zero p hp]
      have hat : HasFDerivAt (Φ θ) (fderiv ℝ (Φ θ) p) (Φ (-θ) q_θ) := by
        rw [hback]; exact (hΦ_diff θ p hp).hasFDerivAt
      have hcomp := (hat.comp q_θ (hΦ_diff (-θ) q_θ hq_θ).hasFDerivAt).congr_of_eventuallyEq hev
      have hid := hcomp.unique (hasFDerivAt_id q_θ)
      exact congr_arg (fun L : Vec4 →L[ℝ] Vec4 => L (basisVec4 δ)) hid
    have hkn_q_diff : DifferentiableAt ℝ (killingNorm4 V S.g) q_θ :=
      ((hknV_cd.contDiffAt (hUW_open.mem_nhds hq_θ)).of_le (by simp)).differentiableAt one_ne_zero
    have hkn_p_diff : DifferentiableAt ℝ (killingNorm4 V S.g) p :=
      ((hknV_cd.contDiffAt (hUW_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hev_kn : killingNorm4 V S.g =ᶠ[nhds p] ((killingNorm4 V S.g) ∘ (Φ θ)) := by
      filter_upwards [hUW_open.mem_nhds hp] with z hz
      exact (hV_norm_orb θ z hz).symm
    have hclm_eq := ((hkn_q_diff.hasFDerivAt.comp p (hΦ_diff θ p hp).hasFDerivAt).congr_of_eventuallyEq
      hev_kn).unique hkn_p_diff.hasFDerivAt
    have happ := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) hclm_eq
    simp only [ContinuousLinearMap.comp_apply, hΦ_inv_u] at happ
    have hlhs : fderiv ℝ (killingNorm4 V S.g) q_θ (basisVec4 δ) =
        pderiv4 δ (killingNorm4 V S.g) q_θ := rfl
    rw [hlhs, fderiv_apply_eq_sum_pderiv4 (killingNorm4 V S.g) p u] at happ
    rw [happ]
    simp_rw [hpd_p]
    have hbil_p : (∑ μ : Fin 4, u μ * (lam * a μ)) = lam * bilinForm4 (S.g p) (V p) u := by
      dsimp only [a]; unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four]
      simp_rw [hgs_p 0 1, hgs_p 0 2, hgs_p 0 3, hgs_p 1 2, hgs_p 1 3, hgs_p 2 3]
      ring
    rw [hbil_p, ← hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hp (V p) u,
        hV_push θ p hp, hΦ_inv_u]
    unfold covectorLower4 bilinForm4
    congr 1
    simp only [basisVec4_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hsym := congr_fun (congr_fun (hgW.lorentzian q_θ hq_θ).symm δ) μ
    simp only [Matrix.transpose_apply] at hsym
    dsimp only [q_θ] at hsym
    rw [hsym, mul_comm]
  have hknV_time : ∀ q ∈ W, ∀ t : ℝ,
      killingNorm4 V S.g (spacetimePoint4 t q) = killingNorm4 V S.g (spacetimePoint4 0 q) := by
    intro q hq t
    unfold killingNorm4 quadForm4
    rw [S.metric_spacetimePoint4_eq (hW_sub_Ω hq) t, hV_time q hq t]
  have hpd_stat_orb : ∀ s θ : ℝ, ∀ δ : Fin 4,
      pderiv4 δ (killingNorm4 V S.g) (stationaryFlow4 s (Φ θ p)) =
        lam * covectorLower4 S.g V (stationaryFlow4 s (Φ θ p)) δ := by
    intro s θ δ
    let q_θ := Φ θ p
    have hq_θ : q_θ ∈ stationaryCylinder4 W := hpflow.flow_maps θ p hp
    have hkn0_diff : ∀ q ∈ W, DifferentiableAt ℝ (killingNorm4 V S.g) (spacetimePoint4 0 q) :=
      fun q hq => ((hknV_cd.contDiffAt (hUW_open.mem_nhds hq)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hpd_shift :
        pderiv4 δ (killingNorm4 V S.g) (stationaryFlow4 s q_θ) =
          pderiv4 δ (killingNorm4 V S.g) q_θ := by
      change pderiv4 δ (killingNorm4 V S.g) (spacetimePoint4 (q_θ 0 + s) (spatialProj4 q_θ)) =
        pderiv4 δ (killingNorm4 V S.g) q_θ
      rw [pderiv4_spacetimePoint4_eq_of_time_indep hadm.W_open hkn0_diff hknV_time hq_θ (q_θ 0 + s) δ,
          ← pderiv4_spacetimePoint4_eq_of_time_indep hadm.W_open hkn0_diff hknV_time hq_θ (q_θ 0) δ,
          spacetimePoint4_eta]
    have hcov_shift :
        covectorLower4 S.g V (stationaryFlow4 s q_θ) δ = covectorLower4 S.g V q_θ δ := by
      unfold covectorLower4
      rw [hg_statFlow s q_θ hq_θ, hV_statFlow s q_θ hq_θ]
    rw [hpd_shift, hcov_shift]
    exact hpd_orb θ δ
  let γ₀ : ℝ → Vec4 := fun u => stationaryFlow4 u (Φ (Ω_h * u) p)
  have hγ₀_mem_W : ∀ u : ℝ, γ₀ u ∈ stationaryCylinder4 W := by
    intro u; dsimp [γ₀, stationaryCylinder4, stationaryFlow4]
    exact hpflow.flow_maps (Ω_h * u) p hp
  have hγ₀_cov : ∀ u : ℝ, covDerivVec4 S.g V V (γ₀ u) = (-(lam / 2)) • V (γ₀ u) := by
    intro u
    let y := γ₀ u
    have hy : y ∈ stationaryCylinder4 W := hγ₀_mem_W u
    have hu_y : IsUnit (S.g y).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hgW.lorentzian y hy).det_neg)
    have hGinv : ∀ μ σ : Fin 4,
        (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * S.g y ν σ) = if μ = σ then 1 else 0 := fun μ σ => by
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (S.g y) hu_y) μ) σ
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hlow_eq : ∀ ν : Fin 4,
        (∑ σ : Fin 4, S.g y ν σ * covDerivVec4 S.g V V y σ) =
          ∑ σ : Fin 4, S.g y ν σ * (-(lam / 2) * V y σ) := by
      intro ν
      rw [covDerivVec4_self_killing_lower hgW hV_kill hy ν,
          hpd_stat_orb u (Ω_h * u) ν]
      unfold covectorLower4
      simp only [Fin.sum_univ_four]; ring
    ext μ
    have hmul := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl fun ν _ =>
      congr_arg ((S.g y)⁻¹ μ ν * ·) (hlow_eq ν)
    have hlhs : (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * ∑ σ : Fin 4, S.g y ν σ * covDerivVec4 S.g V V y σ) =
        covDerivVec4 S.g V V y μ := by
      have h1 : (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * ∑ σ : Fin 4, S.g y ν σ * covDerivVec4 S.g V V y σ) =
          ∑ σ : Fin 4, (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * S.g y ν σ) * covDerivVec4 S.g V V y σ := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]; simp [hGinv]
    have hrhs : (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * ∑ σ : Fin 4, S.g y ν σ * (-(lam / 2) * V y σ)) =
        -(lam / 2) * V y μ := by
      have h1 : (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * ∑ σ : Fin 4, S.g y ν σ * (-(lam / 2) * V y σ)) =
          ∑ σ : Fin 4, (∑ ν : Fin 4, (S.g y)⁻¹ μ ν * S.g y ν σ) * (-(lam / 2) * V y σ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]; simp [hGinv]
    change covDerivVec4 S.g V V y μ = ((-(lam / 2)) • V y) μ
    rw [← hlhs, hmul, hrhs]
    simp [Pi.smul_apply, smul_eq_mul]
  -- Step 3: Compactness of the projected `S¹` orbit `K_orb` and positive lower bound on `|V|²`
  let K_orb : Set Vec3 := (fun θ : ℝ => spatialProj4 (Φ θ p)) '' Icc 0 (2 * Real.pi)
  have hΦ_p_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => Φ θ p μ) := by
    intro μ
    rw [contDiff_iff_contDiffAt]
    intro θ
    have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => (τ, p)) θ :=
      contDiffAt_id.prodMk contDiffAt_const
    exact ((hpflow.flow_smooth μ).contDiffAt
      ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hp⟩)).comp θ hin
  have hK_cpt : IsCompact K_orb := by
    refine isCompact_Icc.image ?_
    exact continuous_pi fun i => (hΦ_p_cd i.succ).continuous
  have hK_sub_Q : K_orb ⊆ S.Q := by
    rintro q ⟨θ, -, rfl⟩
    exact hadm.W_sub_Q (hpflow.flow_maps θ p hp)
  have hγ₀_in_K : ∀ u : ℝ, spatialProj4 (γ₀ u) ∈ K_orb := by
    intro u
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(Ω_h * u) / (2 * Real.pi)⌋
    let θ_mod : ℝ := Ω_h * u - (k : ℝ) * (2 * Real.pi)
    have hθ_ge : 0 ≤ θ_mod := by
      dsimp [θ_mod, k]
      have := Int.floor_le ((Ω_h * u) / (2 * Real.pi))
      have hmul := mul_le_mul_of_nonneg_right this (le_of_lt h2pi_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hmul
      linarith
    have hθ_le : θ_mod ≤ 2 * Real.pi := by
      dsimp [θ_mod, k]
      have := Int.lt_floor_add_one ((Ω_h * u) / (2 * Real.pi))
      have hmul := mul_lt_mul_of_pos_right this h2pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos), add_mul, one_mul] at hmul
      linarith
    refine ⟨θ_mod, ⟨hθ_ge, hθ_le⟩, ?_⟩
    have hper : Φ (Ω_h * u) p = Φ θ_mod p := by
      have harg : Ω_h * u = θ_mod + (k : ℝ) * (2 * Real.pi) := by dsimp [θ_mod]; ring
      conv_lhs => rw [harg]
      exact hpflow.flow_add_int_mul_period hp θ_mod k
    dsimp [γ₀, stationaryFlow4]
    rw [hper]
    simp [spatialProj4_spacetimePoint4]
  have hγ₀_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => γ₀ u μ) := by
    intro μ
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Ω_h * u) := contDiff_const.mul contDiff_id
    refine Fin.cases ?_ ?_ μ
    · dsimp [γ₀, stationaryFlow4, spacetimePoint4]
      exact ((hΦ_p_cd 0).comp hlin).add contDiff_id
    · intro i
      dsimp [γ₀, stationaryFlow4, spacetimePoint4, spatialProj4]
      exact (hΦ_p_cd i.succ).comp hlin
  have hγ₀_hd : ∀ u : ℝ, ∀ μ : Fin 4, HasDerivAt (fun v : ℝ => γ₀ v μ) (V (γ₀ u) μ) u := by
    intro u μ
    have hlin : HasDerivAt (fun v : ℝ => Ω_h * v) Ω_h u := by
      simpa using (hasDerivAt_id u).const_mul Ω_h
    have hZ_eq : Z (γ₀ u) = Z (Φ (Ω_h * u) p) := by
      dsimp [γ₀]
      have hq : spatialProj4 (Φ (Ω_h * u) p) ∈ W := hpflow.flow_maps (Ω_h * u) p hp
      change Z (spacetimePoint4 ((Φ (Ω_h * u) p) 0 + u) (spatialProj4 (Φ (Ω_h * u) p))) = _
      rw [hZ_time _ hq _, ← hZ_time _ hq ((Φ (Ω_h * u) p) 0), spacetimePoint4_eta]
    refine Fin.cases ?_ ?_ μ
    · dsimp [γ₀, stationaryFlow4, spacetimePoint4]
      have hc := (hpflow.hasDerivAt_flow hUW_open hp (Ω_h * u) 0).comp u hlin
      have hadd := hc.add (hasDerivAt_id u)
      have hval : Z (Φ (Ω_h * u) p) 0 * Ω_h + 1 = V (γ₀ u) 0 := by
        dsimp [V]; rw [hZ_eq]; simp [stationaryVec4, basisVec4]; ring
      rwa [hval] at hadd
    · intro i
      dsimp [γ₀, stationaryFlow4, spacetimePoint4, spatialProj4]
      have hc := (hpflow.hasDerivAt_flow hUW_open hp (Ω_h * u) i.succ).comp u hlin
      have hval : Z (Φ (Ω_h * u) p) i.succ * Ω_h = V (γ₀ u) i.succ := by
        dsimp [V]; rw [hZ_eq]; simp [stationaryVec4, basisVec4]; ring
      rwa [hval] at hc
  have hγ₀_dV : ∀ u : ℝ, ∀ σ : Fin 4,
      HasDerivAt (fun v : ℝ => V (γ₀ v) σ)
        (∑ μ : Fin 4, V (γ₀ u) μ * pderiv4 μ (fun y => V y σ) (γ₀ u)) u := by
    intro u σ
    have hV_diff : DifferentiableAt ℝ (fun y => V y σ) (γ₀ u) :=
      (((hV_kill.smooth σ).contDiffAt (hUW_open.mem_nhds (hγ₀_mem_W u))).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4_curve hV_diff (fun μ => hγ₀_hd u μ)
  have hγ₀_null : ∀ u : ℝ, quadForm4 (S.g (γ₀ u)) (V (γ₀ u)) = 0 := by
    intro u
    dsimp [γ₀]
    have hq_θ : Φ (Ω_h * u) p ∈ stationaryCylinder4 W := hpflow.flow_maps (Ω_h * u) p hp
    rw [hg_statFlow u _ hq_θ, hV_statFlow u _ hq_θ]
    change killingNorm4 V S.g (Φ (Ω_h * u) p) = 0
    rw [hV_norm_orb (Ω_h * u) p hp, hVV_null]
  have hγ₀_orthT : ∀ u : ℝ, bilinForm4 (S.g (γ₀ u)) (stationaryVec4 (γ₀ u)) (V (γ₀ u)) = 0 := by
    intro u
    dsimp [γ₀]
    have hq_θ : Φ (Ω_h * u) p ∈ stationaryCylinder4 W := hpflow.flow_maps (Ω_h * u) p hp
    have hT_eq : stationaryVec4 (stationaryFlow4 u (Φ (Ω_h * u) p)) =
        stationaryVec4 (Φ (Ω_h * u) p) := rfl
    rw [hg_statFlow u _ hq_θ, hT_eq, hV_statFlow u _ hq_θ, hTV_orb (Ω_h * u) p hp, hTV_orth]
  -- Positive lower bound `c_0 > 0` on `∑ μ, (V (γ₀ u) μ)^2`
  let normV3 : Vec3 → ℝ := fun q => ∑ μ : Fin 4, (V (spacetimePoint4 0 q) μ) ^ 2
  have hnormV3_cont : ContinuousOn normV3 W := by
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hsp0 : ContinuousOn (spacetimePoint4 0) W :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
    exact (((hV_kill.smooth μ).continuousOn.comp hsp0 fun q hq => hq).pow 2)
  have hK_sub_W : K_orb ⊆ W := by
    rintro q ⟨θ, -, rfl⟩
    exact hpflow.flow_maps θ p hp
  have hK_nonempty : K_orb.Nonempty :=
    ⟨spatialProj4 (Φ 0 p), 0, ⟨le_rfl, by positivity⟩, rfl⟩
  obtain ⟨q_min, hq_min_K, hmin_K⟩ := hK_cpt.exists_isMinOn hK_nonempty (hnormV3_cont.mono hK_sub_W)
  let c_0 : ℝ := normV3 q_min
  have hc_0_pos : 0 < c_0 := by
    have hq_min_W : spacetimePoint4 0 q_min ∈ stationaryCylinder4 W := hK_sub_W hq_min_K
    have hV_ne_min : V (spacetimePoint4 0 q_min) ≠ 0 :=
      hpflow.stationaryVec4_add_smul_ne_zero hgΩ hUW_open hUW_sub_Ω hq_min_W Ω_h
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin 4, V (spacetimePoint4 0 q_min) μ₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hV_ne_min; ext μ; exact hall μ
    have hpos_term : 0 < (V (spacetimePoint4 0 q_min) μ₀) ^ 2 := sq_pos_of_ne_zero hμ₀
    have hle_sum : (V (spacetimePoint4 0 q_min) μ₀) ^ 2 ≤ c_0 :=
      Finset.single_le_sum (fun μ _ => sq_nonneg (V (spacetimePoint4 0 q_min) μ)) (mem_univ μ₀)
    exact lt_of_lt_of_le hpos_term hle_sum
  have hV_sq_ge : ∀ u : ℝ, c_0 ≤ ∑ μ : Fin 4, (V (γ₀ u) μ) ^ 2 := by
    intro u
    have hq_W : spatialProj4 (γ₀ u) ∈ W := hγ₀_mem_W u
    have heq_V : V (γ₀ u) = V (spacetimePoint4 0 (spatialProj4 (γ₀ u))) := by
      conv_lhs => rw [← spacetimePoint4_eta (γ₀ u)]
      exact hV_time (spatialProj4 (γ₀ u)) hq_W ((γ₀ u) 0)
    rw [heq_V]
    exact hmin_K (hγ₀_in_K u)
  -- Step 4: Affine reparametrization of `γ₀` contradicts `S.orthogonal_nontrapping`
  by_cases hlam : lam = 0
  · have hderiv_γ₀ : ∀ s : ℝ, ∀ μ : Fin 4, deriv (fun u => γ₀ u μ) s = V (γ₀ s) μ :=
      fun s μ => (hγ₀_hd s μ).deriv
    have haff : IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) Set.univ γ₀ := by
      refine
        { open_interval := isOpen_univ
          connected_interval := ordConnected_univ
          nonempty_interval := Set.univ_nonempty
          smooth_curve := fun μ => (hγ₀_cd μ).contDiffOn.of_le (by simp)
          in_domain := fun s _ => hUW_sub_Q (hγ₀_mem_W s)
          nonconstant := ⟨0, trivial, ?_⟩
          accel_zero := fun s _ => ?_ }
      · intro hzero
        apply hVp_ne
        ext μ
        have h1 := congr_fun hzero μ
        rw [hderiv_γ₀ 0 μ] at h1
        have hγ0 : γ₀ 0 = p := by
          dsimp [γ₀, stationaryFlow4]
          rw [mul_zero, hpflow.flow_zero p hp, add_zero, spacetimePoint4_eta]
        rwa [hγ0] at h1
      · ext σ
        unfold geodesicAccel4
        simp_rw [hderiv_γ₀]
        rw [(hγ₀_dV s σ).deriv]
        have hcov_s := congr_fun (hγ₀_cov s) σ
        unfold covDerivVec4 covDerivAlongVec4 at hcov_s
        simp only [Pi.smul_apply, smul_eq_mul, hlam, zero_div, neg_zero, zero_mul] at hcov_s
        exact hcov_s
    have hmax : IsMaximalTOrthogonalNullGeodesicOn4
        S.g (stationaryCylinder4 S.Q) stationaryVec4 Set.univ γ₀ :=
      { maximal_geodesic := ⟨haff, fun I' _ _ hsub _ => Set.eq_univ_of_univ_subset hsub⟩
        null_tangent := fun s _ => by simp_rw [hderiv_γ₀ s]; exact hγ₀_null s
        orthogonal_T := fun s _ => by simp_rw [hderiv_γ₀ s]; exact hγ₀_orthT s }
    exact S.orthogonal_nontrapping Set.univ γ₀ hmax
      ⟨K_orb, hK_cpt, hK_sub_Q, fun s _ => hγ₀_in_K s⟩
  · let I : Set ℝ := {s : ℝ | 0 < 1 - (lam / 2) * s}
    have hI_open : IsOpen I :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    have hI_conv : Convex ℝ I := by
      intro x₁ hx₁ x₂ hx₂ u v hu hv huv
      show 0 < 1 - (lam / 2) * (u * x₁ + v * x₂)
      have hx₁' : 0 < 1 - (lam / 2) * x₁ := hx₁
      have hx₂' : 0 < 1 - (lam / 2) * x₂ := hx₂
      have hlin : 1 - (lam / 2) * (u * x₁ + v * x₂) =
          u * (1 - (lam / 2) * x₁) + v * (1 - (lam / 2) * x₂) := by
        calc
          1 - (lam / 2) * (u * x₁ + v * x₂)
              = (u + v) - (lam / 2) * (u * x₁ + v * x₂) := by rw [huv]
          _ = u * (1 - (lam / 2) * x₁) + v * (1 - (lam / 2) * x₂) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [hv1]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx₁') (mul_nonneg hv (le_of_lt hx₂'))
    have h0_mem : (0 : ℝ) ∈ I := by show (0 : ℝ) < 1 - (lam / 2) * 0; norm_num
    let τ : ℝ → ℝ := fun s => -(2 / lam) * Real.log (1 - (lam / 2) * s)
    let γ : ℝ → Vec4 := fun s => γ₀ (τ s)
    have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ I := by
      intro s hs
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 - (lam / 2) * u) s :=
        contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
      exact (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hpos).comp s hinner)).contDiffWithinAt
    have hτ_deriv1 : ∀ s ∈ I, HasDerivAt τ ((1 - (lam / 2) * s)⁻¹) s := by
      intro s hs
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : HasDerivAt (fun u : ℝ => 1 - (lam / 2) * u) (-(lam / 2)) s := by
        simpa using (hasDerivAt_id s |>.const_mul (lam / 2)).const_sub 1
      have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - (lam / 2) * u))
          (-(lam / 2) / (1 - (lam / 2) * s)) s := hinner.log hpos
      have hmul := hlog.const_mul (-(2 / lam))
      have hval : -(2 / lam) * (-(lam / 2) / (1 - (lam / 2) * s)) = (1 - (lam / 2) * s)⁻¹ := by
        field_simp [hlam, hpos]
      rwa [hval] at hmul
    have hγ_hd : ∀ s ∈ I, ∀ μ : Fin 4,
        HasDerivAt (fun u => γ u μ) ((1 - (lam / 2) * s)⁻¹ * V (γ₀ (τ s)) μ) s := by
      intro s hs μ
      have hc := (hγ₀_hd (τ s) μ).comp s (hτ_deriv1 s hs)
      have hmul_comm : V (γ₀ (τ s)) μ * (1 - (lam / 2) * s)⁻¹ =
          (1 - (lam / 2) * s)⁻¹ * V (γ₀ (τ s)) μ := mul_comm _ _
      rwa [hmul_comm] at hc
    have hderiv_γ : ∀ s ∈ I, ∀ μ : Fin 4,
        deriv (fun u => γ u μ) s = (1 - (lam / 2) * s)⁻¹ * V (γ₀ (τ s)) μ :=
      fun s hs μ => (hγ_hd s hs μ).deriv
    have hτ_inv_hd : ∀ s ∈ I,
        HasDerivAt (fun u : ℝ => (1 - (lam / 2) * u)⁻¹)
          ((lam / 2) * ((1 - (lam / 2) * s)⁻¹) ^ 2) s := by
      intro s hs
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : HasDerivAt (fun u : ℝ => 1 - (lam / 2) * u) (-(lam / 2)) s := by
        simpa using (hasDerivAt_id s |>.const_mul (lam / 2)).const_sub 1
      have hinv := hinner.inv hpos
      have hval : - -(lam / 2) / (1 - (lam / 2) * s) ^ 2 =
          (lam / 2) * ((1 - (lam / 2) * s)⁻¹) ^ 2 := by
        field_simp [hpos]
      rwa [hval] at hinv
    have haff : IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I γ := by
      refine
        { open_interval := hI_open
          connected_interval := hI_conv.ordConnected
          nonempty_interval := ⟨0, h0_mem⟩
          smooth_curve := fun μ => ((hγ₀_cd μ).comp_contDiffOn hτ_cd).of_le (by simp)
          in_domain := fun s _ => hUW_sub_Q (hγ₀_mem_W (τ s))
          nonconstant := ⟨0, h0_mem, ?_⟩
          accel_zero := fun s hs => ?_ }
      · intro hzero
        apply hVp_ne
        ext μ
        have h1 := congr_fun hzero μ
        rw [hderiv_γ 0 h0_mem μ] at h1
        have hτ0 : τ 0 = 0 := by simp [τ]
        have hγ0 : γ₀ 0 = p := by
          dsimp [γ₀, stationaryFlow4]
          rw [mul_zero, hpflow.flow_zero p hp, add_zero, spacetimePoint4_eta]
        rw [hτ0, hγ0] at h1
        norm_num at h1
        exact h1
      · ext σ
        unfold geodesicAccel4
        have hev_d1 : (fun t => deriv (fun u => γ u σ) t) =ᶠ[nhds s]
            fun t => (1 - (lam / 2) * t)⁻¹ * V (γ₀ (τ t)) σ := by
          filter_upwards [hI_open.mem_nhds hs] with t ht
          exact hderiv_γ t ht σ
        rw [hev_d1.deriv_eq]
        have hd_Vτ : HasDerivAt (fun t => V (γ₀ (τ t)) σ)
            ((∑ μ : Fin 4, V (γ₀ (τ s)) μ * pderiv4 μ (fun y => V y σ) (γ₀ (τ s))) *
              (1 - (lam / 2) * s)⁻¹) s :=
          (hγ₀_dV (τ s) σ).comp s (hτ_deriv1 s hs)
        have hd2 := (hτ_inv_hd s hs).fun_mul hd_Vτ
        rw [hd2.deriv]
        simp_rw [hderiv_γ s hs]
        have hcov_s := congr_fun (hγ₀_cov (τ s)) σ
        unfold covDerivVec4 covDerivAlongVec4 at hcov_s
        simp only [Pi.smul_apply, smul_eq_mul] at hcov_s
        dsimp only [γ]
        generalize (1 - (lam / 2) * s)⁻¹ = cs
        simp only [Pi.zero_apply, Fin.sum_univ_four] at hcov_s ⊢
        linear_combination cs ^ 2 * hcov_s
    have hmax_I : ∀ (I' : Set ℝ) (γ' : ℝ → Vec4),
        IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I' γ' →
        I ⊆ I' → (∀ s ∈ I, γ' s = γ s) → I' = I := by
      intro I' γ' hγ' hsub hagree
      apply Set.Subset.antisymm _ hsub
      intro s₁ hs₁
      by_contra hs₁_not
      let s_star : ℝ := 2 / lam
      have hs_star_mem : s_star ∈ I' := by
        have hs₁_le : 1 - (lam / 2) * s₁ ≤ 0 := not_lt.mp hs₁_not
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · have hs₁_le_star : s₁ ≤ s_star := by
            by_contra hgt_s
            have hmul : lam * s₁ < lam * s_star :=
              mul_lt_mul_of_neg_left (not_le.mp hgt_s) hlt
            have hprod2 : lam * s_star = 2 := by dsimp [s_star]; field_simp [hlam]
            linarith
          have hstar_lt0 : s_star < 0 := div_neg_of_pos_of_neg zero_lt_two hlt
          exact hγ'.connected_interval.out hs₁ (hsub h0_mem) ⟨hs₁_le_star, le_of_lt hstar_lt0⟩
        · have hstar_le_s₁ : s_star ≤ s₁ := by
            dsimp [s_star]; rw [div_le_iff₀' hgt]; linarith
          have h0_lt_star : 0 < s_star := div_pos zero_lt_two hgt
          exact hγ'.connected_interval.out (hsub h0_mem) hs₁ ⟨le_of_lt h0_lt_star, hstar_le_s₁⟩
      let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      have hcont_d : ∀ μ : Fin 4, ContinuousAt (deriv (fun u => γ' u μ)) s_star := by
        intro μ
        have hcd2 : ContDiffAt ℝ 2 (fun u => γ' u μ) s_star :=
          (hγ'.smooth_curve μ).contDiffAt (hγ'.open_interval.mem_nhds hs_star_mem)
        have hcd1 : ContDiffAt ℝ 1 (ev1 ∘ fderiv ℝ (fun u => γ' u μ)) s_star :=
          ev1.contDiff.contDiffAt.comp s_star (hcd2.fderiv_right (m := 1) (by norm_num))
        exact hcd1.continuousAt
      let t_seq : ℕ → ℝ := fun n => s_star * (1 - ((n : ℝ) + 2)⁻¹)
      have ht_mem : ∀ n : ℕ, t_seq n ∈ I := by
        intro n
        show 0 < 1 - (lam / 2) * (s_star * (1 - ((n : ℝ) + 2)⁻¹))
        have hcalc : 1 - (lam / 2) * (s_star * (1 - ((n : ℝ) + 2)⁻¹)) = ((n : ℝ) + 2)⁻¹ := by
          dsimp [s_star]; field_simp [hlam]; ring
        rw [hcalc]; positivity
      have ht_tend : Tendsto t_seq atTop (nhds s_star) := by
        have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hinv0
        simpa using (tendsto_const_nhds (x := s_star)).mul h1
      have hprod_ge : ∀ n : ℕ,
          c_0 ≤ ∑ μ : Fin 4,
            (deriv (fun u => γ' u μ) (t_seq n) * (1 - (lam / 2) * t_seq n)) ^ 2 := by
        intro n
        have htn : t_seq n ∈ I := ht_mem n
        have hcoord : ∀ μ : Fin 4,
            deriv (fun u => γ' u μ) (t_seq n) * (1 - (lam / 2) * t_seq n) =
              V (γ₀ (τ (t_seq n))) μ := by
          intro μ
          have hev_γ : (fun u => γ' u μ) =ᶠ[nhds (t_seq n)] (fun u => γ u μ) := by
            filter_upwards [hI_open.mem_nhds htn] with u hu
            exact congr_fun (hagree u hu) μ
          rw [hev_γ.deriv_eq, hderiv_γ (t_seq n) htn μ]
          have htn_pos : 0 < 1 - (lam / 2) * t_seq n := htn
          have htn_ne : 1 - (lam / 2) * t_seq n ≠ 0 := ne_of_gt htn_pos
          calc
            (1 - (lam / 2) * t_seq n)⁻¹ * V (γ₀ (τ (t_seq n))) μ * (1 - (lam / 2) * t_seq n)
                = ((1 - (lam / 2) * t_seq n)⁻¹ * (1 - (lam / 2) * t_seq n)) *
                    V (γ₀ (τ (t_seq n))) μ := by ring
            _ = V (γ₀ (τ (t_seq n))) μ := by rw [inv_mul_cancel₀ htn_ne, one_mul]
        simp_rw [hcoord]
        exact hV_sq_ge (τ (t_seq n))
      have hlim_zero :
          Tendsto
            (fun n : ℕ => ∑ μ : Fin 4,
              (deriv (fun u => γ' u μ) (t_seq n) * (1 - (lam / 2) * t_seq n)) ^ 2)
            atTop (nhds 0) := by
        have hstar_zero : 1 - (lam / 2) * s_star = 0 := by
          dsimp [s_star]; field_simp [hlam]; ring
        have hterm0 : ∀ μ : Fin 4,
            Tendsto (fun n : ℕ => (deriv (fun u => γ' u μ) (t_seq n) * (1 - (lam / 2) * t_seq n)) ^ 2)
              atTop (nhds 0) := by
          intro μ
          have hsub_t : Tendsto (fun n : ℕ => 1 - (lam / 2) * t_seq n) atTop
              (nhds (1 - (lam / 2) * s_star)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := lam / 2)).mul ht_tend)
          have h1 := ((hcont_d μ).tendsto.comp ht_tend).mul hsub_t
          rw [hstar_zero, mul_zero] at h1
          simpa using h1.pow 2
        simpa using tendsto_finsetSum univ fun μ _ => hterm0 μ
      have hc0_le0 : c_0 ≤ 0 :=
        ge_of_tendsto hlim_zero (Filter.Eventually.of_forall hprod_ge)
      linarith [hc_0_pos, hc0_le0]
    have hmax : IsMaximalTOrthogonalNullGeodesicOn4
        S.g (stationaryCylinder4 S.Q) stationaryVec4 I γ := by
      refine
        { maximal_geodesic := ⟨haff, hmax_I⟩
          null_tangent := fun s hs => ?_
          orthogonal_T := fun s hs => ?_ }
      · simp_rw [hderiv_γ s hs]
        change quadForm4 (S.g (γ₀ (τ s))) ((1 - (lam / 2) * s)⁻¹ • V (γ₀ (τ s))) = 0
        rw [quadForm4_smul, hγ₀_null (τ s), mul_zero]
      · simp_rw [hderiv_γ s hs]
        change bilinForm4 (S.g (γ₀ (τ s))) (stationaryVec4 (γ₀ (τ s)))
          ((1 - (lam / 2) * s)⁻¹ • V (γ₀ (τ s))) = 0
        rw [bilinForm4_smul_right, hγ₀_orthT (τ s), mul_zero]
    exact S.orthogonal_nontrapping I γ hmax
      ⟨K_orb, hK_cpt, hK_sub_Q, fun s _ => hγ₀_in_K (τ s)⟩


/-- Any open Euclidean ball `ball 0 r ⊆ ℝ⁴` punctured by the kernel of a continuous linear map
`A : Vec4 →L[ℝ] Vec4` admitting two independent separating functionals `(ell₁, ell₂)` on `(w₀, w₁)` is
nonempty and preconnected. -/
private lemma isPreconnected_ball_diff_ker4
    (A : Vec4 →L[ℝ] Vec4) {r : ℝ}
    {w₀ w₁ : Vec4} {ell₁ ell₂ : Vec4 →L[ℝ] ℝ}
    (hw₀_ball : w₀ ∈ Metric.ball (0 : Vec4) r)
    (hw₁_ball : w₁ ∈ Metric.ball (0 : Vec4) r)
    (hell₁_zero : ∀ v : Vec4, A v = 0 → ell₁ v = 0)
    (hell₂_zero : ∀ v : Vec4, A v = 0 → ell₂ v = 0)
    (hell₁_w₀ : 0 < ell₁ w₀)
    (hell₁_w₁ : ell₁ w₁ = 0) (hell₂_w₁ : ell₂ w₁ < 0) :
    ({v ∈ Metric.ball (0 : Vec4) r | A v ≠ 0}).Nonempty ∧
    IsPreconnected {v ∈ Metric.ball (0 : Vec4) r | A v ≠ 0} := by
  let S_nz : Set Vec4 := {v ∈ Metric.ball (0 : Vec4) r | A v ≠ 0}
  have hw₀_mem : w₀ ∈ S_nz :=
    ⟨hw₀_ball, fun h0 => by linarith [hell₁_zero w₀ h0, hell₁_w₀]⟩
  have hw₁_mem : w₁ ∈ S_nz :=
    ⟨hw₁_ball, fun h0 => by linarith [hell₂_zero w₁ h0, hell₂_w₁]⟩
  have hnw₁_ball : -w₁ ∈ Metric.ball (0 : Vec4) r := by
    rw [mem_ball_zero_iff] at hw₁_ball ⊢
    rwa [norm_neg]
  have hnw₁_mem : -w₁ ∈ S_nz :=
    ⟨hnw₁_ball, fun h0 => by
      have := hell₂_zero (-w₁) h0
      rw [map_neg] at this
      linarith [hell₂_w₁]⟩
  let seg : Vec4 → Vec4 → Set Vec4 := fun x y =>
    (fun t : ℝ => (1 - t) • x + t • y) '' Icc (0 : ℝ) 1
  have hseg_prec : ∀ x y : Vec4, IsPreconnected (seg x y) := by
    intro x y
    refine isPreconnected_Icc.image _ ?_
    exact (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hseg_left : ∀ x y : Vec4, x ∈ seg x y :=
    fun x y => ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hseg_right : ∀ x y : Vec4, y ∈ seg x y :=
    fun x y => ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hseg_ball : ∀ {x y : Vec4},
      x ∈ Metric.ball (0 : Vec4) r → y ∈ Metric.ball (0 : Vec4) r →
      seg x y ⊆ Metric.ball (0 : Vec4) r := by
    rintro x y hx hy _ ⟨t, ht, rfl⟩
    exact convex_ball (0 : Vec4) r hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg_to_w₀ : ∀ {v : Vec4}, v ∈ S_nz → 0 ≤ ell₁ v → seg v w₀ ⊆ S_nz := by
    rintro v hv hellv _ ⟨t, ht, rfl⟩
    refine ⟨hseg_ball hv.1 hw₀_ball ⟨t, ht, rfl⟩, ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hv.2
    · intro h0
      have hval := hell₁_zero ((1 - t) • v + t • w₀) h0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hval
      have hpos : 0 < (1 - t) * ell₁ v + t * ell₁ w₀ :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hellv) (mul_pos ht_pos hell₁_w₀)
      linarith
  have hstar : ∀ v ∈ S_nz, ∃ C : Set Vec4, IsPreconnected C ∧ C ⊆ S_nz ∧ v ∈ C ∧ w₀ ∈ C := by
    intro v hv
    by_cases h1 : 0 ≤ ell₁ v
    · exact ⟨seg v w₀, hseg_prec v w₀, hseg_to_w₀ hv h1, hseg_left v w₀, hseg_right v w₀⟩
    · have h1_neg : ell₁ v < 0 := not_le.mp h1
      by_cases h2 : ell₂ v ≤ 0
      · let C := seg v w₁ ∪ seg w₁ w₀
        have hsub1 : seg v w₁ ⊆ S_nz := by
          rintro _ ⟨t, ht, rfl⟩
          refine ⟨hseg_ball hv.1 hw₁_ball ⟨t, ht, rfl⟩, ?_⟩
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
          · simpa using hw₁_mem.2
          · intro h0
            have hval := hell₁_zero ((1 - t) • v + t • w₁) h0
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hell₁_w₁, mul_zero,
                add_zero] at hval
            have hneg : (1 - t) * ell₁ v < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) h1_neg
            linarith
        have hsub2 : seg w₁ w₀ ⊆ S_nz := hseg_to_w₀ hw₁_mem (le_of_eq hell₁_w₁.symm)
        have hprec : IsPreconnected C :=
          (hseg_prec v w₁).union w₁ (hseg_right v w₁) (hseg_left w₁ w₀) (hseg_prec w₁ w₀)
        exact ⟨C, hprec, union_subset hsub1 hsub2, Or.inl (hseg_left v w₁),
          Or.inr (hseg_right w₁ w₀)⟩
      · let C := seg v (-w₁) ∪ seg (-w₁) w₀
        have hsub1 : seg v (-w₁) ⊆ S_nz := by
          rintro _ ⟨t, ht, rfl⟩
          refine ⟨hseg_ball hv.1 hnw₁_ball ⟨t, ht, rfl⟩, ?_⟩
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
          · simpa using hnw₁_mem.2
          · intro h0
            have hval := hell₁_zero ((1 - t) • v + t • (-w₁)) h0
            rw [map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul, hell₁_w₁, neg_zero,
                mul_zero, add_zero] at hval
            have hneg : (1 - t) * ell₁ v < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) h1_neg
            linarith
        have hell₁_nw₁ : 0 ≤ ell₁ (-w₁) := by rw [map_neg, hell₁_w₁, neg_zero]
        have hsub2 : seg (-w₁) w₀ ⊆ S_nz := hseg_to_w₀ hnw₁_mem hell₁_nw₁
        have hprec : IsPreconnected C :=
          (hseg_prec v (-w₁)).union (-w₁) (hseg_right v (-w₁)) (hseg_left (-w₁) w₀)
            (hseg_prec (-w₁) w₀)
        exact ⟨C, hprec, union_subset hsub1 hsub2, Or.inl (hseg_left v (-w₁)),
          Or.inr (hseg_right (-w₁) w₀)⟩
  refine ⟨⟨w₀, hw₀_mem⟩, ?_⟩
  intro O₁ O₂ hO₁ hO₂ hcov ⟨x₁, hx₁S, hx₁O⟩ ⟨x₂, hx₂S, hx₂O⟩
  rcases hcov hw₀_mem with hw₀O₁ | hw₀O₂
  · obtain ⟨C, hC_prec, hC_sub, hx₂C, hw₀C⟩ := hstar x₂ hx₂S
    obtain ⟨z, hzC, hzO⟩ := hC_prec O₁ O₂ hO₁ hO₂ (hC_sub.trans hcov)
      ⟨w₀, hw₀C, hw₀O₁⟩ ⟨x₂, hx₂C, hx₂O⟩
    exact ⟨z, hC_sub hzC, hzO⟩
  · obtain ⟨C, hC_prec, hC_sub, hx₁C, hw₀C⟩ := hstar x₁ hx₁S
    obtain ⟨z, hzC, hzO⟩ := hC_prec O₁ O₂ hO₁ hO₂ (hC_sub.trans hcov)
      ⟨x₁, hx₁C, hx₁O⟩ ⟨w₀, hw₀C, hw₀O₂⟩
    exact ⟨z, hC_sub hzC, hzO⟩

/-- Global preconnectedness of an open subset `U_nz ⊆ U` of a preconnected open set `U ⊆ ℝ⁴` when
`U_nz` is locally dense and locally preconnected around every point of `U \ U_nz`. -/
private lemma isPreconnected_punctured_of_local4
    {U U_nz : Set Vec4} (hU_conn : IsPreconnected U)
    (hUnz_open : IsOpen U_nz) (hUnz_sub : U_nz ⊆ U)
    (hdense : ∀ p ∈ U \ U_nz, ∀ O : Set Vec4, IsOpen O → p ∈ O → (O ∩ U_nz).Nonempty)
    (hloc : ∀ p : Vec4, p ∈ U \ U_nz →
      ∃ V_p : Set Vec4, IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ U ∧ IsPreconnected (V_p ∩ U_nz)) :
    IsPreconnected U_nz := by
  intro O₁ O₂ hO₁ hO₂ hcov ⟨x₁, hx₁U, hx₁O₁⟩ ⟨x₂, hx₂U, hx₂O₂⟩
  by_contra hnot_inter
  have hdisj : ∀ z ∈ U_nz, ¬ (z ∈ O₁ ∧ z ∈ O₂) :=
    fun z hz hboth => hnot_inter ⟨z, hz, hboth⟩
  let Vp : ∀ p : {x // x ∈ U \ U_nz}, Set Vec4 := fun p => (hloc p.1 p.2).choose
  have hVp_spec : ∀ p : {x // x ∈ U \ U_nz},
      IsOpen (Vp p) ∧ p.1 ∈ Vp p ∧ Vp p ⊆ U ∧ IsPreconnected (Vp p ∩ U_nz) :=
    fun p => (hloc p.1 p.2).choose_spec
  let O₁' : Set Vec4 :=
    (U_nz ∩ O₁) ∪ ⋃ (p : {x // x ∈ U \ U_nz}) (_ : Vp p ∩ U_nz ⊆ O₁), Vp p
  let O₂' : Set Vec4 :=
    (U_nz ∩ O₂) ∪ ⋃ (p : {x // x ∈ U \ U_nz}) (_ : Vp p ∩ U_nz ⊆ O₂), Vp p
  have hO₁'_open : IsOpen O₁' :=
    (hUnz_open.inter hO₁).union (isOpen_iUnion fun p => isOpen_iUnion fun _ => (hVp_spec p).1)
  have hO₂'_open : IsOpen O₂' :=
    (hUnz_open.inter hO₂).union (isOpen_iUnion fun p => isOpen_iUnion fun _ => (hVp_spec p).1)
  have hO₁'_nz : O₁' ∩ U_nz ⊆ O₁ := by
    rintro z ⟨hz1, hzU⟩
    rcases hz1 with ⟨-, hzO₁⟩ | hz_un
    · exact hzO₁
    · obtain ⟨p, hz_un2⟩ := mem_iUnion.mp hz_un
      obtain ⟨hsub, hzVp⟩ := mem_iUnion.mp hz_un2
      exact hsub ⟨hzVp, hzU⟩
  have hO₂'_nz : O₂' ∩ U_nz ⊆ O₂ := by
    rintro z ⟨hz2, hzU⟩
    rcases hz2 with ⟨-, hzO₂⟩ | hz_un
    · exact hzO₂
    · obtain ⟨p, hz_un2⟩ := mem_iUnion.mp hz_un
      obtain ⟨hsub, hzVp⟩ := mem_iUnion.mp hz_un2
      exact hsub ⟨hzVp, hzU⟩
  have hU_cov : U ⊆ O₁' ∪ O₂' := by
    intro x hx
    by_cases hx_nz : x ∈ U_nz
    · rcases hcov hx_nz with hx1 | hx2
      · exact Or.inl (Or.inl ⟨hx_nz, hx1⟩)
      · exact Or.inr (Or.inl ⟨hx_nz, hx2⟩)
    · let px : {y // y ∈ U \ U_nz} := ⟨x, ⟨hx, hx_nz⟩⟩
      by_cases hsub1 : Vp px ∩ U_nz ⊆ O₁
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨px, mem_iUnion.mpr ⟨hsub1, (hVp_spec px).2.1⟩⟩))
      · have hsub2 : Vp px ∩ U_nz ⊆ O₂ := by
          obtain ⟨y₂, hy₂V, hy₂_not1⟩ := not_subset.mp hsub1
          have hy₂O₂ : y₂ ∈ O₂ := by
            rcases hcov hy₂V.2 with hy1 | hy2
            · exact absurd hy1 hy₂_not1
            · exact hy2
          intro y₁ hy₁V
          rcases hcov hy₁V.2 with hy₁O₁ | hy₁O₂
          · obtain ⟨w, hwV, hwO⟩ := (hVp_spec px).2.2.2 O₁ O₂ hO₁ hO₂
              (fun w hw => hcov hw.2) ⟨y₁, hy₁V, hy₁O₁⟩ ⟨y₂, hy₂V, hy₂O₂⟩
            exact absurd hwO (hdisj w hwV.2)
          · exact hy₁O₂
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨px, mem_iUnion.mpr ⟨hsub2, (hVp_spec px).2.1⟩⟩))
  obtain ⟨z, hzU, hz1, hz2⟩ := hU_conn O₁' O₂' hO₁'_open hO₂'_open hU_cov
    ⟨x₁, hUnz_sub hx₁U, Or.inl ⟨hx₁U, hx₁O₁⟩⟩
    ⟨x₂, hUnz_sub hx₂U, Or.inl ⟨hx₂U, hx₂O₂⟩⟩
  by_cases hz_nz : z ∈ U_nz
  · exact hdisj z hz_nz ⟨hO₁'_nz ⟨hz1, hz_nz⟩, hO₂'_nz ⟨hz2, hz_nz⟩⟩
  · obtain ⟨w, ⟨hw1, hw2⟩, hw_nz⟩ :=
      hdense z ⟨hzU, hz_nz⟩ (O₁' ∩ O₂') (hO₁'_open.inter hO₂'_open) ⟨hz1, hz2⟩
    exact hdisj w hw_nz ⟨hO₁'_nz ⟨hw1, hw_nz⟩, hO₂'_nz ⟨hw2, hw_nz⟩⟩

/-- Local structure at an axis zero `Z p = 0` (`p ∈ ℝ × W`): produces a vector `u₁ : Vec4` such
that `e₂ = fderiv ℝ Z p u₁ ≠ 0`, `0 < g_p(e₂, e₂)`, `g_p(T_p, e₂) = 0`, together with an open
neighborhood `V_p ⊆ ℝ × W` of `p` on which `V_p \ {Z = 0}` is preconnected. -/
private lemma admissible_ext_axis_point_local_structure
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ)
    {p : Vec4} (hp : p ∈ stationaryCylinder4 W) (hZp0 : Z p = 0) :
    ∃ (u₁ : Vec4) (V_p : Set Vec4),
      fderiv ℝ Z p u₁ ≠ 0 ∧
      0 < quadForm4 (S.g p) (fderiv ℝ Z p u₁) ∧
      bilinForm4 (S.g p) (stationaryVec4 p) (fderiv ℝ Z p u₁) = 0 ∧
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ stationaryCylinder4 W ∧
      IsPreconnected {x ∈ V_p | Z x ≠ 0} := by
  let U : Set Vec4 := stationaryCylinder4 W
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hadm.W_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4 hadm.W_connected
  have hW_sub_Ω : W ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hU_sub_Ω : U ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub_Ω hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hgW : IsSmoothLorentzianMetric4 S.g U :=
    { open_domain := hU_open
      smooth := fun a b => (hgΩ.smooth a b).mono hU_sub_Ω
      lorentzian := fun z hz => hgΩ.lorentzian z (hU_sub_Ω hz) }
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z U :=
    contDiffOn_pi.mpr fun μ => hpflow.killing.smooth μ
  have hZ_diff_p : DifferentiableAt ℝ Z p :=
    ((hZ_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  let A : Vec4 →L[ℝ] Vec4 := fderiv ℝ Z p
  have hA_apply : ∀ (u : Vec4) (σ : Fin 4),
      A u σ = ∑ μ : Fin 4, u μ * pderiv4 μ (fun z => Z z σ) p := by
    intro u σ
    have hc : HasFDerivAt (fun z => Z z σ) ((coordCLM4 σ).comp A) p :=
      (coordCLM4 σ).hasFDerivAt.comp p hZ_diff_p.hasFDerivAt
    have h1 := congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) hc.fderiv.symm
    rw [fderiv_apply_eq_sum_pderiv4 (fun z => Z z σ) p u] at h1
    simpa [ContinuousLinearMap.comp_apply, coordCLM4] using h1
  -- 1. `A ≠ 0` by `killing_eq_on_connected_of_jet_eq` and `P.exists_orbit_area_pos_in_C_plus`
  have hA_ne_zero : ∃ u₁ : Vec4, A u₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpdZ0 : ∀ μ σ : Fin 4, pderiv4 μ (fun z => Z z σ) p = 0 := by
      intro μ σ
      have h0 := congr_fun (hall (basisVec4 μ)) σ
      rw [hA_apply (basisVec4 μ) σ] at h0
      simpa [basisVec4_apply] using h0
    have hzero_kill : IsKillingField4 (fun _ => (0 : Vec4)) S.g U := by
      refine ⟨fun _ => contDiffOn_const, fun y _ a b => ?_⟩
      unfold lieDerivMetric4
      simp [pderiv4_const]
    have hcov0 : ∀ a b : Fin 4,
        covDerivCovec4 S.g Z p a b = covDerivCovec4 S.g (fun _ => (0 : Vec4)) p a b := by
      intro a b
      have hg_d : ∀ m n : Fin 4, DifferentiableAt ℝ (fun z => S.g z m n) p := fun m n =>
        (((hgW.smooth m n).contDiffAt (hU_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hZ_d : ∀ m : Fin 4, DifferentiableAt ℝ (fun z => Z z m) p := fun m =>
        (((hpflow.killing.smooth m).contDiffAt (hU_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero
      unfold covDerivCovec4 covectorLower4
      have hp1 : pderiv4 a (fun y => ∑ μ : Fin 4, S.g y b μ * Z y μ) p = 0 := by
        rw [pderiv4_sum univ (fun μ _ => (hg_d b μ).fun_mul (hZ_d μ)) a]
        refine Finset.sum_eq_zero fun μ _ => ?_
        rw [pderiv4_mul (hg_d b μ) (hZ_d μ) a, hZp0, hpdZ0 a μ]
        simp
      rw [hp1]
      simp [hZp0, pderiv4_const]
    have hZ_all0 := killing_eq_on_connected_of_jet_eq hgW hU_conn.isPreconnected
      hpflow.killing hzero_kill hp hZp0 hcov0
    obtain ⟨x_pos, hx_pos_C, hZcol_ne, -⟩ := P.exists_orbit_area_pos_in_C_plus
    have hZx_pos : Z x_pos = 0 := hZ_all0 x_pos (hadm.C_plus_sub_W hx_pos_C)
    rw [hadm.agrees_on_C_plus x_pos hx_pos_C] at hZx_pos
    exact hZcol_ne hZx_pos
  -- 2. `A` is `S.g p`-skew-adjoint and `A (stationaryVec4 p) = 0`
  have hgs_p : ∀ a b : Fin 4, S.g p a b = S.g p b a := fun a b => by
    have := congr_fun (congr_fun (hgW.lorentzian p hp).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hA_skew : ∀ u v : Vec4,
      bilinForm4 (S.g p) (A u) v + bilinForm4 (S.g p) u (A v) = 0 := by
    intro u v
    have hkill_p : ∀ μ ν : Fin 4,
        (∑ ρ : Fin 4, S.g p ρ ν * pderiv4 μ (fun z => Z z ρ) p) +
        (∑ ρ : Fin 4, S.g p μ ρ * pderiv4 ν (fun z => Z z ρ) p) = 0 := by
      intro μ ν
      have h0 := hpflow.killing.killing p hp μ ν
      unfold lieDerivMetric4 at h0
      simp [hZp0] at h0
      exact h0
    unfold bilinForm4
    simp_rw [hA_apply]
    have halg :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ α : Fin 4, u α * pderiv4 α (fun z => Z z μ) p) * S.g p μ ν * v ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          u μ * S.g p μ ν * (∑ β : Fin 4, v β * pderiv4 β (fun z => Z z ν) p)) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          u α * v β *
            ((∑ ρ : Fin 4, S.g p ρ β * pderiv4 α (fun z => Z z ρ) p) +
             (∑ ρ : Fin 4, S.g p α ρ * pderiv4 β (fun z => Z z ρ) p)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [halg]
    simp [hkill_p]
  have hA_T : A (stationaryVec4 p) = 0 := by
    ext σ
    rw [hA_apply (stationaryVec4 p) σ]
    have hcomm := congr_fun (hpflow.commutes_stationary p hp) σ
    unfold lieBracket4 stationaryVec4 at hcomm
    unfold stationaryVec4
    simp [basisVec4_apply, pderiv4_const] at hcomm ⊢
    exact hcomm
  -- 3. `Φ θ p = p` for all `θ ∈ ℝ`, and `L θ = fderiv ℝ (Φ θ) p` preserves `S.g p`
  have hΦ_fix : ∀ θ : ℝ, Φ θ p = p := by
    intro θ
    let T_b : ℝ := |θ| + 1
    have h0_mem : (0 : ℝ) ∈ Icc (-T_b) T_b := by
      dsimp [T_b]; constructor <;> linarith [abs_nonneg θ]
    have hθ_mem : θ ∈ Icc (-T_b) T_b := by
      dsimp [T_b]; constructor <;> linarith [neg_abs_le θ, le_abs_self θ]
    exact ode_unique_on_Icc hU_open (hZ_cd.of_le (by simp)) h0_mem
      (fun t _ => hpflow.flow_maps t p hp) (fun _ _ => hp)
      (fun t _ μ => hpflow.hasDerivAt_flow hU_open hp t μ)
      (fun t _ μ => by rw [hZp0]; simpa using hasDerivAt_const t (p μ))
      (hpflow.flow_zero p hp) θ hθ_mem
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ × Vec4 => Φ r.1 r.2)
      ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hpflow.flow_smooth μ
  have hΦ_diff : ∀ β : ℝ, ∀ y ∈ U, DifferentiableAt ℝ (Φ β) y := by
    intro β y hy
    have hp' : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × Vec4 => Φ r.1 r.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)
    exact ((hp'.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  let L : ℝ → (Vec4 →L[ℝ] Vec4) := fun θ => fderiv ℝ (Φ θ) p
  have hL_zero : L 0 = ContinuousLinearMap.id ℝ Vec4 := by
    have hev : (id : Vec4 → Vec4) =ᶠ[nhds p] Φ 0 := by
      filter_upwards [hU_open.mem_nhds hp] with z hz
      exact (hpflow.flow_zero z hz).symm
    exact ((hasFDerivAt_id p).congr_of_eventuallyEq hev.symm).fderiv
  have hL_add : ∀ θ₁ θ₂ : ℝ, L (θ₁ + θ₂) = (L θ₁).comp (L θ₂) := by
    intro θ₁ θ₂
    have hev : ((Φ θ₁) ∘ (Φ θ₂)) =ᶠ[nhds p] Φ (θ₁ + θ₂) := by
      filter_upwards [hU_open.mem_nhds hp] with z hz
      exact (hpflow.flow_add θ₁ θ₂ z hz).symm
    have hat : HasFDerivAt (Φ θ₁) (L θ₁) (Φ θ₂ p) := by
      rw [hΦ_fix θ₂]; exact (hΦ_diff θ₁ p hp).hasFDerivAt
    exact ((hat.comp p (hΦ_diff θ₂ p hp).hasFDerivAt).congr_of_eventuallyEq hev.symm).fderiv
  have hL_per : ∀ θ : ℝ, L (θ + 2 * Real.pi) = L θ := by
    intro θ
    have hev : Φ θ =ᶠ[nhds p] Φ (θ + 2 * Real.pi) := by
      filter_upwards [hU_open.mem_nhds hp] with z hz
      rw [hpflow.flow_add θ (2 * Real.pi) z hz, hpflow.flow_period z hz]
    exact ((hΦ_diff θ p hp).hasFDerivAt.congr_of_eventuallyEq hev.symm).fderiv
  have hL_isom : ∀ (θ : ℝ) (u v : Vec4),
      bilinForm4 (S.g p) (L θ u) (L θ v) = bilinForm4 (S.g p) u v := by
    intro θ u v
    have hiso := hpflow.isometry hgΩ hU_open hU_sub_Ω θ hp u v
    rwa [hΦ_fix θ] at hiso
  have hL_cd : ∀ (u : Vec4) (μ : Fin 4), ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => L θ u μ) := by
    intro u μ
    have hUp_open : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU_open
    have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun r : ℝ × Vec4 => Φ r.1 r.2 μ)) ((Set.univ : Set ℝ) ×ˢ U) :=
      (hpflow.flow_smooth μ).fderiv_of_isOpen hUp_open (by simp)
    have hfn_eq : (fun θ : ℝ => L θ u μ) =
        fun θ : ℝ => fderiv ℝ (fun r : ℝ × Vec4 => Φ r.1 r.2 μ) (θ, p) ((0 : ℝ), u) := by
      ext θ
      have hjoint_d : DifferentiableAt ℝ (fun r : ℝ × Vec4 => Φ r.1 r.2 μ) (θ, p) :=
        (((hpflow.flow_smooth μ).contDiffAt (hUp_open.mem_nhds ⟨trivial, hp⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasFDerivAt (fun y : Vec4 => (θ, y)) (ContinuousLinearMap.inr ℝ ℝ Vec4) p :=
        (hasFDerivAt_const θ p).prodMk (hasFDerivAt_id p)
      have hc1 := hjoint_d.hasFDerivAt.comp p hin
      have hc2 := (coordCLM4 μ).hasFDerivAt.comp p (hΦ_diff θ p hp).hasFDerivAt
      have heq := hc2.unique hc1
      simpa [L, ContinuousLinearMap.comp_apply, coordCLM4] using
        congr_arg (fun T : Vec4 →L[ℝ] ℝ => T u) heq
    rw [hfn_eq, contDiff_iff_contDiffAt]
    intro θ
    have hin_θ : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => (τ, p)) θ :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).contDiff.contDiffAt.comp θ
      ((hdf_cd.contDiffAt (hUp_open.mem_nhds ⟨trivial, hp⟩)).comp θ hin_θ)
  -- 4. `S¹`-averaged timelike `L`-fixed vector `V_inv` gives `∀ u, A u ≠ 0 → 0 < g_p(A u, A u)`
  obtain ⟨t₀, ht₀_norm, ht₀_pos⟩ := (hgW.lorentzian p hp).timelike_split
  let α_fn : ℝ → ℝ := fun θ => -bilinForm4 (S.g p) t₀ (L θ t₀)
  have hα_cont : Continuous α_fn := by
    dsimp only [α_fn]; unfold bilinForm4
    exact (continuous_finsetSum univ fun μ _ => continuous_finsetSum univ fun ν _ =>
      (continuous_const.mul continuous_const).mul (hL_cd t₀ ν).continuous).neg
  have hα_zero : α_fn 0 = 1 := by
    dsimp [α_fn]; rw [hL_zero]; change -quadForm4 (S.g p) t₀ = 1; rw [ht₀_norm]; ring
  have hα_ne : ∀ θ : ℝ, α_fn θ ≠ 0 := by
    intro θ h0
    have horth : bilinForm4 (S.g p) t₀ (L θ t₀) = 0 := by dsimp [α_fn] at h0; linarith
    have hL_quad : quadForm4 (S.g p) (L θ t₀) = -1 := by
      unfold quadForm4; rw [hL_isom θ t₀ t₀]; exact ht₀_norm
    have hLt_zero : L θ t₀ = 0 :=
      eq_zero_of_timelike_orth_causal4 (hgW.lorentzian p hp)
        (by rw [ht₀_norm]; norm_num) (by rw [hL_quad]; norm_num) horth
    rw [hLt_zero] at hL_quad
    unfold quadForm4 bilinForm4 at hL_quad
    simp at hL_quad
  have hα_pos : ∀ θ : ℝ, 0 < α_fn θ := by
    intro θ
    by_contra hnot
    have hle : α_fn θ ≤ 0 := not_lt.mp hnot
    have hlt : α_fn θ < 0 := lt_of_le_of_ne hle (hα_ne θ)
    have hprec_im : IsPreconnected (α_fn '' Set.univ) :=
      isPreconnected_univ.image α_fn hα_cont.continuousOn
    have h0_im : (0 : ℝ) ∈ α_fn '' Set.univ :=
      (isPreconnected_iff_ordConnected.mp hprec_im).out
        ⟨θ, trivial, rfl⟩ ⟨0, trivial, rfl⟩ ⟨le_of_lt hlt, by rw [hα_zero]; norm_num⟩
    rcases h0_im with ⟨τ, -, hτ0⟩
    exact hα_ne τ hτ0
  let w_perp : ℝ → Vec4 := fun θ => L θ t₀ - (α_fn θ) • t₀
  have hw_perp_orth : ∀ θ : ℝ, bilinForm4 (S.g p) t₀ (w_perp θ) = 0 := by
    intro θ
    dsimp [w_perp, α_fn]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    change bilinForm4 (S.g p) t₀ (L θ t₀) - (-bilinForm4 (S.g p) t₀ (L θ t₀)) * quadForm4 (S.g p) t₀ = 0
    rw [ht₀_norm]; ring
  have hw_perp_quad : ∀ θ : ℝ, quadForm4 (S.g p) (w_perp θ) = (α_fn θ) ^ 2 - 1 := by
    intro θ
    have hsplit : L θ t₀ = (α_fn θ) • t₀ + w_perp θ := by dsimp [w_perp]; abel
    have hq : quadForm4 (S.g p) (L θ t₀) = -(α_fn θ) ^ 2 + quadForm4 (S.g p) (w_perp θ) := by
      conv_lhs => rw [hsplit]
      unfold quadForm4
      rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_symm (hgW.lorentzian p hp).symm (w_perp θ) t₀, hw_perp_orth θ]
      change α_fn θ * (α_fn θ * quadForm4 (S.g p) t₀) + α_fn θ * 0 +
        (α_fn θ * 0 + bilinForm4 (S.g p) (w_perp θ) (w_perp θ)) =
        -(α_fn θ) ^ 2 + bilinForm4 (S.g p) (w_perp θ) (w_perp θ)
      rw [ht₀_norm]; ring
    have hL_q : quadForm4 (S.g p) (L θ t₀) = -1 := by
      unfold quadForm4; rw [hL_isom θ t₀ t₀]; exact ht₀_norm
    linarith
  have hw_perp_nonneg : ∀ θ : ℝ, 0 ≤ quadForm4 (S.g p) (w_perp θ) := by
    intro θ
    by_cases h0 : w_perp θ = 0
    · rw [h0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos (w_perp θ) (hw_perp_orth θ) h0)
  let V_inv : Vec4 := fun μ => ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ t₀ μ
  let A_int : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), α_fn θ
  let W_int : Vec4 := fun μ => ∫ θ in (0 : ℝ)..(2 * Real.pi), w_perp θ μ
  have hw_perp_cont : ∀ μ : Fin 4, Continuous (fun θ : ℝ => w_perp θ μ) :=
    fun μ => (hL_cd t₀ μ).continuous.sub (hα_cont.mul continuous_const)
  have hV_inv_decomp : V_inv = A_int • t₀ + W_int := by
    ext μ
    dsimp only [V_inv, A_int, W_int, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hfn : (fun θ : ℝ => L θ t₀ μ) = fun θ : ℝ => α_fn θ * t₀ μ + w_perp θ μ := by
      ext θ; dsimp [w_perp]; ring
    simp_rw [hfn]
    rw [intervalIntegral.integral_add (f := fun θ => α_fn θ * t₀ μ) (g := fun θ => w_perp θ μ)
      ((hα_cont.mul continuous_const).intervalIntegrable _ _)
      ((hw_perp_cont μ).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const]
  have hW_int_orth : bilinForm4 (S.g p) t₀ W_int = 0 := by
    dsimp only [bilinForm4, W_int]
    have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        t₀ μ * S.g p μ ν * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_perp θ ν) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), bilinForm4 (S.g p) t₀ (w_perp θ) := by
      have hrhs :
          (∫ θ in (0 : ℝ)..(2 * Real.pi), bilinForm4 (S.g p) t₀ (w_perp θ)) =
          ∑ μ : Fin 4, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ ν : Fin 4, (t₀ μ * S.g p μ ν) * w_perp θ ν := by
        unfold bilinForm4
        exact intervalIntegral.integral_finsetSum
          (f := fun μ θ => ∑ ν : Fin 4, (t₀ μ * S.g p μ ν) * w_perp θ ν)
          fun μ _ => (continuous_finsetSum univ fun ν _ =>
            continuous_const.mul (hw_perp_cont ν)).intervalIntegrable _ _
      rw [hrhs]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun ν θ => (t₀ μ * S.g p μ ν) * w_perp θ ν)
        fun ν _ => (continuous_const.mul (hw_perp_cont ν)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [intervalIntegral.integral_const_mul]
    rw [h1]
    simp_rw [hw_perp_orth]
    simp
  have hW_int_nonneg : 0 ≤ quadForm4 (S.g p) W_int := by
    by_cases h0 : W_int = 0
    · rw [h0]; unfold quadForm4 bilinForm4; simp
    · exact le_of_lt (ht₀_pos W_int hW_int_orth h0)
  have hcs_perp : ∀ θ : ℝ,
      bilinForm4 (S.g p) W_int (w_perp θ) ≤
        Real.sqrt (quadForm4 (S.g p) W_int) * Real.sqrt (quadForm4 (S.g p) (w_perp θ)) := by
    intro θ
    let a0 := quadForm4 (S.g p) W_int
    let b0 := bilinForm4 (S.g p) W_int (w_perp θ)
    let c0 := quadForm4 (S.g p) (w_perp θ)
    have hquad_s : ∀ s : ℝ, 0 ≤ a0 + 2 * b0 * s + c0 * s ^ 2 := by
      intro s
      have horth_s : bilinForm4 (S.g p) t₀ (W_int + s • w_perp θ) = 0 := by
        rw [bilinForm4_add_right, bilinForm4_smul_right, hW_int_orth, hw_perp_orth θ]; ring
      have hnn : 0 ≤ quadForm4 (S.g p) (W_int + s • w_perp θ) := by
        by_cases hz : W_int + s • w_perp θ = 0
        · rw [hz]; unfold quadForm4 bilinForm4; simp
        · exact le_of_lt (ht₀_pos _ horth_s hz)
      have hexp : quadForm4 (S.g p) (W_int + s • w_perp θ) = a0 + 2 * b0 * s + c0 * s ^ 2 := by
        dsimp only [a0, b0, c0]
        unfold quadForm4
        rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
            bilinForm4_smul_right, bilinForm4_smul_left, bilinForm4_smul_left,
            bilinForm4_smul_right, bilinForm4_symm (hgW.lorentzian p hp).symm (w_perp θ) W_int]
        ring
      rwa [hexp] at hnn
    have hc0_nn : 0 ≤ c0 := hw_perp_nonneg θ
    change b0 ≤ Real.sqrt a0 * Real.sqrt c0
    rcases eq_or_lt_of_le hc0_nn with hc0_eq | hc0_pos
    · rw [← hc0_eq, Real.sqrt_zero, mul_zero]
      by_contra hb_pos
      have hb_gt : 0 < b0 := not_le.mp hb_pos
      have hs := hquad_s (-(a0 + 1) / (2 * b0))
      rw [← hc0_eq, zero_mul, add_zero] at hs
      have hcalc : 2 * b0 * (-(a0 + 1) / (2 * b0)) = -(a0 + 1) := by field_simp [ne_of_gt hb_gt]
      linarith
    · have hs := hquad_s (-b0 / c0)
      have hdisc : b0 ^ 2 ≤ a0 * c0 := by
        have hmul := mul_le_mul_of_nonneg_left hs (le_of_lt hc0_pos)
        have hcalc : c0 * (a0 + 2 * b0 * (-b0 / c0) + c0 * (-b0 / c0) ^ 2) = a0 * c0 - b0 ^ 2 := by
          field_simp [ne_of_gt hc0_pos]; ring
        linarith
      calc
        b0 ≤ |b0| := le_abs_self b0
        _ = Real.sqrt (b0 ^ 2) := (Real.sqrt_sq_eq_abs b0).symm
        _ ≤ Real.sqrt (a0 * c0) := Real.sqrt_le_sqrt hdisc
        _ = Real.sqrt a0 * Real.sqrt c0 := Real.sqrt_mul hW_int_nonneg c0
  have hV_inv_timelike : quadForm4 (S.g p) V_inv < 0 := by
    have hV_quad : quadForm4 (S.g p) V_inv = -A_int ^ 2 + quadForm4 (S.g p) W_int := by
      rw [hV_inv_decomp]
      unfold quadForm4
      rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_symm (hgW.lorentzian p hp).symm W_int t₀, hW_int_orth]
      change A_int * (A_int * quadForm4 (S.g p) t₀) + A_int * 0 +
        (A_int * 0 + bilinForm4 (S.g p) W_int W_int) =
        -A_int ^ 2 + bilinForm4 (S.g p) W_int W_int
      rw [ht₀_norm]; ring
    let g_gap : ℝ → ℝ := fun θ => α_fn θ - Real.sqrt (quadForm4 (S.g p) (w_perp θ))
    have hg_gap_cont : Continuous g_gap := by
      dsimp only [g_gap]
      refine hα_cont.sub (Real.continuous_sqrt.comp ?_)
      unfold quadForm4 bilinForm4
      exact continuous_finsetSum univ fun μ _ => continuous_finsetSum univ fun ν _ =>
        ((hw_perp_cont μ).mul continuous_const).mul (hw_perp_cont ν)
    have hg_gap_pos : ∀ θ : ℝ, 0 < g_gap θ := by
      intro θ
      dsimp only [g_gap]
      rw [sub_pos, hw_perp_quad θ]
      have hαp : 0 < α_fn θ := hα_pos θ
      have hlt_sq : (α_fn θ) ^ 2 - 1 < (α_fn θ) ^ 2 := by linarith
      calc
        Real.sqrt ((α_fn θ) ^ 2 - 1) < Real.sqrt ((α_fn θ) ^ 2) :=
          Real.sqrt_lt_sqrt (by rw [← hw_perp_quad θ]; exact hw_perp_nonneg θ) hlt_sq
        _ = α_fn θ := Real.sqrt_sq (le_of_lt hαp)
    obtain ⟨θ_m, -, hmin_gap⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hg_gap_cont.continuousOn
    have hgap_min_pos : 0 < g_gap θ_m := hg_gap_pos θ_m
    have hint_sqrt_lt :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (quadForm4 (S.g p) (w_perp θ))) < A_int := by
      have hsub_int :
          A_int - (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (quadForm4 (S.g p) (w_perp θ))) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), g_gap θ := by
        dsimp only [A_int, g_gap]
        have hsqrt_cont : Continuous (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) := by
          have : (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) =
              fun θ : ℝ => α_fn θ - g_gap θ := by ext θ; dsimp [g_gap]; ring
          rw [this]; exact hα_cont.sub hg_gap_cont
        rw [← intervalIntegral.integral_sub (hα_cont.intervalIntegrable _ _)
          (hsqrt_cont.intervalIntegrable _ _)]
      have hge_const :
          (2 * Real.pi) * g_gap θ_m ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g_gap θ := by
        have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          (continuous_const.intervalIntegrable _ _) (hg_gap_cont.intervalIntegrable _ _)
          (fun θ hθ => hmin_gap hθ)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
      have hpos_int : 0 < (2 * Real.pi) * g_gap θ_m := mul_pos (by positivity) hgap_min_pos
      linarith
    have hW_quad_eq :
        quadForm4 (S.g p) W_int =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), bilinForm4 (S.g p) W_int (w_perp θ) := by
      dsimp only [quadForm4, bilinForm4]
      conv_lhs =>
        arg 2; ext μ; arg 2; ext ν
        dsimp only [W_int]
      have h1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (W_int μ * S.g p μ ν) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_perp θ ν) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ μ : Fin 4, ∑ ν : Fin 4, (W_int μ * S.g p μ ν) * w_perp θ ν := by
        rw [intervalIntegral.integral_finsetSum
          (f := fun μ θ => ∑ ν : Fin 4, (W_int μ * S.g p μ ν) * w_perp θ ν)
          fun μ _ => (continuous_finsetSum univ fun ν _ =>
            continuous_const.mul (hw_perp_cont ν)).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [intervalIntegral.integral_finsetSum
          (f := fun ν θ => (W_int μ * S.g p μ ν) * w_perp θ ν)
          fun ν _ => (continuous_const.mul (hw_perp_cont ν)).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [intervalIntegral.integral_const_mul]
      exact h1
    have hW_le_prod :
        quadForm4 (S.g p) W_int ≤
          Real.sqrt (quadForm4 (S.g p) W_int) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (quadForm4 (S.g p) (w_perp θ)) := by
      conv_lhs => rw [hW_quad_eq]
      rw [← intervalIntegral.integral_const_mul]
      have hbil_cont : Continuous (fun θ : ℝ => bilinForm4 (S.g p) W_int (w_perp θ)) := by
        unfold bilinForm4
        exact continuous_finsetSum univ fun μ _ => continuous_finsetSum univ fun ν _ =>
          (continuous_const.mul continuous_const).mul (hw_perp_cont ν)
      have hsqrt_cont : Continuous (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) := by
        have : (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) =
            fun θ : ℝ => α_fn θ - g_gap θ := by ext θ; dsimp [g_gap]; ring
        rw [this]; exact hα_cont.sub hg_gap_cont
      exact intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (hbil_cont.intervalIntegrable _ _)
        ((continuous_const.mul hsqrt_cont).intervalIntegrable _ _)
        fun θ _ => hcs_perp θ
    have hA_int_pos : 0 < A_int := by
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (quadForm4 (S.g p) (w_perp θ)) := by
        have hsqrt_cont : Continuous (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) := by
          have : (fun θ : ℝ => Real.sqrt (quadForm4 (S.g p) (w_perp θ))) =
              fun θ : ℝ => α_fn θ - g_gap θ := by ext θ; dsimp [g_gap]; ring
          rw [this]; exact hα_cont.sub hg_gap_cont
        have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          (continuous_const.intervalIntegrable _ _) (hsqrt_cont.intervalIntegrable _ _)
          fun θ _ => Real.sqrt_nonneg (quadForm4 (S.g p) (w_perp θ))
        simpa using h1
      linarith
    rcases eq_or_lt_of_le hW_int_nonneg with hW0 | hW_pos
    · rw [hV_quad, ← hW0]; nlinarith [hA_int_pos]
    · have hsqrtW_pos : 0 < Real.sqrt (quadForm4 (S.g p) W_int) := Real.sqrt_pos.mpr hW_pos
      have hsqW : Real.sqrt (quadForm4 (S.g p) W_int) * Real.sqrt (quadForm4 (S.g p) W_int) =
          quadForm4 (S.g p) W_int := Real.mul_self_sqrt hW_int_nonneg
      have hlt_A : Real.sqrt (quadForm4 (S.g p) W_int) < A_int := by
        have h1 : Real.sqrt (quadForm4 (S.g p) W_int) * Real.sqrt (quadForm4 (S.g p) W_int) <
            Real.sqrt (quadForm4 (S.g p) W_int) * A_int := by
          rw [hsqW]
          exact lt_of_le_of_lt hW_le_prod (mul_lt_mul_of_pos_left hint_sqrt_lt hsqrtW_pos)
        exact lt_of_mul_lt_mul_left h1 (le_of_lt hsqrtW_pos)
      have hW_lt_Asq : quadForm4 (S.g p) W_int < A_int ^ 2 := by
        nlinarith [hsqW, hlt_A, hsqrtW_pos]
      linarith [hV_quad, hW_lt_Asq]
  have hL_V_inv : ∀ β : ℝ, L β V_inv = V_inv := by
    intro β
    ext μ
    have hexp : ∀ θ : ℝ, (L β (L θ t₀)) μ =
        ∑ ν : Fin 4, (L β (basisVec4 ν) μ) * (L θ t₀ ν) := by
      intro θ
      conv_lhs => rw [vec4_eq_sum_basisVec4 (L θ t₀)]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hLV : (L β V_inv) μ =
        ∑ ν : Fin 4, (L β (basisVec4 ν) μ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ t₀ ν := by
      conv_lhs => rw [vec4_eq_sum_basisVec4 V_inv]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hLV]
    have hpull : ∀ ν : Fin 4,
        (L β (basisVec4 ν) μ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ t₀ ν) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (L β (basisVec4 ν) μ) * L θ t₀ ν :=
      fun ν => (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [← intervalIntegral.integral_finsetSum
      (f := fun ν θ => (L β (basisVec4 ν) μ) * L θ t₀ ν)
      fun ν _ => ((continuous_const.mul (hL_cd t₀ ν).continuous).intervalIntegrable _ _)]
    simp_rw [← hexp, ← ContinuousLinearMap.comp_apply, ← hL_add β]
    have hshift : (fun θ : ℝ => (L (β + θ) t₀) μ) = fun θ : ℝ => (L (θ + β) t₀) μ := by
      ext θ; rw [add_comm]
    rw [hshift]
    exact intervalIntegral_periodic_add (hL_cd t₀ μ).continuous
      (fun θ => by change (L (θ + 2 * Real.pi) t₀) μ = (L θ t₀) μ; rw [hL_per θ]) β
  have hA_V_inv : A V_inv = 0 := by
    ext σ
    have hd1 := hpflow.hasDerivAt_fderiv_zero hU_open hp V_inv σ
    rw [← hA_apply V_inv σ] at hd1
    have hd2 : HasDerivAt (fun s : ℝ => (L s V_inv) σ) 0 0 := by
      have heq : (fun s : ℝ => (L s V_inv) σ) = fun _ : ℝ => V_inv σ := by
        ext s; rw [hL_V_inv s]
      rw [heq]; exact hasDerivAt_const 0 _
    exact hd1.unique hd2
  have hAu_pos : ∀ u : Vec4, A u ≠ 0 → 0 < quadForm4 (S.g p) (A u) := by
    intro u hAu_ne
    by_contra hnot
    have hle : quadForm4 (S.g p) (A u) ≤ 0 := not_lt.mp hnot
    have horth : bilinForm4 (S.g p) V_inv (A u) = 0 := by
      have hsk := hA_skew V_inv u
      rw [hA_V_inv] at hsk
      have h0 : bilinForm4 (S.g p) 0 u = 0 := by unfold bilinForm4; simp
      linarith
    exact hAu_ne (eq_zero_of_timelike_orth_causal4 (hgW.lorentzian p hp) hV_inv_timelike hle horth)
  obtain ⟨u₁, hu₁_ne⟩ := hA_ne_zero
  let e₂ : Vec4 := A u₁
  have he₂_pos : 0 < quadForm4 (S.g p) e₂ := hAu_pos u₁ hu₁_ne
  have he₂_orthT : bilinForm4 (S.g p) (stationaryVec4 p) e₂ = 0 := by
    have hsk := hA_skew (stationaryVec4 p) u₁
    rw [hA_T] at hsk
    have h0 : bilinForm4 (S.g p) 0 u₁ = 0 := by unfold bilinForm4; simp
    linarith
  let e₁ : Vec4 := A e₂
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hsk := hA_skew e₂ u₁
    change bilinForm4 (S.g p) e₁ u₁ + quadForm4 (S.g p) e₂ = 0 at hsk
    rw [h0] at hsk
    have hz : bilinForm4 (S.g p) 0 u₁ = 0 := by unfold bilinForm4; simp
    linarith
  have he₁_pos : 0 < quadForm4 (S.g p) e₁ := hAu_pos e₂ he₁_ne
  have he₁_e₂_orth : bilinForm4 (S.g p) e₁ e₂ = 0 := by
    have hsk := hA_skew e₂ e₂
    change bilinForm4 (S.g p) e₁ e₂ + bilinForm4 (S.g p) e₂ e₁ = 0 at hsk
    rw [bilinForm4_symm (hgW.lorentzian p hp).symm e₂ e₁] at hsk
    linarith
  -- 5. Bochner local linearization `Ψ(x) = (2π)⁻¹ ∫_0^{2π} L_{-α}(Φ_α x - p) dα` on `U`
  let F_int : Fin 4 → ℝ × Vec4 → ℝ := fun μ r => (L (-r.1) (Φ r.1 r.2 - p)) μ
  have hF_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (F_int μ) ((Set.univ : Set ℝ) ×ˢ U) := by
    intro μ
    have h_eq : ∀ r ∈ (Set.univ : Set ℝ) ×ˢ U,
        F_int μ r = ∑ ν : Fin 4, (L (-r.1) (basisVec4 ν) μ) * (Φ r.1 r.2 ν - p ν) := by
      intro r _
      dsimp only [F_int]
      conv_lhs => rw [vec4_eq_sum_basisVec4 (Φ r.1 r.2 - p)]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_comm]
    refine (ContDiffOn.sum fun ν _ => ?_).congr h_eq
    have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ × Vec4 => L (-r.1) (basisVec4 ν) μ) :=
      (hL_cd (basisVec4 ν) μ).comp contDiff_fst.neg
    exact hcoeff.contDiffOn.mul ((hpflow.flow_smooth ν).sub contDiffOn_const)
  let Ψ : Vec4 → Vec4 := fun x μ =>
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int μ (α, x)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U :=
    contDiffOn_pi.mpr fun μ =>
      contDiffOn_const.mul (contDiffOn_top_intervalIntegral_fin hU_open (hF_cd μ) 0 (2 * Real.pi))
  have hΨ_p : Ψ p = 0 := by
    ext μ; dsimp only [Ψ, F_int]
    have h0 : ∀ α : ℝ, (L (-α) (Φ α p - p)) μ = 0 := fun α => by
      rw [hΦ_fix α, sub_self, map_zero, Pi.zero_apply]
    simp_rw [h0]; simp
  have hΨ_hd : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4) p := by
    have hpi : HasFDerivAt Ψ (ContinuousLinearMap.pi fun μ : Fin 4 => coordCLM4 μ) p := by
      refine hasFDerivAt_pi.mpr fun μ => ?_
      have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
      have hint_hd := (hasFDerivAt_intervalIntegral_fin hU_open
        ((hF_cd μ).of_le h1_le) 0 (2 * Real.pi) hp).const_mul (2 * Real.pi)⁻¹
      convert hint_hd using 1
      ext v
      simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul,
        coordCLM4_apply, ContinuousLinearMap.proj_apply, coordCLMFin]
      have heval : ∀ (α : ℝ) (ν : Fin 4),
          fderiv ℝ (F_int μ) (α, p) ((0 : ℝ), basisVecFin 4 ν) = basisVecFin 4 ν μ := by
        intro α ν
        have hslice : HasFDerivAt (fun x : Vec4 => F_int μ (α, x))
            ((coordCLM4 μ).comp ((L (-α)).comp (L α))) p := by
          dsimp only [F_int]
          have hsub : HasFDerivAt (fun x : Vec4 => Φ α x - p) (L α) p := by
            simpa [L] using (hΦ_diff α p hp).hasFDerivAt.sub (hasFDerivAt_const p p)
          exact (coordCLM4 μ).hasFDerivAt.comp p ((L (-α)).hasFDerivAt.comp p hsub)
        rw [← hL_add (-α) α, neg_add_cancel, hL_zero, ContinuousLinearMap.comp_id] at hslice
        have hUp_open : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU_open
        have hF_d : DifferentiableAt ℝ (F_int μ) (α, p) :=
          (((hF_cd μ).contDiffAt (hUp_open.mem_nhds ⟨trivial, hp⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin : HasFDerivAt (fun x : Vec4 => (α, x)) (ContinuousLinearMap.inr ℝ ℝ Vec4) p :=
          (hasFDerivAt_const α p).prodMk (hasFDerivAt_id p)
        have h1 := (hF_d.hasFDerivAt.comp p hin).unique hslice
        simpa [ContinuousLinearMap.comp_apply, coordCLM4] using
          congr_arg (fun T : Vec4 →L[ℝ] ℝ => T (basisVecFin 4 ν)) h1
      simp_rw [heval]
      have hP_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hv_sum : v μ = ∑ ν : Fin 4, (basisVecFin 4 ν μ) * v ν := by
        have h := congr_fun (vecFin_eq_sum_basisVecFin v) μ
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mul_assoc (2 * Real.pi), ← mul_assoc (2 * Real.pi)⁻¹, inv_mul_cancel₀ hP_ne, one_mul]
    have hid_eq : (ContinuousLinearMap.pi fun μ : Fin 4 => coordCLM4 μ) =
        (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4) := by
      ext v μ; rfl
    rwa [hid_eq] at hpi
  have hΨ_equiv : ∀ β : ℝ, ∀ x ∈ U, Ψ (Φ β x) = L β (Ψ x) := by
    intro β x hx
    ext μ
    conv_lhs => dsimp only [Ψ]
    have hF_shift : ∀ α : ℝ,
        F_int μ (α, Φ β x) = ∑ ν : Fin 4, (L β (basisVec4 ν) μ) * F_int ν (α + β, x) := by
      intro α
      dsimp only [F_int]
      rw [← hpflow.flow_add α β x hx]
      have hchain : L (-α) = (L β).comp (L (-(α + β))) := by
        rw [← hL_add β (-(α + β))]
        congr 1; ring
      rw [hchain, ContinuousLinearMap.comp_apply]
      let w := L (-(α + β)) (Φ (α + β) x - p)
      change (L β w) μ = ∑ ν : Fin 4, (L β (basisVec4 ν) μ) * w ν
      conv_lhs => rw [vec4_eq_sum_basisVec4 w]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hFν_cont : ∀ ν : Fin 4, Continuous (fun α : ℝ => F_int ν (α, x)) :=
      fun ν => (hF_cd ν).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hx⟩
    have hFν_per : ∀ ν : Fin 4, Function.Periodic (fun α : ℝ => F_int ν (α, x)) (2 * Real.pi) := by
      intro ν α
      dsimp only [F_int]
      have hL_neg_per : L (-(α + 2 * Real.pi)) = L (-α) := by
        have h1 := hL_per (-(α + 2 * Real.pi))
        have harg : -(α + 2 * Real.pi) + 2 * Real.pi = -α := by ring
        rw [harg] at h1
        exact h1.symm
      have hΦ_per : Φ (α + 2 * Real.pi) x = Φ α x := by
        rw [hpflow.flow_add α (2 * Real.pi) x hx, hpflow.flow_period x hx]
      rw [hL_neg_per, hΦ_per]
    simp_rw [hF_shift]
    rw [intervalIntegral.integral_finsetSum
      (f := fun ν α => (L β (basisVec4 ν) μ) * F_int ν (α + β, x))
      fun ν _ => (continuous_const.mul
        ((hFν_cont ν).comp (continuous_id.add continuous_const))).intervalIntegrable _ _]
    have hrw : ∀ ν : Fin 4,
        (∫ α in (0 : ℝ)..(2 * Real.pi), (L β (basisVec4 ν) μ) * F_int ν (α + β, x)) =
          (L β (basisVec4 ν) μ) * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int ν (α, x) := by
      intro ν
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral_periodic_add (hFν_cont ν) (hFν_per ν) β]
    simp_rw [hrw]
    rw [Finset.mul_sum]
    conv_rhs => rw [vec4_eq_sum_basisVec4 (Ψ x)]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    dsimp only [Ψ]
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hΨ_inf_equiv : ∀ x ∈ U, fderiv ℝ Ψ x (Z x) = A (Ψ x) := by
    intro x hx
    ext σ
    have hΨx_d : DifferentiableAt ℝ (fun y => Ψ y σ) x :=
      ((((coordCLM4 σ).contDiff.comp_contDiffOn hΨ_cd).contDiffAt
        (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hΦ0x : Φ 0 x = x := hpflow.flow_zero x hx
    have hlhs := hasDerivAt_comp_vec4_curve (f := fun y => Ψ y σ) (γ := fun β => Φ β x)
      (by rwa [hΦ0x]) (fun μ => by
        have h1 := hpflow.hasDerivAt_flow hU_open hx 0 μ
        rwa [hΦ0x] at h1)
    rw [hΦ0x, ← fderiv_apply_eq_sum_pderiv4 (fun y => Ψ y σ) x (Z x)] at hlhs
    have hΨ_coord : fderiv ℝ (fun y => Ψ y σ) x (Z x) = fderiv ℝ Ψ x (Z x) σ := by
      have hΨ_d : DifferentiableAt ℝ Ψ x :=
        ((hΨ_cd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hc := (coordCLM4 σ).hasFDerivAt.comp x hΨ_d.hasFDerivAt
      change HasFDerivAt (fun y => Ψ y σ) ((coordCLM4 σ).comp (fderiv ℝ Ψ x)) x at hc
      rw [hc.fderiv]; rfl
    rw [hΨ_coord] at hlhs
    have hrhs := hpflow.hasDerivAt_fderiv_zero hU_open hp (Ψ x) σ
    rw [← hA_apply (Ψ x) σ] at hrhs
    have hfn_eq : (fun β : ℝ => Ψ (Φ β x) σ) = fun β : ℝ => (L β (Ψ x)) σ := by
      ext β; exact congr_fun (hΨ_equiv β x hx) σ
    rw [hfn_eq] at hlhs
    exact hlhs.unique hrhs
  -- 6. Open neighborhood `V_p` of `p` via `ContDiffAt.toOpenPartialHomeomorph`
  let U_det : Set Vec4 := {x ∈ U | (jacobianMat4 Ψ x).det ≠ 0}
  have hJ_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Ψ x a b) U := by
    intro a b
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    exact contDiffOn_pderiv4_top b hU_open ((coordCLM4 a).contDiff.comp_contDiffOn hΨ_cd)
  have hdetJ_cont : ContinuousOn (fun x => (jacobianMat4 Ψ x).det) U := by
    intro x hx
    exact (contDiffAt_matrix_det4 (n := 1)
      (fun a b => ((hJ_cd a b).contDiffAt (hU_open.mem_nhds hx)).of_le (by simp))).continuousAt.continuousWithinAt
  have hU_det_open : IsOpen U_det := by
    have heq : U_det = U ∩ {x : Vec4 | (jacobianMat4 Ψ x).det ≠ 0} := rfl
    rw [heq]
    exact hdetJ_cont.isOpen_inter_preimage hU_open isOpen_ne
  have hJp_eq_one : jacobianMat4 Ψ p = 1 := by
    ext a b
    unfold jacobianMat4
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hc := (coordCLM4 a).hasFDerivAt.comp p hΨ_hd
    change HasFDerivAt (fun y => Ψ y a)
      ((coordCLM4 a).comp (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4)) p at hc
    have hpab : pderiv4 b (fun y => Ψ y a) p =
        ((coordCLM4 a).comp (ContinuousLinearEquiv.refl ℝ Vec4 : Vec4 →L[ℝ] Vec4)) (basisVec4 b) := by
      unfold pderiv4; rw [hc.fderiv]
    rw [hpab]
    simp [coordCLM4, basisVec4_apply]
  have hp_Udet : p ∈ U_det := ⟨hp, by rw [hJp_eq_one, Matrix.det_one]; exact one_ne_zero⟩
  have hZ_iff_A : ∀ x ∈ U_det, (Z x = 0 ↔ A (Ψ x) = 0) := by
    intro x ⟨hxU, hdet_ne⟩
    constructor
    · intro hZx; rw [← hΨ_inf_equiv x hxU, hZx, map_zero]
    · intro hAΨ
      have hfd0 : fderiv ℝ Ψ x (Z x) = 0 := by rw [hΨ_inf_equiv x hxU, hAΨ]
      have hΨ_d : DifferentiableAt ℝ Ψ x :=
        ((hΨ_cd.contDiffAt (hU_open.mem_nhds hxU)).of_le (by simp)).differentiableAt one_ne_zero
      have hmul0 : ∀ a : Fin 4, (∑ b : Fin 4, jacobianMat4 Ψ x a b * Z x b) = 0 := by
        intro a
        have hlin : (fderiv ℝ Ψ x (Z x)) a =
            ∑ b : Fin 4, jacobianMat4 Ψ x a b * Z x b := by
          conv_lhs => rw [vec4_eq_sum_basisVec4 (Z x)]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, jacobianMat4_eq_fderiv_apply hΨ_d a b,
              mul_comm]
        rw [← hlin, hfd0, Pi.zero_apply]
      have huJ : IsUnit (jacobianMat4 Ψ x).det := isUnit_iff_ne_zero.mpr hdet_ne
      ext c
      have hinv : ∀ b : Fin 4,
          (∑ a : Fin 4, (jacobianMat4 Ψ x)⁻¹ c a * jacobianMat4 Ψ x a b) =
            if c = b then 1 else 0 := fun b => by
        have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (jacobianMat4 Ψ x) huJ) c) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have hrec : Z x c = ∑ a : Fin 4, (jacobianMat4 Ψ x)⁻¹ c a *
          (∑ b : Fin 4, jacobianMat4 Ψ x a b * Z x b) := by
        have h1 : (∑ a : Fin 4, (jacobianMat4 Ψ x)⁻¹ c a *
            ∑ b : Fin 4, jacobianMat4 Ψ x a b * Z x b) =
            ∑ b : Fin 4, (∑ a : Fin 4, (jacobianMat4 Ψ x)⁻¹ c a * jacobianMat4 Ψ x a b) * Z x b := by
          simp only [Fin.sum_univ_four]; ring
        rw [h1]; simp [hinv]
      rw [hrec]; simp [hmul0]
  have hΨ_cd_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ p := hΨ_cd.contDiffAt (hU_open.mem_nhds hp)
  let e := hΨ_cd_at.toOpenPartialHomeomorph Ψ hΨ_hd (by simp)
  have he_coe : (e : Vec4 → Vec4) = Ψ :=
    hΨ_cd_at.toOpenPartialHomeomorph_coe hΨ_hd (by simp)
  have hp_src : p ∈ e.source :=
    hΨ_cd_at.mem_toOpenPartialHomeomorph_source hΨ_hd (by simp)
  have h0_tgt : (0 : Vec4) ∈ e.target := by
    rw [← hΨ_p]
    exact hΨ_cd_at.image_mem_toOpenPartialHomeomorph_target hΨ_hd (by simp)
  let T_open : Set Vec4 := e.target ∩ e.symm ⁻¹' (e.source ∩ U_det)
  have hT_open : IsOpen T_open :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hU_det_open)
  have h0_Topen : (0 : Vec4) ∈ T_open := by
    refine ⟨h0_tgt, ?_⟩
    change e.symm 0 ∈ e.source ∩ U_det
    have hsym0 : e.symm 0 = p := by
      rw [← hΨ_p, ← he_coe]
      exact e.left_inv hp_src
    rw [hsym0]
    exact ⟨hp_src, hp_Udet⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hT_open 0 h0_Topen
  let V_p : Set Vec4 := e.source ∩ e ⁻¹' Metric.ball (0 : Vec4) r
  have hVp_open : IsOpen V_p :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hp_Vp : p ∈ V_p := by
    refine ⟨hp_src, ?_⟩
    change e p ∈ Metric.ball (0 : Vec4) r
    rw [he_coe, hΨ_p]
    exact Metric.mem_ball_self hr_pos
  have hVp_sub_Udet : V_p ⊆ U_det := by
    intro x ⟨hx_src, hx_ball⟩
    have hy_T : e x ∈ T_open := hr_sub hx_ball
    have hsym_x : e.symm (e x) = x := e.left_inv hx_src
    have hmem : e.symm (e x) ∈ e.source ∩ U_det := hy_T.2
    rw [hsym_x] at hmem
    exact hmem.2
  -- Build `(ell₁, ell₂, w₀, w₁)` in `ball 0 r` and push forward preconnectedness via `e.symm`
  let ell₁ : Vec4 →L[ℝ] ℝ :=
    (∑ μ : Fin 4, (covectorLower4 S.g (fun _ => e₁) p μ) • coordCLM4 μ).comp A
  let ell₂ : Vec4 →L[ℝ] ℝ :=
    (∑ μ : Fin 4, (covectorLower4 S.g (fun _ => e₂) p μ) • coordCLM4 μ).comp A
  have hell₁_apply : ∀ v : Vec4, ell₁ v = bilinForm4 (S.g p) e₁ (A v) := by
    intro v
    dsimp only [ell₁]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, coordCLM4_apply, smul_eq_mul]
    unfold covectorLower4 bilinForm4
    simp only [Fin.sum_univ_four]
    simp_rw [hgs_p 0 1, hgs_p 0 2, hgs_p 0 3, hgs_p 1 2, hgs_p 1 3, hgs_p 2 3]
    ring
  have hell₂_apply : ∀ v : Vec4, ell₂ v = bilinForm4 (S.g p) e₂ (A v) := by
    intro v
    dsimp only [ell₂]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, coordCLM4_apply, smul_eq_mul]
    unfold covectorLower4 bilinForm4
    simp only [Fin.sum_univ_four]
    simp_rw [hgs_p 0 1, hgs_p 0 2, hgs_p 0 3, hgs_p 1 2, hgs_p 1 3, hgs_p 2 3]
    ring
  let ε : ℝ := r / (2 * (‖e₁‖ + ‖e₂‖ + 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]; exact div_pos hr_pos (by linarith [norm_nonneg e₁, norm_nonneg e₂])
  let w₀ : Vec4 := ε • e₂
  let w₁ : Vec4 := ε • e₁
  have hw₀_ball : w₀ ∈ Metric.ball (0 : Vec4) r := by
    rw [mem_ball_zero_iff]
    dsimp [w₀, ε]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg e₁, norm_nonneg e₂])]
    nlinarith [hr_pos, norm_nonneg e₁, norm_nonneg e₂]
  have hw₁_ball : w₁ ∈ Metric.ball (0 : Vec4) r := by
    rw [mem_ball_zero_iff]
    dsimp [w₁, ε]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg e₁, norm_nonneg e₂])]
    nlinarith [hr_pos, norm_nonneg e₁, norm_nonneg e₂]
  have hball_prec := (isPreconnected_ball_diff_ker4 A hw₀_ball hw₁_ball
    (fun v hv => by rw [hell₁_apply, hv]; unfold bilinForm4; simp)
    (fun v hv => by rw [hell₂_apply, hv]; unfold bilinForm4; simp)
    (by
      rw [hell₁_apply]; dsimp [w₀]; rw [map_smul, bilinForm4_smul_right]
      exact mul_pos hε_pos he₁_pos)
    (by
      rw [hell₁_apply]; dsimp [w₁]; rw [map_smul, bilinForm4_smul_right]
      have hsk := hA_skew e₁ e₁
      rw [bilinForm4_symm (hgW.lorentzian p hp).symm (A e₁) e₁] at hsk
      have h0 : bilinForm4 (S.g p) e₁ (A e₁) = 0 := by linarith
      rw [h0, mul_zero])
    (by
      rw [hell₂_apply]; dsimp [w₁]; rw [map_smul, bilinForm4_smul_right]
      have hsk := hA_skew e₂ e₁
      change bilinForm4 (S.g p) e₁ e₁ + bilinForm4 (S.g p) e₂ (A e₁) = 0 at hsk
      have hneg : bilinForm4 (S.g p) e₂ (A e₁) = -quadForm4 (S.g p) e₁ := by
        unfold quadForm4; linarith
      rw [hneg]
      nlinarith [hε_pos, he₁_pos])).2
  have him_eq : e.symm '' {v ∈ Metric.ball (0 : Vec4) r | A v ≠ 0} =
      {x ∈ V_p | Z x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv_ball, hAv⟩, rfl⟩
      have hv_T : v ∈ T_open := hr_sub hv_ball
      have hx_src : e.symm v ∈ e.source := hv_T.2.1
      have hx_Udet : e.symm v ∈ U_det := hv_T.2.2
      have he_sym : e (e.symm v) = v := e.right_inv hv_T.1
      have hx_Vp : e.symm v ∈ V_p := by
        refine ⟨hx_src, ?_⟩
        show e (e.symm v) ∈ Metric.ball (0 : Vec4) r
        rwa [he_sym]
      refine ⟨hx_Vp, ?_⟩
      intro hZ0
      have hA0 := (hZ_iff_A (e.symm v) hx_Udet).mp hZ0
      rw [← he_coe, he_sym] at hA0
      exact hAv hA0
    · rintro ⟨hx_Vp, hZx⟩
      refine ⟨e x, ⟨hx_Vp.2, ?_⟩, e.left_inv hx_Vp.1⟩
      intro hA0
      rw [he_coe] at hA0
      exact hZx ((hZ_iff_A x (hVp_sub_Udet hx_Vp)).mpr hA0)
  have hVp_prec : IsPreconnected {x ∈ V_p | Z x ≠ 0} := by
    rw [← him_eq]
    refine hball_prec.image e.symm ?_
    exact e.continuousOn_symm.mono fun v hv => (hr_sub hv.1).1
  exact ⟨u₁, V_p, hu₁_ne, he₂_pos, he₂_orthT, hVp_open, hp_Vp,
    fun x hx => (hVp_sub_Udet hx).1, hVp_prec⟩

/-- Radu Lemma 3.1 (Part III: global positivity `0 < W[T, Z]` off `{Z = 0}` and axis exclusion
`{Z = 0} ∩ {g(T, T) > 0} = ∅`):
on any admissible extension `(W, Z, Φ)`, `(ℝ × W) \ {Z = 0}` is connected, `0 < W[T, Z]` holds
wherever `Z ≠ 0`, and `Z` never vanishes at any point of `ℝ × W` where `0 < g(T, T)`. -/
theorem admissible_ext_orbitArea_pos_and_axis_exclusion
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ) :
    (∀ x ∈ stationaryCylinder4 W, Z x ≠ 0 →
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g x) ∧
    (∀ x ∈ stationaryCylinder4 W,
      0 < killingNorm4 stationaryVec4 S.g x → Z x ≠ 0) := by
  let U : Set Vec4 := stationaryCylinder4 W
  let U_nz : Set Vec4 := {x ∈ U | Z x ≠ 0}
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hadm.W_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4 hadm.W_connected
  have hW_sub_Ω : W ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hU_sub_Ω : U ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub_Ω hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  have hZ_cont : ContinuousOn Z U :=
    continuousOn_pi.mpr fun μ => (hpflow.killing.smooth μ).continuousOn
  have hUnz_open : IsOpen U_nz :=
    hZ_cont.isOpen_inter_preimage hU_open isOpen_ne
  -- Local density of `U_nz` near any zero `p ∈ U \ U_nz` via `Z (p + t • u₁) / t → fderiv ℝ Z p u₁ ≠ 0`
  have hray_escape : ∀ p ∈ U, Z p = 0 → ∀ u₁ : Vec4, fderiv ℝ Z p u₁ ≠ 0 →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), p + t • u₁ ∈ U_nz := by
    intro p hp hZp0 u₁ hu₁_ne
    have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z U :=
      contDiffOn_pi.mpr fun μ => hpflow.killing.smooth μ
    have hZ_d : DifferentiableAt ℝ Z p :=
      ((hZ_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Fin 4, fderiv ℝ Z p u₁ σ₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hu₁_ne; ext σ; exact hall σ
    have hray_hd : HasDerivAt (fun t : ℝ => Z (p + t • u₁) σ₀) (fderiv ℝ Z p u₁ σ₀) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => p + t • u₁) u₁ 0 := by
        refine hasDerivAt_vec4_of_coords fun μ => ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u₁ μ)).const_add (p μ)
      have hat : HasFDerivAt (fun z => Z z σ₀) ((coordCLM4 σ₀).comp (fderiv ℝ Z p))
          (p + (0 : ℝ) • u₁) := by
        rw [zero_smul, add_zero]
        exact (coordCLM4 σ₀).hasFDerivAt.comp p hZ_d.hasFDerivAt
      have hcomp := hat.comp_hasDerivAt 0 hlin
      exact hcomp
    have hslope := hasDerivAt_iff_tendsto_slope.mp hray_hd
    have h0_val : Z (p + (0 : ℝ) • u₁) σ₀ = 0 := by rw [zero_smul, add_zero, hZp0]; rfl
    have hU_ev : ∀ᶠ t in nhds (0 : ℝ), p + t • u₁ ∈ U := by
      have hc : Continuous (fun t : ℝ => p + t • u₁) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0U : p + (0 : ℝ) • u₁ ∈ U := by simpa using hp
      exact hc.continuousAt.preimage_mem_nhds (hU_open.mem_nhds h0U)
    have hsl_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ),
        slope (fun s : ℝ => Z (p + s • u₁) σ₀) 0 t ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hσ₀)
    have hIoi_sub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht => ne_of_gt ht
    filter_upwards [nhdsWithin_le_nhds hU_ev, nhdsWithin_mono 0 hIoi_sub hsl_ne,
      self_mem_nhdsWithin] with t htU htsl ht_pos
    refine ⟨htU, ?_⟩
    intro hZt0
    apply htsl
    rw [slope_def_field, h0_val, hZt0]
    simp
  have hUnz_prec : IsPreconnected U_nz := by
    refine isPreconnected_punctured_of_local4 hU_conn.isPreconnected hUnz_open
      (fun x hx => hx.1) ?_ ?_
    · intro p ⟨hpU, hp_not⟩ O hO_open hpO
      have hZp0 : Z p = 0 := by
        by_contra hne; exact hp_not ⟨hpU, hne⟩
      obtain ⟨u₁, -, hu₁_ne, -, -, -, -, -, -⟩ :=
        admissible_ext_axis_point_local_structure S P hadm hpU hZp0
      have hO_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), p + t • u₁ ∈ O := by
        have hc : Continuous (fun t : ℝ => p + t • u₁) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0O : p + (0 : ℝ) • u₁ ∈ O := by simpa using hpO
        exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hO_open.mem_nhds h0O))
      have hboth := hO_ev.and (hray_escape p hpU hZp0 u₁ hu₁_ne)
      have hne_bot : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨t, htO, htUnz⟩ := hboth.exists
      exact ⟨p + t • u₁, htO, htUnz⟩
    · intro p ⟨hpU, hp_not⟩
      have hZp0 : Z p = 0 := by
        by_contra hne; exact hp_not ⟨hpU, hne⟩
      obtain ⟨_, V_p, -, -, -, hVp_open, hp_Vp, hVp_sub, hVp_prec⟩ :=
        admissible_ext_axis_point_local_structure S P hadm hpU hZp0
      have heq_V : V_p ∩ U_nz = {x ∈ V_p | Z x ≠ 0} := by
        ext x; exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hVp_sub hx.1, hx.2⟩⟩
      rw [← heq_V] at hVp_prec
      exact ⟨V_p, hVp_open, hp_Vp, hVp_sub, hVp_prec⟩
  -- Positivity `0 < W[T, Z]` on `U_nz`
  have hW_cont : ContinuousOn (orbitAreaInvariant4 stationaryVec4 Z S.g) U := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    have hg_c : ∀ a b : Fin 4, ContinuousOn (fun x => S.g x a b) U :=
      fun a b => ((hgΩ.smooth a b).mono hU_sub_Ω).continuousOn
    have hZ_c : ∀ a : Fin 4, ContinuousOn (fun x => Z x a) U :=
      fun a => (hpflow.killing.smooth a).continuousOn
    have hT_c : ∀ a : Fin 4, ContinuousOn (fun x => stationaryVec4 x a) U :=
      fun _ => continuousOn_const
    refine ((continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ =>
        ((hT_c μ).mul (hg_c μ ν)).mul (hZ_c ν)).pow 2).sub
      ((continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ =>
        ((hT_c μ).mul (hg_c μ ν)).mul (hT_c ν)).mul
       (continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ =>
        ((hZ_c μ).mul (hg_c μ ν)).mul (hZ_c ν)))
  have hW_pos_on_Unz : ∀ x ∈ U_nz, 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x := by
    intro x hx
    obtain ⟨x_pos, hx_pos_C, hZcol_ne, hWcol_pos⟩ := P.exists_orbit_area_pos_in_C_plus
    have hx_pos_U : x_pos ∈ U := hadm.C_plus_sub_W hx_pos_C
    have hZx_pos_eq : Z x_pos = S.Z_col x_pos := hadm.agrees_on_C_plus x_pos hx_pos_C
    have hx_pos_Unz : x_pos ∈ U_nz := ⟨hx_pos_U, by rwa [hZx_pos_eq]⟩
    have hW_xpos : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x_pos := by
      unfold orbitAreaInvariant4 killingNorm4 at hWcol_pos ⊢
      rwa [hZx_pos_eq]
    by_contra hnot_pos
    have hle0 : orbitAreaInvariant4 stationaryVec4 Z S.g x ≤ 0 := not_lt.mp hnot_pos
    have hlt0 : orbitAreaInvariant4 stationaryVec4 Z S.g x < 0 :=
      lt_of_le_of_ne hle0 (admissible_ext_orbitArea_ne_zero_of_ne_zero S P hadm hx.1 hx.2)
    have hprec_im : IsPreconnected ((orbitAreaInvariant4 stationaryVec4 Z S.g) '' U_nz) :=
      hUnz_prec.image _ (hW_cont.mono fun y hy => hy.1)
    have h0_im : (0 : ℝ) ∈ (orbitAreaInvariant4 stationaryVec4 Z S.g) '' U_nz :=
      (isPreconnected_iff_ordConnected.mp hprec_im).out
        ⟨x, hx, rfl⟩ ⟨x_pos, hx_pos_Unz, rfl⟩ ⟨le_of_lt hlt0, le_of_lt hW_xpos⟩
    rcases h0_im with ⟨y, hy, hy0⟩
    exact admissible_ext_orbitArea_ne_zero_of_ne_zero S P hadm hy.1 hy.2 hy0
  refine ⟨fun x hx hZx => hW_pos_on_Unz x ⟨hx, hZx⟩, ?_⟩
  -- Axis exclusion `{Z = 0} ∩ {g(T, T) > 0} = ∅`
  intro p hp hTT_pos hZp0
  obtain ⟨u₁, -, hu₁_ne, he₂_pos, he₂_orthT, -, -, -, -⟩ :=
    admissible_ext_axis_point_local_structure S P hadm hp hZp0
  let e₂ : Vec4 := fderiv ℝ Z p u₁
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z U :=
    contDiffOn_pi.mpr fun μ => hpflow.killing.smooth μ
  have hZ_d : DifferentiableAt ℝ Z p :=
    ((hZ_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
  have hslope_Z : ∀ μ : Fin 4,
      Tendsto (fun t : ℝ => t⁻¹ * Z (p + t • u₁) μ)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (e₂ μ)) := by
    intro μ
    have hlin : HasDerivAt (fun t : ℝ => p + t • u₁) u₁ 0 := by
      refine hasDerivAt_vec4_of_coords fun ν => ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u₁ ν)).const_add (p ν)
    have hat : HasFDerivAt (fun z => Z z μ) ((coordCLM4 μ).comp (fderiv ℝ Z p))
        (p + (0 : ℝ) • u₁) := by
      rw [zero_smul, add_zero]
      exact (coordCLM4 μ).hasFDerivAt.comp p hZ_d.hasFDerivAt
    have hray_hd : HasDerivAt (fun t : ℝ => Z (p + t • u₁) μ) (e₂ μ) 0 := by
      have hcomp := hat.comp_hasDerivAt 0 hlin
      exact hcomp
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hray_hd).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) => (ne_of_gt ht : t ∈ ({0}ᶜ : Set ℝ))))
    have h0_val : Z (p + (0 : ℝ) • u₁) μ = 0 := by rw [zero_smul, add_zero, hZp0]; rfl
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope_def_field, h0_val]
    simp [div_eq_inv_mul]
  have hg_tend : ∀ a b : Fin 4,
      Tendsto (fun t : ℝ => S.g (p + t • u₁) a b)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (S.g p a b)) := by
    intro a b
    have hc : Continuous (fun t : ℝ => p + t • u₁) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hg_at : ContinuousAt (fun z => S.g z a b) (p + (0 : ℝ) • u₁) := by
      rw [zero_smul, add_zero]
      exact ((hgΩ.smooth a b).contDiffAt
        (hgΩ.open_domain.mem_nhds (hU_sub_Ω hp))).continuousAt
    have hcomp := (ContinuousAt.comp (g := fun z => S.g z a b)
      (f := fun t : ℝ => p + t • u₁) hg_at hc.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    dsimp only [Function.comp] at hcomp
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  let Q_quot : ℝ → ℝ := fun t => (t ^ 2)⁻¹ * orbitAreaInvariant4 stationaryVec4 Z S.g (p + t • u₁)
  let L_lim : ℝ := -killingNorm4 stationaryVec4 S.g p * quadForm4 (S.g p) e₂
  have hL_neg : L_lim < 0 := by
    dsimp [L_lim]
    nlinarith [hTT_pos, he₂_pos]
  have hQ_tend : Tendsto Q_quot (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds L_lim) := by
    have hrew : Q_quot =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)]
        fun t =>
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            stationaryVec4 p μ * S.g (p + t • u₁) μ ν * (t⁻¹ * Z (p + t • u₁) ν)) ^ 2 -
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            stationaryVec4 p μ * S.g (p + t • u₁) μ ν * stationaryVec4 p ν) *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (t⁻¹ * Z (p + t • u₁) μ) * S.g (p + t • u₁) μ ν * (t⁻¹ * Z (p + t • u₁) ν)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      dsimp only [Q_quot]
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      have hT_const : ∀ y : Vec4, stationaryVec4 y = stationaryVec4 p := fun _ => rfl
      simp_rw [hT_const (p + t • u₁)]
      simp only [Fin.sum_univ_four]
      field_simp [ht_ne]
    have ht1 : Tendsto
        (fun t : ℝ => (∑ μ : Fin 4, ∑ ν : Fin 4,
            stationaryVec4 p μ * S.g (p + t • u₁) μ ν * (t⁻¹ * Z (p + t • u₁) ν)) ^ 2 -
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            stationaryVec4 p μ * S.g (p + t • u₁) μ ν * stationaryVec4 p ν) *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (t⁻¹ * Z (p + t • u₁) μ) * S.g (p + t • u₁) μ ν * (t⁻¹ * Z (p + t • u₁) ν)))
        (nhdsWithin (0 : ℝ) (Ioi 0))
        (nhds ((bilinForm4 (S.g p) (stationaryVec4 p) e₂) ^ 2 -
          killingNorm4 stationaryVec4 S.g p * quadForm4 (S.g p) e₂)) := by
      unfold killingNorm4 quadForm4 bilinForm4
      refine ((tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
          (tendsto_const_nhds.mul (hg_tend μ ν)).mul (hslope_Z ν)).pow 2).sub
        ((tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
          (tendsto_const_nhds.mul (hg_tend μ ν)).mul tendsto_const_nhds).mul
         (tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
          ((hslope_Z μ).mul (hg_tend μ ν)).mul (hslope_Z ν)))
    have hlim_eq : (bilinForm4 (S.g p) (stationaryVec4 p) e₂) ^ 2 -
        killingNorm4 stationaryVec4 S.g p * quadForm4 (S.g p) e₂ = L_lim := by
      dsimp [L_lim]; rw [he₂_orthT]; ring
    rw [hlim_eq] at ht1
    exact ht1.congr' hrew.symm
  have hQ_neg_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), Q_quot t < 0 :=
    hQ_tend.eventually (isOpen_Iio.mem_nhds hL_neg)
  have hQ_pos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < Q_quot t := by
    filter_upwards [hray_escape p hp hZp0 u₁ hu₁_ne, self_mem_nhdsWithin] with t htUnz (ht_pos : 0 < t)
    dsimp [Q_quot]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos ht_pos)) (hW_pos_on_Unz _ htUnz)
  have hne_bot : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht_neg, ht_pos_Q⟩ := (hQ_neg_ev.and hQ_pos_ev).exists
  linarith

/-! ### 4. Quotient covariant derivatives `(3.34)` and `(3.27)` on `W ∩ Q_+` -/

/-- Inverse quadratic form `h⁻¹(ξ, ξ) = ∑_{i,j} (M⁻¹)_{ij} ξ_i ξ_j` of a `3 × 3` matrix `M`. -/
def invQuadForm3 (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, M⁻¹ i j * ξ i * ξ j

/-- 3D gradient vector field `(∇^h f)^i(q) = ∑_j (h(q)⁻¹)_{ij} ∂_j f(q)`. -/
def gradVec3 (h : Sym2Field3) (f : Vec3 → ℝ) (q : Vec3) : Vec3 :=
  fun i => ∑ j : Fin 3, (h q)⁻¹ i j * pderiv3 j f q

/-- 3D lowered covector `(X♭_h)_i(q) = ∑_j h_{ij}(q) X^j(q)`. -/
def covectorLower3 (h : Sym2Field3) (X : VecField3) (q : Vec3) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, h q i j * X q j

/-- 3D covariant derivative `(D^h_j X♭_h)_k(q) = ∂_j (X♭_h)_k(q) - ∑_s Γ^s_{jk}(h)(q) (X♭_h)_s(q)`. -/
def covDerivCovec3 (h : Sym2Field3) (X : VecField3) (q : Vec3) (j k : Fin 3) : ℝ :=
  pderiv3 j (fun y => covectorLower3 h X y k) q -
  ∑ s : Fin 3, christoffel3 h q s j k * covectorLower3 h X q s

lemma pderiv3_eq_of_eventuallyEq {f₁ f₂ : Vec3 → ℝ} {q : Vec3}
    (h : f₁ =ᶠ[nhds q] f₂) (i : Fin 3) :
    pderiv3 i f₁ q = pderiv3 i f₂ q := by
  unfold pderiv3; rw [h.fderiv_eq]

lemma pderiv3_const (i : Fin 3) (c : ℝ) (q : Vec3) :
    pderiv3 i (fun _ => c) q = 0 := by
  unfold pderiv3; rw [(hasFDerivAt_const c q).fderiv]; simp

lemma pderiv3_add {f₁ f₂ : Vec3 → ℝ} {q : Vec3}
    (hd1 : DifferentiableAt ℝ f₁ q) (hd2 : DifferentiableAt ℝ f₂ q) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y + f₂ y) q = pderiv3 i f₁ q + pderiv3 i f₂ q := by
  unfold pderiv3; rw [fderiv_fun_add hd1 hd2]; simp

lemma pderiv3_sub {f₁ f₂ : Vec3 → ℝ} {q : Vec3}
    (hd1 : DifferentiableAt ℝ f₁ q) (hd2 : DifferentiableAt ℝ f₂ q) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y - f₂ y) q = pderiv3 i f₁ q - pderiv3 i f₂ q := by
  unfold pderiv3; rw [fderiv_fun_sub hd1 hd2]; simp

lemma pderiv3_mul {f₁ f₂ : Vec3 → ℝ} {q : Vec3}
    (hd1 : DifferentiableAt ℝ f₁ q) (hd2 : DifferentiableAt ℝ f₂ q) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y * f₂ y) q =
      pderiv3 i f₁ q * f₂ q + f₁ q * pderiv3 i f₂ q := by
  unfold pderiv3; rw [fderiv_fun_mul hd1 hd2]; simp; ring

lemma pderiv3_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {q : Vec3}
    (hdf : ∀ a ∈ s, DifferentiableAt ℝ (f a) q) (i : Fin 3) :
    pderiv3 i (fun y => ∑ a ∈ s, f a y) q = ∑ a ∈ s, pderiv3 i (f a) q := by
  unfold pderiv3
  have hs : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) q) q :=
    HasFDerivAt.fun_sum fun a ha => (hdf a ha).hasFDerivAt
  rw [hs.fderiv]; simp

set_option maxHeartbeats 1600000 in
/-- Radu Lemma 3.1 / Proposition 3.4 Geroch quotient covariant derivative identities `(3.34)` and
`(3.27)` on `W_+ = W ∩ S.openErgoregion3` (proved completely coordinate-freely without Frobenius
charts):
for `h = quotientMetric3 S`, `Z₃(q) = spatialProj4 (Z (0, q))`, and
`ρ(q) = √(W[T, Z](0, q)) = √(-h_q(Z₃, Z₃))`:
1. `ρ` is `C^∞` and strictly positive on `W_+`, with `h(Z₃, Z₃) = -ρ²` and `Z₃(ρ) = 0`;
2. `(3.34)`: `∇^h_u Z₃ = (u(ρ) / ρ) • Z₃ - (h(u, Z₃) / ρ) • ∇^h ρ`;
3. `(3.27)`: `∇^h_{Z₃} Z₃ = ρ • ∇^h ρ`, `∇^h_{Z₃} (∇^h ρ) = (|dρ|_h² / ρ) • Z₃`, and
   `∇^h_{Z₃} (∇^h_{Z₃} Z₃) = |dρ|_h² • Z₃`. -/
theorem admissible_ext_quotient_covDeriv3
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hadm : IsAdmissibleErgoregionKillingExt4 S P W Z Φ) :
    let h := quotientMetric3 S
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    let W_plus : Set Vec3 := W ∩ S.openErgoregion3
    ContDiffOn ℝ (⊤ : ℕ∞) ρ W_plus ∧
    (∀ q ∈ W_plus,
      0 < ρ q ∧
      quadForm3 (h q) (Z₃ q) = -(ρ q) ^ 2 ∧
      dirDeriv3 ρ q (Z₃ q) = 0) ∧
    (∀ q ∈ W_plus, ∀ u : Vec3,
      covDerivAlongVec3 h u Z₃ q =
        (dirDeriv3 ρ q u / ρ q) • Z₃ q -
        (bilinForm3 (h q) u (Z₃ q) / ρ q) • gradVec3 h ρ q) ∧
    (∀ q ∈ W_plus,
      covDerivVec3 h Z₃ Z₃ q = ρ q • gradVec3 h ρ q ∧
      covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q =
        (invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) • Z₃ q ∧
      covDerivVec3 h Z₃ (covDerivVec3 h Z₃ Z₃) q =
        invQuadForm3 (h q) (fun k => pderiv3 k ρ q) • Z₃ q) := by
  intro h Z₃ ρ W_plus
  have hW_plus_open : IsOpen W_plus := hadm.W_open.inter S.isOpen_openErgoregion3
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hadm.W_open
  have hW_sub_Ω : W ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hUW_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub_Ω hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W) :=
    { open_domain := hUW_open
      smooth := fun a b => (hgΩ.smooth a b).mono hUW_sub_Ω
      lorentzian := fun z hz => hgΩ.lorentzian z (hUW_sub_Ω hz) }
  have hpflow := hadm.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨hcirc, -, -⟩ := admissible_ext_circularity_and_spacelike S P hadm
  obtain ⟨hW_pos, haxis_excl⟩ := admissible_ext_orbitArea_pos_and_axis_exclusion S P hadm
  have hZ₃_kill : IsKillingField3 Z₃ h W :=
    isKillingField3_spatialProj_of_commuting_killing4 S hadm.W_open
      (hadm.W_sub_Q.trans S.Q_sub_Ω₃) hpflow.killing hpflow.commutes_stationary
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm : ∀ q ∈ S.Ω₃, (h q).IsSymm := by
    intro q hq
    ext i j
    simp only [Matrix.transpose_apply, h, quotientMetric3, Matrix.of_apply]
    have hsym := (hgΩ.lorentzian (spacetimePoint4 0 q) hq).symm
    have h1 : S.g (spacetimePoint4 0 q) j.succ i.succ = S.g (spacetimePoint4 0 q) i.succ j.succ := by
      have := congr_fun (congr_fun hsym i.succ) j.succ
      simpa [Matrix.transpose_apply] using this
    rw [h1]; ring
  have hh_det_neg : ∀ q ∈ W_plus, (h q).det < 0 :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq.2).det_neg
  have hW3_pos : ∀ q ∈ W_plus,
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q) := by
    intro q ⟨hqW, _, hTT_pos⟩
    have hxW : spacetimePoint4 0 q ∈ stationaryCylinder4 W := hqW
    exact hW_pos _ hxW (haxis_excl _ hxW hTT_pos)
  have hW3_eq_neg_quad : ∀ q ∈ W_plus,
      orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q) = -quadForm3 (h q) (Z₃ q) := by
    intro q hq
    rw [quadForm3_quotientMetric3_eq_neg_orbitArea S Z (hW_sub_Ω hq.1)]
    ring
  have hW3_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) W_plus := by
    have hquad_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => -quadForm3 (h q) (Z₃ q)) W_plus := by
      unfold quadForm3 bilinForm3
      exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((hZ₃_kill.smooth i).mono inter_subset_left).mul
          ((hh_cd i j).mono (inter_subset_left.trans hW_sub_Ω))).mul
          ((hZ₃_kill.smooth j).mono inter_subset_left)).neg
    exact hquad_cd.congr fun q hq => hW3_eq_neg_quad q hq
  have hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ W_plus := by
    intro q hq
    have hpos_ne : orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q) ≠ 0 :=
      ne_of_gt (hW3_pos q hq)
    exact ((Real.contDiffAt_sqrt hpos_ne).comp q
      (hW3_cd.contDiffAt (hW_plus_open.mem_nhds hq))).contDiffWithinAt
  have hρ_pos : ∀ q ∈ W_plus, 0 < ρ q :=
    fun q hq => Real.sqrt_pos.mpr (hW3_pos q hq)
  have hρ_sq : ∀ q ∈ W_plus, quadForm3 (h q) (Z₃ q) = -(ρ q) ^ 2 := by
    intro q hq
    dsimp only [ρ]
    rw [Real.sq_sqrt (le_of_lt (hW3_pos q hq)), hW3_eq_neg_quad q hq, neg_neg]
  -- 3D metric compatibility & Killing covector properties on `W_plus`
  have hchris3_symm : ∀ q ∈ W_plus, ∀ s i j : Fin 3,
      christoffel3 h q s j i = christoffel3 h q s i j := by
    intro q hq s i j
    unfold christoffel3
    refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ => ?_)
    have hev : (fun y => h y j i) =ᶠ[nhds q] fun y => h y i j := by
      filter_upwards [S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1)] with y hy
      have := congr_fun (congr_fun (hh_symm y hy) i) j
      simpa [Matrix.transpose_apply] using this
    have hp_symm : pderiv3 m (fun y => h y j i) q = pderiv3 m (fun y => h y i j) q :=
      pderiv3_eq_of_eventuallyEq hev m
    rw [hp_symm]; ring
  have hchris3_low : ∀ q ∈ W_plus, ∀ u i j : Fin 3,
      (∑ s : Fin 3, h q u s * christoffel3 h q s i j) =
        (1 / 2 : ℝ) * (pderiv3 i (fun y => h y j u) q +
                       pderiv3 j (fun y => h y i u) q -
                       pderiv3 u (fun y => h y i j) q) := by
    intro q hq u i j
    have hu : IsUnit (h q).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh_det_neg q hq))
    have hHinv : ∀ m : Fin 3, (∑ s : Fin 3, h q u s * (h q)⁻¹ s m) = if u = m then 1 else 0 := by
      intro m
      have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) hu) u) m
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    unfold christoffel3
    have h1 :
        (∑ s : Fin 3, h q u s * ((1 / 2 : ℝ) * ∑ m : Fin 3, (h q)⁻¹ s m *
          (pderiv3 i (fun y => h y j m) q + pderiv3 j (fun y => h y i m) q -
           pderiv3 m (fun y => h y i j) q))) =
        (1 / 2 : ℝ) * ∑ m : Fin 3, (∑ s : Fin 3, h q u s * (h q)⁻¹ s m) *
          (pderiv3 i (fun y => h y j m) q + pderiv3 j (fun y => h y i m) q -
           pderiv3 m (fun y => h y i j) q) := by
      simp only [Fin.sum_univ_three]; ring
    rw [h1]; simp [hHinv]
  have hpderiv3_h : ∀ q ∈ W_plus, ∀ u a b : Fin 3,
      pderiv3 u (fun y => h y a b) q =
        ∑ s : Fin 3, (christoffel3 h q s u a * h q s b + christoffel3 h q s u b * h q a s) := by
    intro q hq u a b
    have hhs : ∀ m n : Fin 3, h q m n = h q n m := fun m n => by
      have := congr_fun (congr_fun (hh_symm q (hW_sub_Ω hq.1)) n) m
      simpa [Matrix.transpose_apply] using this
    have hp_sym : ∀ r m n : Fin 3,
        pderiv3 r (fun y => h y m n) q = pderiv3 r (fun y => h y n m) q := by
      intro r m n
      have hev : (fun y => h y m n) =ᶠ[nhds q] fun y => h y n m := by
        filter_upwards [S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1)] with y hy
        have := congr_fun (congr_fun (hh_symm y hy) n) m
        simpa [Matrix.transpose_apply] using this
      exact pderiv3_eq_of_eventuallyEq hev r
    have hrw1 : (∑ s : Fin 3, (christoffel3 h q s u a * h q s b + christoffel3 h q s u b * h q a s)) =
        (∑ s : Fin 3, h q b s * christoffel3 h q s u a) +
        (∑ s : Fin 3, h q a s * christoffel3 h q s u b) := by
      simp only [Fin.sum_univ_three]
      simp_rw [hhs 0 b, hhs 1 b, hhs 2 b]
      ring
    rw [hrw1, hchris3_low q hq b u a, hchris3_low q hq a u b, hp_sym u b a]
    ring

  have hK3_killing : ∀ q ∈ W_plus, ∀ j k : Fin 3,
      covDerivCovec3 h Z₃ q k j = -covDerivCovec3 h Z₃ q j k ∧
      covDerivCovec3 h Z₃ q j k =
        (1 / 2 : ℝ) * (pderiv3 j (fun y => covectorLower3 h Z₃ y k) q -
                       pderiv3 k (fun y => covectorLower3 h Z₃ y j) q) := by
    intro q hq j k
    have hh_d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => h y a b) q := fun a b =>
      (((hh_cd a b).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y a) q := fun a =>
      (((hZ₃_kill.smooth a).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hhs : ∀ a b : Fin 3, h q a b = h q b a := fun a b => by
      have := congr_fun (congr_fun (hh_symm q (hW_sub_Ω hq.1)) b) a
      simpa [Matrix.transpose_apply] using this
    have hd_low : ∀ a b : Fin 3,
        pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
          ∑ m : Fin 3, (pderiv3 a (fun y => h y b m) q * Z₃ q m +
            h q b m * pderiv3 a (fun y => Z₃ y m) q) := by
      intro a b
      dsimp only [covectorLower3]
      rw [pderiv3_sum univ (f := fun m y => h y b m * Z₃ y m)
        (fun m _ => (hh_d b m).fun_mul (hZ₃_d m)) a]
      exact Finset.sum_congr rfl fun m _ => pderiv3_mul (hh_d b m) (hZ₃_d m) a
    have hchris_Z₃ : ∀ a b : Fin 3,
        (∑ s : Fin 3, christoffel3 h q s a b * covectorLower3 h Z₃ q s) =
          (1 / 2 : ℝ) * ∑ m : Fin 3,
            (pderiv3 a (fun y => h y b m) q +
             pderiv3 b (fun y => h y a m) q -
             pderiv3 m (fun y => h y a b) q) * Z₃ q m := by
      intro a b
      unfold covectorLower3
      have h1 : (∑ s : Fin 3, christoffel3 h q s a b * ∑ m : Fin 3, h q s m * Z₃ q m) =
          ∑ m : Fin 3, (∑ s : Fin 3, h q m s * christoffel3 h q s a b) * Z₃ q m := by
        simp only [Fin.sum_univ_three]
        simp_rw [hhs 0 1, hhs 0 2, hhs 1 2]
        ring
      rw [h1]
      simp_rw [hchris3_low q hq _ a b]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hlie := hZ₃_kill.killing q hq.1 j k
    dsimp -zeta only [lieDerivMetric3] at hlie
    have hadd0 : covDerivCovec3 h Z₃ q j k + covDerivCovec3 h Z₃ q k j = 0 := by
      dsimp -zeta only [covDerivCovec3]
      rw [hd_low j k, hd_low k j, hchris_Z₃ j k, hchris_Z₃ k j]
      have hp_sym : ∀ r a b : Fin 3,
          pderiv3 r (fun y => h y a b) q = pderiv3 r (fun y => h y b a) q := by
        intro r a b
        exact pderiv3_eq_of_eventuallyEq (by
          filter_upwards [S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1)] with y hy
          have := congr_fun (congr_fun (hh_symm y hy) b) a
          simpa [Matrix.transpose_apply] using this) r
      have hc_swap :
          (∑ m : Fin 3, (pderiv3 k (fun y => h y j m) q +
            pderiv3 j (fun y => h y k m) q - pderiv3 m (fun y => h y k j) q) * Z₃ q m) =
          ∑ m : Fin 3, (pderiv3 k (fun y => h y j m) q +
            pderiv3 j (fun y => h y k m) q - pderiv3 m (fun y => h y j k) q) * Z₃ q m :=
        Finset.sum_congr rfl fun m _ => by rw [hp_sym m k j]
      have hd_swap :
          (∑ m : Fin 3, (pderiv3 j (fun y => h y k m) q * Z₃ q m +
            h q k m * pderiv3 j (fun y => Z₃ y m) q)) =
          ∑ m : Fin 3, (pderiv3 j (fun y => h y k m) q * Z₃ q m +
            h q m k * pderiv3 j (fun y => Z₃ y m) q) :=
        Finset.sum_congr rfl fun m _ => by rw [hhs k m]
      rw [hc_swap, hd_swap]
      simp only [Fin.sum_univ_three] at hlie ⊢
      linear_combination hlie
    have hsub_eq : covDerivCovec3 h Z₃ q j k - covDerivCovec3 h Z₃ q k j =
        pderiv3 j (fun y => covectorLower3 h Z₃ y k) q -
        pderiv3 k (fun y => covectorLower3 h Z₃ y j) q := by
      dsimp -zeta only [covDerivCovec3]
      have hsum_eq :
          (∑ s : Fin 3, christoffel3 h q s k j * covectorLower3 h Z₃ q s) =
            ∑ s : Fin 3, christoffel3 h q s j k * covectorLower3 h Z₃ q s :=
        Finset.sum_congr rfl fun s _ => by rw [hchris3_symm q hq s k j]
      rw [hsum_eq]; ring
    exact ⟨by linarith, by linarith⟩
  -- `Z₃(ρ) = 0` and `∑_i Z₃^i K_{ij} = ρ ∂_j ρ`
  have hZ₃_dir_ρ : ∀ q ∈ W_plus, dirDeriv3 ρ q (Z₃ q) = 0 := by
    intro q hq
    have hh_d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => h y a b) q := fun a b =>
      (((hh_cd a b).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y a) q := fun a =>
      (((hZ₃_kill.smooth a).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hρ_d : DifferentiableAt ℝ ρ q :=
      ((hρ_cd.contDiffAt (hW_plus_open.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
    have hpd_quad : ∀ m : Fin 3,
        pderiv3 m (fun y => quadForm3 (h y) (Z₃ y)) q = -2 * ρ q * pderiv3 m ρ q := by
      intro m
      have hev : (fun y => quadForm3 (h y) (Z₃ y)) =ᶠ[nhds q] fun y => -(ρ y * ρ y) := by
        filter_upwards [hW_plus_open.mem_nhds hq] with y hy
        rw [hρ_sq y hy]; ring
      have hp1 : pderiv3 m (fun y => quadForm3 (h y) (Z₃ y)) q =
          pderiv3 m (fun y => 0 - ρ y * ρ y) q := by
        have hev' : (fun y => quadForm3 (h y) (Z₃ y)) =ᶠ[nhds q] fun y => 0 - ρ y * ρ y :=
          hev.trans (Filter.Eventually.of_forall fun y => by ring)
        unfold pderiv3; rw [hev'.fderiv_eq]
      rw [hp1, pderiv3_sub (differentiableAt_const 0) (hρ_d.fun_mul hρ_d) m,
          pderiv3_mul hρ_d hρ_d m]
      have hp0 : pderiv3 m (fun _ : Vec3 => (0 : ℝ)) q = 0 := by
        unfold pderiv3; rw [(hasFDerivAt_const (0 : ℝ) q).fderiv]; simp
      rw [hp0]; ring
    have hZ_quad0 : (∑ m : Fin 3, Z₃ q m * pderiv3 m (fun y => quadForm3 (h y) (Z₃ y)) q) = 0 := by
      have hpd_exp : ∀ m : Fin 3,
          pderiv3 m (fun y => quadForm3 (h y) (Z₃ y)) q =
            ∑ i : Fin 3, ∑ j : Fin 3,
              (pderiv3 m (fun y => Z₃ y i) q * h q i j * Z₃ q j +
               Z₃ q i * pderiv3 m (fun y => h y i j) q * Z₃ q j +
               Z₃ q i * h q i j * pderiv3 m (fun y => Z₃ y j) q) := by
        intro m
        dsimp only [quadForm3, bilinForm3]
        rw [pderiv3_sum univ (f := fun i y => ∑ j : Fin 3, Z₃ y i * h y i j * Z₃ y j)
          (fun i _ => DifferentiableAt.fun_sum fun j _ =>
            ((hZ₃_d i).fun_mul (hh_d i j)).fun_mul (hZ₃_d j)) m]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv3_sum univ (f := fun j y => Z₃ y i * h y i j * Z₃ y j)
          (fun j _ => ((hZ₃_d i).fun_mul (hh_d i j)).fun_mul (hZ₃_d j)) m]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv3_mul ((hZ₃_d i).fun_mul (hh_d i j)) (hZ₃_d j) m,
            pderiv3_mul (hZ₃_d i) (hh_d i j) m]
        ring
      simp_rw [hpd_exp]
      have halg :
          (∑ m : Fin 3, Z₃ q m * ∑ i : Fin 3, ∑ j : Fin 3,
            (pderiv3 m (fun y => Z₃ y i) q * h q i j * Z₃ q j +
             Z₃ q i * pderiv3 m (fun y => h y i j) q * Z₃ q j +
             Z₃ q i * h q i j * pderiv3 m (fun y => Z₃ y j) q)) =
          ∑ i : Fin 3, ∑ j : Fin 3, Z₃ q i * lieDerivMetric3 Z₃ h q i j * Z₃ q j := by
        unfold lieDerivMetric3
        simp only [Fin.sum_univ_three]; ring
      rw [halg]
      simp [hZ₃_kill.killing q hq.1]
    simp_rw [hpd_quad] at hZ_quad0
    unfold dirDeriv3
    have hρ_ne : ρ q ≠ 0 := ne_of_gt (hρ_pos q hq)
    have hfac : (∑ m : Fin 3, Z₃ q m * (-2 * ρ q * pderiv3 m ρ q)) =
        (-2 * ρ q) * (∑ m : Fin 3, Z₃ q m * pderiv3 m ρ q) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hfac] at hZ_quad0
    rcases mul_eq_zero.mp hZ_quad0 with h2ρ | hdir
    · exfalso; apply hρ_ne; linarith
    · exact hdir
  have hZ₃_K3_contract : ∀ q ∈ W_plus, ∀ j : Fin 3,
      (∑ i : Fin 3, Z₃ q i * covDerivCovec3 h Z₃ q i j) = ρ q * pderiv3 j ρ q := by
    intro q hq j
    have hh_d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => h y a b) q := fun a b =>
      (((hh_cd a b).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y a) q := fun a =>
      (((hZ₃_kill.smooth a).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hρ_d : DifferentiableAt ℝ ρ q :=
      ((hρ_cd.contDiffAt (hW_plus_open.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
    have hhs : ∀ a b : Fin 3, h q a b = h q b a := fun a b => by
      have := congr_fun (congr_fun (hh_symm q (hW_sub_Ω hq.1)) b) a
      simpa [Matrix.transpose_apply] using this
    have hpd_quad : pderiv3 j (fun y => quadForm3 (h y) (Z₃ y)) q = -2 * ρ q * pderiv3 j ρ q := by
      have hev : (fun y => quadForm3 (h y) (Z₃ y)) =ᶠ[nhds q] fun y => 0 - ρ y * ρ y := by
        filter_upwards [hW_plus_open.mem_nhds hq] with y hy
        rw [hρ_sq y hy]; ring
      have hp1 : pderiv3 j (fun y => quadForm3 (h y) (Z₃ y)) q =
          pderiv3 j (fun y => 0 - ρ y * ρ y) q := by unfold pderiv3; rw [hev.fderiv_eq]
      rw [hp1, pderiv3_sub (differentiableAt_const 0) (hρ_d.fun_mul hρ_d) j,
          pderiv3_mul hρ_d hρ_d j]
      have hp0 : pderiv3 j (fun _ : Vec3 => (0 : ℝ)) q = 0 := by
        unfold pderiv3; rw [(hasFDerivAt_const (0 : ℝ) q).fderiv]; simp
      rw [hp0]; ring
    have hpd_quad_exp :
        pderiv3 j (fun y => quadForm3 (h y) (Z₃ y)) q =
          ∑ m : Fin 3, ∑ n : Fin 3,
            (pderiv3 j (fun y => Z₃ y m) q * h q m n * Z₃ q n +
             Z₃ q m * pderiv3 j (fun y => h y m n) q * Z₃ q n +
             Z₃ q m * h q m n * pderiv3 j (fun y => Z₃ y n) q) := by
      dsimp only [quadForm3, bilinForm3]
      rw [pderiv3_sum univ (f := fun m y => ∑ n : Fin 3, Z₃ y m * h y m n * Z₃ y n)
        (fun m _ => DifferentiableAt.fun_sum fun n _ =>
          ((hZ₃_d m).fun_mul (hh_d m n)).fun_mul (hZ₃_d n)) j]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pderiv3_sum univ (f := fun n y => Z₃ y m * h y m n * Z₃ y n)
        (fun n _ => ((hZ₃_d m).fun_mul (hh_d m n)).fun_mul (hZ₃_d n)) j]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [pderiv3_mul ((hZ₃_d m).fun_mul (hh_d m n)) (hZ₃_d n) j,
          pderiv3_mul (hZ₃_d m) (hh_d m n) j]
      ring
    have hd_low : ∀ a b : Fin 3,
        pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
          ∑ m : Fin 3, (pderiv3 a (fun y => h y b m) q * Z₃ q m +
            h q b m * pderiv3 a (fun y => Z₃ y m) q) := by
      intro a b
      dsimp only [covectorLower3]
      rw [pderiv3_sum univ (f := fun m y => h y b m * Z₃ y m)
        (fun m _ => (hh_d b m).fun_mul (hZ₃_d m)) a]
      exact Finset.sum_congr rfl fun m _ => pderiv3_mul (hh_d b m) (hZ₃_d m) a
    have h1 : ∀ i : Fin 3, covDerivCovec3 h Z₃ q i j =
        (1 / 2 : ℝ) * (pderiv3 i (fun y => covectorLower3 h Z₃ y j) q -
                       pderiv3 j (fun y => covectorLower3 h Z₃ y i) q) :=
      fun i => (hK3_killing q hq i j).2
    simp_rw [h1, hd_low]
    have hlie : ∀ i : Fin 3, lieDerivMetric3 Z₃ h q i j = 0 :=
      fun i => hZ₃_kill.killing q hq.1 i j
    have hl0 := hlie 0
    have hl1 := hlie 1
    have hl2 := hlie 2
    unfold lieDerivMetric3 at hl0 hl1 hl2
    have heq_q : -2 * ρ q * pderiv3 j ρ q = pderiv3 j (fun y => quadForm3 (h y) (Z₃ y)) q :=
      hpd_quad.symm
    rw [hpd_quad_exp] at heq_q
    have hp_sym : ∀ r a b : Fin 3,
        pderiv3 r (fun y => h y a b) q = pderiv3 r (fun y => h y b a) q := by
      intro r a b
      refine pderiv3_eq_of_eventuallyEq ?_ r
      filter_upwards [S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1)] with y hy
      have := congr_fun (congr_fun (hh_symm y hy) b) a
      simpa [Matrix.transpose_apply] using this
    simp only [Fin.sum_univ_three] at hl0 hl1 hl2 heq_q ⊢
    simp_rw [hhs 0 1, hhs 0 2, hhs 1 2, hhs 0 j, hhs 1 j, hhs 2 j,
      hp_sym _ 0 1, hp_sym _ 0 2, hp_sym _ 1 2,
      hp_sym _ 0 j, hp_sym _ 1 j, hp_sym _ 2 j] at hl0 hl1 hl2 heq_q ⊢
    linear_combination (1 / 2 : ℝ) * (Z₃ q 0 * hl0 + Z₃ q 1 * hl1 + Z₃ q 2 * hl2 + heq_q)
  -- Vanishing 3D twist `(Z₃♭_h ∧ dZ₃♭_h)_{012} = 0` from 4D Papapetrou circularity
  have htwist3_zero : ∀ q ∈ W_plus, ∀ i j k : Fin 3,
      covectorLower3 h Z₃ q i * covDerivCovec3 h Z₃ q j k +
      covectorLower3 h Z₃ q j * covDerivCovec3 h Z₃ q k i +
      covectorLower3 h Z₃ q k * covDerivCovec3 h Z₃ q i j = 0 := by
    intro q hq
    let x : Vec4 := spacetimePoint4 0 q
    have hxW : x ∈ stationaryCylinder4 W := hq.1
    obtain ⟨hc1, hc2⟩ := hcirc x hxW
    have hζ_eq : ∀ y ∈ W, ∀ m : Fin 3,
        covectorLower3 h Z₃ y m =
          covectorLower4 S.g stationaryVec4 (spacetimePoint4 0 y) 0 *
            covectorLower4 S.g Z (spacetimePoint4 0 y) m.succ -
          covectorLower4 S.g stationaryVec4 (spacetimePoint4 0 y) m.succ *
            covectorLower4 S.g Z (spacetimePoint4 0 y) 0 := by
      intro y hy m
      have hgs_y : ∀ a b : Fin 4,
          S.g (spacetimePoint4 0 y) a b = S.g (spacetimePoint4 0 y) b a := fun a b => by
        have := congr_fun (congr_fun (hgW.lorentzian (spacetimePoint4 0 y) hy).symm b) a
        simpa [Matrix.transpose_apply] using this
      dsimp only [covectorLower3, covectorLower4, h, Z₃, quotientMetric3, stationaryVec4, spatialProj4]
      have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      simp only [Matrix.of_apply, basisVec4_apply, Fin.sum_univ_three, Fin.sum_univ_four,
        hs0, hs1, hs2]
      norm_num
      simp_rw [hgs_y 0 1, hgs_y 0 2, hgs_y 0 3, hgs_y 0 m.succ]
      ring
    have hT_low_cd : ∀ α : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 S.g stationaryVec4 z α)
          (stationaryCylinder4 W) :=
      fun α => ContDiffOn.sum fun μ _ => (hgW.smooth α μ).mul contDiffOn_const
    have hZ_low_cd : ∀ α : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 S.g Z z α) (stationaryCylinder4 W) :=
      fun α => ContDiffOn.sum fun μ _ => (hgW.smooth α μ).mul (hpflow.killing.smooth μ)
    have hT_low_d : ∀ α : Fin 4,
        DifferentiableAt ℝ (fun z => covectorLower4 S.g stationaryVec4 z α) x :=
      fun α => (((hT_low_cd α).contDiffAt (hUW_open.mem_nhds hxW)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ_low_d : ∀ α : Fin 4,
        DifferentiableAt ℝ (fun z => covectorLower4 S.g Z z α) x :=
      fun α => (((hZ_low_cd α).contDiffAt (hUW_open.mem_nhds hxW)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ_time : ∀ y ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t y) = Z (spacetimePoint4 0 y) :=
      fun y hy t => vecField_spacetimePoint4_eq_of_commutes_stationary hadm.W_open
        (fun μ => (hpflow.killing.smooth μ).of_le (by simp)) hpflow.commutes_stationary hy t
    have hpd0_T : ∀ α : Fin 4, pderiv4 0 (fun z => covectorLower4 S.g stationaryVec4 z α) x = 0 := by
      intro α
      refine pderiv4_zero_of_time_indep (W := W) ?_ hxW
      intro y hy t
      unfold covectorLower4
      rw [S.metric_spacetimePoint4_eq (hW_sub_Ω hy) t]; rfl
    have hpd0_Z : ∀ α : Fin 4, pderiv4 0 (fun z => covectorLower4 S.g Z z α) x = 0 := by
      intro α
      refine pderiv4_zero_of_time_indep (W := W) ?_ hxW
      intro y hy t
      unfold covectorLower4
      rw [S.metric_spacetimePoint4_eq (hW_sub_Ω hy) t, hZ_time y hy t]
    have hpd_ζ : ∀ a b : Fin 3,
        pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
          pderiv4 a.succ (fun z => covectorLower4 S.g stationaryVec4 z 0) x *
            covectorLower4 S.g Z x b.succ +
          covectorLower4 S.g stationaryVec4 x 0 *
            pderiv4 a.succ (fun z => covectorLower4 S.g Z z b.succ) x -
          pderiv4 a.succ (fun z => covectorLower4 S.g stationaryVec4 z b.succ) x *
            covectorLower4 S.g Z x 0 -
          covectorLower4 S.g stationaryVec4 x b.succ *
            pderiv4 a.succ (fun z => covectorLower4 S.g Z z 0) x := by
      intro a b
      let F4 : Vec4 → ℝ := fun z =>
        covectorLower4 S.g stationaryVec4 z 0 * covectorLower4 S.g Z z b.succ -
        covectorLower4 S.g stationaryVec4 z b.succ * covectorLower4 S.g Z z 0
      have hev : (fun y => covectorLower3 h Z₃ y b) =ᶠ[nhds q]
          fun y => F4 (spacetimePoint4 0 y) := by
        filter_upwards [hadm.W_open.mem_nhds hq.1] with y hy
        exact hζ_eq y hy b
      have hp_eq : pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
          pderiv3 a (fun y => F4 (spacetimePoint4 0 y)) q := by
        unfold pderiv3; rw [hev.fderiv_eq]
      have hF4_d : DifferentiableAt ℝ F4 x :=
        ((hT_low_d 0).fun_mul (hZ_low_d b.succ)).fun_sub
          ((hT_low_d b.succ).fun_mul (hZ_low_d 0))
      rw [hp_eq, pderiv3_slice0_eq_pderiv4_succ hUW_open hxW hF4_d a]
      dsimp only [F4]
      rw [pderiv4_sub ((hT_low_d 0).fun_mul (hZ_low_d b.succ))
            ((hT_low_d b.succ).fun_mul (hZ_low_d 0)) a.succ,
          pderiv4_mul (hT_low_d 0) (hZ_low_d b.succ) a.succ,
          pderiv4_mul (hT_low_d b.succ) (hZ_low_d 0) a.succ]
      ring
    have h012 :
        covectorLower3 h Z₃ q 0 * covDerivCovec3 h Z₃ q 1 2 +
        covectorLower3 h Z₃ q 1 * covDerivCovec3 h Z₃ q 2 0 +
        covectorLower3 h Z₃ q 2 * covDerivCovec3 h Z₃ q 0 1 = 0 := by
      rw [(hK3_killing q hq 1 2).2, (hK3_killing q hq 2 0).2, (hK3_killing q hq 0 1).2]
      rw [hζ_eq q hq.1 0, hζ_eq q hq.1 1, hζ_eq q hq.1 2,
          hpd_ζ 1 2, hpd_ζ 2 1, hpd_ζ 2 0, hpd_ζ 0 2, hpd_ζ 0 1, hpd_ζ 1 0]
      unfold papapetrouFourForm4 at hc1 hc2
      simp_rw [mul_assoc] at hc1 hc2
      rw [sum_perm_fin4_eq_sum_leviCivita4
        (fun α β γ δ => covectorLower4 S.g stationaryVec4 x α *
          (covectorLower4 S.g Z x β * covDerivCovec4 S.g stationaryVec4 x γ δ))] at hc1
      rw [sum_perm_fin4_eq_sum_leviCivita4
        (fun α β γ δ => covectorLower4 S.g stationaryVec4 x α *
          (covectorLower4 S.g Z x β * covDerivCovec4 S.g Z x γ δ))] at hc2
      have hDT_curl : ∀ γ δ : Fin 4,
          covDerivCovec4 S.g stationaryVec4 x γ δ =
            (1 / 2 : ℝ) * (pderiv4 γ (fun z => covectorLower4 S.g stationaryVec4 z δ) x -
                           pderiv4 δ (fun z => covectorLower4 S.g stationaryVec4 z γ) x) :=
        fun γ δ => covDerivCovec4_killing_eq_half_curl hgΩ S.stationary_killing
          (hUW_sub_Ω hxW) γ δ
      have hDZ_curl : ∀ γ δ : Fin 4,
          covDerivCovec4 S.g Z x γ δ =
            (1 / 2 : ℝ) * (pderiv4 γ (fun z => covectorLower4 S.g Z z δ) x -
                           pderiv4 δ (fun z => covectorLower4 S.g Z z γ) x) :=
        fun γ δ => covDerivCovec4_killing_eq_half_curl hgW hpflow.killing hxW γ δ
      have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
      simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3] at hc1 hc2
      norm_num at hc1 hc2
      simp_rw [hDT_curl] at hc1
      simp_rw [hDZ_curl] at hc2
      simp only [hpd0_T, hpd0_Z, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hc1 hc2 ⊢
      have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      simp only [hs2] at hc1 hc2 ⊢
      change _ = (0 : ℝ)
      linear_combination (1 / 2 : ℝ) * covectorLower4 S.g stationaryVec4 x 0 * hc2 -
        (1 / 2 : ℝ) * covectorLower4 S.g Z x 0 * hc1
    intro i j k
    have hd00 : covDerivCovec3 h Z₃ q 0 0 = 0 := by linarith [(hK3_killing q hq 0 0).1]
    have hd11 : covDerivCovec3 h Z₃ q 1 1 = 0 := by linarith [(hK3_killing q hq 1 1).1]
    have hd22 : covDerivCovec3 h Z₃ q 2 2 = 0 := by linarith [(hK3_killing q hq 2 2).1]
    have hs10 : covDerivCovec3 h Z₃ q 1 0 = -covDerivCovec3 h Z₃ q 0 1 := by
      linarith [(hK3_killing q hq 0 1).1]
    have hs02 : covDerivCovec3 h Z₃ q 0 2 = -covDerivCovec3 h Z₃ q 2 0 := by
      linarith [(hK3_killing q hq 2 0).1]
    have hs21 : covDerivCovec3 h Z₃ q 2 1 = -covDerivCovec3 h Z₃ q 1 2 := by
      linarith [(hK3_killing q hq 1 2).1]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hd00, hd11, hd22, hs10, hs02, hs21, mul_zero, mul_neg] <;>
      linarith [h012]
  -- Contract `htwist3_zero` with `Z₃^i` to obtain `K_{jk}` and `(3.34)`!
  have hK3_formula : ∀ q ∈ W_plus, ∀ j k : Fin 3,
      covDerivCovec3 h Z₃ q j k =
        (pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q k -
        (pderiv3 k ρ q / ρ q) * covectorLower3 h Z₃ q j := by
    intro q hq j k
    have h0 : (∑ i : Fin 3, Z₃ q i *
        (covectorLower3 h Z₃ q i * covDerivCovec3 h Z₃ q j k +
         covectorLower3 h Z₃ q j * covDerivCovec3 h Z₃ q k i +
         covectorLower3 h Z₃ q k * covDerivCovec3 h Z₃ q i j)) = 0 := by
      simp [htwist3_zero q hq]
    have hZ_ζ : (∑ i : Fin 3, Z₃ q i * covectorLower3 h Z₃ q i) = -(ρ q) ^ 2 := by
      rw [← hρ_sq q hq]
      unfold covectorLower3 quadForm3 bilinForm3
      simp only [Fin.sum_univ_three]; ring
    have hZ_Kik : (∑ i : Fin 3, Z₃ q i * covDerivCovec3 h Z₃ q k i) = -(ρ q * pderiv3 k ρ q) := by
      have h1 : ∀ i : Fin 3, covDerivCovec3 h Z₃ q k i = -covDerivCovec3 h Z₃ q i k :=
        fun i => (hK3_killing q hq i k).1
      simp_rw [h1]
      rw [← hZ₃_K3_contract q hq k]
      simp only [Fin.sum_univ_three]; ring
    have hexp :
        (∑ i : Fin 3, Z₃ q i *
          (covectorLower3 h Z₃ q i * covDerivCovec3 h Z₃ q j k +
           covectorLower3 h Z₃ q j * covDerivCovec3 h Z₃ q k i +
           covectorLower3 h Z₃ q k * covDerivCovec3 h Z₃ q i j)) =
        (∑ i : Fin 3, Z₃ q i * covectorLower3 h Z₃ q i) * covDerivCovec3 h Z₃ q j k +
        covectorLower3 h Z₃ q j * (∑ i : Fin 3, Z₃ q i * covDerivCovec3 h Z₃ q k i) +
        covectorLower3 h Z₃ q k * (∑ i : Fin 3, Z₃ q i * covDerivCovec3 h Z₃ q i j) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hexp, hZ_ζ, hZ_Kik, hZ₃_K3_contract q hq j] at h0
    have hρ_ne : ρ q ≠ 0 := ne_of_gt (hρ_pos q hq)
    have hfac : ρ q * (ρ q * covDerivCovec3 h Z₃ q j k -
        (pderiv3 j ρ q * covectorLower3 h Z₃ q k - pderiv3 k ρ q * covectorLower3 h Z₃ q j)) = 0 := by
      linear_combination -h0
    have hlin : ρ q * covDerivCovec3 h Z₃ q j k =
        pderiv3 j ρ q * covectorLower3 h Z₃ q k - pderiv3 k ρ q * covectorLower3 h Z₃ q j := by
      rcases mul_eq_zero.mp hfac with hρ0 | hsub
      · exact absurd hρ0 hρ_ne
      · linarith
    field_simp [hρ_ne]
    linarith [hlin]
  have hcov_Z₃_formula : ∀ q ∈ W_plus, ∀ u : Vec3,
      covDerivAlongVec3 h u Z₃ q =
        (dirDeriv3 ρ q u / ρ q) • Z₃ q -
        (bilinForm3 (h q) u (Z₃ q) / ρ q) • gradVec3 h ρ q := by
    intro q hq u
    have hu_det : IsUnit (h q).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh_det_neg q hq))
    have hHinv_mul : ∀ m n : Fin 3,
        (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) = if m = n then 1 else 0 := fun m n => by
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (h q) hu_det) m) n
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hh_d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => h y a b) q := fun a b =>
      (((hh_cd a b).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y a) q := fun a =>
      (((hZ₃_kill.smooth a).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlow_cov : ∀ k : Fin 3,
        (∑ n : Fin 3, h q k n * covDerivAlongVec3 h u Z₃ q n) =
          ∑ j : Fin 3, u j * covDerivCovec3 h Z₃ q j k := by
      intro k
      dsimp only [covDerivCovec3, covectorLower3, covDerivAlongVec3]
      have hpd_low : ∀ j : Fin 3,
          pderiv3 j (fun y => ∑ n : Fin 3, h y k n * Z₃ y n) q =
            ∑ n : Fin 3,
              ((∑ s : Fin 3, (christoffel3 h q s j k * h q s n + christoffel3 h q s j n * h q k s)) *
                  Z₃ q n +
                h q k n * pderiv3 j (fun y => Z₃ y n) q) := by
        intro j
        rw [pderiv3_sum univ (f := fun n y => h y k n * Z₃ y n)
          (fun n _ => (hh_d k n).fun_mul (hZ₃_d n)) j]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [pderiv3_mul (hh_d k n) (hZ₃_d n) j, hpderiv3_h q hq j k n]
      simp_rw [hpd_low]
      simp only [Fin.sum_univ_three]; ring
    ext m
    have hrec : covDerivAlongVec3 h u Z₃ q m =
        ∑ k : Fin 3, (h q)⁻¹ m k * ∑ n : Fin 3, h q k n * covDerivAlongVec3 h u Z₃ q n := by
      have h1 : (∑ k : Fin 3, (h q)⁻¹ m k * ∑ n : Fin 3, h q k n * covDerivAlongVec3 h u Z₃ q n) =
          ∑ n : Fin 3, (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) * covDerivAlongVec3 h u Z₃ q n := by
        simp only [Fin.sum_univ_three]; ring
      rw [h1]; simp [hHinv_mul]
    rw [hrec]
    simp_rw [hlow_cov, hK3_formula q hq]
    have hinv_ζ : (∑ k : Fin 3, (h q)⁻¹ m k * covectorLower3 h Z₃ q k) = Z₃ q m := by
      unfold covectorLower3
      have h1 : (∑ k : Fin 3, (h q)⁻¹ m k * ∑ n : Fin 3, h q k n * Z₃ q n) =
          ∑ n : Fin 3, (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) * Z₃ q n := by
        simp only [Fin.sum_univ_three]; ring
      rw [h1]; simp [hHinv_mul]
    have hu_ζ : (∑ j : Fin 3, u j * covectorLower3 h Z₃ q j) = bilinForm3 (h q) u (Z₃ q) := by
      unfold covectorLower3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    have hexp :
        (∑ k : Fin 3, (h q)⁻¹ m k *
          ∑ j : Fin 3, u j *
            ((pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q k -
             (pderiv3 k ρ q / ρ q) * covectorLower3 h Z₃ q j)) =
        (dirDeriv3 ρ q u / ρ q) * (∑ k : Fin 3, (h q)⁻¹ m k * covectorLower3 h Z₃ q k) -
        ((∑ j : Fin 3, u j * covectorLower3 h Z₃ q j) / ρ q) * gradVec3 h ρ q m := by
      unfold dirDeriv3 gradVec3
      simp only [Fin.sum_univ_three]; ring
    rw [hexp, hinv_ζ, hu_ζ]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  -- Deduce `(3.27)` from `(3.34)` and `Z₃(ρ) = 0`!
  have h327 : ∀ q ∈ W_plus,
      covDerivVec3 h Z₃ Z₃ q = ρ q • gradVec3 h ρ q ∧
      covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q =
        (invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) • Z₃ q ∧
      covDerivVec3 h Z₃ (covDerivVec3 h Z₃ Z₃) q =
        invQuadForm3 (h q) (fun k => pderiv3 k ρ q) • Z₃ q := by
    intro q hq
    have hρ_ne : ρ q ≠ 0 := ne_of_gt (hρ_pos q hq)
    have h1 : covDerivVec3 h Z₃ Z₃ q = ρ q • gradVec3 h ρ q := by
      unfold covDerivVec3
      rw [hcov_Z₃_formula q hq (Z₃ q), hZ₃_dir_ρ q hq]
      have hbil_sq : bilinForm3 (h q) (Z₃ q) (Z₃ q) = -(ρ q) ^ 2 := hρ_sq q hq
      rw [hbil_sq]
      ext m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ_ne]; ring
    -- Metric compatibility for `gradVec3 h ρ`: `h(u, ∇_v (∇ ρ)) = covHessian3 h ρ q v u`
    have hu_det : IsUnit (h q).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh_det_neg q hq))
    have hHmul_inv : ∀ m n : Fin 3,
        (∑ k : Fin 3, h q m k * (h q)⁻¹ k n) = if m = n then 1 else 0 := fun m n => by
      have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) hu_det) m) n
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hHinv_mul : ∀ m n : Fin 3,
        (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) = if m = n then 1 else 0 := fun m n => by
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (h q) hu_det) m) n
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hhs : ∀ a b : Fin 3, h q a b = h q b a := fun a b => by
      have := congr_fun (congr_fun (hh_symm q (hW_sub_Ω hq.1)) b) a
      simpa [Matrix.transpose_apply] using this
    have hh_d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => h y a b) q := fun a b =>
      (((hh_cd a b).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub_Ω hq.1))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ₃_d : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y a) q := fun a =>
      (((hZ₃_kill.smooth a).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hgrad_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => gradVec3 h ρ y i) W_plus := by
      intro i
      unfold gradVec3
      refine ContDiffOn.sum fun j _ => ?_
      have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h y)⁻¹ i j) W_plus :=
        contDiffOn_matrix_inv_entry3 (fun a b => (hh_cd a b).mono (inter_subset_left.trans hW_sub_Ω))
          (fun y hy => ne_of_lt (hh_det_neg y hy)) i j
      have hpdρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 j ρ) W_plus := by
        have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ ρ) W_plus :=
          hρ_cd.fderiv_of_isOpen hW_plus_open (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)).contDiff.comp_contDiffOn hdf_cd
      exact hinv_cd.mul hpdρ_cd
    have hgrad_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => gradVec3 h ρ y i) q := fun i =>
      (((hgrad_cd i).contDiffAt (hW_plus_open.mem_nhds hq)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hgrad_low : ∀ y ∈ W_plus, ∀ k : Fin 3,
        (∑ m : Fin 3, h y k m * gradVec3 h ρ y m) = pderiv3 k ρ y := by
      intro y hy k
      have huy : IsUnit (h y).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh_det_neg y hy))
      have hminv : ∀ n : Fin 3,
          (∑ m : Fin 3, h y k m * (h y)⁻¹ m n) = if k = n then 1 else 0 := fun n => by
        have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h y) huy) k) n
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      unfold gradVec3
      have hrw : (∑ m : Fin 3, h y k m * ∑ n : Fin 3, (h y)⁻¹ m n * pderiv3 n ρ y) =
          ∑ n : Fin 3, (∑ m : Fin 3, h y k m * (h y)⁻¹ m n) * pderiv3 n ρ y := by
        simp only [Fin.sum_univ_three]; ring
      rw [hrw]; simp [hminv]
    have hbil_cov_grad : ∀ v u : Vec3,
        bilinForm3 (h q) u (covDerivAlongVec3 h v (gradVec3 h ρ) q) =
          covHessian3 h ρ q v u := by
      intro v u
      have hpd_g : ∀ j k : Fin 3,
          pderiv3 j (pderiv3 k ρ) q =
            ∑ m : Fin 3,
              ((∑ s : Fin 3, (christoffel3 h q s j k * h q s m + christoffel3 h q s j m * h q k s)) *
                  gradVec3 h ρ q m +
                h q k m * pderiv3 j (fun y => gradVec3 h ρ y m) q) := by
        intro j k
        have hev : pderiv3 k ρ =ᶠ[nhds q] fun y => ∑ m : Fin 3, h y k m * gradVec3 h ρ y m := by
          filter_upwards [hW_plus_open.mem_nhds hq] with y hy
          exact (hgrad_low y hy k).symm
        have hp_eq : pderiv3 j (pderiv3 k ρ) q =
            pderiv3 j (fun y => ∑ m : Fin 3, h y k m * gradVec3 h ρ y m) q :=
          pderiv3_eq_of_eventuallyEq hev j
        rw [hp_eq, pderiv3_sum univ (f := fun m y => h y k m * gradVec3 h ρ y m)
          (fun m _ => (hh_d k m).fun_mul (hgrad_d m)) j]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pderiv3_mul (hh_d k m) (hgrad_d m) j, hpderiv3_h q hq j k m]
      dsimp only [covHessian3, bilinForm3, covDerivAlongVec3]
      simp_rw [hpd_g, ← hgrad_low q hq]
      simp only [Fin.sum_univ_three]; ring
    have hhess_symm : ∀ v u : Vec3, covHessian3 h ρ q v u = covHessian3 h ρ q u v := by
      intro v u
      have hρ2 : ContDiffAt ℝ 2 ρ q :=
        (hρ_cd.contDiffAt (hW_plus_open.mem_nhds hq)).of_le (by simp)
      have hdf_d : DifferentiableAt ℝ (fderiv ℝ ρ) q := by
        have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ ρ) q := hρ2.fderiv_right (m := 1) (by norm_num)
        exact hdf1.differentiableAt one_ne_zero
      have hp_comm : ∀ i j : Fin 3, pderiv3 i (pderiv3 j ρ) q = pderiv3 j (pderiv3 i ρ) q := by
        intro i j
        have hsym := second_derivative_symmetric_of_eventually (f := ρ)
          (by
            filter_upwards [hW_plus_open.mem_nhds hq] with y hy
            exact (((hρ_cd.contDiffAt (hW_plus_open.mem_nhds hy)).of_le
              (by simp)).differentiableAt one_ne_zero).hasFDerivAt)
          hdf_d.hasFDerivAt (basisVec3 i) (basisVec3 j)
        have hpi : ∀ a b : Fin 3,
            pderiv3 a (pderiv3 b ρ) q = fderiv ℝ (fderiv ℝ ρ) q (basisVec3 a) (basisVec3 b) := by
          intro a b
          unfold pderiv3
          have hc := (ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).hasFDerivAt.comp q hdf_d.hasFDerivAt
          change HasFDerivAt (fun y => fderiv ℝ ρ y (basisVec3 b)) _ q at hc
          rw [hc.fderiv]; rfl
        rw [hpi i j, hpi j i, hsym]
      unfold covHessian3
      simp only [Fin.sum_univ_three]
      rw [hp_comm 0 1, hp_comm 0 2, hp_comm 1 2]
      simp_rw [hchris3_symm q hq _ 1 0, hchris3_symm q hq _ 2 0, hchris3_symm q hq _ 2 1]
      ring
    -- Differentiate `0 = dirDeriv3 ρ y (Z₃ y) = bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y)` along `u`
    have h2 : covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q =
        (invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) • Z₃ q := by
      have horth_all : ∀ u : Vec3,
          bilinForm3 (h q) u (covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q) =
            bilinForm3 (h q) u ((invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) • Z₃ q) := by
        intro u
        rw [hbil_cov_grad (Z₃ q) u, hhess_symm (Z₃ q) u, ← hbil_cov_grad u (Z₃ q)]
        -- Product rule on `y ↦ bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y) = 0` along `u`
        have hpd_zero : ∀ j : Fin 3,
            pderiv3 j (fun y => bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y)) q = 0 := by
          intro j
          have hev : (fun y => bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y)) =ᶠ[nhds q] fun _ => 0 := by
            filter_upwards [hW_plus_open.mem_nhds hq] with y hy
            unfold bilinForm3
            have h1' : (∑ a : Fin 3, ∑ b : Fin 3, Z₃ y a * h y a b * gradVec3 h ρ y b) =
                ∑ a : Fin 3, Z₃ y a * ∑ b : Fin 3, h y a b * gradVec3 h ρ y b := by
              simp only [Fin.sum_univ_three]; ring
            rw [h1']
            simp_rw [hgrad_low y hy]
            exact hZ₃_dir_ρ y hy
          rw [pderiv3_eq_of_eventuallyEq hev j, pderiv3_const]
        have hleib :
            (∑ j : Fin 3, u j * pderiv3 j (fun y => bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y)) q) =
              bilinForm3 (h q) (covDerivAlongVec3 h u Z₃ q) (gradVec3 h ρ q) +
              bilinForm3 (h q) (Z₃ q) (covDerivAlongVec3 h u (gradVec3 h ρ) q) := by
          have hpd_exp : ∀ j : Fin 3,
              pderiv3 j (fun y => bilinForm3 (h y) (Z₃ y) (gradVec3 h ρ y)) q =
                ∑ a : Fin 3, ∑ b : Fin 3,
                  (pderiv3 j (fun y => Z₃ y a) q * h q a b * gradVec3 h ρ q b +
                   Z₃ q a * (∑ s : Fin 3, (christoffel3 h q s j a * h q s b +
                      christoffel3 h q s j b * h q a s)) * gradVec3 h ρ q b +
                   Z₃ q a * h q a b * pderiv3 j (fun y => gradVec3 h ρ y b) q) := by
            intro j
            dsimp only [bilinForm3]
            rw [pderiv3_sum univ (f := fun a y => ∑ b : Fin 3, Z₃ y a * h y a b * gradVec3 h ρ y b)
              (fun a _ => DifferentiableAt.fun_sum fun b _ =>
                ((hZ₃_d a).fun_mul (hh_d a b)).fun_mul (hgrad_d b)) j]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [pderiv3_sum univ (f := fun b y => Z₃ y a * h y a b * gradVec3 h ρ y b)
              (fun b _ => ((hZ₃_d a).fun_mul (hh_d a b)).fun_mul (hgrad_d b)) j]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [pderiv3_mul ((hZ₃_d a).fun_mul (hh_d a b)) (hgrad_d b) j,
                pderiv3_mul (hZ₃_d a) (hh_d a b) j, hpderiv3_h q hq j a b]
            ring
          simp_rw [hpd_exp]
          unfold bilinForm3 covDerivAlongVec3
          simp only [Fin.sum_univ_three]
          simp_rw [hhs 0 1, hhs 0 2, hhs 1 2]
          ring
        simp only [hpd_zero, mul_zero, Finset.sum_const_zero] at hleib
        have hcov_grad_term :
            bilinForm3 (h q) (covDerivAlongVec3 h u Z₃ q) (gradVec3 h ρ q) =
              -(bilinForm3 (h q) u (Z₃ q) / ρ q) *
                invQuadForm3 (h q) (fun k => pderiv3 k ρ q) := by
          rw [hcov_Z₃_formula q hq u]
          have hZ_grad0 : bilinForm3 (h q) (Z₃ q) (gradVec3 h ρ q) = 0 := by
            unfold bilinForm3
            have hrw : (∑ a : Fin 3, ∑ b : Fin 3, Z₃ q a * h q a b * gradVec3 h ρ q b) =
                ∑ a : Fin 3, Z₃ q a * ∑ b : Fin 3, h q a b * gradVec3 h ρ q b := by
              simp only [Fin.sum_univ_three]; ring
            rw [hrw]; simp_rw [hgrad_low q hq]; exact hZ₃_dir_ρ q hq
          have hgrad_sq : bilinForm3 (h q) (gradVec3 h ρ q) (gradVec3 h ρ q) =
              invQuadForm3 (h q) (fun k => pderiv3 k ρ q) := by
            unfold bilinForm3
            have hrw : (∑ a : Fin 3, ∑ b : Fin 3, gradVec3 h ρ q a * h q a b * gradVec3 h ρ q b) =
                ∑ a : Fin 3, gradVec3 h ρ q a * ∑ b : Fin 3, h q a b * gradVec3 h ρ q b := by
              simp only [Fin.sum_univ_three]; ring
            rw [hrw]; simp_rw [hgrad_low q hq]
            unfold gradVec3 invQuadForm3
            simp only [Fin.sum_univ_three]; ring
          have hlin_b :
              bilinForm3 (h q)
                ((dirDeriv3 ρ q u / ρ q) • Z₃ q -
                 (bilinForm3 (h q) u (Z₃ q) / ρ q) • gradVec3 h ρ q)
                (gradVec3 h ρ q) =
              (dirDeriv3 ρ q u / ρ q) * bilinForm3 (h q) (Z₃ q) (gradVec3 h ρ q) -
              (bilinForm3 (h q) u (Z₃ q) / ρ q) *
                bilinForm3 (h q) (gradVec3 h ρ q) (gradVec3 h ρ q) := by
            unfold bilinForm3
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          rw [hlin_b, hZ_grad0, hgrad_sq]; ring
        have hrhs_b :
            bilinForm3 (h q) u ((invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) • Z₃ q) =
              (invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) *
                bilinForm3 (h q) u (Z₃ q) := by
          unfold bilinForm3
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hrhs_b]
        rw [hcov_grad_term] at hleib
        linear_combination -hleib
      ext m
      have hlow_eq : ∀ k : Fin 3,
          (∑ n : Fin 3, h q k n * covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q n) =
            ∑ n : Fin 3, h q k n *
              (((invQuadForm3 (h q) (fun a => pderiv3 a ρ q) / ρ q) • Z₃ q) n) := by
        intro k
        have hk := horth_all (basisVec3 k)
        unfold bilinForm3 at hk
        simpa [basisVec3_apply] using hk
      have hmul := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl fun k _ =>
        congr_arg ((h q)⁻¹ m k * ·) (hlow_eq k)
      have hlhs : (∑ k : Fin 3, (h q)⁻¹ m k *
          ∑ n : Fin 3, h q k n * covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q n) =
          covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q m := by
        have hrw : (∑ k : Fin 3, (h q)⁻¹ m k *
            ∑ n : Fin 3, h q k n * covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q n) =
            ∑ n : Fin 3, (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) *
              covDerivAlongVec3 h (Z₃ q) (gradVec3 h ρ) q n := by
          simp only [Fin.sum_univ_three]; ring
        rw [hrw]; simp [hHinv_mul]
      have hrhs : (∑ k : Fin 3, (h q)⁻¹ m k *
          ∑ n : Fin 3, h q k n *
            (((invQuadForm3 (h q) (fun a => pderiv3 a ρ q) / ρ q) • Z₃ q) n)) =
          ((invQuadForm3 (h q) (fun a => pderiv3 a ρ q) / ρ q) • Z₃ q) m := by
        have hrw : (∑ k : Fin 3, (h q)⁻¹ m k *
            ∑ n : Fin 3, h q k n *
              (((invQuadForm3 (h q) (fun a => pderiv3 a ρ q) / ρ q) • Z₃ q) n)) =
            ∑ n : Fin 3, (∑ k : Fin 3, (h q)⁻¹ m k * h q k n) *
              (((invQuadForm3 (h q) (fun a => pderiv3 a ρ q) / ρ q) • Z₃ q) n) := by
          simp only [Fin.sum_univ_three]; ring
        rw [hrw]; simp [hHinv_mul]
      rw [← hlhs, hmul, hrhs]
    have h3 : covDerivVec3 h Z₃ (covDerivVec3 h Z₃ Z₃) q =
        invQuadForm3 (h q) (fun k => pderiv3 k ρ q) • Z₃ q := by
      have hρ_d : DifferentiableAt ℝ ρ q :=
        ((hρ_cd.contDiffAt (hW_plus_open.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
      ext m
      change (∑ i : Fin 3, Z₃ q i * pderiv3 i (fun y => covDerivVec3 h Z₃ Z₃ y m) q) +
        (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h q m i j * Z₃ q i * covDerivVec3 h Z₃ Z₃ q j) =
        ((invQuadForm3 (h q) (fun k => pderiv3 k ρ q)) • Z₃ q) m
      have hev_m : ∀ i : Fin 3,
          pderiv3 i (fun y => covDerivVec3 h Z₃ Z₃ y m) q =
            pderiv3 i ρ q * gradVec3 h ρ q m + ρ q * pderiv3 i (fun y => gradVec3 h ρ y m) q := by
        intro i
        have hev : (fun y => covDerivVec3 h Z₃ Z₃ y m) =ᶠ[nhds q]
            fun y => ρ y * gradVec3 h ρ y m := by
          filter_upwards [hW_plus_open.mem_nhds hq] with y hy
          -- Re-derive `covDerivVec3 h Z₃ Z₃ y = ρ y • gradVec3 h ρ y` on `W_plus`
          dsimp -zeta only [covDerivVec3]
          rw [hcov_Z₃_formula y hy (Z₃ y), hZ₃_dir_ρ y hy]
          change ((0 / ρ y) • Z₃ y - (quadForm3 (h y) (Z₃ y) / ρ y) • gradVec3 h ρ y) m = _
          rw [hρ_sq y hy]
          have hρy_ne : ρ y ≠ 0 := ne_of_gt (hρ_pos y hy)
          change (0 / ρ y) * Z₃ y m - (-ρ y ^ 2 / ρ y) * gradVec3 h ρ y m =
            ρ y * gradVec3 h ρ y m
          rw [zero_div, zero_mul, zero_sub, neg_div, sq,
            mul_div_cancel_right₀ (ρ y) hρy_ne]
          ring
        have hp_eq : pderiv3 i (fun y => covDerivVec3 h Z₃ Z₃ y m) q =
            pderiv3 i (fun y => ρ y * gradVec3 h ρ y m) q :=
          pderiv3_eq_of_eventuallyEq hev i
        rw [hp_eq, pderiv3_mul hρ_d (hgrad_d m) i]
      have hsum1 :
          (∑ i : Fin 3, Z₃ q i * pderiv3 i (fun y => covDerivVec3 h Z₃ Z₃ y m) q) =
          ∑ i : Fin 3, Z₃ q i *
            (pderiv3 i ρ q * gradVec3 h ρ q m + ρ q * pderiv3 i (fun y => gradVec3 h ρ y m) q) :=
        Finset.sum_congr rfl fun i _ => by rw [hev_m i]
      have h1_all : ∀ j : Fin 3, covDerivVec3 h Z₃ Z₃ q j = ρ q * gradVec3 h ρ q j :=
        fun j => congr_fun h1 j
      have hsum2 :
          (∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 h q m i j * Z₃ q i * covDerivVec3 h Z₃ Z₃ q j) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 h q m i j * Z₃ q i * (ρ q * gradVec3 h ρ q j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h1_all j]
      rw [hsum1, hsum2]
      have h2_m := congr_fun h2 m
      dsimp -zeta only [covDerivAlongVec3] at h2_m
      have hdir0 := hZ₃_dir_ρ q hq
      dsimp -zeta only [dirDeriv3] at hdir0
      change _ = invQuadForm3 (h q) (fun k => pderiv3 k ρ q) * Z₃ q m
      change _ = (invQuadForm3 (h q) (fun k => pderiv3 k ρ q) / ρ q) * Z₃ q m at h2_m
      have hmul2 : ρ q * ((∑ i : Fin 3, Z₃ q i * pderiv3 i (fun y => gradVec3 h ρ y m) q) +
          ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h q m i j * Z₃ q i * gradVec3 h ρ q j) =
          invQuadForm3 (h q) (fun k => pderiv3 k ρ q) * Z₃ q m := by
        rw [h2_m, mul_comm (ρ q), div_mul_eq_mul_div, div_mul_cancel₀ _ hρ_ne]
      simp only [Fin.sum_univ_three] at hmul2 hdir0 ⊢
      linear_combination gradVec3 h ρ q m * hdir0 + hmul2
    exact ⟨h1, h2, h3⟩
  exact ⟨hρ_cd, fun q hq => ⟨hρ_pos q hq, hρ_sq q hq, hZ₃_dir_ρ q hq⟩,
    hcov_Z₃_formula, h327⟩

end TruthMines.DegenerateErgoregionKillingExtension
